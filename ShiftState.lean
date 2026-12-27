module

public import ShiftGain
public import ScaleArea

@[expose] public section

/-! State functions for the shifted critical estimate. The input marks
are allowed to have infinite second moment. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.CriticalShift
variable {k : ℕ}

lemma coord_meas (H : ℝ) (j : Fin (k+1)) :
    Measurable (fun v : Work k => coord H v j) :=
  (excess_meas H).comp ((measurable_pi_apply j).comp measurable_subtype_coe)

lemma kw_anti (v : Work k) (s : ℝ) : Antitone (fun t => kw v (s,t)) := by
  intro t u h j
  simp only [kw_rank_coord]
  exact max_le_max (sub_le_sub le_rfl (max_le_max h le_rfl)) le_rfl

lemma kw_nonpos (v : Work k) (s t : ℝ) : kw v (s,t) ≤ kw v (s,0) := by
  intro j
  rw [kw_rank_coord, zero_gap]
  exact max_le (sub_le_self _ (size_nn _)) ((v.2.2 _).trans (ranked_post_ge v s _))

lemma coord_drop (v : Work k) (s H : ℝ) (j : Fin (k+1)) {u t : ℝ}
    (hu : 0 ≤ u) (hut : u ≤ t) (h : 0 < coord H (kw v (s,t)) j) (hH : 0 ≤ H) :
    coord H (kw v (s,u)) j - coord H (kw v (s,t)) j = t-u := by
  simp only [coord, excess, kw_rank_coord, size, max_eq_left hu,
    max_eq_left (hu.trans hut)] at h ⊢
  rcases lt_max_iff.mp h with h | h
  · rcases lt_max_iff.mp (show H < max (ranked (post v s) j - t) 0 by linarith) with h' | h'
    · rw [max_eq_left (show 0 ≤ ranked (post v s) j - u by linarith),
        max_eq_left (show 0 ≤ ranked (post v s) j - u - H by linarith),
        max_eq_left (show 0 ≤ ranked (post v s) j - t by linarith),
        max_eq_left (show 0 ≤ ranked (post v s) j - t - H by linarith)]
      ring
    · linarith
  · linarith

variable (D : Input) (ha : 0 < D.load) (i l : Fin (k+1)) (H : ℝ)
include ha

lemma pot_meas : Measurable (pot D i l H) := by
  unfold pot
  exact Finset.measurable_sum _ fun j _ =>
    (D.energy_meas ha).comp ((coord_meas H l).prodMk (coord_meas H j))

lemma cost_meas : Measurable (cost D i l H) := by
  unfold cost
  exact Finset.measurable_sum _ fun j _ =>
    (D.charge_meas ha).comp ((coord_meas H l).prodMk (coord_meas H j))

lemma scale_meas : Measurable (scale D l H) :=
  (D.phi_continuous ha).measurable.comp (coord_meas H l)

lemma pot_nn (v : Work k) : 0 ≤ pot D i l H v :=
  Finset.sum_nonneg fun _ _ => D.energy_nn ha (coord_nn _ _ _) (coord_nn _ _ _)

lemma cost_nn (v : Work k) : 0 ≤ cost D i l H v :=
  Finset.sum_nonneg fun _ _ => D.charge_nn ha (coord_nn _ _ _) (coord_nn _ _ _)

lemma scale_nn (v : Work k) : 0 ≤ scale D l H v := D.phi_nn ha (coord_nn _ _ _)

lemma pot_mono : Monotone (pot D i l H) := fun _ _ h =>
  Finset.sum_le_sum fun _ _ => D.energy_mono ha (coord_nn _ _ _) (coord_mono _ h _)
    (coord_nn _ _ _) (coord_mono _ h _)

lemma cost_mono : Monotone (cost D i l H) := fun _ _ h =>
  Finset.sum_le_sum fun _ _ => D.charge_mono ha (coord_nn _ _ _) (coord_mono _ h _)
    (coord_nn _ _ _) (coord_mono _ h _)

lemma scale_mono : Monotone (scale D l H) :=
  fun _ _ h => (D.phi_strictMono ha).monotone (coord_mono _ h _)

lemma cost_le (hil : i.val + 1 = l.val) (v : Work k) :
    cost D i l H v ≤ (l.val:ℝ) * ((1+D.load) * coord H v l) := by
  rw [← prefix_const i l hil]
  refine Finset.sum_le_sum fun j hj => D.charge_le ha (coord_nn _ _ _) (coord_nn _ _ _)
    (coord_sorted H v ((Finset.mem_Iic.mp hj).trans ?_))
  exact Fin.le_def.mpr (by omega)


/-- The expected post-arrival potential is finite for a fixed state. -/
theorem service_average (hil : i.val + 1 = l.val) (hm : D.load = (l.val:ℝ))
    (v : Work k) :
    Integrable (fun s => pot D i l H (kw v (s,0))) D.G ∧
    (∫ s, pot D i l H (kw v (s,0)) ∂D.G) ≤
      pot D i l H v + cost D i l H v + noise D * scale D l H v := by
  have ha' : 1 ≤ D.load := by rw [hm]; exact_mod_cast (show 1 ≤ l.val by omega)
  obtain ⟨hi, hu⟩ := remGain_integral D ha ha' (coord_nn H v l)
  have hc := (integrable_const (μ := D.G) (pot D i l H v)).add
    (D.finiteMean.const_mul (D.charge (coord H v l) (coord H v 0)))
  have hb : Measurable (fun s : ℝ => kw v (s,0)) :=
    kw_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have hs : Integrable (fun s => pot D i l H (kw v (s,0))) D.G := by
    refine (hc.add hi).mono' ((pot_meas D ha i l H).comp hb).aestronglyMeasurable
      (.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pot_nn D ha _ _ _ _)]
    exact insertion D ha i l hil hm H v s
  refine ⟨hs, ?_⟩
  have hh := integral_mono hs (hc.add hi) (fun s => insertion D ha i l hil hm H v s)
  simp only [Pi.add_apply] at hh
  change Integrable (fun s => pot D i l H v + D.charge (coord H v l) (coord H v 0) * size s) D.G at hc
  rw [integral_add hc hi, integral_add (integrable_const _) (D.finiteMean.const_mul _),
    integral_const_mul, avg_const] at hh
  exact hh.trans (add_le_add (add_le_add le_rfl (cost_min D ha i l hil hm H v)) hu)


omit ha in
lemma coord_kw_le (v : Work k) (s t : ℝ) :
    coord H (kw v (s,t)) l ≤ coord H v l + size s := by
  refine (coord_mono H (kw_nonpos v s t) l).trans ?_
  unfold coord
  rw [zero_gap]
  have h := (post_max v s l).trans (max_le
    (add_le_add_left (least_le v l) _) (le_add_of_nonneg_right (size_nn _)))
  exact max_le (by linarith [show v.val l - H ≤ excess H (v.val l) from le_max_left _ _])
    (add_nonneg (excess_nn _ _) (size_nn _))

omit ha in
lemma after_int {g : Work k → ℝ} (hg : Measurable g) (hn : ∀ v, 0 ≤ g v)
    (hu : Monotone g) (v : Work k) {f : ℝ → ℝ} (hi : Integrable f D.G)
    (hb : ∀ s, g (kw v (s,0)) ≤ f s) :
    Integrable (fun z => g (kw v z)) D.marks := by
  have hm : Measurable (fun z => kw v z) := kw_meas.comp (measurable_const.prodMk measurable_id)
  refine (hi.comp_fst (ν := gap)).mono' (hg.comp hm).aestronglyMeasurable
    (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hn _)]
  exact (hu (kw_nonpos v z.1 z.2)).trans (hb _)

omit ha in
lemma gap_int {g : Work k → ℝ} (_hg : Measurable g) (hn : ∀ v, 0 ≤ g v)
    (hu : Monotone g) (v : Work k) (s : ℝ) :
    Integrable (fun t => g (kw v (s,t))) gap :=
  bounded_int (hu.comp_antitone (kw_anti v s)).measurable (fun _ => hn _)
    (fun t => hu (kw_nonpos v s t))

end MGkQueue.CriticalShift
