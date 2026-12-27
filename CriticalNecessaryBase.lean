module

public import Transfer
public import RankError
public import ScaleArea

@[expose] public section

/-!
# Stationary necessity at an integer load: prefix and rank estimates

Here `l` is the zero-based target rank and `i` its predecessor.
The critical subsystem has `l.val` servers. We add the workloads
through `i` before applying the cutoff to that sum. This is different
from separately capping the individual coordinates.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace MGkQueue.Critical
open Transfer
variable {k : ℕ} (i l : Fin (k+1)) {K : ℝ}

/-- The sum of the first `i.val+1` workloads. -/
def total (v : Work k) : ℝ := ∑ j ∈ Finset.Iic i, v.val j

def cut (K : ℝ) (v : Work k) := min (total i v) K

lemma total_nn (v : Work k) : 0 ≤ total i v :=
  Finset.sum_nonneg fun j _ => v.2.2 j

lemma total_mono : Monotone (total i) :=
  fun _ _ h => Finset.sum_le_sum fun j _ => h j

lemma cut_nn (hK : 0 ≤ K) (v : Work k) : 0 ≤ cut i K v := le_min (total_nn i v) hK

lemma cut_le (K : ℝ) (v : Work k) : cut i K v ≤ total i v := min_le_left _ _

lemma cut_mono (K : ℝ) : Monotone (cut i K) :=
  fun _ _ h => min_le_min (total_mono i h) le_rfl

lemma cap_mono (K : ℝ) : Monotone (cap l K) :=
  fun _ _ h => min_le_min (h l) le_rfl

lemma total_meas : Measurable (total i) :=
  Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp measurable_subtype_coe

lemma cut_meas (K : ℝ) : Measurable (cut i K) :=
  (total_meas i).min measurable_const

lemma cap_meas (K : ℝ) : Measurable (cap l K) :=
  ((measurable_pi_apply l).comp measurable_subtype_coe).min measurable_const

lemma minimum_le (v : Work k) : v.val 0 ≤ total i v :=
  Finset.single_le_sum (f := v.val) (fun j _ => v.2.2 j) (Finset.mem_Iic.mpr (Fin.zero_le i))

lemma after_insert (v : Work k) (s : ℝ) (j : Fin (k+1)) :
    (kw v (s,0)).val j = ranked (post v s) j := by
  rw [kw_rank_coord, size, max_self, sub_zero,
    max_eq_left ((v.2.2 _).trans (ranked_post_ge v s j))]

lemma insert_order (v : Work k) (s : ℝ) : v ≤ kw v (s,0) := by
  intro j
  rw [after_insert]
  exact ranked_post_ge v s j

lemma insert_total (hil : i.val + 1 = l.val) (v : Work k) (s : ℝ) :
    total i (kw v (s,0)) = total i v + (min (v.val 0 + size s) (v.val l) - v.val 0) := by
  have hi : i.val + 1 < k+1 := by omega
  unfold total
  simp_rw [after_insert]
  have h := ranked_post_prefix v s i id
  rw [replacement, dif_pos hi, show (⟨i.val+1,hi⟩ : Fin (k+1)) = l from Fin.ext hil] at h
  exact h

/-- If the sum of the smaller workloads is at most half the capped
next rank, the capped sum has room to absorb a mark up to that half. -/
theorem insert_cut (hil : i.val + 1 = l.val) (v : Work k) (s : ℝ)
    (h : total i v ≤ cap l K v/2) :
    total i v + min (size s) (cap l K v/2) ≤ cut i K (kw v (s,0)) := by
  have hmin := minimum_le i v
  have hle := min_le_right (size s) (cap l K v/2)
  have hz : cap l K v ≤ v.val l := min_le_left _ _
  apply le_min
  · rw [insert_total i l hil]
    apply add_le_add le_rfl
    apply le_sub_iff_add_le.mpr
    exact le_min (by linarith [min_le_left (size s) (cap l K v/2)]) (by linarith)
  · linarith [cap_le l K v]

/-! ## Workload changes on a subinterval of a draining path -/

lemma kw_anti (v : Work k) (s : ℝ) : Antitone (fun t => kw v (s,t)) := by
  intro u w huv j
  dsimp only
  rw [kw_rank_coord, kw_rank_coord]
  exact max_le_max (sub_le_sub le_rfl (max_le_max huv le_rfl)) le_rfl

lemma coord_sub (v : Work k) (s : ℝ) {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t)
    (j : Fin (k+1)) : (kw v (s,u)).val j - (kw v (s,t)).val j ≤ t-u := by
  rw [kw_rank_coord, kw_rank_coord, size, size, max_eq_left hu,
    max_eq_left (hu.trans hut), sub_le_iff_le_add]
  apply max_le
  · linarith [le_max_left (ranked (post v s) j - t) (0:ℝ)]
  · exact add_nonneg (sub_nonneg.mpr hut) (le_max_right _ _)

private lemma clip_sub {a b : ℝ} (h : b ≤ a) (K : ℝ) :
    min a K - min b K ≤ a - b := by
  rcases le_total b K with hb | hb
  · rw [min_eq_left hb]
    exact sub_le_sub (min_le_left _ _) le_rfl
  · rw [min_eq_right hb, min_eq_right (hb.trans h), sub_self]
    exact sub_nonneg.mpr h

lemma cap_sub (v : Work k) (s : ℝ) {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) :
    cap l K (kw v (s,u)) - cap l K (kw v (s,t)) ≤ t-u :=
  (clip_sub (kw_anti v s hut l) K).trans (coord_sub v s hu hut l)

lemma cut_sub (hil : i.val + 1 = l.val) (v : Work k) (s : ℝ)
    {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) :
    cut i K (kw v (s,u)) - cut i K (kw v (s,t)) ≤ (l.val:ℝ)*(t-u) := by
  apply (clip_sub (total_mono i (kw_anti v s hut)) K).trans
  unfold total
  rw [← Finset.sum_sub_distrib]
  have hh := Finset.sum_le_sum (s := Finset.Iic i) (fun j _ => coord_sub v s hu hut j)
  rwa [Finset.sum_const, nsmul_eq_mul, Fin.card_Iic, hil] at hh

end MGkQueue.Critical


namespace MGkQueue.Model
open Critical
variable {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X) (D : Input)
variable (i l : Fin (k+1)) {K : ℝ}

lemma critical_error_int (μ : Measure X) [IsFiniteMeasure μ] (hK : 0 ≤ K) :
    Integrable (fun v => M.transferZ l K v * D.tail (M.transferZ l K v / 2)) μ := by
  refine bounded_int ((M.transferZ_meas _ _).mul
    (D.rank_tail_continuous.measurable.comp ((M.transferZ_meas _ _).div_const 2)))
    (fun _ => mul_nonneg (Transfer.cap_nn _ hK _) (D.rank_tail_nn _))
    (c := K * D.load) (fun v => ?_)
  exact mul_le_mul (Transfer.cap_le _ _ _)
    (D.rank_tail_le (div_nonneg (Transfer.cap_nn _ hK _) (by norm_num)))
    (D.rank_tail_nn _) hK

lemma critical_phi_int (ha : 0 < D.load) (μ : Measure X) [IsFiniteMeasure μ] (hK : 0 ≤ K) :
    Integrable (fun v => D.phi (M.transferZ l K v)) μ :=
  bounded_int ((D.phi_continuous ha).measurable.comp (M.transferZ_meas l K))
    (fun _ => D.phi_nn ha (Transfer.cap_nn _ hK _))
    (c := D.phi K) (fun _ => (D.phi_strictMono ha).monotone (Transfer.cap_le _ _ _))

lemma critical_phi_iSup (ha : 0 < D.load) (μ : Measure X) :
    (∫⁻ v, ENNReal.ofReal (D.phi ((M.work v).val l)) ∂μ) =
      ⨆ K : ℕ, ∫⁻ v, ENNReal.ofReal (D.phi (M.transferZ l K v)) ∂μ := by
  let f (K : ℕ) (v : X) := ENNReal.ofReal (D.phi (M.transferZ l K v))
  have he (v : X) : ENNReal.ofReal (D.phi ((M.work v).val l)) = ⨆ K, f K v := by
    refine le_antisymm ?_ (iSup_le fun _ => ENNReal.ofReal_le_ofReal
      ((D.phi_strictMono ha).monotone (min_le_left _ _)))
    obtain ⟨K,hK⟩ := exists_nat_gt ((M.work v).val l)
    exact le_iSup_of_le K (by simp only [f, transferZ, Transfer.cap, min_eq_left hK.le, le_refl])
  have hm : ∀ K, Measurable (f K) := fun _ =>
    ((D.phi_continuous ha).measurable.comp (M.transferZ_meas _ _)).ennreal_ofReal
  have ha' : Monotone f := fun _ _ h _ =>
    ENNReal.ofReal_le_ofReal ((D.phi_strictMono ha).monotone
      (min_le_min le_rfl (Nat.cast_le.mpr h)))
  simp_rw [he]
  exact lintegral_iSup hm ha'

variable [MeasurableSingletonClass X]

lemma critical_total_int (hs : D.load < capacity k) (hil : i.val + 1 = l.val)
    (ha : D.load = (l.val:ℝ)) (hw : M.meanWait (M.stationary D) ≠ ⊤) :
    Integrable (fun v => total i (M.work v)) (M.stationary D) := by
  apply integrable_finsetSum
  intro j hj
  apply M.transfer_rank D hs j _ hw
  rw [ha, Nat.cast_lt]
  have hji : j.val ≤ i.val := show j ≤ i from Finset.mem_Iic.mp hj
  omega

lemma critical_error_finite (hs : D.load < capacity k) (hil : i.val + 1 = l.val)
    (ha : D.load = (l.val:ℝ)) (hw : M.meanWait (M.stationary D) ≠ ⊤) :
    M.rankError D l.val ≠ ⊤ := by
  have hai : (i.val:ℝ) < D.load := by rw [ha, Nat.cast_lt]; omega
  have h := M.rank_finite_of_meanWait D hs (Nat.le_of_lt_succ i.isLt) hai hw
  rw [show k+1-i.val = k+1-l.val+1 by omega] at h
  exact M.rank_error_finite D hs (Nat.le_of_lt_succ l.isLt) h hw

end MGkQueue.Model

