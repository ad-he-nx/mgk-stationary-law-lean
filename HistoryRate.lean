module

public import MGkQueue

@[expose] public section

/-!
# Finite-history errors for the stationary queue

The empty-start law and the stationary law both dominate the positive
approximation of `MGkQueue.Model.nu`. Averaging a renewal identity gives
an explicit bound on its missing mass, without a second-moment assumption.
All errors below use the convention sup over events for total variation.

The internal index `k` means that there are `k + 1` servers. All clocks
are in units of mean interarrival time.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue

/-- Enlarge a triangular sum of nonnegative terms to a square. -/
private lemma triangular_sum_le (f g : ℕ → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (n : ℕ) :
    (∑ l ∈ Finset.range (n+1), ∑ i ∈ Finset.range (l+1), f (l-i) * g i) ≤
      (∑ j ∈ Finset.range (n+1), f j) * ∑ i ∈ Finset.range (n+1), g i := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    have split (l : ℕ) :
        (∑ i ∈ Finset.range (l+1), f (l-i) * g i) =
          (∑ i ∈ Finset.range l, f (l-(i+1)) * g (i+1)) + f l * g 0 := by
      rw [Finset.sum_range_succ', Nat.sub_zero]
    simp_rw [split]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_range_succ',
      Finset.sum_range_succ' g, mul_add]
    simp only [Nat.succ_sub_succ_eq_sub, Finset.range_zero, Finset.sum_empty, add_zero]
    refine add_le_add ((ih (fun i => g (i+1)) (fun i => hg (i+1))).trans ?_) le_rfl
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => hg (i+1))
    rw [Finset.sum_range_succ f (n+1)]
    exact le_add_of_nonneg_right (hf _)

section Mass
variable {k : ℕ} {X : Type*} [MeasurableSpace X]

/-- At most the missing mass remains on any event. -/
private lemma common_residual {μ ν : Measure X} [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    (h : ν ≤ μ) (H : Set X) :
    μ.real H - ν.real H ≤ (1 - ν univ).toReal := by
  have he : μ.real H = (μ - ν).real H + ν.real H := by
    rw [← measureReal_add_apply, Measure.sub_add_cancel_of_le h]
  rw [he, add_sub_cancel_right]
  have hb := measure_mono (μ := μ - ν) (subset_univ H)
  rw [Measure.sub_apply MeasurableSet.univ h, measure_univ] at hb
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) hb

namespace Model
variable (M : Model k X) (D : Input) [MeasurableSingletonClass X]

/-- Both laws dominate the same subprobability, even on the enriched state. -/
theorem nu_le_law (hs : D.load < capacity k) (n : ℕ) :
    M.nu D n ≤ M.law D n := by
  intro H
  rw [M.nu_apply D, M.renewal D, sum_apply, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal ((M.L_le_p D hs n).trans (M.p_le_e D _))) (zero_le)

theorem tv_le_R (hs : D.load < capacity k) (n : ℕ) (H : Set X) :
    |(M.law D n).real H - (M.stationary D).real H| ≤ (M.R D n).toReal := by
  haveI := M.stationary_prob D hs
  haveI := M.nu_finite D hs n
  have hl := M.nu_le_law D hs n
  have hp := M.nu_le D hs n
  have hl' : (M.nu D n).real H ≤ (M.law D n).real H :=
    ENNReal.toReal_mono (measure_ne_top _ _) (hl H)
  have hp' : (M.nu D n).real H ≤ (M.stationary D).real H :=
    ENNReal.toReal_mono (measure_ne_top _ _) (hp H)
  unfold R
  apply abs_le.mpr
  constructor
  · linarith [common_residual hp H]
  · linarith [common_residual hl H]

private lemma q_ne_top (hs : D.load < capacity k) (i : ℕ) :
    M.Q D i univ ≠ ⊤ := by
  refine ne_top_of_le_ne_top (M.cycle_finite D hs) ?_
  rw [cycle, Measure.sum_apply_of_countable]
  exact ENNReal.le_tsum (f := fun j => M.Q D j univ) i

private lemma renewal_mass (hs : D.load < capacity k) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), M.e D (n-i) * (M.Q D i).real univ) = 1 := by
  have he : M.law D n univ = 1 := measure_univ
  rw [M.renewal D n, sum_apply] at he
  simp only [Measure.smul_apply, smul_eq_mul] at he
  have ht := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_sum (fun i _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (M.q_ne_top D hs i))] at ht
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (M.e_nn D _),
    ENNReal.toReal_one, Measure.real] using ht

private lemma q_partial (hs : D.load < capacity k) (n : ℕ) :
    M.p D * (∑ i ∈ Finset.range (n+1), (M.Q D i).real univ) ≤ 1 := by
  rw [← M.renewal_mass D hs n, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (M.p_le_e D _) ENNReal.toReal_nonneg

/-- The increasing sequence e + b bounds the coefficient deficit at every
earlier epoch, giving the same constant for R as for total variation. -/
private lemma missing_convolution (hs : D.load < capacity k) (n : ℕ) :
    (M.R D n).toReal ≤ ∑ i ∈ Finset.range (n+1),
      (D.load - M.b D 0 (n-i)) * (M.Q D i).real univ := by
  haveI := M.stationary_prob D hs
  have hν : M.nu D n univ ≤ 1 := (M.nu_le D hs n univ).trans (le_of_eq measure_univ)
  have hL : 0 ≤ M.L D n := le_max_right _ _
  rw [R, ENNReal.toReal_sub_of_le hν ENNReal.one_ne_top, ENNReal.toReal_one,
      M.nu_apply, ENNReal.toReal_mul, ENNReal.toReal_ofReal hL,
      ENNReal.toReal_sum (fun i _ => M.q_ne_top D hs i), ← M.renewal_mass D hs n,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  unfold Measure.real
  rw [← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
  have he : M.e D (n-i) + M.b D 0 (n-i) ≤ M.e D n + M.b D 0 n :=
    M.eb_up D (Nat.sub_le n i)
  have hl : M.e D n + M.b D 0 n - D.load ≤ M.L D n := le_max_left _ _
  linarith

omit [MeasurableSingletonClass X] in
lemma total_deficit (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), (D.load - M.b D 0 i)) = D.load + M.f D 0 n := by
  induction n with
  | zero => simp [M.f_zero D le_rfl, M.b_zero D le_rfl]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    linarith [M.balance D n]

/-- The original series has missing mass at most (a + sₙ) / ((n+1)p). -/
theorem series_rate (hs : D.load < capacity k) (n : ℕ) :
    (M.R D n).toReal ≤ (D.load + M.f D 0 n) / (((n : ℝ) + 1) * M.p D) := by
  have hp := M.p_pos D hs
  have hNN (j : ℕ) : 0 ≤ D.load - M.b D 0 j := sub_nonneg.mpr (M.b_load D j)
  have hsum : ((n : ℝ) + 1) * (M.R D n).toReal ≤
      (D.load + M.f D 0 n) * ∑ i ∈ Finset.range (n+1), (M.Q D i).real univ := by
    calc
      _ = ∑ _ ∈ Finset.range (n+1), (M.R D n).toReal := by simp
      _ ≤ ∑ l ∈ Finset.range (n+1), (M.R D l).toReal := by
        apply Finset.sum_le_sum
        intro l hl
        exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
          (M.error_down D (Nat.le_of_lt_succ (Finset.mem_range.mp hl)))
      _ ≤ _ := by
        rw [← M.total_deficit D n]
        exact (Finset.sum_le_sum (fun l _ => M.missing_convolution D hs l)).trans
          (triangular_sum_le _ (fun i => (M.Q D i).real univ) hNN
            (fun _ => ENNReal.toReal_nonneg) n)
  have ha : 0 ≤ D.load + M.f D 0 n := by
    rw [← M.total_deficit D n]
    exact Finset.sum_nonneg (fun j _ => hNN j)
  apply (le_div_iff₀ (by positivity : 0 < ((n : ℝ) + 1) * M.p D)).mpr
  linarith only [mul_le_mul_of_nonneg_left hsum hp.le,
    mul_le_mul_of_nonneg_left (M.q_partial D hs n) ha]

theorem tv_history (hs : D.load < capacity k) (n : ℕ) (H : Set X) :
    |(M.law D n).real H - (M.stationary D).real H| ≤
      (D.load + M.f D 0 n) / (((n : ℝ) + 1) * M.p D) :=
  (M.tv_le_R D hs n H).trans (M.series_rate D hs n)

end Model
end Mass

section Truncation
namespace Input
variable (D : Input)

/-- The input with each service mark clipped above at R. -/
def clip (R : ℝ) : Input where
  G := D.G.map (fun s => min s R)
  prob := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  finiteMean := by
    have hm : Measurable size := by unfold size; fun_prop
    rw [integrable_map_measure hm.aestronglyMeasurable (by fun_prop)]
    refine D.finiteMean.mono' (by unfold size; fun_prop) (.of_forall fun s => ?_)
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (size_nn _)]
    exact max_le_max (min_le_left _ _) le_rfl

lemma size_clip {R : ℝ} (hR : 0 ≤ R) (s : ℝ) :
    size (min s R) = min (size s) R := by
  unfold size
  rw [max_min_distrib_right, max_eq_left hR]

lemma clip_marks (R : ℝ) : (D.clip R).marks =
    D.marks.map (Prod.map (fun s => min s R) id) := by
  have hm : Measurable (fun s => min s R) := by fun_prop
  rw [marks, marks, ← Measure.map_prod_map _ _ hm measurable_id, Measure.map_id]
  rfl

lemma tail_nn (R : ℝ) : 0 ≤ D.tail R := integral_nonneg fun _ => excess_nn _ _

lemma clip_load {R : ℝ} (hR : 0 ≤ R) : (D.clip R).load = D.load - D.tail R := by
  have hm : Measurable size := by unfold size; fun_prop
  change (∫ s, size s ∂D.G.map (fun s => min s R)) = _
  rw [integral_map (by fun_prop) hm.aestronglyMeasurable, load, tail,
    ← integral_sub D.finiteMean (D.tail_int hR)]
  apply integral_congr_ae
  refine .of_forall fun s => ?_
  dsimp only
  rw [size_clip hR]
  unfold excess
  rcases le_total (size s) R with h|h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_zero]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
    ring

/-- Bounded service second moment. -/
def clippedSecond (R : ℝ) : ℝ := ∫ s, min (size s) R ^ 2 ∂D.G

lemma clippedSecond_nn (R : ℝ) : 0 ≤ D.clippedSecond R :=
  integral_nonneg fun _ => sq_nonneg _

lemma clip_halfSecond {R : ℝ} (hR : 0 ≤ R) :
    (D.clip R).halfSecond = ENNReal.ofReal (D.clippedSecond R / 2) := by
  have hi : Integrable (fun s => min (size s) R ^ 2 / 2) D.G := by
    refine bounded_int (by unfold size; fun_prop) (fun s => by positivity) (c := R^2 / 2) ?_
    intro s
    have hz := le_min (size_nn s) hR
    gcongr
    exact min_le_right _ _
  have hm : Measurable (fun s => ENNReal.ofReal (size s ^ 2 / 2)) := by
    unfold size
    fun_prop
  change (∫⁻ s, ENNReal.ofReal (size s ^ 2 / 2) ∂D.G.map (fun s => min s R)) = _
  rw [lintegral_map hm (by fun_prop), clippedSecond, ← integral_div,
    ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => by positivity)]
  simp_rw [size_clip hR]

/-- Kₙ(R) from the finite-history work estimate. -/
def historyWork (k : ℕ) (R : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * D.tail R + D.clippedSecond R / (2 * (1 - D.load / capacity k))

/-- Uniform error for a history of n arrivals. Here p₀ is a certified
positive lower bound on the empty probability. -/
def historyError (k : ℕ) (p₀ : ℝ) (n : ℕ) : ℝ :=
  (D.load + D.historyWork k n n) / (((n : ℝ) + 1) * p₀)

end Input

variable {k : ℕ} {X : Type*} [MeasurableSpace X]

/-- Clipping the inserted service preserves the order after sorting. -/
private lemma kw_clip_le (v : Work k) (s t R : ℝ) :
    kw v (min s R,t) ≤ kw v (s,t) := by
  change ranked (fun i => max (post v (min s R) i - size t) 0) ≤
    ranked (fun i => max (post v s i - size t) 0)
  apply ranked_mono
  intro i
  apply max_le_max _ le_rfl
  apply sub_le_sub _ le_rfl
  unfold post
  apply add_le_add le_rfl
  by_cases h : i = 0
  · simp only [if_pos h]
    exact max_le_max (min_le_left _ _) le_rfl
  · simp only [if_neg h, le_refl]

namespace Model
variable (M : Model k X) (D : Input)

/-- Comparison in workload order for the two laws driven by common
interarrivals and service marks. Extra state coordinates may be unordered. -/
theorem order_clip (R : ℝ) (n : ℕ) :
    ∀ g : X → ℝ≥0∞, Measurable g →
      (∀ x y, M.work x ≤ M.work y → g x ≤ g y) →
      (∫⁻ x, g x ∂M.law (D.clip R) n) ≤ ∫⁻ x, g x ∂M.law D n := by
  induction n with
  | zero =>
    intro g _ _
    rw [law, law]
  | succ n ih =>
    intro g hg hm
    rw [law, law, Measure.lintegral_bind (M.kernel (D.clip R)).aemeasurable hg.aemeasurable,
      Measure.lintegral_bind (M.kernel D).aemeasurable hg.aemeasurable]
    apply le_trans _ (ih _ hg.lintegral_kernel ?_)
    · refine lintegral_mono fun x => ?_
      change (∫⁻ y, g y ∂(D.clip R).marks.map (M.update x)) ≤
        ∫⁻ y, g y ∂D.marks.map (M.update x)
      have hgm : Measurable (fun z => g (M.update x z)) := hg.comp (M.section_meas x)
      rw [lintegral_map hg (M.section_meas x), lintegral_map hg (M.section_meas x),
        D.clip_marks, lintegral_map hgm (by fun_prop)]
      exact lintegral_mono fun z =>
        hm _ _ (by rw [M.project, M.project]; exact kw_clip_le _ z.1 z.2 R)
    · intro x y h
      change (∫⁻ v, g v ∂D.marks.map (M.update x)) ≤ ∫⁻ v, g v ∂D.marks.map (M.update y)
      rw [lintegral_map hg (M.section_meas x), lintegral_map hg (M.section_meas y)]
      exact lintegral_mono fun z => hm _ _ (by rw [M.project, M.project]; exact kw_mono z h)

lemma b_clip_le (R x : ℝ) (n : ℕ) : M.b (D.clip R) x n ≤ M.b D x n := by
  apply (ENNReal.ofReal_le_ofReal_iff (M.b_nn D x n)).mp
  unfold b
  rw [ofReal_integral_eq_lintegral_ofReal (M.B_int x _) (.of_forall (M.B_nn x)),
    ofReal_integral_eq_lintegral_ofReal (M.B_int x _) (.of_forall (M.B_nn x))]
  exact M.order_clip D R n _ (M.B_meas x).ennreal_ofReal
    (fun v w h => ENNReal.ofReal_le_ofReal (M.B_mono x v w h))

/-- Subtract the work balances of the two queues. Clipping can only
reduce the busy-server term, so the loss is bounded by the removed work. -/
lemma work_clip_le {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    M.f D 0 n ≤ (n : ℝ) * D.tail R + M.f (D.clip R) 0 n := by
  induction n with
  | zero => simp [M.f_zero D le_rfl, M.f_zero (D.clip R) le_rfl]
  | succ n ih =>
    have hb := M.balance (D.clip R) n
    rw [D.clip_load hR] at hb
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith [M.balance D n, M.b_clip_le D R 0 (n+1)]

end Model
end Truncation

section Work
variable {k : ℕ} {X : Type*} [MeasurableSpace X]

namespace Model
variable (M : Model k X) (D : Input)

lemma total_spread (v : X) : M.F 0 v = capacity k * M.W v + M.spread v := by
  have he (i : Fin (k+1)) : excess 0 ((M.work v).val i) = (M.work v).val i := by
    rw [excess, sub_zero, max_eq_left ((M.work v).2.2 i)]
  simp only [F, he, spread, Finset.sum_sub_distrib, cap_sum]
  ring

variable [MeasurableSingletonClass X]

/-- Every empty-start history is below the stationary law in workload order.
This comparison applies to unbounded, nonnegative increasing functions. -/
theorem order_stationary (hs : D.load < capacity k) (n : ℕ) :
    ∀ g : X → ℝ≥0∞, Measurable g →
      (∀ x y, M.work x ≤ M.work y → g x ≤ g y) →
      (∫⁻ x, g x ∂M.law D n) ≤ ∫⁻ x, g x ∂M.stationary D := by
  induction n with
  | zero =>
    intro g hg hm
    haveI := M.stationary_prob D hs
    rw [law, lintegral_dirac' _ hg]
    have hb (x : X) : g M.empty ≤ g x := hm _ _ (by
      rw [(M.reset _).2 rfl]; exact idle_le _)
    simpa using! (lintegral_mono (μ := M.stationary D)
      (f := fun _ => g M.empty) (g := g) hb)
  | succ n ih =>
    intro g hg hm
    rw [law, ← M.stationary_invariant D hs,
      Measure.lintegral_bind (M.kernel D).aemeasurable hg.aemeasurable,
      Measure.lintegral_bind (M.kernel D).aemeasurable hg.aemeasurable]
    apply ih _ hg.lintegral_kernel
    intro x y h
    change (∫⁻ a, g a ∂D.marks.map (M.update x)) ≤ ∫⁻ a, g a ∂D.marks.map (M.update y)
    rw [lintegral_map hg (M.section_meas x), lintegral_map hg (M.section_meas y)]
    exact lintegral_mono fun z => hm _ _ (by rw [M.project, M.project]; exact kw_mono z h)

/-- Apply the stationary first-moment identity above a finite history.
The parameter a can be any upper bound on the offered load below capacity. -/
lemma work_halfSecond {a : ℝ} (ha : D.load ≤ a) (hs : a < capacity k) (n : ℕ) :
    ENNReal.ofReal ((1 - a / capacity k) * M.f D 0 n) ≤ D.halfSecond := by
  have hd := ha.trans_lt hs
  have hρ := div_nonneg (D.load_nn.trans ha) (cap_pos k).le
  have hc : 0 ≤ 1 - a / capacity k := sub_nonneg.mpr ((div_lt_one (cap_pos k)).mpr hs).le
  have hb (v : X) : (1 - a / capacity k) * M.F 0 v ≤
      (capacity k - D.load) * M.W v + M.spread v := by
    rw [M.total_spread v]
    have he : (1 - a / capacity k) * capacity k = capacity k - a := by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ (cap_pos k).ne']
    rw [mul_add, ← mul_assoc, he]
    exact add_le_add (mul_le_mul_of_nonneg_right (sub_le_sub_left ha _) (M.W_nn v))
      (mul_le_of_le_one_left (M.spread_nn v) (sub_le_self _ hρ))
  rw [ENNReal.ofReal_mul hc, f,
    ofReal_integral_eq_lintegral_ofReal (M.F_int D le_rfl n) (.of_forall (M.F_nn 0))]
  refine le_trans (mul_le_mul_of_nonneg_left (M.order_stationary D hd n _
    (M.F_meas 0).ennreal_ofReal (fun x y h => ENNReal.ofReal_le_ofReal (M.F_mono 0 x y h)))
    (zero_le)) ?_
  rw [← M.first_moment D hd, meanWait, meanSpread,
      ← lintegral_const_mul _ M.W_meas.ennreal_ofReal,
      ← lintegral_add_right _ M.spread_meas.ennreal_ofReal,
      ← lintegral_const_mul _ (M.F_meas 0).ennreal_ofReal]
  apply lintegral_mono
  intro v
  have hv := ENNReal.ofReal_le_ofReal (hb v)
  rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_add
    (mul_nonneg (sub_nonneg.mpr hd.le) (M.W_nn v)) (M.spread_nn v),
    ENNReal.ofReal_mul (sub_nonneg.mpr hd.le)] at hv
  exact hv

/-- Finite-history work estimate for a general finite-mean service law. -/
theorem work_explicit (hs : D.load < capacity k) {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    M.f D 0 n ≤ D.historyWork k R n := by
  have ha : (D.clip R).load ≤ D.load := by
    rw [D.clip_load hR]
    exact sub_le_self _ (D.tail_nn R)
  have hc := M.work_halfSecond (D.clip R) ha hs n
  rw [D.clip_halfSecond hR, ENNReal.ofReal_le_ofReal_iff
    (div_nonneg (D.clippedSecond_nn R) (by norm_num))] at hc
  refine (M.work_clip_le D hR n).trans (add_le_add le_rfl ?_)
  rw [← div_div]
  exact (le_div_iff₀ (sub_pos.mpr ((div_lt_one (cap_pos k)).mpr hs))).mpr
    (by rw [mul_comm]; exact hc)

/-- The positive series uses the same uniform input-only error bound as
the empty-start law. This statement includes the case n = 0. -/
theorem series_explicit (hs : D.load < capacity k) {p₀ : ℝ} (hp : 0 < p₀)
    (hp' : p₀ ≤ M.p D) (n : ℕ) :
    (M.R D n).toReal ≤ D.historyError k p₀ n := by
  have hw := M.work_explicit D hs (Nat.cast_nonneg n) n
  have hw' : 0 ≤ M.f D 0 n := integral_nonneg (M.F_nn 0)
  refine (M.series_rate D hs n).trans ?_
  exact div_le_div₀ (add_nonneg D.load_nn (hw'.trans hw)) (add_le_add le_rfl hw)
    (by positivity) (mul_le_mul_of_nonneg_left hp' (by positivity))

theorem tv_explicit (hs : D.load < capacity k) {p₀ : ℝ} (hp : 0 < p₀)
    (hp' : p₀ ≤ M.p D) (n : ℕ) (H : Set X) :
    |(M.law D n).real H - (M.stationary D).real H| ≤ D.historyError k p₀ n :=
  (M.tv_le_R D hs n H).trans (M.series_explicit D hs hp hp' n)

end Model
end Work

section Convergence
namespace Input
variable (D : Input)

lemma tail_nat_limit :
    Tendsto (fun n : ℕ => D.tail n) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact .of_forall (fun n => hb.trans_le (D.tail_nn n))
  · intro b hb
    obtain ⟨r, hr, h⟩ := D.small_tail hb
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)]
      with n hn
    refine lt_of_le_of_lt ?_ h
    apply integral_mono (D.tail_int (Nat.cast_nonneg n)) (D.tail_int hr)
    exact fun s => max_le_max (sub_le_sub_left hn _) le_rfl

private lemma nat_add_one_atTop :
    Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

/-- Only the first moment is needed. The square divided by n+1 is
dominated by the service mark and tends pointwise to zero. -/
lemma clippedSecond_div_limit :
    Tendsto (fun n : ℕ => D.clippedSecond n / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  let f := fun (n : ℕ) (s : ℝ) => min (size s) n ^ 2 / ((n : ℝ) + 1)
  have hm (n : ℕ) : AEStronglyMeasurable (f n) D.G := by unfold f size; fun_prop
  have hb (n : ℕ) (s : ℝ) : ‖f n s‖ ≤ size s := by
    have hz := le_min (size_nn s) (Nat.cast_nonneg n)
    unfold f
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
    rw [pow_two]
    exact mul_le_mul (min_le_left _ _)
      ((min_le_right _ _).trans (le_add_of_nonneg_right zero_le_one)) hz (size_nn s)
  have ht (s : ℝ) : Tendsto (fun n : ℕ => f n s) atTop (𝓝 0) := by
    apply ((tendsto_const_nhds (x := size s ^ 2)).div_atTop nat_add_one_atTop).congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (size s))]
      with n hn
    simp only [f, min_eq_left hn]
  have h := tendsto_integral_of_dominated_convergence (μ := D.G) (F := f)
    (f := fun _ => 0) size hm D.finiteMean (fun n => .of_forall (hb n)) (.of_forall ht)
  simpa only [f, integral_div, integral_zero, clippedSecond] using! h

/-- The explicit bound tends to zero for every fixed positive lower bound
on p. Its convergence only uses the service law. -/
theorem historyError_limit (k : ℕ) (p₀ : ℝ) :
    Tendsto (D.historyError k p₀) atTop (𝓝 0) := by
  have hl := (tendsto_const_nhds (x := D.load)).div_atTop nat_add_one_atTop
  have h₁ := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop nat_add_one_atTop
  have hr := ((tendsto_const_nhds (x := (1 : ℝ))).sub h₁).mul D.tail_nat_limit
  have hc := D.clippedSecond_div_limit.div_const (2 * (1 - D.load / capacity k))
  have h := (hl.add (hr.add hc)).div_const p₀
  simp only [mul_zero, add_zero, zero_div] at h
  apply h.congr
  intro n
  have he : (1 : ℝ) - 1 / ((n : ℝ) + 1) = n / ((n : ℝ) + 1) := by
    field_simp
    ring
  dsimp only [historyError, historyWork]
  rw [he, ← div_div _ ((n : ℝ) + 1) p₀]
  ring

end Input
end Convergence

section Empty
namespace Input
variable (D : Input)

/-- A bound for the expected number of servers above level q h
at every finite history length. -/
def levelBound (k q : ℕ) (h : ℝ) : ℝ :=
  D.tail h / (1 - D.load / capacity k) + D.load * (D.load / capacity k) ^ q

lemma levelBound_nn {k : ℕ} (hs : D.load < capacity k) (q : ℕ) (h : ℝ) :
    0 ≤ D.levelBound k q h :=
  add_nonneg (div_nonneg (D.tail_nn _) (sub_nonneg.mpr ((div_lt_one (cap_pos k)).mpr hs).le))
    (mul_nonneg D.load_nn (pow_nonneg (div_nonneg D.load_nn (cap_pos k).le) q))

lemma levelBound_succ {k : ℕ} (hs : D.load < capacity k) (q : ℕ) (h : ℝ) :
    D.levelBound k (q+1) h = D.load / capacity k * D.levelBound k q h + D.tail h := by
  have hc := sub_pos.mpr ((div_lt_one (cap_pos k)).mpr hs)
  unfold levelBound
  rw [pow_succ]
  linarith only [div_mul_cancel₀ (D.tail h) hc.ne']

/-- Natural levels already suffice, so both search parameters can be
chosen by enumerating pairs of natural numbers. -/
theorem levelBound_nat (k : ℕ) (hs : D.load < capacity k) :
    ∃ (q h : ℕ), D.levelBound k q h < 1 / 2 := by
  have hh := D.tail_nat_limit.div_const (1 - D.load / capacity k)
  have hρ := div_nonneg D.load_nn (cap_pos k).le
  have hr := tendsto_pow_atTop_nhds_zero_of_lt_one hρ ((div_lt_one (cap_pos k)).mpr hs)
  have ht := hh.add (hr.const_mul D.load)
  rw [zero_div, mul_zero, add_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  exact ⟨n, n, hn⟩

theorem levelBound_exists (k : ℕ) (hs : D.load < capacity k) :
    ∃ (q : ℕ) (h : ℝ), 0 ≤ h ∧ D.levelBound k q h < 1 / 2 := by
  obtain ⟨q, h, hh⟩ := D.levelBound_nat k hs
  exact ⟨q, h, Nat.cast_nonneg h, hh⟩

end Input

namespace Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X) (D : Input)

lemma b_levelBound (hs : D.load < capacity k) (q : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    ∀ n, M.b D ((q : ℝ) * h) n ≤ D.levelBound k q h := by
  induction q with
  | zero =>
    intro n
    rw [Nat.cast_zero, zero_mul, Input.levelBound, pow_zero, mul_one]
    exact (M.b_load D n).trans (le_add_of_nonneg_left
      (div_nonneg (D.tail_nn h) (sub_nonneg.mpr ((div_lt_one (cap_pos k)).mpr hs).le)))
  | succ q ih =>
    have hq := mul_nonneg (Nat.cast_nonneg q) hh
    rintro (_|n)
    · rw [M.b_zero D (mul_nonneg (Nat.cast_nonneg _) hh)]
      exact D.levelBound_nn hs _ _
    · rw [Nat.cast_succ, add_mul, one_mul, D.levelBound_succ hs]
      have hb := M.drift_le D hq hh n
      have hu := M.f_up D (add_nonneg hq hh) (Nat.le_succ n)
      linarith only [hb, hu, mul_le_mul_of_nonneg_left (ih n)
        (div_nonneg D.load_nn (cap_pos k).le)]

variable [MeasurableSingletonClass X]

/-- A strictly positive lower bound that uses only the input data. -/
theorem p_explicit (hs : D.load < capacity k) (q : ℕ) {h : ℝ} (hh : 0 ≤ h)
    (hb : D.levelBound k q h ≤ 1 / 2) :
    (1 / 2) / Real.exp ((q : ℝ) * h) ≤ M.p D := by
  apply le_ciInf
  intro n
  apply le_trans _ (M.e_down D (Nat.le_succ n))
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  linarith only [M.lower_e D (mul_nonneg (Nat.cast_nonneg q) hh) n,
    (M.b_levelBound D hs q hh (n+1)).trans hb]

end Model
end Empty
