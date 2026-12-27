module

public import DemoBoundFormula

@[expose] public section

/-!
# The complete Laplace transform for M/D/2

The two-coordinate equation has an apparent singularity at the positive
kernel root. Continuity of the bounded transform and a difference quotient
give its value there, without differentiating an expectation.
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace MGkQueue.DemoBound

/-- Laplace transform at t = λx with normalized service s and delay probability p. -/
def laplace (s p x : ℝ) : ℝ :=
  if x = 0 then 1
  else if (x-1)^2 = Real.exp (-x*s) then
    x*(1-p)/(2*(x-1) + s*(x-1)^2)
  else x*((x-1)*(1-p) - (1-s+p)) / ((x-1)^2 - Real.exp (-x*s))

private lemma root_positive {s c : ℝ} (hs : s < 2) (hc : -1 < c)
    (he : c^2 = Real.exp (-(1+c)*s)) : 0 < c := by
  by_contra! h
  have ht := Real.add_one_le_exp (-(1+c)*s/2)
  have hl : -c < Real.exp (-(1+c)*s/2) := by
    linarith only [ht, mul_pos (show 0 < 1+c by linarith) (sub_pos.mpr hs)]
  have hh : c^2 < Real.exp (-(1+c)*s/2)^2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonpos h, abs_of_pos (Real.exp_pos _)]; exact hl)
  rw [sq (Real.exp _), ← Real.exp_add, add_halves] at hh
  exact he.not_lt hh

section Model
variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (M : Model 1 X) (D : Input) {s : ℝ} (hD : Constant D s)

include hD

private lemma lap_continuous {c : ℝ} (hc : -1 < c) :
    ContinuousAt (fun y => ∫ v, lap y (M.W v) ∂M.stationary D) c := by
  letI := M.stationary_prob D (stable D hD)
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact .of_forall fun y => ((lap_meas y).comp M.W_meas).aestronglyMeasurable
  · filter_upwards [lt_mem_nhds hc] with y hy
    refine .of_forall fun v => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (lap_nn _ _)]
    exact lap_le hy.le (M.W_nn v)
  · exact integrable_const _
  · refine .of_forall fun v => ?_
    exact (show Continuous (fun y => lap y (M.W v)) by unfold lap; fun_prop).continuousAt

private lemma lap_at_root {c : ℝ} (hc : 0 < c)
    (he : c^2 = Real.exp (-(1+c)*s)) :
    (∫ v, lap c (M.W v) ∂M.stationary D) =
      (1+c)*(1-M.waitTail (M.stationary D) 0)/(2*c + s*c^2) := by
  let p := M.waitTail (M.stationary D) 0
  let L (y : ℝ) := ∫ v, lap y (M.W v) ∂M.stationary D
  let B (y : ℝ) := y^2 - Real.exp (-(1+y)*s)
  have hc' : -1 < c := by linarith only [hc]
  have h₀ : B c = 0 := sub_eq_zero.mpr he
  have h₁ : c*(1-p) = 1-s+p := by
    have hh : (1+c) * (c*(1-p) - (1-s+p)) = B c * L c := transform M D hD hc'.le
    rw [h₀,zero_mul] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by positivity))
  have hd : HasDerivAt B (2*c+s*c^2) c := by
    have hh := ((hasDerivAt_id' c).pow 2).sub
      ((((hasDerivAt_id' c).const_add 1).neg.mul_const s).exp)
    convert! hh using 1
    rw [he]
    norm_num
    ring
  have ht : Tendsto (fun y => slope B c y * L y) (𝓝[≠] c) (𝓝 ((2*c+s*c^2) * L c)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mul
      (tendsto_nhdsWithin_of_tendsto_nhds (lap_continuous M D hD hc'))
  have hu : Tendsto (fun y => slope B c y * L y) (𝓝[≠] c) (𝓝 ((1+c)*(1-p))) := by
    refine Tendsto.congr' ?_ (tendsto_nhdsWithin_of_tendsto_nhds
      (show ContinuousAt (fun y => (1+y)*(1-p)) c by fun_prop))
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hc')] with y hy hy'
    have hne : y - c ≠ 0 := sub_ne_zero.mpr hy
    have hi : (1+y) * (y*(1-p) - (1-s+p)) = B y * L y := transform M D hD hy'.le
    rw [slope_def_field, h₀, sub_zero, div_mul_eq_mul_div, ← hi, ← h₁, eq_div_iff hne]
    ring
  have hs := hD.nonnegative
  rw [eq_div_iff (by positivity), mul_comm]
  exact tendsto_nhds_unique ht hu

theorem laplace_eq {c : ℝ} (hc : -1 ≤ c) :
    (∫ v, lap c (M.W v) ∂M.stationary D) =
      laplace s (M.waitTail (M.stationary D) 0) (1+c) := by
  letI := M.stationary_prob D (stable D hD)
  unfold laplace
  rw [add_sub_cancel_left]
  rcases hc.eq_or_lt with rfl|hlt
  · simp only [lap, add_neg_cancel, neg_zero, zero_mul, Real.exp_zero, avg_const, if_true]
  rw [if_neg (by linarith only [hlt])]
  split_ifs with he
  · exact lap_at_root M D hD (root_positive hD.subcritical hlt he) he
  · rw [eq_div_iff (sub_ne_zero.mpr he), mul_comm]
    exact (transform M D hD hlt.le).symm

end Model

/-- All nonnegative physical Laplace arguments, including both removable singularities.
The scalar probability used here is evaluated in `md2_formula`. -/
theorem md2_laplace (A : Data) {b : ℝ} (hG : A.G = Measure.dirac b)
    (hs : A.rate * b < 2) {t : ℝ} (ht : 0 ≤ t) :
    (∫ v, Real.exp (-t * wait A v) ∂A.stationaryFCFS 2) =
      laplace (A.rate * b) (A.strictTail 2 0) (t/A.rate) := by
  have hc : -1 ≤ t/A.rate - 1 := by linarith only [div_nonneg ht A.positive.le]
  have h := laplace_eq (fcfs 1) A.input (scaled A hG hs) hc
  rw [delay_units, add_sub_cancel] at h
  refine Eq.trans ?_ h
  refine integral_congr_ae (.of_forall fun v => ?_)
  dsimp only
  rw [lap, add_sub_cancel]
  congr 1
  change -t * ((fcfs 1).W v / A.rate) = -(t / A.rate) * (fcfs 1).W v
  ring

/-- The probability, the finite mean and the complete waiting-time transform
are specified by the physical input alone through a single positive root. -/
theorem md2_stationary_wait (A : Data) {b : ℝ} (hG : A.G = Measure.dirac b)
    (hs : A.rate * b < 2) :
    let s := A.rate * b
    ∃! c : ℝ, 0 < c ∧ c^2 = Real.exp (-(1+c)*s) ∧
      A.strictTail 2 0 = (c+s-1)/(1+c) ∧
      A.expectedWait (A.stationaryFCFS 2) ≠ ⊤ ∧
      (A.expectedWait (A.stationaryFCFS 2)).toReal =
        (s^2/2 - (c+s-1)/(1+c)) / ((2-s)*A.rate) ∧
      ∀ t : ℝ, 0 ≤ t →
        Integrable (fun v => Real.exp (-t * wait A v)) (A.stationaryFCFS 2) ∧
        (∫ v, Real.exp (-t * wait A v) ∂A.stationaryFCFS 2) =
          laplace s ((c+s-1)/(1+c)) (t/A.rate) := by
  obtain ⟨c,⟨hc,he,hp,hf,hm⟩,hu⟩ := md2_formula A hG hs
  refine ⟨c, ⟨hc,he,hp,hf,hm,?_⟩, ?_⟩
  swap
  · rintro d ⟨hd,hde,hdp,hdf,hdm,_⟩
    exact hu d ⟨hd,hde,hdp,hdf,hdm⟩
  letI : IsProbabilityMeasure (A.stationaryFCFS 2) :=
    (fcfs 1).stationary_prob A.input (stable A.input (scaled A hG hs))
  intro t ht
  refine ⟨?_, by rw [← hp]; exact md2_laplace A hG hs ht⟩
  refine bounded_int (c := 1) (measurable_const.mul (wait_meas A)).exp
    (fun _ => (Real.exp_pos _).le) ?_
  intro v
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
    (div_nonneg ((fcfs 1).W_nn v) A.positive.le))

end MGkQueue.DemoBound
