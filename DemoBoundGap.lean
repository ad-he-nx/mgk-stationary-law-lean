module

public import GridPath
public import GapDrain

@[expose] public section

/-!
# An exponential-gap transform at a nonnegative argument

This elementary identity leads to sharp bounds in the deterministic
two-server example. The transform is bounded on nonnegative workloads.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace MGkQueue.DemoBound

def lap (c u : ℝ) := Real.exp (-(1+c)*u)

lemma lap_nn (c u : ℝ) : 0 ≤ lap c u := (Real.exp_pos _).le

lemma lap_le {c u : ℝ} (hc : -1 ≤ c) (hu : 0 ≤ u) : lap c u ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hu)

lemma lap_meas (c : ℝ) : Measurable (lap c) := by unfold lap; fun_prop

private lemma exp_path {u : ℝ} (hu : 0 ≤ u) (c : ℝ) :
    c * (∫ t in Ioc (0:ℝ) u, Real.exp (c*t-(1+c)*u)) =
      Real.exp (-u) - lap c u := by
  let f := fun t => Real.exp (c*t-(1+c)*u)
  have he (t : ℝ) : HasDerivAt f (c*f t) t := by
    have hh := ((((hasDerivAt_id' t).const_mul c).sub_const ((1+c)*u)).exp)
    simpa only [f, mul_one, mul_comm c (Real.exp _)] using! hh
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := u) (f := f) (f' := fun t => c*f t) (fun t _ => he t)
    ((show Continuous (fun t => c*f t) by unfold f; fun_prop).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le hu, integral_const_mul] at h
  simp only [f, show c*u-(1+c)*u = -u by ring, mul_zero, zero_sub] at h
  rw [lap, neg_mul]
  exact h

private lemma gap_lap_partial {u : ℝ} (hu : 0 ≤ u) (c : ℝ) :
    c * (∫ t in Iio u, lap c (max (u - size t) 0) ∂gap) =
      Real.exp (-u) - lap c u := by
  have hset : Iio u =ᵐ[gap] Ico (0:ℝ) u := by
    filter_upwards [Drain.nonneg_gap] with t ht
    exact (show t < u ↔ 0 ≤ t ∧ t < u from (and_iff_right ht).symm)
  rw [setIntegral_congr_set hset,
    setIntegral_congr_set (Ioo_ae_eq_Ico.symm.trans Ioo_ae_eq_Ioc)]
  change c * (∫ t in Ioc (0:ℝ) u, lap c (max (u - size t) 0)
     ∂volume.withDensity (exponentialPDF 1)) = _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    (f := exponentialPDF 1) (measurable_exponentialPDFReal 1).ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Ioc]
  refine Eq.trans ?_ (exp_path hu c)
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [exponentialPDF_of_nonneg ht.1.le, one_mul, one_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, size, max_eq_left ht.1.le,
    max_eq_left (sub_nonneg.mpr ht.2), lap, ← Real.exp_add]
  congr 1
  ring

lemma gap_lap {u c : ℝ} (hu : 0 ≤ u) (hc : -1 ≤ c) :
    c * (∫ t, lap c (max (u - size t) 0) ∂gap) =
      (1+c)*Real.exp (-u) - lap c u := by
  have hi : Integrable (fun t => lap c (max (u-size t) 0)) gap := by
    refine bounded_int (by unfold lap size; fun_prop) (fun _ => lap_nn _ _)
      (fun _ => lap_le hc (le_max_right _ _))
  have hr : (∫ t in Ici u, lap c (max (u - size t) 0) ∂gap) = Real.exp (-u) := by
    rw [← gap_ge hu, ← setIntegral_one_eq_measureReal]
    exact setIntegral_congr_fun measurableSet_Ici fun t ht => by
      have hh : u ≤ size t := (show u ≤ t from ht).trans (le_max_left _ _)
      simp [max_eq_right (sub_nonpos.mpr hh), lap]
  rw [← integral_add_compl measurableSet_Iio hi, compl_Iio, hr, mul_add, gap_lap_partial hu]
  ring

def score (c x : ℝ) := c * lap c x + (1+c) * above 0 x

lemma gap_score {u c : ℝ} (hu : 0 ≤ u) (hc : -1 ≤ c) :
    (∫ t, score c (max (u - size t) 0) ∂gap) = (1+c) - lap c u := by
  have hi : Integrable (fun t => lap c (max (u-size t) 0)) gap :=
    bounded_int (by unfold lap size; fun_prop) (fun _ => lap_nn _ _)
      (fun _ => lap_le hc (le_max_right _ _))
  have hj : Integrable (fun t => above 0 (max (u-size t) 0)) gap :=
    bounded_int ((above_meas 0).comp (by unfold size; fun_prop))
      (fun _ => above_nn _ _) (fun _ => above_le _ _)
  unfold score
  rw [integral_add (hi.const_mul _) (hj.const_mul _), integral_const_mul, integral_const_mul,
    gap_lap hu hc, Grid.smooth_gap le_rfl, Grid.smooth, excess, sub_zero, max_eq_left hu]
  ring

end MGkQueue.DemoBound
