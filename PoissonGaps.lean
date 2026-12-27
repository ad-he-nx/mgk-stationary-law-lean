module

public import InfiniteQueue

@[expose] public section

/-!
# From exponential gaps to Poisson counts

The proof of independent Poisson increments below will use two scalar
identities: the residual law after an empty interval, and the convolution
giving the mass for one further arrival.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace MGkQueue.Poisson

def mass (r t : ℝ) (n : ℕ) :=
  ENNReal.ofReal (Real.exp (-(r*t)) * (r*t)^n / (n.factorial:ℝ))

variable {r t : ℝ}

@[fun_prop] lemma mass_measurable (r : ℝ) (n : ℕ) :
    Measurable (fun u => mass r u n) := by unfold mass; fun_prop

theorem residual_law (hr : 0 < r) (ht : 0 ≤ t) :
    MeasurePreserving (fun x => x-t) ((expMeasure r).restrict (Ioi t))
      (mass r t 0 • expMeasure r) := by
  haveI := isProbabilityMeasure_expMeasure hr
  have hm : Measurable (fun x : ℝ => x-t) := by fun_prop
  refine ⟨hm, Measure.ext_of_Iic _ _ ?_⟩
  intro x
  have he : (fun y : ℝ => y-t) ⁻¹' Iic x ∩ Ioi t = Ioc t (x+t) := by
    ext y
    simp [and_comm]
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply (hm measurableSet_Iic), he,
    Measure.smul_apply, smul_eq_mul, ← ofReal_cdf, cdf_expMeasure_eq hr]
  by_cases hx : 0 ≤ x
  · have hh : t ≤ x+t := le_add_of_nonneg_left hx
    rw [if_pos hx, show Ioc t (x+t) = Iic (x+t) \ Iic t by ext; simp [and_comm], measure_sdiff (Iic_subset_Iic.mpr hh)
      measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _), ← ofReal_cdf,
      ← ofReal_cdf, cdf_expMeasure_eq hr, cdf_expMeasure_eq hr, if_pos (add_nonneg hx ht), if_pos ht,
      ← ENNReal.ofReal_sub _ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg hr.le ht))))]
    simp only [mass, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_add, neg_add, Real.exp_add]
    congr 1
    ring
  · rw [if_neg hx, Ioc_eq_empty_of_le (add_le_of_nonpos_left (le_of_not_ge hx)),
      measure_empty, ENNReal.ofReal_zero, mul_zero]

theorem mass_succ (hr : 0 < r) (ht : 0 ≤ t) (n : ℕ) :
    (∫⁻ s in Ioc 0 t, mass r (t-s) n ∂expMeasure r) = mass r t (n+1) := by
  let c := Real.exp (-(r*t)) * r^(n+1) / (n.factorial:ℝ)
  let f := fun s : ℝ => c * (t-s)^n
  have hp : Measurable (exponentialPDF r) :=
    (measurable_exponentialPDFReal r).ennreal_ofReal
  have hm : Measurable (fun s : ℝ => mass r (t-s) n) :=
    (mass_measurable r n).comp (measurable_const.sub measurable_id)
  have hc : 0 ≤ c := by unfold c; positivity
  have hnn : ∀ᵐ s ∂volume.restrict (Ioc 0 t), 0 ≤ f s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact mul_nonneg hc (pow_nonneg (sub_nonneg.mpr hs.2) _)
  have hi : IntegrableOn f (Ioc 0 t) := by
    have hh : Continuous f := by unfold f; fun_prop
    exact (hh.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  change (∫⁻ s in Ioc 0 t, mass r (t-s) n ∂volume.withDensity (exponentialPDF r)) = _
  rw [restrict_withDensity measurableSet_Ioc, lintegral_withDensity_eq_lintegral_mul _ hp hm,
    setLIntegral_congr_fun measurableSet_Ioc (g := fun s => ENNReal.ofReal (f s)) ?_,
    ← ofReal_integral_eq_lintegral_ofReal hi hnn]
  · unfold f
    rw [integral_const_mul, ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_comp_sub_left (fun x => x^n) t, sub_self, sub_zero, integral_pow]
    simp only [mass, c, zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ, mul_pow, div_eq_mul_inv, mul_inv_rev]
    congr 1
    ring
  · intro s hs
    simp only [Pi.mul_apply, exponentialPDF_of_nonneg hs.1.le, mass, f, c]
    rw [← ENNReal.ofReal_mul (mul_nonneg hr.le (Real.exp_pos _).le),
      show Real.exp (-(r*t)) = Real.exp (-(r*s)) * Real.exp (-(r*(t-s))) by
        rw [← Real.exp_add]; congr 1; ring, mul_pow, pow_succ r]
    congr 1
    ring

end MGkQueue.Poisson
