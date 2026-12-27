module

public import MGkQueue

@[expose] public section

/-!
# From pathwise increments to exponential-gap drainage

The two rates may each decrease along a path. We do not differentiate
the potential. Uniform subdivisions bound the integrated rate difference
with a telescoping endpoint error. Exponential occupation then converts
the path statement to an expectation at the next arrival.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue

namespace Drain

/-- A one-interval estimate, charging each change of rate just once. -/
private lemma interval_bound {f r s : ℝ → ℝ} (hr : Antitone r) (hs : Antitone s)
    {u v : ℝ} (huv : u ≤ v) (h : (v-u) * (r v - s u) ≤ f u - f v) :
    (∫ x in u..v, r x) - (∫ x in u..v, s x) ≤
      f u - f v + (v-u) * (r u + s u - (r v + s v)) := by
  have hr' := intervalIntegral.integral_mono_on (μ := volume) (f := r) (g := fun _ => r u)
    huv hr.intervalIntegrable intervalIntegrable_const (fun _ hx => hr hx.1)
  have hs' := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => s v) (g := s)
    huv intervalIntegrable_const hs.intervalIntegrable (fun _ hx => hs hx.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hr' hs'
  linarith only [h, hr', hs']

private lemma mesh_bound {f r s : ℝ → ℝ} (hr : Antitone r) (hs : Antitone s)
    (h : ∀ u v : ℝ, 0 ≤ u → u ≤ v → (v-u) * (r v - s u) ≤ f u - f v)
    {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    (∫ x in (0:ℝ)..(n*d), r x) - (∫ x in (0:ℝ)..(n*d), s x) ≤
      f 0 - f (n*d) + d * (r 0 + s 0 - (r (n*d) + s (n*d))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let u : ℝ := n*d
    let v : ℝ := (n+1 : ℕ)*d
    have hu : 0 ≤ u := mul_nonneg (Nat.cast_nonneg _) hd
    have he : v - u = d := by unfold u v; push_cast; ring
    have huv : u ≤ v := sub_nonneg.mp (he.ge.trans' hd)
    have hstep := interval_bound hr hs huv (h u v hu huv)
    rw [he] at hstep
    have hr' := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := 0) (b := u) (c := v) hr.intervalIntegrable hr.intervalIntegrable
    have hs' := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := 0) (b := u) (c := v) hs.intervalIntegrable hs.intervalIntegrable
    dsimp [u,v] at hstep hr' hs'
    linarith only [ih,hstep,hr',hs']

/-- The antitone rate hypotheses suffice. No smoothness of the potential
is needed and the potential may be signed. -/
theorem path {f r s : ℝ → ℝ} (hr : Antitone r) (hs : Antitone s)
    (h : ∀ u v : ℝ, 0 ≤ u → u ≤ v → (v-u) * (r v - s u) ≤ f u - f v)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ x in (0:ℝ)..T, r x) - (∫ x in (0:ℝ)..T, s x) ≤ f 0 - f T := by
  have hd : Tendsto (fun n : ℕ => T/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he := (tendsto_const_nhds (x := f 0 - f T)).add
    (hd.mul_const (r 0 + s 0 - (r T + s T)))
  rw [zero_mul, add_zero] at he
  refine ge_of_tendsto he ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hi := mesh_bound hr hs h (div_nonneg hT hn'.le) n
  rwa [mul_div_cancel₀ _ hn'.ne'] at hi

lemma nonneg_gap : ∀ᵐ t ∂gap, 0 ≤ t := by
  rw [ae_iff]
  have he : {t : ℝ | ¬ 0 ≤ t} = Iio 0 := by ext t; simp
  rw [he, ← ENNReal.ofReal_toReal (measure_ne_top gap _), ← Measure.real,
    gap_lt le_rfl, neg_zero, Real.exp_zero, sub_self, ENNReal.ofReal_zero]

lemma integrable_gap {f : ℝ → ℝ} (hf : Antitone f) (hf0 : ∀ t, 0 ≤ f t) :
    Integrable f gap := by
  refine (integrable_const (f 0)).mono' hf.measurable.aestronglyMeasurable ?_
  filter_upwards [nonneg_gap] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]
  exact hf ht

private lemma integral_path {f : ℝ → ℝ} (hf : Antitone f) (hf0 : ∀ t, 0 ≤ f t)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫⁻ t in Icc (0 : ℝ) T, ENNReal.ofReal (f t)) =
      ENNReal.ofReal (∫ t in (0:ℝ)..T, f t) := by
  have hi : IntegrableOn f (Icc 0 T) volume := by
    refine (integrableOn_const (measure_Icc_lt_top.ne : volume (Icc 0 T) ≠ ⊤)
      (C := f 0)).mono' hf.measurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]
    exact hf ht.1
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hf0), integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hT]

private lemma occupation {f r : ℝ → ℝ} (hf : Antitone f) (hr : Antitone r)
    (hf0 : ∀ t, 0 ≤ f t) (hr0 : ∀ t, 0 ≤ r t) {c : ℝ} (hc : 0 ≤ c) :
    (∫⁻ T, ((∫⁻ t in Icc (0:ℝ) T, ENNReal.ofReal (r t) ∂volume) +
      ENNReal.ofReal (f T)) + ENNReal.ofReal c ∂gap) =
      ENNReal.ofReal ((∫ t, r t ∂gap) + (∫ t, f t ∂gap) + c) := by
  rw [lintegral_add_right _ measurable_const,
    lintegral_add_right _ hf.measurable.ennreal_ofReal,
    gap_occupation hr.measurable.ennreal_ofReal, lintegral_const, measure_univ, mul_one,
    ENNReal.ofReal_add (add_nonneg (integral_nonneg hr0) (integral_nonneg hf0)) hc,
    ENNReal.ofReal_add (integral_nonneg hr0) (integral_nonneg hf0),
    ofReal_integral_eq_lintegral_ofReal (integrable_gap hr hr0) (.of_forall hr0),
    ofReal_integral_eq_lintegral_ofReal (integrable_gap hf hf0) (.of_forall hf0)]

/-- A signed potential written as the difference of two nonnegative
antitone functions gives both drainage comparisons. -/
theorem compare {f g r s : ℝ → ℝ} (hf : Antitone f) (hg : Antitone g)
    (hr : Antitone r) (hs : Antitone s)
    (hf0 : ∀ t, 0 ≤ f t) (hg0 : ∀ t, 0 ≤ g t)
    (hr0 : ∀ t, 0 ≤ r t) (hs0 : ∀ t, 0 ≤ s t)
    (h : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
      (v-u) * (r v - s u) ≤ (f u - g u) - (f v - g v)) :
    (∫ t, r t ∂gap) + (∫ t, f t ∂gap) + g 0 ≤
      (∫ t, s t ∂gap) + (∫ t, g t ∂gap) + f 0 := by
  apply (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (add_nonneg (integral_nonneg hs0) (integral_nonneg hg0)) (hf0 0))).mp
  rw [← occupation hf hr hf0 hr0 (hg0 0), ← occupation hg hs hg0 hs0 (hf0 0)]
  refine lintegral_mono_ae ?_
  filter_upwards [nonneg_gap] with T hT
  have hr' := intervalIntegral.integral_nonneg (μ := volume) (f := r) hT (fun t _ => hr0 t)
  have hs' := intervalIntegral.integral_nonneg (μ := volume) (f := s) hT (fun t _ => hs0 t)
  rw [integral_path hr hr0 hT, integral_path hs hs0 hT,
    ← ENNReal.ofReal_add hr' (hf0 T), ← ENNReal.ofReal_add (add_nonneg hr' (hf0 T)) (hg0 0),
    ← ENNReal.ofReal_add hs' (hg0 T), ← ENNReal.ofReal_add (add_nonneg hs' (hg0 T)) (hf0 0)]
  apply ENNReal.ofReal_le_ofReal
  linarith only [path (f := fun t => f t - g t) hr hs h hT]

end Drain

/-- Exponential-gap lower bound from endpoint comparisons on every subinterval. -/
theorem gap_drain_lower {f r s : ℝ → ℝ}
    (hf : Antitone f) (hr : Antitone r) (hs : Antitone s)
    (hf0 : ∀ t, 0 ≤ f t) (hr0 : ∀ t, 0 ≤ r t) (hs0 : ∀ t, 0 ≤ s t)
    (h : ∀ u v : ℝ, 0 ≤ u → u ≤ v → (v-u) * (r v - s u) ≤ f u - f v) :
    (∫ t, r t ∂gap) - (∫ t, s t ∂gap) ≤ f 0 - (∫ t, f t ∂gap) := by
  have he := Drain.compare (g := fun _ => 0) hf antitone_const hr hs
    hf0 (fun _ => le_rfl) hr0 hs0 (by simpa only [sub_zero] using! h)
  rw [integral_zero] at he
  linarith only [he]

/-- Exponential-gap upper bound for a single antitone loss rate. -/
theorem gap_drain_upper {f r : ℝ → ℝ}
    (hf : Antitone f) (hr : Antitone r)
    (hf0 : ∀ t, 0 ≤ f t) (hr0 : ∀ t, 0 ≤ r t)
    (h : ∀ u v : ℝ, 0 ≤ u → u ≤ v → f u - f v ≤ (v-u) * r u) :
    f 0 - (∫ t, f t ∂gap) ≤ ∫ t, r t ∂gap := by
  have he := Drain.compare (f := fun _ => 0) (r := fun _ => 0)
    antitone_const hf antitone_const hr
    (fun _ => le_rfl) hf0 (fun _ => le_rfl) hr0
    (by intro u v hu huv; linarith only [h u v hu huv])
  rw [integral_zero] at he
  linarith only [he]

end MGkQueue
