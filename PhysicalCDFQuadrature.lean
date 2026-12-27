module

public import RightSum
public import BoxScaleScan

@[expose] public section

/-!
# Capped expectations from a physical service CDF

The survival terms below use 1 − G([0,t]), hence the strict event S > t.
Each right endpoint sum undershoots the capped expectation by at most
one cell. This bound holds for every law, including atoms at the nodes.
Integrability of the uncapped service is not needed for this calculation.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
namespace MGkQueue.RationalGrid

/-- Rational enclosures of the physical service CDF on nonnegative
rational arguments. Different arguments can refine at different rates. -/
def CDFNames (g : Oracle) (G : Measure ℝ) : Prop :=
  ∀ x : ℚ, 0 ≤ x → Names (g x) (G.real (Icc 0 (x:ℝ)))

/-- On nonnegative services this is also the usual CDF on the whole line. -/
theorem cdfNames_iff {g : Oracle} {G : Measure ℝ} [IsProbabilityMeasure G]
    (hn : ∀ᵐ s ∂G, 0 ≤ s) :
    CDFNames g G ↔ ∀ x : ℚ, 0 ≤ x → Names (g x) (cdf G x) := by
  have he (x : ℝ) : G.real (Icc 0 x) = cdf G x := by
    rw [cdf_eq_real]
    apply measureReal_congr
    filter_upwards [hn] with s hs
    exact ⟨fun h => h.2, fun h => ⟨hs,h⟩⟩
  simp only [CDFNames, he]

namespace PhysicalCDF

variable {G : Measure ℝ} [IsProbabilityMeasure G] (hn : ∀ᵐ s ∂G, 0 ≤ s)

/-- Probe expectation for the rational scale q and cap x. -/
noncomputable def target (G : Measure ℝ) (q x : ℝ) : ℝ :=
  ∫ s, min (size (q*s)) x ∂G

noncomputable def lower (G : Measure ℝ) (q h : ℝ) (n : ℕ) : ℝ :=
  rightSum (fun t => 1 - G.real (Icc 0 (t / q))) h n

lemma target_of_nonpos_cap (q : ℝ) {x : ℝ} (hx : x ≤ 0) : target G q x = x := by
  have he (s : ℝ) : min (size (q*s)) x = x := min_eq_right (hx.trans (size_nn _))
  simp only [target, he, avg_const]

include hn

omit [IsProbabilityMeasure G] in
lemma target_of_nonpos_scale {q x : ℝ} (hq : q ≤ 0) (hx : 0 ≤ x) : target G q x = 0 := by
  unfold target
  rw [← integral_zero (μ := G) (G := ℝ)]
  apply integral_congr_ae
  filter_upwards [hn] with s hs
  rw [size, max_eq_right (mul_nonpos_of_nonpos_of_nonneg hq hs), min_eq_left hx]

lemma above_integral {q t : ℝ} (hq : 0 < q) (ht : 0 ≤ t) :
    (∫ s, above t (size (q*s)) ∂G) = 1 - G.real (Icc 0 (t / q)) := by
  rw [← mass_one G, ← measureReal_compl measurableSet_Icc,
    ← integral_indicator_one measurableSet_Icc.compl]
  apply integral_congr_ae
  filter_upwards [hn] with s hs
  simp only [above, size, lt_max_iff, not_lt.mpr ht, or_false,
    indicator, mem_compl_iff, mem_Icc, hs, true_and, not_le, div_lt_iff₀' hq, Pi.one_apply]

omit hn in
lemma above_integrable (q t : ℝ) :
    Integrable (fun s => above t (size (q*s))) G :=
  bounded_int ((above_meas t).comp (by unfold size; fun_prop))
    (fun s => above_nn _ _) (fun s => above_le _ _)

lemma lower_eq {q h : ℝ} (hq : 0 < q) (hh : 0 ≤ h) (n : ℕ) :
    lower G q h n = ∫ s, rightSum (fun t => above t (size (q*s))) h n ∂G := by
  simp only [lower, rightSum]
  rw [integral_const_mul, integral_finsetSum (Finset.range n)
    (fun j _ => above_integrable (G := G) q (((j:ℝ)+1)*h))]
  exact congrArg (h * ·) (Finset.sum_congr rfl fun _ _ =>
    (above_integral hn hq (by positivity)).symm)

/-- Right endpoint quadrature, with an explicit one-cell allowance. -/
theorem bounds {q h : ℝ} (hq : 0 < q) (hh : 0 ≤ h) (n : ℕ) :
    lower G q h n ≤ target G q (n*h) ∧ target G q (n*h) ≤ lower G q h n + h := by
  rw [lower_eq hn hq hh, target]
  have hi : Integrable (fun s => rightSum (fun t => above t (size (q*s))) h n) G :=
    (integrable_finsetSum (Finset.range n)
      (fun j _ => above_integrable (G := G) q (((j:ℝ)+1)*h))).const_mul h
  have hc : Integrable (fun s => min (size (q*s)) (n*h)) G :=
    bounded_int (by unfold size; fun_prop) (fun _ => le_min (size_nn _) (by positivity))
      (fun _ => min_le_right _ _)
  refine ⟨integral_mono hi hc (fun _ => (rightSum.pointwise (size_nn _) hh n).1), ?_⟩
  have hu := integral_mono hc (hi.add (integrable_const h))
    (fun _ => (rightSum.pointwise (size_nn _) hh n).2)
  simpa only [Pi.add_apply, integral_add hi (integrable_const h), avg_const] using! hu

theorem cap_bounds {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) (n : ℕ) :
    lower G q (x/(n+1 : ℝ)) (n+1) ≤ target G q x ∧
    target G q x ≤ lower G q (x/(n+1 : ℝ)) (n+1) + x/(n+1 : ℝ) := by
  have he := bounds hn hq (show 0 ≤ x / (n+1:ℝ) by positivity) (n+1)
  rwa [Nat.cast_succ, mul_div_cancel₀ _ (by positivity : (n:ℝ)+1 ≠ 0)] at he

end PhysicalCDF
end MGkQueue.RationalGrid
