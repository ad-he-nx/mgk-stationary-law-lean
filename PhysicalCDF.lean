module

public import PhysicalCDFInput
public import CustomerEvaluation

@[expose] public section

/-!
# Stationary waiting times from the physical service CDF

The rate, first moment and CDF values suffice for strict waiting
probabilities, capped means and a nonnegative rational series for the
full extended mean. No load classification or support bound is used.
-/

open Filter Topology MeasureTheory
open scoped ENNReal
namespace MGkQueue
open RationalGrid

theorem customer_answers_cdf {K : ℕ} (hK : 2 ≤ K) {A : Data} (hs : A.offered < (K:ℝ))
    {rate mean : Name} {g : Oracle} (hr : Names rate A.rate)
    (hm : Names mean (∫ s, s ∂A.G)) (hg : CDFNames g A.G) :
    CustomerAnswers K A (fromCDF rate mean g) rate :=
  customer_answers hK hs (fromCDF_spec hr hm hg) hr

/-- Mathematical and numerical statements for all arrivals. The physical
service mean is finite by stability. Its numerical name is a separate
input because a CDF alone need not control the first-moment tail. -/
theorem stationary_wait_cdf (K : ℕ) (hK : 2 ≤ K) (r : ℝ) (hr : 0 < r)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hn : ∀ᵐ s ∂G, 0 ≤ s)
    (hs : ENNReal.ofReal r * serviceMean G < K) :
    let A := Data.ofStable hr hn hs
    ArrivalResolution K A ∧
      ∀ {rate mean : Name} {g : Oracle}, Names rate r → Names mean (∫ s, s ∂G) →
        CDFNames g G → CustomerAnswers K A (fromCDF rate mean g) rate := by
  let A := Data.ofStable hr hn hs
  have he : A.offered < (K:ℝ) := Data.ofStable_load hr hn hs
  exact ⟨arrival_resolution K hK A he, fun hr' hm hg =>
    customer_answers_cdf hK he hr' hm hg⟩

end MGkQueue
