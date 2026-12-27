module

public import CDFLimitSeries
public import ArbitraryEvaluation

@[expose] public section

/-!
# Both exact answers from the CDF and arrival rate alone

The positive rational series below use no service moment oracle. Each
term is evaluable relative to the indicated observations. The termwise
lower bounds do not certify an upper error from the CDF alone.
-/

open Filter Topology MeasureTheory
open scoped ENNReal
namespace MGkQueue
open RationalGrid Arbitrary

universe u

/-- An executable sequence for a probability or a mean. -/
def rationalTerm (rows : ℕ → Name) (h : CDFOnly.Ready rows) (i : ℕ) : ℚ :=
  delta (CDFOnly.lower rows h) i

/-- The arithmetic is independent of the probability space, server labels,
choice between tied servers, customer index and unknown stationary law. -/
structure DistributionSeries (K : ℕ) (A : Data) (g : Oracle) (r : Name) : Prop where
  delay : ∀ {t : ℝ} {x : Name}, Names x t → 0 ≤ t →
    ∃ h : CDFOnly.Ready (CDFOnly.delayRows K g r x),
      (∀ i, 0 ≤ rationalTerm _ h i) ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Q : Queue K Ω), Q.Stationary A P → ∀ j,
        P {ω | t < Q.waiting j ω} = ∑' i, ENNReal.ofReal (rationalTerm _ h i)
  mean : ∃ h : CDFOnly.Ready (CDFOnly.meanRows K g r),
    (∀ i, 0 ≤ rationalTerm _ h i) ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Q : Queue K Ω), Q.Stationary A P → ∀ j,
      (∫⁻ ω, ENNReal.ofReal (Q.waiting j ω) ∂P) =
        ∑' i, ENNReal.ofReal (rationalTerm _ h i)

theorem distribution_series {A : Data} {K : ℕ} (hK : 2 ≤ K) (hs : A.offered < (K:ℝ))
    {g : Oracle} {r : Name} (hr : Names r A.rate) (hg : CDFNames g A.G) :
    DistributionSeries.{u} K A g r := by
  have hp : 0 < K := by omega
  constructor
  · intro t x hx ht
    have hu := CDFOnly.delay_series hr hg hK hs hx ht
    refine ⟨CDFOnly.delay_ready hr hg K hx,hu.positive,?_⟩
    intro Ω _ P _ Q hQ j
    have he := hu.identity
    rw [← hQ.strict_tail hp hs j,measureReal_def,ENNReal.ofReal_toReal
      (measure_ne_top P _)] at he
    exact he
  · have hu := CDFOnly.mean_series hr hg hK hs
    refine ⟨CDFOnly.mean_ready hr hg K,hu.positive,?_⟩
    intro Ω _ P _ Q hQ j
    exact (hQ.mean hp hs j).trans hu.identity

end MGkQueue
