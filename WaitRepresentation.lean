module

public import StationaryWaitingTime

@[expose] public section

/-!
# Two directly readable conclusions

A single finite list of rational numbers works for every threshold and every
customer. A single stream of nonnegative rational terms gives the full mean.
Both are produced from the physical service observations alone.
-/

open Filter Topology MeasureTheory
open scoped ENNReal
namespace MGkQueue
open RationalGrid Arbitrary

universe u

/-- Raw computational arguments consist of service observations, the server
count, the initial bound depth and the tolerance. Proofs erase at runtime. -/
def waitTable (s : ServiceInput) (K depth : ℕ) (ε : ℚ)
    (h : Envelope.Ready (tailSamples s.integrates K s.rate depth) s.rate ε) : Envelope :=
  Envelope.build _ _ _ h

/-- The nth term of the nonnegative series in physical units. -/
def waitTerm (s : ServiceInput) (K : ℕ) (h : Refines s.integrates (K-1) s.rate)
    (n : ℕ) : ℚ :=
  delta (estimate s.integrates (K-1) s.rate h) n

/-- Uniform finite rational approximation and exact rational series.
The order of quantifiers makes the independence from the queried time,
the particular queue realization, and the customer index explicit. -/
theorem stationary_wait_representation (K : ℕ) (hK : 2 ≤ K) (r : ℝ) (hr : 0 < r)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hn : ∀ᵐ s ∂G, 0 ≤ s)
    (hs : ENNReal.ofReal r * serviceMean G < K) :
    let A := Data.ofStable hr hn hs
    (∃ s : ServiceInput, s.Describes A) ∧
    ∀ s : ServiceInput, s.Describes A →
      (∀ depth : ℕ, ∀ ε : ℚ, 0 < ε →
        ∃ h : Envelope.Ready (tailSamples s.integrates K s.rate depth) s.rate ε,
          ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (Q : Queue K Ω), Q.Stationary A P →
            ∀ j : ℕ, ∀ t : ℝ, 0 ≤ t →
              let U := (waitTable s K depth ε h).upper t
              P.real {ω | t < Q.waiting j ω} ≤ U ∧
              U < P.real {ω | t < Q.waiting j ω} + (ε:ℝ)) ∧
      (∃ h : Refines s.integrates (K-1) s.rate,
        (∀ n : ℕ, 0 ≤ waitTerm s K h n) ∧
        ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (Q : Queue K Ω), Q.Stationary A P →
          ∀ j : ℕ, (∫⁻ ω, ENNReal.ofReal (Q.waiting j ω) ∂P) =
            ∑' n, ENNReal.ofReal (waitTerm s K h n)) := by
  intro A
  have H := stationary_waiting_time.{u} K hK r hr G hn hs
  refine ⟨H.presentation,fun s h => ?_⟩
  have eval := H.physical s h
  constructor
  · intro depth ε he
    have hu := eval.uniform depth ε he
    refine ⟨hu.ready,?_⟩
    intro Ω _ P _ Q hQ j t ht
    have hc := hu.everyQueue hu.ready P Q hQ j
    obtain ⟨hl,hh⟩ := hc.band t ht
    exact ⟨hl, hh.trans (add_lt_add_right (Rat.cast_lt.mpr hc.small.2) _)⟩
  · refine ⟨eval.customers.refines,fun n => delta_nn _ n,?_⟩
    intro Ω _ P _ Q hQ j
    exact ((eval.everyQueue P Q hQ).mean j eval.customers.refines).identity

end MGkQueue
