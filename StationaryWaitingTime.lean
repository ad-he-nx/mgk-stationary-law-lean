module

public import ServicePresentation
public import UniformTail
public import ExtendedMean
public import ArbitraryTrace
public import DistributionSeries

@[expose] public section

/-!
# Stationary waiting times before service in a single FCFS M/G/K queue

The hypotheses of stationary_waiting_time concern the physical input only.
A canonical queue realizes the assumptions. The result also applies to an
arbitrary realization on any probability space, including permanent labels
and arbitrary tie choices. The two waiting-time representations need no
second moment and no decision about the finiteness of the waiting mean.
-/

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace MGkQueue
open RationalGrid Arbitrary

universe u

/-- A stronger numerical conclusion for the full mean. Fix the load class
when using the scalar service test. Both reductions include infinity. -/
structure MeanReductions (K : ℕ) (A : Data) (d : Oracle) (r : Name)
    (c : Mean.LoadCase) : Prop where
  series : Refines d (K-1) r
  quadrature : TestSeries.Ready c d K
  forward : ∀ h : Refines d (K-1) r, ∀ I : Name,
    Names I (Extended.scale (A.input.testIntegral K)) →
    Names (Extended.fromTest c d K r h I)
      (Extended.scale (A.expectedWait (A.stationaryFCFS K)))
  reverse : ∀ h : TestSeries.Ready c d K, ∀ W : Name,
    Names W (Extended.scale (A.expectedWait (A.stationaryFCFS K))) →
    Names (Extended.toTest c d K r h W) (Extended.scale (A.input.testIntegral K))

/-- The same finite rational list works for every nonnegative time, every
customer and every realization. No time argument is used to build it. -/
structure UniformEvaluation (K : ℕ) (A : Data) (d : Oracle) (r : Name)
    (depth : ℕ) (ε : ℚ) : Prop where
  ready : Envelope.Ready (tailSamples d K r depth) r ε
  covers : ∀ h : Envelope.Ready (tailSamples d K r depth) r ε,
    (Envelope.build _ _ _ h).Covers (A.strictTail K) ε
  everyQueue : ∀ h : Envelope.Ready (tailSamples d K r depth) r ε,
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Q : Queue K Ω), Q.Stationary A P → ∀ j,
      (Envelope.build _ _ _ h).Covers (fun t => P.real {ω | t < Q.waiting j ω}) ε

/-- The physical service observations suffice for all the basic queries.
The stronger two-sided mean result is a separate field. -/
structure CertifiedAlgorithms (K : ℕ) (A : Data) (d : Oracle) (r : Name) : Prop where
  customers : CustomerAnswers K A d r
  uniform : ∀ depth : ℕ, ∀ ε : ℚ, 0 < ε → UniformEvaluation.{u} K A d r depth ε
  everyQueue : ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Queue K Ω), Q.Stationary A P → NumericalAnswers Q P d r
  extendedMean : ∀ c : Mean.LoadCase, c.matchesLoad A.offered → MeanReductions K A d r c

theorem certified_algorithms {K : ℕ} (hK : 2 ≤ K) {A : Data} (hs : A.offered < (K:ℝ))
    {d : Oracle} {r : Name} (hd : Presents d A.input) (hr : Names r A.rate) :
    CertifiedAlgorithms.{u} K A d r := by
  refine ⟨customer_answers hK hs hd hr, ?_,
    by intro Ω _ P _ Q h; exact numerical_answers hK hs h hd hr, ?_⟩
  · intro depth ε he
    obtain ⟨ht,hc⟩ := uniform_tail hK hs hd hr depth he
    refine ⟨ht,hc,?_⟩
    intro h Ω _ P _ Q hQ j
    simp_rw [hQ.strict_tail (by omega) hs j]
    exact hc h
  · intro c hc
    obtain ⟨hw,hi,hf,hb⟩ := extended_name_reductions hK hs hd hr hc
    exact ⟨hw,hi,hf,hb⟩


/-- Analytic existence and uniqueness, an actual witness, universal
waiting laws, and explicit algorithms relative to numerical inputs.
The observations have mathematical witnesses for every admissible law. -/
structure StationaryWaitingTime (K : ℕ) (A : Data) : Prop where
  process : ArrivalResolution K A
  servers : 2 ≤ K
  realization : ∀ h : 0 < K, (canonical A K h).Stationary A (Arrivals.stationary A K)
  independentStream : ∀ h : 0 < K, (canonical A K h).FreshStream A (Arrivals.stationary A K)
  jointLaw : ∀ h : 0 < K, ∀ {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Queue K Ω), Q.Stationary A P →
    Q.FreshStream A P → P.map Q.trace = (Arrivals.stationary A K).map (canonical A K h).trace
  universal : ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Queue K Ω), Q.Stationary A P → Answers Q P A
  distributionOnly : ∀ {g : Oracle} {r : Name}, Names r A.rate → CDFNames g A.G →
    DistributionSeries.{u} K A g r
  presentation : ∃ s : ServiceInput, s.Describes A
  physical : ∀ s : ServiceInput, s.Describes A →
    CertifiedAlgorithms.{u} K A s.integrates s.rate
  integrated : ∀ {d : Oracle} {r : Name}, Presents d A.input → Names r A.rate →
    CertifiedAlgorithms.{u} K A d r

/-- Main theorem in the original time units. K is the actual server
count, r the Poisson rate and G the service probability law. -/
theorem stationary_waiting_time (K : ℕ) (hK : 2 ≤ K) (r : ℝ) (hr : 0 < r)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hn : ∀ᵐ s ∂G, 0 ≤ s)
    (hs : ENNReal.ofReal r * serviceMean G < K) :
    StationaryWaitingTime.{u} K (Data.ofStable hr hn hs) := by
  let A := Data.ofStable hr hn hs
  have ha : A.offered < (K:ℝ) := Data.ofStable_load hr hn hs
  exact ⟨arrival_resolution K hK A ha, hK, fun h => canonical_stationary h A ha,
    fun h => canonical_fresh A h ha,
    by intro h Ω _ P _ Q hQ hf; exact hQ.canonical_trace h ha hf,
    by intro Ω _ P _ Q h; exact universality hK ha h,
    fun hr' hg => distribution_series hK ha hr' hg, ServiceInput.exists_for A,
    fun _ h => certified_algorithms hK ha h.presents h.arrival,
    fun hd hr' => certified_algorithms hK ha hd hr'⟩

end MGkQueue
