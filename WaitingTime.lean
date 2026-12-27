module

public import FirstBounds
public import CDFLimit
public import CDFLimitSeries
public import ArbitraryTrace
public import Recovery
public import Robustness
public import AtomicChecked
public import DecimalCheck
public import RankPowerCriterion
public import RankGridTable
public import RankShift
public import SecondMomentName

@[expose] public section

/-!
# Stationary M/G/K waiting time

Import this file for the entire library or WaitingSeries for the customer-level
theorems.

* MGkQueue.waiting_time_series gives both nonnegative rational series
  from the physical service CDF and arrival rate.
* MGkQueue.RationalGrid.Queries.record_spec shows that both coefficients
  can be evaluated from one explicitly enumerated finite set of observations.
* MGkQueue.RationalGrid.First.series gives a variant that starts with
  lower bounds computed from a single service CDF observation.
* MGkQueue.stationary_waiting_time proves the general result.
* MGkQueue.stationary_wait_representation displays both outputs.
* MGkQueue.certified_customer_wait connects rational enclosures to start
  time minus arrival time for every customer in the process.
* MGkQueue.stationary_arrival_resolution starts from the extended service integral.
* MGkQueue.ArrivalResolution links the inputs to the stationary arrival
  path, FCFS assignment, strict tail enclosures and the extended mean.
* MGkQueue.RationalGrid.finite_name_reductions gives both algorithms
  in the finite-mean class, relative to the indicated input information.
* MGkQueue.Information.uniform_alternatives explains why an unqualified
  finite stopping rule for the mean cannot be inferred from tail accuracy.
* MGkQueue.Atomic.mean? and MGkQueue.Atomic.probability? are the raw
  rational entry points for finite service laws.
* MGkQueue.DemoBound.deterministic_certified verifies the efficient
  scalar routine at zero threshold and for the mean of an M/D/2 queue.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace MGkQueue
open RationalGrid Arbitrary

/-- Both series directly on the stationary arrival process, with no numerical
hypotheses. The dyadic enclosures give mathematical representatives for any
real input. For execution with arbitrary supplied enclosures, use
waiting_time_series. No service mean enters either coefficient. -/
theorem stationary_customer_series (K : ℕ) (hK : 2 ≤ K) (rate : ℝ) (hp : 0 < rate)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hn : ∀ᵐ s ∂G, 0 ≤ s)
    (hs : ENNReal.ofReal rate * serviceMean G < K) :
    let A := Data.ofStable hp hn hs
    let P := Arrivals.stationary A K
    let W := fun (j : ℕ) (ω : Arrivals.Path (K-1)) =>
      Arrivals.startTime A j ω - Arrivals.epoch j ω
    let g : Oracle := fun x => dyadic (cdf G x)
    ArrivalResolution K A ∧
    (∀ t : ℝ, 0 ≤ t →
      (∀ i, 0 ≤ tailCoefficient K g (dyadic rate) (dyadic t) i) ∧
      ∀ j, P {ω | t < W j ω} =
        ∑' i, ENNReal.ofReal (tailCoefficient K g (dyadic rate) (dyadic t) i)) ∧
    (∀ i, 0 ≤ meanCoefficient K g (dyadic rate) i) ∧
    ∀ j, (∫⁻ ω, ENNReal.ofReal (W j ω) ∂P) =
      ∑' i, ENNReal.ofReal (meanCoefficient K g (dyadic rate) i) := by
  intro A P W g
  have H := waiting_time_series.{0} K hK rate hp G hn hs g
    (fun x _ => dyadic_spec _) _ (dyadic_spec rate)
  have hk : 0 < K := by omega
  haveI : IsProbabilityMeasure P := H.1.pathProb
  have R := H.2 P (canonical A K hk)
    (canonical_stationary hk A (Data.ofStable_load hp hn hs))
  have he (j : ℕ) : (canonical A K hk).waiting j = W j :=
    funext (canonical_wait hk A j)
  refine ⟨H.1, ?_, fun _ => delta_nn _ _, ?_⟩
  · intro t ht
    refine ⟨fun _ => delta_nn _ _, ?_⟩
    intro j
    rw [← he j]
    exact ((R j).1 t ht _ (dyadic_spec t)).2
  · intro j
    rw [← he j]
    exact (R j).2.2


/-- Theorem 1. The error sequence is independent of the customer and the
threshold. The mean is that of the very same start-minus-arrival variable.
In meanStage the normalization by the arrival rate precedes the running
maximum, so that each summand is already in physical time. -/
theorem stationary_wait_and_mean (K : ℕ) (hK : 2 ≤ K) (rate : ℝ) (hp : 0 < rate)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hn : ∀ᵐ s ∂G, 0 ≤ s)
    (hs : ENNReal.ofReal rate * serviceMean G < K) :
    let A := Data.ofStable hp hn hs
    let P := Arrivals.stationary A K
    let W := fun (j : ℕ) (ω : Arrivals.Path (K-1)) =>
      Arrivals.startTime A j ω - Arrivals.epoch j ω
    ArrivalResolution K A ∧
    (∃ q h : ℕ, TailOnly.test A.input.tail (K-1) q h < 1 / 2 ∧
      Antitone (TailOnly.error A.input.tail (K-1) q h) ∧
      ∀ j : ℕ, TailTable (fun t => P.real {ω | t < W j ω})
        (A.tailApprox K) (TailOnly.error A.input.tail (K-1) q h)) ∧
    (∀ n, 0 ≤ increase (A.meanStage K) n) ∧
    ∀ j : ℕ, let M := ∫⁻ ω, ENNReal.ofReal (W j ω) ∂P
             M = ∑' n, ENNReal.ofReal (increase (A.meanStage K) n) ∧
             (M ≠ ⊤ ↔ A.input.testIntegral K ≠ ⊤) := by
  intro A P W
  have ha : A.offered < (K:ℝ) := Data.ofStable_load hp hn hs
  have H := arrival_resolution K hK A ha
  obtain ⟨q,h,hsmall⟩ := H.feasible
  have C := H.calculation q h hsmall.le
  refine ⟨H, ⟨q,h,hsmall,C.decreasing,H.tailAtEveryArrival q h hsmall.le⟩,
    C.evaluation.positive, ?_⟩
  intro j M
  refine ⟨H.meanAtEveryArrival j, ?_⟩
  have he : M = A.expectedWait (A.stationaryFCFS K) :=
    (H.meanAtEveryArrival j).trans C.evaluation.series.symm
  rw [he]
  exact H.finite

universe u

/-- Theorem 2. A finite record recovers both series through any given
index. The service mean is an additional argument only in the conclusion
about a single finite table for all thresholds. -/
theorem rational_series_and_uniform_table (K : ℕ) (hK : 2 ≤ K)
    (rate : ℝ) (hp : 0 < rate) (G : Measure ℝ) [IsProbabilityMeasure G]
    (hn : ∀ᵐ s ∂G, 0 ≤ s) (hs : ENNReal.ofReal rate * serviceMean G < K)
    (g : Oracle) (hg : ∀ x : ℚ, 0 ≤ x → Names (g x) (cdf G x))
    (r : Name) (hr : Names r rate) :
    let A := Data.ofStable hp hn hs
    ArrivalResolution K A ∧
    (∀ time : Name, ∀ i m : ℕ, m ≤ i →
      (Queries.record g r i).tail K ((List.range (i+1)).map time) m =
        tailCoefficient K g r time m ∧
      (Queries.record g r i).mean K m = meanCoefficient K g r m) ∧
    (∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Q : Queue K Ω), Q.Stationary A P → ∀ j,
      (∀ t : ℝ, 0 ≤ t → ∀ time : Name, Names time t →
        (∀ i, 0 ≤ tailCoefficient K g r time i) ∧
        P {ω | t < Q.waiting j ω} = ∑' i, ENNReal.ofReal (tailCoefficient K g r time i)) ∧
      (∀ i, 0 ≤ meanCoefficient K g r i) ∧
      (∫⁻ ω, ENNReal.ofReal (Q.waiting j ω) ∂P) =
        ∑' i, ENNReal.ofReal (meanCoefficient K g r i)) ∧
    ∀ mean : Name, Names mean (∫ x, x ∂G) →
      let s : ServiceInput := ⟨r, mean, g⟩
      ∀ depth : ℕ, ∀ ε : ℚ, 0 < ε →
        ∃ h : Envelope.Ready (tailSamples s.integrates K r depth) r ε,
          ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (Q : Queue K Ω), Q.Stationary A P →
            ∀ j : ℕ, ∀ t : ℝ, 0 ≤ t →
              let U := (waitTable s K depth ε h).upper t
              P.real {ω | t < Q.waiting j ω} ≤ U ∧
              U < P.real {ω | t < Q.waiting j ω} + (ε:ℝ) := by
  intro A
  have H := waiting_time_series.{u} K hK rate hp G hn hs g hg r hr
  refine ⟨H.1, Queries.record_spec K g r, H.2, ?_⟩
  intro mean hm s
  have desc : s.Describes A := ⟨hr,hm,hg⟩
  exact ((stationary_wait_representation.{u} K hK rate hp G hn hs).2 s desc).1
end MGkQueue
