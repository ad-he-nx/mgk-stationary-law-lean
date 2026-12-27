module

public import CustomerSchedule
public import StationaryEvaluation

@[expose] public section

/-!
# From queue data to an arrival's waiting time

The hypothesis contains the extended integral of S. This prevents a
nonintegrable law from satisfying the load test by the default value of
a real Bochner integral. The first moment is *derived*. There are no
hypotheses on service continuity, higher moments or waiting moments.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue

/-- The expected service time, with its possible infinite value. -/
def serviceMean (G : Measure ℝ) := ∫⁻ s, ENNReal.ofReal s ∂G

namespace Data
variable {K : ℕ} {r : ℝ} {G : Measure ℝ} [IsProbabilityMeasure G]
  (hr : 0 < r) (hn : ∀ᵐ s ∂G, 0 ≤ s)
  (hs : ENNReal.ofReal r * serviceMean G < K)

omit [IsProbabilityMeasure G] in
include hr hn hs in
theorem firstMoment : Integrable (fun s => s) G := by
  refine ⟨measurable_id.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩
  change serviceMean G < ⊤
  apply lt_top_iff_ne_top.mpr
  intro hi
  rw [hi, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hr).ne'] at hs
  exact not_lt_of_ge le_top hs

/-- Construct the data record from the given rate and service law. -/
def ofStable (hr : 0 < r) (hn : ∀ᵐ s ∂G, 0 ≤ s)
    (hs : ENNReal.ofReal r * serviceMean G < K) : Data :=
  ⟨r, hr, G, inferInstance, hn, firstMoment hr hn hs⟩

theorem ofStable_load : (ofStable hr hn hs).offered < (K:ℝ) := by
  have hi := firstMoment hr hn hs
  rw [serviceMean, ← ofReal_integral_eq_lintegral_ofReal hi hn,
    ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_natCast K] at hs
  exact (ENNReal.ofReal_lt_ofReal_iff'.mp hs).1

end Data

open Arrivals

/-- The same explicit model verifies input assumptions, FCFS semantics,
stationarity and the waiting-time representations in the physical time scale. -/
structure ArrivalResolution (K : ℕ) (A : Data) : Prop extends Resolution K A where
  pathProb : IsProbabilityMeasure (stationary A K)
  serviceLaw : ∀ n, MeasurePreserving (service n) (stationary A K) A.G
  serviceIID : iIndepFun service (stationary A K)
  independence : IndepFun (fun w n => service n w) (fun w n => gapTime n w) (stationary A K)
  poisson : ∀ L : Poisson.Test,
    stationary A K {w | Poisson.counts (fun i => epoch i w) 0 0 L} = Poisson.likelihood A.rate L
  epochs : ∀ᵐ w ∂stationary A K, StrictMono (fun n => epoch n w) ∧
    Tendsto (fun n => epoch n w) atTop atTop
  order : ∀ᵐ w ∂stationary A K, Monotone (fun n => startTime A n w)
  earliest : ∀ n (w : Path (K-1)), ∃ N : ℕ,
    (∀ i, N ≤ i → (state A n w).val.2 i = 0) ∧
    ∀ t : ℝ, 0 ≤ t →
      ((∑ i ∈ Finset.range N, occupied (A.rate*t) ((state A n w).val.2 i)) < (K:ℝ) ↔
        waits A n w ≤ t)
  stationarySequence : ∀ n : ℕ, (stationary A K).map (fun w j => trace A w (n+j)) =
    (stationary A K).map (trace A)
  fresh : ∀ n, IndepFun (state A n) (future n) (stationary A K)
  records : ∀ᵐ w ∂stationary A K, ∀ n i : ℕ,
    (state A (n+1+i) w).val.2 i =
      (max (A.rate * startTime A n w - A.rate * epoch (n+1+i) w) 0,
       max (A.rate * finishTime A n w - A.rate * epoch (n+1+i) w) 0)
  givenPast : ∀ n : ℕ, ∀ H : Set (State (K-1) × (Fin n → Mark)), MeasurableSet H →
    ∀ C : Set (State (K-1)), MeasurableSet C →
      stationary A K {w | past n w ∈ H ∧ state A (n+1) w ∈ C} =
        ∫⁻ w in (past n) ⁻¹' H, (fcfs (K-1)).kernel A.input (state A n w) C ∂stationary A K
  tailAtEveryArrival : ∀ q h : ℕ, TailOnly.test A.input.tail (K-1) q h ≤ 1 / 2 →
    ∀ j : ℕ, TailTable
      (fun t => (stationary A K).real {w | t < startTime A j w - epoch j w})
      (A.tailApprox K) (TailOnly.error A.input.tail (K-1) q h)
  meanAtEveryArrival : ∀ j : ℕ,
    (∫⁻ w, ENNReal.ofReal (startTime A j w - epoch j w) ∂stationary A K) =
      ∑' n, ENNReal.ofReal (increase (A.meanStage K) n)

theorem arrival_resolution (K : ℕ) (hK : 2 ≤ K) (A : Data) (hs : A.offered < (K:ℝ)) :
    ArrivalResolution K A := by
  have hp : 0 < K := by omega
  have h := full_resolution K hK A hs
  haveI : IsProbabilityMeasure (A.stationaryFCFS K) := h.stationarity.probability
  let π := A.stationaryFCFS K
  refine ⟨h, stationary_prob A hp hs, service_law A π, service_iid A π,
    streams_independent A π, poisson_increments A π, nonexplosion A π,
    ?_, ?_, strictly_stationary A hp hs, state_future A hp hs, ?_, ?_, ?_, ?_⟩
  · exact (valid_marks A π).mono fun _ hw => starts_ordered A hw
  · intro j w
    have hh := first_free A (state A j w)
    rw [capacity, Nat.sub_add_cancel hp] at hh
    exact hh
  · exact (valid_marks A π).mono fun _ hw => stored_job A hw
  · exact fun n _ hH _ hC => kernel_given_past A π n hH hC
  · intro q b hb j
    have he : (fun t => (stationary A K).real {w | t < startTime A j w - epoch j w}) =
        A.strictTail K := by
      funext t
      simp only [startTime, add_sub_cancel_left]
      exact Arrivals.wait_tail A hp hs j t
    rw [he]
    exact (h.calculation q b hb).evaluation.tail
  · intro j
    obtain ⟨q,b,hb⟩ := h.feasible
    simp only [startTime,add_sub_cancel_left]
    exact (wait_mean A hp hs j).trans (h.calculation q b hb.le).evaluation.series

/-- The service mean is derived from stability. Customer j's waiting time is its
assigned absolute start time minus its arrival epoch. Every j has the
same tail and the same extended mean, computed from the input data. -/
theorem stationary_arrival_resolution (K : ℕ) (hK : 2 ≤ K) (r : ℝ) (hr : 0 < r)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hn : ∀ᵐ s ∂G, 0 ≤ s)
    (hs : ENNReal.ofReal r * serviceMean G < K) :
    ArrivalResolution K (Data.ofStable hr hn hs) :=
  arrival_resolution K hK _ (Data.ofStable_load hr hn hs)

end MGkQueue
