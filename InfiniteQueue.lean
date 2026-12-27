module

public import InfiniteInputs
public import Evaluation

@[expose] public section

/-!
# Arrival-epoch paths on an explicit probability space

The sample contains an initial full FCFS job state and an infinite
stream of pairs. Pair n consists of the service of arrival n and the
gap from arrival n to arrival n+1, in the original physical units.
The state observed at n is the one just before that arrival.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.Arrivals

abbrev Mark := ℝ × ℝ
abbrev Path (k : ℕ) := State k × (ℕ → Mark)

variable {k : ℕ} (A : Data)

/-- One physical service and the next interarrival time. -/
def marks := A.G.prod (expMeasure A.rate)

instance : IsProbabilityMeasure (marks A) := by
  haveI := isProbabilityMeasure_expMeasure A.positive
  unfold marks
  infer_instance

/-- Prefix data are generated independently of the unobserved future. -/
def law (π : Measure (State k)) : Measure (Path k) := π.prod (Stream.law (marks A))

instance (π : Measure (State k)) [IsProbabilityMeasure π] : IsProbabilityMeasure (law A π) := by
  unfold law
  infer_instance

def step (p : State k × Mark) : State k :=
  nextState p.1 (A.rate * p.2.1, A.rate * p.2.2)

def shift (w : Path k) : Path k := (step A (w.1, w.2 0), fun j => w.2 (j+1))

def state (n : ℕ) (w : Path k) : State k := ((shift A)^[n] w).1

def mark (n : ℕ) (w : Path k) : Mark := w.2 n

def future (n : ℕ) (w : Path k) : ℕ → Mark := fun j => w.2 (n+j)

def past (n : ℕ) (w : Path k) : State k × (Fin n → Mark) :=
  (w.1, fun i => w.2 i)

def trace (w : Path k) (n : ℕ) := (state A n w, mark n w)

def waits (n : ℕ) (w : Path k) := wait A (state A n w)

lemma step_meas : Measurable (step (k := k) A) :=
  (fcfs k).step.comp (measurable_fst.prodMk
    ((A.scale_meas.prodMap A.scale_meas).comp measurable_snd))

lemma shift_meas : Measurable (shift (k := k) A) :=
  ((step_meas A).comp (measurable_fst.prodMk
    ((measurable_pi_apply 0).comp measurable_snd))).prodMk
    (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd)

lemma state_meas (n : ℕ) : Measurable (state (k := k) A n) :=
  measurable_fst.comp ((shift_meas A).iterate n)

lemma trace_meas : Measurable (trace (k := k) A) :=
  Measurable.of_eval fun n =>
    (state_meas A n).prodMk ((measurable_pi_apply n).comp measurable_snd)

lemma shifted_marks (n : ℕ) (w : Path k) :
    ((shift A)^[n] w).2 = future n w := by
  induction n with
  | zero => funext j; simp [future]
  | succ n ih =>
    rw [Function.iterate_succ_apply', shift]
    funext j
    simp only [ih, future, Nat.succ_add, Nat.add_succ]

lemma shifted_path (n : ℕ) (w : Path k) :
    (shift A)^[n] w = (state A n w, future n w) :=
  Prod.ext rfl (shifted_marks A n w)

/-- This identity holds on every sample, before taking any probabilities. -/
theorem recursion (n : ℕ) (w : Path k) :
    state A (n+1) w =
      nextState (state A n w) (A.rate * (mark n w).1, A.rate * (mark n w).2) := by
  rw [state, Function.iterate_succ_apply', shift, shifted_marks]
  rfl

lemma shifted_trace (n : ℕ) (w : Path k) :
    trace A ((shift A)^[n] w) = fun j => trace A w (n+j) := by
  funext j
  apply Prod.ext
  · simp only [trace, state, ← Function.iterate_add_apply, Nat.add_comm j n]
  · exact congrFun (shifted_marks A n w) j

section Arbitrary
variable (π : Measure (State k)) [IsProbabilityMeasure π]

theorem mark_law (n : ℕ) : MeasurePreserving (mark n) (law A π) (marks A) :=
  (Stream.one _ n).comp measurePreserving_snd

theorem iid : iIndepFun mark (law A π) :=
  Stream.iid_of_law (marks A) (measurePreserving_snd (μ := π))

theorem service_gap_independent (n : ℕ) :
    IndepFun (fun w => (mark n w).1) (fun w => (mark n w).2) (law A π) := by
  haveI := isProbabilityMeasure_expMeasure A.positive
  exact Stream.indep_joint (μ := A.G) (η := expMeasure A.rate) (mark_law A π n)

/-- At any n the initial state together with all marks strictly before
n is independent of every event of the entire future input stream. -/
theorem past_future (n : ℕ) : IndepFun (past n) (future n) (law A π) :=
  Stream.indep_joint (Stream.cut (marks A) π n)

theorem step_law :
    MeasurePreserving (step A) (π.prod (marks A)) ((fcfs k).kernel A.input ∘ₘ π) := by
  refine ⟨step_meas A, ?_⟩
  have hs : MeasurePreserving (Prod.map A.scale A.scale) (marks A) A.input.marks :=
    ⟨A.scale_meas.prodMap A.scale_meas, A.marks_eq.symm⟩
  have h := (MeasurePreserving.id π).prod hs
  rw [(fcfs k).advance, ← h.map_eq, Measure.map_map (fcfs k).step h.measurable]
  rfl

theorem one_shift :
    MeasurePreserving (shift A) (law A π) (law A ((fcfs k).kernel A.input ∘ₘ π)) :=
  ((step_law A π).prod (MeasurePreserving.id _)).comp (Stream.peel (marks A) π)

end Arbitrary

section Empty

/-- The same path recursion started with no jobs. -/
def fromEmpty (A : Data) (k : ℕ) := law A (Measure.dirac (initial k))

theorem empty_shift (k n : ℕ) :
    MeasurePreserving ((shift A)^[n]) (fromEmpty A k) (law A ((fcfs k).law A.input n)) := by
  induction n with
  | zero => exact MeasurePreserving.id _
  | succ n ih =>
    rw [Function.iterate_succ', Model.law]
    exact (one_shift A _).comp ih

theorem empty_state (k n : ℕ) :
    MeasurePreserving (state A n) (fromEmpty A k) ((fcfs k).law A.input n) :=
  measurePreserving_fst.comp (empty_shift A k n)

theorem empty_limit (K : ℕ) (hK : 0 < K) (hs : A.offered < (K:ℝ)) (H : Set (State (K-1))) :
    Tendsto (fun n => ((fromEmpty A (K-1)).map (state A n)) H) atTop
      (𝓝 (A.stationaryFCFS K H)) := by
  have hl := A.stable hK hs
  have hc := (fcfs (K-1)).certificate A.input hl
  simp_rw [(empty_state A (K-1) _).map_eq]
  exact hc.fromEmpty H

end Empty

section Stationary

/-- Physical server count K. The initial law is the stationary FCFS law
constructed from the empty-start limits. -/
def stationary (A : Data) (K : ℕ) : Measure (Path (K-1)) := law A (A.stationaryFCFS K)

variable {K : ℕ} (hK : 0 < K) (hs : A.offered < (K:ℝ))
include hK hs

theorem stationary_prob : IsProbabilityMeasure (stationary A K) := by
  haveI : IsProbabilityMeasure (A.stationaryFCFS K) :=
    (fcfs (K-1)).stationary_prob _ (A.stable hK hs)
  unfold stationary
  infer_instance

theorem stationary_shift (n : ℕ) :
    MeasurePreserving ((shift A)^[n]) (stationary A K) (stationary A K) := by
  haveI : IsProbabilityMeasure (A.stationaryFCFS K) :=
    (fcfs (K-1)).stationary_prob _ (A.stable hK hs)
  have h := one_shift A (A.stationaryFCFS K)
  rw [Data.stationaryFCFS, (fcfs (K-1)).stationary_invariant _ (A.stable hK hs)] at h
  exact h.iterate _

/-- Stronger than equality of the one-time marginals, the law of the
entire sequence of state and mark pairs is unchanged by a time shift. -/
theorem strictly_stationary (n : ℕ) :
    (stationary A K).map (fun w j => trace A w (n+j)) =
      (stationary A K).map (trace A) := by
  have h := stationary_shift A hK hs n
  have he : (fun (w : Path (K-1)) j => trace A w (n+j)) = trace A ∘ (shift A)^[n] :=
    funext fun w => (shifted_trace A n w).symm
  rw [he, ← Measure.map_map (trace_meas A) h.measurable, h.map_eq]

theorem state_law (n : ℕ) :
    MeasurePreserving (state A n) (stationary A K) (A.stationaryFCFS K) :=
  measurePreserving_fst.comp (stationary_shift A hK hs n)

/-- Every current state is independent of the full unobserved mark stream,
including the arriving customer's service. -/
theorem state_future (n : ℕ) :
    IndepFun (state A n) (future n) (stationary A K) := by
  haveI := stationary_prob A hK hs
  haveI : IsProbabilityMeasure (A.stationaryFCFS K) :=
    (fcfs (K-1)).stationary_prob _ (A.stable hK hs)
  have h := stationary_shift A hK hs n
  rw [show (shift A (k := K-1))^[n] =
    fun w => (state A n w, future n w) from funext (shifted_path A n)] at h
  exact Stream.indep_joint (μ := A.stationaryFCFS K) (η := Stream.law (marks A)) h

theorem wait_tail (n : ℕ) (t : ℝ) :
    (stationary A K).real {w | t < waits A n w} = A.strictTail K t := by
  have h := state_law A hK hs n
  rw [Data.strictTail, ← h.map_eq, measureReal_def, measureReal_def,
    Measure.map_apply h.measurable (measurableSet_lt measurable_const (wait_meas A))]
  rfl

theorem wait_mean (n : ℕ) :
    (∫⁻ w, ENNReal.ofReal (waits A n w) ∂stationary A K) =
      A.expectedWait (A.stationaryFCFS K) := by
  have h := state_law A hK hs n
  rw [Data.expectedWait, ← h.map_eq, lintegral_map (wait_meas A).ennreal_ofReal h.measurable]
  rfl

end Stationary

end MGkQueue.Arrivals
