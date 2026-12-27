module

public import ArbitraryQueue

@[expose] public section

/-!
# Identification on every probability space

The full process supplies one realization of the physical assumptions.
After projection, its ordered workload distribution is the unique
stationary distribution of the workload kernel. Every other realization
has the same ordered workload law and the same law of the physical wait.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.Arbitrary

variable {K k : ℕ} (A : Data)

/-- Physical workloads read from the stationary job-state construction. -/
def workloads (v : State k) := physical A ((fcfs k).work v)

lemma workloads_meas : Measurable (workloads A (k := k)) :=
  (physical_meas A).comp (fcfs k).obs

/-- A witness using the full state process. Its server labels are
reassigned at each step to keep the workload vector in increasing order. -/
def reference (k : ℕ) : Queue (k+1) (Arrivals.Path k) where
  before n w := workloads A (Arrivals.state A n w)
  service := Arrivals.service
  gap := Arrivals.gapTime
  waiting := Arrivals.waits A

variable (hs : A.offered < (↑(k+1 : ℕ) : ℝ))
include hs

theorem reference_stationary :
    (reference A k).Stationary A (Arrivals.stationary A (k+1)) := by
  let π := A.stationaryFCFS (k+1)
  have hk : 0 < k+1 := Nat.succ_pos _
  haveI : IsProbabilityMeasure π := (fcfs k).stationary_prob _ (A.stable hk hs)
  constructor
  · intro n
    exact (workloads_meas A).comp (Arrivals.state_meas A n)
  · intro n
    exact .of_forall fun w i =>
      div_nonneg (((fcfs k).work (Arrivals.state A n w)).2.2 i) A.positive.le
  · exact Arrivals.mark_law A π
  · intro n
    exact (Arrivals.state_future A hk hs n).comp (workloads_meas A) (measurable_pi_apply 0)
  · intro n
    have he (m : ℕ) : (Arrivals.stationary A (k+1)).map ((reference A k).sorted m) =
        π.map (ordered ∘ workloads A) := by
      have h := Arrivals.state_law A hk hs m
      change (Arrivals.stationary A (k+1)).map ((ordered ∘ workloads A) ∘ Arrivals.state A m) = _
      rw [← Measure.map_map (Queue.ordered_meas.comp (workloads_meas A)) h.measurable, h.map_eq]
    exact (he _).trans (he _).symm
  · intro n
    filter_upwards [Arrivals.valid_marks A π] with w hw
    let v := Arrivals.state A n w
    have hp : (fcfs k).work (Arrivals.state A (n+1) w) =
        kw ((fcfs k).work v) (A.rate * Arrivals.service n w, A.rate * Arrivals.gapTime n w) := by
      rw [Arrivals.recursion]
      exact (fcfs k).project v _
    change Step (physical A ((fcfs k).work v))
      (physical A ((fcfs k).work (Arrivals.state A (n+1) w))) _ _ _
    rw [hp]
    exact physical_step A _ (hw n).1 (hw n).2.le

/-- Projection of the canonical invariant measure onto ordered workloads. -/
theorem reference_projection :
    (A.stationaryFCFS (k+1)).map (fcfs k).work = (workload k).stationary A.input := by
  have hk : 0 < k+1 := Nat.succ_pos _
  haveI := Arrivals.stationary_prob A hk hs
  have he := (reference_stationary A hs).norm_law hs 0
  have hv : (reference A k).normalized A 0 = (fcfs k).work ∘ Arrivals.state A 0 :=
    funext fun _ => pack_physical A _
  have hd := Arrivals.state_law A hk hs 0
  rw [hv, ← Measure.map_map (fcfs k).obs hd.measurable, hd.map_eq] at he
  exact he

omit hs in
theorem reference_wait (k n : ℕ) (w : Arrivals.Path k) :
    (reference A k).waiting n w = Arrivals.startTime A n w - Arrivals.epoch n w := by
  rw [Arrivals.startTime, add_sub_cancel_left]
  rfl

end MGkQueue.Arbitrary

namespace MGkQueue.Arbitrary.Queue.Stationary

variable {K k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Data}

section Successor
variable {Q : Queue (k+1) Ω} (h : Q.Stationary A P)
include h

private lemma wait_eq (n : ℕ) :
    Q.waiting n =ᵐ[P] (fun z : Work k => z.val 0 / A.rate) ∘ Q.normalized A n :=
  (h.norm_update n).mono fun _ hv => hv.2

omit h [MeasurableSpace Ω] in
private lemma measurable_wait : Measurable (fun z : Work k => z.val 0 / A.rate) :=
  ((measurable_pi_apply _).comp measurable_subtype_coe).div_const _

variable [IsProbabilityMeasure P]

theorem sorted_law (hs : A.offered < (↑(k+1 : ℕ) : ℝ)) (n : ℕ) :
    P.map (Q.sorted n) = (A.stationaryFCFS (k+1)).map (workloads A) := by
  have he : Q.sorted n =ᵐ[P] physical A ∘ Q.normalized A n :=
    (h.nonnegative n).mono fun _ hn => (physical_pack A hn).symm
  rw [Measure.map_congr he, ← Measure.map_map (physical_meas A) (h.norm_meas n),
    h.norm_law hs, ← reference_projection A hs, Measure.map_map (physical_meas A) (fcfs k).obs]
  rfl

private lemma wait_law_succ (hs : A.offered < (↑(k+1 : ℕ) : ℝ)) (n : ℕ) :
    P.map (Q.waiting n) = (A.stationaryFCFS (k+1)).map (wait A) := by
  have hm := measurable_wait (A := A) (k := k)
  rw [Measure.map_congr (h.wait_eq n), ← Measure.map_map hm (h.norm_meas n),
    h.norm_law hs, ← reference_projection A hs, Measure.map_map hm (fcfs k).obs]
  rfl

end Successor

variable {Q : Queue K Ω} (h : Q.Stationary A P)
include h

theorem waiting_meas (hK : 0 < K) (n : ℕ) : AEMeasurable (Q.waiting n) P := by
  cases K with
  | zero => omega
  | succ k =>
    exact ((measurable_wait (A := A)).comp (h.norm_meas n)).aemeasurable.congr (h.wait_eq n).symm

theorem waiting_nonneg (n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ Q.waiting n ω := by
  filter_upwards [h.nonnegative n, h.update n] with ω hn hv
  obtain ⟨i, -, hw, -⟩ := hv
  exact hw.symm ▸ hn i

variable [IsProbabilityMeasure P] (hK : 0 < K) (hs : A.offered < (K:ℝ))
include hK hs

/-- The entire pushforward law is forced by the local FCFS conditions. -/
theorem wait_law (n : ℕ) :
    P.map (Q.waiting n) = (A.stationaryFCFS K).map (wait A) := by
  cases K with
  | zero => omega
  | succ k => exact h.wait_law_succ hs n

/-- Strict tails agree at every real threshold, including any atom. -/
theorem strict_tail (n : ℕ) (t : ℝ) :
    P.real {ω | t < Q.waiting n ω} = A.strictTail K t := by
  have he := congrArg (fun μ : Measure ℝ => μ (Ioi t)) (h.wait_law hK hs n)
  rw [Measure.map_apply_of_aemeasurable (h.waiting_meas hK n) measurableSet_Ioi,
    Measure.map_apply (wait_meas A) measurableSet_Ioi] at he
  exact congrArg ENNReal.toReal he

theorem capped_mean (n : ℕ) (H : ℝ) :
    (∫ ω, min (Q.waiting n ω) H ∂P) = A.truncatedMean K H := by
  have hm : Measurable (fun y : ℝ => min y H) := by fun_prop
  have he := congrArg (fun μ : Measure ℝ => ∫ y, min y H ∂μ) (h.wait_law hK hs n)
  rw [integral_map (h.waiting_meas hK n) hm.aestronglyMeasurable,
    integral_map (wait_meas A).aemeasurable hm.aestronglyMeasurable] at he
  exact he

theorem mean (n : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (Q.waiting n ω) ∂P) = A.expectedWait (A.stationaryFCFS K) := by
  have he := congrArg (fun μ : Measure ℝ => ∫⁻ y, ENNReal.ofReal y ∂μ) (h.wait_law hK hs n)
  have hm : Measurable (fun y : ℝ => ENNReal.ofReal y) := by fun_prop
  rw [lintegral_map' hm.aemeasurable (h.waiting_meas hK n),
    lintegral_map hm (wait_meas A)] at he
  exact he

end MGkQueue.Arbitrary.Queue.Stationary
