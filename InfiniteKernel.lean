module

public import InfiniteQueue

@[expose] public section

/-!
# The queue kernel conditional on the observed history

At arrival n the past consists of the initial full state and the first n
pairs of services and gaps. The state is a measurable function of this
past. For any event of the past we integrate the explicit transition
kernel over that event to obtain the probability of the event jointly
with the next state belonging to a specified measurable set.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.Arrivals

variable {k : ℕ} (A : Data)

lemma past_meas (n : ℕ) : Measurable (past (k := k) n) :=
  measurable_fst.prodMk (Measurable.of_eval fun _ =>
    (measurable_pi_apply _).comp measurable_snd)

def extend (n : ℕ) (p : State k × (Fin n → Mark)) : Path k :=
  (p.1, fun j => if hj : j < n then p.2 ⟨j,hj⟩ else 0)

private lemma extend_meas (n : ℕ) : Measurable (extend (k := k) n) := by
  refine measurable_fst.prodMk (Measurable.of_eval fun j => ?_)
  by_cases hj : j < n
  · simp only [dif_pos hj]
    exact (measurable_pi_apply _).comp measurable_snd
  · simp only [dif_neg hj]
    exact measurable_const

/-- State computed from just the observed prefix. -/
def readState (n : ℕ) (p : State k × (Fin n → Mark)) := state A n (extend n p)

lemma readState_meas (n : ℕ) : Measurable (readState (k := k) A n) :=
  (state_meas A n).comp (extend_meas n)

lemma readState_past (n : ℕ) (w : Path k) : readState A n (past n w) = state A n w := by
  have he (m : ℕ) (hm : m ≤ n) : state A m (extend n (past n w)) = state A m w := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have hv : mark m (extend n (past n w)) = mark m w := by
        simp [mark, extend, past, show m < n from hm]
      rw [recursion, recursion A m w, ih (Nat.le_of_succ_le hm), hv]
  exact he n le_rfl

section History
variable (π : Measure (State k)) [IsProbabilityMeasure π]

theorem past_mark (n : ℕ) : IndepFun (past n) (mark n) (law A π) :=
  (past_future A π n).comp measurable_id (measurable_pi_apply 0)

/-- This independence holds for any initial distribution. -/
theorem state_future_general (n : ℕ) : IndepFun (state A n) (future n) (law A π) := by
  rw [show state A (k := k) n = readState A n ∘ past n from
    funext fun w => (readState_past A n w).symm]
  exact (past_future A π n).comp (readState_meas A n) measurable_id

theorem mark_joint (n : ℕ) :
    (law A π).map (fun w => (past n w, mark n w)) =
      ((law A π).map (past n)).prod (marks A) := by
  have h := mark_law A π n
  rw [← h.map_eq, ← indepFun_iff_map_prod_eq_prod_map_map (past_meas n).aemeasurable
    h.measurable.aemeasurable]
  exact past_mark A π n

theorem kernel_given_past (n : ℕ) {H : Set (State k × (Fin n → Mark))}
    (hH : MeasurableSet H) {C : Set (State k)} (hC : MeasurableSet C) :
    law A π {w | past n w ∈ H ∧ state A (n+1) w ∈ C} =
      ∫⁻ w in (past n) ⁻¹' H, (fcfs k).kernel A.input (state A n w) C ∂law A π := by
  let T : Set ((State k × (Fin n → Mark)) × Mark) :=
    {v | v.1 ∈ H ∧ step A (readState A n v.1, v.2) ∈ C}
  have ht : MeasurableSet T :=
    (measurable_fst hH).inter (((step_meas A).comp
      (((readState_meas A n).comp measurable_fst).prodMk measurable_snd)) hC)
  have he : {w : Path k | past n w ∈ H ∧ state A (n+1) w ∈ C} =
      (fun w => (past n w, mark n w)) ⁻¹' T := by
    ext w
    simp only [mem_setOf_eq, mem_preimage, T, readState_past, step, recursion]
  have hm := (past_meas (k := k) n).prodMk (mark_law A π n).measurable
  rw [he, ← Measure.map_apply hm ht, mark_joint, Measure.prod_apply ht,
    lintegral_map (measurable_measure_prodMk_left ht) (past_meas n),
    ← lintegral_indicator ((past_meas n) hH)]
  apply lintegral_congr
  intro w
  by_cases hw : past n w ∈ H
  · rw [indicator_of_mem (mem_preimage.mpr hw), A.kernel_eq]
    have hs : Measurable (fun z : Mark =>
        (fcfs k).update (state A n w) (A.rate*z.1, A.rate*z.2)) :=
      ((fcfs k).section_meas _).comp (A.scale_meas.prodMap A.scale_meas)
    rw [Measure.map_apply hs hC]
    have he : Prod.mk (past n w) ⁻¹' T =
        (fun z : Mark => (fcfs k).update (state A n w) (A.rate*z.1,A.rate*z.2)) ⁻¹' C := by
      ext z
      simp only [mem_preimage, T, mem_setOf_eq, hw, true_and, readState_past]
      rfl
    rw [he]
    rfl
  · rw [indicator_of_notMem (mt mem_preimage.mp hw)]
    have he : Prod.mk (past n w) ⁻¹' T = ∅ := by
      ext z
      simp [T, hw]
    rw [he, measure_empty]

end History

end MGkQueue.Arrivals
