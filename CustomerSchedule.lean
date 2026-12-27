module

public import PoissonIncrements

@[expose] public section

/-!
# Customer-level FIFO semantics in the original time units

At arrival n, the specified delay is the *first* time a server is free
in the schedule of the previous customers. Absolute start times are
nondecreasing. All later states contain the same assigned start and
completion times, with elapsed time deducted and clipped at zero.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.Arrivals

variable {k : ℕ} (A : Data)

def startTime (n : ℕ) (w : Path k) := epoch n w + waits A n w
def finishTime (n : ℕ) (w : Path k) := startTime A n w + service n w

lemma wait_nonneg (n : ℕ) (w : Path k) : 0 ≤ waits A n w :=
  div_nonneg ((state A n w).val.1.property.2 0) A.positive.le

lemma scaled_wait (n : ℕ) (w : Path k) :
    A.rate * waits A n w = (state A n w).val.1.val 0 :=
  mul_div_cancel₀ _ A.positive.ne'

/-- Count the previously booked jobs actually in service at normalized
delay r. There is a free server at r exactly when r reaches the
least remaining workload. -/
theorem first_free (a : State k) :
    ∃ N : ℕ, (∀ i, N ≤ i → a.val.2 i = 0) ∧
      ∀ t : ℝ, 0 ≤ t →
        ((∑ i ∈ Finset.range N, occupied (A.rate*t) (a.val.2 i)) < capacity k ↔
          wait A a ≤ t) := by
  obtain ⟨N,hn,hc⟩ := a.property.cover
  refine ⟨N,hn,fun t ht => ?_⟩
  rw [hc _ (mul_nonneg A.positive.le ht), wait, div_le_iff₀' A.positive]
  unfold servers capacity
  have he : (∑ _i : Fin (k+1), (1:ℝ)) = ((k+1 : ℕ):ℝ) := by simp
  rw [← he]
  constructor
  · intro h
    by_contra! hlt
    have hu (i : Fin (k+1)) : above (A.rate*t) (a.val.1.val i) = 1 :=
      if_pos (hlt.trans_le (a.val.1.property.1 (Fin.zero_le i)))
    simp only [hu, lt_self_iff_false] at h
  · intro h
    apply Finset.sum_lt_sum
    · intro i _
      unfold above; split <;> norm_num
    · refine ⟨0, Finset.mem_univ _, ?_⟩
      simp [above, not_lt.mpr h]

private lemma shift_clip (x y z : ℝ) (hz : 0 ≤ z) :
    max (max (x-y) 0-z) 0 = max (x-(y+z)) 0 := by
  rw [← max_sub_sub_right, max_assoc, max_eq_right (sub_nonpos.mpr hz), ← sub_add_eq_sub_sub]

variable {w : Path k}
  (hw : ∀ i, 0 ≤ service i w ∧ 0 < gapTime i w)
include hw

/-- The state before arrival n+1+i stores the job of arrival n at index i.
Here both displayed residual times are normalized, as in the state. -/
theorem stored_job (n i : ℕ) :
    (state A (n+1+i) w).val.2 i =
      (max (A.rate * startTime A n w - A.rate * epoch (n+1+i) w) 0,
       max (A.rate * finishTime A n w - A.rate * epoch (n+1+i) w) 0) := by
  induction i with
  | zero =>
    rw [Nat.add_zero,recursion]
    change passTime (A.rate * gapTime n w) ((state A n w).val.1.val 0,
      (state A n w).val.1.val 0 + size (A.rate * service n w)) = _
    have hs := mul_nonneg A.positive.le (hw n).1
    have ht := mul_nonneg A.positive.le (hw n).2.le
    rw [passTime, size, max_eq_left hs, size, max_eq_left ht, ← scaled_wait, epoch_succ,
      finishTime, startTime]
    apply Prod.ext <;> dsimp only <;> congr 1 <;> ring
  | succ i ih =>
    rw [← Nat.add_assoc, recursion]
    change passTime (A.rate * gapTime (n+1+i) w) ((state A (n+1+i) w).val.2 i) = _
    have ht := mul_nonneg A.positive.le (hw (n+1+i)).2.le
    rw [ih,passTime,size,max_eq_left ht,epoch_succ,mul_add,shift_clip _ _ _ ht,
      shift_clip _ _ _ ht]

theorem starts_ordered : Monotone (fun n => startTime A n w) := by
  apply monotone_nat_of_le_succ
  intro n
  have hb := (state A (n+1) w).property.before 0
  rw [stored_job A hw n 0, ← scaled_wait] at hb
  have hx : A.rate * startTime A n w - A.rate * epoch (n+1) w ≤ A.rate * waits A (n+1) w :=
    (le_max_left _ _).trans hb
  change startTime A n w ≤ epoch (n+1) w + waits A (n+1) w
  rw [← mul_le_mul_iff_right₀ A.positive, mul_add, add_comm (A.rate * epoch _ _)]
  exact sub_le_iff_le_add.mp hx

end MGkQueue.Arrivals
