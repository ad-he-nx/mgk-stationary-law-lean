module

public import RankDrift

@[expose] public section

/-!
# Rank bounds at every load

Take y = θ x and h = (1−θ)x in the rank bound and its iteration.
The finite-step version does not require stability. The stationary
version follows from bounded convergence of the two rank rewards.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X) (D : Input)

section Upper
variable (i : Fin (k+1))

lemma rank_gain_upper (y h : ℝ) (v : X) (s : ℝ) :
    M.rankGain i (y+h) v s ≤
      excess h (size s) * M.rankInd (i.val+1) (y+h) v + size s * M.rankInd 0 y v := by
  rw [M.rankInd_zero]
  by_cases hw : y < M.W v
  · rw [above, if_pos hw, mul_one]
    exact (M.rankGain_le _ _ _ _).trans
      (le_add_of_nonneg_left (mul_nonneg (excess_nn _ _) (M.rankInd_nn _ _ _)))
  rw [above, if_neg hw, mul_zero, add_zero]
  have hfull : M.rankGain i (y+h) v s ≤ excess h (size s) := by
    refine (sub_le_self _ (excess_nn _ _)).trans (max_le_max ?_ le_rfl)
    have hrep : replacement (M.work v) s i ≤ M.W v + size s := by
      unfold replacement W
      split
      · exact min_le_left _ _
      · exact le_rfl
    linarith
  by_cases hi : i.val + 1 < k+1
  · rw [rankInd, dif_pos hi]
    by_cases hz : y+h < (M.work v).val ⟨i.val+1,hi⟩
    · simpa only [above, if_pos hz, mul_one] using! hfull
    rw [above, if_neg hz, mul_zero]
    have hrep : replacement (M.work v) s i ≤ y+h := by
      rw [replacement, dif_pos hi]
      exact (min_le_right _ _).trans (le_of_not_gt hz)
    rw [rankGain, excess, max_eq_right (sub_nonpos.mpr hrep)]
    exact sub_nonpos.mpr (excess_nn _ _)
  · simpa only [rankInd, dif_neg hi, mul_one] using! hfull

lemma rank_new_upper {h : ℝ} (hh : 0 ≤ h) (y : ℝ) (v : X) :
    M.rankNew D i (y+h) v ≤
      D.tail h * M.rankInd (i.val+1) (y+h) v + D.load * M.rankInd 0 y v := by
  have h₁ := (D.tail_int hh).mul_const (M.rankInd (i.val+1) (y+h) v)
  have h₂ := D.finiteMean.mul_const (M.rankInd 0 y v)
  have hm := integral_mono (M.rankGain_int D i (y+h) v)
    (h₁.add h₂) (M.rank_gain_upper i y h v)
  simp only [Pi.add_apply] at hm
  rw [integral_add h₁ h₂, integral_mul_const, integral_mul_const] at hm
  exact hm

lemma rank_integral_upper (μ : Measure X) [IsFiniteMeasure μ] {h : ℝ} (hh : 0 ≤ h) (y : ℝ) :
    (∫ v, M.rankNew D i (y+h) v ∂μ) ≤
      D.tail h * M.rankAt μ (i.val+1) (y+h) + D.load * M.rankAt μ 0 y := by
  have h₁ := (M.rankInd_int μ (i.val+1) (y+h)).const_mul (D.tail h)
  have h₂ := (M.rankInd_int μ 0 y).const_mul D.load
  have hm := integral_mono (M.rankNew_int D i (y+h) μ)
    (h₁.add h₂) (M.rank_new_upper D i hh y)
  simp only [Pi.add_apply] at hm
  rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul] at hm
  exact hm

/-- Prefix bound at an arbitrary finite step, with sentinel at the end. -/
theorem rank_bound {y h : ℝ} (hy : 0 ≤ y) (hh : 0 ≤ h) (n : ℕ) :
    (∑ j ∈ Finset.Iic i, M.rankAt (M.law D n) j.val (y+h)) ≤
      D.tail h * M.rankAt (M.law D n) (i.val+1) (y+h) + D.load * M.rankAt (M.law D n) 0 y := by
  rw [← M.rankB_eq]
  exact (M.rank_loss_le D i (add_nonneg hy hh) n).trans (M.rank_integral_upper D i _ hh _)

/-- Prefix bound at stationarity, including laws with infinite mean delay. -/
theorem rank_bound_stationary [MeasurableSingletonClass X] (hs : D.load < capacity k)
    {y h : ℝ} (hy : 0 ≤ y) (hh : 0 ≤ h) :
    (∑ j ∈ Finset.Iic i, M.rankAt (M.stationary D) j.val (y+h)) ≤
      D.tail h * M.rankAt (M.stationary D) (i.val+1) (y+h) + D.load * M.rankAt (M.stationary D) 0 y := by
  letI := M.stationary_prob D hs
  rw [← M.rankB_eq, M.rank_balance D i hs (add_nonneg hy hh)]
  exact M.rank_integral_upper D i _ hh _

end Upper

section Iteration
variable (μ : Measure X) [IsProbabilityMeasure μ]

/-- At each later rank, keep just the largest of the terms on the left. -/
lemma rank_single_iterate {x d c : ℝ} (hd : 0 ≤ d)
    (hb : ∀ i : Fin (k+1), (∑ j ∈ Finset.Iic i, M.rankAt μ j.val x) ≤
      d * M.rankAt μ (i.val+1) x + c)
    {r m : ℕ} (hm : m + r = k+1) :
    M.rankAt μ m x ≤ d^r + c * ∑ l ∈ Finset.range r, d^l := by
  induction r generalizing m with
  | zero =>
    simp only [Nat.add_zero] at hm
    simp [hm, M.rankAt_end]
  | succ r ih =>
    let i : Fin (k+1) := ⟨m, by omega⟩
    have hu := M.rankB_one i x μ
    rw [M.rankB_eq] at hu
    refine (hu.trans (hb i)).trans ?_
    have ht := ih (m := i.val+1) (by change m+1+r = k+1; omega)
    apply (add_le_add (mul_le_mul_of_nonneg_left ht hd) le_rfl).trans
    rw [Finset.sum_range_succ']
    simp_rw [pow_succ', pow_zero, ← Finset.mul_sum]
    exact le_of_eq (by ring)

/-- Keep the entire first sum to retain the factor m+1. -/
lemma rank_sum_iterate {x d c : ℝ} (hd : 0 ≤ d)
    (hb : ∀ i : Fin (k+1), (∑ j ∈ Finset.Iic i, M.rankAt μ j.val x) ≤
      d * M.rankAt μ (i.val+1) x + c)
    (i : Fin (k+1)) :
    (∑ j ∈ Finset.Iic i, M.rankAt μ j.val x) ≤
      d^(k+1-i.val) + c * ∑ l ∈ Finset.range (k+1-i.val), d^l := by
  have ht := M.rank_single_iterate μ hd hb (m := i.val+1) (r := k-i.val) (by omega)
  apply (hb i).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left ht hd) le_rfl).trans
  rw [show k+1-i.val = k-i.val+1 by omega, Finset.sum_range_succ']
  simp_rw [pow_succ', pow_zero, ← Finset.mul_sum]
  exact le_of_eq (by ring)

lemma rank_wait_iterate {x d c : ℝ} (hd : 0 ≤ d)
    (hb : ∀ i : Fin (k+1), (∑ j ∈ Finset.Iic i, M.rankAt μ j.val x) ≤
      d * M.rankAt μ (i.val+1) x + c)
    {m : ℕ} (hm : m ≤ k) :
    (m+1 : ℝ) * M.rankAt μ 0 x ≤ d^(k+1-m) + c * ∑ l ∈ Finset.range (k+1-m), d^l := by
  let i : Fin (k+1) := ⟨m, Nat.lt_succ_of_le hm⟩
  have h := M.rankB_lower i x μ
  rw [M.rankB_eq] at h
  exact h.trans (M.rank_sum_iterate μ hd hb i)

theorem rank_iterate {m : ℕ} (hm : m ≤ k) {y h : ℝ} (hy : 0 ≤ y) (hh : 0 ≤ h) (n : ℕ) :
    (m+1 : ℝ) * M.rankAt (M.law D n) 0 (y+h) ≤
      D.tail h^(k+1-m) + D.load * M.rankAt (M.law D n) 0 y *
        ∑ l ∈ Finset.range (k+1-m), D.tail h^l :=
  M.rank_wait_iterate _ (D.rank_tail_nn h) (fun i => M.rank_bound D i hy hh n) hm

theorem rank_iterate_stationary [MeasurableSingletonClass X] (hs : D.load < capacity k)
    {m : ℕ} (hm : m ≤ k) {y h : ℝ} (hy : 0 ≤ y) (hh : 0 ≤ h) :
    (m+1 : ℝ) * M.rankAt (M.stationary D) 0 (y+h) ≤
      D.tail h^(k+1-m) + D.load * M.rankAt (M.stationary D) 0 y *
        ∑ l ∈ Finset.range (k+1-m), D.tail h^l := by
  letI := M.stationary_prob D hs
  exact M.rank_wait_iterate _ (D.rank_tail_nn h) (fun i => M.rank_bound_stationary D i hs hy hh) hm

end Iteration
end MGkQueue.Model
