module

public import RankBound

@[expose] public section

/-!
# A stationary lower bound on each ranked workload

In the exact rank balance discard the service above a second threshold.
Choose that threshold to halve the integrated service tail. Iterating
then costs a constant at each rank and requires no regularity of the law.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue
namespace Input
variable (D : Input)

lemma rank_tail_int (x : ℝ) : Integrable (fun s => excess x (size s)) D.G := by
  refine (D.finiteMean.add (integrable_const |x|)).mono'
    (by unfold size excess; fun_prop) (.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (excess_nn _ _), Pi.add_apply]
  apply max_le
  · linarith [neg_le_abs x]
  · exact add_nonneg (size_nn _) (abs_nonneg _)

lemma rank_tail_anti : Antitone D.tail := by
  intro x y h
  exact integral_mono (D.rank_tail_int y) (D.rank_tail_int x) fun _ =>
    max_le_max (sub_le_sub le_rfl h) le_rfl

lemma rank_tail_shift (x y : ℝ) : D.tail x ≤ D.tail y + |x-y| := by
  unfold tail
  have he : (∫ _ : ℝ, |x-y| ∂D.G) = |x-y| := avg_const _
  rw [← he, ← integral_add (D.rank_tail_int y) (integrable_const _)]
  refine integral_mono (D.rank_tail_int x) ((D.rank_tail_int y).add (integrable_const _)) ?_
  intro s
  change excess x (size s) ≤ excess y (size s) + |x-y|
  apply max_le
  · linarith [neg_le_abs (x-y), show size s - y ≤ excess y (size s) from le_max_left _ _]
  · exact add_nonneg (excess_nn _ _) (abs_nonneg _)

lemma rank_tail_continuous : Continuous D.tail := by
  apply LipschitzWith.continuous (K := 1)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  have h := D.rank_tail_shift y x
  rw [abs_sub_comm y x] at h
  exact abs_le.mpr ⟨by linarith, by linarith [D.rank_tail_shift x y]⟩

lemma rank_tail_zero : Tendsto D.tail atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => .of_forall fun t => hb.trans_le (D.rank_tail_nn t), ?_⟩
  intro b hb
  obtain ⟨y,_,hy⟩ := D.small_tail hb
  filter_upwards [eventually_ge_atTop y] with t ht
  exact (D.rank_tail_anti ht).trans_lt hy

lemma rank_half_tail (x : ℝ) : ∃ y, x ≤ y ∧ D.tail y = D.tail x / 2 := by
  rcases (D.rank_tail_nn x).eq_or_lt with he|hp
  · exact ⟨x,le_rfl,by rw [← he, zero_div]⟩
  obtain ⟨z,_,hz⟩ := D.small_tail (half_pos hp)
  have hxz : x ≤ z := le_of_not_gt fun h => by linarith [D.rank_tail_anti h.le]
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc' hxz D.rank_tail_continuous.continuousOn
    (show D.tail x/2 ∈ Icc (D.tail z) (D.tail x) from ⟨hz.le, by linarith⟩)
  exact ⟨y,hy.1,he⟩

/-- A finite constant, independent of the threshold. -/
def rankFactor (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => rankFactor k n * (capacity k + D.load) * 2^(n+1)

lemma rankFactor_pos (k n : ℕ) : 0 < D.rankFactor k n := by
  induction n with
  | zero => rw [rankFactor]; exact zero_lt_one
  | succ n ih =>
    rw [rankFactor]
    exact mul_pos (mul_pos ih (add_pos_of_pos_of_nonneg (cap_pos _) D.load_nn)) (by positivity)
end Input

namespace Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X) (D : Input)

private lemma excess_two {x y u : ℝ} (h : x ≤ y) :
    excess x u - excess y u ≤ excess x (min u y) := by
  rcases le_total u y with hu|hu
  · rw [min_eq_left hu]
    exact sub_le_self _ (excess_nn _ _)
  · rw [min_eq_right hu]
    unfold excess
    rw [max_eq_left (sub_nonneg.mpr (h.trans hu)), max_eq_left (sub_nonneg.mpr hu),
      max_eq_left (sub_nonneg.mpr h)]
    linarith

lemma rank_gain_lower (i : Fin (k+1)) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (v : X) (s : ℝ) :
    (excess x (size s) - excess y (size s)) * M.rankInd (i.val+1) y v -
      size s * M.rankInd 0 x v ≤ M.rankGain i x v s := by
  rw [M.rankInd_zero]
  by_cases hw : x < M.W v
  · rw [above, if_pos hw, mul_one]
    have hn : 0 ≤ excess x (size s) - excess y (size s) :=
      sub_nonneg.mpr (max_le_max (sub_le_sub le_rfl hxy) le_rfl)
    apply le_trans _ (M.rankGain_nn _ _ _ _)
    apply sub_nonpos.mpr
    exact (mul_le_of_le_one_right hn (M.rankInd_le _ _ _)).trans
      ((sub_le_self _ (excess_nn _ _)).trans (excess_le hx (size_nn _)))
  rw [above, if_neg hw, mul_zero, sub_zero, rankGain,
    show excess x (M.W v) = 0 from max_eq_right (sub_nonpos.mpr (le_of_not_gt hw)), sub_zero]
  have hw' : size s ≤ (M.work v).val 0 + size s := le_add_of_nonneg_left (M.W_nn v)
  by_cases hi : i.val + 1 < k+1
  · rw [rankInd, dif_pos hi, replacement, dif_pos hi]
    by_cases hz : y < (M.work v).val ⟨i.val+1,hi⟩
    · rw [above, if_pos hz, mul_one]
      exact (excess_two hxy).trans (excess_mono _ (min_le_min hw' hz.le))
    · rw [above, if_neg hz, mul_zero]
      exact excess_nn _ _
  · rw [rankInd, dif_neg hi, mul_one, replacement, dif_neg hi]
    exact (sub_le_self _ (excess_nn _ _)).trans (excess_mono _ hw')

lemma rank_new_lower (i : Fin (k+1)) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (v : X) :
    (D.tail x - D.tail y) * M.rankInd (i.val+1) y v -
      D.load * M.rankInd 0 x v ≤ M.rankNew D i x v := by
  have ht := (D.tail_int hx).sub (D.tail_int (hx.trans hxy))
  have h₁ := ht.mul_const (M.rankInd (i.val+1) y v)
  have h₂ := D.finiteMean.mul_const (M.rankInd 0 x v)
  have hm := integral_mono (h₁.sub h₂) (M.rankGain_int D i x v)
    (M.rank_gain_lower i hx hxy v)
  simp only [Pi.sub_apply] at hm h₁
  rw [integral_sub h₁ h₂, integral_mul_const, integral_mul_const,
    integral_sub (D.tail_int hx) (D.tail_int (hx.trans hxy))] at hm
  exact hm

variable [MeasurableSingletonClass X]

theorem rank_lower_step (hs : D.load < capacity k) (i : Fin (k+1))
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (D.tail x - D.tail y) * M.rankAt (M.stationary D) (i.val+1) y ≤
      (capacity k + D.load) * M.rankAt (M.stationary D) i.val x := by
  letI := M.stationary_prob D hs
  have h₁ := (M.rankInd_int (M.stationary D) (i.val+1) y).const_mul (D.tail x-D.tail y)
  have h₂ := (M.rankInd_int (M.stationary D) 0 x).const_mul D.load
  have hm := integral_mono (h₁.sub h₂) (M.rankNew_int D i x (M.stationary D))
    (M.rank_new_lower D i hx hxy)
  simp only [Pi.sub_apply] at hm
  rw [integral_sub h₁ h₂, integral_const_mul, integral_const_mul, ← M.rank_balance D i hs hx] at hm
  rw [add_mul]
  apply (sub_le_iff_le_add.mp hm).trans
  refine add_le_add ((M.rankB_upper i x _).trans ?_)
    (mul_le_mul_of_nonneg_left (M.rankAt_mono _ (Nat.zero_le _) x) D.load_nn)
  apply mul_le_mul_of_nonneg_right _ (M.rankAt_nn _ _ _)
  unfold capacity
  exact_mod_cast i.isLt

/-- A distribution-free stationary lower bound at every rank. -/
theorem rank_power_lower (hs : D.load < capacity k) {m r : ℕ} (hm : m+r = k+1)
    {x : ℝ} (hx : 0 ≤ x) :
    D.tail x ^ r ≤ D.rankFactor k r * M.rankAt (M.stationary D) m x := by
  letI := M.stationary_prob D hs
  induction r generalizing m x with
  | zero =>
    simp only [Nat.add_zero] at hm
    simp [Input.rankFactor, hm, M.rankAt_end]
  | succ r ih =>
    let i : Fin (k+1) := ⟨m, by omega⟩
    obtain ⟨y,hxy,hy⟩ := D.rank_half_tail x
    have he : D.tail x = D.tail y * 2 := by linarith
    have ht := ih (m := i.val+1) (by change m+1+r = k+1; omega) (hx.trans hxy)
    have hu := M.rank_lower_step D hs i hx hxy
    rw [show D.tail x - D.tail y = D.tail y by linarith] at hu
    calc
      _ = (D.tail y ^ r * D.tail y) * 2^(r+1) := by rw [he, mul_pow, pow_succ (D.tail y)]
      _ ≤ (D.rankFactor k r * M.rankAt (M.stationary D) (i.val+1) y * D.tail y) * 2^(r+1) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (D.rank_tail_nn _))
          (by positivity)
      _ = D.rankFactor k r * (D.tail y * M.rankAt (M.stationary D) (i.val+1) y) * 2^(r+1) := by ring
      _ ≤ D.rankFactor k r * ((capacity k + D.load) * M.rankAt (M.stationary D) i.val x) *
          2^(r+1) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hu (D.rankFactor_pos _ _).le) (by positivity)
      _ = _ := by
        rw [Input.rankFactor]
        change D.rankFactor k r * ((capacity k + D.load) * M.rankAt (M.stationary D) m x) *
            2^(r+1) = _
        ring

end Model
end MGkQueue
