module

public import ConverseBalance

@[expose] public section

/-!
# Numerical recovery of the discarded critical integral

A lower prefix contributes its excess mean above an auxiliary cutoff
`Y`. The higher rank enters only through an explicit probability bound
at `H`. The estimate controls the integral starting at `2*H`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace MGkQueue
namespace Input
variable (D : Input)

/-- Bound for the integer-load critical integral beyond twice `H`. -/
def recoverCritical (k m : ℕ) (B θ W U A Y H : ℝ) :=
  2*D.rankFactor k (k+1-m) *
    (D.prefixFactor k m * D.recoverRank k (m-1) B θ W U A Y +
      D.probeFactor * Y * D.rankProbe k m W H)

lemma recoverRank_nn {k m : ℕ} {B θ W U A H : ℝ} (hB : 0 ≤ B)
    (hθ : 0 < θ) (hb : (m:ℝ)*(1+θ) < D.transferMean B)
    (hW : 0 ≤ W) (hU : 0 ≤ U) (hA : 0 ≤ A) (hH : 0 < H) :
    0 ≤ D.recoverRank k m B θ W U A H :=
  add_nonneg hU (mul_nonneg (D.transferFactor_pos hθ hb).le
    (add_nonneg hU (mul_nonneg (add_nonneg hA hB) (D.rankProbe_nn _ _ hW hH))))

end Input
namespace Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
variable (M : Model k X) (D : Input)

/-- Recover the omitted critical integral from only service information,
an upper bound on the scaled mean, and an upper bound on its remainder. -/
theorem recover_critical (hs : D.load < capacity k) {m : ℕ}
    (hm : D.load = (m:ℝ)) (hm₀ : 0 < m) (hm₁ : m ≤ k)
    (hw : M.meanWait (M.stationary D) ≠ ⊤)
    {B θ W U A Y H : ℝ} (hB : 0 ≤ B) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hb : ((m-1:ℕ):ℝ)*(1+θ) < D.transferMean B)
    (hW : (∫ v, M.W v ∂M.stationary D) ≤ W) (hU : M.realExcess D 0 A ≤ U)
    (hA : 0 ≤ A) (hAY : A ≤ Y) (hY : 0 < Y) (hH : 0 < H) :
    D.criticalPower (k+1-m) (2*H) ≤
      ENNReal.ofReal (D.recoverCritical k m B θ W U A Y H) := by
  letI := M.stationary_prob D hs
  let i : Fin (k+1) := ⟨m-1, by omega⟩
  let l : Fin (k+1) := ⟨m, by omega⟩
  have hil : i.val + 1 = l.val := by dsimp [i,l]; omega
  have ha : 0 < D.load := by rw [hm]; positivity
  have hai : (i.val:ℝ) < D.load := by rw [hm, Nat.cast_lt]; dsimp [i]; omega
  have hi := M.transfer_rank D hs i hai hw
  have hq := M.rank_probe_bound D hs hm₁ hw hW hH
  have hW₀ := (integral_nonneg (μ := M.stationary D) M.W_nn).trans hW
  have hU₀ := (M.realExcess_nn D 0 A).trans hU
  have hr := M.recover_rank D hs (m := i.val) (Nat.le_of_lt_succ i.isLt)
    hw hB hθ hθ1 hb hW hU hA hAY hY
  rw [M.realExcess_area D hs hi hY.le] at hr
  have ht := (ENNReal.ofReal_le_ofReal_iff
    (D.recoverRank_nn (k := k) hB hθ hb hW₀ hU₀ hA hY)).mp hr
  have he := M.rankPhi_balance D i l hs ha hil hm hi hH.le hY.le
  unfold Input.recoverCritical
  rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) (D.rankFactor_pos _ _).le)]
  refine (M.critical_shift_lower D l hs ha hH.le).trans (mul_le_mul_right (he.trans ?_) _)
  exact ENNReal.ofReal_le_ofReal (add_le_add (mul_le_mul_of_nonneg_left ht
    (D.prefixFactor_nn _ _)) (mul_le_mul_of_nonneg_left hq (mul_nonneg D.probeFactor_nn hY.le)))

end Model
end MGkQueue

