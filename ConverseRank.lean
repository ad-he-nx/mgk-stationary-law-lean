module

public import ConverseTransfer

@[expose] public section

/-!
# Numerical recovery of a discarded power integral

Given an upper bound `W` on the scaled mean wait and an upper bound `U`
on its mean excess beyond `A`, all the right-hand sides use only those
two numbers and the service law. The extra summand `U` covers rank zero,
which has no preceding ranks.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace MGkQueue

namespace Input
variable (D : Input)

/-- Upper bound on the probability that rank `m` exceeds `H > 0`. -/
def rankProbe (k m : ℕ) (W H : ℝ) :=
  D.tail (H/2) ^ (k+1-m) + D.rankCoeff (k+1-m) (1/2) 0 * (W / (H/2))

/-- The factor left by the transfer potential. -/
def transferFactor (m : ℕ) (B θ : ℝ) :=
  D.transferMean B / θ / (D.transferMean B - (m:ℝ)*(1+θ))

/-- Bound on the excess mean of rank `m` above `H`. -/
def recoverRank (k m : ℕ) (B θ W U A H : ℝ) :=
  U + D.transferFactor m B θ * (U + (A+B)*D.rankProbe k m W H)

/-- Bound on the discarded integrated tail power above `H`. -/
def recoverTail (k m : ℕ) (B θ W U A H : ℝ) :=
  D.rankFactor k (k+1-m) * D.recoverRank k m B θ W U A H

lemma rankProbe_nn (k m : ℕ) {W H : ℝ} (hW : 0 ≤ W) (hH : 0 < H) :
    0 ≤ D.rankProbe k m W H :=
  add_nonneg (pow_nonneg (D.rank_tail_nn _) _)
    (mul_nonneg (D.rankCoeff_nn _ _ _) (div_nonneg hW (half_pos hH).le))

lemma transferFactor_pos {m : ℕ} {B θ : ℝ} (hθ : 0 < θ)
    (hb : (m:ℝ)*(1+θ) < D.transferMean B) : 0 < D.transferFactor m B θ :=
  div_pos (div_pos (lt_of_le_of_lt (by positivity) hb) hθ) (sub_pos.mpr hb)

end Input

namespace Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
variable (M : Model k X) (D : Input)

/-- Half-scale rank bound with Markov's inequality at the least workload. -/
theorem rank_probe_bound (hs : D.load < capacity k) {m : ℕ} (hm : m ≤ k)
    (hw : M.meanWait (M.stationary D) ≠ ⊤)
    {W H : ℝ} (hW : (∫ v, M.W v ∂M.stationary D) ≤ W) (hH : 0 < H) :
    M.rankAt (M.stationary D) m H ≤ D.rankProbe k m W H := by
  letI := M.stationary_prob D hs
  apply (M.rank_half_point D hs hm hH.le).trans
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (D.rankCoeff_nn _ _ _))
  rw [le_div_iff₀ (half_pos hH), rankAt, ← integral_mul_const]
  refine le_trans (integral_mono ((M.rankInd_int _ _ _).mul_const _)
    (M.converse_wait_int D hw) ?_) hW
  intro v
  dsimp only
  rw [M.rankInd_zero, above]
  split
  · rw [one_mul]; exact le_of_lt ‹_›
  · rw [zero_mul]; exact M.W_nn _

/-- An uncapped local transfer estimate for every positive target rank. -/
theorem rank_local_bound (hs : D.load < capacity k) (i l : Fin (k+1))
    (hil : i.val + 1 = l.val) (hw : M.meanWait (M.stationary D) ≠ ⊤)
    {B θ A H : ℝ} (hB : 0 ≤ B) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hb : (l.val:ℝ)*(1+θ) < D.transferMean B) (hA : 0 ≤ A) (hH : 0 ≤ H) :
    M.rankRemainder (M.stationary D) l.val H ≤
      ENNReal.ofReal (D.transferFactor l.val B θ *
        (M.realExcess D 0 A + (A+B)*M.rankAt (M.stationary D) l.val H)) := by
  letI := M.stationary_prob D hs
  have he := M.zone_limit l (M.stationary D) H measurable_id monotone_id
  rw [M.rankRemainder_excess _ l]
  refine he.le.trans (iSup_le fun K => ?_)
  have hK := (Nat.cast_nonneg K : 0 ≤ (K:ℝ))
  simp only [id_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal (M.zone_int l _ H hK)
    (.of_forall fun _ => Converse.zone_nn _ _ hK _)]
  apply ENNReal.ofReal_le_ofReal
  have h := M.converse_balance D hs i l hil hθ hθ1 hH hK hB hA hw
  rw [mul_comm] at h
  refine ((le_div_iff₀ (sub_pos.mpr hb)).mpr h).trans_eq ?_
  unfold Input.transferFactor
  ring

/-- If the auxiliary cutoff is below the rank cutoff, no rank with
index less than the load is excluded, even when the load is below one. -/
theorem recover_rank (hs : D.load < capacity k) {m : ℕ} (hm : m ≤ k)
    (hw : M.meanWait (M.stationary D) ≠ ⊤)
    {B θ W U A H : ℝ} (hB : 0 ≤ B) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hb : (m:ℝ)*(1+θ) < D.transferMean B)
    (hW : (∫ v, M.W v ∂M.stationary D) ≤ W) (hU : M.realExcess D 0 A ≤ U)
    (hA : 0 ≤ A) (hAH : A ≤ H) (hH : 0 < H) :
    M.rankRemainder (M.stationary D) m H ≤
      ENNReal.ofReal (D.recoverRank k m B θ W U A H) := by
  letI := M.stationary_prob D hs
  have hU₀ := (M.realExcess_nn D 0 A).trans hU
  have hp := D.transferFactor_pos hθ hb
  have hq := M.rank_probe_bound D hs hm hw hW hH
  unfold Input.recoverRank
  by_cases hm0 : m = 0
  · subst m
    apply (M.rankRemainder_anti _ _ hAH).trans
    have he := M.realExcess_area D hs (l := 0) (M.converse_wait_int D hw) hA
    rw [Fin.val_zero] at he
    rw [he]
    exact ENNReal.ofReal_le_ofReal (hU.trans (le_add_of_nonneg_right
      (mul_nonneg hp.le (add_nonneg hU₀
        (mul_nonneg (add_nonneg hA hB) ((M.rankAt_nn _ _ _).trans hq))))))
  · let i : Fin (k+1) := ⟨m-1, by omega⟩
    let l : Fin (k+1) := ⟨m, Nat.lt_succ_of_le hm⟩
    have hil : i.val + 1 = l.val := by dsimp [i,l]; omega
    apply (M.rank_local_bound D hs i l hil hw hB hθ hθ1 hb hA hH.le).trans
    apply ENNReal.ofReal_le_ofReal
    exact le_add_of_nonneg_of_le hU₀ (mul_le_mul_of_nonneg_left
      (add_le_add hU (mul_le_mul_of_nonneg_left hq (add_nonneg hA hB))) hp.le)

/-- Recover the omitted power integral, with no unknown rank moments
or stationary probabilities in the certificate. -/
theorem recover_tail (hs : D.load < capacity k) {m : ℕ} (hm : m ≤ k)
    (hw : M.meanWait (M.stationary D) ≠ ⊤)
    {B θ W U A H : ℝ} (hB : 0 ≤ B) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hb : (m:ℝ)*(1+θ) < D.transferMean B)
    (hW : (∫ v, M.W v ∂M.stationary D) ≤ W) (hU : M.realExcess D 0 A ≤ U)
    (hA : 0 ≤ A) (hAH : A ≤ H) (hH : 0 < H) :
    D.tailPower (k+1-m) H ≤ ENNReal.ofReal (D.recoverTail k m B θ W U A H) := by
  unfold Input.recoverTail
  rw [ENNReal.ofReal_mul (D.rankFactor_pos _ _).le]
  exact (M.rank_integral_lower D hs (m := m) (r := k+1-m) (by omega) hH.le).trans
    (mul_le_mul_right (M.recover_rank D hs hm hw hB hθ hθ1 hb hW hU hA hAH hH) _)

end Model
end MGkQueue

