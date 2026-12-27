module

public import ConverseCut
public import ConverseCritical

@[expose] public section

/-!
# Recover a remainder bound using finite tail tables

The only information about the stationary law taken as an input is
an upper estimate for its mean. A lower estimate for its capped mean
comes from one finite sum of the tail table.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace MGkQueue
namespace Input
variable (D : Input)

def probeCut (k m : ℕ) (δ : ℕ → ℝ) (n : ℕ) (W H : ℝ) :=
  converseCut δ n H (D.rankProbe k m W H)

def rankRecovery (k m : ℕ) (B θ : ℝ) (L : ℕ → ℝ → ℝ) (δ : ℕ → ℝ) (n : ℕ) (W H : ℝ) :=
  let A := D.probeCut k m δ n W H
  D.recoverRank k m B θ W (W - rankSum L A n) A H

/-- An upper bound for the omitted ordinary integral at level H. -/
def tailRecovery (k m : ℕ) (B θ : ℝ) (L : ℕ → ℝ → ℝ) (δ : ℕ → ℝ) (n : ℕ) (W H : ℝ) :=
  D.rankFactor k (k+1-m) * D.rankRecovery k m B θ L δ n W H

/-- An upper bound for the omitted critical integral at level 2H. -/
def criticalRecovery (k m : ℕ) (B θ : ℝ) (L : ℕ → ℝ → ℝ) (δ : ℕ → ℝ) (n : ℕ) (W H : ℝ) :=
  let Y := D.probeCut k m δ n W H
  2*D.rankFactor k (k+1-m) *
    (D.prefixFactor k m * D.rankRecovery k (m-1) B θ L δ n W Y +
      D.probeFactor * Y * D.rankProbe k m W H)

end Input

namespace Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
variable (M : Model k X) (D : Input) (hs : D.load < capacity k)
variable (hw : M.meanWait (M.stationary D) ≠ ⊤)
include hs hw

lemma realExcess_zero_eq {A : ℝ} (hA : 0 ≤ A) :
    M.realExcess D 0 A = (∫ v, M.W v ∂M.stationary D) - M.cappedWait (M.stationary D) A := by
  letI := M.stationary_prob D hs
  rw [realExcess, cappedWait, ← integral_sub (M.converse_wait_int D hw) (M.cappedWait_int _ hA)]
  apply integral_congr_ae
  refine .of_forall fun v => ?_
  change excess A (M.W v) = M.W v - min (M.W v) A
  rcases le_total (M.W v) A with h | h
  · rw [min_eq_left h, sub_self, excess, max_eq_right (sub_nonpos.mpr h)]
  · rw [min_eq_right h, excess, max_eq_left (sub_nonneg.mpr h)]

lemma realExcess_vanish : Tendsto (M.realExcess D 0) atTop (𝓝 0) := by
  letI := M.stationary_prob D hs
  have hr := M.rankRemainder_vanish (M.stationary D) (a := 0)
    (by rw [M.rankRemainder_wait]; exact hw)
  have he := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hr
  rw [ENNReal.toReal_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with A hA
  have h := M.realExcess_area D hs (l := 0) (M.converse_wait_int D hw) hA
  rw [Fin.val_zero] at h
  rw [Function.comp_apply, h, ENNReal.toReal_ofReal (M.realExcess_nn D 0 A)]

variable {L : ℕ → ℝ → ℝ} {δ : ℕ → ℝ} (T : TailTable (M.waitTail (M.stationary D)) L δ)
include T

theorem grid_excess_upper {A W : ℝ} (hA : 0 ≤ A)
    (hW : (∫ v, M.W v ∂M.stationary D) ≤ W) (n : ℕ) :
    M.realExcess D 0 A ≤ W - rankSum L A n := by
  letI := M.stationary_prob D hs
  rw [M.realExcess_zero_eq D hs hw hA]
  exact sub_le_sub hW (M.rankSum_bounds _ T hA n).2.1

theorem grid_excess_vanish {A W : ℕ → ℝ}
    (hA : ∀ n, 0 ≤ A n) (ha : Tendsto A atTop atTop)
    (he : Tendsto (fun n => rankAllowance δ (A n) n) atTop (𝓝 0))
    (hW : Tendsto W atTop (𝓝 (∫ v, M.W v ∂M.stationary D))) :
    Tendsto (fun n => W n - rankSum L (A n) n) atTop (𝓝 0) := by
  letI := M.stationary_prob D hs
  have hh := (hW.sub_const (∫ v, M.W v ∂M.stationary D)).add
    ((M.realExcess_vanish D hs hw).comp ha)
  rw [sub_self, zero_add] at hh
  have hu := hh.add he
  rw [add_zero] at hu
  refine hh.squeeze hu (fun n => ?_) (fun n => ?_)
  · simp only [Function.comp_apply, M.realExcess_zero_eq D hs hw (hA n)]
    linarith only [(M.rankSum_bounds _ T (hA n) n).2.1]
  · simp only [Function.comp_apply, M.realExcess_zero_eq D hs hw (hA n)]
    linarith only [(M.rankSum_bounds _ T (hA n) n).2.2]

theorem tail_recovery_bound {m : ℕ} (hm : m ≤ k)
    {B θ W H : ℝ} (hB : 0 ≤ B) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hb : (m:ℝ)*(1+θ) < D.transferMean B)
    (hW : (∫ v, M.W v ∂M.stationary D) ≤ W) (hH : 0 < H) (n : ℕ) :
    D.tailPower (k+1-m) H ≤ ENNReal.ofReal (D.tailRecovery k m B θ L δ n W H) := by
  have hW₀ := (integral_nonneg (μ := M.stationary D) M.W_nn).trans hW
  have hA := (T.converseCut_pos n hH (D.rankProbe_nn k m hW₀ hH)).le
  exact M.recover_tail D hs hm hw hB hθ hθ1 hb hW (M.grid_excess_upper D hs hw T hA hW n)
    hA (min_le_left _ _) hH

theorem critical_recovery_bound {m : ℕ}
    (hm : D.load = (m:ℝ)) (hm₀ : 0 < m) (hm₁ : m ≤ k)
    {B θ W H : ℝ} (hB : 0 ≤ B) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hb : ((m-1:ℕ):ℝ)*(1+θ) < D.transferMean B)
    (hW : (∫ v, M.W v ∂M.stationary D) ≤ W) (hH : 0 < H) (n : ℕ) :
    D.criticalPower (k+1-m) (2*H) ≤ ENNReal.ofReal (D.criticalRecovery k m B θ L δ n W H) := by
  have hW₀ := (integral_nonneg (μ := M.stationary D) M.W_nn).trans hW
  have hY := T.converseCut_pos n hH (D.rankProbe_nn k m hW₀ hH)
  have hA := (T.converseCut_pos n hY (D.rankProbe_nn k (m-1) hW₀ hY)).le
  exact M.recover_critical D hs hm hm₀ hm₁ hw hB hθ hθ1 hb hW
    (M.grid_excess_upper D hs hw T hA hW n) hA (min_le_left _ _) hY hH

end Model
end MGkQueue

