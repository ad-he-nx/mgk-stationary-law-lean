module

public import ConverseLimit
public import ConverseQuadrature

@[expose] public section

/-!
# Unified recovery of the discarded scalar service integral

The only parameter search is for a finite service cap whose truncated
mean still strictly exceeds the largest integer below the load. At zero
load the integral and all error terms are set to zero.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace MGkQueue
namespace Input
variable (D : Input)

def recoveryIndex :=
  if D.load = (⌊D.load⌋₊:ℝ) then ⌊D.load⌋₊-1 else ⌊D.load⌋₊

def recoveryPass (B : ℕ) : Prop :=
  D.load = 0 ∨ (D.recoveryIndex:ℝ) < D.transferMean B

def recoveryTheta (B : ℕ) :=
  min 1 ((D.transferMean B - D.recoveryIndex)/(D.recoveryIndex+1:ℝ))

theorem recoveryPass_eventually : ∀ᶠ B in atTop, D.recoveryPass B := by
  by_cases hz : D.load = 0
  · exact .of_forall fun _ => .inl hz
  have ha := lt_of_le_of_ne D.load_nn (Ne.symm hz)
  have he : (D.recoveryIndex:ℝ) < D.load := by
    unfold recoveryIndex
    split_ifs with hm
    · have hp : 0 < ⌊D.load⌋₊ := (Nat.cast_pos (α := ℝ)).mp (hm ▸ ha)
      exact lt_of_lt_of_eq (Nat.cast_lt.mpr (by omega : ⌊D.load⌋₊-1 < ⌊D.load⌋₊)) hm.symm
    · exact lt_of_le_of_ne (Nat.floor_le D.load_nn) (Ne.symm hm)
  have ht := D.rank_tail_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr he))] with B hB
  refine Or.inr ?_
  rw [D.transferMean_eq (Nat.cast_nonneg B)]
  exact lt_sub_comm.mp hB

lemma recoveryTheta_spec (ha : 0 < D.load) {B : ℕ} (hB : D.recoveryPass B) :
    0 < D.recoveryTheta B ∧ D.recoveryTheta B ≤ 1 ∧
      (D.recoveryIndex:ℝ) * (1+D.recoveryTheta B) < D.transferMean B := by
  have h := hB.resolve_left ha.ne'
  have hp : 0 < (D.recoveryIndex+1:ℝ) := by positivity
  have hθ : 0 < D.recoveryTheta B := lt_min zero_lt_one (div_pos (sub_pos.mpr h) hp)
  have hθ' := (le_div_iff₀ hp).mp
    (show D.recoveryTheta B ≤ (D.transferMean B - D.recoveryIndex)/(D.recoveryIndex+1:ℝ)
      from min_le_right _ _)
  exact ⟨hθ, min_le_left _ _, by linarith⟩

/-- At stage n, recover the integral beyond n+1 in the coordinate in
which the scalar test is expressed. The mean estimate W is normalized. -/
def testRecovery (k B : ℕ) (L : ℕ → ℝ → ℝ) (δ : ℕ → ℝ) (n : ℕ) (W : ℝ) : ℝ≥0∞ :=
  let m := ⌊D.load⌋₊
  if D.load = 0 then 0
  else if D.load = (m:ℝ) then
    ENNReal.ofReal (D.criticalRecovery k m B (D.recoveryTheta B) L δ n W
      (D.invPhi (n+1:ℝ)/2))
  else ENNReal.ofReal (D.tailRecovery k m B (D.recoveryTheta B) L δ n W (n+1:ℝ))

lemma testRecovery_finite (k B : ℕ) (L : ℕ → ℝ → ℝ) (δ : ℕ → ℝ) (n : ℕ) (W : ℝ) :
    D.testRecovery k B L δ n W ≠ ⊤ := by
  simp only [testRecovery]
  split_ifs
  · exact ENNReal.zero_ne_top
  · exact ENNReal.ofReal_ne_top
  · exact ENNReal.ofReal_ne_top

end Input
namespace Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
variable (M : Model k X) (D : Input) (hs : D.load < capacity k)
variable (hw : M.meanWait (M.stationary D) ≠ ⊤)
variable {L : ℕ → ℝ → ℝ} {δ : ℕ → ℝ} (T : TailTable (M.waitTail (M.stationary D)) L δ)
include hs hw T

theorem testRecovery_bound {B : ℕ} (hB : D.recoveryPass B) {W : ℝ}
    (hW : (∫ v, M.W v ∂M.stationary D) ≤ W) (n : ℕ) :
    D.testRemainder (k+1) (n+1:ℝ) ≤ D.testRecovery k B L δ n W := by
  simp only [Input.testRecovery]
  by_cases hz : D.load = 0
  · simp [hz, Input.testRemainder, Input.testFunction]
  rw [if_neg hz]
  have ha := lt_of_le_of_ne D.load_nn (Ne.symm hz)
  have hm := D.floor_le_index hs
  obtain ⟨hθ,hθ',hb⟩ := D.recoveryTheta_spec ha hB
  by_cases he : D.load = (⌊D.load⌋₊:ℝ)
  · have hm₀ : 0 < ⌊D.load⌋₊ := (Nat.cast_pos (α := ℝ)).mp (he ▸ ha)
    rw [Input.recoveryIndex, if_pos he] at hb
    rw [if_pos he, D.testRemainder_critical ha he]
    have h := M.critical_recovery_bound D hs hw T he hm₀ hm (Nat.cast_nonneg B)
      hθ hθ' hb hW (half_pos (D.invPhi_pos ha (show 0 < (n:ℝ)+1 by positivity))) n
    rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  · rw [Input.recoveryIndex, if_neg he] at hb
    rw [if_neg he, D.testRemainder_tail ha he]
    exact M.tail_recovery_bound D hs hw T hm (Nat.cast_nonneg B) hθ hθ' hb hW
      (by positivity) n

theorem testRecovery_limit (B : ℕ) {W : ℕ → ℝ} (hW : ∀ n, 0 ≤ W n)
    (hw' : Tendsto W atTop (𝓝 (∫ v, M.W v ∂M.stationary D))) :
    Tendsto (fun n => D.testRecovery k B L δ n (W n)) atTop (𝓝 0) := by
  simp only [Input.testRecovery]
  by_cases hz : D.load = 0
  · simp [hz]
  simp only [if_neg hz]
  have ha := lt_of_le_of_ne D.load_nn (Ne.symm hz)
  have hm := D.floor_le_index hs
  by_cases he : D.load = (⌊D.load⌋₊:ℝ)
  · simp only [if_pos he]
    have ht := ((D.invPhi_atTop ha).comp Input.testHeight_limit).atTop_div_const
      (by norm_num : (0:ℝ) < 2)
    simpa only [ENNReal.ofReal_zero] using! ENNReal.tendsto_ofReal
      (M.critical_recovery_limit D hs hw T hm B (D.recoveryTheta B) hW hw'
        (fun n => half_pos (D.invPhi_pos ha (by positivity))) ht)
  · simp only [if_neg he]
    simpa only [ENNReal.ofReal_zero] using! ENNReal.tendsto_ofReal
      (M.tail_recovery_limit D hs hw T hm B (D.recoveryTheta B) hW hw'
        (fun n => by positivity) Input.testHeight_limit)

end Model
end MGkQueue

