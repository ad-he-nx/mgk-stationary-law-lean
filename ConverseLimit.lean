module

public import ConverseGrid

@[expose] public section

/-!
# Termination of the converse numerical certificates

Any positive sequence of requested truncation heights tending to
infinity works. At the same stages the available upper estimates of
the mean need only converge, with no specified rate.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace MGkQueue.Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
variable (M : Model k X) (D : Input) (hs : D.load < capacity k)
variable (hw : M.meanWait (M.stationary D) ≠ ⊤)
variable {L : ℕ → ℝ → ℝ} {δ : ℕ → ℝ} (T : TailTable (M.waitTail (M.stationary D)) L δ)
variable {m : ℕ} (hm : m ≤ k) (B θ : ℝ)
variable {W H : ℕ → ℝ} (hW : ∀ n, 0 ≤ W n)
    (hw' : Tendsto W atTop (𝓝 (∫ v, M.W v ∂M.stationary D)))
    (hH : ∀ n, 0 < H n) (hh : Tendsto H atTop atTop)
include hs hw T hm hW hw' hH hh

lemma rank_recovery_limit :
    Tendsto (fun n => D.rankRecovery k m B θ L δ n (W n) (H n)) atTop (𝓝 0) := by
  let P (n : ℕ) := D.rankProbe k m (W n) (H n)
  let A (n : ℕ) := D.probeCut k m δ n (W n) (H n)
  have hP (n : ℕ) : 0 ≤ P n := D.rankProbe_nn _ _ (hW n) (hH n)
  have hp := D.rankProbe_vanish hm hw' hh
  have hA (n : ℕ) : 0 ≤ A n := (T.converseCut_pos n (hH n) (hP n)).le
  have ha : Tendsto A atTop atTop := T.converseCut_limit hh hP hp
  obtain ⟨he,hc⟩ := T.converseCut_vanish hH hP hp
  have hu := M.grid_excess_vanish D hs hw T hA ha he hw'
  have hg : Tendsto (fun n => (A n + B)*P n) atTop (𝓝 0) := by
    simp_rw [add_mul]
    simpa only [mul_zero, add_zero] using! hc.add (hp.const_mul B)
  simpa only [add_zero, mul_zero] using!
    hu.add ((hu.add hg).const_mul (D.transferFactor m B θ))

/-- The noninteger certificate shrinks to zero even with arbitrarily
slow convergence of the upper estimates for the mean. -/
theorem tail_recovery_limit :
    Tendsto (fun n => D.tailRecovery k m B θ L δ n (W n) (H n)) atTop (𝓝 0) := by
  simpa only [mul_zero] using! (M.rank_recovery_limit D hs hw T hm B θ hW hw' hH hh).const_mul
    (D.rankFactor k (k+1-m))

/-- The critical certificate has the same convergence guarantee, with
two nested auxiliary cutoffs and still only one grid sum. -/
theorem critical_recovery_limit :
    Tendsto (fun n => D.criticalRecovery k m B θ L δ n (W n) (H n)) atTop (𝓝 0) := by
  let P (n : ℕ) := D.rankProbe k m (W n) (H n)
  let Y (n : ℕ) := D.probeCut k m δ n (W n) (H n)
  have hP (n : ℕ) : 0 ≤ P n := D.rankProbe_nn _ _ (hW n) (hH n)
  have hp := D.rankProbe_vanish hm hw' hh
  have hY (n : ℕ) : 0 < Y n := T.converseCut_pos n (hH n) (hP n)
  have hy : Tendsto Y atTop atTop := T.converseCut_limit hh hP hp
  have hc : Tendsto (fun n => Y n * P n) atTop (𝓝 0) := (T.converseCut_vanish hH hP hp).2
  have ht := M.rank_recovery_limit D hs hw T (m := m-1) (by omega) B θ hW hw' hY hy
  have hq : Tendsto (fun n => D.probeFactor * Y n * P n) atTop (𝓝 0) := by
    simp_rw [mul_assoc]
    simpa only [mul_zero] using! hc.const_mul D.probeFactor
  simpa only [add_zero, mul_zero] using!
    ((ht.const_mul (D.prefixFactor k m)).add hq).const_mul (2*D.rankFactor k (k+1-m))

end MGkQueue.Model

