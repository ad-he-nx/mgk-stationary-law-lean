module

public import CriticalNecessaryGain

@[expose] public section

/-!
# Necessity of the critical-scale integral at integer load

The potential and its loss rate are bounded at each fixed cutoff.
We use invariance on their sum. The resulting bound is uniform in
the cutoff, so monotone convergence gives the critical-scale moment
even when the critical workload itself has infinite mean.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace MGkQueue.Model
open Critical
variable {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X) (D : Input)
variable [MeasurableSingletonClass X]

/-- At each cutoff, integrate the one-step estimate over the
stationary state and cancel the bounded reward. -/
theorem critical_balance (hs : D.load < capacity k) (ha : 0 < D.load)
    (i l : Fin (k+1)) (hil : i.val + 1 = l.val) (hm : D.load = (l.val:ℝ))
    (hw : M.meanWait (M.stationary D) ≠ ⊤) {K : ℝ} (hK : 0 ≤ K) :
    (∫ v, D.phi (M.transferZ l K v) ∂M.stationary D) ≤
      (4+10*D.load) * (∫ v, total i (M.work v) ∂M.stationary D) +
      4 * (∫ v, M.transferZ l K v * D.tail (M.transferZ l K v / 2) ∂M.stationary D) := by
  letI := M.stationary_prob D hs
  let p := fun v => reward D i l K (M.work v)
  have hp : Measurable p := (reward_meas D ha i l K).comp M.obs
  have hp₁ : Integrable p (M.stationary D) := reward_int D ha i l hK M.obs
  have hp₂ : Integrable (fun z => p (M.update z.1 z.2)) ((M.stationary D).prod D.marks) :=
    reward_int D ha i l hK (M.obs.comp M.step)
  have he : (∫ v, ∫ z, p (M.update v z) ∂D.marks ∂M.stationary D) =
      ∫ v, p v ∂M.stationary D := by
    have him := M.stationary_invariant D hs
    rw [M.advance] at him
    conv_rhs => rw [← him]
    rw [integral_map M.step.aemeasurable hp.aestronglyMeasurable]
    exact (integral_prod _ hp₂).symm
  have h₁ := (M.critical_phi_int D l ha (M.stationary D) hK).div_const 4
  have h₂ := (M.critical_total_int D i l hs hil hm hw).const_mul (1+5*D.load/2)
  have h₃ := M.critical_error_int D l (M.stationary D) hK
  have hc := integral_mono (((hp₁.add h₁).sub h₂).sub h₃) hp₂.integral_prod_left
    (fun v => by
      simp only [p, Pi.sub_apply, Pi.add_apply, M.project]
      exact Critical.one_step D ha i l hil hm hK (M.work v))
  rw [he, integral_sub' ((hp₁.add h₁).sub h₂) h₃, integral_sub' (hp₁.add h₁) h₂,
    integral_add' hp₁ h₁, integral_div, integral_const_mul] at hc
  linarith only [hc]

/-- Replace the last error term by the integral J. This bound is
independent of the workload cutoff. -/
theorem critical_capped_bound (hs : D.load < capacity k) (ha : 0 < D.load)
    (i l : Fin (k+1)) (hil : i.val + 1 = l.val) (hm : D.load = (l.val:ℝ))
    (hw : M.meanWait (M.stationary D) ≠ ⊤) {K : ℝ} (hK : 0 ≤ K) :
    (∫ v, D.phi (M.transferZ l K v) ∂M.stationary D) ≤
      (4+10*D.load) * (∫ v, total i (M.work v) ∂M.stationary D) +
      4 * (M.rankError D l.val).toReal := by
  letI := M.stationary_prob D hs
  have he := M.critical_error_finite D i l hs hil hm hw
  have hr := M.rank_error_real D hs l he (Z := M.transferZ l K)
    (fun _ => Transfer.cap_nn _ hK _) (fun _ => min_le_left _ _)
    (M.critical_error_int D l _ hK)
  exact (M.critical_balance D hs ha i l hil hm hw hK).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr (by norm_num)))

/-- The expected critical scale of the target rank is finite and
bounded by the prefix workload and the integrated tail error. -/
theorem critical_phi_bound (hs : D.load < capacity k) (ha : 0 < D.load)
    (i l : Fin (k+1)) (hil : i.val + 1 = l.val) (hm : D.load = (l.val:ℝ))
    (hw : M.meanWait (M.stationary D) ≠ ⊤) :
    (∫⁻ v, ENNReal.ofReal (D.phi ((M.work v).val l)) ∂M.stationary D) ≤
      ENNReal.ofReal ((4+10*D.load) * (∫ v, total i (M.work v) ∂M.stationary D) +
        4 * (M.rankError D l.val).toReal) := by
  letI := M.stationary_prob D hs
  rw [M.critical_phi_iSup D l ha]
  refine iSup_le fun K => ?_
  have hK := (Nat.cast_nonneg K : 0 ≤ (K:ℝ))
  rw [← ofReal_integral_eq_lintegral_ofReal (M.critical_phi_int D l ha _ hK)
    (.of_forall fun _ => D.phi_nn ha (Transfer.cap_nn _ hK _))]
  exact ENNReal.ofReal_le_ofReal (M.critical_capped_bound D hs ha i l hil hm hw hK)

/-- At positive integer load `m`, a finite waiting mean forces the
input integral with exponent `k+1-m` on the critical scale to be finite.
No assumption on the second service moment is needed. -/
theorem criticalPower_of_meanWait (hs : D.load < capacity k) {m : ℕ}
    (hm : m ≤ k) (hm0 : 0 < m) (ha : D.load = (m:ℝ))
    (hw : M.meanWait (M.stationary D) ≠ ⊤) :
    D.criticalPower (k+1-m) 0 ≠ ⊤ := by
  let i : Fin (k+1) := ⟨m-1, by omega⟩
  let l : Fin (k+1) := ⟨m, Nat.lt_succ_of_le hm⟩
  have hil : i.val+1 = l.val := by dsimp [i,l]; omega
  have hp : 0 < D.load := by rw [ha]; exact Nat.cast_pos.mpr hm0
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (M.critical_phi_bound D hs hp i l hil ha hw)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)
    (M.critical_lower D hs hp l)

end MGkQueue.Model

