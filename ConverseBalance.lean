module

public import ConverseGain
public import ConverseError

@[expose] public section

/-!
# Stationary balance for the localized critical potential

An auxiliary cutoff controls the contribution of the prefix
and the part of the insertion error below twice that cutoff.
A weighted rank integral pays for the remaining insertion error.
All constants are independent of the potential cap.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace MGkQueue
namespace Converse
open Critical (total)
variable {k : ℕ} (D : Input) (i l : Fin (k+1)) {H K Y : ℝ}

lemma prefix_charge (hil : i.val + 1 = l.val) (hm : D.load = (l.val:ℝ))
    (H Y : ℝ) (v : Work k) :
    total i v * high l H v ≤ D.load * (excess Y (v.val i) + Y*high l H v) := by
  have h : total i v ≤ D.load * v.val i := by
    have hu := Finset.sum_le_sum (s := Finset.Iic i) (f := v.val) (g := fun _ => v.val i)
      (fun j hj => v.2.1 (Finset.mem_Iic.mp hj))
    rwa [Finset.sum_const, nsmul_eq_mul, Fin.card_Iic, hil, ← hm] at hu
  apply (mul_le_mul_of_nonneg_right h (high_nn _ _ _)).trans
  rw [mul_assoc]
  have hc := charge_active l (H := H) Y 0 v (v.val i)
  simp only [add_zero] at hc
  exact mul_le_mul_of_nonneg_left hc D.load_nn

lemma tail_charge (H : ℝ) (hK : 0 ≤ K) (hY : 0 ≤ Y) (v : Work k) :
    zone l H K v * D.tail (zone l H K v/2) ≤
      excess (2*Y) (zone l H K v)*D.tail (zone l H K v/2) + 2*Y*D.load*high l H v := by
  by_cases hx : H < v.val l
  · rw [high, above, if_pos hx, mul_one]
    have hz := zone_nn l H hK v
    have hp : zone l H K v ≤ excess (2*Y) (zone l H K v) + 2*Y :=
      sub_le_iff_le_add.mp (le_max_left _ _)
    apply (mul_le_mul_of_nonneg_right hp (D.rank_tail_nn _)).trans
    rw [add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (D.rank_tail_le (div_nonneg hz (by norm_num))) (by positivity))
  · rw [zone_zero l hK (not_lt.mp hx), high, above, if_neg hx, mul_zero, zero_mul, add_zero]
    exact mul_nonneg (excess_nn _ _) (D.rank_tail_nn _)

theorem charged_step (ha : 0 < D.load) (hil : i.val + 1 = l.val) (hm : D.load = (l.val:ℝ))
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hY : 0 ≤ Y) (v : Work k) :
    reward D i l H K v + D.phi (zone l H K v)/4 -
      (1+5*D.load/2)*D.load*(excess Y (v.val i) + Y*high l H v) -
      (excess (2*Y) (zone l H K v)*D.tail (zone l H K v/2) + 2*Y*D.load*high l H v) ≤
      ∫ z, reward D i l H K (kw v z) ∂D.marks := by
  apply le_trans _ (one_step D ha i l H hil hm hH hK v)
  apply sub_le_sub _ (tail_charge D l H hK hY v)
  rw [mul_assoc (1 + 5*D.load/2)]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (prefix_charge D i l hil hm H Y v)
    (by positivity))

end Converse
namespace Input
variable (D : Input)

def prefixFactor (k m : ℕ) := (4+10*D.load)*D.load + 8*D.edgeFactor k m
def probeFactor := (4+10*D.load)*D.load + 8*D.load

lemma prefixFactor_nn (k m : ℕ) : 0 ≤ D.prefixFactor k m := by
  have ha := D.load_nn
  have he := D.edgeFactor_nn k m
  unfold prefixFactor
  positivity

lemma probeFactor_nn : 0 ≤ D.probeFactor := by
  have ha := D.load_nn
  unfold probeFactor
  positivity

end Input
namespace Model
open Converse
variable {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X) (D : Input)
variable (i l : Fin (k+1)) {H K Y : ℝ}

lemma zone_phi_int (ha : 0 < D.load) (μ : Measure X) [IsFiniteMeasure μ]
    (H : ℝ) (hK : 0 ≤ K) :
    Integrable (fun v => D.phi (zone l H K (M.work v))) μ :=
  bounded_int ((D.phi_continuous ha).measurable.comp ((zone_meas _ _ _).comp M.obs))
    (fun _ => D.phi_nn ha (zone_nn _ _ hK _))
    (c := D.phi K) (fun _ => (D.phi_strictMono ha).monotone (zone_le _ _ _ _))

variable [MeasurableSingletonClass X]

theorem zone_balance (hs : D.load < capacity k) (ha : 0 < D.load)
    (hil : i.val + 1 = l.val) (hm : D.load = (l.val:ℝ))
    (hi : Integrable (fun v => (M.work v).val i) (M.stationary D))
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hY : 0 ≤ Y) :
    (∫ v, D.phi (zone l H K (M.work v)) ∂M.stationary D) ≤
      D.prefixFactor k l.val * M.realExcess D i Y +
        D.probeFactor * Y * M.rankAt (M.stationary D) l.val H := by
  letI := M.stationary_prob D hs
  have hp := reward_int D ha i l H (μ := M.stationary D) hK M.obs
  have hz := (M.zone_phi_int D l ha (M.stationary D) H hK).div_const 4
  have h₀ := M.realExcess_int D hi hY
  have h₁ := (M.high_int l (M.stationary D) H).const_mul Y
  have h₂ := (h₀.add h₁).const_mul ((1+5*D.load/2)*D.load)
  have h₃ := M.edge_int D l (M.stationary D) H hK hY
  have h₄ := (M.high_int l (M.stationary D) H).const_mul (2*Y*D.load)
  have h := M.converse_drift D hs (reward_meas D ha i l H K)
    (fun _ => add_nonneg (value_nn D ha i l H hK _) (rate_nn D ha i l H hK _))
    (fun _ => add_le_add (value_le D ha i l H hK _) (rate_le D ha i l H hK _))
    (((hp.add hz).sub h₂).sub (h₃.add h₄))
    (fun v => charged_step D i l ha hil hm hH hK hY (M.work v))
  rw [integral_sub' ((hp.add hz).sub h₂) (h₃.add h₄), integral_sub' (hp.add hz) h₂,
    integral_add' hp hz, integral_div, integral_const_mul, integral_add' h₀ h₁,
    integral_const_mul, integral_add' h₃ h₄, integral_const_mul, M.high_mean] at h
  have he := M.edge_real D i l hs hil hi hH hK hY
  unfold realExcess at he
  unfold realExcess Input.prefixFactor Input.probeFactor
  linarith only [h,he]


/-- Remove the cap by monotone convergence. -/
theorem rankPhi_balance (hs : D.load < capacity k) (ha : 0 < D.load)
    (hil : i.val + 1 = l.val) (hm : D.load = (l.val:ℝ))
    (hi : Integrable (fun v => (M.work v).val i) (M.stationary D))
    (hH : 0 ≤ H) (hY : 0 ≤ Y) :
    M.rankPhi D (M.stationary D) l H ≤
      ENNReal.ofReal (D.prefixFactor k l.val * M.realExcess D i Y +
        D.probeFactor * Y * M.rankAt (M.stationary D) l.val H) := by
  letI := M.stationary_prob D hs
  rw [rankPhi, M.zone_limit l _ H (D.phi_continuous ha).measurable
    (D.phi_strictMono ha).monotone]
  refine iSup_le fun K => ?_
  have hK := (Nat.cast_nonneg K : 0 ≤ (K:ℝ))
  rw [← ofReal_integral_eq_lintegral_ofReal (M.zone_phi_int D l ha _ H hK)
    (.of_forall fun _ => D.phi_nn ha (zone_nn _ _ hK _))]
  exact ENNReal.ofReal_le_ofReal (M.zone_balance D i l hs ha hil hm hi hH hK hY)

/-- The shifted critical moment controls the discarded critical integral
above twice the shift. Halving the inverse coordinate costs a factor of two. -/
theorem critical_shift_lower (hs : D.load < capacity k) (ha : 0 < D.load)
    (hH : 0 ≤ H) :
    D.criticalPower (k+1-l.val) (2*H) ≤
      ENNReal.ofReal (2*D.rankFactor k (k+1-l.val)) * M.rankPhi D (M.stationary D) l H := by
  letI := M.stationary_prob D hs
  let f (b : ℝ) := ENNReal.ofReal (M.rankAt (M.stationary D) l.val (H + D.invPhi b))
  have hf : Measurable f := ((M.rankAt_anti _ _).measurable.comp
    (measurable_const.add (D.invPhi_continuous ha).measurable)).ennreal_ofReal
  have hh := D.phi_nn ha (show 0 ≤ 2*H by positivity)
  have he := half_ray hf 0
  rw [mul_zero] at he
  rw [M.rankPhi_eq D ha, mul_comm 2 (D.rankFactor _ _), ENNReal.ofReal_mul (D.rankFactor_pos _ _).le,
    mul_assoc, ENNReal.ofReal_ofNat, ← he, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (lintegral_mono_set (Ioi_subset_Ioi hh))
  refine setLIntegral_mono' measurableSet_Ioi fun b hb => ?_
  have hb₀ : 0 ≤ b := hh.trans (le_of_lt hb)
  have hx : 2*H ≤ D.invPhi b := by
    simpa only [D.invPhi_phi ha] using! (D.invPhi_strictMono ha).monotone (le_of_lt hb)
  have hscl : H + D.invPhi (b/2) ≤ D.invPhi b := by linarith only [hx,D.invPhi_half ha hb₀]
  apply le_trans _ (mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (M.rankAt_anti (M.stationary D) l.val hscl)) _)
  rw [← ENNReal.ofReal_mul (D.rankFactor_pos _ _).le]
  exact ENNReal.ofReal_le_ofReal (M.rank_power_lower D hs (Nat.add_sub_of_le l.isLt.le)
    (D.invPhi_nn ha hb₀))

end Model
end MGkQueue

