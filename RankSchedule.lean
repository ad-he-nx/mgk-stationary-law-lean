module

public import RankCertificate

@[expose] public section

/-!
# An explicit cutoff schedule for certified mean evaluation

A single index n controls the grid, history and truncation level. Each
mean evaluation needs two finite sums and an upper bound on one service
integral. No rate of convergence of the service integral is assumed.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue

/-- Cutoff in normalized time, from the known uniform tail error. -/
def rankCut (δ : ℕ → ℝ) (n : ℕ) := (Real.sqrt (1/(n+1:ℝ) + δ n))⁻¹

namespace TailTable
variable {F : ℝ → ℝ} {L : ℕ → ℝ → ℝ} {δ : ℕ → ℝ} (T : TailTable F L δ)
include T

lemma rankCut_slope_pos (n : ℕ) : 0 < 1/(n+1:ℝ) + δ n := by
  obtain ⟨_,hl,hu⟩ := T.bounds n le_rfl
  have hd : 0 ≤ δ n := by linarith
  positivity

lemma rankCut_pos (n : ℕ) : 0 < rankCut δ n :=
  inv_pos.mpr (Real.sqrt_pos.mpr (T.rankCut_slope_pos n))

lemma rankCut_sqrt_limit :
    Tendsto (fun n : ℕ => Real.sqrt (1/(n+1:ℝ) + δ n)) atTop (𝓝 0) := by
  simpa only [add_zero, Real.sqrt_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat.add T.tends).sqrt

lemma rankCut_limit : Tendsto (rankCut δ) atTop atTop :=
  tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨T.rankCut_sqrt_limit,
    .of_forall fun n => Real.sqrt_pos.mpr (T.rankCut_slope_pos n)⟩)

lemma rankCut_allowance (n : ℕ) :
    rankAllowance δ (rankCut δ n) n = Real.sqrt (1/(n+1:ℝ)+δ n) := by
  unfold rankAllowance rankCut
  rw [← mul_one_div, ← mul_add, ← div_eq_inv_mul, div_eq_iff
    (Real.sqrt_pos.mpr (T.rankCut_slope_pos n)).ne', ← sq, Real.sq_sqrt (T.rankCut_slope_pos n).le]

lemma rankCut_allowance_limit (θ : ℝ) :
    Tendsto (fun n => ENNReal.ofReal (rankAllowance δ (θ * rankCut δ n) n)) atTop (𝓝 0) := by
  have he (n : ℕ) : rankAllowance δ (θ * rankCut δ n) n =
      θ * Real.sqrt (1/(n+1:ℝ)+δ n) := by
    rw [← T.rankCut_allowance]
    unfold rankAllowance
    ring
  simp_rw [he]
  simpa only [mul_zero, ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal (T.rankCut_sqrt_limit.const_mul θ)

lemma rankCut_allowance_vanish :
    Tendsto (fun n => ENNReal.ofReal (rankAllowance δ (rankCut δ n) n)) atTop (𝓝 0) := by
  simpa only [one_mul] using! T.rankCut_allowance_limit 1

end TailTable

namespace Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X)
    {L : ℕ → ℝ → ℝ} {δ : ℕ → ℝ}

section Strip
variable (μ : Measure X) [IsProbabilityMeasure μ] (T : TailTable (M.waitTail μ) L δ)
include T

lemma rank_strip_estimate_le {A H : ℝ} (hA : 0 ≤ A) (hAH : A ≤ H) (n : ℕ) :
    ENNReal.ofReal (rankSum L H n + rankAllowance δ H n - rankSum L A n) ≤
      M.rankStrip μ 0 A H + ENNReal.ofReal (rankAllowance δ H n) +
      ENNReal.ofReal (rankAllowance δ A n) := by
  rw [M.rankStrip_eq μ hA hAH]
  have hu := (M.rankSum_bounds μ T (hA.trans hAH) n).2.1
  have hl := (M.rankSum_bounds μ T hA n).2.2
  exact (ENNReal.ofReal_le_ofReal (show rankSum L H n + rankAllowance δ H n - rankSum L A n ≤
      M.cappedWait μ H - M.cappedWait μ A + rankAllowance δ H n + rankAllowance δ A n by
        linarith)).trans (ENNReal.ofReal_add_le.trans
          (add_le_add ENNReal.ofReal_add_le le_rfl))

lemma rank_strip_estimate_vanish (hw : M.meanWait μ ≠ ⊤)
    {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1) :
    Tendsto (fun n => ENNReal.ofReal (rankSum L (rankCut δ n) n +
        rankAllowance δ (rankCut δ n) n - rankSum L (θ*rankCut δ n) n))
      atTop (𝓝 0) := by
  rw [← M.rankRemainder_wait] at hw
  have hr := (M.rankRemainder_vanish _ hw).comp (T.rankCut_limit.const_mul_atTop h₀)
  have he := (hr.add T.rankCut_allowance_vanish).add (T.rankCut_allowance_limit θ)
  rw [add_zero, add_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ => zero_le) (fun n => ?_)
  have hp := (T.rankCut_pos n).le
  exact (M.rank_strip_estimate_le μ T (mul_nonneg h₀.le hp)
      (mul_le_of_le_one_left hp h₁.le) n).trans
    (add_le_add (add_le_add (M.rankStrip_le _ _ _ _) le_rfl) le_rfl)

theorem rank_grid_of_remainder {H : ℝ} (hH : 0 ≤ H) {B : ℝ≥0∞}
    (hB : M.rankRemainder μ 0 H ≤ B) (n : ℕ) :
    ENNReal.ofReal (rankSum L H n) ≤ M.meanWait μ ∧
    M.meanWait μ ≤ ENNReal.ofReal (rankSum L H n) +
      (ENNReal.ofReal (rankAllowance δ H n) + B) := by
  obtain ⟨hl, hm, hu⟩ := M.rankSum_bounds μ T hH n
  have hn : 0 ≤ rankAllowance δ H n := by linarith
  rw [M.rank_mean_split _ hH, ← add_assoc, ← ENNReal.ofReal_add hl hn]
  exact ⟨(ENNReal.ofReal_le_ofReal hm).trans le_self_add,
    add_le_add (ENNReal.ofReal_le_ofReal hu) hB⟩

end Strip

variable [MeasurableSingletonClass X] (D : Input) (hs : D.load < capacity k)
    (T : TailTable (M.waitTail (M.stationary D)) L δ)
include hs T

/-- The noninteger numerical error vanishes along the explicit schedule,
even if the available service-integral bounds decay arbitrarily slowly. -/
theorem rank_schedule_limit {m : ℕ} (hm : m ≤ k)
    {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1) (ha : D.load / θ < (m:ℝ)+1)
    (hi : D.tailPower (k+1-m) 0 ≠ ⊤)
    {B : ℕ → ℝ≥0∞} (hB : Tendsto B atTop (𝓝 0)) :
    Tendsto (fun n => D.rankWidth k m θ (rankCut δ n) L δ (B n) n) atTop (𝓝 0) := by
  letI := M.stationary_prob D hs
  have ha' : D.load < (m:ℝ)+1 :=
    ((div_lt_iff₀ h₀).mp ha).trans_le (mul_le_of_le_one_right (by positivity) h₁.le)
  have hw := M.meanWait_finite_of_rank D hs hm ha' hi
  have h := M.rank_strip_estimate_vanish _ T hw h₀ h₁
  have hc := (D.rankSlope_limit (r := k+1-m) (by omega) h₁).comp T.rankCut_limit
  have hn := (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1-θ)⁻¹) hB
    (.inr ENNReal.ofReal_ne_top)).add
    (ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal hc) (.inr ENNReal.zero_ne_top)
      h (.inr ENNReal.ofReal_ne_top))
  have hd := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (m:ℝ)+1)).sub hc)
  have hp := ENNReal.ofReal_pos.mpr (sub_pos.mpr ha)
  simpa only [mul_zero, add_zero, ENNReal.zero_div] using!
    T.rankCut_allowance_vanish.add (ENNReal.Tendsto.div hn (.inr hp.ne') hd
      (.inl ENNReal.ofReal_ne_top))

end Model
end MGkQueue
