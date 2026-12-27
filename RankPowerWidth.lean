module

public import RankPowerOracle

@[expose] public section

/-!
# Real width estimates for the executable power-tail certificate

Use an integer cutoff H+1 and a rational θ. The grid accuracy n and
cutoff H can be increased separately. Only the finite scalar integral
at zero, not a modulus for its tail, is needed.
-/

open Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
namespace MGkQueue
namespace Input
variable (D : Input)

def powerWidthReal (k m : ℕ) (θ : ℝ) (δ : ℕ → ℝ) (H n : ℕ) : ℝ :=
  let X := (H:ℝ)+1
  let a := rankAllowance δ X n
  let c := D.rankSlope (k+1-m) θ X
  a + ((1-θ)⁻¹ * D.powerDiscard (k+1-m) θ H +
    c * max (rankSum (D.gridTail k) X n + a - rankSum (D.gridTail k) (θ*X) n) 0) /
    ((m:ℝ)+1 - c)

lemma powerWidthReal_eq {k m : ℕ} {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1)
    (hi : D.tailPower (k+1-m) 0 ≠ ⊤)
    {δ : ℕ → ℝ} {H n : ℕ} (hδ : 0 ≤ rankAllowance δ (H+1:ℝ) n)
    (hc : D.rankSlope (k+1-m) θ (H+1:ℝ) < (m:ℝ)+1) :
    ENNReal.ofReal (D.powerWidthReal k m θ δ H n) =
      D.rankWidth k m θ (H+1:ℝ) (D.gridTail k) δ
        (ENNReal.ofReal (D.powerDiscard (k+1-m) θ H)) n := by
  have hp := sub_pos.mpr h₁
  have hb := D.powerDiscard_nonneg _ h₁ hi H
  have hs := D.rankSlope_nn (k+1-m) h₀ (H+1:ℝ)
  have he := sub_pos.mpr hc
  simp only [powerWidthReal, rankWidth]
  rw [ENNReal.ofReal_add hδ (by positivity), ENNReal.ofReal_div_of_pos he,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul hs, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left (zero_le)]

end Input

namespace Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (M : Model k X) (D : Input) (hs : D.load < capacity k) {δ : ℕ → ℝ}
    (T : TailTable (M.waitTail (M.stationary D)) (D.gridTail k) δ)

include hs T in
theorem powerReal_enclosure {m : ℕ} (hm : m ≤ k)
    {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1) (hi : D.tailPower (k+1-m) 0 ≠ ⊤)
    {H : ℕ} (hc : D.rankSlope (k+1-m) θ (H+1:ℝ) < (m:ℝ)+1) (n : ℕ) :
    rankSum (D.gridTail k) (H+1:ℝ) n ≤ (M.meanWait (M.stationary D)).toReal ∧
    (M.meanWait (M.stationary D)).toReal ≤
      rankSum (D.gridTail k) (H+1:ℝ) n + D.powerWidthReal k m θ δ H n := by
  letI := M.stationary_prob D hs
  have hp : (0:ℝ) ≤ H+1 := by positivity
  obtain ⟨hl,hm',hu⟩ := M.rankSum_bounds _ T hp n
  have hδ : 0 ≤ rankAllowance δ (H+1:ℝ) n := by linarith
  obtain ⟨ha,hb⟩ := M.rank_grid_enclosure D hs T hm h₀ h₁ hp hc (D.powerDiscard_valid _ h₁ hi H) n
  rw [← D.powerWidthReal_eq h₀ h₁ hi hδ hc] at hb
  have hw : M.meanWait (M.stationary D) ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hb
  have hpos : 0 ≤ D.powerWidthReal k m θ δ H n := by
    have := D.powerDiscard_nonneg _ h₁ hi H
    have := D.rankSlope_nn (k+1-m) h₀ (H+1:ℝ)
    have := sub_pos.mpr hc
    have := sub_pos.mpr h₁
    simp only [Input.powerWidthReal]
    positivity
  rw [← ENNReal.ofReal_add hl hpos] at hb
  exact ⟨(ENNReal.ofReal_le_iff_le_toReal hw).mp ha,
    (ENNReal.le_ofReal_iff_toReal_le hw (add_nonneg hl hpos)).mp hb⟩

omit [MeasurableSingletonClass X] in
private lemma cap_limit (μ : Measure X) [IsProbabilityMeasure μ] (hw : M.meanWait μ ≠ ⊤) :
    Tendsto (M.cappedWait μ) atTop (𝓝 (M.meanWait μ).toReal) := by
  rw [← M.rankRemainder_wait] at hw
  have ht := ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp (M.rankRemainder_vanish _ hw)
  rw [ENNReal.toReal_zero] at ht
  have he := (tendsto_const_nhds (x := (M.meanWait μ).toReal)).sub ht
  rw [sub_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  have hh := ne_top_of_le_ne_top hw (M.rankRemainder_anti μ 0 hx)
  simp only [Function.comp_def, M.rank_mean_split μ hx,
    ENNReal.toReal_add ENNReal.ofReal_ne_top hh, ENNReal.toReal_ofReal (M.cappedWait_nn μ hx),
    add_sub_cancel_right]

include hs T in
theorem powerReal_small {m : ℕ} (hm : m ≤ k) {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1)
    (ha : D.load / θ < (m:ℝ)+1) (hi : D.tailPower (k+1-m) 0 ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H n : ℕ, D.rankSlope (k+1-m) θ (H+1:ℝ) < (m:ℝ)+1 ∧
      D.powerWidthReal k m θ δ H n < ε := by
  letI := M.stationary_prob D hs
  let r := k+1-m
  let Y := fun H : ℕ => (H:ℝ)+1
  let cap := M.cappedWait (M.stationary D)
  let W := fun H : ℕ =>
    ((1-θ)⁻¹ * D.powerDiscard r θ H + D.rankSlope r θ (Y H) *
      max (cap (Y H) - cap (θ * Y H)) 0) / ((m:ℝ)+1-D.rankSlope r θ (Y H))
  have hy : Tendsto Y atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hc := (D.rankSlope_limit (r := r) (by unfold r; omega) h₁).comp hy
  have hw := M.meanWait_finite_of_rank D hs hm
    (((div_lt_iff₀ h₀).mp ha).trans_le (mul_le_of_le_one_right (by positivity) h₁.le)) hi
  have ht := M.cap_limit _ hw
  have hstrip := ((ht.comp hy).sub (ht.comp (hy.const_mul_atTop h₀))).max
    (tendsto_const_nhds (x := (0:ℝ)))
  rw [sub_self, max_self] at hstrip
  have hn := ((D.powerDiscard_limit r h₁ hi).const_mul (1-θ)⁻¹).add (hc.mul hstrip)
  have hd := (tendsto_const_nhds (x := (m:ℝ)+1)).sub hc
  have hl : Tendsto W atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero, zero_div] using! hn.div hd (sub_pos.mpr ha).ne'
  obtain ⟨H,hc',hH⟩ := ((hc.eventually (gt_mem_nhds ha)).and
    (hl.eventually (gt_mem_nhds hε))).exists
  have hp : 0 ≤ Y H := by unfold Y; positivity
  have he := M.rankAllowance_limit _ T (Y H)
  have hg := ((M.rankSum_limit _ T hp).add he).sub (M.rankSum_limit _ T (mul_nonneg h₀.le hp))
  rw [add_zero] at hg
  have hj := (hg.max (tendsto_const_nhds (x := (0:ℝ)))).const_mul (D.rankSlope r θ (Y H))
  have hk := ((tendsto_const_nhds (x := (1-θ)⁻¹ * D.powerDiscard r θ H)).add hj).div_const
    ((m:ℝ)+1 - D.rankSlope r θ (Y H))
  have hu : Tendsto (D.powerWidthReal k m θ δ H) atTop (𝓝 (W H)) := by
    simpa only [zero_add] using! he.add hk
  obtain ⟨n,hx⟩ := (hu.eventually (gt_mem_nhds hH)).exists
  exact ⟨H,n,hc',hx⟩

end Model
end MGkQueue
