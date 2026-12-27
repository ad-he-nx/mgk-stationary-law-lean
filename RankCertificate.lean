module

public import RankUpper
public import Evaluation

@[expose] public section

/-!
# A numerical certificate with no stationary-law terms on the right

A pair of right-endpoint sums encloses the finite strip in the noninteger
error formula. The sums use n+1 points each. The only tail information
asked of the input is an upper bound B on the indicated service integral.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue
namespace Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X) (μ : Measure X)

lemma rankStrip_start [IsFiniteMeasure μ] {H : ℝ} (hH : 0 ≤ H) :
    M.rankStrip μ 0 0 H = ENNReal.ofReal (M.cappedWait μ H) := by
  have he (x : ℝ) : ENNReal.ofReal (M.rankAt μ 0 x) =
      ∫⁻ v, ENNReal.ofReal (above x (M.W v)) ∂μ := by
    rw [rankAt, ofReal_integral_eq_lintegral_ofReal (M.rankInd_int μ 0 x)
      (.of_forall (M.rankInd_nn 0 x))]
    simp_rw [M.rankInd_zero]
  unfold rankStrip cappedWait
  simp_rw [he]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
    lintegral_lintegral_swap (cross_meas measurable_fst
      (M.W_meas.comp measurable_snd)).ennreal_ofReal.aemeasurable,
    ofReal_integral_eq_lintegral_ofReal (M.cappedWait_int μ hH)
      (.of_forall fun v => le_min (M.W_nn v) hH)]
  refine lintegral_congr fun v => ?_
  have hi : (fun x => ENNReal.ofReal (above x (M.W v))) =
      (Iio (M.W v)).indicator (1 : ℝ → ℝ≥0∞) := by
    funext x
    by_cases h : x < M.W v <;> simp [above, indicator, h]
  rw [hi, lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
    Iio_inter_Ioo, Real.volume_Ioo, sub_zero]

lemma rankStrip_eq [IsFiniteMeasure μ] {A H : ℝ} (hA : 0 ≤ A) (hAH : A ≤ H) :
    M.rankStrip μ 0 A H = ENNReal.ofReal (M.cappedWait μ H - M.cappedWait μ A) := by
  rw [ENNReal.ofReal_sub _ (M.cappedWait_nn μ hA),
    ← M.rankStrip_start μ (hA.trans hAH), ← M.rankStrip_start μ hA]
  have hi : M.rankStrip μ 0 0 A ≠ ⊤ := by rw [M.rankStrip_start μ hA]; exact ENNReal.ofReal_ne_top
  unfold rankStrip at hi ⊢
  rw [← Ioc_union_Ioc_eq_Ioc hA hAH,
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), ENNReal.add_sub_cancel_left hi]

theorem rank_mean_split [IsFiniteMeasure μ] {H : ℝ} (hH : 0 ≤ H) :
    M.meanWait μ = ENNReal.ofReal (M.cappedWait μ H) + M.rankRemainder μ 0 H := by
  rw [← M.rankRemainder_wait, M.rankRemainder_split μ 0 hH, M.rankStrip_start μ hH]

end Model

/-- A lower estimate for the mean capped at H, in scaled time. -/
def rankSum (L : ℕ → ℝ → ℝ) (H : ℝ) (n : ℕ) :=
  rightSum (L n) (H/(n+1:ℝ)) (n+1)

def rankAllowance (δ : ℕ → ℝ) (H : ℝ) (n : ℕ) := H/(n+1:ℝ) + H * δ n

namespace Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X)
    (μ : Measure X) [IsProbabilityMeasure μ] {L : ℕ → ℝ → ℝ} {δ : ℕ → ℝ}
    (T : TailTable (M.waitTail μ) L δ)
include T

theorem rankSum_bounds {H : ℝ} (hH : 0 ≤ H) (n : ℕ) :
    0 ≤ rankSum L H n ∧ rankSum L H n ≤ M.cappedWait μ H ∧
    M.cappedWait μ H ≤ rankSum L H n + rankAllowance δ H n := by
  have h := M.table_capped μ T n (b := H/(n+1:ℝ)) (by positivity) (n+1)
  rw [Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ (by positivity), add_assoc] at h
  exact h

omit [IsProbabilityMeasure μ] in
lemma rankAllowance_limit (H : ℝ) :
    Tendsto (rankAllowance δ H) atTop (𝓝 0) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul H
  simpa only [rankAllowance, mul_zero, zero_add, ← mul_div_assoc, mul_one]
    using! h.add (T.tends.const_mul H)

lemma rankSum_limit {H : ℝ} (hH : 0 ≤ H) :
    Tendsto (rankSum L H) atTop (𝓝 (M.cappedWait μ H)) := by
  have hlo := (tendsto_const_nhds (x := M.cappedWait μ H)).sub (M.rankAllowance_limit μ T H)
  rw [sub_zero] at hlo
  exact hlo.squeeze tendsto_const_nhds
    (fun n => sub_le_iff_le_add.mpr (M.rankSum_bounds μ T hH n).2.2)
    (fun n => (M.rankSum_bounds μ T hH n).2.1)

theorem rank_strip_estimate {A H : ℝ} (hA : 0 ≤ A) (hAH : A ≤ H) (n : ℕ) :
    M.rankStrip μ 0 A H ≤
      ENNReal.ofReal (rankSum L H n + rankAllowance δ H n - rankSum L A n) := by
  rw [M.rankStrip_eq μ hA hAH]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub (M.rankSum_bounds μ T (hA.trans hAH) n).2.2
    (M.rankSum_bounds μ T hA n).2.1)

lemma rank_strip_estimate_limit {A H : ℝ} (hA : 0 ≤ A) (hAH : A ≤ H) :
    Tendsto (fun n => ENNReal.ofReal (rankSum L H n + rankAllowance δ H n - rankSum L A n))
      atTop (𝓝 (M.rankStrip μ 0 A H)) := by
  rw [M.rankStrip_eq μ hA hAH]
  have h := (M.rankSum_limit μ T (hA.trans hAH)).add (M.rankAllowance_limit μ T H)
  rw [add_zero] at h
  exact ENNReal.tendsto_ofReal (h.sub (M.rankSum_limit μ T hA))

end Model

/-- Total width in scaled units, based on a certified upper bound B
for the service integral beyond (1−θ)H. -/
def Input.rankWidth (D : Input) (k m : ℕ) (θ H : ℝ)
    (L : ℕ → ℝ → ℝ) (δ : ℕ → ℝ) (B : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (rankAllowance δ H n) +
  (ENNReal.ofReal (1-θ)⁻¹ * B +
    ENNReal.ofReal (D.rankSlope (k+1-m) θ H) *
      ENNReal.ofReal (rankSum L H n + rankAllowance δ H n - rankSum L (θ*H) n)) /
  ENNReal.ofReal ((m:ℝ)+1 - D.rankSlope (k+1-m) θ H)

namespace Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (M : Model k X) (D : Input) (hs : D.load < capacity k) {L : ℕ → ℝ → ℝ}
    {δ : ℕ → ℝ} (T : TailTable (M.waitTail (M.stationary D)) L δ)
include hs T

/-- Two-sided bounds from finite table sums and one upper bound on the
discarded service integral. -/
theorem rank_grid_enclosure {m : ℕ} (hm : m ≤ k)
    {θ H : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1) (hH : 0 ≤ H)
    (hc : D.rankSlope (k+1-m) θ H < (m:ℝ)+1)
    {B : ℝ≥0∞} (hB : D.tailPower (k+1-m) ((1-θ)*H) ≤ B) (n : ℕ) :
    ENNReal.ofReal (rankSum L H n) ≤ M.meanWait (M.stationary D) ∧
    M.meanWait (M.stationary D) ≤ ENNReal.ofReal (rankSum L H n) +
      D.rankWidth k m θ H L δ B n := by
  letI := M.stationary_prob D hs
  have ha := mul_nonneg h₀.le hH
  have hb := mul_le_of_le_one_left hH h₁.le
  obtain ⟨hl, hm', hu⟩ := M.rankSum_bounds _ T hH n
  have hn : 0 ≤ rankAllowance δ H n := by linarith
  rw [M.rank_mean_split _ hH, Input.rankWidth, ← add_assoc,
    ← ENNReal.ofReal_add hl hn]
  refine ⟨(ENNReal.ofReal_le_ofReal hm').trans le_self_add, add_le_add (ENNReal.ofReal_le_ofReal hu)
    ((M.rank_remainder_bound D hs hm h₀ h₁ hH hc).trans ?_)⟩
  exact ENNReal.div_le_div_right (add_le_add (mul_le_mul_right hB _)
    (mul_le_mul_right (M.rank_strip_estimate _ T ha hb n) _)) _

/-- At fixed H, increasing the mesh resolution and history removes every
term of the numerical error. A decreasing sequence of bounds B can be
used, or simply the exact service integral at this H. -/
theorem rank_width_limit {m : ℕ} {θ H : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1) (hH : 0 ≤ H)
    (hc : D.rankSlope (k+1-m) θ H < (m:ℝ)+1)
    {B : ℕ → ℝ≥0∞} (hB : Tendsto B atTop (𝓝 (D.tailPower (k+1-m) ((1-θ)*H)))) :
    Tendsto (fun n => D.rankWidth k m θ H L δ (B n) n) atTop (𝓝 (M.rankUpper D m θ H)) := by
  letI := M.stationary_prob D hs
  have h := M.rank_strip_estimate_limit _ T (mul_nonneg h₀.le hH) (mul_le_of_le_one_left hH h₁.le)
  have he := ENNReal.tendsto_ofReal (M.rankAllowance_limit _ T H)
  have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1-θ)⁻¹)
    hB (.inr ENNReal.ofReal_ne_top)
  have hu := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (D.rankSlope (k+1-m) θ H))
    h (.inr ENNReal.ofReal_ne_top)
  have hd := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hc)).ne'
  simpa only [ENNReal.ofReal_zero, zero_add] using!
    he.add (ENNReal.Tendsto.div (ht.add hu) (.inr hd) tendsto_const_nhds
      (.inl ENNReal.ofReal_ne_top))

/-- The noninteger numerical enclosure can achieve any requested width. -/
theorem rank_grid_stopping {m : ℕ} (hm : m ≤ k) (ha : D.load < (m:ℝ)+1)
    (hi : D.tailPower (k+1-m) 0 ≠ ⊤)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ θ H : ℝ, 0 < θ ∧ θ < 1 ∧ 0 ≤ H ∧ D.rankSlope (k+1-m) θ H < (m:ℝ)+1 ∧
      ∀ᶠ n in atTop,
        D.rankWidth k m θ H L δ (D.tailPower (k+1-m) ((1-θ)*H)) n < ε := by
  obtain ⟨θ,h₀,h₁,hθ⟩ := D.rankTheta_exists ha
  have hl := M.rankUpper_vanish D hs hm h₀ h₁ hθ hi
  obtain ⟨H,hH,hc,hu⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((D.rankSlope_eventually (r := k+1-m) (by omega) h₁ hθ).and
      (hl.eventually (gt_mem_nhds hε)))).exists
  exact ⟨θ,H,h₀,h₁,hH,hc,(M.rank_width_limit D hs T h₀ h₁ hH hc
    tendsto_const_nhds).eventually (gt_mem_nhds hu)⟩

end Model
end MGkQueue
