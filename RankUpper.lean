module

public import RankArea

@[expose] public section

/-!
# An effective upper bound from the integrated service tail

For any m at most k, a load strictly smaller than m+1 permits absorption
of the rescaled waiting-time term. The condition in this file requires no
second service moment and becomes sharp when the load is greater than m.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue
namespace Input
variable (D : Input)

def rankCoeff (r : ℕ) (θ H : ℝ) :=
  D.load * ∑ l ∈ Finset.range r, D.tail ((1-θ)*H)^l

def rankSlope (r : ℕ) (θ H : ℝ) := D.rankCoeff r θ H * θ⁻¹

lemma rankCoeff_nn (r : ℕ) (θ H : ℝ) : 0 ≤ D.rankCoeff r θ H :=
  mul_nonneg D.load_nn (Finset.sum_nonneg fun _ _ => pow_nonneg (D.rank_tail_nn _) _)

lemma rankSlope_nn (r : ℕ) {θ : ℝ} (hθ : 0 < θ) (H : ℝ) : 0 ≤ D.rankSlope r θ H :=
  mul_nonneg (D.rankCoeff_nn _ _ _) (inv_nonneg.mpr hθ.le)

lemma rankCoeff_anti (r : ℕ) {θ : ℝ} (hθ : θ < 1) : Antitone (D.rankCoeff r θ) := by
  intro x y h
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => ?_)) D.load_nn
  exact pow_le_pow_left₀ (D.rank_tail_nn _)
    (D.rank_tail_anti (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hθ.le))) j

lemma rankSlope_limit {r : ℕ} (hr : 0 < r) {θ : ℝ} (hθ : θ < 1) :
    Tendsto (D.rankSlope r θ) atTop (𝓝 (D.load / θ)) := by
  have ht : Tendsto (fun H => D.tail ((1-θ)*H)) atTop (𝓝 0) :=
    D.rank_tail_zero.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hθ))
  have hs := tendsto_finsetSum (Finset.range r)
    (f := fun l H => D.tail ((1-θ)*H) ^ l) (a := fun l => (0 : ℝ)^l) fun l _ => ht.pow l
  have he : ∑ l ∈ Finset.range r, (0 : ℝ)^l = 1 := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hr), pow_zero]
    exact fun _ _ hn => zero_pow hn
  rw [he] at hs
  rw [div_eq_mul_inv]
  simpa only [mul_one] using! (hs.const_mul D.load).mul_const θ⁻¹

lemma rankSlope_eventually {r m : ℕ} (hr : 0 < r) {θ : ℝ} (hθ : θ < 1)
    (ha : D.load / θ < (m:ℝ)+1) :
    ∀ᶠ H in atTop, D.rankSlope r θ H < (m:ℝ)+1 :=
  (D.rankSlope_limit hr hθ).eventually (gt_mem_nhds ha)

lemma rankTheta_exists {m : ℕ} (h : D.load < (m:ℝ)+1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ D.load / θ < (m:ℝ)+1 := by
  have hm : 0 < (m:ℝ)+1 := by positivity
  obtain ⟨θ,h₁,h₂⟩ := exists_between (show D.load/((m:ℝ)+1) < 1 by
    rwa [div_lt_iff₀ hm, one_mul])
  have ht := lt_of_le_of_lt (div_nonneg D.load_nn hm.le) h₁
  rw [div_lt_iff₀ hm, mul_comm] at h₁
  exact ⟨θ,ht,h₂,(div_lt_iff₀ ht).mpr h₁⟩

end Input
namespace Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (M : Model k X) (D : Input)

/-- Right hand side of the upper bound. The strip is a bounded observable.
The denominator must be positive for the bound to be applied. -/
def rankUpper (m : ℕ) (θ H : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (1-θ)⁻¹ * D.tailPower (k+1-m) ((1-θ)*H) +
    ENNReal.ofReal (D.rankSlope (k+1-m) θ H) * M.rankStrip (M.stationary D) 0 (θ*H) H) /
  ENNReal.ofReal ((m:ℝ)+1 - D.rankSlope (k+1-m) θ H)

lemma rank_scaled_point (hs : D.load < capacity k) {m : ℕ} (hm : m ≤ k)
    {θ H x : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1) (hH : 0 ≤ H) (hx : H ≤ x) :
    ENNReal.ofReal ((m:ℝ)+1) * ENNReal.ofReal (M.rankAt (M.stationary D) 0 x) ≤
      ENNReal.ofReal (D.tail ((1-θ)*x)^(k+1-m)) +
      ENNReal.ofReal (D.rankCoeff (k+1-m) θ H) *
        ENNReal.ofReal (M.rankAt (M.stationary D) 0 (θ*x)) := by
  have hn := hH.trans hx
  have hu := M.rank_iterate_stationary D hs hm (mul_nonneg h₀.le hn)
    (mul_nonneg (sub_nonneg.mpr h₁.le) hn)
  rw [show θ*x+(1-θ)*x = x by ring, mul_right_comm D.load] at hu
  have hc := mul_le_mul_of_nonneg_right (D.rankCoeff_anti (k+1-m) h₁ hx)
    (M.rankAt_nn (M.stationary D) 0 (θ*x))
  rw [← ENNReal.ofReal_mul (show 0 ≤ (m:ℝ)+1 by positivity),
    ← ENNReal.ofReal_mul (D.rankCoeff_nn _ _ _),
    ← ENNReal.ofReal_add (pow_nonneg (D.rank_tail_nn _) _)
      (mul_nonneg (D.rankCoeff_nn _ _ _) (M.rankAt_nn _ _ _))]
  exact ENNReal.ofReal_le_ofReal (hu.trans (add_le_add le_rfl hc))

lemma rank_scaled_strip (hs : D.load < capacity k) {m : ℕ} (hm : m ≤ k)
    {θ H : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1) (hH : 0 ≤ H) (T : ℝ) :
    ENNReal.ofReal ((m:ℝ)+1) * M.rankStrip (M.stationary D) 0 H T ≤
      ENNReal.ofReal (1-θ)⁻¹ * D.tailPower (k+1-m) ((1-θ)*H) +
      ENNReal.ofReal (D.rankSlope (k+1-m) θ H) * M.rankStrip (M.stationary D) 0 (θ*H) (θ*T) := by
  letI := M.stationary_prob D hs
  let f (x : ℝ) := ENNReal.ofReal (M.rankAt (M.stationary D) 0 x)
  let g (x : ℝ) := ENNReal.ofReal (D.tail x^(k+1-m))
  have hf : Measurable f := (M.rankAt_anti _ _).measurable.ennreal_ofReal
  have hg : Measurable g := (D.rank_tail_continuous.measurable.pow_const _).ennreal_ofReal
  have he : (∫⁻ x in Ioc H T, ENNReal.ofReal ((m:ℝ)+1) * f x) ≤
      ∫⁻ x in Ioc H T, g ((1-θ)*x) +
        ENNReal.ofReal (D.rankCoeff (k+1-m) θ H) * f (θ*x) :=
    setLIntegral_mono' measurableSet_Ioc fun _ hx =>
      M.rank_scaled_point D hs hm h₀ h₁ hH hx.1.le
  have hgs : Measurable (fun x => g ((1-θ)*x)) := hg.comp (measurable_const.mul measurable_id)
  rw [lintegral_const_mul _ hf, lintegral_add_left hgs,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, rank_scale_interval hg (sub_pos.mpr h₁),
    rank_scale_interval hf h₀, ← mul_assoc (ENNReal.ofReal (D.rankCoeff _ _ _)),
    ← ENNReal.ofReal_mul (D.rankCoeff_nn _ _ _)] at he
  exact he.trans (add_le_add (mul_le_mul_right
    (lintegral_mono_set Ioc_subset_Ioi_self) _) le_rfl)

lemma rank_absorb_strip (hs : D.load < capacity k) {m : ℕ} (hm : m ≤ k)
    {θ H : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1) (hH : 0 ≤ H) (T : ℝ) :
    ENNReal.ofReal ((m:ℝ)+1 - D.rankSlope (k+1-m) θ H) * M.rankStrip (M.stationary D) 0 H T ≤
      ENNReal.ofReal (1-θ)⁻¹ * D.tailPower (k+1-m) ((1-θ)*H) +
      ENNReal.ofReal (D.rankSlope (k+1-m) θ H) * M.rankStrip (M.stationary D) 0 (θ*H) H := by
  letI := M.stationary_prob D hs
  have hsub : Ioc (θ*H) (θ*T) ⊆ Ioc (θ*H) H ∪ Ioc H T := by
    intro x hx
    rcases le_or_gt x H with h|h
    · exact .inl ⟨hx.1,h⟩
    · have hT : 0 ≤ T := nonneg_of_mul_nonneg_right ((hH.trans h.le).trans hx.2) h₀
      exact .inr ⟨h,hx.2.trans (mul_le_of_le_one_left hT h₁.le)⟩
  have hstrip : M.rankStrip (M.stationary D) 0 (θ*H) (θ*T) ≤
      M.rankStrip (M.stationary D) 0 (θ*H) H + M.rankStrip (M.stationary D) 0 H T :=
    (lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)
  rw [ENNReal.ofReal_sub _ (D.rankSlope_nn _ h₀ _),
    ENNReal.sub_mul (fun _ _ => M.rankStrip_finite _ _ _ _), tsub_le_iff_right,
    add_assoc, ← mul_add]
  exact (M.rank_scaled_strip D hs hm h₀ h₁ hH T).trans
    (add_le_add le_rfl (mul_le_mul_right hstrip _))

/-- The noninteger remainder formula, with the coefficient cleared.
It also holds for any other m satisfying the displayed strict inequality. -/
theorem rank_remainder_bound (hs : D.load < capacity k) {m : ℕ} (hm : m ≤ k)
    {θ H : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1) (hH : 0 ≤ H)
    (hc : D.rankSlope (k+1-m) θ H < (m:ℝ)+1) :
    M.rankRemainder (M.stationary D) 0 H ≤ M.rankUpper D m θ H := by
  have hp := ENNReal.ofReal_pos.mpr (sub_pos.mpr hc)
  rw [rankUpper, ENNReal.le_div_iff_mul_le (.inl hp.ne') (.inl ENNReal.ofReal_ne_top),
    mul_comm, M.rankRemainder_iSup, ENNReal.mul_iSup]
  exact iSup_le fun n => M.rank_absorb_strip D hs hm h₀ h₁ hH n

lemma rankUpper_finite (hs : D.load < capacity k) {m : ℕ}
    {θ H : ℝ} (h₁ : θ < 1) (hH : 0 ≤ H)
    (hc : D.rankSlope (k+1-m) θ H < (m:ℝ)+1)
    (hi : D.tailPower (k+1-m) 0 ≠ ⊤) :
    M.rankUpper D m θ H ≠ ⊤ := by
  letI := M.stationary_prob D hs
  have hj := ne_top_of_le_ne_top hi (D.tailPower_anti _ (mul_nonneg (sub_nonneg.mpr h₁.le) hH))
  exact ENNReal.div_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hj,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (M.rankStrip_finite _ _ _ _)⟩)
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr hc)).ne'

/-- The upper implication of the service-tail criterion. -/
theorem meanWait_finite_of_rank (hs : D.load < capacity k) {m : ℕ} (hm : m ≤ k)
    (ha : D.load < (m:ℝ)+1) (hi : D.tailPower (k+1-m) 0 ≠ ⊤) :
    M.meanWait (M.stationary D) ≠ ⊤ := by
  letI := M.stationary_prob D hs
  obtain ⟨θ,h₀,h₁,hθ⟩ := D.rankTheta_exists ha
  have hr : 0 < k+1-m := by omega
  obtain ⟨H,hH,hc⟩ := ((eventually_ge_atTop (0 : ℝ)).and (D.rankSlope_eventually hr h₁ hθ)).exists
  have hu := M.rank_remainder_bound D hs hm h₀ h₁ hH hc
  rw [← M.rankRemainder_wait, M.rankRemainder_split _ _ hH]
  exact ENNReal.add_ne_top.mpr ⟨M.rankStrip_finite _ _ _ _,
    ne_top_of_le_ne_top (M.rankUpper_finite D hs h₁ hH hc hi) hu⟩

/-- The explicit upper bound goes to zero whenever the input integral is finite. -/
theorem rankUpper_vanish (hs : D.load < capacity k) {m : ℕ} (hm : m ≤ k)
    {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1) (ha : D.load / θ < (m:ℝ)+1)
    (hi : D.tailPower (k+1-m) 0 ≠ ⊤) :
    Tendsto (M.rankUpper D m θ) atTop (𝓝 0) := by
  letI := M.stationary_prob D hs
  have ha' : D.load < (m:ℝ)+1 :=
    ((div_lt_iff₀ h₀).mp ha).trans_le (mul_le_of_le_one_right (by positivity) h₁.le)
  have hw := M.meanWait_finite_of_rank D hs hm ha' hi
  rw [← M.rankRemainder_wait] at hw
  have hf : Tendsto (fun H => M.rankStrip (M.stationary D) 0 (θ*H) H) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((M.rankRemainder_vanish _ hw).comp (tendsto_id.const_mul_atTop h₀))
      (fun _ => zero_le) (fun _ => M.rankStrip_le _ _ _ _)
  have hg : Tendsto (fun H => D.tailPower (k+1-m) ((1-θ)*H)) atTop (𝓝 0) :=
    (D.tailPower_vanish hi).comp (tendsto_id.const_mul_atTop (sub_pos.mpr h₁))
  have hc := D.rankSlope_limit (r := k+1-m) (by omega) h₁
  have hn := (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1-θ)⁻¹) hg
    (.inr ENNReal.ofReal_ne_top)).add
    (ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal hc) (.inr ENNReal.zero_ne_top)
      hf (.inr ENNReal.ofReal_ne_top))
  have hd := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (m:ℝ)+1)).sub hc)
  have hp := ENNReal.ofReal_pos.mpr (sub_pos.mpr ha)
  simpa only [mul_zero, add_zero, ENNReal.zero_div] using!
    (ENNReal.Tendsto.div hn (.inr hp.ne') hd (.inl ENNReal.ofReal_ne_top))

end Model
end MGkQueue
