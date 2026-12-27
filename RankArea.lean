module

public import RankLower

@[expose] public section

/-!
# Integrating the rank bounds

The service integral and the expected excess of a workload are extended
nonnegative reals. In particular none of the formulas assumes finite
stationary workload means.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue

/-- A nonnegative integrable tail has vanishing remainder. -/
lemma rank_tail_vanish {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hi : (∫⁻ x in Ioi (0 : ℝ), f x) ≠ ⊤) :
    Tendsto (fun h => ∫⁻ x in Ioi h, f x) atTop (𝓝 0) := by
  let bound := (Ioi (0 : ℝ)).indicator f
  have hb : (∫⁻ x, bound x) ≠ ⊤ := by
    unfold bound
    rwa [lintegral_indicator measurableSet_Ioi]
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := volume)
    (l := (atTop : Filter ℝ)) (F := fun h => (Ioi h).indicator f) (f := fun _ => 0)
    bound (.of_forall fun _ => hf.indicator measurableSet_Ioi)
    (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with h hh
      refine .of_forall fun x => ?_
      by_cases hx : h < x
      · simp [indicator, bound, hx, hh.trans_lt hx]
      · simp [indicator, hx])
    hb (.of_forall fun x => by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop x] with h hh
      exact (indicator_of_notMem (show x ∉ Ioi h from not_lt.mpr hh) _).symm)
  simpa only [lintegral_indicator measurableSet_Ioi, lintegral_zero] using! h

/-- Positive scaling on a finite interval, with the Jacobian explicit. -/
lemma rank_scale_interval {f : ℝ → ℝ≥0∞} (hf : Measurable f) {c : ℝ} (hc : 0 < c)
    (H T : ℝ) :
    (∫⁻ x in Ioc H T, f (c*x)) = ENNReal.ofReal c⁻¹ * ∫⁻ t in Ioc (c*H) (c*T), f t := by
  have he : (fun x => c*x) ⁻¹' Ioc (c*H) (c*T) = Ioc H T := by
    ext x
    simp only [mem_preimage, mem_Ioc, mul_lt_mul_iff_right₀ hc, mul_le_mul_iff_right₀ hc]
  have h := setLIntegral_map (μ := volume) (s := Ioc (c*H) (c*T))
    (g := fun x => c*x) measurableSet_Ioc hf (measurable_const.mul measurable_id)
  rw [he, Real.map_volume_mul_left hc.ne', abs_of_pos (inv_pos.mpr hc),
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul] at h
  exact h.symm

namespace Input
variable (D : Input)

/-- The integrated service tail to the power r, starting at H. -/
def tailPower (r : ℕ) (H : ℝ) :=
  ∫⁻ x in Ioi H, ENNReal.ofReal (D.tail x ^ r)

lemma tailPower_anti (r : ℕ) : Antitone (D.tailPower r) :=
  fun _ _ h => lintegral_mono_set (Ioi_subset_Ioi h)

lemma tailPower_vanish {r : ℕ} (hi : D.tailPower r 0 ≠ ⊤) :
    Tendsto (D.tailPower r) atTop (𝓝 0) :=
  rank_tail_vanish (D.rank_tail_continuous.measurable.pow_const r).ennreal_ofReal hi

end Input

namespace Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X) (D : Input)
    (μ : Measure X)

def rankRemainder (a : ℕ) (H : ℝ) :=
  ∫⁻ x in Ioi H, ENNReal.ofReal (M.rankAt μ a x)

def rankStrip (a : ℕ) (H T : ℝ) :=
  ∫⁻ x in Ioc H T, ENNReal.ofReal (M.rankAt μ a x)

lemma rankRemainder_anti (a : ℕ) : Antitone (M.rankRemainder μ a) :=
  fun _ _ h => lintegral_mono_set (Ioi_subset_Ioi h)

lemma rankStrip_le (a : ℕ) (H T : ℝ) :
    M.rankStrip μ a H T ≤ M.rankRemainder μ a H :=
  lintegral_mono_set Ioc_subset_Ioi_self

lemma rankRemainder_split (a : ℕ) {H T : ℝ} (h : H ≤ T) :
    M.rankRemainder μ a H = M.rankStrip μ a H T + M.rankRemainder μ a T := by
  unfold rankRemainder rankStrip
  rw [← Ioc_union_Ioi_eq_Ioi h, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]

lemma rankRemainder_iSup (a : ℕ) (H : ℝ) :
    M.rankRemainder μ a H = ⨆ n : ℕ, M.rankStrip μ a H n := by
  have hu : Ioi H = ⋃ n : ℕ, Ioc H (n : ℝ) := by
    ext x
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    constructor
    · intro h
      obtain ⟨n,hn⟩ := exists_nat_gt x
      exact ⟨n,h,hn.le⟩
    · exact fun ⟨_,h,_⟩ => h
  unfold rankRemainder rankStrip
  rw [hu, setLIntegral_iUnion_of_directed]
  exact Monotone.directed_le (fun _ _ h => Ioc_subset_Ioc_right (Nat.cast_le.mpr h))

lemma rankStrip_finite [IsProbabilityMeasure μ] (a : ℕ) (H T : ℝ) :
    M.rankStrip μ a H T ≠ ⊤ := by
  apply ne_of_lt
  refine lt_of_le_of_lt (setLIntegral_mono' (g := fun _ => 1) measurableSet_Ioc
    (fun x _ => ?_)) ?_
  · simpa only [ENNReal.ofReal_one] using! ENNReal.ofReal_le_ofReal (M.rankAt_le μ a x)
  · rw [setLIntegral_const, one_mul, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top

lemma rankAt_eq_real (i : Fin (k+1)) (x : ℝ) :
    M.rankAt μ i.val x = μ.real {v | x < (M.work v).val i} := by
  have he : M.rankInd i.val x = {v | x < (M.work v).val i}.indicator (1 : X → ℝ) := by
    funext v
    rw [M.rankInd_fin]
    simp [above, indicator]
  rw [rankAt, he, integral_indicator_one (measurableSet_lt measurable_const (M.coord_meas i))]

lemma rankAt_wait (x : ℝ) : M.rankAt μ 0 x = μ.real {v | x < M.W v} :=
  M.rankAt_eq_real μ 0 x

variable [IsFiniteMeasure μ]

lemma rankRemainder_excess (i : Fin (k+1)) (H : ℝ) :
    M.rankRemainder μ i.val H =
      ∫⁻ v, ENNReal.ofReal (excess H ((M.work v).val i)) ∂μ := by
  have h (x : ℝ) : ENNReal.ofReal (M.rankAt μ i.val x) =
      ∫⁻ v, ENNReal.ofReal (above x ((M.work v).val i)) ∂μ := by
    rw [rankAt, ofReal_integral_eq_lintegral_ofReal (M.rankInd_int μ _ _)
      (.of_forall (M.rankInd_nn _ _))]
    simp_rw [M.rankInd_fin]
  unfold rankRemainder
  simp_rw [h]
  rw [lintegral_lintegral_swap (cross_meas measurable_fst
    ((M.coord_meas i).comp measurable_snd)).ennreal_ofReal.aemeasurable]
  refine lintegral_congr fun v => ?_
  let u := (M.work v).val i
  have he : (fun x => ENNReal.ofReal (above x u)) = (Iio u).indicator (1 : ℝ → ℝ≥0∞) := by
    funext x
    by_cases h : x < u <;> simp [above, indicator, h]
  change (∫⁻ x in Ioi H, ENNReal.ofReal (above x u)) = ENNReal.ofReal (excess H u)
  rw [he, lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
    Iio_inter_Ioi, Real.volume_Ioo, excess, ENNReal.ofReal_max, ENNReal.ofReal_zero,
    max_eq_left (zero_le)]

lemma rankRemainder_mean (i : Fin (k+1)) :
    M.rankRemainder μ i.val 0 = ∫⁻ v, ENNReal.ofReal ((M.work v).val i) ∂μ := by
  rw [M.rankRemainder_excess μ i]
  exact lintegral_congr fun v => by rw [excess, sub_zero, max_eq_left ((M.work v).2.2 i)]

theorem rankRemainder_wait : M.rankRemainder μ 0 0 = M.meanWait μ :=
  M.rankRemainder_mean μ 0

lemma rankRemainder_vanish {a : ℕ} (hi : M.rankRemainder μ a 0 ≠ ⊤) :
    Tendsto (M.rankRemainder μ a) atTop (𝓝 0) :=
  rank_tail_vanish (M.rankAt_anti μ a).measurable.ennreal_ofReal hi

/-- The lower bound integrates without any prior assumption on the mean. -/
theorem rank_integral_lower [MeasurableSingletonClass X] (hs : D.load < capacity k)
    {m r : ℕ} (hm : m+r = k+1) {H : ℝ} (hH : 0 ≤ H) :
    D.tailPower r H ≤ ENNReal.ofReal (D.rankFactor k r) * M.rankRemainder (M.stationary D) m H := by
  unfold rankRemainder
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun x hx => ?_
  rw [← ENNReal.ofReal_mul (D.rankFactor_pos _ _).le]
  exact ENNReal.ofReal_le_ofReal (M.rank_power_lower D hs hm (hH.trans (le_of_lt hx)))

end Model
end MGkQueue
