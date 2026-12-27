module

public import RankUpper

@[expose] public section

/-!
# An integrable error term at the critical rank

The product Z d(Z/2) for the capped rank Z is dominated in expectation by
the integral J. This bound is uniform in the cap. Its two inputs are the
mean wait and the integral with one more power of d.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue

lemma rank_scale_ray {f : ℝ → ℝ≥0∞} (hf : Measurable f) {c : ℝ} (hc : 0 < c) :
    (∫⁻ x in Ioi (0 : ℝ), f (c*x)) = ENNReal.ofReal c⁻¹ * ∫⁻ t in Ioi (0 : ℝ), f t := by
  have he : (fun x => c*x) ⁻¹' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext x
    simp only [mem_preimage, mem_Ioi, mul_pos_iff_of_pos_left hc]
  have h := setLIntegral_map (μ := volume) (s := Ioi (0 : ℝ))
    (g := fun x => c*x) measurableSet_Ioi hf (measurable_const.mul measurable_id)
  rw [he, Real.map_volume_mul_left hc.ne', abs_of_pos (inv_pos.mpr hc),
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul] at h
  exact h.symm

lemma Input.rank_tail_le (D : Input) {x : ℝ} (hx : 0 ≤ x) : D.tail x ≤ D.load :=
  integral_mono (D.tail_int hx) D.finiteMean fun _ => excess_le hx (size_nn _)

namespace Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X) (D : Input)

/-- The integral J in the critical-rank estimate. -/
def rankError (a : ℕ) :=
  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (D.tail (t/2)) *
    ENNReal.ofReal (M.rankAt (M.stationary D) a t)

variable [MeasurableSingletonClass X]

lemma rank_half_point (hs : D.load < capacity k) {m : ℕ} (hm : m ≤ k)
    {t : ℝ} (ht : 0 ≤ t) :
    M.rankAt (M.stationary D) m t ≤
      D.tail (t/2)^(k+1-m) + D.rankCoeff (k+1-m) (1/2) 0 *
        M.rankAt (M.stationary D) 0 (t/2) := by
  letI := M.stationary_prob D hs
  have h := div_nonneg ht (show (0:ℝ) ≤ 2 by norm_num)
  have hu := M.rank_single_iterate (M.stationary D) (D.rank_tail_nn (t/2))
    (fun i => M.rank_bound_stationary D i hs h h)
    (r := k+1-m) (m := m) (by omega)
  rw [add_halves, mul_right_comm D.load] at hu
  have hc := D.rankCoeff_anti (k+1-m) (show (1:ℝ)/2 < 1 by norm_num) ht
  unfold Input.rankCoeff at hc
  rw [show (1-(1:ℝ)/2)*t = t/2 by ring] at hc
  exact hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (M.rankAt_nn _ _ _)))

lemma rank_error_point (hs : D.load < capacity k) {m : ℕ} (hm : m ≤ k)
    {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (D.tail (t/2)) * ENNReal.ofReal (M.rankAt (M.stationary D) m t) ≤
      ENNReal.ofReal (D.tail (t/2)^(k+1-m+1)) +
      ENNReal.ofReal (D.load * D.rankCoeff (k+1-m) (1/2) 0) *
        ENNReal.ofReal (M.rankAt (M.stationary D) 0 (t/2)) := by
  have hc := D.rankCoeff_nn (k+1-m) (1/2) 0
  have hf := M.rankAt_nn (M.stationary D) 0 (t/2)
  have hn := D.rank_tail_nn (t/2)
  rw [← ENNReal.ofReal_mul hn, ← ENNReal.ofReal_mul (mul_nonneg D.load_nn hc),
    ← ENNReal.ofReal_add (pow_nonneg hn _) (mul_nonneg (mul_nonneg D.load_nn hc) hf)]
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_left (M.rank_half_point D hs hm ht) hn).trans
  rw [mul_add, pow_succ', mul_assoc D.load]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (D.rank_tail_le (div_nonneg ht (show (0:ℝ) ≤ 2 by norm_num)))
    (mul_nonneg hc hf))

theorem rank_error_bound (hs : D.load < capacity k) {m : ℕ} (hm : m ≤ k) :
    M.rankError D m ≤
      2 * D.tailPower (k+1-m+1) 0 +
      ENNReal.ofReal (D.load * D.rankCoeff (k+1-m) (1/2) 0) *
        (2 * M.meanWait (M.stationary D)) := by
  letI := M.stationary_prob D hs
  let f (x : ℝ) := ENNReal.ofReal (M.rankAt (M.stationary D) 0 x)
  let g (x : ℝ) := ENNReal.ofReal (D.tail x^(k+1-m+1))
  have hf : Measurable f := (M.rankAt_anti _ _).measurable.ennreal_ofReal
  have hg : Measurable g := (D.rank_tail_continuous.measurable.pow_const _).ennreal_ofReal
  have hh : (0:ℝ) < 1/2 := by norm_num
  have hgs : Measurable (fun x => g ((1/2)*x)) := hg.comp (measurable_const.mul measurable_id)
  have he : M.rankError D m ≤
      ∫⁻ x in Ioi (0 : ℝ), g ((1/2)*x) +
        ENNReal.ofReal (D.load * D.rankCoeff (k+1-m) (1/2) 0) * f ((1/2)*x) := by
    refine setLIntegral_mono' measurableSet_Ioi fun x hx => ?_
    rw [show (1:ℝ)/2*x = x/2 by ring]
    exact M.rank_error_point D hs hm (le_of_lt hx)
  rw [lintegral_add_left hgs, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    rank_scale_ray hg hh, rank_scale_ray hf hh,
    show ENNReal.ofReal ((1:ℝ)/2)⁻¹ = 2 by norm_num] at he
  rw [← M.rankRemainder_wait]
  exact he

theorem rank_error_finite (hs : D.load < capacity k) {m : ℕ} (hm : m ≤ k)
    (hi : D.tailPower (k+1-m+1) 0 ≠ ⊤)
    (hw : M.meanWait (M.stationary D) ≠ ⊤) : M.rankError D m ≠ ⊤ := by
  have h : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top h hi,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top h hw)⟩)
    (M.rank_error_bound D hs hm)

lemma rank_error_dominates (hs : D.load < capacity k) (i : Fin (k+1))
    {Z : X → ℝ} (hz : ∀ v, 0 ≤ Z v) (hle : ∀ v, Z v ≤ (M.work v).val i) :
    (∫⁻ v, ENNReal.ofReal (Z v * D.tail (Z v/2)) ∂M.stationary D) ≤ M.rankError D i.val := by
  letI := M.stationary_prob D hs
  have he (x : ℝ) : ENNReal.ofReal (D.tail (x/2)) *
      ENNReal.ofReal (M.rankAt (M.stationary D) i.val x) =
      ∫⁻ v, ENNReal.ofReal (D.tail (x/2)) *
        ENNReal.ofReal (above x ((M.work v).val i)) ∂M.stationary D := by
    rw [rankAt, ofReal_integral_eq_lintegral_ofReal (M.rankInd_int _ _ _)
      (.of_forall (M.rankInd_nn _ _)), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp_rw [M.rankInd_fin]
  have hg : Measurable (fun z : ℝ × X => ENNReal.ofReal (D.tail (z.1/2)) *
      ENNReal.ofReal (above z.1 ((M.work z.2).val i))) :=
    (D.rank_tail_continuous.measurable.comp
      (measurable_fst.div_const 2)).ennreal_ofReal.mul
      (cross_meas measurable_fst ((M.coord_meas i).comp measurable_snd)).ennreal_ofReal
  unfold rankError
  simp_rw [he]
  rw [lintegral_lintegral_swap hg.aemeasurable]
  refine lintegral_mono fun v => ?_
  calc
    _ = ∫⁻ _ in Ioo (0:ℝ) (Z v), ENNReal.ofReal (D.tail (Z v/2)) := by
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_mul (hz v), mul_comm]
    _ ≤ ∫⁻ x in Ioo (0:ℝ) (Z v), ENNReal.ofReal (D.tail (x/2)) *
        ENNReal.ofReal (above x ((M.work v).val i)) := by
      refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
      rw [above, if_pos (hx.2.trans_le (hle v)), ENNReal.ofReal_one, mul_one]
      exact ENNReal.ofReal_le_ofReal (D.rank_tail_anti (by linarith [hx.2] : x/2 ≤ Z v/2))
    _ ≤ _ := lintegral_mono_set Ioo_subset_Ioi_self

lemma rank_error_real (hs : D.load < capacity k) (i : Fin (k+1))
    (hi : M.rankError D i.val ≠ ⊤)
    {Z : X → ℝ} (hz : ∀ v, 0 ≤ Z v) (hle : ∀ v, Z v ≤ (M.work v).val i)
    (hint : Integrable (fun v => Z v * D.tail (Z v/2)) (M.stationary D)) :
    (∫ v, Z v * D.tail (Z v/2) ∂M.stationary D) ≤ (M.rankError D i.val).toReal := by
  have h := M.rank_error_dominates D hs i hz hle
  have hn (v : X) := mul_nonneg (hz v) (D.rank_tail_nn (Z v/2))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hn)] at h
  simpa only [ENNReal.toReal_ofReal (integral_nonneg hn)] using! ENNReal.toReal_mono hi h

end Model
end MGkQueue
