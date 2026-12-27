module

public import ConverseRank

@[expose] public section

/-!
# Localized insertion error at the critical rank

The expected product of a workload excess and a service tail is bounded
by a weighted integral over a ray. Moving that ray to half scale compares
it to the ordinary excess mean at the immediately preceding rank.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace MGkQueue

/-- Change variables on a ray whose endpoint may be positive. -/
lemma half_ray {f : ℝ → ℝ≥0∞} (hf : Measurable f) (Y : ℝ) :
    (∫⁻ x in Ioi (2*Y), f (x/2)) = 2 * ∫⁻ t in Ioi Y, f t := by
  let c := (1:ℝ)/2
  have hc : 0 < c := by norm_num [c]
  have he : (fun x => c*x) ⁻¹' Ioi Y = Ioi (2*Y) := by
    ext x
    simp only [mem_preimage, mem_Ioi, c]
    constructor <;> intro hx <;> linarith
  have h := setLIntegral_map (μ := volume) (s := Ioi Y)
    (g := fun x => c*x) measurableSet_Ioi hf (measurable_const.mul measurable_id)
  rw [he, Real.map_volume_mul_left hc.ne', abs_of_pos (inv_pos.mpr hc),
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    show ENNReal.ofReal c⁻¹ = 2 by norm_num [c]] at h
  simp_rw [show ∀ x : ℝ, c*x = x/2 from fun x => by unfold c; ring] at h
  exact h.symm

namespace Input
variable (D : Input)

def edgeFactor (k m : ℕ) :=
  D.rankFactor k (k+1-m+1) + D.load * D.rankCoeff (k+1-m) (1/2) 0

lemma edgeFactor_nn (k m : ℕ) : 0 ≤ D.edgeFactor k m :=
  add_nonneg (D.rankFactor_pos _ _).le (mul_nonneg D.load_nn (D.rankCoeff_nn _ _ _))

end Input

namespace Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
variable (M : Model k X) (D : Input)
variable (i l : Fin (k+1)) {H K Y : ℝ}

lemma edge_point (hs : D.load < capacity k) (hil : i.val + 1 = l.val)
    {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (D.tail (t/2)) * ENNReal.ofReal (M.rankAt (M.stationary D) l.val t) ≤
      ENNReal.ofReal (D.edgeFactor k l.val) *
        ENNReal.ofReal (M.rankAt (M.stationary D) i.val (t/2)) := by
  letI := M.stationary_prob D hs
  apply (M.rank_error_point D hs (Nat.le_of_lt_succ l.isLt) ht).trans
  rw [Input.edgeFactor, ENNReal.ofReal_add (D.rankFactor_pos _ _).le
    (mul_nonneg D.load_nn (D.rankCoeff_nn _ _ _)), add_mul,
    ← ENNReal.ofReal_mul (D.rankFactor_pos _ _).le]
  exact add_le_add (ENNReal.ofReal_le_ofReal (M.rank_power_lower D hs (by omega)
    (div_nonneg ht (by norm_num))))
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (M.rankAt_mono _ (Nat.zero_le i.val) (t/2))) _)

lemma edge_area (hs : D.load < capacity k) (hil : i.val + 1 = l.val)
    (hY : 0 ≤ Y) :
    (∫⁻ t in Ioi (2*Y), ENNReal.ofReal (D.tail (t/2)) *
      ENNReal.ofReal (M.rankAt (M.stationary D) l.val t)) ≤
      ENNReal.ofReal (D.edgeFactor k l.val) *
        (2 * M.rankRemainder (M.stationary D) i.val Y) := by
  letI := M.stationary_prob D hs
  unfold rankRemainder
  rw [← half_ray (f := fun t => ENNReal.ofReal (M.rankAt (M.stationary D) i.val t))
    (M.rankAt_anti _ _).measurable.ennreal_ofReal,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => M.edge_point D i l hs hil ?_
  exact le_trans (by positivity) (le_of_lt ht)


lemma edge_dominates (hs : D.load < capacity k) (Y : ℝ)
    {Z : X → ℝ} (hle : ∀ v, Z v ≤ (M.work v).val l) :
    (∫⁻ v, ENNReal.ofReal (excess (2*Y) (Z v) * D.tail (Z v/2)) ∂M.stationary D) ≤
      ∫⁻ t in Ioi (2*Y), ENNReal.ofReal (D.tail (t/2)) *
        ENNReal.ofReal (M.rankAt (M.stationary D) l.val t) := by
  letI := M.stationary_prob D hs
  have he (x : ℝ) : ENNReal.ofReal (D.tail (x/2)) *
      ENNReal.ofReal (M.rankAt (M.stationary D) l.val x) =
      ∫⁻ v, ENNReal.ofReal (D.tail (x/2)) *
        ENNReal.ofReal (above x ((M.work v).val l)) ∂M.stationary D := by
    rw [rankAt, ofReal_integral_eq_lintegral_ofReal (M.rankInd_int _ _ _)
      (.of_forall (M.rankInd_nn _ _)), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp_rw [M.rankInd_fin]
  have hg : Measurable (fun z : ℝ × X => ENNReal.ofReal (D.tail (z.1/2)) *
      ENNReal.ofReal (above z.1 ((M.work z.2).val l))) :=
    (D.rank_tail_continuous.measurable.comp
      (measurable_fst.div_const 2)).ennreal_ofReal.mul
      (cross_meas measurable_fst ((M.coord_meas l).comp measurable_snd)).ennreal_ofReal
  simp_rw [he]
  rw [lintegral_lintegral_swap hg.aemeasurable]
  refine lintegral_mono fun v => ?_
  calc
    _ = ∫⁻ _ in Ioo (2*Y) (Z v), ENNReal.ofReal (D.tail (Z v/2)) := by
      rw [setLIntegral_const, Real.volume_Ioo, ENNReal.ofReal_mul (excess_nn _ _), mul_comm]
      unfold excess
      rcases le_total (Z v - 2*Y) 0 with h | h
      · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
      · rw [max_eq_left h]
    _ ≤ ∫⁻ x in Ioo (2*Y) (Z v), ENNReal.ofReal (D.tail (x/2)) *
        ENNReal.ofReal (above x ((M.work v).val l)) := by
      refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
      rw [above, if_pos (hx.2.trans_le (hle v)), ENNReal.ofReal_one, mul_one]
      exact ENNReal.ofReal_le_ofReal (D.rank_tail_anti (by linarith [hx.2] : x/2 ≤ Z v/2))
    _ ≤ _ := lintegral_mono_set Ioo_subset_Ioi_self

open Converse

omit [MeasurableSingletonClass X] in
lemma edge_int (μ : Measure X) [IsFiniteMeasure μ] (H : ℝ) (hK : 0 ≤ K) (hY : 0 ≤ Y) :
    Integrable (fun v => excess (2*Y) (zone l H K (M.work v)) *
      D.tail (zone l H K (M.work v) / 2)) μ := by
  have hz := (zone_meas l H K).comp M.obs
  refine bounded_int (((excess_meas _).comp hz).mul
    (D.rank_tail_continuous.measurable.comp (hz.div_const 2)))
    (fun _ => mul_nonneg (excess_nn _ _) (D.rank_tail_nn _))
    (c := K * D.load) (fun v => ?_)
  exact mul_le_mul ((excess_le (by positivity) (zone_nn _ _ hK _)).trans (zone_le _ _ _ _))
    (D.rank_tail_le (div_nonneg (zone_nn _ _ hK _) (by norm_num))) (D.rank_tail_nn _) hK

/-- Uniform in the cap and in the height at which the critical rank is shifted. -/
theorem edge_real (hs : D.load < capacity k) (hil : i.val + 1 = l.val)
    (hi : Integrable (fun v => (M.work v).val i) (M.stationary D))
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hY : 0 ≤ Y) :
    (∫ v, excess (2*Y) (zone l H K (M.work v)) *
        D.tail (zone l H K (M.work v) / 2) ∂M.stationary D) ≤
      D.edgeFactor k l.val * (2 * M.realExcess D i Y) := by
  letI := M.stationary_prob D hs
  have h := (M.edge_dominates D l hs Y (fun v => zone_rank l hH K (M.work v))).trans
    (M.edge_area D i l hs hil hY)
  have hn := M.realExcess_nn D i Y
  have hp := D.edgeFactor_nn k l.val
  rw [← ofReal_integral_eq_lintegral_ofReal (M.edge_int D l _ H hK hY)
      (.of_forall fun _ => mul_nonneg (excess_nn _ _) (D.rank_tail_nn _)),
    M.realExcess_area D hs hi hY, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul hp] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

end Model
end MGkQueue

