module

public import MeanCriterion
public import Mathlib.Probability.Distributions.Pareto

@[expose] public section

/-!
# Infinite-variance Pareto service

The physical service distribution has lower endpoint 1 and shape p.
The rate of arrivals is u. We work first with 1 < p, and prove that the
second moment diverges whenever p ≤ 2.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.Heavy

variable {p u : ℝ}

section Density

private lemma pdf_meas (p : ℝ) : Measurable (paretoPDF 1 p) :=
  (measurable_paretoPDFReal 1 p).ennreal_ofReal

private lemma pdf_lt (p : ℝ) : ∀ᵐ s ∂volume, paretoPDF 1 p s < ⊤ :=
  .of_forall fun _ => ENNReal.ofReal_lt_top

private lemma formula (hp : 1 < p) (f : ℝ → ℝ) :
    (fun s => (paretoPDF 1 p s).toReal • f s) =
      (Ici (1:ℝ)).indicator (fun s => p * s ^ (-(p+1)) * f s) := by
  funext s
  rw [paretoPDF, ENNReal.toReal_ofReal (paretoPDFReal_nonneg zero_le_one
    (zero_le_one.trans hp.le) _), smul_eq_mul, paretoPDFReal]
  by_cases hs : 1 ≤ s
  · rw [indicator_of_mem (mem_Ici.mpr hs), if_pos hs, Real.one_rpow, mul_one]
  · rw [indicator_of_notMem (mt mem_Ici.mp hs), if_neg hs, zero_mul]

theorem integrable_iff (hp : 1 < p) (f : ℝ → ℝ) :
    Integrable f (paretoMeasure 1 p) ↔
      IntegrableOn (fun s : ℝ => p * s ^ (-(p+1)) * f s) (Ioi 1) := by
  rw [paretoMeasure, integrable_withDensity_iff_integrable_smul' (pdf_meas p) (pdf_lt p),
    formula hp, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]

theorem integral_eq (hp : 1 < p) (f : ℝ → ℝ) :
    (∫ s, f s ∂paretoMeasure 1 p) =
      ∫ s : ℝ in Ioi 1, p * s ^ (-(p+1)) * f s := by
  rw [paretoMeasure, integral_withDensity_eq_integral_toReal_smul (pdf_meas p) (pdf_lt p),
    formula hp, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]

lemma first_id {s : ℝ} (hs : 0 < s) (p : ℝ) :
    p * s ^ (-(p+1)) * s = p * s ^ (-p) := by
  rw [mul_assoc, ← Real.rpow_add_one hs.ne', show -(p+1)+1 = -p by ring]

lemma second_id {s : ℝ} (hs : 0 < s) (p : ℝ) :
    p * s ^ (-(p+1)) * s^2 = p * s ^ (1-p) := by
  rw [sq, ← mul_assoc, first_id hs, mul_assoc, ← Real.rpow_add_one hs.ne',
    show -p+1 = 1-p by ring]

theorem integrable_service (hp : 1 < p) :
    Integrable (fun s => s) (paretoMeasure 1 p) := by
  rw [integrable_iff hp]
  refine IntegrableOn.congr_fun
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1) zero_lt_one).const_mul p)
    (fun s hs => ?_) measurableSet_Ioi
  exact (first_id (zero_lt_one.trans hs) p).symm

theorem service_mean (hp : 1 < p) :
    (∫ s, s ∂paretoMeasure 1 p) = p / (p-1) := by
  rw [integral_eq hp]
  have he : (∫ s : ℝ in Ioi 1, p * s ^ (-(p+1)) * s) =
      ∫ s : ℝ in Ioi 1, p * s ^ (-p) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ hs => first_id (zero_lt_one.trans hs) _
  rw [he, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow,
    show -p+1 = -(p-1) by ring, neg_div_neg_eq, mul_one_div]

theorem infinite_second (hp : 1 < p) (h₂ : p ≤ 2) :
    ¬ Integrable (fun s => s^2) (paretoMeasure 1 p) := by
  rw [integrable_iff hp]
  intro hi
  have hp₀ := zero_lt_one.trans hp
  have ht : IntegrableOn (fun s : ℝ => s ^ (1-p)) (Ioi 1) := by
    refine IntegrableOn.congr_fun (hi.div_const p) (fun s hs => ?_) measurableSet_Ioi
    rw [second_id (zero_lt_one.trans hs), mul_div_cancel_left₀ _ hp₀.ne']
  have := (integrableOn_Ioi_rpow_iff zero_lt_one).mp ht
  linarith

end Density

/-- A fixed service distribution for each shape. Varying the rate u
changes only the arrival process. -/
def pareto (p u : ℝ) (hp : 1 < p) (hu : 0 < u) : Data where
  rate := u
  positive := hu
  G := paretoMeasure 1 p
  prob := isProbabilityMeasure_paretoMeasure zero_lt_one (zero_lt_one.trans hp)
  integrable := integrable_service hp
  nonnegative := by
    rw [paretoMeasure, ae_withDensity_iff (pdf_meas p)]
    refine .of_forall fun s hs => zero_le_one.trans (le_of_not_gt fun h => ?_)
    exact hs (paretoPDF_of_lt h)

variable (hp : 1 < p) (hu : 0 < u)

theorem offered : (pareto p u hp hu).offered = u * (p / (p-1)) := by
  change u * (∫ s, s ∂paretoMeasure 1 p) = _
  rw [service_mean hp]

theorem load : (pareto p u hp hu).input.load = u * (p / (p-1)) := by
  rw [Data.load_eq, offered]

theorem load_pos : 0 < (pareto p u hp hu).input.load := by
  rw [load]
  exact mul_pos hu (div_pos (zero_lt_one.trans hp) (sub_pos.mpr hp))

theorem second_moment_top (h₂ : p ≤ 2) :
    (∫⁻ s, ENNReal.ofReal (s^2) ∂(pareto p u hp hu).G) = ⊤ := by
  by_contra ht
  exact infinite_second hp h₂ ((lintegral_ofReal_ne_top_iff_integrable
    (by fun_prop : AEStronglyMeasurable (fun s : ℝ => s^2) (pareto p u hp hu).G)
    (.of_forall fun s => sq_nonneg s)).mp ht)

lemma split_mark {f : ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable f (pareto p u hp hu).input.G) {v : ℝ} (hv : 1 ≤ v) :
    (∫ y, f y ∂(pareto p u hp hu).input.G) =
      (∫ s : ℝ in Ioc 1 v, p * s ^ (-(p+1)) * f (u*s)) +
      (∫ s : ℝ in Ioi v, p * s ^ (-(p+1)) * f (u*s)) := by
  have hm : Measurable (fun s => u*s) := by fun_prop
  change Integrable f ((paretoMeasure 1 p).map (fun s => u*s)) at hi
  rw [integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable, integrable_iff hp] at hi
  have hd : Disjoint (Ioc 1 v) (Ioi v) := disjoint_left.mpr fun _ h h' => h'.not_ge h.2
  change (∫ y, f y ∂(paretoMeasure 1 p).map (fun s => u*s)) = _
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable, integral_eq hp,
    ← Ioc_union_Ioi_eq_Ioi hv]
  exact setIntegral_union hd measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
    (hi.mono_set (Ioi_subset_Ioi hv))

lemma int_upper {v : ℝ} (hv : 0 < v) (hp : 1 < p) :
    (∫ s : ℝ in Ioi v, s ^ (-p)) = v ^ (1-p) / (p-1) := by
  rw [integral_Ioi_rpow_of_lt (by linarith) hv, show -p+1 = 1-p by ring,
    show 1-p = -(p-1) by ring, neg_div_neg_eq]

private lemma int_tail {v : ℝ} (hv : 1 ≤ v) (hp : 1 < p) (u : ℝ) :
    (∫ s : ℝ in Ioi v, p * s ^ (-(p+1)) * (u*s - u*v)) = u / (p-1) * v ^ (1-p) := by
  have hv₀ := zero_lt_one.trans_le hv
  have h₁ := (integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1) hv₀).const_mul (p*u)
  have h₂ := (integrableOn_Ioi_rpow_of_lt (by linarith : -(p+1) < -1) hv₀).const_mul (p*u*v)
  have he : (∫ s : ℝ in Ioi v, p * s ^ (-(p+1)) * (u*s - u*v)) =
      ∫ s : ℝ in Ioi v, p*u * s ^ (-p) - p*u*v * s ^ (-(p+1)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    dsimp only
    have hs₀ := hv₀.trans (mem_Ioi.mp hs)
    rw [show -p = -(p+1)+1 by ring, Real.rpow_add_one hs₀.ne']
    ring
  rw [he, integral_sub h₁ h₂, integral_const_mul, integral_const_mul, int_upper hv₀ hp,
    integral_Ioi_rpow_of_lt (by linarith) hv₀, show -(p+1)+1 = -p by ring,
    neg_div_neg_eq, show 1-p = -p+1 by ring, Real.rpow_add_one hv₀.ne']
  have h₀ := zero_lt_one.trans hp
  have h₃ := sub_pos.mpr hp
  field_simp
  ring

theorem tail_scaled {v : ℝ} (hv : 1 ≤ v) :
    (pareto p u hp hu).input.tail (u*v) = u / (p-1) * v ^ (1-p) := by
  have hv₀ := zero_lt_one.trans_le hv
  let D := (pareto p u hp hu).input
  have hm : Measurable (fun s => excess (u*v) (size s)) := by unfold size; fun_prop
  rw [Input.tail, split_mark hp hu hm (D.tail_int (mul_pos hu hv₀).le) hv]
  have hz : (∫ s : ℝ in Ioc 1 v, p * s ^ (-(p+1)) * excess (u*v) (size (u*s))) = 0 := by
    refine (setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioc ?_).trans (integral_zero _ _)
    intro s hs
    dsimp only
    rw [size, excess, max_eq_right (sub_nonpos.mpr (max_le
      (mul_le_mul_of_nonneg_left hs.2 hu.le) (mul_pos hu hv₀).le)), mul_zero]
  rw [hz, zero_add, ← int_tail hv hp]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  dsimp only
  have hs₀ := hv₀.trans (mem_Ioi.mp hs)
  rw [size, max_eq_left (mul_pos hu hs₀).le, excess,
    max_eq_left (sub_nonneg.mpr (mul_le_mul_of_nonneg_left (mem_Ioi.mp hs).le hu.le))]

def tailConst (p u : ℝ) := u / (p-1) / u ^ (1-p)

theorem tailConst_pos (hp : 1 < p) (hu : 0 < u) : 0 < tailConst p u :=
  div_pos (div_pos hu (sub_pos.mpr hp)) (Real.rpow_pos_of_pos hu _)

/-- Exact integrated tail above the lower endpoint of the scaled support. -/
theorem tail_eq {x : ℝ} (hx : u ≤ x) :
    (pareto p u hp hu).input.tail x = tailConst p u * x ^ (1-p) := by
  have ht := tail_scaled hp hu ((one_le_div hu).mpr hx)
  rw [mul_div_cancel₀ _ hu.ne', Real.div_rpow (hu.trans_le hx).le hu.le] at ht
  rw [ht, tailConst]
  ring

end MGkQueue.Heavy
