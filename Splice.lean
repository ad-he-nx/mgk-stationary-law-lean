module

public import TailOnly

@[expose] public section

/-!
# Preserving integrated tails on a finite interval

Beyond R in scaled units, move the excess mean e to a single mark
R+B of probability e/B. The rest of the mass originally above R
is returned to R. All changes to the service law are made in physical
units, keeping the arrival rate fixed.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.Data

variable (A : Data)

/-- Replace all service marks above c by a mixture at c and z. -/
private def replaced (c z w : ℝ) : Measure ℝ :=
  A.G.restrict (Iic c) + ENNReal.ofReal (A.G.real (Ioi c) - w) • Measure.dirac c +
    ENNReal.ofReal w • Measure.dirac z

section Replace

variable {c z w : ℝ}

private lemma replaced_prob (hw : 0 ≤ w) (hp : w ≤ A.G.real (Ioi c)) :
    IsProbabilityMeasure (A.replaced c z w) := by
  constructor
  simp only [replaced, Measure.add_apply, Measure.restrict_apply_univ, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [add_assoc, ← ENNReal.ofReal_add (sub_nonneg.mpr hp) hw, sub_add_cancel,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), ← compl_Iic,
    measure_add_measure_compl measurableSet_Iic, measure_univ]

private lemma replaced_support (hc : 0 ≤ c) (hz : c ≤ z) :
    ∀ᵐ s ∂A.replaced c z w, 0 ≤ s ∧ s ≤ z := by
  rw [replaced, ae_add_measure_iff, ae_add_measure_iff]
  refine ⟨⟨?_, Measure.ae_smul_measure ?_ _⟩, Measure.ae_smul_measure ?_ _⟩
  · filter_upwards [ae_restrict_of_ae A.nonnegative, ae_restrict_mem measurableSet_Iic]
      with s hs hsc
    exact ⟨hs, (mem_Iic.mp hsc).trans hz⟩
  · simp [hc, hz]
  · simp [hc.trans hz]

private lemma replaced_integral {f : ℝ → ℝ} (hi : Integrable f A.G)
    (hw : 0 ≤ w) (hp : w ≤ A.G.real (Ioi c)) (z : ℝ) :
    (∫ s, f s ∂A.replaced c z w) =
      (∫ s in Iic c, f s ∂A.G) + (A.G.real (Ioi c) - w) * f c + w * f z := by
  have hd (s a : ℝ) : Integrable f (ENNReal.ofReal a • Measure.dirac s) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  rw [replaced, integral_add_measure (hi.restrict.add_measure (hd _ _)) (hd _ _),
    integral_add_measure hi.restrict (hd _ _), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (sub_nonneg.mpr hp),
    ENNReal.toReal_ofReal hw, smul_eq_mul, smul_eq_mul]

private lemma replaced_cdf (hz : c ≤ z) {s : ℝ} (hs : s < c) (w : ℝ) :
    A.replaced c z w (Iic s) = A.G (Iic s) := by
  have hc : c ∉ Iic s := not_le.mpr hs
  have hz' : z ∉ Iic s := not_le.mpr (hs.trans_le hz)
  simp only [replaced, Measure.add_apply, Measure.restrict_apply measurableSet_Iic,
    inter_eq_left.mpr (Iic_subset_Iic.mpr hs.le), Measure.smul_apply,
    Measure.dirac_apply, indicator_of_notMem hc, indicator_of_notMem hz', smul_eq_mul,
    mul_zero, add_zero]

end Replace

private def reward (x s : ℝ) := excess x (size (A.rate*s))

private lemma reward_meas (x : ℝ) : Measurable (A.reward x) := by
  unfold reward size
  fun_prop

private lemma reward_int {x : ℝ} (hx : 0 ≤ x) : Integrable (A.reward x) A.G := by
  have h := A.input.tail_int hx
  have hm : Measurable (fun s => excess x (size s)) := by unfold size; fun_prop
  rw [input, integrable_map_measure hm.aestronglyMeasurable A.scale_meas.aemeasurable] at h
  exact h

private lemma reward_eq (x : ℝ) : A.input.tail x = ∫ s, A.reward x s ∂A.G := by
  have hm : Measurable (fun s => excess x (size s)) := by unfold size; fun_prop
  rw [Input.tail, input, integral_map A.scale_meas.aemeasurable hm.aestronglyMeasurable]
  rfl

variable {R : ℝ} (hR : 0 ≤ R)
include hR

private lemma excess_above :
    A.input.tail R = ∫ s in Ioi (R / A.rate), A.reward R s ∂A.G := by
  have hz : (∫ s in Iic (R / A.rate), A.reward R s ∂A.G) = 0 := by
    refine (setIntegral_congr_fun (g := fun _ => 0) measurableSet_Iic ?_).trans (integral_zero _ _)
    intro s hs
    exact max_eq_right (sub_nonpos.mpr (max_le ((le_div_iff₀' A.positive).mp hs) hR))
  rw [A.reward_eq, ← integral_add_compl (measurableSet_Iic (a := R / A.rate))
    (A.reward_int hR), compl_Iic, hz, zero_add]

private lemma mass_pos (he : 0 < A.input.tail R) :
    0 < A.G.real (Ioi (R / A.rate)) := by
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  intro hz
  rw [A.excess_above hR, Measure.restrict_eq_zero.mpr hz, integral_zero_measure] at he
  exact (lt_irrefl _ he)

private lemma decompose {x : ℝ} (hx : 0 ≤ x) (hxr : x ≤ R) :
    A.input.tail x =
      (∫ s in Iic (R / A.rate), A.reward x s ∂A.G) +
      A.G.real (Ioi (R / A.rate)) * (R-x) + A.input.tail R := by
  have hi : (∫ s in Ioi (R / A.rate), A.reward x s ∂A.G) =
      ∫ s in Ioi (R / A.rate), (R-x) + A.reward R s ∂A.G := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have h : R ≤ size (A.rate*s) :=
      ((div_lt_iff₀' A.positive).mp (mem_Ioi.mp hs)).le.trans (le_max_left _ _)
    dsimp only [reward, excess]
    rw [max_eq_left (sub_nonneg.mpr (hxr.trans h)), max_eq_left (sub_nonneg.mpr h)]
    ring
  rw [A.reward_eq x, ← integral_add_compl (measurableSet_Iic (a := R / A.rate))
    (A.reward_int hx), compl_Iic, hi, integral_add (integrable_const _) (A.reward_int hR).restrict,
    setIntegral_const, smul_eq_mul, A.excess_above hR, add_assoc]

/-- In the replacement law the mean beyond R is concentrated at R+B.
The physical service distribution has bounded support. -/
private def spliceData {B : ℝ} (hB : 0 < B) (he : 0 < A.input.tail R)
    (hw : A.input.tail R / B ≤ A.G.real (Ioi (R / A.rate))) : Data where
  rate := A.rate
  positive := A.positive
  G := A.replaced (R / A.rate) ((R+B) / A.rate) (A.input.tail R / B)
  prob := A.replaced_prob (div_pos he hB).le hw
  nonnegative := by
    have hs := A.replaced_support (w := A.input.tail R / B) (div_nonneg hR A.positive.le)
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right hB.le) A.positive.le)
    exact hs.mono fun _ h => h.1
  integrable := by
    rw [replaced]
    exact (A.integrable.restrict.add_measure ((integrable_dirac
      (by finiteness)).smul_measure ENNReal.ofReal_ne_top)).add_measure
        ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)

private lemma spliceData_tail {B : ℝ} (hB : 0 < B) (he : 0 < A.input.tail R)
    (hw : A.input.tail R / B ≤ A.G.real (Ioi (R / A.rate))) {x : ℝ} (hx : 0 ≤ x) :
    (A.spliceData hR hB he hw).input.tail x =
      (∫ s in Iic (R / A.rate), A.reward x s ∂A.G) +
      (A.G.real (Ioi (R / A.rate)) - A.input.tail R / B) * excess x R +
      A.input.tail R / B * excess x (R+B) := by
  rw [reward_eq]
  change (∫ s, A.reward x s ∂A.replaced (R/A.rate) ((R+B)/A.rate) (A.input.tail R / B)) = _
  have hv (r : ℝ) (hr : 0 ≤ r) : A.reward x (r/A.rate) = excess x r := by
    rw [reward, mul_div_cancel₀ _ A.positive.ne', size, max_eq_left hr]
  rw [A.replaced_integral (A.reward_int hx) (div_pos he hB).le hw,
    hv R hR, hv (R+B) (add_nonneg hR hB.le)]

/-- Every sufficiently distant B admits a bounded service law agreeing
on all the low integrated tails and all physical CDF values strictly
below the cutoff. The upper endpoint is (R+B)/λ. -/
theorem splice_cdf (he : 0 < A.input.tail R) :
    ∀ᶠ B : ℝ in atTop, ∃ A' : Data,
      A'.rate = A.rate ∧ A'.offered = A.offered ∧
      Integrable (fun s => s^2) A'.G ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ R → A'.input.tail x = A.input.tail x) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ B/2 → A.input.tail R / 2 ≤ A'.input.tail x) ∧
      (∀ x : ℝ, x < R / A.rate → cdf A'.G x = cdf A.G x) ∧
      (∀ᵐ s ∂A'.G, s ≤ (R+B) / A.rate) := by
  let e := A.input.tail R
  let p := A.G.real (Ioi (R / A.rate))
  have hp := A.mass_pos hR he
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (e/p)] with B hB hm
  have hw : e/B ≤ p := (div_le_iff₀' hB).mpr ((div_le_iff₀ hp).mp hm)
  let A' := A.spliceData hR hB he hw
  have hint {x : ℝ} (hx : 0 ≤ x) := A.spliceData_tail hR hB he hw hx
  have heq (x : ℝ) (hx : 0 ≤ x) (hxr : x ≤ R) : A'.input.tail x = A.input.tail x := by
    rw [hint hx, A.decompose hR hx hxr, excess, excess, max_eq_left (sub_nonneg.mpr hxr),
      max_eq_left (sub_nonneg.mpr (hxr.trans (le_add_of_nonneg_right hB.le)))]
    field_simp
    ring
  have hc := div_nonneg hR A.positive.le
  have hz : R / A.rate ≤ (R+B) / A.rate :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right hB.le) A.positive.le
  have hb : ∀ᵐ s ∂A'.G, 0 ≤ s ∧ s ≤ (R+B)/A.rate :=
    A.replaced_support hc hz
  refine ⟨A', rfl, ?_, ?_, heq, ?_, ?_, hb.mono fun _ h => h.2⟩
  · have hl := heq 0 le_rfl hR
    rwa [Input.tail_zero, Input.tail_zero, A'.load_eq, A.load_eq] at hl
  · refine (integrable_const (((R+B)/A.rate)^2)).mono' (by fun_prop) ?_
    filter_upwards [hb] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hs.1 hs.2 _
  · intro x hx hxb
    rw [hint hx]
    have hw₀ := (div_pos he hB).le
    refine le_add_of_nonneg_of_le (add_nonneg (integral_nonneg (fun _ => excess_nn _ _))
      (mul_nonneg (sub_nonneg.mpr hw) (excess_nn _ _))) ?_
    calc
      A.input.tail R / 2 = A.input.tail R / B * (B/2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((show B/2 ≤ R+B-x by linarith).trans (le_max_left _ _)) hw₀
  · intro x hx
    rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def]
    exact congrArg ENNReal.toReal (A.replaced_cdf hz hx _)

theorem splice (he : 0 < A.input.tail R) :
    ∀ᶠ B : ℝ in atTop, ∃ A' : Data,
      A'.rate = A.rate ∧ A'.offered = A.offered ∧
      Integrable (fun s => s^2) A'.G ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ R → A'.input.tail x = A.input.tail x) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ B/2 → A.input.tail R / 2 ≤ A'.input.tail x) := by
  filter_upwards [A.splice_cdf hR he] with B h
  obtain ⟨A', hr, ho, hi, ht, hb, _⟩ := h
  exact ⟨A', hr, ho, hi, ht, hb⟩

end MGkQueue.Data
