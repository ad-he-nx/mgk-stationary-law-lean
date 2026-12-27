module

public import Information

@[expose] public section

/-!
# Countable mixtures with the same exact finite observations

The service mixing variable is sampled afresh for each job. Only the
service distributions are averaged. There is no linearity assertion
for the stationary waiting law.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace MGkQueue.Information

def weight (n : ℕ) : ℝ := (2:ℝ)⁻¹ ^ (n+1)

lemma weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

lemma weight_sum : ∑' n : ℕ, ENNReal.ofReal (weight n) = 1 := by
  simp only [weight, ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2⁻¹),
    ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2), ENNReal.ofReal_ofNat]
  simp only [pow_succ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two, ENNReal.mul_inv_cancel]
  all_goals norm_num

def mixture (B : ℕ → Data) : Measure ℝ :=
  Measure.sum fun n => ENNReal.ofReal (weight n) • (B n).G

variable {B : ℕ → Data} {A : Data}

lemma mix_value {f : ℝ → ℝ≥0∞} {v : ℝ≥0∞}
    (h : ∀ n : ℕ, (∫⁻ s, f s ∂(B n).G) = v) :
    (∫⁻ s, f s ∂mixture B) = v := by
  simp only [mixture, lintegral_sum_measure, lintegral_smul_measure, h, smul_eq_mul,
    ENNReal.tsum_mul_right, weight_sum, one_mul]

lemma mix_prob (B : ℕ → Data) : IsProbabilityMeasure (mixture B) := by
  constructor
  simp only [mixture, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one, weight_sum]

lemma mix_nn (B : ℕ → Data) : ∀ᵐ s ∂mixture B, 0 ≤ s :=
  Measure.ae_sum_iff.mpr fun i => Measure.ae_smul_measure (B i).nonnegative _

lemma mix_cdf {x : ℝ} (h : ∀ n, cdf (B n).G x = cdf A.G x) :
    cdf (mixture B) x = cdf A.G x := by
  haveI := mix_prob B
  have hg (i : ℕ) : (B i).G (Iic x) = A.G (Iic x) := by
    have e := h i
    rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def] at e
    simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using! congrArg ENNReal.ofReal e
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def]
  simp only [mixture, Measure.sum_apply _ measurableSet_Iic, Measure.smul_apply, hg,
    smul_eq_mul, ENNReal.tsum_mul_right, weight_sum, one_mul]

lemma raw_tail (A : Data) {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (A.input.tail x) =
    ∫⁻ s, ENNReal.ofReal (excess x (size (A.rate*s))) ∂A.G := by
  have hm : Measurable (fun s => ENNReal.ofReal (excess x (size s))) := by
    unfold size; fun_prop
  rw [Input.tail, ofReal_integral_eq_lintegral_ofReal (A.input.tail_int hx)
    (.of_forall fun s => excess_nn _ _), Data.input, lintegral_map hm A.scale_meas]
  rfl

variable {R : ℝ} (h : ∀ i, Matches A (B i) R)

include h in
lemma equal_moments (i : ℕ) : (∫⁻ s, ENNReal.ofReal s ∂(B i).G) =
    ENNReal.ofReal (∫ s, s ∂A.G) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (B i).integrable (B i).nonnegative]
  have he := (h i).load
  rw [Data.offered, Data.offered, (h i).rate] at he
  rw [mul_left_cancel₀ A.positive.ne' he]

def mixtureData (h : ∀ i, Matches A (B i) R) : Data where
  rate := A.rate
  positive := A.positive
  G := mixture B
  prob := mix_prob B
  nonnegative := mix_nn B
  integrable := by
    refine ⟨measurable_id.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (mix_nn B)).mpr ?_⟩
    change (∫⁻ s, ENNReal.ofReal s ∂mixture B) < ⊤
    rw [mix_value (equal_moments h)]
    exact ENNReal.ofReal_lt_top

lemma mix_tail {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal ((mixtureData h).input.tail x) =
      ∑' i, ENNReal.ofReal (weight i) * ENNReal.ofReal ((B i).input.tail x) := by
  rw [raw_tail _ hx]
  simp only [mixtureData, mixture, lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul]
  exact tsum_congr fun i => by rw [raw_tail _ hx, (h i).rate]

lemma mix_tail_ge {x : ℝ} (hx : 0 ≤ x) (i : ℕ) :
    weight i * (B i).input.tail x ≤ (mixtureData h).input.tail x := by
  rw [← ENNReal.ofReal_le_ofReal_iff ((mixtureData h).input.tail_nn x),
    ENNReal.ofReal_mul (weight_pos i).le, mix_tail h hx]
  exact ENNReal.le_tsum (f := fun j => ENNReal.ofReal (weight j) * ENNReal.ofReal ((B j).input.tail x)) i

lemma mix_matches (hR : 0 ≤ R) : Matches A (mixtureData h) R := by
  have ht (x : ℝ) (hx : 0 ≤ x) (hr : x ≤ R) :
      (mixtureData h).input.tail x = A.input.tail x := by
    have he := mix_tail h hx
    simp only [fun i => (h i).law x hx hr, ENNReal.tsum_mul_right, weight_sum, one_mul] at he
    simpa only [ENNReal.toReal_ofReal (Input.tail_nn _ _)] using! congrArg ENNReal.toReal he
  refine ⟨rfl, ?_, ht⟩
  have he := ht 0 le_rfl hR
  rwa [Input.tail_zero, Input.tail_zero, Data.load_eq, Data.load_eq] at he

end MGkQueue.Information
