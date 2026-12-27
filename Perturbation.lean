module

public import LocalContinuity

@[expose] public section

/-!
# An arbitrarily small perturbation at fixed positive load

The contaminating law is chosen to have the original mean. No density,
atomlessness or second moment of the original service law is assumed.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.Information

variable (A : Data)

/-- There is an unbounded service law of the same mean for every
strictly positive load, even if the original law is deterministic. -/
theorem same_load_unbounded (ha : 0 < A.offered) :
    ∃ B, Matches A B 0 ∧ ∀ x : ℝ, 0 < B.input.tail x := by
  have he : 0 < A.input.tail 0 := by rwa [A.input.tail_zero,A.load_eq]
  have h (n : ℕ) : ∃ B, Matches A B 0 ∧ A.input.tail 0 / 2 ≤ B.input.tail n := by
    obtain ⟨b,hb,B,hr,hl,_,ht,hf⟩ :=
      ((eventually_gt_atTop (2*(n:ℝ))).and (A.splice le_rfl he)).exists
    exact ⟨B,⟨hr,hl,ht⟩,hf n (by positivity) (by linarith)⟩
  choose B hm hl using h
  refine ⟨mixtureData hm,mix_matches hm le_rfl,?_⟩
  intro x
  obtain ⟨n,hn⟩ := exists_nat_gt x
  exact (mul_pos (weight_pos n) ((half_pos he).trans_le (hl n))).trans_le
    ((mix_tail_ge hm (Nat.cast_nonneg n) n).trans ((mixtureData hm).input.rank_tail_anti hn.le))

def contaminate (C : Data) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) : Data where
  rate := A.rate
  positive := A.positive
  G := ENNReal.ofReal (1-p) • A.G + ENNReal.ofReal p • C.G
  prob := by
    constructor
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp') hp, sub_add_cancel, ENNReal.ofReal_one]
  nonnegative := ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure A.nonnegative _,
    Measure.ae_smul_measure C.nonnegative _⟩
  integrable := (A.integrable.smul_measure ENNReal.ofReal_ne_top).add_measure
    (C.integrable.smul_measure ENNReal.ofReal_ne_top)

variable (C : Data) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)

lemma contaminate_tail (hr : C.rate = A.rate) {x : ℝ} (hx : 0 ≤ x) :
    (contaminate A C hp hp').input.tail x =
      (1-p)*A.input.tail x + p*C.input.tail x := by
  have he := raw_tail (contaminate A C hp hp') hx
  simp only [contaminate, lintegral_add_measure,lintegral_smul_measure,smul_eq_mul,
    ← raw_tail A hx] at he
  have hc := raw_tail C hx
  rw [hr] at hc
  rw [← hc, ← ENNReal.ofReal_mul (sub_nonneg.mpr hp'), ← ENNReal.ofReal_mul hp,
    ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hp') (A.input.tail_nn x))
      (mul_nonneg hp (C.input.tail_nn x))] at he
  have hnn := add_nonneg (mul_nonneg (sub_nonneg.mpr hp') (A.input.tail_nn x))
      (mul_nonneg hp (C.input.tail_nn x))
  simpa only [ENNReal.toReal_ofReal (Input.tail_nn _ _),ENNReal.toReal_ofReal hnn]
    using! congrArg ENNReal.toReal he

lemma contaminate_cdf (x : ℝ) :
    cdf (contaminate A C hp hp').G x = (1-p)*cdf A.G x + p*cdf C.G x := by
  rw [cdf_eq_real,cdf_eq_real,cdf_eq_real]
  simp only [contaminate, measureReal_def, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp')]

lemma tail_bound {x : ℝ} (hx : 0 ≤ x) : A.input.tail x ≤ A.offered := by
  have hh := A.input.rank_tail_anti hx
  rwa [A.input.tail_zero, A.load_eq] at hh

private lemma mix_close {q x y a δ : ℝ} (hq : 0 < q) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ a) (hy' : y ≤ a) (hd : q*a < δ) :
    |(1-q)*x + q*y - x| < δ := by
  rw [show (1-q)*x + q*y - x = q*(y-x) by ring,abs_mul,abs_of_pos hq]
  exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) hq.le).trans_lt hd

theorem unbounded_near (ha : 0 < A.offered) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B, Matches A B 0 ∧ (∀ x : ℝ, 0 < B.input.tail x) ∧
      (∀ x : ℝ, 0 ≤ x → |B.input.tail x - A.input.tail x| < δ) ∧
      (∀ x : ℝ, |cdf B.G x - cdf A.G x| < δ) := by
  obtain ⟨C,hc,hpos⟩ := same_load_unbounded A ha
  obtain ⟨q,hq,hq'⟩ := exists_between (lt_min zero_lt_one (lt_min hδ (div_pos hδ ha)))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hq'
  let B := contaminate A C hq.le h₁.le
  have ht := fun {x : ℝ} (hx : 0 ≤ x) => contaminate_tail A C hq.le h₁.le hc.rate hx
  have he : B.input.tail 0 = A.input.tail 0 := by
    have hh := ht le_rfl
    rw [C.input.tail_zero,A.input.tail_zero,C.load_eq,A.load_eq,hc.load] at hh
    rw [A.input.tail_zero,A.load_eq]
    exact hh.trans (by ring)
  refine ⟨B, ⟨rfl,?_,fun x hx hx' => by rw [le_antisymm hx' hx]; exact he⟩, ?_, ?_, ?_⟩
  · rwa [B.input.tail_zero,A.input.tail_zero,B.load_eq,A.load_eq] at he
  · intro x
    have hu := ht (le_max_right x 0)
    refine lt_of_lt_of_le ?_ (B.input.rank_tail_anti (le_max_left x 0))
    rw [hu]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h₁.le) (A.input.tail_nn _))
      (mul_pos hq (hpos _))
  · intro x hx
    rw [ht hx]
    exact mix_close hq (A.input.tail_nn _) (C.input.tail_nn _) (tail_bound A hx)
      ((tail_bound C hx).trans_eq hc.load) ((lt_div_iff₀ ha).mp (lt_min_iff.mp h₂).2)
  · intro x
    rw [contaminate_cdf]
    exact mix_close hq (cdf_nonneg _ _) (cdf_nonneg _ _) (cdf_le_one _ _) (cdf_le_one _ _)
      (by rw [mul_one]; exact (lt_min_iff.mp h₂).1)

end MGkQueue.Information
