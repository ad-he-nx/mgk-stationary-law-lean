module

public import DemoBoundTransform

@[expose] public section

/-!
# Scalar formula for M/D/2 in physical time

With deterministic service b and offered load s = λb < 2, the positive
root c of c² = exp(−(1+c)s) determines both the strict delay probability
and the mean wait. This includes b = 0, where c = 1.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace MGkQueue.DemoBound

lemma root_unique {s : ℝ} (hs : 0 ≤ s) :
    ∃! c : ℝ, 0 < c ∧ c^2 = Real.exp (-(1+c)*s) := by
  let f (c : ℝ) := c^2 - Real.exp (-(1+c)*s)
  have hc : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 ≤ 0 := by
    simp only [f, zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact sub_nonpos.mpr (Real.exp_pos _).le
  have h₁ : 0 ≤ f 1 := by
    simp only [f, one_pow, sub_nonneg]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hs)
  obtain ⟨c, hci, he⟩ :=
    intermediate_value_Icc zero_le_one hc.continuousOn (show (0:ℝ) ∈ Icc (f 0) (f 1) from ⟨h₀,h₁⟩)
  have hr : c^2 = Real.exp (-(1+c)*s) := sub_eq_zero.mp he
  have hp : 0 < c := hci.1.lt_of_ne (by
    rintro rfl
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0)] at hr
    exact (Real.exp_pos _).ne hr)
  have hmono : StrictMonoOn f (Ici 0) := by
    intro x hx y hy hxy
    have hsq : x^2 < y^2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg hx, abs_of_nonneg hy])
    have he : Real.exp (-(1+y)*s) ≤ Real.exp (-(1+x)*s) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hxy]) hs)
    unfold f
    linarith only [hsq,he]
  refine ⟨c, ⟨hp,hr⟩, ?_⟩
  rintro d ⟨hd,hde⟩
  exact hmono.injOn hd.le hp.le ((sub_eq_zero.mpr hde).trans he.symm)

variable (A : Data) {s : ℝ}

lemma scaled {b : ℝ} (hG : A.G = Measure.dirac b) (hs : A.rate * b < 2) :
    Constant A.input (A.rate * b) := by
  have hb : 0 ≤ b := by
    have hh := A.nonnegative
    rw [hG, ae_dirac_iff (show MeasurableSet {x : ℝ | 0 ≤ x} from measurableSet_Ici)] at hh
    exact hh
  refine ⟨?_, mul_nonneg A.positive.le hb, hs⟩
  change A.G.map A.scale = _
  rw [hG, Measure.map_dirac, Data.scale]

lemma delay_units :
    (fcfs 1).waitTail ((fcfs 1).stationary A.input) 0 = A.strictTail 2 0 := by
  simpa only [mul_zero] using! A.waitTail_units (A.stationaryFCFS 2) 0

lemma delay_eq (hD : Constant A.input s)
    {c : ℝ} (hc : 0 < c) (he : c^2 = Real.exp (-(1+c)*s)) :
    A.strictTail 2 0 = (c+s-1)/(1+c) := by
  have h := transform (fcfs 1) A.input hD (by linarith : -1 ≤ c)
  dsimp only at h
  rw [he, sub_self, zero_mul, delay_units] at h
  have hh := (mul_eq_zero.mp h).resolve_left (by positivity)
  rw [eq_div_iff (by positivity)]
  linarith only [hh]

lemma physical_mean (hD : Constant A.input s) :
    A.expectedWait (A.stationaryFCFS 2) =
      ENNReal.ofReal ((s^2/2 - A.strictTail 2 0) / ((2-s)*A.rate)) := by
  have he := mean_eq (fcfs 1) A.input hD
  rw [delay_units] at he
  rw [A.expectedWait_eq, ← div_div, ENNReal.ofReal_div_of_pos A.positive]
  exact congrArg (· / ENNReal.ofReal A.rate) he

lemma physical_mean_real (hD : Constant A.input s) :
    A.expectedWait (A.stationaryFCFS 2) ≠ ⊤ ∧
    (A.expectedWait (A.stationaryFCFS 2)).toReal =
      (s^2/2 - A.strictTail 2 0) / ((2-s)*A.rate) := by
  have hb : (fcfs 1).meanSpread ((fcfs 1).stationary A.input) ≤ A.input.halfSecond :=
    le_add_self.trans ((fcfs 1).first_moment A.input (stable A.input hD)).le
  rw [spread_eq (fcfs 1) A.input hD, delay_units, halfSecond A.input hD,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hb
  rw [physical_mean A hD]
  exact ⟨ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal
    (div_nonneg (sub_nonneg.mpr hb) (mul_nonneg (sub_nonneg.mpr hD.subcritical.le) A.positive.le))⟩

/-- A single positive scalar root determines the stationary delay
probability and expected wait for every stable M/D/2 queue. -/
theorem md2_formula {b : ℝ} (hG : A.G = Measure.dirac b) (hs : A.rate * b < 2) :
    let s := A.rate * b
    ∃! c : ℝ, 0 < c ∧ c^2 = Real.exp (-(1+c)*s) ∧
      A.strictTail 2 0 = (c+s-1)/(1+c) ∧
      A.expectedWait (A.stationaryFCFS 2) ≠ ⊤ ∧
      (A.expectedWait (A.stationaryFCFS 2)).toReal =
        (s^2/2 - (c+s-1)/(1+c)) / ((2-s)*A.rate) := by
  have hD := scaled A hG hs
  obtain ⟨c, ⟨hc,he⟩,hu⟩ := root_unique hD.nonnegative
  have hp := delay_eq A hD hc he
  have hm := physical_mean_real A hD
  rw [hp] at hm
  exact ⟨c, ⟨hc,he,hp,hm⟩, fun d hd => hu d ⟨hd.1,hd.2.1⟩⟩

end MGkQueue.DemoBound
