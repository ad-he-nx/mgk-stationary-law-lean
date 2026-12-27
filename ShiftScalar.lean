module

public import Bend

@[expose] public section

/-! A scalar increment bound and a finite-difference loss estimate for the
potential of a coordinate below the critical rank. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue

lemma ramp_move {b x y : ℝ} (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ramp b (x+y) ≤ ramp b x + ramp b y := by
  by_cases h : x/b ≤ 1
  · by_cases h' : y/b ≤ 1
    · rw [show ramp b x = x/b from min_eq_left h,
          show ramp b y = y/b from min_eq_left h', ← add_div]
      exact min_le_left _ _
    · rw [show ramp b y = 1 from min_eq_right (not_le.mp h').le]
      exact (ramp_le _ _).trans (le_add_of_nonneg_left (ramp_nn hb.le hx))
  · rw [show ramp b x = 1 from min_eq_right (not_le.mp h).le]
    exact (ramp_le _ _).trans (le_add_of_nonneg_right (ramp_nn hb.le hy))

lemma huber_affine {b x : ℝ} (hb : 0 < b) (h : b ≤ x) :
    huber b x = x - b/2 := by
  have hh : 1 ≤ x/b := (le_div_iff₀ hb).mpr (by simpa)
  simp [huber, ramp, min_eq_right hh]

namespace Input
variable (D : Input) (ha : 0 < D.load)
include ha

lemma bend_shift {z Z x : ℝ} (hz : 0 ≤ z) (hzZ : z ≤ Z) (hx : 0 ≤ x) :
    (Z-z)*(x - D.phi Z) ≤ D.bend Z x - D.bend z x := by
  by_cases h : x ≤ D.phi Z
  · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hzZ) (sub_nonpos.mpr h)).trans
      (sub_nonneg.mpr (D.bend_z ha hz hzZ hx))
  have hxZ := (not_le.mp h).le
  rcases (hz.trans hzZ).eq_or_lt with he | hZ
  · have he' := le_antisymm (hzZ.trans he.ge) hz
    simp [he', ← he, bend_zero]
  unfold bend
  rw [huber_affine (D.phi_pos ha hZ) hxZ]
  have hp := D.phi_nn ha hZ.le
  rcases hz.eq_or_lt with he | hz
  · rw [← he, zero_mul, sub_zero, sub_zero]
    nlinarith
  rw [huber_affine (D.phi_pos ha hz) (((D.phi_strictMono ha).monotone hzZ).trans hxZ)]
  have hs := (div_le_div_iff₀ hZ hz).mp (D.phi_div_anti ha hz hzZ)
  nlinarith [mul_le_mul_of_nonneg_left ((D.phi_strictMono ha).monotone hzZ) hz.le]

lemma bend_increment {z x d y : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x) (hd : 0 ≤ d) (hdy : d ≤ y) :
    D.bend z (x+d) - D.bend z x ≤
      D.slope z x * y + z * (y * ramp (D.phi z) y) := by
  rcases hz.eq_or_lt with he | hz
  · simp [← he, bend_zero, slope_zero]
  have hb := D.phi_pos ha hz
  have h₁ := D.bend_mono ha hz.le le_rfl (add_nonneg hx hd) (add_le_add_right hdy x)
  have h₂ := huber_tangent hb (x+y) x
  have h₃ := mul_le_mul_of_nonneg_right (ramp_move hb hx (hd.trans hdy)) (hd.trans hdy)
  have h₄ : huber (D.phi z) (x+y) - huber (D.phi z) x ≤
      (ramp (D.phi z) x + ramp (D.phi z) y) * y := by linarith
  unfold bend slope at *
  linarith [mul_le_mul_of_nonneg_left h₄ hz.le]


/-- One summand of the potential for integer offered load. -/
def energy (z x : ℝ) := D.bend z x + D.load * x^2 / 2

def charge (z x : ℝ) := D.slope z x + D.load * x

lemma energy_meas : Measurable (Function.uncurry D.energy) :=
  (D.bend_meas ha).add ((measurable_const.mul (measurable_snd.pow_const 2)).div_const _)

lemma charge_meas : Measurable (Function.uncurry D.charge) :=
  (D.slope_meas ha).add (measurable_const.mul measurable_snd)

lemma energy_nn {z x : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x) : 0 ≤ D.energy z x :=
  add_nonneg (D.bend_nn ha hz hx) (by positivity)

lemma charge_nn {z x : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x) : 0 ≤ D.charge z x :=
  add_nonneg (D.slope_nn ha hz hx) (mul_nonneg ha.le hx)

lemma charge_le {z x : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x) (h : x ≤ z) :
    D.charge z x ≤ (1 + D.load) * z := by
  unfold charge
  nlinarith [D.slope_le ha hz hx]

lemma energy_mono {z Z x X : ℝ} (hz : 0 ≤ z) (hzZ : z ≤ Z) (hx : 0 ≤ x) (hxX : x ≤ X) :
    D.energy z x ≤ D.energy Z X :=
  add_le_add (D.bend_mono ha hz hzZ hx hxX)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx hxX _) ha.le) (by norm_num))

lemma charge_mono {z Z x X : ℝ} (hz : 0 ≤ z) (hzZ : z ≤ Z) (hx : 0 ≤ x) (hxX : x ≤ X) :
    D.charge z x ≤ D.charge Z X :=
  add_le_add (D.slope_mono ha hz hzZ hx hxX) (mul_le_mul_of_nonneg_left hxX ha.le)

omit ha in
lemma charge_zero (z : ℝ) : D.charge z 0 = 0 := by
  simp [charge, slope_at_zero]

/-- At fixed x it costs at most x per unit change of the upper coordinate. -/
lemma energy_z {z Z x : ℝ} (hz : 0 ≤ z) (hzZ : z ≤ Z) (hx : 0 ≤ x) :
    D.energy Z x - D.energy z x ≤ (Z-z)*x := by
  simpa only [energy, add_sub_add_right_eq_sub, sub_self, mul_zero, zero_add] using
    D.bend_upper ha hz hzZ hx (le_refl x)

/-- A subinterval drainage bound. Here Z and X are the values at the left endpoint. -/
lemma energy_drain {z Z x X t : ℝ} (hz : 0 ≤ z) (hzZ : z ≤ Z)
    (hx : 0 ≤ x) (hxX : x ≤ X) (hxz : x ≤ z) (ht : 0 ≤ t)
    (hzd : 0 < z → Z-z = t) (hxd : 0 < x → X-x = t) :
    t * (D.charge z x + x - D.phi Z) ≤ D.energy Z X - D.energy z x := by
  rcases hx.eq_or_lt with he | hx
  · subst x
    rw [D.charge_zero, add_zero, zero_sub]
    exact (mul_nonpos_of_nonneg_of_nonpos ht (neg_nonpos.mpr (D.phi_nn ha (hz.trans hzZ)))).trans
      (sub_nonneg.mpr (D.energy_mono ha hz hzZ le_rfl hxX))
  have hs := D.bend_shift ha hz hzZ hx.le
  rw [hzd (hx.trans_le hxz)] at hs
  have hm := D.slope_mono ha hz hzZ hx.le (le_refl x)
  have he := D.bend_lower ha (hz.trans hzZ) hx.le ht
  have he' : X = x+t := by linarith [hxd hx]
  rw [← he'] at he
  have hq : D.load*x*t ≤ D.load*X^2/2 - D.load*x^2/2 := by
    rw [he']
    nlinarith [mul_nonneg ha.le (sq_nonneg t)]
  unfold energy charge
  linarith [mul_le_mul_of_nonneg_right hm ht]

end Input
end MGkQueue
