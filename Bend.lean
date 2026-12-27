module

public import Scale

@[expose] public section

/-! Convex primitives for the critical rank. All slope bounds below are
finite-difference inequalities. They also cover workloads exactly at a kink. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue

def ramp (b x : ℝ) : ℝ := min (x / b) 1

/-- The integral of the capped linear slope, in a form exposing its tangent. -/
def huber (b x : ℝ) : ℝ := ramp b x * x - b * (ramp b x)^2 / 2

lemma ramp_nn {b x : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) : 0 ≤ ramp b x :=
  le_min (div_nonneg hx hb) zero_le_one

lemma ramp_le (b x : ℝ) : ramp b x ≤ 1 := min_le_right _ _

lemma ramp_spec {b x : ℝ} (hb : 0 < b) : b * ramp b x ≤ x := by
  rw [mul_comm]
  exact (le_div_iff₀ hb).mp (min_le_left _ _)

/-- The maximum of p x - b p²/2 over p ≤ 1 occurs at the capped slope. -/
lemma huber_dual {b p : ℝ} (hb : 0 < b) (x : ℝ) (hp : p ≤ 1) :
    p*x - b*p^2/2 ≤ huber b x := by
  have hc : (x - b*ramp b x) * (p - ramp b x) ≤ 0 := by
    rcases le_total (x/b) 1 with h | h
    · rw [ramp, min_eq_left h, mul_div_cancel₀ _ hb.ne', sub_self, zero_mul]
    · rw [ramp, min_eq_right h]
      have h' := (le_div_iff₀ hb).mp h
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hp)
  unfold huber
  nlinarith [mul_nonneg hb.le (sq_nonneg (p - ramp b x))]

lemma huber_tangent {b : ℝ} (hb : 0 < b) (x y : ℝ) :
    ramp b x * (y-x) ≤ huber b y - huber b x := by
  have h := huber_dual hb y (ramp_le b x)
  unfold huber at *
  linarith

lemma huber_nn {b : ℝ} (hb : 0 < b) (x : ℝ) : 0 ≤ huber b x := by
  simpa using! huber_dual hb x (show (0 : ℝ) ≤ 1 from zero_le_one)

lemma huber_le {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) : huber b x ≤ x := by
  have hm := mul_le_mul_of_nonneg_right (ramp_le b x) hx
  unfold huber
  nlinarith [mul_nonneg hb.le (sq_nonneg (ramp b x))]

lemma huber_mono {b x X : ℝ} (hb : 0 < b) (hx : 0 ≤ x) (h : x ≤ X) :
    huber b x ≤ huber b X :=
  sub_nonneg.mp ((mul_nonneg (ramp_nn hb.le hx) (sub_nonneg.mpr h)).trans
    (huber_tangent hb x X))

lemma huber_anti {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B) (x : ℝ) :
    huber B x ≤ huber b x := by
  refine le_trans ?_ (huber_dual hb x (ramp_le B x))
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hbB (sq_nonneg _)) (by norm_num)) _


/-- In the low region, move the comparison slope halfway toward its cap. -/
lemma huber_critical {b x y : ℝ} (hb : 0 < b) (_hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ b/2) :
    ramp b x * y + y * min (y / b) 1 / 4 ≤ huber b (x+y) - huber b x := by
  let p := ramp b x
  let q := ramp b y
  have hp : x / b ≤ 1 / 2 := (div_le_iff₀ hb).mpr (by linarith)
  have he : b * p = x := by
    rw [show p = x / b from min_eq_left (by linarith), mul_div_cancel₀ _ hb.ne']
  have hp' : p ≤ 1 / 2 := (min_le_left _ _).trans hp
  have hq : q ≤ 1 := ramp_le _ _
  have hn : 0 ≤ q := ramp_nn hb.le hy
  have hs := huber_dual hb (x+y) (show p + q/2 ≤ 1 by linarith)
  have hq' : b*q ≤ y := ramp_spec hb
  have h' : huber b x = p * x - b * p^2 / 2 := rfl
  change p * y + y * q / 4 ≤ _
  rw [h']
  nlinarith [congrArg (fun t => t * q) he, mul_le_mul_of_nonneg_right hq' hn,
    mul_nonneg hy hn]

namespace Input
variable (D : Input)

def bend (z x : ℝ) := z * huber (D.phi z) x
def slope (z x : ℝ) := z * ramp (D.phi z) x

lemma bend_zero (x : ℝ) : D.bend 0 x = 0 := zero_mul _
lemma slope_zero (x : ℝ) : D.slope 0 x = 0 := zero_mul _
lemma slope_at_zero (z : ℝ) : D.slope z 0 = 0 := by simp [slope, ramp]

variable (ha : 0 < D.load)
include ha

lemma bend_meas : Measurable (Function.uncurry D.bend) := by
  have hm := (D.phi_continuous ha).measurable
  unfold Function.uncurry bend huber ramp
  fun_prop

lemma slope_meas : Measurable (Function.uncurry D.slope) := by
  have hm := (D.phi_continuous ha).measurable
  unfold Function.uncurry slope ramp
  fun_prop

lemma bend_nn {z x : ℝ} (hz : 0 ≤ z) (_hx : 0 ≤ x) : 0 ≤ D.bend z x := by
  rcases hz.eq_or_lt with rfl | hz
  · rw [bend_zero]
  · exact mul_nonneg hz.le (huber_nn (D.phi_pos ha hz) x)

lemma slope_nn {z x : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x) : 0 ≤ D.slope z x :=
  mul_nonneg hz (ramp_nn (D.phi_nn ha hz) hx)

lemma bend_le {z x : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x) : D.bend z x ≤ z * x := by
  rcases hz.eq_or_lt with rfl | hz
  · rw [bend_zero, zero_mul]
  · exact mul_le_mul_of_nonneg_left (huber_le (D.phi_pos ha hz) hx) hz.le

lemma slope_le {z x : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x) : D.slope z x ≤ z := by
  have h := D.slope_nn ha hz hx
  exact mul_le_of_le_one_right hz (ramp_le _ _)


lemma bend_z {z Z x : ℝ} (hz : 0 ≤ z) (hzZ : z ≤ Z) (hx : 0 ≤ x) :
    D.bend z x ≤ D.bend Z x := by
  rcases hz.eq_or_lt with rfl | hz
  · rw [bend_zero]
    exact D.bend_nn ha hzZ hx
  have hZ := hz.trans_le hzZ
  let p := ramp (D.phi z) x
  have hp : z * p ≤ Z := (mul_le_of_le_one_right hz.le (ramp_le _ _)).trans hzZ
  have hd := huber_dual (D.phi_pos ha hZ) x ((div_le_iff₀ hZ).mpr
    (show z * p ≤ 1 * Z by simpa using! hp))
  have hr := D.phi_div_anti ha hz hzZ
  have hs := mul_le_mul_of_nonneg_right hr (sq_nonneg (z*p))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd hZ.le)
  calc
    D.bend z x = z*p*x - D.phi z / z * (z*p)^2 / 2 := by
      change z * (p*x - D.phi z*p^2/2) = _
      field_simp
    _ ≤ z*p*x - D.phi Z / Z * (z*p)^2 / 2 := by linarith
    _ = _ := by field_simp

lemma bend_mono {z Z x X : ℝ} (hz : 0 ≤ z) (hzZ : z ≤ Z) (hx : 0 ≤ x) (hxX : x ≤ X) :
    D.bend z x ≤ D.bend Z X := by
  refine (D.bend_z ha hz hzZ hx).trans ?_
  rcases (hz.trans hzZ).eq_or_lt with he | hZ
  · rw [← he, bend_zero, bend_zero]
  · exact mul_le_mul_of_nonneg_left (huber_mono (D.phi_pos ha hZ) hx hxX) hZ.le

lemma slope_mono {z Z x X : ℝ} (hz : 0 ≤ z) (hzZ : z ≤ Z) (hx : 0 ≤ x) (hxX : x ≤ X) :
    D.slope z x ≤ D.slope Z X := by
  rcases hz.eq_or_lt with rfl | hz
  · rw [slope_zero]
    exact D.slope_nn ha hzZ (hx.trans hxX)
  have hZ := hz.trans_le hzZ
  have hd := D.div_phi_mono ha hz hzZ
  unfold slope ramp
  rw [mul_min_of_nonneg _ _ hz.le, mul_min_of_nonneg _ _ hZ.le, mul_one, mul_one,
    show z * (x / D.phi z) = z / D.phi z * x by ring,
    show Z * (X / D.phi Z) = Z / D.phi Z * X by ring]
  exact min_le_min (mul_le_mul hd hxX hx (div_nonneg hZ.le (D.phi_pos ha hZ).le)) hzZ

lemma bend_upper {z Z x X : ℝ} (hz : 0 ≤ z) (hzZ : z ≤ Z) (hx : 0 ≤ x) (_hxX : x ≤ X) :
    D.bend Z X - D.bend z x ≤ D.slope Z X * (X-x) + (Z-z)*x := by
  have hZ := hz.trans hzZ
  rcases hZ.eq_or_lt with h | hZ
  · have he := le_antisymm (hzZ.trans h.ge) hz
    rw [he, ← h, bend_zero, bend_zero, slope_zero]
    simp
  have ht := mul_le_mul_of_nonneg_left (huber_tangent (D.phi_pos ha hZ) X x) hZ.le
  have hl := mul_le_mul_of_nonneg_left (huber_le (D.phi_pos ha hZ) hx) (sub_nonneg.mpr hzZ)
  have hh : z * huber (D.phi Z) x ≤ D.bend z x := by
    rcases hz.eq_or_lt with rfl | hz
    · rw [bend_zero, zero_mul]
    exact mul_le_mul_of_nonneg_left (huber_anti (D.phi_pos ha hz)
      ((D.phi_strictMono ha).monotone hzZ) x) hz.le
  unfold bend slope at *
  linarith

lemma bend_lower {z x y : ℝ} (hz : 0 ≤ z) (_hx : 0 ≤ x) (_hy : 0 ≤ y) :
    D.slope z x * y ≤ D.bend z (x+y) - D.bend z x := by
  rcases hz.eq_or_lt with rfl | hz
  · rw [slope_zero, bend_zero, bend_zero, zero_mul, sub_zero]
  have h := mul_le_mul_of_nonneg_left (huber_tangent (D.phi_pos ha hz) x (x+y)) hz.le
  unfold bend slope
  linarith


end Input
end MGkQueue
