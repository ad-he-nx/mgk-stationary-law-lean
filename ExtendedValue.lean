module

public import RationalMean

@[expose] public section

/-!
# Rational names for extended expectations

The scale x ↦ 1 - 1/(1+x) puts [0,∞] on [0,1] with infinity at one.
All interval operations on it are executable. A box strictly below one
is a finite-value certificate and allows decoding the original units.
-/

open Filter Topology
open scoped ENNReal
namespace MGkQueue.RationalGrid.Extended

noncomputable def scale (x : ℝ≥0∞) := 1 - ((1+x)⁻¹).toReal

lemma denom (x : ℝ≥0∞) : (1+x)⁻¹ ≠ ⊤ :=
  ENNReal.inv_ne_top.mpr (by simp)

theorem scale_continuous : Continuous scale := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hg : Continuous (fun t : ℝ≥0∞ => (1+t)⁻¹) :=
    by fun_prop
  have ht := hg.continuousAt (x:=x)
  have he := (ENNReal.continuousAt_toReal (denom x)).comp
    (f:=fun t : ℝ≥0∞ => (1+t)⁻¹) (x:=x) ht
  exact continuousAt_const.sub he

theorem scale_mono : Monotone scale := fun x _ h =>
  sub_le_sub_left (ENNReal.toReal_mono (denom x)
    (ENNReal.inv_le_inv.mpr (add_le_add le_rfl h))) 1

@[simp] theorem scale_top : scale ⊤ = 1 := by simp [scale]
@[simp] theorem scale_zero : scale 0 = 0 := by simp [scale]

theorem scale_le (x : ℝ≥0∞) : scale x ≤ 1 := (scale_mono le_top).trans_eq scale_top
theorem scale_nn (x : ℝ≥0∞) : 0 ≤ scale x := scale_zero.symm.trans_le (scale_mono bot_le)

theorem scale_eq {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    scale x = 1 - (1+x.toReal)⁻¹ := by
  rw [scale, ENNReal.toReal_inv, ENNReal.toReal_add ENNReal.one_ne_top hx, ENNReal.toReal_one]

theorem scale_lt {x : ℝ≥0∞} (hx : x ≠ ⊤) : scale x < 1 := by
  rw [scale_eq hx]
  exact sub_lt_self _ (by positivity)

theorem scale_top_iff {x : ℝ≥0∞} : scale x = 1 ↔ x = ⊤ :=
  ⟨fun h => by_contra fun hx => (scale_lt hx).ne h, fun h => h ▸ scale_top⟩

theorem unscale {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    (1-scale x)⁻¹-1 = x.toReal := by
  rw [scale_eq hx, sub_sub_cancel, inv_inv, add_sub_cancel_left]

theorem scale_strictMono : StrictMono scale := by
  intro x y h
  have hx := ne_top_of_lt h
  by_cases hy : y = ⊤
  · rw [hy,scale_top]; exact scale_lt hx
  rw [scale_eq hx,scale_eq hy]
  have hab := one_div_lt_one_div_of_lt (by positivity : 0 < 1+x.toReal)
    (add_lt_add_right ((ENNReal.toReal_lt_toReal hx hy).mpr h) 1)
  simp only [one_div] at hab
  exact sub_lt_sub_left hab _

/-- Rational lower estimates stay lower on the bounded scale. -/
def shrink (q : ℚ) : ℚ := 1 - (1+max q 0)⁻¹

theorem shrink_cast (q : ℚ) : (shrink q:ℝ) = scale (ENNReal.ofReal q) := by
  rw [scale_eq ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal']
  simp [shrink]

def encode (z : Name) : Name := fun p =>
  Box.point 1 - (Box.point 1 + z p).recip

def decode (z : Name) : Name := fun p =>
  (Box.point 1 - z p).recip - Box.point 1

variable {x : ℝ≥0∞} {z : Name}

theorem encode_spec (hx : x ≠ ⊤) (hz : Names z x.toReal) : Names (encode z) (scale x) := by
  rw [scale_eq hx]
  exact Names.one.sub ((Names.one.add hz).inv (by positivity))

theorem decode_spec (hx : x ≠ ⊤) (hz : Names z (scale x)) : Names (decode z) x.toReal := by
  have h := ((Names.one.sub hz).inv (sub_pos.mpr (scale_lt hx))).sub Names.one
  rw [unscale hx] at h
  exact h

end MGkQueue.RationalGrid.Extended
