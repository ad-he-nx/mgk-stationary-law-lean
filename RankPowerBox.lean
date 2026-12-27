module

public import RankPowerWidth
public import RankGridTable
public import RationalSearch

@[expose] public section

/-!
# Rational arithmetic for the power-tail error

The executable names in this file approximate the finite sums and the
two service terms in the analytical error. Only d at nonnegative rationals
and the single finite integral I are queried. The table implementation
merges states before evaluating each transition.
-/

open Filter Topology
open scoped ENNReal
namespace MGkQueue.RationalGrid.Mean

def cutSum (d : Oracle) (k n : ℕ) (X : ℚ) : Name :=
  right (fun z => Frontier.mergedTail d k n (fun _ => Box.point z)) (X / (n+1:ℚ)) (n+1)

def allowance (d : Oracle) (k q h n : ℕ) (X : ℚ) : Name := fun p =>
  Box.point (X/(n+1:ℚ)) + Box.point X * error d k q h n p

def coefficient (d : Oracle) (r : ℕ) (θ X : ℚ) : Name := fun p =>
  let t := d ((1-θ)*X) p
  d 0 p * Box.sum (fun i => t.power i) r * (Box.point θ).recip

/-- Width in normalized time, before division by the arrival rate. -/
def spread (d : Oracle) (I : Name) (k q h m : ℕ) (θ : ℚ) (H n : ℕ) : Name := fun p =>
  let X := (H:ℚ)+1
  let c := coefficient d (k+1-m) θ X p
  let a := allowance d k q h n X p
  let b := discard d I (k+1-m) θ H p
  let strip := max (cutSum d k n X p + a - cutSum d k n (θ*X) p) (Box.point 0)
  a + ((Box.point (1-θ)).recip * b + c * strip) / (Box.point (m+1:ℚ) - c)

variable {D : Input} {d : Oracle} {I : Name} {k m : ℕ} {θ : ℚ}

theorem cutSum_spec (hd : Presents d D) (k n : ℕ) {X : ℚ} (hX : 0 ≤ X) :
    Names (cutSum d k n X) (rankSum (D.gridTail k) X n) := by
  have he := right_spec (f := fun z => Frontier.mergedTail d k n (fun _ => Box.point z))
    (F := D.gridTail k n) (b := X/(n+1:ℚ)) (by positivity)
    (fun z _ => Frontier.mergedTail_spec hd k n (Names.point z)) (n+1)
  rw [Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] at he
  exact he

theorem allowance_spec (hd : Presents d D) (hs : D.load < capacity k) (q h n : ℕ) (X : ℚ) :
    Names (allowance d k q h n X) (rankAllowance (TailOnly.error D.tail k q h) X n) := by
  have he := (Names.point (X/(n+1:ℚ))).add ((Names.point X).mul (error_spec hd hs q h n))
  rw [Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] at he
  exact he

theorem coefficient_spec (hd : Presents d D) (r : ℕ) (h₀ : 0 < θ) (h₁ : θ < 1)
    {X : ℚ} (hX : 0 ≤ X) :
    Names (coefficient d r θ X) (D.rankSlope r θ X) := by
  have h := hd ((1-θ)*X) (mul_nonneg (sub_nonneg.mpr h₁.le) hX)
  rw [Rat.cast_mul, Rat.cast_sub, Rat.cast_one] at h
  have ha := hd 0 le_rfl
  rw [Rat.cast_zero, Input.tail_zero] at ha
  have hz := Names.sum (f := fun i p => (d ((1-θ)*X) p).power i)
    (g := fun i => D.tail ((1-(θ:ℝ))*X)^i) r (fun i _ => h.power i)
  exact (ha.mul hz).mul ((Names.point θ).inv (Rat.cast_pos.mpr h₀))

theorem spread_spec (hd : Presents d D) (hs : D.load < capacity k)
    (hI : Names I (D.tailPower (k+1-m) 0).toReal)
    (h₀ : 0 < θ) (h₁ : θ < 1) (q h H n : ℕ)
    (hc : D.rankSlope (k+1-m) θ (H+1:ℝ) < (m:ℝ)+1) :
    Names (spread d I k q h m θ H n)
      (D.powerWidthReal k m θ (TailOnly.error D.tail k q h) H n) := by
  have hp : (0:ℚ) ≤ H+1 := by positivity
  have hc' := coefficient_spec hd (k+1-m) h₀ h₁ hp
  have ha := allowance_spec hd hs q h n (H+1)
  have hg := (cutSum_spec hd k n hp).add ha
  have hh := cutSum_spec hd k n (mul_nonneg h₀.le hp)
  have hu := (hg.sub hh).maxOf Names.zero
  have hb := ((Names.point (1-θ)).inv (Rat.cast_pos.mpr (sub_pos.mpr h₁))).mul
    (discard_spec hd hI h₁ H)
  have hn := hb.add (hc'.mul hu)
  have he := (Names.point (m+1:ℚ)).sub hc'
  simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_natCast, Rat.cast_one, Rat.cast_mul] at hn he ha
  exact ha.add (hn.div he (sub_pos.mpr hc))

end MGkQueue.RationalGrid.Mean
