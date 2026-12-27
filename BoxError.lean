module

public import BoxOracle
public import TailOnly

@[expose] public section

/-!
# Rational enclosures for the load test and uniform tail error

The evaluator uses integrated tails at nonnegative integers. The only
exponential in the certificate is evaluated by rational binomial bounds.
A failed interval reciprocal is a request to refine the precision.
-/

namespace MGkQueue.RationalGrid

/-- Scalar test at natural indices q,h. The server count is k+1. -/
def test (d : Oracle) (k q h : ℕ) : Name := fun p =>
  let a := d 0 p
  let ρ := a / Box.point (k+1 : ℕ)
  d h p / (Box.point 1 - ρ) + a * ρ.power q

/-- Certified error at stage n, with m = n+1 arrivals. -/
def error (d : Oracle) (k q h n : ℕ) : Name := fun p =>
  let a := d 0 p
  let m := Box.point (n+1 : ℕ)
  let ρ := a / Box.point (k+1 : ℕ)
  let avg := Box.sum (fun i => d i p) (n+1) / m
  let empty := Box.point (1/2) * (Box.point (q*h : ℕ)).decay p
  min (Box.point 1)
    ((a / m + d (n+1 : ℕ) p + avg / (Box.point 1 - ρ)) / empty + (Box.point 2 + a) / m)

private lemma empty_spec (q h : ℕ) :
    Names (fun p => Box.point (1/2) * (Box.point (q*h : ℕ)).decay p) (emptyBound q h) := by
  have he := (Names.nat (q*h)).decay (by positivity)
  have hh : Names (fun _ => Box.point (1/2)) (1/2) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using! Names.point (1/2)
  rw [Nat.cast_mul (α := ℝ)] at he
  rw [emptyBound, div_eq_mul_inv _ (Real.exp _), ← Real.exp_neg]
  exact hh.mul he

variable {d : Oracle} {D : Input}

private lemma integral_spec (hd : Presents d D) (n : ℕ) :
    Names (d n) (D.tail n) := by
  simpa only [Rat.cast_natCast] using! hd n (by positivity)

private lemma load_spec (hd : Presents d D) : Names (d 0) D.load := by
  simpa only [Rat.cast_zero, Input.tail_zero] using! hd 0 le_rfl

theorem test_spec (hd : Presents d D) {k : ℕ} (hs : D.load < capacity k) (q h : ℕ) :
    Names (test d k q h) (TailOnly.test D.tail k q h) := by
  have ha := load_spec hd
  have hr := ha.div (Names.nat (k+1)) (cap_pos k)
  have hu := sub_pos.mpr ((div_lt_one (cap_pos k)).mpr hs)
  rw [TailOnly.test, D.tail_zero]
  exact ((integral_spec hd h).div (Names.one.sub hr) hu).add (ha.mul (hr.power q))

theorem error_spec (hd : Presents d D) {k : ℕ} (hs : D.load < capacity k) (q h n : ℕ) :
    Names (error d k q h n) (TailOnly.error D.tail k q h n) := by
  have ha := load_spec hd
  have hr := ha.div (Names.nat (k+1)) (cap_pos k)
  have hu := sub_pos.mpr ((div_lt_one (cap_pos k)).mpr hs)
  have hm := Names.nat (n+1)
  have hp : (0:ℝ) < (↑(n+1 : ℕ) : ℝ) := by positivity
  have hg := Names.sum (f := fun i => d i) (g := fun i => D.tail i) (n+1)
    (fun i _ => integral_spec hd i)
  have havg := (hg.div hm hp).div (Names.one.sub hr) hu
  have hnum := ((ha.div hm hp).add (integral_spec hd (n+1))).add havg
  have ht : Names (fun _ => Box.point 2) 2 := by simpa using! Names.point 2
  simp only [TailOnly.error, TailOnly.raw, TailOnly.average, D.tail_zero, ← Nat.cast_succ]
  exact Names.one.minOf ((hnum.div (empty_spec q h) (emptyBound_pos q h)).add
    ((ht.add ha).div hm hp))

end MGkQueue.RationalGrid
