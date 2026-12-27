module

public import MGkQueue

@[expose] public section

/-!
# Rational brackets for the scalar transform

The signs are proved by the real exponential remainder estimate and
exact rational arithmetic. The two test points straddle the zero of
c² − exp(−(1+c)/2).
-/

noncomputable section
namespace MGkQueue.DemoBound

private lemma exp_estimate {x : ℝ} (hx : |x| ≤ 1) :
    let a := ∑ m ∈ Finset.range 17, x^m / (m.factorial : ℝ)
    let e := |x|^17 * (18 / ((Nat.factorial 17 : ℝ)*17))
    a - e ≤ Real.exp x ∧ Real.exp x ≤ a + e := by
  have he := abs_le.mp (Real.exp_bound hx (n := 17) (by decide))
  norm_num only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at he
  dsimp only
  constructor <;> linarith only [he.1, he.2]

def lo : ℝ := 0.66029206662580
def hi : ℝ := 0.66029206662581

theorem lo_sign : lo^2 < Real.exp (-(1+lo)/2) := by
  refine lt_of_lt_of_le ?_ (exp_estimate (x := -(1+lo)/2) (by norm_num [lo])).1
  norm_num [lo, Finset.sum_range_succ, Nat.factorial]

theorem hi_sign : Real.exp (-(1+hi)/2) < hi^2 := by
  refine lt_of_le_of_lt (exp_estimate (x := -(1+hi)/2) (by norm_num [hi])).2 ?_
  norm_num [hi, Finset.sum_range_succ, Nat.factorial]

end MGkQueue.DemoBound
