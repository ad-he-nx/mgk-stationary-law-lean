module

public import Deterministic

@[expose] public section

/-!
# Kernel-checked fifteen-place intervals

These statements refer directly to the physical waiting tail and mean.
The proof need not trust the runtime output of the bisection demo.
-/

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace MGkQueue.DemoBound

private lemma exp20 (x : ℝ) (hx : |x| ≤ 1) :
    let a := ∑ m ∈ Finset.range 21, x^m / (m.factorial : ℝ)
    let e := |x|^21 * (22 / ((Nat.factorial 21 : ℝ)*21))
    a - e ≤ Real.exp x ∧ Real.exp x ≤ a + e := by
  have he := abs_le.mp (Real.exp_bound hx (n := 21) (by decide))
  norm_num only [Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at he
  dsimp only
  constructor <;> linarith only [he.1,he.2]

private def low : ℝ := 0.66029206662580291
private def high : ℝ := 0.66029206662580292

private theorem low_sign : low^2 < Real.exp (-(1+low)*(1/2)) := by
  refine lt_of_lt_of_le ?_ (exp20 _ (by norm_num [low])).1
  norm_num [low, Finset.sum_range_succ, Nat.factorial]

private theorem high_sign : Real.exp (-(1+high)*(1/2)) < high^2 := by
  refine lt_of_le_of_lt (exp20 _ (by norm_num [high])).2 ?_
  norm_num [high, Finset.sum_range_succ, Nat.factorial]

theorem fifteen_places (A : Data) (hr : A.rate = 1) (hg : A.G = Measure.dirac (1/2 : ℝ)) :
    0.096544499517824 < A.strictTail 2 0 ∧
    A.strictTail 2 0 < 0.096544499517825 ∧
    ENNReal.ofReal 0.018970333654783 < A.expectedWait (A.stationaryFCFS 2) ∧
    A.expectedWait (A.stationaryFCFS 2) < ENNReal.ofReal 0.018970333654784 := by
  have hd := half_jobs A hr hg
  have hl : 0.09654449951782464 < A.strictTail 2 0 := by
    rw [← delay_units]
    exact lt_trans (by norm_num [low])
      (delay_lower (fcfs 1) A.input hd (by norm_num [low]) low_sign)
  have hu : A.strictTail 2 0 < 0.09654449951782466 := by
    rw [← delay_units]
    exact lt_trans (delay_upper (fcfs 1) A.input hd (by norm_num [high]) high_sign)
      (by norm_num [high])
  rw [half_mean A hr hg, ENNReal.ofReal_lt_ofReal_iff (by linarith only [hu]),
    ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  exact ⟨by linarith only [hl],by linarith only [hu],by linarith only [hu],by linarith only [hl]⟩

end MGkQueue.DemoBound
