module

public import MGkQueue

@[expose] public section

/-!
# A uniform rational exponential enclosure on the unit interval

Horner evaluation of the degree n Taylor polynomial takes n rational
steps. A single factorial error bound works at every argument in [0,1].
-/

open Filter Topology
namespace MGkQueue.DemoBound

def horner (x : ℚ) : ℕ → ℚ → ℚ
  | 0, r => r
  | n+1, r => horner x n (1 - x*r/(n+1))

/-- The degree n Taylor polynomial of exp(−x), evaluated with rational operations. -/
def expHalf (x : ℚ) (n : ℕ) : ℚ := horner x n 1

/-- Twice the reciprocal of the factorial of the first omitted degree. -/
def expError (n : ℕ) : ℚ := 2 / ((n+1).factorial : ℚ)

theorem expError_pos (n : ℕ) : 0 < expError n :=
  div_pos (by norm_num) (Nat.cast_pos.mpr (Nat.factorial_pos _))

theorem expError_limit : Tendsto (fun n => (expError n : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => ((n+1).factorial : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (factorial_tendsto_atTop.comp (tendsto_add_atTop_nat 1))
  simpa only [expError, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using! ht.const_div_atTop 2

private lemma horner_eq (x : ℚ) (n : ℕ) (r : ℚ) :
    (horner x n r : ℝ) =
    (∑ j ∈ Finset.range n, (-(x:ℝ))^j / (j.factorial:ℝ)) +
      (-(x:ℝ))^n * (r:ℝ) / (n.factorial:ℝ) := by
  induction n generalizing r with
  | zero => simp [horner]
  | succ n ih =>
    rw [horner, ih, Finset.sum_range_succ, Nat.factorial_succ, pow_succ]
    push_cast
    have hf : 0 < (n.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    field_simp
    ring

lemma expHalf_eq (x : ℚ) (n : ℕ) :
    (expHalf x n : ℝ) = ∑ j ∈ Finset.range (n+1), (-(x:ℝ))^j / (j.factorial:ℝ) := by
  rw [expHalf, horner_eq, Rat.cast_one, mul_one, Finset.sum_range_succ]

theorem expHalf_bound {x : ℚ} (hx : 0 ≤ x) (hx' : x ≤ 1) (n : ℕ) :
    |(expHalf x n : ℝ) - Real.exp (-(x:ℝ))| ≤ (expError n : ℝ) := by
  have ha : |-(x:ℝ)| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg (Rat.cast_nonneg.mpr hx)]
    exact_mod_cast hx'
  rw [expHalf_eq, abs_sub_comm, expError, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]
  refine (Real.exp_bound ha (Nat.succ_pos n)).trans ?_
  have hf : 0 < ((n+1).factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hn : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
  have hn' := zero_lt_one.trans_le hn
  refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) ha)).trans ?_
  rw [div_le_div_iff₀ (by positivity) hf, Nat.cast_succ]
  nlinarith only [mul_le_mul_of_nonneg_right hn hf.le]

end MGkQueue.DemoBound
