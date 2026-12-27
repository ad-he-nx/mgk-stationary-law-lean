module

public import Scale
public import RankLower

@[expose] public section

/-!
# Recover the critical truncated moment from integrated tails

At fixed service y, the function x ↦ (y-x)⁺ is affine on every cell
except possibly the single cell containing y. The trapezoid rule is
therefore exact up to a single quadratic error. For q panels on [0,b]
the error after multiplying the integral by 2/b is at most b/(4q²).
We integrate the finite sum directly, using only first moments.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace MGkQueue
namespace Trapezoid

def terms (h y : ℝ) (j : ℕ) :=
  excess (j*h) y + excess (((j:ℝ)+1)*h) y

def error (h y : ℝ) (n : ℕ) :=
  h * ∑ j ∈ Finset.range n, terms h y j + (excess (n*h) y)^2 - y^2

lemma error_succ (h y : ℝ) (n : ℕ) :
    error h y (n+1) = error h y n + h * terms h y n +
      (excess (((n:ℝ)+1)*h) y)^2 - (excess (n*h) y)^2 := by
  rw [error, error, Finset.sum_range_succ, Nat.cast_succ]
  ring

lemma error_bound {h y : ℝ} (hh : 0 ≤ h) (hy : 0 ≤ y) (n : ℕ) :
    0 ≤ error h y n ∧ error h y n ≤ h^2/4 ∧ (n*h ≤ y → error h y n = 0) := by
  induction n with
  | zero =>
    simp only [error, Finset.range_zero, Finset.sum_empty, mul_zero, Nat.cast_zero, zero_mul,
      excess, sub_zero, max_eq_left hy, zero_add, sub_self]
    exact ⟨le_rfl, by positivity, fun _ => trivial⟩
  | succ n ih =>
    rw [Nat.cast_succ, error_succ, terms]
    have hn : n*h ≤ ((n:ℝ)+1)*h := by linarith
    rcases le_total (((n:ℝ)+1)*h) y with hu|hu
    · rw [ih.2.2 (hn.trans hu), excess, excess, max_eq_left (sub_nonneg.mpr (hn.trans hu)),
        max_eq_left (sub_nonneg.mpr hu)]
      constructor
      · exact le_of_eq (by ring)
      · exact ⟨by linarith [sq_nonneg h], fun _ => by ring⟩
    · rw [show excess (((n:ℝ)+1)*h) y = 0 by rw [excess, max_eq_right (sub_nonpos.mpr hu)]]
      rcases le_total (n*h) y with hl|hl
      · rw [ih.2.2 hl, excess, max_eq_left (sub_nonneg.mpr hl)]
        constructor
        · have hh' : 0 ≤ h - (y-n*h) := by linarith
          linarith only [mul_nonneg (sub_nonneg.mpr hl) hh']
        · constructor
          · linarith only [sq_nonneg (2*(y-n*h)-h)]
          · intro he
            rw [le_antisymm hu he]
            ring
      · rw [excess, max_eq_right (sub_nonpos.mpr hl)]
        simp only [add_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero]
        exact ⟨ih.1, ih.2.1, fun he => ih.2.2 (hn.trans he)⟩

lemma mark_identity {b y : ℝ} (hb : 0 < b) :
    b * (y * min (y/b) 1 + excess b y) = y^2 - excess b y ^ 2 := by
  rcases le_total y b with h|h
  · rw [min_eq_left ((div_le_iff₀ hb).mpr (by simpa)), excess, max_eq_right (sub_nonpos.mpr h)]
    field_simp
    ring
  · rw [min_eq_right ((le_div_iff₀ hb).mpr (by simpa)), excess, max_eq_left (sub_nonneg.mpr h)]
    ring

/-- A pointwise estimate, before taking any service expectation. -/
theorem pointwise {b y : ℝ} (hb : 0 < b) (hy : 0 ≤ y) (q : ℕ) (hq : 0 < q) :
    let z := (∑ j ∈ Finset.range q, terms (b/q) y j)/q - excess b y
    y * min (y/b) 1 ≤ z ∧ z ≤ y * min (y/b) 1 + b/(4*(q:ℝ)^2) := by
  have hp : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hh := error_bound (div_pos hb hp).le hy q
  rw [error, mul_div_cancel₀ _ hp.ne'] at hh
  have he := mark_identity (y := y) hb
  have hr : (b/(q:ℝ))^2/4 = b * (b/(4*(q:ℝ)^2)) := by field_simp
  rw [hr] at hh
  have hm : b/(q:ℝ) * (∑ j ∈ Finset.range q, terms (b/q) y j) =
      b * ((∑ j ∈ Finset.range q, terms (b/q) y j)/q) := by ring
  rw [hm] at hh
  constructor
  · apply (mul_le_mul_iff_right₀ hb).mp
    linarith only [hh.1, he]
  · apply (mul_le_mul_iff_right₀ hb).mp
    linarith only [hh.2.1, he]

end Trapezoid


namespace Input
open Trapezoid
variable (D : Input)

/-- Divide the sum of neighboring tail values by the panel count,
then subtract the service tail at the right boundary. -/
def scaleTrap (b : ℝ) (q : ℕ) :=
  (∑ j ∈ Finset.range q, (D.tail (j*(b/q)) + D.tail (((j:ℝ)+1)*(b/q))))/q - D.tail b

theorem scaleTrap_bounds {b : ℝ} (hb : 0 < b) (q : ℕ) (hq : 0 < q) :
    D.scaleMean b ≤ D.scaleTrap b q ∧
    D.scaleTrap b q ≤ D.scaleMean b + b/(4*(q:ℝ)^2) := by
  let f (j : ℕ) (s : ℝ) := terms (b/q) (size s) j
  have hf (j : ℕ) : Integrable (f j) D.G :=
    (D.rank_tail_int _).add (D.rank_tail_int _)
  have he (j : ℕ) : (∫ s, f j s ∂D.G) =
      D.tail (j*(b/q)) + D.tail (((j:ℝ)+1)*(b/q)) := by
    unfold f terms
    rw [integral_add (D.rank_tail_int _) (D.rank_tail_int _)]
    rfl
  have hi := (integrable_finsetSum (Finset.range q) (fun j _ => hf j)).div_const (q:ℝ)
  let F (s : ℝ) := (∑ j ∈ Finset.range q, f j s)/q - excess b (size s)
  have hF : Integrable F D.G := hi.sub (D.rank_tail_int b)
  have hEq : D.scaleTrap b q = ∫ s, F s ∂D.G := by
    unfold scaleTrap F
    rw [integral_sub hi (D.rank_tail_int b), integral_div,
      integral_finsetSum _ (fun j _ => hf j)]
    simp_rw [he]
    rfl
  have h (s : ℝ) := pointwise hb (size_nn s) q hq
  rw [hEq, D.scaleMean_eq hb]
  refine ⟨integral_mono (D.scaleMean_int hb) hF (fun s => (h s).1), ?_⟩
  have hu := integral_mono hF
    ((D.scaleMean_int hb).add (integrable_const (b/(4*(q:ℝ)^2)))) (fun s => (h s).2)
  rwa [integral_add' (D.scaleMean_int hb) (integrable_const _), avg_const] at hu

lemma scaleTrap_error_limit (b : ℝ) :
    Tendsto (fun n : ℕ => b/(4*((n+1:ℕ):ℝ)^2)) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).const_mul (b/4)
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at h
  refine h.congr fun n => ?_
  push_cast
  field_simp

lemma scaleTrap_limit {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => D.scaleTrap b (n+1)) atTop (𝓝 (D.scaleMean b)) := by
  have h := (scaleTrap_error_limit b).const_add (D.scaleMean b)
  rw [add_zero] at h
  exact tendsto_const_nhds.squeeze h (fun n => (D.scaleTrap_bounds hb (n+1) (by omega)).1)
    (fun n => (D.scaleTrap_bounds hb (n+1) (by omega)).2)

end Input
end MGkQueue

