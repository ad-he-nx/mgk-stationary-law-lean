module

public import TailTable

@[expose] public section

/-!
Right-endpoint sums for the truncated waiting time. Strict inequality in the
indicator matters when a wait, including zero, is an atom at a mesh point.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue

/-- Mesh b and q strictly positive evaluation points, including the right endpoint. -/
def rightSum (f : ℝ → ℝ) (b : ℝ) (q : ℕ) : ℝ :=
  b * ∑ j ∈ Finset.range q, f (((j : ℝ) + 1) * b)

namespace rightSum

theorem full {x b : ℝ} (hb : 0 ≤ b) {q : ℕ} (h : (q : ℝ) * b < x) :
    rightSum (fun y => above y x) b q = q * b := by
  have he : ∀ j ∈ Finset.range q, above (((j : ℝ) + 1) * b) x = 1 := by
    intro j hj
    have hc : (j : ℝ) + 1 ≤ q := by exact_mod_cast (Finset.mem_range.mp hj)
    exact if_pos ((mul_le_mul_of_nonneg_right hc hb).trans_lt h)
  unfold rightSum
  rw [Finset.sum_congr rfl he]
  simp [mul_comm]

theorem pointwise {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (q : ℕ) :
    rightSum (fun y => above y x) b q ≤ min x (q * b) ∧
    min x (q * b) ≤ rightSum (fun y => above y x) b q + b := by
  induction q with
  | zero => simp [rightSum, min_eq_right hx, hb]
  | succ q ih =>
    by_cases h : q * b < x
    · by_cases h' : (↑(q+1 : ℕ) : ℝ) * b < x
      · rw [full hb h', min_eq_right h'.le]
        exact ⟨le_rfl, le_add_of_nonneg_right hb⟩
      · have he : rightSum (fun y => above y x) b (q+1) = q * b := by
          rw [← full hb h]
          unfold rightSum
          push_cast at h'
          simp only [Finset.sum_range_succ, show above ((↑q + 1) * b) x = 0 from if_neg h', add_zero]
        rw [he, min_eq_left (le_of_not_gt h')]
        push_cast at h'
        exact ⟨h.le, by linarith⟩
    · have hq : x ≤ q * b := le_of_not_gt h
      have h' : x ≤ (↑q + 1) * b := by linarith
      push_cast
      rw [min_eq_left h']
      rw [min_eq_left hq] at ih
      unfold rightSum at *
      simp only [Finset.sum_range_succ, show above ((↑q + 1) * b) x = 0 from if_neg (not_lt.mpr h'),
        add_zero]
      exact ih

theorem mono {b : ℝ} (hb : 0 ≤ b) {f g : ℝ → ℝ}
    (h : ∀ x, 0 ≤ x → f x ≤ g x) (q : ℕ) :
    rightSum f b q ≤ rightSum g b q :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => h _ (by positivity))) hb

theorem nonneg {b : ℝ} (hb : 0 ≤ b) {f : ℝ → ℝ}
    (h : ∀ x, 0 ≤ x → 0 ≤ f x) (q : ℕ) :
    0 ≤ rightSum f b q :=
  mul_nonneg hb (Finset.sum_nonneg (fun j _ => h _ (by positivity)))

theorem prefix_le {b : ℝ} (hb : 0 ≤ b) {f : ℝ → ℝ} (h : ∀ x, 0 ≤ x → 0 ≤ f x)
    {p q : ℕ} (hp : p ≤ q) : rightSum f b p ≤ rightSum f b q :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hp)
    (fun j _ _ => h _ (by positivity))) hb

theorem shift (b c : ℝ) (q : ℕ) (f : ℝ → ℝ) :
    rightSum (fun x => f x + c) b q = rightSum f b q + (q * b) * c := by
  simp [rightSum, Finset.sum_add_distrib]
  ring

end rightSum

namespace Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X)

/-- Expected minimum of the normalized waiting time and H. -/
def cappedWait (μ : Measure X) (H : ℝ) := ∫ v, min (M.W v) H ∂μ

variable (μ : Measure X) [IsFiniteMeasure μ]

lemma cappedWait_int {H : ℝ} (hH : 0 ≤ H) :
    Integrable (fun v => min (M.W v) H) μ :=
  bounded_int (M.W_meas.min measurable_const) (fun v => le_min (M.W_nn v) hH)
    (fun _ => min_le_right _ H)

omit [IsFiniteMeasure μ] in
lemma cappedWait_nn {H : ℝ} (hH : 0 ≤ H) : 0 ≤ M.cappedWait μ H :=
  integral_nonneg (fun v => le_min (M.W_nn v) hH)

lemma rightSum_int (b : ℝ) (q : ℕ) :
    Integrable (fun v => rightSum (fun y => above y (M.W v)) b q) μ :=
  (integrable_finsetSum (Finset.range q) (fun j _ => M.waitInd_int μ ((↑j + (1:ℝ)) * b))).const_mul b

lemma rightSum_eq (b : ℝ) (q : ℕ) :
    (∫ v, rightSum (fun y => above y (M.W v)) b q ∂μ) = rightSum (M.waitTail μ) b q := by
  simp only [rightSum, waitTail]
  rw [integral_const_mul, integral_finsetSum (Finset.range q) (fun j _ => M.waitInd_int μ ((↑j + 1) * b))]

end Model
end MGkQueue

namespace MGkQueue.Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X)
variable (μ : Measure X) [IsProbabilityMeasure μ]

theorem rightSum_bounds {b : ℝ} (hb : 0 ≤ b) (q : ℕ) :
    rightSum (M.waitTail μ) b q ≤ M.cappedWait μ (q * b) ∧
    M.cappedWait μ (q * b) ≤ rightSum (M.waitTail μ) b q + b := by
  rw [← M.rightSum_eq]
  have hi := M.rightSum_int μ b q
  have hc := M.cappedWait_int μ (H := q * b) (by positivity)
  refine ⟨integral_mono hi hc (fun v => (rightSum.pointwise (M.W_nn v) hb q).1), ?_⟩
  have h := integral_mono hc (hi.add (integrable_const b))
    (fun v => (rightSum.pointwise (M.W_nn v) hb q).2)
  simpa only [Pi.add_apply, integral_add hi (integrable_const b), avg_const] using! h

/-- A deterministic rule for *any* certified table, with a separate mesh-error term. -/
theorem table_capped {L : ℕ → ℝ → ℝ} {δ : ℕ → ℝ}
    (T : TailTable (M.waitTail μ) L δ) (n : ℕ) {b : ℝ} (hb : 0 ≤ b) (q : ℕ) :
    0 ≤ rightSum (L n) b q ∧ rightSum (L n) b q ≤ M.cappedWait μ (q * b) ∧
    M.cappedWait μ (q * b) ≤ rightSum (L n) b q + b + (q * b) * δ n := by
  obtain ⟨h₁, h₂⟩ := M.rightSum_bounds μ hb q
  refine ⟨rightSum.nonneg hb (fun _ hx => (T.bounds n hx).1) _,
    (rightSum.mono hb (fun _ hx => (T.bounds n hx).2.1) q).trans h₁, ?_⟩
  have h := rightSum.mono hb (f := M.waitTail μ) (g := fun x => L n x + δ n)
    (fun _ hx => (T.bounds n hx).2.2) q
  rw [rightSum.shift] at h
  linarith

end MGkQueue.Model
