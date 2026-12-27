module

public import ShiftLimit
public import CriticalNecessary
public import Evaluation

@[expose] public section

/-!
The scalar finite-mean test in both load regimes. The resulting equivalence
is an additional theorem beyond the extended-mean representation.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue

namespace Input

/-- Scalar integral at actual server count K. The value at load zero is defined
separately, so the scale inversion is used only at *positive* integer loads. -/
def testIntegral (D : Input) (K : ℕ) : ℝ≥0∞ :=
  let m := ⌊D.load⌋₊
  let r := K-m
  if D.load = 0 then 0
  else if D.load = (m:ℝ) then D.criticalPower r 0
  else D.tailPower r 0

lemma floor_le_index (D : Input) {k : ℕ} (hs : D.load < capacity k) :
    ⌊D.load⌋₊ ≤ k :=
  Nat.le_of_lt_succ ((Nat.floor_lt D.load_nn).mpr hs)

end Input

namespace Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
variable (M : Model k X) (D : Input)

/-- The all-zero service case is a point mass at zero wait, including at the origin. -/
theorem zero_load (hz : D.load = 0) :
    (∀ x : ℝ, 0 ≤ x → M.waitTail (M.stationary D) x = 0) ∧
    M.meanWait (M.stationary D) = 0 := by
  have hs : D.load < capacity k := hz.trans_lt (cap_pos k)
  letI := M.stationary_prob D hs
  have hb : (∫ v, M.B 0 v ∂M.stationary D) = 0 := (M.stationary_busy D hs).trans hz
  have he := (integral_eq_zero_iff_of_nonneg (M.B_nn 0) (M.B_int 0 (M.stationary D))).mp hb
  have hw : ∀ᵐ v ∂M.stationary D, M.W v = 0 := by
    filter_upwards [he] with v hv
    have hh := Finset.single_le_sum (f := fun j => above 0 ((M.work v).val j))
      (fun _ _ => above_nn _ _) (Finset.mem_univ (0 : Fin (k+1)))
    change above 0 (M.W v) ≤ M.B 0 v at hh
    change M.B 0 v = 0 at hv
    refine le_antisymm (le_of_not_gt fun h => ?_) (M.W_nn v)
    rw [above, if_pos h, hv] at hh
    exact one_pos.not_ge hh
  constructor
  · intro x hx
    unfold waitTail
    refine (integral_congr_ae (g := fun _ => 0) ?_).trans (integral_zero _ _)
    filter_upwards [hw] with v hv
    exact if_neg (not_lt.mpr (hv.le.trans hx))
  · unfold meanWait
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (lintegral_zero)
    filter_upwards [hw] with v hv
    simp [hv]

/-- At the critical rank the power of d must be integrated against the
nonlinear scale. The mean is finite exactly when that integral is finite. -/
theorem meanWait_iff_criticalPower (hs : D.load < capacity k) {m : ℕ}
    (hm : m ≤ k) (hm0 : 0 < m) (ha : D.load = (m:ℝ)) :
    M.meanWait (M.stationary D) ≠ ⊤ ↔ D.criticalPower (k+1-m) 0 ≠ ⊤ :=
  ⟨M.criticalPower_of_meanWait D hs hm hm0 ha, M.meanWait_finite_critical D hs hm hm0 ha⟩

theorem meanWait_iff_test (hs : D.load < capacity k) :
    M.meanWait (M.stationary D) ≠ ⊤ ↔ D.testIntegral (k+1) ≠ ⊤ := by
  simp only [Input.testIntegral]
  by_cases hz : D.load = 0
  · simp only [if_pos hz, (M.zero_load D hz).2]
  rw [if_neg hz]
  have hm := D.floor_le_index hs
  rcases (Nat.floor_le D.load_nn).eq_or_lt with h | h
  · rw [if_pos h.symm]
    have hm0 : 0 < ⌊D.load⌋₊ := Nat.cast_pos (α := ℝ) |>.mp
      (h.symm ▸ lt_of_le_of_ne D.load_nn (Ne.symm hz))
    exact M.meanWait_iff_criticalPower D hs hm hm0 h.symm
  · rw [if_neg h.ne']
    exact M.meanWait_iff_tailPower D hs hm h (Nat.lt_floor_add_one _)

end Model


namespace Data
variable (A : Data)

/-- The normalized and unscaled means are finite simultaneously. -/
theorem wait_finite_units {k : ℕ} (μ : Measure (State k)) :
    A.expectedWait μ ≠ ⊤ ↔ (fcfs k).meanWait μ ≠ ⊤ := by
  rw [A.expectedWait_eq]
  have hp := (ENNReal.ofReal_pos.mpr A.positive).ne'
  simp [ne_eq, ENNReal.div_eq_top, hp]

/-- End-to-end test in original units and actual server count. -/
theorem mean_criterion {K : ℕ} (hK : 2 ≤ K) (hs : A.offered < (K:ℝ)) :
    A.expectedWait (A.stationaryFCFS K) ≠ ⊤ ↔ A.input.testIntegral K ≠ ⊤ := by
  have hk : 0 < K := by omega
  have h := (fcfs (K-1)).meanWait_iff_test A.input (A.stable hk hs)
  rw [congrArg A.input.testIntegral (Nat.sub_add_cancel hk)] at h
  exact (A.wait_finite_units _).trans h

theorem zero_offered {K : ℕ} (hz : A.offered = 0) :
    (∀ t : ℝ, 0 ≤ t → A.strictTail K t = 0) ∧ A.expectedWait (A.stationaryFCFS K) = 0 := by
  obtain ⟨ht, hm⟩ := (fcfs (K-1)).zero_load A.input (A.load_eq.trans hz)
  constructor
  · intro t h
    rw [strictTail, ← A.waitTail_units]
    exact ht _ (mul_nonneg A.positive.le h)
  · rw [A.expectedWait_eq, stationaryFCFS, hm, ENNReal.zero_div]

end Data

/-- The nonnegative series diverges exactly in the infinite-integral case. -/
theorem Evaluation.diverges_iff {K : ℕ} {A : Data} {δ : ℕ → ℝ}
    (E : Evaluation K A δ) (hK : 2 ≤ K) (hs : A.offered < (K:ℝ)) :
    A.input.testIntegral K = ⊤ ↔ ∀ B : ℝ, ∃ n, B < running (A.meanStage K) n := by
  rw [← E.infinite]
  exact (not_iff_not.mp (A.mean_criterion hK hs)).symm

end MGkQueue
