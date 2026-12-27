module

public import HeavyScale

@[expose] public section

/-!
# Exact mean thresholds for queues with Pareto service

For 1 < p < 2, the exponent in the mean test is (p-1)r away from
integer load and p(p-1)r at integer load. Finiteness requires a strict
inequality at exponent 1. In particular, even the boundary at unit
load can be finite or infinite for the two-server queue.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.Heavy

variable {p u : ℝ} (hp : 1 < p) (hu : 0 < u)

/-- Exact test for every stable server count K ≥ 2 and every Pareto
shape strictly between 1 and 2. -/
theorem pareto_mean (h₂ : p < 2) {K : ℕ} (hK : 2 ≤ K) (hs : u * (p/(p-1)) < (K:ℝ)) :
    let A := pareto p u hp hu
    let a := u * (p/(p-1))
    let m := ⌊a⌋₊
    A.expectedWait (A.stationaryFCFS K) ≠ ⊤ ↔
      1 < (if a = (m:ℝ) then p else 1) * (p-1) * (K-m : ℕ) := by
  intro A a m
  have ha : A.input.load = a := load hp hu
  have ha₀ : a ≠ 0 := ha ▸ (load_pos hp hu).ne'
  have ht : A.offered < (K:ℝ) := (offered hp hu).trans_lt hs
  rw [A.mean_criterion hK ht]
  simp only [Input.testIntegral, ha, if_neg ha₀]
  by_cases hm : a = (m:ℝ)
  · rw [if_pos hm, if_pos hm]
    exact criticalPower_iff hp hu h₂ _
  · rw [if_neg hm, if_neg hm, one_mul]
    exact tailPower_iff hp hu _

theorem two_server (h₂ : p < 2) (hs : u * (p/(p-1)) < 2) :
    let A := pareto p u hp hu
    let a := u * (p/(p-1))
    A.expectedWait (A.stationaryFCFS 2) ≠ ⊤ ↔
      (a < 1 ∧ 3/2 < p) ∨ (a = 1 ∧ 1 < p*(p-1)) := by
  intro A a
  have ha : 0 < a := (load_pos hp hu).trans_eq (load hp hu)
  change a < 2 at hs
  refine (pareto_mean hp hu h₂ (K := 2) (by decide) (by simpa using! hs)).trans ?_
  change 1 < (if a = (⌊a⌋₊:ℝ) then p else 1) * (p-1) * (2-⌊a⌋₊ : ℕ) ↔ _
  rcases lt_trichotomy a 1 with h|h|h
  · have hm : ⌊a⌋₊ = 0 := Nat.floor_eq_zero.mpr h
    norm_num [hm, ha.ne', h, h.ne]
    constructor <;> intro hv <;> linarith
  · norm_num [h]
  · have hm : ⌊a⌋₊ = 1 := Nat.floor_eq_iff ha.le |>.mpr ⟨by simpa using! h.le, by norm_num; exact hs⟩
    norm_num [hm, h.ne', not_lt.mpr h.le]
    linarith

/-- With shape 7/4 the finite region includes the critical point. -/
theorem shape_seven_fourths (hu : 0 < u) (hs : u < 6/7) :
    let A := pareto (7/4) u (by norm_num) hu
    A.expectedWait (A.stationaryFCFS 2) ≠ ⊤ ↔ u ≤ 3/7 := by
  intro A
  refine (two_server (p := 7/4) (by norm_num) hu (by norm_num) (by norm_num; linarith)).trans ?_
  norm_num
  constructor
  · rintro (h|h) <;> linarith
  · intro h
    rcases h.eq_or_lt with he|hl
    · right; linarith
    · left; linarith

/-- With shape 8/5 the unit-load boundary is excluded. -/
theorem shape_eight_fifths (hu : 0 < u) (hs : u < 3/4) :
    let A := pareto (8/5) u (by norm_num) hu
    A.expectedWait (A.stationaryFCFS 2) ≠ ⊤ ↔ u < 3/8 := by
  intro A
  refine (two_server (p := 8/5) (by norm_num) hu (by norm_num) (by norm_num; linarith)).trans ?_
  norm_num
  constructor <;> intro h <;> linarith

/-- At shape 3/2 even the low-load two-server mean is infinite. -/
theorem shape_three_halves (hu : 0 < u) (hs : u < 2/3) :
    let A := pareto (3/2) u (by norm_num) hu
    A.expectedWait (A.stationaryFCFS 2) = ⊤ := by
  intro A
  by_contra ht
  have h := (two_server (p := 3/2) (by norm_num) hu (by norm_num) (by norm_num; linarith)).mp ht
  norm_num at h

/-- Three concrete arrival rates, one infinite-variance service law,
and two servers. The loads are 1/2, 1, and 3/2, respectively. -/
theorem three_rates :
    let A := pareto (7/4) (3/14) (by norm_num) (by norm_num)
    let B := pareto (7/4) (3/7) (by norm_num) (by norm_num)
    let C := pareto (7/4) (9/14) (by norm_num) (by norm_num)
    A.G = B.G ∧ B.G = C.G ∧ (∫⁻ s, ENNReal.ofReal (s^2) ∂A.G) = ⊤ ∧
    A.offered = 1/2 ∧ B.offered = 1 ∧ C.offered = 3/2 ∧
    A.expectedWait (A.stationaryFCFS 2) ≠ ⊤ ∧ B.expectedWait (B.stationaryFCFS 2) ≠ ⊤ ∧
    C.expectedWait (C.stationaryFCFS 2) = ⊤ := by
  intro A B C
  refine ⟨rfl, rfl, second_moment_top (p := 7/4) (u := 3/14)
    (by norm_num) (by norm_num) (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [A, offered]
  · norm_num [B, offered]
  · norm_num [C, offered]
  · exact (shape_seven_fourths (u := 3/14) (by norm_num) (by norm_num)).mpr (by norm_num)
  · exact (shape_seven_fourths (u := 3/7) (by norm_num) (by norm_num)).mpr le_rfl
  · by_contra ht
    have := (shape_seven_fourths (u := 9/14) (by norm_num) (by norm_num)).mp ht
    norm_num at this

/-- The two-server critical point has infinite mean for shape 8/5. -/
theorem critical_diverges :
    let A := pareto (8/5) (3/8) (by norm_num) (by norm_num)
    A.offered = 1 ∧ A.expectedWait (A.stationaryFCFS 2) = ⊤ := by
  intro A
  refine ⟨by norm_num [A, offered], ?_⟩
  by_contra ht
  exact lt_irrefl _ ((shape_eight_fifths (u := 3/8) (by norm_num) (by norm_num)).mp ht)

/-- The change of scale at integer load makes a strict difference here.
The ordinary rank-one power integral is infinite, while the critical
integral and the actual mean are finite. -/
theorem critical_finite :
    let A := pareto (7/4) (3/7) (by norm_num) (by norm_num)
    A.offered = 1 ∧ A.input.tailPower 1 0 = ⊤ ∧ A.input.criticalPower 1 0 ≠ ⊤ ∧
      A.expectedWait (A.stationaryFCFS 2) ≠ ⊤ := by
  intro A
  refine ⟨by norm_num [A, offered], ?_, ?_, ?_⟩
  · by_contra ht
    have := (tailPower_iff (p := 7/4) (u := 3/7) (by norm_num) (by norm_num) 1).mp ht
    norm_num at this
  · exact (criticalPower_iff (p := 7/4) (u := 3/7) (by norm_num) (by norm_num)
      (by norm_num) 1).mpr (by norm_num)
  · exact (shape_seven_fourths (u := 3/7) (by norm_num) (by norm_num)).mpr le_rfl

end MGkQueue.Heavy
