module

public import RankPowerSearch
public import RankSearchName
public import MeanCriterion

@[expose] public section

/-!
# The scalar mean input away from positive integer loads

The power-tail search computes a name for the physical mean from the
same service integral used in the exact finiteness criterion. This also
covers zero service, where the integral vanishes.
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal
namespace MGkQueue

theorem Input.testIntegral_power (D : Input) {K : ℕ} (hK : 0 < K)
    (ha : D.load = 0 ∨ (⌊D.load⌋₊:ℝ) < D.load) :
    D.testIntegral K = D.tailPower (K-⌊D.load⌋₊) 0 := by
  by_cases hz : D.load = 0
  · simp only [Input.testIntegral, hz, Nat.floor_zero, tsub_zero]
    symm
    rw [Input.tailPower, ← lintegral_zero (μ := volume.restrict (Ioi (0:ℝ)))]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with x hx
    have he := le_antisymm ((D.rank_tail_anti (le_of_lt hx)).trans (D.tail_zero.trans hz).le)
      (D.rank_tail_nn x)
    rw [he, zero_pow hK.ne', ENNReal.ofReal_zero]
  · simp only [Input.testIntegral, if_neg hz, if_neg (ha.resolve_left hz).ne']

namespace RationalGrid.Mean

variable {d : Oracle} {I rate : Name} {A : Data} {K : ℕ}

/-- The noninteger or zero-load search, in terms of the common
testIntegral input. -/
theorem autoSearch_test (hK : 0 < K) (hs : A.offered < (K:ℝ))
    (hd : Presents d A.input) (hr : Names rate A.rate)
    (ha : A.input.load = 0 ∨ (⌊A.input.load⌋₊:ℝ) < A.input.load)
    (hi : A.input.testIntegral K ≠ ⊤)
    (hI : Names I (A.input.testIntegral K).toReal) {ε : ℚ} (hε : 0 < ε) :
    A.expectedWait (A.stationaryFCFS K) ≠ ⊤ ∧
    (∀ fuel b, autoSearch d I K rate ε fuel = some b →
      Encloses b (A.expectedWait (A.stationaryFCFS K)).toReal ε) ∧
    ∀ᶠ fuel in atTop, ∃ b, autoSearch d I K rate ε fuel = some b := by
  rw [A.input.testIntegral_power hK ha] at hi hI
  exact autoSearch_spec hK hs hd hr ha hi hI hε

theorem autoSearch_name (hK : 0 < K) (hs : A.offered < (K:ℝ))
    (hd : Presents d A.input) (hr : Names rate A.rate)
    (ha : A.input.load = 0 ∨ (⌊A.input.load⌋₊:ℝ) < A.input.load)
    (hi : A.input.testIntegral K ≠ ⊤)
    (hI : Names I (A.input.testIntegral K).toReal) :
    Names (nameOfSearch (autoSearch d I K rate)) (A.expectedWait (A.stationaryFCFS K)).toReal :=
  nameOfSearch_spec fun _ hε => (autoSearch_test hK hs hd hr ha hi hI hε).2

end RationalGrid.Mean
end MGkQueue
