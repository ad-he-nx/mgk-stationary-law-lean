module

public import RankSchedule
public import ScaleUpper

@[expose] public section

/-!
# Two-sided numerical certificates in physical time

The same lower estimate works for both service tests. The stage n cutoff
uses only the uniform tail error. A certified upper bound for the relevant
one-dimensional service integral can be supplied independently at each
stage. A converging sequence of such bounds guarantees termination.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue
namespace Data
variable (A : Data)

/-- Cutoff in normalized time, used for both tests. -/
def meanCut (K q h : ℕ) := rankCut (A.input.gridError (K-1) q h)

/-- Lower estimate in physical time. -/
def meanLower (K q h n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (rankSum (A.input.gridTail (K-1)) (A.meanCut K q h n) n) /
    ENNReal.ofReal A.rate

/-- Error width in physical time using the power-tail test. B is any
upper bound on the service integral beyond (1−θ) times the cutoff. -/
def powerWidth (K q h m : ℕ) (θ : ℝ) (B : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  A.input.rankWidth (K-1) m θ (A.meanCut K q h n) (A.input.gridTail (K-1))
    (A.input.gridError (K-1) q h) B n / ENNReal.ofReal A.rate

/-- Error width in physical time given a normalized remainder bound B. -/
def remainderWidth (K q h : ℕ) (B : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  (ENNReal.ofReal (rankAllowance (A.input.gridError (K-1) q h) (A.meanCut K q h n) n) + B) /
    ENNReal.ofReal A.rate

variable {K q h : ℕ} (hK : 0 < K) (hs : A.offered < (K:ℝ))
    (ht : A.input.levelBound (K-1) q h ≤ 1 / 2)
include hK hs ht

lemma meanCut_pos (n : ℕ) : 0 < A.meanCut K q h n :=
  ((fcfs (K-1)).grid_table A.input (A.stable hK hs) ht).rankCut_pos n

lemma meanCut_limit : Tendsto (A.meanCut K q h) atTop atTop :=
  ((fcfs (K-1)).grid_table A.input (A.stable hK hs) ht).rankCut_limit

/-- The noninteger certificate works at every stage satisfying its
computable slope condition. -/
theorem power_enclosure {m : ℕ} (hm : m < K) {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1)
    (n : ℕ) (hc : A.input.rankSlope (K-m) θ (A.meanCut K q h n) < (m:ℝ)+1)
    {B : ℝ≥0∞} (hB : A.input.tailPower (K-m) ((1-θ)*A.meanCut K q h n) ≤ B) :
    A.meanLower K q h n ≤ A.expectedWait (A.stationaryFCFS K) ∧
    A.expectedWait (A.stationaryFCFS K) ≤ A.meanLower K q h n + A.powerWidth K q h m θ B n := by
  have ha := A.stable hK hs
  have T := (fcfs (K-1)).grid_table A.input ha ht
  have he := (fcfs (K-1)).rank_grid_enclosure A.input ha T (m := m) (by omega)
    h₀ h₁ (A.meanCut_pos hK hs ht n).le
  rw [show K-1+1-m = K-m by omega] at he
  obtain ⟨hl,hu⟩ := he hc hB n
  rw [A.expectedWait_eq, meanLower, powerWidth, ← ENNReal.add_div]
  exact ⟨ENNReal.div_le_div_right hl _, ENNReal.div_le_div_right hu _⟩

/-- One index controls all discretizations. The input bound B n may
decay to zero arbitrarily slowly. -/
theorem power_stopping {m : ℕ} (hm : m < K) {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1)
    (ha : A.offered / θ < (m:ℝ)+1) (hi : A.input.tailPower (K-m) 0 ≠ ⊤)
    {B : ℕ → ℝ≥0∞} (hB : Tendsto B atTop (𝓝 0)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n in atTop, A.input.rankSlope (K-m) θ (A.meanCut K q h n) < (m:ℝ)+1 ∧
      A.powerWidth K q h m θ (B n) n < ε := by
  have ha' := A.stable hK hs
  have T := (fcfs (K-1)).grid_table A.input ha' ht
  rw [← A.load_eq] at ha
  have he := (fcfs (K-1)).rank_schedule_limit A.input ha' T (m := m) (by omega) h₀ h₁ ha
  rw [Nat.sub_add_cancel hK] at he
  have hd := ENNReal.Tendsto.div (he hi hB) (.inr (ENNReal.ofReal_pos.mpr A.positive).ne')
    tendsto_const_nhds (.inl ENNReal.ofReal_ne_top)
  rw [ENNReal.zero_div] at hd
  exact ((A.meanCut_limit hK hs ht).eventually
    (A.input.rankSlope_eventually (r := K-m) (by omega) h₁ ha)).and
    (hd.eventually (gt_mem_nhds hε))

/-- The exact input integral always supplies a vanishing choice of bounds. -/
lemma power_input_limit {m : ℕ} {θ : ℝ} (h₁ : θ < 1) (hi : A.input.tailPower (K-m) 0 ≠ ⊤) :
    Tendsto (fun n => A.input.tailPower (K-m) ((1-θ)*A.meanCut K q h n)) atTop (𝓝 0) :=
  (A.input.tailPower_vanish hi).comp ((A.meanCut_limit hK hs ht).const_mul_atTop
    (sub_pos.mpr h₁))

theorem remainder_enclosure (n : ℕ) {B : ℝ≥0∞}
    (hB : (fcfs (K-1)).rankRemainder (A.stationaryFCFS K) 0 (A.meanCut K q h n) ≤ B) :
    A.meanLower K q h n ≤ A.expectedWait (A.stationaryFCFS K) ∧
    A.expectedWait (A.stationaryFCFS K) ≤ A.meanLower K q h n + A.remainderWidth K q h B n := by
  have ha := A.stable hK hs
  have T := (fcfs (K-1)).grid_table A.input ha ht
  letI : IsProbabilityMeasure (A.stationaryFCFS K) := (fcfs (K-1)).stationary_prob A.input ha
  obtain ⟨hl,hu⟩ := (fcfs (K-1)).rank_grid_of_remainder (A.stationaryFCFS K) T
    (A.meanCut_pos hK hs ht n).le hB n
  rw [A.expectedWait_eq, meanLower, remainderWidth, ← ENNReal.add_div]
  exact ⟨ENNReal.div_le_div_right hl _, ENNReal.div_le_div_right hu _⟩

theorem remainder_stopping {B : ℕ → ℝ≥0∞} (hB : Tendsto B atTop (𝓝 0))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n in atTop, A.remainderWidth K q h (B n) n < ε := by
  have T := (fcfs (K-1)).grid_table A.input (A.stable hK hs) ht
  have hd := ENNReal.Tendsto.div (T.rankCut_allowance_vanish.add hB)
    (.inr (ENNReal.ofReal_pos.mpr A.positive).ne') tendsto_const_nhds
    (.inl ENNReal.ofReal_ne_top)
  rw [add_zero, ENNReal.zero_div] at hd
  exact hd.eventually (gt_mem_nhds hε)

/-- The integer-load comparison gives an enclosure valid at every
positive cutoff, including every stage of this schedule. -/
theorem critical_enclosure (ha : 0 < A.offered) (i : Fin ((K-1)+1))
    {Λ : ℝ} (hΛ : 0 < Λ)
    (hshift : (fcfs (K-1)).shiftedComparison A.input i Λ)
    {T : ℝ} (hT : 0 < T) (hc : A.input.criticalSlope (K-i.val) Λ T ≤ 1 / 2)
    (n : ℕ) {B : ℝ≥0∞} (hB : A.input.criticalUpper (K-i.val) Λ
      (A.input.criticalBound (K-i.val) Λ T) (A.meanCut K q h n) ≤ B) :
    A.meanLower K q h n ≤ A.expectedWait (A.stationaryFCFS K) ∧
    A.expectedWait (A.stationaryFCFS K) ≤ A.meanLower K q h n + A.remainderWidth K q h B n := by
  rw [← A.load_eq] at ha
  have he := (fcfs (K-1)).critical_remainder A.input (A.stable hK hs) ha i hΛ hshift hT
  rw [show K-1+1-i.val = K-i.val by omega] at he
  exact A.remainder_enclosure hK hs ht n
    ((he hc (A.meanCut_pos hK hs ht n)).trans hB)

lemma critical_input_limit (ha : 0 < A.offered) {r : ℕ}
    (hi : A.input.criticalPower r 0 ≠ ⊤) (Λ T : ℝ) :
    Tendsto (fun n => A.input.criticalUpper r Λ (A.input.criticalBound r Λ T)
      (A.meanCut K q h n)) atTop (𝓝 0) := by
  rw [← A.load_eq] at ha
  exact (A.input.criticalUpper_vanish ha hi Λ (A.input.criticalBound_finite hi Λ T)).comp
    (A.meanCut_limit hK hs ht)

end Data
end MGkQueue
