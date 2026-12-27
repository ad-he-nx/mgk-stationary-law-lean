module

public import RankEvaluation
public import MeanCriterion

@[expose] public section

/-!
# A single mean enclosure in all three load cases

The two-sided certificate uses the indicated scalar service integrals.
It is an analytical certificate. Its effective use requires corresponding
bounds on the service law. No decision procedure for arbitrary input laws
is claimed. RankEvaluation also allows inexact upper bounds.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue
namespace Input
variable (D : Input)

/-- A fixed interior choice of θ for the power-tail certificate. -/
def meanTheta := (D.load / (⌊D.load⌋₊+1:ℝ) + 1) / 2

lemma meanTheta_spec :
    0 < D.meanTheta ∧ D.meanTheta < 1 ∧ D.load / D.meanTheta < (⌊D.load⌋₊+1:ℝ) := by
  have hp : (0 : ℝ) < ⌊D.load⌋₊ + 1 := by positivity
  have h₀ := div_nonneg D.load_nn hp.le
  have h₁ : D.load / (⌊D.load⌋₊+1:ℝ) < 1 := by
    rw [div_lt_iff₀ hp, one_mul]
    exact Nat.lt_floor_add_one D.load
  unfold meanTheta
  have ht : 0 < (D.load / (⌊D.load⌋₊+1:ℝ) + 1) / 2 := by linarith
  refine ⟨ht, by linarith, ?_⟩
  rw [div_lt_iff₀ ht, mul_comm, ← div_lt_iff₀ hp]
  linarith

/-- An integer threshold for absorbing the critical slope. -/
def passesSlope (r t : ℕ) : Prop :=
  0 < (t:ℝ) ∧ D.criticalSlope r D.lambdaCrit t < 1/2

lemma passesSlope_exists (ha : 0 < D.load) (r : ℕ) : ∃ t, D.passesSlope r t := by
  have h := (D.criticalSlope_limit ha r D.lambdaCrit).comp tendsto_natCast_atTop_atTop
  exact ((tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0 : ℝ))).and
    (h.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num)))).exists

open Classical in
/-- The first strictly passing threshold, used only at positive integer load. -/
def meanThreshold (r : ℕ) : ℕ :=
  if ha : 0 < D.load then Nat.find (D.passesSlope_exists ha r) else 0

lemma meanThreshold_spec (ha : 0 < D.load) (r : ℕ) : D.passesSlope r (D.meanThreshold r) := by
  classical
  rw [meanThreshold, dif_pos ha]
  exact Nat.find_spec (D.passesSlope_exists ha r)

end Input

/-- The same lower sums recover the extended mean even without a
service-integral bound. -/
theorem Model.rankCut_mean_limit {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X)
    (μ : Measure X) [IsProbabilityMeasure μ] {L : ℕ → ℝ → ℝ} {δ : ℕ → ℝ}
    (T : TailTable (M.waitTail μ) L δ) :
    Tendsto (fun n => ENNReal.ofReal (rankSum L (rankCut δ n) n)) atTop
      (𝓝 (M.meanWait μ)) := by
  refine tendsto_order.mpr ⟨?_, fun y hy => .of_forall fun n =>
    (M.rank_grid_of_remainder μ T (T.rankCut_pos n).le le_top n).1.trans_lt hy⟩
  intro y hy
  rw [M.meanWait_caps] at hy
  obtain ⟨H,hH⟩ := lt_iSup_iff.mp hy
  have ht := ENNReal.Tendsto.sub
    (tendsto_const_nhds (x := ENNReal.ofReal (M.cappedWait μ H)))
    T.rankCut_allowance_vanish (.inl ENNReal.ofReal_ne_top)
  rw [tsub_zero] at ht
  filter_upwards [T.rankCut_limit.eventually (eventually_ge_atTop (H:ℝ)),
    ht.eventually (lt_mem_nhds hH)] with n hn hu
  have hp := (T.rankCut_pos n).le
  have he : M.cappedWait μ H ≤ M.cappedWait μ (rankCut δ n) :=
    integral_mono (M.cappedWait_int μ (Nat.cast_nonneg H)) (M.cappedWait_int μ hp)
      (fun _ => min_le_min le_rfl hn)
  exact hu.trans_le (tsub_le_iff_right.mpr ((ENNReal.ofReal_le_ofReal
    (he.trans (M.rankSum_bounds μ T hp n).2.2)).trans ENNReal.ofReal_add_le))

namespace Data
variable (A : Data)

/-- Width in physical units. An unpassed power-tail slope test gives
infinite width, which is always safe. -/
def certifiedWidth (K q h n : ℕ) : ℝ≥0∞ :=
  let D := A.input
  let m := ⌊D.load⌋₊
  let r := K-m
  let H := A.meanCut K q h n
  if D.load = 0 then 0
  else if D.load = (m:ℝ) then
    A.remainderWidth K q h (D.criticalUpper r D.lambdaCrit
      (D.criticalBound r D.lambdaCrit (D.meanThreshold r)) H) n
  else if D.rankSlope r D.meanTheta H < (m:ℝ)+1 then
    A.powerWidth K q h m D.meanTheta (D.tailPower r ((1-D.meanTheta)*H)) n
  else ⊤

variable {K q h : ℕ} (hK : 0 < K) (hs : A.offered < (K:ℝ))
    (ht : A.input.levelBound (K-1) q h ≤ 1 / 2)
include hK hs ht

/-- Valid at every n including if the wait has infinite mean. -/
theorem certified_enclosure (n : ℕ) :
    A.meanLower K q h n ≤ A.expectedWait (A.stationaryFCFS K) ∧
    A.expectedWait (A.stationaryFCFS K) ≤ A.meanLower K q h n + A.certifiedWidth K q h n := by
  refine ⟨(A.remainder_enclosure hK hs ht n le_top).1, ?_⟩
  simp only [certifiedWidth]
  by_cases hz : A.input.load = 0
  · rw [A.expectedWait_eq, stationaryFCFS, ((fcfs (K-1)).zero_load A.input hz).2,
      ENNReal.zero_div]
    exact zero_le
  rw [if_neg hz]
  have hm := A.input.floor_le_index (A.stable hK hs)
  have ha := lt_of_le_of_ne A.input.load_nn (Ne.symm hz)
  split_ifs with he hc
  · let i : Fin (K-1+1) := ⟨⌊A.input.load⌋₊, Nat.lt_succ_of_le hm⟩
    have hi : 0 < i.val := (Nat.cast_pos (α := ℝ)).mp (he ▸ ha)
    obtain ⟨hT,hc⟩ := A.input.meanThreshold_spec ha (K-i.val)
    exact (A.critical_enclosure hK hs ht (A.load_eq ▸ ha) i (A.input.lambdaCrit_pos ha)
      ((fcfs (K-1)).critical_shift A.input i hi he) hT hc.le n le_rfl).2
  · obtain ⟨h₀,h₁,_⟩ := A.input.meanTheta_spec
    exact (A.power_enclosure hK hs ht (by omega) h₀ h₁ n hc le_rfl).2
  · simp

/-- The lower endpoint itself converges in both finite and infinite cases. -/
theorem meanLower_limit : Tendsto (A.meanLower K q h) atTop
    (𝓝 (A.expectedWait (A.stationaryFCFS K))) := by
  have ha := A.stable hK hs
  have T := (fcfs (K-1)).grid_table A.input ha ht
  letI : IsProbabilityMeasure (A.stationaryFCFS K) := (fcfs (K-1)).stationary_prob A.input ha
  rw [A.expectedWait_eq]
  exact ENNReal.Tendsto.div ((fcfs (K-1)).rankCut_mean_limit (A.stationaryFCFS K) T)
    (.inr (ENNReal.ofReal_pos.mpr A.positive).ne') tendsto_const_nhds
    (.inl ENNReal.ofReal_ne_top)

/-- The scalar test alone guarantees convergence of the certified widths. -/
theorem certifiedWidth_limit (hi : A.input.testIntegral K ≠ ⊤) :
    Tendsto (A.certifiedWidth K q h) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  simp only [certifiedWidth, Input.testIntegral] at hi ⊢
  by_cases hz : A.input.load = 0
  · simp [hz]
  simp only [if_neg hz] at hi ⊢
  by_cases he : A.input.load = (⌊A.input.load⌋₊:ℝ)
  · simp only [if_pos he] at hi ⊢
    have ha := lt_of_le_of_ne A.input.load_nn (Ne.symm hz)
    exact (A.remainder_stopping hK hs ht
      (A.critical_input_limit hK hs ht (A.load_eq ▸ ha) hi A.input.lambdaCrit
        (A.input.meanThreshold (K-⌊A.input.load⌋₊))) hε).mono (fun _ hx => hx.le)
  · simp only [if_neg he] at hi ⊢
    obtain ⟨h₀,h₁,ha⟩ := A.input.meanTheta_spec
    have hm := A.input.floor_le_index (A.stable hK hs)
    have h := A.power_stopping hK hs ht (m := ⌊A.input.load⌋₊) (by omega) h₀ h₁
      (by rw [← A.load_eq]; exact ha) hi (A.power_input_limit hK hs ht h₁ hi) hε
    filter_upwards [h] with n hn
    rw [if_pos hn.1]
    exact hn.2.le

theorem certified_stopping (hi : A.input.testIntegral K ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n in atTop, A.certifiedWidth K q h n < ε ∧
      A.meanLower K q h n ≤ A.expectedWait (A.stationaryFCFS K) ∧
      A.expectedWait (A.stationaryFCFS K) ≤ A.meanLower K q h n + A.certifiedWidth K q h n :=
  ((A.certifiedWidth_limit hK hs ht hi).eventually (gt_mem_nhds hε)).and
    (.of_forall (A.certified_enclosure hK hs ht))

theorem certifiedWidth_infinite (hi : A.expectedWait (A.stationaryFCFS K) = ⊤) (n : ℕ) :
    A.certifiedWidth K q h n = ⊤ := by
  by_contra hn
  have hf : A.meanLower K q h n ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr A.positive).ne'
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf,hn⟩)
    (A.certified_enclosure hK hs ht n).2 hi

/-- Both endpoints of the input-only enclosure converge to the physical
mean in the extended half-line. -/
theorem meanUpper_limit :
    Tendsto (fun n => A.meanLower K q h n + A.certifiedWidth K q h n) atTop
      (𝓝 (A.expectedWait (A.stationaryFCFS K))) := by
  by_cases hi : A.expectedWait (A.stationaryFCFS K) = ⊤
  · simp [A.certifiedWidth_infinite hK hs ht hi, hi]
  have hc := (fcfs (K-1)).meanWait_iff_test A.input (A.stable hK hs)
  rw [congrArg A.input.testIntegral (Nat.sub_add_cancel hK)] at hc
  have hs' := hc.mp ((A.wait_finite_units _).mp hi)
  simpa only [add_zero] using
    (A.meanLower_limit hK hs ht).add (A.certifiedWidth_limit hK hs ht hs')

end Data
end MGkQueue
