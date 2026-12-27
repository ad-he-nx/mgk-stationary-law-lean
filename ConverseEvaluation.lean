module

public import ConverseScalar

@[expose] public section

/-!
# From a physical mean estimate to finite bounds on the service test

The true wait appears only to certify the supplied upper estimate.
The two endpoints use a scalar service sum and one finite waiting-tail
sum. In particular these expressions contain no unknown rank moments.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace MGkQueue.Data
variable (A : Data)

/-- The normalized estimate used in the converse formulas. -/
def scaledUpper (w : ℝ) := max w 0 * A.rate

lemma scaledUpper_nn (w : ℝ) : 0 ≤ A.scaledUpper w :=
  mul_nonneg (le_max_right _ _) A.positive.le

lemma scaledMean_eq (K : ℕ) :
    (A.expectedWait (A.stationaryFCFS K)).toReal * A.rate =
      ∫ v, (fcfs (K-1)).W v ∂A.stationaryFCFS K := by
  rw [A.expectedWait_eq, ENNReal.toReal_div, ENNReal.toReal_ofReal A.positive.le,
    div_mul_cancel₀ _ A.positive.ne']
  exact (integral_eq_lintegral_of_nonneg_ae (.of_forall (fcfs (K-1)).W_nn)
    (fcfs (K-1)).W_meas.aestronglyMeasurable).symm

lemma scaledUpper_bound {K : ℕ} {w : ℝ}
    (hw : A.expectedWait (A.stationaryFCFS K) ≤ ENNReal.ofReal w) :
    (∫ v, (fcfs (K-1)).W v ∂A.stationaryFCFS K) ≤ A.scaledUpper w := by
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hw
  rw [ENNReal.toReal_ofReal'] at hh
  rw [← A.scaledMean_eq]
  exact mul_le_mul_of_nonneg_right hh A.positive.le

lemma scaledUpper_limit {K : ℕ} (hi : A.expectedWait (A.stationaryFCFS K) ≠ ⊤)
    {w : ℕ → ℝ} (hw : Tendsto (fun n => ENNReal.ofReal (w n)) atTop
      (𝓝 (A.expectedWait (A.stationaryFCFS K)))) :
    Tendsto (fun n => A.scaledUpper (w n)) atTop
      (𝓝 (∫ v, (fcfs (K-1)).W v ∂A.stationaryFCFS K)) := by
  have ht := ((ENNReal.tendsto_toReal hi).comp hw).mul_const A.rate
  simpa only [Function.comp_apply, ENNReal.toReal_ofReal', A.scaledMean_eq] using! ht

/-- Error width for the scalar service integral at stage n.
The inputs q,h certify the waiting-tail table, B is the service cap,
and w is an upper estimate of the physical mean. -/
def testWidth (K q h B n : ℕ) (w : ℝ) : ℝ≥0∞ :=
  A.input.testMeshError K n + A.input.testRecovery (K-1) B (A.input.gridTail (K-1))
    (A.input.gridError (K-1) q h) n (A.scaledUpper w)

lemma testWidth_finite (K q h B n : ℕ) (w : ℝ) : A.testWidth K q h B n w ≠ ⊤ :=
  ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, A.input.testRecovery_finite _ _ _ _ _ _⟩

variable {K q h : ℕ} (hK : 0 < K) (hs : A.offered < (K:ℝ))
    (ht : A.input.levelBound (K-1) q h ≤ 1 / 2)
include hK hs ht

/-- At every stage, one certified upper limit on the stationary mean
gives a finite two-sided enclosure of the service integral. -/
theorem test_enclosure {B : ℕ} (hB : A.input.recoveryPass B)
    {w : ℝ} (hw : A.expectedWait (A.stationaryFCFS K) ≤ ENNReal.ofReal w) (n : ℕ) :
    A.input.testLower K n ≤ A.input.testIntegral K ∧
    A.input.testIntegral K ≤ A.input.testLower K n + A.testWidth K q h B n w := by
  have ha := A.stable hK hs
  have T := (fcfs (K-1)).grid_table A.input ha ht
  have hi := (A.wait_finite_units _).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw)
  have he := (fcfs (K-1)).testRecovery_bound A.input ha hi T hB (A.scaledUpper_bound hw) n
  rw [Nat.sub_add_cancel hK] at he
  have h := A.input.test_quadrature K n
  exact ⟨le_self_add.trans h.1, h.2.trans (add_le_add le_rfl (add_le_add le_rfl he))⟩

theorem testWidth_limit (B : ℕ) (hi : A.expectedWait (A.stationaryFCFS K) ≠ ⊤)
    {w : ℕ → ℝ} (hw : Tendsto (fun n => ENNReal.ofReal (w n)) atTop
      (𝓝 (A.expectedWait (A.stationaryFCFS K)))) :
    Tendsto (fun n => A.testWidth K q h B n (w n)) atTop (𝓝 0) := by
  have ha := A.stable hK hs
  have T := (fcfs (K-1)).grid_table A.input ha ht
  have ht' := (fcfs (K-1)).testRecovery_limit A.input ha ((A.wait_finite_units _).mp hi) T B
    (fun n => A.scaledUpper_nn (w n)) (A.scaledUpper_limit hi hw)
  simpa only [add_zero] using! (A.input.testMeshError_limit K).add ht'

/-- The converse numerical reduction. Arbitrarily slowly converging
certified physical mean bounds suffice. No extra integrability hypothesis
on the service law or the wait is needed. -/
theorem test_stopping {B : ℕ} (hB : A.input.recoveryPass B)
    {w : ℕ → ℝ} (hu : ∀ n, A.expectedWait (A.stationaryFCFS K) ≤ ENNReal.ofReal (w n))
    (hw : Tendsto (fun n => ENNReal.ofReal (w n)) atTop
      (𝓝 (A.expectedWait (A.stationaryFCFS K)))) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n in atTop, A.testWidth K q h B n (w n) < ε ∧
      A.input.testLower K n ≤ A.input.testIntegral K ∧
      A.input.testIntegral K ≤ A.input.testLower K n + A.testWidth K q h B n (w n) := by
  have hi := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hu 0)
  exact ((A.testWidth_limit hK hs ht B hi hw).eventually (gt_mem_nhds hε)).and
    (.of_forall fun n => A.test_enclosure hK hs ht hB (hu n) n)

end MGkQueue.Data

