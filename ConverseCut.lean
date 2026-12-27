module

public import ConverseRank
public import RankSchedule

@[expose] public section

/-!
# A single cutoff schedule for the converse estimates

Given a probability bound `P`, a target height `H`, and the pointwise
allowance `δ n` of the waiting-tail table, choose the auxiliary cutoff
as the smaller of H and the inverse square root of the total error
coefficient. This controls both the finite quadrature error and the
probability term, without needing any relative rate of convergence.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace MGkQueue

def converseCut (δ : ℕ → ℝ) (n : ℕ) (H P : ℝ) :=
  min H (Real.sqrt (1/(n+1:ℝ) + δ n + P))⁻¹

namespace TailTable
variable {F : ℝ → ℝ} {L : ℕ → ℝ → ℝ} {δ : ℕ → ℝ} (T : TailTable F L δ)
include T

lemma converseCut_pos (n : ℕ) {H P : ℝ} (hH : 0 < H) (hP : 0 ≤ P) :
    0 < converseCut δ n H P :=
  lt_min hH (inv_pos.mpr (Real.sqrt_pos.mpr
    (add_pos_of_pos_of_nonneg (T.rankCut_slope_pos n) hP)))

lemma converseCut_control (n : ℕ) {H P : ℝ} (hH : 0 < H) (hP : 0 ≤ P) :
    let A := converseCut δ n H P
    0 ≤ rankAllowance δ A n ∧ 0 ≤ A * P ∧
      rankAllowance δ A n + A * P ≤ Real.sqrt (1/(n+1:ℝ) + δ n + P) := by
  let A := converseCut δ n H P
  have hA := (T.converseCut_pos n hH hP).le
  have hs := T.rankCut_slope_pos n
  have hp := add_pos_of_pos_of_nonneg hs hP
  have he : rankAllowance δ A n = A * (1/(n+1:ℝ) + δ n) := by
    rw [rankAllowance, mul_add, ← mul_div_assoc, mul_one]
  refine ⟨he.ge.trans' (mul_nonneg hA hs.le), mul_nonneg hA hP, ?_⟩
  change rankAllowance δ A n + A*P ≤ _
  rw [he, ← mul_add]
  apply (mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le).trans_eq
  rw [← div_eq_inv_mul, div_eq_iff (Real.sqrt_pos.mpr hp).ne', ← sq, Real.sq_sqrt hp.le]

variable {H P : ℕ → ℝ}

lemma converseCut_root_limit (hp : Tendsto P atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => Real.sqrt (1/(n+1:ℝ) + δ n + P n)) atTop (𝓝 0) := by
  simpa only [add_zero, Real.sqrt_zero] using
    ((tendsto_one_div_add_atTop_nhds_zero_nat.add T.tends).add hp).sqrt

lemma converseCut_limit (hh : Tendsto H atTop atTop) (hP : ∀ n, 0 ≤ P n)
    (hp : Tendsto P atTop (𝓝 0)) :
    Tendsto (fun n => converseCut δ n (H n) (P n)) atTop atTop := by
  have hr : Tendsto (fun n : ℕ => (Real.sqrt (1/(n+1:ℝ) + δ n + P n))⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨T.converseCut_root_limit hp,
      .of_forall fun n => Real.sqrt_pos.mpr
        (add_pos_of_pos_of_nonneg (T.rankCut_slope_pos n) (hP n))⟩)
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hh.eventually (eventually_ge_atTop b), hr.eventually (eventually_ge_atTop b)]
    with n hn hn'
  exact le_min hn hn'

lemma converseCut_vanish (hH : ∀ n, 0 < H n) (hP : ∀ n, 0 ≤ P n)
    (hp : Tendsto P atTop (𝓝 0)) :
    Tendsto (fun n => rankAllowance δ (converseCut δ n (H n) (P n)) n) atTop (𝓝 0) ∧
    Tendsto (fun n => converseCut δ n (H n) (P n) * P n) atTop (𝓝 0) := by
  have h n := T.converseCut_control n (hH n) (hP n)
  have he := T.converseCut_root_limit hp
  exact ⟨tendsto_const_nhds.squeeze he (fun n => (h n).1)
      (fun n => (le_add_of_nonneg_right (h n).2.1).trans (h n).2.2),
    tendsto_const_nhds.squeeze he (fun n => (h n).2.1)
      (fun n => (le_add_of_nonneg_left (h n).1).trans (h n).2.2)⟩

end TailTable

namespace Input
variable (D : Input)

lemma rankProbe_vanish {k m : ℕ} (hm : m ≤ k) {W H : ℕ → ℝ} {w : ℝ}
    (hw : Tendsto W atTop (𝓝 w)) (hh : Tendsto H atTop atTop) :
    Tendsto (fun n => D.rankProbe k m (W n) (H n)) atTop (𝓝 0) := by
  have hr : k+1-m ≠ 0 := by omega
  have h := hh.atTop_div_const (by norm_num : (0:ℝ) < 2)
  simpa only [rankProbe, zero_pow hr, mul_zero, add_zero, Function.comp_def] using
    ((D.rank_tail_zero.comp h).pow (k+1-m)).add
      ((hw.div_atTop h).const_mul (D.rankCoeff (k+1-m) (1/2) 0))

end Input
end MGkQueue

