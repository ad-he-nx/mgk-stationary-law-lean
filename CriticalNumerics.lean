module

public import ConverseQuadrature
public import RankStopping

@[expose] public section

/-!
Numerical reduction of the integer-load mean. We never need to compute
the inverse function φ at a real argument. Instead we test two strict
inequalities using M at positive integers, and evaluate d at b/M(b).
-/

open Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
namespace MGkQueue
namespace Input
variable (D : Input)

def testSum (K j : ℕ) :=
  rightSum (D.testFunction K) (1 / (j+1:ℝ)) ((j+1)^2)

def testRest (K j : ℕ) := (D.testIntegral K).toReal - D.testSum K j

lemma testSum_nn (K j : ℕ) : 0 ≤ D.testSum K j :=
  rightSum.nonneg (by positivity) (fun _ _ => D.testFunction_nn _ _) _

lemma testLower_le (K j : ℕ) : D.testLower K j ≤ D.testIntegral K :=
  le_self_add.trans (D.test_quadrature K j).1

lemma testLower_cast (K j : ℕ) : (D.testLower K j).toReal = D.testSum K j :=
  ENNReal.toReal_ofReal (D.testSum_nn K j)

lemma testRest_nn {K : ℕ} (hi : D.testIntegral K ≠ ⊤) (j : ℕ) : 0 ≤ D.testRest K j :=
  sub_nonneg.mpr ((D.testLower_cast K j).symm.trans_le (ENNReal.toReal_mono hi (D.testLower_le K j)))

lemma testRest_limit {K : ℕ} (hi : D.testIntegral K ≠ ⊤) :
    Tendsto (D.testRest K) atTop (𝓝 0) := by
  have he := (ENNReal.tendsto_toReal hi).comp (D.testLower_limit hi)
  have ht := (tendsto_const_nhds (x := (D.testIntegral K).toReal)).sub he
  simpa only [Function.comp_def, testLower_cast, sub_self] using! ht

lemma testRest_bound {K : ℕ} (hi : D.testIntegral K ≠ ⊤) (j : ℕ) :
    D.testRemainder K (j+1:ℝ) ≤ ENNReal.ofReal (D.testRest K j) := by
  have h := D.testRemainder_le (K:=K) le_rfl j
  rw [testRest, ENNReal.ofReal_sub _ (D.testSum_nn _ _), ENNReal.ofReal_toReal hi]
  exact h

/-- Two indices j,i are encoded in H. We may make H arbitrarily large
while holding the encoded pair fixed. -/
def critIndices (H : ℕ) := Nat.unpair (Nat.unpair H).1

def critCheck (K i : ℕ) :=
  D.lambdaCrit * (D.rankCoeff (K-⌊D.load⌋₊) (1/2) 0 * (2 * D.scaleMean (i+1:ℝ)))

def critMargin (K H : ℕ) : ℝ :=
  let a := critIndices H
  min (1/2 - D.critCheck K a.2) ((H+1:ℝ)/2 - D.invPhi (2*(a.1+1:ℝ)))

def critMeanBound (K i : ℕ) :=
  2 * (D.lambdaCrit * (2 * (D.testIntegral K).toReal +
    D.rankCoeff (K-⌊D.load⌋₊) (1/2) 0 * (i+1:ℝ)))

def critRemainder (K i j : ℕ) :=
  D.lambdaCrit * (6 * D.testRest K j + D.rankCoeff (K-⌊D.load⌋₊) (1/2) 0 *
    (4 * D.scaleMean (j+1:ℝ) * D.critMeanBound K i))

def critWidth (K : ℕ) (δ : ℕ → ℝ) (H n : ℕ) :=
  rankAllowance δ (H+1:ℝ) n + D.critRemainder K (critIndices H).2 (critIndices H).1

variable {K : ℕ} (ha : 0 < D.load) (hm : D.load = (⌊D.load⌋₊:ℝ))
    (hi : D.testIntegral K ≠ ⊤)

include ha hm in
lemma critical_identity (K : ℕ) : D.testIntegral K = D.criticalPower (K-⌊D.load⌋₊) 0 := by
  simp only [testIntegral, if_neg ha.ne', if_pos hm]

include ha in
lemma critCheck_eq (K i : ℕ) :
    D.critCheck K i = D.criticalSlope (K-⌊D.load⌋₊) D.lambdaCrit (D.invPhi (i+1:ℝ)) := by
  have hp := (D.invPhi_strictMono ha) (show (0:ℝ) < i+1 by positivity)
  rw [D.invPhi_zero] at hp
  rw [critCheck, criticalSlope, D.phi_div ha hp, D.phi_invPhi ha]

include ha hi in
lemma critRemainder_nn (i j : ℕ) : 0 ≤ D.critRemainder K i j := by
  have h₁ := D.lambdaCrit_pos ha
  have h₂ := D.testRest_nn hi j
  have h₃ := D.rankCoeff_nn (K-⌊D.load⌋₊) (1/2) 0
  have h₄ := D.scaleMean_pos ha (j+1:ℝ)
  unfold critRemainder critMeanBound
  positivity


include ha hm hi in
lemma critMeanBound_eq (i : ℕ) :
    D.criticalBound (K-⌊D.load⌋₊) D.lambdaCrit (D.invPhi (i+1:ℝ)) =
      ENNReal.ofReal (D.critMeanBound K i) := by
  have hc := D.rankCoeff_nn (K-⌊D.load⌋₊) (1/2) 0
  have hl := D.lambdaCrit_pos ha
  have h₀ : (0:ℝ) ≤ 2 := by norm_num
  rw [criticalBound, D.phi_invPhi ha, ← D.critical_identity ha hm K, critMeanBound,
    ENNReal.ofReal_mul h₀, ENNReal.ofReal_mul hl.le, ENNReal.ofReal_add (show 0 ≤ 2 * (D.testIntegral K).toReal by positivity)
    (by positivity), ENNReal.ofReal_mul h₀, ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal hi,
    ENNReal.ofReal_ofNat]

include ha hm hi in
lemma critService_bound {H : ℝ} (j : ℕ)
    (hH : D.invPhi (2*(j+1:ℝ)) ≤ H/2) :
    D.criticalService (K-⌊D.load⌋₊) H ≤ ENNReal.ofReal (6 * D.testRest K j) := by
  let r := K-⌊D.load⌋₊
  have hx := (D.phi_strictMono ha).monotone hH
  rw [D.phi_invPhi ha] at hx
  have hn := (D.invPhi_strictMono ha).monotone (show (j+1:ℝ) ≤ D.phi (H/2)/2 by linarith)
  have he : D.invPhi (j+1:ℝ) ≤ H/2 :=
    ((D.invPhi_strictMono ha).monotone (by linarith : (j+1:ℝ) ≤ 2*(j+1:ℝ))).trans hH
  have ht := D.testRest_bound hi j
  rw [D.testRemainder_critical ha hm] at ht
  have hh := D.criticalPower_anti ha r
  have h₁ := (D.critical_boundary ha r (H/2)).trans
    (mul_le_mul_right ((hh hn).trans ht) 2)
  have h₂ := (hh he).trans ht
  unfold criticalService
  refine le_trans (mul_le_mul_right (add_le_add h₁ h₂) 2) ?_
  rw [ENNReal.ofReal_mul (show (0:ℝ) ≤ 6 by norm_num), ENNReal.ofReal_ofNat]
  exact le_of_eq (by ring)

include ha hm hi in
lemma critUpper_bound {H : ℝ} (h₀ : 0 < H) (i j : ℕ)
    (hH : D.invPhi (2*(j+1:ℝ)) ≤ H/2) :
    D.criticalUpper (K-⌊D.load⌋₊) D.lambdaCrit
        (D.criticalBound (K-⌊D.load⌋₊) D.lambdaCrit (D.invPhi (i+1:ℝ))) H ≤
      ENNReal.ofReal (D.critRemainder K i j) := by
  have hl := D.lambdaCrit_pos ha
  have h₁ := D.rankCoeff_nn (K-⌊D.load⌋₊) (1/2) 0
  have h₂ := D.testRest_nn hi j
  have h₃ := D.scaleMean_pos ha (j+1:ℝ)
  have h₄ : 0 ≤ D.critMeanBound K i := by unfold critMeanBound; positivity
  have hx := (D.phi_strictMono ha).monotone (hH.trans (show H/2 ≤ H by linarith))
  rw [D.phi_invPhi ha] at hx
  have hy : D.phi H / H ≤ D.scaleMean (j+1:ℝ) := by
    rw [D.phi_div ha h₀]
    exact D.scaleMean_anti (by linarith)
  rw [criticalUpper, D.critMeanBound_eq ha hm hi, critRemainder, ENNReal.ofReal_mul hl.le,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul h₁,
    ENNReal.ofReal_mul (show 0 ≤ 4 * D.scaleMean (j+1:ℝ) by positivity)]
  gcongr
  · exact D.critService_bound ha hm hi j hH


include hi in
lemma critRemainder_limit (i : ℕ) :
    Tendsto (D.critRemainder K i) atTop (𝓝 0) := by
  have hm' := D.scaleMean_limit.comp testHeight_limit
  have hu := ((hm'.const_mul 4).mul_const (D.critMeanBound K i)).const_mul
    (D.rankCoeff (K-⌊D.load⌋₊) (1/2) 0)
  simpa only [Function.comp_def, mul_zero, zero_mul, add_zero] using!
    (((D.testRest_limit hi).const_mul 6).add hu).const_mul D.lambdaCrit

lemma critCheck_limit (K : ℕ) : Tendsto (D.critCheck K) atTop (𝓝 0) := by
  have ht := D.scaleMean_limit.comp testHeight_limit
  simpa only [Function.comp_def, mul_zero] using!
    ((ht.const_mul 2).const_mul (D.rankCoeff (K-⌊D.load⌋₊) (1/2) 0)).const_mul D.lambdaCrit

include hi in
lemma crit_choice {ε : ℝ} (hε : 0 < ε) :
    ∃ H, 0 < D.critMargin K H ∧ D.critRemainder K (critIndices H).2 (critIndices H).1 < ε := by
  obtain ⟨i,h₁⟩ := ((D.critCheck_limit K).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num))).exists
  obtain ⟨j,h₂⟩ := ((D.critRemainder_limit hi i).eventually (gt_mem_nhds hε)).exists
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * D.invPhi (2*(j+1:ℝ)))
  let H := Nat.pair (Nat.pair j i) n
  have he : critIndices H = (j,i) := by simp [critIndices,H]
  have hl : (n:ℝ) ≤ H := Nat.cast_le.mpr (Nat.right_le_pair _ _)
  refine ⟨H, ?_, by rw [he]; exact h₂⟩
  simp only [critMargin, he]
  exact lt_min (sub_pos.mpr h₁) (by linarith)

end Input

namespace Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
variable (M : Model k X) (D : Input) (hs : D.load < capacity k) (ha : 0 < D.load)
  (hm : D.load = (⌊D.load⌋₊:ℝ)) (hi : D.testIntegral (k+1) ≠ ⊤)
  {δ : ℕ → ℝ} (T : TailTable (M.waitTail (M.stationary D)) (D.gridTail k) δ)

include hs ha hm hi in
theorem critical_integer_bound {H : ℕ} (hc : 0 < D.critMargin (k+1) H) :
    M.rankRemainder (M.stationary D) 0 (H+1:ℝ) ≤ ENNReal.ofReal
      (D.critRemainder (k+1) (Input.critIndices H).2 (Input.critIndices H).1) := by
  let l : Fin (k+1) := ⟨⌊D.load⌋₊, Nat.lt_succ_of_le (D.floor_le_index hs)⟩
  have hl : 0 < l.val := (Nat.cast_pos (α:=ℝ)).mp (hm ▸ ha)
  let a := Input.critIndices H
  obtain ⟨ht,hH⟩ := lt_min_iff.mp hc
  have he := sub_pos.mp ht
  rw [D.critCheck_eq ha] at he
  have hp := (D.invPhi_strictMono ha) (show (0:ℝ) < a.2 + 1 by positivity)
  rw [D.invPhi_zero] at hp
  have ht' := M.critical_remainder D hs ha l (D.lambdaCrit_pos ha)
    (M.critical_shift D l hl hm) hp he.le (show (0:ℝ) < H+1 by positivity)
  exact ht'.trans (D.critUpper_bound ha hm hi (by positivity) _ _ (sub_pos.mp hH).le)


include hs ha hm hi T in
theorem criticalReal_enclosure {H : ℕ} (hc : 0 < D.critMargin (k+1) H) (n : ℕ) :
    rankSum (D.gridTail k) (H+1:ℝ) n ≤ (M.meanWait (M.stationary D)).toReal ∧
    (M.meanWait (M.stationary D)).toReal ≤
      rankSum (D.gridTail k) (H+1:ℝ) n + D.critWidth (k+1) δ H n := by
  letI := M.stationary_prob D hs
  have hp : (0:ℝ) ≤ H+1 := by positivity
  obtain ⟨hl, hm', hu⟩ := M.rankSum_bounds _ T hp n
  have hδ : 0 ≤ rankAllowance δ (H+1:ℝ) n := by linarith
  have ht := M.critical_integer_bound D hs ha hm hi hc
  obtain ⟨hb,he⟩ := M.rank_grid_of_remainder _ T hp ht n
  have hr := D.critRemainder_nn ha hi (Input.critIndices H).2 (Input.critIndices H).1
  have hw := (M.meanWait_iff_test D hs).mpr hi
  rw [← ENNReal.ofReal_add hδ hr, ← ENNReal.ofReal_add hl (add_nonneg hδ hr)] at he
  exact ⟨(ENNReal.ofReal_le_iff_le_toReal hw).mp hb,
    (ENNReal.le_ofReal_iff_toReal_le hw (add_nonneg hl (add_nonneg hδ hr))).mp he⟩

omit [MeasurableSingletonClass X] in
include hi T in
theorem criticalReal_small {ε : ℝ} (hε : 0 < ε) :
    ∃ H n : ℕ, 0 < D.critMargin (k+1) H ∧ D.critWidth (k+1) δ H n < ε := by
  obtain ⟨H,h₁,h₂⟩ := D.crit_choice hi (half_pos hε)
  obtain ⟨n,h₃⟩ := ((M.rankAllowance_limit _ T (H+1:ℝ)).eventually
    (gt_mem_nhds (half_pos hε))).exists
  refine ⟨H,n,h₁,?_⟩
  unfold Input.critWidth
  linarith only [h₂,h₃]

end Model
end MGkQueue
