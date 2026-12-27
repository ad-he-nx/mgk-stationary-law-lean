module

public import MeanCriterion
public import RankSchedule

@[expose] public section

/-!
# Finite quadrature for both scalar service tests

The scalar integrands are nonnegative and nonincreasing. The difference
between upper and lower sums is bounded by the mesh times the height at
the origin. The omitted integral is kept separate even if it is infinite.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace MGkQueue
namespace rightSum

lemma step_bounds {f : ℝ → ℝ} (hf : Antitone f) {x b : ℝ} (hb : 0 ≤ b) :
    ENNReal.ofReal (b * f (x+b)) ≤ (∫⁻ y in Ioc x (x+b), ENNReal.ofReal (f y)) ∧
    (∫⁻ y in Ioc x (x+b), ENNReal.ofReal (f y)) ≤ ENNReal.ofReal (b * f x) := by
  have he (z : ℝ) : ENNReal.ofReal (b*f z) =
      ∫⁻ _ in Ioc x (x+b), ENNReal.ofReal (f z) := by
    rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left, ENNReal.ofReal_mul hb, mul_comm]
  rw [he, he]
  exact ⟨setLIntegral_mono' measurableSet_Ioc fun _ h => ENNReal.ofReal_le_ofReal (hf h.2),
    setLIntegral_mono' measurableSet_Ioc fun _ h => ENNReal.ofReal_le_ofReal (hf h.1.le)⟩

/-- At each step the old endpoint contributes at most one rectangle. -/
theorem antitone_bounds {f : ℝ → ℝ} (hf : Antitone f) (hn : ∀ x, 0 ≤ x → 0 ≤ f x)
    {b : ℝ} (hb : 0 ≤ b) (q : ℕ) :
    ENNReal.ofReal (rightSum f b q) ≤ (∫⁻ x in Ioc 0 (q*b), ENNReal.ofReal (f x)) ∧
    (∫⁻ x in Ioc 0 (q*b), ENNReal.ofReal (f x)) + ENNReal.ofReal (b*f (q*b)) ≤
      ENNReal.ofReal (rightSum f b q) + ENNReal.ofReal (b*f 0) := by
  induction q with
  | zero => simp [rightSum]
  | succ q ih =>
    have hp : (0:ℝ) ≤ q * b := by positivity
    have hu : (q:ℝ)*b ≤ q*b+b := le_add_of_nonneg_right hb
    have he : rightSum f b (q+1) = rightSum f b q + b*f (q*b+b) := by
      rw [rightSum, rightSum, Finset.sum_range_succ, mul_add, add_mul, one_mul]
    have hi : (∫⁻ x in Ioc 0 (q*b+b), ENNReal.ofReal (f x)) =
        (∫⁻ x in Ioc 0 (q*b), ENNReal.ofReal (f x)) +
        (∫⁻ x in Ioc (q*b) (q*b+b), ENNReal.ofReal (f x)) := by
      rw [← Ioc_union_Ioc_eq_Ioc hp hu, lintegral_union measurableSet_Ioc
        (Ioc_disjoint_Ioc_of_le le_rfl)]
    rw [he, Nat.cast_succ, add_mul, one_mul, hi, ENNReal.ofReal_add (nonneg hb hn _)
      (mul_nonneg hb (hn _ (hp.trans hu)))]
    have ht := step_bounds hf (x := q*b) hb
    refine ⟨add_le_add ih.1 ht.1, ?_⟩
    rw [add_right_comm (ENNReal.ofReal (rightSum f b q))]
    exact add_le_add ((add_le_add le_rfl ht.2).trans ih.2) le_rfl

theorem ray_bounds {f : ℝ → ℝ} (hf : Antitone f) (hn : ∀ x, 0 ≤ x → 0 ≤ f x)
    {b : ℝ} (hb : 0 ≤ b) (q : ℕ) :
    ENNReal.ofReal (rightSum f b q) + (∫⁻ x in Ioi (q*b), ENNReal.ofReal (f x)) ≤
      (∫⁻ x in Ioi 0, ENNReal.ofReal (f x)) ∧
    (∫⁻ x in Ioi 0, ENNReal.ofReal (f x)) ≤
      ENNReal.ofReal (rightSum f b q) +
        (ENNReal.ofReal (b*f 0) + ∫⁻ x in Ioi (q*b), ENNReal.ofReal (f x)) := by
  have h := antitone_bounds hf hn hb q
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ q*b by positivity),
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same, ← add_assoc]
  exact ⟨add_le_add h.1 le_rfl, add_le_add (le_self_add.trans h.2) le_rfl⟩

end rightSum
namespace Input
variable (D : Input)

/-- Integrate in ordinary time off the critical line and in the inverse
coordinate on it. The zero-load integral is defined to be zero. -/
def testFunction (K : ℕ) (x : ℝ) :=
  let m := ⌊D.load⌋₊
  let r := K-m
  if D.load = 0 then 0
  else if D.load = (m:ℝ) then D.tail (D.invPhi x)^r
  else D.tail x^r

def testRemainder (K : ℕ) (x : ℝ) :=
  ∫⁻ t in Ioi x, ENNReal.ofReal (D.testFunction K t)

/-- Right-endpoint sum on [0,n+1] with spacing 1/(n+1). -/
def testLower (K n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (rightSum (D.testFunction K) (1/(n+1:ℝ)) ((n+1)^2))

def testMeshError (K n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (1/(n+1:ℝ) * D.testFunction K 0)

lemma testFunction_nn (K : ℕ) (x : ℝ) : 0 ≤ D.testFunction K x := by
  simp only [testFunction]
  split_ifs
  · exact le_rfl
  · exact pow_nonneg (D.rank_tail_nn _) _
  · exact pow_nonneg (D.rank_tail_nn _) _

lemma testFunction_anti (K : ℕ) : Antitone (D.testFunction K) := by
  intro x y h
  simp only [testFunction]
  split_ifs with hz
  · exact le_rfl
  · have ha := lt_of_le_of_ne D.load_nn (Ne.symm hz)
    exact pow_le_pow_left₀ (D.rank_tail_nn _)
      (D.rank_tail_anti ((D.invPhi_strictMono ha).monotone h)) _
  · exact pow_le_pow_left₀ (D.rank_tail_nn _) (D.rank_tail_anti h) _

lemma testRemainder_zero (K : ℕ) : D.testRemainder K 0 = D.testIntegral K := by
  simp only [testRemainder, testFunction, testIntegral]
  split_ifs with hz
  · simp
  · exact (D.criticalPower_zero (lt_of_le_of_ne D.load_nn (Ne.symm hz)) _).symm
  · rfl

theorem test_quadrature (K n : ℕ) :
    D.testLower K n + D.testRemainder K (n+1:ℝ) ≤ D.testIntegral K ∧
    D.testIntegral K ≤ D.testLower K n + (D.testMeshError K n + D.testRemainder K (n+1:ℝ)) := by
  rw [← D.testRemainder_zero]
  have h := rightSum.ray_bounds (D.testFunction_anti K)
    (fun x _ => D.testFunction_nn K x) (show (0:ℝ) ≤ 1/(n+1:ℝ) by positivity) ((n+1)^2)
  rw [show (((n+1)^2:ℕ):ℝ) * (1/(n+1:ℝ)) = n+1 by
    push_cast; field_simp] at h
  exact h

lemma testMeshError_limit (K : ℕ) : Tendsto (D.testMeshError K) atTop (𝓝 0) := by
  simpa only [zero_mul, ENNReal.ofReal_zero] using! ENNReal.tendsto_ofReal
    (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (D.testFunction K 0))


lemma testRemainder_anti (K : ℕ) : Antitone (D.testRemainder K) :=
  fun _ _ h => lintegral_mono_set (Ioi_subset_Ioi h)

lemma testRemainder_vanish {K : ℕ} (hi : D.testIntegral K ≠ ⊤) :
    Tendsto (D.testRemainder K) atTop (𝓝 0) := by
  rw [← D.testRemainder_zero] at hi
  exact rank_tail_vanish (D.testFunction_anti K).measurable.ennreal_ofReal hi

lemma testHeight_limit : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

theorem testLower_limit {K : ℕ} (hi : D.testIntegral K ≠ ⊤) :
    Tendsto (D.testLower K) atTop (𝓝 (D.testIntegral K)) := by
  have he := (D.testMeshError_limit K).add ((D.testRemainder_vanish hi).comp testHeight_limit)
  have hl := ENNReal.Tendsto.sub (tendsto_const_nhds (x := D.testIntegral K)) he (.inl hi)
  rw [add_zero, tsub_zero] at hl
  exact hl.squeeze tendsto_const_nhds
    (fun n => tsub_le_iff_right.mpr (D.test_quadrature K n).2)
    (fun n => le_self_add.trans (D.test_quadrature K n).1)

/-- Conversely, subtracting a finite sum from any certified upper bound
on the full integral gives an upper bound on the omitted part. -/
theorem testRemainder_le {K : ℕ} {u : ℝ≥0∞} (hu : D.testIntegral K ≤ u) (n : ℕ) :
    D.testRemainder K (n+1:ℝ) ≤ u - D.testLower K n :=
  ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top ((D.test_quadrature K n).1.trans hu)

lemma testRemainder_from_upper_limit {K : ℕ} (hi : D.testIntegral K ≠ ⊤)
    {u : ℕ → ℝ≥0∞} (hu : Tendsto u atTop (𝓝 (D.testIntegral K))) :
    Tendsto (fun n => u n - D.testLower K n) atTop (𝓝 0) := by
  simpa only [tsub_self] using! ENNReal.Tendsto.sub hu (D.testLower_limit hi) (.inl hi)

lemma testRemainder_critical {K : ℕ} (ha : 0 < D.load)
    (hm : D.load = (⌊D.load⌋₊:ℝ)) (x : ℝ) :
    D.testRemainder K x = D.criticalPower (K-⌊D.load⌋₊) (D.invPhi x) := by
  simp only [testRemainder, testFunction, if_neg ha.ne', if_pos hm,
    criticalPower, D.phi_invPhi ha]

lemma testRemainder_tail {K : ℕ} (ha : 0 < D.load)
    (hm : D.load ≠ (⌊D.load⌋₊:ℝ)) (x : ℝ) :
    D.testRemainder K x = D.tailPower (K-⌊D.load⌋₊) x := by
  simp only [testRemainder, testFunction, if_neg ha.ne', if_neg hm, tailPower]

end Input
end MGkQueue

