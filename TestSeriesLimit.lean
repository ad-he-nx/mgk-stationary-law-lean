module

public import ConverseQuadrature

@[expose] public section

/-!
# Convergence of the finite service integrals, including infinity

For the interval (0,n+1] the difference between the integral and its
right sum is bounded by the mesh times the height at zero. Subtract
this vanishing error from the expanding finite-interval integrals.
This avoids any assumption on the integral over the full ray.
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace MGkQueue.Input
variable (D : Input)

def testPrefix (K n : ℕ) : ℝ≥0∞ :=
  ∫⁻ x in Ioc (0:ℝ) (n+1:ℝ), ENNReal.ofReal (D.testFunction K x)

lemma testPrefix_bounds (K n : ℕ) :
    D.testLower K n ≤ D.testPrefix K n ∧
    D.testPrefix K n ≤ D.testLower K n + D.testMeshError K n := by
  have he := rightSum.antitone_bounds (D.testFunction_anti K)
    (fun x _ => D.testFunction_nn K x) (show (0:ℝ) ≤ 1/(n+1:ℝ) by positivity) ((n+1)^2)
  rw [show (((n+1)^2:ℕ):ℝ) * (1/(n+1:ℝ)) = n+1 by push_cast; field_simp] at he
  exact ⟨he.1, le_self_add.trans he.2⟩

lemma testPrefix_limit (K : ℕ) :
    Tendsto (D.testPrefix K) atTop (𝓝 (D.testIntegral K)) := by
  have hm : Monotone (fun n : ℕ => Ioc (0:ℝ) (n+1:ℝ)) :=
    fun _ _ h => Ioc_subset_Ioc_right (add_le_add (Nat.cast_le.mpr h) le_rfl)
  have he : Ioi (0:ℝ) = ⋃ n : ℕ, Ioc 0 (n+1:ℝ) := by
    ext x
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    constructor
    · intro h
      obtain ⟨n,hn⟩ := exists_nat_gt x
      exact ⟨n,h,hn.le.trans (le_add_of_nonneg_right zero_le_one)⟩
    · exact fun ⟨_,h,_⟩ => h
  rw [← D.testRemainder_zero, testRemainder, he,
    setLIntegral_iUnion_of_directed]
  exact tendsto_atTop_iSup (fun _ _ h => lintegral_mono_set (hm h))
  exact hm.directed_le

/-- No finiteness hypothesis is required. -/
theorem testLower_extended (K : ℕ) :
    Tendsto (D.testLower K) atTop (𝓝 (D.testIntegral K)) := by
  have hu := D.testPrefix_limit K
  have hl := ENNReal.Tendsto.sub hu (D.testMeshError_limit K) (.inr ENNReal.zero_ne_top)
  rw [tsub_zero] at hl
  exact hl.squeeze hu (fun n => tsub_le_iff_right.mpr (D.testPrefix_bounds K n).2)
    (fun n => (D.testPrefix_bounds K n).1)

end MGkQueue.Input
