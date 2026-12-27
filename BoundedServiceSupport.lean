module

public import BoundedServiceTest

@[expose] public section

/-!
# Explicit support cutoffs in the scalar test coordinate

If d(R)=0, the noninteger integrand vanishes beyond R. At positive
integer load the critical scale satisfies φ(R) ≤ aR < KR when R>0.
Thus the common cutoff KR works independently of the load case.
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal
namespace MGkQueue
namespace Input
variable (D : Input)

lemma tail_zero_of_support {R : ℝ} (h : ∀ᵐ y ∂D.G, size y ≤ R) : D.tail R = 0 := by
  unfold tail
  refine (integral_congr_ae (g := fun _ => 0) ?_).trans (integral_zero _ _)
  filter_upwards [h] with y hy
  exact max_eq_right (sub_nonpos.mpr hy)

lemma tail_zero_above {R x : ℝ} (hR : D.tail R = 0) (hx : R ≤ x) : D.tail x = 0 :=
  le_antisymm ((D.rank_tail_anti hx).trans hR.le) (D.rank_tail_nn _)

theorem testFunction_zero_above {K : ℕ} (hK : 0 < K) (hs : D.load < (K:ℝ))
    {R x : ℝ} (hR : 0 ≤ R) (hu : D.tail R = 0) (hx : K*R ≤ x) :
    D.testFunction K x = 0 := by
  have hm := (Nat.floor_lt D.load_nn).mpr hs
  have hr : K-⌊D.load⌋₊ ≠ 0 := by omega
  simp only [testFunction]
  split_ifs with hz
  · rfl
  · have ha := lt_of_le_of_ne D.load_nn (Ne.symm hz)
    have hφ := (D.phi_le ha hR).trans ((mul_le_mul_of_nonneg_right hs.le hR).trans hx)
    have he := (D.invPhi_strictMono ha).monotone hφ
    rw [D.invPhi_phi ha] at he
    rw [D.tail_zero_above hu he, zero_pow hr]
  · have he : R ≤ x :=
      (le_mul_of_one_le_left hR (by exact_mod_cast hK : 1 ≤ (K:ℝ))).trans hx
    rw [D.tail_zero_above hu he, zero_pow hr]

end Input

namespace Data
variable (A : Data)

/-- A certified upper bound on the arrival rate converts a physical
support bound into a zero of the normalized stop-loss transform. -/
theorem scaled_tail_zero {R u : ℝ} (hR : 0 ≤ R) (hu : A.rate ≤ u)
    (hb : ∀ᵐ s ∂A.G, s ≤ R) : A.input.tail (u*R) = 0 := by
  change (∫ y, excess (u*R) (size y) ∂A.G.map A.scale) = 0
  have hm : Measurable (fun y => excess (u*R) (size y)) := by unfold size excess; fun_prop
  rw [integral_map A.scale_meas.aemeasurable hm.aestronglyMeasurable]
  refine (integral_congr_ae (g := fun _ => 0) ?_).trans (integral_zero _ _)
  filter_upwards [hb,A.scale_ae] with s h he
  change size (A.scale s) = A.rate * s at he
  have hle := (mul_le_mul_of_nonneg_left h A.positive.le).trans (mul_le_mul_of_nonneg_right hu hR)
  rw [excess, he, max_eq_right (sub_nonpos.mpr hle)]

end Data
namespace RationalGrid

def TailControl.support (R : ℚ) : TailControl := ⟨fun _ => R, fun _ => 0⟩

theorem TailControl.support_spec {R : ℚ} (hR : 0 ≤ R) {f : ℝ → ℝ}
    (hu : ∀ x : ℝ, (R:ℝ) ≤ x → f x = 0) : (support R).Valid f := by
  refine ⟨fun _ => hR, fun _ => le_rfl, ?_, ?_⟩
  · intro n
    simp only [support, Rat.cast_zero, ENNReal.ofReal_zero]
    refine le_trans (setLIntegral_mono' (g := fun _ => 0) measurableSet_Ioi ?_) ?_
    · intro x hx
      rw [hu x (le_of_lt hx), ENNReal.ofReal_zero]
    · rw [lintegral_zero]
  · simp only [support, Rat.cast_zero]
    exact tendsto_const_nhds

variable {D : Input} {d : Oracle} {K : ℕ} {R : ℚ} {c : Mean.LoadCase}

lemma boundedControl (hK : 0 < K) (hs : D.load < (K:ℝ))
    (hR : 0 ≤ R) (hu : D.tail R = 0) :
    (TailControl.support (K*R)).Valid (D.testFunction K) := by
  refine TailControl.support_spec (by positivity) fun x hx => ?_
  rw [Rat.cast_mul, Rat.cast_natCast] at hx
  exact D.testFunction_zero_above hK hs (Rat.cast_nonneg.mpr hR) hu hx

/-- Name of the scalar service integral using a support bound R for
the normalized service Y = λS and integrated-tail queries only. -/
def boundedIntegral (c : Mean.LoadCase) (d : Oracle) (K : ℕ) (R : ℚ) : Name :=
  controlledIntegral c d K (TailControl.support (K*R))

theorem boundedIntegral_spec (hK : 0 < K) (hs : D.load < (K:ℝ)) (hd : Presents d D)
    (hc : c.matchesLoad D.load) (hR : 0 ≤ R) (hu : D.tail R = 0) :
    D.testIntegral K ≠ ⊤ ∧ Names (boundedIntegral c d K R) (D.testIntegral K).toReal :=
  controlledIntegral_spec hK hd hc (boundedControl hK hs hR hu)

end RationalGrid
end MGkQueue

