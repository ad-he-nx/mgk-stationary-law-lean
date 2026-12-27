module

public import PhysicalCDF

@[expose] public section

/-!
# Every physical input has a rational presentation

Existence of a rational name is a mathematical statement. Supplying
those observations effectively is a separate numerical hypothesis.
No computability assumption limits the laws in the waiting-time theorem.
-/

open Filter Topology MeasureTheory ProbabilityTheory
namespace MGkQueue.RationalGrid
noncomputable section

/-- A canonical mathematical witness. Evaluators work with any valid name. -/
def dyadic (x : ℝ) : Name := fun n =>
  let a : ℤ := ⌊(2:ℝ)^n*x⌋
  ⟨a / (2:ℚ)^n, (a+1) / (2:ℚ)^n, true⟩

lemma dyadic_bounds (x : ℝ) (n : ℕ) :
    x-1/(2:ℝ)^n ≤ (dyadic x n).lo ∧ ((dyadic x n).lo:ℝ) ≤ x ∧
    x ≤ ((dyadic x n).hi:ℝ) ∧ ((dyadic x n).hi:ℝ) ≤ x+1/(2:ℝ)^n := by
  dsimp only [dyadic]
  push_cast
  let d := (2:ℝ)^n
  have hd : 0 < d := by unfold d; positivity
  have hl := Int.floor_le (d*x)
  have hu := Int.lt_floor_add_one (d*x)
  rw [le_div_iff₀' hd, div_le_iff₀' hd, le_div_iff₀' hd, div_le_iff₀' hd, mul_sub,
    mul_add, mul_div_cancel₀ _ hd.ne']
  exact ⟨by linarith only [hu],hl,hu.le,by linarith only [hl]⟩

theorem dyadic_spec (x : ℝ) : Names (dyadic x) x := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).const_div_atTop 1
  have hl := (tendsto_const_nhds (x:=x)).sub h
  have hu := (tendsto_const_nhds (x:=x)).add h
  rw [sub_zero] at hl
  rw [add_zero] at hu
  exact ⟨fun n _ => ⟨(dyadic_bounds x n).2.1,(dyadic_bounds x n).2.2.1⟩,
    .of_forall fun _ => rfl,
    hl.squeeze tendsto_const_nhds (fun i => (dyadic_bounds x i).1)
      (fun i => (dyadic_bounds x i).2.1),
    tendsto_const_nhds.squeeze hu (fun i => (dyadic_bounds x i).2.2.1)
      (fun i => (dyadic_bounds x i).2.2.2)⟩

end

/-- The three physical observations. Rate and first moment are in original
units. The CDF is queried only at nonnegative rational arguments. -/
structure ServiceInput where
  rate : Name
  mean : Name
  distribution : Oracle

namespace ServiceInput
def integrates (s : ServiceInput) : Oracle := fromCDF s.rate s.mean s.distribution

structure Describes (s : ServiceInput) (A : Data) : Prop where
  arrival : Names s.rate A.rate
  firstMoment : Names s.mean (∫ x, x ∂A.G)
  cdf : ∀ t : ℚ, 0 ≤ t → Names (s.distribution t) (ProbabilityTheory.cdf A.G t)

theorem Describes.presents {s : ServiceInput} {A : Data} (h : s.Describes A) :
    Presents s.integrates A.input :=
  fromCDF_spec h.arrival h.firstMoment ((cdfNames_iff A.nonnegative).mpr h.cdf)

theorem exists_for (A : Data) : ∃ s : ServiceInput, s.Describes A :=
  ⟨⟨dyadic A.rate,dyadic (∫ x,x ∂A.G),fun t => dyadic (cdf A.G t)⟩,
    dyadic_spec _,dyadic_spec _,fun _ _ => dyadic_spec _⟩

end ServiceInput
end MGkQueue.RationalGrid
