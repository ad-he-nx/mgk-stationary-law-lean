module

public import LocalContinuity
public import PhysicalCDFQuadrature

@[expose] public section

/-!
# From a finite service CDF mesh to uniform control of integrated tails

On a common physical support [0,M], sample the CDF at the rational
mesh j/n. An error at most 1/(Mn+1) at each node gives a uniform
integrated-tail error at most 5λ/n in normalized units. A single exact
observation G(M)=1 can certify the common support.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace MGkQueue.Information
open RationalGrid

theorem cdf_one_iff (A : Data) (u : ℝ) :
    cdf A.G u = 1 ↔ ∀ᵐ s ∂A.G, s ≤ u := by
  rw [ae_iff]
  change cdf A.G u = 1 ↔ A.G (Iic u)ᶜ = 0
  rw [← measureReal_eq_zero_iff, measureReal_compl measurableSet_Iic, mass_one, ← cdf_eq_real]
  exact ⟨fun h => sub_eq_zero.mpr h.symm,fun h => (sub_eq_zero.mp h).symm⟩

private lemma cdf_nonnegative_service (A : Data) (u : ℝ) :
    A.G.real (Icc 0 u) = cdf A.G u := by
  rw [cdf_eq_real]
  apply measureReal_congr
  filter_upwards [A.nonnegative] with s hs
  exact ⟨fun h => h.2, fun h => ⟨hs,h⟩⟩

/-- Finite precision on the mesh of j/n for 1 ≤ j ≤ q. -/
def CDFMesh (A B : Data) (n q : ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ q →
    |cdf B.G ((i:ℝ)/n) - cdf A.G ((i:ℝ)/n)| ≤ 1 / ((q:ℝ)+1)

variable {A B : Data} {n q j : ℕ}

private lemma mesh_sum {r : ℝ} (hr : 0 < r) (hn : 0 < n)
    (hc : CDFMesh A B n q) (hj : j ≤ q) :
    |PhysicalCDF.lower B.G r (r/n) j - PhysicalCDF.lower A.G r (r/n) j| ≤ r/n := by
  let h := r/n
  have hh : 0 < h := div_pos hr (Nat.cast_pos.mpr hn)
  unfold PhysicalCDF.lower rightSum
  rw [← mul_sub, abs_mul, abs_of_pos hh, ← Finset.sum_sub_distrib]
  refine mul_le_of_le_one_right hh.le ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  refine le_trans (b := ∑ _i ∈ Finset.range j, (1:ℝ) / ((q:ℝ)+1)) (Finset.sum_le_sum ?_) ?_
  · intro i hi
    have hu := hc (i+1) (by omega) ((Finset.mem_range.mp hi).trans_le hj)
    have he : ((i:ℝ)+1) * (r/n) / r = (↑(i+1:ℕ):ℝ)/n := by
      have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
      push_cast
      field_simp
    dsimp only
    rw [he, cdf_nonnegative_service, cdf_nonnegative_service, sub_sub_sub_cancel_left,
      abs_sub_comm]
    exact hu
  · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one_div,div_le_one (by positivity)]
    exact (Nat.cast_le.mpr hj).trans (le_add_of_nonneg_right zero_le_one)

private lemma mesh_cap (hr : B.rate = A.rate) (hn : 0 < n) (hc : CDFMesh A B n q)
    (hj : j ≤ q) :
    let h := A.rate/n
    |PhysicalCDF.target B.G B.rate (j*h) - PhysicalCDF.target A.G A.rate (j*h)| ≤ 2*h := by
  let h := A.rate/n
  have h₀ : 0 < h := div_pos A.positive (Nat.cast_pos.mpr hn)
  have hA := PhysicalCDF.bounds A.nonnegative A.positive h₀.le j
  have hB := PhysicalCDF.bounds B.nonnegative A.positive h₀.le j
  have hu := abs_le.mp (mesh_sum A.positive hn hc hj)
  dsimp only
  rw [hr,abs_le]
  constructor <;> linarith only [hA.1,hA.2,hB.1,hB.2,hu.1,hu.2]

private lemma tail_cap (A : Data) {x : ℝ} (hx : 0 ≤ x) :
    A.input.tail x = A.offered - PhysicalCDF.target A.G A.rate x := A.tail_query hx

/-- The support and all probed CDF arguments are in physical units. The
conclusion controls d uniformly, even between sample points. -/
theorem cdf_mesh_bound (hr : B.rate = A.rate) (hn : 0 < n) {M : ℕ}
    (hA : ∀ᵐ s ∂A.G, s ≤ (M:ℝ)) (hB : ∀ᵐ s ∂B.G, s ≤ (M:ℝ))
    (hc : CDFMesh A B n (M*n)) {x : ℝ} (hx : 0 ≤ x) :
    |B.input.tail x - A.input.tail x| ≤ 5*(A.rate/n) := by
  let h := A.rate/n
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hh : 0 < h := div_pos A.positive hn'
  have he : ((M*n:ℕ):ℝ)*h = A.rate*M := by
    unfold h
    push_cast
    field_simp
  have h₀ : A.input.tail (A.rate*M) = 0 := A.scaled_tail_zero (Nat.cast_nonneg _) le_rfl hA
  have h₁ : B.input.tail (A.rate*M) = 0 := B.scaled_tail_zero (Nat.cast_nonneg _) hr.le hB
  have hm := mesh_cap hr hn hc (le_refl (M*n))
  change |PhysicalCDF.target B.G B.rate (((M*n:ℕ):ℝ)*h) -
      PhysicalCDF.target A.G A.rate (((M*n:ℕ):ℝ)*h)| ≤ 2*h at hm
  rw [he] at hm
  have hu : 0 ≤ A.rate*M := mul_nonneg A.positive.le (Nat.cast_nonneg _)
  rw [tail_cap A hu, sub_eq_zero] at h₀
  rw [tail_cap B hu, sub_eq_zero] at h₁
  rw [← h₀,← h₁,abs_le] at hm
  let i := min ⌊x/h⌋₊ (M*n)
  have hi : i ≤ M*n := min_le_right _ _
  have ht := mesh_cap hr hn hc hi
  have hi' : (i:ℝ)*h ≤ x :=
    (le_div_iff₀ hh).mp ((Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (div_nonneg hx hh.le)))
  have gap (D : Data) (hd : D.input.tail (A.rate*M) = 0) :
      D.input.tail ((i:ℝ)*h) ≤ D.input.tail x + h := by
    rcases le_total ⌊x/h⌋₊ (M*n) with hl|hl
    · have hlt : x < ((i:ℝ)+1)*h := by
        rw [← div_lt_iff₀ hh]
        simpa only [i,min_eq_left hl] using! Nat.lt_floor_add_one (x/h)
      have hg := D.input.rank_tail_shift ((i:ℝ)*h) x
      rw [abs_of_nonpos (sub_nonpos.mpr hi')] at hg
      linarith only [hg,hlt]
    · rw [show i = M*n from min_eq_right hl,he,hd]
      exact add_nonneg (D.input.tail_nn x) hh.le
  have gA := gap A (A.scaled_tail_zero (Nat.cast_nonneg _) le_rfl hA)
  have gB := gap B (B.scaled_tail_zero (Nat.cast_nonneg _) hr.le hB)
  have hAp := A.input.rank_tail_anti hi'
  have hBp := B.input.rank_tail_anti hi'
  have hih : 0 ≤ (i:ℝ)*h := mul_nonneg (Nat.cast_nonneg _) hh.le
  rw [tail_cap A hih] at hAp gA
  rw [tail_cap B hih] at hBp gB
  have ht' := abs_le.mp ht
  change |B.input.tail x - A.input.tail x| ≤ 5*h
  rw [abs_le]
  constructor <;> linarith only [gA,gB,hAp,hBp,ht'.1,ht'.2,hm.1,hm.2]

end MGkQueue.Information
