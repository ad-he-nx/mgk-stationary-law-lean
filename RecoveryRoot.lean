module

public import FiniteMean

@[expose] public section

/-!
# Rational square roots for the converse cutoffs

A square root is enclosed using a single integer square root of the
scaled rational lower or upper endpoint. The loss of precision from
this operation is at most 1/(p+1) at either endpoint.
-/

open Filter Topology
namespace MGkQueue.RationalGrid.Recovery

def rootLower (p : ℕ) (x : ℚ) : ℚ :=
  (Nat.sqrt ⌊max x 0 * (p+1:ℚ)^2⌋₊ : ℚ) / (p+1:ℚ)

lemma rootLower_bounds (p : ℕ) (x : ℚ) :
    (rootLower p x : ℝ) ≤ Real.sqrt (max (x:ℝ) 0) ∧
    Real.sqrt (max (x:ℝ) 0) ≤ (rootLower p x : ℝ) + 1/(p+1:ℝ) := by
  let t := max x 0 * (p+1:ℚ)^2
  have ht : 0 ≤ t := mul_nonneg (le_max_right _ _) (sq_nonneg _)
  let r := Nat.sqrt ⌊t⌋₊
  have hl : (r:ℚ)^2 ≤ t :=
    le_trans (by exact_mod_cast Nat.sqrt_le' ⌊t⌋₊) (Nat.floor_le ht)
  have hu : t ≤ (r+1:ℚ)^2 := by
    refine (Nat.lt_floor_add_one t).le.trans ?_
    exact_mod_cast Nat.lt_succ_sqrt' ⌊t⌋₊
  have hl' : (r:ℝ)^2 ≤ max (x:ℝ) 0 * (p+1:ℝ)^2 := by
    simpa only [t, Rat.cast_pow, Rat.cast_mul, Rat.cast_add, Rat.cast_max, Rat.cast_zero,
      Rat.cast_natCast, Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hl
  have hu' : max (x:ℝ) 0 * (p+1:ℝ)^2 ≤ (r+1:ℝ)^2 := by
    simpa only [t, Rat.cast_pow, Rat.cast_mul, Rat.cast_add, Rat.cast_max, Rat.cast_zero,
      Rat.cast_natCast, Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hu
  change (((r:ℚ)/(p+1:ℚ):ℚ):ℝ) ≤ _ ∧ _ ≤ (((r:ℚ)/(p+1:ℚ):ℚ):ℝ) + _
  push_cast
  constructor
  · rw [Real.le_sqrt (by positivity) (le_max_right _ _), div_pow, div_le_iff₀ (by positivity)]
    exact hl'
  · rw [← add_div, Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (by positivity)]
    exact hu'

def root (u : Name) : Name := fun p =>
  let a := u p
  ⟨rootLower p a.lo, rootLower p a.hi + 1/(p+1:ℚ), a.ok⟩

lemma rootLower_limit {f : ℕ → ℚ} {x : ℝ} (hx : 0 ≤ x)
    (hf : Tendsto (fun p => (f p : ℝ)) atTop (𝓝 x)) :
    Tendsto (fun p => (rootLower p (f p) : ℝ)) atTop (𝓝 (Real.sqrt x)) := by
  have ht := (hf.max (tendsto_const_nhds (x := (0:ℝ)))).sqrt
  rw [max_eq_left hx] at ht
  have hl := ht.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at hl
  exact hl.squeeze ht
    (fun p => sub_le_iff_le_add.mpr (rootLower_bounds p _).2)
    (fun p => (rootLower_bounds p _).1)

theorem root_spec {u : Name} {x : ℝ} (hu : Names u x) (hx : 0 ≤ x) :
    Names (root u) (Real.sqrt x) := by
  refine ⟨?_, hu.ready, rootLower_limit (f := fun p => (u p).lo) hx hu.lower, ?_⟩
  · intro p hp
    obtain ⟨hl,hh⟩ := hu.sound p hp
    have h₁ := (rootLower_bounds p (u p).lo).1.trans (Real.sqrt_le_sqrt (max_le hl hx))
    have h₂ := (Real.sqrt_le_sqrt (hh.trans (le_max_left _ _))).trans
      (rootLower_bounds p (u p).hi).2
    simpa only [root, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using! And.intro h₁ h₂
  · have hh := rootLower_limit (f := fun p => (u p).hi) hx hu.upper
    simpa only [root, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, add_zero]
      using hh.add tendsto_one_div_add_atTop_nhds_zero_nat

end MGkQueue.RationalGrid.Recovery

