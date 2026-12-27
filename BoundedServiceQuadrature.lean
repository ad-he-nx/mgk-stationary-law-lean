module

public import Recovery

@[expose] public section

/-!
# Rational quadrature with an effective tail bound

A rational cutoff and an upper bound on the integral beyond it are
supplied at each stage. The bound may tend to zero arbitrarily slowly.
In particular a fixed support endpoint gives the constant bound zero.
The number of rectangles is chosen so that the width of one panel
is at most 1/(n+1), even for a rapidly growing cutoff.
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal
namespace MGkQueue.RationalGrid

structure TailControl where
  cutoff : ℕ → ℚ
  error : ℕ → ℚ

namespace TailControl

structure Valid (C : TailControl) (f : ℝ → ℝ) : Prop where
  height : ∀ n, 0 ≤ C.cutoff n
  nonnegative : ∀ n, 0 ≤ C.error n
  covers : ∀ n, (∫⁻ x in Ioi (C.cutoff n : ℝ), ENNReal.ofReal (f x)) ≤ ENNReal.ofReal (C.error n)
  vanishes : Tendsto (fun n => (C.error n : ℝ)) atTop (𝓝 0)

/-- Panels are plentiful enough even if a given cutoff grows faster
than the stage number. -/
def panels (C : TailControl) (n : ℕ) := (n+1)*(⌊C.cutoff n⌋₊+1)

def mesh (C : TailControl) (n : ℕ) : ℚ := C.cutoff n / C.panels n

def row (C : TailControl) (g : Oracle) (n : ℕ) : Name := fun p =>
  let a := Mean.right g (C.mesh n) (C.panels n) p
  let e := Box.point (C.mesh n) * g 0 p + Box.point (C.error n)
  ⟨a.lo, a.hi + e.hi, a.ok && e.ok⟩

/-- Rational name obtained by intersecting the valid stages through p. -/
def integrate (C : TailControl) (g : Oracle) : Name := fun p =>
  Box.scan (fun n => C.row g n p) p

noncomputable section

def area (f : ℝ → ℝ) := ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (f x)

def lower (C : TailControl) (f : ℝ → ℝ) (n : ℕ) :=
  rightSum f (C.mesh n) (C.panels n)

def allowance (C : TailControl) (f : ℝ → ℝ) (n : ℕ) :=
  (C.mesh n : ℝ)*f 0 + C.error n

lemma panels_pos (C : TailControl) (n : ℕ) : 0 < C.panels n := by
  unfold panels
  positivity

lemma endpoint (C : TailControl) (n : ℕ) :
    (C.panels n:ℝ) * (C.mesh n:ℝ) = (C.cutoff n:ℝ) := by
  rw [mesh, Rat.cast_div, Rat.cast_natCast, mul_div_cancel₀ _ (Nat.cast_pos.mpr
    (C.panels_pos n)).ne']

lemma mesh_le (C : TailControl) (n : ℕ) : (C.mesh n:ℝ) ≤ 1/(n+1:ℝ) := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (C.panels_pos n)
  rw [mesh, Rat.cast_div, Rat.cast_natCast, div_le_div_iff₀ hp (by positivity), one_mul, panels]
  push_cast
  have h : (C.cutoff n:ℝ) ≤ (⌊C.cutoff n⌋₊:ℝ) + 1 := by
    exact_mod_cast (Nat.lt_floor_add_one (C.cutoff n)).le
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

variable {C : TailControl} {f : ℝ → ℝ} (hc : C.Valid f)
include hc

lemma mesh_nn (n : ℕ) : 0 ≤ C.mesh n :=
  div_nonneg (hc.height n) (Nat.cast_nonneg _)

lemma allowance_limit : Tendsto (C.allowance f) atTop (𝓝 0) := by
  have hm : Tendsto (fun n => (C.mesh n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n => Rat.cast_nonneg.mpr (mesh_nn hc n)) C.mesh_le
  simpa only [zero_mul, add_zero] using! (hm.mul_const (f 0)).add hc.vanishes

variable (ha : Antitone f) (hn : ∀ x, 0 ≤ x → 0 ≤ f x)
include ha hn

lemma bounds (n : ℕ) :
    ENNReal.ofReal (C.lower f n) ≤ area f ∧
    area f ≤ ENNReal.ofReal (C.lower f n) + ENNReal.ofReal (C.allowance f n) := by
  have hp := Rat.cast_nonneg (K := ℝ) |>.mpr (mesh_nn hc n)
  obtain ⟨hl,hu⟩ := rightSum.ray_bounds ha hn hp (C.panels n)
  rw [C.endpoint] at hu
  rw [allowance, ENNReal.ofReal_add (mul_nonneg hp (hn _ le_rfl))
    (Rat.cast_nonneg.mpr (hc.nonnegative n))]
  exact ⟨le_self_add.trans hl, hu.trans (add_le_add le_rfl (add_le_add le_rfl (hc.covers n)))⟩

lemma finite : area f ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
    (bounds hc ha hn 0).2

lemma real_bounds (n : ℕ) : C.lower f n ≤ (area f).toReal ∧
    (area f).toReal ≤ C.lower f n + C.allowance f n := by
  obtain ⟨hl,hu⟩ := bounds hc ha hn n
  have hp := Rat.cast_nonneg (K := ℝ) |>.mpr (mesh_nn hc n)
  have hl' : 0 ≤ C.lower f n := rightSum.nonneg hp hn _
  have he : 0 ≤ C.allowance f n := add_nonneg (mul_nonneg hp (hn _ le_rfl))
    (Rat.cast_nonneg.mpr (hc.nonnegative n))
  have hl₀ := ENNReal.toReal_mono (finite hc ha hn) hl
  rw [ENNReal.toReal_ofReal hl'] at hl₀
  rw [← ENNReal.ofReal_add hl' he] at hu
  exact ⟨hl₀, ENNReal.toReal_le_of_le_ofReal (add_nonneg hl' he) hu⟩

lemma lower_limit : Tendsto (C.lower f) atTop (𝓝 (area f).toReal) := by
  have h := (tendsto_const_nhds (x := (area f).toReal)).sub (allowance_limit hc)
  rw [sub_zero] at h
  exact h.squeeze tendsto_const_nhds
    (fun n => sub_le_iff_le_add.mpr (real_bounds hc ha hn n).2)
    (fun n => (real_bounds hc ha hn n).1)


variable {g : Oracle} (hg : ∀ q : ℚ, 0 ≤ q → Names (g q) (f q))
include hg

theorem integrate_spec : Names (C.integrate g) (area f).toReal := by
  let L (n : ℕ) := Mean.right g (C.mesh n) (C.panels n)
  let E (n : ℕ) (p : ℕ) := Box.point (C.mesh n) * g 0 p + Box.point (C.error n)
  have hl (n : ℕ) : Names (L n) (C.lower f n) :=
    Mean.right_spec (mesh_nn hc n) hg (C.panels n)
  have h₀ := hg 0 le_rfl
  rw [Rat.cast_zero] at h₀
  have he (n : ℕ) : Names (E n) (C.allowance f n) :=
    ((Names.point (C.mesh n)).mul h₀).add (Names.point (C.error n))
  have hr (n : ℕ) : ∀ᶠ p in atTop, (C.row g n p).ok = true :=
    ((hl n).ready.and (he n).ready).mono fun _ h => (Bool.and_eq_true _ _).mpr h
  apply names_scan (f := C.row g)
  · intro n p hp
    obtain ⟨hl',he'⟩ := (Bool.and_eq_true _ _).mp hp
    obtain ⟨h₁,h₂⟩ := (hl n).sound p hl'
    have h₃ := ((he n).sound p he').2
    have hu := real_bounds hc ha hn n
    simp only [row, Rat.cast_add]
    exact ⟨h₁.trans hu.1, hu.2.trans (add_le_add h₂ h₃)⟩
  · intro a hu
    obtain ⟨n,hn'⟩ := ((lower_limit hc ha hn).eventually (lt_mem_nhds hu)).exists
    exact ⟨n, (hr n).and ((hl n).lower.eventually (lt_mem_nhds hn'))⟩
  · intro b hu
    have ht := (lower_limit hc ha hn).add (allowance_limit hc)
    rw [add_zero] at ht
    obtain ⟨n,hn'⟩ := (ht.eventually (gt_mem_nhds hu)).exists
    refine ⟨n, ?_⟩
    filter_upwards [hr n, ((hl n).upper.add (he n).upper).eventually (gt_mem_nhds hn')]
      with p hp hp'
    refine ⟨hp, ?_⟩
    simp only [row, Rat.cast_add]
    exact hp'

end
end TailControl
end MGkQueue.RationalGrid

