module

public import Boxes

@[expose] public section

/-!
# Bisection with inexact function values

For an antitone real function g with a fixed point c in [0,1], use an
approximation f with absolute error e. A midpoint comparison always
permits discarding one side up to a guard interval of length e.
This even works when the midpoint equals the exact fixed point.
-/

open Filter Topology
namespace MGkQueue.DemoBound
open RationalGrid

def halve (f : ℚ → ℚ) (e : ℚ) (l u : ℚ) : ℚ × ℚ :=
  let m := (l+u)/2
  if f m ≤ m then (l,min u (m+e)) else (max l (m-e),u)

def bisect (f : ℚ → ℚ) (e : ℚ) : ℕ → ℚ × ℚ
  | 0 => (0,1)
  | j+1 =>
    let z := bisect f e j
    halve f e z.1 z.2

section
variable {f : ℚ → ℚ} {e : ℚ} {g : ℝ → ℝ} {c : ℝ}
  (hc : 0 ≤ c) (hu : c ≤ 1) (hm : Antitone g) (hr : g c = c) (he : 0 ≤ e)
  (hf : ∀ q : ℚ, 0 ≤ q → q ≤ 1 → |(f q:ℝ) - g q| ≤ (e:ℝ))

include hm hr he hf in
lemma halve_spec {l u : ℚ} (hl : 0 ≤ l) (hu : u ≤ 1) (h₁ : (l:ℝ) ≤ c) (h₂ : c ≤ (u:ℝ)) :
    let z := halve f e l u
    0 ≤ z.1 ∧ z.2 ≤ 1 ∧ (z.1:ℝ) ≤ c ∧ c ≤ (z.2:ℝ) ∧ z.2-z.1 ≤ (u-l)/2+e := by
  let m := (l+u)/2
  have he' : (0:ℝ) ≤ e := Rat.cast_nonneg.mpr he
  have hlu : l ≤ u := Rat.cast_le.mp (h₁.trans h₂)
  have hlo : 0 ≤ m := by unfold m; linarith
  have hhi : m ≤ 1 := by unfold m; linarith
  have hv := abs_le.mp (hf m hlo hhi)
  dsimp only [halve]
  split
  · rename_i h
    have hh : (f m:ℝ) ≤ m := by exact_mod_cast h
    refine ⟨hl, (min_le_left _ _).trans hu, h₁, ?_, ?_⟩
    · rw [Rat.cast_min,Rat.cast_add]
      refine le_min h₂ ?_
      rcases le_total c (m:ℝ) with h'|h'
      · exact h'.trans (le_add_of_nonneg_right he')
      have hcm := hm h'
      rw [hr] at hcm
      linarith
    · have hmin := min_le_right u (m+e)
      unfold m at *
      linarith only [hmin]
  · rename_i h
    have hh : (m:ℝ) < f m := Rat.cast_lt.mpr (lt_of_not_ge h)
    refine ⟨hl.trans (le_max_left _ _),hu,?_,h₂,?_⟩
    · rw [Rat.cast_max,Rat.cast_sub]
      refine max_le h₁ ?_
      rcases le_total (m:ℝ) c with h'|h'
      · exact (sub_le_self _ he').trans h'
      have hcm := hm h'
      rw [hr] at hcm
      linarith
    · have hmax := le_max_right l (m-e)
      unfold m at *
      linarith

include hc hu hm hr he hf in
theorem bisect_spec (j : ℕ) :
    let z := bisect f e j
    0 ≤ z.1 ∧ z.2 ≤ 1 ∧ (z.1:ℝ) ≤ c ∧ c ≤ (z.2:ℝ) ∧
      z.2-z.1 ≤ (1/2:ℚ)^j+2*e := by
  induction j with
  | zero =>
    simp only [bisect,Rat.cast_zero,Rat.cast_one,pow_zero]
    exact ⟨le_rfl, le_rfl,hc,hu,by linarith⟩
  | succ j ih =>
    obtain ⟨hl,hr',hc',hu',hw⟩ := ih
    obtain ⟨a,b,d,f',z⟩ := halve_spec hm hr he hf hl hr' hc' hu'
    rw [bisect,pow_succ]
    refine ⟨a,b,d,f',z.trans ?_⟩
    linarith only [hw]
end

end MGkQueue.DemoBound
