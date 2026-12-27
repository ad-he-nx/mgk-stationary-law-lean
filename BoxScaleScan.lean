module

public import BoxInput

@[expose] public section

/-!
# Intersect certificates at independently converging precision levels

A row can require arbitrarily high precision before it becomes usable.
The valid intervals from rows 0 through p at precision p are intersected.
Every fixed row is therefore eventually included.
-/

open Filter Topology
namespace MGkQueue.RationalGrid
namespace Box

lemma scan_contains {f : ℕ → Box} {x : ℝ}
    (h : ∀ i, (f i).ok = true → ((f i).lo:ℝ) ≤ x ∧ x ≤ ((f i).hi:ℝ))
    (p : ℕ) (hp : (scan f p).ok = true) :
    ((scan f p).lo:ℝ) ≤ x ∧ x ≤ ((scan f p).hi:ℝ) := by
  induction p with
  | zero => exact h 0 hp
  | succ p ih =>
    rw [scan, tighten] at hp ⊢
    split
    · rename_i h₀
      split
      · rename_i h₁
        simp only [Rat.cast_max, Rat.cast_min]
        exact ⟨max_le (ih h₀).1 (h _ h₁).1, le_min (ih h₀).2 (h _ h₁).2⟩
      · exact ih h₀
    · rename_i h₀
      rw [if_neg h₀] at hp
      exact h (p+1) hp

lemma scan_refines {f : ℕ → Box} {i p : ℕ} (hi : i ≤ p) (h : (f i).ok = true) :
    (scan f p).ok = true ∧ (f i).lo ≤ (scan f p).lo ∧ (scan f p).hi ≤ (f i).hi := by
  induction p with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact ⟨h, le_rfl, le_rfl⟩
  | succ p ih =>
    rw [scan, tighten]
    rcases Nat.eq_or_lt_of_le hi with he|hl
    · subst i
      split
      · exact ⟨rfl, le_max_right _ _, min_le_right _ _⟩
      · exact ⟨h, le_rfl, le_rfl⟩
    · obtain ⟨ho,hu,hw⟩ := ih (Nat.le_of_lt_succ hl)
      rw [if_pos ho]
      split
      · exact ⟨rfl, hu.trans (le_max_left _ _), (min_le_left _ _).trans hw⟩
      · exact ⟨ho,hu,hw⟩

end Box

theorem names_scan {f : ℕ → Name} {x : ℝ}
    (hs : ∀ i p, (f i p).ok = true → ((f i p).lo:ℝ) ≤ x ∧ x ≤ ((f i p).hi:ℝ))
    (hl : ∀ a < x, ∃ i, ∀ᶠ p in atTop, (f i p).ok = true ∧ a < ((f i p).lo:ℝ))
    (hu : ∀ a > x, ∃ i, ∀ᶠ p in atTop, (f i p).ok = true ∧ ((f i p).hi:ℝ) < a) :
    Names (fun p => Box.scan (fun i => f i p) p) x := by
  let s (p : ℕ) := Box.scan (fun i => f i p) p
  have ready : ∀ᶠ p in atTop, (s p).ok = true := by
    obtain ⟨i,hi⟩ := hl (x-1) (by linarith)
    filter_upwards [hi, eventually_ge_atTop i] with p hp hp'
    exact (Box.scan_refines (f := fun i => f i p) hp' hp.1).1
  have sound (p : ℕ) := Box.scan_contains (fun i => hs i p) p
  refine ⟨sound, ready, tendsto_order.mpr ⟨?_,?_⟩, tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a ha
    obtain ⟨i,hi⟩ := hl a ha
    filter_upwards [hi, eventually_ge_atTop i] with p hp hp'
    exact hp.2.trans_le (Rat.cast_le.mpr (Box.scan_refines (f := fun i => f i p) hp' hp.1).2.1)
  · intro a ha
    exact ready.mono fun p hp => (sound p hp).1.trans_lt ha
  · intro a ha
    exact ready.mono fun p hp => ha.trans_le (sound p hp).2
  · intro a ha
    obtain ⟨i,hi⟩ := hu a ha
    filter_upwards [hi, eventually_ge_atTop i] with p hp hp'
    exact (Rat.cast_le.mpr (Box.scan_refines (f := fun i => f i p) hp' hp.1).2.2).trans_lt hp.2

end MGkQueue.RationalGrid

