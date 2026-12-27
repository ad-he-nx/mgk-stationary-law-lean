module

public import Atomic

@[expose] public section

/-!
# Checked entry points for finite rational service data

The checks run directly on rationals. A valid input yields a certified
interval. A failing input yields none. In particular an unstable load
never launches the approximation search.
-/

open scoped ENNReal
namespace MGkQueue.Atomic
open RationalGrid

def read? (r : ℚ) (xs : List (ℚ × ℚ)) : Option Atomic :=
  if h : 0 < r ∧ (∀ a ∈ xs, 0 ≤ a.1 ∧ 0 ≤ a.2) ∧ (xs.map Prod.snd).sum = 1 then
    some ⟨r, xs, h.1, h.2.1, h.2.2⟩
  else none

/-- Mean waiting time from the rate, service law, server count and tolerance. -/
def mean? (r : ℚ) (xs : List (ℚ × ℚ)) (K : ℕ) (ε : ℚ) : Option Box := do
  let A ← read? r xs
  if h : A.load < (K:ℚ) ∧ 0 < ε then some (A.evaluate K ε h.1 h.2)
  else none

/-- Strict waiting tail from the rate, service law, server count, time
threshold and tolerance. The optional n sets the depth of the fast bound. -/
def probability? (r : ℚ) (xs : List (ℚ × ℚ)) (K : ℕ) (t ε : ℚ) (n : ℕ := 0) : Option Box := do
  let A ← read? r xs
  if h : 2 ≤ K ∧ A.load < (K:ℚ) ∧ 0 ≤ t ∧ 0 < ε then
    some (A.probability K t ε h.1 h.2.1 h.2.2.1 h.2.2.2 n)
  else none

variable {r ε t : ℚ} {xs : List (ℚ × ℚ)} {K n : ℕ} {b : Box} {A : Atomic}

lemma read?_ok (A : Atomic) : read? A.rate A.atoms = some A := by
  rw [read?, dif_pos ⟨A.positive,A.valid,A.total⟩]

lemma read?_iff : read? r xs = some A ↔ A.rate = r ∧ A.atoms = xs := by
  constructor
  · intro h
    unfold read? at h
    split at h
    · cases h; exact ⟨rfl,rfl⟩
    · cases h
  · rintro ⟨rfl,rfl⟩
    exact read?_ok A

theorem mean?_ok (hs : A.load < (K:ℚ)) (he : 0 < ε) :
    mean? A.rate A.atoms K ε = some (A.evaluate K ε hs he) := by
  simp only [mean?, read?_ok, Option.bind_some, Option.bind_eq_bind,
    dif_pos (And.intro hs he)]

theorem probability?_ok (hK : 2 ≤ K) (hs : A.load < (K:ℚ)) (ht : 0 ≤ t) (he : 0 < ε)
    (n : ℕ := 0) :
    probability? A.rate A.atoms K t ε n = some (A.probability K t ε hK hs ht he n) := by
  simp only [probability?, read?_ok, Option.bind_some, Option.bind_eq_bind,
    dif_pos (And.intro hK (And.intro hs (And.intro ht he)))]

theorem mean?_spec (h : mean? r xs K ε = some b) :
    ∃ A : Atomic, A.rate = r ∧ A.atoms = xs ∧ A.load < (K:ℚ) ∧ 0 < ε ∧
      A.data.expectedWait (A.data.stationaryFCFS K) ≠ ⊤ ∧
      Encloses b (A.data.expectedWait (A.data.stationaryFCFS K)).toReal ε := by
  obtain ⟨A,ha,hb⟩ := Option.bind_eq_some_iff.mp h
  split at hb
  · rename_i hv
    cases hb
    exact ⟨A,(read?_iff.mp ha).1,(read?_iff.mp ha).2,hv.1,hv.2,
      (A.mean_spec hv.1).1,A.evaluate_spec hv.1 hv.2⟩
  · cases hb

theorem probability?_spec (h : probability? r xs K t ε n = some b) :
    ∃ A : Atomic, A.rate = r ∧ A.atoms = xs ∧ 2 ≤ K ∧ A.load < (K:ℚ) ∧
      0 ≤ t ∧ 0 < ε ∧ Encloses b (A.data.strictTail K t) ε := by
  obtain ⟨A,ha,hb⟩ := Option.bind_eq_some_iff.mp h
  split at hb
  · rename_i hv
    cases hb
    exact ⟨A,(read?_iff.mp ha).1,(read?_iff.mp ha).2,hv.1,hv.2.1,hv.2.2.1,hv.2.2.2,
      A.probability_spec hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 n⟩
  · cases hb

end MGkQueue.Atomic
