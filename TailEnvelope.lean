module

public import TailRegularity
public import BoundedService

@[expose] public section

/-!
# One finite rational approximation for every waiting threshold

An upper observation u at time x majorizes the entire waiting tail by
u + R max(x-t,0), where R is an upper bound for the arrival rate.
Taking a finite minimum gives a continuous piecewise linear function.
The stored data are simply two rational numbers and a finite list.
-/

open Filter Topology MeasureTheory
namespace MGkQueue.RationalGrid

structure Envelope where
  slope : ℚ
  error : ℚ
  marks : List (ℚ × ℚ)
  deriving Repr, DecidableEq

namespace Envelope

def read (r t : ℚ) : List (ℚ × ℚ) → ℚ
  | [] => 1
  | (x,u) :: L => min (u+r*max (x-t) 0) (read r t L)

noncomputable def value (r : ℚ) (t : ℝ) : List (ℚ × ℚ) → ℝ
  | [] => 1
  | (x,u) :: L => min ((u:ℝ)+r*max ((x:ℝ)-t) 0) (value r t L)

/-- Evaluate a stored table without any service calls. -/
def atRational (E : Envelope) (t : ℚ) : Box :=
  let u := read E.slope t E.marks
  ⟨max 0 (u-E.error), u, true⟩

noncomputable def upper (E : Envelope) (t : ℝ) := value E.slope t E.marks

/-- All nonnegative real arguments are covered by the same table. -/
structure Covers (E : Envelope) (F : ℝ → ℝ) (ε : ℚ) : Prop where
  nonnegative : ∀ t, 0 ≤ t → 0 ≤ F t
  small : 0 < E.error ∧ E.error < ε
  band : ∀ t, 0 ≤ t → F t ≤ E.upper t ∧ E.upper t < F t + E.error

lemma read_cast (r t : ℚ) (L : List (ℚ × ℚ)) :
    (read r t L : ℝ) = value r t L := by
  induction L with
  | nil => simp [read,value]
  | cons a L ih =>
    obtain ⟨x,u⟩ := a
    simp only [read,value,Rat.cast_min,Rat.cast_add,Rat.cast_mul,Rat.cast_max,
      Rat.cast_sub,Rat.cast_zero,ih]

theorem Covers.atRational_spec {E : Envelope} {F : ℝ → ℝ} {ε : ℚ}
    (h : Covers E F ε) (t : ℚ) (ht : 0 ≤ t) :
    Encloses (E.atRational t) (F t) ε := by
  have ht' : 0 ≤ (t:ℝ) := Rat.cast_nonneg.mpr ht
  obtain ⟨hl,hu⟩ := h.band _ ht'
  refine ⟨rfl,?_,?_,?_⟩
  · simp only [atRational,Rat.cast_max,Rat.cast_zero,Rat.cast_sub,read_cast]
    exact max_le (h.nonnegative _ ht') (sub_le_iff_le_add.mpr hu.le)
  · simp only [atRational,read_cast]
    exact hl
  · dsimp only [atRational]
    apply lt_of_le_of_lt (sub_le_sub_left (le_max_right _ _) _)
    linarith only [h.small.2]

lemma value_lower (r : ℚ) (t y : ℝ) (hy : y ≤ 1) (L : List (ℚ × ℚ))
    (h : ∀ x u : ℚ, (x,u) ∈ L → y ≤ (u:ℝ)+r*max ((x:ℝ)-t) 0) :
    y ≤ value r t L := by
  induction L with
  | nil => exact hy
  | cons a L ih =>
    obtain ⟨x,u⟩ := a
    exact le_min (h x u List.mem_cons_self)
      (ih fun i j hij => h i j (List.mem_cons_of_mem _ hij))

lemma value_le (r : ℚ) (t : ℝ) (L : List (ℚ × ℚ)) {x u : ℚ} (h : (x,u) ∈ L) :
    value r t L ≤ (u:ℝ)+r*max ((x:ℝ)-t) 0 := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    obtain ⟨i,j⟩ := a
    rcases List.mem_cons.mp h with he|he
    · cases he; exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih he)


/-- A time can itself be presented by rational intervals. No cell index
has to be decided when the exact time is a breakpoint. -/
def readName (r : ℚ) (t : Name) : List (ℚ × ℚ) → Name
  | [] => fun _ => Box.point 1
  | (x,u) :: L => fun p => min (Box.point u+Box.point r*max (Box.point x-t p) (Box.point 0))
      (readName r t L p)

lemma readName_spec (r : ℚ) {t : Name} {s : ℝ} (ht : Names t s) (L : List (ℚ × ℚ)) :
    Names (readName r t L) (value r s L) := by
  induction L with
  | nil => exact Names.one
  | cons a L ih =>
    obtain ⟨x,u⟩ := a
    exact ((Names.point u).add ((Names.point r).mul
      (((Names.point x).sub ht).maxOf Names.zero))).minOf ih

def CanRead (E : Envelope) (t : Name) (ε : ℚ) : Prop :=
  Service.Refines (readName E.slope t E.marks) (ε-E.error)

def atName (E : Envelope) (t : Name) (ε : ℚ) (h : E.CanRead t ε) : Box :=
  let b := Service.evaluate (readName E.slope t E.marks) (ε-E.error) h
  ⟨max 0 (b.lo-E.error), b.hi, b.ok⟩

theorem Covers.atName_spec {E : Envelope} {F : ℝ → ℝ} {ε : ℚ} (h : Covers E F ε)
    {t : Name} {s : ℝ} (ht : Names t s) (hs : 0 ≤ s) :
    E.CanRead t ε ∧ ∀ hc : E.CanRead t ε, Encloses (E.atName t ε hc) (F s) ε := by
  obtain ⟨hu,hv⟩ := Service.evaluate_spec (readName_spec E.slope ht E.marks)
    (sub_pos.mpr h.small.2)
  refine ⟨hu,fun hc => ?_⟩
  obtain ⟨ho,hl,hr,hw⟩ := hv hc
  obtain ⟨hl',hr'⟩ := h.band s hs
  refine ⟨ho,?_,hl'.trans hr,?_⟩
  · simp only [atName,Rat.cast_max,Rat.cast_zero,Rat.cast_sub]
    exact max_le (h.nonnegative s hs) (sub_le_iff_le_add.mpr (hl.trans hr'.le))
  · dsimp only [atName]
    apply lt_of_le_of_lt (sub_le_sub_left (le_max_right _ _) _)
    linarith only [hw]

end Envelope
end MGkQueue.RationalGrid
