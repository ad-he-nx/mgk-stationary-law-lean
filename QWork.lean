module

public import Grid

@[expose] public section

/-!
# Executable rational workload states

The states use k+1 ordered nonnegative rational workloads. An array
stores each updated tuple so that later steps need no earlier states.
The lift agrees exactly with the real Kiefer–Wolfowitz recursion,
including at ties and for marks of either sign.
-/

namespace MGkQueue.RationalGrid

abbrev QWork (k : ℕ) :=
  {v : Fin (k+1) → ℚ // Monotone v ∧ ∀ i, 0 ≤ v i}

variable {k : ℕ}

/-- Rational zero state. -/
def start (k : ℕ) : QWork k := ⟨fun _ => 0, monotone_const, fun _ => le_rfl⟩

def store (v : QWork k) : QWork k :=
  let a := Array.ofFn v.val
  let f := fun i : Fin (k+1) => a[i.val]'(by simpa only [a, Array.size_ofFn] using i.isLt)
  have he : f = v.val := by
    funext i
    exact Array.getElem_ofFn (by simpa only [Array.size_ofFn] using i.isLt)
  ⟨f, he.symm ▸ v.property⟩

private lemma store_eq (v : QWork k) : store v = v := by
  apply Subtype.ext
  funext i
  exact Array.getElem_ofFn (by simpa only [Array.size_ofFn] using i.isLt)

def insertAtFirst (v : QWork k) (s : ℚ) (i : Fin (k+1)) :=
  v.val i + if i = 0 then max s 0 else 0

/-- Add service at the minimum, drain for the gap and sort. -/
def move (v : QWork k) (s t : ℚ) : QWork k :=
  let u := fun i => max (insertAtFirst v s i - max t 0) 0
  store ⟨u ∘ Tuple.sort u, Tuple.monotone_sort u, fun _ => le_max_right _ _⟩

/-- Minimum just after the arrival and before the gap. -/
def bottom (v : QWork k) (s : ℚ) : ℚ :=
  let f := insertAtFirst v s
  f (Tuple.sort f 0)

noncomputable def lift (v : QWork k) : Work k :=
  ⟨fun i => (v.val i : ℝ), Rat.cast_mono.comp v.property.1,
    fun i => Rat.cast_nonneg.mpr (v.property.2 i)⟩

lemma lift_start (k : ℕ) : lift (start k) = idle k := by
  apply Subtype.ext
  funext i
  exact Rat.cast_zero

private lemma lift_sort (f : Fin (k+1) → ℚ) :
    (fun i => (f (Tuple.sort f i) : ℝ)) = ranked (fun i => (f i : ℝ)) :=
  (Tuple.comp_sort_eq_comp_iff_monotone (f := fun i => (f i : ℝ))
    (σ := Tuple.sort f)).mpr (Rat.cast_mono.comp (Tuple.monotone_sort f))

private lemma lift_insert (v : QWork k) (s : ℚ) (i : Fin (k+1)) :
    (insertAtFirst v s i : ℝ) = post (lift v) s i := by
  unfold insertAtFirst post size lift
  split <;> simp

lemma lift_move (v : QWork k) (s t : ℚ) :
    lift (move v s t) = kw (lift v) ((s:ℝ),(t:ℝ)) := by
  unfold move
  dsimp only
  rw [store_eq]
  apply Subtype.ext
  refine (lift_sort (fun i => max (insertAtFirst v s i - max t 0) 0)).trans ?_
  simp only [Rat.cast_max, Rat.cast_sub, Rat.cast_zero, lift_insert]
  rfl

lemma lift_bottom (v : QWork k) (s : ℚ) :
    (bottom v s : ℝ) = Grid.bottom (lift v) (s:ℝ) := by
  refine (congrFun (lift_sort (insertAtFirst v s)) 0).trans ?_
  simp only [lift_insert]
  rfl

end MGkQueue.RationalGrid
