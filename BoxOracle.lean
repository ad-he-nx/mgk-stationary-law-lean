module

public import BoxExp

@[expose] public section

/-! The numerical input to the rational evaluator. Only integrated tails
at nonnegative rational arguments are requested. -/

namespace MGkQueue.RationalGrid

abbrev Oracle := ℚ → Name

def Presents (d : Oracle) (D : Input) : Prop :=
  ∀ x : ℚ, 0 ≤ x → Names (d x) (D.tail x)

end MGkQueue.RationalGrid
