module

public import MGkQueue

@[expose] public section

/-!
Executable interval arithmetic. A false validity flag instructs the caller
to refine the input precision, e.g. if a denominator is not separated from
zero. Both endpoints converge, and every valid output encloses its target.
-/

open Filter Topology
namespace MGkQueue.RationalGrid

structure Box where
  lo : ℚ
  hi : ℚ
  ok : Bool := true
  deriving Repr, DecidableEq

/-- At precision p a name supplies a rational enclosure, or requests refinement. -/
abbrev Name := ℕ → Box

structure Names (b : Name) (x : ℝ) : Prop where
  sound : ∀ p, (b p).ok = true → ((b p).lo:ℝ) ≤ x ∧ x ≤ ((b p).hi:ℝ)
  ready : ∀ᶠ p in atTop, (b p).ok = true
  lower : Tendsto (fun p => ((b p).lo:ℝ)) atTop (𝓝 x)
  upper : Tendsto (fun p => ((b p).hi:ℝ)) atTop (𝓝 x)

namespace Box

def point (x : ℚ) : Box := ⟨x, x, true⟩
def plus (a b : Box) : Box := ⟨a.lo+b.lo, a.hi+b.hi, a.ok && b.ok⟩
def neg (a : Box) : Box := ⟨-a.hi, -a.lo, a.ok⟩
def times (a b : Box) : Box :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi)), a.ok && b.ok⟩
def lowerOf (a b : Box) : Box := ⟨min a.lo b.lo, min a.hi b.hi, a.ok && b.ok⟩
def upperOf (a b : Box) : Box := ⟨max a.lo b.lo, max a.hi b.hi, a.ok && b.ok⟩
def recip (a : Box) : Box := ⟨a.hi⁻¹, a.lo⁻¹, a.ok && decide (0 < a.lo)⟩

instance : Add Box := ⟨plus⟩
instance : Neg Box := ⟨neg⟩
instance : Mul Box := ⟨times⟩
instance : Sub Box := ⟨fun a b => a + -b⟩
instance : Div Box := ⟨fun a b => a * b.recip⟩
instance : Min Box := ⟨lowerOf⟩
instance : Max Box := ⟨upperOf⟩

def power (a : Box) : ℕ → Box
  | 0 => point 1
  | n+1 => power a n * a

/-- An executable prefix sum, also used to branch over grid nodes. -/
def sum (f : ℕ → Box) : ℕ → Box
  | 0 => point 0
  | n+1 => sum f n + f n

end Box

namespace Names
variable {a b : Name} {x y : ℝ}

theorem point (q : ℚ) : Names (fun _ => Box.point q) (q:ℝ) :=
  ⟨fun _ _ => ⟨le_rfl, le_rfl⟩, Eventually.of_forall fun _ => rfl,
    tendsto_const_nhds, tendsto_const_nhds⟩

theorem zero : Names (fun _ => Box.point 0) 0 := by simpa using! point 0
theorem one : Names (fun _ => Box.point 1) 1 := by simpa using! point 1
theorem nat (n : ℕ) : Names (fun _ => Box.point n) (n:ℝ) := by simpa using! point n

theorem add (ha : Names a x) (hb : Names b y) :
    Names (fun p => a p + b p) (x+y) where
  sound p h := by
    obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp h
    change ((a p).lo+(b p).lo : ℚ) ≤ (x+y:ℝ) ∧ (x+y:ℝ) ≤ ((a p).hi+(b p).hi : ℚ)
    push_cast
    exact ⟨add_le_add (ha.sound p u).1 (hb.sound p v).1,
      add_le_add (ha.sound p u).2 (hb.sound p v).2⟩
  ready := (ha.ready.and hb.ready).mono fun _ h => Bool.and_eq_true _ _ |>.mpr h
  lower := by
    change Tendsto (fun p => (((a p).lo + (b p).lo : ℚ) : ℝ)) atTop _
    push_cast
    exact ha.lower.add hb.lower
  upper := by
    change Tendsto (fun p => (((a p).hi + (b p).hi : ℚ) : ℝ)) atTop _
    push_cast
    exact ha.upper.add hb.upper

theorem neg (ha : Names a x) : Names (fun p => -a p) (-x) where
  sound p h := by
    obtain ⟨l,u⟩ := ha.sound p h
    change ((-(a p).hi : ℚ) : ℝ) ≤ _ ∧ _ ≤ ((-(a p).lo : ℚ) : ℝ)
    push_cast
    exact ⟨neg_le_neg u, neg_le_neg l⟩
  ready := ha.ready
  lower := by
    change Tendsto (fun p => ((-(a p).hi : ℚ) : ℝ)) atTop _
    push_cast
    exact ha.upper.neg
  upper := by
    change Tendsto (fun p => ((-(a p).lo : ℚ) : ℝ)) atTop _
    push_cast
    exact ha.lower.neg

theorem sub (ha : Names a x) (hb : Names b y) :
    Names (fun p => a p - b p) (x-y) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg


theorem minOf (ha : Names a x) (hb : Names b y) :
    Names (fun p => min (a p) (b p)) (min x y) where
  sound p h := by
    obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp h
    change ((min (a p).lo (b p).lo : ℚ) : ℝ) ≤ _ ∧ _ ≤ ((min (a p).hi (b p).hi : ℚ) : ℝ)
    push_cast
    exact ⟨min_le_min (ha.sound p u).1 (hb.sound p v).1,
      min_le_min (ha.sound p u).2 (hb.sound p v).2⟩
  ready := (ha.ready.and hb.ready).mono fun _ h => Bool.and_eq_true _ _ |>.mpr h
  lower := by
    change Tendsto (fun p => ((min (a p).lo (b p).lo : ℚ) : ℝ)) atTop _
    push_cast
    exact ha.lower.min hb.lower
  upper := by
    change Tendsto (fun p => ((min (a p).hi (b p).hi : ℚ) : ℝ)) atTop _
    push_cast
    exact ha.upper.min hb.upper

theorem maxOf (ha : Names a x) (hb : Names b y) :
    Names (fun p => max (a p) (b p)) (max x y) where
  sound p h := by
    obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp h
    change ((max (a p).lo (b p).lo : ℚ) : ℝ) ≤ _ ∧ _ ≤ ((max (a p).hi (b p).hi : ℚ) : ℝ)
    push_cast
    exact ⟨max_le_max (ha.sound p u).1 (hb.sound p v).1,
      max_le_max (ha.sound p u).2 (hb.sound p v).2⟩
  ready := (ha.ready.and hb.ready).mono fun _ h => Bool.and_eq_true _ _ |>.mpr h
  lower := by
    change Tendsto (fun p => ((max (a p).lo (b p).lo : ℚ) : ℝ)) atTop _
    push_cast
    exact ha.lower.max hb.lower
  upper := by
    change Tendsto (fun p => ((max (a p).hi (b p).hi : ℚ) : ℝ)) atTop _
    push_cast
    exact ha.upper.max hb.upper


private lemma row {u v w : ℝ} (h : u ≤ x) (h' : x ≤ v) :
    min (w*u) (w*v) ≤ w*x ∧ w*x ≤ max (w*u) (w*v) := by
  rcases le_total 0 w with hw|hw
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h hw),
      (mul_le_mul_of_nonneg_left h' hw).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h' hw),
      (mul_le_mul_of_nonpos_left h hw).trans (le_max_left _ _)⟩

private lemma corners {l u r s : ℝ} (hl : l ≤ x) (hu : x ≤ u) (hr : r ≤ y) (hs : y ≤ s) :
    min (min (l*r) (l*s)) (min (u*r) (u*s)) ≤ x*y ∧
    x*y ≤ max (max (l*r) (l*s)) (max (u*r) (u*s)) := by
  have h := row (w := y) hl hu
  rw [mul_comm y l, mul_comm y u, mul_comm y x] at h
  have h₁ := row (w := l) hr hs
  have h₂ := row (w := u) hr hs
  exact ⟨(min_le_min h₁.1 h₂.1).trans h.1, h.2.trans (max_le_max h₁.2 h₂.2)⟩

theorem mul (ha : Names a x) (hb : Names b y) :
    Names (fun p => a p * b p) (x*y) where
  sound p h := by
    obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp h
    change ((min (min ((a p).lo*(b p).lo) ((a p).lo*(b p).hi))
      (min ((a p).hi*(b p).lo) ((a p).hi*(b p).hi)) : ℚ) : ℝ) ≤ _ ∧ _ ≤
      ((max (max ((a p).lo*(b p).lo) ((a p).lo*(b p).hi))
      (max ((a p).hi*(b p).lo) ((a p).hi*(b p).hi)) : ℚ) : ℝ)
    push_cast
    exact corners (ha.sound p u).1 (ha.sound p u).2 (hb.sound p v).1 (hb.sound p v).2
  ready := (ha.ready.and hb.ready).mono fun _ h => Bool.and_eq_true _ _ |>.mpr h
  lower := by
    change Tendsto (fun p => ((min (min ((a p).lo*(b p).lo) ((a p).lo*(b p).hi))
      (min ((a p).hi*(b p).lo) ((a p).hi*(b p).hi)) : ℚ) : ℝ)) atTop _
    push_cast
    simpa only [min_self] using! (((ha.lower.mul hb.lower).min (ha.lower.mul hb.upper)).min
      ((ha.upper.mul hb.lower).min (ha.upper.mul hb.upper)))
  upper := by
    change Tendsto (fun p => ((max (max ((a p).lo*(b p).lo) ((a p).lo*(b p).hi))
      (max ((a p).hi*(b p).lo) ((a p).hi*(b p).hi)) : ℚ) : ℝ)) atTop _
    push_cast
    simpa only [max_self] using! (((ha.lower.mul hb.lower).max (ha.lower.mul hb.upper)).max
      ((ha.upper.mul hb.lower).max (ha.upper.mul hb.upper)))

theorem inv (ha : Names a x) (hx : 0 < x) :
    Names (fun p => (a p).recip) x⁻¹ where
  sound p h := by
    obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp h
    have hl : 0 < ((a p).lo:ℝ) := by exact_mod_cast (of_decide_eq_true v : 0 < (a p).lo)
    change (((a p).hi⁻¹ : ℚ) : ℝ) ≤ _ ∧ _ ≤ (((a p).lo⁻¹ : ℚ) : ℝ)
    push_cast
    exact ⟨inv_anti₀ hx (ha.sound p u).2, inv_anti₀ hl (ha.sound p u).1⟩
  ready := by
    filter_upwards [ha.ready, ha.lower.eventually (lt_mem_nhds hx)] with p hu hv
    exact Bool.and_eq_true _ _ |>.mpr ⟨hu, decide_eq_true (by exact_mod_cast hv)⟩
  lower := by
    change Tendsto (fun p => (((a p).hi⁻¹ : ℚ) : ℝ)) atTop _
    push_cast
    exact ha.upper.inv₀ hx.ne'
  upper := by
    change Tendsto (fun p => (((a p).lo⁻¹ : ℚ) : ℝ)) atTop _
    push_cast
    exact ha.lower.inv₀ hx.ne'

theorem div (ha : Names a x) (hb : Names b y) (hy : 0 < y) :
    Names (fun p => a p / b p) (x / y) := by
  rw [div_eq_mul_inv]
  exact ha.mul (hb.inv hy)


theorem power (ha : Names a x) (q : ℕ) :
    Names (fun p => (a p).power q) (x^q) := by
  induction q with
  | zero => rw [pow_zero]; exact one
  | succ q ih => rw [pow_succ]; exact ih.mul ha

theorem sum {f : ℕ → Name} {g : ℕ → ℝ} (n : ℕ) (h : ∀ i < n, Names (f i) (g i)) :
    Names (fun p => Box.sum (fun i => f i p) n) (∑ i ∈ Finset.range n, g i) := by
  induction n with
  | zero => rw [Finset.range_zero, Finset.sum_empty]; exact zero
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).add (h n (by omega))

theorem width (ha : Names a x) :
    Tendsto (fun p => (((a p).hi - (a p).lo : ℚ) : ℝ)) atTop (𝓝 0) := by
  push_cast
  simpa only [sub_self] using! ha.upper.sub ha.lower

theorem refines (ha : Names a x) {ε : ℚ} (hε : 0 < ε) :
    ∀ᶠ p in atTop, (a p).ok = true ∧ (a p).hi - (a p).lo < ε := by
  have hp : (0 : ℝ) < ε := by exact_mod_cast hε
  filter_upwards [ha.ready, ha.width.eventually (gt_mem_nhds hp)] with p hu hv
  exact ⟨hu, by exact_mod_cast hv⟩

end Names
end MGkQueue.RationalGrid
