module

public import BoxOracle
public import TailOnly

@[expose] public section

/-!
# Certifying the integrated-tail input from bounded service queries

For scaled marks the query is the capped service size. We also give a
construction in physical time with an inexact arrival rate. The latter
uses only rational coefficients in the bounded test functions. Each
oracle name can converge at its own speed.
-/

open Filter Topology MeasureTheory
namespace MGkQueue.RationalGrid

/-- Subtract a capped expectation from the offered load. -/
def fromCaps (a : Name) (c : ℚ → Name) : Oracle := fun x p => a p - c x p

theorem fromCaps_spec {a : Name} {c : ℚ → Name} {D : Input} (ha : Names a D.load)
    (hc : ∀ x : ℚ, 0 ≤ x → Names (c x) (∫ s, min (size s) (x:ℝ) ∂D.G)) :
    Presents (fromCaps a c) D := by
  intro x hx
  rw [D.tail_bounded_query (by exact_mod_cast hx)]
  exact ha.sub (hc x hx)

theorem fromCaps_data {a : Name} {c : ℚ → Name} {A : Data} (ha : Names a A.offered)
    (hc : ∀ x : ℚ, 0 ≤ x → Names (c x) (∫ s, A.queryMark x s ∂A.G)) :
    Presents (fromCaps a c) A.input := by
  intro x hx
  rw [A.tail_query (by exact_mod_cast hx)]
  exact ha.sub (hc x hx)

section Compose

/-- Intersect all valid enclosures, ignoring those that are not ready. -/
def Box.tighten (a b : Box) : Box :=
  if a.ok then
    if b.ok then ⟨max a.lo b.lo, min a.hi b.hi, true⟩ else a
  else b

def Box.scan (f : ℕ → Box) : ℕ → Box
  | 0 => f 0
  | n+1 => (scan f n).tighten (f (n+1))

private def Sound (b : Box) (x : ℝ) : Prop :=
  b.ok = true → (b.lo : ℝ) ≤ x ∧ x ≤ (b.hi : ℝ)

private lemma tight_sound {a b : Box} {x : ℝ} (ha : Sound a x) (hb : Sound b x) :
    Sound (a.tighten b) x := by
  unfold Box.tighten
  split
  · rename_i h
    split
    · rename_i h'
      intro _
      simp only [Rat.cast_max, Rat.cast_min]
      exact ⟨max_le (ha h).1 (hb h').1, le_min (ha h).2 (hb h').2⟩
    · exact ha
  · exact hb

private lemma scan_sound {f : ℕ → Box} {x : ℝ} (hf : ∀ j, Sound (f j) x) (n : ℕ) :
    Sound (Box.scan f n) x := by
  induction n with
  | zero => exact hf 0
  | succ n ih => exact tight_sound ih (hf (n+1))

private lemma scan_at {f : ℕ → Box} {j n : ℕ} (hj : j ≤ n) (hv : (f j).ok = true) :
    (Box.scan f n).ok = true ∧ (f j).lo ≤ (Box.scan f n).lo ∧ (Box.scan f n).hi ≤ (f j).hi := by
  induction n with
  | zero =>
    have : j = 0 := by omega
    subst j
    exact ⟨hv, le_rfl, le_rfl⟩
  | succ n ih =>
    rw [Box.scan, Box.tighten]
    rcases Nat.eq_or_lt_of_le hj with he|hl
    · subst j
      split
      · exact ⟨rfl, le_max_right _ _, min_le_right _ _⟩
      · exact ⟨hv, le_rfl, le_rfl⟩
    · obtain ⟨ho,hu,hw⟩ := ih (Nat.le_of_lt_succ hl)
      rw [if_pos ho]
      split
      · exact ⟨rfl, hu.trans (le_max_left _ _), (min_le_left _ _).trans hw⟩
      · exact ⟨ho,hu,hw⟩

def bracket (r : Name) (f : ℚ → Name) (p j : ℕ) : Box :=
  let a := f (r j).lo p
  let b := f (r j).hi p
  ⟨a.lo, b.hi, (r j).ok && a.ok && b.ok⟩

/-- Evaluate a monotone continuous function given by names on rationals
at a real argument given by a name. Keep every earlier usable bracket
to avoid requiring a convergence rate uniform over rational arguments. -/
def monoEval (r : Name) (f : ℚ → Name) : Name :=
  fun p => Box.scan (bracket r f p) p

variable {r : Name} {f : ℚ → Name} {F : ℝ → ℝ} {x : ℝ}

private lemma mono_sound (hr : Names r x) (hf : ∀ q : ℚ, Names (f q) (F q))
    (hm : Monotone F) (p : ℕ) : Sound (monoEval r f p) (F x) := by
  apply scan_sound
  intro j hv
  obtain ⟨hab,hc⟩ := (Bool.and_eq_true _ _).mp hv
  obtain ⟨ha,hb⟩ := (Bool.and_eq_true _ _).mp hab
  exact ⟨((hf _).sound p hb).1.trans (hm (hr.sound j ha).1),
    (hm (hr.sound j ha).2).trans ((hf _).sound p hc).2⟩

private lemma mono_at (hf : ∀ q : ℚ, Names (f q) (F q)) {j : ℕ} (hj : (r j).ok = true) :
    ∀ᶠ p in atTop, (monoEval r f p).ok = true ∧
      (f (r j).lo p).lo ≤ (monoEval r f p).lo ∧ (monoEval r f p).hi ≤ (f (r j).hi p).hi := by
  filter_upwards [eventually_ge_atTop j, (hf (r j).lo).ready, (hf (r j).hi).ready]
    with p hp ha hb
  exact scan_at (f := bracket r f p) hp (by simp [bracket, hj, ha, hb])

theorem monoEval_spec (hr : Names r x) (hf : ∀ q : ℚ, Names (f q) (F q))
    (hm : Monotone F) (hc : ContinuousAt F x) : Names (monoEval r f) (F x) := by
  obtain ⟨j,hj⟩ := hr.ready.exists
  have ready := (mono_at hf hj).mono (fun _ h => h.1)
  have sound := mono_sound hr hf hm
  refine ⟨sound, ready, tendsto_order.mpr ⟨?_,?_⟩, tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a ha
    obtain ⟨i,hi,hu⟩ := (hr.ready.and ((hc.tendsto.comp hr.lower).eventually
      (lt_mem_nhds ha))).exists
    filter_upwards [mono_at hf hi, (hf (r i).lo).lower.eventually (lt_mem_nhds hu)]
      with p hp hv
    exact hv.trans_le (Rat.cast_le.mpr hp.2.1)
  · intro a ha
    filter_upwards [ready] with p hp
    exact (sound p hp).1.trans_lt ha
  · intro a ha
    filter_upwards [ready] with p hp
    exact ha.trans_le (sound p hp).2
  · intro a ha
    obtain ⟨i,hi,hu⟩ := (hr.ready.and ((hc.tendsto.comp hr.upper).eventually
      (gt_mem_nhds ha))).exists
    filter_upwards [mono_at hf hi, (hf (r i).hi).upper.eventually (gt_mem_nhds hu)]
      with p hp hv
    exact (Rat.cast_le.mpr hp.2.2).trans_lt hv

end Compose

/-- The rational test function used for physical service marks. -/
def probe (q x s : ℚ) : ℚ := min (max (q*s) 0) x

theorem probe_cast (q x s : ℚ) :
    (probe q x s : ℝ) = min (size ((q:ℝ) * s)) (x:ℝ) := by
  simp [probe, size]

theorem probe_bounds (q : ℚ) {x : ℚ} (hx : 0 ≤ x) (s : ℝ) :
    0 ≤ min (size ((q:ℝ)*s)) (x:ℝ) ∧ min (size ((q:ℝ)*s)) (x:ℝ) ≤ x :=
  ⟨le_min (size_nn _) (by exact_mod_cast hx), min_le_right _ _⟩

theorem probe_lipschitz (q x : ℚ) :
    LipschitzWith ⟨|(q:ℝ)|, abs_nonneg _⟩ (fun s : ℝ => min (size ((q:ℝ)*s)) (x:ℝ)) := by
  have hl : LipschitzWith ⟨|(q:ℝ)|, abs_nonneg _⟩ (fun s : ℝ => (q:ℝ)*s) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro s t
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
    exact le_rfl
  exact (hl.max_const 0).min_const x

/-- Inputs are the offered load, arrival rate, and integrals of the
rationally specified bounded functions s ↦ min(max(q*s,0),x). -/
def fromPhysical (a r : Name) (c : ℚ → ℚ → Name) : Oracle :=
  fromCaps a (fun x => monoEval r (fun q => c q x))

theorem fromPhysical_spec {a r : Name} {c : ℚ → ℚ → Name} {A : Data}
    (ha : Names a A.offered) (hr : Names r A.rate)
    (hc : ∀ q x : ℚ, 0 ≤ x → Names (c q x) (∫ s, min (size ((q:ℝ)*s)) (x:ℝ) ∂A.G)) :
    Presents (fromPhysical a r c) A.input := by
  apply fromCaps_data ha
  intro x hx
  have hx' : (0:ℝ) ≤ x := by exact_mod_cast hx
  let g := fun t s : ℝ => min (size (t*s)) (x:ℝ)
  have gm (t : ℝ) : Measurable (g t) := by unfold g size; fun_prop
  have gp (t s : ℝ) : 0 ≤ g t s := le_min (size_nn _) hx'
  have gb (t s : ℝ) : g t s ≤ x := min_le_right _ _
  have gi (t : ℝ) : Integrable (g t) A.G := bounded_int (gm t) (gp t) (gb t)
  apply monoEval_spec (F := fun t => ∫ s, g t s ∂A.G) hr (fun q => hc q x hx)
  · intro t u htu
    apply integral_mono_ae (gi t) (gi u)
    filter_upwards [A.nonnegative] with s hs
    exact min_le_min (max_le_max (mul_le_mul_of_nonneg_right htu hs) le_rfl) le_rfl
  · apply continuousAt_of_dominated (F := g) (bound := fun _ => (x:ℝ))
    · exact .of_forall fun t => (gm t).aestronglyMeasurable
    · exact .of_forall fun t => .of_forall fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (gp _ _)]
        exact gb _ _
    · exact integrable_const _
    · exact .of_forall fun s => by unfold g size; fun_prop

end MGkQueue.RationalGrid
