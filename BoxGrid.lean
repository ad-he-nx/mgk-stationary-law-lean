module

public import BoxOracle
public import QWork
public import ScheduledGrid

@[expose] public section

/-!
A fully rational implementation of a finite stage. Workload coordinates
and nodes are rational. Each weight and each last-gap evaluation is a box.
-/

open Filter Topology
namespace MGkQueue.RationalGrid

def base (h : ℚ) (i : ℕ) := (i:ℚ)*(h/2) - h/2
def service (h : ℚ) (i : ℕ) := max (base h i) 0
def elapsed (h : ℚ) (j : ℕ) := ((j:ℚ)+1)*h

lemma base_cast (h : ℚ) (i : ℕ) : (base h i : ℝ) = Grid.base h i := by
  unfold base Grid.base
  push_cast
  rfl

lemma service_cast (h : ℚ) (i : ℕ) : (service h i : ℝ) = Grid.service h i := by
  simp [service, Grid.service, size, base_cast]

lemma elapsed_cast (h : ℚ) (j : ℕ) : (elapsed h j : ℝ) = Grid.elapsed h j := by
  unfold elapsed Grid.elapsed
  push_cast
  rfl

def surv (d : Oracle) (h : ℚ) (N i : ℕ) : Name :=
  if i ≤ 2*N then
    if i = 0 then fun _ => Box.point 1
    else fun p => (d (base h i) p - d (base h i + h/2) p) / Box.point (h/2)
  else fun _ => Box.point 0

def gaps (h : ℚ) (C j : ℕ) : Name :=
  if j ≤ C then fun p => (Box.point (j*h)).decay p else fun _ => Box.point 0

def smooth (x : Name) (u : ℚ) : Name :=
  fun p => Box.point 1 - (max (Box.point u - x p) (Box.point 0)).decay p

lemma surv_spec {d : Oracle} {D : Input} (hd : Presents d D) {h : ℚ}
    (hh : 0 < h) (N i : ℕ) : Names (surv d h N i) (Grid.serviceLevels D h N i) := by
  unfold surv Grid.serviceLevels
  split
  · split
    · exact Names.one
    · rename_i hi
      have h₀ : (1:ℚ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
      have hb : 0 ≤ base h i := by unfold base; nlinarith
      have hu := hd _ (add_nonneg hb (half_pos hh).le)
      have hs := ((hd _ hb).sub hu).div (Names.point (h/2)) (by positivity)
      rw [Rat.cast_add, base_cast, Rat.cast_div, Rat.cast_ofNat] at hs
      exact hs
  · exact Names.zero

lemma gaps_spec {h : ℚ} (hh : 0 < h) (C j : ℕ) :
    Names (gaps h C j) (Grid.gapLevels h C j) := by
  unfold gaps Grid.gapLevels
  split
  · have h' := (Names.point (j*h)).decay (by positivity)
    rw [Rat.cast_mul, Rat.cast_natCast] at h'
    exact h'
  · exact Names.zero

lemma smooth_spec {x : Name} {t : ℝ} (hx : Names x t) (u : ℚ) :
    Names (smooth x u) (Grid.smooth t u) :=
  Names.one.sub ((((Names.point u).sub hx).maxOf Names.zero).decay (le_max_right _ _))

/-- If a weight interval is exactly zero, skip the entire subtree. -/
def branch (a : Box) (b : Unit → Box) : Box :=
  if a.ok && a.lo == 0 && a.hi == 0 then Box.point 0 else a * b ()

lemma branch_spec {a b : Name} {x y : ℝ} (ha : Names a x) (hb : Names b y) :
    Names (fun p => branch (a p) (fun _ => b p)) (x*y) := by
  have hc := ha.mul hb
  have he (p : ℕ) : (branch (a p) (fun _ => b p)).lo = (a p * b p).lo ∧
      (branch (a p) (fun _ => b p)).hi = (a p * b p).hi := by
    unfold branch
    split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      change (Box.point 0).lo = (Box.times (a p) (b p)).lo ∧
        (Box.point 0).hi = (Box.times (a p) (b p)).hi
      simp [Box.times, Box.point, h.1.2, h.2]
    · exact ⟨rfl,rfl⟩
  constructor
  · intro p h
    simp only [branch] at h ⊢
    split at *
    · rename_i ht
      rw [if_pos ht]
      simp only [Bool.and_eq_true, beq_iff_eq] at ht
      have hx := ha.sound p ht.1.1
      rw [ht.1.2, ht.2, Rat.cast_zero] at hx
      simp [Box.point, le_antisymm hx.2 hx.1]
    · rename_i ht
      rw [if_neg ht]
      exact hc.sound p h
  · filter_upwards [hc.ready] with p hp
    unfold branch
    split
    · rfl
    · exact hp
  · simp_rw [fun p => (he p).1]; exact hc.lower
  · simp_rw [fun p => (he p).2]; exact hc.upper


def mix (L : ℕ) (u g : ℕ → Name) : Name := fun p =>
  Box.sum (fun i => branch (u i p - u (i+1) p) (fun _ => g i p)) (L+1)

lemma mix_spec {L : ℕ} {u g : ℕ → Name} {v f : ℕ → ℝ}
    (hu : ∀ i, Names (u i) (v i)) (hg : ∀ i, Names (g i) (f i)) :
    Names (mix L u g) (Grid.mix L v (fun i => f i.val)) := by
  unfold Grid.mix
  rw [Fin.sum_univ_eq_sum_range (fun i => (v i - v (i+1)) * f i)]
  exact Names.sum (L+1) (fun i _ => branch_spec ((hu i).sub (hu (i+1))) (hg i))

variable {k : ℕ}

def run (d : Oracle) (h : ℚ) (N C : ℕ) (x : Name) : ℕ → QWork k → Name
  | 0 => fun v =>
      mix (2*N) (surv d h N) (fun i => smooth x (bottom v (service h i)))
  | m+1 => fun v =>
      mix (2*N) (surv d h N) fun i =>
        mix C (gaps h C) fun j =>
          run d h N C x m (move v (service h i) (elapsed h j))

theorem run_spec {d : Oracle} {D : Input} (hd : Presents d D) {h : ℚ}
    (hh : 0 < h) {x : Name} {t : ℝ} (hx : Names x t) (N C m : ℕ) (v : QWork k) :
    Names (run d h N C x m v) (Grid.run D h N C t m (lift v)) := by
  induction m generalizing v with
  | zero =>
    rw [run, Grid.run]
    apply mix_spec (f := fun i => Grid.smooth t (Grid.bottom (lift v) (Grid.service h i)))
      (surv_spec hd hh N)
    intro i
    have hu := smooth_spec hx (bottom v (service h i))
    rw [lift_bottom, service_cast] at hu
    exact hu
  | succ m ih =>
    rw [run, Grid.run]
    apply mix_spec (f := fun i => Grid.mix C (Grid.gapLevels h C) fun j =>
      Grid.run D h N C t m (kw (lift v) (Grid.service h i, Grid.elapsed h j.val)))
      (surv_spec hd hh N)
    intro i
    apply mix_spec (f := fun j =>
      Grid.run D h N C t m (kw (lift v) (Grid.service h i, Grid.elapsed h j)))
      (gaps_spec hh C)
    intro j
    have hu := ih (move v (service h i) (elapsed h j))
    rw [lift_move, service_cast, elapsed_cast] at hu
    exact hu

/-- Rational stage. Zero-based n is a history of m = n+1 arrivals. -/
def tail (d : Oracle) (k n : ℕ) (x : Name) : Name :=
  run d (1 / (n+1:ℚ)^2) ((n+1)^4) ((n+1)*((n+1)^4)) x n (start k)

theorem tail_spec {d : Oracle} {D : Input} (hd : Presents d D) (k n : ℕ)
    {x : Name} {t : ℝ} (hx : Names x t) :
    Names (tail d k n x) (D.gridTail k n t) := by
  have he := run_spec hd (h := 1/(n+1:ℚ)^2) (by positivity) hx
    ((n+1)^4) ((n+1)*((n+1)^4)) n (start k)
  rw [lift_start, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_add,
    Rat.cast_natCast, Rat.cast_one] at he
  exact he

end MGkQueue.RationalGrid
