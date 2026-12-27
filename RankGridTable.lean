module

public import RankGridSpace
public import BoxGrid

@[expose] public section

/-!
# An executable rational evaluator that merges identical workload states

A forward traversal finds the distinct workload vectors at every depth.
Weights certified to be zero are skipped. The return traversal evaluates
each reachable state once, preserving the original order of interval
operations. The agreement theorem is an exact equality of rational boxes,
even if the current oracle precision is insufficient to certify a result.
-/

namespace MGkQueue.RationalGrid.Frontier

variable {k N C : ℕ} {h : ℚ}

lemma branch_eq (hh : 0 ≤ h) (v : QWork k) (i : Fin (2*N+1)) (j : Fin (C+1)) :
    branch h v i j = move v (service h i.val) (elapsed h j.val) := by
  have he := (lift_service hh i.val).trans (service_cast h i.val).symm
  unfold branch
  rw [Rat.cast_injective he]
  rfl

/-- Decide whether the given branch must be visited. -/
def live (u : ℕ → Name) (p i : ℕ) : Bool :=
  let a := u i p - u (i+1) p
  !(a.ok && a.lo == 0 && a.hi == 0)

def nodes (L : ℕ) (u : ℕ → Name) (p : ℕ) : List (Fin (L+1)) :=
  (List.finRange (L+1)).filter fun i => live u p i.val

/-- Forward update, with zero-weight pruning and state merging. -/
def advance (d : Oracle) (h : ℚ) (N C p : ℕ) (vs : List (QWork k)) : List (QWork k) :=
  let is := nodes (2*N) (surv d h N) p
  let js := nodes C (gaps h C) p
  (vs.flatMap fun v => is.flatMap fun i => js.map fun j => branch h v i j).dedup

lemma mem_advance (d : Oracle) (p : ℕ) (v : QWork k) (vs : List (QWork k)) :
    v ∈ advance d h N C p vs ↔
      ∃ u ∈ vs, ∃ i : Fin (2*N+1), live (surv d h N) p i.val = true ∧
        ∃ j : Fin (C+1), live (gaps h C) p j.val = true ∧ branch h u i j = v := by
  simp only [advance, nodes, List.mem_dedup, List.mem_flatMap, List.mem_filter,
    List.mem_finRange, true_and, List.mem_map]

def visited (d : Oracle) (k : ℕ) (h : ℚ) (N C p : ℕ) : ℕ → List (QWork k)
  | 0 => [start k]
  | n+1 => advance d h N C p (visited d k h N C p n)

lemma visited_nodup (d : Oracle) (k : ℕ) (h : ℚ) (N C p n : ℕ) :
    (visited d k h N C p n).Nodup := by
  cases n with
  | zero => simp [visited]
  | succ n => exact List.nodup_dedup _

lemma visited_mem {d : Oracle} {p n : ℕ} {v : QWork k}
    (hv : v ∈ visited d k h N C p n) : v ∈ layer k h N C n := by
  induction n generalizing v with
  | zero => exact hv
  | succ n ih =>
    rw [visited, mem_advance] at hv
    obtain ⟨u,hu,i,_,j,_,rfl⟩ := hv
    exact branch_mem (ih hu) i j

theorem visited_bound (d : Oracle) (hh : 0 < h) (k N C p n : ℕ) :
    (visited d k h N C p n).length ≤ Nat.choose (2*n*N + (k+1)) (k+1) := by
  apply le_trans _ (layer_bound hh k N C n)
  rw [← List.toFinset_card_of_nodup (visited_nodup _ _ _ _ _ _ _),
    ← List.toFinset_card_of_nodup (layer_nodup _ _ _ _ _)]
  exact Finset.card_le_card fun _ ha =>
    List.mem_toFinset.mpr (visited_mem (List.mem_toFinset.mp ha))

private lemma sum_eq {f g : ℕ → Box} {n : ℕ} (h : ∀ i, i < n → f i = g i) :
    Box.sum f n = Box.sum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Box.sum, Box.sum, h n (Nat.lt_succ_self _), ih (fun i hi => h i (by omega))]

private lemma mix_eq {L p : ℕ} {u f g : ℕ → Name}
    (h : ∀ i : Fin (L+1), live u p i.val = true → f i.val p = g i.val p) :
    mix L u f p = mix L u g p := by
  apply sum_eq
  intro i hi
  unfold RationalGrid.branch
  split
  · rfl
  · rename_i hn
    have hl : live u p i = true := by
      unfold live
      simp only [Bool.not_eq_true', Bool.eq_false_iff]
      exact hn
    rw [h ⟨i,hi⟩ hl]

abbrev Table (k : ℕ) := List (QWork k × Box)

/-- The false flag on a missing entry is unreachable in the evaluator. -/
def read (v : QWork k) : Table k → Box
  | [] => ⟨0,0,false⟩
  | (u,b) :: ts => if u = v then b else read v ts

lemma read_map {v : QWork k} {vs : List (QWork k)} (hv : v ∈ vs) (f : QWork k → Box) :
    read v (vs.map fun u => (u,f u)) = f v := by
  induction vs with
  | nil => simp at hv
  | cons u vs ih =>
    rw [List.map_cons, read]
    split
    · rename_i hu
      rw [hu]
    · rename_i hu
      exact ih ((List.mem_cons.mp hv).resolve_left (Ne.symm hu))

/-- The box table at one depth. Its successor table is evaluated once
and reused for every workload vector at this depth. -/
def build (d : Oracle) (h : ℚ) (N C : ℕ) (x : Name) (p : ℕ) :
    ℕ → List (QWork k) → Table k
  | 0, vs => vs.map fun v => (v, run d h N C x 0 v p)
  | n+1, vs =>
    let ts := build d h N C x p n (advance d h N C p vs)
    vs.map fun v => (v, mix (2*N) (surv d h N) (fun i =>
      mix C (gaps h C) (fun j _ => read (move v (service h i) (elapsed h j)) ts)) p)

lemma build_length (d : Oracle) (h : ℚ) (N C : ℕ) (x : Name) (p n : ℕ) (vs : List (QWork k)) :
    (build d h N C x p n vs).length = vs.length := by
  cases n <;> simp only [build, List.length_map]

theorem build_bound (d : Oracle) (hh : 0 < h) (k N C : ℕ) (x : Name) (p m n : ℕ) :
    (build d h N C x p m (visited d k h N C p n)).length ≤
      Nat.choose (2*n*N + (k+1)) (k+1) := by
  rw [build_length]
  exact visited_bound d hh k N C p n

theorem read_build (d : Oracle) (hh : 0 ≤ h) (N C : ℕ) (x : Name) (p n : ℕ)
    {vs : List (QWork k)} {v : QWork k} (hv : v ∈ vs) :
    read v (build d h N C x p n vs) = run d h N C x n v p := by
  induction n generalizing vs v with
  | zero => rw [build, read_map hv]
  | succ n ih =>
    rw [build, read_map hv, run]
    apply mix_eq
    intro i hi
    apply mix_eq
    intro j hj
    exact ih ((mem_advance _ _ _ _).mpr ⟨v,hv,i,hi,j,hj,branch_eq hh v i j⟩)

/-- One scheduled tail stage evaluated using merged states. -/
def mergedTail (d : Oracle) (k n : ℕ) (x : Name) : Name := fun p =>
  read (start k) (build d (1 / (n+1:ℚ)^2) ((n+1)^4) ((n+1)*((n+1)^4)) x p n [start k])

theorem mergedTail_eq (d : Oracle) (k n : ℕ) (x : Name) : mergedTail d k n x = tail d k n x := by
  funext p
  exact read_build d (h := 1 / (n+1:ℚ)^2) (by positivity) _ _ x p n (by simp)

theorem mergedTail_spec {d : Oracle} {D : Input} (hd : Presents d D) (k n : ℕ)
    {x : Name} {t : ℝ} (hx : Names x t) :
    Names (mergedTail d k n x) (D.gridTail k n t) := by
  rw [mergedTail_eq]
  exact tail_spec hd k n hx

end MGkQueue.RationalGrid.Frontier
