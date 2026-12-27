module

public import QWork

@[expose] public section

/-!
# Distinct states of the rational workload recursion

The frontier retains each ordered workload vector once. After n full
steps its size is at most choose(2nN + K, K), where K = k + 1 servers.
Indexing a vector by its increasing sequence of (cell number + rank)
accounts for ties as well as the all-idle vector.
-/

namespace MGkQueue.RationalGrid.Frontier

variable {k N C : ℕ} {h : ℚ}

/-- One grid branch. A service node at zero inserts zero. -/
def branch (h : ℚ) (v : QWork k) (i : Fin (2*N+1)) (j : Fin (C+1)) : QWork k :=
  move v (((i.val-1:ℕ):ℚ)*(h/2)) (((j.val:ℚ)+1)*h)

lemma lift_service (hh : 0 ≤ h) (i : ℕ) :
    (((((i-1:ℕ):ℚ)*(h/2)) : ℚ) : ℝ) = Grid.service h i := by
  have hh' : (0:ℝ) ≤ h := Rat.cast_nonneg.mpr hh
  unfold Grid.service Grid.base size
  push_cast
  cases i with
  | zero => simp; positivity
  | succ i =>
    simp only [Nat.succ_sub_one, Nat.cast_succ]
    rw [show ((i:ℝ)+1)*(h/2)-h/2 = i*(h/2) by ring, max_eq_left (by positivity)]

lemma lift_branch (hh : 0 ≤ h) (v : QWork k) (i : Fin (2*N+1)) (j : Fin (C+1)) :
    lift (branch h v i j) =
      kw (lift v) (Grid.service h i.val, Grid.elapsed h j.val) := by
  rw [branch, lift_move, lift_service hh]
  unfold Grid.elapsed
  push_cast
  rfl

/-- All distinct successor states, including nodes with zero weight. -/
def successors (h : ℚ) (N C : ℕ) (vs : List (QWork k)) : List (QWork k) :=
  (vs.flatMap fun v => (List.finRange (2*N+1)).flatMap fun i =>
    (List.finRange (C+1)).map fun j => branch h v i j).dedup

lemma mem_successors (v : QWork k) (vs : List (QWork k)) :
    v ∈ successors h N C vs ↔
      ∃ u ∈ vs, ∃ i : Fin (2*N+1), ∃ j : Fin (C+1), branch h u i j = v := by
  simp only [successors, List.mem_dedup, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_map]

def layer (k : ℕ) (h : ℚ) (N C : ℕ) : ℕ → List (QWork k)
  | 0 => [start k]
  | n+1 => successors h N C (layer k h N C n)

lemma layer_nodup (k : ℕ) (h : ℚ) (N C n : ℕ) : (layer k h N C n).Nodup := by
  cases n with
  | zero => simp [layer]
  | succ n => exact List.nodup_dedup _

lemma branch_mem {n : ℕ} {v : QWork k} (hv : v ∈ layer k h N C n)
    (i : Fin (2*N+1)) (j : Fin (C+1)) : branch h v i j ∈ layer k h N C (n+1) :=
  (mem_successors _ _).mpr ⟨v,hv,i,j,rfl⟩

private lemma cell_sub (g : ℝ) (hg : 0 ≤ g) (a b : ℕ) :
    max ((a:ℝ)*g - (b:ℝ)*g) 0 = ((a-b:ℕ):ℝ)*g := by
  rcases le_total b a with h|h
  · rw [Nat.cast_sub h, sub_mul, max_eq_left]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hg)
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_mul, max_eq_right]
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hg)

/-- Every workload lies on the half-mesh, with an explicit range bound. -/
theorem cell_of_mem (hh : 0 < h) {n : ℕ} {v : QWork k} (hv : v ∈ layer k h N C n)
    (l : Fin (k+1)) :
    ∃ a : ℕ, a ≤ 2*n*N ∧ v.val l = (a:ℚ) * (h/2) := by
  induction n generalizing v l with
  | zero =>
    simp only [layer, List.mem_singleton] at hv
    subst v
    exact ⟨0, by simp, by simp [start]⟩
  | succ n ih =>
    rw [layer, mem_successors] at hv
    obtain ⟨u,hu,i,j,rfl⟩ := hv
    let s := Grid.service h i.val
    let t := Grid.elapsed h j.val
    let g : ℝ := h/2
    have hh' : (0:ℝ) < h := Rat.cast_pos.mpr hh
    have hg : 0 < g := by unfold g; positivity
    let r := fun a => max (post (lift u) s a - size t) 0
    let p := Tuple.sort r l
    obtain ⟨a,ha,he⟩ := ih hu p
    let b := if p = 0 then i.val-1 else 0
    have hb : b ≤ 2*N := by unfold b; split <;> omega
    let c := (j.val+1)*2
    refine ⟨a+b-c, ?_, ?_⟩
    · rw [show 2*(n+1)*N = 2*n*N + 2*N by ring]
      omega
    apply Rat.cast_injective (α := ℝ)
    change (lift (branch h u i j)).val l = _
    rw [lift_branch hh.le]
    change max (post (lift u) s p - size t) 0 = _
    have hs : size s = ((i.val-1:ℕ):ℝ) * g := by
      unfold s
      rw [← lift_service hh.le]
      push_cast
      exact max_eq_left (mul_nonneg (Nat.cast_nonneg _) hg.le)
    have ht : size t = (c:ℝ)*g := by
      have ht' : t = (c:ℝ)*g := by
        unfold t Grid.elapsed c g
        push_cast
        ring
      rw [ht']
      exact max_eq_left (mul_nonneg (Nat.cast_nonneg _) hg.le)
    have he' : (lift u).val p = (a:ℝ)*g := by
      change ((u.val p : ℚ) : ℝ) = _
      rw [he]
      push_cast
      rfl
    have hp : post (lift u) s p = ((a+b:ℕ):ℝ)*g := by
      rw [post, he', hs, Nat.cast_add, add_mul]
      unfold b
      split <;> simp
    rw [hp, ht, cell_sub g hg.le]
    push_cast
    rfl

/-- Add the rank to the cell, so these labels are strictly increasing. -/
def label (h : ℚ) (v : QWork k) (i : Fin (k+1)) : ℕ :=
  ⌊v.val i / (h/2)⌋₊ + i.val

def labels (h : ℚ) (v : QWork k) : Finset ℕ := Finset.univ.image (label h v)

lemma label_strict (hh : 0 < h) (v : QWork k) : StrictMono (label h v) := by
  intro i j hij
  exact Nat.add_lt_add_of_le_of_lt (Nat.floor_mono
    (div_le_div_of_nonneg_right (v.property.1 hij.le) (by positivity : 0 ≤ h/2))) hij

lemma labels_card (hh : 0 < h) (v : QWork k) : (labels h v).card = k+1 := by
  rw [labels, Finset.card_image_of_injective _ (label_strict hh v).injective,
    Finset.card_univ, Fintype.card_fin]

lemma label_cell (hh : 0 < h) {v : QWork k} (i : Fin (k+1)) {a : ℕ}
    (ha : v.val i = (a:ℚ)*(h/2)) : label h v i = a+i.val := by
  rw [label, ha, mul_div_cancel_right₀ _ (by positivity), Nat.floor_natCast]

theorem layer_bound (hh : 0 < h) (k N C n : ℕ) :
    (layer k h N C n).length ≤ Nat.choose (2*n*N + (k+1)) (k+1) := by
  rw [← List.toFinset_card_of_nodup (layer_nodup _ _ _ _ _), ← Finset.card_range (2*n*N + (k+1)),
    ← Finset.card_powersetCard]
  apply Finset.card_le_card_of_injOn (labels h)
  · intro v hv
    refine Finset.mem_powersetCard.mpr ⟨?_,labels_card hh v⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a,ha,he⟩ := cell_of_mem hh (List.mem_toFinset.mp hv) i
    rw [label_cell hh i he, Finset.mem_range]
    omega
  · intro v hv w hw he
    have he' : label h v = label h w := by
      have hc := labels_card hh v
      refine (Finset.orderEmbOfFin_unique hc (fun i => Finset.mem_image_of_mem _
        (Finset.mem_univ _)) (label_strict hh v)).trans ?_
      symm
      exact Finset.orderEmbOfFin_unique hc (fun i => by
        rw [he]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)) (label_strict hh w)
    apply Subtype.ext
    funext i
    obtain ⟨a,_,ha⟩ := cell_of_mem hh (List.mem_toFinset.mp hv) i
    obtain ⟨b,_,hb⟩ := cell_of_mem hh (List.mem_toFinset.mp hw) i
    have h := congrFun he' i
    rw [label_cell hh i ha, label_cell hh i hb] at h
    rw [ha, hb, Nat.add_right_cancel h]

end MGkQueue.RationalGrid.Frontier
