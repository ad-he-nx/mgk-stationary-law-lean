module

public import TailOnly

@[expose] public section

/-!
# An explicit finite service table

At stage n put m = n+1. The table with entries d(j/(2m²)), 0 ≤ j ≤ 2m⁴,
suffices for all thresholds, for the mean stage and for the monotone error.
Both the table recursion and the error below can be applied to a plain vector
of real numbers. Neither takes a measure, an integral or an unknown moment
as an argument. The separate scalar level test uses d(0) and d(h).
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.TailOnly

def mesh (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)^2
def count (n : ℕ) : ℕ := (n+1)^4
def node (n j : ℕ) : ℝ := (j:ℝ) * (mesh n / 2)
abbrev Samples (n : ℕ) := Fin (2 * count n + 1) → ℝ

/-- All the service-law data at one stage. -/
def samples (d : ℝ → ℝ) (n : ℕ) : Samples n := fun i => d (node n i.val)

lemma node_eq (n j : ℕ) : node n j = (j:ℝ) / (2 * ((n:ℝ)+1)^2) := by
  unfold node mesh
  field_simp

lemma node_nn (n j : ℕ) : 0 ≤ node n j := by rw [node_eq]; positivity

lemma node_upper {n j : ℕ} (hj : j ≤ 2 * count n) : node n j ≤ ((n:ℝ)+1)^2 := by
  rw [node_eq, div_le_iff₀ (by positivity)]
  have he : (j:ℝ) ≤ 2 * ((n:ℝ)+1)^4 := by
    unfold count at hj
    exact_mod_cast hj
  exact he.trans_eq (by ring)

variable {n : ℕ}

def entry (p : Samples n) (j : ℕ) : ℝ :=
  if hj : j ≤ 2 * count n then p ⟨j, Nat.lt_succ_of_le hj⟩ else 0

lemma entry_samples (d : ℝ → ℝ) {j : ℕ} (hj : j ≤ 2 * count n) :
    entry (samples d n) j = d (node n j) := by rw [entry, dif_pos hj]; rfl

/-- Integer arguments 0, ..., m are already present in the service grid. -/
def integerEntry (p : Samples n) (j : ℕ) : ℝ := entry p (2*(n+1)^2*j)

lemma integerEntry_samples (d : ℝ → ℝ) {j : ℕ} (hj : j ≤ n+1) :
    integerEntry (samples d n) j = d j := by
  have hh : j ≤ (n+1)^2 := hj.trans (by nlinarith)
  have he : 2*(n+1)^2*j ≤ 2 * count n := by
    unfold count
    exact (Nat.mul_le_mul_left _ hh).trans_eq (by ring)
  rw [integerEntry, entry_samples d he, node_eq]
  push_cast
  congr 1
  field_simp

/-- Numerical error computed from the vector and the two passing test indices. -/
def tableError (p : Samples n) (k q h : ℕ) : ℝ :=
  let a := integerEntry p 0
  let m := (n:ℝ)+1
  let avg := (∑ j ∈ Finset.range (n+1), integerEntry p j) / m
  min 1 ((a / m + integerEntry p (n+1) + avg / (1 - a / capacity k)) /
    emptyBound q h + (2+a) / m)

theorem tableError_samples (d : ℝ → ℝ) (k q h n : ℕ) :
    tableError (samples d n) k q h = error d k q h n := by
  have he : (∑ j ∈ Finset.range (n+1), integerEntry (samples d n) j) =
      ∑ j ∈ Finset.range (n+1), d j := Finset.sum_congr rfl fun _ hj =>
    integerEntry_samples d (Finset.mem_range.mp hj).le
  simp only [tableError, error, raw, average, he, integerEntry_samples d (Nat.zero_le _),
    integerEntry_samples d (le_refl (n+1)), Nat.cast_zero, Nat.cast_succ]

/-- Survival levels on the fine service mesh. -/
def tableLevels (p : Samples n) (i : ℕ) : ℝ :=
  if i ≤ 2 * count n then
    if i = 0 then 1 else (entry p (i-1) - entry p i) / (mesh n / 2)
  else 0

lemma tableLevels_samples (D : Input) (n : ℕ) :
    tableLevels (samples D.tail n) = Grid.serviceLevels D (mesh n) (count n) := by
  funext i
  unfold tableLevels Grid.serviceLevels
  by_cases hi : i ≤ 2 * count n
  · rw [if_pos hi, if_pos hi]
    by_cases hz : i = 0
    · simp [hz]
    rw [if_neg hz, if_neg hz, entry_samples _ ((Nat.sub_le _ _).trans hi), entry_samples _ hi]
    have h₁ : node n (i-1) = Grid.base (mesh n) i := by
      unfold node Grid.base
      rw [Nat.cast_sub (Nat.one_le_of_lt (Nat.pos_of_ne_zero hz)), Nat.cast_one, sub_mul, one_mul]
    have h₂ : node n i = Grid.base (mesh n) i + mesh n / 2 := by
      unfold node Grid.base
      ring
    rw [h₁, h₂]
  · rw [if_neg hi, if_neg hi]

variable {k : ℕ}

/-- Only finite sums and deterministic workload operations remain. -/
def tableRun (p : Samples n) (x : ℝ) : ℕ → Work k → ℝ
  | 0 => fun v =>
      Grid.mix (2 * count n) (tableLevels p) fun i =>
        Grid.smooth x (Grid.bottom v (Grid.service (mesh n) i.val))
  | m+1 => fun v =>
      Grid.mix (2 * count n) (tableLevels p) fun i =>
        Grid.mix ((n+1) * count n) (Grid.gapLevels (mesh n) ((n+1) * count n)) fun j =>
          tableRun p x m (kw v (Grid.service (mesh n) i.val, Grid.elapsed (mesh n) j.val))

def tableTail (p : Samples n) (k : ℕ) (x : ℝ) := tableRun p x n (idle k)

lemma tableRun_samples (D : Input) (n : ℕ) (x : ℝ) (m : ℕ) (v : Work k) :
    tableRun (samples D.tail n) x m v =
      Grid.run D (mesh n) (count n) ((n+1)*count n) x m v := by
  induction m generalizing v with
  | zero => rw [tableRun, Grid.run, tableLevels_samples]
  | succ m ih => simp only [tableRun, Grid.run, tableLevels_samples, ih]

theorem tableTail_samples (D : Input) (k n : ℕ) :
    tableTail (samples D.tail n) k = D.gridTail k n := by
  funext x
  rw [tableTail, tableRun_samples]
  rfl

/-- The same finite vector suffices for every threshold and every
finite sum used by Evaluation. The level test is run separately. -/
theorem stage_from_samples (A : Data) (K q h n : ℕ) :
    let p := samples A.input.tail n
    let L := tableTail p (K-1)
    (∀ t, A.tailApprox K n t = L (A.rate * t)) ∧
    A.meanStage K n = rightSum L (1 / ((n:ℝ)+1)) ((n+1)*(n+1)) / A.rate ∧
    (∀ j H, A.capApprox K n j H = rightSum L (A.rate * H / j) j / A.rate) ∧
    error A.input.tail (K-1) q h n = tableError p (K-1) q h := by
  simp only [tableTail_samples, tableError_samples, Data.tailApprox, Data.meanStage,
    Data.capApprox, diagonal, and_self, implies_true]

end MGkQueue.TailOnly
