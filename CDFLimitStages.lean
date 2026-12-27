module

public import PhysicalCDFInput
public import RationalMean
public import TailOnlyTable

@[expose] public section

/-!
# Finite lower tables from the physical service CDF alone

At stage n the grid uses only increments of d at nodes up to (n+1)².
Clipping the normalized service there shifts the table entries by a
common constant and leaves all grid weights unchanged. The clipped load
is a bounded expectation computable from a rate name and a CDF name.
-/

open Filter Topology MeasureTheory
namespace MGkQueue.RationalGrid.CDFOnly

/-- Name of a capped normalized service expectation at an inexact rate. -/
def cap (g : Oracle) (r : Name) (x : ℚ) : Name :=
  monoEval r (fun q => PhysicalCDF.cap g q x)

variable {A : Data} {g : Oracle} {r : Name}

theorem cap_spec (hr : Names r A.rate) (hg : CDFNames g A.G) {x : ℚ} (hx : 0 ≤ x) :
    Names (cap g r x) (A.offered - A.input.tail x) := by
  have hx' : (0:ℝ) ≤ x := by exact_mod_cast hx
  rw [A.tail_query hx', sub_sub_cancel]
  let f := fun t s : ℝ => min (size (t*s)) (x:ℝ)
  have fm (t : ℝ) : Measurable (f t) := by unfold f size; fun_prop
  have fp (t s : ℝ) : 0 ≤ f t s := le_min (size_nn _) hx'
  have fb (t s : ℝ) : f t s ≤ x := min_le_right _ _
  have fi (t : ℝ) : Integrable (f t) A.G := bounded_int (fm t) (fp t) (fb t)
  apply monoEval_spec (F := fun t => ∫ s, f t s ∂A.G) hr
    (fun q => PhysicalCDF.cap_spec A.nonnegative hg q x)
  · intro t u htu
    apply integral_mono_ae (fi t) (fi u)
    filter_upwards [A.nonnegative] with s hs
    exact min_le_min (max_le_max (mul_le_mul_of_nonneg_right htu hs) le_rfl) le_rfl
  · apply continuousAt_of_dominated (F := f) (bound := fun _ => (x:ℝ))
    · exact .of_forall fun t => (fm t).aestronglyMeasurable
    · exact .of_forall fun t => .of_forall fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (fp _ _)]
        exact fb _ _
    · exact integrable_const _
    · exact .of_forall fun s => by unfold f size; fun_prop

theorem clip_tail (D : Input) {R x : ℝ} (hR : 0 ≤ R) (hx : 0 ≤ x) :
    (D.clip R).tail x = D.tail (min R x) - D.tail R := by
  rw [(D.clip R).tail_bounded_query hx, D.tail_bounded_query (le_min hR hx), D.clip_load hR]
  have hm : Measurable (fun s => min (size s) x) := by unfold size; fun_prop
  change D.load - D.tail R - (∫ s, min (size s) x ∂D.G.map (fun s => min s R)) = _
  rw [integral_map (by fun_prop) hm.aestronglyMeasurable]
  simp_rw [Input.size_clip hR, min_assoc]
  ring

/-- Only bounded quadratures enter this integrated-tail oracle. -/
def clipped (g : Oracle) (r : Name) (R : ℚ) : Oracle :=
  fromCaps (cap g r R) (fun x => cap g r (min R x))

theorem clipped_spec (hr : Names r A.rate) (hg : CDFNames g A.G) {R : ℚ} (hR : 0 ≤ R) :
    Presents (clipped g r R) (A.input.clip R) := by
  intro x hx
  have he := (cap_spec hr hg hR).sub (cap_spec hr hg (le_min hR hx))
  rw [Rat.cast_min, sub_sub_sub_cancel_left] at he
  rw [clip_tail A.input (by exact_mod_cast hR) (by exact_mod_cast hx)]
  exact he

section
open TailOnly

private lemma levels_same (D : Input) (n : ℕ) :
    tableLevels (samples (D.clip (((n:ℝ)+1)^2)).tail n) =
      tableLevels (samples D.tail n) := by
  funext i
  unfold tableLevels
  split
  · rename_i hi
    split
    · rfl
    · have h : i-1 ≤ 2 * count n := (Nat.sub_le _ _).trans hi
      rw [entry_samples _ h, entry_samples _ h, entry_samples _ hi, entry_samples _ hi,
        clip_tail D (sq_nonneg _) (node_nn _ _), clip_tail D (sq_nonneg _) (node_nn _ _),
        min_eq_right (node_upper h), min_eq_right (node_upper hi), sub_sub_sub_cancel_right]
  · rfl

private lemma run_same (D : Input) (n : ℕ) (x : ℝ) (m : ℕ) {k : ℕ} (v : Work k) :
    tableRun (samples (D.clip (((n:ℝ)+1)^2)).tail n) x m v =
      tableRun (samples D.tail n) x m v := by
  induction m generalizing v with
  | zero => rw [tableRun, tableRun, levels_same]
  | succ m ih => simp only [tableRun, levels_same, ih]

theorem grid_same (D : Input) (k n : ℕ) :
    (D.clip (((n:ℝ)+1)^2)).gridTail k n = D.gridTail k n := by
  rw [← tableTail_samples, ← tableTail_samples]
  funext x
  exact run_same D n x n (idle k)

end

/-- One oracle for all entries of the nth table. -/
def row (g : Oracle) (r : Name) (n : ℕ) : Oracle := clipped g r (((n:ℚ)+1)^2)

theorem tail_spec (hr : Names r A.rate) (hg : CDFNames g A.G) (k n : ℕ)
    {x : Name} {t : ℝ} (hx : Names x t) :
    Names (Frontier.mergedTail (row g r n) k n x) (A.input.gridTail k n t) := by
  have he := Frontier.mergedTail_spec (clipped_spec hr hg (sq_nonneg ((n:ℚ)+1))) k n hx
  rw [Rat.cast_pow, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, grid_same] at he
  exact he

theorem stage_spec (hr : Names r A.rate) (hg : CDFNames g A.G) (K n : ℕ) :
    Names (stage (row g r n) (K-1) n r) (A.meanStage K n) := by
  let f := fun j => Frontier.mergedTail (row g r n) (K-1) n (fun _ => Box.point (node n j))
  let v := fun j : ℕ => A.input.gridTail (K-1) n (((j:ℝ)+1) * (1 / ((n:ℝ)+1)))
  have hh (j : ℕ) : Names (f j) (v j) := by
    have hu := tail_spec hr hg (K-1) n (Names.point (node n j))
    simp only [node, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Rat.cast_div] at hu
    exact hu
  have hc : Names (fun _ => Box.point (1 / ((n:ℚ)+1))) (1 / ((n:ℝ)+1)) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast] using
      Names.point (1 / ((n:ℚ)+1))
  have hs := Names.sum (f := f) (g := v) ((n+1)*(n+1)) (fun j _ => hh j)
  exact (hc.mul hs).div hr A.positive

end MGkQueue.RationalGrid.CDFOnly
