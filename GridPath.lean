module

public import MGkQueue

@[expose] public section

/-!
# Conditional waiting probabilities and perturbations of the FCFS recursion

The state may contain additional information. The calculation uses
only its ordered workload projection. We first remove the final
exponential gap analytically. Next we compare two Kiefer--Wolfowitz
updates starting from ordered, nearby workloads. A capped gap shorter
than the true gap is harmless when the cap clears the rounded state.
-/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace MGkQueue.Grid

variable {k : ℕ}

/-! ## Exact future event probability -/

def future (D : Input) (x : ℝ) : ℕ → Work k → ℝ
  | 0 => fun v => above x (v.val 0)
  | n+1 => fun v => ∫ z, future D x n (kw v z) ∂D.marks

lemma future_meas (D : Input) (x : ℝ) (n : ℕ) :
    Measurable (future (k := k) D x n) := by
  induction n with
  | zero =>
    rw [future]
    exact (above_meas x).comp ((measurable_pi_apply (0 : Fin (k+1))).comp
      measurable_subtype_coe)
  | succ n ih =>
    rw [future]
    exact (StronglyMeasurable.integral_prod_right' (ν := D.marks)
      (ih.comp kw_meas).stronglyMeasurable).measurable

lemma future_nn (D : Input) (x : ℝ) (n : ℕ) (v : Work k) :
    0 ≤ future D x n v := by
  induction n generalizing v with
  | zero => rw [future]; exact above_nn _ _
  | succ n ih =>
    rw [future]
    exact integral_nonneg (fun _ => ih _)

lemma future_le (D : Input) (x : ℝ) (n : ℕ) (v : Work k) :
    future D x n v ≤ 1 := by
  induction n generalizing v with
  | zero => rw [future]; exact above_le _ _
  | succ n ih =>
    have hi : Integrable (fun z => future D x n (kw v z)) D.marks :=
      bounded_int ((future_meas _ _ _).comp ((workload k).section_meas v))
        (fun _ => future_nn _ _ _ _) (fun _ => ih _)
    rw [future]
    exact (integral_mono hi (integrable_const (1 : ℝ)) (fun _ => ih _)).trans_eq (avg_const _)

lemma future_comp_int {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {g : X → Work k} (hg : Measurable g)
    (D : Input) (x : ℝ) (n : ℕ) :
    Integrable (fun z => future D x n (g z)) μ :=
  bounded_int ((future_meas D x n).comp hg) (fun _ => future_nn _ _ _ _)
    (fun _ => future_le _ _ _ _)

lemma future_add {X : Type*} [MeasurableSpace X] (M : Model k X) (D : Input) (x : ℝ)
    (m n : ℕ) :
    (∫ v, future D x n (M.work v) ∂M.law D m) =
      ∫ v, above x (M.W v) ∂M.law D (m+n) := by
  induction n generalizing m with
  | zero => simp [future, Model.W]
  | succ n ih =>
    rw [show m + (n+1) = m+1+n by omega, ← ih (m+1),
      M.expect_step D m (f := fun v => future D x n (M.work v))
        ((future_meas _ _ _).comp M.obs) (future_comp_int M.obs D x n)]
    simp only [future, M.project]

theorem future_idle {X : Type*} [MeasurableSpace X] (M : Model k X) (D : Input)
    (x : ℝ) (n : ℕ) :
    future D x n (idle k) = ∫ v, above x (M.W v) ∂M.law D n := by
  have he := future_add M D x 0 n
  rw [Nat.zero_add, Model.law, integral_dirac' (fun v => future D x n (M.work v)) _
    ((future_meas D x n).comp M.obs).stronglyMeasurable, (M.reset _).2 rfl] at he
  exact he

/-! ## Exactly integrating the final gap -/

def bottom (v : Work k) (s : ℝ) := ranked (post v s) 0

lemma ranked_min_le (v : Vec k) (i : Fin (k+1)) : ranked v 0 ≤ v i := by
  obtain ⟨j, rfl⟩ := (Tuple.sort v).surjective i
  exact Tuple.monotone_sort v (Fin.zero_le j)

lemma kw_min (v : Work k) (s t : ℝ) :
    (kw v (s,t)).val 0 = max (bottom v s - size t) 0 := by
  let u := fun i => max (post v s i - size t) 0
  change ranked u 0 = _
  apply le_antisymm
  · exact ranked_min_le u (Tuple.sort (post v s) 0)
  · exact max_le_max (sub_le_sub (ranked_min_le (post v s) (Tuple.sort u 0)) le_rfl) le_rfl

def smooth (x u : ℝ) := 1 - Real.exp (-excess x u)

lemma smooth_nn (x u : ℝ) : 0 ≤ smooth x u :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (excess_nn _ _)))

lemma smooth_le (x u : ℝ) : smooth x u ≤ 1 :=
  sub_le_self _ (Real.exp_pos _).le

lemma smooth_mono (x : ℝ) : Monotone (smooth x) := by
  intro u v huv
  exact sub_le_sub le_rfl (Real.exp_le_exp.mpr (neg_le_neg (excess_mono x huv)))

lemma smooth_shift (x : ℝ) {u v d : ℝ} (hd : 0 ≤ d) (hu : u ≤ v + d) :
    smooth x u ≤ smooth x v + d := by
  have h : excess x u ≤ excess x v + d := by
    apply max_le
    · linarith [show v-x ≤ excess x v from le_max_left _ _]
    · exact add_nonneg (excess_nn _ _) hd
  unfold smooth
  rw [← min_mean (excess_nn x u), ← min_mean (excess_nn x v)]
  have he : (∫ t, min (size t) (excess x v) + d ∂gap) =
      (∫ t, min (size t) (excess x v) ∂gap) + d := by
    rw [integral_add (min_int (excess_nn _ _)) (integrable_const _), avg_const]
  rw [← he]
  apply integral_mono (min_int (excess_nn _ _)) ((min_int (excess_nn _ _)).add (integrable_const _))
  intro t
  change min (size t) (excess x u) ≤ min (size t) (excess x v) + d
  by_cases ht : size t ≤ excess x v
  · rw [min_eq_left ht]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right hd)
  · rw [min_eq_right (le_of_not_ge ht)]
    exact (min_le_right _ _).trans h

lemma smooth_gap {x : ℝ} (hx : 0 ≤ x) (u : ℝ) :
    (∫ t, above x (max (u - size t) 0) ∂gap) = smooth x u := by
  by_cases h : x < u
  · have hy := sub_pos.mpr h
    have eq : (fun t => above x (max (u - size t) 0)) =
        (Iio (u-x)).indicator (1 : ℝ → ℝ) := by
      funext t
      have iff : x < max (u-size t) 0 ↔ t < u-x := by
        simp only [lt_max_iff, not_lt.mpr hx, or_false, size]
        rw [lt_sub_comm, max_lt_iff]
        exact and_iff_left hy
      simp only [above, iff, indicator, mem_Iio, Pi.one_apply]
    rw [eq, integral_indicator_one measurableSet_Iio, gap_lt hy.le, smooth,
      excess, max_eq_left hy.le]
  · have hh : ∀ t, max (u - size t) 0 ≤ x := fun t =>
      max_le ((sub_le_self _ (size_nn _)).trans (le_of_not_gt h)) hx
    simp [above, fun t => not_lt.mpr (hh t), smooth, excess,
      max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]

lemma future_step (D : Input) (x : ℝ) (n : ℕ) (v : Work k) :
    future D x (n+1) v =
      ∫ s, ∫ t, future D x n (kw v (s,t)) ∂gap ∂D.G := by
  rw [future, Input.marks]
  exact integral_prod _ (future_comp_int ((workload k).section_meas v) D x n)

lemma future_one (D : Input) {x : ℝ} (hx : 0 ≤ x) (v : Work k) :
    future D x 1 v = ∫ s, smooth x (bottom v s) ∂D.G := by
  rw [future_step]
  simp_rw [future, kw_min, smooth_gap hx]


lemma future_step_int (D : Input) (x : ℝ) (n : ℕ) (v : Work k) :
    Integrable (fun s => ∫ t, future D x n (kw v (s,t)) ∂gap) D.G := by
  have hi : Integrable (fun z => future D x n (kw v z)) (D.G.prod gap) :=
    future_comp_int ((workload k).section_meas v) D x n
  exact hi.integral_prod_left

lemma future_one_int (D : Input) {x : ℝ} (hx : 0 ≤ x) (v : Work k) :
    Integrable (fun s => smooth x (bottom v s)) D.G := by
  have hi := future_step_int D x 0 v
  simp_rw [future, kw_min, smooth_gap hx] at hi
  exact hi

lemma future_gap_int (D : Input) (x : ℝ) (n : ℕ) (v : Work k) (s : ℝ) :
    Integrable (fun t => future D x n (kw v (s,t))) gap :=
  future_comp_int ((workload k).gap_meas v s) D x n

/-! ## Deterministic perturbation estimates -/

/-- Sorting does not increase a uniform one-sided error. -/
lemma rank_shift {v q : Vec k} {d : ℝ} (h : ∀ i, v i ≤ q i + d)
    (i : Fin (k+1)) : ranked v i ≤ ranked q i + d := by
  apply (rank_test v i _).2
  exact lt_of_lt_of_le ((rank_test q i _).1 le_rfl)
    (Fintype.card_subtype_mono _ _ fun j hj => (h j).trans (add_le_add_left hj d))

lemma post_le {q v : Work k} {y s : ℝ} (hq : q ≤ v) (hy : size y ≤ size s) :
    post q y ≤ post v s := by
  intro i
  apply add_le_add (hq i)
  split
  · exact hy
  · exact le_rfl

lemma post_shift {q v : Work k} {s y d a : ℝ}
    (hv : ∀ i, v.val i ≤ q.val i + d) (ha : 0 ≤ a)
    (hs : size s ≤ size y + a) (i : Fin (k+1)) :
    post v s i ≤ post q y i + (d + a) := by
  unfold post
  split <;> linarith [hv i]

/-- Comparison after draining. A rounded gap shorter than the true gap
still clears every branch if its length is at least `S`. The bound on
the rounded state reserves space `L` for the remaining insertions. -/
lemma kw_order {q v : Work k} {s y t u L R S : ℝ}
    (hq : q ≤ v) (hy : size y ≤ size s) (hR : size y ≤ R) (hL : 0 ≤ L)
    (hcap : ∀ i, q.val i + (L + R) ≤ S)
    (hu : size t ≤ size u ∨ S ≤ size u) :
    kw q (y,u) ≤ kw v (s,t) ∧ ∀ i, (kw q (y,u)).val i + L ≤ S := by
  let w := fun i => max (post q y i - size u) 0
  have hpost (i : Fin (k+1)) : post q y i + L ≤ S := by
    unfold post
    split <;> linarith [hcap i, size_nn y]
  constructor
  · change ranked w ≤ ranked (fun i => max (post v s i - size t) 0)
    apply ranked_mono
    intro i
    rcases hu with hu | hu
    · exact max_le_max (sub_le_sub (post_le hq hy i) hu) le_rfl
    · have hclear : post q y i - size u ≤ 0 := by linarith [hpost i]
      exact (max_le hclear le_rfl).trans (le_max_right _ _)
  · intro i
    change w (Tuple.sort w i) + L ≤ S
    set j := Tuple.sort w i
    have hw : w j ≤ post q y j :=
      max_le (sub_le_self _ (size_nn _)) (post_nn _ _ _)
    exact (add_le_add hw le_rfl).trans (hpost j)

/-- The slack increases by at most the sum of the two rounding errors. -/
lemma kw_shift {q v : Work k} {s y t u d a h : ℝ}
    (hd : 0 ≤ d) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hv : ∀ i, v.val i ≤ q.val i + d)
    (hs : size s ≤ size y + a) (hu : size u ≤ size t + h)
    (i : Fin (k+1)) :
    (kw v (s,t)).val i ≤ (kw q (y,u)).val i + (d + a + h) := by
  change ranked (fun j => max (post v s j - size t) 0) i ≤
    ranked (fun j => max (post q y j - size u) 0) i + (d + a + h)
  apply rank_shift
  intro j
  apply max_le
  · linarith [post_shift hv ha hs j, le_max_left (post q y j - size u) (0:ℝ)]
  · exact add_nonneg (le_max_right _ _) (add_nonneg (add_nonneg hd ha) hh)

end MGkQueue.Grid

