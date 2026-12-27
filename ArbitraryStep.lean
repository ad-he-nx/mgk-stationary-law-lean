module

public import CustomerEvaluation

@[expose] public section

/-!
# FCFS workloads on labelled servers

An arriving customer is allocated to any server with minimum remaining
work. No sorting convention, server numbering or rule for breaking ties
is imposed. Reindexing the servers after the update is optional. This
file proves the reduction to the ordered recursion path by path.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.Arbitrary

variable {K k : ℕ}

/-- A physical FCFS update. The delay is the work already assigned to
the selected server. Taking σ equal to the identity keeps fixed labels. -/
def Step (v v' : Fin K → ℝ) (s t w : ℝ) : Prop :=
  ∃ i : Fin K, (∀ j, v i ≤ v j) ∧ w = v i ∧
    ∃ σ : Equiv.Perm (Fin K), ∀ j,
      v' (σ j) = max (v j + (if j = i then s else 0) - t) 0

theorem Step.labelled {v v' : Fin K → ℝ} {s t w : ℝ} (i : Fin K)
    (hi : ∀ j, v i ≤ v j) (hw : w = v i)
    (hn : ∀ j, v' j = max (v j + (if j = i then s else 0) - t) 0) :
    Step v v' s t w :=
  ⟨i, hi, hw, Equiv.refl _, hn⟩

/-- Sorting physical coordinates without any change of units. -/
def ordered (v : Fin K → ℝ) := v ∘ Tuple.sort v

lemma ordered_perm (v : Fin K → ℝ) (σ : Equiv.Perm (Fin K)) :
    ordered (v ∘ σ) = ordered v := by
  let e := (Tuple.sort (v ∘ σ)).trans σ
  have he : Monotone (v ∘ e) := Tuple.monotone_sort (v ∘ σ)
  exact Tuple.comp_sort_eq_comp_iff_monotone.mpr he

lemma ordered_mono {v : Fin K → ℝ} (hv : Monotone v) : ordered v = v :=
  (Tuple.comp_sort_eq_comp_iff_monotone (f := v) (σ := Equiv.refl _) |>.mpr hv).symm

/-- A sorting permutation can always place the chosen server first. -/
theorem first_in_tie {v : Vec k} {i : Fin (k+1)} (hi : ∀ j, v i ≤ v j) :
    ∃ e : Equiv.Perm (Fin (k+1)), e 0 = i ∧ v ∘ e = ordered v := by
  let a := Tuple.sort v 0
  have ha : v a = v i := by
    obtain ⟨j,hj⟩ := (Tuple.sort v).surjective i
    exact le_antisymm ((Tuple.monotone_sort v (Fin.zero_le j)).trans_eq (congrArg v hj)) (hi a)
  have he (j : Fin (k+1)) : v (Equiv.swap a i j) = v j := by
    by_cases h : j = a
    · rw [h, Equiv.swap_apply_left, ha]
    by_cases h' : j = i
    · rw [h', Equiv.swap_apply_right, ha]
    rw [Equiv.swap_apply_of_ne_of_ne h h']
  exact ⟨(Tuple.sort v).trans (Equiv.swap a i), Equiv.swap_apply_left a i, funext fun _ => he _⟩

variable (A : Data)

/-- Place the workloads in the units of the rate-one recursion.
The positive part extends the map measurably to all real vectors. -/
def pack (v : Vec k) : Work k :=
  let u := fun j => A.rate * size (v j)
  ⟨ranked u, Tuple.monotone_sort u, fun _ => mul_nonneg A.positive.le (size_nn _)⟩

lemma pack_meas : Measurable (pack (k := k) A) := by
  unfold pack
  apply Measurable.subtype_mk
  apply ranked_meas.comp
  unfold size
  fun_prop

lemma pack_ordered (v : Vec k) : pack A (ordered v) = pack A v := by
  apply Subtype.ext
  exact ordered_perm (fun i => A.rate * size (v i)) (Tuple.sort v)

/-- Recover the ordered workloads in physical units. -/
def physical (z : Work k) : Vec k := fun i => z.val i / A.rate

lemma physical_meas : Measurable (physical (k := k) A) :=
  Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_subtype_coe).div_const _

lemma pack_val {v : Vec k} (hn : ∀ i, 0 ≤ v i) (j : Fin (k+1)) :
    (pack A v).val j = A.rate * ordered v j := by
  let u := fun i => A.rate * size (v i)
  have hm : Monotone (u ∘ Tuple.sort v) := by
    intro a b hab
    exact mul_le_mul_of_nonneg_left (max_le_max (Tuple.monotone_sort v hab) le_rfl) A.positive.le
  change (u ∘ Tuple.sort u) j = _
  rw [← Tuple.comp_sort_eq_comp_iff_monotone.mpr hm]
  exact congrArg (A.rate * ·) (max_eq_left (hn _))

lemma physical_pack {v : Vec k} (hn : ∀ i, 0 ≤ v i) : physical A (pack A v) = ordered v := by
  funext j
  rw [physical, pack_val A hn, mul_div_cancel_left₀ _ A.positive.ne']

lemma physical_sorted (z : Work k) : Monotone (physical A z) :=
  fun _ _ h => div_le_div_of_nonneg_right (z.2.1 h) A.positive.le

lemma pack_physical (z : Work k) : pack A (physical A z) = z := by
  have hn (i) : 0 ≤ physical A z i := div_nonneg (z.2.2 i) A.positive.le
  apply Subtype.ext
  funext j
  rw [pack_val A hn, ordered_mono (physical_sorted A z), physical, mul_div_cancel₀ _ A.positive.ne']

/-- The selected server, including any tie, gives the ordered update
and physical delay of the rate-one process. -/
theorem pack_step {v v' : Vec k} {s t w : ℝ} (hn : ∀ i, 0 ≤ v i)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (h : Step v v' s t w) :
    pack A v' = kw (pack A v) (A.rate*s, A.rate*t) ∧
      w = (pack A v).val 0 / A.rate := by
  obtain ⟨i,hi,hw,σ,hσ⟩ := h
  obtain ⟨e,he,hv⟩ := first_in_tie hi
  have hu (j : Fin (k+1)) : (pack A v).val j = A.rate * v (e j) := by
    rw [pack_val A hn, ← hv]; rfl
  constructor
  · let f := fun j => A.rate * size (v' j)
    let g := fun j => max (post (pack A v) (A.rate*s) j - size (A.rate*t)) 0
    have hg : f ∘ (e.trans σ) = g := by
      funext j
      have hji : e j = i ↔ j = 0 := by rw [← he, e.apply_eq_iff_eq]
      simp only [Function.comp_apply, Equiv.trans_apply, f, g, post, hu, hσ, hji,
        size, max_self, max_assoc, max_eq_left (mul_nonneg A.positive.le ht),
        max_eq_left (mul_nonneg A.positive.le hs), mul_max_of_nonneg _ _ A.positive.le,
        mul_zero, mul_add, mul_sub]
      split <;> simp
    apply Subtype.ext
    change ordered f = ordered g
    rw [← ordered_perm f (e.trans σ), hg]
  · rw [hu, he, mul_div_cancel_left₀ _ A.positive.ne', hw]

/-- Conversely the ordered dynamics themselves implement a physical
assignment. The inverse sorting permutation tracks the old labels. -/
theorem physical_step (z : Work k) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Step (physical A z) (physical A (kw z (A.rate*s, A.rate*t))) s t (z.val 0 / A.rate) := by
  let f := fun j => max (post z (A.rate*s) j - size (A.rate*t)) 0
  refine ⟨0, fun j => physical_sorted A z (Fin.zero_le j), rfl, (Tuple.sort f).symm, ?_⟩
  intro j
  change f ((Tuple.sort f) ((Tuple.sort f).symm j)) / A.rate =
    max (z.val j / A.rate + (if j = 0 then s else 0) - t) 0
  rw [Equiv.apply_symm_apply]
  apply (div_eq_iff A.positive.ne').mpr
  rw [mul_comm _ A.rate, mul_max_of_nonneg _ _ A.positive.le, mul_zero, mul_sub, mul_add,
    mul_div_cancel₀ _ A.positive.ne']
  simp only [f, post, size, max_eq_left (mul_nonneg A.positive.le hs),
    max_eq_left (mul_nonneg A.positive.le ht)]
  split <;> simp

end MGkQueue.Arbitrary
