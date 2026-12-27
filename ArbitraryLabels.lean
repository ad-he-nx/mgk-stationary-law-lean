module

public import ArbitraryEvaluation

@[expose] public section

/-!
# Stationary labels for identical servers

A uniform random permutation identifies the current rank positions with
physical server names. Whenever residual workloads are sorted, we carry
the old names through that permutation. Conditionally on the input path
this is a permutation of the initial naming, so its uniform law persists.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.Arbitrary.Labelled

/-- Server name as a function of its current position in sorted order. -/
structure Labels (k : ℕ) where
  name : Equiv.Perm (Fin (k+1))
  deriving Fintype

variable {k : ℕ}

instance : MeasurableSpace (Labels k) := ⊤
instance : MeasurableSingletonClass (Labels k) := ⟨fun _ => trivial⟩
instance : Inhabited (Labels k) := ⟨⟨Equiv.refl _⟩⟩

def uniform (k : ℕ) : Measure (Labels k) :=
  (Fintype.card (Labels k) : ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure (uniform k) := by
  constructor
  rw [uniform, Measure.smul_apply, smul_eq_mul, ← Finset.coe_univ,
    Measure.count_apply_finset, Finset.card_univ]
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

lemma uniform_map (e : Equiv.Perm (Labels k)) : (uniform k).map e = uniform k := by
  apply Measure.ext_of_singleton
  intro a
  have he : e ⁻¹' ({a} : Set (Labels k)) = {e.symm a} := by
    ext b
    exact e.apply_eq_iff_eq_symm_apply
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton a),
    he, uniform, Measure.smul_apply, Measure.smul_apply,
    Measure.count_singleton, Measure.count_singleton]

/-- A permutation of positions acts bijectively on the list of names. -/
def carry (σ : Labels k) : Equiv.Perm (Labels k) where
  toFun l := ⟨σ.name.trans l.name⟩
  invFun l := ⟨σ.name.symm.trans l.name⟩
  left_inv := by
    rintro ⟨l⟩
    simp [← Equiv.trans_assoc]
  right_inv := by
    rintro ⟨l⟩
    simp [← Equiv.trans_assoc]

def sortLabels (v : Vec k) : Labels k := ⟨Tuple.sort v⟩

/-- Sorting uses the previous position for ties. This makes the
permutation itself measurable, in addition to the sorted vector. -/
lemma sortLabels_meas : Measurable (sortLabels (k := k)) := by
  apply measurable_to_countable'
  rintro ⟨σ⟩
  have he : sortLabels ⁻¹' ({⟨σ⟩} : Set (Labels k)) =
      (⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {v : Vec k | v (σ i) ≤ v (σ j)}) ∩
      (⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {v : Vec k | v (σ i) = v (σ j) → σ i ≤ σ j}) := by
    ext v
    simp only [mem_preimage, mem_singleton_iff, sortLabels, Labels.mk.injEq, mem_inter_iff,
      mem_iInter, mem_setOf_eq]
    rw [eq_comm, Tuple.eq_sort_iff]
    exact ⟨fun h => ⟨fun _ _ hij => h.1 hij, fun _ _ hij => h.2 hij⟩,
      fun h => ⟨fun {_ _} hij => h.1 _ _ hij, fun {_ _} hij => h.2 _ _ hij⟩⟩
  rw [he]
  refine MeasurableSet.inter (.iInter fun _ => .iInter fun _ => .iInter fun _ =>
    measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _))
    (.iInter fun i => .iInter fun j => .iInter fun _ => ?_)
  by_cases h : σ i ≤ σ j
  · simp [h]
  · simp only [h, imp_false]
    have heq : MeasurableSet {v : Vec k | v (σ i) = v (σ j)} :=
      measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)
    exact heq.compl

abbrev Sample (k : ℕ) := Arrivals.Path k × Labels k

variable (A : Data)

/-- Workloads after the current transition, indexed by prior rank,
before the new sort. -/
def after (w : Arrivals.Path k) : Vec k :=
  fun i => max (post ((fcfs k).work w.1) (A.rate * (w.2 0).1) i - size (A.rate * (w.2 0).2)) 0

lemma after_meas : Measurable (after (k := k) A) := by
  apply measurable_pi_lambda
  intro i
  have hm : Measurable (fun w : Arrivals.Path k => ((fcfs k).work w.1).val i) :=
    ((fcfs k).coord_meas i).comp measurable_fst
  unfold after post size
  split <;> fun_prop

def transition (p : Sample k) : Sample k :=
  (Arrivals.shift A p.1, carry (sortLabels (after A p.1)) p.2)

lemma carry_meas : Measurable (fun p : Sample k => carry (sortLabels (after A p.1)) p.2) :=
  (measurable_of_countable (fun p : Labels k × Labels k => carry p.1 p.2)).comp
    ((sortLabels_meas.comp (after_meas A)).prodMap measurable_id)

lemma transition_meas : Measurable (transition (k := k) A) :=
  ((Arrivals.shift_meas A).comp measurable_fst).prodMk (carry_meas A)

def law (k : ℕ) : Measure (Sample k) := (Arrivals.stationary A (k+1)).prod (uniform k)

variable (hs : A.offered < (↑(k+1 : ℕ) : ℝ))
include hs

theorem probability : IsProbabilityMeasure (law A k) := by
  haveI := Arrivals.stationary_prob A (Nat.succ_pos k) hs
  unfold law
  infer_instance

theorem transition_law :
    MeasurePreserving (transition A) (law A k) (law A k) := by
  haveI := Arrivals.stationary_prob A (Nat.succ_pos k) hs
  have hv : MeasurePreserving (Arrivals.shift A) (Arrivals.stationary A (k+1))
      (Arrivals.stationary A (k+1)) :=
    Arrivals.stationary_shift A (Nat.succ_pos k) hs 1
  exact hv.skew_product (g := fun w l => carry (sortLabels (after A w)) l)
    (carry_meas A) (.of_forall fun _ => uniform_map _)

end MGkQueue.Arbitrary.Labelled
