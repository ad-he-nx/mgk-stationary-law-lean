module

public import ArbitraryLabels

@[expose] public section

/-!
# An explicit stationary queue with permanent server labels

Only the ordering of the list of names changes. Each server keeps its
own work. The labelled process and the ordered process are run on the
same input, with pathwise equality of the waits for every arrival.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.Arbitrary

variable {k : ℕ}

/-- In physical time the ranked transition depends only on the current
ranked work and the input pair, including in the case of tied minima. -/
lemma Step.ranked_transition {v v' : Vec k} {s t w : ℝ} (h : Step v v' s t w) :
    w = ordered v 0 ∧ ordered v' = ordered (fun j =>
      max (ordered v j + (if j = 0 then s else 0) - t) 0) := by
  obtain ⟨i,hi,hw,σ,hσ⟩ := h
  obtain ⟨e,he,hv⟩ := first_in_tie hi
  rw [← hv]
  refine ⟨hw.trans (congrArg v he).symm, ?_⟩
  rw [← ordered_perm v' (e.trans σ)]
  apply congrArg ordered
  funext j
  simp only [Function.comp_apply, Equiv.trans_apply, hσ, ← he, Equiv.apply_eq_iff_eq]

/-- Pathwise uniqueness on common input. Neither stochastic assumptions
nor consistency between the two tie-breaking rules are required. -/
theorem paths_agree {v u : ℕ → Vec k} {s t w w' : ℕ → ℝ}
    (h₀ : ordered (v 0) = ordered (u 0))
    (hv : ∀ n, Step (v n) (v (n+1)) (s n) (t n) (w n))
    (hu : ∀ n, Step (u n) (u (n+1)) (s n) (t n) (w' n)) :
    ∀ n, ordered (v n) = ordered (u n) ∧ w n = w' n := by
  have hr (n : ℕ) : ordered (v n) = ordered (u n) := by
    induction n with
    | zero => exact h₀
    | succ n ih => rw [(hv n).ranked_transition.2, (hu n).ranked_transition.2, ih]
  intro n
  exact ⟨hr n, by rw [(hv n).ranked_transition.1, (hu n).ranked_transition.1, hr]⟩

namespace Labelled

variable (A : Data)

/-- Read physical workloads by server name, irrespective of rank. -/
def read (z : Labels k × State k) : Vec k := workloads A z.2 ∘ z.1.name.symm

def levels (p : Sample k) := read A (p.2, p.1.1)

def chosen (n : ℕ) (p : Sample k) := ((transition A)^[n] p).2.name 0

def queue (k : ℕ) : Queue (k+1) (Sample k) where
  before n p := levels A ((transition A)^[n] p)
  service n p := Arrivals.service n p.1
  gap n p := Arrivals.gapTime n p.1
  waiting n p := Arrivals.waits A n p.1

lemma read_meas : Measurable (read (k := k) A) := by
  apply measurable_from_prod_countable_right
  intro l
  exact Measurable.of_eval fun i =>
    (measurable_pi_apply (l.name.symm i)).comp (workloads_meas (k := k) A)

lemma levels_meas : Measurable (levels (k := k) A) :=
  (read_meas A).comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))

lemma chosen_meas (n : ℕ) : Measurable (chosen (k := k) A n) :=
  (measurable_of_countable (fun l : Labels k => l.name 0)).comp
    (measurable_snd.comp ((transition_meas A).iterate n))

lemma input_projection (n : ℕ) (p : Sample k) :
    ((transition A)^[n] p).1 = (Arrivals.shift A)^[n] p.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', transition]
    exact congrArg (Arrivals.shift A) ih

lemma current_mark (n : ℕ) (p : Sample k) :
    ((transition A)^[n] p).1.2 0 = (queue A k).marks n p := by
  rw [input_projection, Arrivals.shifted_marks]
  rfl

theorem ordered_path (n : ℕ) (p : Sample k) :
    (queue A k).sorted n p = workloads A (Arrivals.state A n p.1) := by
  let z := (transition A)^[n] p
  change ordered (workloads A z.1.1 ∘ z.2.name.symm) = _
  have hm : Monotone (workloads A z.1.1) := physical_sorted A _
  rw [ordered_perm, ordered_mono hm]
  exact congrArg (fun w : Arrivals.Path k => workloads A w.1) (input_projection A n p)

theorem wait_path (n : ℕ) (p : Sample k) :
    (queue A k).waiting n p = Arrivals.startTime A n p.1 - Arrivals.epoch n p.1 :=
  reference_wait A k n p.1

theorem minimizing (n : ℕ) (p : Sample k) (j : Fin (k+1)) :
    (queue A k).before n p (chosen A n p) ≤ (queue A k).before n p j := by
  let z := (transition A)^[n] p
  change physical A ((fcfs k).work z.1.1) (z.2.name.symm (z.2.name 0)) ≤
    physical A ((fcfs k).work z.1.1) (z.2.name.symm j)
  rw [Equiv.symm_apply_apply]
  exact physical_sorted A _ (Fin.zero_le _)

theorem wait_chosen (n : ℕ) (p : Sample k) :
    (queue A k).waiting n p = (queue A k).before n p (chosen A n p) := by
  let z := (transition A)^[n] p
  change wait A (Arrivals.state A n p.1) = workloads A z.1.1 (z.2.name.symm (z.2.name 0))
  rw [Equiv.symm_apply_apply]
  exact congrArg (fun w : Arrivals.Path k => wait A w.1) (input_projection A n p).symm

lemma same_server (p : Sample k) (j : Fin (k+1)) :
    levels A (transition A p) j = after A p.1 (p.2.name.symm j) / A.rate := by
  let f := after A p.1
  change f (Tuple.sort f ((Tuple.sort f).symm (p.2.name.symm j))) / A.rate = _
  rw [Equiv.apply_symm_apply]

private lemma one_step (p : Sample k) (hs : 0 ≤ (p.1.2 0).1) (ht : 0 ≤ (p.1.2 0).2)
    (j : Fin (k+1)) :
    levels A (transition A p) j =
      max (levels A p j + (if j = p.2.name 0 then (p.1.2 0).1 else 0) - (p.1.2 0).2) 0 := by
  rw [same_server]
  have hi : p.2.name.symm j = 0 ↔ j = p.2.name 0 := p.2.name.symm_apply_eq
  apply (div_eq_iff A.positive.ne').mpr
  rw [mul_comm _ A.rate, mul_max_of_nonneg _ _ A.positive.le, mul_zero, mul_sub, mul_add]
  simp only [after, post, hi, size, max_eq_left (mul_nonneg A.positive.le hs),
    max_eq_left (mul_nonneg A.positive.le ht), levels, read, workloads, Function.comp_apply,
    physical, mul_div_cancel₀ _ A.positive.ne']
  split <;> simp

/-- Fixed labels, without any permutation on the right or left. -/
theorem labelled_update (n : ℕ) (p : Sample k) (hs : 0 ≤ (queue A k).service n p)
    (ht : 0 ≤ (queue A k).gap n p) (j : Fin (k+1)) :
    (queue A k).before (n+1) p j =
      max ((queue A k).before n p j +
        (if j = chosen A n p then (queue A k).service n p else 0) - (queue A k).gap n p) 0 := by
  let z := (transition A)^[n] p
  have he : z.1.2 0 = (queue A k).marks n p := current_mark A n p
  have h := one_step A z (by rw [he]; exact hs) (by rw [he]; exact ht) j
  rw [he] at h
  change levels A ((transition A)^[n+1] p) j = _
  rw [Function.iterate_succ_apply']
  exact h

variable (hs : A.offered < (↑(k+1 : ℕ) : ℝ))
include hs

/-- The state with its server names is fresh with respect to the full
future stream. The factorization includes the independent naming law. -/
theorem joint (n : ℕ) :
    MeasurePreserving
      (fun p : Sample k => ((((transition A)^[n] p).2, ((transition A)^[n] p).1.1),
        ((transition A)^[n] p).1.2)) (law A k)
      (((uniform k).prod (A.stationaryFCFS (k+1))).prod (Stream.law (Arrivals.marks A))) := by
  haveI := Arrivals.stationary_prob A (Nat.succ_pos k) hs
  haveI : IsProbabilityMeasure (A.stationaryFCFS (k+1)) :=
    (fcfs k).stationary_prob _ (A.stable (Nat.succ_pos k) hs)
  haveI : SFinite (A.stationaryFCFS (k+1)) := inferInstance
  have he := (transition_law A hs).iterate n
  exact (MeasurePreserving.symm _ (measurePreserving_prodAssoc (uniform k)
    (A.stationaryFCFS (k+1)) (Stream.law (Arrivals.marks A)))).comp
      (Measure.measurePreserving_swap.comp he)

theorem fresh (n : ℕ) :
    IndepFun ((queue A k).before n) ((queue A k).marks n) (law A k) := by
  haveI := probability A hs
  haveI : IsProbabilityMeasure (A.stationaryFCFS (k+1)) :=
    (fcfs k).stationary_prob _ (A.stable (Nat.succ_pos k) hs)
  have h := (Stream.indep_joint (joint A hs n)).comp (read_meas A) (measurable_pi_apply 0)
  rw [show (queue A k).marks n = (fun p : Sample k => ((transition A)^[n] p).1.2 0)
    from funext fun p => (current_mark A n p).symm]
  exact h

/-- The workload vector is stationary with the original labels retained. -/
theorem raw_law (n : ℕ) :
    (law A k).map ((queue A k).before n) = (law A k).map (levels A) := by
  have h := (transition_law A hs).iterate n
  change (law A k).map (levels A ∘ (transition A)^[n]) = _
  rw [← Measure.map_map (levels_meas A) h.measurable, h.map_eq]

theorem stationary : (queue A k).Stationary A (law A k) := by
  haveI : IsProbabilityMeasure (A.stationaryFCFS (k+1)) :=
    (fcfs k).stationary_prob _ (A.stable (Nat.succ_pos k) hs)
  have hp : MeasurePreserving Prod.fst (law A k) (Arrivals.stationary A (k+1)) :=
    measurePreserving_fst
  apply Queue.of_labelled
  · intro n
    exact (levels_meas A).comp ((transition_meas A).iterate n)
  · intro n
    exact .of_forall fun p _ => div_nonneg
      (((fcfs k).work ((transition A)^[n] p).1.1).2.2 _) A.positive.le
  · intro n
    exact (Arrivals.mark_law A (A.stationaryFCFS (k+1)) n).comp hp
  · exact fresh A hs
  · intro n
    exact (raw_law A hs _).trans (raw_law A hs _).symm
  · intro n
    filter_upwards [hp.quasiMeasurePreserving.ae
      (Arrivals.valid_marks A (A.stationaryFCFS (k+1)))] with p hv
    exact ⟨chosen A n p, minimizing A n p, wait_chosen A n p,
      labelled_update A n p (hv n).1 (hv n).2.le⟩

/-- In the explicit realization, the physical workloads with permanent
server labels are stationary. Simultaneously at all arrivals, the chosen
server has minimal work and its own workload is charged for the service. -/
theorem fixed_labels (hK : 2 ≤ k+1) :
    IsProbabilityMeasure (law A k) ∧
    (queue A k).Stationary A (law A k) ∧
    (∀ n, (law A k).map ((queue A k).before n) = (law A k).map ((queue A k).before 0)) ∧
    (∀ᵐ p ∂law A k, ∀ n,
      (∀ j, (queue A k).before n p (chosen A n p) ≤ (queue A k).before n p j) ∧
      (queue A k).waiting n p = (queue A k).before n p (chosen A n p) ∧
      ∀ j, (queue A k).before (n+1) p j =
        max ((queue A k).before n p j +
          (if j = chosen A n p then (queue A k).service n p else 0) - (queue A k).gap n p) 0) ∧
    Answers (queue A k) (law A k) A := by
  haveI := probability A hs
  have h := stationary A hs
  refine ⟨inferInstance, h, raw_law A hs, ?_, universality hK hs h⟩
  haveI : IsProbabilityMeasure (A.stationaryFCFS (k+1)) :=
    (fcfs k).stationary_prob _ (A.stable (Nat.succ_pos k) hs)
  have hp : MeasurePreserving Prod.fst (law A k) (Arrivals.stationary A (k+1)) :=
    measurePreserving_fst
  filter_upwards [hp.quasiMeasurePreserving.ae
    (Arrivals.valid_marks A (A.stationaryFCFS (k+1)))] with p hv
  exact fun n => ⟨minimizing A n p, wait_chosen A n p,
    labelled_update A n p (hv n).1 (hv n).2.le⟩

end Labelled
end MGkQueue.Arbitrary
