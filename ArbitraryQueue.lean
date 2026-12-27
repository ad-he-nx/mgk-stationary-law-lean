module

public import ArbitraryStep

@[expose] public section

/-!
# A stationary queue on an arbitrary probability space

The hypotheses refer only to physical workloads, the next service and
interarrival time, and the customer's waiting time. Independence of each
fresh pair from the current state and stationarity of sorted marginals
suffice for identification. The hypotheses do not prescribe a law for
the workloads or a distribution for the waits.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.Arbitrary

/-- All four processes are in physical units. At the arrival of customer n,
`before n ω i` is the duration of work assigned to server i from earlier
customers. `gap n` ends at the next arrival. -/
structure Queue (K : ℕ) (Ω : Type*) where
  before : ℕ → Ω → Fin K → ℝ
  service : ℕ → Ω → ℝ
  gap : ℕ → Ω → ℝ
  waiting : ℕ → Ω → ℝ

variable {K k : ℕ} {Ω : Type*} [MeasurableSpace Ω]

namespace Queue

def marks (Q : Queue K Ω) (n : ℕ) (ω : Ω) : ℝ × ℝ :=
  (Q.service n ω, Q.gap n ω)

def sorted (Q : Queue K Ω) (n : ℕ) (ω : Ω) := ordered (Q.before n ω)

/-- Marginal hypotheses for a stationary pre-arrival FCFS system.
The choice of minimizer in `update` need not follow any particular rule. -/
structure Stationary (Q : Queue K Ω) (A : Data) (P : Measure Ω) : Prop where
  measurable : ∀ n, Measurable (Q.before n)
  nonnegative : ∀ n, ∀ᵐ ω ∂P, ∀ i, 0 ≤ Q.before n ω i
  input : ∀ n, MeasurePreserving (Q.marks n) P (A.G.prod (expMeasure A.rate))
  fresh : ∀ n, IndepFun (Q.before n) (Q.marks n) P
  invariant : ∀ n, P.map (Q.sorted (n+1)) = P.map (Q.sorted n)
  update : ∀ n, ∀ᵐ ω ∂P, Step (Q.before n ω) (Q.before (n+1) ω)
    (Q.service n ω) (Q.gap n ω) (Q.waiting n ω)

variable {A : Data} {P : Measure Ω}

lemma ordered_meas : Measurable (ordered (K := K)) := by
  cases K with
  | zero => exact Measurable.of_eval fun i => Fin.elim0 i
  | succ k => exact ranked_meas

/-- A direct introduction rule for ordinary fixed server labels.
In particular the stationarity condition here is on the raw vector. -/
theorem of_labelled {Q : Queue K Ω}
    (hm : ∀ n, Measurable (Q.before n))
    (hn : ∀ n, ∀ᵐ ω ∂P, ∀ i, 0 ≤ Q.before n ω i)
    (hi : ∀ n, MeasurePreserving (Q.marks n) P (A.G.prod (expMeasure A.rate)))
    (hf : ∀ n, IndepFun (Q.before n) (Q.marks n) P)
    (he : ∀ n, P.map (Q.before (n+1)) = P.map (Q.before n))
    (hu : ∀ n, ∀ᵐ ω ∂P, ∃ i : Fin K,
      (∀ j, Q.before n ω i ≤ Q.before n ω j) ∧ Q.waiting n ω = Q.before n ω i ∧
        ∀ j, Q.before (n+1) ω j =
          max (Q.before n ω j + (if j = i then Q.service n ω else 0) - Q.gap n ω) 0) :
    Q.Stationary A P := by
  refine ⟨hm, hn, hi, hf, ?_, ?_⟩
  · intro n
    change P.map (ordered ∘ Q.before (n+1)) = P.map (ordered ∘ Q.before n)
    rw [← Measure.map_map ordered_meas (hm _), ← Measure.map_map ordered_meas (hm n), he]
  · intro n
    filter_upwards [hu n] with ω h
    obtain ⟨i,hl,hw,hv⟩ := h
    exact Step.labelled i hl hw hv

variable {Q : Queue (k+1) Ω}

def normalized (Q : Queue (k+1) Ω) (A : Data) (n : ℕ) : Ω → Work k :=
  pack A ∘ Q.before n

def scaledMarks (Q : Queue (k+1) Ω) (A : Data) (n : ℕ) :=
  Prod.map A.scale A.scale ∘ Q.marks n

namespace Stationary

variable (h : Q.Stationary A P)
include h

lemma norm_meas (n : ℕ) : Measurable (Q.normalized A n) :=
  (pack_meas A).comp (h.measurable n)

lemma scaled_law (n : ℕ) : MeasurePreserving (Q.scaledMarks A n) P A.input.marks :=
  (MeasurePreserving.mk (A.scale_meas.prodMap A.scale_meas) A.marks_eq.symm).comp (h.input n)

lemma norm_stationary (n : ℕ) :
    P.map (Q.normalized A (n+1)) = P.map (Q.normalized A n) := by
  have he (m : ℕ) : P.map (Q.normalized A m) = (P.map (Q.sorted m)).map (pack A) := by
    have hsm : Measurable (Q.sorted m) := ordered_meas.comp (h.measurable m)
    rw [Measure.map_map (pack_meas A) hsm]
    exact congrArg (fun f => P.map f) (funext fun ω => (pack_ordered A (Q.before m ω)).symm)
  rw [he, he, h.invariant n]

lemma norm_update (n : ℕ) :
    ∀ᵐ ω ∂P, Q.normalized A (n+1) ω = kw (Q.normalized A n ω) (Q.scaledMarks A n ω) ∧
      Q.waiting n ω = (Q.normalized A n ω).val 0 / A.rate := by
  haveI := isProbabilityMeasure_expMeasure A.positive
  have hs : MeasurePreserving (Q.service n) P A.G :=
    (measurePreserving_fst (ν := expMeasure A.rate)).comp (h.input n)
  have ht : MeasurePreserving (Q.gap n) P (expMeasure A.rate) :=
    (measurePreserving_snd (μ := A.G)).comp (h.input n)
  filter_upwards [h.update n, h.nonnegative n, hs.quasiMeasurePreserving.ae A.nonnegative,
    ht.quasiMeasurePreserving.ae (Arrivals.exp_positive A)] with ω hu hn hs' ht'
  exact pack_step A hn hs' ht'.le hu

variable [IsProbabilityMeasure P]

lemma joint (n : ℕ) :
    P.map (fun ω => (Q.normalized A n ω, Q.scaledMarks A n ω)) =
      (P.map (Q.normalized A n)).prod A.input.marks := by
  have hi : IndepFun (Q.normalized A n) (Q.scaledMarks A n) P :=
    (h.fresh n).comp (pack_meas A) (A.scale_meas.prodMap A.scale_meas)
  rw [indepFun_iff_map_prod_eq_prod_map_map (h.norm_meas n).aemeasurable
    (h.scaled_law n).measurable.aemeasurable, (h.scaled_law n).map_eq] at hi
  exact hi

theorem norm_invariant (n : ℕ) :
    (workload k).kernel A.input ∘ₘ (P.map (Q.normalized A n)) = P.map (Q.normalized A n) := by
  rw [Model.advance, ← h.joint n, Measure.map_map (workload k).step
    ((h.norm_meas n).prodMk (h.scaled_law n).measurable)]
  refine (Measure.map_congr ?_).trans (h.norm_stationary n)
  exact (h.norm_update n).mono fun _ hv => hv.1.symm

/-- Uniqueness applies to the ordered workloads alone. No uniqueness of a
particular arrangement of labels is assumed or asserted. -/
theorem norm_law (hs : A.offered < (↑(k+1 : ℕ) : ℝ)) (n : ℕ) :
    P.map (Q.normalized A n) = (workload k).stationary A.input := by
  have hst : A.input.load < capacity k := A.load_eq.trans_lt hs
  exact ((workload k).certificate A.input hst).unique _
    ((Measure.isProbabilityMeasure_map_iff (h.norm_meas n).aemeasurable).mpr inferInstance) (h.norm_invariant n)

end Stationary
end Queue
end MGkQueue.Arbitrary
