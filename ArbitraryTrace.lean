module

public import ArbitraryTracePath

@[expose] public section

/-!
# Uniqueness of the joint process law

The marginal result only requires the next mark to be fresh at each
arrival. Under the stronger condition that the future i.i.d. stream is
independent of the initial ordered workloads, the entire sequence of
sorted workloads, waits, services and gaps has a unique law. This law
is strictly stationary.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.Arbitrary

universe u v
variable {K k : ℕ} {Ω : Type u} [MeasurableSpace Ω] {Ω' : Type v} [MeasurableSpace Ω']

section Witnesses

variable (A : Data)

/-- The reference construction has the required joint input law. -/
theorem reference_fresh (hs : A.offered < (↑(k+1 : ℕ) : ℝ)) :
    (reference A k).FreshStream A (Arrivals.stationary A (k+1)) := by
  let π := A.stationaryFCFS (k+1)
  haveI : IsProbabilityMeasure π := (fcfs k).stationary_prob _ (A.stable (Nat.succ_pos k) hs)
  let f : State k → Vec k := ordered ∘ workloads A
  have hm : Measurable f := Queue.ordered_meas.comp (workloads_meas A)
  have hp : MeasurePreserving f π (π.map f) := ⟨hm, rfl⟩
  have h₀ : MeasurePreserving ((reference A k).sorted 0) (Arrivals.stationary A (k+1))
      (π.map f) := hp.comp measurePreserving_fst
  rw [Queue.FreshStream, h₀.map_eq]
  exact (hp.prod (MeasurePreserving.id (Stream.law (Arrivals.marks A)))).map_eq

theorem canonical_fresh (hK : 0 < K) (hs : A.offered < (K:ℝ)) :
    (canonical A K hK).FreshStream A (Arrivals.stationary A K) := by
  cases K with
  | zero => omega
  | succ k => exact reference_fresh A hs

/-- The permanent-label construction also satisfies the stronger
hypothesis, with its path projected onto the ordered reference path. -/
theorem Labelled.fresh_stream (hs : A.offered < (↑(k+1 : ℕ) : ℝ)) :
    (Labelled.queue A k).FreshStream A (Labelled.law A k) := by
  have h := reference_stationary A hs
  have hp : MeasurePreserving Prod.fst (Labelled.law A k) (Arrivals.stationary A (k+1)) :=
    measurePreserving_fst
  have he : (Labelled.queue A k).sorted 0 = (reference A k).sorted 0 ∘ Prod.fst := by
    funext p
    have hm : Monotone (workloads A (Arrivals.state A 0 p.1)) := physical_sorted A _
    exact (Labelled.ordered_path A 0 p).trans (ordered_mono hm).symm
  have hz : (Labelled.queue A k).seed = (reference A k).seed ∘ Prod.fst :=
    funext fun p => Prod.ext (congrFun he p) rfl
  have hm : Measurable ((reference A k).sorted 0) := Queue.ordered_meas.comp (h.measurable 0)
  rw [Queue.FreshStream, he, hz, ← Measure.map_map h.seed_meas hp.measurable,
    ← Measure.map_map hm hp.measurable, hp.map_eq]
  exact reference_fresh A hs

end Witnesses

variable {A : Data} {P : Measure Ω} [IsProbabilityMeasure P] {Q : Queue K Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Q' : Queue K Ω'}

/-- The product-law hypothesis is equivalent to independent input pairs
across arrivals and independence of their stream from the initial
ordered workloads. The individual mark laws are already part of h. -/
theorem Queue.Stationary.fresh_stream_iff (h : Q.Stationary A P) :
    Q.FreshStream A P ↔ IndepFun (Q.sorted 0) Q.stream P ∧ iIndepFun Q.marks P := by
  have hm : Measurable (Q.sorted 0) := Queue.ordered_meas.comp (h.measurable 0)
  haveI := (Measure.isProbabilityMeasure_map_iff (μ := P) hm.aemeasurable).mpr inferInstance
  constructor
  · intro hf
    have hp : MeasurePreserving Q.seed P
        ((P.map (Q.sorted 0)).prod (Stream.law (Arrivals.marks A))) := ⟨h.seed_meas, hf⟩
    exact ⟨Stream.indep_joint hp, Stream.iid_of_law (Arrivals.marks A)
      (w := Q.stream) (measurePreserving_snd.comp hp)⟩
  · rintro ⟨hi,hj⟩
    have hν : P.map Q.stream = Stream.law (Arrivals.marks A) := by
      refine ((iIndepFun_iff_map_fun_eq_infinitePi_map
        (fun n => (h.input n).measurable)).mp hj).trans ?_
      unfold Stream.law
      congr 1
      funext n
      exact (h.input n).map_eq
    rw [indepFun_iff_map_prod_eq_prod_map_map hm.aemeasurable h.stream_meas.aemeasurable,
      hν] at hi
    exact hi

/-- Realizations on arbitrary, possibly different, probability spaces
give the very same law on infinite traces, including all correlations
between the sorted workloads, waits and input marks. -/
theorem same_traces (hK : 0 < K) (hs : A.offered < (K:ℝ))
    (h : Q.Stationary A P) (hf : Q.FreshStream A P)
    (h' : Q'.Stationary A P') (hf' : Q'.FreshStream A P') :
    P.map Q.trace = P'.map Q'.trace := by
  have he : P.map Q.seed = P'.map Q'.seed := by
    rw [show P.map Q.seed = _ from hf, show P'.map Q'.seed = _ from hf',
      (same_laws hK hs h h' 0 0).1]
  cases K with
  | zero => omega
  | succ k => rw [h.trace_of_seed, h'.trace_of_seed, he]

theorem Queue.Stationary.canonical_trace (h : Q.Stationary A P) (hK : 0 < K)
    (hs : A.offered < (K:ℝ)) (hf : Q.FreshStream A P) :
    P.map Q.trace = (Arrivals.stationary A K).map (canonical A K hK).trace := by
  haveI := Arrivals.stationary_prob A hK hs
  exact same_traces hK hs h hf (canonical_stationary hK A hs) (canonical_fresh A hK hs)

/-- The canonical path shift discards the first n observations of the trace. -/
lemma canonical_shift (A : Data) (hK : 0 < K) (n : ℕ) (w : Arrivals.Path (K-1)) :
    (canonical A K hK).trace ((Arrivals.shift A)^[n] w) =
      fun j => (canonical A K hK).trace w (n+j) := by
  cases K with
  | zero => omega
  | succ k =>
    funext j
    let f : State k × Arrivals.Mark → Vec k × ℝ × Arrivals.Mark :=
      fun p => (ordered (workloads A p.1), wait A p.1, p.2)
    exact congrArg f (congrFun (Arrivals.shifted_trace A n w) j)

/-- Every such stationary solution has the same joint law after a
deterministic shift, on the full product sigma-algebra. -/
theorem Queue.Stationary.strictly_stationary (h : Q.Stationary A P) (hK : 0 < K)
    (hs : A.offered < (K:ℝ)) (hf : Q.FreshStream A P) (n : ℕ) :
    P.map (fun ω j => Q.trace ω (n+j)) = P.map Q.trace := by
  let shift : Trace K → Trace K := fun t j => t (n+j)
  have hm : Measurable shift := Measurable.of_eval fun _ => measurable_pi_apply _
  have h₀ := (canonical_stationary hK A hs).trace_meas hK
  have hp := Arrivals.stationary_shift A hK hs n
  have h₁ : shift ∘ (canonical A K hK).trace =
      (canonical A K hK).trace ∘ (Arrivals.shift A)^[n] :=
    funext fun w => (canonical_shift A hK n w).symm
  have h₂ : AEMeasurable (canonical A K hK).trace
      ((Arrivals.stationary A K).map ((Arrivals.shift A)^[n])) := by
    rw [hp.map_eq]
    exact h₀
  change P.map (shift ∘ Q.trace) = _
  rw [← hm.aemeasurable.map_map_of_aemeasurable (h.trace_meas hK),
    h.canonical_trace hK hs hf, hm.aemeasurable.map_map_of_aemeasurable h₀,
    h₁, ← h₂.map_map_of_aemeasurable hp.measurable.aemeasurable, hp.map_eq]

/-- At any arrival the entire unobserved input stream, including the
next service and gap, again factors from the current ordered workload. -/
theorem Queue.Stationary.future_law (h : Q.Stationary A P) (hK : 0 < K)
    (hs : A.offered < (K:ℝ)) (hf : Q.FreshStream A P) (n : ℕ) :
    MeasurePreserving (fun ω => (Q.sorted n ω, fun j => Q.marks (n+j) ω)) P
      ((P.map (Q.sorted 0)).prod (Stream.law (Arrivals.marks A))) := by
  let project : Trace K → Seed K := fun t => ((t 0).1, fun j => (t j).2.2)
  let shift : Trace K → Trace K := fun t j => t (n+j)
  have hm : Measurable project := by unfold project; fun_prop
  have ht : Measurable shift := Measurable.of_eval fun _ => measurable_pi_apply _
  have ht' : AEMeasurable (shift ∘ Q.trace) P := ht.comp_aemeasurable (h.trace_meas hK)
  have he : P.map (shift ∘ Q.trace) = P.map Q.trace := h.strictly_stationary hK hs hf n
  refine ⟨(ordered_meas.comp (h.measurable n)).prodMk
    (Measurable.of_eval fun j => (h.input (n+j)).measurable), ?_⟩
  change P.map (project ∘ (shift ∘ Q.trace)) = _
  rw [← hm.aemeasurable.map_map_of_aemeasurable ht', he,
    hm.aemeasurable.map_map_of_aemeasurable (h.trace_meas hK)]
  exact hf

end MGkQueue.Arbitrary
