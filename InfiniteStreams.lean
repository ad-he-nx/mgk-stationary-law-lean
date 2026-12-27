module

public import InfiniteTimes

@[expose] public section

/-!
# Independence of the two infinite streams

The joint law of the whole service sequence and the whole gap sequence
is the product of their infinite product laws. This includes statements
about arbitrary measurable events of the two sequences.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.Stream

section Cylinders
variable (E : Type*) [MeasurableSpace E]

private def boxes : Set (Set (ℕ → E)) :=
  squareCylinders (fun _ : ℕ => {s : Set E | MeasurableSet s})

private lemma boxes_pi : IsPiSystem (boxes E) :=
  isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
    (fun _ => MeasurableSet.univ)

private lemma boxes_span : IsCountablySpanning (boxes E) := by
  refine ⟨fun _ => univ, fun _ => ?_, iUnion_const _⟩
  exact ⟨∅, fun _ => univ, fun _ _ => MeasurableSet.univ, by simp⟩

private lemma boxes_generate : MeasurableSpace.generateFrom (boxes E) = MeasurableSpace.pi :=
  generateFrom_squareCylinders

end Cylinders

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]

private lemma enlarge {s d : Finset ℕ} (h : s ⊆ d)
    {t : ℕ → Set E} (ht : ∀ i, MeasurableSet (t i)) :
    ∃ t' : ℕ → Set E, (∀ i, MeasurableSet (t' i)) ∧ (s : Set ℕ).pi t = (d : Set ℕ).pi t' := by
  refine ⟨fun i => if i ∈ s then t i else univ, ?_, ?_⟩
  · intro i
    dsimp only
    split
    · exact ht i
    · exact MeasurableSet.univ
  · ext w
    rw [Set.mem_pi, Set.mem_pi]
    constructor
    · intro hw i _
      split
      · exact hw _ (by assumption)
      · exact mem_univ _
    · intro hw i hi
      simpa only [if_pos (show i ∈ s from hi)] using! hw i (h hi)

variable (μ : Measure E) (ν : Measure F) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Separate the two coordinates of each pair. -/
def separate (w : ℕ → E × F) := (fun n => (w n).1, fun n => (w n).2)

lemma separate_meas : Measurable (separate (E := E) (F := F)) := by
  unfold separate
  fun_prop

theorem separate_law :
    MeasurePreserving separate (law (μ.prod ν)) ((law μ).prod (law ν)) := by
  refine ⟨separate_meas, ?_⟩
  haveI : IsProbabilityMeasure ((law (μ.prod ν)).map separate) :=
    (Measure.isProbabilityMeasure_map_iff separate_meas.aemeasurable).mpr inferInstance
  refine ext_of_generate_finite _
    (generateFrom_eq_prod (boxes_generate E) (boxes_generate F)
      (boxes_span E) (boxes_span F)).symm
    ((boxes_pi E).prod (boxes_pi F)) ?_ (by simp)
  rintro _ ⟨_,⟨s,t,ht,rfl⟩,_,⟨d,v,hv,rfl⟩,rfl⟩
  obtain ⟨t',ht',he⟩ := enlarge (Finset.subset_union_left (s₁ := s) (s₂ := d))
    (t := t) (fun i => ht i (mem_univ _))
  obtain ⟨v',hv',he'⟩ := enlarge (Finset.subset_union_right (s₁ := s) (s₂ := d))
    (t := v) (fun i => hv i (mem_univ _))
  let I := s ∪ d
  have h₁ : MeasurableSet ((I : Set ℕ).pi t') :=
    MeasurableSet.pi I.countable_toSet (fun _ _ => ht' _)
  have h₂ : MeasurableSet ((I : Set ℕ).pi v') :=
    MeasurableSet.pi I.countable_toSet (fun _ _ => hv' _)
  have h₃ : separate ⁻¹' ((I : Set ℕ).pi t' ×ˢ (I : Set ℕ).pi v') =
      (I : Set ℕ).pi (fun i => t' i ×ˢ v' i) := by
    ext w
    simp [separate, Set.mem_pi, forall_and]
  rw [he, he', Measure.map_apply separate_meas (h₁.prod h₂), Measure.prod_prod, h₃]
  unfold law
  rw [Measure.infinitePi_pi _ (fun i _ => (ht' i).prod (hv' i)),
    Measure.infinitePi_pi _ (fun i _ => ht' i), Measure.infinitePi_pi _ (fun i _ => hv' i)]
  simp only [Measure.prod_prod, Finset.prod_mul_distrib, I]

end MGkQueue.Stream

namespace MGkQueue.Arrivals

variable {k : ℕ} (A : Data) (π : Measure (State k)) [IsProbabilityMeasure π]

theorem streams_independent :
    IndepFun (fun w n => service n w) (fun w n => gapTime n w) (law A π) := by
  haveI := isProbabilityMeasure_expMeasure A.positive
  exact Stream.indep_joint (μ := Stream.law A.G) (η := Stream.law (expMeasure A.rate))
    ((Stream.separate_law A.G (expMeasure A.rate)).comp (measurePreserving_snd (μ := π)))

theorem inputs_joint :
    letI := isProbabilityMeasure_expMeasure A.positive
    MeasurePreserving (fun w => (w.1, fun n => service n w, fun n => gapTime n w)) (law A π)
      (π.prod ((Stream.law A.G).prod (Stream.law (expMeasure A.rate)))) := by
  haveI := isProbabilityMeasure_expMeasure A.positive
  exact (MeasurePreserving.id π).prod (Stream.separate_law A.G (expMeasure A.rate))

end MGkQueue.Arrivals
