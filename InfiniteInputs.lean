module

public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

/-!
# An infinite stream of independent inputs

Splitting an i.i.d. stream at any deterministic index separates the
entire future from the initial state and all earlier marks.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.Stream

variable {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]

/-- Countable product law. -/
def law : Measure (ℕ → E) := Measure.infinitePi (fun _ : ℕ => ν)

instance : IsProbabilityMeasure (law ν) := by unfold law; infer_instance

theorem iid : iIndepFun (fun n (w : ℕ → E) => w n) (law ν) :=
  iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ => id) (fun _ => measurable_id)

theorem one (n : ℕ) : MeasurePreserving (fun w => w n) (law ν) ν :=
  measurePreserving_eval_infinitePi (fun _ : ℕ => ν) n

theorem subsequence {I : Type*} {f : I → ℕ} (hf : Function.Injective f) :
    MeasurePreserving (fun w : ℕ → E => fun i => w (f i)) (law ν)
      (Measure.infinitePi (fun _ : I => ν)) := by
  refine ⟨by fun_prop, ?_⟩
  have hi := (iid ν).precomp hf
  have he := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (X := fun i (w : ℕ → E) => w (f i)) (fun _ => measurable_pi_apply _)).mp hi
  refine he.trans ?_
  congr 1
  funext i
  exact (one ν _).map_eq

theorem independent {I J : Type*} {f : I → ℕ} {g : J → ℕ}
    (hd : Disjoint (range f) (range g)) :
    IndepFun (fun w : ℕ → E => fun i => w (f i))
      (fun w : ℕ → E => fun j => w (g j)) (law ν) := by
  have h := indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le)
    (iid ν).iIndep hd
  rw [iSup_range, iSup_range] at h
  change Indep (MeasurableSpace.comap (fun w : ℕ → E => fun i => w (f i)) MeasurableSpace.pi)
    (MeasurableSpace.comap (fun w : ℕ → E => fun j => w (g j)) MeasurableSpace.pi) (law ν)
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  exact h

theorem split {I J : Type*} {f : I → ℕ} {g : J → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (hd : Disjoint (range f) (range g)) :
    MeasurePreserving (fun w : ℕ → E => (fun i => w (f i), fun j => w (g j))) (law ν)
      ((Measure.infinitePi (fun _ : I => ν)).prod (Measure.infinitePi (fun _ : J => ν))) := by
  have h₁ := subsequence ν hf
  have h₂ := subsequence ν hg
  refine ⟨h₁.measurable.prodMk h₂.measurable, ?_⟩
  exact ((indepFun_iff_map_prod_eq_prod_map_map h₁.measurable.aemeasurable
    h₂.measurable.aemeasurable).mp (independent ν hd)).trans (by rw [h₁.map_eq, h₂.map_eq])

/-- Remove the first mark and leave an independent copy of the stream. -/
theorem first :
    MeasurePreserving (fun w : ℕ → E => (w 0, fun j => w (j+1))) (law ν) (ν.prod (law ν)) := by
  have hd : Disjoint (range (fun _ : Unit => (0:ℕ))) (range Nat.succ) := by
    apply disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
    exact Nat.succ_ne_zero _ hj
  have h := split ν (f := fun _ : Unit => (0:ℕ)) (fun _ _ _ => Subsingleton.elim _ _)
    Nat.succ_injective hd
  exact ((measurePreserving_eval_infinitePi (fun _ : Unit => ν) ()).prod
    (MeasurePreserving.id (law ν))).comp h

variable {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]

/-- Factor the complete information up to n from the infinite future. -/
theorem cut (n : ℕ) :
    MeasurePreserving
      (fun w : X × (ℕ → E) => ((w.1, fun i : Fin n => w.2 i), fun j => w.2 (n+j)))
      (π.prod (law ν))
      ((π.prod (Measure.infinitePi (fun _ : Fin n => ν))).prod (law ν)) := by
  have hd : Disjoint (range (fun i : Fin n => i.val)) (range (fun j => n+j)) := by
    apply disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
    exact (Nat.not_le_of_lt i.isLt) ((Nat.le_add_right n j).trans_eq hj)
  have h := split ν (f := fun i : Fin n => i.val) Fin.val_injective
    (g := fun j => n+j) (fun _ _ h => Nat.add_left_cancel h) hd
  exact (MeasurePreserving.symm _ (measurePreserving_prodAssoc π _ (law ν))).comp
    ((MeasurePreserving.id π).prod h)

theorem peel :
    MeasurePreserving (fun w : X × (ℕ → E) => ((w.1,w.2 0),fun j => w.2 (j+1)))
      (π.prod (law ν)) ((π.prod ν).prod (law ν)) :=
  (MeasurePreserving.symm _ (measurePreserving_prodAssoc π ν (law ν))).comp
    ((MeasurePreserving.id π).prod (first ν))

section Joint

variable {Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Y} {η : Measure Z}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η]

lemma indep_joint {f : Ω → Y} {g : Ω → Z}
    (h : MeasurePreserving (fun w => (f w, g w)) P (μ.prod η)) :
    IndepFun f g P := by
  have hf : MeasurePreserving f P μ := measurePreserving_fst.comp h
  have hg : MeasurePreserving g P η := measurePreserving_snd.comp h
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.measurable.aemeasurable
    hg.measurable.aemeasurable, hf.map_eq, hg.map_eq]
  exact h.map_eq

theorem iid_of_law {w : Ω → ℕ → E} (h : MeasurePreserving w P (law ν)) :
    iIndepFun (fun n ω => w ω n) P := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun n => (measurable_pi_apply n).comp h.measurable)).mpr
  refine h.map_eq.trans ?_
  unfold law
  congr 1
  funext n
  exact ((one ν n).comp h).map_eq.symm

end Joint

end MGkQueue.Stream
