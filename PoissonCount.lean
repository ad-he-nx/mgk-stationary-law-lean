module

public import PoissonGaps

@[expose] public section

/-!
For a time window and a target number n, retain the residual gap stream
as well. Its joint law on the event is the Poisson mass times the original
stream law. This avoids conditioning on any zero-probability event.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace MGkQueue.Poisson

abbrev Gaps := ℕ → ℝ
def rest (w : Gaps) : Gaps := fun i => w (i+1)

def join (z : ℝ × Gaps) : Gaps
  | 0 => z.1
  | i+1 => z.2 i

@[fun_prop] lemma rest_meas : Measurable rest := by unfold rest; fun_prop

@[fun_prop] lemma join_meas : Measurable join := by
  apply measurable_pi_lambda
  intro i
  cases i with
  | zero => exact measurable_fst
  | succ i => exact (measurable_pi_apply i).comp measurable_snd

lemma join_law (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving join (μ.prod (Stream.law μ)) (Stream.law μ) := by
  refine ⟨join_meas,?_⟩
  have he : join ∘ (fun w : Gaps => (w 0, fun j => w (j+1))) = id := by
    funext w i; cases i <;> rfl
  rw [← (Stream.first μ).map_eq, Measure.map_map join_meas (Stream.first μ).measurable,
    he, Measure.map_id]

/-- Event of seeing exactly n arrivals up to and including t and
having a residual gap sequence in H. -/
def window (t : ℝ) : ℕ → Set Gaps → Set Gaps
  | 0, H => {w | t < w 0 ∧ join (w 0 - t, rest w) ∈ H}
  | n+1, H => {w | w 0 ∈ Ioc 0 t ∧ rest w ∈ window (t - w 0) n H}
termination_by n _ => n

variable {H : Set Gaps} (hH : MeasurableSet H)
include hH

lemma window_joint (n : ℕ) :
    MeasurableSet {z : ℝ × Gaps | z.2 ∈ window z.1 n H} := by
  induction n with
  | zero =>
    simp only [window, mem_setOf_eq]
    have hm : Measurable (fun z : ℝ × Gaps => join (z.2 0 - z.1, rest z.2)) := by fun_prop
    have hg : Measurable (fun z : ℝ × Gaps => z.2 0) := by fun_prop
    exact (measurableSet_lt measurable_fst hg).inter (hm hH)
  | succ n ih =>
    simp only [window, mem_setOf_eq, mem_Ioc]
    have hm : Measurable (fun z : ℝ × Gaps => (z.1 - z.2 0, rest z.2)) := by fun_prop
    have he : Measurable (fun z : ℝ × Gaps => z.2 0) := by fun_prop
    exact ((measurableSet_lt (measurable_const (a:=(0:ℝ))) he).inter
      (measurableSet_le he measurable_fst)).inter (hm ih)

lemma window_meas (t : ℝ) (n : ℕ) : MeasurableSet (window t n H) :=
  (measurable_const (a:=t) |>.prodMk (measurable_id (α := Gaps))) (window_joint hH n)

variable {r t : ℝ} (hr : 0 < r)

abbrev law (r : ℝ) (_hr : 0 < r) := Stream.law (expMeasure r)

theorem window_zero (ht : 0 ≤ t) :
    law r hr (window t 0 H) = mass r t 0 * law r hr H := by
  haveI := isProbabilityMeasure_expMeasure hr
  let μ := expMeasure r
  let ν := law r hr
  let g := Prod.map (fun x : ℝ => x-t) (id : Gaps → Gaps)
  have he : join ⁻¹' window t 0 H = (join ∘ g) ⁻¹' H ∩ (Ioi t ×ˢ (univ : Set Gaps)) := by
    ext z
    rw [mem_preimage,window]
    change (t < z.1 ∧ join (z.1-t,z.2) ∈ H) ↔
      join (z.1-t,z.2) ∈ H ∧ t < z.1 ∧ z.2 ∈ univ
    simp [and_comm]
  have h := (residual_law hr ht).prod (MeasurePreserving.id ν)
  rw [Measure.prod_smul_left] at h
  have hall := ((join_law μ).smul_measure (mass r t 0)).comp h
  have hm := hall.measurable hH
  change ν _ = _ * ν H
  rw [← (join_law μ).measure_preimage (window_meas hH t 0).nullMeasurableSet, he,
    ← Measure.restrict_apply hm, ← Measure.prod_restrict, Measure.restrict_univ]
  exact hall.measure_preimage hH.nullMeasurableSet

theorem window_prob (n : ℕ) (ht : 0 ≤ t) :
    law r hr (window t n H) = mass r t n * law r hr H := by
  haveI := isProbabilityMeasure_expMeasure hr
  induction n generalizing t with
  | zero => exact window_zero hH hr ht
  | succ n ih =>
    let μ := expMeasure r
    let ν := law r hr
    let U : Set (ℝ × Gaps) := {z | z.1 ∈ Ioc 0 t ∧ z.2 ∈ window (t-z.1) n H}
    have hu : MeasurableSet U := by
      have hm : Measurable (fun z : ℝ × Gaps => (t - z.1, z.2)) := by fun_prop
      exact (measurable_fst measurableSet_Ioc).inter (hm (window_joint hH n))
    have he : window t (n+1) H = (fun w => (w 0, fun j => w (j+1))) ⁻¹' U := by
      rw [window]; rfl
    rw [he, (Stream.first μ).measure_preimage hu.nullMeasurableSet, Measure.prod_apply hu]
    refine Eq.trans (b := ∫⁻ s, (Ioc 0 t).indicator
      (fun x => mass r (t-x) n * ν H) s ∂μ) ?_ ?_
    · apply lintegral_congr
      intro s
      by_cases h : s ∈ Ioc 0 t
      · rw [indicator_of_mem h]
        have e : Prod.mk s ⁻¹' U = window (t-s) n H := by
          ext w; simp only [U,mem_preimage,mem_setOf_eq,h,true_and]
        rw [e]; exact ih (sub_nonneg.mpr h.2)
      · have e : Prod.mk s ⁻¹' U = ∅ := by
          ext w; simp only [U,mem_preimage,mem_setOf_eq,h,false_and,notMem_empty]
        rw [indicator_of_notMem h, e, measure_empty]
    · have hme : Measurable (fun x : ℝ => mass r (t-x) n) :=
        (mass_measurable r n).comp (measurable_const.sub measurable_id)
      rw [lintegral_indicator measurableSet_Ioc, lintegral_mul_const _ hme]
      exact congrArg (· * ν H) (mass_succ hr ht n)

end MGkQueue.Poisson
