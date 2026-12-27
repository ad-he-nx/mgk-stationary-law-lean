module

public import DemoBoundGap
public import DemoBoundWork

@[expose] public section

/-!
# An exact scalar equation for the deterministic two-server example

Let v=(w,z) be the stationary ordered workloads, p the probability of
waiting, s the normalized service duration and L(c)=E[exp(−(1+c)w)]
for c ≥ −1. In one step the new coordinates are
the positive parts of z−T and w+s−T. Applying the exponential-gap
identity to both coordinates eliminates the unknown transform of z.

  (1+c) [c(1−p) − (1-s+p)] = [c²−exp(−(1+c)*s)] L(c).

Testing the sign at two rational values of c gives certified bounds.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace MGkQueue.DemoBound

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (M : Model 1 X) (D : Input) {s : ℝ} (hD : Constant D s)

include hD

lemma stationary_gap {g : X → ℝ} (hg : Measurable g)
    (hi : Integrable g (M.stationary D)) :
    (∫ v, g v ∂M.stationary D) =
      ∫ v, ∫ t, g (M.update v (s,t)) ∂gap ∂M.stationary D := by
  letI := M.stationary_prob D (stable D hD)
  have he := M.stationary_invariant D (stable D hD)
  rw [M.advance] at he
  have hj : Integrable (fun z => g (Function.uncurry M.update z))
      ((M.stationary D).prod D.marks) := by
    refine (integrable_map_measure hg.aestronglyMeasurable M.step.aemeasurable).mp ?_
    rwa [he]
  conv_lhs => rw [← he, integral_map M.step.aemeasurable hg.aestronglyMeasurable, integral_prod _ hj]
  refine integral_congr_ae (.of_forall fun v => ?_)
  rw [Input.marks, hD.service, Measure.dirac_prod]
  exact integral_map (measurable_const.prodMk measurable_id).aemeasurable
    (hg.comp (M.section_meas v)).aestronglyMeasurable

lemma coordinate_score (i : Fin 2) {y : X → ℝ} (hy : Measurable y) (hn : ∀ v, 0 ≤ y v)
    (hu : ∀ v, ordered s (M.work v) → ∀ t,
      (M.work (M.update v (s,t))).val i = max (y v - size t) 0)
    {c : ℝ} (hc : -1 ≤ c) :
    c * (∫ v, lap c ((M.work v).val i) ∂M.stationary D) +
      (1+c) * (∫ v, above 0 ((M.work v).val i) ∂M.stationary D) =
    (1+c) - (∫ v, lap c (y v) ∂M.stationary D) := by
  letI := M.stationary_prob D (stable D hD)
  have he := (lap_meas c).comp (M.coord_meas i)
  have hf := (above_meas 0).comp (M.coord_meas i)
  have hi : Integrable (fun v => lap c ((M.work v).val i)) (M.stationary D) :=
    bounded_int he (fun _ => lap_nn _ _) (fun v => lap_le hc ((M.work v).2.2 i))
  have hj : Integrable (fun v => above 0 ((M.work v).val i)) (M.stationary D) :=
    bounded_int hf (fun _ => above_nn _ _) (fun _ => above_le _ _)
  have hk : Integrable (fun v => lap c (y v)) (M.stationary D) :=
    bounded_int ((lap_meas c).comp hy) (fun _ => lap_nn _ _) (fun v => lap_le hc (hn v))
  have hs : Measurable (fun v => score c ((M.work v).val i)) :=
    (measurable_const.mul he).add (measurable_const.mul hf)
  have h := stationary_gap M D hD hs ((hi.const_mul c).add (hj.const_mul (1+c)))
  have he' : (∫ v, ∫ t, score c ((M.work (M.update v (s,t))).val i) ∂gap ∂M.stationary D) =
      ∫ v, (1+c) - lap c (y v) ∂M.stationary D := by
    refine integral_congr_ae ?_
    filter_upwards [ordered_stationary M D hD] with v hv
    simp only [hu v hv]
    exact gap_score (hn v) hc
  rw [he', integral_sub (integrable_const _) hk, avg_const] at h
  unfold score at h
  rw [integral_add (hi.const_mul c) (hj.const_mul _), integral_const_mul, integral_const_mul] at h
  exact h

theorem transform {c : ℝ} (hc : -1 ≤ c) :
    let p := M.waitTail (M.stationary D) 0
    let L := ∫ v, lap c (M.W v) ∂M.stationary D
    (1+c) * (c*(1-p) - (1-s+p)) = (c^2 - Real.exp (-(1+c)*s)) * L := by
  letI := M.stationary_prob D (stable D hD)
  have hl := coordinate_score M D hD 0 (M.coord_meas 1) (fun v => (M.work v).2.2 _)
    (fun v hv t => by rw [M.project]; exact (update_pair hD.nonnegative _ hv t).1) hc
  have hr := coordinate_score M D hD 1 (y := fun v => M.W v + s) (M.W_meas.add (measurable_const (a := s)))
    (fun v => add_nonneg (M.W_nn v) hD.nonnegative)
    (fun v hv t => by rw [M.project]; exact (update_pair hD.nonnegative _ hv t).2) hc
  have hp (v : X) : lap c (M.W v + s) = Real.exp (-(1+c)*s) * lap c (M.W v) := by
    rw [lap, lap, ← Real.exp_add]
    congr 1
    ring
  simp_rw [hp, integral_const_mul] at hr
  have hb := M.stationary_busy D (stable D hD)
  have hv (v : X) : M.B 0 v = above 0 ((M.work v).val 0) + above 0 ((M.work v).val 1) :=
    Fin.sum_univ_two (fun i : Fin 2 => above 0 ((M.work v).val i))
  simp_rw [hv] at hb
  have hi (i : Fin 2) : Integrable (fun v => above 0 ((M.work v).val i)) (M.stationary D) :=
    bounded_int ((above_meas 0).comp (M.coord_meas i)) (fun _ => above_nn _ _)
      (fun _ => above_le _ _)
  rw [integral_add (hi 0) (hi 1), load_eq D hD] at hb
  dsimp only [Model.waitTail, Model.W] at hl hr hb ⊢
  linear_combination -c * hl + hr - (1+c) * hb

lemma lap_positive {c : ℝ} (hc : -1 ≤ c) :
    0 < ∫ v, lap c (M.W v) ∂M.stationary D := by
  letI := M.stationary_prob D (stable D hD)
  have hi : Integrable (fun v => lap c (M.W v)) (M.stationary D) :=
    bounded_int ((lap_meas c).comp M.W_meas) (fun _ => lap_nn _ _)
      (fun v => lap_le hc (M.W_nn v))
  rw [integral_pos_iff_support_of_nonneg (fun _ => lap_nn _ _) hi]
  simp [Function.support, lap, (Real.exp_pos _).ne']

lemma delay_lower {c : ℝ} (hc : 0 < c) (h : c^2 < Real.exp (-(1+c)*s)) :
    (c+s-1)/(1+c) < M.waitTail (M.stationary D) 0 := by
  have ht := (transform M D hD (by linarith : -1 ≤ c)).trans_lt
    (mul_neg_of_neg_of_pos (sub_neg.mpr h) (lap_positive M D hD (by linarith : -1 ≤ c)))
  have hn := neg_of_mul_neg_right ht (by positivity)
  rw [div_lt_iff₀ (by positivity)]
  linarith only [hn]

lemma delay_upper {c : ℝ} (hc : 0 < c) (h : Real.exp (-(1+c)*s) < c^2) :
    M.waitTail (M.stationary D) 0 < (c+s-1)/(1+c) := by
  have ht := (mul_pos (sub_pos.mpr h) (lap_positive M D hD (by linarith : -1 ≤ c))).trans_eq
    (transform M D hD (by linarith : -1 ≤ c)).symm
  have hn := pos_of_mul_pos_right ht (by positivity)
  rw [lt_div_iff₀ (by positivity)]
  linarith only [hn]

end MGkQueue.DemoBound
