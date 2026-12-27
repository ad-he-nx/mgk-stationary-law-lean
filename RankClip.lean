module

public import HistoryRate
public import ScaleArea

@[expose] public section

/-!
# Removing a temporary cap in the shifted comparison

The service cap changes neither the original scale nor the target constant.
We quantify the loss of shifted waiting work by n times the integrated
service tail. This avoids any extra integrability requirement on the
uncapped Lyapunov potential.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue
namespace Input

lemma clip_mark_ae (D : Input) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᵐ z ∂(D.clip R).marks, size z.1 ≤ R := by
  have hm : Measurable (Prod.map (fun s => min s R) (id : ℝ → ℝ)) := by fun_prop
  have hg : Measurable (fun z : ℝ × ℝ => size z.1) := by unfold size; fun_prop
  rw [D.clip_marks, ae_map_iff hm.aemeasurable (measurableSet_le hg measurable_const)]
  exact .of_forall fun z => by
    change size (min z.1 R) ≤ R
    rw [size_clip hR]
    exact min_le_right _ _

end Input
namespace Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X) (D : Input)

lemma clip_total_ae {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    ∀ᵐ v ∂M.law (D.clip R) n, M.F 0 v ≤ (n:ℝ)*R := by
  induction n with
  | zero =>
    rw [law, ae_dirac_iff (measurableSet_le (M.F_meas 0) measurable_const)]
    simp [M.F_empty le_rfl]
  | succ n ih =>
    rw [M.law_step, ae_map_iff M.step.aemeasurable (measurableSet_le (M.F_meas 0) measurable_const)]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ih,
      Measure.quasiMeasurePreserving_snd.ae (D.clip_mark_ae hR)] with z hv hs
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (M.step_bound le_rfl z.1 z.2).trans (add_le_add hv hs)

lemma clip_coords_ae {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    ∀ᵐ v ∂M.law (D.clip R) n, ∀ i, (M.work v).val i ≤ (n:ℝ)*R := by
  filter_upwards [M.clip_total_ae D hR n] with v hv
  intro i
  have hh : excess 0 ((M.work v).val i) ≤ M.F 0 v :=
    Finset.single_le_sum (f := fun j => excess 0 ((M.work v).val j))
      (fun _ _ => excess_nn _ _) (Finset.mem_univ _)
  rw [excess, sub_zero, max_eq_left ((M.work v).2.2 i)] at hh
  exact hh.trans hv

lemma clip_integrable {R : ℝ} (hR : 0 ≤ R) (n : ℕ)
    {g : X → ℝ} (hg : Measurable g) (hn : ∀ v, 0 ≤ g v) {C : ℝ}
    (hb : ∀ v, (∀ i, (M.work v).val i ≤ (n:ℝ)*R) → g v ≤ C) :
    Integrable g (M.law (D.clip R) n) := by
  refine (integrable_const C).mono' hg.aestronglyMeasurable ?_
  filter_upwards [M.clip_coords_ae D hR n] with v hv
  rw [Real.norm_eq_abs, abs_of_nonneg (hn v)]
  exact hb v hv

lemma order_clip_real (R : ℝ) (n : ℕ) {g : X → ℝ} (hg : Measurable g)
    (hn : ∀ v, 0 ≤ g v) (hm : ∀ u v, M.work u ≤ M.work v → g u ≤ g v)
    (h₁ : Integrable g (M.law (D.clip R) n)) (h₂ : Integrable g (M.law D n)) :
    (∫ v, g v ∂M.law (D.clip R) n) ≤ ∫ v, g v ∂M.law D n := by
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hn)).mp
  rw [ofReal_integral_eq_lintegral_ofReal h₁ (.of_forall hn),
    ofReal_integral_eq_lintegral_ofReal h₂ (.of_forall hn)]
  exact M.order_clip D R n _ hg.ennreal_ofReal
    (fun u v h => ENNReal.ofReal_le_ofReal (hm u v h))

lemma clip_wait_loss {R H : ℝ} (hR : 0 ≤ R) (hH : 0 ≤ H) (n : ℕ) :
    (∫ v, excess H (M.W v) ∂M.law D n) ≤
      (n:ℝ) * D.tail R + ∫ v, excess H (M.W v) ∂M.law (D.clip R) n := by
  have hf (v : X) : M.F 0 v - excess H (M.W v) =
      min (M.W v) H + ∑ i : Fin k, excess 0 ((M.work v).val i.succ) := by
    unfold F
    rw [Fin.sum_univ_succ]
    have he : excess 0 ((M.work v).val 0) = M.W v := by
      rw [excess, sub_zero, max_eq_left ((M.work v).2.2 _)]; rfl
    rw [he, excess]
    rcases le_total (M.W v) H with h|h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_zero]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
      ring
  have hi (E : Input) : Integrable (fun v => excess H (M.W v)) (M.law E n) :=
    M.coord_excess_int E 0 hH n
  have h := M.order_clip_real D R n (g := fun v => M.F 0 v - (excess H ∘ M.W) v) ((M.F_meas 0).sub ((excess_meas H).comp M.W_meas))
    (by
      intro v
      rw [Function.comp_apply, hf]
      exact add_nonneg (le_min (M.W_nn _) hH) (Finset.sum_nonneg fun _ _ => excess_nn _ _))
    (by
      intro v u h
      rw [Function.comp_apply, Function.comp_apply, hf, hf]
      exact add_le_add (min_le_min (h 0) le_rfl)
        (Finset.sum_le_sum fun i _ => excess_mono 0 (h i.succ)))
    ((M.F_int _ le_rfl n).sub (hi _)) ((M.F_int _ le_rfl n).sub (hi _))
  simp only [Function.comp_apply] at h
  rw [integral_sub (M.F_int _ le_rfl _) (hi _), integral_sub (M.F_int _ le_rfl _) (hi _)] at h
  have hw := M.work_clip_le D hR n
  unfold f at hw
  linarith only [h,hw]

lemma clip_phi_int (ha : 0 < D.load) (i : Fin (k+1)) {H : ℝ} (hH : 0 ≤ H)
    (R : ℝ) (n : ℕ) :
    Integrable (fun v => D.phi (excess H ((M.work v).val i))) (M.law (D.clip R) n) := by
  have hm := (D.phi_continuous ha).measurable.comp ((excess_meas H).comp (M.coord_meas i))
  refine ((M.coord_excess_int (D.clip R) i hH n).const_mul D.load).mono'
    hm.aestronglyMeasurable (.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (D.phi_nn ha (excess_nn _ _))]
  exact D.phi_le ha (excess_nn _ _)

lemma clip_phi_le (ha : 0 < D.load) (i : Fin (k+1)) {H : ℝ} (hH : 0 ≤ H)
    (R : ℝ) (n : ℕ) :
    (∫ v, D.phi (excess H ((M.work v).val i)) ∂M.law (D.clip R) n) ≤
      ∫ v, D.phi (excess H ((M.work v).val i)) ∂M.law D n :=
  M.order_clip_real D R n
    ((D.phi_continuous ha).measurable.comp ((excess_meas H).comp (M.coord_meas i)))
    (fun _ => D.phi_nn ha (excess_nn _ _))
    (fun _ _ h => (D.phi_strictMono ha).monotone (excess_mono H (h i)))
    (M.clip_phi_int D ha i hH R n) (M.coord_phi_int D ha i hH n)

/-- Any bound uniform over positive service caps passes to the original law,
including laws without a second moment. -/
theorem shiftedComparison_of_capped (ha : 0 < D.load) (i : Fin (k+1)) {Λ : ℝ} (hΛ : 0 < Λ)
    (h : ∀ R : ℝ, 0 < R → ∀ (n : ℕ) (H : ℝ), 0 ≤ H →
      (∫ v, excess H (M.W v) ∂M.law (D.clip R) n) ≤
        Λ * ∫ v, D.phi (excess H ((M.work v).val i)) ∂M.law (D.clip R) n) :
    M.shiftedComparison D i Λ := by
  refine M.shiftedComparison_of_real D ha i hΛ ?_
  intro n H hH
  let c := Λ * ∫ v, D.phi (excess H ((M.work v).val i)) ∂M.law D n
  have ht := (D.rank_tail_zero.const_mul (n:ℝ)).add_const c
  rw [mul_zero, zero_add] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  apply (M.clip_wait_loss D hR.le hH n).trans
  exact add_le_add le_rfl ((h R hR n H hH).trans
    (mul_le_mul_of_nonneg_left (M.clip_phi_le D ha i hH R n) hΛ.le))

end Model
end MGkQueue
