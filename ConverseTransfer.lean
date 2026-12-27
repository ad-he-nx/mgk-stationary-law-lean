module

public import ConverseBase

@[expose] public section

/-!
# Recovering excess workload means below the critical index

The transfer potential is supported on `v_l > H`. The cost of the old
wait at insertion is therefore bounded by its excess above `A` plus a
multiple of the probability of this event. No higher service moment
occurs in the resulting estimate.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace MGkQueue.Converse

variable {k : ℕ} (i l : Fin (k+1)) {H K A B θ : ℝ}

def pot (θ H K : ℝ) (v : Work k) : ℝ :=
  zone l H K v * ∑ j ∈ Finset.Iic i, min (v.val j) (θ * zone l H K v)

lemma pot_nn (hθ : 0 ≤ θ) (H : ℝ) (hK : 0 ≤ K) (v : Work k) :
    0 ≤ pot i l θ H K v :=
  mul_nonneg (zone_nn l H hK v) (Finset.sum_nonneg fun j _ =>
    le_min (v.2.2 j) (mul_nonneg hθ (zone_nn l H hK v)))

lemma pot_le (hθ : 0 ≤ θ) (H : ℝ) (hK : 0 ≤ K) (v : Work k) :
    pot i l θ H K v ≤ K * ∑ _j ∈ Finset.Iic i, θ * K := by
  apply mul_le_mul (zone_le _ _ _ _)
  · exact Finset.sum_le_sum fun _ _ =>
      (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (zone_le _ _ _ _) hθ)
  · exact Finset.sum_nonneg fun j _ =>
      le_min (v.2.2 j) (mul_nonneg hθ (zone_nn _ _ hK _))
  · exact hK

lemma pot_meas (θ H K : ℝ) : Measurable (pot i l θ H K) :=
  (zone_meas l H K).mul (Finset.measurable_sum (Finset.Iic i)
    fun j _ => ((measurable_pi_apply j).comp measurable_subtype_coe).min
      (measurable_const.mul (zone_meas l H K)))

lemma pot_int {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    (hθ : 0 ≤ θ) (H : ℝ) (hK : 0 ≤ K) {p : Y → Work k} (hp : Measurable p) :
    Integrable (fun y => pot i l θ H K (p y)) μ :=
  bounded_int ((pot_meas _ _ _ _ _).comp hp) (fun _ => pot_nn _ _ hθ _ hK _)
    (fun _ => pot_le _ _ hθ _ hK _)

private lemma product_drop {z z' y y' t : ℝ}
    (hz : 0 ≤ z) (hz' : 0 ≤ z') (hy : 0 ≤ y) (hy' : 0 ≤ y') (ht : 0 ≤ t)
    (hdz : z ≤ z' + t) (hdy : y ≤ y' + t) (hc : y ≤ θ*z) :
    z*y ≤ z'*y' + (1+θ)*z*t := by
  have ha : y ≤ min y y' + t :=
    (min_self y).symm.trans_le (min_shift (le_add_of_nonneg_right ht) hdy)
  have h₁ := mul_le_mul_of_nonneg_left ha hz
  have h₂ := mul_le_mul_of_nonneg_right hdz (le_min hy hy')
  have h₃ := mul_le_mul_of_nonneg_left ((min_le_left y y').trans hc) ht
  have h₄ := mul_le_mul_of_nonneg_left (min_le_right y y') hz'
  linarith only [h₁, h₂, h₃, h₄]

lemma coord_drop (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (H : ℝ) (hK : 0 ≤ K)
    (v : Work k) (s t : ℝ) (j : Fin (k+1)) :
    min (ranked (post v s) j) (θ * zone l H K v) ≤
      min ((kw v (s,t)).val j) (θ * zone l H K (kw v (s,t))) + min (size t) K := by
  have he := zone_after l H hK v s t
  rcases le_total (size t) K with ht | ht
  · rw [min_eq_left ht] at he ⊢
    apply min_shift
    · rw [kw_rank_coord]
      linarith [le_max_left (ranked (post v s) j - size t) (0:ℝ)]
    · linarith only [mul_le_mul_of_nonneg_left he hθ,
        mul_le_mul_of_nonneg_right hθ1 (size_nn t)]
  · rw [min_eq_right ht]
    refine (min_le_right _ _).trans (?_ : θ * zone l H K v ≤ _)
    apply le_add_of_nonneg_of_le
    · exact le_min ((kw v (s,t)).2.2 _) (mul_nonneg hθ (zone_nn _ _ hK _))
    · exact (mul_le_of_le_one_left (zone_nn _ _ hK _) hθ1).trans (zone_le _ _ _ _)

lemma drain (hil : i.val + 1 = l.val)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (H : ℝ) (hK : 0 ≤ K) (v : Work k) (s t : ℝ) :
    zone l H K v * (∑ j ∈ Finset.Iic i, min (ranked (post v s) j) (θ * zone l H K v)) ≤
      pot i l θ H K (kw v (s,t)) +
      (l.val:ℝ) * (1+θ) * zone l H K v * min (size t) K := by
  have hsum : (∑ _j ∈ Finset.Iic i, (1+θ)*zone l H K v*min (size t) K) =
      (l.val:ℝ) * (1+θ) * zone l H K v * min (size t) K := by
    rw [Finset.sum_const, nsmul_eq_mul, Fin.card_Iic, hil]
    ring
  rw [← hsum, pot, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => product_drop (zone_nn _ _ hK _) (zone_nn _ _ hK _)
    ?_ ?_ (le_min (size_nn _) hK) (zone_after l H hK v s t)
    (coord_drop l hθ hθ1 H hK v s t j) (min_le_right _ _)
  · exact le_min ((v.2.2 _).trans (ranked_post_ge v s _))
      (mul_nonneg hθ (zone_nn _ _ hK _))
  · exact le_min ((kw _ _).2.2 _) (mul_nonneg hθ (zone_nn _ _ hK _))

/-- The extra charge for insertion on a high-rank event. -/
def charge (A B H : ℝ) (v : Work k) :=
  excess A (v.val 0) + (A+B)*high l H v

lemma insert (hil : i.val + 1 = l.val) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hB : 0 ≤ B) (A : ℝ) (v : Work k) (s : ℝ) :
    (zone l H K v - charge l A B H v / θ)*min (size s) B ≤
      zone l H K v * (min (replacement v s i) (θ * zone l H K v) -
        min (v.val 0) (θ * zone l H K v)) := by
  have hy := le_min (size_nn s) hB
  by_cases hh : H < v.val l
  · have hcharge : v.val 0+B ≤ charge l A B H v := by
      have hh' := charge_active (H := H) l A B v (v.val 0)
      rw [show high l H v = 1 from if_pos hh, mul_one] at hh'
      rw [charge, show high l H v = 1 from if_pos hh]
      exact hh'
    have hg := Transfer.insertion i l hil hθ hθ1 (zone_nn l H hK v) hB v s
    rw [Transfer.cap, min_eq_right (zone_rank l hH K v)] at hg
    apply le_trans _ hg
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub le_rfl (div_le_div_of_nonneg_right hcharge hθ.le)) hy
  · rw [zone_zero l hK (le_of_not_gt hh), zero_mul]
    have hn : 0 ≤ charge l A B H v := by
      rw [charge, show high l H v = 0 from if_neg hh, mul_zero, add_zero]
      exact excess_nn _ _
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (div_nonneg hn hθ.le)) hy

lemma change_lower (hil : i.val + 1 = l.val) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hB : 0 ≤ B) (A : ℝ) (v : Work k) (s t : ℝ) :
    pot i l θ H K v + (zone l H K v - charge l A B H v / θ)*min (size s) B -
      (l.val:ℝ)*(1+θ)*zone l H K v*min (size t) K ≤
      pot i l θ H K (kw v (s,t)) := by
  have hd := drain i l hil hθ.le hθ1 H hK v s t
  rw [ranked_post_prefix v s i (fun u => min u (θ*zone l H K v)), mul_add] at hd
  refine sub_le_iff_le_add.mpr (le_trans ?_ hd)
  exact add_le_add le_rfl (insert i l hil hθ hθ1 hH hK hB A v s)


lemma gap_average (hil : i.val + 1 = l.val) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hB : 0 ≤ B) (A : ℝ) (v : Work k) (s : ℝ) :
    pot i l θ H K v + (zone l H K v - charge l A B H v / θ)*min (size s) B -
      (l.val:ℝ)*(1+θ)*zone l H K v ≤ ∫ t, pot i l θ H K (kw v (s,t)) ∂gap := by
  let c := pot i l θ H K v + (zone l H K v - charge l A B H v / θ)*min (size s) B
  let r := (l.val:ℝ)*(1+θ)*zone l H K v
  have hr : 0 ≤ r := mul_nonneg (by positivity) (zone_nn _ _ hK _)
  have hm := integral_mono ((integrable_const c).sub ((min_int hK).const_mul r))
    (pot_int i l hθ.le H hK ((workload k).gap_meas v s))
    (change_lower i l hil hθ hθ1 hH hK hB A v s)
  rw [integral_sub' (integrable_const _) ((min_int hK).const_mul _), avg_const,
    integral_const_mul, min_mean hK] at hm
  exact le_trans (sub_le_sub le_rfl (mul_le_of_le_one_right hr
    (sub_le_self _ (Real.exp_pos _).le))) hm

lemma average (D : Input) (hil : i.val + 1 = l.val) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hB : 0 ≤ B) (A : ℝ) (v : Work k) :
    pot i l θ H K v + (zone l H K v - charge l A B H v / θ)*D.transferMean B -
      (l.val:ℝ)*(1+θ)*zone l H K v ≤ ∫ z, pot i l θ H K (kw v z) ∂D.marks := by
  have hi : Integrable (fun z => pot i l θ H K (kw v z)) (D.G.prod gap) :=
    pot_int i l hθ.le H hK ((workload k).section_meas v)
  rw [Input.marks, integral_prod _ hi]
  have hi₁ := (D.transfer_service_int hB).const_mul (zone l H K v - charge l A B H v / θ)
  have hi₂ := (integrable_const (μ := D.G) (pot i l θ H K v)).add hi₁
  have hi₃ := integrable_const (μ := D.G) ((l.val:ℝ)*(1+θ)*zone l H K v)
  have hm := integral_mono (hi₂.sub hi₃) hi.integral_prod_left
    (gap_average i l hil hθ hθ1 hH hK hB A v)
  rw [integral_sub' hi₂ hi₃, integral_add' (integrable_const _) hi₁, avg_const,
    integral_const_mul, avg_const] at hm
  exact hm

end MGkQueue.Converse

namespace MGkQueue.Model
open Converse
variable {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X) (D : Input)

/-- A real-valued excess mean, used only under integrability. -/
def realExcess (l : Fin (k+1)) (A : ℝ) :=
  ∫ v, excess A ((M.work v).val l) ∂M.stationary D

lemma realExcess_nn (l : Fin (k+1)) (A : ℝ) : 0 ≤ M.realExcess D l A :=
  integral_nonneg fun _ => excess_nn _ _

lemma realExcess_int {l : Fin (k+1)}
    (hi : Integrable (fun v => (M.work v).val l) (M.stationary D))
    {A : ℝ} (hA : 0 ≤ A) :
    Integrable (fun v => excess A ((M.work v).val l)) (M.stationary D) := by
  refine hi.mono' ((excess_meas A).comp (M.coord_meas l)).aestronglyMeasurable
    (.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (excess_nn _ _)]
  exact excess_le hA ((M.work v).2.2 _)

lemma realExcess_area [MeasurableSingletonClass X] (hs : D.load < capacity k) {l : Fin (k+1)}
    (hi : Integrable (fun v => (M.work v).val l) (M.stationary D))
    {A : ℝ} (hA : 0 ≤ A) :
    M.rankRemainder (M.stationary D) l.val A = ENNReal.ofReal (M.realExcess D l A) := by
  letI := M.stationary_prob D hs
  rw [M.rankRemainder_excess _ l, realExcess, ofReal_integral_eq_lintegral_ofReal
    (M.realExcess_int D hi hA) (.of_forall fun _ => excess_nn _ _)]

lemma converse_wait_int (hw : M.meanWait (M.stationary D) ≠ ⊤) :
    Integrable M.W (M.stationary D) :=
  ⟨M.W_meas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall M.W_nn)).mpr (lt_top_iff_ne_top.mpr hw)⟩

theorem converse_balance [MeasurableSingletonClass X] (hs : D.load < capacity k) (i l : Fin (k+1))
    (hil : i.val + 1 = l.val) {θ H K A B : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hw : M.meanWait (M.stationary D) ≠ ⊤) :
    (D.transferMean B - (l.val:ℝ)*(1+θ)) *
        (∫ v, zone l H K (M.work v) ∂M.stationary D) ≤
      (M.realExcess D 0 A + (A+B)*M.rankAt (M.stationary D) l.val H)/θ * D.transferMean B := by
  letI := M.stationary_prob D hs
  have hp := pot_int i l (μ := M.stationary D) hθ.le H hK M.obs
  have hz := M.zone_int l (M.stationary D) H hK
  have h₀ := M.realExcess_int D (l := 0) (M.converse_wait_int D hw) hA
  have h₁ := (M.high_int l (M.stationary D) H).const_mul (A+B)
  have h₂ := (h₀.add h₁).div_const θ
  have h₃ := (hz.sub h₂).mul_const (D.transferMean B)
  have h₄ := hz.const_mul ((l.val:ℝ)*(1+θ))
  have hm := M.converse_drift D hs (pot_meas i l θ H K)
    (pot_nn i l hθ.le H hK) (pot_le i l hθ.le H hK) ((hp.add h₃).sub h₄)
    (fun v => average i l D hil hθ hθ1 hH hK hB A (M.work v))
  rw [integral_sub' (hp.add h₃) h₄, integral_add' hp h₃, integral_const_mul,
    integral_mul_const, integral_sub' hz h₂, integral_div, integral_add' h₀ h₁,
    integral_const_mul, M.high_mean] at hm
  unfold realExcess
  linarith only [hm]

end MGkQueue.Model

