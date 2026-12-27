module

public import TransferPath

@[expose] public section

/-!
# Stationary balance of the capped transfer potential

All integrals in the step comparison are finite. The cutoff on the
target rank is kept fixed until the final bound is independent of it.
Only the mean of the least rank is assumed finite.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace MGkQueue

namespace Input

/-- Mean service truncated at `B`. -/
def transferMean (D : Input) (B : ℝ) := ∫ s, min (size s) B ∂D.G

lemma transfer_service_int (D : Input) {B : ℝ} (hB : 0 ≤ B) :
    Integrable (fun s => min (size s) B) D.G :=
  bounded_int (by unfold size; fun_prop)
    (fun s => le_min (size_nn _) hB) (fun _ => min_le_right _ B)

lemma transferMean_eq (D : Input) {B : ℝ} (hB : 0 ≤ B) :
    D.transferMean B = D.load - D.tail B := by
  rw [transferMean, load, tail, ← integral_sub D.finiteMean (D.tail_int hB)]
  apply integral_congr_ae
  refine .of_forall fun s => ?_
  dsimp only [excess]
  rcases le_total (size s) B with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_zero]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
    ring

/-- Strict overload of `a` servers persists after capping the input
at some finite value and allowing a small positive margin. -/
lemma transfer_parameters (D : Input) {a : ℝ} (ha : 0 ≤ a) (hlt : a < D.load) :
    ∃ B θ : ℝ, 0 ≤ B ∧ 0 < θ ∧ θ ≤ 1 ∧ a * (1+θ) < D.transferMean B := by
  obtain ⟨B,hB,hsmall⟩ := D.small_tail (sub_pos.mpr hlt)
  have hb : a < D.transferMean B := by
    rw [D.transferMean_eq hB]
    linarith
  let θ := min 1 ((D.transferMean B - a)/(a+1))
  have hap : 0 < a+1 := by linarith
  have hp : 0 < θ := lt_min zero_lt_one (div_pos (sub_pos.mpr hb) hap)
  have hmargin := (le_div_iff₀ hap).mp
    (show θ ≤ (D.transferMean B - a)/(a+1) from min_le_right _ _)
  exact ⟨B, θ, hB, hp, min_le_left _ _, by linarith⟩

end Input

namespace Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X) (D : Input)
variable (i l : Fin (k+1)) {θ K B : ℝ}

def transferZ (K : ℝ) (v : X) := Transfer.cap l K (M.work v)
def transferP (θ K : ℝ) (v : X) := Transfer.potential i l θ K (M.work v)

lemma transferZ_meas (K : ℝ) : Measurable (M.transferZ l K) :=
  (M.coord_meas l).min measurable_const

lemma transferP_meas (θ K : ℝ) : Measurable (M.transferP i l θ K) :=
  (M.transferZ_meas l K).mul (Finset.measurable_sum (Finset.Iic i)
    fun j _ => (M.coord_meas j).min (measurable_const.mul (M.transferZ_meas l K)))

lemma transferZ_int (μ : Measure X) [IsFiniteMeasure μ] (hK : 0 ≤ K) :
    Integrable (M.transferZ l K) μ :=
  bounded_int (M.transferZ_meas l K) (fun _ => Transfer.cap_nn _ hK _)
    (fun _ => Transfer.cap_le _ _ _)

lemma transferP_int (μ : Measure X) [IsFiniteMeasure μ] (hθ : 0 ≤ θ) (hK : 0 ≤ K) :
    Integrable (M.transferP i l θ K) μ :=
  bounded_int (M.transferP_meas i l θ K) (fun _ => Transfer.potential_nn _ _ hθ hK _)
    (fun _ => Transfer.potential_le _ _ hθ hK _)

lemma transferP_comp {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {g : Y → X} (hg : Measurable g) (hθ : 0 ≤ θ) (hK : 0 ≤ K) :
    Integrable (fun z => M.transferP i l θ K (g z)) μ :=
  bounded_int ((M.transferP_meas i l θ K).comp hg)
    (fun _ => Transfer.potential_nn _ _ hθ hK _)
    (fun _ => Transfer.potential_le _ _ hθ hK _)

/-- First average over the gap, whose capped mean is at most one. -/
lemma transfer_gap (hil : i.val + 1 = l.val)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hK : 0 ≤ K) (hB : 0 ≤ B) (v : X) (s : ℝ) :
    M.transferP i l θ K v +
      (M.transferZ l K v - (M.W v+B)/θ)*min (size s) B -
      (l.val:ℝ)*(1+θ)*M.transferZ l K v ≤
      ∫ t, M.transferP i l θ K (M.update v (s,t)) ∂gap := by
  let c := M.transferP i l θ K v +
      (M.transferZ l K v - (M.W v+B)/θ)*min (size s) B
  let r := (l.val:ℝ)*(1+θ)*M.transferZ l K v
  have hr : 0 ≤ r := mul_nonneg (by positivity) (Transfer.cap_nn _ hK _)
  have hm : (∫ t, c - r * min (size t) K ∂gap) ≤
      ∫ t, M.transferP i l θ K (M.update v (s,t)) ∂gap := by
    refine integral_mono ((integrable_const c).sub ((min_int hK).const_mul r))
      (M.transferP_comp i l (M.gap_meas v s) hθ.le hK) (fun t => ?_)
    change c - r * min (size t) K ≤ Transfer.potential i l θ K (M.work (M.update v (s,t)))
    rw [M.project]
    exact Transfer.step i l hil hθ hθ1 hK hB (M.work v) s t
  rw [integral_sub (integrable_const _) ((min_int hK).const_mul _), avg_const,
    integral_const_mul, min_mean hK] at hm
  exact le_trans (sub_le_sub le_rfl (mul_le_of_le_one_right hr
    (sub_le_self _ (Real.exp_pos _).le))) hm

/-- Then average over the service mark, independent of the old state. -/
lemma transfer_step (hil : i.val + 1 = l.val)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hK : 0 ≤ K) (hB : 0 ≤ B) (v : X) :
    M.transferP i l θ K v +
      (M.transferZ l K v - (M.W v+B)/θ)*D.transferMean B -
      (l.val:ℝ)*(1+θ)*M.transferZ l K v ≤
      ∫ z, M.transferP i l θ K (M.update v z) ∂D.marks := by
  have hi : Integrable (fun z => M.transferP i l θ K (M.update v z)) (D.G.prod gap) :=
    M.transferP_comp i l (M.section_meas v) hθ.le hK
  rw [Input.marks, integral_prod _ hi]
  have hi₁ := (D.transfer_service_int hB).const_mul (M.transferZ l K v - (M.W v+B)/θ)
  have hi₂ := (integrable_const (μ := D.G) (M.transferP i l θ K v)).add hi₁
  have hi₃ := integrable_const (μ := D.G) ((l.val:ℝ)*(1+θ)*M.transferZ l K v)
  have hm := integral_mono (hi₂.sub hi₃) hi.integral_prod_left
    (M.transfer_gap i l hil hθ hθ1 hK hB v)
  rw [integral_sub' hi₂ hi₃, integral_add' (integrable_const _) hi₁, avg_const,
    integral_const_mul, avg_const] at hm
  exact hm


variable [MeasurableSingletonClass X]

/-- The expected capped rank is uniformly bounded in `K`.
Stationarity cancels only expectations of the bounded potential. -/
theorem transfer_balance (hs : D.load < capacity k) (hil : i.val + 1 = l.val)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hw : Integrable M.W (M.stationary D)) :
    (D.transferMean B - (l.val:ℝ)*(1+θ)) *
        (∫ v, M.transferZ l K v ∂M.stationary D) ≤
      ((∫ v, M.W v ∂M.stationary D)+B)/θ * D.transferMean B := by
  letI := M.stationary_prob D hs
  have hp := M.transferP_int i l (M.stationary D) hθ.le hK
  have hz := M.transferZ_int l (M.stationary D) hK
  have hstep : Integrable (fun z => M.transferP i l θ K (M.update z.1 z.2))
      ((M.stationary D).prod D.marks) := M.transferP_comp i l M.step hθ.le hK
  have he : (∫ v, ∫ z, M.transferP i l θ K (M.update v z) ∂D.marks ∂M.stationary D) =
      ∫ v, M.transferP i l θ K v ∂M.stationary D := by
    have him := M.stationary_invariant D hs
    rw [M.advance] at him
    conv_rhs => rw [← him]
    rw [integral_map M.step.aemeasurable (M.transferP_meas i l θ K).aestronglyMeasurable]
    exact (integral_prod _ hstep).symm
  have hb := integrable_const (μ := M.stationary D) B
  have h₁ := (hw.add hb).div_const θ
  have h₂ := (hz.sub h₁).mul_const (D.transferMean B)
  have h₃ := hz.const_mul ((l.val:ℝ)*(1+θ))
  have hm := integral_mono ((hp.add h₂).sub h₃) hstep.integral_prod_left
    (M.transfer_step D i l hil hθ hθ1 hK hB)
  rw [he, integral_sub' (hp.add h₂) h₃, integral_add' hp h₂, integral_const_mul,
    integral_mul_const, integral_sub' hz h₁, integral_div, integral_add' hw hb, avg_const] at hm
  linarith only [hm]

end Model
end MGkQueue

