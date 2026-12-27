module

public import ShiftDrain
public import ScaleUpper

@[expose] public section

/-!
A finite-time potential estimate at critical load. Conditional expectation
controls the full next potential. This avoids clipping the service law or
assuming a second moment to justify cancellation.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X) (D : Input)

lemma conditional_integrable (n : ℕ) {g : X → ℝ} (hg : Measurable g)
    (hi : Integrable g (M.law D (n+1))) :
    Integrable (fun v => ∫ z, g (M.update v z) ∂D.marks) (M.law D n) := by
  rw [M.law_step, integrable_map_measure hg.aestronglyMeasurable M.step.aemeasurable] at hi
  exact hi.integral_prod_left

/-- An integrable bound on a nonnegative conditional mean suffices for
integrability under the full next-step distribution. -/
theorem conditional_control (n : ℕ) {f g : X → ℝ} (hf : Measurable f) (hn : ∀ v, 0 ≤ f v)
    (hi : ∀ v, Integrable (fun z => f (M.update v z)) D.marks)
    (hg : Integrable g (M.law D n)) (hb : ∀ v, (∫ z, f (M.update v z) ∂D.marks) ≤ g v) :
    Integrable f (M.law D (n+1)) ∧ (∫ v, f v ∂M.law D (n+1)) ≤ ∫ v, g v ∂M.law D n := by
  have hm := hf.comp M.step
  have ht : Integrable (fun v => ∫ z, f (M.update v z) ∂D.marks) (M.law D n) := by
    refine hg.mono' (hm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      (.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => hn _))]
    exact hb v
  have hu : Integrable f (M.law D (n+1)) := by
    rw [M.law_step, integrable_map_measure hf.aestronglyMeasurable M.step.aemeasurable]
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨.of_forall hi, ?_⟩
    simp only [Function.comp_apply, Function.uncurry_apply_pair, Real.norm_eq_abs,
      abs_of_nonneg (hn _)]
    exact ht
  exact ⟨hu, (M.expect_step D n hf hu).trans_le (integral_mono ht hg hb)⟩


/-- Cancel an increasing potential between successive empty-history laws. -/
theorem cancel_drift {f w g : X → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hf : Measurable f) (hw : Measurable w) (hg : Measurable g)
    (hfn : ∀ v, 0 ≤ f v) (hwn : ∀ v, 0 ≤ w v) (hgn : ∀ v, 0 ≤ g v)
    (hfm : ∀ v v', M.work v ≤ M.work v' → f v ≤ f v')
    (hgm : ∀ v v', M.work v ≤ M.work v' → g v ≤ g v')
    (hwi : ∀ n, Integrable w (M.law D n)) (hgi : ∀ n, Integrable g (M.law D n))
    (hfi : ∀ v, Integrable (fun z => f (M.update v z) + a * w (M.update v z)) D.marks)
    (h₀ : w M.empty = 0)
    (h : ∀ v, (∫ z, f (M.update v z) + a * w (M.update v z) ∂D.marks) ≤
      f v + b * g v + a * ∫ z, g (M.update v z) ∂D.marks) (n : ℕ) :
    (∫ v, w v ∂M.law D n) ≤ (b+a)/a * ∫ v, g v ∂M.law D n := by
  let r := fun v => f v + a * w v
  have hr : Measurable r := hf.add (measurable_const.mul hw)
  have hn : ∀ v, 0 ≤ r v := fun v => add_nonneg (hfn v) (mul_nonneg ha.le (hwn v))
  have hs (j : ℕ) (hi : Integrable f (M.law D j)) :
      Integrable r (M.law D (j+1)) ∧ (∫ v, r v ∂M.law D (j+1)) ≤
        (∫ v, f v ∂M.law D j) + b * (∫ v, g v ∂M.law D j) +
          a * ∫ v, g v ∂M.law D (j+1) := by
    have hh := M.conditional_integrable D j hg (hgi (j+1))
    have hj : Integrable (fun v => f v + b * g v) (M.law D j) :=
      hi.add ((hgi j).const_mul b)
    have hk : Integrable (fun v => f v + b * g v + a * ∫ z, g (M.update v z) ∂D.marks)
        (M.law D j) := hj.add (hh.const_mul a)
    obtain ⟨hl, hm⟩ := M.conditional_control D j hr hn hfi hk h
    rw [integral_add hj (hh.const_mul a), integral_add hi ((hgi j).const_mul b),
      integral_const_mul, integral_const_mul, ← M.expect_step D j hg (hgi (j+1))] at hm
    exact ⟨hl, hm⟩
  have hfi' (j : ℕ) : Integrable f (M.law D j) := by
    induction j with
    | zero => rw [law]; exact integrable_dirac' hf.stronglyMeasurable (by simp)
    | succ j ih =>
      refine (hs j ih).1.mono' hf.aestronglyMeasurable (.of_forall fun v => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hfn _)]
      exact le_add_of_nonneg_right (mul_nonneg ha.le (hwn _))
  cases n with
  | zero =>
    rw [law, integral_dirac' _ _ hw.stronglyMeasurable, h₀]
    exact mul_nonneg (by positivity) (integral_nonneg hgn)
  | succ n =>
    have hu := (hs n (hfi' n)).2
    unfold r at hu
    rw [integral_add (hfi' _) ((hwi _).const_mul _), integral_const_mul] at hu
    have hf' := M.order_real D n hf hfn hfm hfi'
    have hg' := M.order_real D n hg hgn hgm hgi
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith only [hu, hf', mul_le_mul_of_nonneg_left hg' hb]


end MGkQueue.Model

namespace MGkQueue
open CriticalShift

/-- The factor Λ_m in the integer-load comparison. -/
def Input.lambdaCrit (D : Input) := (noise D + D.load) / D.load

lemma Input.lambdaCrit_pos (D : Input) (ha : 0 < D.load) : 0 < D.lambdaCrit := by
  unfold lambdaCrit noise
  positivity

namespace Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X) (D : Input)

/-- The shifted critical-rank estimate at all finite horizons for the original
service law. Only the first service moment is used. -/
theorem critical_shift (l : Fin (k+1)) (hl : 0 < l.val) (hm : D.load = (l.val:ℝ)) :
    M.shiftedComparison D l D.lambdaCrit := by
  let i : Fin (k+1) := ⟨l.val-1, by omega⟩
  have hil : i.val + 1 = l.val := Nat.sub_add_cancel hl
  have ha : 0 < D.load := hm.symm ▸ Nat.cast_pos.mpr hl
  have hb : 0 ≤ noise D := by unfold noise; positivity
  apply M.shiftedComparison_of_real D ha l (D.lambdaCrit_pos ha)
  intro n H hH
  let f := fun v => debt D i l H (M.work v)
  let w := fun v => coord H (M.work v) 0
  let g := fun v => scale D l H (M.work v)
  have he : w M.empty = 0 := by
    unfold w coord
    rw [(M.reset _).mpr rfl]
    simp [idle, excess, hH]
  refine M.cancel_drift D (f := f) (w := w) (g := g) ha hb
    ((debt_meas D ha i l H).comp M.obs) ((CriticalShift.coord_meas H 0).comp M.obs)
    ((scale_meas D ha l H).comp M.obs)
    (fun _ => debt_nn D ha _ _ _ _) (fun _ => coord_nn _ _ _)
    (fun _ => scale_nn D ha _ _ _)
    (fun _ _ h => debt_mono D ha i l H h) (fun _ _ h => scale_mono D ha l H h)
    (M.coord_excess_int D 0 hH) (M.coord_phi_int D ha l hH) ?_ he ?_ n
  · intro v
    simp only [f, w, M.project]
    exact total_int D ha i l H hil hm _
  · intro v
    simp only [f, w, g, M.project]
    exact conditional_drift D ha i l H hil hm hH _

theorem meanWait_finite_critical [MeasurableSingletonClass X] (hs : D.load < capacity k)
    {m : ℕ} (hm : m ≤ k) (hm0 : 0 < m) (ha : D.load = (m:ℝ))
    (hI : D.criticalPower (k+1-m) 0 ≠ ⊤) :
    M.meanWait (M.stationary D) ≠ ⊤ :=
  M.critical_sufficiency D hs ⟨m, Nat.lt_succ_of_le hm⟩ hm0 ha
    (D.lambdaCrit_pos (by rw [ha]; exact Nat.cast_pos.mpr hm0))
    (M.critical_shift D _ hm0 ha) hI

end Model
end MGkQueue
