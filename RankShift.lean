module

public import RankClip

@[expose] public section

/-!
# Lifting a shifted drift comparison from one insertion to every history

The comparison uses a nonnegative increasing reward F on workloads, bounded
on boxes, and a one-step bound after integrating the mark and the gap.
The slope cost may be combined with the potential in F. No stationary or
uncapped second moment enters this argument.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X) (D : Input)

lemma rank_expect_le (n : ℕ) {f g : X → ℝ} (hf : Measurable f)
    (hi : Integrable f (M.law D (n+1))) (hj : Integrable g (M.law D n))
    (h : ∀ v, (∫ z, f (M.update v z) ∂D.marks) ≤ g v) :
    (∫ v, f v ∂M.law D (n+1)) ≤ ∫ v, g v ∂M.law D n := by
  rw [M.expect_step D n hf hi]
  rw [M.law_step] at hi
  have hp := (integrable_map_measure hf.aestronglyMeasurable M.step.aemeasurable).mp hi
  exact integral_mono hp.integral_prod_left hj h

lemma rank_shift_balance
    (n : ℕ) {F U V : X → ℝ} {a C : ℝ} (ha : 0 < a) (hc : 0 ≤ C)
    (hf : Measurable F) (hu : Measurable U) (hv : Measurable V)
    (hf0 : ∀ x, 0 ≤ F x) (hv0 : ∀ x, 0 ≤ V x)
    (hfm : ∀ x y, M.work x ≤ M.work y → F x ≤ F y)
    (hvm : ∀ x y, M.work x ≤ M.work y → V x ≤ V y)
    (hfi : ∀ j, Integrable F (M.law D j))
    (hui : Integrable U (M.law D (n+1)))
    (hvi : ∀ j, Integrable V (M.law D j))
    (h : ∀ v, (∫ z, F (M.update v z) + a * U (M.update v z) -
      a * V (M.update v z) ∂D.marks) ≤ F v + C * V v) :
    (∫ v, U v ∂M.law D (n+1)) ≤ ((a+C)/a) * ∫ v, V v ∂M.law D (n+1) := by
  have h₁ := M.order_real D n hf hf0 hfm hfi
  have h₂ := mul_le_mul_of_nonneg_left (M.order_real D n hv hv0 hvm hvi) hc
  have hg : Measurable (fun v => F v + a * U v - a * V v) :=
    (hf.add (measurable_const.mul hu)).sub (measurable_const.mul hv)
  have hi : Integrable (fun v => F v + a * U v) (M.law D (n+1)) :=
    (hfi _).add (hui.const_mul a)
  have ht := M.rank_expect_le D n hg
    (hi.sub ((hvi _).const_mul a)) ((hfi _).add ((hvi _).const_mul C)) h
  simp only [Pi.add_apply] at ht
  rw [integral_sub hi ((hvi _).const_mul a), integral_add (hfi _) (hui.const_mul a),
    integral_add (hfi _) ((hvi _).const_mul C), integral_const_mul, integral_const_mul,
    integral_const_mul] at ht
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith only [ht,h₁,h₂]

/-- Send a cap-independent one-step bound to all finite histories under
the original service distribution. The reward may depend on H. -/
theorem shiftedComparison_of_drift (ha : 0 < D.load) (i : Fin (k+1))
    {C : ℝ} (hc : 0 ≤ C) (F : ℝ → Work k → ℝ)
    (hf : ∀ H, 0 ≤ H → Measurable (F H))
    (hf0 : ∀ H, 0 ≤ H → ∀ v, 0 ≤ F H v)
    (hfm : ∀ H, 0 ≤ H → Monotone (F H))
    (hfb : ∀ H, 0 ≤ H → ∀ B : ℝ, 0 ≤ B →
      ∃ L : ℝ, ∀ v : Work k, (∀ j, v.val j ≤ B) → F H v ≤ L)
    (h : ∀ R : ℝ, 0 < R → ∀ H : ℝ, 0 ≤ H → ∀ v : Work k,
      (∫ z, F H (kw v z) + D.load * excess H ((kw v z).val 0) -
        D.load * D.phi (excess H ((kw v z).val i)) ∂(D.clip R).marks) ≤
        F H v + C * D.phi (excess H (v.val i))) :
    M.shiftedComparison D i ((D.load+C)/D.load) := by
  have hp := div_pos (add_pos_of_pos_of_nonneg ha hc) ha
  refine M.shiftedComparison_of_capped D ha i hp ?_
  intro R hR n H hH
  let V (v : X) := D.phi (excess H ((M.work v).val i))
  have hv : Measurable V :=
    (D.phi_continuous ha).measurable.comp ((excess_meas H).comp (M.coord_meas i))
  have hv0 (v : X) : 0 ≤ V v := D.phi_nn ha (excess_nn _ _)
  have hvm (v w : X) (hvw : M.work v ≤ M.work w) : V v ≤ V w :=
    (D.phi_strictMono ha).monotone (excess_mono H (hvw i))
  have hf' : Measurable (fun v => F H (M.work v)) := (hf H hH).comp M.obs
  have hi (j : ℕ) : Integrable (fun v => F H (M.work v)) (M.law (D.clip R) j) := by
    obtain ⟨L,hL⟩ := hfb H hH (j*R) (by positivity)
    exact M.clip_integrable D hR.le j hf' (fun _ => hf0 H hH _) (C := L) fun _ hh => hL _ hh
  cases n with
  | zero =>
    have hu : Measurable (fun v => excess H (M.W v)) := (excess_meas H).comp M.W_meas
    rw [law, integral_dirac' _ _ hu.stronglyMeasurable]
    have he : M.W M.empty = 0 := by rw [W, (M.reset _).mpr rfl]; rfl
    rw [he, excess, zero_sub, max_eq_right (neg_nonpos.mpr hH)]
    exact mul_nonneg hp.le (integral_nonneg hv0)
  | succ n =>
    refine M.rank_shift_balance (D.clip R) n ha hc hf' ((excess_meas H).comp M.W_meas) hv
      (fun _ => hf0 H hH _) hv0 (fun _ _ h' => hfm H hH h') hvm hi
      (M.coord_excess_int (D.clip R) 0 hH _) (M.clip_phi_int D ha i hH R) ?_
    intro v
    simp only [W, M.project]
    exact h R hR H hH (M.work v)

end MGkQueue.Model
