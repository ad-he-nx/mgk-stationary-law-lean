module

public import CustomerEvaluation

@[expose] public section

/-!
# Regularity of the strict FCFS waiting tail

A final fresh gap makes the strict waiting tail Lipschitz on the closed
nonnegative half-line. The result includes its value at zero even if
the waiting distribution has a large atom there.
-/

open Filter Topology MeasureTheory
noncomputable section
namespace MGkQueue
namespace Grid

lemma smooth_threshold {x y : ℝ} (hxy : x ≤ y) (u : ℝ) :
    smooth x u ≤ smooth y u + (y-x) := by
  have he : smooth x u = smooth y (u+(y-x)) := by
    rw [smooth,smooth,excess,excess,show u+(y-x)-y = u-x by ring]
  rw [he]
  exact smooth_shift _ (sub_nonneg.mpr hxy) le_rfl

lemma future_threshold {k : ℕ} (D : Input) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (v : Work k) :
    future D x 1 v ≤ future D y 1 v + (y-x) := by
  have hy := hx.trans hxy
  rw [future_one D hx, future_one D hy]
  have hi := future_one_int D hy v
  have h := integral_mono (future_one_int D hx v) (hi.add (integrable_const (y-x)))
    (fun s => smooth_threshold hxy (bottom v s))
  simpa only [Pi.add_apply,integral_add hi (integrable_const _),avg_const] using! h

end Grid

namespace Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X)

/-- The normalized tail has slope bounded by one, independently of load. -/
theorem waitTail_shift [MeasurableSingletonClass X] (D : Input)
    (hs : D.load < capacity k) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    M.waitTail (M.stationary D) x ≤ M.waitTail (M.stationary D) y + (y-x) := by
  have ht := tendsto_add_atTop_nat 1
  refine le_of_tendsto_of_tendsto'
    ((M.waitTail_limit D hs x).comp ht)
    (((M.waitTail_limit D hs y).comp ht).add_const (y-x)) fun n => ?_
  change M.waitTail (M.law D (n+1)) x ≤ M.waitTail (M.law D (n+1)) y + (y-x)
  rw [waitTail,waitTail, ← Grid.future_add, ← Grid.future_add]
  have hi := Grid.future_comp_int (μ := M.law D n) M.obs D y 1
  have h := integral_mono (Grid.future_comp_int (μ := M.law D n) M.obs D x 1)
    (hi.add (integrable_const (y-x))) (fun v => Grid.future_threshold D hx hxy (M.work v))
  simpa only [Pi.add_apply,integral_add hi (integrable_const _),avg_const] using! h

end Model

namespace Data
variable (A : Data) {K : ℕ}

theorem strictTail_rate (hK : 0 < K) (hs : A.offered < (K:ℝ))
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    A.strictTail K x ≤ A.strictTail K y + A.rate*(y-x) := by
  have h := (fcfs (K-1)).waitTail_shift A.input (A.stable hK hs)
    (mul_nonneg A.positive.le hx) (mul_le_mul_of_nonneg_left hxy A.positive.le)
  rw [A.waitTail_units, A.waitTail_units, ← mul_sub] at h
  exact h

theorem strictTail_anti (hK : 0 < K) (hs : A.offered < (K:ℝ)) :
    Antitone (A.strictTail K) := by
  haveI : IsProbabilityMeasure (A.stationaryFCFS K) :=
    (fcfs (K-1)).stationary_prob _ (A.stable hK hs)
  intro x y h
  exact measureReal_mono (fun _ hw => h.trans_lt hw)

theorem strictTail_zero_atTop (hK : 0 < K) (hs : A.offered < (K:ℝ)) :
    Tendsto (A.strictTail K) atTop (𝓝 0) := by
  haveI : IsProbabilityMeasure (A.stationaryFCFS K) :=
    (fcfs (K-1)).stationary_prob _ (A.stable hK hs)
  let f := fun t : ℝ => fun v : State (K-1) => above t (wait A v)
  have he (t : ℝ) : A.strictTail K t = ∫ v, f t v ∂A.stationaryFCFS K := by
    rw [strictTail, ← integral_indicator_one (measurableSet_lt measurable_const (wait_meas A))]
    rfl
  simp_rw [show A.strictTail K = fun t => ∫ v, f t v ∂A.stationaryFCFS K from funext he]
  have ht : Tendsto (fun t => ∫ v, f t v ∂A.stationaryFCFS K) atTop
      (𝓝 (∫ _ : State (K-1), (0:ℝ) ∂A.stationaryFCFS K)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (.of_forall fun t => ((above_meas t).comp (wait_meas A)).aestronglyMeasurable)
      (.of_forall fun t => .of_forall fun v => ?_) (integrable_const _)
      (.of_forall fun v => ?_)
    · rw [Real.norm_eq_abs,abs_of_nonneg (above_nn _ _)]
      exact above_le _ _
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (wait A v)] with t ht
      exact (if_neg (not_lt.mpr ht)).symm
  simpa only [integral_zero] using! ht

end Data
end MGkQueue
