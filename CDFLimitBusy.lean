module

public import Evaluation

@[expose] public section

/-!
# Occupancy bounds at high load

For K servers and offered load a, the probability of no wait is at most
K − a. Conditioning on the last exponential gap extends this to every
physical threshold t, with multiplier exp(λt). Thus delay probabilities
tend to one uniformly on bounded intervals as a approaches K from below.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
noncomputable section
namespace MGkQueue.Information

private lemma average_complement {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    {C : ℝ} (h : ∀ v, 1 - f v ≤ C * (1 - g v)) :
    1 - (∫ v, f v ∂μ) ≤ C * (1 - ∫ v, g v ∂μ) := by
  have he := integral_mono ((integrable_const (1:ℝ)).sub hf)
    (((integrable_const (1:ℝ)).sub hg).const_mul C) h
  simp only [Pi.sub_apply] at he
  rwa [integral_sub (integrable_const _) hf, integral_const_mul,
    integral_sub (integrable_const _) hg, avg_const] at he

private lemma last_gap {k : ℕ} (D : Input) (v : Work k) {x : ℝ} (hx : 0 ≤ x) :
    1 - Grid.future D x 1 v ≤ Real.exp x * (1 - Grid.future D 0 1 v) := by
  rw [Grid.future_one D hx, Grid.future_one D le_rfl]
  refine average_complement (Grid.future_one_int D hx v)
    (Grid.future_one_int D le_rfl v) fun s => ?_
  let u := Grid.bottom v s
  change 1 - Grid.smooth x u ≤ Real.exp x * (1 - Grid.smooth 0 u)
  rw [Grid.smooth, Grid.smooth, sub_sub_cancel, sub_sub_cancel,
    ← Real.exp_add, Real.exp_le_exp]
  have h : excess 0 u ≤ x + excess x u := by
    refine max_le ?_ (add_nonneg hx (excess_nn _ _))
    linarith only [le_max_left (u-x) (0:ℝ), show max (u-x) 0 = excess x u from rfl]
  linarith only [h]

section Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (M : Model k X) (D : Input) (hs : D.load < capacity k)

include hs

private lemma stationary_step (x : ℝ) :
    M.waitTail (M.stationary D) x =
      ∫ v, Grid.future D x 1 (M.work v) ∂M.stationary D := by
  have h : Tendsto (fun n => ∫ v, Grid.future D x 1 (M.work v) ∂M.law D n)
      atTop (𝓝 (M.waitTail (M.stationary D) x)) := by
    simp_rw [Grid.future_add]
    exact (M.waitTail_limit D hs x).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique h (M.bounded_limit D hs
    ((Grid.future_meas D x 1).comp M.obs) (fun _ => Grid.future_nn _ _ _ _)
      (fun _ => Grid.future_le _ _ _ _))

private lemma empty_probability :
    1 - M.waitTail (M.stationary D) 0 ≤ capacity k - D.load := by
  letI := M.stationary_prob D hs
  have he : (∫ v, M.B 0 v ∂M.stationary D) ≤
      ∫ v, above 0 (M.W v) + (k:ℝ) ∂M.stationary D := by
    refine integral_mono (M.B_int 0 _) ((M.waitInd_int _ 0).add (integrable_const _)) fun v => ?_
    rw [Model.B, Fin.sum_univ_succ]
    have hh := Finset.sum_le_sum (s := Finset.univ)
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) => above_le 0 ((M.work v).val i.succ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hh
    exact add_le_add le_rfl hh
  rw [M.stationary_busy D hs, integral_add (M.waitInd_int _ 0) (integrable_const _),
    avg_const] at he
  rw [Model.waitTail, capacity, Nat.cast_add, Nat.cast_one]
  linarith only [he]

private lemma tail_bounds {x : ℝ} (hx : 0 ≤ x) :
    1 - M.waitTail (M.stationary D) x ≤ Real.exp x * (capacity k - D.load) ∧
    capacity k * M.waitTail (M.stationary D) x ≤ D.load := by
  letI := M.stationary_prob D hs
  constructor
  · refine le_trans ?_
      (mul_le_mul_of_nonneg_left (empty_probability M D hs) (Real.exp_pos x).le)
    rw [stationary_step M D hs,stationary_step M D hs 0]
    exact average_complement (Grid.future_comp_int M.obs D x 1)
      (Grid.future_comp_int M.obs D 0 1) fun _ => last_gap D _ hx
  · rw [← M.stationary_busy D hs, Model.waitTail, ← integral_const_mul]
    refine integral_mono ((M.waitInd_int _ x).const_mul _) (M.B_int _ _) fun v => ?_
    rw [← cap_sum, Model.B]
    refine Finset.sum_le_sum fun i _ => ?_
    refine le_trans ?_ (above_mono 0 (least_le (M.work v) i))
    change above x (M.W v) ≤ above 0 (M.W v)
    unfold above
    split
    · rename_i h
      rw [if_pos (hx.trans_lt h)]
    · split <;> norm_num

end Model

/-- Occupancy gives bounds at every nonnegative threshold without
any higher moment or tail assumptions on the service law. -/
theorem delay_bounds (A : Data) {K : ℕ} (hK : 2 ≤ K) (hs : A.offered < (K:ℝ))
    {t : ℝ} (ht : 0 ≤ t) :
    1 - A.strictTail K t ≤ Real.exp (A.rate*t) * ((K:ℝ) - A.offered) ∧
    (K:ℝ) * A.strictTail K t ≤ A.offered := by
  have hk : 0 < K := by omega
  have h := tail_bounds (fcfs (K-1)) A.input (A.stable hk hs) (mul_nonneg A.positive.le ht)
  simp only [A.waitTail_units, A.load_eq, capacity, Nat.sub_add_cancel hk] at h
  exact h

end MGkQueue.Information
