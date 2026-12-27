module

public import PositiveSeries
public import ScheduledGrid

@[expose] public section

/-!
The actual FCFS queue in the original time units. The argument K is the
number of servers. Internally a Model k uses k+1 servers.

Main result: MGkQueue.fcfs_evaluation. Its hypotheses contain no approximation or
convergence assumptions. The finite operations are defined before the law.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue
namespace Data
variable (A : Data)

/-- Lower estimate of the tail in physical time. -/
def tailApprox (K n : ℕ) (t : ℝ) := A.input.gridTail (K-1) n (A.rate * t)

/-- Real-valued lower estimate of the physical mean, from finitely many thresholds. -/
def meanStage (K n : ℕ) := diagonal (A.input.gridTail (K-1)) n / A.rate

/-- Finite sum for E[min(W,H)] with q positive mesh points. -/
def capApprox (K n q : ℕ) (H : ℝ) :=
  rightSum (A.input.gridTail (K-1) n) (A.rate * H / q) q / A.rate

/-- Stationary probability on the full job state. -/
def stationaryFCFS (K : ℕ) := (fcfs (K-1)).stationary A.input

def strictTail (K : ℕ) (t : ℝ) := (A.stationaryFCFS K).real {v | t < wait A v}

def truncatedMean (K : ℕ) (H : ℝ) :=
  ∫ v, min (wait A v) H ∂A.stationaryFCFS K

lemma cap_units (K : ℕ) (H : ℝ) :
    A.truncatedMean K H =
      (fcfs (K-1)).cappedWait (A.stationaryFCFS K) (A.rate * H) / A.rate := by
  unfold truncatedMean Model.cappedWait
  rw [← integral_div]
  congr 1
  funext v
  rw [← min_div_div_right A.positive.le, mul_div_cancel_left₀ _ A.positive.ne']
  rfl

theorem tail_approx_table (K : ℕ) {δ : ℕ → ℝ}
    (T : TailTable ((fcfs (K-1)).waitTail (A.stationaryFCFS K))
      (A.input.gridTail (K-1)) δ) :
    TailTable (A.strictTail K) (A.tailApprox K) δ where
  tends := T.tends
  bounds := by
    intro n t ht
    have h := T.bounds n (mul_nonneg A.positive.le ht)
    rw [A.waitTail_units] at h
    exact h

theorem meanStage_eq (K n : ℕ) :
    A.meanStage K n =
      (∑ j ∈ Finset.range ((n+1)*(n+1)),
        A.tailApprox K n ((((j:ℝ)+1) * (1/(n+1:ℝ))) / A.rate)) *
        (1 / (n + 1 : ℝ)) / A.rate := by
  simp only [meanStage, diagonal, rightSum, tailApprox,
    mul_div_cancel₀ _ A.positive.ne']
  rw [mul_comm]


theorem capped_table (K : ℕ) {δ : ℕ → ℝ}
    (hp : IsProbabilityMeasure (A.stationaryFCFS K))
    (T : TailTable ((fcfs (K-1)).waitTail (A.stationaryFCFS K)) (A.input.gridTail (K-1)) δ)
    (n q : ℕ) (hq : 0 < q) (H : ℝ) (hH : 0 ≤ H) :
    0 ≤ A.capApprox K n q H ∧ A.capApprox K n q H ≤ A.truncatedMean K H ∧
    A.truncatedMean K H ≤ A.capApprox K n q H + H / q + H * δ n := by
  have ha := A.positive
  have hc := (fcfs (K-1)).table_capped (A.stationaryFCFS K) T n
    (b := A.rate * H / q) (by positivity) q
  rw [mul_div_cancel₀ _ (show (q : ℝ) ≠ 0 by positivity)] at hc
  rw [A.cap_units]
  unfold capApprox
  refine ⟨div_nonneg hc.1 ha.le, div_le_div_of_nonneg_right hc.2.1 ha.le,
    (div_le_div_of_nonneg_right hc.2.2 ha.le).trans ?_⟩
  apply le_of_eq
  field_simp

theorem mean_table (K : ℕ) {δ : ℕ → ℝ}
    (hp : IsProbabilityMeasure (A.stationaryFCFS K))
    (T : TailTable ((fcfs (K-1)).waitTail (A.stationaryFCFS K)) (A.input.gridTail (K-1)) δ) :
    (∀ n, 0 ≤ A.meanStage K n ∧
      ENNReal.ofReal (A.meanStage K n) ≤ A.expectedWait (A.stationaryFCFS K)) ∧
    Tendsto (fun n => ENNReal.ofReal (A.meanStage K n)) atTop
      (𝓝 (A.expectedWait (A.stationaryFCFS K))) := by
  rw [A.expectedWait_eq]
  simp_rw [meanStage, ENNReal.ofReal_div_of_pos A.positive]
  refine ⟨fun n => ?_, ?_⟩
  · have hb := (fcfs (K-1)).diagonal_bounds (A.stationaryFCFS K) T n
    exact ⟨div_nonneg hb.1 A.positive.le, ENNReal.div_le_div_right hb.2 _⟩
  · exact ENNReal.Tendsto.div ((fcfs (K-1)).diagonal_limit (A.stationaryFCFS K) T)
      (.inr (ENNReal.ofReal_pos.mpr A.positive).ne') tendsto_const_nhds
      (.inl ENNReal.ofReal_ne_top)

end Data

/-- The two waiting-time representations, a uniform stopping rule for tails and a
two-sided bound for every capped mean. All times are in the original units. -/
structure Evaluation (K : ℕ) (A : Data) (δ : ℕ → ℝ) : Prop where
  tail : TailTable (A.strictTail K) (A.tailApprox K) δ
  pointwise : ∀ t : ℝ, 0 ≤ t →
    Tendsto (fun n => A.tailApprox K n t) atTop (𝓝 (A.strictTail K t))
  stopping : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, δ n < ε ∧
    ∀ t : ℝ, 0 ≤ t → A.tailApprox K n t ≤ A.strictTail K t ∧
      A.strictTail K t < A.tailApprox K n t + ε
  capped : ∀ n q : ℕ, 0 < q → ∀ H : ℝ, 0 ≤ H →
    0 ≤ A.capApprox K n q H ∧ A.capApprox K n q H ≤ A.truncatedMean K H ∧
    A.truncatedMean K H ≤ A.capApprox K n q H + H / q + H * δ n
  stage : ∀ n, 0 ≤ A.meanStage K n ∧
    ENNReal.ofReal (A.meanStage K n) ≤ A.expectedWait (A.stationaryFCFS K)
  diagonalLimit : Tendsto (fun n => ENNReal.ofReal (A.meanStage K n)) atTop
    (𝓝 (A.expectedWait (A.stationaryFCFS K)))
  positive : ∀ n, 0 ≤ increase (A.meanStage K) n
  series : A.expectedWait (A.stationaryFCFS K) =
    ∑' n, ENNReal.ofReal (increase (A.meanStage K) n)
  partialSum : ∀ n, ∑ i ∈ Finset.range n, ENNReal.ofReal (increase (A.meanStage K) i) =
    ENNReal.ofReal (running (A.meanStage K) n)
  lower : ∀ n, ENNReal.ofReal (running (A.meanStage K) n) ≤
    A.expectedWait (A.stationaryFCFS K)
  increases : Monotone (running (A.meanStage K))
  convergence : Tendsto (fun n => ENNReal.ofReal (running (A.meanStage K) n)) atTop
    (𝓝 (A.expectedWait (A.stationaryFCFS K)))
  infinite : A.expectedWait (A.stationaryFCFS K) = ⊤ ↔
    ∀ B : ℝ, ∃ n, B < running (A.meanStage K) n


theorem evaluation_of_table (K : ℕ) (A : Data) {δ : ℕ → ℝ}
    (hp : IsProbabilityMeasure (A.stationaryFCFS K))
    (T : TailTable ((fcfs (K-1)).waitTail (A.stationaryFCFS K)) (A.input.gridTail (K-1)) δ) :
    Evaluation K A δ := by
  have ht := A.tail_approx_table K T
  obtain ⟨hl, hm⟩ := A.mean_table K hp T
  have hu := fun n => (hl n).2
  exact ⟨ht, fun _ hx => ht.limit hx, fun _ he => ht.uniform he, A.capped_table K hp T,
    hl, hm, increase_nn _, positive_series hu hm, running_sum _, running_le hu,
    running_mono _, running_limit hu hm, running_top_iff hu hm⟩

lemma Data.stable {K : ℕ} (hK : 0 < K) (A : Data) (hs : A.offered < (K : ℝ)) :
    A.input.load < capacity (K-1) := by
  rw [A.load_eq, capacity, Nat.sub_add_cancel hK]
  exact hs

/-- A stable FCFS system, its actual service and exponential input,
a solvable scalar test and both representations for every passing pair.
No second moment hypothesis and no assumption on finiteness of the wait. -/
theorem fcfs_evaluation (K : ℕ) (hK : 2 ≤ K) (A : Data)
    (hs : A.rate * (∫ s, s ∂A.G) < (K : ℝ)) :
    Certificate (fcfs (K-1)) A.input ∧
    (∀ v, (fcfs (K-1)).kernel A.input v = (A.G.prod (expMeasure A.rate)).map
      (fun z => nextState v (A.rate * z.1, A.rate * z.2))) ∧
    (∃ q h : ℕ, A.input.levelBound (K-1) q h < 1 / 2) ∧
    (∀ q h : ℕ, A.input.levelBound (K-1) q h ≤ 1 / 2 →
      Evaluation K A (A.input.gridError (K-1) q h)) := by
  have hh := A.stable (K := K) (by omega) hs
  obtain ⟨hc, ht⟩ := general_MGk (K-1) A (A.load_eq.symm.trans_lt hh)
  refine ⟨hc, ht, A.input.levelBound_nat _ hh, fun q h hl =>
    evaluation_of_table K A hc.probability ?_⟩
  exact (fcfs (K-1)).grid_table A.input hh hl

end MGkQueue
