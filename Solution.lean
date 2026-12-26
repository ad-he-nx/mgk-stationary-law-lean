module

public import Examples

/-!
# Exact stationary analysis of the M/G/k queue by a positive series with uniform error bounds

K is the actual server count. State k uses k + 1 servers. Workloads and
scheduled times are multiplied by the arrival rate, so gaps have mean one.
The four preliminary claims certify the FCFS transition. The final claims
give the stationary law, the moment identity and the one-server formula.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace MGkQueue

/-- For every stable queue, the same residual controls all events and response tails.
The second-moment hypothesis applies only to the final mean-wait bounds. -/
theorem stationary_series (K : ℕ) (hK : 0 < K) (A : MGkQueue.Data)
    (hs : A.rate * (∫ s, s ∂A.G) < (K : ℝ)) :
    let M := fcfs (K-1)
    let D := A.input
    let π := M.stationary D
    Certificate M D ∧
    (∀ v, M.kernel D v = (A.G.prod (expMeasure A.rate)).map
      (fun z => nextState v (A.rate * z.1, A.rate * z.2))) ∧
    (∫ v, M.B 0 v ∂π) = A.offered ∧
    (∀ g : State (K-1) → ℝ≥0∞, Measurable g →
      (∫⁻ v, ∫⁻ s, ∫⁻ T, ∫⁻ t in Icc (0:ℝ) T, g (M.update v (s,t))
        ∂volume ∂gap ∂D.G ∂π) = ∫⁻ v, g v ∂π) ∧
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ n, M.R D n < ε ∧ ∀ H : Set (State (K-1)),
      M.nu D n H ≤ π H ∧ π H ≤ M.nu D n H + ε) ∧
    (∀ n t, let H : Set (State (K-1) × ℝ) := {p | t < response A p}
      (M.nu D n).prod A.G H ≤ π.prod A.G H ∧ π.prod A.G H ≤ (M.nu D n).prod A.G H + M.R D n) ∧
    (∫⁻ v, queueLength v ∂π) = ENNReal.ofReal A.rate * A.expectedWait π ∧
    (∫⁻ v, population v ∂π) =
      ENNReal.ofReal A.rate * ∫⁻ p, ENNReal.ofReal (response A p) ∂π.prod A.G ∧
    (∫⁻ p, ENNReal.ofReal (response A p) ∂π.prod A.G) =
      A.expectedWait π + ENNReal.ofReal (∫ s, s ∂A.G) ∧
    (Integrable (fun s => s^2) A.G →
      A.expectedWait π ≠ ⊤ ∧ (∀ n, A.lower (K-1) n ≤ A.expectedWait π ∧
        A.expectedWait π ≤ A.upper (K-1) n) ∧
      Monotone (A.lower (K-1)) ∧ Antitone (A.upper (K-1)) ∧
      Tendsto (A.lower (K-1)) atTop (𝓝 (A.expectedWait π)) ∧
      Tendsto (A.upper (K-1)) atTop (𝓝 (A.expectedWait π))) := stationary_law K hK A hs

/-- The waiting-time and spread identity holds even when the second moment is infinite. -/
theorem moment_identity (K : ℕ) (hK : 0 < K) (A : Data)
    (hs : A.offered < (K : ℝ)) :
    let M := fcfs (K-1)
    let π := M.stationary A.input
    ENNReal.ofReal ((K : ℝ) - A.offered) * M.meanWait π + M.meanSpread π =
      A.input.halfSecond := by
  have hc : capacity (K-1) = (K : ℝ) := by
    unfold capacity
    rw [Nat.sub_add_cancel hK]
  have h : A.input.load < capacity (K-1) := by rw [hc, A.load_eq]; exact hs
  simpa only [hc, A.load_eq] using (fcfs (K-1)).first_moment A.input h

/-- For a single server the mean reduces to the Pollaczek–Khinchine formula. -/
theorem one_server_mean (A : MGkQueue.Data) (hs : A.offered < 1)
    (h₂ : Integrable (fun s => s^2) A.G) :
    A.expectedWait ((fcfs 0).stationary A.input) =
      ENNReal.ofReal (A.rate * (∫ s, s^2 ∂A.G) / (2 * (1 - A.offered))) := Examples.one_server A hs h₂

end MGkQueue

end
