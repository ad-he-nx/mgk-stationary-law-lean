module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Measurability
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr

/-!
# Exact stationary analysis of the M/G/k queue by a positive series with uniform error bounds
State k represents k + 1 servers. Time is scaled to give mean-one gaps.
Four lemmas certify the FCFS update before the three principal results.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace MGkQueue
variable {k : ℕ}
/-- Workloads of k + 1 servers, sorted in increasing order by ranked. -/
abbrev Vec (k : ℕ) := Fin (k+1) → ℝ
def ranked (v : Vec k) : Vec k := v ∘ Tuple.sort v
/-- Ordered nonnegative workloads. -/
abbrev Work (k : ℕ) := {v : Vec k // Monotone v ∧ ∀ i, 0 ≤ v i}
/-- All servers idle. -/
def idle (k : ℕ) : Work k := ⟨fun _ => 0, monotone_const, fun _ => le_rfl⟩
/-- Positive part. It agrees with the input on nonnegative marks. -/
def size (s : ℝ) := max s 0
/-- Assign the incoming job to a least-loaded server. -/
def post (v : Work k) (s : ℝ) : Vec k :=
  fun i => v.val i + if i = 0 then size s else 0
/-- Kiefer–Wolfowitz update. On the support of the input, both marks are nonnegative. -/
def kw (v : Work k) (z : ℝ × ℝ) : Work k :=
  let u := fun i => max (post v z.1 i - size z.2) 0
  ⟨ranked u, Tuple.monotone_sort u, fun _ => le_max_right _ _⟩
/-- The ordered workload update is measurable. -/
lemma kw_meas : Measurable (fun x : Work k × (ℝ × ℝ) => kw x.1 x.2) := by sorry
/-- A measurable transition projecting to the workload recursion and resetting at zero. -/
structure Model (k : ℕ) (X : Type*) [MeasurableSpace X] where
  empty : X
  work : X → Work k
  update : X → ℝ × ℝ → X
  obs : Measurable work
  step : Measurable (Function.uncurry update)
  reset : ∀ x, work x = idle k ↔ x = empty
  project : ∀ x z, work (update x z) = kw (work x) z
variable {X : Type*} [MeasurableSpace X]
/-- Normalized service times with a finite first moment. -/
structure Input where
  G : Measure ℝ
  prob : IsProbabilityMeasure G
  finiteMean : Integrable size G
attribute [instance] Input.prob
/-- Exponential gap with rate one. -/
def gap := expMeasure 1
instance : IsProbabilityMeasure gap := isProbabilityMeasure_expMeasure one_pos
/-- Offered load in normalized units. -/
def Input.load (D : Input) := ∫ s, size s ∂D.G
/-- Independent service and gap marks. -/
def Input.marks (D : Input) := D.G.prod gap
instance (D : Input) : IsProbabilityMeasure D.marks := by unfold Input.marks; infer_instance
namespace Model
variable (M : Model k X) (D : Input)
lemma section_meas (x : X) : Measurable (M.update x) :=
  M.step.comp (measurable_const.prodMk measurable_id)
/-- Transition kernel from the update and the joint mark law. -/
def kernel : Kernel X X where
  toFun x := D.marks.map (M.update x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun H hH => ?_
    simp only [Measure.map_apply (M.section_meas _) hH]
    exact measurable_measure_prodMk_left (ν := D.marks) (M.step hH)
/-- Pre-arrival law after n transitions from the empty state. -/
def law : ℕ → Measure X
  | 0 => Measure.dirac M.empty
  | n+1 => M.kernel D ∘ₘ law n
end Model

/-- Strict level indicator. -/
def above (x u : ℝ) : ℝ := if x < u then 1 else 0
/-- Total service capacity in normalized units. -/
def capacity (k : ℕ) : ℝ := ↑(k+1)
/-- Half the second moment, possibly infinite. -/
def Input.halfSecond (D : Input) := ∫⁻ s, ENNReal.ofReal (size s ^ 2 / 2) ∂D.G
namespace Model
variable (M : Model k X) (D : Input)
/-- Number of workloads strictly above x. -/
def B (x : ℝ) (v : X) := ∑ i, above x ((M.work v).val i)
/-- Expected number of such workloads at epoch n. -/
def b (x : ℝ) (n : ℕ) := ∫ v, M.B x v ∂M.law D n
/-- Empty probability at epoch n. -/
def e (n : ℕ) := (M.law D n).real {M.empty}
/-- Infimum of the empty probabilities. -/
def p := ⨅ n, M.e D n
/-- Finite-history lower estimate of the limiting empty probability. -/
def L (n : ℕ) := max (M.e D n + M.b D 0 n - D.load) 0
/-- One transition with returns to the empty state removed. -/
def kill (μ : Measure X) := (M.kernel D ∘ₘ μ).restrict {M.empty}ᶜ
/-- Occupation at step n before the first return. -/
def Q : ℕ → Measure X
  | 0 => Measure.dirac M.empty
  | n+1 => M.kill D (Q n)
/-- Total expected occupation in one cycle. -/
def cycle := Measure.sum (M.Q D)
/-- Cycle occupation times the limiting empty mass. -/
def stationary := ENNReal.ofReal (M.p D) • M.cycle D
/-- Finite lower measure through step n. -/
def nu (n : ℕ) := ENNReal.ofReal (M.L D n) • ∑ i ∈ Finset.range (n+1), M.Q D i
/-- Residual probability mass. -/
def R (n : ℕ) := 1 - M.nu D n univ
/-- Positive series terms obtained from the increasing lower measures. -/
def increment : ℕ → Measure X
  | 0 => M.nu D 0
  | n+1 => M.nu D (n+1) - M.nu D n
/-- Least workload in normalized units. -/
def W (v : X) := (M.work v).val 0
/-- Sum of excesses over the least workload. -/
def spread (v : X) := ∑ i, ((M.work v).val i - M.W v)
/-- Integrals of the least workload and spread in the extended nonnegative reals. -/
def meanWait (μ : Measure X) := ∫⁻ v, ENNReal.ofReal (M.W v) ∂μ
def meanSpread (μ : Measure X) := ∫⁻ v, ENNReal.ofReal (M.spread v) ∂μ
/-- Lower and upper estimates from the finite histories, in normalized units. -/
def lowerWait (n : ℕ) := M.meanWait (M.nu D n)
def upperWait (n : ℕ) :=
  (D.halfSecond - M.meanSpread (M.nu D n)) / ENNReal.ofReal (capacity k - D.load)
end Model

/-- Residual start and finish times in reverse arrival order, padded with zeros. -/
abbrev Jobs := ℕ → ℝ × ℝ
/-- Activity of one job and total busy servers at time t with no new arrivals. -/
def occupied (t : ℝ) (j : ℝ × ℝ) := above t j.2 - above t j.1
def servers (t : ℝ) (w : Work k) := ∑ i, above t (w.val i)
/-- Admissible FCFS schedules consistent with the server workloads. -/
structure Valid (w : Work k) (J : Jobs) : Prop where
  start : ∀ i, 0 ≤ (J i).1
  finish : ∀ i, (J i).1 ≤ (J i).2
  fcfs : Antitone (fun i => (J i).1)
  before : ∀ i, (J i).1 ≤ w.val 0
  cover : ∃ n : ℕ, (∀ i, n ≤ i → J i = 0) ∧
    ∀ t : ℝ, 0 ≤ t → ∑ i ∈ Finset.range n, occupied t (J i) = servers t w
/-- Ordered workloads and their complete job schedule. -/
abbrev State (k : ℕ) := {p : Work k × Jobs // Valid p.1 p.2}
/-- Empty schedule with every workload zero. -/
def initial (k : ℕ) : State k :=
  ⟨(idle k, 0), by
    refine ⟨fun _ => le_rfl, fun _ => le_rfl, antitone_const, fun _ => le_rfl,
      0, fun _ _ => rfl, ?_⟩
    intro t ht
    simp [servers, idle, above, not_lt.mpr ht]⟩
/-- Zero workloads characterize the empty state. -/
lemma state_idle (a : State k) : a.val.1 = idle k ↔ a = initial k := by sorry
/-- Reduce both residual job times by one interarrival gap. -/
def passTime (t : ℝ) (j : ℝ × ℝ) : ℝ × ℝ :=
  (max (j.1 - size t) 0, max (j.2 - size t) 0)
/-- Assign to the first free server and advance all clocks. -/
def schedule (a : State k) (z : ℝ × ℝ) : Jobs
  | 0 => passTime z.2 (a.val.1.val 0, a.val.1.val 0 + size z.1)
  | i+1 => passTime z.2 (a.val.2 i)
/-- The update preserves the FCFS schedule constraints. -/
lemma schedule_valid (a : State k) (z : ℝ × ℝ) :
    Valid (kw a.val.1 z) (schedule a z) := by sorry
/-- Update workloads and schedule using the same two marks. -/
def nextState (a : State k) (z : ℝ × ℝ) : State k :=
  ⟨(kw a.val.1 z, schedule a z), schedule_valid a z⟩
/-- The residual schedule update is measurable. -/
lemma schedule_meas : Measurable (fun p : State k × (ℝ × ℝ) => schedule p.1 p.2) := by sorry
/-- The concrete queue, with no stationarity or recurrence assumed. -/
def fcfs (k : ℕ) : Model k (State k) where
  empty := initial k
  work a := a.val.1
  update := nextState
  obs := measurable_fst.comp measurable_subtype_coe
  step := by
    apply Measurable.subtype_mk
    exact (kw_meas.comp ((measurable_fst.comp
      (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_snd)).prodMk schedule_meas
  reset := state_idle
  project := fun _ _ => rfl

/-- Positive arrival rate and nonnegative service law with finite mean. -/
structure Data where
  rate : ℝ
  positive : 0 < rate
  G : Measure ℝ
  prob : IsProbabilityMeasure G
  nonnegative : ∀ᵐ s ∂G, 0 ≤ s
  integrable : Integrable (fun s => s) G
attribute [instance] Data.prob
namespace Data
variable (A : Data)
/-- Scale time by the arrival rate. -/
def scale (s : ℝ) := A.rate * s
lemma scale_meas : Measurable A.scale := measurable_const.mul measurable_id
lemma scale_ae : (size ∘ A.scale) =ᵐ[A.G] (fun s => A.rate * s) := by
  filter_upwards [A.nonnegative] with s hs
  exact max_eq_left (mul_nonneg A.positive.le hs)
/-- Push the service law forward to the normalized clock. -/
def input : Input where
  G := A.G.map A.scale
  prob := (Measure.isProbabilityMeasure_map_iff A.scale_meas.aemeasurable).mpr inferInstance
  finiteMean := by
    have hm : Measurable size := by unfold size; fun_prop
    rw [integrable_map_measure hm.aestronglyMeasurable A.scale_meas.aemeasurable]
    exact (A.integrable.const_mul _).congr A.scale_ae.symm
/-- Arrival rate times mean service time. -/
def offered := A.rate * ∫ s, s ∂A.G
end Data
/-- Numbers waiting and present at the pre-arrival epoch. -/
def queueLength (v : State k) := ∑' i, ENNReal.ofReal (above 0 (v.val.2 i).1)
def population (v : State k) := ∑' i, ENNReal.ofReal (above 0 (v.val.2 i).2)
/-- Waiting and response times in the original time units. -/
def wait (A : Data) (v : State k) := v.val.1.val 0 / A.rate
def response (A : Data) (p : State k × ℝ) := wait A p.1 + size p.2
namespace Data
variable (A : Data)
/-- Stationary mean wait and both finite-history estimates in original time units. -/
def expectedWait (μ : Measure (State k)) := ∫⁻ v, ENNReal.ofReal (wait A v) ∂μ
def lower (k n : ℕ) := (fcfs k).lowerWait A.input n / ENNReal.ofReal A.rate
def upper (k n : ℕ) := (fcfs k).upperWait A.input n / ENNReal.ofReal A.rate
end Data

/-- Conclusions about stationarity, renewal, uniform error and the positive series. -/
structure Certificate (M : Model k X) (D : Input) : Prop where
  probability : IsProbabilityMeasure (M.stationary D)
  invariant : M.kernel D ∘ₘ M.stationary D = M.stationary D
  unique : ∀ μ : Measure X, IsProbabilityMeasure μ → M.kernel D ∘ₘ μ = μ → μ = M.stationary D
  fromEmpty : ∀ H : Set X, Tendsto (fun n => M.law D n H) atTop (𝓝 (M.stationary D H))
  emptyPositive : 0 < M.p D
  emptyMass : M.stationary D {M.empty} = ENNReal.ofReal (M.p D)
  busyLimit : Tendsto (M.b D 0) atTop (𝓝 D.load)
  history : ∀ n, M.law D n =
    ∑ i ∈ Finset.range (n+1), ENNReal.ofReal (M.e D (n-i)) • M.Q D i
  deficit : ∀ n, 0 ≤ M.e D n - M.p D ∧ M.e D n - M.p D ≤ D.load - M.b D 0 n
  runningMax : ∀ n, M.L D n = (Finset.range (n+1)).sup' Finset.nonempty_range_add_one
      (fun j => max (M.e D j + M.b D 0 j - D.load) 0)
  increasing : Monotone (M.nu D)
  convergence : ∀ H : Set X, Tendsto (fun n => M.nu D n H) atTop (𝓝 (M.stationary D H))
  decreasing : Antitone (M.R D)
  vanishing : Tendsto (M.R D) atTop (𝓝 0)
  omittedMass : ∀ n, (M.stationary D - M.nu D n) univ = M.R D n
  bounds : ∀ n (H : Set X), M.nu D n H ≤ M.stationary D H ∧
    M.stationary D H ≤ M.nu D n H + M.R D n
  series : ∀ g : X → ℝ≥0∞, (∫⁻ v, g v ∂M.stationary D) =
    ∑' i, ∫⁻ v, g v ∂M.increment D i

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
      Tendsto (A.upper (K-1)) atTop (𝓝 (A.expectedWait π))) := by sorry

/-- The waiting-time and spread identity holds even when the second moment is infinite. -/
theorem moment_identity (K : ℕ) (hK : 0 < K) (A : Data)
    (hs : A.offered < (K : ℝ)) :
    let M := fcfs (K-1)
    let π := M.stationary A.input
    ENNReal.ofReal ((K : ℝ) - A.offered) * M.meanWait π + M.meanSpread π =
      A.input.halfSecond := by sorry

/-- For a single server the mean reduces to the Pollaczek–Khinchine formula. -/
theorem one_server_mean (A : MGkQueue.Data) (hs : A.offered < 1)
    (h₂ : Integrable (fun s => s^2) A.G) :
    A.expectedWait ((fcfs 0).stationary A.input) =
      ENNReal.ofReal (A.rate * (∫ s, s^2 ∂A.G) / (2 * (1 - A.offered))) := by sorry

end MGkQueue
end
