module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Tactic.NormNum

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section

namespace WaitingTime

universe u

/-- Stability is expressed using the extended integral of nonnegative service times. -/
def Stable (K : ℕ) (rate : ℝ) (G : Measure ℝ) : Prop :=
  ENNReal.ofReal rate * (∫⁻ s, ENNReal.ofReal s ∂G) < K

def sorted {K : ℕ} (v : Fin K → ℝ) := v ∘ Tuple.sort v

/-- A stationary FCFS queue in physical units. A permutation permits relabelling
of the servers after each arrival. Any server with least workload can be chosen. -/
def Stationary {Ω : Type u} [MeasurableSpace Ω] (K : ℕ) (rate : ℝ)
    (G : Measure ℝ) (P : Measure Ω) (before : ℕ → Ω → Fin K → ℝ)
    (service gap wait : ℕ → Ω → ℝ) : Prop :=
  (∀ n, Measurable (before n)) ∧
  (∀ n, ∀ᵐ ω ∂P, ∀ i, 0 ≤ before n ω i) ∧
  (∀ n, MeasurePreserving (fun ω => (service n ω, gap n ω)) P (G.prod (expMeasure rate))) ∧
  (∀ n, IndepFun (before n) (fun ω => (service n ω, gap n ω)) P) ∧
  (∀ n, P.map (fun ω => sorted (before (n+1) ω)) = P.map (fun ω => sorted (before n ω))) ∧
  ∀ n, ∀ᵐ ω ∂P, ∃ i : Fin K,
    (∀ j, before n ω i ≤ before n ω j) ∧ wait n ω = before n ω i ∧
    ∃ σ : Equiv.Perm (Fin K), ∀ j,
      before (n+1) ω (σ j) =
        max (before n ω j + (if j = i then service n ω else 0) - gap n ω) 0

/-- The integral test in Theorem 1. The law of Y is the law of service time
multiplied by the arrival rate. The zero-load case is evaluated separately. -/
def integralTest (K : ℕ) (rate : ℝ) (G : Measure ℝ) : ℝ≥0∞ :=
  let Y := G.map (fun s => rate * s)
  let a := ∫ y, max y 0 ∂Y
  let d := fun x => ∫ y, max (max y 0 - x) 0 ∂Y
  let M := fun (b : ℝ) => if 0 < b then ∫ y, max y 0 * min (max y 0 / b) 1 ∂Y else a
  let m := ⌊a⌋₊
  let r := K - m
  if a = 0 then 0
  else if a = (m : ℝ) then
    ∫⁻ b in Ioi (0 : ℝ), ENNReal.ofReal (d (b / M b) ^ r)
  else ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (d x ^ r)

/-- Right-endpoint sum for the paper's stage n+1, in physical time units. -/
def stage (L : ℕ → ℝ → ℝ) (rate : ℝ) (n : ℕ) : ℝ :=
  let h := 1 / ((n : ℝ)+1)
  (h * ∑ j ∈ Finset.range ((n+1)*(n+1)), L n (((j : ℝ)+1)*h)) / rate

abbrev Intervals := ℕ → ℚ × ℚ
abbrev Observations := ℚ → Intervals

def Encloses (I : Intervals) (x : ℝ) : Prop :=
  (∀ n, ((I n).1 : ℝ) ≤ x ∧ x ≤ ((I n).2 : ℝ)) ∧
  Tendsto (fun n => ((I n).1 : ℝ)) atTop (𝓝 x) ∧
  Tendsto (fun n => ((I n).2 : ℝ)) atTop (𝓝 x)

def CDFData (g : Observations) (G : Measure ℝ) : Prop :=
  ∀ x : ℚ, 0 ≤ x → Encloses (g x) (cdf G x)

def envelopeValue (slope : ℚ) (rows : List (ℚ × ℚ)) (t : ℝ) : ℝ :=
  rows.foldr (fun z v => min ((z.2 : ℝ) + slope * max ((z.1 : ℝ) - t) 0) v) 1

/-- Existence of a stationary system under the stated input hypotheses. -/
theorem stationary_realization (K : ℕ) (hK : 2 ≤ K) (rate : ℝ) (hp : 0 < rate)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hn : ∀ᵐ s ∂G, 0 ≤ s)
    (hs : Stable K rate G) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ (before : ℕ → Ω → Fin K → ℝ) (service gap wait : ℕ → Ω → ℝ),
        Stationary K rate G P before service gap wait := by
  sorry

/-- Theorem 1. The integral criterion for a finite stationary mean. -/
theorem finite_mean_iff (K : ℕ) (hK : 2 ≤ K) (rate : ℝ) (hp : 0 < rate)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hn : ∀ᵐ s ∂G, 0 ≤ s)
    (hs : Stable K rate G) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (before : ℕ → Ω → Fin K → ℝ) (service gap wait : ℕ → Ω → ℝ)
    (hq : Stationary K rate G P before service gap wait) (j : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (wait j ω) ∂P) ≠ ⊤ ↔ integralTest K rate G ≠ ⊤ := by
  sorry

/-- Theorem 1. The same lower approximations and decreasing errors work for
every stationary realization, every customer and every nonnegative threshold. -/
theorem uniform_tails_and_mean (K : ℕ) (hK : 2 ≤ K) (rate : ℝ) (hp : 0 < rate)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hn : ∀ᵐ s ∂G, 0 ≤ s)
    (hs : Stable K rate G) :
    ∃ (L : ℕ → ℝ → ℝ) (δ B : ℕ → ℝ),
      Antitone δ ∧ Tendsto δ atTop (𝓝 0) ∧ (∀ n, 0 ≤ δ n ∧ δ n ≤ 1) ∧
      B 0 = 0 ∧ (∀ n, B (n+1) = max (B n) (stage L rate n)) ∧
      (∀ n, 0 ≤ B (n+1) - B n) ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (before : ℕ → Ω → Fin K → ℝ) (service gap wait : ℕ → Ω → ℝ),
        Stationary K rate G P before service gap wait → ∀ j,
          (∀ n t, 0 ≤ t → 0 ≤ L n (rate*t) ∧ L n (rate*t) ≤ P.real {ω | t < wait j ω} ∧
            P.real {ω | t < wait j ω} ≤ L n (rate*t) + δ n) ∧
          (∫⁻ ω, ENNReal.ofReal (wait j ω) ∂P) =
            ∑' n, ENNReal.ofReal (B (n+1) - B n) := by
  sorry

/-- Theorem 2. A single pair of coefficient functions works for all input
laws. A finite list of positive rational CDF queries suffices through index i.
The mean coefficients have no threshold or service-mean argument. -/
theorem rational_series :
    ∃ (T : ℕ → Observations → Intervals → Intervals → ℕ → ℚ)
      (M : ℕ → Observations → Intervals → ℕ → ℚ),
      (∀ K g r t i, 0 ≤ T K g r t i ∧ 0 ≤ M K g r i) ∧
      (∀ (r : Intervals) (i : ℕ), ∃ queries : List (ℚ × ℕ),
        (∀ z ∈ queries, 0 < z.1 ∧ z.2 ≤ i) ∧
        ∀ K (g g' : Observations) (r' t t' : Intervals),
          (∀ j, j ≤ i → r j = r' j) → (∀ j, j ≤ i → t j = t' j) →
          (∀ x p, (x,p) ∈ queries → g x p = g' x p) →
          ∀ n, n ≤ i → T K g r t n = T K g' r' t' n ∧ M K g r n = M K g' r' n) ∧
      ∀ K : ℕ, 2 ≤ K → ∀ rate : ℝ, 0 < rate →
      ∀ G : Measure ℝ, ∀ [IsProbabilityMeasure G], (∀ᵐ s ∂G, 0 ≤ s) → Stable K rate G →
      ∀ g r, CDFData g G → Encloses r rate →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (before : ℕ → Ω → Fin K → ℝ) (service gap wait : ℕ → Ω → ℝ),
        Stationary K rate G P before service gap wait → ∀ j,
          (∀ t : ℝ, 0 ≤ t → ∀ b, Encloses b t →
            P {ω | t < wait j ω} = ∑' i, ENNReal.ofReal (T K g r b i)) ∧
          (∫⁻ ω, ENNReal.ofReal (wait j ω) ∂P) = ∑' i, ENNReal.ofReal (M K g r i) := by
  sorry

/-- Theorem 2. Given the service mean, one finite rational table bounds every
strict tail simultaneously, including the probability of a positive wait. -/
theorem uniform_table :
    ∃ table : ℕ → Observations → Intervals → Intervals → ℚ → ℚ × List (ℚ × ℚ),
      ∀ K : ℕ, 2 ≤ K → ∀ rate : ℝ, 0 < rate →
      ∀ G : Measure ℝ, ∀ [IsProbabilityMeasure G], (∀ᵐ s ∂G, 0 ≤ s) → Stable K rate G →
      ∀ g r m, CDFData g G → Encloses r rate → Encloses m (∫ s, s ∂G) →
      ∀ ε : ℚ, 0 < ε →
      let E := table K g r m ε
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (before : ℕ → Ω → Fin K → ℝ) (service gap wait : ℕ → Ω → ℝ),
        Stationary K rate G P before service gap wait → ∀ j, ∀ t : ℝ, 0 ≤ t →
          let U := envelopeValue E.1 E.2 t
          P.real {ω | t < wait j ω} ≤ U ∧ U < P.real {ω | t < wait j ω} + (ε:ℝ) := by
  sorry

/-- Section 12. Two servers, unit arrival rate and service time one half. -/
theorem deterministic_two_servers {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (before : ℕ → Ω → Fin 2 → ℝ) (service gap wait : ℕ → Ω → ℝ)
    (hq : Stationary 2 1 (Measure.dirac (1/2 : ℝ)) P before service gap wait) (j : ℕ) :
    0.096544499517824 < P.real {ω | 0 < wait j ω} ∧
    P.real {ω | 0 < wait j ω} < 0.096544499517825 ∧
    ENNReal.ofReal 0.018970333654783 < (∫⁻ ω, ENNReal.ofReal (wait j ω) ∂P) ∧
    (∫⁻ ω, ENNReal.ofReal (wait j ω) ∂P) < ENNReal.ofReal 0.018970333654784 := by
  sorry

end WaitingTime
