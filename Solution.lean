module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Tactic.NormNum
public import WaitingTime

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section

open MGkQueue MGkQueue.Arbitrary MGkQueue.RationalGrid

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

private theorem asQueue {K : ℕ} {Ω : Type u} [MeasurableSpace Ω] (A : Data) (P : Measure Ω)
    (before : ℕ → Ω → Fin K → ℝ) (service gap wait : ℕ → Ω → ℝ)
    (h : Stationary K A.rate A.G P before service gap wait) :
    (Queue.mk before service gap wait).Stationary A P :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩

private def boxes (r : Intervals) : MGkQueue.RationalGrid.Name :=
  fun i => ⟨(r i).1,(r i).2,true⟩

private theorem boxes_spec {r : Intervals} {x : ℝ} (h : Encloses r x) :
    Names (boxes r) x :=
  ⟨fun i _ => h.1 i, Eventually.of_forall (fun _ => rfl), h.2.1, h.2.2⟩

private def observedCDF (g : Observations) : Oracle := fun x => boxes (g x)

private theorem cdf_spec {g : Observations} {G : Measure ℝ} (h : CDFData g G) :
    ∀ x : ℚ, 0 ≤ x → Names (observedCDF g x) (cdf G x) :=
  fun x hx => boxes_spec (h x hx)

private theorem envelope_eq (r : ℚ) (t : ℝ) (rows : List (ℚ × ℚ)) :
    envelopeValue r rows t = Envelope.value r t rows := by
  induction rows with
  | nil => rfl
  | cons z zs ih =>
    cases z
    unfold envelopeValue at *
    rw [List.foldr_cons, Envelope.value, ih]

private def output (K : ℕ) (g : Observations) (r m : Intervals) (ε : ℚ) :
    ℚ × List (ℚ × ℚ) := by
  classical
  let s : ServiceInput := ⟨boxes r, boxes m, observedCDF g⟩
  exact if h : Envelope.Ready (tailSamples s.integrates K s.rate 0) s.rate ε then
    let T := waitTable s K 0 ε h
    (T.slope, T.marks)
  else (0, [])

/-- Existence of a stationary system under the stated input hypotheses. -/
theorem stationary_realization (K : ℕ) (hK : 2 ≤ K) (rate : ℝ) (hp : 0 < rate)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hn : ∀ᵐ s ∂G, 0 ≤ s)
    (hs : Stable K rate G) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ (before : ℕ → Ω → Fin K → ℝ) (service gap wait : ℕ → Ω → ℝ),
        Stationary K rate G P before service gap wait := by
  let A := Data.ofStable (K := K) hp hn hs
  have H := stationary_fcfs.{0} K hK rate hp G hn hs
  let Q := canonical A K (by omega)
  have f := H.2.1
  exact ⟨Arrivals.Path (K-1), inferInstance, Arrivals.stationary A K, H.1,
    Q.before,Q.service,Q.gap,Q.waiting,f.measurable,f.nonnegative,f.input,
    f.fresh,f.invariant,f.update⟩

/-- Theorem 1. The integral criterion for a finite stationary mean. -/
theorem finite_mean_iff (K : ℕ) (hK : 2 ≤ K) (rate : ℝ) (hp : 0 < rate)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hn : ∀ᵐ s ∂G, 0 ≤ s)
    (hs : Stable K rate G) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (before : ℕ → Ω → Fin K → ℝ) (service gap wait : ℕ → Ω → ℝ)
    (hq : Stationary K rate G P before service gap wait) (j : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (wait j ω) ∂P) ≠ ⊤ ↔ integralTest K rate G ≠ ⊤ := by
  let A := Data.ofStable (K := K) hp hn hs
  have h := (universality hK (Data.ofStable_load (K := K) hp hn hs)
    (asQueue A P before service gap wait hq)).finite j
  have he : A.input.testIntegral K = integralTest K rate G := by
    unfold Input.testIntegral
    by_cases hz : A.input.load = 0
    · rw [ite_eq_left hz]
      exact (ite_eq_left hz).symm
    rw [ite_eq_right hz, A.input.criticalPower_zero (lt_of_le_of_ne A.input.load_nn (Ne.symm hz))]
    exact (ite_eq_right hz).symm
  rw [← he]
  exact h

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
  let A := Data.ofStable (K := K) hp hn hs
  have ha : A.offered < (K:ℝ) := Data.ofStable_load (K := K) hp hn hs
  have H := full_resolution K hK A ha
  obtain ⟨q,b,hb⟩ := H.feasible
  have C := H.calculation q b hb.le
  refine ⟨A.input.gridTail (K-1), TailOnly.error A.input.tail (K-1) q b,
    running (A.meanStage K), C.decreasing, C.evaluation.tail.tends, C.errorRange,
    rfl, fun _ => rfl, C.evaluation.positive, ?_⟩
  intro Ω _ P _ before service gap wait hq j
  have R := universality hK ha (asQueue A P before service gap wait hq)
  exact ⟨fun n _ ht => (R.table q b hb.le j).bounds n ht, R.series j⟩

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
  refine ⟨fun K g r b => tailCoefficient K (observedCDF g) (boxes r) (boxes b),
    fun K g r => meanCoefficient K (observedCDF g) (boxes r),
    fun K g r t i => coefficients_nonnegative K (observedCDF g) (boxes r) (boxes t) i,
    ?_, ?_⟩
  · intro r i
    refine ⟨Queries.through (boxes r) i, fun z hz => Queries.through_valid hz, ?_⟩
    intro K g g' r' t t' hr ht hg n hn
    apply Queries.coefficients_eq (r := boxes r) (r' := boxes r')
      (time := boxes t) (time' := boxes t') (g := observedCDF g) (g' := observedCDF g') K i
      _ _ _ n hn
    · intro j hj
      simp only [boxes, hr j hj]
    · intro j hj
      simp only [boxes, ht j hj]
    · intro x p h
      simp only [observedCDF, boxes, hg x p h]
  · intro K hK rate hp G _ hn hs g r hg hr Ω _ P _ before service gap wait hq j
    let A := Data.ofStable (K := K) hp hn hs
    have H := rational_series_and_uniform_table.{u} K hK rate hp G hn hs
      (observedCDF g) (cdf_spec hg) (boxes r) (boxes_spec hr)
    have R := H.2.2.1 P _ (asQueue A P before service gap wait hq) j
    exact ⟨fun t ht b h => (R.1 t ht (boxes b) (boxes_spec h)).2, R.2.2⟩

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
  refine ⟨output, ?_⟩
  intro K hK rate hp G _ hn hs g r m hg hr hm ε hε E Ω _ P _ before service gap wait hq j t ht
  let A := Data.ofStable (K := K) hp hn hs
  have H := rational_series_and_uniform_table.{u} K hK rate hp G hn hs
    (observedCDF g) (cdf_spec hg) (boxes r) (boxes_spec hr)
  obtain ⟨h,R⟩ := H.2.2.2 (boxes m) (boxes_spec hm) 0 ε hε
  dsimp only [E, output]
  rw [dite_eq_left h, envelope_eq]
  exact R P _ (asQueue A P before service gap wait hq) j t ht

/-- Section 12. Two servers, unit arrival rate and service time one half. -/
theorem deterministic_two_servers {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (before : ℕ → Ω → Fin 2 → ℝ) (service gap wait : ℕ → Ω → ℝ)
    (hq : Stationary 2 1 (Measure.dirac (1/2 : ℝ)) P before service gap wait) (j : ℕ) :
    0.096544499517824 < P.real {ω | 0 < wait j ω} ∧
    P.real {ω | 0 < wait j ω} < 0.096544499517825 ∧
    ENNReal.ofReal 0.018970333654783 < (∫⁻ ω, ENNReal.ofReal (wait j ω) ∂P) ∧
    (∫⁻ ω, ENNReal.ofReal (wait j ω) ∂P) < ENNReal.ofReal 0.018970333654784 := by
  let A : Data := ⟨1,by norm_num,Measure.dirac (1/2 : ℝ),inferInstance,
    by norm_num,integrable_dirac (by simp)⟩
  have ha : A.offered < (↑(2:ℕ) : ℝ) := by norm_num [Data.offered, A]
  have H := universality le_rfl ha (asQueue A P before service gap wait hq)
  have ht : P.real {ω | 0 < wait j ω} = A.strictTail 2 0 := H.tail j 0
  have hm : (∫⁻ ω, ENNReal.ofReal (wait j ω) ∂P) = A.expectedWait (A.stationaryFCFS 2) :=
    H.mean j
  rw [ht,hm]
  exact DemoBound.fifteen_places A rfl rfl

end WaitingTime
