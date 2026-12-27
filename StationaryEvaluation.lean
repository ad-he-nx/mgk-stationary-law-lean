module

public import RationalMean
public import BoxInput
public import RankStopping
public import TailOnlyTable

@[expose] public section

/-!
# Stationary FCFS M/G/K waiting time

The public entry point is MGkQueue.full_resolution. K is the actual server
count. The only hypotheses beyond the data of the queue are K ≥ 2 and
stability. Real-valued identities apply to every such input. The numerical
part specifies precisely which rational queries give executable answers.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace MGkQueue
namespace RationalGrid

def Terminates (d : Oracle) (k : ℕ) (rate : Name) (t : Name) (ε : ℚ) : Prop :=
  ∃ j, (candidate d k (fun p => rate p * t p) ε j).ok = true

/-- Search for a rational enclosure. The final argument is erased at runtime. -/
def evaluate (d : Oracle) (k : ℕ) (rate : Name) (t : Name) (ε : ℚ)
    (h : Terminates d k rate t ε) : Box :=
  candidate d k (fun p => rate p * t p) ε (Nat.find h)

/-- The only extra numerical data are names of input quantities. No return
probability, limit, service second moment, or convergence oracle is needed. -/
structure Numerical (K : ℕ) (A : Data) (d : Oracle) (rate : Name) : Prop where
  terminates : ∀ {t : ℝ} {x : Name}, Names x t → 0 ≤ t → ∀ ε : ℚ, 0 < ε →
    Terminates d (K-1) rate x ε
  tail : ∀ {t : ℝ} {x : Name}, Names x t → 0 ≤ t → ∀ ε : ℚ, 0 < ε →
    ∀ h : Terminates d (K-1) rate x ε, Encloses (evaluate d (K-1) rate x ε h) (A.strictTail K t) ε
  refines : Refines d (K-1) rate
  mean : ∀ h : Refines d (K-1) rate,
    MeanAnswer (estimate d (K-1) rate h) (A.expectedWait (A.stationaryFCFS K))

theorem numerical {K : ℕ} (hK : 2 ≤ K) {A : Data} (hs : A.offered < (K:ℝ))
    {d : Oracle} {rate : Name} (hd : Presents d A.input) (hr : Names rate A.rate) :
    Numerical K A d rate := by
  have hc := A.stable (K:=K) (by omega) hs
  obtain ⟨_,_,⟨q,h,hh⟩,ht⟩ := fcfs_evaluation K hK A hs
  refine ⟨fun hx _ _ he => candidate_exists hd hc (hr.mul hx) he, ?_,
    refines_of_input hd hr K, fun _ => meanAnswer (ht q h hh.le) hd hr _⟩
  intro t x hx ht' ε _ h'
  have hu := candidate_sound (fcfs (K-1)) hd hc (hr.mul hx) (mul_nonneg A.positive.le ht')
    (Nat.find h') (Nat.find_spec h')
  rw [A.waitTail_units] at hu
  exact hu

end RationalGrid


open RationalGrid

/-- All claims involving the auxiliary pair q,h are checked for every
passing pair. A strictly passing pair exists under the load hypothesis. -/
structure Certified (K : ℕ) (A : Data) (q h : ℕ) : Prop where
  evaluation : Evaluation K A (TailOnly.error A.input.tail (K-1) q h)
  decreasing : Antitone (TailOnly.error A.input.tail (K-1) q h)
  errorRange : ∀ n, 0 ≤ TailOnly.error A.input.tail (K-1) q h n ∧
    TailOnly.error A.input.tail (K-1) q h n ≤ 1
  enclosure : ∀ n, A.meanLower K q h n ≤ A.expectedWait (A.stationaryFCFS K) ∧
    A.expectedWait (A.stationaryFCFS K) ≤ A.meanLower K q h n + A.certifiedWidth K q h n
  lowerLimit : Tendsto (A.meanLower K q h) atTop (𝓝 (A.expectedWait (A.stationaryFCFS K)))
  upperLimit : Tendsto (fun n => A.meanLower K q h n + A.certifiedWidth K q h n)
    atTop (𝓝 (A.expectedWait (A.stationaryFCFS K)))
  vanishingWidth : A.input.testIntegral K ≠ ⊤ → Tendsto (A.certifiedWidth K q h) atTop (𝓝 0)

/-- Stationary FCFS waiting time, together with a finiteness criterion, two-sided
analytical mean bounds and a rational implementation relative to input data. -/
structure Resolution (K : ℕ) (A : Data) : Prop where
  stationarity : Certificate (fcfs (K-1)) A.input
  fcfsStep : ∀ v, (fcfs (K-1)).kernel A.input v = (A.G.prod (expMeasure A.rate)).map
    (fun z => nextState v (A.rate * z.1, A.rate * z.2))
  feasible : ∃ q h : ℕ, TailOnly.test A.input.tail (K-1) q h < 1 / 2
  calculation : ∀ q h : ℕ, TailOnly.test A.input.tail (K-1) q h ≤ 1 / 2 → Certified K A q h
  finite : A.expectedWait (A.stationaryFCFS K) ≠ ⊤ ↔ A.input.testIntegral K ≠ ⊤
  zero : A.offered = 0 →
    (∀ t, 0 ≤ t → A.strictTail K t = 0) ∧ A.expectedWait (A.stationaryFCFS K) = 0
  executable : ∀ {d : Oracle} {r : Name}, Presents d A.input → Names r A.rate → Numerical K A d r
  boundedInput : ∀ {a r : Name} {c : ℚ → ℚ → Name}, Names a A.offered → Names r A.rate →
    (∀ q x : ℚ, 0 ≤ x → Names (c q x) (∫ s, min (size ((q:ℝ)*s)) (x:ℝ) ∂A.G)) →
      Numerical K A (fromPhysical a r c) r

/-- One unconditional entry point for every stable service law. A representation of the input is needed only for the executable
clauses. The exact mean is an extended nonnegative real. -/
theorem full_resolution (K : ℕ) (hK : 2 ≤ K) (A : Data)
    (hs : A.rate * (∫ s, s ∂A.G) < (K:ℝ)) : Resolution K A := by
  obtain ⟨hc, ht, he, hu⟩ := evaluation_from_integrated_tail K hK A hs
  have hp : 0 < K := by omega
  refine ⟨hc, ht, he, ?_, A.mean_criterion hK hs, A.zero_offered,
    fun hd hr => numerical hK hs hd hr,
    fun ha hr hf => numerical hK hs (fromPhysical_spec ha hr hf) hr⟩
  intro q h hb
  obtain ⟨hm, hg, ev⟩ := hu q h hb
  rw [TailOnly.test_eq] at hb
  exact ⟨ev, hm, hg, A.certified_enclosure hp hs hb, A.meanLower_limit hp hs hb,
    A.meanUpper_limit hp hs hb, A.certifiedWidth_limit hp hs hb⟩

end MGkQueue
