module

public import ArbitraryLaw

@[expose] public section

/-!
# Universal stationary FCFS waiting-time formulas

The queue can live on any probability space. No initial job-state
representation or chosen invariant law is required of that queue.
All tail formulas, the extended mean series, its finiteness criterion
and the numerical procedures apply to its physical delays.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.Arbitrary

open RationalGrid

def canonical (A : Data) : (K : ℕ) → 0 < K → Queue K (Arrivals.Path (K-1))
  | 0, h => False.elim (by omega)
  | k+1, _ => reference A k

theorem canonical_stationary {K : ℕ} (hK : 0 < K) (A : Data) (hs : A.offered < (K:ℝ)) :
    (canonical A K hK).Stationary A (Arrivals.stationary A K) := by
  cases K with
  | zero => omega
  | succ k => exact reference_stationary A hs

theorem canonical_wait {K : ℕ} (hK : 0 < K) (A : Data) (j : ℕ)
    (w : Arrivals.Path (K-1)) :
    (canonical A K hK).waiting j w = Arrivals.startTime A j w - Arrivals.epoch j w := by
  cases K with
  | zero => omega
  | succ k => exact reference_wait A k j w

universe u v
variable {K : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    {Ω' : Type v} [MeasurableSpace Ω']

/-- Two realizations can live on unrelated spaces, use different labels,
and be observed at different arrivals. Their ordered workload marginals
and their physical delay laws coincide. -/
theorem same_laws {A : Data} (hK : 0 < K) (hs : A.offered < (K:ℝ))
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Q : Queue K Ω} {Q' : Queue K Ω'} (h : Q.Stationary A P) (h' : Q'.Stationary A P')
    (i j : ℕ) :
    P.map (Q.sorted i) = P'.map (Q'.sorted j) ∧
    P.map (Q.waiting i) = P'.map (Q'.waiting j) := by
  refine ⟨?_, (h.wait_law hK hs i).trans (h'.wait_law hK hs j).symm⟩
  cases K with
  | zero => omega
  | succ k => exact (h.sorted_law hs i).trans (h'.sorted_law hs j).symm

/-- Rational input names give executable tail and capped-mean enclosures,
and a nonnegative rational series for the ordinary mean. -/
structure NumericalAnswers (Q : Queue K Ω) (P : Measure Ω) (d : Oracle) (r : Name) : Prop where
  tail : ∀ j : ℕ, ∀ {t : ℝ} {x : Name}, Names x t → 0 ≤ t →
    Solves (probability d K r x) (P.real {ω | t < Q.waiting j ω})
  capped : ∀ j : ℕ, ∀ {H : ℝ} {x : Name}, Names x H → 0 ≤ H →
    Solves (Cap.search d K r x) (∫ ω, min (Q.waiting j ω) H ∂P)
  refines : Refines d (K-1) r
  mean : ∀ j : ℕ, ∀ h : Refines d (K-1) r, MeanAnswer (estimate d (K-1) r h)
    (∫⁻ ω, ENNReal.ofReal (Q.waiting j ω) ∂P)

/-- Input-only evaluations of the stationary performance of the supplied queue. -/
structure Answers (Q : Queue K Ω) (P : Measure Ω) (A : Data) : Prop where
  distribution : ∀ j, P.map (Q.waiting j) = (A.stationaryFCFS K).map (wait A)
  tail : ∀ j t, P.real {ω | t < Q.waiting j ω} = A.strictTail K t
  mean : ∀ j, (∫⁻ ω, ENNReal.ofReal (Q.waiting j ω) ∂P) =
    A.expectedWait (A.stationaryFCFS K)
  feasible : ∃ q h : ℕ, TailOnly.test A.input.tail (K-1) q h < 1 / 2
  table : ∀ q h : ℕ, TailOnly.test A.input.tail (K-1) q h ≤ 1 / 2 →
    ∀ j, TailTable (fun t => P.real {ω | t < Q.waiting j ω})
      (A.tailApprox K) (TailOnly.error A.input.tail (K-1) q h)
  series : ∀ j, (∫⁻ ω, ENNReal.ofReal (Q.waiting j ω) ∂P) =
    ∑' n, ENNReal.ofReal (increase (A.meanStage K) n)
  finite : ∀ j, (∫⁻ ω, ENNReal.ofReal (Q.waiting j ω) ∂P) ≠ ⊤ ↔ A.input.testIntegral K ≠ ⊤
  numerical : ∀ {d : Oracle} {r : Name}, Presents d A.input → Names r A.rate →
    NumericalAnswers Q P d r

variable {P : Measure Ω} [IsProbabilityMeasure P] {Q : Queue K Ω} {A : Data}

theorem numerical_answers (hK : 2 ≤ K) (hs : A.offered < (K:ℝ)) (h : Q.Stationary A P)
    {d : Oracle} {r : Name} (hd : Presents d A.input) (hr : Names r A.rate) :
    NumericalAnswers Q P d r := by
  have hp : 0 < K := by omega
  have hn := numerical hK hs hd hr
  refine ⟨?_, ?_, hn.refines, ?_⟩
  · intro j t x hx ht
    rw [h.strict_tail hp hs j]
    exact fun _ hε => probability_spec K hK A hs hd hr hx ht hε
  · intro j H x hx hH
    rw [h.capped_mean hp hs j]
    exact Cap.solves hK hs hd hr hx hH
  · intro j he
    rw [h.mean hp hs j]
    exact hn.mean he

theorem universality (hK : 2 ≤ K) (hs : A.offered < (K:ℝ)) (h : Q.Stationary A P) :
    Answers Q P A := by
  have hp : 0 < K := by omega
  have hr := full_resolution K hK A hs
  refine ⟨h.wait_law hp hs, h.strict_tail hp hs, h.mean hp hs, hr.feasible,
    ?_, ?_, ?_, fun hd hx => numerical_answers hK hs h hd hx⟩
  · intro q b hb j
    simp_rw [h.strict_tail hp hs j]
    exact (hr.calculation q b hb).evaluation.tail
  · intro j
    obtain ⟨q,b,hb⟩ := hr.feasible
    exact (h.mean hp hs j).trans (hr.calculation q b hb.le).evaluation.series
  · intro j
    rw [h.mean hp hs j]
    exact hr.finite

/-- Existence and universality from the physical service law and rate alone.
The canonical process is a witness. Every other stationary realization on
any probability space has the stated waiting-time formulas as well. -/
theorem stationary_fcfs (K : ℕ) (hK : 2 ≤ K) (r : ℝ) (hr : 0 < r)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hn : ∀ᵐ s ∂G, 0 ≤ s)
    (hs : ENNReal.ofReal r * serviceMean G < K) :
    let A := Data.ofStable hr hn hs
    IsProbabilityMeasure (Arrivals.stationary A K) ∧
    (canonical A K (by omega)).Stationary A (Arrivals.stationary A K) ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Q : Queue K Ω), Q.Stationary A P → Answers Q P A := by
  intro A
  have hp : 0 < K := by omega
  have hl : A.offered < (K:ℝ) := Data.ofStable_load hr hn hs
  refine ⟨Arrivals.stationary_prob A hp hl, canonical_stationary hp A hl, ?_⟩
  intro Ω _ P _ Q h
  exact universality hK hl h

end MGkQueue.Arbitrary
