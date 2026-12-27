module

public import WaitRepresentation

@[expose] public section

/-!
# Direct rational coefficients of the two stationary waiting-time series

The arguments of the two coefficient functions are raw rational observations,
a server count and an index. No proof arguments or unbounded searches occur
in these functions. An index enumerates a pair of finite budgets. Omit a
failed enclosure and keep the best lower endpoint obtained so far.
-/

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace MGkQueue
namespace RationalGrid

/-- All pairs of finite history and arithmetic precision, in square shells. -/
def observation (b : ℕ → Name) (i : ℕ) : ℚ :=
  let v := b (Nat.unpair i).1 (Nat.unpair i).2
  if v.ok then v.lo else 0

/-- Any valid lower endpoint contributes to the limit. No uniformity of
convergence in the history length or input precision is assumed. -/
theorem observation_series {F : ℕ → ℝ} {w : ℝ≥0∞} {b : ℕ → Name}
    (hb : ∀ n, Names (b n) (F n)) (hu : ∀ n, ENNReal.ofReal (F n) ≤ w)
    (ht : Tendsto (fun n => ENNReal.ofReal (F n)) atTop (𝓝 w)) :
    MeanAnswer (observation b) w := by
  let s := observation b
  let r (i : ℕ) := (s i : ℝ)
  have hl (i : ℕ) : ENNReal.ofReal (r i) ≤ w := by
    dsimp only [r, s, observation]
    split
    · rename_i h
      exact (ENNReal.ofReal_le_ofReal ((hb _).sound _ h).1).trans (hu _)
    · simp
  have he : (⨆ i, ENNReal.ofReal (running r i)) = w := by
    refine le_antisymm (iSup_le (running_le hl)) (le_of_tendsto ht (.of_forall ?_))
    intro n
    apply le_of_tendsto (ENNReal.tendsto_ofReal (hb n).lower)
    filter_upwards [(hb n).ready] with p hp
    have hr : r (Nat.pair n p) = (b n p).lo := by
      simp only [r, s, observation, Nat.unpair_pair, hp, if_true]
    rw [← hr]
    exact le_iSup_of_le (Nat.pair n p + 1)
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hv : Tendsto (fun i => ENNReal.ofReal (peak s i)) atTop (𝓝 w) := by
    simp_rw [peak_cast]
    rw [← he]
    exact tendsto_atTop_iSup (fun _ _ h => ENNReal.ofReal_le_ofReal (running_mono r h))
  have hm (i : ℕ) : ENNReal.ofReal (peak s i) ≤ w := by
    rw [peak_cast]
    exact running_le hl i
  refine ⟨delta_nn _, ?_, ?_, monotone_nat_of_le_succ (fun i => sub_nonneg.mp (delta_nn s i)),
    hm, hv, ?_⟩
  · simp_rw [delta_cast]
    rw [ENNReal.tsum_eq_iSup_nat]
    simp_rw [running_sum]
    exact he.symm
  · intro n
    unfold delta
    rw [Finset.sum_range_sub, peak, sub_zero]
  · constructor
    · intro hw B
      rw [hw] at hv
      obtain ⟨n, hn⟩ := (hv.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := B)))).exists
      exact ⟨n, lt_of_not_ge (fun h => not_lt_of_ge (ENNReal.ofReal_le_ofReal h) hn)⟩
    · intro h
      by_contra hw
      obtain ⟨n, hn⟩ := h w.toReal
      have h' := hm n
      rw [← ENNReal.ofReal_toReal hw] at h'
      exact hn.not_ge ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h')

end RationalGrid

open RationalGrid Arbitrary

/-- Rational coefficient for P(W > t), in physical units. -/
def tailCoefficient (K : ℕ) (g : Oracle) (r time : Name) (i : ℕ) : ℚ :=
  delta (observation (CDFOnly.delayRows K g r time)) i

/-- Rational coefficient for E[W], in physical units. -/
def meanCoefficient (K : ℕ) (g : Oracle) (r : Name) (i : ℕ) : ℚ :=
  delta (observation (CDFOnly.meanRows K g r)) i

theorem coefficients_nonnegative (K : ℕ) (g : Oracle) (r time : Name) (i : ℕ) :
    0 ≤ tailCoefficient K g r time i ∧ 0 ≤ meanCoefficient K g r i :=
  ⟨delta_nn _ _, delta_nn _ _⟩


universe u

/-- Only the number of servers, the rate and the service CDF occur in
the mean series. A name of the threshold completes the tail series.
The law of a stationary waiting time is never needed as numerical input. -/
theorem waiting_time_series (K : ℕ) (hK : 2 ≤ K) (rate : ℝ) (hp : 0 < rate)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hn : ∀ᵐ s ∂G, 0 ≤ s)
    (hs : ENNReal.ofReal rate * serviceMean G < K)
    (g : Oracle) (hg : ∀ x : ℚ, 0 ≤ x → Names (g x) (cdf G x))
    (r : Name) (hr : Names r rate) :
    let A := Data.ofStable hp hn hs
    ArrivalResolution K A ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Q : Queue K Ω), Q.Stationary A P → ∀ j,
      (∀ t : ℝ, 0 ≤ t → ∀ time : Name, Names time t →
        (∀ i, 0 ≤ tailCoefficient K g r time i) ∧
        P {ω | t < Q.waiting j ω} = ∑' i, ENNReal.ofReal (tailCoefficient K g r time i)) ∧
      (∀ i, 0 ≤ meanCoefficient K g r i) ∧
      (∫⁻ ω, ENNReal.ofReal (Q.waiting j ω) ∂P) =
        ∑' i, ENNReal.ofReal (meanCoefficient K g r i) := by
  intro A
  have ha : A.offered < (K:ℝ) := Data.ofStable_load hp hn hs
  have hG : CDFNames g A.G := (cdfNames_iff hn).mpr hg
  have hR : Names r A.rate := hr
  have H := arrival_resolution K hK A ha
  obtain ⟨q,h,hsmall⟩ := H.feasible
  have E := (H.calculation q h hsmall.le).evaluation
  have hk : 0 < K := by omega
  refine ⟨H, ?_⟩
  intro Ω _ P _ Q hQ j
  refine ⟨?_, fun _ => delta_nn _ _, ?_⟩
  · intro t ht time hx
    have hu : MeanAnswer (observation (CDFOnly.delayRows K g r time))
        (ENNReal.ofReal (A.strictTail K t)) :=
      observation_series (F := fun n => A.tailApprox K n t)
        (fun n => CDFOnly.tail_spec hR hG (K-1) n (hR.mul hx))
        (fun n => ENNReal.ofReal_le_ofReal (E.tail.bounds n ht).2.1)
        (ENNReal.tendsto_ofReal (E.pointwise t ht))
    have he := hu.identity
    rw [← hQ.strict_tail hk ha j, measureReal_def, ENNReal.ofReal_toReal
      (measure_ne_top P _)] at he
    exact ⟨hu.positive, he⟩
  · have hm : MeanAnswer (observation (CDFOnly.meanRows K g r))
        (A.expectedWait (A.stationaryFCFS K)) :=
      observation_series (fun n => CDFOnly.stage_spec hR hG K n)
        (fun n => (E.stage n).2) E.diagonalLimit
    exact (hQ.mean hk ha j).trans hm.identity

end MGkQueue
