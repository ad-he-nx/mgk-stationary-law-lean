module

public import PrefixTable
public import Splice

@[expose] public section

/-!
Limit of finite-information upper estimates, using only the verified rank
inequality. No undecidability theorem is needed for this obstruction.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace MGkQueue.Information

/-- Preserve both exact observations on [0,R], with CDF thresholds in
physical time. The alternative service law can even have bounded support. -/
theorem hide_large_mean (A : Data) {K : ℕ} (hK : 2 ≤ K) (hs : A.offered < (K:ℝ))
    (hu : ∀ x : ℝ, 0 < A.input.tail x) (R L : ℝ) :
    ∃ B : Data, Matches A B R ∧
      (∀ x : ℝ, x ≤ R → cdf B.G x = cdf A.G x) ∧
      Integrable (fun s => s^2) B.G ∧ (∃ S : ℝ, ∀ᵐ s ∂B.G, s ≤ S) ∧
      B.expectedWait (B.stationaryFCFS K) ≠ ⊤ ∧
      ENNReal.ofReal L < B.expectedWait (B.stationaryFCFS K) := by
  let T := max 0 (max R (R*A.rate)) + 1
  have ht : 0 ≤ T := by unfold T; positivity
  have hr : R ≤ T := by
    have := (le_max_left R (R*A.rate)).trans (le_max_right 0 _)
    unfold T
    linarith
  have hr' : R < T / A.rate := by
    rw [lt_div_iff₀ A.positive]
    have := (le_max_right R (R*A.rate)).trans (le_max_right 0 _)
    unfold T
    linarith
  let c := A.input.tail T / 2
  have hc : 0 < c := half_pos (hu T)
  let d := A.input.rankFactor (K-1) K * A.rate * max L 0
  obtain ⟨b,hb,hb',B,hrate,hload,h₂,hd,hf,hcdf,hbound⟩ :=
    ((eventually_gt_atTop (0:ℝ)).and
      ((eventually_gt_atTop (2*d / c^K)).and (A.splice_cdf ht (hu T)))).exists
  have hs' := hload.trans_lt hs
  have hl := B.stable (K:=K) (by omega) hs'
  refine ⟨B, ⟨hrate,hload,fun x hx hx' => hd x hx (hx'.trans hr)⟩,
    fun x hx => hcdf x (hx.trans_lt hr'), h₂, ⟨_,hbound⟩,
    (B.mean_wait _ (B.load_eq.symm.trans_lt hl) h₂).1, ?_⟩
  have hg : B.input.load = A.input.load := by rw [B.load_eq, hload, A.load_eq]
  refine (ENNReal.ofReal_le_ofReal (le_max_left L 0)).trans_lt
    (B.mean_gt_of_floor hK hs' hc (half_pos hb).le (le_max_right _ _) hf ?_)
  rw [Input.rankFactor_congr hg, hrate]
  have hh := (div_lt_iff₀ (pow_pos hc K)).mp hb'
  change d < b/2*c^K
  linarith


/-- Uniform proximity of *all* waiting probabilities can coexist with
arbitrarily large finite means. The reference law is fixed once and for all. -/
theorem nearby (K : ℕ) (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) (R L : ℝ) :
    ∃ B : Data, Matches base B R ∧
      (∀ x : ℝ, x ≤ R → cdf B.G x = cdf base.G x) ∧
      Integrable (fun s => s^2) B.G ∧
      B.expectedWait (B.stationaryFCFS K) ≠ ⊤ ∧
      ENNReal.ofReal L < B.expectedWait (B.stationaryFCFS K) ∧
      ∀ t : ℝ, 0 ≤ t → |B.strictTail K t - base.strictTail K t| < ε := by
  obtain ⟨T,_,ht⟩ := finite_tail_information base hK (base_stable hK) hε
  obtain ⟨B,hb,hc,hi,_,hf,hl⟩ :=
    hide_large_mean base hK (base_stable hK) base_tail_pos (max R T) L
  exact ⟨B,hb.shrink (le_max_left _ _),fun x hx => hc x (hx.trans (le_max_left _ _)),
    hi,hf,hl,ht B (hb.shrink (le_max_right _ _))⟩

/-- At each law, a finite transcript of exact queries to d and the service
CDF determines the reported real number. This condition permits the queries
to depend on earlier answers. The load and rate are supplied exactly. -/
def FiniteObservation (f : Data → ℝ) : Prop :=
  ∀ A, A.rate = 1/3 → A.offered = 1/2 → Integrable (fun s => s^2) A.G →
    ∃ S : Finset ℝ, ∀ B, B.rate = A.rate → B.offered = A.offered →
      Integrable (fun s => s^2) B.G →
      (∀ x ∈ S, 0 ≤ x → B.input.tail x = A.input.tail x) →
      (∀ x ∈ S, cdf B.G x = cdf A.G x) → f B = f A

/-- No everywhere terminating upper rule with this information, even in
the finite-variance class at one fixed arrival rate and one fixed load. -/
theorem no_finite_upper (K : ℕ) (hK : 2 ≤ K) :
    ¬ ∃ f : Data → ℝ, FiniteObservation f ∧
    ∀ A, A.rate = 1/3 → A.offered = 1/2 → Integrable (fun s => s^2) A.G →
      A.expectedWait (A.stationaryFCFS K) ≤ ENNReal.ofReal (f A) := by
  rintro ⟨f,hf,hu⟩
  have hr : base.rate = 1/3 := rfl
  obtain ⟨S,hs⟩ := hf base hr base_load base_second
  obtain ⟨R,hR⟩ := S.finite_toSet.bddAbove
  obtain ⟨B,hb,hc,hi,_,_,hl⟩ :=
    hide_large_mean base hK (base_stable hK) base_tail_pos R (f base)
  have he := hs B hb.rate hb.load hi (fun x hx hp => hb.law x hp (hR hx))
    (fun x hx => hc x (hR hx))
  have hh := hu B (hb.rate.trans hr) (hb.load.trans base_load) hi
  rw [he] at hh
  exact hl.not_ge hh

end MGkQueue.Information
