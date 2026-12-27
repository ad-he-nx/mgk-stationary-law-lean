module

public import PrefixMixture

@[expose] public section

/-!
# An exact finite-information dichotomy

Every stable queue with unbounded service support admits alternative
service laws matching the same initial pieces of the CDF and integrated
tail, with bounded service and with infinite stationary mean respectively.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace MGkQueue.Information

variable {K : ℕ} (hK : 2 ≤ K) (A : Data)

/-- Beyond the observed interval one can arrange infinite waiting mean
by taking a geometric mixture of increasingly distant two-atom extensions. -/
theorem hide_infinite_mean (hK : 2 ≤ K) (hs : A.offered < (K:ℝ))
    (hu : ∀ x : ℝ, 0 < A.input.tail x) (R : ℝ) :
    ∃ B : Data, Matches A B R ∧
      (∀ x : ℝ, x ≤ R → cdf B.G x = cdf A.G x) ∧
      B.expectedWait (B.stationaryFCFS K) = ⊤ := by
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
  let d := A.input.rankFactor (K-1) K * A.rate
  have step (i : ℕ) :
      ∃ (b : ℝ) (B : Data), Matches A B T ∧
        (∀ x, x ≤ R → cdf B.G x = cdf A.G x) ∧
        (∀ x, 0 ≤ x → x ≤ b → c ≤ B.input.tail x) ∧
        0 ≤ b ∧ d * i < b * (weight i * c)^K := by
    obtain ⟨b,hb,hb',B,hrate,hload,_,hd,hf,hcdf,_⟩ :=
      ((eventually_gt_atTop (0:ℝ)).and
        ((eventually_gt_atTop (2*(d*i) / (weight i * c)^K)).and (A.splice_cdf ht (hu T)))).exists
    refine ⟨b/2,B,⟨hrate,hload,hd⟩,fun x hx => hcdf x (hx.trans_lt hr'),hf,
      (half_pos hb).le,?_⟩
    have hh := (div_lt_iff₀ (pow_pos (mul_pos (weight_pos i) hc) K)).mp hb'
    linarith
  choose b B hb hcdf htail hn harea using step
  let D := mixtureData hb
  have hmatch := mix_matches hb ht
  have hload : D.input.load = A.input.load := by rw [D.load_eq, hmatch.load, A.load_eq]
  refine ⟨D,hmatch.shrink hr,fun x hx => mix_cdf (fun i => hcdf i x hx),?_⟩
  by_contra hf
  obtain ⟨i,hi⟩ := ENNReal.exists_nat_gt hf
  have hlo : ∀ x : ℝ, 0 ≤ x → x ≤ b i → weight i * c ≤ D.input.tail x :=
    fun x hx hx' => (mul_le_mul_of_nonneg_left (htail i x hx hx') (weight_pos i).le).trans
      (mix_tail_ge hb hx i)
  have he := D.mean_gt_of_floor hK (hmatch.load.trans_lt hs)
    (mul_pos (weight_pos i) hc) (hn i) (Nat.cast_nonneg i) hlo (by
      rw [Input.rankFactor_congr hload, hmatch.rate]
      exact harea i)
  rw [ENNReal.ofReal_natCast] at he
  exact he.not_ge hi.le

/-- All the stated comparisons apply at the same time and include t = 0. -/
structure Alternative (K : ℕ) (A B : Data) (R ε : ℝ) : Prop extends Matches A B R where
  distribution : ∀ x, x ≤ R → cdf B.G x = cdf A.G x
  close : ∀ t, 0 ≤ t → |B.strictTail K t - A.strictTail K t| < ε

theorem alternatives (hK : 2 ≤ K) (hs : A.offered < (K:ℝ))
    (hu : ∀ x : ℝ, 0 < A.input.tail x) {ε : ℝ} (hε : 0 < ε) (R L : ℝ) :
    (∃ B, Alternative K A B R ε ∧ (∃ S : ℝ, ∀ᵐ s ∂B.G, s ≤ S) ∧
      B.expectedWait (B.stationaryFCFS K) ≠ ⊤ ∧
      ENNReal.ofReal L < B.expectedWait (B.stationaryFCFS K)) ∧
    (∃ C, Alternative K A C R ε ∧ C.expectedWait (C.stationaryFCFS K) = ⊤) := by
  obtain ⟨T,_,ht⟩ := finite_tail_information A hK hs hε
  obtain ⟨B,hb,hc,_,hbnd,hf,hl⟩ := hide_large_mean A hK hs hu (max R T) L
  obtain ⟨C,hb',hc',hi⟩ := hide_infinite_mean A hK hs hu (max R T)
  exact ⟨⟨B,⟨hb.shrink (le_max_left _ _),fun x hx => hc x (hx.trans (le_max_left _ _)),
    ht B (hb.shrink (le_max_right _ _))⟩,hbnd,hf,hl⟩,
    ⟨C,⟨hb'.shrink (le_max_left _ _),fun x hx => hc' x (hx.trans (le_max_left _ _)),
    ht C (hb'.shrink (le_max_right _ _))⟩,hi⟩⟩

end MGkQueue.Information
