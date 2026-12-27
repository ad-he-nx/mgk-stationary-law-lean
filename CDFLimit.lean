module

public import CDFLimitLocal
public import CDFLimitNames
public import CDFLimitSeries

@[expose] public section

/-!
# Sharp limits of finite service CDF observations

A universal upper bound based on the transcript must cover every
compatible stable instance. The sharp upper bound remains one for
every finite exact transcript at an unbounded service law, and for
every finite dyadic transcript of a suitable name at any service law.
This remains true if all comparisons are required to be bounded.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace MGkQueue.Information
open RationalGrid

private lemma delay_le_one (B : Data) {K : ℕ} (hK : 2 ≤ K) (hs : B.offered < (K:ℝ))
    {t : ℝ} (ht : 0 ≤ t) : B.strictTail K t ≤ 1 := by
  have hp : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_one]
  exact (delay_bounds B hK hs ht).2.trans hs.le

theorem exact_cdf_upper (A : Data) {K : ℕ} (hK : 2 ≤ K) (hs : A.offered < (K:ℝ))
    (hu : ¬Bounded A) {t : ℝ} (ht : 0 ≤ t) (S : Finset ℝ) (u : ℝ) :
    (∀ B : Data, B.rate = A.rate → B.offered < (K:ℝ) → Bounded B →
      (∀ x ∈ S, cdf B.G x = cdf A.G x) → B.strictTail K t ≤ u) ↔ 1 ≤ u := by
  refine ⟨?_,fun h B _ hb _ _ => (delay_le_one B hK hb ht).trans h⟩
  intro h
  by_contra! hlt
  obtain ⟨R,hR⟩ := S.finite_toSet.bddAbove
  obtain ⟨B,hb,_,hs',hbound,hcdf,_,hg⟩ :=
    cdf_pressure A hK hs hu R t zero_lt_one (sub_pos.mpr hlt)
  have hh := h B hb hs' hbound (fun x hx => hcdf x (hR hx))
  linarith only [hh,hg t ht le_rfl]

theorem interval_cdf_upper (A : Data) {K : ℕ} (hK : 2 ≤ K) (hs : A.offered < (K:ℝ))
    {t : ℝ} (ht : 0 ≤ t) (S : Finset (ℚ × ℕ)) (u : ℝ) :
    (∀ B : Data, B.rate = A.rate → B.offered < (K:ℝ) → Bounded B →
      ∀ g : Oracle, DyadicCDF g B.G →
        (∀ q ∈ S, g q.1 q.2 = outwardCDF A q.1 q.2) → B.strictTail K t ≤ u) ↔ 1 ≤ u := by
  refine ⟨?_,fun h B _ hb _ _ _ _ => (delay_le_one B hK hb ht).trans h⟩
  intro h
  by_contra! hlt
  let N := S.sup Prod.snd
  obtain ⟨B,hb,_,hs',hbound,hclose,hg⟩ :=
    variation_pressure A hK hs t (show 0 < (1:ℝ)/2^(N+2) by positivity) (sub_pos.mpr hlt)
  obtain ⟨g,hg',he⟩ := cdf_agree_through hclose
  have hh := h B hb hs' hbound g hg' (fun q hq => he _ _ (Finset.le_sup (f:=Prod.snd) hq))
  linarith only [hh,hg t ht le_rfl]

theorem cap_sandwich (B : Data) {K : ℕ} (hK : 2 ≤ K) (hs : B.offered < (K:ℝ))
    {H : ℝ} (hH : 0 ≤ H) :
    H * B.strictTail K H ≤ B.truncatedMean K H ∧ B.truncatedMean K H ≤ H ∧
      ENNReal.ofReal (B.truncatedMean K H) ≤ B.expectedWait (B.stationaryFCFS K) := by
  letI : IsProbabilityMeasure (B.stationaryFCFS K) :=
    (fcfs (K-1)).stationary_prob B.input (B.stable (by omega) hs)
  have hn (v : State (K-1)) : 0 ≤ min (wait B v) H :=
    le_min (div_nonneg (v.val.1.property.2 0) B.positive.le) hH
  have hi : Integrable (fun v => min (wait B v) H) (B.stationaryFCFS K) :=
    bounded_int ((wait_meas B).min measurable_const) hn (fun _ => min_le_right _ _)
  have hm : MeasurableSet {v : State (K-1) | H < wait B v} :=
    measurableSet_lt measurable_const (wait_meas B)
  unfold Data.truncatedMean
  refine ⟨?_,?_,?_⟩
  · rw [Data.strictTail, ← integral_indicator_one hm, ← integral_const_mul]
    refine integral_mono (((integrable_const _).indicator hm).const_mul _) hi fun v => ?_
    by_cases h : H < wait B v
    · simp [Set.indicator, h, min_eq_right h.le]
    · simp only [Set.indicator, Set.mem_setOf_eq, if_neg h, mul_zero]
      exact hn v
  · simpa only [avg_const] using! integral_mono hi (integrable_const H)
      (fun v => min_le_right _ _)
  · rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall hn)]
    exact lintegral_mono fun v => ENNReal.ofReal_le_ofReal (min_le_left _ _)

/-- The CDF prefix cannot improve on the cap itself as an upper bound. -/
theorem exact_cdf_cap_upper (A : Data) {K : ℕ} (hK : 2 ≤ K) (hs : A.offered < (K:ℝ))
    (hu : ¬Bounded A) {H : ℝ} (hH : 0 < H) (S : Finset ℝ) (u : ℝ) :
    (∀ B : Data, B.rate = A.rate → B.offered < (K:ℝ) → Bounded B →
      (∀ x ∈ S, cdf B.G x = cdf A.G x) → B.truncatedMean K H ≤ u) ↔ H ≤ u := by
  refine ⟨?_,fun h B _ hb _ _ => (cap_sandwich B hK hb hH.le).2.1.trans h⟩
  intro h
  rw [← one_le_div hH, ← exact_cdf_upper A hK hs hu hH.le S]
  intro B hr hb hb' hc
  exact (le_div_iff₀' hH).mpr ((cap_sandwich B hK hb hH.le).1.trans (h B hr hb hb' hc))

theorem interval_cdf_cap_upper (A : Data) {K : ℕ} (hK : 2 ≤ K) (hs : A.offered < (K:ℝ))
    {H : ℝ} (hH : 0 < H) (S : Finset (ℚ × ℕ)) (u : ℝ) :
    (∀ B : Data, B.rate = A.rate → B.offered < (K:ℝ) → Bounded B →
      ∀ g : Oracle, DyadicCDF g B.G →
        (∀ q ∈ S, g q.1 q.2 = outwardCDF A q.1 q.2) →
          B.truncatedMean K H ≤ u) ↔ H ≤ u := by
  refine ⟨?_,fun h B _ hb _ _ _ _ => (cap_sandwich B hK hb hH.le).2.1.trans h⟩
  intro h
  rw [← one_le_div hH, ← interval_cdf_upper A hK hs hH.le S]
  intro B hr hb hb' g hg hc
  exact (le_div_iff₀' hH).mpr
    ((cap_sandwich B hK hb hH.le).1.trans (h B hr hb hb' g hg hc))

/-- The expected waits of compatible bounded laws are finite individually
but have no common finite upper bound. -/
theorem exact_cdf_mean_upper (A : Data) {K : ℕ} (hK : 2 ≤ K) (hs : A.offered < (K:ℝ))
    (hu : ¬Bounded A) (S : Finset ℝ) (u : ℝ≥0∞) :
    (∀ B : Data, B.rate = A.rate → B.offered < (K:ℝ) → Bounded B →
      (∀ x ∈ S, cdf B.G x = cdf A.G x) →
        B.expectedWait (B.stationaryFCFS K) ≤ u) ↔ u = ⊤ := by
  refine ⟨?_,fun h _ _ _ _ _ => le_top.trans_eq h.symm⟩
  intro h
  by_contra hn
  have hp : 0 < u.toReal + 1 := by positivity
  apply (lt_add_one u.toReal).not_ge
  apply (exact_cdf_cap_upper A hK hs hu hp S u.toReal).mp
  intro B hr hb hb' hc
  exact (ENNReal.ofReal_le_iff_le_toReal hn).mp
    ((cap_sandwich B hK hb hp.le).2.2.trans (h B hr hb hb' hc))

theorem interval_cdf_mean_upper (A : Data) {K : ℕ} (hK : 2 ≤ K) (hs : A.offered < (K:ℝ))
    (S : Finset (ℚ × ℕ)) (u : ℝ≥0∞) :
    (∀ B : Data, B.rate = A.rate → B.offered < (K:ℝ) → Bounded B →
      ∀ g : Oracle, DyadicCDF g B.G →
        (∀ q ∈ S, g q.1 q.2 = outwardCDF A q.1 q.2) →
          B.expectedWait (B.stationaryFCFS K) ≤ u) ↔ u = ⊤ := by
  refine ⟨?_,fun h _ _ _ _ _ _ _ => le_top.trans_eq h.symm⟩
  intro h
  by_contra hn
  have hp : 0 < u.toReal + 1 := by positivity
  apply (lt_add_one u.toReal).not_ge
  apply (interval_cdf_cap_upper A hK hs hp S u.toReal).mp
  intro B hr hb hb' g hg hc
  exact (ENNReal.ofReal_le_iff_le_toReal hn).mp
    ((cap_sandwich B hK hb hp.le).2.2.trans (h B hr hb hb' g hg hc))

end MGkQueue.Information
