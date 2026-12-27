module

public import CDFLimitStages
public import CustomerEvaluation

@[expose] public section

/-!
# What CDF data still determine from below

The rate and physical service CDF alone suffice to compute increasing
rational lower bounds converging to the strict delay probability, the
capped mean and the extended mean. The finite computations do not request the service
mean, any bound on it, or a modulus of convergence of the series.
-/

open Filter Topology MeasureTheory
open scoped ENNReal
namespace MGkQueue.RationalGrid.CDFOnly

/-- Rational lower tables for a delay threshold in physical time. -/
def delayRows (K : ℕ) (g : Oracle) (r time : Name) (n : ℕ) : Name :=
  Frontier.mergedTail (row g r n) (K-1) n (fun p => r p * time p)

/-- Rational lower tables for the mean in physical time. -/
def meanRows (K : ℕ) (g : Oracle) (r : Name) (n : ℕ) : Name :=
  stage (row g r n) (K-1) n r

/-- Rational lower tables for a capped wait in physical time. -/
def capRows (K : ℕ) (g : Oracle) (r time : Name) (n : ℕ) : Name :=
  Cap.lower (row g r n) (K-1) n r time

/-- The termination contract for the independent precision searches. -/
def Ready (b : ℕ → Name) : Prop := ∀ n : ℕ, ∃ p, fine (b n) (tolerance n) p

def lower (b : ℕ → Name) (h : Ready b) (n : ℕ) : ℚ :=
  (enclose (b n) (tolerance n) (h n)).lo

variable {b : ℕ → Name} {F : ℕ → ℝ} {w : ℝ≥0∞}

theorem ready (hb : ∀ n, Names (b n) (F n)) : Ready b :=
  fun n => ((hb n).refines (tolerance_pos n)).exists

private lemma lower_bounds (hb : ∀ n, Names (b n) (F n)) (h : Ready b) (n : ℕ) :
    F n - tolerance n ≤ (lower b h n:ℝ) ∧ (lower b h n:ℝ) ≤ F n := by
  obtain ⟨_,hl,hu,hw⟩ := enclose_spec (hb n) _ (h n)
  have he := (Rat.cast_lt (K:=ℝ)).mpr hw
  rw [Rat.cast_sub] at he
  unfold lower
  exact ⟨by linarith only [hu, he], hl⟩

private lemma lower_limit (hb : ∀ n, Names (b n) (F n)) (h : Ready b)
    (ht : Tendsto (fun n => ENNReal.ofReal (F n)) atTop (𝓝 w)) :
    Tendsto (fun n => ENNReal.ofReal (lower b h n)) atTop (𝓝 w) := by
  have he := ENNReal.tendsto_ofReal tolerance_limit
  rw [ENNReal.ofReal_zero] at he
  have hl := ENNReal.Tendsto.sub ht he (.inr ENNReal.zero_ne_top)
  rw [tsub_zero] at hl
  refine hl.squeeze ht (fun n => ?_) (fun n =>
    ENNReal.ofReal_le_ofReal (lower_bounds hb h n).2)
  dsimp only
  rw [← ENNReal.ofReal_sub _ (show (0:ℝ) ≤ tolerance n by exact_mod_cast (tolerance_pos n).le)]
  exact ENNReal.ofReal_le_ofReal (lower_bounds hb h n).1

theorem series (hb : ∀ n, Names (b n) (F n)) (h : Ready b)
    (hu : ∀ n, ENNReal.ofReal (F n) ≤ w)
    (ht : Tendsto (fun n => ENNReal.ofReal (F n)) atTop (𝓝 w)) :
    MeanAnswer (lower b h) w := by
  let s := lower b h
  have hl (n : ℕ) : ENNReal.ofReal (s n) ≤ w :=
    (ENNReal.ofReal_le_ofReal (lower_bounds hb h n).2).trans (hu n)
  have hv := lower_limit hb h ht
  refine ⟨delta_nn _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [delta_cast]
    exact positive_series hl hv
  · intro n
    unfold delta
    rw [Finset.sum_range_sub, peak, sub_zero]
  · exact monotone_nat_of_le_succ (fun n => sub_nonneg.mp (delta_nn s n))
  · intro n
    rw [peak_cast]
    exact running_le hl n
  · simp_rw [peak_cast]
    exact running_limit hl hv
  · simp_rw [peak_cast]
    exact running_top_iff hl hv

variable {A : Data} {g : Oracle} {r time : Name} {t : ℝ} {K : ℕ}
    (hr : Names r A.rate) (hg : CDFNames g A.G) (hx : Names time t)
    (hK : 2 ≤ K) (hs : A.offered < (K:ℝ))

include hr hg

theorem mean_ready (K : ℕ) : Ready (meanRows K g r) :=
  ready (fun n => stage_spec hr hg K n)

theorem delay_ready (K : ℕ) (hx : Names time t) : Ready (delayRows K g r time) :=
  ready (fun n => tail_spec hr hg (K-1) n (hr.mul hx))

theorem cap_specification (K : ℕ) (hx : Names time t) (n : ℕ) :
    Names (capRows K g r time n) (A.capApprox K n (n+1) t) := by
  have he := (Recovery.capped_spec (clipped_spec hr hg (sq_nonneg ((n:ℚ)+1)))
    (K-1) n (hr.mul hx)).div hr A.positive
  simp only [rankSum, Rat.cast_pow, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, grid_same] at he
  simpa only [Data.capApprox, Nat.cast_add, Nat.cast_one, Cap.lower] using! he

theorem cap_ready (K : ℕ) (hx : Names time t) : Ready (capRows K g r time) :=
  ready (cap_specification hr hg K hx)

include hK hs

/-- Nonnegative rational series with monotone partial sums, including
the case of an infinite expected wait. -/
theorem mean_series :
    MeanAnswer (lower (meanRows K g r) (mean_ready hr hg K))
      (A.expectedWait (A.stationaryFCFS K)) := by
  have R := full_resolution K hK A hs
  obtain ⟨q,h,hp⟩ := R.feasible
  have E := (R.calculation q h hp.le).evaluation
  exact series (fun n => stage_spec hr hg K n) _ (fun n => (E.stage n).2) E.diagonalLimit

/-- Nonnegative rational series for every nonnegative time, including
the probability of a strictly positive wait. -/
theorem delay_series (hx : Names time t) (ht : 0 ≤ t) :
    MeanAnswer (lower (delayRows K g r time) (delay_ready hr hg K hx))
      (ENNReal.ofReal (A.strictTail K t)) := by
  have R := full_resolution K hK A hs
  obtain ⟨q,h,hp⟩ := R.feasible
  have E := (R.calculation q h hp.le).evaluation
  exact series (fun n => tail_spec hr hg (K-1) n (hr.mul hx)) _
    (fun n => ENNReal.ofReal_le_ofReal (E.tail.bounds n ht).2.1)
    (ENNReal.tendsto_ofReal (E.pointwise t ht))

/-- The capped expectation also admits a one-sided series without first
reading the service mean or computing the full expected waiting time. -/
theorem capped_series (hx : Names time t) (ht : 0 ≤ t) :
    MeanAnswer (lower (capRows K g r time) (cap_ready hr hg K hx))
      (ENNReal.ofReal (A.truncatedMean K t)) := by
  have R := full_resolution K hK A hs
  obtain ⟨q,h,hp⟩ := R.feasible
  have E := (R.calculation q h hp.le).evaluation
  have B (n : ℕ) := E.capped n (n+1) (by omega) t ht
  have he : Tendsto (rankAllowance (TailOnly.error A.input.tail (K-1) q h) t) atTop (𝓝 0) := by
    have ha := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul t
    simpa only [rankAllowance, mul_zero, zero_add, ← mul_div_assoc, mul_one]
      using! ha.add (E.tail.tends.const_mul t)
  have hlo := (tendsto_const_nhds (x := A.truncatedMean K t)).sub he
  rw [sub_zero] at hlo
  apply series (cap_specification hr hg K hx) _ (fun n => ENNReal.ofReal_le_ofReal (B n).2.1)
  apply ENNReal.tendsto_ofReal
  refine hlo.squeeze tendsto_const_nhds (fun n => sub_le_iff_le_add.mpr ?_)
    (fun n => (B n).2.1)
  simpa only [rankAllowance, Nat.cast_add, Nat.cast_one, add_assoc] using! (B n).2.2

end MGkQueue.RationalGrid.CDFOnly
