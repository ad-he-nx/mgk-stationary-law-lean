module

public import SeriesQueries
public import CDFLimit

@[expose] public section

/-!
# Immediate lower certificates for the two series

One CDF observation gives a lower bound before the first nonzero history
is evaluated. No first moment or load value is requested. The same probe
is used for the delay and the full mean.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace MGkQueue.RationalGrid
namespace First

def factor (K : ℕ) : ℕ → ℚ
  | 0 => 1
  | n+1 => factor K n * (2*K) * 2^(n+1)

theorem factor_bound {K : ℕ} (hK : 0 < K) {A : Data} (hs : A.offered < (K:ℝ)) (n : ℕ) :
    A.input.rankFactor (K-1) n ≤ (factor K n : ℝ) := by
  induction n with
  | zero => simp [Input.rankFactor,factor]
  | succ n ih =>
    rw [Input.rankFactor,factor]
    push_cast
    have hc : capacity (K-1) + A.input.load ≤ 2*(K:ℝ) := by
      rw [capacity, Nat.sub_add_cancel hK, A.load_eq]
      linarith
    have hm : 0 ≤ (factor K n:ℝ) := (A.input.rankFactor_pos _ _).le.trans ih
    exact mul_le_mul_of_nonneg_right (mul_le_mul ih hc
      (add_nonneg (cap_pos _).le A.input.load_nn) hm) (by positivity)

/-- Each service longer than q contributes at least λ(q−t)⁺. -/
theorem service_floor (A : Data) {t : ℝ} (ht : 0 ≤ t) (q : ℝ) :
    A.rate * max (q-t) 0 * (1 - cdf A.G q) ≤ A.input.tail (A.rate*t) := by
  let f (s : ℝ) := excess (A.rate*t) (size s)
  have hf : Measurable f := by unfold f size excess; fun_prop
  have hi : Integrable f (A.G.map A.scale) := A.input.tail_int (mul_nonneg A.positive.le ht)
  rw [integrable_map_measure hf.aestronglyMeasurable A.scale_meas.aemeasurable] at hi
  change _ ≤ ∫ s, f s ∂(A.G.map A.scale)
  rw [integral_map A.scale_meas.aemeasurable hf.aestronglyMeasurable, cdf_eq_real,
    ← mass_one A.G, ← measureReal_compl measurableSet_Iic, ← integral_indicator_one
      measurableSet_Iic.compl, ← integral_const_mul]
  refine integral_mono (((integrable_const _).indicator measurableSet_Iic.compl).const_mul _) hi ?_
  intro s
  change _ ≤ excess (A.rate*t) (size (A.rate*s))
  by_cases h : s ≤ q
  · simp only [indicator, mem_compl_iff, mem_Iic, h, not_true, if_false, mul_zero]
    exact excess_nn _ _
  · simp only [indicator, mem_compl_iff, mem_Iic, h, not_false_eq_true, if_true,
      Pi.one_apply, mul_one]
    rw [mul_max_of_nonneg _ _ A.positive.le, mul_zero, mul_sub]
    exact max_le_max (sub_le_sub (le_trans (mul_le_mul_of_nonneg_left
      (le_of_not_ge h) A.positive.le) (le_max_left _ _)) le_rfl) le_rfl

theorem delay_floor {K : ℕ} (hK : 2 ≤ K) {A : Data} (hs : A.offered < (K:ℝ))
    {t : ℝ} (ht : 0 ≤ t) {v : ℚ} (hv : 0 ≤ v) (hle : (v:ℝ) ≤ A.input.tail (A.rate*t)) :
    ((v^K / factor K K : ℚ) : ℝ) ≤ A.strictTail K t := by
  have hp : 0 < K := by omega
  have st := A.stable hp hs
  have hl := (fcfs (K-1)).rank_power_lower A.input st (m:=0) (r:=K) (by omega)
    (mul_nonneg A.positive.le ht)
  rw [Model.rankAt_wait, ← Model.waitTail_prob, A.waitTail_units] at hl
  have hf := factor_bound hp hs K
  have hpos := (A.input.rankFactor_pos (K-1) K).trans_le hf
  rw [Rat.cast_div,Rat.cast_pow,div_le_iff₀' hpos]
  exact (pow_le_pow_left₀ (Rat.cast_nonneg.mpr hv) hle _).trans
    (hl.trans (mul_le_mul_of_nonneg_right hf measureReal_nonneg))

/-- The arithmetic uses a lower rate, upper time and upper CDF value. -/
def bound (K : ℕ) (q : ℚ) (g : Oracle) (r x : Name) (p : ℕ) : ℚ :=
  if (r p).ok && (x p).ok && (g q p).ok then
    (max (r p).lo 0 * max (q - (x p).hi) 0 * max (1 - (g q p).hi) 0)^K / factor K K
  else 0


theorem factor_nonneg (K n : ℕ) : 0 ≤ factor K n := by
  induction n with
  | zero => simp [factor]
  | succ n ih => rw [factor]; positivity

theorem bound_nn (K : ℕ) (q : ℚ) (g : Oracle) (r x : Name) (p : ℕ) :
    0 ≤ bound K q g r x p := by
  unfold bound
  split
  · have := factor_nonneg K K
    positivity
  · exact le_rfl

theorem bound_spec {K : ℕ} (hK : 2 ≤ K) {A : Data} (hs : A.offered < (K:ℝ))
    {g : Oracle} {r x : Name} (hg : CDFNames g A.G) (hr : Names r A.rate)
    {t : ℝ} (ht : 0 ≤ t) (hx : Names x t) {q : ℚ} (hq : 0 ≤ q) (p : ℕ) :
    (bound K q g r x p:ℝ) ≤ A.strictTail K t := by
  unfold bound
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    apply delay_floor hK hs ht (by positivity)
    apply le_trans _ (service_floor A ht q)
    have h₁ := (hr.sound p h.1.1).1
    have h₂ := (hx.sound p h.1.2).2
    have h₃ := (((cdfNames_iff A.nonnegative).mp hg q hq).sound p h.2).2
    push_cast
    apply mul_le_mul _ _ (le_max_right _ _) (mul_nonneg A.positive.le (le_max_right _ _))
    · exact mul_le_mul (max_le h₁ A.positive.le) (max_le_max (sub_le_sub le_rfl h₂) le_rfl)
        (le_max_right _ _) A.positive.le
    · exact max_le (sub_le_sub le_rfl h₃) (sub_nonneg.mpr (cdf_le_one _ _))
  · rw [Rat.cast_zero]
    exact measureReal_nonneg

/-- Probe at q and use the mean lower bound (q/2) P(W > q/2). -/
def meanBound (K : ℕ) (q : ℚ) (g : Oracle) (r : Name) (p : ℕ) : ℚ :=
  (q/2) * bound K q g r (fun _ => Box.point (q/2)) p

theorem meanBound_spec {K : ℕ} (hK : 2 ≤ K) {A : Data} (hs : A.offered < (K:ℝ))
    {g : Oracle} {r : Name} (hg : CDFNames g A.G) (hr : Names r A.rate)
    {q : ℚ} (hq : 0 ≤ q) (p : ℕ) :
    0 ≤ meanBound K q g r p ∧
      ENNReal.ofReal (meanBound K q g r p) ≤ A.expectedWait (A.stationaryFCFS K) := by
  have hp : 0 ≤ q/2 := by positivity
  have ht := (Rat.cast_nonneg (K:=ℝ)).mpr hp
  have hh := bound_spec hK hs hg hr ht (Names.point (q/2)) hq p
  have hc := Information.cap_sandwich A hK hs ht
  unfold meanBound
  rw [Rat.cast_mul]
  exact ⟨mul_nonneg hp (bound_nn _ _ _ _ _ _),
    (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hh ht).trans hc.1)).trans hc.2.2⟩


/-- Start the sequence of lower estimates with an inexpensive bound. -/
def start (z : ℚ) (s : ℕ → ℚ) : ℕ → ℚ
  | 0 => z
  | n+1 => s n

theorem peak_start (z : ℚ) (s : ℕ → ℚ) (n : ℕ) :
    peak (start z s) (n+1) = max (peak s n) z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [peak, ih, start, peak, max_assoc, max_comm z, ← max_assoc]

theorem start_sum {z : ℚ} {s : ℕ → ℚ} {w : ℝ≥0∞}
    (hz : ENNReal.ofReal z ≤ w) (hs : w = ∑' i, ENNReal.ofReal (delta s i)) :
    w = ∑' i, ENNReal.ofReal (delta (start z s) i) := by
  have he (f : ℕ → ℚ) :
      (∑' i, ENNReal.ofReal (delta f i)) = ⨆ n, ENNReal.ofReal (peak f n) := by
    rw [ENNReal.tsum_eq_iSup_nat]
    simp_rw [delta_cast, running_sum, peak_cast]
  rw [he] at hs ⊢
  apply le_antisymm
  · rw [hs]
    apply iSup_le
    intro n
    apply le_iSup_of_le (n+1)
    rw [peak_start]
    exact ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr (le_max_left _ _))
  · apply iSup_le
    intro n
    cases n with
    | zero => simp [peak]
    | succ n =>
      rw [peak_start]
      rcases le_total z (peak s n) with h|h
      · rw [max_eq_left h, hs]
        exact le_iSup (fun j => ENNReal.ofReal (peak s j)) n
      · rw [max_eq_right h]
        exact hz

def delayTerm (K : ℕ) (q : ℚ) (g : Oracle) (r time : Name) (p : ℕ) : ℕ → ℚ :=
  delta (start (bound K q g r time p) (observation (CDFOnly.delayRows K g r time)))

def meanTerm (K : ℕ) (q : ℚ) (g : Oracle) (r : Name) (p : ℕ) : ℕ → ℚ :=
  delta (start (meanBound K q g r p) (observation (CDFOnly.meanRows K g r)))

theorem first_terms (K : ℕ) (q : ℚ) (hq : 0 ≤ q) (g : Oracle) (r time : Name) (p : ℕ) :
    delayTerm K q g r time p 0 = bound K q g r time p ∧
    meanTerm K q g r p 0 = meanBound K q g r p := by
  have hm : 0 ≤ meanBound K q g r p :=
    mul_nonneg (by positivity) (bound_nn _ _ _ _ _ _)
  simp only [delayTerm,meanTerm,delta,peak,start,sub_zero,max_eq_right hm,
    max_eq_right (bound_nn _ _ _ _ _ _),and_self]

open Arbitrary
universe u

/-- Both series can begin immediately with one service CDF observation.
The computation of the first term does not require the service mean or
any enumeration of workload states. -/
theorem series (K : ℕ) (hK : 2 ≤ K) (rate : ℝ) (hp : 0 < rate)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hn : ∀ᵐ s ∂G, 0 ≤ s)
    (hs : ENNReal.ofReal rate * serviceMean G < K)
    (g : Oracle) (hg : ∀ x : ℚ, 0 ≤ x → Names (g x) (cdf G x))
    (r : Name) (hr : Names r rate) (q : ℚ) (hq : 0 ≤ q) (p : ℕ) :
    let A := Data.ofStable hp hn hs
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Q : Queue K Ω), Q.Stationary A P → ∀ j,
      (∀ t : ℝ, 0 ≤ t → ∀ time : Name, Names time t →
        (∀ i, 0 ≤ delayTerm K q g r time p i) ∧
        P {ω | t < Q.waiting j ω} = ∑' i, ENNReal.ofReal (delayTerm K q g r time p i)) ∧
      (∀ i, 0 ≤ meanTerm K q g r p i) ∧
      (∫⁻ ω, ENNReal.ofReal (Q.waiting j ω) ∂P) =
        ∑' i, ENNReal.ofReal (meanTerm K q g r p i) := by
  intro A Ω _ P _ Q hQ j
  have ha : A.offered < (K:ℝ) := Data.ofStable_load hp hn hs
  have hG : CDFNames g A.G := (cdfNames_iff hn).mpr hg
  have hu := (waiting_time_series K hK rate hp G hn hs g hg r hr).2 P Q hQ j
  have hk : 0 < K := by omega
  refine ⟨?_, fun _ => delta_nn _ _, start_sum ?_ hu.2.2⟩
  · intro t ht time hx
    refine ⟨fun _ => delta_nn _ _, start_sum ?_ (hu.1 t ht time hx).2⟩
    have hl := ENNReal.ofReal_le_ofReal (bound_spec hK ha hG hr ht hx hq p)
    rw [← hQ.strict_tail hk ha j, measureReal_def, ENNReal.ofReal_toReal
      (measure_ne_top P _)] at hl
    exact hl
  · exact (meanBound_spec hK ha hG hr hq p).2.trans_eq (hQ.mean hk ha j).symm

end First
end MGkQueue.RationalGrid
