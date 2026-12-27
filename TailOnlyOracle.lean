module

public import TailOnlyRound

@[expose] public section

/-!
# Evaluation with inexact service-law data

The query at a nonnegative argument x and precision index n need only
return an upper endpoint for d(x) within precision n. The scalar test
uses two such endpoints. Once it passes, each stage requests one finite
vector. All remaining expressions, including the exponential, are over
the reals. The estimates here account for service-law input error.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue
namespace TailOnly

/-- Required accuracy of the input function. -/
def Fits (d : ℝ → ℝ) (u : ℕ → ℝ → ℝ) : Prop :=
  ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x → d x ≤ u n x ∧ u n x ≤ d x + precision n

variable {d : ℝ → ℝ} {u : ℕ → ℝ → ℝ}

lemma Fits.tends (hu : Fits d u) (h : ℕ) :
    Tendsto (fun j => u j h) atTop (𝓝 (d h)) := by
  have ht := (tendsto_const_nhds (x := d h)).add precision_limit
  rw [add_zero] at ht
  exact tendsto_const_nhds.squeeze ht (fun j => (hu j _ (Nat.cast_nonneg h)).1)
    (fun j => (hu j _ (Nat.cast_nonneg h)).2)

lemma Fits.vector (hu : Fits d u) (n : ℕ) : Upper d (samples (u n) n) :=
  fun i => hu n _ (node_nn _ i.val)

/-- Suffices to approximate the offered load and one bounded Lipschitz expectation.
The two inputs may be rounded independently. -/
theorem fits_of_bounded_queries (A : Data) {a : ℕ → ℝ} {c : ℕ → ℝ → ℝ}
    (ha : ∀ n, |a n - A.offered| ≤ precision n / 4)
    (hc : ∀ n x, 0 ≤ x → |c n x - ∫ s, A.queryMark x s ∂A.G| ≤ precision n / 4) :
    Fits A.input.tail (fun n x => a n - c n x + precision n / 2) := by
  intro n x hx
  rw [A.tail_query hx]
  have h₁ := abs_le.mp (ha n)
  have h₂ := abs_le.mp (hc n x hx)
  constructor <;> linarith

variable (u : ℕ → ℝ → ℝ)

/-- Open inequalities to check before computing the table. -/
def Pass (K q h j : ℕ) : Prop :=
  u j 0 < capacity (K-1) ∧ upperTest (u j 0) (u j h) (K-1) q < 1 / 2

def estimate (K n : ℕ) := lower (samples (u n) n) (K-1)

def residual (K q h j n : ℕ) := upperError (samples (u n) n) (u j 0) (K-1) q h

def cap (K : ℕ) (rate : ℝ) (n p : ℕ) (H : ℝ) :=
  rightSum (estimate u K n) (rate * H / p) p / rate

def stage (K : ℕ) (rate : ℝ) (n : ℕ) :=
  diagonal (estimate u K) n / rate

/-- The same error controls all physical thresholds and capped means.
The series for the ordinary mean may diverge to positive infinity. -/
structure Rounded (K : ℕ) (A : Data) (q h j : ℕ) : Prop where
  tail : TailTable (A.strictTail K) (fun n t => estimate u K n (A.rate * t))
    (residual u K q h j)
  capped : ∀ n p : ℕ, 0 < p → ∀ H : ℝ, 0 ≤ H →
    0 ≤ cap u K A.rate n p H ∧ cap u K A.rate n p H ≤ A.truncatedMean K H ∧
    A.truncatedMean K H ≤ cap u K A.rate n p H + H / p + H * residual u K q h j n
  diagonalLimit : Tendsto (fun n => ENNReal.ofReal (stage u K A.rate n)) atTop
    (𝓝 (A.expectedWait (A.stationaryFCFS K)))
  series : A.expectedWait (A.stationaryFCFS K) =
    ∑' n, ENNReal.ofReal (increase (stage u K A.rate) n)
  lower : ∀ n, ENNReal.ofReal (running (stage u K A.rate) n) ≤
    A.expectedWait (A.stationaryFCFS K)
  infinite : A.expectedWait (A.stationaryFCFS K) = ⊤ ↔
    ∀ B : ℝ, ∃ n, B < running (stage u K A.rate) n

theorem rounded_of_pass {K q h j : ℕ} (A : Data) (hu : Fits A.input.tail u)
    (hp : Pass u K q h j) : Rounded u K A q h j := by
  have ha := (hu j 0 le_rfl).1
  rw [A.input.tail_zero] at ha
  have hb := (hu j _ (Nat.cast_nonneg h)).1
  have T : TailTable ((fcfs (K-1)).waitTail (A.stationaryFCFS K)) (estimate u K)
      (residual u K q h j) :=
    rounded_table (fcfs (K-1)) ha hb hp.1 hp.2.le hu.vector
  haveI : IsProbabilityMeasure (A.stationaryFCFS K) :=
    (fcfs (K-1)).stationary_prob _ (ha.trans_lt hp.1)
  have hl (n : ℕ) : ENNReal.ofReal (stage u K A.rate n) ≤
      A.expectedWait (A.stationaryFCFS K) := by
    rw [stage, ENNReal.ofReal_div_of_pos A.positive, A.expectedWait_eq]
    exact ENNReal.div_le_div_right ((fcfs (K-1)).diagonal_bounds (A.stationaryFCFS K) T n).2 _
  have hm : Tendsto (fun n => ENNReal.ofReal (stage u K A.rate n)) atTop
      (𝓝 (A.expectedWait (A.stationaryFCFS K))) := by
    rw [A.expectedWait_eq]
    simp_rw [stage, ENNReal.ofReal_div_of_pos A.positive]
    exact ENNReal.Tendsto.div ((fcfs (K-1)).diagonal_limit (A.stationaryFCFS K) T)
      (.inr (ENNReal.ofReal_pos.mpr A.positive).ne') tendsto_const_nhds
      (.inl ENNReal.ofReal_ne_top)
  refine ⟨⟨?_, T.tends⟩, ?_, hm, positive_series hl hm, running_le hl, running_top_iff hl hm⟩
  · intro n t ht
    have hu := T.bounds n (mul_nonneg A.positive.le ht)
    rw [A.waitTail_units] at hu
    exact hu
  · intro n p hpos H hH
    have hr := A.positive
    have hc := (fcfs (K-1)).table_capped (A.stationaryFCFS K) T n
      (b := A.rate * H / p) (by positivity) p
    rw [mul_div_cancel₀ _ (show (p : ℝ) ≠ 0 by positivity)] at hc
    rw [A.cap_units]
    unfold cap
    refine ⟨div_nonneg hc.1 hr.le, div_le_div_of_nonneg_right hc.2.1 hr.le,
      (div_le_div_of_nonneg_right hc.2.2 hr.le).trans ?_⟩
    apply le_of_eq
    field_simp

end TailOnly

open TailOnly in
/-- The full approximation need not rely on exact integrated-tail data.
The strict test eventually passes with fixed q,h at increasing precision. -/
theorem evaluation_from_rounded_samples (K : ℕ) (hK : 2 ≤ K) (A : Data)
    (hs : A.rate * (∫ s, s ∂A.G) < (K : ℝ))
    (u : ℕ → ℝ → ℝ) (hu : Fits A.input.tail u) :
    (∃ q h : ℕ, ∀ᶠ j in atTop, Pass u K q h j) ∧
    (∀ q h j, Pass u K q h j → Rounded u K A q h j) := by
  refine ⟨?_, fun _ _ _ hp => rounded_of_pass _ _ hu hp⟩
  simpa only [Pass, Nat.cast_zero] using
    upper_pass A.input (A.stable (K := K) (by omega) hs) (fun j h => u j h) hu.tends

end MGkQueue
