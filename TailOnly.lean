module

public import Evaluation
public import RankLower

@[expose] public section

/-!
# Monotone tail certificates from integrated-tail queries alone

For a fixed level test, the lower table, the numerical error, and both
mean approximations use finitely many values of d(x) = E[(Y-x)⁺] at each
stage. The value d(0) is the offered load. Given that load, every other
query subtracts a bounded Lipschitz expectation.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue

section Queries
namespace Input
variable (D : Input)

lemma tail_zero : D.tail 0 = D.load := by
  apply integral_congr_ae
  exact .of_forall fun s => by
    change excess 0 (size s) = size s
    rw [excess, sub_zero, max_eq_left (size_nn _)]

theorem tail_bounded_query {x : ℝ} (hx : 0 ≤ x) :
    D.tail x = D.load - ∫ s, min (size s) x ∂D.G := by
  have hi := D.clip_load hx
  have hm : Measurable size := by unfold size; fun_prop
  change (∫ s, size s ∂D.G.map (fun s => min s x)) = _ at hi
  rw [integral_map (by fun_prop) hm.aestronglyMeasurable] at hi
  simp_rw [size_clip hx] at hi
  linarith

theorem tail_lipschitz : LipschitzWith 1 D.tail := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  have h := D.rank_tail_shift y x
  rw [abs_sub_comm y x] at h
  exact abs_le.mpr ⟨by linarith, by linarith [D.rank_tail_shift x y]⟩

end Input

namespace Data
variable (A : Data)

/-- A bounded observable of the original, unscaled service mark. -/
def queryMark (x s : ℝ) := min (size (A.scale s)) x

lemma queryMark_bounds {x : ℝ} (hx : 0 ≤ x) (s : ℝ) :
    0 ≤ A.queryMark x s ∧ A.queryMark x s ≤ x :=
  ⟨le_min (size_nn _) hx, min_le_right _ _⟩

lemma queryMark_lipschitz (x : ℝ) :
    LipschitzWith ⟨A.rate, A.positive.le⟩ (A.queryMark x) := by
  have hm : LipschitzWith ⟨A.rate, A.positive.le⟩ A.scale := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro s t
    rw [Real.dist_eq, Real.dist_eq, scale, scale, ← mul_sub, abs_mul,
      abs_of_pos A.positive]
    exact le_rfl
  exact (hm.max_const 0).min_const x

theorem tail_query {x : ℝ} (hx : 0 ≤ x) :
    A.input.tail x = A.offered - ∫ s, A.queryMark x s ∂A.G := by
  rw [A.input.tail_bounded_query hx, A.load_eq]
  have hm : Measurable (fun s => min (size s) x) := by unfold size; fun_prop
  change A.offered - (∫ s, min (size s) x ∂A.G.map A.scale) = _
  rw [integral_map A.scale_meas.aemeasurable hm.aestronglyMeasurable]
  rfl

end Data
end Queries

namespace TailOnly

/-- Average of d(0), ..., d(n). -/
def average (d : ℝ → ℝ) (n : ℕ) :=
  (∑ j ∈ Finset.range (n+1), d j) / ((n : ℝ)+1)

/-- The scalar test uses only two queries, at zero and the natural level h. -/
def test (d : ℝ → ℝ) (k q h : ℕ) :=
  d h / (1 - d 0 / capacity k) + d 0 * (d 0 / capacity k) ^ q

/-- Stage n has m = n+1 arrivals. -/
def raw (d : ℝ → ℝ) (k q h n : ℕ) :=
  (d 0 / ((n : ℝ)+1) + d ((n : ℝ)+1) +
    average d n / (1 - d 0 / capacity k)) / emptyBound q h +
  (2 + d 0) / ((n : ℝ)+1)

def error (d : ℝ → ℝ) (k q h n : ℕ) := min 1 (raw d k q h n)

private lemma square_drop {a : ℝ} (ha : 0 ≤ a) :
    a^2 - max (a-1) 0 ^ 2 ≤ 2*a := by
  rcases le_total a 1 with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    nlinarith
  · rw [max_eq_left (sub_nonneg.mpr h)]
    nlinarith

/-- Telescope the residual squares rather than assuming a second moment. -/
lemma square_le_sum {y : ℝ} (hy : 0 ≤ y) (m : ℕ) :
    min y m ^ 2 ≤ 2 * ∑ j ∈ Finset.range m, excess j y := by
  let z := min y (m : ℝ)
  let u := fun j : ℕ => excess j z
  have hu₀ : u 0 = z := by
    unfold u excess
    rw [Nat.cast_zero, sub_zero, max_eq_left (le_min hy (Nat.cast_nonneg _))]
  have hum : u m = 0 := max_eq_right (sub_nonpos.mpr (min_le_right _ _))
  have hs (j : ℕ) : u (j+1) = max (u j - 1) 0 := by
    unfold u excess
    rw [Nat.cast_succ]
    rcases le_total z (j : ℝ) with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),
        max_eq_right (show z - ((j:ℝ)+1) ≤ 0 by linarith)]
      norm_num
    · rw [max_eq_left (sub_nonneg.mpr h), sub_add_eq_sub_sub]
  have he := Finset.sum_range_sub' (fun j => u j ^ 2) m
  rw [hu₀, hum, zero_pow (by decide : 2 ≠ 0), sub_zero] at he
  change z^2 ≤ _
  rw [← he, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [hs]
  exact (square_drop (excess_nn _ _)).trans (mul_le_mul_of_nonneg_left
    (excess_mono _ (min_le_left _ _)) (by norm_num))

variable (D : Input)

lemma test_eq (k q h : ℕ) : test D.tail k q h = D.levelBound k q h := by
  rw [test, D.tail_zero]
  rfl

lemma clipped_le_sum (m : ℕ) :
    D.clippedSecond m ≤ 2 * ∑ j ∈ Finset.range m, D.tail j := by
  have hi (j : ℕ) (_hj : j ∈ Finset.range m) := D.tail_int (Nat.cast_nonneg j)
  unfold Input.tail
  rw [← integral_finsetSum _ hi, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_finsetSum _ hi).const_mul _) ?_
  exact .of_forall fun s => square_le_sum (size_nn s) m

lemma average_anti : Antitone (average D.tail) := by
  apply antitone_nat_of_succ_le
  intro n
  have hs : ((n : ℝ)+1) * D.tail ((n : ℝ)+1) ≤
      ∑ i ∈ Finset.range (n+1), D.tail i := by
    have hu := Finset.sum_le_sum (s := Finset.range (n+1)) (fun i hi =>
      D.rank_tail_anti (show (i:ℝ) ≤ (n:ℝ)+1 by
        exact_mod_cast (Finset.mem_range.mp hi).le))
    simpa using! hu
  unfold average
  rw [Finset.sum_range_succ _ (n+1), Nat.cast_succ, div_le_div_iff₀ (by positivity)
    (by positivity)]
  linarith

/-- Cesàro convergence, proved by separating a fixed finite prefix. -/
lemma average_limit : Tendsto (average D.tail) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact .of_forall fun n => hb.trans_le
      (div_nonneg (Finset.sum_nonneg fun _ _ => D.tail_nn _) (by positivity))
  · intro b hb
    obtain ⟨N, hN⟩ := (D.tail_nat_limit.eventually (gt_mem_nhds (half_pos hb))).exists
    let C := ∑ j ∈ Finset.range N, D.tail j
    have hsum (m : ℕ) (hm : N ≤ m) :
        (∑ j ∈ Finset.range m, D.tail j) ≤ C + (m : ℝ) * D.tail N := by
      induction m, hm using Nat.le_induction with
      | base => exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (D.tail_nn _))
      | succ m hm ih =>
        rw [Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
        exact add_le_add ih (D.rank_tail_anti (Nat.cast_le.mpr hm))
    have ht : Tendsto (fun n : ℕ => C / ((n : ℝ)+1)) atTop (𝓝 0) := by
      simpa only [mul_one_div, mul_zero] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
    filter_upwards [eventually_ge_atTop N, ht.eventually (gt_mem_nhds (half_pos hb))] with n hn hcn
    have hu := hsum (n+1) (hn.trans (Nat.le_succ n))
    rw [Nat.cast_succ] at hu
    apply lt_of_le_of_lt (div_le_div_of_nonneg_right hu (by positivity : 0 ≤ (n:ℝ)+1))
    rw [add_div, mul_div_cancel_left₀ _ (by positivity : (n:ℝ)+1 ≠ 0)]
    linarith


lemma raw_anti {k : ℕ} (hs : D.load < capacity k) (q h : ℕ) :
    Antitone (raw D.tail k q h) := by
  intro i j hij
  have hl : (i:ℝ)+1 ≤ (j:ℝ)+1 := add_le_add (Nat.cast_le.mpr hij) le_rfl
  have hp : (0:ℝ) < i+1 := by positivity
  have hρ := sub_pos.mpr ((div_lt_one (cap_pos k)).mpr hs)
  have ha := D.load_nn
  simp only [raw, D.tail_zero]
  exact add_le_add (div_le_div_of_nonneg_right
    (add_le_add (add_le_add (div_le_div_of_nonneg_left ha hp hl) (D.rank_tail_anti hl))
      (div_le_div_of_nonneg_right (average_anti D hij) hρ.le)) (emptyBound_pos q h).le)
    (div_le_div_of_nonneg_left (by positivity) hp hl)

lemma raw_limit (k q h : ℕ) : Tendsto (raw D.tail k q h) atTop (𝓝 0) := by
  have hl := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul D.load
  have hu := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2+D.load)
  have ht := D.tail_nat_limit.comp (tendsto_add_atTop_nat 1)
  have hc := (average_limit D).div_const (1 - D.load / capacity k)
  have he := (((hl.add ht).add hc).div_const (emptyBound q h)).add hu
  unfold raw
  simpa only [D.tail_zero, Function.comp_apply, Nat.cast_add, Nat.cast_one, mul_one_div,
    mul_zero, zero_div, add_zero] using he

lemma error_anti {k : ℕ} (hs : D.load < capacity k) (q h : ℕ) :
    Antitone (error D.tail k q h) :=
  fun _ _ hij => min_le_min le_rfl (raw_anti D hs q h hij)

lemma error_limit (k q h : ℕ) : Tendsto (error D.tail k q h) atTop (𝓝 0) := by
  simpa only [min_eq_right zero_le_one] using!
    (tendsto_const_nhds (x := (1:ℝ))).min (raw_limit D k q h)

theorem error_bounds {k : ℕ} (hs : D.load < capacity k) (q h n : ℕ) :
    0 ≤ error D.tail k q h n ∧ error D.tail k q h n ≤ 1 :=
  ⟨(error_anti D hs q h).le_of_tendsto (error_limit D k q h) n, min_le_left _ _⟩

/-- Replace the clipped moment in the previous error by a finite sum. -/
theorem gridError_le {k : ℕ} (hs : D.load < capacity k) (q h n : ℕ) :
    D.gridError k q h n ≤ raw D.tail k q h n := by
  have hρ := sub_pos.mpr ((div_lt_one (cap_pos k)).mpr hs)
  have hm : 0 < (n:ℝ) + 1 := by positivity
  have hp := emptyBound_pos q h
  have hsum : D.clippedSecond (n+1 : ℝ) / (2 * (1 - D.load / capacity k)) ≤
      (∑ j ∈ Finset.range (n+1), D.tail j) / (1 - D.load / capacity k) := by
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ hρ.le
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    rw [mul_comm, ← Nat.cast_succ]
    exact clipped_le_sum D (n+1)
  simp only [Input.gridError, Input.historyError, Input.historyWork,
    Nat.cast_succ, raw, D.tail_zero]
  apply add_le_add_left
  rw [← div_div _ _ (emptyBound q h)]
  apply div_le_div_of_nonneg_right _ hp.le
  have h₀ : 0 ≤ D.load + (((n:ℝ) + 1) * D.tail ((n:ℝ)+1) +
      D.clippedSecond ((n:ℝ)+1) / (2 * (1 - D.load / capacity k))) :=
    add_nonneg D.load_nn (add_nonneg (mul_nonneg hm.le (D.tail_nn _))
      (div_nonneg (D.clippedSecond_nn _) (by positivity)))
  refine (div_le_div_of_nonneg_left h₀ hm (le_add_of_nonneg_right zero_le_one)).trans ?_
  refine (div_le_div_of_nonneg_right (add_le_add le_rfl (add_le_add le_rfl hsum)) hm.le).trans ?_
  rw [average, add_div, add_div, mul_div_cancel_left₀ _ hm.ne']
  exact le_of_eq (by ring)

theorem table {k : ℕ} {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (M : Model k X) (hs : D.load < capacity k) {q h : ℕ}
    (ht : test D.tail k q h ≤ 1 / 2) :
    TailTable (M.waitTail (M.stationary D)) (D.gridTail k) (error D.tail k q h) where
  tends := error_limit D k q h
  bounds := by
    intro n x hx
    haveI := M.stationary_prob D hs
    rw [test_eq] at ht
    obtain ⟨hl, hm, hu⟩ := (M.grid_table D hs ht).bounds n hx
    have h₁ : M.waitTail (M.stationary D) x ≤ 1 :=
      (integral_mono (M.waitInd_int _ x) (integrable_const (1:ℝ))
        (fun _ => above_le _ _)).trans_eq (avg_const _)
    refine ⟨hl, hm, ?_⟩
    rw [error, add_min]
    exact le_min (h₁.trans (le_add_of_nonneg_left hl))
      (hu.trans (add_le_add le_rfl (gridError_le D hs q h n)))

end TailOnly

/-- Full evaluation for the actual FCFS queue with a nonincreasing uniform
error in [0,1] computed from the same scalar service queries as the grid.
The level test admits a strictly passing pair of natural numbers. -/
theorem evaluation_from_integrated_tail (K : ℕ) (hK : 2 ≤ K) (A : Data)
    (hs : A.rate * (∫ s, s ∂A.G) < (K : ℝ)) :
    Certificate (fcfs (K-1)) A.input ∧
    (∀ v, (fcfs (K-1)).kernel A.input v = (A.G.prod (expMeasure A.rate)).map
      (fun z => nextState v (A.rate * z.1, A.rate * z.2))) ∧
    (∃ q h : ℕ, TailOnly.test A.input.tail (K-1) q h < 1 / 2) ∧
    (∀ q h : ℕ, TailOnly.test A.input.tail (K-1) q h ≤ 1 / 2 →
      let δ := TailOnly.error A.input.tail (K-1) q h
      Antitone δ ∧ (∀ n, 0 ≤ δ n ∧ δ n ≤ 1) ∧ Evaluation K A δ) := by
  have hh := A.stable (K := K) (by omega) hs
  obtain ⟨hc, ht⟩ := general_MGk (K-1) A (A.load_eq.symm.trans_lt hh)
  refine ⟨hc, ht, ?_, fun q h hl =>
    ⟨TailOnly.error_anti A.input hh q h, TailOnly.error_bounds A.input hh q h,
      evaluation_of_table K A hc.probability (TailOnly.table A.input _ hh hl)⟩⟩
  simpa only [TailOnly.test_eq] using! A.input.levelBound_nat _ hh

end MGkQueue
