module

public import TailOnlyTable

@[expose] public section

/-!
# Error from approximate integrated-tail samples

Approximate values of d need not preserve convexity, so differencing
them may produce negative weights. We clip the output of each service
sum to [0,1]. For exact inputs this does not change the result. For
inexact inputs the perturbation bound grows only linearly with the
number of transitions for a fixed mesh.

The arithmetic and gap exponentials here are real-valued. This file
isolates the effect of replacing the service table by an approximation.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.TailOnly
open Grid

section Weights

private structure ProbLevels (L : ℕ) (p : ℕ → ℝ) : Prop where
  nn : ∀ i : Fin (L+1), 0 ≤ p i.val - p (i.val+1)
  total : (∑ i : Fin (L+1), (p i.val - p (i.val+1))) = 1

variable {L : ℕ} {p : ℕ → ℝ}

private lemma levels_prob {μ : Measure ℝ} [IsProbabilityMeasure μ] {U : ℕ → ℝ → ℝ}
    (h : Levels μ L U p) : ProbLevels L p := by
  constructor
  · intro i
    rw [← h.mean, ← h.mean]
    exact sub_nonneg.mpr (integral_mono (h.integrable _) (h.integrable _) (h.dec i))
  · have h₀ : p 0 = 1 := by rw [← h.mean]; simp_rw [h.start, avg_const]
    have hL : p (L+1) = 0 := by rw [← h.mean]; simp_rw [h.finish, avg_const]
    rw [Fin.sum_univ_eq_sum_range (fun j => p j - p (j+1)),
      Finset.sum_range_sub' p, h₀, hL, sub_zero]

private lemma mix_unit (hp : ProbLevels L p) {f : Fin (L+1) → ℝ}
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) : 0 ≤ mix L p f ∧ mix L p f ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hp.nn i) (hf i).1
  · exact (Finset.sum_le_sum (fun i _ =>
      mul_le_of_le_one_right (hp.nn i) (hf i).2)).trans_eq hp.total

private lemma mix_values (hp : ProbLevels L p) {f g : Fin (L+1) → ℝ} {e : ℝ}
    (hfg : ∀ i, |f i - g i| ≤ e) : |mix L p f - mix L p g| ≤ e := by
  unfold mix
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i : Fin (L+1), (p i.val - p (i.val+1)) * e := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub, abs_mul, abs_of_nonneg (hp.nn i)]
      exact mul_le_mul_of_nonneg_left (hfg i) (hp.nn i)
    _ = e := by rw [← Finset.sum_mul, hp.total, one_mul]

private lemma mix_levels {u : ℕ → ℝ} {a : ℝ} (hu : ∀ i, |u i - p i| ≤ a)
    {f : Fin (L+1) → ℝ} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    |mix L u f - mix L p f| ≤ ((L:ℝ)+1) * (a+a) := by
  unfold mix
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (L+1), (a+a) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sub_mul, abs_mul, abs_of_nonneg (hf i).1]
      refine (mul_le_of_le_one_right (abs_nonneg _) (hf i).2).trans ?_
      rw [show (u i.val - u (i.val+1)) - (p i.val - p (i.val+1)) =
        (u i.val-p i.val) - (u (i.val+1)-p (i.val+1)) by ring]
      exact (abs_sub _ _).trans (add_le_add (hu _) (hu _))
    _ = _ := by simp [mul_add]

private lemma clip_error {x y : ℝ} (hy : 0 ≤ y ∧ y ≤ 1) :
    |clip x - y| ≤ |x-y| := by
  rcases le_total x 0 with hx|hx
  · rw [clip_zero hx, abs_of_nonpos (sub_nonpos.mpr hy.1),
      abs_of_nonpos (sub_nonpos.mpr (hx.trans hy.1))]
    linarith
  rcases le_total x 1 with h|h
  · rw [clip, min_eq_left h, max_eq_left hx]
  · rw [clip_one h, abs_of_nonneg (sub_nonneg.mpr hy.2),
      abs_of_nonneg (sub_nonneg.mpr (hy.2.trans h))]
    linarith

private lemma clipped_mix_error (hp : ProbLevels L p) {u : ℕ → ℝ} {a : ℝ}
    (hu : ∀ i, |u i - p i| ≤ a) {f g : Fin (L+1) → ℝ}
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    {e : ℝ} (hfg : ∀ i, |f i - g i| ≤ e) :
    |clip (mix L u f) - mix L p g| ≤ ((L:ℝ)+1) * (a+a) + e := by
  refine (clip_error (mix_unit hp hg)).trans ?_
  exact (abs_sub_le _ (mix L p f) _).trans
    (add_le_add (mix_levels hu hf) (mix_values hp hfg))

end Weights

variable {n k : ℕ}

lemma mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

lemma entry_error {u p : Samples n} {η : ℝ} (hη : 0 ≤ η)
    (hu : ∀ i, |u i-p i| ≤ η) (j : ℕ) : |entry u j - entry p j| ≤ η := by
  by_cases hj : j ≤ 2 * count n
  · rw [entry, entry, dif_pos hj, dif_pos hj]
    exact hu _
  · rw [entry, entry, dif_neg hj, dif_neg hj, sub_self, abs_zero]
    exact hη

lemma tableLevels_error {u p : Samples n} {η : ℝ} (hη : 0 ≤ η)
    (hu : ∀ i, |u i-p i| ≤ η) (i : ℕ) :
    |tableLevels u i - tableLevels p i| ≤ (η+η) / (mesh n / 2) := by
  have hh := half_pos (mesh_pos n)
  unfold tableLevels
  split_ifs
  · rw [sub_self, abs_zero]; positivity
  · rw [← sub_div, abs_div, abs_of_pos hh]
    apply div_le_div_of_nonneg_right _ hh.le
    rw [show (entry u (i-1) - entry u i) - (entry p (i-1) - entry p i) =
      (entry u (i-1) - entry p (i-1)) - (entry u i - entry p i) by ring]
    exact (abs_sub _ _).trans (add_le_add (entry_error hη hu _) (entry_error hη hu _))
  · rw [sub_self, abs_zero]; positivity

private lemma exact_service (D : Input) (n : ℕ) :
    ProbLevels (2 * count n) (tableLevels (samples D.tail n)) := by
  rw [tableLevels_samples]
  exact levels_prob (service_levels D (mesh_pos n) (count n))

private lemma exact_gap (n : ℕ) :
    ProbLevels ((n+1)*count n) (gapLevels (mesh n) ((n+1)*count n)) :=
  levels_prob (gap_levels (mesh_pos n) _)

lemma tableRun_unit (D : Input) (x : ℝ) (m : ℕ) (v : Work k) :
    0 ≤ tableRun (samples D.tail n) x m v ∧ tableRun (samples D.tail n) x m v ≤ 1 := by
  induction m generalizing v with
  | zero =>
    rw [tableRun]
    exact mix_unit (exact_service D n) fun _ => ⟨smooth_nn _ _, smooth_le _ _⟩
  | succ m ih =>
    rw [tableRun]
    exact mix_unit (exact_service D n) fun _ => mix_unit (exact_gap n) fun _ => ih _

/-- Clip at each service level. This recursion is defined on any real table. -/
def roundedRun (u : Samples n) (x : ℝ) : ℕ → Work k → ℝ
  | 0 => fun v =>
      clip (mix (2 * count n) (tableLevels u) fun i =>
        smooth x (bottom v (service (mesh n) i.val)))
  | m+1 => fun v =>
      clip (mix (2 * count n) (tableLevels u) fun i =>
        mix ((n+1) * count n) (gapLevels (mesh n) ((n+1) * count n)) fun j =>
          roundedRun u x m (kw v (service (mesh n) i.val, elapsed (mesh n) j.val)))

def roundedTail (u : Samples n) (k : ℕ) (x : ℝ) := roundedRun u x n (idle k)

lemma roundedRun_unit (u : Samples n) (x : ℝ) (m : ℕ) (v : Work k) :
    0 ≤ roundedRun u x m v ∧ roundedRun u x m v ≤ 1 := by
  cases m <;> rw [roundedRun] <;> exact ⟨clip_nn _, clip_le _⟩

def stepLoss (n : ℕ) (η : ℝ) :=
  let a := (η+η)/(mesh n/2)
  (((2 * count n : ℕ) : ℝ)+1) * (a+a)

lemma run_error (D : Input) {u : Samples n} {η : ℝ} (hη : 0 ≤ η)
    (hu : ∀ i, |u i - samples D.tail n i| ≤ η) (x : ℝ) (m : ℕ) (v : Work k) :
    |roundedRun u x m v - tableRun (samples D.tail n) x m v| ≤
      ((m:ℝ)+1) * stepLoss n η := by
  have hp := exact_service D n
  have hv := tableLevels_error hη hu
  induction m generalizing v with
  | zero =>
    rw [roundedRun, tableRun, Nat.cast_zero, zero_add, one_mul, ← add_zero (stepLoss n η)]
    exact clipped_mix_error hp hv (fun _ => ⟨smooth_nn _ _, smooth_le _ _⟩)
      (fun _ => ⟨smooth_nn _ _, smooth_le _ _⟩) (fun _ => by rw [sub_self, abs_zero])
  | succ m ih =>
    rw [roundedRun, tableRun, Nat.cast_succ, add_mul _ _ (stepLoss n η), one_mul,
      add_comm (_ * stepLoss n η)]
    exact clipped_mix_error hp hv
      (fun _ => mix_unit (exact_gap n) fun _ => roundedRun_unit _ _ _ _)
      (fun _ => mix_unit (exact_gap n) fun _ => tableRun_unit _ _ _ _)
      (fun _ => mix_values (exact_gap n) fun _ => ih _)

/-- Service-table tolerance chosen so the full perturbation costs 1/(n+1). -/
def precision (n : ℕ) :=
  1 / (8 * (((2 * count n : ℕ) : ℝ)+1) * ((n:ℝ)+1)^4)

lemma precision_pos (n : ℕ) : 0 < precision n := by unfold precision; positivity

lemma precision_cost (n : ℕ) :
    ((n:ℝ)+1) * stepLoss n (precision n) = 1 / ((n:ℝ)+1) := by
  unfold stepLoss precision mesh
  dsimp only
  field_simp
  ring

lemma precision_limit : Tendsto precision atTop (𝓝 0) := by
  refine squeeze_zero (fun n => (precision_pos n).le) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  apply one_div_le_one_div_of_le (by positivity)
  have h₀ : 1 ≤ 8 * (((2 * count n : ℕ) : ℝ)+1) := by
    linarith [Nat.cast_nonneg (α := ℝ) (2 * count n)]
  exact (le_self_pow₀ (by simp : 1 ≤ (n:ℝ)+1) (by decide : 4 ≠ 0)).trans
    (le_mul_of_one_le_left (by positivity) h₀)

/-- Upper estimates need not form a convex or decreasing table. -/
def Upper (d : ℝ → ℝ) (u : Samples n) : Prop :=
  ∀ i, samples d n i ≤ u i ∧ u i ≤ samples d n i + precision n

/-- Use the upper endpoint of each supplied interval. -/
lemma upper_of_center {d : ℝ → ℝ} {w : Samples n}
    (hw : ∀ i, |w i - samples d n i| ≤ precision n / 2) :
    Upper d (n := n) (fun i => w i + precision n / 2) := by
  intro i
  have h := abs_le.mp (hw i)
  constructor <;> linarith

lemma Upper.integer {d : ℝ → ℝ} {u : Samples n} (hu : Upper d u)
    {j : ℕ} (hj : j ≤ n+1) :
    d j ≤ integerEntry u j ∧ integerEntry u j ≤ d j + precision n := by
  rw [← integerEntry_samples d hj]
  unfold integerEntry entry
  split
  · exact hu _
  · exact ⟨le_rfl, le_add_of_nonneg_right (precision_pos _).le⟩

theorem rounded_error (D : Input) {u : Samples n} (hu : Upper D.tail u) (k : ℕ) (x : ℝ) :
    |roundedTail u k x - D.gridTail k n x| ≤ 1 / ((n:ℝ)+1) := by
  rw [← tableTail_samples, ← precision_cost]
  apply run_error D (precision_pos n).le
  intro i
  rw [abs_of_nonneg (sub_nonneg.mpr (hu i).1)]
  linarith [(hu i).2]

/-- The clipped numerical lower estimate. -/
def lower (u : Samples n) (k : ℕ) (x : ℝ) :=
  max 0 (roundedTail u k x - 1 / ((n:ℝ)+1))

/-- Enclose the level test with upper bounds on d(0) and d(h). -/
def upperTest (a b : ℝ) (k q : ℕ) :=
  b / (1 - a / capacity k) + a * (a / capacity k)^q

lemma test_le {D : Input} {a b : ℝ} {h : ℕ} (ha : D.load ≤ a)
    (hb : D.tail h ≤ b) (hcap : a < capacity k) (q : ℕ) :
    test D.tail k q h ≤ upperTest a b k q := by
  have h₀ := D.load_nn
  have h₁ := cap_pos k
  have h₂ := div_le_div_of_nonneg_right ha h₁.le
  rw [test, D.tail_zero, upperTest]
  exact add_le_add (div_le_div₀ ((D.tail_nn _).trans hb) hb
    (sub_pos.mpr ((div_lt_one h₁).mpr hcap)) (sub_le_sub_left h₂ _))
    (mul_le_mul ha (pow_le_pow_left₀ (by positivity) h₂ q)
      (by positivity) (h₀.trans ha))

/-- Any convergent upper approximations eventually certify a passing
test. The queue load and d(h) need not be queried exactly. -/
theorem upper_pass (D : Input) (hs : D.load < capacity k)
    (v : ℕ → ℕ → ℝ) (hv : ∀ h, Tendsto (fun j => v j h) atTop (𝓝 (D.tail h))) :
    ∃ q h : ℕ, ∀ᶠ j in atTop, v j 0 < capacity k ∧ upperTest (v j 0) (v j h) k q < 1 / 2 := by
  obtain ⟨q,h,ht⟩ := D.levelBound_nat _ hs
  rw [← test_eq, test, D.tail_zero] at ht
  have h₀ := hv 0
  rw [Nat.cast_zero, D.tail_zero] at h₀
  have hρ := sub_pos.mpr ((div_lt_one (cap_pos k)).mpr hs)
  have hr := h₀.div_const (capacity k)
  have hu := ((hv h).div (tendsto_const_nhds.sub hr) hρ.ne').add (h₀.mul (hr.pow q))
  exact ⟨q,h,(h₀.eventually (gt_mem_nhds hs)).and (hu.eventually (gt_mem_nhds ht))⟩

def upperAvg (u : Samples n) :=
  (∑ j ∈ Finset.range (n+1), integerEntry u j) / ((n:ℝ)+1)

lemma Upper.average_bounds {d : ℝ → ℝ} {u : Samples n} (hu : Upper d u) :
    average d n ≤ upperAvg u ∧ upperAvg u ≤ average d n + precision n := by
  have hp : 0 < (n:ℝ)+1 := by positivity
  unfold average upperAvg
  constructor
  · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ hj =>
      (hu.integer (Finset.mem_range.mp hj).le).1) hp.le
  · refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (s := Finset.range (n+1))
      fun _ hj => (hu.integer (Finset.mem_range.mp hj).le).2) hp.le).trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_succ, add_div, mul_div_cancel_left₀ _ hp.ne']

/-- Uniform error using an upper load a fixed at the scalar test.
The last summand accounts for the two sides of the numerical interval. -/
def upperRaw (u : Samples n) (a : ℝ) (k q h : ℕ) :=
  let m := (n:ℝ)+1
  (a / m + integerEntry u (n+1) + upperAvg u / (1 - a / capacity k)) /
    emptyBound q h + (2+a) / m + 2 / m

def upperError (u : Samples n) (a : ℝ) (k q h : ℕ) := min 1 (upperRaw u a k q h)

theorem raw_le_upper {D : Input} {a : ℝ} (ha : D.load ≤ a) (hcap : a < capacity k)
    {u : Samples n} (hu : Upper D.tail u) (q h : ℕ) :
    raw D.tail k q h n + 2 / ((n:ℝ)+1) ≤ upperRaw u a k q h := by
  have h₀ : 0 ≤ average D.tail n :=
    div_nonneg (Finset.sum_nonneg fun _ _ => D.tail_nn _) (by positivity)
  have hm : 0 < (n:ℝ)+1 := by positivity
  have hb := (hu.integer (le_refl (n+1))).1
  rw [Nat.cast_succ] at hb
  have hg := hu.average_bounds.1
  simp only [raw, upperRaw, D.tail_zero]
  exact add_le_add (add_le_add (div_le_div_of_nonneg_right
    (add_le_add (add_le_add (div_le_div_of_nonneg_right ha hm.le) hb)
      (div_le_div₀ (h₀.trans hg) hg (sub_pos.mpr ((div_lt_one (cap_pos k)).mpr hcap))
        (sub_le_sub_left (div_le_div_of_nonneg_right ha (cap_pos k).le) _)))
      (emptyBound_pos q h).le)
    (div_le_div_of_nonneg_right (add_le_add le_rfl ha) hm.le)) le_rfl

variable {U : ∀ n : ℕ, Samples n}

theorem upperError_limit {D : Input} (hu : ∀ n, Upper D.tail (U n)) (a : ℝ) (k q h : ℕ) :
    Tendsto (fun n => upperError (U n) a k q h) atTop (𝓝 0) := by
  have hm := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hd : Tendsto (fun n : ℕ => D.tail (↑(n+1:ℕ))) atTop (𝓝 0) :=
    D.tail_nat_limit.comp (tendsto_add_atTop_nat 1)
  have hdp := hd.add precision_limit
  rw [zero_add] at hdp
  have he := hd.squeeze hdp (fun n => ((hu n).integer (le_refl (n+1))).1)
    (fun n => ((hu n).integer (le_refl (n+1))).2)
  have hs := average_limit D
  have hsp := hs.add precision_limit
  rw [zero_add] at hsp
  have hv := hs.squeeze hsp (fun n => (hu n).average_bounds.1)
    (fun n => (hu n).average_bounds.2)
  have ht := ((((hm.const_mul a).add he).add (hv.div_const (1 - a / capacity k))).div_const
    (emptyBound q h)).add (hm.const_mul (2+a))
  simpa only [upperError, upperRaw, mul_one_div, mul_zero, zero_div, add_zero,
    min_eq_right zero_le_one] using
    (tendsto_const_nhds (x := (1:ℝ))).min (ht.add (hm.const_mul 2))

/-- The resulting table has the same one-sided certificate as its exact
counterpart. Each service query may be replaced by an independent upper
estimate of the prescribed precision. -/
theorem rounded_table {D : Input} {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (M : Model k X) {a b : ℝ} {q h : ℕ} (ha : D.load ≤ a) (hb : D.tail h ≤ b)
    (hcap : a < capacity k) (ht : upperTest a b k q ≤ 1 / 2)
    (hu : ∀ n, Upper D.tail (U n)) :
    TailTable (M.waitTail (M.stationary D)) (fun n => lower (U n) k)
      (fun n => upperError (U n) a k q h) where
  tends := upperError_limit hu _ _ _ _
  bounds := by
    intro n x hx
    have hs := ha.trans_lt hcap
    haveI := M.stationary_prob D hs
    have hp : M.waitTail (M.stationary D) x ≤ 1 :=
      (integral_mono (M.waitInd_int _ x) (integrable_const (1:ℝ))
        (fun _ => above_le _ _)).trans_eq (avg_const _)
    have he := abs_le.mp (rounded_error D (hu n) k x)
    have hg := table D M hs ((test_le ha hb hcap q).trans ht)
    obtain ⟨hl, hm, hv⟩ := hg.bounds n hx
    have hc : lower (U n) k x ≤ D.gridTail k n x :=
      max_le hl (by linarith)
    have h₀ : 0 ≤ lower (U n) k x := le_max_left _ _
    have h₁ : roundedTail (U n) k x - 1 / ((n:ℝ)+1) ≤ lower (U n) k x := le_max_right _ _
    refine ⟨h₀, hc.trans hm, ?_⟩
    rw [upperError, add_min]
    refine le_min (hp.trans (le_add_of_nonneg_left h₀)) (hv.trans ?_)
    have h₂ : error D.tail k q h n ≤ raw D.tail k q h n := min_le_right _ _
    have h₃ := raw_le_upper ha hcap (hu n) q h
    rw [show (2:ℝ) = 1+1 by norm_num, add_div] at h₃
    linarith only [h₁, h₂, h₃, he.1]

end MGkQueue.TailOnly
