module

public import ConverseBase

@[expose] public section

/-!
# Localized critical potential and its loss between arrivals

Only the critical rank is shifted by the threshold `H`.
The cost for the smaller ranks is then charged on the event that the
old critical rank exceeds `H`. We keep this indicator in the rate.
-/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace MGkQueue.Converse
open Critical (total total_nn total_meas total_mono cut cut_nn cut_meas cut_mono cut_le
  kw_anti cut_sub coord_sub)
variable {k : ℕ} (D : Input) (ha : 0 < D.load) (i l : Fin (k+1)) (H : ℝ) {K : ℝ}

def value (K : ℝ) (v : Work k) : ℝ :=
  D.bend (zone l H K v) (cut i K v)

def rate (K : ℝ) (v : Work k) : ℝ :=
  D.load * D.slope (zone l H K v) (total i v) + cut i K v * high l H v

def reward (K : ℝ) (v : Work k) := value D i l H K v + rate D i l H K v

include ha

lemma value_meas (K : ℝ) : Measurable (value D i l H K) :=
  (D.bend_meas ha).comp ((zone_meas l H K).prodMk (cut_meas i K))

lemma rate_meas (K : ℝ) : Measurable (rate D i l H K) :=
  (measurable_const.mul ((D.slope_meas ha).comp
    ((zone_meas l H K).prodMk (total_meas i)))).add ((cut_meas i K).mul (high_meas l H))

lemma reward_meas (K : ℝ) : Measurable (reward D i l H K) :=
  (value_meas D ha i l H K).add (rate_meas D ha i l H K)

lemma value_mono (hK : 0 ≤ K) : Monotone (value D i l H K) :=
  fun _ _ h => D.bend_mono ha (zone_nn _ _ hK _) (zone_mono l H K h)
    (cut_nn _ hK _) (cut_mono i K h)

lemma rate_mono (hK : 0 ≤ K) : Monotone (rate D i l H K) :=
  fun _ _ h => add_le_add
    (mul_le_mul_of_nonneg_left (D.slope_mono ha (zone_nn _ _ hK _) (zone_mono l H K h)
      (total_nn i _) (total_mono i h)) ha.le)
    (mul_le_mul (cut_mono i K h) (high_mono l H h) (high_nn _ _ _) (cut_nn _ hK _))

lemma value_nn (hK : 0 ≤ K) (v : Work k) : 0 ≤ value D i l H K v :=
  D.bend_nn ha (zone_nn _ _ hK _) (cut_nn i hK v)

lemma rate_nn (hK : 0 ≤ K) (v : Work k) : 0 ≤ rate D i l H K v :=
  add_nonneg (mul_nonneg ha.le (D.slope_nn ha (zone_nn _ _ hK _) (total_nn i v)))
    (mul_nonneg (cut_nn i hK v) (high_nn _ _ _))

lemma value_le (hK : 0 ≤ K) (v : Work k) : value D i l H K v ≤ K*K :=
  (D.bend_le ha (zone_nn l H hK v) (cut_nn i hK v)).trans
    (mul_le_mul (zone_le _ _ _ _) (min_le_right _ _) (cut_nn i hK v) hK)

lemma rate_le (hK : 0 ≤ K) (v : Work k) : rate D i l H K v ≤ D.load*K + K :=
  add_le_add (mul_le_mul_of_nonneg_left
    ((D.slope_le ha (zone_nn l H hK v) (total_nn i v)).trans (zone_le _ _ _ _)) ha.le)
    ((mul_le_mul_of_nonneg_left (high_le _ _ _) (cut_nn i hK v)).trans
      (by rw [mul_one]; exact min_le_right _ _))

section Integrability
variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
variable {p : Y → Work k}

lemma value_int (hK : 0 ≤ K) (hp : Measurable p) :
    Integrable (fun y => value D i l H K (p y)) μ :=
  bounded_int ((value_meas D ha i l H K).comp hp)
    (fun _ => value_nn D ha i l H hK _) (fun _ => value_le D ha i l H hK _)

lemma rate_int (hK : 0 ≤ K) (hp : Measurable p) :
    Integrable (fun y => rate D i l H K (p y)) μ :=
  bounded_int ((rate_meas D ha i l H K).comp hp)
    (fun _ => rate_nn D ha i l H hK _) (fun _ => rate_le D ha i l H hK _)

lemma reward_int (hK : 0 ≤ K) (hp : Measurable p) :
    Integrable (fun y => reward D i l H K (p y)) μ :=
  (value_int D ha i l H hK hp).add (rate_int D ha i l H hK hp)

end Integrability

/-- On a segment of length `t-u` the capped sum decreases by at most
`D.load * (t-u)`. Use the slope at the beginning of that segment. -/
lemma loss_segment (hil : i.val + 1 = l.val) (hm : D.load = (l.val:ℝ))
    (hK : 0 ≤ K) (v : Work k) (s u t : ℝ) (hu : 0 ≤ u) (hut : u ≤ t) :
    value D i l H K (kw v (s,u)) - value D i l H K (kw v (s,t)) ≤
      (t-u) * rate D i l H K (kw v (s,u)) := by
  let a := kw v (s,u)
  let b := kw v (s,t)
  have ho : b ≤ a := kw_anti v s hut
  have hc : cut i K b ≤ cut i K a := cut_mono i K ho
  have h₁ : cut i K a - cut i K b ≤ D.load*(t-u) := by
    rw [hm]
    exact cut_sub i l hil v s hu hut
  by_cases hx : H < a.val l
  swap
  · have he : value D i l H K a = 0 := by
      rw [value, zone_zero l hK (not_lt.mp hx), D.bend_zero]
    exact (sub_nonpos.mpr (he.le.trans (value_nn D ha i l H hK b))).trans
      (mul_nonneg (sub_nonneg.mpr hut) (rate_nn D ha i l H hK a))
  have h₂ : zone l H K a - zone l H K b ≤ t-u := by
    refine sub_le_iff_le_add'.mpr (zone_shift l H K (sub_nonneg.mpr hut) ?_)
    exact sub_le_iff_le_add'.mp (coord_sub v s hu hut l)
  have hs : D.slope (zone l H K a) (cut i K a) ≤ D.slope (zone l H K a) (total i a) :=
    D.slope_mono ha (zone_nn _ _ hK _) le_rfl (cut_nn _ hK _) (cut_le _ _ _)
  have hn := D.slope_nn ha (zone_nn l H hK a) (total_nn i a)
  have h₃ := mul_le_mul hs h₁ (sub_nonneg.mpr hc) hn
  have h₄ := mul_le_mul h₂ hc (cut_nn _ hK _) (sub_nonneg.mpr hut)
  apply (D.bend_upper ha (zone_nn l H hK b) (zone_mono l H K ho) (cut_nn i hK b) hc).trans
  refine (add_le_add h₃ h₄).trans (le_of_eq ?_)
  change _ = (t-u) * rate D i l H K a
  rw [rate, high, above, if_pos hx, mul_one]
  ring

/-- The expected post-arrival potential is bounded by the expected
next potential plus the expected rate at the end of the gap. -/
theorem loss (hil : i.val + 1 = l.val) (hm : D.load = (l.val:ℝ))
    (hK : 0 ≤ K) (v : Work k) (s : ℝ) :
    value D i l H K (kw v (s,0)) ≤
      ∫ t, reward D i l H K (kw v (s,t)) ∂gap := by
  have hg := gap_drain_upper
    (f := fun t => value D i l H K (kw v (s,t)))
    (r := fun t => rate D i l H K (kw v (s,t)))
    (fun _ _ h => value_mono D ha i l H hK (kw_anti v s h))
    (fun _ _ h => rate_mono D ha i l H hK (kw_anti v s h))
    (fun _ => value_nn D ha i l H hK _) (fun _ => rate_nn D ha i l H hK _)
    (loss_segment D ha i l H hil hm hK v s)
  have hq : Measurable (fun t => kw v (s,t)) := (workload k).gap_meas v s
  unfold reward
  rw [integral_add (value_int D ha i l H hK hq) (rate_int D ha i l H hK hq), add_comm]
  exact sub_le_iff_le_add.mp hg

end MGkQueue.Converse

