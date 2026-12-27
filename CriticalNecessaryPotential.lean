module

public import CriticalNecessaryBase
public import Bend
public import GapDrain

@[expose] public section

/-!
# Stationary necessity at an integer load: loss over a gap

The potential is `bend Z (V ∧ K)`, where `Z` is the capped critical
rank and `V` the sum of all smaller ranks. The comparison uses a
finite-difference bound for every subinterval of a draining path.
It holds at ties, at the cap, and when workloads hit zero.
-/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace MGkQueue.Critical
open Transfer
variable {k : ℕ} (D : Input) (ha : 0 < D.load) (i l : Fin (k+1)) {K : ℝ}

def value (K : ℝ) (v : Work k) : ℝ :=
  D.bend (cap l K v) (cut i K v)

def rate (K : ℝ) (v : Work k) : ℝ :=
  D.load * D.slope (cap l K v) (total i v) + cut i K v

def reward (K : ℝ) (v : Work k) := value D i l K v + rate D i l K v

include ha

lemma value_meas (K : ℝ) : Measurable (value D i l K) :=
  (D.bend_meas ha).comp ((cap_meas l K).prodMk (cut_meas i K))

lemma rate_meas (K : ℝ) : Measurable (rate D i l K) :=
  (measurable_const.mul ((D.slope_meas ha).comp
    ((cap_meas l K).prodMk (total_meas i)))).add (cut_meas i K)

lemma reward_meas (K : ℝ) : Measurable (reward D i l K) :=
  (value_meas D ha i l K).add (rate_meas D ha i l K)

lemma value_mono (hK : 0 ≤ K) : Monotone (value D i l K) :=
  fun _ _ h => D.bend_mono ha (cap_nn _ hK _) (cap_mono l K h)
    (cut_nn _ hK _) (cut_mono i K h)

lemma rate_mono (hK : 0 ≤ K) : Monotone (rate D i l K) :=
  fun _ _ h => add_le_add
    (mul_le_mul_of_nonneg_left (D.slope_mono ha (cap_nn _ hK _) (cap_mono l K h)
      (total_nn i _) (total_mono i h)) ha.le)
    (cut_mono i K h)

lemma value_nn (hK : 0 ≤ K) (v : Work k) : 0 ≤ value D i l K v :=
  D.bend_nn ha (cap_nn _ hK _) (cut_nn i hK v)

lemma rate_nn (hK : 0 ≤ K) (v : Work k) : 0 ≤ rate D i l K v :=
  add_nonneg (mul_nonneg ha.le (D.slope_nn ha (cap_nn _ hK _) (total_nn i v)))
    (cut_nn i hK v)

lemma value_le (hK : 0 ≤ K) (v : Work k) : value D i l K v ≤ K*K :=
  (D.bend_le ha (cap_nn l hK v) (cut_nn i hK v)).trans
    (mul_le_mul (cap_le _ _ _) (min_le_right _ _) (cut_nn i hK v) hK)

lemma rate_le (hK : 0 ≤ K) (v : Work k) : rate D i l K v ≤ D.load*K + K :=
  add_le_add (mul_le_mul_of_nonneg_left
    ((D.slope_le ha (cap_nn l hK v) (total_nn i v)).trans (cap_le _ _ _)) ha.le)
    (min_le_right _ _)

section Integrability
variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
variable {p : Y → Work k}

lemma value_int (hK : 0 ≤ K) (hp : Measurable p) :
    Integrable (fun y => value D i l K (p y)) μ :=
  bounded_int ((value_meas D ha i l K).comp hp)
    (fun _ => value_nn D ha i l hK _) (fun _ => value_le D ha i l hK _)

lemma rate_int (hK : 0 ≤ K) (hp : Measurable p) :
    Integrable (fun y => rate D i l K (p y)) μ :=
  bounded_int ((rate_meas D ha i l K).comp hp)
    (fun _ => rate_nn D ha i l hK _) (fun _ => rate_le D ha i l hK _)

lemma reward_int (hK : 0 ≤ K) (hp : Measurable p) :
    Integrable (fun y => reward D i l K (p y)) μ :=
  (value_int D ha i l hK hp).add (rate_int D ha i l hK hp)

end Integrability

/-- On a segment of length `t-u` the capped sum decreases by at most
`D.load * (t-u)`. Use the slope at the beginning of that segment. -/
lemma loss_segment (hil : i.val + 1 = l.val) (hm : D.load = (l.val:ℝ))
    (hK : 0 ≤ K) (v : Work k) (s u t : ℝ) (hu : 0 ≤ u) (hut : u ≤ t) :
    value D i l K (kw v (s,u)) - value D i l K (kw v (s,t)) ≤
      (t-u) * rate D i l K (kw v (s,u)) := by
  let a := kw v (s,u)
  let b := kw v (s,t)
  have ho : b ≤ a := kw_anti v s hut
  have hc : cut i K b ≤ cut i K a := cut_mono i K ho
  have h₁ : cut i K a - cut i K b ≤ D.load*(t-u) := by
    rw [hm]
    exact cut_sub i l hil v s hu hut
  have h₂ : cap l K a - cap l K b ≤ t-u := cap_sub l v s hu hut
  have hs : D.slope (cap l K a) (cut i K a) ≤ D.slope (cap l K a) (total i a) :=
    D.slope_mono ha (cap_nn _ hK _) le_rfl (cut_nn _ hK _) (cut_le _ _ _)
  have hn := D.slope_nn ha (cap_nn l hK a) (total_nn i a)
  have h₃ := mul_le_mul hs h₁ (sub_nonneg.mpr hc) hn
  have h₄ := mul_le_mul h₂ hc (cut_nn _ hK _) (sub_nonneg.mpr hut)
  apply (D.bend_upper ha (cap_nn l hK b) (cap_mono l K ho) (cut_nn i hK b) hc).trans
  refine (add_le_add h₃ h₄).trans (le_of_eq ?_)
  change _ = (t-u) * rate D i l K a
  unfold rate
  ring

/-- The expected post-arrival potential is bounded by the expected
next potential plus the expected rate at the end of the gap. -/
theorem loss (hil : i.val + 1 = l.val) (hm : D.load = (l.val:ℝ))
    (hK : 0 ≤ K) (v : Work k) (s : ℝ) :
    value D i l K (kw v (s,0)) ≤
      ∫ t, reward D i l K (kw v (s,t)) ∂gap := by
  have hg := gap_drain_upper
    (f := fun t => value D i l K (kw v (s,t)))
    (r := fun t => rate D i l K (kw v (s,t)))
    (fun _ _ h => value_mono D ha i l hK (kw_anti v s h))
    (fun _ _ h => rate_mono D ha i l hK (kw_anti v s h))
    (fun _ => value_nn D ha i l hK _) (fun _ => rate_nn D ha i l hK _)
    (loss_segment D ha i l hil hm hK v s)
  have hq : Measurable (fun t => kw v (s,t)) := (workload k).gap_meas v s
  unfold reward
  rw [integral_add (value_int D ha i l hK hq) (rate_int D ha i l hK hq), add_comm]
  exact sub_le_iff_le_add.mp hg

end MGkQueue.Critical

