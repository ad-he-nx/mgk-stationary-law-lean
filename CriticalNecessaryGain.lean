module

public import CriticalNecessaryPotential

@[expose] public section

/-!
# Stationary necessity at an integer load: gain on insertion

The tangent term from the arrival exactly matches the corresponding
term in the gap comparison. At low workload, curvature supplies an
additional quarter of the critical scale in expectation. Outside that
region the same scale is bounded linearly by the prefix workload.
-/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace MGkQueue.Critical
open Transfer
variable {k : ℕ} (D : Input) (ha : 0 < D.load)
variable {z x : ℝ}

include ha

lemma full_int (hz : 0 ≤ z) (hx : 0 ≤ x) :
    Integrable (fun s => D.bend z (x + size s)) D.G := by
  refine (((integrable_const x).add D.finiteMean).const_mul z).mono' ?_
    (.of_forall fun s => ?_)
  · have hm : Measurable (fun s => x + size s) := by unfold size; fun_prop
    exact ((D.bend_meas ha).comp (measurable_const.prodMk hm)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (D.bend_nn ha hz (add_nonneg hx (size_nn _)))]
    exact D.bend_le ha hz (add_nonneg hx (size_nn s))

/-- The extra contribution has mean `z M(φ(z)) / 4 = φ(z) / 4`. -/
lemma full_low (hz : 0 < z) (hx : 0 ≤ x) (h : x ≤ D.phi z / 2) :
    D.bend z x + D.load * D.slope z x + D.phi z / 4 ≤
      ∫ s, D.bend z (x + size s) ∂D.G := by
  have hb := D.phi_pos ha hz
  have hi := D.finiteMean.const_mul (D.slope z x)
  have hc := integrable_const (μ := D.G) (D.bend z x)
  have he := ((D.scaleMean_int hb).const_mul z).div_const 4
  have hm := integral_mono ((hc.add hi).add he) (full_int D ha hz.le hx)
    (fun s => by
      simp only [Pi.add_apply, Input.bend, Input.slope]
      have h₁ := mul_le_mul_of_nonneg_left (huber_critical hb hx (size_nn s) h) hz.le
      linarith only [h₁])
  rw [integral_add' (hc.add hi) he, integral_add' hc hi, avg_const, integral_const_mul,
    integral_div, integral_const_mul, ← D.scaleMean_eq hb, ← D.phi_eq ha] at hm
  rw [mul_comm D.load]
  exact hm

/-- Uniform convexity estimate. When the prefix exceeds half the
critical scale, subtracting `x/2` pays for the curvature contribution. -/
lemma full_gain (hz : 0 ≤ z) (hx : 0 ≤ x) :
    D.bend z x + D.load * D.slope z x + D.phi z / 4 - x/2 ≤
      ∫ s, D.bend z (x + size s) ∂D.G := by
  rcases hz.eq_or_lt with he | hp
  · rw [← he]
    simp only [D.bend_zero, D.slope_zero, D.phi_zero ha, integral_zero]
    linarith
  by_cases h : x ≤ D.phi z / 2
  · exact (sub_le_self _ (div_nonneg hx (by norm_num))).trans (full_low D ha hp hx h)
  have hi := D.finiteMean.const_mul (D.slope z x)
  have hc := integrable_const (μ := D.G) (D.bend z x)
  have hm := integral_mono (hc.add hi) (full_int D ha hp.le hx) (fun s => by
    simp only [Pi.add_apply]
    linarith only [D.bend_lower ha hp.le hx (size_nn s)])
  rw [integral_add' hc hi, avg_const, integral_const_mul, mul_comm, ← Input.load] at hm
  linarith only [h,hm]

variable (i l : Fin (k+1)) {K : ℝ}

lemma inserted_int (hK : 0 ≤ K) (v : Work k) :
    Integrable (fun s => value D i l K (kw v (s,0))) D.G := by
  have hq : Measurable (fun s => kw v (s,0)) :=
    ((workload k).section_meas v).comp (measurable_id.prodMk measurable_const)
  exact value_int D ha i l hK hq

/-- With room for a service of size `Z/2`, any amount lost from the
full insertion is bounded by the service excess times `Z`. -/
lemma insert_loss (hil : i.val + 1 = l.val) (hK : 0 ≤ K) (v : Work k)
    (h : total i v ≤ cap l K v/2) (s : ℝ) :
    D.bend (cap l K v) (total i v + size s) -
      cap l K v * excess (cap l K v / 2) (size s) ≤
      value D i l K (kw v (s,0)) := by
  let Z := cap l K v
  let V := total i v
  let y := min (size s) (Z/2)
  have hz : 0 ≤ Z := cap_nn l hK v
  have hv : 0 ≤ V := total_nn i v
  have hy : 0 ≤ y := le_min (size_nn _) (by positivity)
  have hfull : V+y ≤ V+size s := add_le_add le_rfl (min_le_left _ _)
  have he : V+size s - (V+y) = excess (Z/2) (size s) := by
    unfold excess y
    rcases le_total (size s) (Z/2) with hh | hh
    · rw [min_eq_left hh, max_eq_right (sub_nonpos.mpr hh), sub_self]
    · rw [min_eq_right hh, max_eq_left (sub_nonneg.mpr hh)]
      ring
  have hu := D.bend_upper ha hz le_rfl (add_nonneg hv hy) hfull
  rw [he, sub_self, zero_mul, add_zero] at hu
  have hsl := mul_le_mul_of_nonneg_right (D.slope_le ha hz (add_nonneg hv (size_nn s)))
    (excess_nn (Z/2) (size s))
  have hmid : D.bend Z (V+size s) - Z*excess (Z/2) (size s) ≤ D.bend Z (V+y) := by
    linarith only [hu,hsl]
  exact hmid.trans (D.bend_mono ha hz (cap_mono l K (insert_order v s))
    (add_nonneg hv hy) (insert_cut i l hil v s h))


/-- Conditional gain on insertion. The only possible large-service
error term is `Z * d(Z/2)`. -/
theorem gain (hil : i.val + 1 = l.val) (hm : D.load = (l.val:ℝ))
    (hK : 0 ≤ K) (v : Work k) :
    value D i l K v + D.load * D.slope (cap l K v) (total i v) +
      D.phi (cap l K v)/4 - (5*D.load/2)*total i v -
      cap l K v * D.tail (cap l K v/2) ≤
      ∫ s, value D i l K (kw v (s,0)) ∂D.G := by
  let Z := cap l K v
  let V := total i v
  have hz : 0 ≤ Z := cap_nn l hK v
  have hv : 0 ≤ V := total_nn i v
  have hone : 1 ≤ D.load := by
    rw [hm, ← hil, Nat.cast_add, Nat.cast_one]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hii := inserted_int D ha i l hK v
  by_cases h : V ≤ Z/2
  · have htail := D.tail_int (show 0 ≤ Z/2 by positivity)
    have hmk := integral_mono ((full_int D ha hz hv).sub (htail.const_mul Z)) hii
      (insert_loss D ha i l hil hK v h)
    rw [integral_sub' (full_int D ha hz hv) (htail.const_mul Z), integral_const_mul,
      ← Input.tail] at hmk
    have hc : cut i K v = V := min_eq_left (show V ≤ K from by
      have hh : Z ≤ K := cap_le _ _ _
      linarith)
    rw [value, hc]
    apply le_trans _ hmk
    apply sub_le_sub _ le_rfl
    have he : V/2 ≤ (5*D.load/2)*V := by
      linarith only [hv, mul_le_mul_of_nonneg_right hone hv]
    exact (sub_le_sub le_rfl he).trans (full_gain D ha hz hv)
  · have hmono : value D i l K v ≤ ∫ s, value D i l K (kw v (s,0)) ∂D.G := by
      have he := integral_mono (integrable_const (μ := D.G) (value D i l K v))
        hii (fun s => value_mono D ha i l hK (insert_order v s))
      rwa [avg_const] at he
    have hcost : D.load * D.slope Z V + D.phi Z/4 ≤ (5*D.load/2)*V := by
      have hh : Z ≤ 2*V := by linarith
      linarith only [mul_le_mul_of_nonneg_left (D.slope_le ha hz hv) ha.le,
        D.phi_le ha hz, mul_le_mul_of_nonneg_left hh ha.le]
    have hn := mul_nonneg hz (D.rank_tail_nn (Z/2))
    exact (sub_le_self _ hn).trans ((sub_le_iff_le_add.mpr
      (by linarith only [hcost])).trans hmono)

/-- Combine insertion and drainage before averaging over the old
state. The identical slope term occurs on both sides. -/
theorem one_step (hil : i.val + 1 = l.val) (hm : D.load = (l.val:ℝ))
    (hK : 0 ≤ K) (v : Work k) :
    reward D i l K v + D.phi (cap l K v)/4 - (1+5*D.load/2)*total i v -
      cap l K v * D.tail (cap l K v/2) ≤
      ∫ z, reward D i l K (kw v z) ∂D.marks := by
  have hr : Integrable (fun z => reward D i l K (kw v z)) (D.G.prod gap) :=
    reward_int D ha i l hK ((workload k).section_meas v)
  rw [Input.marks, integral_prod _ hr]
  have hl := integral_mono (inserted_int D ha i l hK v) hr.integral_prod_left
    (loss D ha i l hil hm hK v)
  apply le_trans _ ((gain D ha i l hil hm hK v).trans hl)
  unfold reward rate
  linarith only [cut_le i K v]

end MGkQueue.Critical

