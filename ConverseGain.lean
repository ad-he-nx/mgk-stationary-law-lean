module

public import ConversePotential

@[expose] public section

/-!
# Localized gain estimate at an integer load

The insertion argument needs only that the coefficient of the
potential is monotone and bounded above by the capped next rank.
The loss from the prefix is charged only on the active event.
-/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace MGkQueue.Converse
open Critical (total total_nn cut cut_le full_int full_gain insert_cut insert_order)
variable {k : ℕ} (D : Input) (ha : 0 < D.load)
variable (i l : Fin (k+1)) (H : ℝ) {K : ℝ}

include ha

lemma inserted_int (hK : 0 ≤ K) (v : Work k) :
    Integrable (fun s => value D i l H K (kw v (s,0))) D.G := by
  have hq : Measurable (fun s => kw v (s,0)) :=
    ((workload k).section_meas v).comp (measurable_id.prodMk measurable_const)
  exact value_int D ha i l H hK hq

/-- With room for a service of size `Z/2`, any amount lost from the
full insertion is bounded by the service excess times `Z`. -/
lemma insert_loss (hil : i.val + 1 = l.val) (hH : 0 ≤ H) (hK : 0 ≤ K) (v : Work k)
    (h : total i v ≤ zone l H K v/2) (s : ℝ) :
    D.bend (zone l H K v) (total i v + size s) -
      zone l H K v * excess (zone l H K v / 2) (size s) ≤
      value D i l H K (kw v (s,0)) := by
  let Z := zone l H K v
  let V := total i v
  let y := min (size s) (Z/2)
  have hz : 0 ≤ Z := zone_nn l H hK v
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
  have hZ : Z/2 ≤ Transfer.cap l K v/2 := div_le_div_of_nonneg_right
    (le_min (zone_rank l hH K v) (zone_le _ _ _ _)) (by norm_num)
  exact hmid.trans (D.bend_mono ha hz (zone_mono l H K (insert_order v s))
    (add_nonneg hv hy) ((add_le_add le_rfl (min_le_min le_rfl hZ)).trans
      (insert_cut i l hil v s (h.trans hZ))))


/-- Conditional gain on insertion. The only possible large-service
error term is `Z * d(Z/2)`. -/
theorem gain (hil : i.val + 1 = l.val) (hm : D.load = (l.val:ℝ))
    (hH : 0 ≤ H) (hK : 0 ≤ K) (v : Work k) :
    value D i l H K v + D.load * D.slope (zone l H K v) (total i v) +
      D.phi (zone l H K v)/4 - (5*D.load/2)*(total i v * high l H v) -
      zone l H K v * D.tail (zone l H K v/2) ≤
      ∫ s, value D i l H K (kw v (s,0)) ∂D.G := by
  let Z := zone l H K v
  let V := total i v
  have hz : 0 ≤ Z := zone_nn l H hK v
  have hv : 0 ≤ V := total_nn i v
  have hone : 1 ≤ D.load := by
    rw [hm, ← hil, Nat.cast_add, Nat.cast_one]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hii := inserted_int D ha i l H hK v
  by_cases hx : H < v.val l
  swap
  · rw [value, zone_zero l hK (not_lt.mp hx), D.bend_zero, D.slope_zero,
      D.phi_zero ha, high, above, if_neg hx]
    simp only [mul_zero, zero_div, add_zero, sub_zero, zero_mul]
    exact integral_nonneg (fun _ => value_nn D ha i l H hK _)
  rw [high, above, if_pos hx, mul_one]
  by_cases h : V ≤ Z/2
  · have htail := D.tail_int (show 0 ≤ Z/2 by positivity)
    have hmk := integral_mono ((full_int D ha hz hv).sub (htail.const_mul Z)) hii
      (insert_loss D ha i l H hil hH hK v h)
    rw [integral_sub' (full_int D ha hz hv) (htail.const_mul Z), integral_const_mul,
      ← Input.tail] at hmk
    have hc : cut i K v = V := min_eq_left (show V ≤ K from by
      have hh : Z ≤ K := zone_le _ _ _ _
      linarith)
    rw [value, hc]
    apply le_trans _ hmk
    apply sub_le_sub _ le_rfl
    have he : V/2 ≤ (5*D.load/2)*V := by
      linarith only [hv, mul_le_mul_of_nonneg_right hone hv]
    exact (sub_le_sub le_rfl he).trans (full_gain D ha hz hv)
  · have hmono : value D i l H K v ≤ ∫ s, value D i l H K (kw v (s,0)) ∂D.G := by
      have he := integral_mono (integrable_const (μ := D.G) (value D i l H K v))
        hii (fun s => value_mono D ha i l H hK (insert_order v s))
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
    (hH : 0 ≤ H) (hK : 0 ≤ K) (v : Work k) :
    reward D i l H K v + D.phi (zone l H K v)/4 - (1+5*D.load/2)*(total i v * high l H v) -
      zone l H K v * D.tail (zone l H K v/2) ≤
      ∫ z, reward D i l H K (kw v z) ∂D.marks := by
  have hr : Integrable (fun z => reward D i l H K (kw v z)) (D.G.prod gap) :=
    reward_int D ha i l H hK ((workload k).section_meas v)
  rw [Input.marks, integral_prod _ hr]
  have hl := integral_mono (inserted_int D ha i l H hK v) hr.integral_prod_left
    (loss D ha i l H hil hm hK v)
  apply le_trans _ ((gain D ha i l H hil hm hH hK v).trans hl)
  unfold reward rate
  linarith only [mul_le_mul_of_nonneg_right (cut_le i K v) (high_nn l H v)]

end MGkQueue.Converse

