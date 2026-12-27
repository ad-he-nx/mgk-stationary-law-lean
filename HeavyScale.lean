module

public import Heavy

@[expose] public section

/-!
# Power comparison for Pareto service at and away from integer load
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.Heavy

/-- Two-sided comparison with a pure power for large arguments. -/
def PowerBounds (f : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ᶠ x in atTop, L*x^(-t) ≤ f x ∧ f x ≤ U*x^(-t)

theorem PowerBounds.integral_iff {f : ℝ → ℝ} {t : ℝ} (hb : PowerBounds f t)
    (hc : Continuous f) (hn : ∀ x, 0 ≤ f x) (r : ℕ) :
    (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (f x ^ r)) ≠ ⊤ ↔ 1 < t*r := by
  obtain ⟨L, U, hL, hU, h⟩ := hb
  obtain ⟨a, ha⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop (0:ℝ)))
  have ha₀ := (ha a le_rfl).2
  have hcmp (x : ℝ) (hx : a < x) :
      L^r * x ^ (-t * r) ≤ f x ^ r ∧ f x ^ r ≤ U^r * x ^ (-t * r) := by
    obtain ⟨⟨hl,hu⟩,hp⟩ := ha x hx.le
    rw [Real.rpow_mul_natCast hp.le, ← mul_pow, ← mul_pow]
    exact ⟨pow_le_pow_left₀ (by positivity) hl _, pow_le_pow_left₀ (hn _) hu _⟩
  erw [lintegral_ofReal_ne_top_iff_integrable (hc.pow r).aestronglyMeasurable
    (.of_forall fun x => pow_nonneg (hn _) _)]
  constructor
  · intro hi
    have hg : IntegrableOn (fun x : ℝ => x ^ (-t * r)) (Ioi a) := by
      have hh : IntegrableOn (fun x => f x ^ r) (Ioi a) :=
        IntegrableOn.mono_set hi (Ioi_subset_Ioi ha₀.le)
      refine (hh.div_const (L^r)).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx₀ := ha₀.trans (mem_Ioi.mp hx)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_pos_of_pos hx₀ _).le]
      exact (le_div_iff₀' (pow_pos hL _)).mpr (hcmp x hx).1
    have ht := (integrableOn_Ioi_rpow_iff ha₀).mp hg
    linarith
  · intro ht
    have hg : IntegrableOn (fun x => f x ^ r) (Ioi a) := by
      have hi := integrableOn_Ioi_rpow_of_lt (by linarith : -t * r < -1) ha₀
      refine (hi.const_mul (U^r)).mono' (hc.pow r).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hn x) r)]
      exact (hcmp x hx).2
    have hx : IntegrableOn (fun x => f x ^ r) (Ioc 0 a) :=
      (hc.pow r).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hu := hx.union hg
    rw [Ioc_union_Ioi_eq_Ioi ha₀.le] at hu
    exact hu

variable {p u : ℝ} (hp : 1 < p) (hu : 0 < u)

theorem tail_bounds : PowerBounds (pareto p u hp hu).input.tail (p-1) := by
  have h := tailConst_pos hp hu
  refine ⟨_, _, h, h, ?_⟩
  filter_upwards [eventually_ge_atTop u] with x hx
  rw [tail_eq hp hu hx, neg_sub]
  exact ⟨le_rfl, le_rfl⟩

theorem tailPower_iff (r : ℕ) :
    (pareto p u hp hu).input.tailPower r 0 ≠ ⊤ ↔ 1 < (p-1)*r :=
  (tail_bounds hp hu).integral_iff (Input.rank_tail_continuous _) (Input.tail_nn _) r

theorem scale_eq (h₂ : p < 2) {v : ℝ} (hv : 1 ≤ v) :
    (pareto p u hp hu).input.scaleMean (u*v) =
      p*u/v * ((v ^ (2-p) - 1) / (2-p)) + p*u * (v ^ (1-p) / (p-1)) := by
  have hv₀ := zero_lt_one.trans_le hv
  have hb := mul_pos hu hv₀
  let D := (pareto p u hp hu).input
  let f := fun y => size y * min (size y / (u*v)) 1
  have hm : Measurable f := by unfold f size; fun_prop
  have lo : (∫ s : ℝ in Ioc 1 v, p * s ^ (-(p+1)) * f (u*s)) =
      ∫ s : ℝ in Ioc 1 v, p*u/v * s ^ (1-p) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have hs₀ := zero_lt_one.trans hs.1
    dsimp only [f]
    rw [size, max_eq_left (mul_pos hu hs₀).le, min_eq_left ((div_le_one hb).mpr
      (mul_le_mul_of_nonneg_left hs.2 hu.le))]
    have hid := second_id hs₀ p
    have he : p * s ^ (-(p+1)) * (u*s * (u*s / (u*v))) =
        (p * s ^ (-(p+1)) * s^2) * (u/v) := by field_simp
    rw [he, hid]
    ring
  have hi : (∫ s : ℝ in Ioi v, p * s ^ (-(p+1)) * f (u*s)) =
      ∫ s : ℝ in Ioi v, p*u * s ^ (-p) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hs₀ := hv₀.trans (mem_Ioi.mp hs)
    dsimp only [f]
    rw [size, max_eq_left (mul_pos hu hs₀).le, min_eq_right ((one_le_div hb).mpr
      (mul_le_mul_of_nonneg_left (mem_Ioi.mp hs).le hu.le)), mul_one,
      show -p = -(p+1)+1 by ring, Real.rpow_add_one hs₀.ne']
    ring
  rw [D.scaleMean_eq hb, split_mark hp hu hm (D.scaleMean_int hb) hv, lo, hi,
    integral_const_mul, integral_const_mul, int_upper hv₀ hp,
    ← intervalIntegral.integral_of_le hv, integral_rpow (Or.inl (by linarith)),
    show 1-p+1 = 2-p by ring, Real.one_rpow]

theorem scale_bounds (h₂ : p < 2) :
    PowerBounds (pareto p u hp hu).input.scaleMean (p-1) := by
  have hp₀ := zero_lt_one.trans hp
  have h₁ := sub_pos.mpr hp
  have h₂' := sub_pos.mpr h₂
  let L := p*u/(p-1)
  let U := p*u/(2-p) + L
  have hL : 0 < L := by unfold L; positivity
  have hU : 0 < U := by unfold U; positivity
  refine ⟨L / u ^ (1-p), U / u ^ (1-p), by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop u] with x hx
  let v := x/u
  have hv : 1 ≤ v := (one_le_div hu).mpr hx
  have hv₀ := zero_lt_one.trans_le hv
  have he := scale_eq hp hu h₂ hv
  have hvx : u*v = x := mul_div_cancel₀ _ hu.ne'
  rw [hvx] at he
  have ps (a : ℝ) : a / u ^ (1-p) * x ^ (1-p) = a * v ^ (1-p) := by
    rw [show v = x/u from rfl, Real.div_rpow (hu.trans_le hx).le hu.le]
    ring
  rw [he, neg_sub, ps L, ps U]
  have hR : p*u * (v ^ (1-p) / (p-1)) = L * v ^ (1-p) := by unfold L; ring
  rw [hR]
  constructor
  · exact le_add_of_nonneg_left (mul_nonneg (by positivity)
      (div_nonneg (sub_nonneg.mpr (Real.one_le_rpow hv h₂'.le)) h₂'.le))
  · unfold U
    rw [add_mul]
    apply add_le_add_left
    refine (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (sub_le_self (v ^ (2-p)) zero_le_one) h₂'.le)
      (by positivity : 0 ≤ p*u/v)).trans_eq ?_
    rw [show 2-p = (1-p)+1 by ring, Real.rpow_add_one hv₀.ne']
    field_simp

/-- Substituting b/M(b) into d changes the power from p-1 to p(p-1). -/
theorem critical_bounds (h₂ : p < 2) :
    let D := (pareto p u hp hu).input
    PowerBounds (fun b => D.tail (D.invPhi b)) (p*(p-1)) := by
  intro D
  obtain ⟨L,U,hL,hU,hM⟩ := scale_bounds hp hu h₂
  let c := tailConst p u
  have hc : 0 < c := tailConst_pos hp hu
  have ha := load_pos hp hu
  have hδ := sub_pos.mpr hp
  refine ⟨c * L ^ (p-1), c * U ^ (p-1), by positivity, by positivity, ?_⟩
  filter_upwards [hM, eventually_gt_atTop (0:ℝ),
    (D.invPhi_atTop ha).eventually (eventually_ge_atTop u)] with b hb hb₀ hi
  have hm := D.scaleMean_pos ha b
  have hd : D.tail (D.invPhi b) = c * b ^ (-(p-1)) * D.scaleMean b ^ (p-1) := by
    rw [tail_eq hp hu hi, Input.invPhi, Real.div_rpow hb₀.le hm.le, ← neg_sub,
      Real.rpow_neg hm.le, div_inv_eq_mul, ← mul_assoc]
  have he (a : ℝ) (ha : 0 < a) :
      c * a ^ (p-1) * b ^ (-(p*(p-1))) =
        c * b ^ (-(p-1)) * (a * b ^ (-(p-1))) ^ (p-1) := by
    rw [show -(p*(p-1)) = -(p-1) + (-(p-1))*(p-1) by ring,
      Real.rpow_add hb₀, Real.rpow_mul hb₀.le,
      Real.mul_rpow ha.le (Real.rpow_pos_of_pos hb₀ _).le]
    ring
  rw [hd, he L hL, he U hU]
  exact ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hb.1 hδ.le) (by positivity),
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm.le hb.2 hδ.le) (by positivity)⟩

theorem criticalPower_iff (h₂ : p < 2) (r : ℕ) :
    (pareto p u hp hu).input.criticalPower r 0 ≠ ⊤ ↔ 1 < p*(p-1)*r := by
  let D := (pareto p u hp hu).input
  have ha := load_pos hp hu
  rw [D.criticalPower_zero ha]
  exact (critical_bounds hp hu h₂).integral_iff
    (D.rank_tail_continuous.comp (D.invPhi_continuous ha)) (fun _ => D.tail_nn _) r

end MGkQueue.Heavy
