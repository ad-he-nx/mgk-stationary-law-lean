module

public import ScaleArea
public import RankUpper
public import HistoryRate

@[expose] public section

/-!
# Upper estimates from the shifted critical comparison

The service integral is in the inverse coordinate b = φ(x). Its shifted
version is bounded by an interval of length 2 φ(H/2) and the tail of
the same input integral. For the wait term, the decreasing ratio φ(t)/t
allows a change of scale above any positive cutoff T.

We absorb the resulting small multiple of the finite-history mean before
passing to stationarity. This avoids any integrability assumption about
the stationary wait.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue

private lemma scale_Ioi {f : ℝ → ℝ≥0∞} (hf : Measurable f) {c : ℝ} (hc : 0 < c)
    (H : ℝ) :
    (∫⁻ x in Ioi H, f (c*x)) = ENNReal.ofReal c⁻¹ * ∫⁻ t in Ioi (c*H), f t := by
  have he : (fun x => c*x) ⁻¹' Ioi (c*H) = Ioi H := by
    ext x
    simp only [mem_preimage, mem_Ioi, mul_lt_mul_iff_right₀ hc]
  have h := setLIntegral_map (μ := volume) (s := Ioi (c*H))
    (g := fun x => c*x) measurableSet_Ioi hf (measurable_const.mul measurable_id)
  rw [he, Real.map_volume_mul_left hc.ne', abs_of_pos (inv_pos.mpr hc),
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul] at h
  exact h.symm

private lemma split_Ioi_zero {f : ℝ → ℝ≥0∞} {A : ℝ} (hA : 0 ≤ A) :
    (∫⁻ x in Ioi (0 : ℝ), f x) =
      (∫⁻ x in Ioc (0 : ℝ) A, f x) + ∫⁻ x in Ioi A, f x := by
  rw [← Ioc_union_Ioi_eq_Ioi hA, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]

private lemma level_const_bound {f : ℝ → ℝ≥0∞} {A : ℝ} {B : ℝ≥0∞}
    (h : ∀ b : ℝ, 0 < b → f b ≤ B) :
    (∫⁻ b in Ioc (0 : ℝ) A, f b) ≤ ENNReal.ofReal A * B := by
  refine (setLIntegral_mono' (g := fun _ => B) measurableSet_Ioc fun x hx => h x hx.1).trans ?_
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]

namespace Input
variable (D : Input)

def criticalService (r : ℕ) (H : ℝ) : ℝ≥0∞ :=
  2 * (ENNReal.ofReal (D.phi (H/2)) * ENNReal.ofReal (D.tail (H/2)^r) +
    D.criticalPower r (H/2))

lemma criticalService_zero (ha : 0 < D.load) (r : ℕ) :
    D.criticalService r 0 = 2 * D.criticalPower r 0 := by
  simp only [criticalService, zero_div, D.phi_zero ha, ENNReal.ofReal_zero, zero_mul, zero_add]

lemma critical_service_bound (ha : 0 < D.load) (r : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    (∫⁻ b in Ioi (0 : ℝ), ENNReal.ofReal (D.tail ((H + D.invPhi b)/2)^r)) ≤
      D.criticalService r H := by
  let A := D.phi (H/2)
  have hA : 0 ≤ A := D.phi_nn ha (by positivity)
  rw [split_Ioi_zero (show 0 ≤ 2*A by positivity), criticalService, mul_add, ← mul_assoc]
  apply add_le_add
  · rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply level_const_bound
    intro b hb
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (D.rank_tail_nn _)
      (D.rank_tail_anti (by linarith [D.invPhi_pos ha hb])) r)
  · let f := fun t => ENNReal.ofReal (D.tail (D.invPhi t) ^ r)
    have hm : Measurable f :=
      ((D.rank_tail_continuous.comp (D.invPhi_continuous ha)).measurable.pow_const r).ennreal_ofReal
    have hc : (0 : ℝ) < 1 / 2 := by norm_num
    have he := scale_Ioi hm hc (2*A)
    rw [show (1 : ℝ)/2 * (2*A) = A by ring, show ENNReal.ofReal ((1 : ℝ)/2)⁻¹ = 2 by norm_num]
      at he
    refine le_trans ?_ he.le
    refine setLIntegral_mono' measurableSet_Ioi fun b hb => ?_
    have hb' : 0 ≤ b := (show 0 ≤ 2*A by positivity).trans (le_of_lt hb)
    have h : D.invPhi ((1:ℝ)/2 * b) ≤ (H + D.invPhi b)/2 := by
      rw [show (1:ℝ)/2 * b = b/2 by ring]
      linarith only [D.invPhi_half ha hb', hH]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (D.rank_tail_nn _)
      (D.rank_tail_anti h) r)

end Input

namespace Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X) (D : Input)

lemma critical_wait_bound (ha : 0 < D.load) (μ : Measure X) [IsFiniteMeasure μ]
    {H T : ℝ} (hH : 0 ≤ H) (hT : 0 < T) :
    (∫⁻ b in Ioi (0 : ℝ), ENNReal.ofReal (M.rankAt μ 0 ((H + D.invPhi b)/2))) ≤
      ENNReal.ofReal (D.phi T) * ENNReal.ofReal (M.rankAt μ 0 (H/2)) +
      ENNReal.ofReal (2 * (D.phi T/T)) * M.meanWait μ := by
  have hp := D.phi_pos ha hT
  rw [split_Ioi_zero hp.le]
  apply add_le_add
  · refine level_const_bound fun b hb => ?_
    exact ENNReal.ofReal_le_ofReal (M.rankAt_anti μ 0
      (by linarith only [D.invPhi_pos ha hb]))
  · let c := T/(2 * D.phi T)
    have hc : 0 < c := by unfold c; positivity
    let f := fun t => ENNReal.ofReal (M.rankAt μ 0 t)
    have hm : Measurable f := (M.rankAt_anti μ 0).measurable.ennreal_ofReal
    have he := scale_Ioi hm hc 0
    rw [mul_zero, show c⁻¹ = 2 * (D.phi T/T) by unfold c; rw [inv_div, mul_div_assoc]] at he
    rw [← M.rankRemainder_wait]
    refine le_trans ?_ he.le
    refine le_trans ?_ (lintegral_mono_set (Ioi_subset_Ioi hp.le))
    refine setLIntegral_mono' measurableSet_Ioi fun b hb => ?_
    have ht := (D.invPhi_strictMono ha) (show D.phi T < b from hb)
    rw [D.invPhi_phi ha] at ht
    have h := D.div_phi_mono ha hT ht.le
    rw [D.phi_invPhi ha] at h
    have hx : c * b ≤ (H + D.invPhi b) / 2 := by
      have hb' := hp.trans (show D.phi T < b from hb)
      have hh := (div_le_iff₀ hp).mp h
      rw [div_mul_eq_mul_div, le_div_iff₀ hb'] at hh
      unfold c
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hh, mul_nonneg hH hp.le]
    exact ENNReal.ofReal_le_ofReal (M.rankAt_anti μ 0 hx)


/-- The pointwise estimate for a finite workload history, at half scale. -/
lemma critical_point (i : Fin (k+1)) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (M.rankAt (M.law D n) i.val x) ≤
      ENNReal.ofReal (D.tail (x/2)^(k+1-i.val)) +
      ENNReal.ofReal (D.rankCoeff (k+1-i.val) (1/2) 0) *
        ENNReal.ofReal (M.rankAt (M.law D n) 0 (x/2)) := by
  have h : 0 ≤ x/2 := by positivity
  have hu := M.rank_single_iterate (M.law D n) (D.rank_tail_nn (x/2))
    (fun j => M.rank_bound D j h h n)
    (r := k+1-i.val) (m := i.val) (Nat.add_sub_of_le i.isLt.le)
  rw [add_halves, mul_right_comm D.load] at hu
  have hc := D.rankCoeff_anti (k+1-i.val) (show (1:ℝ)/2 < 1 by norm_num) hx
  unfold Input.rankCoeff at hc
  rw [show (1-(1:ℝ)/2)*x = x/2 by ring] at hc
  rw [← ENNReal.ofReal_mul (D.rankCoeff_nn _ _ _),
    ← ENNReal.ofReal_add (pow_nonneg (D.rank_tail_nn _) _)
      (mul_nonneg (D.rankCoeff_nn _ _ _) (M.rankAt_nn _ _ _))]
  exact ENNReal.ofReal_le_ofReal (hu.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hc (M.rankAt_nn _ _ _))))

/-- Bound the shifted critical-scale moment using the service law, a
bounded wait tail, and the unshifted finite-history mean. -/
theorem critical_rank_bound (ha : 0 < D.load) (i : Fin (k+1)) (n : ℕ)
    {H T : ℝ} (hH : 0 ≤ H) (hT : 0 < T) :
    M.rankPhi D (M.law D n) i H ≤ D.criticalService (k+1-i.val) H +
      ENNReal.ofReal (D.rankCoeff (k+1-i.val) (1/2) 0) *
      (ENNReal.ofReal (D.phi T) * ENNReal.ofReal (M.rankAt (M.law D n) 0 (H/2)) +
      ENNReal.ofReal (2 * (D.phi T/T)) * M.meanWait (M.law D n)) := by
  let r := k+1-i.val
  let F := fun b => ENNReal.ofReal (D.tail ((H + D.invPhi b)/2)^r)
  let G := fun b => ENNReal.ofReal (M.rankAt (M.law D n) 0 ((H + D.invPhi b)/2))
  let c := ENNReal.ofReal (D.rankCoeff r (1/2) 0)
  have hm : Measurable F := (D.rank_tail_continuous.measurable.comp
    ((measurable_const.add (D.invPhi_continuous ha).measurable).div_const 2)
    |>.pow_const r).ennreal_ofReal
  rw [M.rankPhi_eq D ha]
  refine le_trans (b := ∫⁻ b in Ioi (0 : ℝ), F b + c * G b) ?_ ?_
  · refine setLIntegral_mono' measurableSet_Ioi fun b hb => ?_
    exact M.critical_point D i n (add_nonneg hH (D.invPhi_nn ha (le_of_lt hb)))
  · rw [lintegral_add_left hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact add_le_add (D.critical_service_bound ha r hH)
      (mul_le_mul_right (M.critical_wait_bound D ha _ hH hT) c)

lemma finite_history_mean (n : ℕ) : M.meanWait (M.law D n) ≠ ⊤ := by
  have h : Integrable M.W (M.law D n) := by
    have hv (v : X) : excess 0 ((M.work v).val 0) = M.W v := by
      rw [excess, sub_zero, max_eq_left ((M.work v).2.2 _)]
      rfl
    simpa only [hv] using! M.coord_excess_int D 0 (H := 0) le_rfl n
  rw [meanWait, ← ofReal_integral_eq_lintegral_ofReal h (.of_forall M.W_nn)]
  exact ENNReal.ofReal_ne_top

end Model

section Absorb

/-- Absorb at a finite history where the mean is known to be finite. -/
private lemma absorb_half {x a : ℝ≥0∞} (hx : x ≠ ⊤)
    (h : x ≤ a + ENNReal.ofReal ((1:ℝ)/2) * x) : x ≤ 2 * a := by
  let c := ENNReal.ofReal ((1:ℝ)/2)
  have he : c+c = 1 := by
    unfold c
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), add_halves, ENNReal.ofReal_one]
  have he' : c*x+c*x = x := by rw [← add_mul, he, one_mul]
  have hh : c*x ≤ a :=
    (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx)).mp
      (he'.le.trans h)
  rw [← he', two_mul]
  exact add_le_add hh hh

namespace Input
variable (D : Input)

/-- Coefficient of the finite-history mean in the critical estimate. -/
def criticalSlope (r : ℕ) (Λ T : ℝ) :=
  Λ * (D.rankCoeff r (1/2) 0 * (2 * (D.phi T/T)))

/-- A bound for the mean, valid at every finite history length and at
stationarity once the slope is at most 1/2. -/
def criticalBound (r : ℕ) (Λ T : ℝ) :=
  2 * (ENNReal.ofReal Λ * (2 * D.criticalPower r 0 +
    ENNReal.ofReal (D.rankCoeff r (1/2) 0) * ENNReal.ofReal (D.phi T)))

lemma criticalSlope_limit (ha : 0 < D.load) (r : ℕ) (Λ : ℝ) :
    Tendsto (D.criticalSlope r Λ) atTop (𝓝 0) := by
  simpa only [mul_zero] using! (((D.phi_div_limit ha).const_mul 2).const_mul
    (D.rankCoeff r (1/2) 0)).const_mul Λ

lemma criticalSlope_exists (ha : 0 < D.load) (r : ℕ) (Λ : ℝ) :
    ∃ T : ℝ, 0 < T ∧ D.criticalSlope r Λ T < 1 / 2 :=
  ((eventually_gt_atTop (0 : ℝ)).and ((D.criticalSlope_limit ha r Λ).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))).exists

lemma criticalBound_finite {r : ℕ} (hI : D.criticalPower r 0 ≠ ⊤) (Λ T : ℝ) :
    D.criticalBound r Λ T ≠ ⊤ := by
  have ht : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  exact ENNReal.mul_ne_top ht (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ht hI,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩))

end Input

namespace Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X) (D : Input)

theorem critical_finite_bound (ha : 0 < D.load) (i : Fin (k+1))
    {Λ : ℝ} (hΛ : 0 < Λ) (hshift : M.shiftedComparison D i Λ)
    {T : ℝ} (hT : 0 < T) (hc : D.criticalSlope (k+1-i.val) Λ T ≤ 1 / 2) (n : ℕ) :
    M.meanWait (M.law D n) ≤ D.criticalBound (k+1-i.val) Λ T := by
  apply absorb_half (M.finite_history_mean D n)
  have hw := (hshift n 0 le_rfl).trans
    (mul_le_mul_right (M.critical_rank_bound D ha i n le_rfl hT) (ENNReal.ofReal Λ))
  have he (v : X) : excess 0 (M.W v) = M.W v := by
    rw [excess, sub_zero, max_eq_left (M.W_nn v)]
  simp_rw [he] at hw
  rw [D.criticalService_zero ha, zero_div] at hw
  have hr : ENNReal.ofReal (D.phi T) * ENNReal.ofReal (M.rankAt (M.law D n) 0 0)
      ≤ ENNReal.ofReal (D.phi T) :=
    mul_le_of_le_one_right (zero_le) (by
      simpa only [ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (M.rankAt_le (M.law D n) 0 0))
  have hr' := hw.trans (mul_le_mul_right (add_le_add le_rfl
    (mul_le_mul_right (add_le_add hr le_rfl) _)) _)
  have hcoeff := ENNReal.ofReal_le_ofReal hc
  rw [Input.criticalSlope, ENNReal.ofReal_mul hΛ.le,
    ENNReal.ofReal_mul (D.rankCoeff_nn _ _ _)] at hcoeff
  refine hr'.trans ?_
  rw [mul_add (ENNReal.ofReal (D.rankCoeff _ _ _)), ← add_assoc,
    mul_add (ENNReal.ofReal Λ), ← mul_assoc (ENNReal.ofReal (D.rankCoeff _ _ _))
      (ENNReal.ofReal (2 * _)), ← mul_assoc (ENNReal.ofReal Λ)
      (ENNReal.ofReal (D.rankCoeff _ _ _) * _)]
  exact add_le_add le_rfl (mul_le_mul_left hcoeff _)

variable [MeasurableSingletonClass X]

/-- Pass a uniform bound to stationarity by domination of the original
partial series. This step works for every nonnegative reward. -/
lemma stationary_bound_of_law (hs : D.load < capacity k) (g : X → ℝ≥0∞) {B : ℝ≥0∞}
    (hb : ∀ n, (∫⁻ v, g v ∂M.law D n) ≤ B) :
    (∫⁻ v, g v ∂M.stationary D) ≤ B :=
  le_of_tendsto' (M.reward_limit D hs g) fun n =>
    (lintegral_mono' (M.nu_le_law D hs n) le_rfl).trans (hb n)

theorem critical_stationary_bound (hs : D.load < capacity k) (ha : 0 < D.load)
    (i : Fin (k+1)) {Λ : ℝ} (hΛ : 0 < Λ) (hshift : M.shiftedComparison D i Λ)
    {T : ℝ} (hT : 0 < T) (hc : D.criticalSlope (k+1-i.val) Λ T ≤ 1 / 2) :
    M.meanWait (M.stationary D) ≤ D.criticalBound (k+1-i.val) Λ T :=
  M.stationary_bound_of_law D hs (fun v => ENNReal.ofReal (M.W v))
    (M.critical_finite_bound D ha i hΛ hshift hT hc)

/-- The integer-load sufficiency implication from the shifted comparison. -/
theorem critical_sufficiency (hs : D.load < capacity k) (i : Fin (k+1))
    (hi : 0 < i.val) (ha : D.load = (i.val : ℝ)) {Λ : ℝ} (hΛ : 0 < Λ)
    (hshift : M.shiftedComparison D i Λ)
    (hI : D.criticalPower (k+1-i.val) 0 ≠ ⊤) :
    M.meanWait (M.stationary D) ≠ ⊤ := by
  have hp : 0 < D.load := by rw [ha]; exact Nat.cast_pos.mpr hi
  obtain ⟨T, hT, hc⟩ := D.criticalSlope_exists hp (k+1-i.val) Λ
  exact ne_top_of_le_ne_top (D.criticalBound_finite hI Λ T)
    (M.critical_stationary_bound D hs hp i hΛ hshift hT hc.le)

end Model
end Absorb

section Remainder
namespace Input
variable (D : Input)

/-- Bound for the mean excess at H. Here B is any simultaneous bound on
the finite-history means, such as criticalBound. -/
def criticalUpper (r : ℕ) (Λ : ℝ) (B : ℝ≥0∞) (H : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal Λ * (D.criticalService r H +
    ENNReal.ofReal (D.rankCoeff r (1/2) 0) *
      (ENNReal.ofReal (4 * (D.phi H / H)) * B))

/-- The boundary term is controlled by integrating on the preceding half
interval in the inverse coordinate. -/
lemma critical_boundary (ha : 0 < D.load) (r : ℕ) (x : ℝ) :
    ENNReal.ofReal (D.phi x) * ENNReal.ofReal (D.tail x ^ r) ≤
      2 * D.criticalPower r (D.invPhi (D.phi x / 2)) := by
  have hb : (∫⁻ _b in Ioc (D.phi x / 2) (D.phi x), ENNReal.ofReal (D.tail x ^ r)) ≤
      D.criticalPower r (D.invPhi (D.phi x / 2)) := by
    rw [criticalPower, D.phi_invPhi ha]
    refine le_trans ?_ (lintegral_mono_set (show Ioc (D.phi x/2) (D.phi x) ⊆ Ioi (D.phi x/2) from Ioc_subset_Ioi_self))
    refine setLIntegral_mono' measurableSet_Ioc fun b h => ?_
    have ht := (D.invPhi_strictMono ha).monotone h.2
    rw [D.invPhi_phi ha] at ht
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (D.rank_tail_nn x)
      (D.rank_tail_anti ht) r)
  rw [setLIntegral_const, Real.volume_Ioc,
    show D.phi x - D.phi x / 2 = D.phi x / 2 by ring, mul_comm] at hb
  refine le_trans ?_ (mul_le_mul_right hb 2)
  rw [← mul_assoc, ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

lemma criticalService_vanish (ha : 0 < D.load) {r : ℕ} (hI : D.criticalPower r 0 ≠ ⊤) :
    Tendsto (D.criticalService r) atTop (𝓝 0) := by
  have ht := D.criticalPower_vanish ha hI
  have ht' := (tendsto_id (x := (atTop : Filter ℝ))).atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have h₁ : Tendsto (fun H : ℝ => D.criticalPower r (H/2)) atTop (𝓝 0) :=
    ht.comp ht'
  have h₂ : Tendsto (fun H : ℝ => D.criticalPower r (D.invPhi (D.phi (H/2)/2)))
      atTop (𝓝 0) :=
    ht.comp ((D.invPhi_atTop ha).comp (ht'.comp ((D.phi_atTop ha).comp ht')))
  have h₃ : Tendsto (fun H : ℝ => ENNReal.ofReal (D.phi (H/2)) *
      ENNReal.ofReal (D.tail (H/2) ^ r)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := 2) h₂ (.inr (by norm_num))
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (.of_forall fun _ => zero_le) ?_
    exact .of_forall fun H => D.critical_boundary ha r (H/2)
  simpa only [add_zero, mul_zero] using!
    ENNReal.Tendsto.const_mul (a := 2) (h₃.add h₁) (.inr (by norm_num))

theorem criticalUpper_vanish (ha : 0 < D.load) {r : ℕ} (hI : D.criticalPower r 0 ≠ ⊤)
    (Λ : ℝ) {B : ℝ≥0∞} (hB : B ≠ ⊤) :
    Tendsto (D.criticalUpper r Λ B) atTop (𝓝 0) := by
  have ht := ENNReal.tendsto_ofReal ((D.phi_div_limit ha).const_mul 4)
  rw [mul_zero, ENNReal.ofReal_zero] at ht
  have hh := ENNReal.Tendsto.mul_const ht (.inr hB)
  have hg := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (D.rankCoeff r (1/2) 0))
    hh (.inr ENNReal.ofReal_ne_top)
  simpa only [zero_mul, mul_zero, add_zero] using!
    ENNReal.Tendsto.const_mul (a := ENNReal.ofReal Λ)
      ((D.criticalService_vanish ha hI).add hg) (.inr ENNReal.ofReal_ne_top)

end Input

namespace Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X) (D : Input)

lemma critical_markov (ha : 0 < D.load) (μ : Measure X) [IsFiniteMeasure μ]
    {H : ℝ} (hH : 0 < H) :
    ENNReal.ofReal (D.phi H) * ENNReal.ofReal (M.rankAt μ 0 (H/2)) ≤
      ENNReal.ofReal (2 * (D.phi H/H)) * M.meanWait μ := by
  have hm := mul_meas_ge_le_lintegral (μ := μ) M.W_meas.ennreal_ofReal (ENNReal.ofReal (H/2))
  have hsub : {v | H/2 < M.W v} ⊆ {v | ENNReal.ofReal (H/2) ≤ ENNReal.ofReal (M.W v)} :=
    fun _ h => ENNReal.ofReal_le_ofReal (le_of_lt h)
  have hb := (mul_le_mul_right (measure_mono (μ := μ) hsub) (ENNReal.ofReal (H/2))).trans hm
  rw [M.rankAt_wait, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine le_trans ?_ (mul_le_mul_right hb _)
  have hp := D.phi_pos ha hH
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (D.phi H / H)),
    show 2 * (D.phi H/H) * (H/2) = D.phi H by field_simp]

theorem critical_finite_remainder (ha : 0 < D.load) (i : Fin (k+1))
    (Λ : ℝ) (hshift : M.shiftedComparison D i Λ) {B : ℝ≥0∞} (n : ℕ)
    (hB : M.meanWait (M.law D n) ≤ B) {H : ℝ} (hH : 0 < H) :
    (∫⁻ v, ENNReal.ofReal (excess H (M.W v)) ∂M.law D n) ≤
      D.criticalUpper (k+1-i.val) Λ B H := by
  refine (hshift n H hH.le).trans (mul_le_mul_right
    ((M.critical_rank_bound D ha i n hH.le hH).trans ?_) _)
  apply add_le_add le_rfl
  apply mul_le_mul_right
  refine (add_le_add (M.critical_markov D ha _ hH) le_rfl).trans ?_
  have hp := D.phi_pos ha hH
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity : 0 ≤ 2 * (D.phi H/H))
      (by positivity),
    show 2 * (D.phi H/H) + 2 * (D.phi H/H) = 4 * (D.phi H/H) by ring]
  exact mul_le_mul_right hB _

/-- Explicit remainder for the stationary mean, with a bound depending only
on the service law, the rank, the comparison constant and the cutoff. -/
theorem critical_remainder [MeasurableSingletonClass X] (hs : D.load < capacity k)
    (ha : 0 < D.load) (i : Fin (k+1)) {Λ : ℝ} (hΛ : 0 < Λ)
    (hshift : M.shiftedComparison D i Λ)
    {T : ℝ} (hT : 0 < T) (hc : D.criticalSlope (k+1-i.val) Λ T ≤ 1 / 2)
    {H : ℝ} (hH : 0 < H) :
    M.rankRemainder (M.stationary D) 0 H ≤
      D.criticalUpper (k+1-i.val) Λ (D.criticalBound (k+1-i.val) Λ T) H := by
  haveI := M.stationary_prob D hs
  have he : M.rankRemainder (M.stationary D) 0 H =
      ∫⁻ v, ENNReal.ofReal (excess H (M.W v)) ∂M.stationary D :=
    M.rankRemainder_excess _ 0 H
  rw [he]
  exact M.stationary_bound_of_law D hs (fun v => ENNReal.ofReal (excess H (M.W v)))
    fun n => M.critical_finite_remainder D ha i Λ hshift n
      (M.critical_finite_bound D ha i hΛ hshift hT hc n) hH

end Model
end Remainder
end MGkQueue
