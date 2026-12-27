module

public import MGkQueue

@[expose] public section

/-!
# The critical fluctuation scale

For positive load we invert the increasing map b ↦ b / M(b), where M(b)
is a truncated service moment. The extension to negative b is linear on
that part of the domain. The queueing results use only nonnegative levels.
No second moment is required.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.Input
variable (D : Input)

def scaleMean (b : ℝ) : ℝ :=
  if 0 < b then ∫ s, size s * min (size s / b) 1 ∂D.G else D.load

def invPhi (b : ℝ) : ℝ := b / D.scaleMean b

def phi : ℝ → ℝ := Function.invFun D.invPhi

section Moment

private def truncMark (b s : ℝ) : ℝ :=
  if 0 < b then size s * min (size s / b) 1 else size s

private lemma truncMark_nn (b s : ℝ) : 0 ≤ truncMark b s := by
  unfold truncMark
  split
  · rename_i h
    exact mul_nonneg (size_nn _) (le_min (div_nonneg (size_nn _) h.le) zero_le_one)
  · exact size_nn _

private lemma truncMark_le (b s : ℝ) : truncMark b s ≤ size s := by
  unfold truncMark
  split
  · exact mul_le_of_le_one_right (size_nn _) (min_le_right _ _)
  · exact le_rfl

private lemma truncMark_int (b : ℝ) : Integrable (truncMark b) D.G := by
  refine D.finiteMean.mono' ?_ (.of_forall fun s => ?_)
  · unfold truncMark
    by_cases hb : 0 < b
    · simp only [if_pos hb]
      unfold size
      fun_prop
    · simp only [if_neg hb]
      exact D.finiteMean.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (truncMark_nn _ _)]
    exact truncMark_le _ _

private lemma scaleMean_integral (b : ℝ) :
    D.scaleMean b = ∫ s, truncMark b s ∂D.G := by
  by_cases hb : 0 < b
  · simp only [scaleMean, truncMark, if_pos hb]
  · simp only [scaleMean, truncMark, if_neg hb, load]

lemma scaleMean_int {b : ℝ} (hb : 0 < b) :
    Integrable (fun s => size s * min (size s / b) 1) D.G := by
  have hi := D.truncMark_int b
  unfold truncMark at hi
  simpa only [if_pos hb] using! hi

lemma scaleMean_eq {b : ℝ} (hb : 0 < b) :
    D.scaleMean b = ∫ s, size s * min (size s / b) 1 ∂D.G :=
  if_pos hb

lemma scaleMean_zero : D.scaleMean 0 = D.load := if_neg (lt_irrefl _)

lemma scaleMean_le (b : ℝ) : D.scaleMean b ≤ D.load := by
  rw [D.scaleMean_integral]
  exact integral_mono (D.truncMark_int _) D.finiteMean (truncMark_le b)

lemma scaleMean_anti : Antitone D.scaleMean := by
  intro b c hbc
  by_cases hb : 0 < b
  · have hc := hb.trans_le hbc
    rw [D.scaleMean_eq hb, D.scaleMean_eq hc]
    exact integral_mono (D.scaleMean_int hc) (D.scaleMean_int hb) fun s =>
      mul_le_mul_of_nonneg_left
        (min_le_min (div_le_div_of_nonneg_left (size_nn s) hb hbc) le_rfl) (size_nn s)
  · exact (D.scaleMean_le c).trans (ge_of_eq (if_neg hb))

private lemma truncMark_continuous (s : ℝ) : Continuous (fun b => truncMark b s) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  rcases (size_nn s).eq_or_lt with hs | hs
  · simp only [truncMark, ← hs, zero_mul, ite_self]
    exact continuousAt_const
  by_cases hb : 0 < b
  · have hc : ContinuousAt (fun t : ℝ => size s * min (size s / t) 1) b :=
      continuousAt_const.mul ((continuousAt_const.div continuousAt_id hb.ne').min continuousAt_const)
    apply hc.congr
    filter_upwards [lt_mem_nhds hb] with t ht
    exact (if_pos ht).symm
  · have h : b < size s := lt_of_le_of_lt (le_of_not_gt hb) hs
    have hc : ContinuousAt (fun _ : ℝ => size s) b := continuousAt_const
    apply hc.congr
    filter_upwards [gt_mem_nhds h] with t ht
    unfold truncMark
    split
    · rename_i hp
      rw [min_eq_right ((one_le_div hp).mpr ht.le), mul_one]
    · rfl

private lemma truncMark_limit {l : Filter ℝ} [l.IsCountablyGenerated] (f : ℝ → ℝ)
    (hf : ∀ s, Tendsto (fun b => truncMark b s) l (𝓝 (f s))) :
    Tendsto D.scaleMean l (𝓝 (∫ s, f s ∂D.G)) := by
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := D.G)
    (F := truncMark) (f := f) (l := l) size
    (.of_forall fun b => (D.truncMark_int b).aestronglyMeasurable)
    (.of_forall fun b => .of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (truncMark_nn _ _)]
      exact truncMark_le b s)
    D.finiteMean (.of_forall hf)
  exact ht.congr (fun b => (D.scaleMean_integral b).symm)

lemma scaleMean_continuous : Continuous D.scaleMean := by
  apply continuous_iff_continuousAt.mpr
  intro b
  change Tendsto D.scaleMean (𝓝 b) (𝓝 (D.scaleMean b))
  rw [D.scaleMean_integral b]
  exact D.truncMark_limit (truncMark b) (fun s => (truncMark_continuous s).continuousAt)

lemma scaleMean_limit : Tendsto D.scaleMean atTop (𝓝 0) := by
  have hl (s : ℝ) : Tendsto (fun b => truncMark b s) atTop (𝓝 0) := by
    have ht := (((tendsto_const_nhds (x := size s)).div_atTop
      (tendsto_id (α := ℝ) (x := atTop))).min (tendsto_const_nhds (x := (1 : ℝ)))).const_mul (size s)
    rw [min_eq_left zero_le_one, mul_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    exact (if_pos hb).symm
  simpa only [integral_zero] using! D.truncMark_limit (fun _ => 0) hl

end Moment

lemma invPhi_zero : D.invPhi 0 = 0 := zero_div _

variable (ha : 0 < D.load)
include ha

lemma scaleMean_pos (b : ℝ) : 0 < D.scaleMean b := by
  by_cases hb : 0 < b
  · rw [D.scaleMean_eq hb, integral_pos_iff_support_of_nonneg
      (fun s => mul_nonneg (size_nn _) (le_min (div_nonneg (size_nn _) hb.le) zero_le_one))
      (D.scaleMean_int hb)]
    have ht := (integral_pos_iff_support_of_nonneg size_nn D.finiteMean).mp ha
    apply ht.trans_le
    apply measure_mono
    intro s hs
    have hs' := lt_of_le_of_ne (size_nn s) (Ne.symm (show size s ≠ 0 from hs))
    exact (mul_pos hs' (lt_min (div_pos hs' hb) zero_lt_one)).ne'
  · rw [scaleMean, if_neg hb]
    exact ha

lemma invPhi_continuous : Continuous D.invPhi :=
  continuous_id.div D.scaleMean_continuous (fun b => (D.scaleMean_pos ha b).ne')

lemma invPhi_strictMono : StrictMono D.invPhi := by
  intro b c h
  by_cases hc : 0 < c
  · exact div_lt_div₀ h (D.scaleMean_anti h.le) hc.le (D.scaleMean_pos ha c)
  · have hb := not_lt.mpr (h.le.trans (le_of_not_gt hc))
    simp only [invPhi, scaleMean, if_neg hb, if_neg hc]
    exact div_lt_div_of_pos_right h ha

lemma invPhi_surjective : Function.Surjective D.invPhi := by
  intro z
  rcases le_total z 0 with hz | hz
  · have hn := mul_nonpos_of_nonpos_of_nonneg hz ha.le
    refine ⟨z * D.load, ?_⟩
    rw [invPhi, scaleMean, if_neg (not_lt.mpr hn), mul_div_cancel_right₀ _ ha.ne']
  · have hh : z ≤ D.invPhi (z * D.load) :=
      (le_div_iff₀ (D.scaleMean_pos ha _)).mpr (mul_le_mul_of_nonneg_left (D.scaleMean_le _) hz)
    obtain ⟨b, _, hb⟩ := intermediate_value_Icc (mul_nonneg hz ha.le)
      (D.invPhi_continuous ha).continuousOn
      (show z ∈ Icc (D.invPhi 0) (D.invPhi (z * D.load)) from ⟨D.invPhi_zero.le.trans hz, hh⟩)
    exact ⟨b, hb⟩

lemma phi_invPhi (b : ℝ) : D.phi (D.invPhi b) = b :=
  Function.leftInverse_invFun (D.invPhi_strictMono ha).injective b

lemma invPhi_phi (z : ℝ) : D.invPhi (D.phi z) = z :=
  Function.rightInverse_invFun (D.invPhi_surjective ha) z

lemma phi_strictMono : StrictMono D.phi := by
  intro x y h
  rw [← (D.invPhi_strictMono ha).lt_iff_lt, D.invPhi_phi ha, D.invPhi_phi ha]
  exact h

lemma phi_zero : D.phi 0 = 0 := by
  simpa only [D.invPhi_zero] using! D.phi_invPhi ha 0

lemma phi_pos {z : ℝ} (hz : 0 < z) : 0 < D.phi z :=
  (D.phi_zero ha).symm.trans_lt (D.phi_strictMono ha hz)

lemma phi_nn {z : ℝ} (hz : 0 ≤ z) : 0 ≤ D.phi z :=
  (D.phi_zero ha).ge.trans ((D.phi_strictMono ha).monotone hz)

lemma phi_continuous : Continuous D.phi :=
  (StrictMono.orderIsoOfSurjective D.phi (D.phi_strictMono ha)
    (fun b => ⟨D.invPhi b, D.phi_invPhi ha b⟩)).continuous

lemma phi_atTop : Tendsto D.phi atTop atTop :=
  (D.phi_strictMono ha).monotone.tendsto_atTop_atTop fun b =>
    ⟨D.invPhi b, (D.phi_invPhi ha b).ge⟩

lemma invPhi_atTop : Tendsto D.invPhi atTop atTop :=
  (D.invPhi_strictMono ha).monotone.tendsto_atTop_atTop fun z =>
    ⟨D.phi z, (D.invPhi_phi ha z).ge⟩

/-- Fixed point characterization of the inverse. -/
lemma phi_eq (z : ℝ) : D.phi z = z * D.scaleMean (D.phi z) :=
  (div_eq_iff (D.scaleMean_pos ha _).ne').mp (D.invPhi_phi ha z)

lemma phi_le {z : ℝ} (hz : 0 ≤ z) : D.phi z ≤ D.load * z := by
  rw [D.phi_eq ha z, mul_comm D.load]
  exact mul_le_mul_of_nonneg_left (D.scaleMean_le _) hz

lemma phi_div {z : ℝ} (hz : 0 < z) : D.phi z / z = D.scaleMean (D.phi z) := by
  rw [div_eq_iff hz.ne', mul_comm, ← D.phi_eq ha]

lemma phi_div_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    D.phi y / y ≤ D.phi x / x := by
  rw [D.phi_div ha (hx.trans_le hxy), D.phi_div ha hx]
  exact D.scaleMean_anti ((D.phi_strictMono ha).monotone hxy)

lemma div_phi_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    x / D.phi x ≤ y / D.phi y := by
  have hy := hx.trans_le hxy
  rw [← inv_div, ← inv_div (D.phi y),
    inv_le_inv₀ (div_pos (D.phi_pos ha hx) hx) (div_pos (D.phi_pos ha hy) hy)]
  exact D.phi_div_anti ha hx hxy

lemma phi_div_limit : Tendsto (fun z => D.phi z / z) atTop (𝓝 0) := by
  apply (D.scaleMean_limit.comp (D.phi_atTop ha)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  exact (D.phi_div ha hz).symm

lemma phi_sub_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    D.phi y - D.phi x ≤ (y-x) * (D.phi x / x) := by
  have h := (div_le_iff₀ (hx.trans_le hxy)).mp (D.phi_div_anti ha hx hxy)
  rw [sub_mul, mul_div_cancel₀ _ hx.ne', mul_comm y]
  exact sub_le_sub h le_rfl

lemma phi_double {z : ℝ} (hz : 0 ≤ z) : D.phi (2*z) ≤ 2*D.phi z := by
  rcases hz.eq_or_lt with he|hp
  · rw [← he, mul_zero, D.phi_zero ha, mul_zero]
  have h := D.phi_sub_le ha hp (show z ≤ 2*z by linarith)
  rw [show 2*z-z = z by ring, mul_div_cancel₀ _ hp.ne'] at h
  linarith

lemma phi_mul_bound (ha' : 1 ≤ D.load) {z : ℝ} (hz : 0 ≤ z) :
    z * D.scaleMean z ≤ D.load * D.phi z := by
  rcases le_total (D.phi z) z with h|h
  · refine (mul_le_mul_of_nonneg_left (D.scaleMean_anti h) hz).trans ?_
    rw [← D.phi_eq ha]
    exact le_mul_of_one_le_left (D.phi_nn ha hz) ha'
  · rw [mul_comm z]
    exact mul_le_mul (D.scaleMean_le _) h hz ha.le

lemma invPhi_pos {b : ℝ} (hb : 0 < b) : 0 < D.invPhi b :=
  div_pos hb (D.scaleMean_pos ha b)

lemma invPhi_nn {b : ℝ} (hb : 0 ≤ b) : 0 ≤ D.invPhi b :=
  div_nonneg hb (D.scaleMean_pos ha b).le

lemma invPhi_half {b : ℝ} (hb : 0 ≤ b) : D.invPhi (b / 2) ≤ D.invPhi b / 2 := by
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  rw [invPhi, div_mul_eq_mul_div, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact div_le_div_of_nonneg_left hb (D.scaleMean_pos ha b)
    (D.scaleMean_anti (by linarith))

lemma phi_linear {z : ℝ} (hz : z ≤ 0) : D.phi z = z * D.load := by
  have hn := ((D.phi_strictMono ha).monotone hz).trans (D.phi_zero ha).le
  rw [D.phi_eq ha, scaleMean, if_neg (not_lt.mpr hn)]

lemma phi_growth {x y : ℝ} (hxy : x ≤ y) :
    D.phi y - D.phi x ≤ D.load * (y - x) := by
  rcases le_or_gt x 0 with hx|hx
  · have hy' : D.phi y ≤ D.load * y := by
      rcases le_or_gt y 0 with hy|hy
      · rw [D.phi_linear ha hy, mul_comm]
      · exact D.phi_le ha hy.le
    rw [D.phi_linear ha hx, mul_comm x, mul_sub]
    exact sub_le_sub hy' le_rfl
  · refine (D.phi_sub_le ha hx hxy).trans ?_
    rw [mul_comm D.load, D.phi_div ha hx]
    exact mul_le_mul_of_nonneg_left (D.scaleMean_le _) (sub_nonneg.mpr hxy)

lemma phi_lipschitz : LipschitzWith ⟨D.load, D.load_nn⟩ D.phi := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  simp only [Real.dist_eq]
  change |D.phi x - D.phi y| ≤ D.load * |x-y|
  rcases le_total x y with h|h
  · rw [abs_sub_comm x y, abs_sub_comm (D.phi x) (D.phi y),
      abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg
        (sub_nonneg.mpr ((D.phi_strictMono ha).monotone h))]
    exact D.phi_growth ha h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr ((D.phi_strictMono ha).monotone h))]
    exact D.phi_growth ha h

/-- At every differentiability point in the positive half-line, the slope
is nonnegative and at most φ(z) / z. -/
lemma phi_deriv {z : ℝ} (hz : 0 < z) (hd : DifferentiableAt ℝ D.phi z) :
    0 ≤ deriv D.phi z ∧ z * deriv D.phi z ≤ D.phi z := by
  refine ⟨(D.phi_strictMono ha).monotone.deriv_nonneg, ?_⟩
  have h : AntitoneOn (fun t => D.phi t / t) (Ioi 0) :=
    fun _ hx _ _ hxy => D.phi_div_anti ha hx hxy
  have hp := h.derivWithin_nonpos (x := z)
  have he := (hd.hasDerivAt.div (hasDerivAt_id' z) hz.ne').deriv
  rw [derivWithin_of_isOpen isOpen_Ioi hz] at hp
  change deriv (D.phi / (fun x => x)) z ≤ 0 at hp
  rw [he] at hp
  have hp' := (div_le_iff₀ (sq_pos_of_pos hz)).mp hp
  linarith

end MGkQueue.Input
