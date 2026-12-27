module

public import PrefixDecision

@[expose] public section

/-!
# Changing the load without changing a prescribed service CDF prefix

A reference law with unbounded support has some probability beyond every
finite observation. Replacing just that probability by one atom can set
the load to any larger value. Its probability can be made arbitrarily
small, even when controlling all measurable service events at once.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace MGkQueue.Information

/-- Uniform error on probabilities of all measurable service events. -/
def ServiceClose (A B : Data) (δ : ℝ) : Prop :=
  ∀ E : Set ℝ, MeasurableSet E → |B.G.real E - A.G.real E| < δ

lemma ServiceClose.cdf {A B : Data} {δ : ℝ} (h : ServiceClose A B δ) (x : ℝ) :
    |ProbabilityTheory.cdf B.G x - ProbabilityTheory.cdf A.G x| < δ := by
  rw [cdf_eq_real,cdf_eq_real]
  exact h _ measurableSet_Iic

private def raiseAtom (T z : ℝ) : ℝ → ℝ :=
  (Iic T).piecewise (fun s => s) (fun _ => z)

private lemma raiseAtom_meas (T z : ℝ) : Measurable (raiseAtom T z) :=
  Measurable.piecewise measurableSet_Iic measurable_id measurable_const

private lemma raiseAtom_of_le {T z s : ℝ} (hs : s ≤ T) : raiseAtom T z s = s :=
  by simp [raiseAtom,Set.piecewise,hs]

private lemma raiseAtom_of_lt {T z s : ℝ} (hs : T < s) : raiseAtom T z s = z :=
  by simp [raiseAtom,Set.piecewise,not_le.mpr hs]

variable (A : Data) {T z : ℝ}

private def raised (hT : 0 ≤ T) (hz : T < z) : Data where
  rate := A.rate
  positive := A.positive
  G := A.G.map (raiseAtom T z)
  prob := (Measure.isProbabilityMeasure_map_iff (raiseAtom_meas T z).aemeasurable).mpr inferInstance
  nonnegative := by
    refine (ae_map_iff (raiseAtom_meas T z).aemeasurable measurableSet_Ici).mpr ?_
    filter_upwards [A.nonnegative] with s hs
    rcases le_or_gt s T with h|h
    · rwa [raiseAtom_of_le h]
    · rw [raiseAtom_of_lt h]
      exact hT.trans hz.le
  integrable := by
    refine (integrable_map_measure measurable_id.aestronglyMeasurable
      (raiseAtom_meas T z).aemeasurable).mpr ?_
    exact Integrable.piecewise measurableSet_Iic.nullMeasurableSet A.integrable.restrict
      (integrable_const z).restrict

private lemma raised_support (hT : 0 ≤ T) (hz : T < z) : Bounded (raised A hT hz) := by
  refine ⟨z,hT.trans hz.le,?_⟩
  refine (ae_map_iff (raiseAtom_meas T z).aemeasurable measurableSet_Iic).mpr ?_
  exact .of_forall fun s => by
    rcases le_or_gt s T with h|h
    · rw [raiseAtom_of_le h]
      exact h.trans hz.le
    · rw [raiseAtom_of_lt h]

private lemma raised_load (hT : 0 ≤ T) (hz : T < z) :
    (raised A hT hz).offered =
      A.rate * ((∫ s in Iic T, s ∂A.G) + A.G.real (Ioi T)*z) := by
  change A.rate * (∫ s, s ∂A.G.map (raiseAtom T z)) = _
  rw [integral_map (raiseAtom_meas T z).aemeasurable (show Measurable (fun s : ℝ => s) from measurable_id).aestronglyMeasurable]
  change A.rate * (∫ s, raiseAtom T z s ∂A.G) = _
  rw [raiseAtom, integral_piecewise measurableSet_Iic A.integrable.restrict
    (integrable_const z).restrict, compl_Iic, setIntegral_const, smul_eq_mul]

private lemma raised_agrees (hT : 0 ≤ T) (hz : T < z) {x : ℝ} (hx : x ≤ T) :
    cdf (raised A hT hz).G x = cdf A.G x := by
  have he : raiseAtom T z ⁻¹' Iic x = Iic x := by
    ext s
    simp only [mem_preimage, mem_Iic]
    rcases le_or_gt s T with h|h
    · rw [raiseAtom_of_le h]
    · rw [raiseAtom_of_lt h]
      exact iff_of_false (not_le.mpr (hx.trans_lt hz)) (not_le.mpr (hx.trans_lt h))
  rw [cdf_eq_real,cdf_eq_real]
  change (A.G.map (raiseAtom T z) (Iic x)).toReal = (A.G (Iic x)).toReal
  rw [Measure.map_apply (raiseAtom_meas T z) measurableSet_Iic, he]

private lemma raised_close (hT : 0 ≤ T) (hz : T < z) {δ : ℝ}
    (hδ : A.G.real (Ioi T) < δ) : ServiceClose A (raised A hT hz) δ := by
  intro E hE
  change |(A.G.map (raiseAtom T z) E).toReal - A.G.real E| < δ
  rw [Measure.map_apply (raiseAtom_meas T z) hE, ← measureReal_def]
  let F := raiseAtom T z ⁻¹' E
  have he : F ∩ Iic T = E ∩ Iic T := by
    ext s
    exact and_congr_left (by
      intro hs
      rw [show (s ∈ F) = (raiseAtom T z s ∈ E) from rfl, raiseAtom_of_le (mem_Iic.mp hs)])
  have hu (D : Set ℝ) : A.G.real (D \ Iic T) < δ :=
    (measureReal_mono (show D \ Iic T ⊆ Ioi T from
      fun _ hh => mem_Ioi.mpr (notMem_Iic.mp hh.2))).trans_lt hδ
  rw [← measureReal_inter_add_diff (μ := A.G) (s := F) (measurableSet_Iic (a:=T)),
      ← measureReal_inter_add_diff (μ := A.G) (s := E) (measurableSet_Iic (a:=T)),
      he, add_sub_add_left_eq_sub, abs_lt]
  constructor <;> linarith only [hu E, hu F,
    (measureReal_nonneg : 0 ≤ A.G.real (E \ Iic T)),
    (measureReal_nonneg : 0 ≤ A.G.real (F \ Iic T))]

/-- The probability above the cutoff is positive for an unbounded service law. -/
lemma tail_mass_pos (hu : ¬Bounded A) (hT : 0 ≤ T) : 0 < A.G.real (Ioi T) := by
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  intro h
  apply hu
  refine ⟨T,hT,?_⟩
  rw [ae_iff]
  simpa only [not_le, Ioi] using! h

/-- Any larger target load can be attained by a bounded service law
which agrees exactly at every service threshold through R. -/
theorem raise_load (hu : ¬Bounded A) {a : ℝ} (ha : A.offered < a) (R : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : Data, B.rate = A.rate ∧ B.offered = a ∧ Bounded B ∧
      (∀ x : ℝ, x ≤ R → cdf B.G x = cdf A.G x) ∧ ServiceClose A B δ := by
  obtain ⟨T,hT,hR,hF⟩ := ((eventually_ge_atTop (0:ℝ)).and ((eventually_ge_atTop R).and
    ((tendsto_cdf_atTop A.G).eventually (lt_mem_nhds (show 1-δ < 1 by linarith))))).exists
  have hsmall : A.G.real (Ioi T) < δ := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, mass_one, ← cdf_eq_real]
    linarith
  let z := (a / A.rate - ∫ s in Iic T, s ∂A.G) / A.G.real (Ioi T)
  have hp := tail_mass_pos A hu hT
  have hz : T < z := by
    unfold z
    rw [lt_div_iff₀' hp, lt_sub_iff_add_lt, lt_div_iff₀' A.positive]
    have hn : A.G.real (Ioi T)*T ≤ ∫ s in Ioi T, s ∂A.G := by
      rw [← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_on (integrable_const _).restrict A.integrable.restrict
        measurableSet_Ioi (fun _ h => le_of_lt h)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ A.positive.le) ha
    rw [← integral_add_compl (measurableSet_Iic (a:=T)) A.integrable,compl_Iic,add_comm]
    exact add_le_add le_rfl hn
  refine ⟨raised A hT hz,rfl,?_,raised_support A hT hz,
    fun _ hx => raised_agrees A hT hz (hx.trans hR), raised_close A hT hz hsmall⟩
  rw [raised_load]
  unfold z
  rw [mul_div_cancel₀ _ hp.ne', add_sub_cancel, mul_div_cancel₀ _ A.positive.ne']

end MGkQueue.Information
