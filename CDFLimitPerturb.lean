module

public import CDFLimitExact
public import Perturbation

@[expose] public section

/-!
# Discontinuity when the service mean is unavailable

Arbitrarily small changes to the probabilities of all measurable service
events can bring the load arbitrarily close to capacity. At a bounded
reference law we use a mixture with a single rare long service. At an
unbounded law we can even preserve any finite CDF prefix exactly.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace MGkQueue.Information

variable (A : Data)

private def fixedJob {z : ℝ} (hz : 0 ≤ z) : Data where
  rate := A.rate
  positive := A.positive
  G := Measure.dirac z
  prob := inferInstance
  nonnegative := by simp [hz]
  integrable := integrable_dirac (by finiteness)

private lemma contaminate_close (C : Data) {p δ : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hδ : p < δ) :
    ServiceClose A (contaminate A C hp hp') δ := by
  intro E _
  have he : (contaminate A C hp hp').G.real E = (1-p)*A.G.real E + p*C.G.real E := by
    simp only [contaminate, measureReal_def, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp')]
  rw [he,show (1-p)*A.G.real E + p*C.G.real E - A.G.real E =
    p*(C.G.real E - A.G.real E) by ring, abs_mul, abs_of_nonneg hp]
  have hu : |C.G.real E - A.G.real E| ≤ 1 := abs_sub_le_iff.mpr
    ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
     (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩
  exact (mul_le_of_le_one_right hp hu).trans_lt hδ

/-- With approximate service observations one can perturb even a bounded
reference law and take the comparison law bounded as well. -/
theorem near_any_load {a δ : ℝ} (ha : A.offered < a) (hδ : 0 < δ) :
    ∃ B : Data, B.rate = A.rate ∧ B.offered = a ∧ Bounded B ∧ ServiceClose A B δ := by
  by_cases hb : Bounded A
  · obtain ⟨p,hp,hp'⟩ := exists_between (lt_min zero_lt_one hδ)
    obtain ⟨hp₁,hpδ⟩ := lt_min_iff.mp hp'
    let z := (a-(1-p)*A.offered)/(p*A.rate)
    have hz : 0 ≤ z := by
      have hn : 0 ≤ A.offered := A.input.load_nn.trans_eq A.load_eq
      exact div_nonneg (sub_nonneg.mpr
        ((mul_le_of_le_one_left hn (sub_le_self 1 hp.le)).trans ha.le)) (mul_pos hp A.positive).le
    let C := fixedJob A hz
    refine ⟨contaminate A C hp.le hp₁.le,rfl,?_,?_,contaminate_close A C hp.le hp₁.le hpδ⟩
    · have h := contaminate_tail A C hp.le hp₁.le rfl le_rfl
      rw [Input.tail_zero,Input.tail_zero,Input.tail_zero,Data.load_eq,A.load_eq,C.load_eq] at h
      have he : C.offered = A.rate*z := by simp [C,fixedJob,Data.offered]
      rw [h,he,← mul_assoc]
      unfold z
      rw [mul_div_cancel₀ _ (mul_pos hp A.positive).ne',add_sub_cancel]
    · obtain ⟨S,hS,hb'⟩ := hb
      refine ⟨max S z,hS.trans (le_max_left _ _),ae_add_measure_iff.mpr ⟨?_,?_⟩⟩
      · exact Measure.ae_smul_measure
          (hb'.mono fun _ hs => hs.trans (le_max_left _ _)) _
      · refine Measure.ae_smul_measure ?_ _
        exact (ae_dirac_iff (measurableSet_Iic (a:=max S z))).mpr (le_max_right _ _)
  · obtain ⟨B,h₁,h₂,h₃,_,h₄⟩ := raise_load A hb ha 0 hδ
    exact ⟨B,h₁,h₂,h₃,h₄⟩

variable {K : ℕ}

/-- The stationary probability of waiting beyond any fixed horizon can
be made arbitrarily close to one within any service event tolerance. -/
theorem variation_pressure (hK : 2 ≤ K) (hs : A.offered < (K:ℝ))
    (T : ℝ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ B : Data, B.rate = A.rate ∧ A.offered < B.offered ∧ B.offered < (K:ℝ) ∧
      Bounded B ∧ ServiceClose A B δ ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ T → 1 - ε < B.strictTail K t := by
  obtain ⟨u,hu₀,hu₁⟩ := exists_between (lt_min (sub_pos.mpr hs)
    (div_pos hε (Real.exp_pos (A.rate*T))))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hu₁
  have ha : A.offered < (K:ℝ) - u := by linarith
  obtain ⟨B,hb,hl,hbound,hclose⟩ := near_any_load A ha hδ
  have hs' : B.offered < (K:ℝ) := hl.trans_lt (sub_lt_self _ hu₀)
  exact ⟨B,hb,ha.trans_eq hl.symm,hs',hbound,hclose,high_load B hK hs'
    (by rw [hl,hb,sub_sub_cancel]; exact h₂)⟩

/-- Failure of continuity in total variation at every stable service law.
The separation ε works simultaneously for the delay probability and the
strict tails at all times in any prescribed bounded interval. -/
theorem cdf_discontinuity (hK : 2 ≤ K) (hs : A.offered < (K:ℝ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ T : ℝ, ∀ δ : ℝ, 0 < δ →
      ∃ B : Data, B.rate = A.rate ∧ B.offered < (K:ℝ) ∧ Bounded B ∧
        ServiceClose A B δ ∧
        ∀ t : ℝ, 0 ≤ t → t ≤ T → A.strictTail K t + ε < B.strictTail K t := by
  have hk : 0 < (K:ℝ) := Nat.cast_pos.mpr (by omega)
  have he := half_pos (sub_pos.mpr ((div_lt_one hk).mpr hs))
  refine ⟨_,he,?_⟩
  intro T δ hδ
  obtain ⟨B,hb,_,hs',hbound,hclose,hu⟩ := variation_pressure A hK hs T hδ he
  refine ⟨B,hb,hs',hbound,hclose,?_⟩
  intro t ht ht'
  have hl := (le_div_iff₀' hk).mpr (delay_bounds A hK hs ht).2
  linarith only [hl,hu t ht ht']

end MGkQueue.Information
