module

public import Scale
public import RankArea

@[expose] public section

/-!
# Integrating the critical scale

Everything is written in the inverse coordinate b. In particular
the substitution b = φ(x) uses ordinary Lebesgue measure on b and
does not require a smoothness hypothesis on the service distribution.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue
namespace Input
variable (D : Input)

/-- The service-law integral from level H in the integer-load test. -/
def criticalPower (r : ℕ) (H : ℝ) : ℝ≥0∞ :=
  ∫⁻ b in Ioi (D.phi H), ENNReal.ofReal (D.tail (D.invPhi b) ^ r)

lemma criticalPower_zero (ha : 0 < D.load) (r : ℕ) :
    D.criticalPower r 0 =
      ∫⁻ b in Ioi (0 : ℝ), ENNReal.ofReal (D.tail (D.invPhi b) ^ r) := by
  rw [criticalPower, D.phi_zero ha]

lemma criticalPower_anti (ha : 0 < D.load) (r : ℕ) :
    Antitone (D.criticalPower r) := fun _ _ h =>
  lintegral_mono_set (Ioi_subset_Ioi ((D.phi_strictMono ha).monotone h))

lemma criticalPower_vanish (ha : 0 < D.load) {r : ℕ} (hi : D.criticalPower r 0 ≠ ⊤) :
    Tendsto (D.criticalPower r) atTop (𝓝 0) := by
  rw [D.criticalPower_zero ha] at hi
  have hm := (D.rank_tail_continuous.comp (D.invPhi_continuous ha)).measurable
  exact (rank_tail_vanish (hm.pow_const r).ennreal_ofReal hi).comp (D.phi_atTop ha)

end Input

namespace Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X) (D : Input)

/-- Expected critical scale of the i-th workload exceeding H. -/
def rankPhi (μ : Measure X) (i : Fin (k+1)) (H : ℝ) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (D.phi (excess H ((M.work v).val i))) ∂μ

lemma rankPhi_zero (μ : Measure X) (i : Fin (k+1)) :
    M.rankPhi D μ i 0 = ∫⁻ v, ENNReal.ofReal (D.phi ((M.work v).val i)) ∂μ := by
  exact lintegral_congr fun v => by rw [excess, sub_zero, max_eq_left ((M.work v).2.2 i)]

/-- Layer cake in b = φ(x), for any finite law and any shift H. -/
lemma rankPhi_eq (ha : 0 < D.load) (μ : Measure X) [IsFiniteMeasure μ]
    (i : Fin (k+1)) (H : ℝ) :
    M.rankPhi D μ i H =
      ∫⁻ b in Ioi (0 : ℝ), ENNReal.ofReal (M.rankAt μ i.val (H + D.invPhi b)) := by
  have hm := (D.phi_continuous ha).measurable.comp ((excess_meas H).comp (M.coord_meas i))
  have hz (v : X) : 0 ≤ D.phi (excess H ((M.work v).val i)) :=
    D.phi_nn ha (excess_nn _ _)
  rw [rankPhi, lintegral_eq_lintegral_meas_lt μ (.of_forall hz) hm.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with b hb
  rw [M.rankAt_eq_real μ i, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  congr 1
  ext v
  have hn := D.invPhi_pos ha (show 0 < b from hb)
  simp only [mem_setOf_eq, ← (D.invPhi_strictMono ha).lt_iff_lt (a := b),
    D.invPhi_phi ha, excess, lt_max_iff, not_lt.mpr hn.le, or_false]
  exact lt_sub_iff_add_lt'.trans (by rfl)

/-- Shifted Lyapunov comparison. The index is zero-based, so i.val
is the number of servers in the critical prefix. -/
def shiftedComparison (i : Fin (k+1)) (Λ : ℝ) : Prop :=
  ∀ (n : ℕ) (H : ℝ), 0 ≤ H →
    (∫⁻ v, ENNReal.ofReal (excess H (M.W v)) ∂M.law D n) ≤
      ENNReal.ofReal Λ * M.rankPhi D (M.law D n) i H

lemma coord_excess_int (i : Fin (k+1)) {H : ℝ} (hH : 0 ≤ H) (n : ℕ) :
    Integrable (fun v => excess H ((M.work v).val i)) (M.law D n) := by
  refine (M.F_int D hH n).mono' ((excess_meas H).comp
    (M.coord_meas i)).aestronglyMeasurable (.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (excess_nn _ _)]
  exact Finset.single_le_sum (f := fun j => excess H ((M.work v).val j))
    (fun _ _ => excess_nn _ _) (Finset.mem_univ _)

lemma coord_phi_int (ha : 0 < D.load) (i : Fin (k+1)) {H : ℝ} (hH : 0 ≤ H) (n : ℕ) :
    Integrable (fun v => D.phi (excess H ((M.work v).val i))) (M.law D n) := by
  have hm := (D.phi_continuous ha).measurable.comp ((excess_meas H).comp (M.coord_meas i))
  refine ((M.coord_excess_int D i hH n).const_mul D.load).mono'
    hm.aestronglyMeasurable (.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (D.phi_nn ha (excess_nn _ _))]
  exact D.phi_le ha (excess_nn _ _)

theorem shiftedComparison_of_real (ha : 0 < D.load) (i : Fin (k+1)) {Λ : ℝ} (hΛ : 0 < Λ)
    (h : ∀ (n : ℕ) (H : ℝ), 0 ≤ H →
      (∫ v, excess H (M.W v) ∂M.law D n) ≤
        Λ * ∫ v, D.phi (excess H ((M.work v).val i)) ∂M.law D n) :
    M.shiftedComparison D i Λ := by
  intro n H hH
  have hi : Integrable (fun v => excess H (M.W v)) (M.law D n) :=
    M.coord_excess_int D 0 hH n
  have hv := ENNReal.ofReal_le_ofReal (h n H hH)
  rw [ENNReal.ofReal_mul hΛ.le, ofReal_integral_eq_lintegral_ofReal hi
    (.of_forall fun _ => excess_nn _ _),
    ofReal_integral_eq_lintegral_ofReal (M.coord_phi_int D ha i hH n)
    (.of_forall fun _ => D.phi_nn ha (excess_nn _ _))] at hv
  exact hv

variable [MeasurableSingletonClass X]

/-- Necessity at the critical rank, once the critical-scale moment
of that rank is finite. No moments are assumed in this inequality. -/
theorem critical_lower (hs : D.load < capacity k) (ha : 0 < D.load)
    (i : Fin (k+1)) :
    D.criticalPower (k+1-i.val) 0 ≤ ENNReal.ofReal (D.rankFactor k (k+1-i.val)) *
      ∫⁻ v, ENNReal.ofReal (D.phi ((M.work v).val i)) ∂M.stationary D := by
  haveI := M.stationary_prob D hs
  rw [D.criticalPower_zero ha, ← M.rankPhi_zero D, M.rankPhi_eq D ha,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun b hb => ?_
  rw [zero_add, ← ENNReal.ofReal_mul (D.rankFactor_pos _ _).le]
  exact ENNReal.ofReal_le_ofReal (M.rank_power_lower D hs (Nat.add_sub_of_le i.isLt.le)
    (D.invPhi_nn ha (le_of_lt hb)))

end Model
end MGkQueue
