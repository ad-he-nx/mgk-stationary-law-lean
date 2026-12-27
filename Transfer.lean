module

public import TransferBalance
public import RankUpper

@[expose] public section

/-!
# The exact finite-wait test between consecutive integer loads

The stationary potential inequality transfers a finite least workload
mean to each zero-based rank `l` strictly below the load. The lower
bound on that rank then forces integrability of the corresponding power
of the integrated service tail. The converse is the rank upper bound.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace MGkQueue.Model

variable {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X) (D : Input)

lemma transfer_iSup (μ : Measure X) (l : Fin (k+1)) :
    (∫⁻ v, ENNReal.ofReal ((M.work v).val l) ∂μ) =
      ⨆ K : ℕ, ∫⁻ v, ENNReal.ofReal (M.transferZ l K v) ∂μ := by
  let f (K : ℕ) (v : X) := ENNReal.ofReal (M.transferZ l K v)
  have he (v : X) : ENNReal.ofReal ((M.work v).val l) = ⨆ K, f K v := by
    refine le_antisymm ?_ (iSup_le fun _ => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨K,hK⟩ := exists_nat_gt ((M.work v).val l)
    exact le_iSup_of_le K (by simp only [f, transferZ, Transfer.cap, min_eq_left hK.le, le_refl])
  have hm : ∀ K, Measurable (f K) := fun _ => (M.transferZ_meas _ _).ennreal_ofReal
  have ha : Monotone f := fun _ _ h _ =>
    ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr h))
  simp_rw [he]
  exact lintegral_iSup hm ha

variable [MeasurableSingletonClass X]

/-- Explicit extended-mean bound on the next rank. The right side
is finite whenever the waiting time is integrable. -/
theorem transfer_bound (hs : D.load < capacity k) (i l : Fin (k+1))
    (hil : i.val + 1 = l.val) {B θ : ℝ} (hB : 0 ≤ B) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hb : (l.val:ℝ)*(1+θ) < D.transferMean B) (hw : Integrable M.W (M.stationary D)) :
    (∫⁻ v, ENNReal.ofReal ((M.work v).val l) ∂M.stationary D) ≤
      ENNReal.ofReal ((((∫ v, M.W v ∂M.stationary D)+B)/θ * D.transferMean B) /
        (D.transferMean B - (l.val:ℝ)*(1+θ))) := by
  letI := M.stationary_prob D hs
  rw [M.transfer_iSup]
  refine iSup_le fun K => ?_
  have hK : 0 ≤ (K:ℝ) := Nat.cast_nonneg _
  rw [← ofReal_integral_eq_lintegral_ofReal (M.transferZ_int l _ hK)
    (.of_forall fun _ => Transfer.cap_nn _ hK _)]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (sub_pos.mpr hb), mul_comm]
  exact M.transfer_balance D i l hs hil hθ hθ1 hK hB hw

/-- All zero-based ranks strictly below the load have finite means
if the waiting time has a finite mean. -/
theorem transfer_rank_finite (hs : D.load < capacity k) (l : Fin (k+1))
    (hl : (l.val:ℝ) < D.load) (hw : M.meanWait (M.stationary D) ≠ ⊤) :
    (∫⁻ v, ENNReal.ofReal ((M.work v).val l) ∂M.stationary D) ≠ ⊤ := by
  by_cases h0 : l.val = 0
  · rw [show l = 0 from Fin.ext h0]
    exact hw
  let i : Fin (k+1) := ⟨l.val - 1, by omega⟩
  have hil : i.val + 1 = l.val := by dsimp [i]; omega
  have hi : Integrable M.W (M.stationary D) :=
    ⟨M.W_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall M.W_nn)).mpr (lt_top_iff_ne_top.mpr hw)⟩
  obtain ⟨B,θ,hB,hθ,hθ1,hb⟩ := D.transfer_parameters (Nat.cast_nonneg _) hl
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (M.transfer_bound D hs i l hil hB hθ hθ1 hb hi)

theorem transfer_rank (hs : D.load < capacity k) (l : Fin (k+1))
    (hl : (l.val:ℝ) < D.load) (hw : M.meanWait (M.stationary D) ≠ ⊤) :
    Integrable (fun v => (M.work v).val l) (M.stationary D) :=
  ⟨(M.coord_meas l).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun v => (M.work v).2.2 l)).mpr
      (lt_top_iff_ne_top.mpr (M.transfer_rank_finite D hs l hl hw))⟩

/-- Necessary at all positive loads, including the last integer
strictly below an integer load. -/
theorem rank_finite_of_meanWait (hs : D.load < capacity k) {m : ℕ} (hm : m ≤ k)
    (ha : (m:ℝ) < D.load) (hw : M.meanWait (M.stationary D) ≠ ⊤) :
    D.tailPower (k+1-m) 0 ≠ ⊤ := by
  letI := M.stationary_prob D hs
  let l : Fin (k+1) := ⟨m, Nat.lt_succ_of_le hm⟩
  have hl : M.rankRemainder (M.stationary D) l.val 0 ≠ ⊤ := by
    rw [M.rankRemainder_mean _ l]
    exact M.transfer_rank_finite D hs l ha hw
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hl)
    (M.rank_integral_lower D hs (m := l.val) (r := k+1-m) (by dsimp [l]; omega) le_rfl)

/-- Between consecutive integers the integrated service tail gives
a necessary and sufficient finite-mean test with no extra moments. -/
theorem meanWait_iff_tailPower (hs : D.load < capacity k) {m : ℕ} (hm : m ≤ k)
    (hlo : (m:ℝ) < D.load) (hhi : D.load < (m:ℝ)+1) :
    M.meanWait (M.stationary D) ≠ ⊤ ↔ D.tailPower (k+1-m) 0 ≠ ⊤ :=
  ⟨M.rank_finite_of_meanWait D hs hm hlo, M.meanWait_finite_of_rank D hs hm hhi⟩

end MGkQueue.Model

