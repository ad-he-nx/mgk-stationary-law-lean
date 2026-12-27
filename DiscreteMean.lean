module

public import RightSum

@[expose] public section

/-!
The mean is a limit of finite sums even when the sequence tends to infinity.
For fixed H use just the first H(n + 1) thresholds. In particular we need no
bound on (n + 1) times the uniform tail error.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue

/-- This quantity is an ordinary finite real number at every stage. -/
def diagonal (L : ℕ → ℝ → ℝ) (n : ℕ) :=
  rightSum (L n) (1 / (n + 1 : ℝ)) ((n+1)*(n+1))

namespace Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X)

/-- Passage from bounded real integrals to the extended mean. -/
theorem meanWait_caps (μ : Measure X) [IsFiniteMeasure μ] :
    M.meanWait μ = ⨆ H : ℕ, ENNReal.ofReal (M.cappedWait μ H) := by
  let c (H : ℕ) (v : X) := ENNReal.ofReal (min (M.W v) H)
  have hc : ∀ H, Measurable (c H) :=
    fun _ => (M.W_meas.min measurable_const).ennreal_ofReal
  have hm : Monotone c :=
    fun _ _ h v => ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr h))
  have he (v : X) : ENNReal.ofReal (M.W v) = ⨆ H, c H v := by
    refine le_antisymm ?_ (iSup_le (fun _ => ENNReal.ofReal_le_ofReal (min_le_left _ _)))
    obtain ⟨H, hH⟩ := exists_nat_gt (M.W v)
    exact le_iSup_of_le H (by simp only [c, min_eq_left hH.le, le_refl])
  unfold meanWait
  simp_rw [he]
  rw [lintegral_iSup hc hm]
  congr 1
  funext H
  exact (ofReal_integral_eq_lintegral_ofReal (M.cappedWait_int μ (H := H) (by positivity))
    (.of_forall fun v => le_min (M.W_nn v) (Nat.cast_nonneg H))).symm

variable (μ : Measure X) [IsProbabilityMeasure μ]
variable {L : ℕ → ℝ → ℝ} {δ : ℕ → ℝ} (T : TailTable (M.waitTail μ) L δ)
include T

theorem diagonal_bounds (n : ℕ) :
    0 ≤ diagonal L n ∧ ENNReal.ofReal (diagonal L n) ≤ M.meanWait μ := by
  obtain ⟨hp, hl, _⟩ := M.table_capped μ T n
    (b := 1 / (n + 1 : ℝ)) (by positivity) ((n+1)*(n+1))
  have he : (((n+1)*(n+1) : ℕ) : ℝ) * (1 / (n + 1 : ℝ)) = ((n+1 : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [he] at hl
  rw [M.meanWait_caps]
  exact ⟨hp, le_iSup_of_le (n+1) (ENNReal.ofReal_le_ofReal hl)⟩

theorem diagonal_cap (n H : ℕ) (hn : H ≤ n+1) :
    M.cappedWait μ H ≤ diagonal L n + 1 / (n + 1 : ℝ) + H * δ n := by
  have hb : (0 : ℝ) ≤ 1 / (n + 1 : ℝ) := by positivity
  have hp := rightSum.prefix_le hb (f := L n) (fun _ hx => (T.bounds n hx).1)
    (Nat.mul_le_mul_right (n+1) hn)
  have hu := (M.table_capped μ T n hb (H*(n+1))).2.2
  have he : ((H*(n+1) : ℕ) : ℝ) * (1 / (n + 1 : ℝ)) = H := by
    push_cast
    field_simp
  rw [he] at hu
  exact hu.trans (add_le_add_left (add_le_add_left hp _) _)

theorem diagonal_limit :
    Tendsto (fun n : ℕ => ENNReal.ofReal (diagonal L n)) atTop (𝓝 (M.meanWait μ)) := by
  refine tendsto_order.mpr ⟨?_, fun y hy => Eventually.of_forall fun n =>
    ((M.diagonal_bounds μ T n).2.trans_lt hy)⟩
  intro y hy
  rw [M.meanWait_caps] at hy
  obtain ⟨H, hH⟩ := lt_iSup_iff.mp hy
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal
      (M.cappedWait μ H - 1 / (n + 1 : ℝ) - H * δ n)) atTop
      (𝓝 (ENNReal.ofReal (M.cappedWait μ H))) := by
    apply ENNReal.tendsto_ofReal
    simpa only [mul_zero, sub_zero] using
      ((tendsto_const_nhds (x := M.cappedWait μ H)).sub
        tendsto_one_div_add_atTop_nhds_zero_nat).sub (T.tends.const_mul (H : ℝ))
  filter_upwards [eventually_ge_atTop H, ht.eventually (lt_mem_nhds hH)] with n hn hn'
  refine lt_of_lt_of_le hn' (ENNReal.ofReal_le_ofReal ?_)
  linarith [M.diagonal_cap μ T n H (Nat.le_succ_of_le hn)]

end Model
end MGkQueue
