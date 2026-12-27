module

public import DiscreteMean

@[expose] public section

/-! Running maxima of finite estimates and their nonnegative increments. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue

/-- The maximum of the first n estimates. The initial maximum is zero. -/
def running (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => max (running s n) (s n)

def increase (s : ℕ → ℝ) (n : ℕ) := running s (n+1) - running s n

theorem running_mono (s : ℕ → ℝ) : Monotone (running s) :=
  monotone_nat_of_le_succ (fun n => show running s n ≤ max (running s n) (s n) from
    le_max_left _ _)

theorem running_nn (s : ℕ → ℝ) (n : ℕ) : 0 ≤ running s n :=
  running_mono s (Nat.zero_le n)

theorem increase_nn (s : ℕ → ℝ) (n : ℕ) : 0 ≤ increase s n :=
  sub_nonneg.mpr (running_mono s (Nat.le_succ n))

theorem running_sum (s : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, ENNReal.ofReal (increase s i) = ENNReal.ofReal (running s n) := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => increase_nn s i)]
  unfold increase
  rw [Finset.sum_range_sub, running, sub_zero]

variable {s : ℕ → ℝ} {a : ℝ≥0∞}
theorem running_le (hl : ∀ n, ENNReal.ofReal (s n) ≤ a) (n : ℕ) :
    ENNReal.ofReal (running s n) ≤ a := by
  induction n with
  | zero => simp [running]
  | succ n ih =>
    rw [running]
    rcases le_total (running s n) (s n) with h | h
    · rw [max_eq_right h]
      exact hl n
    · rw [max_eq_left h]
      exact ih


theorem running_sup (hl : ∀ n, ENNReal.ofReal (s n) ≤ a)
    (ht : Tendsto (fun n => ENNReal.ofReal (s n)) atTop (𝓝 a)) :
    (⨆ n, ENNReal.ofReal (running s n)) = a := by
  refine le_antisymm (iSup_le (running_le hl)) (le_of_tendsto ht (Eventually.of_forall ?_))
  intro n
  exact le_iSup_of_le (n+1) (ENNReal.ofReal_le_ofReal (le_max_right (running s n) (s n)))

theorem running_limit (hl : ∀ n, ENNReal.ofReal (s n) ≤ a)
    (ht : Tendsto (fun n => ENNReal.ofReal (s n)) atTop (𝓝 a)) :
    Tendsto (fun n => ENNReal.ofReal (running s n)) atTop (𝓝 a) := by
  rw [← running_sup hl ht]
  exact tendsto_atTop_iSup (fun _ _ h => ENNReal.ofReal_le_ofReal (running_mono s h))

theorem positive_series (hl : ∀ n, ENNReal.ofReal (s n) ≤ a)
    (ht : Tendsto (fun n => ENNReal.ofReal (s n)) atTop (𝓝 a)) :
    a = ∑' i, ENNReal.ofReal (increase s i) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  simp_rw [running_sum]
  exact (running_sup hl ht).symm

/-- Divergence has finite witnesses, for any prescribed finite threshold. -/
theorem running_top_iff (hl : ∀ n, ENNReal.ofReal (s n) ≤ a)
    (ht : Tendsto (fun n => ENNReal.ofReal (s n)) atTop (𝓝 a)) :
    a = ⊤ ↔ ∀ B : ℝ, ∃ n, B < running s n := by
  constructor
  · intro ha B
    have hu := running_limit hl ht
    rw [ha] at hu
    obtain ⟨n, hn⟩ := (hu.eventually (lt_mem_nhds
      (ENNReal.ofReal_lt_top (r := B)))).exists
    exact ⟨n, lt_of_not_ge (fun h => not_lt_of_ge (ENNReal.ofReal_le_ofReal h) hn)⟩
  · intro hu
    by_contra ht'
    obtain ⟨n, hn⟩ := hu a.toReal
    have hb := running_le hl n
    rw [← ENNReal.ofReal_toReal ht'] at hb
    exact hn.not_ge ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hb)

end MGkQueue
