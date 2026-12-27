module

public import Grid
public import HistoryRate
public import TailTable

@[expose] public section

/-!
Input-only tail calculation with a uniform stopping test.
The public coefficients use no stationary probabilities, return times,
infinite history integrals or unknown workload moments.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue

/-- A strictly positive lower bound for the empty probability once the level test passes. -/
def emptyBound (q h : ℕ) : ℝ := (1 / 2) / Real.exp ((q : ℝ) * h)

lemma emptyBound_pos (q h : ℕ) : 0 < emptyBound q h := by
  unfold emptyBound
  positivity

namespace Input
variable (D : Input)

/-- Stage n corresponds to m = n+1 arrivals. The service cutoff is m². -/
def gridTail (k n : ℕ) : ℝ → ℝ :=
  Grid.lower k D (1 / (n + 1 : ℝ) ^ 2) ((n+1)^4) (n+1)

/-- The sharper, possibly nonmonotone, error before taking any running minimum. -/
def gridError (k q h n : ℕ) : ℝ :=
  D.historyError k (emptyBound q h) (n+1) + (2 + D.load) / (n + 1 : ℝ)

theorem gridError_limit (k q h : ℕ) : Tendsto (D.gridError k q h) atTop (𝓝 0) := by
  have hh := (D.historyError_limit k (emptyBound q h)).comp (tendsto_add_atTop_nat 1)
  have hg := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2+D.load)
  simpa only [gridError, Function.comp_def, mul_one_div, mul_zero, add_zero] using! hh.add hg

lemma gridTail_meas (k n : ℕ) : Measurable (D.gridTail k n) :=
  Grid.lower_meas _ _ _ _ _

end Input

namespace Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
variable (M : Model k X) (D : Input)

/-- Free mesh, horizon and cutoff parameters. -/
theorem grid_general (hs : D.load < capacity k) {p₀ : ℝ} (hp : 0 < p₀) (hp' : p₀ ≤ M.p D)
    {b : ℝ} (hb : 0 < b) {N : ℕ} (hN : 0 < N) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    let l := Grid.lower k D b N n x
    let F := M.waitTail (M.stationary D) x
    0 ≤ l ∧ l ≤ F ∧ F ≤ l + (D.historyError k p₀ n + n * (2*b + D.load / (N*b))) := by
  obtain ⟨hl, hm, hu⟩ := Grid.lower_spec M D hb hN n hx
  refine ⟨hl, hm.trans (M.waitTail_le D hs n x), ?_⟩
  have hr := (abs_le.mp (M.tv_explicit D hs hp hp' n {v | x < M.W v})).1
  rw [← M.waitTail_prob, ← M.waitTail_prob] at hr
  change M.waitTail (M.law D n) x ≤ _ at hu
  linarith


/-- The selected mesh makes the rounding and clipping error exactly (2 + a)/m. -/
theorem grid_table (hs : D.load < capacity k) {q h : ℕ}
    (ht : D.levelBound k q h ≤ 1 / 2) :
    TailTable (M.waitTail (M.stationary D)) (D.gridTail k) (D.gridError k q h) where
  tends := D.gridError_limit _ _ _
  bounds := by
    intro n x hx
    have hp := M.p_explicit D hs q (Nat.cast_nonneg h) ht
    have he := M.grid_general D hs (emptyBound_pos q h) hp
      (b := 1 / (n + 1 : ℝ)^2) (by positivity) (N := (n+1)^4) (by positivity) (n+1) hx
    have ha : ((n+1 : ℕ) : ℝ) *
        (2 * (1 / (n+1 : ℝ)^2) + D.load / (((n+1)^4 : ℕ) * (1 / (n+1 : ℝ)^2))) =
        (2 + D.load) / (n + 1 : ℝ) := by
      push_cast
      field_simp
    dsimp only at he
    rw [ha] at he
    exact he

end Model
end MGkQueue
