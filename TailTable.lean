module

public import MGkQueue

@[expose] public section

/-!
Empty-history lower bounds and uniform error certificates for strict waiting tails.
The table index starts at zero. The corresponding positive horizon is n + 1.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue

/-- All entries are lower bounds. A single residual works at every nonnegative threshold. -/
structure TailTable (F : ℝ → ℝ) (L : ℕ → ℝ → ℝ) (δ : ℕ → ℝ) : Prop where
  bounds : ∀ n : ℕ, ∀ {x : ℝ}, 0 ≤ x → 0 ≤ L n x ∧ L n x ≤ F x ∧ F x ≤ L n x + δ n
  tends : Tendsto δ atTop (𝓝 0)

namespace TailTable
variable {F : ℝ → ℝ} {L : ℕ → ℝ → ℝ} {δ : ℕ → ℝ} (T : TailTable F L δ)
include T

theorem limit {x : ℝ} (hx : 0 ≤ x) : Tendsto (fun n => L n x) atTop (𝓝 (F x)) := by
  have ht := (tendsto_const_nhds (x := F x)).sub T.tends
  rw [sub_zero] at ht
  exact ht.squeeze tendsto_const_nhds
    (fun n => sub_le_iff_le_add.mpr (T.bounds n hx).2.2)
    (fun n => (T.bounds n hx).2.1)

theorem uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, δ n < ε ∧ ∀ x, 0 ≤ x → L n x ≤ F x ∧ F x < L n x + ε := by
  filter_upwards [T.tends.eventually (gt_mem_nhds hε)] with n hn
  exact ⟨hn, fun x hx => ⟨(T.bounds n hx).2.1,
    lt_of_le_of_lt (T.bounds n hx).2.2 (add_lt_add_right hn _)⟩⟩

end TailTable

namespace Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X)

/-- Atoms at x are excluded. -/
def waitTail (μ : Measure X) (x : ℝ) := ∫ v, above x (M.W v) ∂μ

lemma waitTail_prob (μ : Measure X) (x : ℝ) :
    M.waitTail μ x = μ.real {v | x < M.W v} := by
  rw [← integral_indicator_one (measurableSet_lt measurable_const M.W_meas)]
  rfl

lemma waitInd_int (μ : Measure X) [IsFiniteMeasure μ] (x : ℝ) :
    Integrable (fun v => above x (M.W v)) μ :=
  bounded_int ((above_meas x).comp M.W_meas) (fun _ => above_nn _ _) (fun _ => above_le _ _)

lemma waitTail_nn (μ : Measure X) (x : ℝ) : 0 ≤ M.waitTail μ x :=
  integral_nonneg (fun _ => above_nn _ _)

variable (D : Input)

lemma waitTail_up (x : ℝ) : Monotone (fun n => M.waitTail (M.law D n) x) :=
  monotone_nat_of_le_succ (fun n => M.order_real D n ((above_meas x).comp M.W_meas)
    (fun _ => above_nn _ _) (fun _ _ h => above_mono x (h 0))
    (fun _ => M.waitInd_int _ _))

variable [MeasurableSingletonClass X]

lemma waitTail_limit (hs : D.load < capacity k) (x : ℝ) :
    Tendsto (fun n => M.waitTail (M.law D n) x) atTop (𝓝 (M.waitTail (M.stationary D) x)) :=
  M.bounded_limit D hs ((above_meas x).comp M.W_meas) (fun _ => above_nn _ _)
    (fun _ => above_le _ _)

theorem waitTail_le (hs : D.load < capacity k) (n : ℕ) (x : ℝ) :
    M.waitTail (M.law D n) x ≤ M.waitTail (M.stationary D) x :=
  (M.waitTail_up D x).ge_of_tendsto (M.waitTail_limit D hs x) n

end Model

namespace Data
variable (A : Data) {k : ℕ}

theorem waitTail_units (μ : Measure (State k)) (t : ℝ) :
    (fcfs k).waitTail μ (A.rate * t) = μ.real {v | t < wait A v} := by
  rw [Model.waitTail_prob]
  congr 1
  ext v
  exact (mul_comm A.rate t ▸ (lt_div_iff₀ A.positive).symm :
    A.rate * t < (fcfs k).W v ↔ t < wait A v)

end Data
end MGkQueue
