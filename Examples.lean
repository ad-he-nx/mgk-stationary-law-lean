module

public import MGkQueue

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open MGkQueue
@[expose] public section
noncomputable section

namespace MGkQueue.Examples

/-- With one server, the spread vanishes and the formula reduces to the
Pollaczek–Khinchine mean waiting time in the original time units. -/
theorem one_server (A : MGkQueue.Data) (hs : A.offered < 1)
    (h₂ : Integrable (fun s => s^2) A.G) :
    A.expectedWait ((fcfs 0).stationary A.input) =
      ENNReal.ofReal (A.rate * (∫ s, s^2 ∂A.G) / (2 * (1 - A.offered))) := by
  have hc : capacity 0 = 1 := by norm_num [capacity]
  have h : A.input.load < capacity 0 := by rw [A.load_eq, hc]; exact hs
  have hz : (fcfs 0).meanSpread ((fcfs 0).stationary A.input) = 0 := by
    simp [Model.meanSpread, Model.spread, Model.W]
  have hf : A.input.halfSecond ≠ ⊤ := by rw [A.halfSecond_eq h₂]; exact ENNReal.ofReal_ne_top
  rw [A.expectedWait_eq, (fcfs 0).mean_formula _ h hf, hz, tsub_zero, hc, A.load_eq,
    A.halfSecond_eq h₂, ← ENNReal.ofReal_div_of_pos (sub_pos.mpr hs),
    ← ENNReal.ofReal_div_of_pos A.positive]
  have hp := A.positive
  have hd : 0 < 1 - A.offered := sub_pos.mpr hs
  congr 1
  field_simp

/-- A deterministic service law supplies a concrete, stable instance. -/
def unitJobs (r : ℝ) (hr : 0 < r) : MGkQueue.Data where
  rate := r
  positive := hr
  G := Measure.dirac 1
  prob := inferInstance
  nonnegative := by simp
  integrable := integrable_dirac (by simp)

theorem md1_wait :
    let A := unitJobs (1/2) (by norm_num)
    A.expectedWait ((fcfs 0).stationary A.input) = ENNReal.ofReal (1/2) := by
  intro A
  have h : A.offered = 1/2 := by norm_num [MGkQueue.Data.offered, A, unitJobs]
  have hf : Integrable (fun s => s^2) A.G := integrable_dirac (by simp)
  rw [one_server A (by rw [h]; norm_num) hf, h]
  norm_num [A, unitJobs]

/-- A two-server instance in which the load exceeds one. -/
theorem md2 :
    let A := unitJobs (3/2) (by norm_num)
    Certificate (fcfs 1) A.input := by
  intro A
  exact (general_MGk 1 A (by norm_num [A, unitJobs, MGkQueue.Data.offered, capacity])).1

/-- At load 3/2 the coefficient in (1) starts at zero and grows to a
strictly positive limit. -/
theorem md2_weight :
    let A := unitJobs (3/2) (by norm_num)
    let M := fcfs 1
    let D := A.input
    M.L D 0 = 0 ∧ Monotone (M.L D) ∧
      Tendsto (M.L D) atTop (𝓝 (M.p D)) ∧ 0 < M.p D := by
  intro A M D
  have ha : D.load = 3/2 := by
    change A.input.load = _
    rw [A.load_eq]
    norm_num [A, unitJobs, MGkQueue.Data.offered]
  have hs : D.load < capacity 1 := by norm_num [ha, capacity]
  refine ⟨?_, M.L_up D, M.L_limit D hs, M.p_pos D hs⟩
  have he : M.e D 0 = 1 := by
    simp [Model.e, Model.law, Measure.real]
  rw [Model.L, he, M.b_zero D le_rfl, ha]
  norm_num

end MGkQueue.Examples
