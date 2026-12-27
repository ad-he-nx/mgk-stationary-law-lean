module

public import DemoBoundLaplace
public import DemoBoundNumbers

@[expose] public section

/-!
# Certified physical delay and mean wait in the two-server example

The hypotheses specify only the arrival rate and the service distribution.
This independent calculation uses the scalar transform, the lowest-rank
stationary balance and the mean spread formula. The numerical bounds are
proved using exact rational arithmetic and a Taylor remainder estimate.
-/

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace MGkQueue.DemoBound

variable (A : Data) (hr : A.rate = 1) (hG : A.G = Measure.dirac (1/2 : ℝ))
include hr hG

lemma half_jobs : Constant A.input (1/2) := by
  have he := scaled A hG (by rw [hr]; norm_num)
  rwa [hr, one_mul] at he

theorem delay_probability :
    0.0965444995178 < A.strictTail 2 0 ∧ A.strictTail 2 0 < 0.0965444995179 := by
  have hD := half_jobs A hr hG
  have h₀ : lo^2 < Real.exp (-(1+lo)*(1/2)) := by simpa only [mul_one_div] using! lo_sign
  have h₁ : Real.exp (-(1+hi)*(1/2)) < hi^2 := by simpa only [mul_one_div] using! hi_sign
  rw [← delay_units]
  exact ⟨lt_trans (by norm_num [lo])
    (delay_lower (fcfs 1) A.input hD (by norm_num [lo]) h₀),
    lt_trans (delay_upper (fcfs 1) A.input hD (by norm_num [hi]) h₁)
      (by norm_num [hi])⟩

theorem half_mean :
    A.expectedWait (A.stationaryFCFS 2) =
      ENNReal.ofReal ((1/8 - A.strictTail 2 0) / (3/2)) := by
  rw [physical_mean A (half_jobs A hr hG), hr]
  congr 1
  ring

theorem expected_wait :
    ENNReal.ofReal 0.0189703336547 < A.expectedWait (A.stationaryFCFS 2) ∧
    A.expectedWait (A.stationaryFCFS 2) < ENNReal.ofReal 0.0189703336551 := by
  obtain ⟨hl,hu⟩ := delay_probability A hr hG
  rw [half_mean A hr hG, ENNReal.ofReal_lt_ofReal_iff (by linarith only [hu]),
    ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  constructor <;> linarith only [hl,hu]

/-- Joint enclosure in the original time units for the stated M/D/2 queue. -/
theorem md2 :
    0.0965444995178 < A.strictTail 2 0 ∧ A.strictTail 2 0 < 0.0965444995179 ∧
    ENNReal.ofReal 0.0189703336547 < A.expectedWait (A.stationaryFCFS 2) ∧
    A.expectedWait (A.stationaryFCFS 2) < ENNReal.ofReal 0.0189703336551 :=
  ⟨(delay_probability A hr hG).1, (delay_probability A hr hG).2,
    expected_wait A hr hG⟩

end MGkQueue.DemoBound
