module

public import InfiniteKernel
public import Mathlib.Probability.StrongLaw

@[expose] public section

/-!
# Physical arrival times on the FCFS sample space

The indexed arrivals are separated by positive i.i.d. exponential gaps.
Their epochs grow at the reciprocal rate almost surely. Services are
nonnegative, i.i.d. with law G, and their empirical mean also converges.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.Arrivals

variable {k : ℕ} (A : Data)

def service (n : ℕ) (w : Path k) := (mark n w).1

def gapTime (n : ℕ) (w : Path k) := (mark n w).2

def epoch (n : ℕ) (w : Path k) := ∑ i ∈ Finset.range n, gapTime i w

@[simp] lemma epoch_zero (w : Path k) : epoch 0 w = 0 := by simp [epoch]

lemma epoch_succ (n : ℕ) (w : Path k) : epoch (n+1) w = epoch n w + gapTime n w :=
  Finset.sum_range_succ _ _

lemma exp_positive : ∀ᵐ t ∂expMeasure A.rate, 0 < t := by
  haveI := isProbabilityMeasure_expMeasure A.positive
  have h : (expMeasure A.rate).real (Iic 0) = 0 := by
    rw [← cdf_eq_real, cdf_expMeasure_eq A.positive, if_pos le_rfl]
    norm_num
  rw [ae_iff]
  simpa only [not_lt, Iic] using! ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h)

lemma exp_mean :
    Integrable (fun t => t) (expMeasure A.rate) ∧
      (∫ t, t ∂expMeasure A.rate) = 1/A.rate := by
  haveI := isProbabilityMeasure_expMeasure A.positive
  have hp := A.positive
  have hn : 0 ≤ᶠ[ae (expMeasure A.rate)] (fun t => t) := (exp_positive A).mono fun _ h => h.le
  have ht : (∫⁻ t, ENNReal.ofReal t ∂expMeasure A.rate) = ENNReal.ofReal (1/A.rate) := by
    rw [lintegral_eq_lintegral_meas_lt _ hn measurable_id.aemeasurable]
    have he : (∫ x in Ioi (0:ℝ), Real.exp (-A.rate*x)) = 1/A.rate := by
      rw [integral_exp_mul_Ioi (neg_neg_of_pos hp), mul_zero, Real.exp_zero, neg_div_neg_eq]
    rw [← he, ofReal_integral_eq_lintegral_ofReal
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hp) 0) (.of_forall fun _ => (Real.exp_pos _).le)]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hu : (expMeasure A.rate).real (Ioi x) = Real.exp (-A.rate*x) := by
      rw [← compl_Iic, measureReal_compl measurableSet_Iic, mass_one, ← cdf_eq_real,
        cdf_expMeasure_eq hp, if_pos (mem_Ioi.mp hx).le]
      simp only [neg_mul]
      ring
    change expMeasure A.rate (Ioi x) = ENNReal.ofReal (Real.exp (-A.rate*x))
    rw [← hu, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable measurable_id.aestronglyMeasurable hn).mp
    (ht.trans_ne ENNReal.ofReal_ne_top), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn measurable_id.aestronglyMeasurable, ht,
    ENNReal.toReal_ofReal (by positivity)]

variable (π : Measure (State k)) [IsProbabilityMeasure π]

theorem service_law (n : ℕ) : MeasurePreserving (service n) (law A π) A.G := by
  haveI := isProbabilityMeasure_expMeasure A.positive
  exact (measurePreserving_fst (ν := expMeasure A.rate)).comp (mark_law A π n)

theorem gap_law (n : ℕ) : MeasurePreserving (gapTime n) (law A π) (expMeasure A.rate) := by
  haveI := isProbabilityMeasure_expMeasure A.positive
  exact (measurePreserving_snd (μ := A.G)).comp (mark_law A π n)

theorem service_iid : iIndepFun service (law A π) :=
  (iid A π).comp (fun _ => Prod.fst) (fun _ => measurable_fst)

theorem gap_iid : iIndepFun gapTime (law A π) :=
  (iid A π).comp (fun _ => Prod.snd) (fun _ => measurable_snd)

theorem valid_marks : ∀ᵐ w ∂law A π, ∀ n : ℕ, 0 ≤ service n w ∧ 0 < gapTime n w := by
  apply ae_all_iff.mpr
  intro n
  exact ((service_law A π n).quasiMeasurePreserving.ae A.nonnegative).and
    ((gap_law A π n).quasiMeasurePreserving.ae (exp_positive A))

private lemma averages {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {Y : ℕ → Ω → ℝ}
    (hy : ∀ n, MeasurePreserving (Y n) P ν) (hi : iIndepFun Y P)
    (ht : Integrable (fun x => x) ν) :
    ∀ᵐ w ∂P, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, Y i w) / n) atTop
      (𝓝 (∫ x, x ∂ν)) := by
  have hm : Measurable (fun x : ℝ => x) := measurable_id
  have hint : Integrable (Y 0) P := by
    rw [← (hy 0).map_eq, integrable_map_measure hm.aestronglyMeasurable
      (hy 0).measurable.aemeasurable] at ht
    exact ht
  have hd (i : ℕ) : IdentDistrib (Y i) (Y 0) P P :=
    ⟨(hy i).measurable.aemeasurable, (hy 0).measurable.aemeasurable,
      (hy i).map_eq.trans (hy 0).map_eq.symm⟩
  rw [← (hy 0).map_eq, integral_map (hy 0).measurable.aemeasurable hm.aestronglyMeasurable]
  exact strong_law_ae_real Y hint (fun _ _ h => hi.indepFun h) hd

theorem service_average :
    ∀ᵐ w ∂law A π, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, service i w) / n)
      atTop (𝓝 (∫ s, s ∂A.G)) :=
  averages (service_law A π) (service_iid A π) A.integrable

theorem epoch_average :
    ∀ᵐ w ∂law A π, Tendsto (fun n : ℕ => epoch n w / n) atTop (𝓝 (1/A.rate)) := by
  rw [← (exp_mean A).2]
  exact averages (gap_law A π) (gap_iid A π) (exp_mean A).1

/-- No simultaneous arrivals and no finite accumulation of arrival epochs. -/
theorem nonexplosion :
    ∀ᵐ w ∂law A π, StrictMono (fun n => epoch n w) ∧
      Tendsto (fun n => epoch n w) atTop atTop := by
  filter_upwards [valid_marks A π, epoch_average A π] with w hw ht
  constructor
  · apply strictMono_nat_of_lt_succ
    intro n
    rw [epoch_succ]
    exact lt_add_of_pos_right _ (hw n).2
  · have hh := ht.pos_mul_atTop (one_div_pos.mpr A.positive) tendsto_natCast_atTop_atTop
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (by positivity)

end MGkQueue.Arrivals
