module

public import HeavyMean

@[expose] public section

/-! A finite-query obstruction for upper estimates. An arbitrarily long
interval of exact integrated-tail data may conceal arbitrarily large
stationary delays, even among laws with finite second moments. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue

lemma Input.rankFactor_congr {D D' : Input} (he : D.load = D'.load) (k r : ℕ) :
    D.rankFactor k r = D'.rankFactor k r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [rankFactor, he, ih]

lemma Input.area_floor (D : Input) (r : ℕ) {c R : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R)
    (h : ∀ x : ℝ, 0 ≤ x → x ≤ R → c ≤ D.tail x) :
    ENNReal.ofReal (R * c^r) ≤ D.tailPower r 0 := by
  have he : (∫⁻ _x in Ioc (0:ℝ) R, ENNReal.ofReal (c^r)) = ENNReal.ofReal (R * c^r) := by
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul hR, mul_comm]
  rw [← he]
  refine le_trans ?_ (lintegral_mono_set (show Ioc (0:ℝ) R ⊆ Ioi 0 from Ioc_subset_Ioi_self))
  exact setLIntegral_mono' measurableSet_Ioc (fun x hx =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hc (h x hx.1.le hx.2) _))

namespace Data

theorem scalar_lower (A : Data) {K : ℕ} (hK : 2 ≤ K) (hs : A.offered < (K:ℝ)) :
    A.input.tailPower K 0 ≤ ENNReal.ofReal (A.input.rankFactor (K-1) K * A.rate) *
      A.expectedWait (A.stationaryFCFS K) := by
  have hk : 0 < K := by omega
  have hh := A.stable hk hs
  have ht := (fcfs (K-1)).rank_integral_lower A.input hh
    (m:=0) (r:=K) (by omega) (le_refl 0)
  letI := (fcfs (K-1)).stationary_prob A.input hh
  rw [Model.rankRemainder_wait] at ht
  rw [A.expectedWait_eq, ENNReal.ofReal_mul (A.input.rankFactor_pos _ _).le, mul_assoc,
    ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr A.positive).ne' ENNReal.ofReal_ne_top]
  exact ht

theorem mean_gt_of_floor (A : Data) {K : ℕ} (hK : 2 ≤ K) (hs : A.offered < (K:ℝ))
    {c R L : ℝ} (hc : 0 < c) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (h : ∀ x : ℝ, 0 ≤ x → x ≤ R → c ≤ A.input.tail x)
    (hg : A.input.rankFactor (K-1) K * A.rate * L < R*c^K) :
    ENNReal.ofReal L < A.expectedWait (A.stationaryFCFS K) := by
  have hm := A.input.rankFactor_pos (K-1) K
  by_contra! hle
  have hu := ((A.input.area_floor K hc.le hR h).trans (A.scalar_lower hK hs)).trans
    (mul_le_mul_right hle _)
  rw [← ENNReal.ofReal_mul (mul_pos hm A.positive).le] at hu
  exact hg.not_ge ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_pos hm A.positive).le hL)).mp hu)

end Data

namespace Information

/-- One fixed unbounded service law with offered load 1/2 and finite variance. -/
def base : Data := Heavy.pareto 3 (1/3) (by norm_num) (by norm_num)

lemma base_load : base.offered = 1/2 := by
  unfold base
  rw [Heavy.offered]
  norm_num

lemma base_second : Integrable (fun s => s^2) base.G := by
  change Integrable (fun s : ℝ => s^2) (paretoMeasure 1 3)
  rw [Heavy.integrable_iff (by norm_num : (1:ℝ) < 3)]
  have he := (integrableOn_Ioi_rpow_of_lt (by norm_num : (1:ℝ) - 3 < -1)
    (by norm_num : (0:ℝ) < 1)).const_mul 3
  exact IntegrableOn.congr_fun he (fun s hs =>
    (Heavy.second_id (zero_lt_one.trans hs) 3).symm) measurableSet_Ioi

lemma base_tail_pos (x : ℝ) : 0 < base.input.tail x := by
  let y := max (1/3 : ℝ) x
  have hy : 0 < y := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/3) (le_max_left _ _)
  refine lt_of_lt_of_le ?_ (base.input.rank_tail_anti (le_max_right (1/3:ℝ) x))
  unfold base
  rw [Heavy.tail_eq _ _ (le_max_left _ _)]
  exact mul_pos (Heavy.tailConst_pos (by norm_num) (by norm_num)) (Real.rpow_pos_of_pos hy _)

end Information
end MGkQueue

namespace MGkQueue.Information

theorem base_stable {K : ℕ} (hK : 2 ≤ K) : base.offered < (K:ℝ) := by
  rw [base_load]
  have h : (2:ℝ) ≤ K := by exact_mod_cast hK
  linarith

theorem base_finite {K : ℕ} (hK : 2 ≤ K) :
    base.expectedWait (base.stationaryFCFS K) ≠ ⊤ := by
  have ha := base.stable (K:=K) (by omega) (base_stable hK)
  exact (base.mean_wait (K-1) (base.load_eq.symm.trans_lt ha) base_second).1

end MGkQueue.Information
