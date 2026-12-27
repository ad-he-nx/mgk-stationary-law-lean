module

public import Boxes
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

/-! Rational bounds for exp(-x) on x ≥ 0 using binomial powers.
No floating-point functions or transcendental oracles are needed. -/

open Filter Topology
namespace MGkQueue.RationalGrid

def Box.decay (u : Box) (p : ℕ) : Box :=
  ⟨(max 0 (1 + (-u.hi) / (p:ℚ))) ^ p,
    ((1 + max 0 u.lo / (p:ℚ)) ^ p)⁻¹, u.ok && decide (0 < p)⟩

lemma exp_binomial (x : ℝ) {p : ℕ} (hp : 0 < p) :
    (max 0 (1 + x / p)) ^ p ≤ Real.exp x := by
  have he : max 0 (1 + x / p) ≤ Real.exp (x / p) :=
    max_le (Real.exp_pos _).le (by simpa only [add_comm] using! Real.add_one_le_exp (x/p))
  have h := pow_le_pow_left₀ (le_max_left _ _) he p
  rwa [← Real.exp_nat_mul, mul_div_cancel₀ _ (show (p:ℝ) ≠ 0 by positivity)] at h

lemma binomial_limit {u : ℕ → ℝ} {x : ℝ} (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun p : ℕ => (1 + u p / p) ^ p) atTop (𝓝 (Real.exp x)) := by
  apply Real.tendsto_one_add_pow_exp_of_tendsto
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with p hp
  exact (mul_div_cancel₀ _ (show (p:ℝ) ≠ 0 by positivity)).symm

theorem Names.decay {u : Name} {x : ℝ} (h : Names u x) (hx : 0 ≤ x) :
    Names (fun p => (u p).decay p) (Real.exp (-x)) where
  sound p h' := by
    obtain ⟨ho,hp⟩ := Bool.and_eq_true _ _ |>.mp h'
    have hp' : 0 < p := of_decide_eq_true hp
    obtain ⟨hl,hh⟩ := h.sound p ho
    simp only [Box.decay]
    push_cast
    refine ⟨(exp_binomial _ hp').trans (Real.exp_le_exp.mpr (neg_le_neg hh)), ?_⟩
    have hu : max 0 ((u p).lo:ℝ) ≤ x := max_le hx hl
    have he := (exp_binomial _ hp').trans (Real.exp_le_exp.mpr hu)
    have hn : (0:ℝ) < 1 + max 0 ((u p).lo:ℝ) / p := by positivity
    rw [max_eq_right hn.le] at he
    rw [Real.exp_neg]
    exact inv_anti₀ (pow_pos hn _) he
  ready := by
    filter_upwards [h.ready, eventually_gt_atTop 0] with p ho hp
    exact (Bool.and_eq_true _ _).mpr ⟨ho, decide_eq_true hp⟩
  lower := by
    simp only [Box.decay]
    push_cast
    refine (binomial_limit h.upper.neg).congr' ?_
    have ht := (tendsto_const_nhds (x := (1:ℝ))).add
      (h.upper.neg.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at ht
    filter_upwards [ht.eventually (lt_mem_nhds zero_lt_one)] with p hp
    exact (congrArg (fun y : ℝ => y^p) (max_eq_right hp.le)).symm
  upper := by
    simp only [Box.decay]
    push_cast
    have ht := (tendsto_const_nhds (x := (0:ℝ))).max h.lower
    rw [max_eq_right hx] at ht
    rw [Real.exp_neg]
    exact (binomial_limit ht).inv₀ (Real.exp_pos _).ne'

end MGkQueue.RationalGrid
