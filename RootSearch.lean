module

public import RootBisection
public import RootExp
public import DemoBound

@[expose] public section

/-!
# An executable rational bracket for the deterministic two-server root

Only comparisons of rationals are used. The tolerance guarding each
bisection step accounts for Taylor error, including at a possible tie.
-/

open Filter Topology MeasureTheory
open scoped ENNReal
namespace MGkQueue.DemoBound
open RationalGrid

def rootEval (s : ℚ) (n : ℕ) (x : ℚ) :=
  (max 0 (min 1 (expHalf ((1+x)*s/4) n)))^2

def rootBox (s : ℚ) : Name := fun n =>
  let z := bisect (rootEval s n) (2 * expError n) n
  ⟨z.1,z.2,true⟩

private lemma clip_error {x y e : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) (hx : |x-y| ≤ e) :
    |max 0 (min 1 x)^2 - y^2| ≤ 2*e := by
  let z := max 0 (min 1 x)
  have he := (abs_nonneg _).trans hx
  have ha : |z-y| ≤ e := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx
    apply abs_le.mpr
    constructor
    · have h₃ : -e+y ≤ z := le_trans (le_min (by linarith) (by linarith)) (le_max_right _ _)
      linarith
    · have h₃ : z ≤ e+y := max_le (by linarith) ((min_le_right _ _).trans (by linarith))
      linarith
  have hb : |z+y| ≤ 2 := by
    have hu : z ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hl : 0 ≤ z := le_max_left _ _
    rw [abs_of_nonneg (add_nonneg hl hy)]; linarith
  rw [sq_sub_sq, abs_mul]
  exact mul_le_mul hb ha (abs_nonneg _) (by norm_num)

variable {s : ℚ} (hs : 0 ≤ s) (hu : s < 2)
include hs hu in
theorem rootEval_error (n : ℕ) (x : ℚ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |(rootEval s n x : ℝ) - Real.exp (- (1+(x:ℝ)) * s / 2)| ≤ ((2 * expError n : ℚ):ℝ) := by
  let u := (1+x)*s/4
  have hl : 0 ≤ u := by unfold u; positivity
  have ht : u ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hx' hs
    unfold u
    linarith
  have he := clip_error (Real.exp_pos (-(u:ℝ))).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Rat.cast_nonneg.mpr hl))) (expHalf_bound hl ht n)
  have hid : Real.exp (-(u:ℝ))^2 = Real.exp (-(1+(x:ℝ)) * s / 2) := by
    rw [sq,← Real.exp_add]
    unfold u
    push_cast
    congr 1
    ring
  rw [hid] at he
  simp only [rootEval, Rat.cast_pow, Rat.cast_max, Rat.cast_min, Rat.cast_zero, Rat.cast_one,
    Rat.cast_mul,Rat.cast_ofNat]
  exact he

noncomputable def target (s x : ℝ) := Real.exp (-(1+x)*s/2)

include hs hu in
theorem rootBox_spec {c : ℝ} (hc : 0 < c) (hroot : c^2 = Real.exp (-(1+c)*s)) :
    Names (rootBox s) c := by
  have hs' : 0 ≤ (s:ℝ) := Rat.cast_nonneg.mpr hs
  have hu' : c ≤ 1 := by
    have he := hroot.trans_le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs'))
    nlinarith
  have hf : target s c = c := by
    have he : target s c ^ 2 = c^2 := by
      unfold target
      rw [sq,← Real.exp_add,hroot,add_halves]
    exact (sq_eq_sq₀ (Real.exp_pos _).le hc.le).mp he
  have hm : Antitone (target s) := by
    intro x y h
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hs') (by norm_num))
  let err := fun n : ℕ => (1/2:ℝ)^n + 4*(expError n:ℝ)
  have hlim : Tendsto err atTop (𝓝 0) := by
    have he := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).add (expError_limit.const_mul 4)
    simpa only [add_zero,mul_zero] using! he
  have step (n : ℕ) : ((rootBox s n).lo:ℝ) ≤ c ∧ c ≤ ((rootBox s n).hi:ℝ) ∧
      ((rootBox s n).hi:ℝ) - (rootBox s n).lo ≤ err n := by
    have hh := bisect_spec hc.le hu' hm hf
      (mul_nonneg (by norm_num) (expError_pos n).le) (rootEval_error hs hu n) n
    refine ⟨hh.2.2.1,hh.2.2.2.1,?_⟩
    have hw := (Rat.cast_le (K := ℝ)).mpr hh.2.2.2.2
    push_cast at hw
    unfold rootBox err
    dsimp only
    linarith only [hw]
  refine ⟨fun n _ => ⟨(step n).1,(step n).2.1⟩,.of_forall fun _ => rfl,?_,?_⟩
  · have hl := (tendsto_const_nhds (x := c)).sub hlim
    rw [sub_zero] at hl
    exact hl.squeeze tendsto_const_nhds (fun i => by have h := step i; dsimp; linarith) (fun i => (step i).1)
  · have hh := (tendsto_const_nhds (x := c)).add hlim
    rw [add_zero] at hh
    exact tendsto_const_nhds.squeeze hh (fun i => (step i).2.1) (fun i => by have h := step i; dsimp; linarith)

end MGkQueue.DemoBound
