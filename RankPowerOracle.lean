module

public import RankSchedule
public import BoxOracle

@[expose] public section

/-!
# Recover a vanishing service-integral bound from one scalar

Suppose the finite integral of d(x)^r over x ≥ 0 is available as a
real number with rational enclosures. To certify its discarded tail,
subtract a finite lower rectangle sum from that number. This requires
only the same rational service queries used for the grid.
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal
namespace MGkQueue

theorem rank_rectangle {f : ℝ → ℝ} (hf : Antitone f) {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    rightSum f b n ≤ (∫ x in (0:ℝ)..(n*b), f x) ∧
    (∫ x in (0:ℝ)..(n*b), f x) ≤ rightSum f b n + b * (f 0 - f (n*b)) := by
  induction n with
  | zero => simp [rightSum]
  | succ n ih =>
    let u : ℝ := n*b
    let v : ℝ := (n+1 : ℕ)*b
    have he : v - u = b := by unfold u v; push_cast; ring
    have huv : u ≤ v := sub_nonneg.mp (he.ge.trans' hb)
    have hl := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => f v) (g := f)
      huv intervalIntegrable_const hf.intervalIntegrable (fun _ hx => hf hx.2)
    have hu := intervalIntegral.integral_mono_on (μ := volume) (f := f) (g := fun _ => f u)
      huv hf.intervalIntegrable intervalIntegrable_const (fun _ hx => hf hx.1)
    rw [intervalIntegral.integral_const, smul_eq_mul, he] at hl hu
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := 0) (b := u) (c := v) hf.intervalIntegrable hf.intervalIntegrable
    have hr : rightSum f b (n+1) = rightSum f b n + b * f v := by
      unfold rightSum v
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, mul_add]
    rw [hr]
    change rightSum f b n ≤ (∫ x in (0:ℝ)..u, f x) ∧
      (∫ x in (0:ℝ)..u, f x) ≤ rightSum f b n + b * (f 0 - f u) at ih
    change rightSum f b n + b * f v ≤ (∫ x in (0:ℝ)..v, f x) ∧
      (∫ x in (0:ℝ)..v, f x) ≤ rightSum f b n + b * f v + b * (f 0 - f v)
    constructor <;> linarith only [ih.1, ih.2, hl, hu, ha]

namespace Input
noncomputable section
variable (D : Input) (r : ℕ) {θ : ℝ}

def powerArea (r : ℕ) (X : ℝ) := ∫ x in (0:ℝ)..X, D.tail x ^ r

lemma powerArea_split {X : ℝ} (hX : 0 ≤ X) :
    D.tailPower r 0 = ENNReal.ofReal (D.powerArea r X) + D.tailPower r X := by
  have hf : Continuous (fun x => D.tail x ^ r) := D.rank_tail_continuous.pow _
  have hi := (hf.intervalIntegrable (μ := volume) 0 X).1
  unfold tailPower powerArea
  rw [← Ioc_union_Ioi_eq_Ioi hX, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
    intervalIntegral.integral_of_le hX,
    ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => pow_nonneg (D.rank_tail_nn _) _)]

/-- Upper bound on the integral beyond (1−θ)(H+1). -/
def powerDiscard (r : ℕ) (θ : ℝ) (H : ℕ) :=
  (D.tailPower r 0).toReal -
    rightSum (fun x => D.tail x ^ r) ((1-θ) / (H+1:ℝ)) ((H+1)^2)

lemma powerDiscard_bounds (hθ : θ < 1) (hi : D.tailPower r 0 ≠ ⊤) (H : ℕ) :
    (D.tailPower r ((1-θ)*(H+1:ℝ))).toReal ≤ D.powerDiscard r θ H ∧
    D.powerDiscard r θ H ≤ (D.tailPower r ((1-θ)*(H+1:ℝ))).toReal +
      (1-θ)/(H+1:ℝ) * D.tail 0 ^ r := by
  have hb : 0 ≤ (1-θ)/(H+1:ℝ) := div_nonneg (sub_nonneg.mpr hθ.le) (by positivity)
  have he : (((H+1)^2:ℕ):ℝ) * ((1-θ)/(H+1:ℝ)) = (1-θ)*(H+1:ℝ) := by
    push_cast
    field_simp
  have hf : Antitone (fun x => D.tail x ^ r) := fun _ _ h =>
    pow_le_pow_left₀ (D.rank_tail_nn _) (D.rank_tail_anti h) _
  have hr := rank_rectangle hf hb ((H+1)^2)
  rw [he] at hr
  have hx : 0 ≤ (1-θ)*(H+1:ℝ) := mul_nonneg (sub_nonneg.mpr hθ.le) (by positivity)
  have ha := D.powerArea_split r hx
  have ht := ne_top_of_le_ne_top hi (D.tailPower_anti r hx)
  have hn : 0 ≤ D.powerArea r ((1-θ)*(H+1:ℝ)) :=
    intervalIntegral.integral_nonneg hx (fun _ _ => pow_nonneg (D.rank_tail_nn _) _)
  have hz := congrArg ENNReal.toReal ha
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ht, ENNReal.toReal_ofReal hn] at hz
  have hu := mul_nonneg hb (pow_nonneg (D.rank_tail_nn ((1-θ)*(H+1:ℝ))) r)
  unfold powerDiscard
  unfold powerArea at hz
  constructor <;> linarith only [hr.1, hr.2, hz, hu]

lemma powerDiscard_nonneg (hθ : θ < 1) (hi : D.tailPower r 0 ≠ ⊤) (H : ℕ) :
    0 ≤ D.powerDiscard r θ H :=
  ENNReal.toReal_nonneg.trans (D.powerDiscard_bounds r hθ hi H).1

lemma powerDiscard_valid (hθ : θ < 1) (hi : D.tailPower r 0 ≠ ⊤) (H : ℕ) :
    D.tailPower r ((1-θ)*(H+1:ℝ)) ≤ ENNReal.ofReal (D.powerDiscard r θ H) := by
  have ht := ne_top_of_le_ne_top hi (D.tailPower_anti r
    (mul_nonneg (sub_nonneg.mpr hθ.le) (by positivity : 0 ≤ (H+1:ℝ))))
  exact (ENNReal.ofReal_toReal ht).symm.le.trans
    (ENNReal.ofReal_le_ofReal (D.powerDiscard_bounds r hθ hi H).1)

lemma powerDiscard_limit (hθ : θ < 1) (hi : D.tailPower r 0 ≠ ⊤) :
    Tendsto (D.powerDiscard r θ) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have h := (D.tailPower_vanish hi).comp (hn.const_mul_atTop (sub_pos.mpr hθ))
  have h₁ := ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp h
  have h₂ := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1-θ)).mul_const (D.tail 0 ^ r)
  simp only [mul_one_div, mul_zero, zero_mul] at h₂
  rw [ENNReal.toReal_zero] at h₁
  have he := h₁.add h₂
  rw [add_zero] at he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (D.powerDiscard_nonneg r hθ hi) (fun n => (D.powerDiscard_bounds r hθ hi n).2)

end
end Input

namespace RationalGrid.Mean

def right (f : ℚ → Name) (b : ℚ) (q : ℕ) : Name := fun p =>
  Box.point b * Box.sum (fun i => f (((i:ℚ)+1)*b) p) q

lemma right_spec {f : ℚ → Name} {F : ℝ → ℝ} {b : ℚ} (hb : 0 ≤ b)
    (hf : ∀ x : ℚ, 0 ≤ x → Names (f x) (F x)) (q : ℕ) :
    Names (right f b q) (rightSum F b q) := by
  apply (Names.point b).mul
  apply Names.sum
  intro i _
  simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] using
    hf (((i:ℚ)+1)*b) (by positivity)

def discard (d : Oracle) (I : Name) (r : ℕ) (θ : ℚ) (H : ℕ) : Name := fun p =>
  I p - right (fun x p => (d x p).power r) ((1-θ)/(H+1:ℚ)) ((H+1)^2) p

theorem discard_spec {d : Oracle} {D : Input} (hd : Presents d D) {I : Name} {r : ℕ}
    (hI : Names I (D.tailPower r 0).toReal) {θ : ℚ} (hθ : θ < 1) (H : ℕ) :
    Names (discard d I r θ H) (D.powerDiscard r θ H) := by
  have hr := right_spec (f := fun x p => (d x p).power r) (F := fun x => D.tail x ^ r)
    (b := (1-θ)/(H+1:ℚ)) (div_nonneg (sub_nonneg.mpr hθ.le) (by positivity))
    (fun x hx => (hd x hx).power r) ((H+1)^2)
  rw [Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] at hr
  exact hI.sub hr

end RationalGrid.Mean
end MGkQueue
