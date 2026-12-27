module

public import ShiftState
public import GapDrain

@[expose] public section

/-!
Drainage and conditional drift at integer load. The proof uses a
subinterval inequality, avoiding any assumption on derivatives of the scale.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.CriticalShift
variable {k : ℕ}

def reward (D : Input) (i l : Fin (k+1)) (H : ℝ) (v : Work k) :=
  cost D i l H v + D.load * coord H v 0

def debt (D : Input) (i l : Fin (k+1)) (H : ℝ) (v : Work k) :=
  pot D i l H v + cost D i l H v

def total (D : Input) (i l : Fin (k+1)) (H : ℝ) (v : Work k) :=
  debt D i l H v + D.load * coord H v 0

variable (D : Input) (ha : 0 < D.load) (i l : Fin (k+1)) (H : ℝ)
include ha

lemma reward_nn (v : Work k) : 0 ≤ reward D i l H v :=
  add_nonneg (cost_nn D ha _ _ _ _) (mul_nonneg ha.le (coord_nn _ _ _))

lemma reward_mono : Monotone (reward D i l H) := fun _ _ h =>
  add_le_add (cost_mono D ha i l H h) (mul_le_mul_of_nonneg_left (coord_mono _ h _) ha.le)

lemma debt_meas : Measurable (debt D i l H) :=
  (pot_meas D ha i l H).add (cost_meas D ha i l H)
lemma debt_nn (v : Work k) : 0 ≤ debt D i l H v :=
  add_nonneg (pot_nn D ha _ _ _ _) (cost_nn D ha _ _ _ _)
lemma debt_mono : Monotone (debt D i l H) := fun _ _ h =>
  add_le_add (pot_mono D ha i l H h) (cost_mono D ha i l H h)
lemma total_meas : Measurable (total D i l H) :=
  (debt_meas D ha i l H).add (measurable_const.mul (coord_meas _ _))
lemma total_nn (v : Work k) : 0 ≤ total D i l H v :=
  add_nonneg (debt_nn D ha _ _ _ _) (mul_nonneg ha.le (coord_nn _ _ _))
lemma total_mono : Monotone (total D i l H) := fun _ _ h =>
  add_le_add (debt_mono D ha i l H h) (mul_le_mul_of_nonneg_left (coord_mono _ h _) ha.le)

theorem drain (hil : i.val + 1 = l.val) (hm : D.load = (l.val:ℝ)) (hH : 0 ≤ H)
    (v : Work k) (s u t : ℝ) (hu : 0 ≤ u) (hut : u ≤ t) :
    let a := kw v (s,u)
    let b := kw v (s,t)
    (t-u)*(reward D i l H b - D.load * scale D l H a) ≤
      pot D i l H a - pot D i l H b := by
  let a := kw v (s,u)
  let b := kw v (s,t)
  have he : b ≤ a := kw_anti v s hut
  have hc : reward D i l H b - D.load * scale D l H a =
      ∑ j ∈ Finset.Iic i, (D.charge (coord H b l) (coord H b j) +
        coord H b 0 - scale D l H a) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, prefix_const i l hil,
      prefix_const i l hil, reward, cost, hm]
  change (t-u)*(reward D i l H b - D.load * scale D l H a) ≤ _
  rw [hc, Finset.mul_sum, pot, pot, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjl : j ≤ l := (Finset.mem_Iic.mp hj).trans (Fin.le_def.mpr (by omega))
  have hh := D.energy_drain ha (coord_nn H b l) (coord_mono H he l)
    (coord_nn H b j) (coord_mono H he j) (coord_sorted H b hjl) (sub_nonneg.mpr hut)
    (fun h => coord_drop v s H l hu hut h hH)
    (fun h => coord_drop v s H j hu hut h hH)
  exact (mul_le_mul_of_nonneg_left
    (sub_le_sub (add_le_add le_rfl (coord_sorted H b (Fin.zero_le j))) le_rfl)
    (sub_nonneg.mpr hut)).trans hh


theorem gap_average (hil : i.val + 1 = l.val) (hm : D.load = (l.val:ℝ)) (hH : 0 ≤ H)
    (v : Work k) (s : ℝ) :
    (∫ t, total D i l H (kw v (s,t)) ∂gap) ≤
      pot D i l H (kw v (s,0)) + D.load * ∫ t, scale D l H (kw v (s,t)) ∂gap := by
  let f := fun t => pot D i l H (kw v (s,t))
  let r := fun t => reward D i l H (kw v (s,t))
  let b := fun t => D.load * scale D l H (kw v (s,t))
  have hf : Antitone f := (pot_mono D ha i l H).comp_antitone (kw_anti v s)
  have hr : Antitone r := (reward_mono D ha i l H).comp_antitone (kw_anti v s)
  have hb : Antitone b := fun _ _ h => mul_le_mul_of_nonneg_left
    (scale_mono D ha l H (kw_anti v s h)) ha.le
  have hh := gap_drain_lower hf hr hb (fun _ => pot_nn D ha _ _ _ _)
    (fun _ => reward_nn D ha _ _ _ _) (fun _ => mul_nonneg ha.le (scale_nn D ha _ _ _))
    (drain D ha i l H hil hm hH v s)
  have he (t : ℝ) : total D i l H (kw v (s,t)) = f t + r t := add_assoc _ _ _
  have hi : Integrable f gap := gap_int (pot_meas D ha i l H) (pot_nn D ha i l H)
    (pot_mono D ha i l H) v s
  have hj : Integrable r gap := bounded_int hr.measurable (fun _ => reward_nn D ha _ _ _ _)
    (fun t => reward_mono D ha i l H (kw_nonpos v s t))
  simp_rw [he]
  rw [integral_add hi hj]
  dsimp only [b] at hh
  rw [integral_const_mul] at hh
  change _ ≤ f 0 + _
  linarith only [hh]

lemma total_int (hil : i.val + 1 = l.val) (hm : D.load = (l.val:ℝ)) (v : Work k) :
    Integrable (fun z => total D i l H (kw v z)) D.marks := by
  have hi := (service_average D ha i l H hil hm v).1
  have hj := (integrable_const (μ := D.G) (coord H v l)).add D.finiteMean
  have hk := (integrable_const (μ := D.G) (coord H v 0)).add D.finiteMean
  apply after_int D (total_meas D ha i l H) (total_nn D ha i l H) (total_mono D ha i l H)
    v ((hi.add ((hj.const_mul (1+D.load)).const_mul (l.val:ℝ))).add (hk.const_mul D.load))
  intro s
  exact add_le_add (add_le_add le_rfl ((cost_le D ha i l H hil _).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (coord_kw_le l H v s 0)
      (by positivity)) (by positivity)))) (mul_le_mul_of_nonneg_left (coord_kw_le 0 H v s 0) ha.le)

lemma scale_int (v : Work k) :
    Integrable (fun z => scale D l H (kw v z)) D.marks := by
  have hj := (integrable_const (μ := D.G) (coord H v l)).add D.finiteMean
  apply after_int D (scale_meas D ha l H) (scale_nn D ha l H) (scale_mono D ha l H)
    v (hj.const_mul D.load)
  exact fun s => (D.phi_le ha (coord_nn _ _ _)).trans
    (mul_le_mul_of_nonneg_left (coord_kw_le l H v s 0) ha.le)

theorem conditional_drift (hil : i.val + 1 = l.val) (hm : D.load = (l.val:ℝ)) (hH : 0 ≤ H)
    (v : Work k) :
    (∫ z, total D i l H (kw v z) ∂D.marks) ≤
      debt D i l H v + noise D * scale D l H v +
      D.load * ∫ z, scale D l H (kw v z) ∂D.marks := by
  obtain ⟨hp, hu⟩ := service_average D ha i l H hil hm v
  have hi := total_int D ha i l H hil hm v
  have hj := scale_int D ha l H v
  unfold Input.marks at hi hj ⊢
  rw [integral_prod _ hi, integral_prod _ hj]
  have hh := integral_mono hi.integral_prod_left
    (hp.add (hj.integral_prod_left.const_mul D.load)) (fun s => gap_average D ha i l H hil hm hH v s)
  simp only [Pi.add_apply] at hh
  rw [integral_add hp (hj.integral_prod_left.const_mul D.load), integral_const_mul] at hh
  exact hh.trans (add_le_add hu le_rfl)

end MGkQueue.CriticalShift
