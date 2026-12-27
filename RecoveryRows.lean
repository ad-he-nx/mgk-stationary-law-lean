module

public import RecoveryWidth

@[expose] public section

/-!
# Certifying the converse parameters and both endpoints

Use the same natural number j for the two stability-test indices and
the service cap. All sufficiently large j pass. Once j has passed,
the separate quadrature and history index n may increase without changing j.
-/

open Filter Topology MeasureTheory
open scoped ENNReal
namespace MGkQueue.RationalGrid.Recovery

def check (d : Oracle) (k l j : ℕ) : Name := fun p =>
  min (Box.point (1/2) - test d k j j p) (margin d l j p)

/-- A finite candidate. Failed scalar tests defer evaluation of the table. -/
def row (d : Oracle) (k m : ℕ) (c : Bool) (W : Name) (j n : ℕ) : Name := fun p =>
  let t := check d k (active m c) j p
  if t.ok = true ∧ 0 < t.lo then
    let a := lower d k m c n p
    let e := width d k m c j j j n W p
    ⟨a.lo, a.hi + e.hi, a.ok && e.ok⟩
  else Box.fail

noncomputable section

def trial (D : Input) (k j : ℕ) :=
  min (1/2 - TailOnly.test D.tail k j j) (D.transferMean j - D.recoveryIndex)

def normalizedMean (D : Input) (k : ℕ) :=
  ∫ v, (fcfs k).W v ∂(fcfs k).stationary D

def edge (D : Input) (k j n : ℕ) :=
  D.testMeshError (k+1) n + D.testRecovery k j (D.gridTail k) (TailOnly.error D.tail k j j)
    n (normalizedMean D k)

variable {D : Input} {d : Oracle} {k m j : ℕ} {c : Bool} {W : Name}

lemma normalizedMean_nn (D : Input) (k : ℕ) : 0 ≤ normalizedMean D k :=
  integral_nonneg (fcfs k).W_nn

lemma edge_finite (D : Input) (k j n : ℕ) : edge D k j n ≠ ⊤ :=
  ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, D.testRecovery_finite _ _ _ _ _ _⟩

lemma check_spec (hd : Presents d D) (hs : D.load < capacity k) (hc : Regime D m c) (j : ℕ) :
    Names (check d k (active m c) j) (trial D k j) := by
  have hh : Names (fun _ => Box.point (1/2)) (1/2) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using! Names.point (1/2)
  rw [trial, hc.recoveryIndex]
  exact (hh.sub (test_spec hd hs j j)).minOf (margin_spec hd _ _)

lemma trial_eventually (hs : D.load < capacity k) (ha : 0 < D.load) :
    ∀ᶠ j in atTop, 0 < trial D k j := by
  obtain ⟨q,h,hqh⟩ := D.levelBound_nat k hs
  rw [← TailOnly.test_eq] at hqh
  have hc := (div_lt_one (cap_pos k)).mpr hs
  have hr := div_nonneg D.load_nn (cap_pos k).le
  filter_upwards [eventually_ge_atTop q, eventually_ge_atTop h, D.recoveryPass_eventually]
    with j hq hj hb
  refine lt_min (sub_pos.mpr (lt_of_le_of_lt ?_ hqh)) (sub_pos.mpr (hb.resolve_left ha.ne'))
  simp only [TailOnly.test, D.tail_zero]
  exact add_le_add (div_le_div_of_nonneg_right (D.rank_tail_anti (Nat.cast_le.mpr hj))
    (sub_nonneg.mpr hc.le)) (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr hc.le hq) D.load_nn)

lemma trial_spec (hj : 0 < trial D k j) :
    TailOnly.test D.tail k j j ≤ 1/2 ∧ D.recoveryPass j := by
  have h := lt_min_iff.mp hj
  exact ⟨(sub_pos.mp h.1).le, Or.inr (sub_pos.mp h.2)⟩

variable (hs : D.load < capacity k)
    (hi : (fcfs k).meanWait ((fcfs k).stationary D) ≠ ⊤)

include hs hi

lemma row_bounds (hj : 0 < trial D k j) (n : ℕ) :
    (D.testLower (k+1) n).toReal ≤ (D.testIntegral (k+1)).toReal ∧
    (D.testIntegral (k+1)).toReal ≤
      (D.testLower (k+1) n).toReal + (edge D k j n).toReal := by
  have hq := D.test_quadrature (k+1) n
  obtain ⟨ht,hb⟩ := trial_spec hj
  have h := (fcfs k).testRecovery_bound D hs hi (TailOnly.table D _ hs ht) hb le_rfl n
  have hle : D.testIntegral (k+1) ≤ D.testLower (k+1) n + edge D k j n :=
    hq.2.trans (add_le_add le_rfl (add_le_add le_rfl h))
  have hl : D.testLower (k+1) n ≠ ⊤ := ENNReal.ofReal_ne_top
  have hu := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hl, edge_finite D k j n⟩) hle
  rw [ENNReal.toReal_add hl (edge_finite _ _ _ _)] at hu
  exact ⟨ENNReal.toReal_mono (((fcfs k).meanWait_iff_test D hs).mp hi)
    (le_self_add.trans hq.1), hu⟩

lemma lower_limit :
    Tendsto (fun n => (D.testLower (k+1) n).toReal) atTop (𝓝 (D.testIntegral (k+1)).toReal) := by
  have he := ((fcfs k).meanWait_iff_test D hs).mp hi
  exact (ENNReal.tendsto_toReal he).comp (D.testLower_limit he)

lemma upper_limit (hj : 0 < trial D k j) :
    Tendsto (fun n => (D.testLower (k+1) n).toReal + (edge D k j n).toReal) atTop
      (𝓝 (D.testIntegral (k+1)).toReal) := by
  have T := TailOnly.table D (fcfs k) hs (trial_spec hj).1
  have he : Tendsto (edge D k j) atTop (𝓝 0) := by
    have hu := (fcfs k).testRecovery_limit D hs hi T j
      (W := fun _ => normalizedMean D k) (fun _ => normalizedMean_nn D k) tendsto_const_nhds
    simpa only [add_zero] using! (D.testMeshError_limit (k+1)).add hu
  simpa only [ENNReal.toReal_zero, add_zero] using!
    (lower_limit hs hi).add ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he)

end
end MGkQueue.RationalGrid.Recovery

