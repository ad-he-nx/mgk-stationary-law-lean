module

public import TestSeriesLimit
public import Recovery

@[expose] public section

/-!
# Rational lower estimates for the extended service test

The supplied load class selects the integrand. A noninteger load's
floor is read only after the load enclosure identifies it. Each finite
right sum is refined independently. The convergence proof allows an
infinite integral and uses no name for the waiting mean.
-/

open Filter Topology
open scoped ENNReal
namespace MGkQueue.RationalGrid.TestSeries

/-- Name of one finite right sum. K counts all servers. Check the
rank before raising a tail to K − m, so a failed stability check
cannot silently substitute a zeroth power. -/
def row (c : Mean.LoadCase) (d : Oracle) (K n : ℕ) : Name :=
  match c with
  | .zero => fun _ => Box.point 0
  | .critical m => if m < K then Recovery.lower d (K-1) m true n else fun _ => Box.fail
  | .between => fun p =>
    let a := d 0 p
    if Mean.ready a ∧ Mean.lowerRank a < K then Recovery.lower d (K-1) (Mean.lowerRank a) false n p
    else Box.fail

/-- Existence of a finite precision for each row, with no tail estimate. -/
def Ready (c : Mean.LoadCase) (d : Oracle) (K : ℕ) : Prop :=
  ∀ n : ℕ, ∃ p, fine (row c d K n) (tolerance n) p

/-- The termination argument is erased. Negative lower endpoints are
replaced by zero. No upper estimate on the full integral enters. -/
def lower (c : Mean.LoadCase) (d : Oracle) (K : ℕ) (h : Ready c d K) (n : ℕ) : ℚ :=
  max 0 (enclose (row c d K n) (tolerance n) (h n)).lo

variable {K : ℕ} {A : Data} {d : Oracle} {c : Mean.LoadCase}

lemma between_spec {D : Input} (hd : Presents d D) (ha : (⌊D.load⌋₊:ℝ) < D.load)
    (k n : ℕ) (hs : D.load < ((k+1:ℕ):ℝ)) : Names (row .between d (k+1) n) (D.testLower (k+1) n).toReal := by
  have hc : Recovery.Regime D ⌊D.load⌋₊ false :=
    ⟨(Nat.cast_nonneg _).trans_lt ha, rfl, by simp only [ha.ne', Bool.false_eq_true]⟩
  have hn := Recovery.lower_spec hd hc k n
  have he (p : ℕ) (hp : Mean.ready (d 0 p)) :
      row .between d (k+1) n p = Recovery.lower d k ⌊D.load⌋₊ false n p := by
    have hi := (Mean.ready_spec hd p hp).1
    have hm : Mean.lowerRank (d 0 p) < k+1 := by
      rw [hi]
      exact Nat.cast_lt.mp ((Nat.floor_le D.load_nn).trans_lt hs)
    simp only [row, if_pos (And.intro hp hm), Nat.add_sub_cancel]
    rw [hi]
  have hr := Recovery.ready_eventually hd ha
  refine ⟨?_, ?_, hn.lower.congr' ?_, hn.upper.congr' ?_⟩
  · intro p hp
    by_cases h : Mean.ready (d 0 p)
    · rw [he p h] at hp ⊢
      exact hn.sound p hp
    · simp [row, h, Box.fail] at hp
  · filter_upwards [hr, hn.ready] with p hp hv
    rwa [he p hp]
  · filter_upwards [hr] with p hp
    rw [he p hp]
  · filter_upwards [hr] with p hp
    rw [he p hp]

theorem row_spec (hK : 0 < K) (hs : A.offered < (K:ℝ)) (hd : Presents d A.input)
    (hc : c.matchesLoad A.offered) (n : ℕ) :
    Names (row c d K n) (A.input.testLower K n).toReal := by
  rw [← A.load_eq] at hc
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  cases c with
  | zero =>
    change A.input.load = 0 at hc
    simp only [row, Input.testLower, Input.testFunction, if_pos hc, rightSum,
      Finset.sum_const_zero, mul_zero, ENNReal.ofReal_zero, ENNReal.toReal_zero]
    exact Names.zero
  | between => exact between_spec hd hc k n (A.load_eq.trans_lt hs)
  | critical m =>
    have hp : 0 < A.input.load := by rw [hc.2]; exact Nat.cast_pos.mpr hc.1
    have hf : ⌊A.input.load⌋₊ = m := by rw [hc.2, Nat.floor_natCast]
    have h : Recovery.Regime A.input m true := ⟨hp,hf,iff_of_true hc.2 rfl⟩
    have hm : m < k+1 := Nat.cast_lt.mp (hc.2.symm.trans_lt (A.load_eq.trans_lt hs))
    rw [row, if_pos hm]
    exact Recovery.lower_spec hd h k n

theorem ready (hK : 2 ≤ K) (hs : A.offered < (K:ℝ))
    (hd : Presents d A.input) (hc : c.matchesLoad A.offered) : Ready c d K :=
  fun n => ((row_spec (K:=K) (by omega) hs hd hc n).refines (tolerance_pos n)).exists

lemma lower_bounds (hK : 0 < K) (hs : A.offered < (K:ℝ)) (hd : Presents d A.input)
    (hc : c.matchesLoad A.offered) (h : Ready c d K) (n : ℕ) :
    A.input.testLower K n - ENNReal.ofReal (tolerance n) ≤
      ENNReal.ofReal (lower c d K h n) ∧
    ENNReal.ofReal (lower c d K h n) ≤ A.input.testLower K n := by
  obtain ⟨_,hl,hu,hw⟩ := enclose_spec (row_spec hK hs hd hc n) _ (h n)
  have he := (Rat.cast_lt (K := ℝ)).mpr hw
  rw [Rat.cast_sub] at he
  have hn : A.input.testLower K n ≠ ⊤ := ENNReal.ofReal_ne_top
  unfold lower
  rw [Rat.cast_max, Rat.cast_zero, ← ENNReal.ofReal_toReal hn,
    ← ENNReal.ofReal_sub _ (Rat.cast_nonneg.mpr (tolerance_pos n).le)]
  exact ⟨ENNReal.ofReal_le_ofReal (le_trans (by linarith only [hu, he]) (le_max_right _ _)),
    ENNReal.ofReal_le_ofReal (max_le ENNReal.toReal_nonneg hl)⟩

/-- Finite lower estimates converge to the test integral in the extended
nonnegative reals. In particular every finite target is eventually
exceeded if the service test diverges. -/
theorem lower_spec (hK : 2 ≤ K) (hs : A.offered < (K:ℝ))
    (hd : Presents d A.input) (hc : c.matchesLoad A.offered) (h : Ready c d K) :
    (∀ n, ENNReal.ofReal (lower c d K h n) ≤ A.input.testIntegral K) ∧
    Tendsto (fun n => ENNReal.ofReal (lower c d K h n)) atTop (𝓝 (A.input.testIntegral K)) := by
  have hb := lower_bounds (by omega) hs hd hc h
  have hu := A.input.testLower_extended K
  have he := ENNReal.tendsto_ofReal tolerance_limit
  rw [ENNReal.ofReal_zero] at he
  have hl := ENNReal.Tendsto.sub hu he (.inr ENNReal.zero_ne_top)
  rw [tsub_zero] at hl
  exact ⟨fun n => (hb n).2.trans (A.input.testLower_le K n),
    hl.squeeze hu (fun n => (hb n).1) (fun n => (hb n).2)⟩

end MGkQueue.RationalGrid.TestSeries
