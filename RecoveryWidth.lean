module

public import RecoveryGrid

@[expose] public section

/-!
# Rational endpoints for the two scalar service tests

The finite part is a right-endpoint sum of the appropriate integrand.
The tail estimate uses a single capped table and a finite mean name,
in normalized time. The critical case needs a second auxiliary cutoff
but requires no additional stationary quantities.
-/

open Filter Topology
open scoped ENNReal
namespace MGkQueue.RationalGrid.Recovery

def integrand (d : Oracle) (k m : ℕ) (c : Bool) : Oracle := fun b p =>
  let t := if c then criticalD d b p else d b p
  t.power (k+1-m)

def lower (d : Oracle) (k m : ℕ) (c : Bool) (n : ℕ) :=
  Mean.right (integrand d k m c) (1/(n+1:ℚ)) ((n+1)^2)

def quadrature (d : Oracle) (k m : ℕ) (c : Bool) (n : ℕ) : Name := fun p =>
  Box.point 1 / panels n p * integrand d k m c 0 p

def ordinary (d : Oracle) (k m q h B n : ℕ) (W : Name) : Name := fun p =>
  factor d k (k+1-m) p * rank d k m q h B n W (panels n) p

def criticalCut (d : Oracle) (n : ℕ) : Name := fun p =>
  panels n p / moment d (n+1:ℚ) p / Box.point 2

def critical (d : Oracle) (k m q h B n : ℕ) (W : Name) : Name := fun p =>
  let H := criticalCut d n
  let Y := cut d k m q h n W H
  Box.point 2 * factor d k (k+1-m) p *
    (prefixCoeff d k m p * rank d k (m-1) q h B n W Y p +
      probeCoeff d p * Y p * probe d k m W H p)

def remainder (d : Oracle) (k m : ℕ) (c : Bool) (q h B n : ℕ) (W : Name) : Name :=
  let t := if c then critical d k m q h B n W else ordinary d k m q h B n W
  fun p => max (t p) (Box.point 0)

def width (d : Oracle) (k m : ℕ) (c : Bool) (q h B n : ℕ) (W : Name) : Name := fun p =>
  quadrature d k m c n p + remainder d k m c q h B n W p

variable {D : Input} {d : Oracle} {k m q h B : ℕ} {c : Bool} (hd : Presents d D)

include hd

lemma integrand_spec (hc : Regime D m c) (k : ℕ) (b : ℚ) (hb : 0 ≤ b) :
    Names (integrand d k m c b) (D.testFunction (k+1) b) := by
  simp only [Input.testFunction, if_neg hc.positive.ne', hc.index, hc.critical]
  cases c
  · exact (hd b hb).power _
  · exact (criticalD_spec hd hc.positive hb).power _

lemma lower_spec (hc : Regime D m c) (k n : ℕ) :
    Names (lower d k m c n) (D.testLower (k+1) n).toReal := by
  have he := Mean.right_spec (b := 1/(n+1:ℚ)) (by positivity)
    (integrand_spec hd hc k) ((n+1)^2)
  rw [Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] at he
  rw [Input.testLower, ENNReal.toReal_ofReal (rightSum.nonneg (by positivity)
    (fun x _ => D.testFunction_nn _ x) _)]
  exact he

lemma quadrature_spec (hc : Regime D m c) (k n : ℕ) :
    Names (quadrature d k m c n) (D.testMeshError (k+1) n).toReal := by
  have hf := integrand_spec hd hc k 0 le_rfl
  rw [Rat.cast_zero] at hf
  rw [Input.testMeshError, ENNReal.toReal_ofReal
    (mul_nonneg (by positivity) (D.testFunction_nn _ _))]
  exact (Names.one.div (panels_spec n) (by positivity)).mul hf

lemma criticalCut_spec (ha : 0 < D.load) (n : ℕ) :
    Names (criticalCut d n) (D.invPhi (n+1:ℝ) / 2) := by
  have hm := moment_spec hd ha (show 0 ≤ (n+1:ℚ) by positivity)
  rw [Rat.cast_add, Rat.cast_natCast, Rat.cast_one] at hm
  exact ((panels_spec n).div hm (D.scaleMean_pos ha _)).div two (by norm_num)

variable (hs : D.load < capacity k) (ht : TailOnly.test D.tail k q h ≤ 1/2)
  (hB : D.recoveryPass B) {W : Name} {w : ℝ} (hw : Names W w) (hn : 0 ≤ w)
include hs ht hB hw hn

lemma ordinary_spec (hc : Regime D m false) (n : ℕ) :
    Names (ordinary d k m q h B n W)
      (D.tailRecovery k m B (D.recoveryTheta B) (D.gridTail k)
        (TailOnly.error D.tail k q h) n w (n+1:ℝ)) :=
  (factor_spec hd k _).mul (rank_spec hd hs ht hc hB n hw hn (panels_spec n) (by positivity))

lemma critical_spec (hc : Regime D m true) (n : ℕ) :
    Names (critical d k m q h B n W)
      (D.criticalRecovery k m B (D.recoveryTheta B) (D.gridTail k)
        (TailOnly.error D.tail k q h) n w (D.invPhi (n+1:ℝ)/2)) := by
  have T := TailOnly.table D (fcfs k) hs ht
  have hH := criticalCut_spec hd hc.positive n
  have hp := half_pos (D.invPhi_pos hc.positive (by positivity : 0 < (n+1:ℝ)))
  have hY := cut_spec hd hs ht m n hw hn hH hp
  have hy := T.converseCut_pos n hp (D.rankProbe_nn k m hn hp)
  have he := (prefixCoeff_spec hd k m).mul (rank_spec hd hs ht hc hB n hw hn hY hy)
  have hu := ((probeCoeff_spec hd).mul hY).mul (probe_spec hd k m hw hH hp)
  exact (two.mul (factor_spec hd k _)).mul (he.add hu)

lemma remainder_spec (hc : Regime D m c) (n : ℕ) :
    Names (remainder d k m c q h B n W)
      (D.testRecovery k B (D.gridTail k) (TailOnly.error D.tail k q h) n w).toReal := by
  simp only [Input.testRecovery, if_neg hc.positive.ne', hc.index, hc.critical]
  cases c
  · rw [if_neg (by decide : ¬ false = true), ENNReal.toReal_ofReal']
    exact (ordinary_spec hd hs ht hB hw hn hc n).maxOf Names.zero
  · rw [if_pos rfl, ENNReal.toReal_ofReal']
    exact (critical_spec hd hs ht hB hw hn hc n).maxOf Names.zero

lemma width_spec (hc : Regime D m c) (n : ℕ) :
    Names (width d k m c q h B n W)
      (D.testMeshError (k+1) n +
        D.testRecovery k B (D.gridTail k) (TailOnly.error D.tail k q h) n w).toReal := by
  rw [ENNReal.toReal_add (show D.testMeshError (k+1) n ≠ ⊤ from ENNReal.ofReal_ne_top) (D.testRecovery_finite _ _ _ _ _ _)]
  exact (quadrature_spec hd hc k n).add (remainder_spec hd hs ht hB hw hn hc n)

end MGkQueue.RationalGrid.Recovery

