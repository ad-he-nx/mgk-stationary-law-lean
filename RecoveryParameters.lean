module

public import RecoveryRoot
public import ConverseEvaluation

@[expose] public section

/-!
# Names of the service parameters used in the converse

Both positive-load cases use the largest integer strictly below the
load as their transfer rank. A strict margin on a truncated service
mean is the only additional scalar check.
-/

open Filter Topology
open scoped ENNReal
namespace MGkQueue.RationalGrid.Recovery

/-- Only positive loads reach the transfer formulas. The Boolean is
true at integer load. -/
structure Regime (D : Input) (m : ℕ) (c : Bool) : Prop where
  positive : 0 < D.load
  index : ⌊D.load⌋₊ = m
  critical : D.load = (m:ℝ) ↔ c = true

def active (m : ℕ) (c : Bool) := if c then m-1 else m

variable {D : Input} {d : Oracle} {m k : ℕ} {c : Bool}

lemma Regime.recoveryIndex (h : Regime D m c) :
    D.recoveryIndex = active m c := by
  simp only [Input.recoveryIndex, h.index, h.critical, active]

lemma load_spec (hd : Presents d D) : Names (d 0) D.load := by
  simpa only [Rat.cast_zero, Input.tail_zero] using! hd 0 le_rfl

def capMean (d : Oracle) (B : ℕ) : Name := fun p => d 0 p - d B p

def margin (d : Oracle) (l B : ℕ) : Name := fun p => capMean d B p - Box.point l

def theta (d : Oracle) (l B : ℕ) : Name := fun p =>
  min (Box.point 1) (margin d l B p / (Box.point l + Box.point 1))

def transfer (d : Oracle) (l B : ℕ) : Name := fun p =>
  let b := capMean d B p
  let t := theta d l B p
  b / t / (b - Box.point l * (Box.point 1 + t))

lemma capMean_spec (hd : Presents d D) (B : ℕ) :
    Names (capMean d B) (D.transferMean B) := by
  rw [D.transferMean_eq (Nat.cast_nonneg B)]
  have he := hd B (by positivity)
  rw [Rat.cast_natCast] at he
  exact (load_spec hd).sub he

lemma margin_spec (hd : Presents d D) (l B : ℕ) :
    Names (margin d l B) (D.transferMean B - l) :=
  (capMean_spec hd B).sub (Names.nat l)

lemma theta_spec (hd : Presents d D) (hc : Regime D m c) (B : ℕ) :
    Names (theta d (active m c) B) (D.recoveryTheta B) := by
  rw [Input.recoveryTheta, hc.recoveryIndex]
  exact Names.one.minOf ((margin_spec hd _ _).div ((Names.nat _).add Names.one)
    (by positivity))

lemma transfer_spec (hd : Presents d D) (hc : Regime D m c) {B : ℕ} (hB : D.recoveryPass B) :
    Names (transfer d (active m c) B) (D.transferFactor (active m c) B (D.recoveryTheta B)) := by
  obtain ⟨ht,_,hb⟩ := D.recoveryTheta_spec hc.positive hB
  rw [hc.recoveryIndex] at hb
  have hn := theta_spec hd hc B
  have hm := capMean_spec hd B
  exact (hm.div hn ht).div (hm.sub ((Names.nat _).mul (Names.one.add hn))) (sub_pos.mpr hb)

def factor (d : Oracle) (k : ℕ) : ℕ → Name
  | 0 => fun _ => Box.point 1
  | r+1 => fun p => factor d k r p * (Box.point (k+1:ℕ) + d 0 p) * (Box.point 2).power (r+1)

def coeff (d : Oracle) (r : ℕ) : Name := fun p =>
  let a := d 0 p
  a * Box.sum (fun i => a.power i) r

def prefixCoeff (d : Oracle) (k m : ℕ) : Name := fun p =>
  let a := d 0 p
  let e := factor d k (k+1-m+1) p + a * coeff d (k+1-m) p
  (Box.point 4 + Box.point 10 * a) * a + Box.point 8 * e

def probeCoeff (d : Oracle) : Name := fun p =>
  let a := d 0 p
  (Box.point 4 + Box.point 10 * a) * a + Box.point 8 * a

lemma two : Names (fun _ => Box.point 2) 2 := by simpa using! Names.point 2
lemma four : Names (fun _ => Box.point 4) 4 := by simpa using! Names.point 4
lemma eight : Names (fun _ => Box.point 8) 8 := by simpa using! Names.point 8
lemma ten : Names (fun _ => Box.point 10) 10 := by simpa using! Names.point 10

lemma factor_spec (hd : Presents d D) (k r : ℕ) :
    Names (factor d k r) (D.rankFactor k r) := by
  induction r with
  | zero => rw [Input.rankFactor]; exact Names.one
  | succ r ih =>
    rw [Input.rankFactor]
    exact (ih.mul ((Names.nat (k+1)).add (load_spec hd))).mul (two.power _)

lemma coeff_spec (hd : Presents d D) (r : ℕ) :
    Names (coeff d r) (D.rankCoeff r (1/2) 0) := by
  have ha := load_spec hd
  simp only [Input.rankCoeff, mul_zero, D.tail_zero]
  exact ha.mul (Names.sum (f := fun i p => (d 0 p).power i)
    (g := fun i => D.load^i) r (fun i _ => ha.power i))

lemma prefixCoeff_spec (hd : Presents d D) (k m : ℕ) :
    Names (prefixCoeff d k m) (D.prefixFactor k m) := by
  have ha := load_spec hd
  have he := (factor_spec hd k (k+1-m+1)).add (ha.mul (coeff_spec hd (k+1-m)))
  exact ((four.add (ten.mul ha)).mul ha).add (eight.mul he)

lemma probeCoeff_spec (hd : Presents d D) : Names (probeCoeff d) D.probeFactor := by
  have ha := load_spec hd
  exact ((four.add (ten.mul ha)).mul ha).add (eight.mul ha)

end MGkQueue.RationalGrid.Recovery

