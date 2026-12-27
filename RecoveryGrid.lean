module

public import RecoveryParameters

@[expose] public section

/-!
# Rational evaluation of a capped mean at a named cutoff

The cutoffs depend on estimates of the service tail. Their rational
enclosures are reused at all terminal nodes of the merged-state table.
-/

open Filter Topology
namespace MGkQueue.RationalGrid.Recovery

private lemma mix_congr {f g : ℕ → Name} {u : ℕ → Name} {p L : ℕ}
    (h : ∀ i, f i p = g i p) : mix L u f p = mix L u g p := by
  unfold mix
  simp_rw [h]

private lemma run_congr {k p : ℕ} (d : Oracle) (h : ℚ) (N C : ℕ)
    {x y : Name} (he : x p = y p) (n : ℕ) (v : QWork k) :
    run d h N C x n v p = run d h N C y n v p := by
  induction n generalizing v with
  | zero =>
    rw [run, run]
    apply mix_congr
    intro i
    simp only [smooth, he]
  | succ n ih =>
    rw [run, run]
    exact mix_congr (fun _ => mix_congr (fun _ => ih _))

def cached (d : Oracle) (k n : ℕ) (x : Name) : Name := fun p =>
  let t := x p
  Frontier.mergedTail d k n (fun _ => t) p

lemma cached_eq (d : Oracle) (k n : ℕ) (x : Name) :
    cached d k n x = Frontier.mergedTail d k n x := by
  funext p
  simp only [cached, Frontier.mergedTail_eq, tail]
  apply run_congr
  rfl

def panels (n : ℕ) : Name := fun _ => Box.point n + Box.point 1

lemma panels_spec (n : ℕ) : Names (panels n) ((n:ℝ)+1) := (Names.nat _).add Names.one

def capped (d : Oracle) (k n : ℕ) (X : Name) : Name := fun p =>
  let b := fun j => X j / panels n j
  b p * Box.sum (fun i => cached d k n (fun j => panels i j * b j) p) (n+1)

def probe (d : Oracle) (k m : ℕ) (W H : Name) : Name := fun p =>
  let h := fun j => H j / Box.point 2
  (tailAt d h p).power (k+1-m) + coeff d (k+1-m) p * (W p / h p)

def cut (d : Oracle) (k m q h n : ℕ) (W H : Name) : Name := fun p =>
  let a := fun j => Box.point 1 / panels n j + error d k q h n j + probe d k m W H j
  min (H p) (root a p).recip

/-- Only one capped waiting grid is used in either load regime. -/
def rank (d : Oracle) (k l q h B n : ℕ) (W H : Name) : Name := fun p =>
  let X := cut d k l q h n W H
  let u := W p - capped d k n X p
  u + transfer d l B p * (u + (X p + Box.point B) * probe d k l W H p)

variable {D : Input} {d : Oracle} {k m q h B : ℕ} {c : Bool}

lemma capped_spec (hd : Presents d D) (k n : ℕ) {X : Name} {x : ℝ} (hx : Names X x) :
    Names (capped d k n X) (rankSum (D.gridTail k) x n) := by
  let b := fun p => X p / panels n p
  have hb : Names b (x/(n+1:ℝ)) := hx.div (panels_spec n) (by positivity)
  have he (i : ℕ) : Names (cached d k n (fun p => panels i p * b p))
      (D.gridTail k n (((i:ℝ)+1)*(x/(n+1:ℝ)))) := by
    rw [cached_eq]
    exact Frontier.mergedTail_spec hd k n ((panels_spec i).mul hb)
  exact hb.mul (Names.sum (f := fun i => cached d k n (fun p => panels i p * b p))
    (g := fun i => D.gridTail k n (((i:ℝ)+1)*(x/(n+1:ℝ)))) (n+1) (fun i _ => he i))

variable {W H : Name} {w x : ℝ}

lemma probe_spec (hd : Presents d D) (k m : ℕ) (hw : Names W w) (hx : Names H x)
    (hp : 0 < x) : Names (probe d k m W H) (D.rankProbe k m w x) := by
  have hh := hx.div two (by norm_num)
  exact ((tailAt_spec hd hh (half_pos hp).le).power (k+1-m)).add
    ((coeff_spec hd (k+1-m)).mul (hw.div hh (half_pos hp)))

variable (hd : Presents d D) (hs : D.load < capacity k) (ht : TailOnly.test D.tail k q h ≤ 1/2)
include hd hs ht

lemma cut_spec (m n : ℕ) (hw : Names W w) (hn : 0 ≤ w) (hx : Names H x) (hp : 0 < x) :
    Names (cut d k m q h n W H) (D.probeCut k m (TailOnly.error D.tail k q h) n w x) := by
  have T := TailOnly.table D (fcfs k) hs ht
  have hb := ((Names.one.div (panels_spec n) (by positivity)).add
    (error_spec hd hs q h n)).add (probe_spec hd k m hw hx hp)
  have he := add_pos_of_pos_of_nonneg (T.rankCut_slope_pos n) (D.rankProbe_nn k m hn hp)
  exact hx.minOf ((root_spec hb he.le).inv (Real.sqrt_pos.mpr he))

lemma rank_spec (hc : Regime D m c) (hB : D.recoveryPass B)
    (n : ℕ) (hw : Names W w) (hn : 0 ≤ w) (hx : Names H x) (hp : 0 < x) :
    Names (rank d k (active m c) q h B n W H)
      (D.rankRecovery k (active m c) B (D.recoveryTheta B) (D.gridTail k)
        (TailOnly.error D.tail k q h) n w x) := by
  have hX := cut_spec hd hs ht (active m c) n hw hn hx hp
  have hu := hw.sub (capped_spec hd k n hX)
  have he := (hX.add (Names.nat B)).mul (probe_spec hd k (active m c) hw hx hp)
  exact hu.add ((transfer_spec hd hc hB).mul (hu.add he))

end MGkQueue.RationalGrid.Recovery

