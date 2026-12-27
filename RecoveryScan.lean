module

public import RecoveryRows

@[expose] public section

/-!
# Scan all pairs of cutoff parameters and quadrature stages

All valid enclosures at precision p are intersected. No uniformity of
the rate of convergence of any of the rational inputs is assumed.
-/

open Filter Topology
open scoped ENNReal
namespace MGkQueue.RationalGrid.Recovery

def scan (d : Oracle) (k m : ℕ) (c : Bool) (W : Name) : Name := fun p =>
  Box.scan (fun i => row d k m c W (Nat.unpair i).1 (Nat.unpair i).2 p) p

variable {D : Input} {d : Oracle} {k m j : ℕ} {c : Bool} {W : Name}
    (hd : Presents d D) (hs : D.load < capacity k) (hc : Regime D m c)
    (hw : Names W (normalizedMean D k))

include hd hs hc hw

lemma row_close (hj : 0 < trial D k j) (n : ℕ) {a b : ℝ}
    (ha : a < (D.testLower (k+1) n).toReal)
    (hb : (D.testLower (k+1) n).toReal + (edge D k j n).toReal < b) :
    ∀ᶠ p in atTop, (row d k m c W j n p).ok = true ∧
      a < ((row d k m c W j n p).lo:ℝ) ∧ ((row d k m c W j n p).hi:ℝ) < b := by
  have ht := check_spec hd hs hc j
  have hl := lower_spec hd hc k n
  have he := width_spec hd hs (trial_spec hj).1 (trial_spec hj).2 hw (normalizedMean_nn D k) hc n
  filter_upwards [ht.ready, ht.lower.eventually (lt_mem_nhds hj), hl.ready, he.ready,
    hl.lower.eventually (lt_mem_nhds ha), (hl.upper.add he.upper).eventually (gt_mem_nhds hb)]
    with p ho hp h₁ h₂ h₃ h₄
  have hpass : 0 < (check d k (active m c) j p).lo := Rat.cast_pos.mp hp
  simp only [row, if_pos (And.intro ho hpass), h₁, h₂, Bool.and_self, Rat.cast_add]
  exact ⟨trivial, h₃, h₄⟩

variable (hi : (fcfs k).meanWait ((fcfs k).stationary D) ≠ ⊤)
include hi

lemma row_sound (j n p : ℕ) (ho : (row d k m c W j n p).ok = true) :
    ((row d k m c W j n p).lo:ℝ) ≤ (D.testIntegral (k+1)).toReal ∧
    (D.testIntegral (k+1)).toReal ≤ ((row d k m c W j n p).hi:ℝ) := by
  simp only [row] at ho ⊢
  split at ho
  · rename_i hpass
    rw [if_pos hpass]
    have hj : 0 < trial D k j := lt_of_lt_of_le (Rat.cast_pos.mpr hpass.2)
      ((check_spec hd hs hc j).sound p hpass.1).1
    obtain ⟨h₁,h₂⟩ := (Bool.and_eq_true _ _).mp ho
    have hl := (lower_spec hd hc k n).sound p h₁
    have he := (width_spec hd hs (trial_spec hj).1 (trial_spec hj).2 hw
      (normalizedMean_nn D k) hc n).sound p h₂
    have hb := row_bounds hs hi hj n
    simp only [Rat.cast_add]
    exact ⟨hl.1.trans hb.1, hb.2.trans (add_le_add hl.2 he.2)⟩
  · cases ho

theorem scan_spec : Names (scan d k m c W) (D.testIntegral (k+1)).toReal := by
  obtain ⟨j,hj⟩ := (trial_eventually hs hc.positive).exists
  apply names_scan (f := fun i => row d k m c W (Nat.unpair i).1 (Nat.unpair i).2)
  · intro i p hp
    exact row_sound hd hs hc hw hi _ _ p hp
  · intro a ha
    obtain ⟨n,hn⟩ := ((lower_limit hs hi).eventually (lt_mem_nhds ha)).exists
    refine ⟨Nat.pair j n, ?_⟩
    rw [Nat.unpair_pair]
    exact (row_close hd hs hc hw hj n hn (lt_add_one _)).mono (fun _ h => ⟨h.1,h.2.1⟩)
  · intro b hb
    obtain ⟨n,hn⟩ := ((upper_limit hs hi hj).eventually (gt_mem_nhds hb)).exists
    refine ⟨Nat.pair j n, ?_⟩
    rw [Nat.unpair_pair]
    exact (row_close hd hs hc hw hj n (sub_one_lt _) hn).mono (fun _ h => ⟨h.1,h.2.2⟩)

end MGkQueue.RationalGrid.Recovery

