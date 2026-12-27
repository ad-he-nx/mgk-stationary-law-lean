module

public import BoxScaleTrap
public import BoxScaleScan

@[expose] public section

/-!
# Rational evaluation of the critical service transform

The only oracle is for d at nonnegative rationals. A finite trapezoid
sum encloses M(b). For the composition d(b/M(b)), we use monotonicity
at each rational bracket and keep the sign convention explicit.
-/

open Filter Topology
namespace MGkQueue.RationalGrid

def momentSum (d : Oracle) (b : ℚ) (q : ℕ) : Name := fun p =>
  let h := b / q
  Box.sum (fun j => d (j*h) p + d (((j:ℚ)+1)*h) p) q / Box.point q - d b p

def momentRow (d : Oracle) (b : ℚ) (i : ℕ) : Name := fun p =>
  let v := momentSum d b (i+1) p
  ⟨max (v.lo - b / (4*((i+1:ℕ):ℚ)^2)) 0, v.hi, v.ok⟩

/-- Certified enclosure for M(b). The precision p uses at most p+1
panels in any individual trapezoid calculation. -/
def moment (d : Oracle) (b : ℚ) : Name :=
  if b = 0 then d 0 else fun p => Box.scan (fun i => momentRow d b i p) p

variable {d : Oracle} {D : Input} {b : ℚ}

theorem momentSum_spec (hd : Presents d D) (hb : 0 ≤ b) (q : ℕ) (hq : 0 < q) :
    Names (momentSum d b q) (D.scaleTrap b q) := by
  let h := b / q
  have hh : 0 ≤ h := div_nonneg hb (Nat.cast_nonneg _)
  have he (j : ℕ) : Names (fun p => d (j*h) p + d (((j:ℚ)+1)*h) p)
      (D.tail (j*((b:ℝ)/q)) + D.tail (((j:ℝ)+1)*((b:ℝ)/q))) := by
    have hu := (hd (j*h) (by positivity)).add (hd (((j:ℚ)+1)*h) (by positivity))
    simpa only [h, Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_one]
      using hu
  have hsum := Names.sum
    (f := fun j p => d (j*h) p + d (((j:ℚ)+1)*h) p)
    (g := fun j => D.tail (j*((b:ℝ)/q)) + D.tail (((j:ℝ)+1)*((b:ℝ)/q)))
    q (fun j _ => he j)
  exact (hsum.div (Names.nat q) (Nat.cast_pos.mpr hq)).sub (hd b hb)

theorem moment_spec (hd : Presents d D) (ha : 0 < D.load) (hb : 0 ≤ b) :
    Names (moment d b) (D.scaleMean b) := by
  rcases hb.eq_or_lt with he|hp
  · subst b
    rw [moment, if_pos rfl, Rat.cast_zero, D.scaleMean_zero]
    simpa only [Rat.cast_zero, D.tail_zero] using! hd 0 le_rfl
  rw [moment, if_neg hp.ne']
  have hb' : (0:ℝ) < b := by exact_mod_cast hp
  have hi (i : ℕ) := momentSum_spec hd hp.le (i+1) (by omega)
  apply names_scan (f := momentRow d b)
  · intro i p h
    obtain ⟨hl,hu⟩ := (hi i).sound p h
    obtain ⟨h₁,h₂⟩ := D.scaleTrap_bounds hb' (i+1) (by omega)
    refine ⟨?_, h₁.trans hu⟩
    simp only [momentRow, Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_natCast, Rat.cast_ofNat]
    exact max_le (sub_le_iff_le_add.mpr (hl.trans h₂)) (D.scaleMean_pos ha _).le
  · intro a ha
    have hlim := (D.scaleTrap_limit hb').sub (Input.scaleTrap_error_limit b)
    rw [sub_zero] at hlim
    obtain ⟨i,hx⟩ := (hlim.eventually (lt_mem_nhds ha)).exists
    have hl := (hi i).lower.sub_const ((b:ℝ) / (4*((i+1:ℕ):ℝ)^2))
    refine ⟨i, ?_⟩
    filter_upwards [(hi i).ready, hl.eventually (lt_mem_nhds hx)] with p ho hq
    refine ⟨ho, ?_⟩
    simp only [momentRow, Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_natCast, Rat.cast_ofNat]
    exact lt_of_lt_of_le hq (le_max_left _ _)
  · intro a ha
    obtain ⟨i,hx⟩ := ((D.scaleTrap_limit hb').eventually (gt_mem_nhds ha)).exists
    exact ⟨i, (hi i).ready.and ((hi i).upper.eventually (gt_mem_nhds hx))⟩

/-- Evaluate d at a nonnegative argument represented by rational boxes. -/
def tailAt (d : Oracle) (x : Name) : Name := fun p =>
  -monoEval x (fun q j => -d (max q 0) j) p

theorem tailAt_spec (hd : Presents d D) {r : Name} {x : ℝ} (hr : Names r x) (hx : 0 ≤ x) :
    Names (tailAt d r) (D.tail x) := by
  let F (z : ℝ) := -D.tail (max z 0)
  have hf (q : ℚ) : Names (fun p => -d (max q 0) p) (F q) := by
    simpa only [F, Rat.cast_max, Rat.cast_zero] using! (hd (max q 0) (le_max_right _ _)).neg
  have hm : Monotone F := fun _ _ h => neg_le_neg (D.rank_tail_anti (max_le_max h le_rfl))
  have hc : Continuous F :=
    (D.rank_tail_continuous.comp (continuous_id.max continuous_const)).neg
  have he := (monoEval_spec hr hf hm hc.continuousAt).neg
  simpa only [F, max_eq_left hx, neg_neg] using! he

/-- Integrated tail at the inverse critical scale b/M(b). -/
def criticalD (d : Oracle) (b : ℚ) : Name :=
  tailAt d (fun p => Box.point b / moment d b p)

theorem criticalD_spec (hd : Presents d D) (ha : 0 < D.load) (hb : 0 ≤ b) :
    Names (criticalD d b) (D.tail (D.invPhi b)) := by
  exact tailAt_spec hd ((Names.point b).div (moment_spec hd ha hb) (D.scaleMean_pos ha b))
    (D.invPhi_nn ha (by exact_mod_cast hb))

end MGkQueue.RationalGrid

