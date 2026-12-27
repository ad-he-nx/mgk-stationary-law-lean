module

public import CriticalNumerics
public import RankBoxSearch

@[expose] public section

/-!
The critical-load error plan. In the numerical definitions m is the
supplied positive integer load. Each interval comes from rational data.
-/

open Filter Topology
open scoped ENNReal
namespace MGkQueue.RationalGrid.Mean

def factor (m : ℕ) : ℚ := (1 + 3*(m:ℚ)^2/2 + m) / m

def geometric (K m : ℕ) : ℚ := (m:ℚ) * ∑ i ∈ Finset.range (K-m), (m:ℚ)^i

def critTest (M : Oracle) (K m H : ℕ) : Name := fun p =>
  let (j,i) := Input.critIndices H
  let a := Box.point (factor m) * (Box.point (geometric K m) * (Box.point 2 * M (i+1) p))
  let b := Box.point (2*(j+1:ℚ)) / M (2*(j+1:ℚ)) p
  min (Box.point (1/2) - a) (Box.point ((H+1:ℚ)/2) - b)

def residual (f : Oracle) (I : Name) (K m j : ℕ) : Name := fun p =>
  I p - right (fun x p => (f x p).power (K-m)) (1 / (j+1:ℚ)) ((j+1)^2) p

def critB (I : Name) (K m i : ℕ) : Name := fun p =>
  Box.point 2 * (Box.point (factor m) *
    (Box.point 2 * I p + Box.point (geometric K m) * Box.point (i+1)))

def critExtra (M f : Oracle) (I : Name) (K m i j : ℕ) : Name := fun p =>
  Box.point (factor m) * (Box.point 6 * residual f I K m j p +
    Box.point (geometric K m) * (Box.point 4 * M (j+1) p * critB I K m i p))

def criticalPlan (d M f : Oracle) (I : Name) (k m : ℕ) : Plan where
  margin := critTest M (k+1) m
  width q h H n p :=
    let a := Input.critIndices H
    allowance d k q h n (H+1) p + critExtra M f I (k+1) m a.2 a.1 p

variable {D : Input} {d M f : Oracle} {I : Name} {k K m : ℕ}

lemma factor_spec (hm : D.load = (m:ℝ)) :
    Names (fun _ => Box.point (factor m)) D.lambdaCrit := by
  have he : (factor m:ℝ) = D.lambdaCrit := by
    unfold factor Input.lambdaCrit CriticalShift.noise
    push_cast
    rw [hm]
  rw [← he]
  exact Names.point _

lemma geometric_spec (hm : D.load = (m:ℝ)) (K : ℕ) :
    Names (fun _ => Box.point (geometric K m)) (D.rankCoeff (K-⌊D.load⌋₊) (1/2) 0) := by
  have he : (geometric K m:ℝ) = D.rankCoeff (K-⌊D.load⌋₊) (1/2) 0 := by
    unfold geometric Input.rankCoeff
    push_cast
    simp only [mul_zero, Input.tail_zero, hm, Nat.floor_natCast]
  rw [← he]
  exact Names.point _

private lemma halfName : Names (fun _ => Box.point (1/2)) (1/2) := by
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using! Names.point (1/2)

private lemma twoName : Names (fun _ => Box.point 2) 2 := by simpa using! Names.point 2

variable (ha : 0 < D.load) (hm : D.load = (m:ℝ))
    (hM : ∀ b : ℚ, 0 ≤ b → Names (M b) (D.scaleMean b))
    (hf : ∀ b : ℚ, 0 ≤ b → Names (f b) (D.tail (D.invPhi b)))
    (hI : Names I (D.testIntegral K).toReal)

include hm ha hM in
lemma critTest_spec (K H : ℕ) :
    Names (critTest M K m H) (D.critMargin K H) := by
  let j := (Input.critIndices H).1
  let i := (Input.critIndices H).2
  have hn := (factor_spec hm).mul ((geometric_spec hm K).mul
    (twoName.mul (hM (i+1) (by positivity))))
  have hb := (Names.point (2*(j+1:ℚ))).div
    (hM (2*(j+1:ℚ)) (by positivity)) (D.scaleMean_pos ha _)
  have he := (halfName.sub hn).minOf ((Names.point ((H+1:ℚ)/2)).sub hb)
  simp only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_add, Rat.cast_one, Rat.cast_natCast,
    Rat.cast_mul] at he
  exact he

include ha hm hf hI in
lemma residual_spec (j : ℕ) : Names (residual f I K m j) (D.testRest K j) := by
  have he (x : ℚ) (hx : 0 ≤ x) :
      Names (fun p => (f x p).power (K-m)) (D.testFunction K x) := by
    have hc : D.load = (⌊D.load⌋₊:ℝ) := by rw [hm, Nat.floor_natCast]
    rw [Input.testFunction, if_neg ha.ne', if_pos hc, hm, Nat.floor_natCast]
    exact (hf x hx).power _
  have hr := right_spec (f := fun x p => (f x p).power (K-m)) (F := D.testFunction K)
    (b := 1 / (j+1:ℚ)) (by positivity) he ((j+1)^2)
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] at hr
  exact hI.sub hr


include hm hI in
lemma critB_spec (i : ℕ) : Names (critB I K m i) (D.critMeanBound K i) := by
  have he := twoName.mul ((factor_spec hm).mul
    ((twoName.mul hI).add ((geometric_spec hm K).mul (Names.point (i+1:ℚ)))))
  rw [Rat.cast_add, Rat.cast_natCast, Rat.cast_one] at he
  exact he

include ha hm hM hf hI in
lemma critExtra_spec (i j : ℕ) :
    Names (critExtra M f I K m i j) (D.critRemainder K i j) := by
  have h₄ : Names (fun _ => Box.point 4) 4 := by simpa using! Names.point 4
  have h₆ : Names (fun _ => Box.point 6) 6 := by simpa using! Names.point 6
  have he := (factor_spec hm).mul ((h₆.mul (residual_spec ha hm hf hI j)).add
    ((geometric_spec hm K).mul
    ((h₄.mul (hM (j+1) (by positivity))).mul (critB_spec hm hI i))))
  rw [Rat.cast_add, Rat.cast_natCast, Rat.cast_one] at he
  exact he

include ha hm hM hf in
theorem criticalPlan_valid (hd : Presents d D) (hs : D.load < capacity k)
    (hi : D.testIntegral (k+1) ≠ ⊤) (hIn : Names I (D.testIntegral (k+1)).toReal) :
    Valid (criticalPlan d M f I k m) D k (D.critMargin (k+1))
      (fun q h => D.critWidth (k+1) (TailOnly.error D.tail k q h)) := by
  have hc : D.load = (⌊D.load⌋₊:ℝ) := by rw [hm, Nat.floor_natCast]
  refine ⟨((fcfs k).meanWait_iff_test D hs).mpr hi, critTest_spec ha hm hM _,
    ?_, ?_, ?_⟩
  · intro q h H n _
    have he := (allowance_spec hd hs q h n (H+1:ℚ)).add
      (critExtra_spec ha hm hM hf hIn (Input.critIndices H).2 (Input.critIndices H).1)
    rw [Rat.cast_add, Rat.cast_natCast, Rat.cast_one] at he
    exact he
  · intro q h H n ht hg
    exact (fcfs k).criticalReal_enclosure D hs ha hc hi (TailOnly.table D _ hs ht) hg n
  · intro q h ht _ he
    exact (fcfs k).criticalReal_small D hi (TailOnly.table D _ hs ht.le) he

end MGkQueue.RationalGrid.Mean
