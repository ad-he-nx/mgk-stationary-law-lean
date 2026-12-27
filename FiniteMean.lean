module

public import CriticalPlan
public import BoxScale
public import RankPowerSearch

@[expose] public section

/-!
Two-sided finite-mean computation in physical units. A rational name of the
one-dimensional test integral suffices, with no supplied modulus of its tail.
The label is used for this stronger task only.
-/

open Filter Topology
open scoped ENNReal
namespace MGkQueue.RationalGrid.Mean

inductive LoadCase
  | zero
  | between
  | critical (m : ℕ)
  deriving Repr, DecidableEq

def LoadCase.matchesLoad (a : ℝ) : LoadCase → Prop
  | .zero => a = 0
  | .between => (⌊a⌋₊:ℝ) < a
  | .critical m => 0 < m ∧ a = (m:ℝ)

lemma load_cases {a : ℝ} (ha : 0 ≤ a) : ∃ c, LoadCase.matchesLoad a c := by
  rcases ha.eq_or_lt with h|h
  · exact ⟨.zero,h.symm⟩
  rcases (Nat.floor_le ha).eq_or_lt with h'|h'
  · exact ⟨.critical ⌊a⌋₊,(Nat.cast_pos (α:=ℝ)).mp (h.trans_eq h'.symm),h'.symm⟩
  · exact ⟨.between,h'⟩

/-- Try one finite tuple of parameters encoded by j. -/
def tryMean (c : LoadCase) (d : Oracle) (I : Name) (K : ℕ) (rate : Name) (ε : ℚ) :
    ℕ → Box :=
  match c with
  | .zero => fun _ => Box.point 0
  | .between => autoAttempt d I (K-1) rate ε
  | .critical m =>
    attempt (criticalPlan d (moment d) (criticalD d) I (K-1) m) d (K-1) rate ε

def bounded (c : LoadCase) (d : Oracle) (I : Name) (K : ℕ) (rate : Name) (ε : ℚ) :=
  seek (tryMean c d I K rate ε)

variable {A : Data} {d : Oracle} {I : Name} {K : ℕ} {rate : Name} {ε : ℚ}

theorem critical_search_spec (hK : 0 < K) (hs : A.offered < (K:ℝ))
    (hd : Presents d A.input) (hr : Names rate A.rate)
    {m : ℕ} (hm : 0 < m) (ha : A.input.load = (m:ℝ))
    (hi : A.input.testIntegral K ≠ ⊤)
    (hI : Names I (A.input.testIntegral K).toReal) (hε : 0 < ε) :
    A.expectedWait (A.stationaryFCFS K) ≠ ⊤ ∧
    (∀ fuel b, bounded (.critical m) d I K rate ε fuel = some b →
      Encloses b (A.expectedWait (A.stationaryFCFS K)).toReal ε) ∧
    ∀ᶠ fuel in atTop, ∃ b, bounded (.critical m) d I K rate ε fuel = some b := by
  have hp : 0 < A.input.load := by rw [ha]; exact Nat.cast_pos.mpr hm
  have he := congrArg A.input.testIntegral (Nat.sub_add_cancel hK)
  rw [← he] at hi hI
  have hv := criticalPlan_valid hp ha
    (fun _ hb => moment_spec hd hp hb) (fun _ hb => criticalD_spec hd hp hb)
    hd (A.stable hK hs) hi hI
  exact search_spec hK hs hd hr hv hε

theorem bounded_spec (hK : 2 ≤ K) (hs : A.offered < (K:ℝ))
    (hd : Presents d A.input) (hr : Names rate A.rate)
    {c : LoadCase} (hc : c.matchesLoad A.offered)
    (hi : A.input.testIntegral K ≠ ⊤)
    (hI : Names I (A.input.testIntegral K).toReal) (hε : 0 < ε) :
    A.expectedWait (A.stationaryFCFS K) ≠ ⊤ ∧
    (∀ fuel b, bounded c d I K rate ε fuel = some b →
      Encloses b (A.expectedWait (A.stationaryFCFS K)).toReal ε) ∧
    ∀ᶠ fuel in atTop, ∃ b, bounded c d I K rate ε fuel = some b := by
  have hp : 0 < K := by omega
  cases c with
  | zero =>
    have hz := (A.zero_offered (K := K) hc).2
    rw [hz]
    refine ⟨ENNReal.zero_ne_top, ?_, seek_success (j:=0) rfl⟩
    intro fuel b hb
    obtain ⟨j,rfl,_⟩ := seek_output hb
    simp [tryMean, Encloses, Box.point, hε]
  | between =>
    rw [← A.load_eq] at hc
    change (⌊A.input.load⌋₊:ℝ) < A.input.load at hc
    have hz : A.input.load ≠ 0 := (lt_of_le_of_lt (Nat.cast_nonneg _) hc).ne'
    simp only [Input.testIntegral, if_neg hz, if_neg hc.ne'] at hi hI
    exact autoSearch_spec hp hs hd hr (.inr hc) hi hI hε
  | critical m =>
    rw [← A.load_eq] at hc
    exact critical_search_spec hp hs hd hr hc.1 hc.2 hi hI hε


/-- The termination certificate is a proposition and is erased by compilation. -/
def Terminates (c : LoadCase) (d : Oracle) (I : Name) (K : ℕ) (rate : Name) (ε : ℚ) : Prop :=
  ∃ fuel, (bounded c d I K rate ε fuel).isSome = true

def evaluate (c : LoadCase) (d : Oracle) (I : Name) (K : ℕ) (rate : Name) (ε : ℚ)
    (h : Terminates c d I K rate ε) : Box :=
  (bounded c d I K rate ε (Nat.find h)).get (Nat.find_spec h)

/-- The extra scalar is the *value* of the finite integral. The algorithm
finds its own finite cutoff and never queries the stationary queue. -/
theorem finite_mean (hK : 2 ≤ K) (hs : A.offered < (K:ℝ))
    (hd : Presents d A.input) (hr : Names rate A.rate)
    {c : LoadCase} (hc : c.matchesLoad A.offered)
    (hi : A.input.testIntegral K ≠ ⊤)
    (hI : Names I (A.input.testIntegral K).toReal) (hε : 0 < ε) :
    A.expectedWait (A.stationaryFCFS K) ≠ ⊤ ∧
    Terminates c d I K rate ε ∧
    ∀ h : Terminates c d I K rate ε,
      Encloses (evaluate c d I K rate ε h) (A.expectedWait (A.stationaryFCFS K)).toReal ε := by
  obtain ⟨hw,hu,ht⟩ := bounded_spec hK hs hd hr hc hi hI hε
  obtain ⟨fuel,b,hb⟩ := ht.exists
  refine ⟨hw, ⟨fuel, by rw [hb]; rfl⟩, fun h => ?_⟩
  exact hu (Nat.find h) _ (Option.some_get (Nat.find_spec h)).symm

end MGkQueue.RationalGrid.Mean
