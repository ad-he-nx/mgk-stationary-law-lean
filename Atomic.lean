module

public import AtomicMoment
public import QuickProbability

@[expose] public section

/-!
# Certified rational evaluation for a finite service law

All numerical parameters are in physical units. The finite list determines
the support bound, stop-loss function, offered load and its classification.
Only the list, rate, server count and tolerance are needed for the mean.
-/

open scoped ENNReal
namespace MGkQueue.Atomic
open RationalGrid

variable (A : Atomic)

/-- Exact load classification by rational arithmetic. -/
def label : Mean.LoadCase :=
  if A.load = 0 then .zero
  else if A.load = (⌊A.load⌋₊:ℚ) then .critical ⌊A.load⌋₊
  else .between

lemma label_spec : A.label.matchesLoad A.data.offered := by
  rw [← A.load_eq]
  have h : ⌊(A.load:ℝ)⌋₊ = ⌊A.load⌋₊ :=
    (Nat.floor_eq_iff (Rat.cast_nonneg.mpr A.load_nn)).mpr ⟨
      by exact_mod_cast Nat.floor_le A.load_nn, by exact_mod_cast Nat.lt_floor_add_one A.load⟩
  unfold label
  split
  · exact Rat.cast_eq_zero.mpr ‹_›
  · rename_i h₀
    split
    · rename_i he
      have hp := lt_of_le_of_ne A.load_nn (Ne.symm h₀)
      exact ⟨(Nat.cast_pos (α := ℚ)).mp (hp.trans_eq he), by exact_mod_cast he⟩
    · rename_i he
      change (⌊(A.load:ℝ)⌋₊:ℝ) < _
      rw [h]
      exact_mod_cast lt_of_le_of_ne (Nat.floor_le A.load_nn) (Ne.symm he)

lemma positive_servers {K : ℕ} (hs : A.load < (K:ℚ)) : 0 < K :=
  Nat.cast_pos.mp (lt_of_le_of_lt A.load_nn hs)

/-- Name of the one-dimensional finiteness test integral. -/
def test (K : ℕ) : Name :=
  boundedServiceIntegral A.label A.oracle K A.rateName A.bound

theorem test_spec {K : ℕ} (hs : A.load < (K:ℚ)) :
    A.data.input.testIntegral K ≠ ⊤ ∧
    Names (A.test K) (A.data.input.testIntegral K).toReal :=
  boundedServiceIntegral_spec (A.positive_servers hs) (A.stable hs) A.presents A.rate_spec
    A.bound_nn A.support A.label_spec

/-- Name of the stationary mean, in the same units as the service times. -/
def mean (K : ℕ) : Name := boundedServiceMean A.oracle K A.rateName A.bound

theorem mean_spec {K : ℕ} (hs : A.load < (K:ℚ)) :
    A.data.expectedWait (A.data.stationaryFCFS K) ≠ ⊤ ∧
    Names (A.mean K) (A.data.expectedWait (A.data.stationaryFCFS K)).toReal :=
  boundedServiceMean_spec (A.positive_servers hs) (A.stable hs) A.presents A.rate_spec
    A.bound_nn A.support

/-- A certified mean interval of width strictly less than ε. -/
def evaluate (K : ℕ) (ε : ℚ) (hs : A.load < (K:ℚ)) (he : 0 < ε) : Box :=
  let z := A.coarse K
  if z.ok = true ∧ z.hi - z.lo < ε then z
  else Service.evaluate (A.mean K) ε (Service.evaluate_spec (A.mean_spec hs).2 he).1

theorem evaluate_spec {K : ℕ} {ε : ℚ} (hs : A.load < (K:ℚ)) (he : 0 < ε) :
    Encloses (A.evaluate K ε hs he)
      (A.data.expectedWait (A.data.stationaryFCFS K)).toReal ε := by
  dsimp only [evaluate]
  split
  · rename_i h
    obtain ⟨hl,hu⟩ := A.coarse_sound hs h.1
    exact ⟨h.1,hl,hu,h.2⟩
  · exact (Service.evaluate_spec (A.mean_spec hs).2 he).2 _

/-- Name of the strict tail at t ≥ 0. The optional n sets the depth of
an inexpensive initial bound. It has no effect on convergence. -/
def tail (K : ℕ) (t : ℚ) (n : ℕ := 0) : Name :=
  probabilityName A.oracle K A.rateName (fun _ => Box.point t) n

theorem tail_spec {K : ℕ} {t : ℚ} (hK : 2 ≤ K) (hs : A.load < (K:ℚ)) (ht : 0 ≤ t)
    (n : ℕ := 0) : Names (A.tail K t n) (A.data.strictTail K t) :=
  probabilityName_spec hK (A.stable hs) A.presents A.rate_spec (Names.point t)
    (Rat.cast_nonneg.mpr ht) n

/-- A certified probability interval of width strictly less than ε. -/
def probability (K : ℕ) (t ε : ℚ) (hK : 2 ≤ K) (hs : A.load < (K:ℚ)) (ht : 0 ≤ t)
    (he : 0 < ε) (n : ℕ := 0) : Box :=
  let z := fastBox A.oracle K (fun i => A.rateName i * Box.point t) n 0
  if z.ok = true ∧ z.hi - z.lo < ε then z
  else Service.evaluate (A.tail K t n) ε (Service.evaluate_spec (A.tail_spec hK hs ht n) he).1

theorem probability_spec {K : ℕ} {t ε : ℚ} (hK : 2 ≤ K) (hs : A.load < (K:ℚ))
    (ht : 0 ≤ t) (he : 0 < ε) (n : ℕ := 0) :
    Encloses (A.probability K t ε hK hs ht he n) (A.data.strictTail K t) ε := by
  dsimp only [probability]
  split
  · rename_i h
    obtain ⟨hl,hu⟩ := fastBox_sound hK (A.stable hs) A.presents A.rate_spec
      (Names.point t) (Rat.cast_nonneg.mpr ht) n 0 h.1
    exact ⟨h.1,hl,hu,h.2⟩
  · exact (Service.evaluate_spec (A.tail_spec hK hs ht n) he).2 _

end MGkQueue.Atomic

