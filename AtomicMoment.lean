module

public import AtomicData
public import Examples

@[expose] public section

/-!
# An exact second-moment bound for finite service laws

The rational second moment gives a fast upper bound on the physical
mean. For one server the spread term vanishes and the bound is exact.
-/

open MeasureTheory
open scoped ENNReal
namespace MGkQueue.Atomic
open RationalGrid

variable (A : Atomic)

def second : ℚ := A.expect (fun s => s^2)

def momentBound (K : ℕ) : ℚ := A.rate*A.second / (2*((K:ℚ)-A.load))

lemma second_eq : (A.second:ℝ) = ∫ s, s^2 ∂A.data.G := by
  apply A.expect_spec
  intro s _
  rw [Rat.cast_pow]

lemma second_int : Integrable (fun s => s^2) A.data.G := A.law_int _

lemma momentBound_eq (K : ℕ) :
    (A.momentBound K:ℝ) =
      A.data.rate * (∫ s, s^2 ∂A.data.G) / (2*((K:ℝ)-A.data.offered)) := by
  rw [momentBound, Rat.cast_div, Rat.cast_mul, Rat.cast_mul, Rat.cast_sub,
    Rat.cast_ofNat, Rat.cast_natCast, A.load_eq, A.second_eq]
  rfl

theorem momentBound_one (hs : A.load < 1) :
    (A.data.expectedWait (A.data.stationaryFCFS 1)).toReal = (A.momentBound 1:ℝ) := by
  have hp := A.data.positive
  have hs' : A.data.offered < 1 := by rw [← A.load_eq]; exact_mod_cast hs
  have h₂ : 0 ≤ ∫ s, s^2 ∂A.data.G := integral_nonneg (fun _ => sq_nonneg _)
  have hd := sub_pos.mpr hs'
  rw [momentBound_eq, Nat.cast_one, Data.stationaryFCFS, Examples.one_server _
      hs' A.second_int, ENNReal.toReal_ofReal (by positivity)]

theorem momentBound_ge {K : ℕ} (hs : A.load < (K:ℚ)) :
    (A.data.expectedWait (A.data.stationaryFCFS K)).toReal ≤ (A.momentBound K:ℝ) := by
  have hK : 0 < K := Nat.cast_pos.mp (lt_of_le_of_lt A.load_nn hs)
  have hs' := A.data.stable hK (A.stable hs)
  have h := le_self_add.trans ((fcfs (K-1)).first_moment A.data.input hs').le
  rw [A.data.halfSecond_eq A.second_int] at h
  have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  have hp := A.data.positive
  have hd := sub_pos.mpr hs'
  have h₂ : 0 ≤ ∫ s, s^2 ∂A.data.G := integral_nonneg (fun _ => sq_nonneg _)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hd.le,
    ENNReal.toReal_ofReal (by positivity)] at hl
  rw [show capacity (K-1) = (K:ℝ) from congrArg Nat.cast (Nat.sub_add_cancel hK),
    A.data.load_eq] at hd hl
  rw [A.data.expectedWait_eq, ENNReal.toReal_div, ENNReal.toReal_ofReal hp.le,
    momentBound_eq, div_le_div_iff₀ hp (by positivity)]
  unfold Data.stationaryFCFS
  linarith only [hl]

/-- Initial exact-arithmetic enclosure, using a rank lower bound if K > 1. -/
def coarse (K : ℕ) : Box :=
  if K = 1 then Box.point (A.momentBound 1)
  else
    let base := boundedServiceQuick A.oracle K A.rateName A.bound 0
    ⟨base.lo, A.momentBound K, base.ok⟩

theorem coarse_sound {K : ℕ} (hs : A.load < (K:ℚ)) (h : (A.coarse K).ok = true) :
    ((A.coarse K).lo:ℝ) ≤ (A.data.expectedWait (A.data.stationaryFCFS K)).toReal ∧
    (A.data.expectedWait (A.data.stationaryFCFS K)).toReal ≤ ((A.coarse K).hi:ℝ) := by
  unfold coarse at h ⊢
  split
  · subst K
    rw [Nat.cast_one] at hs
    rw [A.momentBound_one hs]
    exact ⟨le_rfl, le_rfl⟩
  · rename_i hn
    rw [if_neg hn] at h
    have hK : 0 < K := Nat.cast_pos.mp (lt_of_le_of_lt A.load_nn hs)
    exact ⟨(boundedServiceQuick_sound hK (A.stable hs) A.presents A.rate_spec
      A.bound_nn A.support 0 h).1, A.momentBound_ge hs⟩

end MGkQueue.Atomic
