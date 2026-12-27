module

public import ExtendedTransfer
public import TestSeries
public import CustomerEvaluation
public import BoundedService

@[expose] public section

/-!
# Two-sided reductions without a finite-mean promise

At each load class, numerical information about the extended service test
and about the extended waiting mean is interchangeable relative to the
base inputs. The conversions are uniform across finite and infinite values.
-/

open Filter Topology
open scoped ENNReal
namespace MGkQueue.RationalGrid
namespace Extended

def fromTest (c : Mean.LoadCase) (d : Oracle) (K : ℕ) (rate : Name)
    (h : Refines d (K-1) rate) : Name → Name :=
  transfer (peak (estimate d (K-1) rate h))
    (fun I => nameOfSearch (Mean.bounded c d I K rate))

def toTest (c : Mean.LoadCase) (d : Oracle) (K : ℕ) (rate : Name)
    (h : TestSeries.Ready c d K) : Name → Name :=
  transfer (TestSeries.lower c d K h) (recoverIntegral c d K rate)

variable {A : Data} {d : Oracle} {K : ℕ} {rate : Name} {c : Mean.LoadCase}
    (hK : 2 ≤ K) (hs : A.offered < (K:ℝ)) (hd : Presents d A.input)
    (hr : Names rate A.rate) (hc : c.matchesLoad A.offered)

include hK hs hd hr hc

theorem fromTest_spec (h : Refines d (K-1) rate) {z : Name}
    (hz : Names z (scale (A.input.testIntegral K))) :
    Names (fromTest c d K rate h z) (scale (A.expectedWait (A.stationaryFCFS K))) := by
  obtain ⟨he,hf,_⟩ := finite_name_reductions hK hs hd hr hc
  have hw := (numerical hK hs hd hr).mean h
  exact transfer_spec ⟨hw.lower,hw.tends⟩ he.symm hf hz

theorem toTest_spec (h : TestSeries.Ready c d K) {z : Name}
    (hz : Names z (scale (A.expectedWait (A.stationaryFCFS K)))) :
    Names (toTest c d K rate h z) (scale (A.input.testIntegral K)) := by
  obtain ⟨he,_,hf⟩ := finite_name_reductions hK hs hd hr hc
  obtain ⟨hl,ht⟩ := TestSeries.lower_spec hK hs hd hc h
  exact transfer_spec ⟨hl,ht⟩ he hf hz

theorem enclose_mean (h : Refines d (K-1) rate) {z : Name}
    (hz : Names z (scale (A.input.testIntegral K))) {ε : ℚ} (he : 0 < ε) :
    Service.Refines (fromTest c d K rate h z) ε ∧
    ∀ p : Service.Refines (fromTest c d K rate h z) ε,
      Encloses (Service.evaluate _ ε p) (scale (A.expectedWait (A.stationaryFCFS K))) ε :=
  Service.evaluate_spec (fromTest_spec hK hs hd hr hc h hz) he

end Extended

open Extended

/-- Neither direction receives a decision on finiteness. Infinity is a
genuine endpoint with convergent rational enclosures. -/
theorem extended_name_reductions {A : Data} {d : Oracle} {K : ℕ} {rate : Name}
    {c : Mean.LoadCase} (hK : 2 ≤ K) (hs : A.offered < (K:ℝ))
    (hd : Presents d A.input) (hr : Names rate A.rate) (hc : c.matchesLoad A.offered) :
    Refines d (K-1) rate ∧ TestSeries.Ready c d K ∧
    (∀ h : Refines d (K-1) rate, ∀ I : Name, Names I (scale (A.input.testIntegral K)) →
      Names (fromTest c d K rate h I) (scale (A.expectedWait (A.stationaryFCFS K)))) ∧
    (∀ h : TestSeries.Ready c d K, ∀ W : Name, Names W (scale (A.expectedWait (A.stationaryFCFS K))) →
      Names (toTest c d K rate h W) (scale (A.input.testIntegral K))) :=
  ⟨refines_of_input hd hr K, TestSeries.ready hK hs hd hc,
    fun h _ => fromTest_spec hK hs hd hr hc h,fun h _ => toTest_spec hK hs hd hr hc h⟩

end MGkQueue.RationalGrid
