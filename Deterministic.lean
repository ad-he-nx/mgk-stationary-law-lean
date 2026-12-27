module

public import RootSearch
public import BoundedService

@[expose] public section

/-!
# Fast rational evaluation of M/D/2 delay and mean
Given a rational rate and deterministic service, solve a scalar equation
with verified bisection. The result is a pair of enclosing intervals.
-/

open Filter Topology MeasureTheory
open scoped ENNReal
namespace MGkQueue.DemoBound
open RationalGrid

def delayName (s : ℚ) : Name := fun n =>
  let c := rootBox s n
  (c + Box.point s - Box.point 1) / (Box.point 1 + c)

def physicalName (r b : ℚ) : Name := fun n =>
  let s := r*b
  (Box.point (s^2/2) - delayName s n) / Box.point ((2-s)*r)

variable (A : Data) {r b : ℚ} (hr : A.rate = (r:ℝ))
  (hg : A.G = Measure.dirac (b:ℝ)) (hs : r*b < 2)
include hr hg hs

theorem deterministic_names :
    A.expectedWait (A.stationaryFCFS 2) ≠ ⊤ ∧
    Names (delayName (r*b)) (A.strictTail 2 0) ∧
    Names (physicalName r b) (A.expectedWait (A.stationaryFCFS 2)).toReal := by
  have h : A.rate * (b:ℝ) < 2 := by rw [hr]; exact_mod_cast hs
  have hpos : 0 ≤ r*b := by
    have hu := (scaled A hg h).nonnegative
    rw [hr] at hu
    exact_mod_cast hu
  obtain ⟨c,⟨hc,he,hp,hf,hm⟩,_⟩ := md2_formula A hg h
  have hw : A.rate * (b:ℝ) = ((r*b:ℚ):ℝ) := by rw [Rat.cast_mul,hr]
  rw [hw] at he hp hm
  have hn := rootBox_spec hpos hs hc he
  have hd : Names (delayName (r*b)) (A.strictTail 2 0) := by
    rw [hp]
    exact ((hn.add (Names.point _)).sub Names.one).div (Names.one.add hn) (by positivity)
  refine ⟨hf,hd,?_⟩
  rw [hm, ← hp]
  have hv : Names (fun _ => Box.point ((r*b)^2/2)) (((r*b:ℚ):ℝ)^2/2) := by
    convert! Names.point ((r*b)^2/2) using 1
    push_cast
    rfl
  have hz : Names (fun _ => Box.point ((2-r*b)*r)) ((2-((r*b:ℚ):ℝ))*A.rate) := by
    rw [hr]
    simpa only [Rat.cast_mul,Rat.cast_sub,Rat.cast_ofNat] using! Names.point ((2-r*b)*r)
  exact (hv.sub hd).div hz (mul_pos (sub_pos.mpr (hw ▸ h)) A.positive)

/-- At a prescribed positive rational tolerance, both searches terminate
and their answers refer to the physical waiting time of the same queue. -/
theorem deterministic_certified {ε : ℚ} (he : 0 < ε) :
    A.expectedWait (A.stationaryFCFS 2) ≠ ⊤ ∧
    (Service.Refines (delayName (r*b)) ε ∧
      ∀ h : Service.Refines (delayName (r*b)) ε,
        Encloses (Service.evaluate (delayName (r*b)) ε h) (A.strictTail 2 0) ε) ∧
    (Service.Refines (physicalName r b) ε ∧
      ∀ h : Service.Refines (physicalName r b) ε,
        Encloses (Service.evaluate (physicalName r b) ε h)
          (A.expectedWait (A.stationaryFCFS 2)).toReal ε) := by
  obtain ⟨hf,hd,hm⟩ := deterministic_names A hr hg hs
  exact ⟨hf,Service.evaluate_spec hd he,Service.evaluate_spec hm he⟩

end MGkQueue.DemoBound
