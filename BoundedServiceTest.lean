module

public import BoundedServiceQuadrature

@[expose] public section

/-!
# Mean and service-integral names from certified tail control

A single modulus for the discarded part of the service integral
suffices. The input bound may be stated directly in the coordinate
of the scalar test, including the inverse-scale coordinate at integer
load. No precomputed value of that integral is required.
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal
namespace MGkQueue.RationalGrid

def testOracle (c : Mean.LoadCase) (d : Oracle) (K : ℕ) : Oracle :=
  match c with
  | .zero => fun _ _ => Box.point 0
  | .between => fun q p =>
    let a := d 0 p
    if Mean.ready a then Recovery.integrand d (K-1) (Mean.lowerRank a) false q p else Box.fail
  | .critical m => Recovery.integrand d (K-1) m true

variable {D : Input} {d : Oracle} {K : ℕ} {c : Mean.LoadCase} {C : TailControl}

theorem testOracle_spec (hK : 0 < K) (hd : Presents d D) (hc : c.matchesLoad D.load)
    (q : ℚ) (hq : 0 ≤ q) :
    Names (testOracle c d K q) (D.testFunction K q) := by
  rw [← congrArg D.testFunction (Nat.sub_add_cancel hK)]
  cases c with
  | zero =>
    change D.load = 0 at hc
    simp only [Input.testFunction, if_pos hc]
    exact Names.zero
  | critical m =>
    have hp : 0 < D.load := by rw [hc.2]; exact Nat.cast_pos.mpr hc.1
    have hf : ⌊D.load⌋₊ = m := by rw [hc.2, Nat.floor_natCast]
    have h : Recovery.Regime D m true := ⟨hp,hf,iff_of_true hc.2 rfl⟩
    exact Recovery.integrand_spec hd h _ q hq
  | between =>
    change (⌊D.load⌋₊:ℝ) < D.load at hc
    have h : Recovery.Regime D ⌊D.load⌋₊ false :=
      ⟨(Nat.cast_nonneg _).trans_lt hc, rfl, by simp only [hc.ne', Bool.false_eq_true]⟩
    have hn := Recovery.integrand_spec hd h (K-1) q hq
    have he (p : ℕ) (hp : Mean.ready (d 0 p)) :
        testOracle .between d K q p = Recovery.integrand d (K-1) ⌊D.load⌋₊ false q p := by
      simp only [testOracle, if_pos hp, (Mean.ready_spec hd p hp).1]
    have hr := Recovery.ready_eventually hd hc
    refine ⟨?_, ?_, hn.lower.congr' ?_, hn.upper.congr' ?_⟩
    · intro p hp
      by_cases h : Mean.ready (d 0 p)
      · rw [he p h] at hp ⊢
        exact hn.sound p hp
      · simp [testOracle, h, Box.fail] at hp
    · filter_upwards [hr, hn.ready] with p hp ho
      rwa [he p hp]
    · filter_upwards [hr] with p hp
      rw [he p hp]
    · filter_upwards [hr] with p hp
      rw [he p hp]

/-- At stage p this is a finite rational box, possibly requesting refinement. -/
def controlledIntegral (c : Mean.LoadCase) (d : Oracle) (K : ℕ) (C : TailControl) : Name :=
  C.integrate (testOracle c d K)

theorem controlledIntegral_spec (hK : 0 < K) (hd : Presents d D) (hc : c.matchesLoad D.load)
    (hC : C.Valid (D.testFunction K)) :
    D.testIntegral K ≠ ⊤ ∧ Names (controlledIntegral c d K C) (D.testIntegral K).toReal := by
  rw [← D.testRemainder_zero]
  have hn : ∀ x, 0 ≤ x → 0 ≤ D.testFunction K x := fun x _ => D.testFunction_nn K x
  exact ⟨TailControl.finite hC (D.testFunction_anti K) hn,
    TailControl.integrate_spec hC (D.testFunction_anti K) hn (testOracle_spec hK hd hc)⟩

/-- A rational name of the physical mean, from a tail control of the scalar test. -/
def controlledMean (c : Mean.LoadCase) (d : Oracle) (K : ℕ) (rate : Name) (C : TailControl) : Name :=
  nameOfSearch (Mean.bounded c d (controlledIntegral c d K C) K rate)

variable {A : Data} {rate : Name}

theorem controlledMean_spec (hK : 2 ≤ K) (hs : A.offered < (K:ℝ))
    (hd : Presents d A.input) (hr : Names rate A.rate) (hc : c.matchesLoad A.offered)
    (hC : C.Valid (A.input.testFunction K)) :
    A.expectedWait (A.stationaryFCFS K) ≠ ⊤ ∧
    Names (controlledMean c d K rate C) (A.expectedWait (A.stationaryFCFS K)).toReal := by
  obtain ⟨hi,hI⟩ := controlledIntegral_spec (K := K) (by omega) hd (A.load_eq.symm ▸ hc) hC
  exact ⟨(A.mean_criterion hK hs).mpr hi,
    (finite_name_reductions hK hs hd hr hc).2.1 _ hi hI⟩

end MGkQueue.RationalGrid

