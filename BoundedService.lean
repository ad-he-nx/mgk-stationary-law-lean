module

public import BoundedServiceQuick

@[expose] public section

/-!
# Automatic two-sided mean evaluation from bounded physical service

The user supplies a rational upper bound R on the original, unscaled
service time S. The first valid arrival-rate interval gives a bound
on Y = λS. No exact real comparison is used by the executable code.

The scalar test name uses the load label as in the main theorem.
The mean routine works throughout the stable region without that label.
-/

open Filter Topology MeasureTheory
open scoped ENNReal
namespace MGkQueue.RationalGrid

/-- Name of the test integral from a bound on S in physical time. -/
def boundedServiceIntegral (c : Mean.LoadCase) (d : Oracle) (K : ℕ) (rate : Name) (R : ℚ) : Name :=
  Service.select (fun i => (rate i).ok)
    (fun i => boundedIntegral c d K ((rate i).hi*R))

/-- Name of the stationary mean in physical time from a known
upper support bound in the same units. No load label is needed. -/
def boundedServiceMean (d : Oracle) (K : ℕ) (rate : Name) (R : ℚ) : Name :=
  let fine := Service.select (fun i => (rate i).ok)
    (fun i => meanFromScaledBound d K rate ((rate i).hi*R))
  fun p => (boundedServiceQuick d K rate R p).tighten (fine p)

namespace Service

/-- Every valid rational name refines to any positive tolerance. -/
def Refines (z : Name) (ε : ℚ) : Prop :=
  ∃ p, (z p).ok = true ∧ (z p).hi - (z p).lo < ε

/-- The termination argument is a proposition and is erased at runtime. -/
def evaluate (z : Name) (ε : ℚ) (h : Refines z ε) : Box := z (Nat.find h)

theorem evaluate_spec {z : Name} {x : ℝ} (hz : Names z x) {ε : ℚ} (hε : 0 < ε) :
    Refines z ε ∧ ∀ h : Refines z ε, Encloses (evaluate z ε h) x ε := by
  refine ⟨(hz.refines hε).exists, fun h => ?_⟩
  have he := Nat.find_spec h
  have hs := hz.sound (Nat.find h) he.1
  exact ⟨he.1, hs.1, hs.2, he.2⟩

end Service

variable {A : Data} {d : Oracle} {K : ℕ} {rate : Name} {R : ℚ}
    (hK : 0 < K) (hs : A.offered < (K:ℝ)) (hd : Presents d A.input)
    (hr : Names rate A.rate) (hR : 0 ≤ R) (hu : ∀ᵐ s ∂A.G, s ≤ (R:ℝ))

include hr hR hu in
lemma scaled_support {i : ℕ} (hi : (rate i).ok = true) :
    0 ≤ (rate i).hi*R ∧ A.input.tail ((rate i).hi*R:ℚ) = 0 := by
  have he := (hr.sound i hi).2
  refine ⟨mul_nonneg (Rat.cast_nonneg.mp (A.positive.le.trans he)) hR, ?_⟩
  rw [Rat.cast_mul]
  exact A.scaled_tail_zero (Rat.cast_nonneg.mpr hR) he hu

include hK hs hd hr hR hu

theorem boundedServiceIntegral_spec {c : Mean.LoadCase} (hc : c.matchesLoad A.offered) :
    A.input.testIntegral K ≠ ⊤ ∧
    Names (boundedServiceIntegral c d K rate R) (A.input.testIntegral K).toReal := by
  have h (i : ℕ) (hi : (rate i).ok = true) :=
    boundedIntegral_spec hK (A.load_eq.trans_lt hs) hd (A.load_eq.symm ▸ hc)
      (scaled_support hr hR hu hi).1 (scaled_support hr hR hu hi).2
  obtain ⟨i,hi⟩ := hr.ready.exists
  exact ⟨(h i hi).1, Service.select_spec ⟨i,hi⟩ (fun j hj => (h j hj).2)⟩

theorem boundedServiceMean_spec :
    A.expectedWait (A.stationaryFCFS K) ≠ ⊤ ∧
    Names (boundedServiceMean d K rate R) (A.expectedWait (A.stationaryFCFS K)).toReal := by
  have h (i : ℕ) (hi : (rate i).ok = true) :=
    meanFromScaledBound_spec hK hs hd hr
      (scaled_support hr hR hu hi).1 (scaled_support hr hR hu hi).2
  obtain ⟨i,hi⟩ := hr.ready.exists
  refine ⟨(h i hi).1, Names.tighten ?_ (boundedServiceQuick_sound hK hs hd hr hR hu)⟩
  exact Service.select_spec ⟨i,hi⟩ (fun j hj => (h j hj).2)

/-- Given any positive rational tolerance, the search terminates and
returns a certified enclosure of the physical mean of smaller width. -/
theorem boundedServiceMean_certified {ε : ℚ} (hε : 0 < ε) :
    A.expectedWait (A.stationaryFCFS K) ≠ ⊤ ∧
    Service.Refines (boundedServiceMean d K rate R) ε ∧
    ∀ h : Service.Refines (boundedServiceMean d K rate R) ε,
      Encloses (Service.evaluate (boundedServiceMean d K rate R) ε h)
        (A.expectedWait (A.stationaryFCFS K)).toReal ε := by
  have he := boundedServiceMean_spec hK hs hd hr hR hu
  exact ⟨he.1, Service.evaluate_spec he.2 hε⟩

end MGkQueue.RationalGrid

