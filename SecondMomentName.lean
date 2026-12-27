module

public import BoundedService

@[expose] public section

/-!
# Uniform rational evaluation given an ordinary second moment

This supplemental result concerns the case in which the numerical
value of E[S²] is available and finite. The main representations do
not require it. Here it removes the need to identify the load regime.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace MGkQueue

/-- This identity also holds when both sides are infinite. -/
theorem Input.tailPower_one (D : Input) : D.tailPower 1 0 = D.halfSecond := by
  simp only [tailPower, pow_one]
  have he (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) :
      ENNReal.ofReal (D.tail x) = ∫⁻ s, ENNReal.ofReal (excess x (size s)) ∂D.G :=
    ofReal_integral_eq_lintegral_ofReal (D.tail_int (le_of_lt hx))
      (.of_forall fun _ => excess_nn _ _)
  rw [setLIntegral_congr_fun measurableSet_Ioi he]
  have hm : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (excess z.1 (size z.2))) := by
    unfold excess size
    fun_prop
  rw [lintegral_lintegral_swap hm.aemeasurable, halfSecond]
  apply lintegral_congr
  intro s
  rw [← ofReal_integral_eq_lintegral_ofReal (excess_int (size_nn s))
    (.of_forall fun _ => excess_nn _ _), excess_area (size_nn s)]

namespace RationalGrid

def halfSecondName (rate m₂ : Name) : Name :=
  fun p => ((rate p).power 2 / Box.point 2) * m₂ p

/-- m₂ names the physical second moment. Each output interval concerns
the mean waiting time before service in physical units. -/
def meanFromSecond (d : Oracle) (K : ℕ) (rate m₂ : Name) : Name :=
  Service.select (Service.passes d K) fun i =>
    nameOfSearch (Mean.search
      (Mean.powerPlan d (halfSecondName rate m₂) (K-1) (K-1) (Service.slope d K i)) d K rate)

variable {A : Data} {d : Oracle} {K : ℕ} {rate m₂ : Name}
    (hK : 0 < K) (hs : A.offered < (K:ℝ))
    (hd : Presents d A.input) (hr : Names rate A.rate)
    (hi : Integrable (fun s => s^2) A.G) (hm : Names m₂ (∫ s, s^2 ∂A.G))

include hK hs hd hr hi hm

theorem meanFromSecond_spec :
    A.expectedWait (A.stationaryFCFS K) ≠ ⊤ ∧
    Names (meanFromSecond d K rate m₂) (A.expectedWait (A.stationaryFCFS K)).toReal := by
  have he : A.input.tailPower (K-(K-1)) 0 =
      ENNReal.ofReal ((A.rate^2 / 2) * ∫ s, s^2 ∂A.G) := by
    rw [show K-(K-1) = 1 by omega, Input.tailPower_one, A.halfSecond_eq hi]
  have hf : A.input.tailPower (K-(K-1)) 0 ≠ ⊤ := by rw [he]; exact ENNReal.ofReal_ne_top
  have hI : Names (halfSecondName rate m₂) (A.input.tailPower (K-(K-1)) 0).toReal := by
    have hu : 0 ≤ ∫ s, s^2 ∂A.G := integral_nonneg fun s => sq_nonneg s
    rw [he, ENNReal.toReal_ofReal (by positivity)]
    exact ((hr.power 2).div Recovery.two (by norm_num)).mul hm
  have he' (i : ℕ) (hp : Service.passes d K i = true) :=
    Service.slope_spec hK hd hp
  have hg (i : ℕ) (hp : Service.passes d K i = true) {ε : ℚ} (hε : 0 < ε) :=
    Mean.power_search_spec hK hs hd hr (m := K-1) (by omega)
      (he' i hp).1 (he' i hp).2.1 (by rw [← A.load_eq]; exact (he' i hp).2.2) hf hI hε
  obtain ⟨i,hp⟩ := Service.passes_exists hd (A.load_eq.trans_lt hs)
  exact ⟨(hg i hp (show (0:ℚ) < 1 by norm_num)).1,
    Service.select_spec ⟨i,hp⟩ (fun j hj => nameOfSearch_spec fun _ hε => (hg j hj hε).2)⟩

theorem meanFromSecond_certified {ε : ℚ} (hε : 0 < ε) :
    A.expectedWait (A.stationaryFCFS K) ≠ ⊤ ∧
    Service.Refines (meanFromSecond d K rate m₂) ε ∧
    ∀ h : Service.Refines (meanFromSecond d K rate m₂) ε,
      Encloses (Service.evaluate (meanFromSecond d K rate m₂) ε h)
        (A.expectedWait (A.stationaryFCFS K)).toReal ε := by
  obtain ⟨hf,hu⟩ := meanFromSecond_spec hK hs hd hr hi hm
  exact ⟨hf,Service.evaluate_spec hu hε⟩

end RationalGrid
end MGkQueue
