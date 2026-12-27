module

public import PrefixDivergence
public import BoundedServiceSupport

@[expose] public section

/-!
# Where can the finiteness of the waiting mean be certified locally?

For exact service CDF and stop-loss queries, a finite set of observations
forces the same finiteness answer precisely at bounded service laws.
The data of each comparison law include the same rate and load.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace MGkQueue.Information

def Bounded (A : Data) : Prop := ∃ S : ℝ, 0 ≤ S ∧ ∀ᵐ s ∂A.G, s ≤ S

theorem bounded_of_zero (A : Data) {x : ℝ} (hx : 0 ≤ x) (h : A.input.tail x = 0) :
    Bounded A := by
  refine ⟨x/A.rate,div_nonneg hx A.positive.le,?_⟩
  have he := (raw_tail A hx).symm.trans (by rw [h,ENNReal.ofReal_zero])
  have hm : Measurable (fun s : ℝ => ENNReal.ofReal (excess x (size (A.rate*s)))) := by
    unfold excess size
    fun_prop
  filter_upwards [(lintegral_eq_zero_iff hm).mp he] with s hs
  have hl := ENNReal.ofReal_eq_zero.mp hs
  have he' : size (A.rate*s) - x ≤ 0 := (le_max_left _ _).trans hl
  exact (le_div_iff₀' A.positive).mpr ((le_max_left _ _).trans (sub_nonpos.mp he'))

theorem unbounded_iff (A : Data) : ¬Bounded A ↔ ∀ x : ℝ, 0 < A.input.tail x := by
  constructor
  · intro hn x
    have hu : 0 < A.input.tail (max x 0) :=
      lt_of_le_of_ne (A.input.tail_nn _) fun h => hn (bounded_of_zero A (le_max_right _ _) h.symm)
    exact hu.trans_le (A.input.rank_tail_anti (le_max_left _ _))
  · rintro h ⟨S,hS,hb⟩
    exact (h (A.rate*S)).ne' (A.scaled_tail_zero hS le_rfl hb)

theorem Bounded.finite {A : Data} {K : ℕ} (h : Bounded A)
    (hK : 2 ≤ K) (hs : A.offered < (K:ℝ)) :
    A.expectedWait (A.stationaryFCFS K) ≠ ⊤ := by
  obtain ⟨S,_,hb⟩ := h
  have hi : Integrable (fun s => s^2) A.G := by
    refine (integrable_const (S^2)).mono' (by fun_prop) ?_
    filter_upwards [hb,A.nonnegative] with s hs hp
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hp hs _
  exact (A.mean_wait _ (A.load_eq.symm.trans_lt (A.stable (by omega) hs)) hi).1

def DecidesHere (K : ℕ) (A : Data) : Prop :=
  ∃ S : Finset ℝ, ∀ B : Data, B.rate = A.rate → B.offered = A.offered →
    (∀ x ∈ S, 0 ≤ x → B.input.tail x = A.input.tail x) →
    (∀ x ∈ S, cdf B.G x = cdf A.G x) →
    (B.expectedWait (B.stationaryFCFS K) ≠ ⊤ ↔ A.expectedWait (A.stationaryFCFS K) ≠ ⊤)

/-- This is a local information theorem, independent of any chosen
machine model. In particular no exact finite transcript can force an
infinite mean. A single zero of d suffices in the bounded case. -/
theorem decides_iff_bounded {K : ℕ} (hK : 2 ≤ K) (A : Data) (hs : A.offered < (K:ℝ)) :
    DecidesHere K A ↔ Bounded A := by
  constructor
  · rintro ⟨S,h⟩
    by_contra hb
    obtain ⟨R,hR⟩ := S.finite_toSet.bddAbove
    obtain ⟨⟨B,hb',_,hf,_⟩,⟨C,hc,hi⟩⟩ :=
      alternatives A hK hs ((unbounded_iff A).mp hb) zero_lt_one R 0
    have force (D : Data) (hd : Alternative K A D R 1) :=
      h D hd.rate hd.load (fun x hx hp => hd.law x hp (hR hx))
        (fun x hx => hd.distribution x (hR hx))
    exact (force C hc).mpr ((force B hb').mp hf) hi
  · intro hb
    have hf := hb.finite hK hs
    obtain ⟨S,hS,hb'⟩ := hb
    have hx := mul_nonneg A.positive.le hS
    refine ⟨{A.rate * S},fun B _ he hd _ => iff_of_true ?_ hf⟩
    have hz := (hd _ (Finset.mem_singleton_self _) hx).trans (A.scaled_tail_zero hS le_rfl hb')
    exact (bounded_of_zero B hx hz).finite hK (he.trans_lt hs)

theorem no_uniform_decision (K : ℕ) (hK : 2 ≤ K) :
    ¬∀ A : Data, A.rate = 1/3 → A.offered = 1/2 → DecidesHere K A := by
  intro h
  exact (unbounded_iff base).mpr base_tail_pos
    ((decides_iff_bounded hK base (base_stable hK)).mp (h base rfl base_load))

end MGkQueue.Information
