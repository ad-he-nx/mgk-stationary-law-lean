module

public import CDFLimitExact
public import CDFLimitMesh

@[expose] public section

/-!
# Exact local criterion for delay probabilities from service CDF values

A bounded law can be recognized by a single exact observation that the
service CDF is one. On unbounded support even finitely many exact
observations at arbitrary real arguments cannot settle one fixed delay
probability to every prescribed precision. This is a local information
criterion and does not presume decidability of real equality.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
noncomputable section
namespace MGkQueue.Information

variable {K : ℕ} (A : Data)

/-- With a common support bound, finite-precision CDF data on a rational
mesh suffice even if the second law's load is initially unknown. -/
theorem supported_precision (hK : 2 ≤ K) (hs : A.offered < (K:ℝ)) {M : ℕ}
    (hM : ∀ᵐ s ∂A.G, s ≤ (M:ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ B : Data, B.rate = A.rate →
      cdf B.G M = 1 → CDFMesh A B n (M*n) →
      B.offered < (K:ℝ) ∧ ∀ t : ℝ, 0 ≤ t → |B.strictTail K t - A.strictTail K t| < ε := by
  obtain ⟨i,h,δ,hδ,ht⟩ := finite_precision A hK hs he
  obtain ⟨n,hn⟩ := exists_nat_gt (5*A.rate / δ)
  have hr := A.positive
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have hx : 5 * (A.rate/n) ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ hn']
    exact ((div_lt_iff₀' hδ).mp hn).le
  refine ⟨n,Nat.cast_pos.mp hn',fun B hb hb' hc => ht B hb ?_⟩
  intro q hq
  exact (cdf_mesh_bound hb (Nat.cast_pos.mp hn') hM ((cdf_one_iff B M).mp hb') hc
    (Rat.cast_nonneg.mpr (probe_nn hq))).trans hx

/-- Exact, nonnegative rational CDF queries control the entire delay tail
and certify stability. The comparison law need only have the same rate. -/
def CDFControlsAll (K : ℕ) (A : Data) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ E : Finset ℚ, (∀ x ∈ E, 0 ≤ x) ∧
    ∀ B : Data, B.rate = A.rate → (∀ x ∈ E, cdf B.G x = cdf A.G x) →
      B.offered < (K:ℝ) ∧ ∀ t : ℝ, 0 ≤ t → |B.strictTail K t - A.strictTail K t| < ε

/-- Even arbitrary real arguments are allowed here. The comparison law
is promised stable and only one fixed delay threshold is of interest. -/
def CDFControlsAt (K : ℕ) (A : Data) (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ E : Finset ℝ, ∀ B : Data, B.rate = A.rate →
    B.offered < (K:ℝ) → (∀ x ∈ E, cdf B.G x = cdf A.G x) →
      |B.strictTail K t - A.strictTail K t| < ε

theorem cdf_controls_of_bounded (hK : 2 ≤ K) (hs : A.offered < (K:ℝ))
    (h : Bounded A) : CDFControlsAll K A := by
  obtain ⟨S,_,hS⟩ := h
  obtain ⟨M,hM⟩ := exists_nat_gt S
  have hm : ∀ᵐ s ∂A.G, s ≤ (M:ℝ) := hS.mono fun _ hv => hv.trans hM.le
  intro ε he
  obtain ⟨n,hn,ht⟩ := supported_precision A hK hs hm he
  let E := (Finset.range (M*n+1)).image (fun i : ℕ => (i:ℚ)/n)
  refine ⟨insert (M:ℚ) E,?_,?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · positivity
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    positivity
  intro B hr hc
  have hu := hc M (Finset.mem_insert_self _ _)
  rw [Rat.cast_natCast, (cdf_one_iff A M).mpr hm] at hu
  refine ht B hr hu ?_
  intro i _ hi
  have ha := hc ((i:ℚ)/n) (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ.mpr hi),rfl⟩))
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast] at ha
  rw [ha,sub_self,abs_zero]
  positivity

theorem CDFControlsAll.at_threshold {A : Data} (h : CDFControlsAll K A)
    {t : ℝ} (ht : 0 ≤ t) : CDFControlsAt K A t := by
  classical
  intro ε he
  obtain ⟨E,_,hc⟩ := h ε he
  refine ⟨E.image (fun q : ℚ => (q:ℝ)),fun B hr _ hx => (hc B hr ?_).2 t ht⟩
  intro q hq
  exact hx _ (Finset.mem_image.mpr ⟨q,hq,rfl⟩)

theorem cdf_controls_at_iff_bounded (hK : 2 ≤ K) (hs : A.offered < (K:ℝ))
    {t : ℝ} (ht : 0 ≤ t) : CDFControlsAt K A t ↔ Bounded A := by
  refine ⟨?_,fun h => (cdf_controls_of_bounded A hK hs h).at_threshold ht⟩
  intro h
  by_contra hb
  have hK' : 0 < (K:ℝ) := Nat.cast_pos.mpr (by omega)
  have hu : A.strictTail K t < 1 := by
    apply lt_of_mul_lt_mul_left _ hK'.le
    rw [mul_one]
    exact (delay_bounds A hK hs ht).2.trans_lt hs
  have he := half_pos (sub_pos.mpr hu)
  obtain ⟨S,hS⟩ := h _ he
  obtain ⟨R,hR⟩ := S.finite_toSet.bddAbove
  obtain ⟨B,hr,_,hs',_,hc,_,hg⟩ := cdf_pressure A hK hs hb R t zero_lt_one he
  have hd := hS B hr hs' (fun x hx => hc x (hR hx))
  linarith only [(abs_lt.mp hd).2,hg t ht le_rfl]

/-- At every stable reference law, local control of one threshold and
simultaneous control of all thresholds are each equivalent to bounded support. -/
theorem cdf_controls_iff_bounded (hK : 2 ≤ K) (hs : A.offered < (K:ℝ)) :
    CDFControlsAll K A ↔ Bounded A :=
  ⟨fun h => (cdf_controls_at_iff_bounded A hK hs le_rfl).mp (h.at_threshold le_rfl),
    cdf_controls_of_bounded A hK hs⟩

end MGkQueue.Information
