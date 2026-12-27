module

public import ArrivalProcess
public import RecoveryGrid
public import RankSearchName

@[expose] public section

/-!
# Numerical answers for an arbitrary customer

The same numerical inputs suffice for every tagged arrival. In particular
a name of the capped expectation is available even if the full mean is
infinite. Neither the integer-load label nor a second moment is used.
-/

open Filter Topology MeasureTheory
open scoped ENNReal
namespace MGkQueue.RationalGrid

namespace Cap

/-- Mesh and probability errors for the physical cap, in physical time. -/
def allowance (d : Oracle) (k q h n : ℕ) (H : Name) : Name := fun p =>
  H p / Recovery.panels n p + H p * error d k q h n p

/-- Use a merged-state table only after both scalar checks pass. -/
def lower (d : Oracle) (k n : ℕ) (rate H : Name) : Name := fun p =>
  Recovery.capped d k n (fun i => rate i * H i) p / rate p

def proposal (d : Oracle) (k : ℕ) (rate H : Name) (ε : ℚ) (j : ℕ) : Box :=
  let (a,b) := Nat.unpair j
  let (q,h) := Nat.unpair a
  let (n,p) := Nat.unpair b
  combine ε (test d k q h p) (allowance d k q h n H p) (fun _ => lower d k n rate H p)

/-- A bounded search for the mean capped at H. K is the server count. -/
def search (d : Oracle) (K : ℕ) (rate H : Name) : Search :=
  fun ε => seek (proposal d (K-1) rate H ε)

variable {d : Oracle} {K : ℕ} {A : Data} {rate H : Name} {x : ℝ}
    (hK : 2 ≤ K) (hs : A.offered < (K:ℝ)) (hd : Presents d A.input)
    (hr : Names rate A.rate) (hx : Names H x) (hn : 0 ≤ x)

include hK hs hd hx in
lemma allowance_spec (q h n : ℕ) :
    Names (allowance d (K-1) q h n H)
      (rankAllowance (TailOnly.error A.input.tail (K-1) q h) x n) :=
  (hx.div (Recovery.panels_spec n) (by positivity)).add
    (hx.mul (error_spec hd (A.stable (K:=K) (by omega) hs) q h n))

include hd hr hx in
lemma lower_spec (K n : ℕ) : Names (lower d (K-1) n rate H) (A.capApprox K n (n+1) x) := by
  have he := (Recovery.capped_spec hd (K-1) n (hr.mul hx)).div hr A.positive
  simpa only [Data.capApprox, rankSum, Nat.cast_add, Nat.cast_one, lower] using! he

include hK hs hd hr hx hn

theorem solves : Solves (search d K rate H) (A.truncatedMean K x) := by
  intro ε hε
  have hl := A.stable (K:=K) (by omega) hs
  have hR := full_resolution K hK A hs
  constructor
  · intro fuel b hb
    obtain ⟨j,rfl,hj⟩ := seek_output hb
    unfold proposal at hj ⊢
    generalize Nat.unpair j = z at hj ⊢
    obtain ⟨a,b⟩ := z
    dsimp only at hj ⊢
    generalize Nat.unpair a = u at hj ⊢
    generalize Nat.unpair b = v at hj ⊢
    obtain ⟨q,h⟩ := u
    obtain ⟨n,p⟩ := v
    dsimp only at hj ⊢
    obtain ⟨ht,ht',he,_,hg,hw,hl',hu'⟩ := combine_ok hj
    have hh : ((test d (K-1) q h p).hi:ℝ) < 1 / 2 := by
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using! (Rat.cast_lt (K:=ℝ)).mpr ht'
    have hc := ((test_spec hd hl q h).sound p ht).2.trans hh.le
    obtain ⟨_,h₁,h₂⟩ := (hR.calculation q h hc).evaluation.capped n (n+1) (by omega) x hn
    obtain ⟨h₃,h₄⟩ := (lower_spec hd hr hx K n).sound p hg
    have h₅ := (allowance_spec hK hs hd hx q h n).sound p he
    rw [Nat.cast_add,Nat.cast_one,add_assoc] at h₂
    refine ⟨hj, ?_⟩
    rw [hl',hu',Rat.cast_add]
    exact ⟨h₃.trans h₁,h₂.trans (add_le_add h₄ h₅.2),hw⟩
  · obtain ⟨q,h,hh⟩ := hR.feasible
    have hT := (hR.calculation q h hh.le).evaluation.tail
    have he : Tendsto (rankAllowance (TailOnly.error A.input.tail (K-1) q h) x)
        atTop (𝓝 0) := by
      have ha := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul x
      simpa only [rankAllowance, mul_zero, zero_add, ← mul_div_assoc, mul_one]
        using! ha.add (hT.tends.const_mul x)
    obtain ⟨n,hn'⟩ := (he.eventually (gt_mem_nhds (Rat.cast_pos.mpr hε))).exists
    obtain ⟨p,hp⟩ := (combine_ready (test_spec hd hl q h)
      (allowance_spec hK hs hd hx q h n) (lower_spec hd hr hx K n) hh hn').exists
    apply seek_success (j := Nat.pair (Nat.pair q h) (Nat.pair n p))
    simpa only [proposal,Nat.unpair_pair] using! hp

theorem name : Names (nameOfSearch (search d K rate H)) (A.truncatedMean K x) :=
  nameOfSearch_spec (solves hK hs hd hr hx hn)

end Cap

end MGkQueue.RationalGrid

namespace MGkQueue
open Arrivals RationalGrid

/-- At every arrival in the same process, both numerical searches solve
their physical targets at every positive rational tolerance. The rational
coefficients represent the full mean, including its possible infinite value. -/
structure CustomerAnswers (K : ℕ) (A : Data) (d : Oracle) (r : Name) : Prop where
  tail : ∀ j : ℕ, ∀ {t : ℝ} {x : Name}, Names x t → 0 ≤ t →
    Solves (probability d K r x)
      ((stationary A K).real {w | t < startTime A j w - epoch j w})
  capped : ∀ j : ℕ, ∀ {H : ℝ} {x : Name}, Names x H → 0 ≤ H →
    Solves (Cap.search d K r x)
      (∫ w, min (startTime A j w - epoch j w) H ∂stationary A K)
  refines : Refines d (K-1) r
  mean : ∀ j : ℕ, ∀ h : Refines d (K-1) r, MeanAnswer (estimate d (K-1) r h)
    (∫⁻ w, ENNReal.ofReal (startTime A j w - epoch j w) ∂stationary A K)

theorem customer_answers {K : ℕ} (hK : 2 ≤ K) {A : Data} (hs : A.offered < (K:ℝ))
    {d : Oracle} {r : Name} (hd : Presents d A.input) (hr : Names r A.rate) :
    CustomerAnswers K A d r := by
  have hp : 0 < K := by omega
  have hn := numerical hK hs hd hr
  refine ⟨?_,?_,hn.refines,?_⟩
  · intro j t x hx ht
    simp only [startTime,add_sub_cancel_left]
    rw [wait_tail A hp hs]
    exact fun _ hε => probability_spec K hK A hs hd hr hx ht hε
  · intro j H x hx hH
    have hu := Cap.solves hK hs hd hr hx hH
    have hl := state_law A hp hs j
    rw [Data.truncatedMean, ← hl.map_eq, integral_map hl.measurable.aemeasurable
      ((wait_meas A).min measurable_const).aestronglyMeasurable] at hu
    simp only [startTime,add_sub_cancel_left]
    exact hu
  · intro j h
    simp only [startTime,add_sub_cancel_left]
    rw [wait_mean A hp hs]
    exact hn.mean h

/-- End-to-end statement. The assumptions concern only the given queue.
The input representation appears inside the numerical conclusion. -/
theorem certified_customer_wait (K : ℕ) (hK : 2 ≤ K) (r : ℝ) (hr : 0 < r)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hn : ∀ᵐ s ∂G, 0 ≤ s)
    (hs : ENNReal.ofReal r * serviceMean G < K) :
    let A := Data.ofStable hr hn hs
    ArrivalResolution K A ∧
      ∀ {d : Oracle} {rate : Name}, Presents d A.input → Names rate r →
        CustomerAnswers K A d rate :=
  ⟨stationary_arrival_resolution K hK r hr G hn hs, fun hd hr' =>
    customer_answers hK (Data.ofStable_load hr hn hs) hd hr'⟩

end MGkQueue
