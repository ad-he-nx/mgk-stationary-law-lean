module

public import TailSampler
public import AtomicChecked

@[expose] public section

/-!
# The entire stationary FCFS waiting tail in a finite rational record

A single call computes the envelope for every nonnegative time. The
result can be saved and queried without further service or rate access.
-/

open Filter Topology MeasureTheory
namespace MGkQueue
namespace RationalGrid

def tailSamples (d : Oracle) (K : ℕ) (rate : Name) (depth : ℕ) : Oracle :=
  fun x => probabilityName d K rate (fun _ => Box.point x) depth

/-- Uniform error at every threshold, including zero and the infinite
unbounded tail. The input precision and sample cutoff are searched. -/
theorem uniform_tail {K : ℕ} (hK : 2 ≤ K) {A : Data} (hs : A.offered < (K:ℝ))
    {d : Oracle} {rate : Name} (hd : Presents d A.input) (hr : Names rate A.rate)
    (depth : ℕ) {ε : ℚ} (he : 0 < ε) :
    Envelope.Ready (tailSamples d K rate depth) rate ε ∧
    ∀ h : Envelope.Ready (tailSamples d K rate depth) rate ε,
      (Envelope.build (tailSamples d K rate depth) rate ε h).Covers (A.strictTail K) ε := by
  have hp : 0 < K := by omega
  haveI : IsProbabilityMeasure (A.stationaryFCFS K) :=
    (fcfs (K-1)).stationary_prob _ (A.stable hp hs)
  have hf (x : ℚ) (hx : 0 ≤ x) :
      Names (tailSamples d K rate depth x) (A.strictTail K x) :=
    probabilityName_spec hK hs hd hr (Names.point x) (Rat.cast_nonneg.mpr hx) depth
  exact ⟨Envelope.ready_of_names hf (A.strictTail_zero_atTop hp hs) hr A.positive he,
    Envelope.build_spec (fun _ _ => measureReal_nonneg)
      (fun _ _ => (measureReal_mono (Set.subset_univ _)).trans_eq (mass_one (A.stationaryFCFS K))) (A.strictTail_anti hp hs)
      (fun _ _ => A.strictTail_rate hp hs) A.positive hr he hf⟩

end RationalGrid

namespace Atomic
open RationalGrid

def envelope (A : Atomic) (K depth : ℕ) (ε : ℚ) (hK : 2 ≤ K)
    (hs : A.load < (K:ℚ)) (he : 0 < ε) : Envelope :=
  Envelope.build _ _ _ (uniform_tail hK (A.stable hs) A.presents A.rate_spec depth he).1

theorem envelope_spec (A : Atomic) (K depth : ℕ) (ε : ℚ) (hK : 2 ≤ K)
    (hs : A.load < (K:ℚ)) (he : 0 < ε) :
    (A.envelope K depth ε hK hs he).Covers (A.data.strictTail K) ε :=
  (uniform_tail hK (A.stable hs) A.presents A.rate_spec depth he).2 _

/-- A raw entry point that also checks the input law. -/
def envelope? (r : ℚ) (xs : List (ℚ × ℚ)) (K : ℕ) (ε : ℚ) (depth : ℕ := 0) :
    Option Envelope := do
  let A ← read? r xs
  if h : 2 ≤ K ∧ A.load < (K:ℚ) ∧ 0 < ε then some (A.envelope K depth ε h.1 h.2.1 h.2.2)
  else none

theorem envelope?_spec {r ε : ℚ} {xs : List (ℚ × ℚ)} {K depth : ℕ} {E : Envelope}
    (h : envelope? r xs K ε depth = some E) :
    ∃ A : Atomic, A.rate = r ∧ A.atoms = xs ∧ 2 ≤ K ∧ A.load < (K:ℚ) ∧
      0 < ε ∧ E.Covers (A.data.strictTail K) ε := by
  obtain ⟨A,ha,hb⟩ := Option.bind_eq_some_iff.mp h
  split at hb
  · rename_i hv
    cases hb
    exact ⟨A,(read?_iff.mp ha).1,(read?_iff.mp ha).2,hv.1,hv.2.1,hv.2.2,
      A.envelope_spec _ _ _ hv.1 hv.2.1 hv.2.2⟩
  · cases hb

end Atomic
end MGkQueue
