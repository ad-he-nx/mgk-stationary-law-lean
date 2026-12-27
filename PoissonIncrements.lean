module

public import PoissonCount
public import InfiniteStreams

@[expose] public section

/-!
# Independent Poisson increments in physical time

A list of pairs records nonnegative interval lengths and the required
count in each successive interval. We prove the joint probability is
the product of the Poisson probabilities for *every* such list.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.Poisson

abbrev Test := List (ℝ≥0 × ℕ)

def time (w : Gaps) (n : ℕ) := ∑ i ∈ Finset.range n, w i

lemma time_zero (w : Gaps) : time w 0 = 0 := by simp [time]

lemma time_rest (w : Gaps) (n : ℕ) :
    time w (n+1) = w 0 + time (rest w) n := by
  rw [time, Finset.sum_range_succ', add_comm]; rfl

lemma time_one (w : Gaps) : time w 1 = w 0 := by simp [time]

def windows : Test → Set Gaps
  | [] => univ
  | (t,n)::L => window t n (windows L)

lemma windows_meas (L : Test) : MeasurableSet (windows L) := by
  induction L with
  | nil => exact MeasurableSet.univ
  | cons p _ ih => exact window_meas ih p.1 p.2

def likelihood (r : ℝ) (L : Test) := (L.map fun p => mass r p.1 p.2).prod

theorem windows_law (r : ℝ) (hr : 0 < r) (L : Test) :
    law r hr (windows L) = likelihood r L := by
  haveI := isProbabilityMeasure_expMeasure hr
  induction L with
  | nil => simp [windows,likelihood,law]
  | cons p L ih =>
    rw [windows]
    exact (window_prob (windows_meas L) hr p.2 p.1.property).trans
      (congrArg (mass r p.1 p.2 * ·) ih)

/-- At time u, m arrivals after time zero have been consumed. The remaining
gaps v give the original absolute epochs E after subtracting u. -/
structure From (E : ℕ → ℝ) (m : ℕ) (u : ℝ) (v : Gaps) : Prop where
  start : E m ≤ u
  pos : ∀ i, 0 < v i
  times : ∀ i, E (m + (i+1)) = u + time v (i+1)

variable {E : ℕ → ℝ} {m : ℕ} {u t : ℝ} {v : Gaps}

lemma From.hit (h : From E m u v) : E (m+1) = u + v 0 := by
  simpa only [Nat.zero_add,time_one] using! h.times 0

lemma From.consume (h : From E m u v) :
    From E (m+1) (u+v 0) (rest v) := by
  refine ⟨h.hit.le,fun i => h.pos (i+1),?_⟩
  intro i
  rw [show m+1+(i+1) = m+(i+1+1) by omega, h.times, time_rest v (i+1), add_assoc]

lemma From.empty (h : From E m u v) (ht : 0 ≤ t) (hx : t < v 0) :
    From E m (u+t) (join (v 0-t,rest v)) := by
  refine ⟨h.start.trans (le_add_of_nonneg_right ht),?_,?_⟩
  · intro i
    cases i with
    | zero => exact sub_pos.mpr hx
    | succ i => exact h.pos (i+1)
  · intro i
    rw [h.times, time_rest v, time_rest (join _)]
    change u + (v 0 + time (rest v) i) = u+t+(v 0-t + time (rest v) i)
    ring

/-- Exactly n epochs have been passed when E(m+n) ≤ u+t < E(m+n+1).
The arbitrary continuation is the event tested after the interval. -/
lemma window_iff (H : Set Gaps) (P : ℕ → ℝ → Prop)
    (hc : ∀ {w i y}, From E i y w → (w ∈ H ↔ P i y)) (n : ℕ)
    (h : From E m u v) (ht : 0 ≤ t) :
    v ∈ window t n H ↔
      E (m+n) ≤ u+t ∧ u+t < E (m+n+1) ∧ P (m+n) (u+t) := by
  induction n generalizing m u v t with
  | zero =>
    rw [window, mem_setOf_eq, Nat.add_zero, h.hit, add_lt_add_iff_left]
    have h₀ := h.start.trans (le_add_of_nonneg_right ht)
    exact ⟨fun ⟨hx,hp⟩ => ⟨h₀,hx,(hc (h.empty ht hx)).mp hp⟩,
      fun ⟨_,hx,hp⟩ => ⟨hx,(hc (h.empty ht hx)).mpr hp⟩⟩
  | succ n ih =>
    have hh : E (m+1) ≤ E (m+(n+1)) := by
      rw [h.hit,h.times n,time_rest]
      exact add_le_add le_rfl (le_add_of_nonneg_right
        (Finset.sum_nonneg fun i _ => (h.pos (i+1)).le))
    have step (hz : v 0 ≤ t) := ih h.consume (sub_nonneg.mpr hz)
    have he : u + v 0 + (t-v 0) = u+t := by ring
    simp only [he, show m+1+n = m+(n+1) by omega] at step
    rw [window,mem_setOf_eq]
    refine ⟨fun ⟨hx,hp⟩ => (step hx.2).mp hp,?_⟩
    intro hp
    have hz : v 0 ≤ t := (add_le_add_iff_left u).mp
      (h.hit.symm.trans_le (hh.trans hp.1))
    exact ⟨⟨h.pos 0,hz⟩,(step hz).mpr hp⟩

/-- Counts in successive intervals (a,b], described directly by the
arrival epochs. The customer at time zero is the reference arrival. -/
def counts (E : ℕ → ℝ) (m : ℕ) (u : ℝ) : Test → Prop
  | [] => True
  | (t,n)::L => E (m+n) ≤ u+t ∧ u+t < E (m+n+1) ∧ counts E (m+n) (u+t) L

lemma windows_iff (L : Test) (h : From E m u v) :
    v ∈ windows L ↔ counts E m u L := by
  induction L generalizing m u v with
  | nil => simp [windows,counts]
  | cons p L ih =>
    rw [windows,counts]
    exact window_iff (windows L) (fun i y => counts E i y L) (fun hw => ih hw)
      p.2 h p.1.property

end MGkQueue.Poisson

namespace MGkQueue.Arrivals

open MGkQueue.Poisson

variable {k : ℕ} (A : Data) (π : Measure (State k)) [IsProbabilityMeasure π]

theorem gapStream :
    MeasurePreserving (fun w n => gapTime n w) (Arrivals.law A π) (Poisson.law A.rate A.positive) := by
  haveI := isProbabilityMeasure_expMeasure A.positive
  exact measurePreserving_snd.comp (measurePreserving_snd.comp (inputs_joint A π))

/-- The probability of every finite list of specified successive arrival
counts is the product of the Poisson masses with means rate × length. -/
theorem poisson_increments (L : Test) :
    Arrivals.law A π {w | Poisson.counts (fun i => epoch i w) 0 0 L} = likelihood A.rate L := by
  have h := (gapStream A π).measure_preimage (windows_meas L).nullMeasurableSet
  refine Eq.trans (measure_congr ?_) (h.trans (windows_law A.rate A.positive L))
  filter_upwards [valid_marks A π] with w hw
  have hf : From (fun i => epoch i w) 0 0 (fun i => gapTime i w) := by
    refine ⟨by simp [epoch],fun i => (hw i).2,?_⟩
    intro i
    rw [Nat.zero_add,zero_add]; rfl
  exact (windows_iff L hf).symm

theorem poisson_count (t : ℝ≥0) (n : ℕ) :
    Arrivals.law A π {w | epoch n w ≤ t ∧ (t:ℝ) < epoch (n+1) w} =
      ENNReal.ofReal (Real.exp (-(A.rate*t)) * (A.rate*t)^n / (n.factorial:ℝ)) := by
  simpa [Poisson.counts,likelihood,mass] using! poisson_increments A π [(t,n)]

end MGkQueue.Arrivals
