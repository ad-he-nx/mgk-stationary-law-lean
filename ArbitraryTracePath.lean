module

public import ArbitraryLabelled

@[expose] public section

/-!
# The whole ordered queue path as a measurable function of its inputs

The initial sorted vector and the sequence of all service and gap pairs
determine the complete sequence of sorted workloads, waits and input
pairs. In this reduction to physical coordinates all choices between
tied servers are allowed.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.Arbitrary

/-- Initial workloads and all future input pairs, in physical time. -/
abbrev Seed (K : ℕ) := (Fin K → ℝ) × (ℕ → Arrivals.Mark)

/-- The ordered workloads, wait and input pair at every arrival. -/
abbrev Trace (K : ℕ) := ℕ → (Fin K → ℝ) × ℝ × Arrivals.Mark

variable {K k : ℕ}

namespace Simulation

def charge (v : Vec k) (p : Arrivals.Mark) : Vec k :=
  fun i => max (v i + (if i = 0 then p.1 else 0) - p.2) 0

def levels : ℕ → Seed (k+1) → Vec k
  | 0, z => ordered z.1
  | n+1, z => ordered (charge (levels n z) (z.2 n))

def run (z : Seed (k+1)) : Trace (k+1) :=
  fun n => (levels n z, levels n z 0, z.2 n)

lemma charge_meas : Measurable (fun z : Vec k × Arrivals.Mark => charge z.1 z.2) := by
  apply measurable_pi_lambda
  intro i
  unfold charge
  split <;> fun_prop

lemma levels_meas (n : ℕ) : Measurable (levels (k := k) n) := by
  induction n with
  | zero => exact Queue.ordered_meas.comp measurable_fst
  | succ n ih =>
    exact Queue.ordered_meas.comp (charge_meas.comp
      (ih.prodMk ((measurable_pi_apply n).comp measurable_snd)))

theorem run_meas : Measurable (run (k := k)) :=
  Measurable.of_eval fun n => (levels_meas n).prodMk
    (((measurable_pi_apply 0).comp (levels_meas n)).prodMk
      ((measurable_pi_apply n).comp measurable_snd))

lemma sorted (n : ℕ) (z : Seed (k+1)) : Monotone (levels n z) := by
  cases n with
  | zero => exact Tuple.monotone_sort z.1
  | succ n => exact Tuple.monotone_sort (charge (levels n z) (z.2 n))

theorem step (n : ℕ) (z : Seed (k+1)) :
    Step (levels n z) (levels (n+1) z) (z.2 n).1 (z.2 n).2 (levels n z 0) := by
  let v := charge (levels n z) (z.2 n)
  refine ⟨0, fun j => sorted n z (Fin.zero_le j), rfl, (Tuple.sort v).symm, ?_⟩
  intro j
  change v (Tuple.sort v ((Tuple.sort v).symm j)) = v j
  rw [Equiv.apply_symm_apply]

end Simulation

namespace Queue

variable {Ω : Type*} (Q : Queue K Ω)

def stream (ω : Ω) : ℕ → Arrivals.Mark := fun n => Q.marks n ω

def seed (ω : Ω) : Seed K := (Q.sorted 0 ω, Q.stream ω)

def trace (ω : Ω) : Trace K := fun n => (Q.sorted n ω, Q.waiting n ω, Q.marks n ω)

/-- The initial ordered workloads are independent of the full i.i.d.
input sequence. The law of those workloads is left unspecified. -/
def FreshStream [MeasurableSpace Ω] (A : Data) (P : Measure Ω) : Prop :=
  P.map Q.seed = (P.map (Q.sorted 0)).prod (Stream.law (Arrivals.marks A))

/-- The trace agrees pointwise with the measurable iteration whenever
the physical FCFS rule holds at every arrival. -/
theorem simulate (Q : Queue (k+1) Ω) (ω : Ω)
    (hu : ∀ n, Step (Q.before n ω) (Q.before (n+1) ω)
      (Q.service n ω) (Q.gap n ω) (Q.waiting n ω)) :
    Q.trace ω = Simulation.run (Q.seed ω) := by
  let z := Q.seed ω
  let v := fun n => Q.before n ω
  let u := fun n => Simulation.levels n z
  have he : ordered (v 0) = ordered (u 0) := by
    rw [ordered_mono (Simulation.sorted 0 z)]
    exact (ordered_mono (Tuple.monotone_sort (v 0))).symm
  have ha := paths_agree (v := v) (u := u) (s := fun n => Q.service n ω)
    (t := fun n => Q.gap n ω) (w := fun n => Q.waiting n ω) (w' := fun n => u n 0)
    he hu (fun n => Simulation.step n z)
  funext n
  exact Prod.ext ((ha n).1.trans (ordered_mono (Simulation.sorted n z)))
    (Prod.ext (ha n).2 rfl)

namespace Stationary

variable [MeasurableSpace Ω] {Q : Queue K Ω} {A : Data} {P : Measure Ω}
    (h : Q.Stationary A P)
include h

lemma stream_meas : Measurable Q.stream :=
  Measurable.of_eval fun n => (h.input n).measurable

lemma seed_meas : Measurable Q.seed :=
  (ordered_meas.comp (h.measurable 0)).prodMk h.stream_meas

omit h in
theorem simulate_ae {k : ℕ} {Q : Queue (k+1) Ω} (h : Q.Stationary A P) :
    Q.trace =ᵐ[P] Simulation.run ∘ Q.seed := by
  filter_upwards [ae_all_iff.mpr h.update] with ω hw
  exact Q.simulate ω hw

theorem trace_meas (hK : 0 < K) : AEMeasurable Q.trace P := by
  cases K with
  | zero => omega
  | succ k =>
    exact (Simulation.run_meas.comp h.seed_meas).aemeasurable.congr h.simulate_ae.symm

omit h in
theorem trace_of_seed {k : ℕ} {Q : Queue (k+1) Ω} (h : Q.Stationary A P) :
    P.map Q.trace = (P.map Q.seed).map Simulation.run := by
  rw [Measure.map_congr h.simulate_ae, Measure.map_map Simulation.run_meas h.seed_meas]

end Stationary
end Queue
end MGkQueue.Arbitrary
