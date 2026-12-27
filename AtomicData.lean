module

public import BoundedService

@[expose] public section

/-!
# Finite rational service laws in physical units

Each list entry is a pair (service time, probability). Repeated service
times, zero weights, and zero service times are allowed. The measure
sums over list indices, so equal entries retain their multiplicity.
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal
namespace MGkQueue

structure Atomic where
  rate : ℚ
  atoms : List (ℚ × ℚ)
  positive : 0 < rate
  valid : ∀ a ∈ atoms, 0 ≤ a.1 ∧ 0 ≤ a.2
  total : (atoms.map Prod.snd).sum = 1

namespace Atomic
open RationalGrid

variable (A : Atomic)

/-- Rational expectation under the finite service law. -/
def expect (f : ℚ → ℚ) : ℚ := (A.atoms.map (fun a => a.2 * f a.1)).sum

def load : ℚ := A.rate * A.expect id

def bound : ℚ := A.atoms.foldr (fun a b => max a.1 b) 0

def stopLoss (x : ℚ) : ℚ := A.expect (fun s => max (A.rate*s - x) 0)

def oracle : Oracle := fun x _ => Box.point (A.stopLoss x)
def rateName : Name := fun _ => Box.point A.rate

private lemma fold_bound (as : List (ℚ × ℚ)) :
    0 ≤ as.foldr (fun a b => max a.1 b) 0 ∧
    ∀ a ∈ as, a.1 ≤ as.foldr (fun a b => max a.1 b) 0 := by
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.foldr_cons]
    refine ⟨ih.1.trans (le_max_right _ _), ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|h
    · exact le_max_left _ _
    · exact (ih.2 _ h).trans (le_max_right _ _)

lemma bound_nn : 0 ≤ A.bound := (fold_bound A.atoms).1

lemma size_le {a : ℚ × ℚ} (ha : a ∈ A.atoms) : a.1 ≤ A.bound :=
  (fold_bound A.atoms).2 a ha

lemma sample_valid (i : Fin A.atoms.length) :
    0 ≤ (A.atoms.get i).1 ∧ 0 ≤ (A.atoms.get i).2 :=
  A.valid _ (List.get_mem _ i)

lemma map_sum (f : ℚ × ℚ → ℚ) :
    (A.atoms.map f).sum = ∑ i : Fin A.atoms.length, f (A.atoms.get i) := by
  have he := List.map_ofFn (f := A.atoms.get) (g := f)
  rw [List.ofFn_get] at he
  rw [he, List.sum_ofFn]
  rfl

noncomputable section

def component (i : Fin A.atoms.length) : Measure ℝ :=
  ENNReal.ofReal ((A.atoms.get i).2 : ℝ) • Measure.dirac ((A.atoms.get i).1 : ℝ)

def law : Measure ℝ := Measure.sum A.component

lemma law_prob : IsProbabilityMeasure A.law := by
  constructor
  have ht := A.total
  rw [A.map_sum] at ht
  have ht' : (∑ i : Fin A.atoms.length, ((A.atoms.get i).2:ℝ)) = 1 := by exact_mod_cast ht
  simp only [law, Measure.sum_apply _ MeasurableSet.univ, component, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one, tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun i _ => Rat.cast_nonneg.mpr (A.sample_valid i).2), ht', ENNReal.ofReal_one]

lemma law_prop {P : ℝ → Prop} (hp : ∀ a ∈ A.atoms, P a.1) :
    ∀ᵐ s ∂A.law, P s := by
  apply Measure.ae_sum_iff.mpr
  intro i
  apply Measure.ae_smul_measure
  simpa only [ae_dirac_eq, Filter.eventually_pure] using! hp _ (List.get_mem A.atoms i)

lemma component_int (i : Fin A.atoms.length) (f : ℝ → ℝ) :
    Integrable f (A.component i) :=
  (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma law_int (f : ℝ → ℝ) : Integrable f A.law := by
  rw [law, Measure.sum_fintype, integrable_finsetSum_measure]
  exact fun i _ => A.component_int i f

/-- Queue input with the physical service law. -/
def data : Data where
  rate := A.rate
  positive := Rat.cast_pos.mpr A.positive
  G := A.law
  prob := A.law_prob
  nonnegative := A.law_prop (fun a ha => Rat.cast_nonneg.mpr (A.valid a ha).1)
  integrable := A.law_int _

lemma support : ∀ᵐ s ∂A.data.G, s ≤ (A.bound:ℝ) :=
  A.law_prop (fun _ ha => Rat.cast_le.mpr (A.size_le ha))

/-- The rational expectation agrees with the integral, provided the two
integrands agree on the nonnegative rational arguments. -/
theorem expect_spec {f : ℚ → ℚ} {g : ℝ → ℝ}
    (h : ∀ s : ℚ, 0 ≤ s → (f s:ℝ) = g s) :
    (A.expect f:ℝ) = ∫ s, g s ∂A.data.G := by
  change _ = ∫ s, g s ∂A.law
  rw [expect, A.map_sum, Rat.cast_sum, law, Measure.sum_fintype,
    integral_finsetSum_measure (fun i _ => A.component_int i g)]
  apply Finset.sum_congr rfl
  intro i _
  rw [component, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (A.sample_valid i).2),
    smul_eq_mul, Rat.cast_mul, h _ (A.sample_valid i).1]

lemma load_eq : (A.load:ℝ) = A.data.offered := by
  rw [load, Rat.cast_mul, A.expect_spec (f := id) (g := fun s => s) (fun _ _ => rfl)]
  rfl

lemma load_input : (A.load:ℝ) = A.data.input.load := A.load_eq.trans A.data.load_eq.symm

lemma load_nn : 0 ≤ A.load :=
  Rat.cast_nonneg.mp (A.data.input.load_nn.trans_eq A.load_input.symm)

lemma rate_spec : Names A.rateName A.data.rate := Names.point _

theorem stopLoss_eq (x : ℚ) : (A.stopLoss x:ℝ) = A.data.input.tail x := by
  change _ = ∫ y, excess x (size y) ∂A.data.G.map A.data.scale
  rw [integral_map A.data.scale_meas.aemeasurable
    (show Measurable (fun y => excess x (size y)) by unfold size excess; fun_prop).aestronglyMeasurable]
  apply A.expect_spec
  intro s hs
  have hp := mul_nonneg (Rat.cast_pos (K := ℝ) |>.mpr A.positive).le
    (Rat.cast_nonneg.mpr hs)
  simp only [Rat.cast_max, Rat.cast_sub, Rat.cast_mul, Rat.cast_zero, Data.scale,
    data, size, excess, max_eq_left hp]

theorem presents : Presents A.oracle A.data.input := by
  intro x _
  rw [← A.stopLoss_eq]
  exact Names.point _

lemma stable {K : ℕ} (hs : A.load < (K:ℚ)) : A.data.offered < (K:ℝ) := by
  rw [← A.load_eq]
  exact_mod_cast hs

end
end Atomic
end MGkQueue

