module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Measurability
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr

/-!
# Exact stationary analysis of the M/G/k queue by a positive series with uniform error bounds

The theorem `MGkQueue.stationary_law`
takes the actual server count, a positive arrival rate and a nonnegative
service law with finite mean. The load must be strictly below capacity.

The state records ordered workloads and the FCFS schedule. Each transition
draws an independent service and exponential gap. Internal clocks are in
mean interarrival times. The type `State k` has k + 1 servers, so a least
workload is always defined.

`MGkQueue.Certificate` gives the finite-history series and its uniform
error bound. `MGkQueue.Model.first_moment` allows infinite expectations.
`MGkQueue.Data.mean_wait` proves the two-sided bounds in original time units.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
@[expose] public section
noncomputable section
namespace MGkQueue

section Base
/-! ## Ordered workloads and the FCFS recursion
Time is measured in mean interarrival times. The number of servers is k + 1.
The coordinates are the workloads after allocating the waiting line in order.
-/
variable {k : ℕ}

abbrev Vec (k : ℕ) := Fin (k+1) → ℝ
def ranked (v : Vec k) : Vec k := v ∘ Tuple.sort v

lemma rank_test (v : Vec k) (i : Fin (k+1)) (c : ℝ) :
    ranked v i ≤ c ↔ i.val < Fintype.card {j // v j ≤ c} := by
  unfold ranked
  rw [← Tuple.lt_card_le_iff_apply_le_of_monotone (j := i) (a := c) (Tuple.monotone_sort v), ← Fintype.card_subtype]
  exact Iff.of_eq (congrArg (fun z => i.val < z) (Fintype.card_congr
    ((Tuple.sort v).subtypeEquiv (p := fun j => ranked v j ≤ c)
      (q := fun j => v j ≤ c) (fun _ => Iff.rfl))))

lemma ranked_mono : Monotone (@ranked k) := by
  intro u v h i
  apply (rank_test u i _).2
  exact lt_of_lt_of_le ((rank_test v i _).1 le_rfl)
    (Fintype.card_subtype_mono _ _ fun j hj => (h j).trans hj)

lemma ranked_meas : Measurable (@ranked k) := by
  classical
  refine Measurable.of_eval fun i => measurable_of_Iic fun c => ?_
  have eq : (fun v : Vec k => ranked v i) ⁻¹' Iic c =
      ⋃ σ : Equiv.Perm (Fin (k+1)),
        (⋂ a, ⋂ b, ⋂ (_ : a ≤ b), {v : Vec k | v (σ a) ≤ v (σ b)}) ∩
        {v : Vec k | v (σ i) ≤ c} := by
    ext v
    simp only [mem_preimage, mem_Iic, mem_iUnion, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · exact fun h => ⟨Tuple.sort v, fun _ _ hab => Tuple.monotone_sort v hab, h⟩
    · rintro ⟨σ, hs, hc⟩
      have hm : Monotone (v ∘ σ) := fun {_ _} h => hs _ _ h
      unfold ranked
      rw [← Tuple.comp_sort_eq_comp_iff_monotone.mpr hm]
      exact hc
  rw [eq]
  exact MeasurableSet.iUnion fun σ => MeasurableSet.inter
    (.iInter fun _ => .iInter fun _ => .iInter fun _ =>
      measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _))
    (measurableSet_le (measurable_pi_apply _) measurable_const)

abbrev Work (k : ℕ) := {v : Vec k // Monotone v ∧ ∀ i, 0 ≤ v i}

def idle (k : ℕ) : Work k := ⟨fun _ => 0, monotone_const, fun _ => le_rfl⟩
lemma idle_le (v : Work k) : idle k ≤ v := v.2.2
lemma least_le (v : Work k) (i : Fin (k+1)) : v.val 0 ≤ v.val i := v.2.1 (Fin.zero_le _)

def size (s : ℝ) := max s 0

def post (v : Work k) (s : ℝ) : Vec k :=
  fun i => v.val i + if i = 0 then size s else 0

lemma post_nn (v : Work k) (s : ℝ) (i : Fin (k+1)) : 0 ≤ post v s i := by
  unfold post size
  split <;> exact add_nonneg (v.2.2 _) (by positivity)

/-- Kiefer–Wolfowitz update. On the support of the input, both marks are nonnegative. -/
def kw (v : Work k) (z : ℝ × ℝ) : Work k :=
  let u := fun i => max (post v z.1 i - size z.2) 0
  ⟨ranked u, Tuple.monotone_sort u, fun _ => le_max_right _ _⟩

lemma kw_mono (z : ℝ × ℝ) : Monotone (fun v : Work k => kw v z) := by
  intro u v huv
  change ranked (fun i => max (post u z.1 i - size z.2) 0) ≤ ranked (fun i => max (post v z.1 i - size z.2) 0)
  apply ranked_mono
  intro i
  exact max_le_max (sub_le_sub (add_le_add (huv i) le_rfl) le_rfl) le_rfl

@[fun_prop] lemma kw_meas : Measurable (fun x : Work k × (ℝ × ℝ) => kw x.1 x.2) := by
  unfold kw
  apply Measurable.subtype_mk
  apply ranked_meas.comp
  refine Measurable.of_eval fun i => ?_
  unfold post size
  refine Measurable.max ((Measurable.add ((measurable_pi_apply i).comp
    (measurable_subtype_coe.comp measurable_fst)) ?_).sub ?_) measurable_const
  · split <;> fun_prop
  · fun_prop

lemma kw_sum (v : Work k) (s t : ℝ) (f : ℝ → ℝ) :
    ∑ i, f ((kw v (s,t)).val i) = ∑ i, f (max (post v s i - size t) 0) := by
  let u := fun i => max (post v s i - size t) 0
  exact Equiv.sum_comp (Tuple.sort u) (f ∘ u)

lemma kw_clear (v : Work k) (s t : ℝ) :
    kw v (s,t) = idle k ↔ ∀ i, post v s i ≤ size t := by
  let u := fun i => max (post v s i - size t) 0
  change (⟨u ∘ Tuple.sort u, _⟩ : Work k) = idle k ↔ _
  rw [Subtype.ext_iff, funext_iff]
  change (∀ i, u (Tuple.sort u i) = 0) ↔ _
  have h : (∀ i, u ((Tuple.sort u) i) = 0) ↔ ∀ i, u i = 0 := by
    constructor
    · intro he j
      obtain ⟨i, rfl⟩ := (Tuple.sort u).surjective j
      exact he i
    · exact fun he i => he _
  rw [h]
  simp [u]

/-- A state may carry extra information, such as the ordered waiting line.
The empty state must be a single atom and the workload projection must follow KW. -/
structure Model (k : ℕ) (X : Type*) [MeasurableSpace X] where
  empty : X
  work : X → Work k
  update : X → ℝ × ℝ → X
  obs : Measurable work
  step : Measurable (Function.uncurry update)
  reset : ∀ x, work x = idle k ↔ x = empty
  project : ∀ x z, work (update x z) = kw (work x) z

def workload (k : ℕ) : Model k (Work k) where
  empty := idle k
  work := id
  update := kw
  obs := measurable_id
  step := kw_meas
  reset := fun _ => Iff.rfl
  project := fun _ _ => rfl
end Base

section Steps
variable {k : ℕ} {X : Type*} [MeasurableSpace X]

/-! ## The arrival-epoch chain -/

/-- Service size is the positive part of the mark. Thus every law on [0,∞)
is included, and marks of zero size require no exception. -/
structure Input where
  G : Measure ℝ
  prob : IsProbabilityMeasure G
  finiteMean : Integrable size G

attribute [instance] Input.prob

def gap := expMeasure 1
instance : IsProbabilityMeasure gap := isProbabilityMeasure_expMeasure one_pos
instance : NullSingletonClass gap := by unfold gap expMeasure gammaMeasure; infer_instance

def Input.load (D : Input) := ∫ s, size s ∂D.G
lemma size_nn (s : ℝ) : 0 ≤ size s := le_max_right _ _
lemma Input.load_nn (D : Input) : 0 ≤ D.load := integral_nonneg size_nn

def Input.marks (D : Input) := D.G.prod gap
instance (D : Input) : IsProbabilityMeasure D.marks := by unfold Input.marks; infer_instance

namespace Model
variable (M : Model k X) (D : Input)
lemma section_meas (x : X) : Measurable (M.update x) :=
  M.step.comp (measurable_const.prodMk measurable_id)

def kernel : Kernel X X where
  toFun x := D.marks.map (M.update x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun H hH => ?_
    simp only [Measure.map_apply (M.section_meas _) hH]
    exact measurable_measure_prodMk_left (ν := D.marks) (M.step hH)

instance : IsMarkovKernel (M.kernel D) :=
  ⟨fun x => (Measure.isProbabilityMeasure_map_iff (M.section_meas x).aemeasurable).mpr inferInstance⟩

lemma advance (μ : Measure X) :
    M.kernel D ∘ₘ μ = (μ.prod D.marks).map (Function.uncurry M.update) := by
  ext H hH
  rw [Measure.bind_apply hH (M.kernel D).aemeasurable, Measure.map_apply M.step hH,
    Measure.prod_apply (M.step hH)]
  exact lintegral_congr fun x => Measure.map_apply (M.section_meas x) hH

def law : ℕ → Measure X
  | 0 => Measure.dirac M.empty
  | n+1 => M.kernel D ∘ₘ law n

instance (n : ℕ) : IsProbabilityMeasure (M.law D n) := by
  induction n with
  | zero => rw [law]; infer_instance
  | succ n ih => rw [law]; infer_instance

lemma law_step (n : ℕ) : M.law D (n+1) =
    ((M.law D n).prod D.marks).map (Function.uncurry M.update) := by
  rw [law, M.advance]

lemma expect_step (n : ℕ) {f : X → ℝ} (hf : Measurable f)
    (hi : Integrable f (M.law D (n+1))) :
    (∫ x, f x ∂M.law D (n+1)) =
      ∫ x, ∫ z, f (M.update x z) ∂D.marks ∂M.law D n := by
  rw [M.law_step] at hi ⊢
  rw [integral_map M.step.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ ((integrable_map_measure hf.aestronglyMeasurable
    M.step.aemeasurable).mp hi)

/-- Stochastic order from the empty state, even for an enriched state
whose projection alone is ordered. -/
lemma order_step (n : ℕ) :
    ∀ f : X → ℝ≥0∞, Measurable f →
      (∀ x y, M.work x ≤ M.work y → f x ≤ f y) →
      (∫⁻ x, f x ∂M.law D n) ≤ ∫⁻ x, f x ∂M.law D (n+1) := by
  induction n with
  | zero =>
    intro f hf hm
    rw [law, lintegral_dirac' _ hf]
    have hb : ∀ x, f M.empty ≤ f x := fun x => hm _ _ (by
      rw [(M.reset _).2 rfl]; exact idle_le _)
    simpa using (lintegral_mono (μ := M.law D 1) (f := fun _ => f M.empty) (g := f) hb)
  | succ n ih =>
    intro f hf hm
    rw [law.eq_2 M D (n+1), law.eq_2 M D n, Measure.lintegral_bind (M.kernel D).aemeasurable
      hf.aemeasurable, Measure.lintegral_bind (M.kernel D).aemeasurable hf.aemeasurable]
    apply ih _ hf.lintegral_kernel
    intro x y h
    change (∫⁻ a, f a ∂D.marks.map (M.update x)) ≤ ∫⁻ a, f a ∂D.marks.map (M.update y)
    rw [lintegral_map hf (M.section_meas x), lintegral_map hf (M.section_meas y)]
    exact lintegral_mono fun z => hm _ _ (by rw [M.project, M.project]; exact kw_mono z h)

lemma order_real (n : ℕ) {f : X → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hm : ∀ x y, M.work x ≤ M.work y → f x ≤ f y)
    (hi : ∀ m, Integrable f (M.law D m)) :
    (∫ x, f x ∂M.law D n) ≤ ∫ x, f x ∂M.law D (n+1) := by
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hn)).mp
  rw [ofReal_integral_eq_lintegral_ofReal (hi _) (.of_forall hn),
    ofReal_integral_eq_lintegral_ofReal (hi _) (.of_forall hn)]
  exact M.order_step D n _ hf.ennreal_ofReal (fun x y h => ENNReal.ofReal_le_ofReal (hm x y h))
end Model
end Steps

section Gap
variable {k : ℕ} {X : Type*} [MeasurableSpace X]

lemma mass_one (μ : Measure X) [IsProbabilityMeasure μ] : μ.real univ = 1 := by simp [Measure.real]
/-! ## Balance across one exponential gap -/

lemma gap_lt {y : ℝ} (hy : 0 ≤ y) : gap.real (Iio y) = 1 - Real.exp (-y) := by
  rw [measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real, gap, cdf_expMeasure_eq one_pos,
    ite_eq_left hy, one_mul]

lemma gap_ge {y : ℝ} (hy : 0 ≤ y) : gap.real (Ici y) = Real.exp (-y) := by
  rw [← compl_Iio, measureReal_compl measurableSet_Iio, gap_lt hy, mass_one]
  ring

lemma min_int {y : ℝ} (hy : 0 ≤ y) :
    Integrable (fun t => min (size t) y) gap := by
  refine (integrable_const y).mono' (by unfold size; fun_prop) (.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min (size_nn _) hy)]
  exact min_le_right _ _

lemma min_mean {y : ℝ} (hy : 0 ≤ y) :
    (∫ t, min (size t) y ∂gap) = 1 - Real.exp (-y) := by
  rw [(min_int hy).integral_eq_integral_Ioc_meas_le
    (.of_forall fun _ => le_min (size_nn _) hy) (.of_forall fun _ => min_le_right _ y)]
  have he : (∫ x in Ioi (0 : ℝ), Real.exp (-x)) =
      (∫ x in Ioc 0 y, Real.exp (-x)) + ∫ x in Ioi y, Real.exp (-x) := by
    rw [← Ioc_union_Ioi_eq_Ioi hy, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((integrableOn_exp_neg_Ioi 0).mono_set Ioc_subset_Ioi_self) (integrableOn_exp_neg_Ioi y)]
  rw [integral_exp_neg_Ioi, neg_zero, Real.exp_zero, integral_exp_neg_Ioi] at he
  refine Eq.trans ?_ (eq_sub_of_add_eq he.symm)
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  have h : {t : ℝ | x ≤ min (size t) y} = Ici x := by
    ext t
    simp [hx.2, size, not_le.mpr hx.1]
  rw [h, gap_ge hx.1.le]

def above (x u : ℝ) : ℝ := if x < u then 1 else 0
def excess (x u : ℝ) : ℝ := max (u-x) 0

lemma above_nn (x u : ℝ) : 0 ≤ above x u := by unfold above; split <;> simp
lemma above_le (x u : ℝ) : above x u ≤ 1 := by unfold above; split <;> simp
lemma excess_nn (x u : ℝ) : 0 ≤ excess x u := le_max_right _ _
lemma above_mono (x : ℝ) : Monotone (above x) := by
  intro u v huv
  by_cases hu : x < u
  · simp [above, hu, hu.trans_le huv]
  · simpa only [above, ite_eq_right hu] using above_nn x v
lemma above_meas (x : ℝ) : Measurable (above x) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const

lemma gap_balance {x : ℝ} (hx : 0 ≤ x) (u : ℝ) :
    (∫ t, excess x (max (u - size t) 0) + above x (max (u - size t) 0) ∂gap) =
      excess x u := by
  by_cases h : x < u
  · let y := u - x
    have hy : 0 < y := sub_pos.mpr h
    have eq : (fun t => excess x (max (u - size t) 0) + above x (max (u - size t) 0)) =
        fun t => (y - min (size t) y) + (Iio y).indicator (1 : ℝ → ℝ) t := by
      funext t
      have ht := size_nn t
      have iff : x < max (u - size t) 0 ↔ t < y := by
        simp only [lt_max_iff, not_lt.mpr hx, or_false, size]
        unfold y
        rw [lt_sub_comm, max_lt_iff]
        exact and_iff_left hy
      unfold above excess
      simp only [iff]
      by_cases hty : t < y
      · have hb := iff.mpr hty
        have hmin : size t ≤ y := max_le hty.le hy.le
        rw [ite_eq_left hty, indicator_of_mem (show t ∈ Iio y from hty), Pi.one_apply,
          min_eq_left hmin, max_eq_left (sub_nonneg.mpr hb.le),
          max_eq_left (by dsimp [y] at hmin; linarith : 0 ≤ u - size t)]
        unfold y
        ring
      · have hb := le_of_not_gt (mt iff.mp hty)
        rw [ite_eq_right hty, indicator_of_notMem (show t ∉ Iio y from hty),
          min_eq_right (show y ≤ size t from (le_of_not_gt hty).trans (le_max_left _ _)),
          max_eq_right (sub_nonpos.mpr hb)]
        ring
    have h1 : Integrable (fun t => y - min (size t) y) gap := (integrable_const y).sub (min_int hy.le)
    have h2 : Integrable ((Iio y).indicator (1 : ℝ → ℝ)) gap := ((integrable_const (1 : ℝ)).indicator measurableSet_Iio)
    rw [eq, integral_add h1 h2,
      integral_indicator_one measurableSet_Iio, gap_lt hy.le,
      integral_sub (integrable_const _) (min_int hy.le), integral_const,
      mass_one, one_smul, min_mean hy.le, excess, max_eq_left hy.le]
    dsimp [y]
    ring
  · have eq : ∀ t, max (u - size t) 0 ≤ x := fun t =>
      max_le ((sub_le_self _ (size_nn _)).trans (le_of_not_gt h)) hx
    simp only [excess, above, max_eq_right (sub_nonpos.mpr (eq _)), ite_eq_right (not_lt.mpr (eq _)),
      max_eq_right (sub_nonpos.mpr (le_of_not_gt h)), zero_add, integral_zero]
end Gap

section Drift
variable {k : ℕ} {X : Type*} [MeasurableSpace X]

def capacity (k : ℕ) : ℝ := ↑(k+1)
lemma cap_pos (k : ℕ) : 0 < capacity k := by unfold capacity; positivity
lemma cap_sum (c : ℝ) : ∑ _ : Fin (k+1), c = capacity k * c := by simp [capacity]

lemma bounded_int {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) {c : ℝ} (hc : ∀ x, f x ≤ c) : Integrable f μ :=
  (integrable_const c).mono' hf.aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hn _)]; exact hc x)

@[simp] lemma avg_const {μ : Measure X} [IsProbabilityMeasure μ] (c : ℝ) :
    (∫ _ : X, c ∂μ) = c := by rw [integral_const, mass_one, one_smul]

lemma excess_le {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) : excess x u ≤ u :=
  max_le (sub_le_self _ hx) hu
lemma excess_mono (x : ℝ) : Monotone (excess x) :=
  fun _ _ h => max_le_max (sub_le_sub h le_rfl) le_rfl
@[fun_prop] lemma excess_meas (x : ℝ) : Measurable (excess x) := by
  unfold excess; fun_prop

def gain (x w s : ℝ) := excess x (w + size s) - excess x w
lemma gain_nn (x w s : ℝ) : 0 ≤ gain x w s :=
  sub_nonneg.mpr (excess_mono x (le_add_of_nonneg_right (size_nn s)))
lemma gain_le (x w s : ℝ) : gain x w s ≤ size s := by
  unfold gain excess
  have := size_nn s
  apply sub_le_iff_le_add.mpr
  have a : w-x ≤ max (w-x) 0 := le_max_left _ _
  have b : 0 ≤ max (w-x) 0 := le_max_right _ _
  apply max_le <;> linarith
lemma gain_zero {w : ℝ} (hw : 0 ≤ w) (s : ℝ) : gain 0 w s = size s := by
  simp [gain, excess, max_eq_left hw, max_eq_left (add_nonneg hw (size_nn s))]

namespace Model
variable (M : Model k X) (D : Input)

def F (x : ℝ) (v : X) := ∑ i, excess x ((M.work v).val i)
def B (x : ℝ) (v : X) := ∑ i, above x ((M.work v).val i)

lemma coord_meas (i : Fin (k+1)) : Measurable (fun v => (M.work v).val i) :=
  (measurable_pi_apply i).comp (measurable_subtype_coe.comp M.obs)
lemma F_meas (x : ℝ) : Measurable (M.F x) :=
  Finset.measurable_sum _ fun i _ => (excess_meas x).comp (M.coord_meas i)
lemma B_meas (x : ℝ) : Measurable (M.B x) :=
  Finset.measurable_sum _ fun i _ => (above_meas x).comp (M.coord_meas i)
lemma F_nn (x : ℝ) (v : X) : 0 ≤ M.F x v :=
  Finset.sum_nonneg fun _ _ => excess_nn _ _
lemma B_nn (x : ℝ) (v : X) : 0 ≤ M.B x v :=
  Finset.sum_nonneg fun _ _ => above_nn _ _
lemma B_le (x : ℝ) (v : X) : M.B x v ≤ capacity k := by
  simpa only [cap_sum, mul_one] using!
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => above_le x ((M.work v).val i))
lemma B_int (x : ℝ) (μ : Measure X) [IsFiniteMeasure μ] : Integrable (M.B x) μ :=
  bounded_int (M.B_meas x) (M.B_nn x) (M.B_le x)
lemma B_mono (x : ℝ) (v w : X) (h : M.work v ≤ M.work w) : M.B x v ≤ M.B x w :=
  Finset.sum_le_sum fun i _ => above_mono x (h i)
lemma F_mono (x : ℝ) (v w : X) (h : M.work v ≤ M.work w) : M.F x v ≤ M.F x w :=
  Finset.sum_le_sum fun i _ => excess_mono x (h i)

lemma B_empty {x : ℝ} (hx : 0 ≤ x) : M.B x M.empty = 0 := by
  simp [B, (M.reset _).2 rfl, idle, above, not_lt.mpr hx]
lemma F_empty {x : ℝ} (hx : 0 ≤ x) : M.F x M.empty = 0 := by
  simp [F, (M.reset _).2 rfl, idle, excess, max_eq_right (neg_nonpos.mpr hx)]

lemma post_sum (x : ℝ) (v : X) (s : ℝ) :
    ∑ i, excess x (post (M.work v) s i) = M.F x v + gain x ((M.work v).val 0) s := by
  unfold F gain
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i => excess x ((M.work v).val i))]
  simp only [post, ite_true, Fin.succ_ne_zero, ite_false, add_zero]
  ring

lemma step_bound {x : ℝ} (_hx : 0 ≤ x) (v : X) (z : ℝ × ℝ) :
    M.F x (M.update v z) ≤ M.F x v + size z.1 := by
  rcases z with ⟨s,t⟩
  unfold F
  rw [M.project, kw_sum]
  have h : ∀ i, excess x (max (post (M.work v) s i - size t) 0) ≤
      excess x (post (M.work v) s i) := fun i =>
    excess_mono x (max_le (sub_le_self _ (size_nn _)) (post_nn _ _ _))
  apply (Finset.sum_le_sum fun i _ => h i).trans
  rw [M.post_sum]
  exact add_le_add le_rfl (gain_le _ _ _)

lemma F_int {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : Integrable (M.F x) (M.law D n) := by
  induction n with
  | zero => rw [law]; exact integrable_dirac' (M.F_meas _).stronglyMeasurable (by simp)
  | succ n ih =>
    rw [M.law_step, integrable_map_measure (M.F_meas x).aestronglyMeasurable M.step.aemeasurable]
    apply ((ih.comp_fst D.marks).add ((D.finiteMean.comp_fst gap).comp_snd (M.law D n))).mono'
      ((M.F_meas x).comp M.step).aestronglyMeasurable
    exact .of_forall fun z => by
      simp only [Function.comp_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (M.F_nn _ _)]
      exact M.step_bound hx z.1 z.2

lemma step_int {x : ℝ} (hx : 0 ≤ x) (v : X) :
    Integrable (fun z => M.F x (M.update v z) + M.B x (M.update v z)) D.marks := by
  refine (((integrable_const (M.F x v)).add (D.finiteMean.comp_fst gap)).add
    (integrable_const (capacity k))).mono' ?_ (.of_forall fun z => ?_)
  · exact (((M.F_meas x).add (M.B_meas x)).comp (M.section_meas v)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (M.F_nn _ _) (M.B_nn _ _))]
    exact add_le_add (M.step_bound hx v _) (M.B_le _ _)

lemma step_gap {x : ℝ} (hx : 0 ≤ x) (v : X) (s : ℝ) :
    (∫ t, M.F x (M.update v (s,t)) + M.B x (M.update v (s,t)) ∂gap) =
      M.F x v + gain x ((M.work v).val 0) s := by
  simp only [F, B, M.project, kw_sum]
  simp_rw [← Finset.sum_add_distrib]
  rw [integral_finsetSum]
  · simp_rw [gap_balance hx]
    exact M.post_sum x v s
  · intro i _
    let u := post (M.work v) s i
    have hu : 0 ≤ u := post_nn _ _ _
    have hm : Measurable (fun t => max (u - size t) 0) := by unfold size; fun_prop
    refine bounded_int (((excess_meas x).comp hm).add ((above_meas x).comp hm))
      (fun _ => add_nonneg (excess_nn _ _) (above_nn _ _)) (c := u+1) fun t => ?_
    exact add_le_add ((excess_le hx (le_max_right _ _)).trans
      (max_le (sub_le_self _ (size_nn _)) hu)) (above_le _ _)

def f (x : ℝ) (n : ℕ) := ∫ v, M.F x v ∂M.law D n
def b (x : ℝ) (n : ℕ) := ∫ v, M.B x v ∂M.law D n

lemma f_up {x : ℝ} (hx : 0 ≤ x) : Monotone (M.f D x) :=
  monotone_nat_of_le_succ fun n => M.order_real D n (M.F_meas x) (M.F_nn x)
    (M.F_mono x) (M.F_int D hx)
lemma b_up (x : ℝ) : Monotone (M.b D x) :=
  monotone_nat_of_le_succ fun n => M.order_real D n (M.B_meas x) (M.B_nn x)
    (M.B_mono x) (fun _ => M.B_int _ _)
lemma b_nn (x : ℝ) (n : ℕ) : 0 ≤ M.b D x n := integral_nonneg (M.B_nn _)
lemma b_zero {x : ℝ} (hx : 0 ≤ x) : M.b D x 0 = 0 := by
  rw [b, law, integral_dirac' _ _ (M.B_meas _).stronglyMeasurable, M.B_empty hx]
lemma f_zero {x : ℝ} (hx : 0 ≤ x) : M.f D x 0 = 0 := by
  rw [f, law, integral_dirac' _ _ (M.F_meas _).stronglyMeasurable, M.F_empty hx]

lemma drift {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    M.f D x (n+1) + M.b D x (n+1) =
      ∫ v, ∫ s, M.F x v + gain x ((M.work v).val 0) s ∂D.G ∂M.law D n := by
  unfold f b
  rw [← integral_add (M.F_int D hx _) (M.B_int x _),
    M.expect_step D n (f := fun v => M.F x v + M.B x v) ((M.F_meas x).add (M.B_meas x)) ((M.F_int D hx _).add (M.B_int x _))]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only [Input.marks]
  rw [integral_prod _ (M.step_int D hx v)]
  exact integral_congr_ae (.of_forall fun s => M.step_gap hx v s)

lemma balance (n : ℕ) :
    M.f D 0 (n+1) + M.b D 0 (n+1) = M.f D 0 n + D.load := by
  rw [M.drift D le_rfl]
  simp_rw [gain_zero ((M.work _).2.2 _), integral_add (integrable_const _) D.finiteMean,
    avg_const, integral_add (M.F_int D le_rfl _) (integrable_const _), avg_const]
  rfl

end Model
end Drift

section Tight
variable {k : ℕ} {X : Type*} [MeasurableSpace X]

/-! ## Finite-mean stability without a stationary input
At level y + r, new excess work is at most the service tail at r,
unless every coordinate was already above y. This gives a contraction
with factor load / capacity for uniform bounds over all finite histories.
-/

def Input.tail (D : Input) (r : ℝ) := ∫ s, excess r (size s) ∂D.G
lemma Input.tail_int (D : Input) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun s => excess r (size s)) D.G := by
  refine D.finiteMean.mono' (by unfold size excess; fun_prop) (.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (excess_nn _ _)]
  exact excess_le hr (size_nn _)

lemma Input.small_tail (D : Input) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 ≤ r ∧ D.tail r < ε := by
  have ht : Tendsto (fun n : ℕ => D.tail n) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := D.G)
      (F := fun n : ℕ => fun s => excess n (size s)) (f := fun _ => 0) size
      (fun n => (D.tail_int (Nat.cast_nonneg n)).aestronglyMeasurable) D.finiteMean
      (fun n => .of_forall fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (excess_nn _ _)]
        exact excess_le (Nat.cast_nonneg _) (size_nn _))
      (.of_forall fun s => by
        apply tendsto_const_nhds.congr'
        obtain ⟨N, hN⟩ := exists_nat_gt (size s)
        filter_upwards [eventually_ge_atTop N] with n hn
        exact (max_eq_right (sub_nonpos.mpr (hN.le.trans (Nat.cast_le.mpr hn)))).symm)
    simpa only [integral_zero] using! h
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ⟨n, Nat.cast_nonneg n, hn⟩

namespace Model
variable (M : Model k X) (D : Input)

lemma gain_control (v : X) (y r s : ℝ) :
    gain (y+r) ((M.work v).val 0) s ≤
      size s * (M.B y v / capacity k) + excess r (size s) := by
  by_cases hw : y < (M.work v).val 0
  · have hb : M.B y v = capacity k := by
      have ha : ∀ i, above y ((M.work v).val i) = 1 := fun i =>
        ite_eq_left (hw.trans_le (least_le _ i))
      simp only [B, ha, cap_sum, mul_one]
    rw [hb, div_self (cap_pos k).ne', mul_one]
    exact (gain_le _ _ _).trans (le_add_of_nonneg_right (excess_nn _ _))
  · have hnn := mul_nonneg (size_nn s) (div_nonneg (M.B_nn y v) (cap_pos k).le)
    apply le_add_of_nonneg_of_le hnn
    unfold gain
    apply (sub_le_self _ (excess_nn _ _)).trans
    unfold excess
    exact max_le_max (by linarith) le_rfl

lemma drift_le {y r : ℝ} (hy : 0 ≤ y) (hr : 0 ≤ r) (n : ℕ) :
    M.f D (y+r) (n+1) + M.b D (y+r) (n+1) ≤
      M.f D (y+r) n + (D.load / capacity k * M.b D y n + D.tail r) := by
  have hx := add_nonneg hy hr
  rw [M.drift D hx]
  let ρ := D.load / capacity k
  let g := fun v => M.F (y+r) v + (ρ * M.B y v + D.tail r)
  have he : (∫ v, g v ∂M.law D n) = M.f D (y+r) n + (ρ * M.b D y n + D.tail r) := by
    unfold g
    have hi : Integrable (fun v => ρ * M.B y v + D.tail r) (M.law D n) :=
      ((M.B_int y _).const_mul ρ).add (integrable_const _)
    rw [integral_add (M.F_int D hx _) hi,
      integral_add ((M.B_int y _).const_mul ρ) (integrable_const _), avg_const, integral_const_mul]
    rfl
  refine le_trans ?_ he.le
  apply integral_mono_of_nonneg (.of_forall fun v => integral_nonneg fun s =>
    add_nonneg (M.F_nn _ _) (gain_nn _ _ _))
    ((M.F_int D hx _).add (((M.B_int y _).const_mul ρ).add (integrable_const _)))
  refine .of_forall fun v => ?_
  let c := M.B y v / capacity k
  have hc := D.finiteMean.mul_const c
  have hi := D.tail_int hr
  have h := integral_mono_of_nonneg (μ := D.G)
    (f := fun s => M.F (y+r) v + gain (y+r) ((M.work v).val 0) s)
    (.of_forall fun _ => add_nonneg (M.F_nn _ _) (gain_nn _ _ _))
    ((integrable_const (M.F (y+r) v)).add (hc.add hi))
    (.of_forall fun s => add_le_add le_rfl (M.gain_control v y r s))
  refine h.trans (le_of_eq ?_)
  simp only [Pi.add_apply]
  have hi' : Integrable (fun s => size s * c + excess r (size s)) D.G := hc.add hi
  rw [integral_add (integrable_const _) hi', avg_const,
      integral_add hc hi, integral_mul_const]
  unfold c ρ Input.load Input.tail
  ring

lemma b_cap (x : ℝ) (n : ℕ) : M.b D x n ≤ capacity k := by
  simpa only [avg_const] using! integral_mono (M.B_int x (M.law D n))
    (integrable_const (capacity k)) (M.B_le x)

/-- One threshold simultaneously bounds exceedances and excess-work
increments, for every number of arrivals. -/
lemma tight (hs : D.load < capacity k) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℝ, 0 ≤ x ∧ (∀ n, M.b D x n ≤ ε) ∧
      ∀ n, M.f D x (n+1) ≤ M.f D x n + ε := by
  let ρ := D.load / capacity k
  have hρ : 0 ≤ ρ := div_nonneg D.load_nn (cap_pos k).le
  have hlt : ρ < 1 := (div_lt_one (cap_pos k)).2 hs
  obtain ⟨r, hr, ht⟩ := D.small_tail (mul_pos (sub_pos.mpr hlt) hε)
  let A := {d : ℝ | ∃ y : ℝ, 0 ≤ y ∧ ∀ n, M.b D y n ≤ d}
  have ha : A.Nonempty := ⟨capacity k, 0, le_rfl, M.b_cap D 0⟩
  have hb : BddBelow A := by
    refine ⟨0, ?_⟩
    rintro d ⟨y, _, h⟩
    exact (M.b_nn D y 0).trans (h 0)
  have contract : ∀ d ∈ A, ρ*d + D.tail r ∈ A := by
    rintro d ⟨y, hy, hd⟩
    refine ⟨y+r, add_nonneg hy hr, ?_⟩
    rintro (_|n)
    · rw [M.b_zero D (add_nonneg hy hr)]
      exact add_nonneg (mul_nonneg hρ ((M.b_nn D y 0).trans (hd 0)))
        (integral_nonneg fun _ => excess_nn _ _)
    · have h := M.drift_le D hy hr n
      have hu := M.f_up D (add_nonneg hy hr) (Nat.le_succ n)
      have hd' := mul_le_mul_of_nonneg_left (hd n) hρ
      change _ ≤ M.f D (y+r) n + (ρ * M.b D y n + _) at h
      linarith
  have hi : sInf A < ε := by
    by_contra! h
    have hl : sInf A - D.tail r ≤ ρ * sInf A := by
      have lower : (sInf A - D.tail r) / ρ ≤ sInf A := by
        by_cases hp : ρ = 0
        · rw [hp, div_zero]; exact hε.le.trans h
        refine le_csInf ha fun d hd => (div_le_iff₀ (lt_of_le_of_ne hρ (Ne.symm hp))).mpr ?_
        linarith [csInf_le hb (contract d hd), mul_comm d ρ]
      by_cases hp : ρ = 0
      · obtain ⟨d,hd⟩ := ha
        have h0 := csInf_le hb (contract d hd)
        rw [hp, zero_mul, zero_add] at h0
        simp only [hp, zero_mul]; linarith
      have h1 := (div_le_iff₀ (lt_of_le_of_ne hρ (Ne.symm hp))).mp lower
      linarith [mul_comm (sInf A) ρ]
    linarith [mul_le_mul_of_nonneg_left h (sub_pos.mpr hlt).le]
  obtain ⟨d, ⟨y, hy, hd⟩, hde⟩ := exists_lt_of_csInf_lt ha hi
  have hv : ρ * d + D.tail r ≤ ε := by linarith [mul_le_mul_of_nonneg_left hde.le hρ]
  refine ⟨y+r, add_nonneg hy hr, ?_, ?_⟩
  · rintro (_|n)
    · rw [M.b_zero D (add_nonneg hy hr)]; exact hε.le
    · have h := M.drift_le D hy hr n
      have hu := M.f_up D (add_nonneg hy hr) (Nat.le_succ n)
      change _ ≤ M.f D (y+r) n + (ρ * M.b D y n + _) at h
      linarith [mul_le_mul_of_nonneg_left (hd n) hρ]
  · intro n
    have h := M.drift_le D hy hr n
    change _ ≤ M.f D (y+r) n + (ρ * M.b D y n + _) at h
    linarith [M.b_nn D (y+r) (n+1), mul_le_mul_of_nonneg_left (hd n) hρ]

end Model
end Tight

section Limit
variable {k : ℕ} {X : Type*} [MeasurableSpace X]

namespace Model
variable (M : Model k X) (D : Input)

lemma b_load (n : ℕ) : M.b D 0 n ≤ D.load := by
  cases n with
  | zero => rw [M.b_zero D le_rfl]; exact D.load_nn
  | succ n => linarith [M.balance D n, M.f_up D le_rfl (Nat.le_succ n)]

lemma capped {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : M.f D 0 n ≤ M.f D x n + capacity k * x := by
  have h : ∀ v, M.F 0 v ≤ M.F x v + capacity k * x := by
    intro v
    unfold F
    rw [← cap_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    unfold excess
    rw [sub_zero, max_eq_left ((M.work v).2.2 i)]
    exact sub_le_iff_le_add.mp (le_max_left _ _)
  have he := integral_mono (M.F_int D le_rfl n)
    (show Integrable (fun v => M.F x v + capacity k * x) (M.law D n) from
      (M.F_int D hx n).add (integrable_const _)) h
  rw [integral_add (M.F_int D hx n) (integrable_const _), avg_const] at he
  exact he

/-- Linear growth of the busy deficit would contradict the uniform
bound on the expected workload capped at x on each server. -/
theorem busy_limit (hs : D.load < capacity k) :
    Tendsto (M.b D 0) atTop (𝓝 D.load) := by
  have hb : BddAbove (range (M.b D 0)) := ⟨D.load, forall_mem_range.mpr (M.b_load D)⟩
  let a := ⨆ n, M.b D 0 n
  have ha : a = D.load := by
    refine le_antisymm (ciSup_le (M.b_load D)) ?_
    by_contra! h
    let ε := (D.load - a)/2
    have he : 0 < ε := half_pos (sub_pos.mpr h)
    obtain ⟨x, hx, _, hu⟩ := M.tight D hs he
    have hg : ∀ n : ℕ, n * ε ≤ M.f D 0 n - M.f D x n := by
      intro n
      induction n with
      | zero => rw [M.f_zero D le_rfl, M.f_zero D hx]; simp
      | succ n ih =>
        have hb' : M.b D 0 (n+1) ≤ a := le_ciSup hb _
        rw [Nat.cast_succ, add_mul, one_mul]
        have hr : ε + ε = D.load - a := add_halves _
        linarith [hu n, M.balance D n]
    obtain ⟨n, hn⟩ := exists_nat_gt (capacity k * x / ε)
    linarith [(div_lt_iff₀ he).mp hn, hg n, M.capped D hx n]
  exact ha ▸ (tendsto_atTop_ciSup (M.b_up D 0) hb : Tendsto (M.b D 0) atTop (𝓝 a))

variable [MeasurableSingletonClass X]

def Z := ({M.empty} : Set X).indicator (1 : X → ℝ)
def e (n : ℕ) := (M.law D n).real {M.empty}

lemma Z_meas : Measurable M.Z := measurable_const.indicator (measurableSet_singleton _)
omit [MeasurableSingletonClass X] in
lemma Z_nn (v : X) : 0 ≤ M.Z v := indicator_nonneg (fun _ _ => zero_le_one) _
omit [MeasurableSingletonClass X] in
lemma Z_le (v : X) : M.Z v ≤ 1 := by
  by_cases h : v = M.empty <;> simp [Z, h]
lemma Z_int (μ : Measure X) [IsFiniteMeasure μ] : Integrable M.Z μ :=
  bounded_int M.Z_meas M.Z_nn M.Z_le
lemma Z_mean (n : ℕ) : (∫ v, M.Z v ∂M.law D n) = M.e D n :=
  integral_indicator_one (measurableSet_singleton _)
omit [MeasurableSingletonClass X] in
lemma e_nn (n : ℕ) : 0 ≤ M.e D n := ENNReal.toReal_nonneg
omit [MeasurableSingletonClass X] in
lemma e_le (n : ℕ) : M.e D n ≤ 1 := by
  rw [e, ← mass_one (M.law D n)]
  exact measureReal_mono (subset_univ _)

omit [MeasurableSingletonClass X] in
lemma work_empty {v w : X} (h : M.work v ≤ M.work w) (hw : w = M.empty) : v = M.empty := by
  rw [hw, (M.reset _).2 rfl] at h
  exact (M.reset _).1 (le_antisymm h (idle_le _))

lemma e_down : Antitone (M.e D) := by
  apply antitone_nat_of_succ_le
  intro n
  have h := M.order_real D n (f := fun v => 1 - M.Z v) (measurable_const.sub M.Z_meas)
    (fun v => sub_nonneg.mpr (M.Z_le v)) (by
      intro v w hvw
      apply sub_le_sub_left
      by_cases hw : w = M.empty
      · rw [M.work_empty hvw hw, hw]
      · have hz : M.Z w = 0 := by simp [Z, hw]
        rw [hz]; exact M.Z_nn _)
    (fun m => (integrable_const _).sub (M.Z_int _))
  rw [integral_sub (integrable_const _) (M.Z_int _), integral_sub (integrable_const _) (M.Z_int _),
    avg_const, avg_const, M.Z_mean, M.Z_mean] at h
  linarith

omit [MeasurableSingletonClass X] in
lemma B_positive (w : X) (hw : w ≠ M.empty) : 1 ≤ M.B 0 w := by
  have hp : ∃ i, 0 < (M.work w).val i := by
    by_contra! h
    apply hw
    apply (M.reset w).mp
    exact Subtype.ext (funext fun i => le_antisymm (h i) ((M.work w).2.2 i))
  obtain ⟨i, hi⟩ := hp
  have hb := Finset.single_le_sum (f := fun j => above 0 ((M.work w).val j))
    (fun j _ => above_nn _ _) (Finset.mem_univ i)
  exact (show (1 : ℝ) = above 0 ((M.work w).val i) from (ite_eq_left hi).symm).trans_le hb

lemma eb_up : Monotone (fun n => M.e D n + M.b D 0 n) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := M.order_real D n (f := fun v => M.Z v + M.B 0 v) (M.Z_meas.add (M.B_meas 0))
    (fun v => add_nonneg (M.Z_nn v) (M.B_nn 0 v)) (by
      intro v w hvw
      by_cases hv : v = M.empty
      · by_cases hw : w = M.empty
        · rw [hv,hw]
        · rw [hv, M.B_empty le_rfl, add_zero]
          exact (M.Z_le _).trans ((M.B_positive w hw).trans (le_add_of_nonneg_left (M.Z_nn w)))
      · have hz : M.Z v = 0 := by simp [Z, hv]
        rw [hz]
        exact add_le_add (M.Z_nn _) (M.B_mono 0 _ _ hvw))
    (fun m => (M.Z_int _).add (M.B_int 0 _))
  rw [integral_add (M.Z_int _) (M.B_int 0 _), integral_add (M.Z_int _) (M.B_int 0 _),
    M.Z_mean, M.Z_mean] at h
  exact h

end Model
end Limit

section Empty
variable {k : ℕ} {X : Type*} [MeasurableSpace X]

namespace Model
variable (M : Model k X) (D : Input) [MeasurableSingletonClass X]

omit [MeasurableSingletonClass X] in
lemma gap_meas (v : X) (s : ℝ) : Measurable (fun t => M.update v (s,t)) :=
  (M.section_meas v).comp (measurable_const.prodMk measurable_id)

lemma clear_bound (v : X) (s u : ℝ) (hu : 0 ≤ u) (h : ∀ i, post (M.work v) s i ≤ u) :
    Real.exp (-u) ≤ ∫ t, M.Z (M.update v (s,t)) ∂gap := by
  rw [← gap_ge hu, ← integral_indicator_one measurableSet_Ici]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Ici)
    (bounded_int (M.Z_meas.comp (M.gap_meas v s)) (fun _ => M.Z_nn _) (fun _ => M.Z_le _)) ?_
  intro t
  by_cases ht : t ∈ Ici u
  · have he : M.update v (s,t) = M.empty := by
      rw [← M.reset, M.project, kw_clear]
      exact fun i => (h i).trans (ht.trans (le_max_left _ _))
    simp [he, Z, ht]
  · simpa only [indicator_of_notMem ht] using M.Z_nn (M.update v (s,t))

omit [MeasurableSingletonClass X] in
lemma max_post (v : X) (s : ℝ) :
    ∃ j, ∀ i, post (M.work v) s i ≤ post (M.work v) s j := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (post (M.work v) s) Finset.univ_nonempty
  exact ⟨j, fun i => hj i (Finset.mem_univ i)⟩

lemma kernel_clear (v : X) : M.kernel D v {M.empty} ≠ 0 := by
  have hi : Integrable (fun z => M.Z (M.update v z)) D.marks :=
    bounded_int (M.Z_meas.comp (M.section_meas v)) (fun _ => M.Z_nn _) (fun _ => M.Z_le _)
  have he : 0 < (M.kernel D v).real {M.empty} := by
    rw [← integral_indicator_one (measurableSet_singleton _)]
    change 0 < ∫ w, M.Z w ∂D.marks.map (M.update v)
    rw [integral_map (M.section_meas v).aemeasurable M.Z_meas.aestronglyMeasurable, Input.marks,
      integral_prod _ hi]
    apply lt_of_le_of_ne (integral_nonneg fun _ => integral_nonneg fun _ => M.Z_nn _)
    intro h
    obtain ⟨s,hs⟩ := ((integral_eq_zero_iff_of_nonneg
      (fun _ => integral_nonneg fun _ => M.Z_nn _) hi.integral_prod_left).mp h.symm).exists
    obtain ⟨j,hj⟩ := M.max_post v s
    exact (lt_of_lt_of_le (Real.exp_pos _) (M.clear_bound v s _ (post_nn _ _ j) hj)).ne hs.symm
  intro h
  simp [Measure.real, h] at he

/-- If the post-arrival maximum is u, a gap at least u clears the queue,
while a gap below u - x leaves at least one coordinate above x. -/
lemma clear_or_busy {x : ℝ} (_hx : 0 ≤ x) (v : X) (s : ℝ) :
    1 ≤ ∫ t, M.B x (M.update v (s,t)) + Real.exp x * M.Z (M.update v (s,t)) ∂gap := by
  obtain ⟨j, hj⟩ := M.max_post v s
  let u := post (M.work v) s j
  have hu : 0 ≤ u := post_nn _ _ _
  have hb : Integrable (fun t => M.B x (M.update v (s,t))) gap :=
    bounded_int ((M.B_meas x).comp (M.gap_meas v s)) (fun _ => M.B_nn _ _) (fun _ => M.B_le _ _)
  have hz : Integrable (fun t => M.Z (M.update v (s,t))) gap :=
    bounded_int (M.Z_meas.comp (M.gap_meas v s)) (fun _ => M.Z_nn _) (fun _ => M.Z_le _)
  rw [integral_add hb (hz.const_mul _), integral_const_mul]
  have he := mul_le_mul_of_nonneg_left (M.clear_bound v s u hu hj) (Real.exp_pos x).le
  rw [← Real.exp_add, show x + -u = -(u-x) by ring] at he
  by_cases h : x < u
  · have hl : 1 - Real.exp (-(u-x)) ≤ ∫ t, M.B x (M.update v (s,t)) ∂gap := by
      rw [← gap_lt (sub_nonneg.mpr h.le), ← integral_indicator_one measurableSet_Iio]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Iio) hb ?_
      intro t
      by_cases ht : t ∈ Iio (u-x)
      · have ht' : size t < u-x := max_lt ht (sub_pos.mpr h)
        have hj' : x < max (post (M.work v) s j - size t) 0 :=
          lt_of_lt_of_le (by change x < u - size t; linarith) (le_max_left _ _)
        change (Iio (u-x)).indicator (fun _ => (1 : ℝ)) t ≤ M.B x (M.update v (s,t))
        rw [indicator_of_mem ht, B, M.project, kw_sum]
        apply le_trans _ (Finset.single_le_sum (f := fun i =>
          above x (max (post (M.work v) s i - size t) 0))
            (fun _ _ => above_nn _ _) (Finset.mem_univ j))
        exact le_of_eq (ite_eq_left hj').symm
      · rw [indicator_of_notMem ht]
        exact M.B_nn _ _
    linarith
  · have he' : 1 ≤ Real.exp (-(u-x)) := Real.one_le_exp_iff.mpr (by linarith)
    exact (he'.trans he).trans (le_add_of_nonneg_left (integral_nonneg fun _ => M.B_nn _ _))

lemma lower_e {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1 ≤ M.b D x (n+1) + Real.exp x * M.e D (n+1) := by
  let g := fun v => M.B x v + Real.exp x * M.Z v
  have hm : Measurable g := (M.B_meas x).add (measurable_const.mul M.Z_meas)
  have hi : Integrable g (M.law D (n+1)) :=
    (M.B_int x _).add ((M.Z_int _).const_mul _)
  rw [b, ← M.Z_mean, ← integral_const_mul,
    ← integral_add (M.B_int _ _) ((M.Z_int _).const_mul _), M.expect_step D n hm hi]
  have hprod : Integrable (fun p : X × (ℝ × ℝ) => g (M.update p.1 p.2))
      ((M.law D n).prod D.marks) := by
    rw [M.law_step] at hi
    exact (integrable_map_measure hm.aestronglyMeasurable M.step.aemeasurable).mp hi
  rw [← avg_const (μ := M.law D n) 1]
  refine integral_mono (integrable_const _) hprod.integral_prod_left ?_
  intro v
  have hv : Integrable (fun z => g (M.update v z)) D.marks :=
    (bounded_int ((M.B_meas x).comp (M.section_meas v)) (fun _ => M.B_nn _ _)
      (fun _ => M.B_le _ _)).add ((bounded_int (M.Z_meas.comp (M.section_meas v))
      (fun _ => M.Z_nn _) (fun _ => M.Z_le _)).const_mul _)
  change 1 ≤ ∫ z, g (M.update v z) ∂D.G.prod gap
  rw [integral_prod _ hv, ← avg_const (μ := D.G) 1]
  exact integral_mono (integrable_const _) hv.integral_prod_left (M.clear_or_busy hx v)

def p := ⨅ n, M.e D n

omit [MeasurableSingletonClass X] in
lemma p_le_e (n : ℕ) : M.p D ≤ M.e D n :=
  ciInf_le ⟨0, forall_mem_range.mpr (M.e_nn D)⟩ n

lemma e_limit : Tendsto (M.e D) atTop (𝓝 (M.p D)) :=
  tendsto_atTop_ciInf (M.e_down D) ⟨0, forall_mem_range.mpr (M.e_nn D)⟩

lemma p_pos (hs : D.load < capacity k) : 0 < M.p D := by
  obtain ⟨x, hx, hb, _⟩ := M.tight D hs (show (0:ℝ) < 1/2 by norm_num)
  refine lt_of_lt_of_le (div_pos (show (0:ℝ) < 1/2 by norm_num) (Real.exp_pos x)) ?_
  apply le_ciInf
  intro n
  apply le_trans _ (M.e_down D (Nat.le_succ n))
  apply (div_le_iff₀ (Real.exp_pos x)).mpr
  linarith [M.lower_e D hx n, hb (n+1)]

/-- Busy-server deficit, Lemma 2. -/
theorem deficit (hs : D.load < capacity k) (n : ℕ) :
    0 ≤ M.e D n - M.p D ∧ M.e D n - M.p D ≤ D.load - M.b D 0 n := by
  have h : M.e D n + M.b D 0 n ≤ M.p D + D.load := ge_of_tendsto ((M.e_limit D).add (M.busy_limit D hs))
    (eventually_atTop.2 ⟨n, fun m hm => M.eb_up D hm⟩)
  exact ⟨sub_nonneg.mpr (M.p_le_e D n), by linarith⟩

end Model
end Empty

section Weight
variable {k : ℕ} {X : Type*} [MeasurableSpace X]

namespace Model
variable (M : Model k X) (D : Input) [MeasurableSingletonClass X]

/-- The lower estimate is the running maximum from (1).
The current term alone attains the maximum because Z + B is increasing. -/
def L (n : ℕ) := max (M.e D n + M.b D 0 n - D.load) 0

lemma L_up : Monotone (M.L D) := by
  intro i j hij
  exact max_le_max (sub_le_sub (M.eb_up D hij) le_rfl) le_rfl

lemma L_eq_max (n : ℕ) :
    M.L D n = (Finset.range (n+1)).sup' Finset.nonempty_range_add_one
      (fun j => max (M.e D j + M.b D 0 j - D.load) 0) := by
  apply le_antisymm
  · exact Finset.le_sup' (M.L D) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  · exact Finset.sup'_le _ _ fun j hj => M.L_up D (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

lemma L_le_p (hs : D.load < capacity k) (n : ℕ) : M.L D n ≤ M.p D := by
  unfold L
  exact max_le (by linarith [(M.deficit D hs n).2]) (M.p_pos D hs).le

lemma L_limit (hs : D.load < capacity k) :
    Tendsto (M.L D) atTop (𝓝 (M.p D)) := by
  have ht := (((M.e_limit D).add (M.busy_limit D hs)).sub_const D.load).max
    (tendsto_const_nhds (x := (0 : ℝ)))
  rw [add_sub_cancel_right, max_eq_left (M.p_pos D hs).le] at ht
  exact ht

end Model
end Weight

section Renewal
variable {k : ℕ} {X : Type*} [MeasurableSpace X]

/-! ## Regeneration at the empty state
The killed transition drops paths immediately upon a return to the empty state.
All coefficients below use a finite number of original Markov transitions.
-/
namespace Model
variable (M : Model k X) (D : Input)

def kill (μ : Measure X) := (M.kernel D ∘ₘ μ).restrict {M.empty}ᶜ
def Q : ℕ → Measure X
  | 0 => Measure.dirac M.empty
  | n+1 => M.kill D (Q n)

def cycle := Measure.sum (M.Q D)
def stationary := ENNReal.ofReal (M.p D) • M.cycle D

lemma kill_add (μ ν : Measure X) : M.kill D (μ+ν) = M.kill D μ + M.kill D ν := by
  rw [kill, Measure.comp_add, Measure.restrict_add]; rfl

lemma kill_smul (c : ℝ≥0∞) (μ : Measure X) : M.kill D (c • μ) = c • M.kill D μ := by
  rw [kill, Measure.comp_smul, Measure.restrict_smul]; rfl

lemma kill_sum (n : ℕ) (g : ℕ → Measure X) :
    M.kill D (∑ i ∈ Finset.range n, g i) = ∑ i ∈ Finset.range n, M.kill D (g i) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, kill]
    ext s hs
    rw [Measure.restrict_apply hs]
    change _ = 0
    apply measure_mono_null (subset_univ _)
    rw [Measure.bind_apply MeasurableSet.univ (M.kernel D).aemeasurable, lintegral_zero_measure]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, M.kill_add, ih]

lemma kill_mono {μ ν : Measure X} (h : μ ≤ ν) : M.kill D μ ≤ M.kill D ν := by
  apply Measure.restrict_mono le_rfl
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.bind_apply hs (M.kernel D).aemeasurable, Measure.bind_apply hs (M.kernel D).aemeasurable]
  exact lintegral_mono' h le_rfl

lemma e_cast (n : ℕ) : ENNReal.ofReal (M.e D n) = M.law D n {M.empty} :=
  ENNReal.ofReal_toReal (measure_ne_top _ _)

variable [MeasurableSingletonClass X]

lemma split_atom (μ : Measure X) :
    M.kernel D ∘ₘ μ = (M.kernel D ∘ₘ μ) {M.empty} • M.Q D 0 + M.kill D μ := by
  rw [Q, kill, ← Measure.restrict_singleton, Measure.restrict_add_restrict_compl
    (measurableSet_singleton _)]

/-- Finite last-empty-epoch decomposition, equation (5). -/
theorem renewal (n : ℕ) :
    M.law D n = ∑ i ∈ Finset.range (n+1), ENNReal.ofReal (M.e D (n-i)) • M.Q D i := by
  induction n with
  | zero => simp [e_cast, law, Q]
  | succ n ih =>
    have h : M.law D (n+1) = M.law D (n+1) {M.empty} • M.Q D 0 +
        M.kill D (M.law D n) := M.split_atom D (M.law D n)
    rw [h, Finset.sum_range_succ', Nat.sub_zero, M.e_cast, add_comm, ih, M.kill_sum]
    simp only [M.kill_smul, Nat.succ_sub_succ_eq_sub]
    rfl

lemma cycle_finite (hs : D.load < capacity k) : M.cycle D univ ≠ ⊤ := by
  have hb : ENNReal.ofReal (M.p D) * M.cycle D univ ≤ 1 := by
    rw [cycle, Measure.sum_apply_of_countable, ← ENNReal.tsum_mul_left, ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun n => ?_
    cases n with
    | zero => simp
    | succ n =>
      have h : M.law D n univ = 1 := measure_univ
      rw [M.renewal D n, sum_apply] at h
      rw [← h]
      apply Finset.sum_le_sum
      intro i _
      rw [smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (M.p_le_e D _)) (zero_le)
  intro hc
  have hp := (ENNReal.ofReal_pos.mpr (M.p_pos D hs)).ne'
  exact (ne_of_lt (lt_of_le_of_lt hb ENNReal.one_lt_top))
    (ENNReal.mul_eq_top.mpr (.inl ⟨hp,hc⟩))

/-- Dominated convergence for the triangular renewal sums. -/
lemma renewal_limit (_hs : D.load < capacity k) (q : ℕ → ℝ≥0∞) (hq : ∑' i, q i ≠ ⊤) :
    Tendsto (fun n => ∑ i ∈ Finset.range (n+1), ENNReal.ofReal (M.e D (n-i)) * q i)
      atTop (𝓝 (ENNReal.ofReal (M.p D) * ∑' i, q i)) := by
  let a := fun n i : ℕ => if i ≤ n then ENNReal.ofReal (M.e D (n-i)) * q i else 0
  have ha (n : ℕ) : a n ≤ q := by
    intro i
    unfold a
    split
    · exact mul_le_of_le_one_left' (by simpa using ENNReal.ofReal_le_ofReal (M.e_le D (n-i)))
    · exact zero_le
  have ht (i : ℕ) : Tendsto (fun n => a n i) atTop (𝓝 (ENNReal.ofReal (M.p D) * q i)) := by
    have hf : q i ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (le_tsum (f := q) i) (lt_top_iff_ne_top.mpr hq))
    have h := ENNReal.tendsto_ofReal ((M.e_limit D).comp (tendsto_sub_atTop_nat i))
    apply (ENNReal.Tendsto.mul_const h (Or.inr hf)).congr'
    filter_upwards [eventually_ge_atTop i] with n hn
    exact (ite_eq_left hn).symm
  have hd := tendsto_lintegral_of_dominated_convergence (μ := Measure.count)
    (F := a) (f := fun i => ENNReal.ofReal (M.p D) * q i) q
    (fun _ => Measurable.of_discrete) (fun n => .of_forall (ha n))
    (by rwa [lintegral_count]) (.of_forall ht)
  simp only [lintegral_count, ENNReal.tsum_mul_left] at hd
  refine hd.congr fun n => ?_
  rw [tsum_eq_sum (s := Finset.range (n+1))]
  · exact Finset.sum_congr rfl fun i hi => ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  · intro i hi
    exact ite_eq_right (by simpa using hi)

theorem law_limit (hs : D.load < capacity k) (H : Set X) :
    Tendsto (fun n => M.law D n H) atTop (𝓝 (M.stationary D H)) := by
  have hf : M.cycle D H ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono (subset_univ H))
    (lt_top_iff_ne_top.mpr (M.cycle_finite D hs)))
  rw [stationary, smul_apply, smul_eq_mul, cycle, Measure.sum_apply_of_countable]
  rw [cycle, Measure.sum_apply_of_countable] at hf
  refine (M.renewal_limit D hs (fun i => M.Q D i H) hf).congr fun n => ?_
  rw [M.renewal D n, sum_apply]
  simp only [smul_apply, smul_eq_mul]

theorem stationary_prob (hs : D.load < capacity k) : IsProbabilityMeasure (M.stationary D) := by
  constructor
  exact tendsto_nhds_unique (M.law_limit D hs univ)
    (by simp only [measure_univ]; exact tendsto_const_nhds)

theorem stationary_invariant (hs : D.load < capacity k) :
    M.kernel D ∘ₘ M.stationary D = M.stationary D := by
  ext H hH
  let q := fun i => (M.kernel D ∘ₘ M.Q D i) H
  have hf : ∑' i, q i ≠ ⊤ := by
    have hb : ∑' i, q i ≤ M.cycle D univ := by
      rw [cycle, Measure.sum_apply_of_countable]
      apply tsum_le_tsum
      intro i
      unfold q
      apply (measure_mono (subset_univ H)).trans
      rw [Measure.bind_apply MeasurableSet.univ (M.kernel D).aemeasurable]
      simp
    exact ne_of_lt (lt_of_le_of_lt hb (lt_top_iff_ne_top.mpr (M.cycle_finite D hs)))
  have ht : Tendsto (fun n => M.law D (n+1) H) atTop (𝓝 ((M.kernel D ∘ₘ M.stationary D) H)) := by
    rw [stationary, Measure.comp_smul, smul_apply, smul_eq_mul,
      Measure.bind_apply hH (M.kernel D).aemeasurable, cycle, lintegral_sum_measure]
    simp_rw [← Measure.bind_apply hH (M.kernel D).aemeasurable]
    refine (M.renewal_limit D hs q hf).congr fun n => ?_
    rw [law, M.renewal D n, Measure.bind_apply hH (M.kernel D).aemeasurable,
      lintegral_finsetSum_measure]
    simp only [lintegral_smul_measure, smul_eq_mul, q,
      Measure.bind_apply hH (M.kernel D).aemeasurable]
  exact tendsto_nhds_unique ht ((M.law_limit D hs H).comp (tendsto_add_atTop_nat 1))

end Model
end Renewal

section Unique
variable {k : ℕ} {X : Type*} [MeasurableSpace X]

namespace Model
variable (M : Model k X) (D : Input) [MeasurableSingletonClass X]

lemma stationary_empty (hs : D.load < capacity k) :
    M.stationary D {M.empty} = ENNReal.ofReal (M.p D) := by
  refine tendsto_nhds_unique (M.law_limit D hs {M.empty}) ?_
  simpa only [M.e_cast] using ENNReal.tendsto_ofReal (M.e_limit D)

lemma cycle_return (hs : D.load < capacity k) :
    (M.kernel D ∘ₘ M.cycle D) {M.empty} = 1 := by
  have he := congrArg (fun μ : Measure X => μ {M.empty}) (M.stationary_invariant D hs)
  rw [M.stationary_empty D hs, stationary, Measure.comp_smul, smul_apply, smul_eq_mul] at he
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (M.p_pos D hs)).ne'
    ENNReal.ofReal_ne_top).mp (by rw [he, mul_one])

/-- Every invariant measure contains a copy of every finite segment of
the excursion series, with coefficient its own mass at the empty state. -/
lemma invariant_dominates {μ : Measure X} (h : M.kernel D ∘ₘ μ = μ) :
    μ {M.empty} • M.cycle D ≤ μ := by
  let c := μ {M.empty}
  have split : μ = c • M.Q D 0 + M.kill D μ := by
    have e := M.split_atom D μ
    rwa [h] at e
  have low : ∀ n : ℕ, (∑ i ∈ Finset.range n, c • M.Q D i) ≤ μ := by
    intro n
    induction n with
    | zero => simp; exact fun s => show 0 ≤ μ s from zero_le
    | succ n ih =>
      have hl := add_le_add (le_refl (c • M.Q D 0)) (M.kill_mono D ih)
      rw [← split, M.kill_sum] at hl
      simp only [M.kill_smul] at hl
      rw [Finset.sum_range_succ', add_comm]
      exact hl
  intro s
  rw [smul_apply, smul_eq_mul, cycle, Measure.sum_apply_of_countable,
    ← ENNReal.tsum_mul_left, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  have h' := low n s
  rw [sum_apply] at h'
  simpa only [smul_apply, smul_eq_mul] using h'

theorem unique (hs : D.load < capacity k) {μ : Measure X}
    (hμ : IsProbabilityMeasure μ) (h : M.kernel D ∘ₘ μ = μ) :
    μ = M.stationary D := by
  let ν := μ {M.empty} • M.cycle D
  have hle : ν ≤ μ := M.invariant_dominates D h
  have : IsFiniteMeasure ν := ⟨lt_of_le_of_lt (hle univ) (measure_lt_top _ _)⟩
  have hd : (M.kernel D ∘ₘ (μ - ν)) {M.empty} = 0 := by
    have hν : (M.kernel D ∘ₘ ν) {M.empty} = μ {M.empty} := by
      unfold ν
      rw [Measure.comp_smul, smul_apply, smul_eq_mul, M.cycle_return D hs, mul_one]
    have hsum : (M.kernel D ∘ₘ (μ - ν + ν)) {M.empty} = μ {M.empty} := by
      rw [Measure.sub_add_cancel_of_le hle, h]
    rw [Measure.comp_add, add_apply, hν] at hsum
    exact (ENNReal.add_left_inj (measure_ne_top μ {M.empty})).mp (by rw [hsum, zero_add])
  have hz : μ - ν = 0 := by
    by_contra hn
    have : (ae (μ - ν)).NeBot := ae_neBot.mpr hn
    rw [Measure.bind_apply (measurableSet_singleton _) (M.kernel D).aemeasurable,
      lintegral_eq_zero_iff ((M.kernel D).measurable_coe (measurableSet_singleton _))] at hd
    obtain ⟨x,hx⟩ := hd.exists
    exact M.kernel_clear D x hx
  have eq : μ = ν := by
    have he := Measure.sub_add_cancel_of_le hle
    rwa [hz, zero_add, eq_comm] at he
  have := M.stationary_prob D hs
  have hn : M.cycle D univ ≠ 0 := by
    intro hc
    have ht : M.stationary D univ = 1 := measure_univ
    simp [stationary, smul_apply, hc] at ht
  have hm : μ {M.empty} = ENNReal.ofReal (M.p D) := by
    apply (ENNReal.mul_left_inj hn (M.cycle_finite D hs)).mp
    change ν univ = M.stationary D univ
    rw [← eq, measure_univ, measure_univ]
  exact eq.trans (congrArg (fun c : ℝ≥0∞ => c • M.cycle D) hm)

end Model
end Unique

section Bounds
variable {k : ℕ} {X : Type*} [MeasurableSpace X]

/-! ## The positive approximation and its certificate -/
namespace Model
variable (M : Model k X) (D : Input)

def nu (n : ℕ) := ENNReal.ofReal (M.L D n) • ∑ i ∈ Finset.range (n+1), M.Q D i
def R (n : ℕ) := 1 - M.nu D n univ

def increment : ℕ → Measure X
  | 0 => M.nu D 0
  | n+1 => M.nu D (n+1) - M.nu D n

lemma nu_apply (n : ℕ) (H : Set X) :
    M.nu D n H = ENNReal.ofReal (M.L D n) * ∑ i ∈ Finset.range (n+1), M.Q D i H := by
  rw [nu, smul_apply, smul_eq_mul, sum_apply]

variable [MeasurableSingletonClass X]

theorem nu_up : Monotone (M.nu D) := by
  intro i j hij H
  rw [M.nu_apply, M.nu_apply]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (M.L_up D hij))
    (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hij)))

theorem nu_limit (hs : D.load < capacity k) (H : Set X) :
    Tendsto (fun n => M.nu D n H) atTop (𝓝 (M.stationary D H)) := by
  simp only [M.nu_apply, stationary, smul_apply, smul_eq_mul,
    cycle, Measure.sum_apply_of_countable]
  exact ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal (M.L_limit D hs))
    (Or.inl (ENNReal.ofReal_pos.mpr (M.p_pos D hs)).ne')
    ((ENNReal.tendsto_nat_tsum (fun i => M.Q D i H)).comp (tendsto_add_atTop_nat 1))
    (Or.inr ENNReal.ofReal_ne_top)

lemma nu_le (hs : D.load < capacity k) (n : ℕ) : M.nu D n ≤ M.stationary D :=
  fun H => ge_of_tendsto (M.nu_limit D hs H)
    (eventually_atTop.2 ⟨n, fun _ h => M.nu_up D h H⟩)

lemma nu_finite (hs : D.load < capacity k) (n : ℕ) : IsFiniteMeasure (M.nu D n) := by
  have := M.stationary_prob D hs
  exact ⟨lt_of_le_of_lt (M.nu_le D hs n univ) (measure_lt_top _ _)⟩

theorem error_down : Antitone (M.R D) := fun _ _ h => tsub_le_tsub_left (M.nu_up D h univ) _

theorem error_limit (hs : D.load < capacity k) : Tendsto (M.R D) atTop (𝓝 0) := by
  have := M.stationary_prob D hs
  have h := M.nu_limit D hs univ
  rw [measure_univ] at h
  exact (ENNReal.tendsto_const_sub_nhds_zero_iff ENNReal.one_ne_top (fun n =>
    (M.nu_le D hs n univ).trans (le_of_eq measure_univ))).mpr h

lemma missing (hs : D.load < capacity k) (n : ℕ) :
    (M.stationary D - M.nu D n) univ = M.R D n := by
  have := M.stationary_prob D hs
  have := M.nu_finite D hs n
  rw [Measure.sub_apply MeasurableSet.univ (M.nu_le D hs n), measure_univ, R]

/-- Simultaneous two-sided bound, equation (2). -/
theorem event_bound (hs : D.load < capacity k) (n : ℕ) (H : Set X) :
    M.nu D n H ≤ M.stationary D H ∧ M.stationary D H ≤ M.nu D n H + M.R D n := by
  have := M.nu_finite D hs n
  refine ⟨M.nu_le D hs n H, ?_⟩
  have eq := Measure.sub_add_cancel_of_le (M.nu_le D hs n)
  calc
    M.stationary D H = (M.stationary D - M.nu D n) H + M.nu D n H := by
      rw [← add_apply, eq]
    _ ≤ (M.stationary D - M.nu D n) univ + M.nu D n H :=
      add_le_add (measure_mono (subset_univ _)) le_rfl
    _ = _ := by rw [M.missing D hs, add_comm]

lemma reward_limit (hs : D.load < capacity k) (g : X → ℝ≥0∞) :
    Tendsto (fun n => ∫⁻ v, g v ∂M.nu D n) atTop (𝓝 (∫⁻ v, g v ∂M.stationary D)) := by
  simp only [nu, stationary, lintegral_smul_measure, smul_eq_mul, cycle,
    lintegral_finsetSum_measure, lintegral_sum_measure]
  exact ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal (M.L_limit D hs))
    (Or.inl (ENNReal.ofReal_pos.mpr (M.p_pos D hs)).ne')
    ((ENNReal.tendsto_nat_tsum (fun i => ∫⁻ v, g v ∂M.Q D i)).comp (tendsto_add_atTop_nat 1))
    (Or.inr ENNReal.ofReal_ne_top)

lemma sum_increments (hs : D.load < capacity k) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), M.increment D i) = M.nu D n := by
  induction n with
  | zero => simp [increment]
  | succ n ih =>
    have := M.nu_finite D hs n
    rw [Finset.sum_range_succ, ih, increment, add_comm,
      Measure.sub_add_cancel_of_le (M.nu_up D (Nat.le_succ n))]

/-- Positive series, equation (6). Integrate each positive increment
separately. Infinite stationary rewards are allowed. -/
theorem reward_series (hs : D.load < capacity k) (g : X → ℝ≥0∞) :
    (∫⁻ v, g v ∂M.stationary D) = ∑' i, ∫⁻ v, g v ∂M.increment D i := by
  apply tendsto_nhds_unique (M.reward_limit D hs g)
  refine ((ENNReal.tendsto_nat_tsum (fun i => ∫⁻ v, g v ∂M.increment D i)).comp
    (tendsto_add_atTop_nat 1)).congr fun n => ?_
  simp only [Function.comp_apply, ← lintegral_finsetSum_measure, M.sum_increments D hs]

end Model
end Bounds

section State
variable {k : ℕ} {X : Type*} [MeasurableSpace X]

/-! ## Full FCFS state
Jobs are indexed backwards in arrival order, newest first. Each pair is
(time until service starts, time until completion), clipped below at zero.
Completed jobs have pair (0,0). The line can be read in arrival order from
the entries whose first coordinate is positive. The coverage identity at
every horizon t records which servers are occupied if arrivals stop now.
-/

abbrev Jobs := ℕ → ℝ × ℝ

def occupied (t : ℝ) (j : ℝ × ℝ) := above t j.2 - above t j.1
def servers (t : ℝ) (w : Work k) := ∑ i, above t (w.val i)

structure Valid (w : Work k) (J : Jobs) : Prop where
  start : ∀ i, 0 ≤ (J i).1
  finish : ∀ i, (J i).1 ≤ (J i).2
  fcfs : Antitone (fun i => (J i).1)
  before : ∀ i, (J i).1 ≤ w.val 0
  cover : ∃ n : ℕ, (∀ i, n ≤ i → J i = 0) ∧
    ∀ t : ℝ, 0 ≤ t → ∑ i ∈ Finset.range n, occupied t (J i) = servers t w

abbrev State (k : ℕ) := {p : Work k × Jobs // Valid p.1 p.2}

def initial (k : ℕ) : State k :=
  ⟨(idle k, 0), by
    refine ⟨fun _ => le_rfl, fun _ => le_rfl, antitone_const, fun _ => le_rfl,
      0, fun _ _ => rfl, ?_⟩
    intro t ht
    simp [servers, idle, above, not_lt.mpr ht]⟩

lemma state_idle (a : State k) : a.val.1 = idle k ↔ a = initial k := by
  refine ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
  apply Subtype.ext
  refine Prod.ext h (funext fun i => ?_)
  have hz (m : ℕ) : (a.val.2 m).1 = 0 := by
    have hu := a.2.before m
    rw [h] at hu
    exact le_antisymm hu (a.2.start m)
  obtain ⟨n, hn, hc⟩ := a.2.cover
  rcases le_or_gt n i with hi|hi
  · exact hn i hi
  have he := hc 0 le_rfl
  rw [h] at he
  simp only [occupied, hz, servers, idle, above, lt_self_iff_false, ite_false,
    sub_zero, Finset.sum_const_zero] at he
  have hn' : 0 ≤ (a.val.2 i).2 := (a.2.start _).trans (a.2.finish _)
  have he' : (a.val.2 i).2 = 0 := by
    by_contra hne
    have hpos := lt_of_le_of_ne hn' (Ne.symm hne)
    have hle := Finset.single_le_sum (f := fun m => if 0 < (a.val.2 m).2 then (1:ℝ) else 0)
      (fun m _ => above_nn _ _) (Finset.mem_range.mpr hi)
    simp only [he, ite_eq_left hpos] at hle
    norm_num at hle
  exact Prod.ext (hz i) he'

def passTime (t : ℝ) (j : ℝ × ℝ) : ℝ × ℝ :=
  (max (j.1 - size t) 0, max (j.2 - size t) 0)

/-- Append to the FCFS schedule at the first available server, then
advance the clocks together to the next pre-arrival epoch. -/
def schedule (a : State k) (z : ℝ × ℝ) : Jobs
  | 0 => passTime z.2 (a.val.1.val 0, a.val.1.val 0 + size z.1)
  | i+1 => passTime z.2 (a.val.2 i)

lemma above_pass {x : ℝ} (hx : 0 ≤ x) (t u : ℝ) :
    above x (max (u - size t) 0) = above (x + size t) u := by
  simp only [above, lt_max_iff, not_lt.mpr hx, or_false, lt_sub_iff_add_lt]

lemma servers_next (w : Work k) (s t x : ℝ) (hx : 0 ≤ x) :
    servers x (kw w (s,t)) = occupied (x + size t) (w.val 0, w.val 0 + size s) +
      servers (x + size t) w := by
  unfold servers occupied
  rw [kw_sum]
  simp_rw [above_pass hx]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i => above (x + size t) (w.val i))]
  simp only [post, ite_true, Fin.succ_ne_zero, ite_false, add_zero]
  ring

lemma schedule_valid (a : State k) (z : ℝ × ℝ) :
    Valid (kw a.val.1 z) (schedule a z) := by
  have hstart : ∀ i, (schedule a z i).1 ≤ max (a.val.1.val 0 - size z.2) 0 := by
    rintro (_|i)
    · exact le_rfl
    · exact max_le_max (sub_le_sub (a.2.before i) le_rfl) le_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (_|i) <;> exact le_max_right _ _
  · rintro (_|i)
    · exact max_le_max (sub_le_sub (le_add_of_nonneg_right (size_nn _)) le_rfl) le_rfl
    · exact max_le_max (sub_le_sub (a.2.finish i) le_rfl) le_rfl
  · intro i j hij
    cases i with
    | zero => exact hstart j
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        exact max_le_max (sub_le_sub (a.2.fcfs (Nat.le_of_succ_le_succ hij)) le_rfl) le_rfl
  · intro i
    refine (hstart i).trans ?_
    suffices ∀ j, max (a.val.1.val 0 - size z.2) 0 ≤
        max (post a.val.1 z.1 j - size z.2) 0 from this _
    intro j
    refine max_le_max (sub_le_sub ((least_le _ j).trans (le_add_of_nonneg_right ?_)) le_rfl) le_rfl
    split
    · exact size_nn _
    · exact le_rfl
  · obtain ⟨n, hn, hc⟩ := a.2.cover
    refine ⟨n+1, ?_, ?_⟩
    · rintro (_|i) hi
      · omega
      · rw [schedule, hn i (Nat.le_of_succ_le_succ hi)]
        simp [passTime, max_eq_right (neg_nonpos.mpr (size_nn z.2))]
    · intro t ht
      rcases z with ⟨s,u⟩
      rw [Finset.sum_range_succ', add_comm, servers_next _ _ _ _ ht,
        ← hc _ (add_nonneg ht (size_nn _))]
      simp only [schedule, passTime, occupied, above_pass ht]

def nextState (a : State k) (z : ℝ × ℝ) : State k :=
  ⟨(kw a.val.1 z, schedule a z), schedule_valid a z⟩

lemma schedule_meas : Measurable (fun p : State k × (ℝ × ℝ) => schedule p.1 p.2) := by
  have hv : Measurable (fun p : State k × (ℝ × ℝ) => p.1.val.1.val 0) :=
    (measurable_pi_apply _).comp (measurable_subtype_coe.comp
      (measurable_fst.comp (measurable_subtype_coe.comp measurable_fst)))
  have hj (i : ℕ) : Measurable (fun p : State k × (ℝ × ℝ) => p.1.val.2 i) :=
    (measurable_pi_apply _).comp (measurable_snd.comp (measurable_subtype_coe.comp measurable_fst))
  refine Measurable.of_eval ?_
  rintro (_|i)
  · simp only [schedule, passTime, size]
    fun_prop
  · have h1 := (hj i).fst
    have h2 := (hj i).snd
    simp only [schedule, passTime, size]
    fun_prop

def fcfs (k : ℕ) : Model k (State k) where
  empty := initial k
  work a := a.val.1
  update := nextState
  obs := measurable_fst.comp measurable_subtype_coe
  step := by
    apply Measurable.subtype_mk
    exact (kw_meas.comp ((measurable_fst.comp
      (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_snd)).prodMk schedule_meas
  reset := state_idle
  project := fun _ _ => rfl
end State

section Scaling
variable {k : ℕ} {X : Type*} [MeasurableSpace X]

/-! ## Original time units
The independent marks are a service with law G and an exponential
interarrival time with parameter rate. All clocks in the state are
stored after multiplication by the arrival rate.
-/
structure Data where
  rate : ℝ
  positive : 0 < rate
  G : Measure ℝ
  prob : IsProbabilityMeasure G
  nonnegative : ∀ᵐ s ∂G, 0 ≤ s
  integrable : Integrable (fun s => s) G

attribute [instance] Data.prob

namespace Data
variable (A : Data)

def scale (s : ℝ) := A.rate * s
lemma scale_meas : Measurable A.scale := measurable_const.mul measurable_id

lemma scale_ae : (size ∘ A.scale) =ᵐ[A.G] (fun s => A.rate * s) := by
  filter_upwards [A.nonnegative] with s hs
  exact max_eq_left (mul_nonneg A.positive.le hs)

def input : Input where
  G := A.G.map A.scale
  prob := (Measure.isProbabilityMeasure_map_iff A.scale_meas.aemeasurable).mpr inferInstance
  finiteMean := by
    have hm : Measurable size := by unfold size; fun_prop
    rw [integrable_map_measure hm.aestronglyMeasurable A.scale_meas.aemeasurable]
    exact (A.integrable.const_mul _).congr A.scale_ae.symm

def offered := A.rate * ∫ s, s ∂A.G
lemma load_eq : A.input.load = A.offered := by
  have hm : Measurable size := by unfold size; fun_prop
  change (∫ s, size s ∂A.G.map A.scale) = _
  rw [integral_map A.scale_meas.aemeasurable hm.aestronglyMeasurable]
  exact (integral_congr_ae A.scale_ae).trans (integral_const_mul _ _)

lemma gap_scale : (expMeasure A.rate).map A.scale = gap := by
  have := isProbabilityMeasure_expMeasure A.positive
  apply Measure.ext_of_Iic
  intro t
  have h : A.scale ⁻¹' Iic t = Iic (t / A.rate) := by
    ext x
    simp only [mem_preimage, mem_Iic, scale]
    rw [le_div_iff₀ A.positive, mul_comm]
  rw [Measure.map_apply A.scale_meas measurableSet_Iic, h, ← ofReal_cdf, ← ofReal_cdf,
    gap, cdf_expMeasure_eq A.positive, cdf_expMeasure_eq one_pos, one_mul,
    mul_div_cancel₀ _ A.positive.ne']
  simp only [le_div_iff₀ A.positive, zero_mul]

lemma marks_eq : A.input.marks =
    (A.G.prod (expMeasure A.rate)).map (Prod.map A.scale A.scale) := by
  have := isProbabilityMeasure_expMeasure A.positive
  rw [← Measure.map_prod_map _ _ A.scale_meas A.scale_meas, A.gap_scale]
  rfl

theorem kernel_eq (M : Model k X) (v : X) :
    M.kernel A.input v = (A.G.prod (expMeasure A.rate)).map
      (fun z => M.update v (A.rate * z.1, A.rate * z.2)) := by
  change A.input.marks.map (M.update v) = _
  rw [A.marks_eq, Measure.map_map (M.section_meas v) (A.scale_meas.prodMap A.scale_meas)]
  rfl

end Data
end Scaling

section Main
variable {k : ℕ} {X : Type*} [MeasurableSpace X]

/-! ## Queue observables and the stationary-law theorem -/

def queueLength (v : State k) := ∑' i, ENNReal.ofReal (above 0 (v.val.2 i).1)
def population (v : State k) := ∑' i, ENNReal.ofReal (above 0 (v.val.2 i).2)

lemma job_meas (i : ℕ) : Measurable (fun v : State k => v.val.2 i) :=
  (measurable_pi_apply i).comp (measurable_snd.comp measurable_subtype_coe)

lemma queueLength_meas : Measurable (@queueLength k) :=
  Measurable.tsum fun i => ((above_meas 0).comp (job_meas i).fst).ennreal_ofReal

lemma population_meas : Measurable (@population k) :=
  Measurable.tsum fun i => ((above_meas 0).comp (job_meas i).snd).ennreal_ofReal

lemma counts (v : State k) :
    population v = ENNReal.ofReal ((fcfs k).B 0 v) + queueLength v ∧ population v ≠ ⊤ := by
  obtain ⟨n, hn, hc⟩ := v.2.cover
  have he := hc 0 le_rfl
  simp only [occupied, Finset.sum_sub_distrib] at he
  have hj : ∀ i ∉ Finset.range n, v.val.2 i = 0 := fun i hi => hn i (by simpa using hi)
  unfold population queueLength
  rw [tsum_eq_sum (s := Finset.range n) (fun i hi => by simp [hj i hi, above]),
      tsum_eq_sum (s := Finset.range n) (fun i hi => by simp [hj i hi, above]),
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => above_nn _ _),
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => above_nn _ _)]
  refine ⟨?_, ENNReal.ofReal_ne_top⟩
  rw [← ENNReal.ofReal_add ((fcfs k).B_nn _ _) (Finset.sum_nonneg fun _ _ => above_nn _ _)]
  exact congrArg ENNReal.ofReal (sub_eq_iff_eq_add.mp he)

def wait (A : Data) (v : State k) := v.val.1.val 0 / A.rate
def response (A : Data) (p : State k × ℝ) := wait A p.1 + size p.2
lemma wait_meas (A : Data) : Measurable (wait (k := k) A) :=
  ((fcfs k).coord_meas 0).div_const _
lemma response_meas (A : Data) : Measurable (response (k := k) A) :=
  ((wait_meas A).comp measurable_fst).add (measurable_snd.max measurable_const)

/-- Theorem 1, including existence, uniqueness, the
empty-start limit, the positive series and the uniform error certificate. -/
structure Certificate (M : Model k X) (D : Input) : Prop where
  probability : IsProbabilityMeasure (M.stationary D)
  invariant : M.kernel D ∘ₘ M.stationary D = M.stationary D
  unique : ∀ μ : Measure X, IsProbabilityMeasure μ → M.kernel D ∘ₘ μ = μ → μ = M.stationary D
  fromEmpty : ∀ H : Set X, Tendsto (fun n => M.law D n H) atTop (𝓝 (M.stationary D H))
  emptyPositive : 0 < M.p D
  emptyMass : M.stationary D {M.empty} = ENNReal.ofReal (M.p D)
  busyLimit : Tendsto (M.b D 0) atTop (𝓝 D.load)
  history : ∀ n, M.law D n =
    ∑ i ∈ Finset.range (n+1), ENNReal.ofReal (M.e D (n-i)) • M.Q D i
  deficit : ∀ n, 0 ≤ M.e D n - M.p D ∧ M.e D n - M.p D ≤ D.load - M.b D 0 n
  runningMax : ∀ n, M.L D n = (Finset.range (n+1)).sup' Finset.nonempty_range_add_one
      (fun j => max (M.e D j + M.b D 0 j - D.load) 0)
  increasing : Monotone (M.nu D)
  convergence : ∀ H : Set X, Tendsto (fun n => M.nu D n H) atTop (𝓝 (M.stationary D H))
  decreasing : Antitone (M.R D)
  vanishing : Tendsto (M.R D) atTop (𝓝 0)
  omittedMass : ∀ n, (M.stationary D - M.nu D n) univ = M.R D n
  bounds : ∀ n (H : Set X), M.nu D n H ≤ M.stationary D H ∧
    M.stationary D H ≤ M.nu D n H + M.R D n
  series : ∀ g : X → ℝ≥0∞, (∫⁻ v, g v ∂M.stationary D) =
    ∑' i, ∫⁻ v, g v ∂M.increment D i

theorem Model.certificate [MeasurableSingletonClass X] (M : Model k X) (D : Input)
    (hs : D.load < capacity k) : Certificate M D where
  probability := M.stationary_prob D hs
  invariant := M.stationary_invariant D hs
  unique := fun _ => M.unique D hs
  fromEmpty := M.law_limit D hs
  emptyPositive := M.p_pos D hs
  emptyMass := M.stationary_empty D hs
  busyLimit := M.busy_limit D hs
  history := M.renewal D
  deficit := M.deficit D hs
  runningMax := M.L_eq_max D
  increasing := M.nu_up D
  convergence := M.nu_limit D hs
  decreasing := M.error_down D
  vanishing := M.error_limit D hs
  omittedMass := M.missing D hs
  bounds := M.event_bound D hs
  series := M.reward_series D hs

/-- Full-state theorem with arbitrary positive arrival rate. The only stability
assumption is rate times mean service strictly less than k+1. -/
theorem general_MGk (k : ℕ) (A : Data) (hs : A.offered < capacity k) :
    Certificate (fcfs k) A.input ∧
    ∀ v, (fcfs k).kernel A.input v = (A.G.prod (expMeasure A.rate)).map
      (fun z => nextState v (A.rate * z.1, A.rate * z.2)) :=
  ⟨(fcfs k).certificate _ (A.load_eq.trans_lt hs), A.kernel_eq (fcfs k)⟩

/-- At every prescribed accuracy the same index works for every event. -/
theorem stopping (k : ℕ) (A : Data) (hs : A.offered < capacity k) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ n, (fcfs k).R A.input n < ε ∧ ∀ H : Set (State k),
      (fcfs k).nu A.input n H ≤ (fcfs k).stationary A.input H ∧
        (fcfs k).stationary A.input H ≤ (fcfs k).nu A.input n H + ε := by
  have c := (general_MGk k A hs).1
  obtain ⟨n, hn⟩ := (c.vanishing.eventually (gt_mem_nhds he)).exists
  exact ⟨n, hn, fun H => ⟨(c.bounds n H).1, (c.bounds n H).2.trans
    (add_le_add le_rfl hn.le)⟩⟩
end Main

section Services
variable {k : ℕ} {X : Type*} [MeasurableSpace X]

namespace Model
variable (M : Model k X) (D : Input) [MeasurableSingletonClass X]

/-- The same residual controls any bounded reward between zero and one. -/
theorem reward_bound (hs : D.load < capacity k) (n : ℕ)
    (g : X → ℝ≥0∞) (hg : ∀ v, g v ≤ 1) :
    (∫⁻ v, g v ∂M.nu D n) ≤ (∫⁻ v, g v ∂M.stationary D) ∧
    (∫⁻ v, g v ∂M.stationary D) ≤ (∫⁻ v, g v ∂M.nu D n) + M.R D n := by
  have := M.nu_finite D hs n
  refine ⟨lintegral_mono' (M.nu_le D hs n) le_rfl, ?_⟩
  let δ := M.stationary D - M.nu D n
  have he : δ + M.nu D n = M.stationary D := Measure.sub_add_cancel_of_le (M.nu_le D hs n)
  have hl : (∫⁻ v, g v ∂δ) ≤ M.R D n := by
    refine (lintegral_mono (g := fun _ => 1) hg).trans ?_
    rw [lintegral_const, one_mul]
    exact (M.missing D hs n).le
  calc
    _ = ∫⁻ v, g v ∂(δ + M.nu D n) := by rw [he]
    _ ≤ _ := by rw [lintegral_add_measure, add_comm]; exact add_le_add le_rfl hl

/-- A fresh independent mark may be added after the state is sampled. -/
theorem marked_bound (hs : D.load < capacity k) (n : ℕ) (G : Measure ℝ)
    [IsProbabilityMeasure G] {H : Set (X × ℝ)} (hH : MeasurableSet H) :
    (M.nu D n).prod G H ≤ (M.stationary D).prod G H ∧
    (M.stationary D).prod G H ≤ (M.nu D n).prod G H + M.R D n := by
  rw [Measure.prod_apply hH, Measure.prod_apply hH]
  exact M.reward_bound D hs n _ fun v => (measure_mono (subset_univ _)).trans (le_of_eq measure_univ)

end Model

/-- Tail of the response time with no restrictions on service atoms. -/
theorem response_bound (k : ℕ) (A : Data) (hs : A.offered < capacity k) (n : ℕ) (t : ℝ) :
    let M := fcfs k
    let D := A.input
    let H : Set (State k × ℝ) := {p | t < response A p}
    (M.nu D n).prod A.G H ≤ (M.stationary D).prod A.G H ∧
    (M.stationary D).prod A.G H ≤ (M.nu D n).prod A.G H + M.R D n :=
  (fcfs k).marked_bound _ (A.load_eq.trans_lt hs) n _
    (measurableSet_lt measurable_const (response_meas A))
end Services

section Time
variable {k : ℕ} {X : Type*} [MeasurableSpace X]

/-! ## The time-occupation interpretation
A typical time is sampled by expected occupation during an arrival
interval divided by its expected length. In the scaled clock, the
expected length is one. The proof uses the exponential survival function.
-/

theorem gap_occupation {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ T, ∫⁻ t in Icc (0:ℝ) T, g t ∂volume ∂gap) = ∫⁻ t, g t ∂gap := by
  let f := fun T t : ℝ => (Icc 0 T).indicator g t
  have hm : Measurable (Function.uncurry f) := by
    change Measurable ({p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1}.indicator (fun p => g p.2))
    exact (hg.comp measurable_snd).indicator ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst))
  have he (t : ℝ) : (∫⁻ T, f T t ∂gap) = exponentialPDF 1 t * g t := by
    by_cases h : 0 ≤ t
    · have h' : (fun T => f T t) = (Ici t).indicator (fun _ => g t) := by
        ext T
        simp [f, indicator, h]
      rw [h', lintegral_indicator measurableSet_Ici, setLIntegral_const,
        exponentialPDF_of_nonneg h, one_mul, one_mul, mul_comm, ← gap_ge h,
        Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · simp [f, indicator, h, exponentialPDF_of_neg (not_le.mp h)]
  calc
    _ = ∫⁻ T, ∫⁻ t, f T t ∂volume ∂gap :=
      lintegral_congr fun T => (lintegral_indicator measurableSet_Icc g).symm
    _ = ∫⁻ t, ∫⁻ T, f T t ∂gap ∂volume := lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ t, (exponentialPDF 1 * g) t ∂volume := lintegral_congr he
    _ = _ := (lintegral_withDensity_eq_lintegral_mul volume
        (measurable_exponentialPDFReal 1).ennreal_ofReal hg).symm

lemma gap_length : (∫⁻ T, ∫⁻ _ in Icc (0:ℝ) T, (1:ℝ≥0∞) ∂volume ∂gap) = 1 := by
  rw [gap_occupation measurable_const, lintegral_const, measure_univ, one_mul]

namespace Model
variable (M : Model k X) (D : Input) [MeasurableSingletonClass X]

/-- Expected occupation of a measurable reward within one stationary
interarrival interval equals its pre-arrival expectation. -/
theorem time_occupation (hs : D.load < capacity k) {g : X → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ v, ∫⁻ s, ∫⁻ T, ∫⁻ t in Icc (0:ℝ) T, g (M.update v (s,t))
      ∂volume ∂gap ∂D.G ∂M.stationary D) = ∫⁻ v, g v ∂M.stationary D := by
  calc
    _ = ∫⁻ v, ∫⁻ w, g w ∂M.kernel D v ∂M.stationary D := by
      apply lintegral_congr
      intro v
      change _ = ∫⁻ w, g w ∂D.marks.map (M.update v)
      rw [lintegral_map hg (M.section_meas v), Input.marks,
        lintegral_prod (fun z => g (M.update v z)) (hg.comp (M.section_meas v)).aemeasurable]
      exact lintegral_congr fun s => gap_occupation (hg.comp (M.gap_meas v s))
    _ = ∫⁻ v, g v ∂M.kernel D ∘ₘ M.stationary D :=
      (Measure.lintegral_bind (M.kernel D).aemeasurable hg.aemeasurable).symm
    _ = _ := by rw [M.stationary_invariant D hs]

end Model
end Time

section Levels
variable {k : ℕ} {X : Type*} [MeasurableSpace X]

/-! ## Balance at every workload level

This proof never subtracts two infinite expectations. The increases of
expected excess work are bounded by the increases of expected total work,
which vanish. This gives a stationary identity at each finite threshold.
-/
namespace Model
variable (M : Model k X) (D : Input)

def W (v : X) := (M.work v).val 0
lemma W_nn (v : X) : 0 ≤ M.W v := (M.work v).2.2 0
lemma W_meas : Measurable M.W := M.coord_meas 0

def newWork (x : ℝ) (v : X) := ∫ s, gain x (M.W v) s ∂D.G

lemma gain_int (x w : ℝ) : Integrable (gain x w) D.G := by
  refine D.finiteMean.mono' (by unfold gain excess size; fun_prop) (.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (gain_nn _ _ _)]
  exact gain_le _ _ _

lemma new_meas (x : ℝ) : Measurable (M.newWork D x) := by
  have hm : Measurable (fun z : X × ℝ => gain x (M.W z.1) z.2) := by
    unfold gain excess size
    have := M.W_meas
    fun_prop
  exact (StronglyMeasurable.integral_prod_right' (ν := D.G) hm.stronglyMeasurable).measurable

lemma new_nn (x : ℝ) (v : X) : 0 ≤ M.newWork D x v := integral_nonneg (gain_nn _ _)
lemma new_le (x : ℝ) (v : X) : M.newWork D x v ≤ D.load :=
  integral_mono (gain_int D _ _) D.finiteMean (gain_le _ _)
lemma new_int (x : ℝ) (μ : Measure X) [IsFiniteMeasure μ] : Integrable (M.newWork D x) μ :=
  bounded_int (M.new_meas D x) (M.new_nn D x) (M.new_le D x)

lemma drift_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    M.f D x (n+1) + M.b D x (n+1) =
      M.f D x n + ∫ v, M.newWork D x v ∂M.law D n := by
  rw [M.drift D hx]
  simp_rw [integral_add (integrable_const _) (gain_int D _ _), avg_const]
  exact integral_add (M.F_int D hx _) (M.new_int D x _)

lemma cap_up {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    M.f D 0 n - M.f D x n ≤ M.f D 0 (n+1) - M.f D x (n+1) := by
  have he : ∀ v, M.F 0 v - M.F x v = ∑ i, min ((M.work v).val i) x := by
    intro v
    unfold F
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold excess
    rw [sub_zero, max_eq_left ((M.work v).2.2 i)]
    rcases le_total ((M.work v).val i) x with h|h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_zero]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring
  have h := M.order_real D n (f := fun v => M.F 0 v - M.F x v) ((M.F_meas 0).sub (M.F_meas x)) (by
      intro v; rw [he]; exact Finset.sum_nonneg fun i _ => le_min ((M.work v).2.2 i) hx)
    (by intro v w hvw; rw [he, he]; exact Finset.sum_le_sum fun i _ => min_le_min (hvw i) le_rfl)
    (fun m => (M.F_int D le_rfl m).sub (M.F_int D hx m))
  rw [integral_sub (M.F_int D le_rfl _) (M.F_int D hx _),
      integral_sub (M.F_int D le_rfl _) (M.F_int D hx _)] at h
  exact h

variable [MeasurableSingletonClass X]

lemma bounded_limit (hs : D.load < capacity k) {g : X → ℝ}
    (hm : Measurable g) (hn : ∀ v, 0 ≤ g v) {C : ℝ} (hb : ∀ v, g v ≤ C) :
    Tendsto (fun n => ∫ v, g v ∂M.law D n) atTop (𝓝 (∫ v, g v ∂M.stationary D)) := by
  let G := fun v => ENNReal.ofReal (g v)
  let q := fun i => ∫⁻ v, G v ∂M.Q D i
  have hf : (∫⁻ v, G v ∂M.cycle D) ≠ ⊤ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (lintegral_mono (g := fun _ => ENNReal.ofReal C)
      (fun v => ENNReal.ofReal_le_ofReal (hb v)))
    rw [lintegral_const]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (M.cycle_finite D hs))
  have hq : ∑' i, q i ≠ ⊤ := by
    rw [cycle, lintegral_sum_measure] at hf
    exact hf
  have ht := (ENNReal.tendsto_toReal
    (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := M.p D)) hq)).comp
      (M.renewal_limit D hs q hq)
  have he (μ : Measure X) : (∫ v, g v ∂μ) = (∫⁻ v, G v ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (.of_forall hn) hm.aestronglyMeasurable
  rw [he, stationary, lintegral_smul_measure, smul_eq_mul, cycle, lintegral_sum_measure]
  apply ht.congr
  intro n
  rw [he, M.renewal D n, lintegral_finsetSum_measure]
  simp only [Function.comp_apply, lintegral_smul_measure, smul_eq_mul, q]

theorem stationary_busy (hs : D.load < capacity k) :
    (∫ v, M.B 0 v ∂M.stationary D) = D.load :=
  tendsto_nhds_unique (M.bounded_limit D hs (M.B_meas 0) (M.B_nn 0) (M.B_le 0))
    (M.busy_limit D hs)

theorem level_balance (hs : D.load < capacity k) {x : ℝ} (hx : 0 ≤ x) :
    (∫ v, M.B x v ∂M.stationary D) = ∫ v, M.newWork D x v ∂M.stationary D := by
  have h₁ : Tendsto (fun n => M.b D x (n+1)) atTop (𝓝 (∫ v, M.B x v ∂M.stationary D)) :=
    (M.bounded_limit D hs (M.B_meas x) (M.B_nn x) (M.B_le x)).comp (tendsto_add_atTop_nat 1)
  have h₂ := M.bounded_limit D hs (M.new_meas D x) (M.new_nn D x) (M.new_le D x)
  have h₃ : Tendsto (fun n => M.b D 0 (n+1)) atTop (𝓝 D.load) :=
    (M.busy_limit D hs).comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun n => (∫ v, M.newWork D x v ∂M.law D n) - M.b D x (n+1))
      atTop (𝓝 0) := by
    have hu := (tendsto_const_nhds (x := D.load)).sub h₃
    rw [sub_self] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    · intro n; linarith [M.drift_eq D hx n, M.f_up D hx (Nat.le_succ n)]
    · intro n; linarith [M.drift_eq D hx n, M.cap_up D hx n, M.balance D n]
  exact (sub_eq_zero.mp (tendsto_nhds_unique (h₂.sub h₁) ht)).symm

end Model
end Levels

section Areas
variable {k : ℕ} {X : Type*} [MeasurableSpace X]

/-! ## Integrating the level identity
Removing the part of the service gain below the waiting time gives a
nonnegative triangle of area S²/2. All exchanges of unbounded integrals
below use Tonelli's theorem on nonnegative functions.
-/

abbrev levels : Measure ℝ := volume.restrict (Ioi 0)

lemma cross_meas {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun z => above (f z) (g z)) :=
  Measurable.ite (measurableSet_lt hf hg) measurable_const measurable_const

lemma cross_indicator (u : ℝ) :
    (fun x => above x u) = (Iio u).indicator (1 : ℝ → ℝ) := by
  ext x
  by_cases h : x < u <;> simp [above, indicator, h]

lemma cross_int (u : ℝ) : Integrable (fun x => above x u) levels := by
  rw [cross_indicator, integrable_indicator_iff measurableSet_Iio]
  refine integrableOn_const ?_
  rw [levels, Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi, Real.volume_Ioo]
  exact ENNReal.ofReal_ne_top

lemma cross_area {u : ℝ} (hu : 0 ≤ u) : (∫ x, above x u ∂levels) = u := by
  rw [cross_indicator, integral_indicator_one measurableSet_Iio, levels,
    measureReal_restrict_apply measurableSet_Iio, Iio_inter_Ioi,
    Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hu]

lemma excess_int {u : ℝ} (hu : 0 ≤ u) : Integrable (fun x => excess x u) levels := by
  apply ((cross_int u).const_mul u).mono' (by unfold excess; fun_prop)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (excess_nn _ _)]
  by_cases h : x < u
  · rw [above, ite_eq_left h, mul_one]
    exact excess_le (le_of_lt hx) hu
  · simp [above, excess, h, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]

lemma excess_area {u : ℝ} (hu : 0 ≤ u) : (∫ x, excess x u ∂levels) = u^2 / 2 := by
  have he : (∫ x in Ioi (0 : ℝ), excess x u) = ∫ x in Ioc (0:ℝ) u, u - x := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := fun x => excess x u) (μ := volume) measurableSet_Ioi
      (show Ioc (0 : ℝ) u ⊆ Ioi 0 from fun _ hx => hx.1) (by
        intro x hx
        have h : ¬ x ≤ u := fun h => hx.2 ⟨hx.1, h⟩
        exact max_eq_right (sub_nonpos.mpr (le_of_not_ge h)))]
    exact setIntegral_congr_fun measurableSet_Ioc fun x hx => max_eq_left (sub_nonneg.mpr hx.2)
  rw [levels, he, ← intervalIntegral.integral_of_le hu, intervalIntegral.integral_sub (g := fun x : ℝ => x)
    (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

def triangle (x w s : ℝ) := gain x w s - size s * above x w

lemma tri_nn (x w s : ℝ) : 0 ≤ triangle x w s := by
  by_cases h : x < w
  · have hs : x ≤ w + size s := h.le.trans (le_add_of_nonneg_right (size_nn _))
    rw [triangle, above, ite_eq_left h, gain, excess, excess,
      max_eq_left (sub_nonneg.mpr hs), max_eq_left (sub_nonneg.mpr h.le)]
    linarith
  · simpa only [triangle, above, ite_eq_right h, mul_zero, sub_zero] using gain_nn x w s

lemma tri_area {w : ℝ} (hw : 0 ≤ w) (s : ℝ) :
    (∫⁻ x, ENNReal.ofReal (triangle x w s) ∂levels) = ENNReal.ofReal (size s ^ 2 / 2) := by
  have hp := add_nonneg hw (size_nn s)
  have hi : Integrable (fun x => gain x w s) levels := (excess_int hp).sub (excess_int hw)
  have ht : Integrable (fun x => triangle x w s) levels :=
    hi.sub ((cross_int w).const_mul (size s))
  rw [← ofReal_integral_eq_lintegral_ofReal ht (.of_forall fun x => tri_nn x w s)]
  unfold triangle
  rw [integral_sub hi ((cross_int w).const_mul _), integral_const_mul, cross_area hw]
  unfold gain
  rw [integral_sub (excess_int hp) (excess_int hw), excess_area hp, excess_area hw]
  congr 1
  ring

namespace Model
variable (M : Model k X) (D : Input)

def spread (v : X) := ∑ i, ((M.work v).val i - M.W v)
def surplus (x : ℝ) (v : X) := M.B x v - D.load * above x (M.W v)

lemma spread_nn (v : X) : 0 ≤ M.spread v :=
  Finset.sum_nonneg fun i _ => sub_nonneg.mpr (least_le _ i)
lemma spread_meas : Measurable M.spread :=
  Finset.measurable_sum _ fun i _ => (M.coord_meas i).sub M.W_meas

lemma surplus_nn (hs : D.load < capacity k) (x : ℝ) (v : X) : 0 ≤ M.surplus D x v := by
  apply sub_nonneg.mpr
  by_cases h : x < M.W v
  · have ha : ∀ i, above x ((M.work v).val i) = 1 :=
      fun i => ite_eq_left (h.trans_le (least_le _ _))
    simp only [above, ite_eq_left h, mul_one]
    simpa only [B, ha, cap_sum, mul_one] using hs.le.trans (le_refl (capacity k))
  · rw [above, ite_eq_right h, mul_zero]
    exact M.B_nn x v

lemma surplus_meas : Measurable (Function.uncurry (M.surplus D)) := by
  apply Measurable.sub
  · exact Finset.measurable_sum _ fun i _ =>
      cross_meas measurable_fst ((M.coord_meas i).comp measurable_snd)
  · exact measurable_const.mul (cross_meas measurable_fst (M.W_meas.comp measurable_snd))

lemma surplus_area (hs : D.load < capacity k) (v : X) :
    (∫⁻ x, ENNReal.ofReal (M.surplus D x v) ∂levels) =
      ENNReal.ofReal ((capacity k - D.load) * M.W v + M.spread v) := by
  have hi : Integrable (fun x => M.B x v) levels :=
    integrable_finsetSum _ (fun i _ => cross_int _)
  have hj : Integrable (fun x => M.surplus D x v) levels :=
    hi.sub ((cross_int _).const_mul _)
  rw [← ofReal_integral_eq_lintegral_ofReal hj
    (.of_forall fun x => M.surplus_nn D hs x v)]
  unfold surplus
  rw [integral_sub hi ((cross_int _).const_mul _), integral_const_mul, cross_area (M.W_nn v)]
  unfold B spread
  rw [integral_finsetSum _ (fun _ _ => cross_int _), Finset.sum_sub_distrib, cap_sum]
  simp_rw [cross_area ((M.work v).2.2 _)]
  congr 1
  ring

end Model
end Areas

section Moments
variable {k : ℕ} {X : Type*} [MeasurableSpace X]

def Input.halfSecond (D : Input) := ∫⁻ s, ENNReal.ofReal (size s ^ 2 / 2) ∂D.G

lemma tri_meas {x w s : X → ℝ} (hx : Measurable x) (hw : Measurable w) (hs : Measurable s) :
    Measurable (fun z => ENNReal.ofReal (triangle (x z) (w z) (s z))) := by
  have ha := cross_meas hx hw
  unfold triangle gain excess size
  fun_prop

namespace Model
variable (M : Model k X) (D : Input)

def remainder (x : ℝ) (v : X) :=
  ∫⁻ s, ENNReal.ofReal (triangle x (M.W v) s) ∂D.G

lemma remainder_meas : Measurable (Function.uncurry (M.remainder D)) := by
  apply Measurable.lintegral_prod_right
  exact tri_meas (measurable_fst.comp measurable_fst)
    (M.W_meas.comp (measurable_snd.comp measurable_fst)) measurable_snd

lemma remainder_eq (x : ℝ) (v : X) :
    M.remainder D x v = ENNReal.ofReal (M.newWork D x v - D.load * above x (M.W v)) := by
  have hi := D.finiteMean.mul_const (above x (M.W v))
  have hj : Integrable (fun s => triangle x (M.W v) s) D.G := (gain_int D _ _).sub hi
  rw [remainder, ← ofReal_integral_eq_lintegral_ofReal hj
    (.of_forall fun s => tri_nn x (M.W v) s)]
  unfold triangle
  rw [integral_sub (gain_int D _ _) hi, integral_mul_const]
  rfl

lemma remainder_area (v : X) : (∫⁻ x, M.remainder D x v ∂levels) = D.halfSecond := by
  unfold remainder
  rw [lintegral_lintegral_swap (tri_meas measurable_fst measurable_const
    measurable_snd).aemeasurable]
  simp_rw [tri_area (M.W_nn v)]
  rfl

def meanWait (μ : Measure X) := ∫⁻ v, ENNReal.ofReal (M.W v) ∂μ
def meanSpread (μ : Measure X) := ∫⁻ v, ENNReal.ofReal (M.spread v) ∂μ

variable [MeasurableSingletonClass X]

lemma level_remainder (hs : D.load < capacity k) {x : ℝ} (hx : 0 ≤ x) :
    (∫⁻ v, ENNReal.ofReal (M.surplus D x v) ∂M.stationary D) =
      ∫⁻ v, M.remainder D x v ∂M.stationary D := by
  have := M.stationary_prob D hs
  have hi : Integrable (fun v => D.load * above x (M.W v)) (M.stationary D) :=
    (bounded_int ((above_meas x).comp M.W_meas) (fun _ => above_nn _ _)
      (fun _ => above_le _ _)).const_mul _
  have hj : Integrable (M.surplus D x) (M.stationary D) := (M.B_int x _).sub hi
  have hk : Integrable (fun v => M.newWork D x v - D.load * above x (M.W v))
      (M.stationary D) := (M.new_int D x _).sub hi
  have hn : ∀ v, 0 ≤ M.newWork D x v - D.load * above x (M.W v) := by
    intro v
    unfold newWork Input.load
    rw [← integral_mul_const, ← integral_sub (gain_int D _ _) (D.finiteMean.mul_const _)]
    exact integral_nonneg fun s => tri_nn _ _ _
  simp_rw [M.remainder_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal hj (.of_forall (M.surplus_nn D hs x)),
    ← ofReal_integral_eq_lintegral_ofReal hk (.of_forall hn)]
  unfold surplus
  rw [integral_sub (M.B_int x _) hi, integral_sub (M.new_int D x _) hi, M.level_balance D hs hx]

/-- First-moment identity (12). This extended-real form also
holds when the right-hand side is infinite. -/
theorem first_moment (hs : D.load < capacity k) :
    ENNReal.ofReal (capacity k - D.load) * M.meanWait (M.stationary D) +
      M.meanSpread (M.stationary D) = D.halfSecond := by
  have := M.stationary_prob D hs
  have eq :
      (∫⁻ x, ∫⁻ v, ENNReal.ofReal (M.surplus D x v) ∂M.stationary D ∂levels) =
      ∫⁻ x, ∫⁻ v, M.remainder D x v ∂M.stationary D ∂levels := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
    exact M.level_remainder D hs (le_of_lt hx)
  rw [lintegral_lintegral_swap (M.surplus_meas D).ennreal_ofReal.aemeasurable,
    lintegral_lintegral_swap (M.remainder_meas D).aemeasurable] at eq
  have he (v : X) : ENNReal.ofReal ((capacity k - D.load) * M.W v + M.spread v) =
      ENNReal.ofReal (capacity k - D.load) * ENNReal.ofReal (M.W v) +
      ENNReal.ofReal (M.spread v) := by
    rw [ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hs.le) (M.W_nn v)) (M.spread_nn v),
      ENNReal.ofReal_mul (sub_nonneg.mpr hs.le)]
  simp_rw [M.surplus_area D hs, M.remainder_area D, he] at eq
  rw [lintegral_const, measure_univ, mul_one, lintegral_add_right _ M.spread_meas.ennreal_ofReal,
    lintegral_const_mul _ M.W_meas.ennreal_ofReal] at eq
  exact eq

end Model
end Moments

section MeanBounds
variable {k : ℕ} {X : Type*} [MeasurableSpace X]

namespace Model
variable (M : Model k X) (D : Input)

def lowerWait (n : ℕ) := M.meanWait (M.nu D n)
def upperWait (n : ℕ) :=
  (D.halfSecond - M.meanSpread (M.nu D n)) / ENNReal.ofReal (capacity k - D.load)

variable [MeasurableSingletonClass X]

lemma mean_formula (hs : D.load < capacity k) (h₂ : D.halfSecond ≠ ⊤) :
    M.meanWait (M.stationary D) = (D.halfSecond - M.meanSpread (M.stationary D)) /
      ENNReal.ofReal (capacity k - D.load) := by
  have hp := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hs)).ne'
  apply (ENNReal.eq_div_iff hp ENNReal.ofReal_ne_top).mpr
  have hb : M.meanSpread (M.stationary D) ≤ D.halfSecond :=
    (le_add_self).trans (M.first_moment D hs).le
  exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top h₂ hb) (M.first_moment D hs)

/-- Equation (13), with monotone bounds converging from both sides. -/
theorem wait_bounds (hs : D.load < capacity k) (h₂ : D.halfSecond ≠ ⊤) :
    M.meanWait (M.stationary D) ≠ ⊤ ∧
    (∀ n, M.lowerWait D n ≤ M.meanWait (M.stationary D) ∧
      M.meanWait (M.stationary D) ≤ M.upperWait D n) ∧
    Monotone (M.lowerWait D) ∧ Antitone (M.upperWait D) ∧
    Tendsto (M.lowerWait D) atTop (𝓝 (M.meanWait (M.stationary D))) ∧
    Tendsto (M.upperWait D) atTop (𝓝 (M.meanWait (M.stationary D))) := by
  have hp := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hs)).ne'
  have eq := M.mean_formula D hs h₂
  refine ⟨?_, ?_, ?_, ?_, M.reward_limit D hs (fun v => ENNReal.ofReal (M.W v)), ?_⟩
  · rw [eq]
    exact (ENNReal.div_lt_top (ne_top_of_le_ne_top h₂ tsub_le_self) hp).ne
  · intro n
    refine ⟨lintegral_mono' (M.nu_le D hs n) le_rfl, ?_⟩
    rw [eq]
    exact ENNReal.div_le_div_right (tsub_le_tsub_left
      (lintegral_mono' (M.nu_le D hs n) le_rfl) _) _
  · intro i j h
    exact lintegral_mono' (M.nu_up D h) le_rfl
  · intro i j h
    exact ENNReal.div_le_div_right (tsub_le_tsub_left
      (lintegral_mono' (M.nu_up D h) le_rfl) _) _
  · rw [eq]
    have ht := ENNReal.Tendsto.sub (tendsto_const_nhds (x := D.halfSecond))
      (M.reward_limit D hs (fun v => ENNReal.ofReal (M.spread v))) (.inl h₂)
    exact ENNReal.Tendsto.mul_const ht (.inr (ENNReal.inv_ne_top.mpr hp))

end Model

namespace Data
variable (A : Data)
lemma halfSecond_eq (h₂ : Integrable (fun s => s^2) A.G) :
    A.input.halfSecond = ENNReal.ofReal ((A.rate^2 / 2) * ∫ s, s^2 ∂A.G) := by
  change (∫⁻ s, ENNReal.ofReal (size s ^ 2 / 2) ∂A.G.map A.scale) = _
  rw [lintegral_map (by unfold size; fun_prop) A.scale_meas, ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (h₂.const_mul _) (.of_forall fun s => by positivity)]
  refine lintegral_congr_ae ?_
  filter_upwards [A.scale_ae] with s h
  simp only [Function.comp_apply] at h
  rw [h]
  congr 1
  ring

def expectedWait (μ : Measure (State k)) := ∫⁻ v, ENNReal.ofReal (wait A v) ∂μ
def lower (k n : ℕ) := (fcfs k).lowerWait A.input n / ENNReal.ofReal A.rate
def upper (k n : ℕ) := (fcfs k).upperWait A.input n / ENNReal.ofReal A.rate

lemma expectedWait_eq (μ : Measure (State k)) :
    A.expectedWait μ = (fcfs k).meanWait μ / ENNReal.ofReal A.rate := by
  unfold expectedWait wait
  simp_rw [ENNReal.ofReal_div_of_pos A.positive, div_eq_mul_inv]
  exact lintegral_mul_const _ (fcfs k).W_meas.ennreal_ofReal

/-- Certified mean waiting time in the original units. -/
theorem mean_wait (k : ℕ) (hs : A.offered < capacity k)
    (h₂ : Integrable (fun s => s^2) A.G) :
    let m := A.expectedWait ((fcfs k).stationary A.input)
    m ≠ ⊤ ∧ (∀ n, A.lower k n ≤ m ∧ m ≤ A.upper k n) ∧
    Monotone (A.lower k) ∧ Antitone (A.upper k) ∧
    Tendsto (A.lower k) atTop (𝓝 m) ∧ Tendsto (A.upper k) atTop (𝓝 m) := by
  dsimp only
  rw [A.expectedWait_eq]
  have hp := (ENNReal.ofReal_pos.mpr A.positive).ne'
  have hf : A.input.halfSecond ≠ ⊤ := by rw [A.halfSecond_eq h₂]; exact ENNReal.ofReal_ne_top
  obtain ⟨h, hb, hl, hu, ht, hv⟩ :=
    (fcfs k).wait_bounds A.input (A.load_eq.trans_lt hs) hf
  exact ⟨(ENNReal.div_lt_top h hp).ne, fun n => ⟨ENNReal.div_le_div_right (hb n).1 _,
    ENNReal.div_le_div_right (hb n).2 _⟩,
    fun _ _ hle => ENNReal.div_le_div_right (hl hle) _,
    fun _ _ hle => ENNReal.div_le_div_right (hu hle) _,
    ENNReal.Tendsto.mul_const ht (.inr (ENNReal.inv_ne_top.mpr hp)),
    ENNReal.Tendsto.mul_const hv (.inr (ENNReal.inv_ne_top.mpr hp))⟩

end Data
end MeanBounds

section Little
variable {k : ℕ} {X : Type*} [MeasurableSpace X]

/-! ## Little's law from the recorded FCFS schedule

Index zero is the virtual wait of an arriving job. Index i+1 is the
remaining wait of the job i arrivals back. The next exponential gap reduces
each clock by its elapsed time, with a floor at zero. Truncating the initial
clock yields the reverse inequality even when its mean is infinite.
-/

theorem gap_clock {u : ℝ} (hu : 0 ≤ u) :
    (∫⁻ t, ENNReal.ofReal (max (u - size t) 0) +
      ENNReal.ofReal (above 0 (max (u - size t) 0)) ∂gap) = ENNReal.ofReal u := by
  let r := fun t => max (u - size t) 0
  have hm : Measurable r := by unfold r size; fun_prop
  have hn : ∀ t, 0 ≤ r t := fun _ => le_max_right _ _
  have hi : Integrable (fun t => r t + above 0 (r t)) gap :=
    (bounded_int hm hn (c := u) fun t => max_le (sub_le_self _ (size_nn _)) hu).add
      (bounded_int ((above_meas 0).comp hm) (fun _ => above_nn _ _) (fun _ => above_le _ _))
  have he : (∫ t, r t + above 0 (r t) ∂gap) = u := by
    simpa only [excess, sub_zero, max_eq_left hu, max_eq_left (le_max_right _ _ : (0:ℝ) ≤
      max _ 0)] using gap_balance (x := 0) le_rfl u
  calc
    _ = ∫⁻ t, ENNReal.ofReal (r t + above 0 (r t)) ∂gap :=
      lintegral_congr fun t => (ENNReal.ofReal_add (hn t) (above_nn _ _)).symm
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (.of_forall fun _ => add_nonneg (hn _) (above_nn _ _)), he]

namespace FCFS
def clock (i : ℕ) (v : State k) :=
  match i with
  | 0 => (fcfs k).W v
  | i+1 => (v.val.2 i).1

lemma clock_nn (i : ℕ) (v : State k) : 0 ≤ clock i v := by
  cases i with
  | zero => exact (fcfs k).W_nn v
  | succ i => exact v.2.start i

lemma clock_meas (i : ℕ) : Measurable (clock (k := k) i) := by
  cases i with
  | zero => exact (fcfs k).W_meas
  | succ i => exact (job_meas i).fst

lemma clock_next (i : ℕ) (v : State k) (s t : ℝ) :
    clock (i+1) (nextState v (s,t)) = max (clock i v - size t) 0 := by
  cases i <;> rfl

variable (k : ℕ) (D : Input)

def remain (i : ℕ) := ∫⁻ v, ENNReal.ofReal (clock i v) ∂((fcfs k).stationary D)
def waiting (i : ℕ) := ∫⁻ v, ENNReal.ofReal (above 0 (clock (i+1) v)) ∂((fcfs k).stationary D)
def capped (C : ℝ) (i : ℕ) := ∫⁻ v, ENNReal.ofReal (min (clock i v) C) ∂((fcfs k).stationary D)

lemma clock_average (hs : D.load < capacity k) (i : ℕ) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ v, g (clock (i+1) v) ∂((fcfs k).stationary D)) =
      ∫⁻ v, ∫⁻ t, g (max (clock i v - size t) 0) ∂gap ∂((fcfs k).stationary D) := by
  have hm : Measurable (fun v : State k => g (clock (i+1) v)) := hg.comp (clock_meas _)
  conv_lhs => rw [← (fcfs k).stationary_invariant D hs]
  rw [Measure.lintegral_bind ((fcfs k).kernel D).aemeasurable hm.aemeasurable]
  refine lintegral_congr fun v => ?_
  change (∫⁻ w, g (clock (i+1) w) ∂D.marks.map ((fcfs k).update v)) = _
  rw [lintegral_map (f := fun w => g (clock (i+1) w)) hm ((fcfs k).section_meas v)]
  rw [Input.marks, lintegral_prod (fun z => g (clock (i+1) ((fcfs k).update v z))) (hm.comp ((fcfs k).section_meas v)).aemeasurable]
  change (∫⁻ s, ∫⁻ t, g (clock (i+1) (nextState v (s,t))) ∂gap ∂D.G) = _
  simp_rw [clock_next]
  rw [lintegral_const, measure_univ, mul_one]

lemma clock_balance (hs : D.load < capacity k) (i : ℕ) :
    remain k D (i+1) + waiting k D i = remain k D i := by
  rw [remain, waiting, ← lintegral_add_left (clock_meas _).ennreal_ofReal]
  rw [clock_average k D hs i (fun u => ENNReal.ofReal u + ENNReal.ofReal (above 0 u))
    (measurable_id.ennreal_ofReal.add (above_meas 0).ennreal_ofReal)]
  exact lintegral_congr fun v => gap_clock (clock_nn i v)

lemma capped_balance (hs : D.load < capacity k) (C : ℝ) (hC : 0 ≤ C) (i : ℕ) :
    capped k D C i ≤ capped k D C (i+1) + waiting k D i := by
  rw [capped, capped, waiting, ← lintegral_add_left
    ((clock_meas _).min measurable_const).ennreal_ofReal]
  rw [clock_average k D hs i (fun u => ENNReal.ofReal (min u C) + ENNReal.ofReal (above 0 u))
    ((measurable_id.min measurable_const).ennreal_ofReal.add (above_meas 0).ennreal_ofReal)]
  apply lintegral_mono
  intro v
  dsimp only
  rw [← gap_clock (le_min (clock_nn i v) hC)]
  apply lintegral_mono
  intro t
  have h : max (min (clock i v) C - size t) 0 ≤ max (clock i v - size t) 0 :=
    max_le_max (sub_le_sub (min_le_left _ _) le_rfl) le_rfl
  have h' : max (min (clock i v) C - size t) 0 ≤ C :=
    max_le ((sub_le_self _ (size_nn _)).trans (min_le_right _ _)) hC
  exact add_le_add (ENNReal.ofReal_le_ofReal (le_min h h'))
    (ENNReal.ofReal_le_ofReal (above_mono 0 h))

lemma capped_vanish (hs : D.load < capacity k) (C : ℝ) :
    Tendsto (capped k D C) atTop (𝓝 0) := by
  have := (fcfs k).stationary_prob D hs
  have h := tendsto_lintegral_of_dominated_convergence (μ := ((fcfs k).stationary D))
    (F := fun i v => ENNReal.ofReal (min (clock i v) C)) (f := fun _ => 0)
    (fun _ => ENNReal.ofReal C)
    (fun _ => ((clock_meas _).min measurable_const).ennreal_ofReal)
    (fun _ => .of_forall fun _ => ENNReal.ofReal_le_ofReal (min_le_right _ _))
    (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_ne_top)
    (.of_forall fun v => by
      apply tendsto_const_nhds.congr'
      obtain ⟨n, hn, _⟩ := v.2.cover
      filter_upwards [eventually_ge_atTop (n+1)] with i hi
      cases i with
      | zero => omega
      | succ i => simp [clock, hn i (by omega)])
  simpa only [lintegral_zero] using! h

end FCFS
end Little

section Population
variable {k : ℕ} {X : Type*} [MeasurableSpace X]

namespace FCFS
variable (k : ℕ) (D : Input)


lemma wait_partial (hs : D.load < capacity k) (n : ℕ) :
    remain k D n + ∑ i ∈ Finset.range n, waiting k D i = remain k D 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_comm (∑ i ∈ Finset.range n, _), ← add_assoc,
      clock_balance k D hs n, ih]

lemma capped_partial (hs : D.load < capacity k) (C : ℝ) (hC : 0 ≤ C) (n : ℕ) :
    capped k D C 0 ≤ capped k D C n + ∑ i ∈ Finset.range n, waiting k D i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_comm (∑ i ∈ Finset.range n, _), ← add_assoc]
    exact ih.trans (add_le_add (capped_balance k D hs C hC n) le_rfl)

lemma wait_sum (hs : D.load < capacity k) :
    ∑' i, waiting k D i = remain k D 0 := by
  apply le_antisymm
  · rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun n => ?_
    exact (le_add_self).trans (wait_partial k D hs n).le
  · have hc (C : ℝ) (hC : 0 ≤ C) : capped k D C 0 ≤ ∑' i, waiting k D i := by
      have h := (capped_vanish k D hs C).add (ENNReal.tendsto_nat_tsum (waiting k D))
      rw [zero_add] at h
      exact ge_of_tendsto h (.of_forall (capped_partial k D hs C hC))
    let g := fun n : ℕ => fun v : State k => ENNReal.ofReal (min (clock 0 v) n)
    have he (v : State k) : ENNReal.ofReal (clock 0 v) = ⨆ n, g n v := by
      obtain ⟨N, hN⟩ := exists_nat_gt (clock 0 v)
      apply le_antisymm
      · apply le_iSup_of_le N
        dsimp only [g]; rw [min_eq_left hN.le]
      · exact iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)
    unfold remain
    simp_rw [he]
    rw [lintegral_iSup (f := g) (fun n => ((clock_meas _).min measurable_const).ennreal_ofReal)
      (fun i j h v => ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr h)))]
    exact iSup_le fun n => hc n (Nat.cast_nonneg n)

/-- Little's law in scaled units, valid also for infinite means. -/
theorem mean_queue (hs : D.load < capacity k) :
    (∫⁻ v, queueLength v ∂((fcfs k).stationary D)) = (fcfs k).meanWait ((fcfs k).stationary D) := by
  unfold queueLength
  rw [lintegral_tsum (f := fun i (v : State k) => ENNReal.ofReal (above 0 (v.val.2 i).1))
    (fun i => ((above_meas 0).comp (job_meas i).fst).ennreal_ofReal.aemeasurable)]
  exact wait_sum k D hs

theorem mean_population (hs : D.load < capacity k) :
    (∫⁻ v, population v ∂((fcfs k).stationary D)) = ENNReal.ofReal D.load + (fcfs k).meanWait ((fcfs k).stationary D) := by
  have := (fcfs k).stationary_prob D hs
  simp_rw [fun v : State k => (counts v).1]
  rw [lintegral_add_right _ queueLength_meas, mean_queue k D hs,
    ← ofReal_integral_eq_lintegral_ofReal ((fcfs k).B_int 0 _)
      (.of_forall ((fcfs k).B_nn 0)), (fcfs k).stationary_busy D hs]

end FCFS

namespace Data
variable (A : Data)
theorem mean_response (k : ℕ) (hs : A.offered < capacity k) :
    (∫⁻ p, ENNReal.ofReal (response A p) ∂((fcfs k).stationary A.input).prod A.G) =
      A.expectedWait ((fcfs k).stationary A.input) + ENNReal.ofReal (∫ s, s ∂A.G) := by
  have := (general_MGk k A hs).1.probability
  have hw (v : State k) : 0 ≤ wait A v :=
    div_nonneg ((fcfs k).W_nn v) A.positive.le
  have he (v : State k) : (∫⁻ s, ENNReal.ofReal (response A (v,s)) ∂A.G) =
      ENNReal.ofReal (wait A v) + ENNReal.ofReal (∫ s, s ∂A.G) := by
    unfold response
    simp_rw [ENNReal.ofReal_add (hw v) (size_nn _)]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      ofReal_integral_eq_lintegral_ofReal A.integrable A.nonnegative]
    congr 1
    exact lintegral_congr_ae (A.nonnegative.mono fun s hs =>
      congrArg ENNReal.ofReal (max_eq_left hs))
  rw [lintegral_prod _ (response_meas A).ennreal_ofReal.aemeasurable]
  simp_rw [he]
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  rfl

theorem little (k : ℕ) (hs : A.offered < capacity k) :
    let π := (fcfs k).stationary A.input
    (∫⁻ v, queueLength v ∂π) = ENNReal.ofReal A.rate * A.expectedWait π ∧
    (∫⁻ v, population v ∂π) =
      ENNReal.ofReal A.rate * ∫⁻ p, ENNReal.ofReal (response A p) ∂π.prod A.G := by
  dsimp only
  have h := A.load_eq.trans_lt hs
  have hp := (ENNReal.ofReal_pos.mpr A.positive).ne'
  rw [FCFS.mean_queue k A.input h, FCFS.mean_population k A.input h, A.mean_response k hs,
    A.expectedWait_eq, mul_add, ENNReal.mul_div_cancel hp ENNReal.ofReal_ne_top,
    A.load_eq, offered, ENNReal.ofReal_mul A.positive.le]
  exact ⟨rfl,add_comm _ _⟩

end Data
end Population

end MGkQueue
end

open MGkQueue

/-- General FCFS M/G/K queue. Here K is the actual number of servers.
All estimates use the empty-start finite histories and the input law.
The time-occupation identity uses a clock scaled by the arrival rate.
Waiting times and response times in the remaining conclusions use the
original clock. No second-moment hypothesis is needed until the last clause. -/
theorem MGkQueue.stationary_law (K : ℕ) (hK : 0 < K) (A : MGkQueue.Data)
    (hs : A.rate * (∫ s, s ∂A.G) < (K : ℝ)) :
    let M := fcfs (K-1)
    let D := A.input
    let π := M.stationary D
    Certificate M D ∧
    (∀ v, M.kernel D v = (A.G.prod (expMeasure A.rate)).map
      (fun z => nextState v (A.rate * z.1, A.rate * z.2))) ∧
    (∫ v, M.B 0 v ∂π) = A.offered ∧
    (∀ g : State (K-1) → ℝ≥0∞, Measurable g →
      (∫⁻ v, ∫⁻ s, ∫⁻ T, ∫⁻ t in Icc (0:ℝ) T, g (M.update v (s,t))
        ∂volume ∂gap ∂D.G ∂π) = ∫⁻ v, g v ∂π) ∧
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ n, M.R D n < ε ∧ ∀ H : Set (State (K-1)),
      M.nu D n H ≤ π H ∧ π H ≤ M.nu D n H + ε) ∧
    (∀ n t, let H : Set (State (K-1) × ℝ) := {p | t < response A p}
      (M.nu D n).prod A.G H ≤ π.prod A.G H ∧ π.prod A.G H ≤ (M.nu D n).prod A.G H + M.R D n) ∧
    (∫⁻ v, queueLength v ∂π) = ENNReal.ofReal A.rate * A.expectedWait π ∧
    (∫⁻ v, population v ∂π) =
      ENNReal.ofReal A.rate * ∫⁻ p, ENNReal.ofReal (response A p) ∂π.prod A.G ∧
    (∫⁻ p, ENNReal.ofReal (response A p) ∂π.prod A.G) =
      A.expectedWait π + ENNReal.ofReal (∫ s, s ∂A.G) ∧
    (Integrable (fun s => s^2) A.G →
      A.expectedWait π ≠ ⊤ ∧ (∀ n, A.lower (K-1) n ≤ A.expectedWait π ∧
        A.expectedWait π ≤ A.upper (K-1) n) ∧
      Monotone (A.lower (K-1)) ∧ Antitone (A.upper (K-1)) ∧
      Tendsto (A.lower (K-1)) atTop (𝓝 (A.expectedWait π)) ∧
      Tendsto (A.upper (K-1)) atTop (𝓝 (A.expectedWait π))) := by
  have hc : A.offered < capacity (K-1) := by
    unfold capacity
    rw [Nat.sub_add_cancel hK]
    exact hs
  have h := A.load_eq.trans_lt hc
  obtain ⟨cert, transitions⟩ := general_MGk (K-1) A hc
  obtain ⟨queue, total⟩ := A.little (K-1) hc
  exact ⟨cert, transitions, ((fcfs (K-1)).stationary_busy A.input h).trans A.load_eq,
    fun _ hg => (fcfs (K-1)).time_occupation A.input h hg,
    fun _ he => stopping (K-1) A hc he, response_bound (K-1) A hc, queue, total,
    A.mean_response (K-1) hc, A.mean_wait (K-1) hc⟩
