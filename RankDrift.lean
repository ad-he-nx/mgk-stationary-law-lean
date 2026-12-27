module

public import MGkQueue

@[expose] public section

/-!
# Ranked excess work for the M/G/k queue

Indices start at zero. A prefix ending at rank `i` contains `i.val + 1`
workloads. All ranks strictly beyond the vector have tail probability one.
The balance at stationarity will follow from finite-step drift without an
integrability assumption on stationary unfinished work.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue

section Insertion
variable {k : ℕ}

/-- After insertion, this is the one new entry among the first `i.val+1`. -/
def replacement (v : Work k) (s : ℝ) (i : Fin (k+1)) : ℝ :=
  if h : i.val + 1 < k+1 then min (v.val 0 + size s) (v.val ⟨i.val+1,h⟩)
  else v.val 0 + size s

lemma ranked_post_ge (v : Work k) (s : ℝ) : v.val ≤ ranked (post v s) := by
  have h : v.val ≤ post v s := by
    intro i
    unfold post
    split <;> simp [size_nn]
  have hh := ranked_mono h
  have he : ranked v.val = v.val := by
    unfold ranked
    rw [Tuple.sort_eq_refl_iff_monotone.mpr v.2.1]
    rfl
  rwa [he] at hh

lemma ranked_post_le_next (v : Work k) (s : ℝ) (i : Fin (k+1))
    (h : i.val + 1 < k+1) :
    ranked (post v s) i ≤ v.val ⟨i.val+1,h⟩ := by
  rw [rank_test]
  let f : Fin (i.val+1) → {j // post v s j ≤ v.val ⟨i.val+1,h⟩} :=
    fun j => ⟨⟨j.val+1, by omega⟩, by
      have hn : (⟨j.val+1, by omega⟩ : Fin (k+1)) ≠ 0 := by simp
      simp only [post, if_neg hn, add_zero]
      exact v.2.1 (show j.val+1 ≤ i.val+1 by omega)⟩
  have hi : Function.Injective f := by
    intro a b hab
    have hh := congrArg (fun z => z.val.val) hab
    change a.val+1 = b.val+1 at hh
    exact Fin.ext (Nat.succ.inj hh)
  have hc := Fintype.card_le_of_injective f hi
  rwa [Fintype.card_fin] at hc

/-- Sorting and drainage commute, also when several drained coordinates tie. -/
lemma kw_rank_coord (v : Work k) (s t : ℝ) (i : Fin (k+1)) :
    (kw v (s,t)).val i = max (ranked (post v s) i - size t) 0 := by
  let d : ℝ → ℝ := fun u => max (u-size t) 0
  have hd : Monotone d := fun _ _ h => max_le_max (sub_le_sub h le_rfl) le_rfl
  have hm : Monotone ((d ∘ post v s) ∘ Tuple.sort (post v s)) :=
    hd.comp (Tuple.monotone_sort (post v s))
  exact congrFun (Tuple.comp_sort_eq_comp_iff_monotone.mpr hm).symm i

/-- Exact insertion identity for every reward on the smallest coordinates.
Clip the argument of the reward at the next workload. All terms outside
the prefix then cancel. This handles atoms and arbitrary ties. -/
theorem ranked_post_prefix (v : Work k) (s : ℝ) (i : Fin (k+1)) (f : ℝ → ℝ) :
    (∑ j ∈ Finset.Iic i, f (ranked (post v s) j)) =
      (∑ j ∈ Finset.Iic i, f (v.val j)) + (f (replacement v s i) - f (v.val 0)) := by
  let clip (u : ℝ) := if h : i.val+1 < k+1 then min u (v.val ⟨i.val+1,h⟩) else u
  have hin (j : Fin (k+1)) (hj : j ≤ i) :
      clip (ranked (post v s) j) = ranked (post v s) j ∧ clip (v.val j) = v.val j := by
    unfold clip
    split
    · rename_i h
      have ht := ((Tuple.monotone_sort (post v s)) hj).trans (ranked_post_le_next v s i h)
      exact ⟨min_eq_left ht, min_eq_left ((ranked_post_ge v s j).trans ht)⟩
    · exact ⟨rfl,rfl⟩
  have hout (j : Fin (k+1)) (hj : i < j) :
      clip (ranked (post v s) j) = clip (v.val j) := by
    have h : i.val+1 < k+1 := lt_of_le_of_lt (show i.val+1 ≤ j.val from hj) j.isLt
    have hle : v.val ⟨i.val+1,h⟩ ≤ v.val j := v.2.1 (show i.val+1 ≤ j.val from hj)
    unfold clip
    rw [dif_pos h, dif_pos h, min_eq_right hle, min_eq_right (hle.trans (ranked_post_ge v s j))]
  let g : ℝ → ℝ := f ∘ clip
  have hfull : (∑ j, g (ranked (post v s) j)) = ∑ j, g (post v s j) :=
    Equiv.sum_comp (Tuple.sort (post v s)) (g ∘ post v s)
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  calc
    _ = ∑ j ∈ Finset.Iic i, (g (ranked (post v s) j) - g (v.val j)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨hr,hv⟩ := hin j (Finset.mem_Iic.mp hj)
      simp only [g, Function.comp_apply, hr, hv]
    _ = ∑ j, (g (ranked (post v s) j) - g (v.val j)) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have he := hout j (lt_of_not_ge (mt Finset.mem_Iic.mpr hj))
      simp only [g, Function.comp_apply, he, sub_self]
    _ = g (v.val 0 + size s) - g (v.val 0) := by
      rw [Finset.sum_sub_distrib, hfull, Fin.sum_univ_succ,
        Fin.sum_univ_succ (fun j => g (v.val j))]
      simp only [post, if_true, Fin.succ_ne_zero, if_false, add_zero]
      ring
    _ = _ := by
      have hv := (hin 0 (Fin.zero_le _)).2
      change f (replacement v s i) - f (clip (v.val 0)) = _
      rw [hv]

end Insertion

lemma Input.rank_tail_nn (D : Input) (x : ℝ) : 0 ≤ D.tail x :=
  integral_nonneg fun _ => excess_nn _ _

namespace Model
variable {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X) (D : Input)

/-- The extra sentinel is part of the notation, not an additional server. -/
def rankInd (a : ℕ) (x : ℝ) (v : X) :=
  if ha : a < k+1 then above x ((M.work v).val ⟨a,ha⟩) else 1

/-- Zero-based tail probability, so rank zero is the scaled waiting time. -/
def rankAt (μ : Measure X) (a : ℕ) (x : ℝ) := ∫ v, M.rankInd a x v ∂μ

lemma rankInd_fin (i : Fin (k+1)) (x : ℝ) (v : X) :
    M.rankInd i.val x v = above x ((M.work v).val i) := by
  simp only [rankInd, dif_pos i.isLt]

lemma rankInd_zero (x : ℝ) (v : X) : M.rankInd 0 x v = above x (M.W v) :=
  M.rankInd_fin 0 x v

lemma rankInd_meas (a : ℕ) (x : ℝ) : Measurable (M.rankInd a x) := by
  unfold rankInd
  by_cases ha : a < k+1
  · simp only [dif_pos ha]
    exact (above_meas x).comp (M.coord_meas _)
  · simp only [dif_neg ha]
    exact measurable_const

lemma rankInd_nn (a : ℕ) (x : ℝ) (v : X) : 0 ≤ M.rankInd a x v := by
  unfold rankInd
  split
  · exact above_nn _ _
  · exact zero_le_one

lemma rankInd_le (a : ℕ) (x : ℝ) (v : X) : M.rankInd a x v ≤ 1 := by
  unfold rankInd
  split
  · exact above_le _ _
  · exact le_rfl

lemma rankInd_int (μ : Measure X) [IsFiniteMeasure μ] (a : ℕ) (x : ℝ) :
    Integrable (M.rankInd a x) μ :=
  bounded_int (M.rankInd_meas _ _) (M.rankInd_nn _ _) (M.rankInd_le _ _)

lemma rankAt_end (μ : Measure X) [IsProbabilityMeasure μ] (x : ℝ) :
    M.rankAt μ (k+1) x = 1 := by simp [rankAt, rankInd]

lemma rankAt_nn (μ : Measure X) (a : ℕ) (x : ℝ) : 0 ≤ M.rankAt μ a x :=
  integral_nonneg (M.rankInd_nn _ _)

lemma rankAt_le (μ : Measure X) [IsProbabilityMeasure μ] (a : ℕ) (x : ℝ) :
    M.rankAt μ a x ≤ 1 := by
  simpa only [avg_const] using! integral_mono (M.rankInd_int μ a x)
    (integrable_const _) (M.rankInd_le a x)

lemma rankAt_mono (μ : Measure X) [IsFiniteMeasure μ] {a b : ℕ} (h : a ≤ b) (x : ℝ) :
    M.rankAt μ a x ≤ M.rankAt μ b x := by
  apply integral_mono (M.rankInd_int _ _ _) (M.rankInd_int _ _ _)
  intro v
  by_cases hb : b < k+1
  · rw [rankInd, rankInd, dif_pos hb, dif_pos (h.trans_lt hb)]
    exact above_mono x ((M.work v).2.1 (show a ≤ b from h))
  · simpa only [rankInd, dif_neg hb] using! M.rankInd_le a x v

lemma rankAt_anti (μ : Measure X) [IsFiniteMeasure μ] (a : ℕ) : Antitone (M.rankAt μ a) := by
  intro x y h
  apply integral_mono (M.rankInd_int _ _ _) (M.rankInd_int _ _ _)
  intro v
  unfold rankInd
  split
  · rename_i ha
    by_cases hy : y < (M.work v).val ⟨a,ha⟩
    · simp [above, hy, h.trans_lt hy]
    · rw [above, if_neg hy]
      exact above_nn _ _
  · exact le_rfl

section Prefix
variable (i : Fin (k+1))

def rankF (x : ℝ) (v : X) := ∑ j ∈ Finset.Iic i, excess x ((M.work v).val j)
def rankB (x : ℝ) (v : X) := ∑ j ∈ Finset.Iic i, above x ((M.work v).val j)

def rankGain (x : ℝ) (v : X) (s : ℝ) :=
  excess x (replacement (M.work v) s i) - excess x (M.W v)

def rankNew (x : ℝ) (v : X) := ∫ s, M.rankGain i x v s ∂D.G

lemma rankF_meas (x : ℝ) : Measurable (M.rankF i x) :=
  Finset.measurable_sum _ fun j _ => (excess_meas x).comp (M.coord_meas j)
lemma rankB_meas (x : ℝ) : Measurable (M.rankB i x) :=
  Finset.measurable_sum _ fun j _ => (above_meas x).comp (M.coord_meas j)
lemma rankF_nn (x : ℝ) (v : X) : 0 ≤ M.rankF i x v :=
  Finset.sum_nonneg fun _ _ => excess_nn _ _
lemma rankB_nn (x : ℝ) (v : X) : 0 ≤ M.rankB i x v :=
  Finset.sum_nonneg fun _ _ => above_nn _ _
lemma rankF_le (x : ℝ) (v : X) : M.rankF i x v ≤ M.F x v :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => excess_nn _ _
lemma rankB_le (x : ℝ) (v : X) : M.rankB i x v ≤ capacity k :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => above_nn _ _)).trans (M.B_le x v)
lemma rankF_mono (x : ℝ) (v u : X) (h : M.work v ≤ M.work u) : M.rankF i x v ≤ M.rankF i x u :=
  Finset.sum_le_sum fun j _ => excess_mono x (h j)
lemma rankB_mono (x : ℝ) (v u : X) (h : M.work v ≤ M.work u) : M.rankB i x v ≤ M.rankB i x u :=
  Finset.sum_le_sum fun j _ => above_mono x (h j)
lemma rankF_int {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : Integrable (M.rankF i x) (M.law D n) := by
  refine (M.F_int D hx n).mono' (M.rankF_meas i x).aestronglyMeasurable (.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (M.rankF_nn _ _ _)]
  exact M.rankF_le _ _ _
lemma rankB_int (x : ℝ) (μ : Measure X) [IsFiniteMeasure μ] : Integrable (M.rankB i x) μ :=
  bounded_int (M.rankB_meas i x) (M.rankB_nn i x) (M.rankB_le i x)

lemma rankGain_nn (x : ℝ) (v : X) (s : ℝ) : 0 ≤ M.rankGain i x v s := by
  apply sub_nonneg.mpr (excess_mono x _)
  unfold replacement W
  split
  · exact le_min (le_add_of_nonneg_right (size_nn _)) (least_le _ _)
  · exact le_add_of_nonneg_right (size_nn _)

lemma rankGain_le (x : ℝ) (v : X) (s : ℝ) : M.rankGain i x v s ≤ size s := by
  apply le_trans _ (gain_le x (M.W v) s)
  refine sub_le_sub (excess_mono x ?_) le_rfl
  unfold replacement W
  split
  · exact min_le_left _ _
  · exact le_rfl

lemma rankGain_meas (x : ℝ) :
    Measurable (fun z : X × ℝ => M.rankGain i x z.1 z.2) := by
  have hm (j : Fin (k+1)) : Measurable (fun z : X × ℝ => (M.work z.1).val j) :=
    (M.coord_meas j).comp measurable_fst
  have hs : Measurable (fun z : X × ℝ => size z.2) := by unfold size; fun_prop
  unfold rankGain replacement W
  by_cases h : i.val + 1 < k+1
  · simp only [dif_pos h]
    exact ((excess_meas x).comp (((hm 0).add hs).min (hm _))).sub ((excess_meas x).comp (hm 0))
  · simp only [dif_neg h]
    exact ((excess_meas x).comp ((hm 0).add hs)).sub ((excess_meas x).comp (hm 0))

lemma rankGain_int (x : ℝ) (v : X) : Integrable (M.rankGain i x v) D.G := by
  have hm : Measurable (M.rankGain i x v) :=
    (M.rankGain_meas i x).comp (measurable_const.prodMk measurable_id)
  refine D.finiteMean.mono' hm.aestronglyMeasurable (.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (M.rankGain_nn _ _ _ _)]
  exact M.rankGain_le _ _ _ _

lemma rankNew_meas (x : ℝ) : Measurable (M.rankNew D i x) :=
  (StronglyMeasurable.integral_prod_right' (ν := D.G)
    (M.rankGain_meas i x).stronglyMeasurable).measurable
lemma rankNew_nn (x : ℝ) (v : X) : 0 ≤ M.rankNew D i x v :=
  integral_nonneg (M.rankGain_nn _ _ _)
lemma rankNew_le (x : ℝ) (v : X) : M.rankNew D i x v ≤ D.load :=
  integral_mono (M.rankGain_int D i x v) D.finiteMean (M.rankGain_le _ _ _)
lemma rankNew_int (x : ℝ) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable (M.rankNew D i x) μ :=
  bounded_int (M.rankNew_meas D i x) (M.rankNew_nn D i x) (M.rankNew_le D i x)

lemma rankB_eq (x : ℝ) (μ : Measure X) [IsFiniteMeasure μ] :
    (∫ v, M.rankB i x v ∂μ) = ∑ j ∈ Finset.Iic i, M.rankAt μ j.val x := by
  unfold rankAt rankB
  simp_rw [← M.rankInd_fin]
  exact integral_finsetSum _ (fun j _ => M.rankInd_int μ j.val x)

lemma rankB_lower (x : ℝ) (μ : Measure X) [IsFiniteMeasure μ] :
    (i.val+1 : ℝ) * M.rankAt μ 0 x ≤ ∫ v, M.rankB i x v ∂μ := by
  rw [M.rankB_eq]
  have h := Finset.sum_le_sum (s := Finset.Iic i)
    (fun j _ => M.rankAt_mono μ (Nat.zero_le j.val) x)
  simpa only [Finset.sum_const, nsmul_eq_mul, Fin.card_Iic, Nat.cast_add, Nat.cast_one] using! h

lemma rankB_upper (x : ℝ) (μ : Measure X) [IsFiniteMeasure μ] :
    (∫ v, M.rankB i x v ∂μ) ≤ (i.val+1 : ℝ) * M.rankAt μ i.val x := by
  rw [M.rankB_eq]
  have h := Finset.sum_le_sum (s := Finset.Iic i)
    (fun j hj => M.rankAt_mono μ (show j.val ≤ i.val from (show j ≤ i from Finset.mem_Iic.mp hj)) x)
  simpa only [Finset.sum_const, nsmul_eq_mul, Fin.card_Iic, Nat.cast_add, Nat.cast_one] using! h

lemma rankB_one (x : ℝ) (μ : Measure X) [IsFiniteMeasure μ] :
    M.rankAt μ i.val x ≤ ∫ v, M.rankB i x v ∂μ := by
  rw [M.rankB_eq]
  exact Finset.single_le_sum (f := fun j : Fin (k+1) => M.rankAt μ j.val x) (fun j _ => M.rankAt_nn μ j.val x) (Finset.mem_Iic.mpr le_rfl)

lemma rank_step_int {x : ℝ} (hx : 0 ≤ x) (v : X) :
    Integrable (fun z => M.rankF i x (M.update v z) + M.rankB i x (M.update v z)) D.marks := by
  refine (((integrable_const (M.F x v)).add (D.finiteMean.comp_fst gap)).add
    (integrable_const (capacity k))).mono' ?_ (.of_forall fun z => ?_)
  · exact (((M.rankF_meas i x).add (M.rankB_meas i x)).comp
      (M.section_meas v)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (M.rankF_nn _ _ _) (M.rankB_nn _ _ _))]
    exact add_le_add ((M.rankF_le _ _ _).trans (M.step_bound hx v _)) (M.rankB_le _ _ _)

lemma rank_step_gap {x : ℝ} (hx : 0 ≤ x) (v : X) (s : ℝ) :
    (∫ t, M.rankF i x (M.update v (s,t)) + M.rankB i x (M.update v (s,t)) ∂gap) =
      M.rankF i x v + M.rankGain i x v s := by
  simp only [rankF, rankB, M.project, kw_rank_coord]
  simp_rw [← Finset.sum_add_distrib]
  rw [integral_finsetSum]
  · simp_rw [gap_balance hx]
    exact ranked_post_prefix (M.work v) s i (excess x)
  · intro j _
    let u := ranked (post (M.work v) s) j
    have hu : 0 ≤ u := ((M.work v).2.2 _).trans (ranked_post_ge _ _ _)
    have hm : Measurable (fun t => max (u - size t) 0) := by unfold size; fun_prop
    refine bounded_int (((excess_meas x).comp hm).add ((above_meas x).comp hm))
      (fun _ => add_nonneg (excess_nn _ _) (above_nn _ _)) (c := u+1) fun t => ?_
    exact add_le_add ((excess_le hx (le_max_right _ _)).trans
      (max_le (sub_le_self _ (size_nn _)) hu)) (above_le _ _)

/-- Finite-history identity before any limit or moment assumptions. -/
theorem rank_drift {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (∫ v, M.rankF i x v ∂M.law D (n+1)) + (∫ v, M.rankB i x v ∂M.law D (n+1)) =
      (∫ v, M.rankF i x v ∂M.law D n) + ∫ v, M.rankNew D i x v ∂M.law D n := by
  rw [← integral_add (M.rankF_int D i hx _) (M.rankB_int i x _),
    M.expect_step D n (f := fun v => M.rankF i x v + M.rankB i x v) ((M.rankF_meas i x).add (M.rankB_meas i x))
      ((M.rankF_int D i hx _).add (M.rankB_int i x _)),
    ← integral_add (M.rankF_int D i hx _) (M.rankNew_int D i x _)]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only [Input.marks]
  rw [integral_prod _ (M.rank_step_int D i hx v)]
  simp_rw [M.rank_step_gap i hx, integral_add (integrable_const _) (M.rankGain_int D i x v),
    avg_const]
  rfl

lemma rank_loss_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (∫ v, M.rankB i x v ∂M.law D n) ≤ ∫ v, M.rankNew D i x v ∂M.law D n := by
  have h₁ := M.order_real D n (M.rankF_meas i x) (M.rankF_nn i x)
    (M.rankF_mono i x) (M.rankF_int D i hx)
  have h₂ := M.order_real D n (M.rankB_meas i x) (M.rankB_nn i x)
    (M.rankB_mono i x) (fun _ => M.rankB_int i x _)
  linarith only [M.rank_drift D i hx n, h₁, h₂]

/-- Every prefix drift is squeezed by the drift of total workload, since
the complement and the workload below level x are also increasing rewards. -/
lemma rank_drift_control {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (∫ v, M.rankNew D i x v ∂M.law D n) - (∫ v, M.rankB i x v ∂M.law D (n+1)) ≤
      D.load - M.b D 0 (n+1) := by
  have he (v : X) : M.F x v - M.rankF i x v =
      ∑ j ∈ (Finset.Iic i)ᶜ, excess x ((M.work v).val j) :=
    sub_eq_iff_eq_add.mpr (Finset.sum_compl_add_sum _ _).symm
  have h := M.order_real D n (f := fun v => M.F x v - M.rankF i x v) ((M.F_meas x).sub (M.rankF_meas i x))
    (by intro v; rw [he]; exact Finset.sum_nonneg fun _ _ => excess_nn _ _)
    (by intro v w hvw; rw [he, he]; exact Finset.sum_le_sum fun j _ => excess_mono x (hvw j))
    (fun m => (M.F_int D hx m).sub (M.rankF_int D i hx m))
  rw [integral_sub (M.F_int D hx _) (M.rankF_int D i hx _),
      integral_sub (M.F_int D hx _) (M.rankF_int D i hx _)] at h
  have hcap := M.cap_up D hx n
  have hbal := M.balance D n
  unfold f at hcap hbal
  linarith only [h, hcap, hbal, M.rank_drift D i hx n]

/-- Stationary balance uses no stationary first moment. -/
theorem rank_balance [MeasurableSingletonClass X] (hs : D.load < capacity k)
    {x : ℝ} (hx : 0 ≤ x) :
    (∫ v, M.rankB i x v ∂M.stationary D) = ∫ v, M.rankNew D i x v ∂M.stationary D := by
  have h₁ := M.bounded_limit D hs (M.rankB_meas i x) (M.rankB_nn i x) (M.rankB_le i x)
  have h₂ := M.bounded_limit D hs (M.rankNew_meas D i x) (M.rankNew_nn D i x) (M.rankNew_le D i x)
  have h₃ : Tendsto (fun n => M.b D 0 (n+1)) atTop (𝓝 D.load) :=
    (M.busy_limit D hs).comp (tendsto_add_atTop_nat 1)
  apply le_antisymm (le_of_tendsto_of_tendsto' h₁ h₂ (M.rank_loss_le D i hx))
  have h₄ := le_of_tendsto_of_tendsto'
    (h₂.sub (h₁.comp (tendsto_add_atTop_nat 1))) ((tendsto_const_nhds (x := D.load)).sub h₃)
    (M.rank_drift_control D i hx)
  linarith only [h₄]

end Prefix
end Model
end MGkQueue
