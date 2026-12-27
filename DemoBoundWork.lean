module

public import RankDrift
public import Evaluation

@[expose] public section

/-!
# Deterministic service at two servers

The spread stays below the common job size. Thus the sorted post-arrival
coordinates have a deterministic order, including when both are equal.
The stationary balance at the lowest rank equates the mean spread with
the delay probability. This reduces the first-moment identity to a
linear relation between the two quantities in the example.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace MGkQueue.DemoBound

variable {X : Type*} [MeasurableSpace X] (M : Model 1 X) (D : Input)

/-- A deterministic service law in mean interarrival time units. -/
structure Constant (D : Input) (s : ℝ) : Prop where
  service : D.G = Measure.dirac s
  nonnegative : 0 ≤ s
  subcritical : s < 2

def ordered (s : ℝ) (v : Work 1) : Prop := v.val 1 ≤ v.val 0 + s

variable {s : ℝ}

lemma sorted_pair (hs : 0 ≤ s) (v : Work 1) (hv : ordered s v) :
    ranked (post v s) 0 = v.val 1 ∧ ranked (post v s) 1 = v.val 0 + s := by
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hp : (post v s ∘ σ) 0 = v.val 1 := by simp [σ, post]
  have hq : (post v s ∘ σ) 1 = v.val 0 + s := by simp [σ, post, size, max_eq_left hs]
  have hm : Monotone (post v s ∘ σ) := by
    intro i j hij
    rcases hij.eq_or_lt with he|hl
    · exact le_of_eq (congrArg _ he)
    · have h₀ : i = 0 := Fin.ext (by omega)
      have h₁ : j = 1 := Fin.ext (by omega)
      rw [h₀,h₁,hp,hq]
      exact hv
  unfold ranked
  rw [← Tuple.comp_sort_eq_comp_iff_monotone.mpr hm]
  exact ⟨hp,hq⟩

lemma update_pair (hs : 0 ≤ s) (v : Work 1) (hv : ordered s v) (t : ℝ) :
    (kw v (s,t)).val 0 = max (v.val 1 - size t) 0 ∧
    (kw v (s,t)).val 1 = max (v.val 0 + s - size t) 0 := by
  rw [kw_rank_coord, kw_rank_coord, (sorted_pair hs v hv).1, (sorted_pair hs v hv).2]
  exact ⟨rfl,rfl⟩

lemma ordered_step (hs : 0 ≤ s) (v : Work 1) (hv : ordered s v) (t : ℝ) : ordered s (kw v (s,t)) := by
  rw [ordered, (update_pair hs v hv t).1, (update_pair hs v hv t).2]
  exact max_le (by linarith only [least_le v 1, le_max_left (v.val 1 - size t) 0])
    (add_nonneg (le_max_right _ _) hs)

variable (hD : Constant D s)
include hD

lemma load_eq : D.load = s := by norm_num [Input.load, hD.service, size,max_eq_left hD.nonnegative]

lemma stable : D.load < capacity 1 := by rw [load_eq D hD]; simpa [capacity] using! hD.subcritical

lemma halfSecond : D.halfSecond = ENNReal.ofReal (s^2/2) := by
  norm_num [Input.halfSecond,hD.service,size,max_eq_left hD.nonnegative]

lemma ordered_law (n : ℕ) : ∀ᵐ v ∂M.law D n, ordered s (M.work v) := by
  have hm : MeasurableSet {v | ordered s (M.work v)} :=
    measurableSet_le (M.coord_meas 1) ((M.coord_meas 0).add measurable_const)
  induction n with
  | zero =>
    rw [Model.law, ae_dirac_iff hm, (M.reset _).mpr rfl]
    simpa [ordered,idle] using! hD.nonnegative
  | succ n ih =>
    rw [M.law_step, ae_map_iff M.step.aemeasurable hm]
    refine (Measure.ae_prod_iff_ae_ae (M.step hm)).mpr ?_
    filter_upwards [ih] with v hv
    rw [Input.marks, hD.service, Measure.dirac_prod]
    refine (ae_map_iff (measurable_const.prodMk measurable_id).aemeasurable
      (M.section_meas v hm)).mpr ?_
    exact .of_forall fun t => by
      change ordered s (M.work (M.update v (s,t)))
      rw [M.project]
      exact ordered_step hD.nonnegative (M.work v) hv t

variable [MeasurableSingletonClass X]

theorem ordered_stationary : ∀ᵐ v ∂M.stationary D, ordered s (M.work v) := by
  rw [ae_iff]
  exact tendsto_nhds_unique (M.law_limit D (stable D hD) _)
    (tendsto_const_nhds.congr (fun n => (ae_iff.mp (ordered_law M D hD n)).symm))

omit [MeasurableSingletonClass X] in
lemma spread_gain (v : X) (hv : ordered s (M.work v)) :
    M.rankNew D 0 0 v = M.spread v := by
  have hr : replacement (M.work v) s 0 = (M.work v).val 1 := by
    change min ((M.work v).val 0 + size s) ((M.work v).val 1) = _
    rw [size, max_eq_left hD.nonnegative, min_eq_right hv]
  rw [Model.rankNew, hD.service, integral_dirac, Model.rankGain, hr,
    Model.spread, Fin.sum_univ_two, Model.W, sub_self, zero_add]
  simp only [excess, sub_zero, max_eq_left ((M.work v).property.2 _)]

theorem spread_eq :
    M.meanSpread (M.stationary D) = ENNReal.ofReal (M.waitTail (M.stationary D) 0) := by
  letI := M.stationary_prob D (stable D hD)
  have he : M.waitTail (M.stationary D) 0 =
      ∫ v, M.rankNew D 0 0 v ∂M.stationary D := by
    rw [← M.rank_balance D 0 (stable D hD) le_rfl]
    have h₀ : Finset.Iic (0 : Fin 2) = {0} := Finset.Iic_bot
    simp only [Model.rankB, h₀, Finset.sum_singleton, Model.waitTail, Model.W]
  rw [he, ofReal_integral_eq_lintegral_ofReal (M.rankNew_int D 0 0 _)
    (.of_forall (M.rankNew_nn D 0 0))]
  exact lintegral_congr_ae ((ordered_stationary M D hD).mono fun v hv =>
    congrArg ENNReal.ofReal (spread_gain M D hD v hv).symm)

theorem mean_eq :
    M.meanWait (M.stationary D) =
      ENNReal.ofReal ((s^2/2 - M.waitTail (M.stationary D) 0) / (2-s)) := by
  have hi : D.halfSecond ≠ ⊤ := by rw [halfSecond D hD]; exact ENNReal.ofReal_ne_top
  rw [M.mean_formula D (stable D hD) hi, spread_eq M D hD, halfSecond D hD, load_eq D hD,
    show capacity 1 = 2 by norm_num [capacity], ENNReal.ofReal_div_of_pos (sub_pos.mpr hD.subcritical),
    ENNReal.ofReal_sub _ (M.waitTail_nn _ _)]

end MGkQueue.DemoBound
