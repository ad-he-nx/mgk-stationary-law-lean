module

public import CriticalNecessary
public import RankCertificate

@[expose] public section

/-!
# Stationary converse estimates: localizing to a high target rank

Only the target rank is shifted by `H`. Its excess, capped at `K`,
serves as the coefficient of a bounded potential. An auxiliary threshold
`A` controls the cost of the old lower workload on states in which the
target rank exceeds `H`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace MGkQueue.Converse

variable {k : ℕ} (l : Fin (k+1)) {H K A B : ℝ}

def high (H : ℝ) (v : Work k) := above H (v.val l)
def zone (H K : ℝ) (v : Work k) := min (excess H (v.val l)) K

lemma high_meas (H : ℝ) : Measurable (high l H) :=
  (above_meas H).comp ((measurable_pi_apply l).comp measurable_subtype_coe)

lemma high_nn (H : ℝ) (v : Work k) : 0 ≤ high l H v := above_nn _ _

lemma high_le (H : ℝ) (v : Work k) : high l H v ≤ 1 := above_le _ _

lemma high_mono (H : ℝ) : Monotone (high l H) := fun _ _ h => above_mono H (h l)

lemma zone_nn (H : ℝ) (hK : 0 ≤ K) (v : Work k) :
    0 ≤ zone l H K v := le_min (excess_nn _ _) hK

lemma zone_le (H K : ℝ) (v : Work k) : zone l H K v ≤ K := min_le_right _ _

lemma zone_rank (hH : 0 ≤ H) (K : ℝ) (v : Work k) : zone l H K v ≤ v.val l :=
  (min_le_left _ _).trans (excess_le hH (v.2.2 _))

lemma zone_zero (hK : 0 ≤ K) {v : Work k} (h : v.val l ≤ H) : zone l H K v = 0 := by
  rw [zone, excess, max_eq_right (sub_nonpos.mpr h), min_eq_left hK]

lemma zone_meas (H K : ℝ) : Measurable (zone l H K) :=
  ((excess_meas H).comp ((measurable_pi_apply l).comp measurable_subtype_coe)).min measurable_const

lemma zone_mono (H K : ℝ) : Monotone (zone l H K) :=
  fun _ _ h => min_le_min (excess_mono H (h l)) le_rfl

lemma min_shift {x y u v t : ℝ} (hx : x ≤ y + t) (hu : u ≤ v + t) :
    min x u ≤ min y v + t := by
  rcases le_total y v with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans hx
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans hu

lemma zone_shift (H K : ℝ) {v w : Work k} {t : ℝ} (ht : 0 ≤ t)
    (h : v.val l ≤ w.val l + t) : zone l H K v ≤ zone l H K w + t := by
  apply min_shift _ (le_add_of_nonneg_right ht)
  apply max_le
  · linarith [show w.val l - H ≤ excess H (w.val l) from le_max_left _ _]
  · exact add_nonneg (excess_nn _ _) ht

lemma zone_after (H : ℝ) (hK : 0 ≤ K) (v : Work k) (s t : ℝ) :
    zone l H K v ≤ zone l H K (kw v (s,t)) + min (size t) K := by
  rcases le_total (size t) K with ht | ht
  · rw [min_eq_left ht]
    apply zone_shift _ _ _ (size_nn _)
    rw [kw_rank_coord]
    linarith [ranked_post_ge v s l,
      le_max_left (ranked (post v s) l - size t) (0:ℝ)]
  · rw [min_eq_right ht]
    exact (zone_le _ _ _ _).trans (le_add_of_nonneg_left (zone_nn l H hK _))

lemma charge_active (A B : ℝ) (v : Work k) (x : ℝ) :
    (x+B)*high l H v ≤ excess A x + (A+B)*high l H v := by
  unfold high above
  split
  · linarith [show x-A ≤ excess A x from le_max_left _ _]
  · simp [excess_nn]

end MGkQueue.Converse

namespace MGkQueue.Model
open Converse
variable {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X) (D : Input)
variable (l : Fin (k+1)) {H K : ℝ}

lemma high_int (μ : Measure X) [IsFiniteMeasure μ] (H : ℝ) :
    Integrable (fun v => high l H (M.work v)) μ :=
  bounded_int ((high_meas l H).comp M.obs)
    (fun _ => high_nn _ _ _) (fun _ => high_le _ _ _)

lemma high_mean (μ : Measure X) (H : ℝ) :
    (∫ v, high l H (M.work v) ∂μ) = M.rankAt μ l.val H := by
  unfold rankAt
  simp_rw [M.rankInd_fin]
  rfl

lemma zone_int (μ : Measure X) [IsFiniteMeasure μ] (H : ℝ) (hK : 0 ≤ K) :
    Integrable (fun v => zone l H K (M.work v)) μ :=
  bounded_int ((zone_meas l H K).comp M.obs) (fun _ => zone_nn _ _ hK _)
    (fun _ => zone_le _ _ _ _)

/-- Let the cap tend to infinity inside a nondecreasing nonnegative function.
The two applications are the identity and the critical scale. -/
lemma zone_limit (μ : Measure X) (H : ℝ) {g : ℝ → ℝ} (hg : Measurable g)
    (hm : Monotone g) :
    (∫⁻ v, ENNReal.ofReal (g (excess H ((M.work v).val l))) ∂μ) =
      ⨆ K : ℕ, ∫⁻ v, ENNReal.ofReal (g (zone l H K (M.work v))) ∂μ := by
  let f (K : ℕ) (v : X) := ENNReal.ofReal (g (zone l H K (M.work v)))
  have he (v : X) : ENNReal.ofReal (g (excess H ((M.work v).val l))) = ⨆ K, f K v := by
    refine le_antisymm ?_ (iSup_le fun _ => ENNReal.ofReal_le_ofReal (hm (min_le_left _ _)))
    obtain ⟨K,hK⟩ := exists_nat_gt (excess H ((M.work v).val l))
    exact le_iSup_of_le K (by simp only [f, zone, min_eq_left hK.le, le_refl])
  have hmeas : ∀ K, Measurable (f K) := fun _ =>
    (hg.comp ((zone_meas _ _ _).comp M.obs)).ennreal_ofReal
  have ha : Monotone f := fun _ _ h _ =>
    ENNReal.ofReal_le_ofReal (hm (min_le_min le_rfl (Nat.cast_le.mpr h)))
  simp_rw [he]
  exact lintegral_iSup hmeas ha

/-- A bounded workload reward can be averaged at the next arrival. -/
theorem converse_drift [MeasurableSingletonClass X] (hs : D.load < capacity k)
    {p : Work k → ℝ} (hp : Measurable p) (hp₀ : ∀ v, 0 ≤ p v)
    {c : ℝ} (hp₁ : ∀ v, p v ≤ c)
    {f : X → ℝ} (hf : Integrable f (M.stationary D))
    (h : ∀ v, f v ≤ ∫ z, p (kw (M.work v) z) ∂D.marks) :
    (∫ v, f v ∂M.stationary D) ≤ ∫ v, p (M.work v) ∂M.stationary D := by
  letI := M.stationary_prob D hs
  have hi : Integrable (fun z => p (M.work (M.update z.1 z.2))) ((M.stationary D).prod D.marks) :=
    bounded_int ((hp.comp M.obs).comp M.step) (fun _ => hp₀ _) (fun _ => hp₁ _)
  have he := M.stationary_invariant D hs
  rw [M.advance] at he
  conv_rhs => rw [← he]
  rw [integral_map (f := fun v => p (M.work v)) M.step.aemeasurable (hp.comp M.obs).aestronglyMeasurable]
  refine (integral_mono hf hi.integral_prod_left (fun v => ?_)).trans_eq (integral_prod _ hi).symm
  simp only [M.project]
  exact h v

end MGkQueue.Model

