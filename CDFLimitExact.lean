module

public import CDFLimitBusy
public import CDFLimitReplace

@[expose] public section

/-!
# Exact service CDF observations do not control the delay probability

At any stable queue with unbounded service support one may preserve the
entire CDF up to an arbitrarily distant cutoff, change all service event
probabilities by arbitrarily little, and make the stationary delay tail
arbitrarily close to one on a prescribed bounded interval.

The only load information supplied in this result is strict stability.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace MGkQueue.Information

variable {K : ℕ}

lemma Bounded.second {A : Data} (h : Bounded A) : Integrable (fun s => s^2) A.G := by
  obtain ⟨S,_,hb⟩ := h
  refine (integrable_const (S^2)).mono' (by fun_prop) ?_
  filter_upwards [hb,A.nonnegative] with s hs hp
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ hp hs _

lemma high_load (A : Data) (hK : 2 ≤ K) (hs : A.offered < (K:ℝ)) {T ε : ℝ}
    (h : (K:ℝ) - A.offered < ε / Real.exp (A.rate*T)) :
    ∀ t : ℝ, 0 ≤ t → t ≤ T → 1 - ε < A.strictTail K t := by
  intro t ht ht'
  have hu := mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht' A.positive.le)) (sub_nonneg.mpr hs.le)
  linarith only [(delay_bounds A hK hs ht).1, hu, (lt_div_iff₀' (Real.exp_pos _)).mp h]

/-- At every unbounded reference law even a whole finite prefix of
the exact service distribution admits a stable bounded alternative
with almost all waits longer than the prescribed horizon. -/
theorem cdf_pressure (A : Data) (hK : 2 ≤ K) (hs : A.offered < (K:ℝ))
    (hu : ¬Bounded A) (R T : ℝ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ B : Data, B.rate = A.rate ∧ A.offered < B.offered ∧ B.offered < (K:ℝ) ∧
      Bounded B ∧ (∀ x : ℝ, x ≤ R → cdf B.G x = cdf A.G x) ∧ ServiceClose A B δ ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ T → 1 - ε < B.strictTail K t := by
  obtain ⟨u,hu₀,hu₁⟩ := exists_between (lt_min (sub_pos.mpr hs)
    (div_pos hε (Real.exp_pos (A.rate*T))))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hu₁
  have ha : A.offered < (K:ℝ) - u := by linarith
  obtain ⟨B,hb,hl,hbound,hcdf,hclose⟩ := raise_load A hu ha R hδ
  have hs' : B.offered < (K:ℝ) := hl.trans_lt (sub_lt_self _ hu₀)
  exact ⟨B,hb,ha.trans_eq hl.symm,hs',hbound,hcdf,hclose,high_load B hK hs'
    (by rw [hl,hb,sub_sub_cancel]; exact h₂)⟩

/-- One fixed reference law of positive rate 1/3, load 1/2 and finite
second moment works against every finite query set. Even the alternative
has a finite second moment. There is a separation greater than 1/2 on
the entire chosen interval, including the probability of positive wait. -/
theorem cdf_separation (hK : 2 ≤ K) (R T : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : Data, B.rate = 1/3 ∧ B.offered < (K:ℝ) ∧ Bounded B ∧
      Integrable (fun s => s^2) B.G ∧
      (∀ x : ℝ, x ≤ R → cdf B.G x = cdf base.G x) ∧
      (∀ x : ℝ, |cdf B.G x - cdf base.G x| < δ) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ T → base.strictTail K t + 1/2 < B.strictTail K t := by
  obtain ⟨B,hb,_,hs,hbound,hcdf,hclose,hlarge⟩ :=
    cdf_pressure base hK (base_stable hK) ((unbounded_iff base).mpr base_tail_pos)
      R T hδ (show (0:ℝ) < 1/4 by norm_num)
  refine ⟨B,hb,hs,hbound,hbound.second,hcdf,hclose.cdf,?_⟩
  intro t ht ht'
  have he := (delay_bounds base hK (base_stable hK) ht).2
  rw [base_load] at he
  have hK' : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hn : 0 ≤ base.strictTail K t := measureReal_nonneg
  linarith only [he,mul_le_mul_of_nonneg_right hK' hn,hlarge t ht ht']

/-- Transcript condition for an adaptive algorithm that reads exact CDF
values. At each input, the finitely many answers read must determine its
output among the other stable finite-variance laws of this fixed rate. -/
def CDFObservation {α : Type*} (K : ℕ) (f : Data → α) : Prop :=
  ∀ A : Data, A.rate = 1/3 → A.offered < (K:ℝ) → Integrable (fun s => s^2) A.G →
    ∃ S : Finset ℝ, ∀ B : Data, B.rate = A.rate → B.offered < (K:ℝ) →
      Integrable (fun s => s^2) B.G → (∀ x ∈ S, cdf B.G x = cdf A.G x) → f B = f A

/-- A fixed error tolerance already rules out a universal procedure.
This applies at t = 0 as well as at every positive threshold. -/
theorem no_cdf_estimator (hK : 2 ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    ¬ ∃ f : Data → ℝ, CDFObservation K f ∧
      ∀ A : Data, A.rate = 1/3 → A.offered < (K:ℝ) → Integrable (fun s => s^2) A.G →
        |f A - A.strictTail K t| ≤ 1/4 := by
  rintro ⟨f,hf,he⟩
  obtain ⟨S,hS⟩ := hf base rfl (base_stable hK) base_second
  obtain ⟨R,hR⟩ := S.finite_toSet.bddAbove
  obtain ⟨B,hb,hs,_,hi,hcdf,_,hg⟩ := cdf_separation hK R t zero_lt_one
  have hB := he B hb hs hi
  rw [hS B hb hs hi (fun x hx => hcdf x (hR hx))] at hB
  have hA := he base rfl (base_stable hK) base_second
  linarith only [(abs_le.mp hA).2,(abs_le.mp hB).1,hg t ht le_rfl]

/-- No valid finite-transcript interval can have width at most one half
on every such input. Rational interval outputs are included by casting. -/
theorem no_cdf_certificate (hK : 2 ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    ¬ ∃ f : Data → ℝ × ℝ, CDFObservation K f ∧
      ∀ A : Data, A.rate = 1/3 → A.offered < (K:ℝ) → Integrable (fun s => s^2) A.G →
        (f A).1 ≤ A.strictTail K t ∧ A.strictTail K t ≤ (f A).2 ∧
        (f A).2 - (f A).1 ≤ 1/2 := by
  rintro ⟨f,hf,he⟩
  refine no_cdf_estimator hK ht ⟨fun A => ((f A).1 + (f A).2) / 2,?_,?_⟩
  · intro A hr hs hi
    obtain ⟨S,hS⟩ := hf A hr hs hi
    exact ⟨S,fun B hb hs' hi' hc => by dsimp only; rw [hS B hb hs' hi' hc]⟩
  · intro A hr hs hi
    obtain ⟨hl,hu,hw⟩ := he A hr hs hi
    rw [abs_le]
    constructor <;> linarith

end MGkQueue.Information
