module

public import PrefixBase
public import TailOnlyTable

@[expose] public section

/-! Agreement on a sufficiently long finite initial segment is enough
for an accurate stationary tail at *all* thresholds. -/

open Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
namespace MGkQueue.Information

/-- B agrees with the exact service information of A through R. -/
structure Matches (A B : Data) (R : ℝ) : Prop where
  rate : B.rate = A.rate
  load : B.offered = A.offered
  law : ∀ x : ℝ, 0 ≤ x → x ≤ R → B.input.tail x = A.input.tail x

lemma Matches.shrink {A B : Data} {x y : ℝ} (h : Matches A B y) (hx : x ≤ y) :
    Matches A B x :=
  ⟨h.rate,h.load,fun _ hu hv => h.law _ hu (hv.trans hx)⟩

open TailOnly

theorem finite_tail_information (A : Data) {K : ℕ} (hK : 2 ≤ K) (hs : A.offered < (K:ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ B, Matches A B R →
      ∀ t : ℝ, 0 ≤ t → |B.strictTail K t - A.strictTail K t| < ε := by
  obtain ⟨_,_,⟨q,h,h₀⟩,h₁⟩ := evaluation_from_integrated_tail K hK A hs
  have E := (h₁ q h h₀.le).2.2
  obtain ⟨n,hn⟩ := (E.tail.tends.eventually (gt_mem_nhds hε)).exists
  let R := max (h:ℝ) (((n:ℝ)+1)^2)
  have hr : 0 ≤ R := by unfold R; positivity
  refine ⟨R,hr,?_⟩
  intro B hB t ht
  have he : test B.input.tail (K-1) q h = test A.input.tail (K-1) q h := by
    rw [test, test, hB.law h (by positivity) (le_max_left _ _), hB.law 0 le_rfl hr]
  have hs' := hB.load.trans_lt hs
  have F := ((evaluation_from_integrated_tail K hK B hs').2.2.2 q h (he.trans_le h₀.le)).2.2
  have hv : samples B.input.tail n = samples A.input.tail n := by
    funext j
    exact hB.law _ (node_nn _ _) ((node_upper (Nat.le_of_lt_succ j.isLt)).trans
      (le_max_right _ _))
  have hg : B.tailApprox K n t = A.tailApprox K n t := by
    rw [Data.tailApprox, Data.tailApprox, hB.rate, ← tableTail_samples, ← tableTail_samples,
      hv]
  have hd : error B.input.tail (K-1) q h n = error A.input.tail (K-1) q h n := by
    rw [← tableError_samples, ← tableError_samples, hv]
  obtain ⟨_,h₂,h₃⟩ := E.tail.bounds n ht
  obtain ⟨_,h₄,h₅⟩ := F.tail.bounds n ht
  rw [hg] at h₄
  rw [hg,hd] at h₅
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end MGkQueue.Information
