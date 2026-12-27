module

public import Perturbation

@[expose] public section

/-!
# Uniformly close service and waiting tails with opposite mean behavior

This is a statement at every fixed strictly positive stable load. Uniform
accuracy for both service functions and even for the answer at every
waiting threshold does not suffice to bound the waiting mean from above.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.Information

structure Near (K : ℕ) (A B : Data) (ε : ℝ) : Prop where
  rate : B.rate = A.rate
  load : B.offered = A.offered
  integrated : ∀ x : ℝ, 0 ≤ x → |B.input.tail x - A.input.tail x| < ε
  distribution : ∀ x : ℝ, |cdf B.G x - cdf A.G x| < ε
  waiting : ∀ t : ℝ, 0 ≤ t → |B.strictTail K t - A.strictTail K t| < ε

private lemma triangle {a b c d : ℝ} (h : |a-b| < d/2) (h' : |b-c| < d/2) :
    |a-c| < d := by
  exact (abs_sub_le _ b _).trans_lt ((add_lt_add h h').trans_eq (add_halves d))

/-- Uniform closeness at every stable queue with strictly positive load.
The reference can be a point mass. The alternatives have exactly the
same rate and load, even if the load is an integer. -/
theorem uniform_alternatives (A : Data) {K : ℕ} (hK : 2 ≤ K)
    (ha : 0 < A.offered) (hs : A.offered < (K:ℝ)) {ε : ℝ} (he : 0 < ε) (L : ℝ) :
    (∃ B, Near K A B ε ∧ Bounded B ∧ B.expectedWait (B.stationaryFCFS K) ≠ ⊤ ∧
      ENNReal.ofReal L < B.expectedWait (B.stationaryFCFS K)) ∧
    (∃ C, Near K A C ε ∧ C.expectedWait (C.stationaryFCFS K) = ⊤) := by
  obtain ⟨n,h,δ,hδ,ht⟩ := finite_precision A hK hs (half_pos he)
  obtain ⟨D,hd,hu,hd',hc'⟩ := unbounded_near A ha (lt_min hδ (half_pos he))
  have hw := (ht D hd.rate (fun q hq =>
    (lt_min_iff.mp (hd' q (Rat.cast_nonneg.mpr (probe_nn hq)))).1.le)).2
  obtain ⟨R,hR,htail,hcdf⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((D.input.rank_tail_zero.eventually (gt_mem_nhds (half_pos he))).and
      ((tendsto_cdf_atTop D.G).eventually (lt_mem_nhds
        (show 1-ε/2 < 1 by linarith))))).exists
  have move (B : Data) (hb : Alternative K D B R (ε/2)) : Near K A B ε := by
    refine ⟨hb.rate.trans hd.rate,hb.load.trans hd.load,?_,?_,
      fun t ht => triangle (hb.close _ ht) (hw _ ht)⟩
    · intro x hx
      refine triangle ?_ (lt_min_iff.mp (hd' _ hx)).2
      rcases le_total x R with h|h
      · rw [hb.law x hx h, sub_self,abs_zero]; exact half_pos he
      have hh := D.input.rank_tail_anti h
      have hh' := (B.input.rank_tail_anti h).trans_eq (hb.law R hR.le le_rfl)
      rw [abs_lt]
      constructor <;> linarith only [hh,hh',htail,D.input.tail_nn x,B.input.tail_nn x]
    · intro x
      refine triangle ?_ (lt_min_iff.mp (hc' x)).2
      rcases le_total x R with h|h
      · rw [hb.distribution _ h, sub_self, abs_zero]; exact half_pos he
      have hh := monotone_cdf D.G h
      have hh' := (hb.distribution R le_rfl).symm.trans_le (monotone_cdf B.G h)
      rw [abs_lt]
      constructor <;> linarith only [hcdf,hh,hh',cdf_le_one D.G x,cdf_le_one B.G x]
  obtain ⟨⟨B,hb,⟨S,hS⟩,hf,hl⟩,⟨C,hc,hi⟩⟩ :=
    alternatives D hK (hd.load.trans_lt hs) hu (half_pos he) R L
  exact ⟨⟨B,move B hb, ⟨max S 0,le_max_right _ _,hS.mono fun _ h => h.trans
    (le_max_left _ _)⟩,hf,hl⟩,⟨C,move C hc,hi⟩⟩

end MGkQueue.Information
