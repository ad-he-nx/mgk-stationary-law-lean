module

public import PrefixDecision
public import TailOnlyOracle

@[expose] public section

/-!
# Finitely many approximate integrated-tail values control the whole tail

Given a stable queue and a tolerance, select finitely many nonnegative
rational probes and a strictly positive precision. Any service law with
the same physical rate matching those probes to that precision is stable
and has a uniformly close stationary waiting tail.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.Information
open TailOnly

def probes (n h : ℕ) : Finset ℚ :=
  insert 0 (insert (h:ℚ) ((Finset.range (2*count n+1)).image
    (fun j : ℕ => (j:ℚ)/(2*((n:ℚ)+1)^2))))

lemma probe_nn {n h : ℕ} {x : ℚ} (hx : x ∈ probes n h) : 0 ≤ x := by
  simp only [probes,Finset.mem_insert,Finset.mem_image] at hx
  rcases hx with rfl | rfl | ⟨j,_,rfl⟩ <;> positivity

def OnGrid (n h : ℕ) (x : ℝ) := ∃ q ∈ probes n h, (q:ℝ) = x

lemma on_zero (n h : ℕ) : OnGrid n h 0 := ⟨0,by simp [probes],by simp⟩
lemma on_test (n h : ℕ) : OnGrid n h h := ⟨h,by simp [probes],by simp⟩
lemma on_node (n h : ℕ) (i : Fin (2*count n+1)) : OnGrid n h (node n i.val) := by
  refine ⟨(i.val:ℚ)/(2*((n:ℚ)+1)^2), Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i.val,Finset.mem_range.mpr i.isLt,rfl⟩)),?_⟩
  rw [node_eq]
  push_cast
  rfl

/-- Uniform at all physical thresholds, including zero. The load may
change and stability of the comparison law follows from the probes. -/
theorem finite_precision (A : Data) {K : ℕ} (hK : 2 ≤ K) (hs : A.offered < (K:ℝ))
    {ε : ℝ} (he : 0 < ε) :
    ∃ (n h : ℕ) (δ : ℝ), 0 < δ ∧ ∀ B : Data, B.rate = A.rate →
      (∀ q ∈ probes n h, |B.input.tail q - A.input.tail q| ≤ δ) →
      B.offered < (K:ℝ) ∧ ∀ t : ℝ, 0 ≤ t → |B.strictTail K t - A.strictTail K t| < ε := by
  classical
  let u := fun (i : ℕ) (x : ℝ) => A.input.tail x + precision i / 2
  have ha : Fits A.input.tail u := by
    intro i x _
    unfold u
    constructor <;> linarith [precision_pos i]
  obtain ⟨⟨q,h,hp⟩,hcalc⟩ := evaluation_from_rounded_samples K hK A hs u ha
  obtain ⟨j,hj⟩ := hp.exists
  have T := (hcalc q h j hj).tail
  obtain ⟨n,hn⟩ := (T.tends.eventually (gt_mem_nhds he)).exists
  let δ := min (precision j / 2) (precision n / 2)
  refine ⟨n,h,δ,lt_min (half_pos (precision_pos _)) (half_pos (precision_pos _)),?_⟩
  intro B hr hd
  let v := fun (i : ℕ) (x : ℝ) => if (i = j ∨ i = n) ∧ OnGrid n h x then u i x else B.input.tail x
  have hv : Fits B.input.tail v := by
    intro i x _
    unfold v
    split
    · rename_i hq
      obtain ⟨hi,r,hm,rfl⟩ := hq
      have hh : δ ≤ precision i / 2 := by
        rcases hi with rfl | rfl
        · exact min_le_left _ _
        · exact min_le_right _ _
      have hh' := abs_le.mp ((hd _ hm).trans hh)
      unfold u
      constructor <;> linarith
    · exact ⟨le_rfl, le_add_of_nonneg_right (precision_pos i).le⟩
  have h0 : v j 0 = u j 0 := if_pos ⟨.inl rfl,on_zero n h⟩
  have hh : v j h = u j h := if_pos ⟨.inl rfl,on_test n h⟩
  have hpass : Pass v K q h j := by rw [Pass,h0,hh]; exact hj
  have hw := (rounded_of_pass v B hv hpass).tail
  have hm : samples (v n) n = samples (u n) n := by
    funext i
    exact if_pos ⟨.inr rfl,on_node n h i⟩
  constructor
  · have hb := (hv j 0 le_rfl).1.trans_lt hpass.1
    rwa [B.input.tail_zero,B.load_eq,capacity,Nat.sub_add_cancel (by omega : 1 ≤ K)] at hb
  · intro t ht
    obtain ⟨_,ha₁,ha₂⟩ := T.bounds n ht
    obtain ⟨_,hb₁,hb₂⟩ := hw.bounds n ht
    simp only [estimate,TailOnly.residual,hm,h0,hr] at ha₁ ha₂ hb₁ hb₂ hn
    rw [abs_lt]
    constructor <;> linarith only [ha₁,ha₂,hb₁,hb₂,hn]

end MGkQueue.Information
