module

public import RankDrift

@[expose] public section

/-!
# Transferring a finite wait to later workload coordinates

For a target rank `l` (zero-based), let `Z` be that workload capped at
`K`. Multiply `Z` by the sum of the preceding workloads, each capped at
`θ Z`. The insertion estimate freezes `Z` at its old value. The drainage
comparison uses only the capped length of the gap.
-/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace MGkQueue.Transfer

variable {k : ℕ}

def cap (l : Fin (k+1)) (K : ℝ) (v : Work k) : ℝ := min (v.val l) K

def potential (i l : Fin (k+1)) (θ K : ℝ) (v : Work k) : ℝ :=
  cap l K v * ∑ j ∈ Finset.Iic i, min (v.val j) (θ * cap l K v)

lemma cap_nn (l : Fin (k+1)) {K : ℝ} (hK : 0 ≤ K) (v : Work k) :
    0 ≤ cap l K v := le_min (v.2.2 _) hK

lemma cap_le (l : Fin (k+1)) (K : ℝ) (v : Work k) :
    cap l K v ≤ K := min_le_right _ _

lemma potential_nn (i l : Fin (k+1)) {θ K : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K)
    (v : Work k) : 0 ≤ potential i l θ K v :=
  mul_nonneg (cap_nn l hK v) (Finset.sum_nonneg fun j _ =>
    le_min (v.2.2 j) (mul_nonneg hθ (cap_nn l hK v)))

lemma potential_le (i l : Fin (k+1)) {θ K : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K)
    (v : Work k) : potential i l θ K v ≤ K * ∑ _j ∈ Finset.Iic i, θ * K := by
  apply mul_le_mul (cap_le _ _ _)
  · exact Finset.sum_le_sum fun _ _ =>
      (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (cap_le _ _ _) hθ)
  · exact Finset.sum_nonneg fun j _ =>
      le_min (v.2.2 j) (mul_nonneg hθ (cap_nn _ hK _))
  · exact hK

private lemma min_shift {x y u v t : ℝ} (hx : x ≤ y + t) (hu : u ≤ v + t) :
    min x u ≤ min y v + t := by
  rcases le_total y v with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans hx
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans hu

/-- Clipping `y'` at `y` keeps the proof valid even when `z'` is larger than `z`. -/
private lemma product_drop {z z' y y' θ t : ℝ}
    (hz : 0 ≤ z) (hz' : 0 ≤ z') (hy : 0 ≤ y) (hy' : 0 ≤ y') (ht : 0 ≤ t)
    (hdz : z ≤ z' + t) (hdy : y ≤ y' + t) (hc : y ≤ θ*z) :
    z*y ≤ z'*y' + (1+θ)*z*t := by
  have ha : y ≤ min y y' + t := by
    exact (min_self y).symm.trans_le (min_shift (le_add_of_nonneg_right ht) hdy)
  have h₁ := mul_le_mul_of_nonneg_left ha hz
  have h₂ := mul_le_mul_of_nonneg_right hdz (le_min hy hy')
  have h₃ := mul_le_mul_of_nonneg_left ((min_le_left y y').trans hc) ht
  have h₄ := mul_le_mul_of_nonneg_left (min_le_right y y') hz'
  linarith only [h₁, h₂, h₃, h₄]

lemma cap_shift (l : Fin (k+1)) {K : ℝ} (hK : 0 ≤ K)
    (v : Work k) (s t : ℝ) :
    cap l K v ≤ cap l K (kw v (s,t)) + min (size t) K := by
  rcases le_total (size t) K with ht | ht
  · rw [min_eq_left ht]
    apply min_shift _ (le_add_of_nonneg_right (size_nn _))
    rw [kw_rank_coord]
    linarith [ranked_post_ge v s l,
      le_max_left (ranked (post v s) l - size t) (0:ℝ)]
  · rw [min_eq_right ht]
    exact (cap_le _ _ _).trans (le_add_of_nonneg_left (cap_nn l hK _))

lemma coord_shift (l : Fin (k+1)) {θ K : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hK : 0 ≤ K)
    (v : Work k) (s t : ℝ) (j : Fin (k+1)) :
    min (ranked (post v s) j) (θ * cap l K v) ≤
      min ((kw v (s,t)).val j) (θ * cap l K (kw v (s,t))) + min (size t) K := by
  have he := cap_shift l hK v s t
  rcases le_total (size t) K with ht | ht
  · rw [min_eq_left ht] at he ⊢
    apply min_shift
    · rw [kw_rank_coord]
      linarith [le_max_left (ranked (post v s) j - size t) (0:ℝ)]
    · linarith only [mul_le_mul_of_nonneg_left he hθ,
        mul_le_mul_of_nonneg_right hθ1 (size_nn t)]
  · rw [min_eq_right ht]
    refine (min_le_right _ _).trans (?_ : θ * cap l K v ≤ _)
    apply le_add_of_nonneg_of_le
    · exact le_min ((kw v (s,t)).2.2 _) (mul_nonneg hθ (cap_nn _ hK _))
    · exact (mul_le_of_le_one_left (cap_nn _ hK _) hθ1).trans (cap_le _ _ _)


/-- Freeze the old cap during insertion and charge at most
`(1+θ) Z (T∧K)` per preceding coordinate through the gap. -/
theorem drainage (i l : Fin (k+1)) (hil : i.val + 1 = l.val)
    {θ K : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hK : 0 ≤ K) (v : Work k) (s t : ℝ) :
    cap l K v * (∑ j ∈ Finset.Iic i, min (ranked (post v s) j) (θ * cap l K v)) ≤
      potential i l θ K (kw v (s,t)) +
      (l.val:ℝ) * (1+θ) * cap l K v * min (size t) K := by
  have hsum : (∑ _j ∈ Finset.Iic i, (1+θ)*cap l K v*min (size t) K) =
      (l.val:ℝ) * (1+θ) * cap l K v * min (size t) K := by
    rw [Finset.sum_const, nsmul_eq_mul, Fin.card_Iic, hil]
    ring
  rw [← hsum, potential, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => product_drop (cap_nn _ hK _) (cap_nn _ hK _)
    ?_ ?_ (le_min (size_nn _) hK) (cap_shift l hK v s t)
    (coord_shift l hθ hθ1 hK v s t j) (min_le_right _ _)
  · exact le_min ((v.2.2 _).trans (ranked_post_ge v s _))
      (mul_nonneg hθ (cap_nn _ hK _))
  · exact le_min ((kw _ _).2.2 _) (mul_nonneg hθ (cap_nn _ hK _))

/-- The extra coordinate replaces the old minimum. If the threshold
covers the wait plus `B`, the capped replacement gains at least
`Y ∧ B`. Otherwise the proposed lower bound is nonpositive. -/
lemma insertion (i l : Fin (k+1)) (hil : i.val + 1 = l.val)
    {θ K B : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (v : Work k) (s : ℝ) :
    (cap l K v - (v.val 0+B)/θ)*min (size s) B ≤
      cap l K v * (min (replacement v s i) (θ * cap l K v) -
        min (v.val 0) (θ * cap l K v)) := by
  have hr : replacement v s i = min (v.val 0 + size s) (v.val l) := by
    have hi : i.val+1 < k+1 := by omega
    rw [replacement, dif_pos hi, show (⟨i.val+1,hi⟩ : Fin (k+1)) = l from Fin.ext hil]
  rw [hr]
  have hnn := le_min (size_nn s) hB
  have hz := cap_nn l hK v
  by_cases h : v.val 0 + B ≤ θ * cap l K v
  · have hc : θ * cap l K v ≤ v.val l :=
      (mul_le_of_le_one_left hz hθ1).trans (min_le_left _ _)
    have hinside : v.val 0 + min (size s) B ≤ θ * cap l K v :=
      (add_le_add le_rfl (min_le_right _ _)).trans h
    have hlow : v.val 0 + min (size s) B ≤
        min (min (v.val 0 + size s) (v.val l)) (θ * cap l K v) :=
      le_min (le_min (add_le_add le_rfl (min_le_left _ _)) (hinside.trans hc)) hinside
    have hsub := div_nonneg (add_nonneg (v.2.2 0) hB) hθ.le
    refine (mul_le_mul_of_nonneg_right (sub_le_self _ hsub) hnn).trans
      (mul_le_mul_of_nonneg_left ?_ hz)
    linarith only [hlow, min_le_left (v.val 0) (θ * cap l K v)]
  · have hup : cap l K v ≤ (v.val 0+B)/θ := by
      rw [le_div_iff₀ hθ, mul_comm]
      exact le_of_not_ge h
    apply le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hup) hnn)
    exact mul_nonneg hz (sub_nonneg.mpr (min_le_min_right _
      (le_min (le_add_of_nonneg_right (size_nn _)) (least_le v _))))

/-- A deterministic lower bound on the one-step change of the
bounded potential, uniform in the cutoff `K`. -/
theorem step (i l : Fin (k+1)) (hil : i.val + 1 = l.val)
    {θ K B : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (v : Work k) (s t : ℝ) :
    potential i l θ K v + (cap l K v - (v.val 0+B)/θ)*min (size s) B -
      (l.val:ℝ)*(1+θ)*cap l K v*min (size t) K ≤
      potential i l θ K (kw v (s,t)) := by
  have hd := drainage i l hil hθ.le hθ1 hK v s t
  rw [ranked_post_prefix v s i (fun u => min u (θ*cap l K v)), mul_add] at hd
  refine sub_le_iff_le_add.mpr (le_trans ?_ hd)
  exact add_le_add le_rfl (insertion i l hil hθ hθ1 hK hB v s)

end MGkQueue.Transfer

