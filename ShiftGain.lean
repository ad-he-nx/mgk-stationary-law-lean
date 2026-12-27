module

public import ShiftScalar
public import RankDrift

@[expose] public section

/-! The integer-load potential on the smallest m workloads. Sorted insertion
changes only one term of this sum when its scale is held fixed. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace MGkQueue.CriticalShift
variable {k : ℕ}

def coord (H : ℝ) (v : Work k) (j : Fin (k+1)) := excess H (v.val j)
def pot (D : Input) (i l : Fin (k+1)) (H : ℝ) (v : Work k) :=
  ∑ j ∈ Finset.Iic i, D.energy (coord H v l) (coord H v j)
def cost (D : Input) (i l : Fin (k+1)) (H : ℝ) (v : Work k) :=
  ∑ j ∈ Finset.Iic i, D.charge (coord H v l) (coord H v j)
def scale (D : Input) (l : Fin (k+1)) (H : ℝ) (v : Work k) := D.phi (coord H v l)

/-- Conditional error at a service of size y. -/
def remGain (D : Input) (z y : ℝ) :=
  z * (y * ramp (D.phi z) y) + (3*D.load/2) * (y * min y z)

lemma coord_nn (H : ℝ) (v : Work k) (j : Fin (k+1)) : 0 ≤ coord H v j := excess_nn _ _

lemma coord_mono (H : ℝ) {v w : Work k} (h : v ≤ w) (j : Fin (k+1)) :
    coord H v j ≤ coord H w j := excess_mono H (h j)

lemma coord_sorted (H : ℝ) (v : Work k) {j l : Fin (k+1)} (hj : j ≤ l) :
    coord H v j ≤ coord H v l := excess_mono H (v.2.1 hj)

lemma prefix_const (i l : Fin (k+1)) (hil : i.val + 1 = l.val) (c : ℝ) :
    ∑ _ ∈ Finset.Iic i, c = (l.val:ℝ) * c := by
  simp [Fin.card_Iic, hil]

lemma post_max (v : Work k) (s : ℝ) (l : Fin (k+1)) :
    ranked (post v s) l ≤ max (v.val 0 + size s) (v.val l) := by
  let u := fun j => max (v.val 0 + size s) (v.val j)
  have hu : Monotone u := fun _ _ h => max_le_max le_rfl (v.2.1 h)
  have he : ranked u = u := by
    unfold ranked
    rw [Tuple.sort_eq_refl_iff_monotone.mpr hu]
    rfl
  have hh : post v s ≤ u := by
    intro j
    by_cases hj : j = 0
    · subst j
      simp only [post]
      exact le_max_left _ _
    simp only [post, if_neg hj, add_zero]
    exact le_max_right _ _
  exact (ranked_mono hh l).trans (congrFun he _).le

lemma zero_gap (v : Work k) (s : ℝ) (l : Fin (k+1)) :
    (kw v (s,0)).val l = ranked (post v s) l := by
  rw [kw_rank_coord]
  simp only [size, max_self, sub_zero]
  exact max_eq_left (le_trans (v.2.2 _) (ranked_post_ge v s _))

lemma insert_pair (v : Work k) (s H : ℝ) (i l : Fin (k+1)) (hil : i.val + 1 = l.val) :
    let x := coord H v 0
    let r := excess H (replacement v s i)
    let z := coord H v l
    let Z := coord H (kw v (s,0)) l
    x ≤ r ∧ r ≤ z ∧ z ≤ Z ∧ r + (Z-z) ≤ x + size s ∧ (r = z ∨ Z = z) := by
  have hr : replacement v s i = min (v.val 0 + size s) (v.val l) := by
    have hi : i.val + 1 < k+1 := by omega
    rw [replacement, dif_pos hi, show (⟨i.val+1,hi⟩ : Fin (k+1)) = l from Fin.ext hil]
  dsimp only [coord]
  rw [hr, zero_gap]
  have h₁ := excess_mono H (ranked_post_ge v s l)
  have h₂ := excess_mono H (post_max v s l)
  have he : excess H (v.val 0 + size s) ≤ excess H (v.val 0) + size s := by
    unfold excess
    exact max_le (by linarith [le_max_left (v.val 0-H) 0])
      (add_nonneg (le_max_right _ _) (size_nn _))
  refine ⟨excess_mono H (le_min (le_add_of_nonneg_right (size_nn s)) (least_le v _)),
    excess_mono H (min_le_right _ _), h₁, ?_⟩
  rcases le_total (v.val 0 + size s) (v.val l) with h | h
  · rw [min_eq_left h]
    rw [max_eq_right h] at h₂
    exact ⟨by linarith, .inr (le_antisymm h₂ h₁)⟩
  · rw [min_eq_right h]
    rw [max_eq_left h] at h₂
    exact ⟨by linarith, .inl rfl⟩


variable (D : Input) (ha : 0 < D.load)
include ha

/-- The spill into the next rank is paid for by the quadratic term. -/
lemma scalar_gain {x r z Z y : ℝ} (hx : 0 ≤ x) (hxr : x ≤ r) (hrz : r ≤ z)
    (hzZ : z ≤ Z) (h : r + (Z-z) ≤ x+y) (hc : r = z ∨ Z = z) :
    D.energy z r - D.energy z x + D.load * ((Z-z)*z) ≤
      D.charge z x * y + remGain D z y := by
  have hz := hx.trans (hxr.trans hrz)
  have hy : 0 ≤ y := by linarith
  have hd : r-x ≤ min y z := le_min (by linarith) (by linarith)
  have h₁ := mul_le_mul (show Z-z ≤ y by linarith) hd (sub_nonneg.mpr hxr) hy
  have h₂ := mul_le_mul (show r-x ≤ y by linarith) hd (sub_nonneg.mpr hxr) hy
  have he : (Z-z)*z = (Z-z)*r := by rcases hc with h' | h' <;> simp [h']
  have hm := mul_le_mul_of_nonneg_left h hx
  have hq : r^2/2 - x^2/2 + (Z-z)*z ≤ x*y + (3/2)*(y*min y z) := by
    linarith
  have hb := D.bend_increment ha hz hx (sub_nonneg.mpr hxr) (show r-x ≤ y by linarith)
  rw [add_sub_cancel] at hb
  unfold Input.energy Input.charge remGain
  linarith [mul_le_mul_of_nonneg_left hq ha.le]

theorem insertion (i l : Fin (k+1)) (hil : i.val + 1 = l.val)
    (hm : D.load = (l.val : ℝ)) (H : ℝ) (v : Work k) (s : ℝ) :
    pot D i l H (kw v (s,0)) ≤ pot D i l H v +
      D.charge (coord H v l) (coord H v 0) * size s + remGain D (coord H v l) (size s) := by
  let z := coord H v l
  let Z := coord H (kw v (s,0)) l
  let x := coord H v 0
  let r := excess H (replacement v s i)
  let f := fun t => D.energy z (excess H t)
  obtain ⟨hxr, hrz, hzZ, hs, hc⟩ := insert_pair v s H i l hil
  have hg := scalar_gain D ha (coord_nn H v 0) hxr hrz hzZ hs hc
  have he : (∑ j ∈ Finset.Iic i, D.energy z (coord H (kw v (s,0)) j)) =
      pot D i l H v + (D.energy z r - D.energy z x) := by
    simp only [coord, zero_gap]
    exact ranked_post_prefix v s i f
  have hu : pot D i l H (kw v (s,0)) -
      (∑ j ∈ Finset.Iic i, D.energy z (coord H (kw v (s,0)) j)) ≤
      D.load * ((Z-z)*z) := by
    unfold pot
    rw [← Finset.sum_sub_distrib, show D.load * ((Z-z)*z) =
        ∑ _ ∈ Finset.Iic i, (Z-z)*z by rw [prefix_const i l hil, hm]]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hv : coord H (kw v (s,0)) j ≤ z := by
      unfold coord
      rw [zero_gap]
      have h' : i.val+1 < k+1 := by omega
      have hh := ranked_post_le_next v s i h'
      rw [show (⟨i.val+1,h'⟩ : Fin (k+1)) = l from Fin.ext hil] at hh
      exact excess_mono H (((Tuple.monotone_sort (post v s))
        (Finset.mem_Iic.mp hj)).trans hh)
    exact (D.energy_z ha (coord_nn _ _ _) hzZ (coord_nn _ _ _)).trans
      (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hzZ))
  rw [he] at hu
  dsimp only [z, Z, x, r] at hu
  linarith only [hu, hg]


/-- The extra energy introduced by one service beyond the first-order term. -/
def noise (D : Input) := 1 + 3*D.load^2/2

lemma remGain_nn {z y : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y) : 0 ≤ remGain D z y :=
  add_nonneg (mul_nonneg hz (mul_nonneg hy (ramp_nn (D.phi_nn ha hz) hy)))
    (mul_nonneg (by positivity) (mul_nonneg hy (le_min hy hz)))

lemma remGain_integral (ha' : 1 ≤ D.load) {z : ℝ} (hz : 0 ≤ z) :
    Integrable (fun s => remGain D z (size s)) D.G ∧
    (∫ s, remGain D z (size s) ∂D.G) ≤ noise D * D.phi z := by
  rcases hz.eq_or_lt with he | hz
  · subst z
    have h : (fun s => remGain D 0 (size s)) = fun _ => 0 := by
      funext s
      simp [remGain, min_eq_right (size_nn s)]
    rw [h, integral_zero, D.phi_zero ha, mul_zero]
    exact ⟨integrable_zero _ _ _, le_rfl⟩
  have he (s : ℝ) : min (size s) z = z * min (size s / z) 1 := by
    rw [mul_min_of_nonneg _ _ hz.le, mul_div_cancel₀ _ hz.ne', mul_one]
  have h : (fun s => remGain D z (size s)) = fun s =>
      z * (size s * min (size s / D.phi z) 1) +
      (3*D.load/2*z) * (size s * min (size s / z) 1) := by
    funext s
    rw [remGain, he, ramp]
    ring
  have hi := (D.scaleMean_int (D.phi_pos ha hz)).const_mul z
  have hj := (D.scaleMean_int hz).const_mul (3*D.load/2*z)
  rw [h]
  refine ⟨hi.add hj, ?_⟩
  rw [integral_add hi hj, integral_const_mul, integral_const_mul,
    ← D.scaleMean_eq (D.phi_pos ha hz), ← D.scaleMean_eq hz, ← D.phi_eq ha]
  unfold noise
  linarith [mul_le_mul_of_nonneg_left (D.phi_mul_bound ha ha' hz.le) ha.le]

lemma cost_min (i l : Fin (k+1)) (hil : i.val + 1 = l.val)
    (hm : D.load = (l.val : ℝ)) (H : ℝ) (v : Work k) :
    D.charge (coord H v l) (coord H v 0) * D.load ≤ cost D i l H v := by
  rw [mul_comm, hm, ← prefix_const i l hil]
  exact Finset.sum_le_sum (fun j _ => D.charge_mono ha (coord_nn _ _ _) le_rfl
    (coord_nn _ _ _) (coord_sorted H v (Fin.zero_le j)))

end MGkQueue.CriticalShift
