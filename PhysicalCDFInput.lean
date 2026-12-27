module

public import PhysicalCDFQuadrature

@[expose] public section

/-!
# An integrated-tail oracle from three physical inputs

Input consists of interval names for the rate, the ordinary service
mean and each CDF value at a nonnegative rational. The quadrature is
applied only at rational probe scales, even for an irrational rate.
-/

open Filter Topology MeasureTheory Set
namespace MGkQueue.RationalGrid
namespace PhysicalCDF

/-- Right endpoint sum with n panels of width h in scaled coordinates. -/
def rectangle (g : Oracle) (q h : ℚ) (n : ℕ) : Name := fun p =>
  Box.point h * Box.sum (fun j => Box.point 1 - g ((((j:ℚ)+1)*h)/q) p) n

def mesh (x : ℚ) (i : ℕ) : ℚ := x/((i:ℚ)+1)

/-- The right endpoint sum gives a lower bound. Adding one mesh width
gives an upper bound even at discontinuities of the CDF. -/
def row (g : Oracle) (q x : ℚ) (i : ℕ) : Name := fun p =>
  let h := mesh x i
  let z := rectangle g q h (i+1) p
  ⟨z.lo,z.hi+h,z.ok⟩

/-- Name of E[min(max(q S,0),x)]. A nonpositive probe scale can arise
from a coarse enclosure of a strictly positive arrival rate. -/
def cap (g : Oracle) (q x : ℚ) : Name :=
  if x ≤ 0 then fun _ => Box.point x
  else if q ≤ 0 then fun _ => Box.point 0
  else fun p => Box.scan (fun i => row g q x i p) p

variable {g : Oracle} {G : Measure ℝ} {q x h : ℚ}

theorem rectangle_spec (hg : CDFNames g G) (hq : 0 < q) (hh : 0 ≤ h) (n : ℕ) :
    Names (rectangle g q h n) (lower G q h n) := by
  let u := fun j : ℕ => (((j:ℚ)+1)*h)/q
  have he (j : ℕ) : (u j:ℝ) = (((j:ℝ)+1)*h)/q := by
    simp only [u, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_natCast]
  have hv := Names.sum
    (f := fun j p => Box.point 1 - g (u j) p)
    (g := fun j => 1 - G.real (Icc 0 ((((j:ℝ)+1)*h)/q))) n
    (fun j _ => by simpa only [he] using! Names.one.sub (hg (u j) (by unfold u; positivity)))
  exact (Names.point h).mul hv

lemma mesh_cast (x : ℚ) (i : ℕ) : (mesh x i:ℝ) = (x:ℝ)/((i:ℝ)+1) := by
  simp only [mesh, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]

lemma mesh_limit (x : ℚ) :
    Tendsto (fun i => (mesh x i:ℝ)) atTop (𝓝 0) := by
  simpa only [mesh_cast, mul_zero, ← mul_div_assoc, mul_one]
    using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (x:ℝ)

variable [IsProbabilityMeasure G] (hn : ∀ᵐ s ∂G, 0 ≤ s) (hg : CDFNames g G)

include hn hg

/-- The scan retains every ready row. For convergence it is enough to
choose one sufficiently fine mesh and then refine its finitely many
CDF queries. The input need not have a uniform modulus. -/
theorem cap_spec (q x : ℚ) : Names (cap g q x) (target G q x) := by
  unfold cap
  split
  · rename_i hx
    rw [target_of_nonpos_cap _ (Rat.cast_nonpos.mpr hx)]
    exact Names.point _
  · rename_i hx
    split
    · rename_i hq
      rw [target_of_nonpos_scale hn (Rat.cast_nonpos.mpr hq)
        (Rat.cast_nonneg.mpr (le_of_not_ge hx))]
      exact Names.zero
    · rename_i hq
      have hq' := lt_of_not_ge hq
      have hx' := le_of_not_ge hx
      have hd (i : ℕ) := rectangle_spec hg hq'
        (show 0 ≤ mesh x i by unfold mesh; positivity) (i+1)
      have hb (i : ℕ) :
          lower G q (mesh x i) (i+1) ≤ target G q x ∧
          target G q x ≤ lower G q (mesh x i) (i+1) + mesh x i := by
        rw [mesh_cast]
        exact cap_bounds hn (Rat.cast_pos.mpr hq') (Rat.cast_nonneg.mpr hx') i
      apply names_scan (f := row g q x)
      · intro i p hp
        obtain ⟨hl,hu⟩ := (hd i).sound p hp
        simp only [row, Rat.cast_add]
        exact ⟨hl.trans (hb i).1, (hb i).2.trans (add_le_add hu le_rfl)⟩
      · intro a ha
        obtain ⟨i,hi⟩ := ((mesh_limit x).eventually (gt_mem_nhds (sub_pos.mpr ha))).exists
        have hl : a < lower G q (mesh x i) (i+1) := by linarith only [hi, (hb i).2]
        exact ⟨i, (hd i).ready.and ((hd i).lower.eventually (lt_mem_nhds hl))⟩
      · intro a ha
        obtain ⟨i,hi⟩ := ((mesh_limit x).eventually (gt_mem_nhds (sub_pos.mpr ha))).exists
        have hu : lower G q (mesh x i) (i+1) < a - mesh x i := by linarith only [hi, (hb i).1]
        refine ⟨i, ?_⟩
        filter_upwards [(hd i).ready, (hd i).upper.eventually (gt_mem_nhds hu)] with p hp hv
        refine ⟨hp, ?_⟩
        simp only [row, Rat.cast_add]
        exact lt_sub_iff_add_lt.mp hv

end PhysicalCDF

/-- A service oracle in normalized time from the physical arrival rate,
physical mean service time, and physical service CDF. Clip the result
at zero to retain nonnegativity in the presence of quadrature error. -/
def fromCDF (rate mean : Name) (g : Oracle) : Oracle :=
  let d := fromPhysical (fun p => rate p * mean p) rate (PhysicalCDF.cap g)
  fun x p => max (d x p) (Box.point 0)

theorem fromCDF_spec {A : Data} {rate mean : Name} {g : Oracle}
    (hr : Names rate A.rate) (hm : Names mean (∫ s, s ∂A.G)) (hg : CDFNames g A.G) :
    Presents (fromCDF rate mean g) A.input := by
  intro x hx
  have hd := fromPhysical_spec (A := A) (c := PhysicalCDF.cap g) (hr.mul hm) hr
    (fun q y _ => PhysicalCDF.cap_spec A.nonnegative hg q y)
  have he := (hd x hx).maxOf Names.zero
  rw [max_eq_left (A.input.tail_nn _)] at he
  exact he

end MGkQueue.RationalGrid
