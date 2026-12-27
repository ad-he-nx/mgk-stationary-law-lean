module

public import MGkQueue

@[expose] public section

/-!
# Finite weights for rounding service times and gaps

For a mesh width `h`, take service nodes of spacing `h / 2` and gap
nodes of spacing `h`. The two spacings give an error of at most `h`
for each input on a step without a service exceeding the cap.

`mix` is a deterministic finite sum. Its coefficients are successive
differences of survival probabilities. For services these probabilities
are differences of the input's one-dimensional excess expectations
`D.tail`. For gaps they are elementary exponentials. The survival
functions conditional on the original marks are used only to prove
the comparison. They need no sampling or numerical integration over
histories.
-/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace MGkQueue.Grid

/-! ## A finite sum from conditional survival probabilities

Suppose `U i s` decreases from one to zero as `i` runs from 0 to
`L+1`. Its expectation under `μ` is `p i`. The conditional weight at
node `i` is `U i s - U (i+1) s`. It suffices to check a comparison
at the nodes of positive conditional weight.
-/

def mix (L : ℕ) (p : ℕ → ℝ) (g : Fin (L+1) → ℝ) : ℝ :=
  ∑ i, (p i.val - p (i.val+1)) * g i

lemma mix_meas {L : ℕ} (p : ℕ → ℝ) {g : ℝ → Fin (L+1) → ℝ}
    (hg : ∀ i, Measurable (fun x => g x i)) :
    Measurable (fun x => mix L p (g x)) :=
  Finset.measurable_sum _ fun i _ => measurable_const.mul (hg i)

structure Levels (μ : Measure ℝ) (L : ℕ) (U : ℕ → ℝ → ℝ) (p : ℕ → ℝ) : Prop where
  start : ∀ s, U 0 s = 1
  finish : ∀ s, U (L+1) s = 0
  dec : ∀ i s, U (i+1) s ≤ U i s
  integrable : ∀ i, Integrable (U i) μ
  mean : ∀ i, (∫ s, U i s ∂μ) = p i

/-- The gap between a lower estimate and the true value is at most `e`. -/
structure Bounds (l r e : ℝ) : Prop where
  nonneg : 0 ≤ l
  lower : l ≤ r
  upper : r ≤ l + e

lemma Levels.compare {μ : Measure ℝ} {L : ℕ} {U : ℕ → ℝ → ℝ} {p : ℕ → ℝ}
    (w : Levels μ L U p) {f e : ℝ → ℝ} (hf : Integrable f μ) (he : Integrable e μ)
    (g : Fin (L+1) → ℝ)
    (h : ∀ s (i : Fin (L+1)), U (i.val+1) s < U i.val s → Bounds (g i) (f s) (e s)) :
    Bounds (mix L p g) (∫ s, f s ∂μ) (∫ s, e s ∂μ) := by
  let b (i : Fin (L+1)) (s : ℝ) := U i.val s - U (i.val+1) s
  have bi (i : Fin (L+1)) : Integrable (fun s => b i s * g i) μ :=
    ((w.integrable _).sub (w.integrable _)).mul_const _
  have normalize (s c : ℝ) : (∑ i, b i s * c) = c := by
    rw [← Finset.sum_mul]
    unfold b
    rw [Fin.sum_univ_eq_sum_range (fun j => U j s - U (j+1) s),
      Finset.sum_range_sub' (fun j => U j s), w.start, w.finish]
    ring
  let G (s : ℝ) := ∑ i, b i s * g i
  have Gi : Integrable G μ := integrable_finsetSum _ (fun i _ => bi i)
  have Gmean : (∫ s, G s ∂μ) = mix L p g := by
    unfold G mix
    rw [integral_finsetSum _ (fun i _ => bi i)]
    apply Finset.sum_congr rfl
    intro i _
    unfold b
    rw [integral_mul_const, integral_sub (w.integrable _) (w.integrable _), w.mean, w.mean]
  have point (s : ℝ) (i : Fin (L+1)) :
      0 ≤ b i s * g i ∧ b i s * g i ≤ b i s * f s ∧
      b i s * (f s - e s) ≤ b i s * g i := by
    rcases (w.dec i.val s).eq_or_lt with heq | hlt
    · simp [b, heq]
    · have hp : 0 ≤ b i s := sub_nonneg.mpr hlt.le
      have hh := h s i hlt
      exact ⟨mul_nonneg hp hh.nonneg, mul_le_mul_of_nonneg_left hh.lower hp,
        mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hh.upper) hp⟩
  rw [← Gmean]
  refine ⟨integral_nonneg (fun s => Finset.sum_nonneg fun i _ => (point s i).1),
    integral_mono Gi hf (fun s => ?_), sub_le_iff_le_add.mp ?_⟩
  · exact (Finset.sum_le_sum fun i _ => (point s i).2.1).trans_eq (normalize _ _)
  · rw [← integral_sub hf he]
    exact integral_mono (hf.sub he) Gi fun s =>
      (normalize s _).symm.trans_le (Finset.sum_le_sum fun i _ => (point s i).2.2)

/-! ## Service probabilities from excess expectations

Write `g = h/2`. For a given service `y`, the level at a positive
node `i ≤ 2*N` increases linearly from zero at `(i-1)g` to one at
`ig`. Taking first differences gives triangular weights in the
interior. The last node also receives the mass beyond `N*h`.
-/

def clip (a : ℝ) : ℝ := max (min a 1) 0

lemma clip_nn (a : ℝ) : 0 ≤ clip a := le_max_right _ _
lemma clip_le (a : ℝ) : clip a ≤ 1 := max_le (min_le_right _ _) zero_le_one
lemma clip_mono : Monotone clip :=
  fun _ _ h => max_le_max (min_le_min_right _ h) le_rfl

lemma clip_zero {a : ℝ} (ha : a ≤ 0) : clip a = 0 :=
  max_eq_right ((min_le_left _ _).trans ha)

lemma clip_one {a : ℝ} (ha : 1 ≤ a) : clip a = 1 := by
  rw [clip, min_eq_right ha, max_eq_left zero_le_one]

lemma clip_excess {g : ℝ} (hg : 0 < g) (r y : ℝ) :
    clip ((y-r)/g) = (excess r y - excess (r+g) y)/g := by
  by_cases h : y ≤ r
  · rw [clip_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hg.le)]
    simp [excess, max_eq_right (sub_nonpos.mpr h),
      max_eq_right (show y - (r+g) ≤ 0 by linarith)]
  have he : excess r y = y-r := max_eq_left (by linarith)
  rw [he]
  by_cases hu : r + g ≤ y
  · rw [clip_one ((one_le_div hg).mpr (by linarith)), excess,
      max_eq_left (sub_nonneg.mpr hu), show y-r-(y-(r+g)) = g by ring, div_self hg.ne']
  · have h' : (y-r)/g ≤ 1 := (div_le_iff₀ hg).mpr (by linarith)
    rw [clip, min_eq_left h', max_eq_left (div_nonneg (by linarith) hg.le),
      excess, max_eq_right (by linarith : y-(r+g) ≤ 0), sub_zero]

/-- The left endpoint of the interpolation interval. Node zero has
a negative left endpoint but inserts zero service. -/
def base (h : ℝ) (i : ℕ) := (i:ℝ)*(h/2) - h/2

def service (h : ℝ) (i : ℕ) := size (base h i)

def serviceProfile (h : ℝ) (N i : ℕ) (s : ℝ) : ℝ :=
  if i ≤ 2*N then clip ((size s - base h i)/(h/2)) else 0

/-- All input-dependent numbers used for the service calculation. -/
def serviceLevels (D : Input) (h : ℝ) (N i : ℕ) : ℝ :=
  if i ≤ 2*N then
    if i = 0 then 1
    else (D.tail (base h i) - D.tail (base h i + h/2))/(h/2)
  else 0

lemma service_start {h : ℝ} (hh : 0 < h) (N : ℕ) (s : ℝ) :
    serviceProfile h N 0 s = 1 := by
  rw [serviceProfile, if_pos (Nat.zero_le _)]
  apply clip_one
  rw [one_le_div (half_pos hh)]
  simp only [base, Nat.cast_zero, zero_mul]
  linarith [size_nn s]

lemma serviceProfile_nn (h : ℝ) (N i : ℕ) (s : ℝ) :
    0 ≤ serviceProfile h N i s := by
  unfold serviceProfile
  split
  · exact clip_nn _
  · exact le_rfl

lemma serviceProfile_le (h : ℝ) (N i : ℕ) (s : ℝ) :
    serviceProfile h N i s ≤ 1 := by
  unfold serviceProfile
  split
  · exact clip_le _
  · exact zero_le_one

lemma service_levels (D : Input) {h : ℝ} (hh : 0 < h) (N : ℕ) :
    Levels D.G (2*N) (serviceProfile h N) (serviceLevels D h N) := by
  have hg := half_pos hh
  refine ⟨service_start hh N, ?_, ?_, ?_, ?_⟩
  · intro s
    simp [serviceProfile]
  · intro i s
    by_cases hi : i+1 ≤ 2*N
    · simp only [serviceProfile, if_pos hi, if_pos ((Nat.le_succ i).trans hi)]
      apply clip_mono
      apply div_le_div_of_nonneg_right _ hg.le
      simp only [base, Nat.cast_add, Nat.cast_one]
      linarith
    · rw [serviceProfile, if_neg hi]
      exact serviceProfile_nn _ _ _ _
  · intro i
    refine bounded_int ?_ (serviceProfile_nn _ _ _) (serviceProfile_le _ _ _)
    by_cases hi : i ≤ 2*N
    · unfold serviceProfile
      simp only [if_pos hi, clip, size]
      fun_prop
    · unfold serviceProfile
      simp only [if_neg hi]
      exact measurable_const
  · intro i
    by_cases hi : i ≤ 2*N
    · rw [serviceLevels, if_pos hi]
      by_cases hi0 : i = 0
      · subst i
        simp [service_start hh]
      · rw [if_neg hi0]
        have hr : 0 ≤ base h i := by
          have hi1 : (1:ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi0
          unfold base
          nlinarith
        simp_rw [serviceProfile, if_pos hi, clip_excess hg]
        rw [integral_div, integral_sub (D.tail_int hr) (D.tail_int (add_nonneg hr hg.le))]
        rfl
    · simp [serviceProfile, serviceLevels, hi]


/-- Every positive service branch inserts at most the original service
and at most the cap. On uncapped marks the loss is at most `h`. -/
lemma service_support {h : ℝ} (hh : 0 < h) {N : ℕ} (s : ℝ) (i : Fin (2*N+1))
    (hi : serviceProfile h N (i.val+1) s < serviceProfile h N i.val s) :
    size (service h i.val) ≤ size s ∧ size (service h i.val) ≤ (N:ℝ)*h ∧
    (size s ≤ (N:ℝ)*h → size s ≤ size (service h i.val) + h) := by
  have hg := half_pos hh
  have hidx : i.val ≤ 2*N := Nat.lt_succ_iff.mp i.isLt
  have hpos := (serviceProfile_nn _ _ _ _).trans_lt hi
  have hlt := hi.trans_le (serviceProfile_le _ _ _ _)
  rw [serviceProfile, if_pos hidx] at hpos
  have hbase : base h i.val ≤ size s := by
    by_contra! h
    rw [clip_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) hg.le)] at hpos
    exact lt_irrefl _ hpos
  have hcap : base h i.val + h/2 ≤ (N:ℝ)*h := by
    have ih : (i.val:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast hidx
    unfold base
    nlinarith
  have hsame : size (service h i.val) = max (base h i.val) 0 :=
    max_eq_left (size_nn _)
  rw [hsame]
  refine ⟨max_le hbase (size_nn _), max_le (by linarith) (by positivity), ?_⟩
  intro hs
  have hleft := le_max_left (base h i.val) (0:ℝ)
  by_cases hn : i.val+1 ≤ 2*N
  · rw [serviceProfile, if_pos hn] at hlt
    have hh' : (size s - base h (i.val+1))/(h/2) < 1 := by
      by_contra! h
      rw [clip_one h] at hlt
      exact lt_irrefl _ hlt
    have hu := (div_lt_iff₀ hg).mp hh'
    have hnext : base h (i.val+1) = base h i.val + h/2 := by
      simp only [base, Nat.cast_add, Nat.cast_one]
      ring
    linarith
  · have heq : i.val = 2*N := by omega
    have he : base h i.val + h/2 = (N:ℝ)*h := by
      rw [heq, base, Nat.cast_mul, Nat.cast_ofNat]
      ring
    linarith

/-! ## Gap probabilities from exponential survival

The gap node `j` is the right endpoint `(j+1)h`. All times at or above
`C*h` are represented by the last endpoint. For `C = nN` this last
endpoint is large enough to drain all previously rounded workloads.
-/

def gapProfile (h : ℝ) (C j : ℕ) (t : ℝ) : ℝ :=
  if j ≤ C then (if (j:ℝ)*h ≤ size t then 1 else 0) else 0

def gapLevels (h : ℝ) (C j : ℕ) : ℝ :=
  if j ≤ C then Real.exp (-((j:ℝ)*h)) else 0

def elapsed (h : ℝ) (j : ℕ) : ℝ := ((j:ℝ)+1)*h

lemma gapProfile_nn (h : ℝ) (C j : ℕ) (t : ℝ) : 0 ≤ gapProfile h C j t := by
  unfold gapProfile
  split_ifs <;> simp

lemma gapProfile_le (h : ℝ) (C j : ℕ) (t : ℝ) : gapProfile h C j t ≤ 1 := by
  unfold gapProfile
  split_ifs <;> simp

lemma gap_levels {h : ℝ} (hh : 0 < h) (C : ℕ) :
    Levels gap C (gapProfile h C) (gapLevels h C) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t
    simp [gapProfile, size_nn]
  · intro t
    simp [gapProfile]
  · intro i t
    by_cases hpos : i+1 ≤ C ∧ ((i+1:ℕ):ℝ)*h ≤ size t
    · have hle : (i:ℝ)*h ≤ size t :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ i)) hh.le).trans hpos.2
      simp only [gapProfile, if_pos hpos.1, if_pos hpos.2,
        if_pos ((Nat.le_succ i).trans hpos.1), if_pos hle, le_refl]
    · have hz : gapProfile h C (i+1) t = 0 := by
        unfold gapProfile
        split_ifs with h1 h2
        · exact (hpos ⟨h1,h2⟩).elim
        · rfl
        · rfl
      rw [hz]
      exact gapProfile_nn _ _ _ _
  · intro i
    refine bounded_int ?_ (gapProfile_nn _ _ _) (gapProfile_le _ _ _)
    unfold gapProfile
    by_cases hi : i ≤ C
    · simp only [if_pos hi]
      exact Measurable.ite (measurableSet_le measurable_const (measurable_id.max measurable_const))
        measurable_const measurable_const
    · simp only [if_neg hi]
      exact measurable_const
  · intro i
    by_cases hi : i ≤ C
    · by_cases hi0 : i = 0
      · subst i
        simp [gapProfile, gapLevels, size_nn]
      have hih : 0 < (i:ℝ)*h := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi0)) hh
      have hfun : gapProfile h C i = (Ici ((i:ℝ)*h)).indicator (1 : ℝ → ℝ) := by
        funext t
        simp [gapProfile, hi, size, not_le.mpr hih, indicator]
      rw [hfun, integral_indicator_one measurableSet_Ici, gap_ge hih.le, gapLevels, if_pos hi]
    · simp [gapProfile, gapLevels, hi]


/-- The gap overestimate is at most `h`. If it underestimates the
actual gap, its rounded value is at least the clearance threshold. -/
lemma gap_support {h : ℝ} (hh : 0 < h) {C : ℕ} (t : ℝ) (i : Fin (C+1))
    (hi : gapProfile h C (i.val+1) t < gapProfile h C i.val t) :
    size (elapsed h i.val) ≤ size t + h ∧
    (size t ≤ size (elapsed h i.val) ∨ (C:ℝ)*h ≤ size (elapsed h i.val)) := by
  have hidx : i.val ≤ C := Nat.lt_succ_iff.mp i.isLt
  have hpos := (gapProfile_nn _ _ _ _).trans_lt hi
  have hlt := hi.trans_le (gapProfile_le _ _ _ _)
  rw [gapProfile, if_pos hidx] at hpos
  have him : (i.val:ℝ)*h ≤ size t := by
    by_contra h
    rw [if_neg h] at hpos
    exact lt_irrefl _ hpos
  have hnn : 0 ≤ elapsed h i.val := by unfold elapsed; positivity
  rw [size, max_eq_left hnn]
  constructor
  · unfold elapsed
    linarith
  · by_cases hn : i.val+1 ≤ C
    · left
      rw [gapProfile, if_pos hn, Nat.cast_add, Nat.cast_one] at hlt
      by_contra! h
      unfold elapsed at h
      rw [if_pos h.le] at hlt
      exact lt_irrefl _ hlt
    · right
      have heq : i.val = C := by omega
      rw [elapsed, heq]
      linarith

end MGkQueue.Grid

