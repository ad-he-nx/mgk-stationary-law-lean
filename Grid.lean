module

public import GridWeights
public import GridPath

@[expose] public section

/-!
# A finite lower sum and a certified error at every threshold

`lower` starts with all servers idle and recurses on the number of
remaining arrivals. Each nonterminal step branches over finitely many
service and gap nodes. The terminal step branches over service nodes
only, using the exact exponential gap formula. All branch coefficients
are explicit in terms of the excess expectations of the service law
and exponentials.

`lower_spec` compares this sum to the true waiting probability after
a finite number of arrivals. Its bound is independent of the threshold,
including threshold zero. The comparison holds for any model that
projects to the Kiefer--Wolfowitz workload recursion.
-/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace MGkQueue.Grid

variable {k N C : ℕ} {h x : ℝ}

/-- The finite recursion with `m+1` arrivals left, where `m` is the
natural number argument. `C` is kept fixed across the recursion. -/
def run (D : Input) (h : ℝ) (N C : ℕ) (x : ℝ) : ℕ → Work k → ℝ
  | 0 => fun q =>
      mix (2*N) (serviceLevels D h N) fun i =>
        smooth x (bottom q (service h i.val))
  | m+1 => fun q =>
      mix (2*N) (serviceLevels D h N) fun i =>
        mix C (gapLevels h C) fun j =>
          run D h N C x m (kw q (service h i.val, elapsed h j.val))

/-- Lower sum at scaled waiting threshold `x` from the empty state.
As in `MGkQueue.Model`, the number of servers is `k+1`. -/
def lower (k : ℕ) (D : Input) (h : ℝ) (N n : ℕ) (x : ℝ) : ℝ :=
  match n with
  | 0 => 0
  | m+1 => run D h N ((m+1)*N) x m (idle k)

lemma run_meas (D : Input) (h : ℝ) (N C m : ℕ) (q : Work k) :
    Measurable (fun x => run D h N C x m q) := by
  induction m generalizing q with
  | zero =>
    simp only [run]
    apply mix_meas
    intro i
    unfold smooth excess
    fun_prop
  | succ m ih =>
    simp only [run]
    apply mix_meas
    intro i
    apply mix_meas
    intro j
    exact ih _

theorem lower_meas (k : ℕ) (D : Input) (h : ℝ) (N n : ℕ) :
    Measurable (lower k D h N n) := by
  cases n with
  | zero => exact measurable_const
  | succ m => exact run_meas D h N ((m+1)*N) m (idle k)

/-! ## One-step error accounting -/

/-- Each mark costs at most `h`, each rounded gap at most `h`.
The expectation of `Y / (N*h)` accounts for a service above the cap. -/
def error (D : Input) (h : ℝ) (N : ℕ) := 2*h + D.load / ((N:ℝ)*h)

lemma error_nn (D : Input) (hh : 0 < h) (N : ℕ) : 0 ≤ error D h N := by
  unfold error
  have := D.load_nn
  positivity

lemma service_compare (D : Input) (hh : 0 < h) {f : ℝ → ℝ} (hf : Integrable f D.G)
    (g : Fin (2*N+1) → ℝ) (b : ℝ)
    (hc : ∀ s (i : Fin (2*N+1)), serviceProfile h N (i.val+1) s <
      serviceProfile h N i.val s →
      Bounds (g i) (f s) (b + size s / ((N:ℝ)*h))) :
    Bounds (mix (2*N) (serviceLevels D h N) g) (∫ s, f s ∂D.G)
      (b + D.load / ((N:ℝ)*h)) := by
  have he := (service_levels D hh N).compare hf
    ((integrable_const b).add (D.finiteMean.div_const ((N:ℝ)*h))) g hc
  change Bounds _ _ (∫ s, b + size s / ((N:ℝ)*h) ∂D.G) at he
  rw [integral_add (integrable_const _) (D.finiteMean.div_const _), avg_const, integral_div] at he
  exact he

/-- At the final insertion compare the two post-arrival minima, then
use the Lipschitz bound on the conditional probability. The cap error
requires only the first moment. -/
lemma last_compare (D : Input) (hh : 0 < h) (hN : 0 < N) (hx : 0 ≤ x)
    {q v : Work k} (hq : q ≤ v) {d : ℝ} (hd : 0 ≤ d)
    (hv : ∀ i, v.val i ≤ q.val i + d) (C : ℕ) :
    Bounds (run D h N C x 0 q) (future D x 1 v) (d + error D h N) := by
  rw [run, future_one D hx, error, ← add_assoc]
  apply service_compare D hh (future_one_int D hx v)
  intro s i hi
  obtain ⟨hy, _, hgood⟩ := service_support hh s i hi
  have hp := post_le hq hy
  have hR : 0 < (N:ℝ)*h := by positivity
  have hfrac : 0 ≤ size s / ((N:ℝ)*h) := div_nonneg (size_nn _) hR.le
  refine ⟨smooth_nn _ _, smooth_mono x (ranked_mono hp 0), ?_⟩
  by_cases hs : size s ≤ (N:ℝ)*h
  · have hm := rank_shift (post_shift hv hh.le (hgood hs)) 0
    exact (smooth_shift x (add_nonneg hd hh.le) hm).trans (add_le_add le_rfl (by linarith))
  · have hbig := (one_le_div hR).mpr (le_of_not_ge hs)
    have hnn := smooth_nn x (bottom q (service h i.val))
    exact (smooth_le _ _).trans (by linarith)


lemma gap_compare (D : Input) (hh : 0 < h) (x : ℝ) (v : Work k) (s : ℝ) (m : ℕ)
    (g : Fin (C+1) → ℝ) (b : ℝ)
    (hc : ∀ t (j : Fin (C+1)), gapProfile h C (j.val+1) t < gapProfile h C j.val t →
      Bounds (g j) (future D x m (kw v (s,t))) b) :
    Bounds (mix C (gapLevels h C) g) (∫ t, future D x m (kw v (s,t)) ∂gap) b := by
  have he := (gap_levels hh C).compare (future_gap_int D x m v s)
    (integrable_const b) g hc
  rwa [avg_const] at he

/-! ## Comparison over the whole finite horizon -/

/-- The rounded state `q` is below the true state `v` and initially
within `d` of it in every coordinate. The clearance condition reserves
enough space for all `m+1` remaining rounded services. -/
theorem run_compare (D : Input) (hh : 0 < h) (hN : 0 < N) (hx : 0 ≤ x)
    (m : ℕ) {q v : Work k} (hq : q ≤ v) {d : ℝ} (hd : 0 ≤ d)
    (hv : ∀ i, v.val i ≤ q.val i + d)
    (hcap : ∀ i, q.val i + ((m:ℝ)+1)*((N:ℝ)*h) ≤ (C:ℝ)*h) :
    Bounds (run D h N C x m q) (future D x (m+1) v)
      (d + ((m:ℝ)+1)*error D h N) := by
  induction m generalizing q v d with
  | zero =>
    rw [Nat.cast_zero, zero_add (1:ℝ), one_mul]
    exact last_compare D hh hN hx hq hd hv C
  | succ m ih =>
    let b := d + 2*h + ((m:ℝ)+1)*error D h N
    have e : d + (((m+1:ℕ):ℝ)+1)*error D h N =
        b + D.load / ((N:ℝ)*h) := by
      unfold b error
      rw [Nat.cast_add, Nat.cast_one]
      ring
    rw [run, future_step, e]
    apply service_compare D hh (future_step_int D x (m+1) v)
    intro s i hi
    obtain ⟨hy, hyR, hgood⟩ := service_support hh s i hi
    apply gap_compare D hh x v s (m+1)
    intro t j hj
    obtain ⟨ht, htC⟩ := gap_support hh t j hj
    have hR : 0 < (N:ℝ)*h := by positivity
    have hL : 0 ≤ ((m:ℝ)+1)*((N:ℝ)*h) := by positivity
    have hcap' : ∀ i, q.val i + (((m:ℝ)+1)*((N:ℝ)*h) + (N:ℝ)*h) ≤ (C:ℝ)*h := by
      intro i
      have hh' := hcap i
      rw [Nat.cast_add, Nat.cast_one] at hh'
      linarith
    obtain ⟨hq', hroom⟩ := kw_order hq hy hyR hL hcap' htC
    -- A large service does not affect the lower comparison. For
    -- the upper estimate on such a branch we will use probability ≤ 1.
    let a := if size s ≤ (N:ℝ)*h then h else size s
    have ha : 0 ≤ a := by
      unfold a
      split
      · exact hh.le
      · exact size_nn _
    have hs : size s ≤ size (service h i.val) + a := by
      unfold a
      split
      · exact hgood ‹_›
      · exact le_add_of_nonneg_left (size_nn _)
    have hd' := add_nonneg (add_nonneg hd ha) hh.le
    have hp := ih hq' hd' (kw_shift hd ha hh.le hv hs ht) hroom
    refine ⟨hp.nonneg, hp.lower, ?_⟩
    by_cases hsmall : size s ≤ (N:ℝ)*h
    · have hslack : 0 ≤ size s / ((N:ℝ)*h) := div_nonneg (size_nn _) hR.le
      apply hp.upper.trans
      apply add_le_add le_rfl
      unfold a b
      rw [if_pos hsmall]
      linarith
    · have hbig := (one_le_div hR).mpr (le_of_not_ge hsmall)
      have hb : 0 ≤ b := by
        unfold b
        have := error_nn D hh N
        positivity
      exact (future_le _ _ _ _).trans
        (hbig.trans (le_add_of_nonneg_of_le hp.nonneg (le_add_of_nonneg_left hb)))

/-- The comparison applies to the actual law of the arrival chain,
not just a recursively specified integral. No load or second-moment
hypothesis is needed for this finite-horizon estimate. -/
theorem lower_spec {k : ℕ} {X : Type*} [MeasurableSpace X] (M : Model k X) (D : Input)
    {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 0 < N) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    let p := ∫ v, above x (M.W v) ∂M.law D n
    0 ≤ lower k D h N n x ∧ lower k D h N n x ≤ p ∧
      p ≤ lower k D h N n x + n * (2*h + D.load / (N*h)) := by
  dsimp only
  rw [← future_idle M D x n]
  cases n with
  | zero =>
    simp [lower, future, idle, above, not_lt.mpr hx]
  | succ m =>
    have hcap : ∀ i, (idle k).val i + ((m:ℝ)+1)*((N:ℝ)*h) ≤ (((m+1)*N:ℕ):ℝ)*h := by
      intro i
      simp only [idle, zero_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      exact le_of_eq (mul_assoc _ _ _).symm
    have hp := run_compare D hh hN hx m (q := idle k) (v := idle k) le_rfl
      (d := 0) le_rfl (fun _ => le_add_of_nonneg_right le_rfl) hcap
    rw [zero_add, error] at hp
    rw [Nat.cast_add, Nat.cast_one]
    exact ⟨hp.nonneg, hp.lower, hp.upper⟩

end MGkQueue.Grid

