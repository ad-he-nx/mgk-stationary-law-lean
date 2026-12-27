module

public import RationalSearch

@[expose] public section

/-!
Rational coefficients for the extended stationary mean and a certified
rational interval for the waiting tail. The searches below use Nat.find
with proofs of termination. No real number is inspected at runtime.
-/

open Filter Topology
open scoped ENNReal
namespace MGkQueue.RationalGrid

def node (n j : ℕ) : ℚ := ((j:ℚ)+1) * (1 / ((n:ℚ)+1))

/-- Right-endpoint sum in the units of the original queue. -/
def stage (d : Oracle) (k n : ℕ) (rate : Name) : Name :=
  fun p => Box.point (1 / ((n:ℚ)+1)) *
    Box.sum (fun j => Frontier.mergedTail d k n (fun _ => Box.point (node n j)) p) ((n+1)*(n+1)) / rate p

theorem stage_spec {A : Data} {d : Oracle} {rate : Name}
    (hd : Presents d A.input) (hr : Names rate A.rate) (K n : ℕ) :
    Names (stage d (K-1) n rate) (A.meanStage K n) := by
  let f := fun j => Frontier.mergedTail d (K-1) n (fun _ => Box.point (node n j))
  let g := fun j : ℕ => A.input.gridTail (K-1) n (((j:ℝ)+1) * (1 / ((n:ℝ)+1)))
  have hh (j : ℕ) : Names (f j) (g j) := by
    have hu := Frontier.mergedTail_spec hd (K-1) n (Names.point (node n j))
    simp only [node, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Rat.cast_div] at hu
    exact hu
  have hc : Names (fun _ => Box.point (1 / ((n:ℚ)+1))) (1 / ((n:ℝ)+1)) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast] using
      Names.point (1 / ((n:ℚ)+1))
  have hs := Names.sum (f := f) (g := g) ((n+1)*(n+1)) (fun j _ => hh j)
  exact (hc.mul hs).div hr A.positive

/-- Rational test used when extracting the nth coefficient. -/
def fine (b : Name) (ε : ℚ) (p : ℕ) : Prop :=
  (b p).ok = true ∧ (b p).hi - (b p).lo < ε

instance (b : Name) (ε : ℚ) (p : ℕ) : Decidable (fine b ε p) := by
  unfold fine
  infer_instance

def enclose (b : Name) (ε : ℚ) (h : ∃ p, fine b ε p) := b (Nat.find h)

theorem enclose_spec {b : Name} {x : ℝ} (hb : Names b x) (ε : ℚ) (h : ∃ p, fine b ε p) :
    Encloses (enclose b ε h) x ε := by
  have hs := Nat.find_spec h
  have he := hb.sound _ hs.1
  exact ⟨hs.1,he.1,he.2,hs.2⟩

/-- A fixed precision schedule for the finite means. -/
def tolerance (n : ℕ) : ℚ := 1 / ((n:ℚ)+1)
lemma tolerance_pos (n : ℕ) : 0 < tolerance n := by unfold tolerance; positivity
lemma tolerance_limit : Tendsto (fun n => (tolerance n:ℝ)) atTop (𝓝 0) := by
  simpa only [tolerance, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast] using
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- The termination contract contains no numerical values from the stationary process. -/
def Refines (d : Oracle) (k : ℕ) (rate : Name) : Prop :=
  ∀ n : ℕ, ∃ p, fine (stage d k n rate) (tolerance n) p

theorem refines_of_input {A : Data} {d : Oracle} {rate : Name}
    (hd : Presents d A.input) (hr : Names rate A.rate) (K : ℕ) :
    Refines d (K-1) rate :=
  fun n => ((stage_spec hd hr K n).refines (tolerance_pos n)).exists

/-- A computable rational lower estimate, potentially negative before taking maxima. -/
def estimate (d : Oracle) (k : ℕ) (rate : Name) (h : Refines d k rate) (n : ℕ) : ℚ :=
  (enclose (stage d k n rate) (tolerance n) (h n)).lo

theorem estimate_spec {A : Data} {d : Oracle} {rate : Name}
    (hd : Presents d A.input) (hr : Names rate A.rate) (K : ℕ)
    (h : Refines d (K-1) rate) (n : ℕ) :
    A.meanStage K n - tolerance n ≤ (estimate d (K-1) rate h n : ℝ) ∧
      (estimate d (K-1) rate h n : ℝ) ≤ A.meanStage K n := by
  obtain ⟨_,hl,hu,hw⟩ := enclose_spec (stage_spec hd hr K n) _ (h n)
  have he := (Rat.cast_lt (K := ℝ)).mpr hw
  rw [Rat.cast_sub] at he
  unfold estimate
  exact ⟨by linarith only [hu, he], hl⟩


/-- Running maxima are taken in ℚ. -/
def peak (s : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => max (peak s n) (s n)

def delta (s : ℕ → ℚ) (n : ℕ) := peak s (n+1) - peak s n

lemma peak_cast (s : ℕ → ℚ) (n : ℕ) :
    (peak s n:ℝ) = running (fun j => (s j:ℝ)) n := by
  induction n with
  | zero => simp [peak, running]
  | succ n ih => rw [peak, Rat.cast_max, ih, running]

lemma delta_cast (s : ℕ → ℚ) (n : ℕ) :
    (delta s n:ℝ) = increase (fun j => (s j:ℝ)) n := by
  rw [delta, Rat.cast_sub, peak_cast, peak_cast, increase]

lemma delta_nn (s : ℕ → ℚ) (n : ℕ) : 0 ≤ delta s n := by
  unfold delta
  rw [peak]
  exact sub_nonneg.mpr (le_max_left _ _)

/-- The lower approximation converges in [0,∞] even if the answer is infinite. -/
theorem estimate_limit {K : ℕ} {A : Data} {d : Oracle} {rate : Name} {δ : ℕ → ℝ}
    (E : Evaluation K A δ) (hd : Presents d A.input) (hr : Names rate A.rate)
    (h : Refines d (K-1) rate) :
    Tendsto (fun n => ENNReal.ofReal (estimate d (K-1) rate h n)) atTop
      (𝓝 (A.expectedWait (A.stationaryFCFS K))) := by
  have he := ENNReal.tendsto_ofReal tolerance_limit
  rw [ENNReal.ofReal_zero] at he
  have hl := ENNReal.Tendsto.sub E.diagonalLimit he (.inr ENNReal.zero_ne_top)
  rw [tsub_zero] at hl
  refine hl.squeeze E.diagonalLimit (fun n => ?_) (fun n =>
    ENNReal.ofReal_le_ofReal (estimate_spec hd hr K h n).2)
  dsimp only
  rw [← ENNReal.ofReal_sub _ (show (0:ℝ) ≤ tolerance n by exact_mod_cast (tolerance_pos n).le)]
  exact ENNReal.ofReal_le_ofReal (estimate_spec hd hr K h n).1

/-- All reported coefficients are rational and nonnegative. They can be
evaluated without deciding the convergence of the series. -/
structure MeanAnswer (s : ℕ → ℚ) (w : ℝ≥0∞) : Prop where
  positive : ∀ n : ℕ, 0 ≤ delta s n
  identity : w = ∑' n, ENNReal.ofReal (delta s n)
  partialSum : ∀ n, (∑ j ∈ Finset.range n, delta s j) = peak s n
  monotone : Monotone (peak s)
  lower : ∀ n, ENNReal.ofReal (peak s n) ≤ w
  tends : Tendsto (fun n => ENNReal.ofReal (peak s n)) atTop (𝓝 w)
  diverges : w = ⊤ ↔ ∀ B : ℝ, ∃ n, B < (peak s n:ℝ)

theorem meanAnswer {K : ℕ} {A : Data} {d : Oracle} {rate : Name} {δ : ℕ → ℝ}
    (E : Evaluation K A δ) (hd : Presents d A.input) (hr : Names rate A.rate)
    (h : Refines d (K-1) rate) :
    MeanAnswer (estimate d (K-1) rate h) (A.expectedWait (A.stationaryFCFS K)) := by
  let s := estimate d (K-1) rate h
  let r := fun j => (s j:ℝ)
  have hl (n : ℕ) : ENNReal.ofReal (r n) ≤ A.expectedWait (A.stationaryFCFS K) :=
    (ENNReal.ofReal_le_ofReal (estimate_spec hd hr K h n).2).trans (E.stage n).2
  have ht := estimate_limit E hd hr h
  refine ⟨delta_nn _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [delta_cast]
    exact positive_series hl ht
  · intro n
    unfold delta
    rw [Finset.sum_range_sub, peak, sub_zero]
  · exact monotone_nat_of_le_succ (fun n => sub_nonneg.mp (delta_nn s n))
  · intro n
    rw [peak_cast]
    exact running_le hl n
  · simp_rw [peak_cast]
    exact running_limit hl ht
  · simp_rw [peak_cast]
    exact running_top_iff hl ht

end MGkQueue.RationalGrid
