module

public import RankBoxSearch
public import RationalMean

@[expose] public section

/-!
# Convert any rational enclosure search to an interval name

Precision p uses budget p and requests successively weaker tolerances.
This removes the need to know any witness of termination at runtime.
The conversion applies both to waiting tails and to all mean plans.
-/

open Filter Topology
open scoped ENNReal
namespace MGkQueue.RationalGrid

abbrev Search := ℚ → ℕ → Option Box

def Solves (f : Search) (x : ℝ) : Prop :=
  ∀ ε : ℚ, 0 < ε →
    (∀ p b, f ε p = some b → Encloses b x ε) ∧
    ∀ᶠ p in atTop, ∃ b, f ε p = some b

def descend (f : Search) (p : ℕ) : ℕ → Box
  | 0 => (f (tolerance 0) p).getD Box.fail
  | n+1 => match f (tolerance (n+1)) p with
    | some b => b
    | none => descend f p n

def nameOfSearch (f : Search) : Name := fun p => descend f p p

variable {f : Search} {x : ℝ} (hf : Solves f x)
include hf

private theorem descend_sound (p n : ℕ) (ho : (descend f p n).ok = true) :
    ((descend f p n).lo:ℝ) ≤ x ∧ x ≤ ((descend f p n).hi:ℝ) := by
  induction n with
  | zero =>
    rw [descend] at ho ⊢
    cases he : f (tolerance 0) p with
    | none => rw [he] at ho; cases ho
    | some b =>
      have h := (hf _ (tolerance_pos 0)).1 p b he
      exact ⟨h.2.1,h.2.2.1⟩
  | succ n ih =>
    rw [descend] at ho ⊢
    cases he : f (tolerance (n+1)) p with
    | none => rw [he] at ho; exact ih ho
    | some b =>
      have h := (hf _ (tolerance_pos _)).1 p b he
      exact ⟨h.2.1,h.2.2.1⟩

private theorem descend_width {m p : ℕ} (hm : ∃ b, f (tolerance m) p = some b)
    {n : ℕ} (hn : m ≤ n) : Encloses (descend f p n) x (tolerance m) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    obtain ⟨b,hb⟩ := hm
    rw [descend, hb]
    exact (hf _ (tolerance_pos 0)).1 p b hb
  | succ n ih =>
    rw [descend]
    cases he : f (tolerance (n+1)) p with
    | none =>
      have hne : m ≠ n+1 := by
        rintro rfl
        simp [he] at hm
      exact ih (by omega)
    | some b =>
      obtain ⟨ho,hl,hu,hw⟩ := (hf _ (tolerance_pos _)).1 p b he
      have ht : tolerance (n+1) ≤ tolerance m := by
        unfold tolerance
        exact one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hn) le_rfl)
      exact ⟨ho,hl,hu,hw.trans_le ht⟩

theorem nameOfSearch_eventually (m : ℕ) :
    ∀ᶠ p in atTop, Encloses (nameOfSearch f p) x (tolerance m) := by
  filter_upwards [eventually_ge_atTop m, (hf _ (tolerance_pos m)).2] with p hp hb
  exact descend_width hf hb hp

theorem nameOfSearch_spec : Names (nameOfSearch f) x := by
  have he := nameOfSearch_eventually hf 0
  refine ⟨fun p => descend_sound hf p p, he.mono (fun _ hp => hp.1),
    tendsto_order.mpr ⟨?_,?_⟩, tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro y hy
    obtain ⟨m,hm⟩ := (tolerance_limit.eventually (gt_mem_nhds (sub_pos.mpr hy))).exists
    filter_upwards [nameOfSearch_eventually hf m] with p hp
    have hu := (Rat.cast_lt (K := ℝ)).mpr hp.2.2.2
    rw [Rat.cast_sub] at hu
    linarith only [hm,hu,hp.2.2.1]
  · intro y hy
    exact he.mono (fun _ hp => hp.2.1.trans_lt hy)
  · intro y hy
    exact he.mono (fun _ hp => hy.trans_le hp.2.2.1)
  · intro y hy
    obtain ⟨m,hm⟩ := (tolerance_limit.eventually (gt_mem_nhds (sub_pos.mpr hy))).exists
    filter_upwards [nameOfSearch_eventually hf m] with p hp
    have hu := (Rat.cast_lt (K := ℝ)).mpr hp.2.2.2
    rw [Rat.cast_sub] at hu
    linarith only [hm,hu,hp.2.1]

omit hf
theorem probability_name {K : ℕ} (hK : 2 ≤ K) {A : Data} (hs : A.offered < (K:ℝ))
    {d : Oracle} (hd : Presents d A.input) {rate : Name} (ha : Names rate A.rate)
    {time : Name} (ht : Names time x) (hx : 0 ≤ x) :
    Names (nameOfSearch (probability d K rate time)) (A.strictTail K x) :=
  nameOfSearch_spec fun _ hε => probability_spec K hK A hs hd ha ht hx hε

theorem Mean.search_name {A : Data} {d : Oracle} {K : ℕ} {P : Mean.Plan} {rate : Name}
    {g : ℕ → ℝ} {w : ℕ → ℕ → ℕ → ℕ → ℝ}
    (hK : 0 < K) (hs : A.offered < (K:ℝ)) (hd : Presents d A.input)
    (hr : Names rate A.rate) (hv : Mean.Valid P A.input (K-1) g w) :
    Names (nameOfSearch (Mean.search P d K rate)) (A.expectedWait (A.stationaryFCFS K)).toReal :=
  nameOfSearch_spec fun _ hε => (Mean.search_spec hK hs hd hr hv hε).2

end MGkQueue.RationalGrid
