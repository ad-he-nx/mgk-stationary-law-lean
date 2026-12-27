module

public import RankGridTable
public import BoxError

@[expose] public section

/-!
A finite rational check which can be run on a proposed certificate, and a
bounded exhaustive search. Soundness holds at every fuel setting. Successful
termination for all large enough fuel follows from stability and convergence
of the supplied interval names. We make no efficiency claim for enumeration.
-/

open Filter Topology
namespace MGkQueue.RationalGrid

def Box.fail : Box := ⟨0, 0, false⟩

/-- Defer construction of the grid until both scalar checks pass. -/
def combine (ε : ℚ) (s e : Box) (fine : Unit → Box) : Box :=
  if s.ok = true ∧ s.hi < 1/2 ∧ e.ok = true ∧ e.hi < ε then
    let l := fine ()
    ⟨l.lo, l.hi + e.hi, l.ok && decide (l.hi + e.hi - l.lo < ε)⟩
  else Box.fail

def Encloses (b : Box) (x : ℝ) (ε : ℚ) : Prop :=
  b.ok = true ∧ (b.lo:ℝ) ≤ x ∧ x ≤ (b.hi:ℝ) ∧ b.hi - b.lo < ε

lemma combine_ok {ε : ℚ} {s e : Box} {g : Unit → Box}
    (ho : (combine ε s e g).ok = true) :
    s.ok = true ∧ s.hi < 1/2 ∧ e.ok = true ∧ e.hi < ε ∧
    (g ()).ok = true ∧ (g ()).hi + e.hi - (g ()).lo < ε ∧
    (combine ε s e g).lo = (g ()).lo ∧ (combine ε s e g).hi = (g ()).hi + e.hi := by
  unfold combine at *
  split at ho
  · rename_i h
    rw [if_pos h]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,ho.1,ho.2,rfl,rfl⟩
  · cases ho

lemma combine_ready {s e l : Name} {S E L : ℝ}
    (hs : Names s S) (he : Names e E) (hl : Names l L) {ε : ℚ}
    (hS : S < 1/2) (hE : E < ε) :
    ∀ᶠ p in atTop, (combine ε (s p) (e p) (fun _ => l p)).ok = true := by
  have hw : Tendsto (fun p => ((l p).hi:ℝ) + (e p).hi - (l p).lo) atTop (𝓝 E) := by
    simpa only [add_sub_cancel_left] using! (hl.upper.add he.upper).sub hl.lower
  filter_upwards [hs.ready, he.ready, hl.ready, hs.upper.eventually (gt_mem_nhds hS),
    he.upper.eventually (gt_mem_nhds hE), hw.eventually (gt_mem_nhds hE)]
    with p hu hv hz hs' he' hw'
  have h₁ : (s p).hi < (1:ℚ)/2 := by
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    exact hs'
  have h₂ : (e p).hi < ε := by exact_mod_cast he'
  have h₃ : (l p).hi + (e p).hi - (l p).lo < ε := by exact_mod_cast hw'
  rw [combine, if_pos ⟨hu,h₁,hv,h₂⟩]
  exact (Bool.and_eq_true _ _).mpr ⟨hz,decide_eq_true h₃⟩

/-- Every input tuple is visited at some finite index. -/
def candidate (d : Oracle) (k : ℕ) (x : Name) (ε : ℚ) (j : ℕ) : Box :=
  let (a,b) := Nat.unpair j
  let (q,h) := Nat.unpair a
  let (n,p) := Nat.unpair b
  combine ε (test d k q h p) (error d k q h n p) (fun _ => Frontier.mergedTail d k n x p)

def seek (f : ℕ → Box) : ℕ → Option Box
  | 0 => none
  | n+1 => let b := f n
           if b.ok then some b else seek f n

lemma seek_output {f : ℕ → Box} {fuel : ℕ} {b : Box} (ho : seek f fuel = some b) :
    ∃ j, f j = b ∧ b.ok = true := by
  induction fuel with
  | zero => cases ho
  | succ n ih =>
    rw [seek] at ho
    split at ho
    · rename_i h
      cases ho
      exact ⟨n,rfl,h⟩
    · exact ih ho

lemma seek_success {f : ℕ → Box} {j : ℕ} (h : (f j).ok = true) :
    ∀ᶠ fuel in atTop, ∃ b, seek f fuel = some b := by
  filter_upwards [eventually_gt_atTop j] with fuel ht
  induction fuel with
  | zero => omega
  | succ n ih =>
    rw [seek]
    split
    · exact ⟨_,rfl⟩
    · rename_i h'
      have hne : j ≠ n := by rintro rfl; exact h' h
      exact ih (by omega)


variable {d : Oracle} {D : Input} {k : ℕ} {x : Name} {t : ℝ} {ε : ℚ}

theorem certify {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (M : Model k X) (hd : Presents d D) (hs : D.load < capacity k) (hx : Names x t)
    (ht : 0 ≤ t) (q h n p : ℕ)
    (ho : (combine ε (test d k q h p) (error d k q h n p) (fun _ => Frontier.mergedTail d k n x p)).ok = true) :
    Encloses (combine ε (test d k q h p) (error d k q h n p) (fun _ => Frontier.mergedTail d k n x p))
      (M.waitTail (M.stationary D) t) ε := by
  obtain ⟨hu,hu',hv,_,hw,hw',hl,hr⟩ := combine_ok ho
  have hh : ((test d k q h p).hi:ℝ) < 1 / 2 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr hu'
  have h₁ := ((test_spec hd hs q h).sound p hu).2.trans hh.le
  have h₂ := ((error_spec hd hs q h n).sound p hv).2
  obtain ⟨_,hl',hr'⟩ := (TailOnly.table D M hs h₁).bounds n ht
  obtain ⟨ha,hb⟩ := (Frontier.mergedTail_spec hd k n hx).sound p hw
  refine ⟨ho, ?_⟩
  rw [hl, hr, Rat.cast_add]
  exact ⟨ha.trans hl', hr'.trans (add_le_add hb h₂), hw'⟩

theorem candidate_sound {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (M : Model k X) (hd : Presents d D) (hs : D.load < capacity k) (hx : Names x t)
    (ht : 0 ≤ t) (j : ℕ) (ho : (candidate d k x ε j).ok = true) :
    Encloses (candidate d k x ε j) (M.waitTail (M.stationary D) t) ε := by
  unfold candidate at *
  generalize Nat.unpair j = z at *
  obtain ⟨a,b⟩ := z
  dsimp only at ho ⊢
  generalize Nat.unpair a = u at *
  generalize Nat.unpair b = v at *
  obtain ⟨q,h⟩ := u
  obtain ⟨n,p⟩ := v
  exact certify M hd hs hx ht q h n p ho

theorem candidate_exists (hd : Presents d D) (hs : D.load < capacity k) (hx : Names x t)
    (hε : 0 < ε) : ∃ j, (candidate d k x ε j).ok = true := by
  obtain ⟨q,h,hh⟩ := D.levelBound_nat k hs
  rw [← TailOnly.test_eq] at hh
  have he : (0:ℝ) < ε := by exact_mod_cast hε
  obtain ⟨n,hn⟩ := ((TailOnly.error_limit D k q h).eventually (gt_mem_nhds he)).exists
  obtain ⟨p,hp⟩ := (combine_ready (test_spec hd hs q h) (error_spec hd hs q h n)
    (Frontier.mergedTail_spec hd k n hx) hh hn).exists
  refine ⟨Nat.pair (Nat.pair q h) (Nat.pair n p), ?_⟩
  simpa only [candidate, Nat.unpair_pair] using! hp

/-- Executable rational search in physical units. The final parameter is
a budget. A result of none asks for a larger budget. -/
def probability (d : Oracle) (K : ℕ) (rate time : Name) (ε : ℚ) : ℕ → Option Box :=
  seek (candidate d (K-1) (fun p => rate p * time p) ε)

/-- Any reported box is sound. For any strictly positive tolerance, every
sufficiently large budget yields a box. -/
theorem probability_spec (K : ℕ) (hK : 2 ≤ K) (A : Data) (hs : A.offered < (K:ℝ))
    (hd : Presents d A.input) {rate : Name} (ha : Names rate A.rate)
    (hx : Names x t) (ht : 0 ≤ t) (hε : 0 < ε) :
    (∀ fuel b, probability d K rate x ε fuel = some b → Encloses b (A.strictTail K t) ε) ∧
    ∀ᶠ fuel in atTop, ∃ b, probability d K rate x ε fuel = some b := by
  have hs' := A.stable (K:=K) (by omega) hs
  constructor
  · intro fuel b hb
    obtain ⟨j,rfl,hj⟩ := seek_output hb
    have hh := candidate_sound (fcfs (K-1)) hd hs' (ha.mul hx) (mul_nonneg A.positive.le ht) j hj
    rw [A.waitTail_units] at hh
    exact hh
  · obtain ⟨j,hj⟩ := candidate_exists hd hs' (ha.mul hx) hε
    exact seek_success hj

end MGkQueue.RationalGrid
