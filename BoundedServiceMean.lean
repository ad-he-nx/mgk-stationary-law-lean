module

public import BoundedServiceSupport

@[expose] public section

/-!
# A finite mean name without an integer-load test

If the discarded integral of d itself is controlled, the power estimate
with prefix size K−1 is valid throughout the stable region. Find one
rational slope between the offered load divided by K and 1, using the
first successful upper bound on d(0). This includes zero and all integer
loads without needing to distinguish them.
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal
namespace MGkQueue.RationalGrid
namespace Service

/-- Keep the first successful certificate in a finite search. -/
def first (gate : ℕ → Bool) : ℕ → Option ℕ
  | 0 => if gate 0 then some 0 else none
  | n+1 => match first gate n with
      | some i => some i
      | none => if gate (n+1) then some (n+1) else none

def select (gate : ℕ → Bool) (f : ℕ → Name) : Name := fun p =>
  match first gate p with
  | some i => f i p
  | none => Box.fail

variable {gate : ℕ → Bool} {i p : ℕ}

lemma first_sound (h : first gate p = some i) : gate i = true := by
  induction p with
  | zero =>
    rw [first] at h
    split at h
    · simpa only [← Option.some.inj h] using! ‹gate 0 = true›
    · cases h
  | succ p ih =>
    rw [first] at h
    cases he : first gate p with
    | none =>
      simp only [he] at h
      split at h
      · simpa only [← Option.some.inj h] using! ‹gate (p+1) = true›
      · cases h
    | some j =>
      rw [he] at h
      exact ih (he.trans h)

lemma first_fixed (h : first gate p = some i) {n : ℕ} (hn : p ≤ n) :
    first gate n = some i := by
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => rw [first, ih]

lemma first_exists (h : ∃ i, gate i = true) :
    ∃ i, gate i = true ∧ ∀ᶠ p in atTop, first gate p = some i := by
  obtain ⟨j,hj⟩ := h
  have he : ∃ i, first gate j = some i := by
    cases j with
    | zero => exact ⟨0, by rw [first, if_pos hj]⟩
    | succ j =>
      rw [first]
      cases first gate j with
      | none => exact ⟨j+1, if_pos hj⟩
      | some i => exact ⟨i,rfl⟩
  obtain ⟨i,hi⟩ := he
  exact ⟨i, first_sound hi, (eventually_ge_atTop j).mono (fun _ hn => first_fixed hi hn)⟩

theorem select_spec {f : ℕ → Name} {x : ℝ} (h : ∃ i, gate i = true)
    (hf : ∀ i, gate i = true → Names (f i) x) : Names (select gate f) x := by
  obtain ⟨i,hi,he⟩ := first_exists h
  have ha := hf i hi
  refine ⟨?_, ?_, ha.lower.congr' ?_, ha.upper.congr' ?_⟩
  · intro p hp
    cases hq : first gate p with
    | none => simp [select, hq, Box.fail] at hp
    | some q =>
      simp only [select, hq] at hp ⊢
      exact (hf q (first_sound hq)).sound p hp
  · filter_upwards [he,ha.ready] with p hp hv
    simpa only [select, hp] using! hv
  · filter_upwards [he] with p hp
    simp only [select, hp]
  · filter_upwards [he] with p hp
    simp only [select, hp]

def passes (d : Oracle) (K i : ℕ) :=
  (d 0 i).ok && decide ((d 0 i).hi < (K:ℚ))

def slope (d : Oracle) (K i : ℕ) := ((d 0 i).hi / (K:ℚ) + 1)/2

variable {D : Input} {d : Oracle} {K : ℕ}

lemma passes_exists (hd : Presents d D) (hs : D.load < (K:ℝ)) :
    ∃ i, passes d K i = true := by
  have hl := Recovery.load_spec hd
  obtain ⟨i,ho,hu⟩ := (hl.ready.and (hl.upper.eventually (gt_mem_nhds hs))).exists
  have h : (d 0 i).hi < (K:ℚ) := by exact_mod_cast hu
  exact ⟨i, (Bool.and_eq_true _ _).mpr ⟨ho, decide_eq_true h⟩⟩

lemma slope_spec (hK : 0 < K) (hd : Presents d D) (h : passes d K i = true) :
    0 < slope d K i ∧ slope d K i < 1 ∧ D.load / slope d K i < ((K-1:ℕ):ℝ)+1 := by
  obtain ⟨ho,hc⟩ := (Bool.and_eq_true _ _).mp h
  have hu : (d 0 i).hi < (K:ℚ) := of_decide_eq_true hc
  have hl := ((Recovery.load_spec hd).sound i ho).2
  have hn : 0 ≤ (d 0 i).hi := Rat.cast_nonneg.mp (D.load_nn.trans hl)
  have hk := (Nat.cast_pos (α := ℚ)).mpr hK
  have hθ : 0 < slope d K i := by unfold slope; positivity
  have ht := (div_lt_one hk).mpr hu
  have he : (d 0 i).hi < (K:ℚ)*slope d K i := by
    rw [mul_comm, ← div_lt_iff₀ hk, slope]
    linarith
  refine ⟨hθ, by unfold slope; linarith, (div_lt_iff₀ (Rat.cast_pos.mpr hθ)).mpr ?_⟩
  rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hK]
  exact hl.trans_lt (by exact_mod_cast he)

end Service


/-- Compute the mean without the load label from a bound on the integral
of d beyond the supplied cutoffs. The exponent in this estimate is one. -/
def meanFromTailArea (d : Oracle) (K : ℕ) (rate : Name) (C : TailControl) : Name :=
  Service.select (Service.passes d K) fun i =>
    nameOfSearch (Mean.search
      (Mean.powerPlan d (C.integrate d) (K-1) (K-1) (Service.slope d K i)) d K rate)

variable {A : Data} {d : Oracle} {K : ℕ} {rate : Name} {C : TailControl} {R : ℚ}

theorem meanFromTailArea_spec (hK : 0 < K) (hs : A.offered < (K:ℝ))
    (hd : Presents d A.input) (hr : Names rate A.rate) (hC : C.Valid A.input.tail) :
    A.expectedWait (A.stationaryFCFS K) ≠ ⊤ ∧
    Names (meanFromTailArea d K rate C) (A.expectedWait (A.stationaryFCFS K)).toReal := by
  have hn : ∀ x, 0 ≤ x → 0 ≤ A.input.tail x := fun x _ => A.input.rank_tail_nn x
  have he : A.input.tailPower (K-(K-1)) 0 = TailControl.area A.input.tail := by
    simp only [Input.tailPower, TailControl.area, show K-(K-1) = 1 by omega, pow_one]
  have hi : A.input.tailPower (K-(K-1)) 0 ≠ ⊤ := by
    rw [he]
    exact TailControl.finite hC A.input.rank_tail_anti hn
  have hI : Names (C.integrate d) (A.input.tailPower (K-(K-1)) 0).toReal := by
    rw [he]
    exact TailControl.integrate_spec hC A.input.rank_tail_anti hn hd
  have hu := Service.passes_exists hd (A.load_eq.trans_lt hs)
  have he' (i : ℕ) (hp : Service.passes d K i = true) :=
    Service.slope_spec hK hd hp
  have hg (i : ℕ) (hp : Service.passes d K i = true) {ε : ℚ} (hε : 0 < ε) :=
    Mean.power_search_spec hK hs hd hr (m := K-1) (by omega)
      (he' i hp).1 (he' i hp).2.1 (by rw [← A.load_eq]; exact (he' i hp).2.2) hi hI hε
  obtain ⟨i,hp⟩ := hu
  exact ⟨(hg i hp (show (0:ℚ) < 1 by norm_num)).1,
    Service.select_spec ⟨i,hp⟩ (fun j hj => nameOfSearch_spec fun _ hε => (hg j hj hε).2)⟩

/-- Rational name of the mean from the integrated service tails and
a known upper bound on the normalized service Y = λS. -/
def meanFromScaledBound (d : Oracle) (K : ℕ) (rate : Name) (R : ℚ) : Name :=
  meanFromTailArea d K rate (TailControl.support R)

theorem meanFromScaledBound_spec (hK : 0 < K) (hs : A.offered < (K:ℝ))
    (hd : Presents d A.input) (hr : Names rate A.rate)
    (hR : 0 ≤ R) (hu : A.input.tail R = 0) :
    A.expectedWait (A.stationaryFCFS K) ≠ ⊤ ∧
    Names (meanFromScaledBound d K rate R) (A.expectedWait (A.stationaryFCFS K)).toReal :=
  meanFromTailArea_spec hK hs hd hr
    (TailControl.support_spec hR fun _ hx => A.input.tail_zero_above hu hx)

end MGkQueue.RationalGrid

