module

public import RecoveryScan
public import RankSearchName

@[expose] public section

/-!
# Executable transfer from the physical mean to the scalar service integral

The three load labels are shared with the forward evaluator. The integer
part of a noninteger load is recovered automatically. The procedure takes
a name of the finite physical mean and returns a name of the finite test
integral. It uses no convergence modulus for either quantity.
-/

open Filter Topology
open scoped ENNReal
namespace MGkQueue.RationalGrid
namespace Recovery

/-- At noninteger load the lower endpoint of the load bracket determines
the floor as soon as the upper endpoint certifies the strict inequality. -/
def between (d : Oracle) (k : ℕ) (W : Name) : Name := fun p =>
  let a := d 0 p
  if Mean.ready a then scan d k (Mean.lowerRank a) false W p else Box.fail

variable {D : Input} {d : Oracle} {k : ℕ} {W : Name}

lemma ready_eventually (hd : Presents d D) (ha : (⌊D.load⌋₊:ℝ) < D.load) :
    ∀ᶠ p in atTop, Mean.ready (d 0 p) := by
  have hn := load_spec hd
  filter_upwards [hn.ready, hn.lower.eventually (lt_mem_nhds ha),
    hn.upper.eventually (gt_mem_nhds (Nat.lt_floor_add_one D.load))] with p hp hl hu
  have hl' : (⌊D.load⌋₊:ℚ) < (d 0 p).lo := by exact_mod_cast hl
  have hf : ⌊D.load⌋₊ ≤ Mean.lowerRank (d 0 p) :=
    Nat.le_floor (hl'.le.trans (le_max_left _ _))
  have he := hu.trans_le (add_le_add (Nat.cast_le.mpr hf) le_rfl)
  exact ⟨hp, by exact_mod_cast he⟩

theorem between_spec (hd : Presents d D) (hs : D.load < capacity k)
    (ha : (⌊D.load⌋₊:ℝ) < D.load) (hw : Names W (normalizedMean D k))
    (hi : (fcfs k).meanWait ((fcfs k).stationary D) ≠ ⊤) :
    Names (between d k W) (D.testIntegral (k+1)).toReal := by
  have hc : Regime D ⌊D.load⌋₊ false :=
    ⟨(Nat.cast_nonneg _).trans_lt ha, rfl, by simp only [ha.ne', Bool.false_eq_true]⟩
  have hn := scan_spec hd hs hc hw hi
  have he (p : ℕ) (hp : Mean.ready (d 0 p)) :
      between d k W p = scan d k ⌊D.load⌋₊ false W p := by
    rw [between, if_pos hp, (Mean.ready_spec hd p hp).1]
  have hr := ready_eventually hd ha
  refine ⟨?_, ?_, hn.lower.congr' ?_, hn.upper.congr' ?_⟩
  · intro p hp
    by_cases h : Mean.ready (d 0 p)
    · rw [he p h] at hp ⊢
      exact hn.sound p hp
    · simp [between, h, Box.fail] at hp
  · filter_upwards [hr, hn.ready] with p hp ho
    rwa [he p hp]
  · filter_upwards [hr] with p hp
    rw [he p hp]
  · filter_upwards [hr] with p hp
    rw [he p hp]

end Recovery

/-- A rational interval name for the scalar service integral. Only
the load label, integrated tails, rate and physical mean are used. -/
def recoverIntegral (c : Mean.LoadCase) (d : Oracle) (K : ℕ) (rate w : Name) : Name :=
  let W := fun p => w p * rate p
  match c with
  | .zero => fun _ => Box.point 0
  | .between => Recovery.between d (K-1) W
  | .critical m => Recovery.scan d (K-1) m true W

variable {A : Data} {d : Oracle} {K : ℕ} {rate w I : Name} {c : Mean.LoadCase}

/-- Soundness and convergence of the inverse numerical transfer. -/
theorem recoverIntegral_spec (hK : 2 ≤ K) (hs : A.offered < (K:ℝ))
    (hd : Presents d A.input) (hr : Names rate A.rate) (hc : c.matchesLoad A.offered)
    (hi : A.expectedWait (A.stationaryFCFS K) ≠ ⊤)
    (hw : Names w (A.expectedWait (A.stationaryFCFS K)).toReal) :
    Names (recoverIntegral c d K rate w) (A.input.testIntegral K).toReal := by
  have hk : 0 < K := by omega
  have hs' := A.stable hk hs
  have hm := (A.wait_finite_units _).mp hi
  have he : Names (fun p => w p * rate p) (Recovery.normalizedMean A.input (K-1)) := by
    have hu := hw.mul hr
    rw [A.scaledMean_eq] at hu
    exact hu
  rw [← A.load_eq] at hc
  rw [← congrArg A.input.testIntegral (Nat.sub_add_cancel hk)]
  cases c with
  | zero =>
    change A.input.load = 0 at hc
    simp only [Input.testIntegral, if_pos hc, ENNReal.toReal_zero]
    exact Names.zero
  | between => exact Recovery.between_spec hd hs' hc he hm
  | critical m =>
    have hp : 0 < A.input.load := by rw [hc.2]; exact Nat.cast_pos.mpr hc.1
    have hf : ⌊A.input.load⌋₊ = m := by rw [hc.2, Nat.floor_natCast]
    have h : Recovery.Regime A.input m true := ⟨hp,hf,iff_of_true hc.2 rfl⟩
    exact Recovery.scan_spec hd hs' h he hm

/-- Recovery to any requested positive rational tolerance. -/
theorem recoverIntegral_eventually (hK : 2 ≤ K) (hs : A.offered < (K:ℝ))
    (hd : Presents d A.input) (hr : Names rate A.rate) (hc : c.matchesLoad A.offered)
    (hi : A.expectedWait (A.stationaryFCFS K) ≠ ⊤)
    (hw : Names w (A.expectedWait (A.stationaryFCFS K)).toReal)
    {ε : ℚ} (hε : 0 < ε) :
    ∀ᶠ p in atTop, Encloses (recoverIntegral c d K rate w p) (A.input.testIntegral K).toReal ε := by
  have hn := recoverIntegral_spec hK hs hd hr hc hi hw
  filter_upwards [hn.refines hε] with p hp
  exact ⟨hp.1,(hn.sound p hp.1).1,(hn.sound p hp.1).2,hp.2⟩

/-- Both reductions are executable transformations of rational names.
The finite-mean promise is equivalent to finiteness of the service test.
No procedure deciding either promise is part of this theorem. -/
theorem finite_name_reductions (hK : 2 ≤ K) (hs : A.offered < (K:ℝ))
    (hd : Presents d A.input) (hr : Names rate A.rate) (hc : c.matchesLoad A.offered) :
    (A.expectedWait (A.stationaryFCFS K) ≠ ⊤ ↔ A.input.testIntegral K ≠ ⊤) ∧
    (∀ I : Name, A.input.testIntegral K ≠ ⊤ → Names I (A.input.testIntegral K).toReal →
      Names (nameOfSearch (Mean.bounded c d I K rate))
        (A.expectedWait (A.stationaryFCFS K)).toReal) ∧
    (∀ w : Name, A.expectedWait (A.stationaryFCFS K) ≠ ⊤ →
      Names w (A.expectedWait (A.stationaryFCFS K)).toReal →
      Names (recoverIntegral c d K rate w) (A.input.testIntegral K).toReal) := by
  refine ⟨A.mean_criterion hK hs, ?_, fun _ hi hw => recoverIntegral_spec hK hs hd hr hc hi hw⟩
  intro I hi hI
  exact nameOfSearch_spec fun _ hε => (Mean.bounded_spec hK hs hd hr hc hi hI hε).2

end MGkQueue.RationalGrid

