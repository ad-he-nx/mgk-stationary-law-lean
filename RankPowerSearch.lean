module

public import RankBoxSearch

@[expose] public section

/-!
# Certified mean search with the power-tail input integral

For a fixed m the user may supply an interior rational θ, or let the
automatic search infer both numbers from the load enclosure. The automatic
search terminates off integer load and at zero load. Its only inputs beyond
the tail evaluator are a tolerance, a search budget, and a name for the
finite scalar integral ∫ d(x)^(K−⌊a⌋) dx.
-/

open Filter Topology
open scoped ENNReal
namespace MGkQueue.RationalGrid.Mean

def powerPlan (d : Oracle) (I : Name) (k m : ℕ) (θ : ℚ) : Plan where
  margin := fun H p => Box.point (m+1:ℚ) - coefficient d (k+1-m) θ (H+1) p
  width := fun q h => spread d I k q h m θ

variable {d : Oracle} {I : Name} {D : Input} {k m : ℕ} {θ : ℚ}

theorem powerPlan_valid (hd : Presents d D) (hs : D.load < capacity k) (hm : m ≤ k)
    (h₀ : 0 < θ) (h₁ : θ < 1) (ha : D.load / θ < (m:ℝ)+1)
    (hi : D.tailPower (k+1-m) 0 ≠ ⊤) (hI : Names I (D.tailPower (k+1-m) 0).toReal) :
    Valid (powerPlan d I k m θ) D k
      (fun H => (m:ℝ)+1 - D.rankSlope (k+1-m) θ (H+1:ℝ))
      (fun q h => D.powerWidthReal k m θ (TailOnly.error D.tail k q h)) := by
  have hp := (Rat.cast_pos (K := ℝ)).mpr h₀
  have ht : (θ:ℝ) < 1 := by exact_mod_cast h₁
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (fcfs k).meanWait_finite_of_rank D hs hm
      (((div_lt_iff₀ hp).mp ha).trans_le (mul_le_of_le_one_right (by positivity) ht.le)) hi
  · intro H
    have hc := (Names.point (m+1:ℚ)).sub
      (coefficient_spec hd (k+1-m) h₀ h₁ (by positivity : 0 ≤ (H+1:ℚ)))
    simp only [Rat.cast_add, Rat.cast_natCast, Rat.cast_one] at hc
    exact hc
  · intro q h H n hc
    exact spread_spec hd hs hI h₀ h₁ q h H n (sub_pos.mp hc)
  · intro q h H n hl hc
    exact (fcfs k).powerReal_enclosure D hs (TailOnly.table D _ hs hl)
      hm hp ht hi (sub_pos.mp hc) n
  · intro q h hl e he
    obtain ⟨H,n,hc,hw⟩ := (fcfs k).powerReal_small D hs (TailOnly.table D _ hs hl.le)
      hm hp ht ha hi he
    exact ⟨H,n,sub_pos.mpr hc,hw⟩

variable {A : Data} {K : ℕ} {rate : Name} {ε : ℚ}

/-- Search with specified m and θ. The test only needs a < m+1, so a
stronger service moment can also be used. -/
theorem power_search_spec (hK : 0 < K) (hs : A.offered < (K:ℝ))
    (hd : Presents d A.input) (hr : Names rate A.rate) (hm : m < K)
    (h₀ : 0 < θ) (h₁ : θ < 1) (ha : A.offered / θ < (m:ℝ)+1)
    (hi : A.input.tailPower (K-m) 0 ≠ ⊤)
    (hI : Names I (A.input.tailPower (K-m) 0).toReal) (hε : 0 < ε) :
    A.expectedWait (A.stationaryFCFS K) ≠ ⊤ ∧
    (∀ fuel b, search (powerPlan d I (K-1) m θ) d K rate ε fuel = some b →
      Encloses b (A.expectedWait (A.stationaryFCFS K)).toReal ε) ∧
    ∀ᶠ fuel in atTop, ∃ b, search (powerPlan d I (K-1) m θ) d K rate ε fuel = some b := by
  rw [← A.load_eq] at ha
  have he : K-m = K-1+1-m := by omega
  rw [he] at hi hI
  exact search_spec hK hs hd hr (powerPlan_valid hd (A.stable hK hs)
    (by omega) h₀ h₁ ha hi hI) hε

def lowerRank (a : Box) : ℕ := ⌊max a.lo 0⌋₊
def interior (a : Box) := (a.hi / (lowerRank a + 1:ℚ) + 1) / 2

/-- A load enclosure is sufficient when its upper endpoint is strictly
below the next integer above its nonnegative lower endpoint. -/
def ready (a : Box) : Prop := a.ok = true ∧ a.hi < (lowerRank a + 1:ℚ)

instance (a : Box) : Decidable (ready a) := by unfold ready; infer_instance

private lemma load_name (hd : Presents d D) : Names (d 0) D.load := by
  simpa only [Rat.cast_zero, Input.tail_zero] using! hd 0 le_rfl

lemma lowerRank_bound (hd : Presents d D) (p : ℕ) (ho : (d 0 p).ok = true) :
    (lowerRank (d 0 p):ℝ) ≤ D.load := by
  have h := (load_name hd).sound p ho
  have h₀ : ((max (d 0 p).lo 0:ℚ):ℝ) ≤ D.load := by
    rw [Rat.cast_max, Rat.cast_zero]
    exact max_le h.1 D.load_nn
  refine le_trans ?_ h₀
  exact_mod_cast (Nat.floor_le (le_max_right (d 0 p).lo 0))

lemma ready_spec (hd : Presents d D) (p : ℕ) (hh : ready (d 0 p)) :
    lowerRank (d 0 p) = ⌊D.load⌋₊ ∧ 0 < interior (d 0 p) ∧ interior (d 0 p) < 1 ∧
    D.load / interior (d 0 p) < (lowerRank (d 0 p) + 1:ℝ) := by
  let a := d 0 p
  let m := lowerRank a
  have h := (load_name hd).sound p hh.1
  have hl := lowerRank_bound hd p hh.1
  have hu : (a.hi:ℝ) < (m+1:ℝ) := by exact_mod_cast hh.2
  have he : m = ⌊D.load⌋₊ :=
    (Nat.floor_eq_iff D.load_nn).mpr ⟨hl,h.2.trans_lt hu⟩ |>.symm
  have hp : (0:ℚ) < m+1 := by positivity
  have hn : (0:ℚ) ≤ a.hi := Rat.cast_nonneg.mp (D.load_nn.trans h.2)
  have hc : a.hi / (m+1:ℚ) < 1 := by rw [div_lt_iff₀ hp, one_mul]; exact hh.2
  have ht : 0 < interior a := by
    change 0 < (a.hi / (m+1:ℚ) + 1) / 2
    positivity
  have ht' : interior a < 1 := by
    change (a.hi / (m+1:ℚ) + 1) / 2 < 1
    linarith
  have hb : a.hi < (m+1:ℚ)*interior a := by
    rw [mul_comm, ← div_lt_iff₀ hp]
    change a.hi / (m+1:ℚ) < (a.hi / (m+1:ℚ) + 1) / 2
    linarith
  refine ⟨he,ht,ht',(div_lt_iff₀ (Rat.cast_pos.mpr ht)).mpr (h.2.trans_lt ?_)⟩
  exact_mod_cast hb

theorem ready_exists (hd : Presents d D)
    (ha : D.load = 0 ∨ (⌊D.load⌋₊:ℝ) < D.load) : ∃ p, ready (d 0 p) := by
  have h := load_name hd
  have hm : ∀ᶠ p in atTop, ⌊D.load⌋₊ ≤ lowerRank (d 0 p) := by
    rcases ha with hz|ha
    · simp [hz]
    filter_upwards [h.lower.eventually (lt_mem_nhds ha)] with p hp
    apply Nat.le_floor
    have hp' : (⌊D.load⌋₊:ℚ) < (d 0 p).lo := by exact_mod_cast hp
    exact hp'.le.trans (le_max_left _ _)
  obtain ⟨p,hp,ho,hu⟩ := (hm.and (h.ready.and
    (h.upper.eventually (gt_mem_nhds (Nat.lt_floor_add_one D.load))))).exists
  have he := hu.trans_le (add_le_add (Nat.cast_le.mpr hp) le_rfl)
  exact ⟨p,ho,by exact_mod_cast he⟩

def autoAttempt (d : Oracle) (I : Name) (k : ℕ) (rate : Name) (ε : ℚ) (j : ℕ) : Box :=
  let a := d 0 (Nat.unpair j).1
  if ready a then
    attempt (powerPlan d I k (lowerRank a) (interior a)) d k rate ε (Nat.unpair j).2
  else Box.fail

def autoSearch (d : Oracle) (I : Name) (K : ℕ) (rate : Name) (ε : ℚ) : ℕ → Option Box :=
  seek (autoAttempt d I (K-1) rate ε)


private theorem automatic_valid (hK : 0 < K) (hs : A.offered < (K:ℝ))
    (hd : Presents d A.input)
    (hi : A.input.tailPower (K-⌊A.input.load⌋₊) 0 ≠ ⊤)
    (hI : Names I (A.input.tailPower (K-⌊A.input.load⌋₊) 0).toReal)
    {p : ℕ} (hp : ready (d 0 p)) :
    ∃ g w, Valid (powerPlan d I (K-1) (lowerRank (d 0 p)) (interior (d 0 p)))
      A.input (K-1) g w := by
  obtain ⟨he,h₀,h₁,ha⟩ := ready_spec hd p hp
  have hs' := A.stable hK hs
  have hm : ⌊A.input.load⌋₊ < K := (Nat.floor_lt A.input.load_nn).mpr (A.load_eq.trans_lt hs)
  have hr : K-⌊A.input.load⌋₊ = K-1+1-lowerRank (d 0 p) := by omega
  rw [hr] at hi hI
  exact ⟨_,_,powerPlan_valid hd hs' (by omega) h₀ h₁ ha hi hI⟩

/-- Under the power-tail test this is a terminating rational enclosure
for the physical mean. The load rank and cutoff parameters are found
internally. The integral is supplied by a name, with no tail rate. -/
theorem autoSearch_spec (hK : 0 < K) (hs : A.offered < (K:ℝ))
    (hd : Presents d A.input) (hr : Names rate A.rate)
    (ha : A.input.load = 0 ∨ (⌊A.input.load⌋₊:ℝ) < A.input.load)
    (hi : A.input.tailPower (K-⌊A.input.load⌋₊) 0 ≠ ⊤)
    (hI : Names I (A.input.tailPower (K-⌊A.input.load⌋₊) 0).toReal) (hε : 0 < ε) :
    A.expectedWait (A.stationaryFCFS K) ≠ ⊤ ∧
    (∀ fuel b, autoSearch d I K rate ε fuel = some b →
      Encloses b (A.expectedWait (A.stationaryFCFS K)).toReal ε) ∧
    ∀ᶠ fuel in atTop, ∃ b, autoSearch d I K rate ε fuel = some b := by
  obtain ⟨p,hp⟩ := ready_exists hd ha
  obtain ⟨g,w,hv⟩ := automatic_valid hK hs hd hi hI hp
  refine ⟨(search_spec hK hs hd hr hv hε).1,?_,?_⟩
  · intro fuel b hb
    obtain ⟨j,rfl,hj⟩ := seek_output hb
    simp only [autoAttempt] at hj ⊢
    split at hj
    · rename_i hpass
      rw [if_pos hpass]
      obtain ⟨_,_,hv'⟩ := automatic_valid hK hs hd hi hI hpass
      exact checkAt_sound hK hs hd hr hv' _ _ _ _ _ hj
    · cases hj
  · obtain ⟨j,hj⟩ := attempt_exists hK hs hd hr hv hε
    apply seek_success (j := Nat.pair p j)
    simpa only [autoAttempt, Nat.unpair_pair, if_pos hp] using! hj

end MGkQueue.RationalGrid.Mean
