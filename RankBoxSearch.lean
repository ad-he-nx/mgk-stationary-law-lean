module

public import RankPowerBox

@[expose] public section

/-!
# A finite rational search for a certified mean interval

An error plan gives a scalar margin test and a width calculation in
normalized units. The search enumerates the scalar test indices, cutoff,
grid size and precision. No rate of convergence of any name is required.
-/

open Filter Topology
open scoped ENNReal
namespace MGkQueue.RationalGrid.Mean

structure Plan where
  margin : ℕ → Name
  width : ℕ → ℕ → ℕ → ℕ → Name

/-- Requirements on an error plan. The chosen cap is X = H+1. -/
structure Valid (P : Plan) (D : Input) (k : ℕ) (g : ℕ → ℝ)
    (w : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop where
  finite : (fcfs k).meanWait ((fcfs k).stationary D) ≠ ⊤
  margin : ∀ H, Names (P.margin H) (g H)
  width : ∀ q h H n, 0 < g H → Names (P.width q h H n) (w q h H n)
  bounds : ∀ q h H n, TailOnly.test D.tail k q h ≤ 1/2 → 0 < g H →
    let l := rankSum (D.gridTail k) (H+1:ℝ) n
    let y := ((fcfs k).meanWait ((fcfs k).stationary D)).toReal
    l ≤ y ∧ y ≤ l + w q h H n
  small : ∀ q h, TailOnly.test D.tail k q h < 1/2 → ∀ e : ℝ, 0 < e →
    ∃ H n, 0 < g H ∧ w q h H n < e

/-- One finite certificate. Only after passing the scalar conditions
does the search call the grid evaluator. -/
def checkAt (P : Plan) (d : Oracle) (k : ℕ) (rate : Name) (ε : ℚ)
    (q h H n p : ℕ) : Box :=
  let c := P.margin H p
  let s := test d k q h p
  if c.ok = true ∧ 0 < c.lo ∧ s.ok = true ∧ s.hi < 1/2 then
    combine ε s (P.width q h H n p / rate p)
      (fun _ => cutSum d k n (H+1) p / rate p)
  else Box.fail

def attempt (P : Plan) (d : Oracle) (k : ℕ) (rate : Name) (ε : ℚ) (j : ℕ) : Box :=
  let a := Nat.unpair j
  let s := Nat.unpair a.1
  let t := Nat.unpair a.2
  let u := Nat.unpair t.2
  checkAt P d k rate ε s.1 s.2 t.1 u.1 u.2

/-- K is the actual server count, ε is in physical units. -/
def search (P : Plan) (d : Oracle) (K : ℕ) (rate : Name) (ε : ℚ) : ℕ → Option Box :=
  seek (attempt P d (K-1) rate ε)

variable {A : Data} {d : Oracle} {K : ℕ} {P : Plan} {rate : Name} {ε : ℚ}
    {g : ℕ → ℝ} {w : ℕ → ℕ → ℕ → ℕ → ℝ}
    (hK : 0 < K) (hs : A.offered < (K:ℝ)) (hd : Presents d A.input)
    (hr : Names rate A.rate) (hv : Valid P A.input (K-1) g w)
include hK hs hd hr hv

theorem checkAt_sound (q h H n p : ℕ)
    (ho : (checkAt P d (K-1) rate ε q h H n p).ok = true) :
    Encloses (checkAt P d (K-1) rate ε q h H n p)
      (A.expectedWait (A.stationaryFCFS K)).toReal ε := by
  simp only [checkAt] at ho ⊢
  split at ho
  · rename_i hpass
    rw [if_pos hpass]
    have hg : 0 < g H := (Rat.cast_pos.mpr hpass.2.1).trans_le
      ((hv.margin H).sound p hpass.1).1
    have hu : ((test d (K-1) q h p).hi:ℝ) < 1/2 := by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
        (Rat.cast_lt (K := ℝ)).mpr hpass.2.2.2
    have ht := ((test_spec hd (A.stable hK hs) q h).sound p hpass.2.2.1).2.trans hu.le
    obtain ⟨hl,hh⟩ := hv.bounds q h H n ht hg
    obtain ⟨_,_,he,_,hb,hw,hlo,hhi⟩ := combine_ok ho
    have hx := cutSum_spec hd (K-1) n (by positivity : 0 ≤ (H+1:ℚ))
    rw [Rat.cast_add, Rat.cast_natCast, Rat.cast_one] at hx
    have h₁ := (hx.div hr A.positive).sound p hb
    have h₂ := ((hv.width q h H n hg).div hr A.positive).sound p he
    refine ⟨ho, ?_⟩
    rw [hlo, hhi, Rat.cast_add, A.expectedWait_eq, ENNReal.toReal_div,
      ENNReal.toReal_ofReal A.positive.le]
    refine ⟨h₁.1.trans (div_le_div_of_nonneg_right hl A.positive.le), ?_, hw⟩
    apply (div_le_div_of_nonneg_right hh A.positive.le).trans
    rw [add_div]
    exact add_le_add h₁.2 h₂.2
  · cases ho

theorem attempt_exists (hε : 0 < ε) : ∃ j, (attempt P d (K-1) rate ε j).ok = true := by
  have ha := A.stable hK hs
  obtain ⟨q,h,ht⟩ := A.input.levelBound_nat (K-1) ha
  rw [← TailOnly.test_eq] at ht
  obtain ⟨H,n,hg,hw⟩ := hv.small q h ht ((ε:ℝ)*A.rate)
    (mul_pos (Rat.cast_pos.mpr hε) A.positive)
  have hc := hv.margin H
  have ht' := test_spec hd ha q h
  have hx := cutSum_spec hd (K-1) n (by positivity : 0 ≤ (H+1:ℚ))
  have hb := combine_ready ht' ((hv.width q h H n hg).div hr A.positive)
    (hx.div hr A.positive) ht ((div_lt_iff₀ A.positive).mpr hw)
  obtain ⟨p,hp,hp',hs'⟩ := (hc.ready.and
    ((hc.lower.eventually (lt_mem_nhds hg)).and hb)).exists
  have hp'' : 0 < (P.margin H p).lo := by exact_mod_cast hp'
  have hu := combine_ok hs'
  refine ⟨Nat.pair (Nat.pair q h) (Nat.pair H (Nat.pair n p)), ?_⟩
  simp only [attempt, Nat.unpair_pair, checkAt]
  rw [if_pos ⟨hp,hp'',hu.1,hu.2.1⟩]
  exact hs'

/-- The box is sound whenever returned, and for all sufficiently large
budgets a positive tolerance results in a box. -/
theorem search_spec (hε : 0 < ε) :
    A.expectedWait (A.stationaryFCFS K) ≠ ⊤ ∧
    (∀ fuel b, search P d K rate ε fuel = some b →
      Encloses b (A.expectedWait (A.stationaryFCFS K)).toReal ε) ∧
    ∀ᶠ fuel in atTop, ∃ b, search P d K rate ε fuel = some b := by
  refine ⟨?_,?_,?_⟩
  · rw [A.expectedWait_eq]
    exact ENNReal.div_ne_top hv.finite (ENNReal.ofReal_pos.mpr A.positive).ne'
  · intro fuel b hb
    obtain ⟨j,rfl,hj⟩ := seek_output hb
    exact checkAt_sound hK hs hd hr hv _ _ _ _ _ hj
  · obtain ⟨j,hj⟩ := attempt_exists hK hs hd hr hv hε
    exact seek_success hj

end MGkQueue.RationalGrid.Mean
