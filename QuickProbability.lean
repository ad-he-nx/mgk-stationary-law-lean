module

public import BoundedService

@[expose] public section

/-!
# Small service-only certificates for large thresholds

K F(y+h) ≤ d(h) + a F(y), F(0) ≤ a/K.
The k-th power bound gives a simultaneous lower bound at x itself.
A cheap enclosure can be intersected with the general converging search.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace MGkQueue.RationalGrid

namespace Quick

def bound {R : Type*} [Mul R] [Div R] [Add R] (a b c : R) : ℕ → R
  | 0 => a/c
  | n+1 => (b+a*bound a b c n)/c

section Real
noncomputable section
variable {k : ℕ} {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (M : Model k X) (D : Input) (hs : D.load < capacity k)

include hs

lemma busy : M.rankAt (M.stationary D) 0 0 ≤ D.load / capacity k := by
  letI := M.stationary_prob D hs
  have he : M.rankB (Fin.last k) 0 = M.B 0 := by
    funext v
    unfold Model.rankB Model.B
    rw [show Finset.Iic (Fin.last k) = Finset.univ by
      ext i; simp [Fin.le_last]]
  have hu := M.rankB_lower (Fin.last k) 0 (M.stationary D)
  rw [he, M.stationary_busy D hs] at hu
  rw [le_div_iff₀' (cap_pos k), capacity, Nat.cast_add, Nat.cast_one]
  exact hu

theorem repeated {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    M.rankAt (M.stationary D) 0 (n*h) ≤ bound D.load (D.tail h) (capacity k) n := by
  induction n with
  | zero => simpa [bound] using! busy M D hs
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, bound, le_div_iff₀' (cap_pos k)]
    have he := M.rank_iterate_stationary D hs (le_refl k) (mul_nonneg (Nat.cast_nonneg n) hh) hh
    simp only [show k+1-k=1 by omega, pow_one, Finset.sum_range_one, pow_zero, mul_one] at he
    rw [capacity, Nat.cast_succ] at ih ⊢
    exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih D.load_nn))

theorem two_sided {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    D.tail x ^ (k+1) / D.rankFactor k (k+1) ≤ M.waitTail (M.stationary D) x ∧
    M.waitTail (M.stationary D) x ≤ min (D.load / capacity k)
      (bound D.load (D.tail (x/(n+1 : ℝ))) (capacity k) (n+1)) := by
  letI := M.stationary_prob D hs
  have he : M.waitTail (M.stationary D) x = M.rankAt (M.stationary D) 0 x := by
    simp only [Model.rankAt,Model.rankInd_zero,Model.waitTail]
  rw [he,div_le_iff₀' (D.rankFactor_pos _ _)]
  refine ⟨M.rank_power_lower D hs (Nat.zero_add _) hx,le_min
    ((M.rankAt_anti _ _ hx).trans (busy M D hs)) ?_⟩
  have hh : 0 ≤ x/(n+1 : ℝ) := by positivity
  have hu := repeated M D hs hh (n+1)
  rwa [Nat.cast_succ, mul_div_cancel₀ _ (by positivity : (n:ℝ)+1 ≠ 0)] at hu

end
end Real

lemma named {a b c : Name} {u v w : ℝ} (ha : Names a u) (hb : Names b v)
    (hc : Names c w) (hw : 0 < w) (n : ℕ) :
    Names (fun p => bound (a p) (b p) (c p) n) (bound u v w n) := by
  induction n with
  | zero => exact ha.div hc hw
  | succ n ih => exact (hb.add (ha.mul ih)).div hc hw

end Quick

/-- 2+n is the number of grid levels including zero. The same service
value at x/(n+1) suffices for all steps. x is in normalized time. -/
def fastBox (d : Oracle) (K : ℕ) (x : Name) (n : ℕ) : Name := fun p =>
  let a := d 0 p
  let c := Box.point K
  let z := tailAt d x p
  let b := tailAt d (fun i => x i / Box.point (n+1)) p
  let lo := z.power K / Recovery.factor d (K-1) K p
  let hi := (a/c).lowerOf (Quick.bound a b c (n+1))
  ⟨max lo.lo 0, hi.hi, lo.ok && hi.ok⟩

variable {K : ℕ} {d : Oracle} {A : Data} {rate time : Name} {t : ℝ} (hK : 2 ≤ K)
    (hs : A.offered < (K:ℝ)) (hd : Presents d A.input) (hr : Names rate A.rate)
    (ht : Names time t) (hn : 0 ≤ t)
include hK hs hd hr ht hn

theorem fastBox_sound (n p : ℕ)
    (h : (fastBox d K (fun i => rate i * time i) n p).ok = true) :
    ((fastBox d K (fun i => rate i * time i) n p).lo:ℝ) ≤ A.strictTail K t ∧
    A.strictTail K t ≤ ((fastBox d K (fun i => rate i * time i) n p).hi:ℝ) := by
  have hp : 0 < K := by omega
  have hx := mul_nonneg A.positive.le hn
  have he := Quick.two_sided (fcfs (K-1)) A.input (A.stable hp hs) hx n
  simp only [A.waitTail_units, capacity, Nat.sub_add_cancel hp] at he
  have h₀ : 0 ≤ A.strictTail K t := measureReal_nonneg
  have ha := Recovery.load_spec hd
  have hc := Names.nat K
  have hl := ((tailAt_spec hd (hr.mul ht) hx).power K).div
    (Recovery.factor_spec hd (K-1) K) (A.input.rankFactor_pos _ _)
  have hc' : 0 < (K:ℝ) := by positivity
  have hn' : Names (fun _ => Box.point (n+1)) ((n:ℝ)+1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using! Names.nat (n+1)
  have hb := tailAt_spec hd ((hr.mul ht).div hn' (by positivity)) (by positivity)
  have hu := (ha.div hc hc').minOf (Quick.named ha hb hc hc' (n+1))
  obtain ⟨hl',hu'⟩ := (Bool.and_eq_true _ _).mp h
  simp only [fastBox, Rat.cast_max, Rat.cast_zero]
  exact ⟨max_le ((hl.sound p hl').1.trans he.1) h₀,he.2.trans ((hu.sound p hu').2)⟩

/-- A preliminary box often suffices in the far tail. If necessary the
ordinary certified calculation takes over as precision increases. -/
def probabilityName (d : Oracle) (K : ℕ) (rate time : Name) (n : ℕ) : Name := fun p =>
  (fastBox d K (fun i => rate i * time i) n p).tighten
    (nameOfSearch (probability d K rate time) p)

theorem probabilityName_spec (n : ℕ) :
    Names (probabilityName d K rate time n) (A.strictTail K t) :=
  Names.tighten (nameOfSearch_spec fun _ hε => probability_spec K hK A hs hd hr ht hn hε)
    (fastBox_sound hK hs hd hr ht hn n)

theorem probabilityName_certified (n : ℕ) {ε : ℚ} (hε : 0 < ε) :
    Service.Refines (probabilityName d K rate time n) ε ∧
    ∀ h : Service.Refines (probabilityName d K rate time n) ε,
      Encloses (Service.evaluate (probabilityName d K rate time n) ε h) (A.strictTail K t) ε :=
  Service.evaluate_spec (probabilityName_spec hK hs hd hr ht hn n) hε

end MGkQueue.RationalGrid
