module

public import ExtendedValue

@[expose] public section

/-!
# Uniform transfer across finite and infinite values

Suppose X and Y are finite together. A finite-name reduction from X to
Y and lower estimates for Y give an algorithm on the entire extended
interval. The algorithm never has to decide whether X is infinite.
-/

open Filter Topology
open scoped ENNReal
namespace MGkQueue.RationalGrid.Extended

/-- All estimates are rational. No rate of convergence is part of the input. -/
structure Lower (s : ℕ → ℚ) (y : ℝ≥0∞) : Prop where
  le : ∀ n, ENNReal.ofReal (s n) ≤ y
  tends : Tendsto (fun n => ENNReal.ofReal (s n)) atTop (𝓝 y)

def finiteAt (z : Name) (p : ℕ) := (z p).ok = true ∧ (z p).hi < 1

instance (z : Name) (p : ℕ) : Decidable (finiteAt z p) := by
  unfold finiteAt
  infer_instance

/-- Below one, switch to the finite algorithm. Otherwise the current
lower bound and the endpoint one give a sound provisional answer. -/
def transfer (s : ℕ → ℚ) (T : Name → Name) (z : Name) : Name := fun p =>
  if finiteAt z p then encode (T (decode z)) p else ⟨shrink (s p), 1, true⟩

variable {x y : ℝ≥0∞} {z : Name} {s : ℕ → ℚ} {T : Name → Name}

lemma finite_of_test (hz : Names z (scale x)) {p : ℕ} (h : finiteAt z p) : x ≠ ⊤ := by
  have he := (hz.sound p h.1).2.trans_lt (by exact_mod_cast h.2 : ((z p).hi:ℝ) < 1)
  exact fun ht => he.ne (scale_top_iff.mpr ht)

lemma eventually_finite (hx : x ≠ ⊤) (hz : Names z (scale x)) :
    ∀ᶠ p in atTop, finiteAt z p := by
  filter_upwards [hz.ready,hz.upper.eventually (gt_mem_nhds (scale_lt hx))] with p hp h
  exact ⟨hp,by exact_mod_cast h⟩

theorem transfer_spec (hs : Lower s y) (hc : x ≠ ⊤ ↔ y ≠ ⊤)
    (ht : ∀ a : Name, x ≠ ⊤ → Names a x.toReal → Names (T a) y.toReal)
    (hz : Names z (scale x)) :
    Names (transfer s T z) (scale y) := by
  have he (hx : x ≠ ⊤) := encode_spec (hc.mp hx) (ht _ hx (decode_spec hx hz))
  have hsnd (p : ℕ) (hp : (transfer s T z p).ok = true) :
      ((transfer s T z p).lo:ℝ) ≤ scale y ∧ scale y ≤ ((transfer s T z p).hi:ℝ) := by
    unfold transfer at hp ⊢
    split
    · rename_i h
      rw [if_pos h] at hp
      exact (he (finite_of_test hz h)).sound _ hp
    · simp only [shrink_cast, Rat.cast_one]
      exact ⟨scale_mono (hs.le p),scale_le y⟩
  by_cases hx : x = ⊤
  · have hy : y = ⊤ := by_contra fun h => hc.mpr h hx
    have hu (p : ℕ) : transfer s T z p = ⟨shrink (s p),1,true⟩ :=
      if_neg (fun h => finite_of_test hz h hx)
    refine ⟨hsnd,.of_forall fun p => by rw [hu],?_,?_⟩
    · simp only [hu,shrink_cast]
      exact (scale_continuous.tendsto y).comp hs.tends
    · simp only [hu, Rat.cast_one, hy, scale_top]
      exact tendsto_const_nhds
  · have hu : ∀ᶠ p in atTop, transfer s T z p = encode (T (decode z)) p :=
      (eventually_finite hx hz).mono fun _ h => if_pos h
    refine ⟨hsnd,?_,(he hx).lower.congr' ?_,(he hx).upper.congr' ?_⟩
    · filter_upwards [hu,(he hx).ready] with p hp h
      rwa [hp]
    · filter_upwards [hu] with p hp
      rw [hp]
    · filter_upwards [hu] with p hp
      rw [hp]

end MGkQueue.RationalGrid.Extended
