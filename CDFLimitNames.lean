module

public import CDFLimitPerturb
public import PhysicalCDFQuadrature

@[expose] public section

/-!
# The obstruction persists for fast rational names of the service CDF

The boxes here are always ready. At precision n their width is at most
2⁻ⁿ, uniformly over all rational arguments. A single such name for the
reference law admits comparison names agreeing through any prescribed
precision at every argument, yet giving separated delay probabilities.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
noncomputable section
namespace MGkQueue.Information
open RationalGrid

/-- A stronger promise than ordinary CDF names, with an explicit rate. -/
def DyadicCDF (g : Oracle) (G : Measure ℝ) : Prop :=
  ∀ x : ℚ, ∀ n : ℕ, (g x n).ok = true ∧
    ((g x n).lo:ℝ) ≤ cdf G x ∧ cdf G x ≤ ((g x n).hi:ℝ) ∧
    (g x n).hi - (g x n).lo ≤ 1 / (2:ℚ)^n

lemma DyadicCDF.valid {A : Data} {g : Oracle} (h : DyadicCDF g A.G) :
    CDFNames g A.G := by
  apply (cdfNames_iff A.nonnegative).mpr
  intro x _
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).const_div_atTop 1
  have hw (n : ℕ) : ((g x n).hi:ℝ) - ((g x n).lo:ℝ) ≤ 1 / (2:ℝ)^n := by
    have h' := (Rat.cast_le (K := ℝ)).mpr (h x n).2.2.2
    push_cast at h'
    exact h'
  have hl := (tendsto_const_nhds (x := cdf A.G x)).sub ht
  have hu := (tendsto_const_nhds (x := cdf A.G x)).add ht
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine ⟨fun n _ => ⟨(h x n).2.1,(h x n).2.2.1⟩,
    .of_forall fun n => (h x n).1,?_,?_⟩
  · exact hl.squeeze tendsto_const_nhds
      (fun n => by dsimp; linarith only [hw n,(h x n).2.2.1]) (fun n => (h x n).2.1)
  · exact tendsto_const_nhds.squeeze hu (fun n => (h x n).2.2.1)
      (fun n => by dsimp; linarith only [hw n,(h x n).2.1])

/-- An extra dyadic unit to either side of the rounding cell leaves room
for nearby values, including at a dyadic boundary. -/
def outward (u : ℝ) (n : ℕ) : Box :=
  let v : ℤ := ⌊(2:ℝ)^(n+2)*u⌋
  ⟨(v-1)/(2:ℚ)^(n+2), (v+2)/(2:ℚ)^(n+2), true⟩

private lemma outward_width (u : ℝ) (n : ℕ) :
    (outward u n).hi - (outward u n).lo ≤ 1 / (2:ℚ)^n := by
  dsimp only [outward]
  rw [← sub_div,pow_add (2:ℚ),div_le_div_iff₀ (by positivity) (by positivity)]
  have hp : 0 < (2:ℚ)^n := by positivity
  linarith

private lemma outward_contains {u v : ℝ} {n : ℕ} (h : |v-u| ≤ 1 / (2:ℝ)^(n+2)) :
    ((outward u n).lo:ℝ) ≤ v ∧ v ≤ ((outward u n).hi:ℝ) := by
  dsimp only [outward]
  push_cast
  let d : ℝ := 2^(n+2)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨hl,hu⟩ := abs_le.mp h
  rw [← neg_div, div_le_iff₀' hd] at hl
  rw [le_div_iff₀' hd] at hu
  rw [div_le_iff₀' hd,le_div_iff₀' hd]
  exact ⟨by linarith only [Int.floor_le (d*u),hl],
    by linarith only [Int.lt_floor_add_one (d*u),hu]⟩

/-- An always-ready choice of rational intervals for any service CDF. -/
def outwardCDF (A : Data) : Oracle := fun x n => outward (cdf A.G x) n

theorem outwardCDF_valid (A : Data) : DyadicCDF (outwardCDF A) A.G := by
  intro x n
  have he := outward_contains (n := n) (u := cdf A.G x) (v := cdf A.G x)
    (by rw [sub_self,abs_zero]; positivity)
  exact ⟨rfl,he.1,he.2,outward_width _ _⟩

lemma cdf_agree_through {A B : Data} {N : ℕ} (h : ServiceClose A B (1 / (2:ℝ)^(N+2))) :
    ∃ g : Oracle, DyadicCDF g B.G ∧ ∀ x : ℚ, ∀ n ≤ N, g x n = outwardCDF A x n := by
  refine ⟨fun x n => if n ≤ N then outwardCDF A x n else outwardCDF B x n,
    ?_,fun x n hn => if_pos hn⟩
  intro x n
  dsimp only
  split
  · rename_i hn
    have hu := (h.cdf x).le.trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hn 2)))
    have he := outward_contains hu
    exact ⟨rfl,he.1,he.2,outward_width _ _⟩
  · exact outwardCDF_valid B x n

/-- No finite adaptive transcript of this one reference name can certify
the delay probability to arbitrary accuracy. The conclusion even allows
all rational CDF arguments, provided only finitely many precisions are
read. The same separation works at every time through the given horizon. -/
theorem cdf_name_obstruction (A : Data) {K : ℕ} (hK : 2 ≤ K) (hs : A.offered < (K:ℝ)) :
    DyadicCDF (outwardCDF A) A.G ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ (T : ℝ) (N : ℕ),
      ∃ (B : Data) (g : Oracle), B.rate = A.rate ∧ B.offered < (K:ℝ) ∧ Bounded B ∧
        DyadicCDF g B.G ∧ (∀ x : ℚ, ∀ n ≤ N, g x n = outwardCDF A x n) ∧
        ∀ t : ℝ, 0 ≤ t → t ≤ T → A.strictTail K t + ε < B.strictTail K t := by
  obtain ⟨ε,he,h⟩ := cdf_discontinuity A hK hs
  refine ⟨outwardCDF_valid A, ε,he,?_⟩
  intro T N
  obtain ⟨B,hb,hs',hb',hc,hg⟩ := h T _ (show (0:ℝ) < 1 / (2:ℝ)^(N+2) by positivity)
  obtain ⟨g,hg',he⟩ := cdf_agree_through hc
  exact ⟨B,g,hb,hs',hb',hg',he,hg⟩

end MGkQueue.Information
