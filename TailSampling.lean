module

public import TailEnvelope

@[expose] public section

/-!
# Certifying an entire tail by a finite sample grid

The final sample controls all later arguments by monotonicity. Earlier
cells use the Lipschitz bound and one-sided errors at their left endpoints.
This lemma checks only the sample inequalities, independently of how
the probabilities were computed.
-/

namespace MGkQueue.RationalGrid.Envelope

/-- Only rational data are stored. No oracle survives in the result. -/
def layout (R ε b : ℚ) (n : ℕ) (u : ℕ → ℚ) : Envelope :=
  ⟨R, ε/2, (List.range (n+1)).map fun i : ℕ => ((i:ℚ)*b,u i)⟩

lemma sample_mem (R ε b : ℚ) {n i : ℕ} (u : ℕ → ℚ) (hi : i ≤ n) :
    ((i:ℚ)*b,u i) ∈ (layout R ε b n u).marks :=
  by
    simp only [layout]
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩

lemma past_sample (R ε b : ℚ) {n i : ℕ} (u : ℕ → ℚ) (hi : i ≤ n) {t : ℝ}
    (ht : (i:ℝ)*b ≤ t) : (layout R ε b n u).upper t ≤ (u i:ℝ) := by
  have he := value_le R t _ (sample_mem R ε b u hi)
  rw [Rat.cast_mul,Rat.cast_natCast,max_eq_right (sub_nonpos.mpr ht),mul_zero,add_zero] at he
  exact he

variable {F : ℝ → ℝ} {a : ℝ} {R ε b : ℚ} {n : ℕ} {u : ℕ → ℚ}

theorem layout_spec
    (hn : ∀ t, 0 ≤ t → 0 ≤ F t) (hu : ∀ t, 0 ≤ t → F t ≤ 1) (hm : Antitone F)
    (hl : ∀ x y, 0 ≤ x → x ≤ y → F x ≤ F y + a*(y-x))
    (ha : 0 < a) (hr : a ≤ R) (he : 0 < ε) (hb : 0 < b) (hw : R*b ≤ ε/4)
    (h₁ : ∀ i : ℕ, i ≤ n → F ((i:ℝ)*b) ≤ u i)
    (h₂ : ∀ i : ℕ, i < n → (u i:ℝ) < F ((i:ℝ)*b) + (ε:ℝ)/4)
    (h₃ : (u n:ℝ) < (ε:ℝ)/2) :
    Covers (layout R ε b n u) F ε := by
  have hbr : 0 < (b:ℝ) := by exact_mod_cast hb
  have hwr : (R:ℝ)*b ≤ (ε:ℝ)/4 := by exact_mod_cast hw
  refine ⟨hn, ⟨half_pos he, half_lt_self he⟩, fun t ht => ⟨?_,?_⟩⟩
  · apply value_lower _ _ _ (hu t ht)
    intro x v hv
    simp only [layout] at hv
    obtain ⟨i,hi,hiv⟩ := List.mem_map.mp hv
    have hi' : i ≤ n := Nat.le_of_lt_succ (List.mem_range.mp hi)
    cases hiv
    simp only [Rat.cast_mul,Rat.cast_natCast]
    rcases le_total ((i:ℝ)*b) t with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),mul_zero,add_zero]
      exact (hm h).trans (h₁ i hi')
    · rw [max_eq_left (sub_nonneg.mpr h)]
      exact (hl _ _ ht h).trans
        (add_le_add (h₁ i hi') (mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr h)))
  · change (layout R ε b n u).upper t < F t + ((ε/2:ℚ):ℝ)
    rw [Rat.cast_div,Rat.cast_ofNat]
    by_cases h : (n:ℝ)*b ≤ t
    · exact (past_sample R ε b u le_rfl h).trans_lt
        (h₃.trans_le (le_add_of_nonneg_left (hn t ht)))
    let i := ⌊t/(b:ℝ)⌋₊
    have hi : (i:ℝ) ≤ t/b := Nat.floor_le (by positivity)
    have hlt : i < n := by
      exact_mod_cast hi.trans_lt ((div_lt_iff₀ hbr).mpr (lt_of_not_ge h))
    have hx := (le_div_iff₀ hbr).mp hi
    have hy : t < ((i:ℝ)+1)*b := (div_lt_iff₀ hbr).mp (Nat.lt_floor_add_one _)
    have hw' : a*(t-i*b) ≤ (ε:ℝ)/4 :=
      (mul_le_mul hr (by linarith only [hy]) (sub_nonneg.mpr hx) (ha.le.trans hr)).trans hwr
    refine (past_sample R ε b u hlt.le hx).trans_lt ((h₂ i hlt).trans_le ?_)
    linarith only [hl _ _ (by positivity) hx, hw']

end MGkQueue.RationalGrid.Envelope
