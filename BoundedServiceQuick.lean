module

public import BoundedServiceMean

@[expose] public section

/-!
# An inexpensive initial interval for the bounded-service mean

The lower endpoint follows from the rank bound at half the load and
the upper endpoint from the stationary workload identity. This costs a
single load query and uses the physical support bound R directly.
It can yield a useful enclosure before any finite workload table
has reached the requested resolution.
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal
namespace MGkQueue
namespace RationalGrid.Service

noncomputable section

def quickLower (D : Input) (K : ℕ) (rate : ℝ) :=
  ((D.load/2)^(K+1) / D.rankFactor (K-1) K) / rate

def quickUpper (D : Input) (K : ℕ) (R : ℝ) :=
  R * D.load / (2*((K:ℝ)-D.load))

variable {A : Data} {K : ℕ} {R : ℝ}

lemma lower_normalized {D : Input} {k : ℕ} (hs : D.load < capacity k)
    (hi : (fcfs k).meanWait ((fcfs k).stationary D) ≠ ⊤) :
    (D.load/2)^((k+1)+1) / D.rankFactor k (k+1) ≤ Recovery.normalizedMean D k := by
  let M := fcfs k
  letI := M.stationary_prob D hs
  have ha := D.load_nn
  have hx : 0 ≤ D.load/2 := by positivity
  have h := D.rank_tail_shift 0 (D.load/2)
  rw [D.tail_zero, zero_sub, abs_neg, abs_of_nonneg hx] at h
  have hb : (D.load/2)^(k+1) ≤ D.rankFactor k (k+1) *
      M.rankAt (M.stationary D) 0 (D.load/2) :=
    (pow_le_pow_left₀ hx (by linarith only [h] : D.load/2 ≤ D.tail (D.load/2)) _).trans
      (M.rank_power_lower D hs (Nat.zero_add _) hx)
  have he : M.rankAt (M.stationary D) 0 (D.load/2) * (D.load/2) ≤
      Recovery.normalizedMean D k := by
    rw [Model.rankAt, ← integral_mul_const]
    apply integral_mono ((M.rankInd_int _ _ _).mul_const _) (M.converse_wait_int D hi)
    intro v
    dsimp only
    rw [M.rankInd_zero, above]
    split
    · rw [one_mul]; exact le_of_lt ‹_›
    · rw [zero_mul]; exact M.W_nn _
  rw [div_le_iff₀ (D.rankFactor_pos _ _), pow_succ, mul_comm (Recovery.normalizedMean _ _)]
  exact (mul_le_mul_of_nonneg_right hb hx).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left he (D.rankFactor_pos _ _).le)

lemma quickLower_le (hK : 0 < K) (hs : A.offered < (K:ℝ))
    (hi : A.expectedWait (A.stationaryFCFS K) ≠ ⊤) :
    quickLower A.input K A.rate ≤ (A.expectedWait (A.stationaryFCFS K)).toReal := by
  have h := lower_normalized (A.stable hK hs) ((A.wait_finite_units _).mp hi)
  rw [Nat.sub_add_cancel hK] at h
  rw [quickLower, div_le_iff₀ A.positive, A.scaledMean_eq]
  exact h

lemma halfSecond_le (hR : 0 ≤ R) (hu : ∀ᵐ s ∂A.G, s ≤ R) :
    A.input.halfSecond ≤ ENNReal.ofReal ((A.rate*R/2) * A.input.load) := by
  have hp := A.positive
  have he := ofReal_integral_eq_lintegral_ofReal
    ((A.integrable.const_mul A.rate).const_mul (A.rate*R/2))
    (by filter_upwards [A.nonnegative] with s h; positivity)
  rw [integral_const_mul, integral_const_mul] at he
  rw [A.load_eq, Data.offered, he]
  change (∫⁻ y, ENNReal.ofReal (size y ^ 2 / 2) ∂A.G.map A.scale) ≤ _
  rw [lintegral_map (by unfold size; fun_prop) A.scale_meas]
  apply lintegral_mono_ae
  filter_upwards [hu, A.scale_ae, A.nonnegative] with s h h' hn
  change size (A.scale s) = A.rate * s at h'
  rw [h']
  apply ENNReal.ofReal_le_ofReal
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hp.le)
    (mul_nonneg hp.le hn)]

lemma quickUpper_ge (hK : 0 < K) (hs : A.offered < (K:ℝ))
    (hR : 0 ≤ R) (hu : ∀ᵐ s ∂A.G, s ≤ R) :
    (A.expectedWait (A.stationaryFCFS K)).toReal ≤ quickUpper A.input K R := by
  have hs' := A.stable hK hs
  have h := (le_self_add.trans ((fcfs (K-1)).first_moment A.input hs').le).trans
    (halfSecond_le hR hu)
  have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  have hp := A.positive
  have ha := A.input.load_nn
  have hd := sub_pos.mpr hs'
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hd.le,
    ENNReal.toReal_ofReal (by positivity)] at hl
  rw [show capacity (K-1) = (K:ℝ) from congrArg Nat.cast (Nat.sub_add_cancel hK)] at hd hl
  rw [A.expectedWait_eq, ENNReal.toReal_div, ENNReal.toReal_ofReal hp.le,
    quickUpper, div_le_div_iff₀ hp (by positivity)]
  unfold Data.stationaryFCFS
  linarith only [hl]

end

end RationalGrid.Service
end MGkQueue


namespace MGkQueue.RationalGrid

def Service.quickLo (d : Oracle) (K : ℕ) (rate : Name) : Name := fun p =>
  (d 0 p / Box.point 2).power (K+1) / Recovery.factor d (K-1) K p / rate p

def Service.quickHi (d : Oracle) (K : ℕ) (R : ℚ) : Name := fun p =>
  let a := d 0 p
  Box.point R * a / (Box.point 2 * (Box.point K - a))

/-- Initial enclosure using only information at d(0). -/
def boundedServiceQuick (d : Oracle) (K : ℕ) (rate : Name) (R : ℚ) : Name := fun p =>
  let l := Service.quickLo d K rate p
  let u := Service.quickHi d K R p
  ⟨max l.lo 0, u.hi, l.ok && u.ok⟩

theorem boundedServiceQuick_sound {A : Data} {d : Oracle} {K : ℕ} {rate : Name} {R : ℚ}
    (hK : 0 < K) (hs : A.offered < (K:ℝ)) (hd : Presents d A.input)
    (hr : Names rate A.rate) (hR : 0 ≤ R) (hu : ∀ᵐ s ∂A.G, s ≤ (R:ℝ))
    (p : ℕ) (hp : (boundedServiceQuick d K rate R p).ok = true) :
    ((boundedServiceQuick d K rate R p).lo:ℝ) ≤ (A.expectedWait (A.stationaryFCFS K)).toReal ∧
    (A.expectedWait (A.stationaryFCFS K)).toReal ≤ ((boundedServiceQuick d K rate R p).hi:ℝ) := by
  have ha := Recovery.load_spec hd
  have hl : Names (Service.quickLo d K rate) (Service.quickLower A.input K A.rate) :=
    (((ha.div Recovery.two (by norm_num)).power _).div (Recovery.factor_spec hd _ _)
      (A.input.rankFactor_pos _ _)).div hr A.positive
  have hu' : Names (Service.quickHi d K R) (Service.quickUpper A.input K R) :=
    ((Names.point R).mul ha).div (Recovery.two.mul ((Names.nat K).sub ha))
      (mul_pos (by norm_num) (sub_pos.mpr (A.load_eq.trans_lt hs)))
  have ht := Service.halfSecond_le (Rat.cast_nonneg.mpr hR) hu
  have hi := ((fcfs (K-1)).wait_bounds A.input (A.stable hK hs)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht)).1
  have hi' := (A.wait_finite_units (A.stationaryFCFS K)).mpr hi
  obtain ⟨h₁,h₂⟩ := (Bool.and_eq_true _ _).mp hp
  simp only [boundedServiceQuick, Rat.cast_max, Rat.cast_zero]
  exact ⟨max_le ((hl.sound p h₁).1.trans (Service.quickLower_le hK hs hi')) ENNReal.toReal_nonneg,
    (Service.quickUpper_ge hK hs (Rat.cast_nonneg.mpr hR) hu).trans ((hu'.sound p h₂).2)⟩

/-- Intersect any inexpensive valid enclosure with a convergent name.
The inexpensive enclosure can be unready or need not converge. -/
theorem Names.tighten {f g : Name} {x : ℝ} (hf : Names f x)
    (hg : ∀ p, (g p).ok = true → ((g p).lo:ℝ) ≤ x ∧ x ≤ ((g p).hi:ℝ)) :
    Names (fun p => (g p).tighten (f p)) x := by
  let v (p i : ℕ) := if i = 0 then g p else f p
  have hs (p : ℕ) (hp : ((g p).tighten (f p)).ok = true) :
      (((g p).tighten (f p)).lo:ℝ) ≤ x ∧ x ≤ (((g p).tighten (f p)).hi:ℝ) := by
    refine Box.scan_contains (f := v p) (x := x) (fun i => ?_) 1 hp
    unfold v
    split
    · exact hg p
    · exact hf.sound p
  have he : ∀ᶠ p in atTop, ((g p).tighten (f p)).ok = true ∧
      (f p).lo ≤ ((g p).tighten (f p)).lo ∧ ((g p).tighten (f p)).hi ≤ (f p).hi :=
    hf.ready.mono fun p hp => Box.scan_refines (f := v p) (le_refl 1) hp
  refine ⟨hs, he.mono (fun _ h => h.1), ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hf.lower tendsto_const_nhds
      (he.mono fun _ h => Rat.cast_le.mpr h.2.1) (he.mono fun _ h => (hs _ h.1).1)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf.upper
      (he.mono fun _ h => (hs _ h.1).2) (he.mono fun _ h => Rat.cast_le.mpr h.2.2)

end MGkQueue.RationalGrid

