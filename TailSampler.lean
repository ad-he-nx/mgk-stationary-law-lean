module

public import TailSampling

@[expose] public section

/-!
# Constructing a finite tail table from rational point evaluations

First enclose the rate. Then search over both distance and precision
for a small upper observation. Finally compute the intervening samples.
All witnesses for termination are propositions erased at runtime.
-/

open Filter Topology
namespace MGkQueue.RationalGrid.Envelope

def position (b : ℚ) (i : ℕ) : ℚ := i*b

def terminal (f : Oracle) (b : ℚ) (j : ℕ) : Box :=
  f (position b (Nat.unpair j).1) (Nat.unpair j).2

def canStop (f : Oracle) (b ε : ℚ) (j : ℕ) : Prop :=
  (terminal f b j).ok = true ∧ (terminal f b j).hi < ε/2

instance (f : Oracle) (b ε : ℚ) (j : ℕ) : Decidable (canStop f b ε j) := by
  unfold canStop
  infer_instance

structure Plan (f : Oracle) (b ε : ℚ) : Prop where
  far : ∃ j, canStop f b ε j
  near : ∀ i : ℕ, Service.Refines (f (position b i)) (ε/4)

variable {f : Oracle} {ε b R : ℚ}

def lengthIndex (h : Plan f b ε) := (Nat.unpair (Nat.find h.far)).1

def height (h : Plan f b ε) (i : ℕ) : ℚ :=
  if i = lengthIndex h then (terminal f b (Nat.find h.far)).hi
  else (Service.evaluate _ _ (h.near i)).hi

def assemble (R : ℚ) (h : Plan f b ε) : Envelope :=
  layout R ε b (lengthIndex h) (height h)

def speed (r : Name) (hr : Service.Refines r 1) := (Service.evaluate r 1 hr).hi
def mesh (R ε : ℚ) := ε/(4*R)

structure Ready (f : Oracle) (r : Name) (ε : ℚ) : Prop where
  rate : Service.Refines r 1
  plan : Plan f (mesh (speed r rate) ε) ε

def build (f : Oracle) (r : Name) (ε : ℚ) (h : Ready f r ε) : Envelope :=
  assemble (speed r h.rate) h.plan

variable {F : ℝ → ℝ} {a : ℝ} {r : Name}

theorem plan_of_names (hf : ∀ x : ℚ, 0 ≤ x → Names (f x) (F x))
    (ht : Tendsto F atTop (𝓝 0)) (hb : 0 < b) (he : 0 < ε) : Plan f b ε := by
  have hp : (0:ℝ) < ε := Rat.cast_pos.mpr he
  have hi : (0:ℝ) < b := Rat.cast_pos.mpr hb
  have hpos (i : ℕ) : 0 ≤ position b i := mul_nonneg (Nat.cast_nonneg _) hb.le
  refine ⟨?_,fun i => ((hf _ (hpos i)).refines (by positivity : 0 < ε/4)).exists⟩
  have hx : Tendsto (fun n : ℕ => (position b n:ℝ)) atTop atTop := by
    simp only [position,Rat.cast_mul,Rat.cast_natCast]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const hi
  obtain ⟨n,hn⟩ := ((ht.comp hx).eventually (gt_mem_nhds (half_pos hp))).exists
  have ho := hf _ (hpos n)
  obtain ⟨p,hp',hp''⟩ := (ho.ready.and (ho.upper.eventually (gt_mem_nhds hn))).exists
  refine ⟨Nat.pair n p, ?_⟩
  simp only [canStop,terminal,Nat.unpair_pair]
  exact ⟨hp', by exact_mod_cast hp''⟩

lemma speed_upper (hr : Names r a) (h : Service.Refines r 1) : a ≤ (speed r h:ℝ) :=
  ((Service.evaluate_spec hr (by norm_num : (0:ℚ) < 1)).2 h).2.2.1

theorem ready_of_names (hf : ∀ x : ℚ, 0 ≤ x → Names (f x) (F x))
    (ht : Tendsto F atTop (𝓝 0)) (hr : Names r a) (ha : 0 < a) (he : 0 < ε) :
    Ready f r ε := by
  have h := (hr.refines (by norm_num : (0:ℚ) < 1)).exists
  have hp : 0 < speed r h := Rat.cast_pos.mp (ha.trans_le (speed_upper hr h))
  exact ⟨h,plan_of_names hf ht (by unfold mesh; positivity) he⟩


theorem build_spec
    (hn : ∀ t, 0 ≤ t → 0 ≤ F t) (hu : ∀ t, 0 ≤ t → F t ≤ 1) (hm : Antitone F)
    (hl : ∀ x y, 0 ≤ x → x ≤ y → F x ≤ F y + a*(y-x))
    (ha : 0 < a) (hr : Names r a) (he : 0 < ε)
    (hf : ∀ x : ℚ, 0 ≤ x → Names (f x) (F x)) (h : Ready f r ε) :
    Covers (build f r ε h) F ε := by
  let R := speed r h.rate
  let b := mesh R ε
  have hR : a ≤ R := speed_upper hr h.rate
  have hp : 0 < R := Rat.cast_pos.mp (ha.trans_le hR)
  have hb : 0 < b := by unfold b mesh; positivity
  have hw : R*b ≤ ε/4 := by unfold b mesh; apply le_of_eq; field_simp
  have hx (i : ℕ) : 0 ≤ position b i := mul_nonneg (Nat.cast_nonneg _) hb.le
  let v : Plan f b ε := h.plan
  let n := lengthIndex v
  have hf' (i : ℕ) := (Service.evaluate_spec (hf _ (hx i))
    (by positivity : 0 < ε/4)).2 (v.near i)
  have hb' : canStop f b ε (Nat.find v.far) := Nat.find_spec v.far
  apply layout_spec hn hu hm hl ha hR he hb hw (u:=height v) (n:=n)
  · intro i _
    rw [← Rat.cast_natCast (α:=ℝ), ← Rat.cast_mul]
    by_cases hi : i = lengthIndex v
    · rw [height,if_pos hi,hi]
      exact ((hf _ (hx n)).sound (Nat.unpair (Nat.find v.far)).2 hb'.1).2
    · rw [height,if_neg hi]
      exact (hf' i).2.2.1
  · intro i hi
    rw [height, if_neg (ne_of_lt hi)]
    obtain ⟨_,hl',_,hw'⟩ := hf' i
    have hc := (Rat.cast_lt (K:=ℝ)).mpr hw'
    rw [show (position b i:ℝ) = (i:ℝ)*b by simp only [position,Rat.cast_mul,Rat.cast_natCast]] at hl'
    rw [Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat] at hc
    linarith only [hl',hc]
  · rw [height,if_pos (show n = lengthIndex v from rfl)]
    exact_mod_cast hb'.2

end MGkQueue.RationalGrid.Envelope
