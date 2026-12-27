module

public import WaitingSeries

@[expose] public section

/-!
# The finite observations needed for one series coefficient

The rate prefix determines a finite list of service CDF queries.
This list can be prepared before seeing the service law. One set of
observations suffices for both coefficients and every earlier term.
-/

namespace MGkQueue.RationalGrid.Queries

abbrev Test := ℚ × ℕ

def panels (p : ℕ) (q x : ℚ) : List Test :=
  if 0 < q ∧ 0 < x then
    (List.range (p+1)).flatMap fun i =>
      (List.range (i+1)).map fun (j : ℕ) => ((((j:ℚ)+1)*PhysicalCDF.mesh x i)/q, p)
  else []

def scales (r : Name) (p : ℕ) (x : ℚ) : List Test :=
  (List.range (p+1)).flatMap fun j =>
    panels p (r j).lo x ++ panels p (r j).hi x

def row (r : Name) (n p : ℕ) : List Test :=
  let R := ((n:ℚ)+1)^2
  let h := 1 / R
  let N := (n+1)^4
  scales r p R ++ (List.range (2*N+1)).flatMap fun i =>
    scales r p (min R (base h i)) ++ scales r p (min R (base h i + h/2))

/-- A list of sufficient (physical service argument, precision) queries.
Repeated entries can be removed or cached by the caller. -/
def through (r : Name) (i : ℕ) : List Test :=
  (List.range (i+1)).flatMap fun j => row r (Nat.unpair j).1 (Nat.unpair j).2

def Match (g g' : Oracle) (L : List Test) : Prop :=
  ∀ x p, (x,p) ∈ L → g x p = g' x p

variable {g g' : Oracle} {r r' : Name} {n p : ℕ}

private lemma sum_eq {f f' : ℕ → Box} {N : ℕ} (h : ∀ i, i < N → f i = f' i) :
    Box.sum f N = Box.sum f' N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Box.sum, Box.sum, h N (Nat.lt_succ_self _), ih (fun i hi => h i (by omega))]

private lemma scan_eq {f f' : ℕ → Box} {N : ℕ} (h : ∀ i, i ≤ N → f i = f' i) :
    Box.scan f N = Box.scan f' N := by
  induction N with
  | zero => exact h 0 le_rfl
  | succ N ih =>
    rw [Box.scan, Box.scan, h (N+1) le_rfl, ih (fun i hi => h i (by omega))]

lemma panels_eq {q x : ℚ} (hg : Match g g' (panels p q x)) :
    PhysicalCDF.cap g q x p = PhysicalCDF.cap g' q x p := by
  unfold PhysicalCDF.cap
  split
  · rfl
  · rename_i hx
    split
    · rfl
    · rename_i hq
      apply scan_eq
      intro i hi
      have he : PhysicalCDF.rectangle g q (PhysicalCDF.mesh x i) (i+1) p =
          PhysicalCDF.rectangle g' q (PhysicalCDF.mesh x i) (i+1) p := by
        unfold PhysicalCDF.rectangle
        congr 1
        apply sum_eq
        intro j hj
        have h := hg ((((j:ℚ)+1)*PhysicalCDF.mesh x i)/q) p (by
          rw [panels, if_pos ⟨lt_of_not_ge hq,lt_of_not_ge hx⟩]
          apply List.mem_flatMap.mpr
          refine ⟨i,List.mem_range.mpr (by omega),?_⟩
          apply List.mem_map.mpr
          exact ⟨j,List.mem_range.mpr hj,rfl⟩)
        rw [h]
      dsimp only [PhysicalCDF.row]
      rw [he]

lemma scales_eq {x : ℚ} (hr : ∀ j, j ≤ p → r j = r' j) (hg : Match g g' (scales r p x)) :
    CDFOnly.cap g r x p = CDFOnly.cap g' r' x p := by
  apply scan_eq
  intro j hj
  have fall (q : ℚ) (hq : q = (r j).lo ∨ q = (r j).hi) :
      PhysicalCDF.cap g q x p = PhysicalCDF.cap g' q x p := by
    apply panels_eq
    intro z t ht
    apply hg
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_range.mpr (by omega),List.mem_append.mpr ?_⟩
    rcases hq with rfl|rfl
    · exact .inl ht
    · exact .inr ht
  change (⟨(PhysicalCDF.cap g (r j).lo x p).lo, (PhysicalCDF.cap g (r j).hi x p).hi,
    (r j).ok && (PhysicalCDF.cap g (r j).lo x p).ok && (PhysicalCDF.cap g (r j).hi x p).ok⟩ : Box) =
    ⟨(PhysicalCDF.cap g' (r' j).lo x p).lo, (PhysicalCDF.cap g' (r' j).hi x p).hi,
    (r' j).ok && (PhysicalCDF.cap g' (r' j).lo x p).ok && (PhysicalCDF.cap g' (r' j).hi x p).ok⟩
  rw [← hr j hj, fall _ (.inl rfl), fall _ (.inr rfl)]


lemma levels_eq (hr : ∀ j, j ≤ p → r j = r' j) (hg : Match g g' (row r n p)) (i : ℕ) :
    surv (CDFOnly.row g r n) (1/((n:ℚ)+1)^2) ((n+1)^4) i p =
      surv (CDFOnly.row g' r' n) (1/((n:ℚ)+1)^2) ((n+1)^4) i p := by
  let R := ((n:ℚ)+1)^2
  let h := 1 / R
  unfold surv
  split
  · rename_i hi
    split
    · rfl
    · have hR : Match g g' (scales r p R) :=
        fun z k hz => hg z k (List.mem_append.mpr (.inl hz))
      have ha : Match g g' (scales r p (min R (base h i))) := by
        intro z k hz
        apply hg
        apply List.mem_append.mpr
        right
        apply List.mem_flatMap.mpr
        exact ⟨i,List.mem_range.mpr (by omega),List.mem_append.mpr (.inl hz)⟩
      have hb : Match g g' (scales r p (min R (base h i+h/2))) := by
        intro z k hz
        apply hg
        apply List.mem_append.mpr
        right
        apply List.mem_flatMap.mpr
        exact ⟨i,List.mem_range.mpr (by omega),List.mem_append.mpr (.inr hz)⟩
      dsimp only [CDFOnly.row, CDFOnly.clipped, fromCaps]
      dsimp only [h, R] at ha hb hR
      rw [scales_eq hr hR, scales_eq hr ha, scales_eq hr hb]
  · rfl

private lemma mix_eq {u u' f f' : ℕ → Name} {L : ℕ}
    (hu : ∀ i, u i p = u' i p) (hf : ∀ i, f i p = f' i p) :
    mix L u f p = mix L u' f' p := by
  unfold mix
  apply sum_eq
  intro i _
  rw [hu, hu, hf]

private lemma run_eq {d d' : Oracle} {x x' : Name} {k N C : ℕ} {h : ℚ}
    (hu : ∀ i, surv d h N i p = surv d' h N i p) (hx : x p = x' p) (m : ℕ) (v : QWork k) :
    run d h N C x m v p = run d' h N C x' m v p := by
  induction m generalizing v with
  | zero =>
    rw [run,run]
    apply mix_eq hu
    intro i
    unfold smooth
    rw [hx]
  | succ m ih =>
    rw [run,run]
    exact mix_eq hu (fun i => mix_eq (fun _ => rfl) (fun j => ih _))

lemma delay_eq {x x' : Name} (K : ℕ) (hr : ∀ j, j ≤ p → r j = r' j)
    (hg : Match g g' (row r n p)) (hx : x p = x' p) :
    CDFOnly.delayRows K g r x n p = CDFOnly.delayRows K g' r' x' n p := by
  simp only [CDFOnly.delayRows, Frontier.mergedTail_eq, tail]
  apply run_eq (levels_eq hr hg)
  rw [hr p le_rfl,hx]

lemma mean_eq (K : ℕ) (hr : ∀ j, j ≤ p → r j = r' j) (hg : Match g g' (row r n p)) :
    CDFOnly.meanRows K g r n p = CDFOnly.meanRows K g' r' n p := by
  simp only [CDFOnly.meanRows, stage, Frontier.mergedTail_eq, tail]
  rw [hr p le_rfl]
  congr 2
  apply sum_eq
  intro j _
  exact run_eq (levels_eq hr hg) rfl _ _


private lemma observation_eq {b b' : ℕ → Name} {i : ℕ}
    (h : b (Nat.unpair i).1 (Nat.unpair i).2 = b' (Nat.unpair i).1 (Nat.unpair i).2) :
    observation b i = observation b' i := by
  dsimp only [observation]
  rw [h]

private lemma peak_eq {s s' : ℕ → ℚ} {m : ℕ} (h : ∀ j, j < m → s j = s' j) :
    peak s m = peak s' m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [peak, peak, ih (fun j hj => h j (by omega)), h m (by omega)]

private lemma delta_eq {s s' : ℕ → ℚ} {m : ℕ} (h : ∀ j, j ≤ m → s j = s' j) :
    delta s m = delta s' m := by
  unfold delta
  rw [peak_eq (m := m+1) (fun j hj => h j (by omega)), peak_eq (m := m) (fun j hj => h j (by omega))]

/-- Equality of finite responses suffices, even if the remaining
observations are arbitrary or fail to describe probability laws. -/
theorem coefficients_eq {time time' : Name} (K i : ℕ)
    (hr : ∀ j, j ≤ i → r j = r' j) (ht : ∀ j, j ≤ i → time j = time' j)
    (hg : Match g g' (through r i)) (m : ℕ) (hm : m ≤ i) :
    tailCoefficient K g r time m = tailCoefficient K g' r' time' m ∧
    meanCoefficient K g r m = meanCoefficient K g' r' m := by
  have hp (j : ℕ) (hj : j ≤ m) : (Nat.unpair j).2 ≤ i :=
    (Nat.unpair_right_le j).trans (hj.trans hm)
  have he (j : ℕ) (hj : j ≤ m) : Match g g' (row r (Nat.unpair j).1 (Nat.unpair j).2) := by
    intro x p hx
    apply hg
    apply List.mem_flatMap.mpr
    exact ⟨j,List.mem_range.mpr (by omega),hx⟩
  constructor
  · apply delta_eq
    intro j hj
    exact observation_eq (delay_eq K (fun a ha => hr a (ha.trans (hp j hj))) (he j hj)
      (ht _ (hp j hj)))
  · apply delta_eq
    intro j hj
    exact observation_eq (mean_eq K (fun a ha => hr a (ha.trans (hp j hj))) (he j hj))

lemma panels_valid {x q z : ℚ} {t : ℕ} (h : (z,t) ∈ panels p q x) :
    0 < z ∧ t = p := by
  unfold panels at h
  split at h
  · rename_i hq
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    obtain ⟨j,_,hj⟩ := List.mem_map.mp hi
    cases hj
    obtain ⟨hq,hx⟩ := hq
    unfold PhysicalCDF.mesh
    exact ⟨by positivity, rfl⟩
  · simp at h

lemma scales_valid {x z : ℚ} {t : ℕ} (h : (z,t) ∈ scales r p x) : 0 < z ∧ t = p := by
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp hj with h|h <;> exact panels_valid h

lemma row_valid {z : ℚ} {t : ℕ} (h : (z,t) ∈ row r n p) : 0 < z ∧ t = p := by
  rcases List.mem_append.mp h with ha|hb
  · exact scales_valid ha
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hb
  rcases List.mem_append.mp hj with h|h <;> exact scales_valid h

theorem through_valid {z : ℚ} {t i : ℕ} (h : (z,t) ∈ through r i) : 0 < z ∧ t ≤ i := by
  obtain ⟨j,hj,hv⟩ := List.mem_flatMap.mp h
  have e := row_valid hv
  exact ⟨e.1, e.2.le.trans ((Nat.unpair_right_le j).trans
    (Nat.lt_succ_iff.mp (List.mem_range.mp hj)))⟩


/-- A finite data record. One can reuse the same record for any
server count and any threshold whose numerical prefix is provided. -/
structure Record where
  rates : List Box
  answers : List (Test × Box)
  deriving Repr

def record (g : Oracle) (r : Name) (i : ℕ) : Record :=
  ⟨(List.range (i+1)).map r, (through r i).dedup.map fun z => (z,g z.1 z.2)⟩

def «recall» (z : Test) : List (Test × Box) → Box
  | [] => ⟨0,0,false⟩
  | (a,v) :: xs => if a = z then v else «recall» z xs

def restore (xs : List Box) : Name := fun j => xs[j]?.getD ⟨0,0,false⟩

def Record.cdf (B : Record) : Oracle := fun x p => «recall» (x,p) B.answers

def Record.tail (B : Record) (K : ℕ) (times : List Box) (m : ℕ) : ℚ :=
  tailCoefficient K B.cdf (restore B.rates) (restore times) m

def Record.mean (B : Record) (K m : ℕ) : ℚ :=
  meanCoefficient K B.cdf (restore B.rates) m

private lemma recall_spec {z : Test} {xs : List Test} (hz : z ∈ xs) :
    «recall» z (xs.map fun a => (a,g a.1 a.2)) = g z.1 z.2 := by
  induction xs with
  | nil => cases hz
  | cons a xs ih =>
    rw [List.map_cons,«recall»]
    split
    · rename_i h
      rw [h]
    · rename_i h
      exact ih ((List.mem_cons.mp hz).resolve_left (Ne.symm h))

private lemma restore_spec (x : Name) {i j : ℕ} (hj : j ≤ i) :
    restore ((List.range (i+1)).map x) j = x j := by
  have he : j < (List.range (i+1)).length := by simpa using! Nat.lt_succ_of_le hj
  simp [restore, List.getElem?_map, List.getElem?_eq_getElem he]

/-- Every saved coefficient equals its oracle version exactly. -/
theorem record_spec (K : ℕ) (g : Oracle) (r time : Name) (i m : ℕ) (hm : m ≤ i) :
    (record g r i).tail K ((List.range (i+1)).map time) m = tailCoefficient K g r time m ∧
    (record g r i).mean K m = meanCoefficient K g r m := by
  have hg : Match g (record g r i).cdf (through r i) := by
    intro x p h
    exact (recall_spec (g := g) (List.mem_dedup.mpr h)).symm
  have a := coefficients_eq K i (fun j hj => (restore_spec r hj).symm)
    (fun j hj => (restore_spec time hj).symm) hg m hm
  exact ⟨a.1.symm,a.2.symm⟩

end MGkQueue.RationalGrid.Queries
