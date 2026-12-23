module

public import Anderson2D.Native.Defs
public import Anderson2D.Native.TerminalHG
public import Anderson2D.Native.RootAnalytic
public import Anderson2D.Sampling.Fourth
public import Anderson2D.Comparison.PassGrowth

/-!
# Windows of the exposed law

Offsets of `Box(R)`, the window data of a sample at a site, the residue of a site modulo the
candidate period, and the alignment of the window laws of the exposed law: equal laws at equal
residues on two tori, independence of distant windows, and the period averages.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open scoped ENNReal
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Native Anderson2D.Comparison

noncomputable section

namespace Anderson2D.Native

/-- Offsets `v ∈ ℤ²` with `|v|_∞ ≤ R`, indexed by `Fin (2R+1)²`. -/
abbrev Win (R : ℕ) := Fin (2 * R + 1) × Fin (2 * R + 1)

/-- The site `x + v` for the offset `v ∈ Box(R)`. -/
def winSite {N : ℕ} [NeZero N] (x : Site N) (R : ℕ) (v : Win R) : Site N :=
  (x.1 + ((((v.1 : ℕ) : ℤ) - (R : ℤ) : ℤ) : ZMod N),
    x.2 + ((((v.2 : ℕ) : ℤ) - (R : ℤ) : ℤ) : ZMod N))

/-- The window data `v ↦ (w.1(x+v), w.2(x+v))` on `Box(R)`. -/
def ctWindow (N R : ℕ) [NeZero N] (x : Site N) (w : (Site N → ℝ) × (Site N → ℝ)) :
    Win R → ℝ × ℝ :=
  fun v => (w.1 (winSite x R v), w.2 (winSite x R v))

/-- The residue `(x − c₀) mod P` in each coordinate. -/
def ctResid {N : ℕ} [NeZero N] (P : ℕ) (c₀ x : Site N) : ℕ × ℕ :=
  ((x.1 - c₀.1).val % P, (x.2 - c₀.2).val % P)

/-- The window map is measurable. -/
theorem ctWindow_measurable (N R : ℕ) [NeZero N] (x : Site N) :
    Measurable (ctWindow N R x) := by
  unfold ctWindow
  fun_prop

/-! ### Local objects of the window -/

open Anderson2D.Transmission.Resonant

/-- The integer offset `v − (R, R)` of `v ∈ Win R`, a point of `Box(R)`. -/
def exposedWindow_off (R : ℕ) (v : Win R) : Plane :=
  (((v.1 : ℕ) : ℤ) - R, ((v.2 : ℕ) : ℤ) - R)

/-- One coordinate of the sample space of the exposed law: a cell with its status, and a street
value. -/
abbrev exposedWindow_Coord (Lc : ℕ) : Type :=
  ((Bool × CellCoord Lc) × (ℝ × ℝ)) × ℝ

/-- The cell states at the candidates and the street values of a sample indexed by candidates
and sites. -/
def exposedWindow_split {C S A B : Type*} (ω : C ⊕ S → A × B) : (C → A) × (S → B) :=
  (fun c => (ω (Sum.inl c)).1, fun z => (ω (Sum.inr z)).2)

/-- The offsets `u ∈ Box(R + 10 L_c + 1)` at which `x + u` is a candidate of period `P`, for a
site `x` of residue `ρ` modulo `P`. -/
abbrev exposedWindow_Cand (Lc P R : ℕ) (ρ : ℕ × ℕ) : Type :=
  {u : Win (R + 10 * Lc + 1) // (P : ℤ) ∣ (ρ.1 : ℤ) + (exposedWindow_off _ u).1 ∧
    (P : ℤ) ∣ (ρ.2 : ℤ) + (exposedWindow_off _ u).2}

/-- The window data at a site of residue `ρ`, read off the cells at the candidate offsets and the
streets of the window by the placement rule of the exposed law (37.1). -/
def exposedWindow_local (Lc P R : ℕ) (σ : ℝ) (ρ : ℕ × ℕ)
    (ω : exposedWindow_Cand Lc P R ρ ⊕ Win R → exposedWindow_Coord Lc) : Win R → ℝ × ℝ := by
  classical
  exact fun v =>
    (if h : ∃ p : exposedWindow_Cand Lc P R ρ × CellSlot Lc,
        exposedWindow_off _ p.1.val + slotPlane Lc p.2 = exposedWindow_off R v then
      (ω (Sum.inl h.choose.1)).1.1.2 h.choose.2 +
        (if h.choose.2 = none ∧ (ω (Sum.inl h.choose.1)).1.1.1 = true then
          (ω (Sum.inl h.choose.1)).1.2.2 else 0)
     else (ω (Sum.inr v)).2,
     if h : ∃ u : exposedWindow_Cand Lc P R ρ,
        exposedWindow_off _ u.val = exposedWindow_off R v then
       (if (ω (Sum.inl h.choose)).1.1.1 = true then σ * (ω (Sum.inl h.choose)).1.2.1 else 0)
     else 0)

/-- The candidates and sites of the torus of side `N` read by the window at `x`. -/
def exposedWindow_emb {N : ℕ} [NeZero N] (Lc P R : ℕ) (c₀ x : Site N) (ρ : ℕ × ℕ)
    (hmem : ∀ u : exposedWindow_Cand Lc P R ρ, winSite x _ u.val ∈ candSet N P c₀) :
    exposedWindow_Cand Lc P R ρ ⊕ Win R → candSet N P c₀ ⊕ Site N
  | Sum.inl u => Sum.inl ⟨winSite x _ u.val, hmem u⟩
  | Sum.inr v => Sum.inr (winSite x R v)

/-! ### Geometry -/

private theorem exposedWindow_winSite_eq {N : ℕ} [NeZero N] (x : Site N) (R : ℕ) (v : Win R) :
    winSite x R v = cellEmb N x (exposedWindow_off R v) := rfl

private theorem exposedWindow_cellEmb_cellEmb {N : ℕ} [NeZero N] (x : Site N) (a b : Plane) :
    cellEmb N (cellEmb N x a) b = cellEmb N x (a + b) := by
  simp only [cellEmb, Prod.fst_add, Prod.snd_add, Int.cast_add]
  ext <;> simp [add_assoc]

private theorem exposedWindow_off_bound (R : ℕ) (v : Win R) :
    (-(R : ℤ) ≤ (exposedWindow_off R v).1 ∧ (exposedWindow_off R v).1 ≤ R) ∧
      (-(R : ℤ) ≤ (exposedWindow_off R v).2 ∧ (exposedWindow_off R v).2 ≤ R) := by
  have h1 := v.1.isLt
  have h2 := v.2.isLt
  simp only [exposedWindow_off]
  omega

private theorem exposedWindow_slot_bound {Lc : ℕ} (hLc : 1 ≤ Lc) (s : CellSlot Lc) :
    (-(10 * (Lc : ℤ) + 1) ≤ (slotPlane Lc s).1 ∧ (slotPlane Lc s).1 ≤ 10 * Lc + 1) ∧
      (-(10 * (Lc : ℤ) + 1) ≤ (slotPlane Lc s).2 ∧ (slotPlane Lc s).2 ≤ 10 * Lc + 1) := by
  have hcell : ∀ x : Plane, x ∈ Resonant.cellSet Lc →
      (-(10 * (Lc : ℤ) + 1) ≤ x.1 ∧ x.1 ≤ 10 * Lc + 1) ∧
        (-(10 * (Lc : ℤ) + 1) ≤ x.2 ∧ x.2 ≤ 10 * Lc + 1) := by
    intro x hx
    simp only [Resonant.cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    omega
  rcases s with _ | s | q
  · simp only [slotPlane, Prod.fst_zero, Prod.snd_zero]
    constructor <;> constructor <;> omega
  · exact hcell _ (Finset.mem_of_mem_erase s.property)
  · have hq : layerSite Lc q ∈ Set.range (layerSite Lc) := ⟨q, rfl⟩
    rw [(layerSite_spec Lc hLc).2] at hq
    obtain ⟨-, x, hx, hadj⟩ := hq
    simp only [Resonant.cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    simp only [planeAdj] at hadj
    change (-(10 * (Lc : ℤ) + 1) ≤ (layerSite Lc q).1 ∧ (layerSite Lc q).1 ≤ 10 * Lc + 1) ∧
      (-(10 * (Lc : ℤ) + 1) ≤ (layerSite Lc q).2 ∧ (layerSite Lc q).2 ≤ 10 * Lc + 1)
    omega

private theorem exposedWindow_slot_injective {Lc : ℕ} (hLc : 1 ≤ Lc) :
    Function.Injective (slotPlane Lc) := by
  have h0 : (0 : Plane) ∈ Resonant.cellSet Lc := by
    simp only [Resonant.cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Prod.fst_zero,
      Prod.snd_zero]
    omega
  have hlay : ∀ q, slotPlane Lc (some (Sum.inr q)) ∉ Resonant.cellSet Lc := fun q => by
    have hq : slotPlane Lc (some (Sum.inr q)) ∈ Set.range (layerSite Lc) := ⟨q, rfl⟩
    rw [(layerSite_spec Lc hLc).2] at hq
    exact hq.1
  intro s s' h
  rcases s with _ | s | q <;> rcases s' with _ | s' | q'
  · rfl
  · exact absurd h.symm (Finset.ne_of_mem_erase s'.property)
  · exact absurd (h ▸ h0) (hlay q')
  · exact absurd h (Finset.ne_of_mem_erase s.property)
  · have : s = s' := Subtype.ext h
    rw [this]
  · exact absurd (h ▸ Finset.mem_of_mem_erase s.property) (hlay q')
  · exact absurd (h.symm ▸ h0) (hlay q)
  · exact absurd (h.symm ▸ Finset.mem_of_mem_erase s'.property) (hlay q)
  · have : q = q' := (layerSite_spec Lc hLc).1 h
    rw [this]

private theorem exposedWindow_castHom_val {L P : ℕ} [NeZero L] (hPL : P ∣ L) (a : ZMod L) :
    ZMod.castHom hPL (ZMod P) a = (a.val : ZMod P) := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

private theorem exposedWindow_candSet_residue {L P : ℕ} [NeZero L] (hPL : P ∣ L)
    {c₀ z : Site L} (hz : z ∈ candSet L P c₀) :
    ZMod.castHom hPL (ZMod P) z.1 = ZMod.castHom hPL (ZMod P) c₀.1 ∧
      ZMod.castHom hPL (ZMod P) z.2 = ZMod.castHom hPL (ZMod P) c₀.2 := by
  simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  obtain ⟨h1, h2⟩ := hz
  refine ⟨?_, ?_⟩
  · rw [← sub_eq_zero, ← map_sub, exposedWindow_castHom_val, ZMod.natCast_eq_zero_iff]
    exact h1
  · rw [← sub_eq_zero, ← map_sub, exposedWindow_castHom_val, ZMod.natCast_eq_zero_iff]
    exact h2

/-- Cells of distinct candidates are disjoint and each cell is placed injectively. -/
private theorem exposedWindow_placement_injective {L Lc P : ℕ} [NeZero L] (hLc : 1 ≤ Lc)
    (hP : P = 100 * Lc) (hPL : P ∣ L) (c₀ : Site L) :
    Function.Injective fun p : candSet L P c₀ × CellSlot Lc =>
      cellEmb L (p.1 : Site L) (slotPlane Lc p.2) := by
  rintro ⟨⟨c, hc⟩, s⟩ ⟨⟨c', hc'⟩, s'⟩ h
  simp only [cellEmb] at h
  obtain ⟨hc1, hc2⟩ := exposedWindow_candSet_residue hPL hc
  obtain ⟨hc1', hc2'⟩ := exposedWindow_candSet_residue hPL hc'
  have hb := exposedWindow_slot_bound hLc s
  have hb' := exposedWindow_slot_bound hLc s'
  have key : ∀ (a b : ℤ) (u u' : ZMod L), ZMod.castHom hPL (ZMod P) u =
      ZMod.castHom hPL (ZMod P) u' → u + (a : ZMod L) = u' + (b : ZMod L) →
      -(10 * (Lc : ℤ) + 1) ≤ a → a ≤ 10 * Lc + 1 → -(10 * (Lc : ℤ) + 1) ≤ b →
      b ≤ 10 * Lc + 1 → a = b := by
    intro a b u u' hu hab ha1 ha2 hb1 hb2
    have h1 := congrArg (ZMod.castHom hPL (ZMod P)) hab
    simp only [map_add, map_intCast, hu, add_right_inj] at h1
    have h2 : ((P : ℕ) : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b P).1 h1
    have h3 : b - a = 0 := Int.eq_zero_of_abs_lt_dvd h2 (by
      rw [abs_lt, hP]; push_cast; constructor <;> omega)
    omega
  have hx1 : (slotPlane Lc s).1 = (slotPlane Lc s').1 := by
    refine key _ _ c.1 c'.1 (hc1.trans hc1'.symm) ?_ hb.1.1 hb.1.2 hb'.1.1 hb'.1.2
    exact congrArg Prod.fst h
  have hx2 : (slotPlane Lc s).2 = (slotPlane Lc s').2 := by
    refine key _ _ c.2 c'.2 (hc2.trans hc2'.symm) ?_ hb.2.1 hb.2.2 hb'.2.1 hb'.2.2
    exact congrArg Prod.snd h
  have hs : slotPlane Lc s = slotPlane Lc s' := Prod.ext hx1 hx2
  rw [hs] at h
  have hcc : c = c' := add_right_cancel h
  subst hcc
  rw [exposedWindow_slot_injective hLc hs]

/-- Divisibility of the value of `a + e` by a divisor `P` of the side reads off the residue. -/
private theorem exposedWindow_dvd_val {N P : ℕ} [NeZero N] (hPN : P ∣ N) (a : ZMod N) (e : ℤ) :
    P ∣ (a + (e : ZMod N)).val ↔ (P : ℤ) ∣ ((a.val % P : ℕ) : ℤ) + e := by
  have h1 : (N : ℤ) ∣ ((a.val : ℤ) + e) - ((a + (e : ZMod N)).val : ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    push_cast
    simp
  have h2 : (P : ℤ) ∣ ((a.val : ℤ) + e) - ((a + (e : ZMod N)).val : ℤ) :=
    (Int.natCast_dvd_natCast.2 hPN).trans h1
  have h3 : (P : ℤ) ∣ ((a.val : ℤ) + e) - (((a.val % P : ℕ) : ℤ) + e) := by
    have h4 := Nat.mod_add_div a.val P
    refine ⟨(a.val / P : ℕ), ?_⟩
    have h5 : (a.val : ℤ) = ((a.val % P : ℕ) : ℤ) + P * ((a.val / P : ℕ) : ℤ) := by
      exact_mod_cast h4.symm
    linarith
  rw [← Int.natCast_dvd_natCast]
  constructor
  · intro h
    have e1 : ((a.val % P : ℕ) : ℤ) + e = ((a + (e : ZMod N)).val : ℤ) +
        ((((a.val : ℤ) + e) - ((a + (e : ZMod N)).val : ℤ)) -
          (((a.val : ℤ) + e) - (((a.val % P : ℕ) : ℤ) + e))) := by ring
    rw [e1]
    exact dvd_add h (dvd_sub h2 h3)
  · intro h
    have e1 : ((a + (e : ZMod N)).val : ℤ) = (((a.val % P : ℕ) : ℤ) + e) +
        ((((a.val : ℤ) + e) - (((a.val % P : ℕ) : ℤ) + e)) -
          (((a.val : ℤ) + e) - ((a + (e : ZMod N)).val : ℤ))) := by ring
    rw [e1]
    exact dvd_add h (dvd_sub h3 h2)

/-- The site `x + e` is a candidate iff `ρ + e ≡ 0 (mod P)` in each coordinate, where `ρ` is the
residue of `x`. -/
private theorem exposedWindow_mem {N P : ℕ} [NeZero N] (hPN : P ∣ N) {c₀ x : Site N}
    {ρ : ℕ × ℕ} (hρ : ctResid P c₀ x = ρ) (e : Plane) :
    cellEmb N x e ∈ candSet N P c₀ ↔ (P : ℤ) ∣ (ρ.1 : ℤ) + e.1 ∧ (P : ℤ) ∣ (ρ.2 : ℤ) + e.2 := by
  subst hρ
  simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and, cellEmb, ctResid,
    Prod.fst_add, Prod.snd_add]
  have h1 : x.1 + (e.1 : ZMod N) - c₀.1 = (x.1 - c₀.1) + (e.1 : ZMod N) := by ring
  have h2 : x.2 + (e.2 : ZMod N) - c₀.2 = (x.2 - c₀.2) + (e.2 : ZMod N) := by ring
  rw [h1, h2, exposedWindow_dvd_val hPN, exposedWindow_dvd_val hPN]

private theorem exposedWindow_memCand {N Lc P R : ℕ} [NeZero N] (hPN : P ∣ N) {c₀ x : Site N}
    {ρ : ℕ × ℕ} (hρ : ctResid P c₀ x = ρ) (u : exposedWindow_Cand Lc P R ρ) :
    winSite x _ u.val ∈ candSet N P c₀ :=
  (exposedWindow_mem hPN hρ _).2 u.property

/-- Equal casts of integers at distance `< N` are equal. -/
private theorem exposedWindow_intCast_inj {N : ℕ} [NeZero N] {a b : ℤ} (B : ℕ) (h2B : 2 * B < N)
    (ha1 : -(B : ℤ) ≤ a) (ha2 : a ≤ B) (hb1 : -(B : ℤ) ≤ b) (hb2 : b ≤ B)
    (h : (a : ZMod N) = (b : ZMod N)) : a = b := by
  have hd : (N : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b N).1 h
  have h0 : b - a = 0 := Int.eq_zero_of_abs_lt_dvd hd (by
    rw [abs_lt]; constructor <;> omega)
  omega

/-- Distinct offsets of `Box(R)` give distinct sites when `2R < N`. -/
private theorem exposedWindow_winSite_inj {N : ℕ} [NeZero N] (x : Site N) (R : ℕ)
    (hR : 2 * R < N) {v v' : Win R} (h : winSite x R v = winSite x R v') : v = v' := by
  have hb := exposedWindow_off_bound R v
  have hb' := exposedWindow_off_bound R v'
  simp only [winSite, Prod.mk.injEq, add_right_inj] at h
  have e1 := exposedWindow_intCast_inj R hR hb.1.1 hb.1.2 hb'.1.1 hb'.1.2 h.1
  have e2 := exposedWindow_intCast_inj R hR hb.2.1 hb.2.2 hb'.2.1 hb'.2.2 h.2
  simp only [exposedWindow_off] at e1 e2
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- The cyclic distance of `a + e` and `a` is at most `|e|`. -/
private theorem exposedWindow_cyc_le {N : ℕ} [NeZero N] (a : ZMod N) (e : ℤ) (B : ℕ)
    (h1 : -(B : ℤ) ≤ e) (h2 : e ≤ B) : cyclicDist (a + (e : ZMod N)) a ≤ B := by
  unfold cyclicDist
  have s1 : a + (e : ZMod N) - a = (e : ZMod N) := by ring
  have s2 : a - (a + (e : ZMod N)) = ((-e : ℤ) : ZMod N) := by push_cast; ring
  rw [s1, s2]
  rcases le_or_gt 0 e with he | he
  · refine (min_le_left _ _).trans ?_
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le he
    rw [Int.cast_natCast, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)
  · refine (min_le_right _ _).trans ?_
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 he.le)
    rw [hn, Int.cast_natCast, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)

/-- The torus distance of `x + e` and `x` is at most `|e|_∞`. -/
private theorem exposedWindow_torusDist_le {N : ℕ} [NeZero N] (y : Site N) (e : Plane) (B : ℕ)
    (h1 : -(B : ℤ) ≤ e.1) (h2 : e.1 ≤ B) (h3 : -(B : ℤ) ≤ e.2) (h4 : e.2 ≤ B) :
    torusDist (cellEmb N y e) y ≤ B :=
  max_le (exposedWindow_cyc_le y.1 e.1 B h1 h2) (exposedWindow_cyc_le y.2 e.2 B h3 h4)

/-! ### The window as a function of the local data -/

/-- On the torus of side `N`, the window at `x` is the local window map of the residue of `x`
applied to the cells of the nearby candidates and the streets of the window. -/
private theorem exposedWindow_formula {N Lc P R : ℕ} [NeZero N] (hLc : 1 ≤ Lc)
    (hP : P = 100 * Lc) (hPN : P ∣ N) (c₀ x : Site N) (σ : ℝ) (ρ : ℕ × ℕ)
    (hρ : ctResid P c₀ x = ρ) (ω : candSet N P c₀ ⊕ Site N → exposedWindow_Coord Lc) :
    ctWindow N R x (exposedMap N Lc P c₀ σ (exposedWindow_split ω)) =
      exposedWindow_local Lc P R σ ρ
        (fun k => ω (exposedWindow_emb Lc P R c₀ x ρ (exposedWindow_memCand hPN hρ) k)) := by
  classical
  funext v
  have hwin := exposedWindow_winSite_eq x R v
  have hob := exposedWindow_off_bound R v
  unfold ctWindow exposedMap exposedWindow_local
  refine Prod.ext ?_ ?_
  · dsimp only
    by_cases hK : ∃ p : exposedWindow_Cand Lc P R ρ × CellSlot Lc,
        exposedWindow_off _ p.1.val + slotPlane Lc p.2 = exposedWindow_off R v
    · have hspec : cellEmb N (winSite x _ hK.choose.1.val) (slotPlane Lc hK.choose.2) =
          winSite x R v := by
        rw [exposedWindow_winSite_eq, exposedWindow_cellEmb_cellEmb, hK.choose_spec, hwin]
      have hN' : ∃ p : candSet N P c₀ × CellSlot Lc,
          cellEmb N (p.1 : Site N) (slotPlane Lc p.2) = winSite x R v :=
        ⟨(⟨_, exposedWindow_memCand hPN hρ hK.choose.1⟩, hK.choose.2), hspec⟩
      rw [dite_eq_left hN', dite_eq_left hK]
      have hc : hN'.choose = (⟨_, exposedWindow_memCand hPN hρ hK.choose.1⟩, hK.choose.2) :=
        exposedWindow_placement_injective hLc hP hPN c₀ (hN'.choose_spec.trans hspec.symm)
      rw [hc]
      rfl
    · have hN' : ¬∃ p : candSet N P c₀ × CellSlot Lc,
          cellEmb N (p.1 : Site N) (slotPlane Lc p.2) = winSite x R v := by
        rintro ⟨⟨⟨c, hc⟩, q⟩, hcq⟩
        apply hK
        have hsb := exposedWindow_slot_bound hLc q
        set e : Plane := exposedWindow_off R v - slotPlane Lc q with he
        have hce : c = cellEmb N x e := by
          simp only [cellEmb] at hcq ⊢
          rw [hwin] at hcq
          simp only [cellEmb] at hcq
          have hq1 := congrArg Prod.fst hcq
          have hq2 := congrArg Prod.snd hcq
          simp only [Prod.fst_add, Prod.snd_add] at hq1 hq2
          refine Prod.ext ?_ ?_
          · simp only [he, Prod.fst_sub, Int.cast_sub, Prod.fst_add]
            linear_combination hq1
          · simp only [he, Prod.snd_sub, Int.cast_sub, Prod.snd_add]
            linear_combination hq2
        rw [hce] at hc
        have hres := (exposedWindow_mem hPN hρ e).1 hc
        have he1 : 0 ≤ e.1 + (R + 10 * Lc + 1 : ℕ) := by
          simp only [he, Prod.fst_sub]; push_cast; omega
        have he2 : 0 ≤ e.2 + (R + 10 * Lc + 1 : ℕ) := by
          simp only [he, Prod.snd_sub]; push_cast; omega
        let u : Win (R + 10 * Lc + 1) :=
          (⟨(e.1 + (R + 10 * Lc + 1 : ℕ)).toNat, by
              simp only [he, Prod.fst_sub] at he1 ⊢; push_cast at he1 ⊢; omega⟩,
            ⟨(e.2 + (R + 10 * Lc + 1 : ℕ)).toNat, by
              simp only [he, Prod.snd_sub] at he2 ⊢; push_cast at he2 ⊢; omega⟩)
        have hu : exposedWindow_off _ u = e := by
          simp only [exposedWindow_off, u]
          ext <;> simp only <;> omega
        refine ⟨(⟨u, by rw [hu]; exact hres⟩, q), ?_⟩
        change exposedWindow_off _ u + slotPlane Lc q = exposedWindow_off R v
        rw [hu, he, sub_add_cancel]
      rw [dite_eq_right hN', dite_eq_right hK]
      rfl
  · dsimp only
    by_cases hK : ∃ u : exposedWindow_Cand Lc P R ρ,
        exposedWindow_off _ u.val = exposedWindow_off R v
    · have hsite : winSite x _ hK.choose.val = winSite x R v := by
        rw [exposedWindow_winSite_eq, hK.choose_spec, hwin]
      have hz : winSite x R v ∈ candSet N P c₀ :=
        hsite ▸ exposedWindow_memCand hPN hρ hK.choose
      rw [dite_eq_left hz, dite_eq_left hK]
      have hsub : (⟨winSite x R v, hz⟩ : candSet N P c₀) =
          ⟨winSite x _ hK.choose.val, exposedWindow_memCand hPN hρ hK.choose⟩ :=
        Subtype.ext hsite.symm
      rw [hsub]
      rfl
    · have hz : winSite x R v ∉ candSet N P c₀ := by
        intro hz
        apply hK
        rw [hwin] at hz
        have hres := (exposedWindow_mem hPN hρ _).1 hz
        let u : Win (R + 10 * Lc + 1) :=
          (⟨((exposedWindow_off R v).1 + (R + 10 * Lc + 1 : ℕ)).toNat, by push_cast; omega⟩,
            ⟨((exposedWindow_off R v).2 + (R + 10 * Lc + 1 : ℕ)).toNat, by push_cast; omega⟩)
        have k1 : (exposedWindow_off R v).1 = ((v.1 : ℕ) : ℤ) - R := rfl
        have k2 : (exposedWindow_off R v).2 = ((v.2 : ℕ) : ℤ) - R := rfl
        have hu : exposedWindow_off _ u = exposedWindow_off R v := by
          simp only [u]
          conv_lhs => simp only [exposedWindow_off]
          ext <;> simp only <;> push_cast <;> omega
        exact ⟨⟨u, by rw [hu]; exact hres⟩, hu⟩
      rw [dite_eq_right hz, dite_eq_right hK]

/-- The local index map of the window at `x` is injective once `2R + 2P ≤ N`. -/
private theorem exposedWindow_emb_injective {N Lc P R : ℕ} [NeZero N] (hLc : 1 ≤ Lc)
    (hP : P = 100 * Lc) (hRN : 2 * R + 2 * P ≤ N) (c₀ x : Site N) (ρ : ℕ × ℕ)
    (hmem : ∀ u : exposedWindow_Cand Lc P R ρ, winSite x _ u.val ∈ candSet N P c₀) :
    Function.Injective (exposedWindow_emb Lc P R c₀ x ρ hmem) := by
  have h1 : 2 * (R + 10 * Lc + 1) < N := by omega
  have h2 : 2 * R < N := by omega
  rintro (u | v) (u' | v') h
  · simp only [exposedWindow_emb, Sum.inl.injEq, Subtype.mk.injEq] at h
    exact congrArg Sum.inl (Subtype.ext (exposedWindow_winSite_inj x _ h1 h))
  · simp [exposedWindow_emb] at h
  · simp [exposedWindow_emb] at h
  · simp only [exposedWindow_emb, Sum.inr.injEq] at h
    exact congrArg Sum.inr (exposedWindow_winSite_inj x R h2 h)

private theorem exposedWindow_local_measurable (Lc P R : ℕ) (σ : ℝ) (ρ : ℕ × ℕ) :
    Measurable (exposedWindow_local Lc P R σ ρ) := by
  classical
  have hc : ∀ i : exposedWindow_Cand Lc P R ρ ⊕ Win R,
      Measurable fun ω : exposedWindow_Cand Lc P R ρ ⊕ Win R → exposedWindow_Coord Lc => ω i :=
    fun i => measurable_pi_apply i
  unfold exposedWindow_local
  refine Measurable.of_eval fun v => Measurable.prodMk ?_ ?_
  · by_cases h : ∃ p : exposedWindow_Cand Lc P R ρ × CellSlot Lc,
        exposedWindow_off _ p.1.val + slotPlane Lc p.2 = exposedWindow_off R v
    · simp only [dite_eq_left h]
      generalize h.choose = q
      refine Measurable.add ((measurable_pi_apply q.2).comp (measurable_snd.comp
        (measurable_fst.comp (measurable_fst.comp (hc _))))) ?_
      by_cases hs : q.2 = none
      · simp only [hs, true_and]
        exact Measurable.ite
          (measurableSet_eq_fun (measurable_fst.comp (measurable_fst.comp
            (measurable_fst.comp (hc _)))) measurable_const)
          (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp (hc _))))
          measurable_const
      · simp [hs]
    · simp only [dite_eq_right h]
      exact measurable_snd.comp (hc _)
  · by_cases h : ∃ u : exposedWindow_Cand Lc P R ρ,
        exposedWindow_off _ u.val = exposedWindow_off R v
    · simp only [dite_eq_left h]
      exact Measurable.ite
        (measurableSet_eq_fun (measurable_fst.comp (measurable_fst.comp
          (measurable_fst.comp (hc _)))) measurable_const)
        (measurable_const.mul (measurable_fst.comp (measurable_snd.comp
          (measurable_fst.comp (hc _))))) measurable_const
    · simp only [dite_eq_right h]
      exact measurable_const

/-! ### Product measures -/

/-- The image of an i.i.d. product under an injective reindexing is the i.i.d. product. -/
private theorem exposedWindow_pi_comp {I K X : Type*} [Fintype I] [Fintype K]
    [MeasurableSpace X] (α : Measure X) [IsProbabilityMeasure α] (j : K → I)
    (hj : Function.Injective j) :
    (Measure.pi fun _ : I => α).map (fun ω k => ω (j k)) = Measure.pi fun _ : K => α := by
  classical
  have hm : Measurable fun (ω : I → X) k => ω (j k) :=
    Measurable.of_eval fun k => measurable_pi_apply _
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let t : I → Set X := fun i => if h : ∃ k, j k = i then s h.choose else Set.univ
  have ht : ∀ k, t (j k) = s k := by
    intro k
    have h : ∃ k', j k' = j k := ⟨k, rfl⟩
    simp only [t, dite_eq_left h]
    rw [hj h.choose_spec]
  have hpre : (fun (ω : I → X) k => ω (j k)) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h i
      by_cases hi : ∃ k, j k = i
      · obtain ⟨k, rfl⟩ := hi
        rw [ht]
        exact h k
      · simp [t, hi]
    · intro h k
      rw [← ht]
      exact h (j k)
  rw [hpre, Measure.pi_pi,
    ← Fintype.prod_subtype_mul_prod_subtype (fun i => ∃ k, j k = i) (fun i => α (t i))]
  have h2 : ∏ i : {i // ¬∃ k, j k = i}, α (t i) = 1 :=
    Finset.prod_eq_one fun i _ => by simp [t, i.property]
  rw [h2, mul_one]
  have hbij : Function.Bijective
      (fun k : K => (⟨j k, k, rfl⟩ : {i // ∃ k, j k = i})) :=
    ⟨fun a b hab => hj (congrArg Subtype.val hab), fun ⟨i, k, hk⟩ => ⟨k, Subtype.ext hk⟩⟩
  exact (Fintype.prod_equiv (Equiv.ofBijective _ hbij) (fun k => α (s k)) _
    fun k => by simp [ht]).symm

/-- An i.i.d. product of pairs over `C ⊕ S`, read as cells on `C` and streets on `S`, is the
product of the two i.i.d. products. -/
private theorem exposedWindow_pi_split {C S A B : Type*} [Fintype C] [Fintype S]
    [MeasurableSpace A] [MeasurableSpace B] (α : Measure A) (β : Measure B)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    (Measure.pi fun _ : C ⊕ S => α.prod β).map exposedWindow_split =
      (Measure.pi fun _ : C => α).prod (Measure.pi fun _ : S => β) := by
  have hmp := measurePreserving_sumPiEquivProdPi (X := fun _ : C ⊕ S => A × B)
    (fun _ => α.prod β)
  have hθ1 : Measurable fun (g : C → A × B) c => (g c).1 := by fun_prop
  have hθ2 : Measurable fun (g : S → A × B) z => (g z).2 := by fun_prop
  have hfun : (exposedWindow_split : (C ⊕ S → A × B) → (C → A) × (S → B)) =
      Prod.map (fun (g : C → A × B) c => (g c).1) (fun (g : S → A × B) z => (g z).2) ∘
        MeasurableEquiv.sumPiEquivProdPi (fun _ : C ⊕ S => A × B) := by
    funext ω
    rfl
  rw [hfun, ← Measure.map_map (hθ1.prodMap hθ2) (MeasurableEquiv.measurable _), hmp.map_eq,
    ← Measure.map_prod_map _ _ hθ1 hθ2,
    Measure.pi_map_pi (fun _ => measurable_fst.aemeasurable),
    Measure.pi_map_pi (fun _ => measurable_snd.aemeasurable),
    Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, measure_univ, one_smul, one_smul]

private theorem exposedWindow_cellStateLaw_prob {Lc : ℕ} (μ : Measure (Bool × CellCoord Lc))
    [IsProbabilityMeasure μ] (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (cellStateLaw μ ν) := by
  have ht : MeasurableSet {p : Bool × CellCoord Lc | p.1 = true} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have hf : MeasurableSet {p : Bool × CellCoord Lc | p.1 = false} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have hd : Disjoint {p : Bool × CellCoord Lc | p.1 = true} {p | p.1 = false} :=
    Set.disjoint_left.2 fun p h1 h2 => by simp_all
  have hu : {p : Bool × CellCoord Lc | p.1 = true} ∪ {p | p.1 = false} = Set.univ := by
    ext p; cases p.1 <;> simp
  refine ⟨?_⟩
  rw [cellStateLaw, add_apply, ← Set.univ_prod_univ, Measure.prod_prod,
    Measure.prod_prod]
  simp only [measure_univ, mul_one, Measure.restrict_apply_univ]
  rw [← measure_union hd hf, hu, measure_univ]

/-- The exposed law with one status law `s` at every candidate is the image of the i.i.d.
product of `(cell with status) × street` over candidates and sites. -/
private theorem exposedWindow_law_split {N Lc P : ℕ} [NeZero N] (c₀ : Site N) (M σ : ℝ)
    (μ : Measure (Bool × CellCoord Lc)) [IsProbabilityMeasure μ] (s : Measure (ℝ × ℝ))
    [IsProbabilityMeasure s] :
    (exposedLaw N Lc P c₀ M σ μ fun _ => s) =
      (Measure.pi fun _ : candSet N P c₀ ⊕ Site N =>
        (cellStateLaw μ s).prod (gaussianReal 0 (Real.toNNReal M⁻¹))).map
        (exposedMap N Lc P c₀ σ ∘ exposedWindow_split) := by
  have := exposedWindow_cellStateLaw_prob μ s
  have hΦ : Measurable (exposedWindow_split :
      (candSet N P c₀ ⊕ Site N → exposedWindow_Coord Lc) → _) := by
    unfold exposedWindow_split
    fun_prop
  rw [← Measure.map_map (exposedMap_measurable N Lc P c₀ σ) hΦ, exposedWindow_pi_split]
  rfl

/-- The window law at a site of residue `ρ` on a torus with `P ∣ N` and `2R + 2P ≤ N` is the
image of the i.i.d. product on the local index under the local window map. -/
private theorem exposedWindow_law {N Lc P R : ℕ} [NeZero N] (hLc : 1 ≤ Lc) (hP : P = 100 * Lc)
    (hPN : P ∣ N) (hRN : 2 * R + 2 * P ≤ N) (c₀ x : Site N) (M σ : ℝ)
    (μ : Measure (Bool × CellCoord Lc)) [IsProbabilityMeasure μ] (s : Measure (ℝ × ℝ))
    [IsProbabilityMeasure s] (ρ : ℕ × ℕ) (hρ : ctResid P c₀ x = ρ) :
    (exposedLaw N Lc P c₀ M σ μ fun _ => s).map (ctWindow N R x) =
      (Measure.pi fun _ : exposedWindow_Cand Lc P R ρ ⊕ Win R =>
        (cellStateLaw μ s).prod (gaussianReal 0 (Real.toNNReal M⁻¹))).map
        (exposedWindow_local Lc P R σ ρ) := by
  have := exposedWindow_cellStateLaw_prob μ s
  have hΦ : Measurable (exposedWindow_split :
      (candSet N P c₀ ⊕ Site N → exposedWindow_Coord Lc) → _) := by
    unfold exposedWindow_split
    fun_prop
  have hE := (exposedMap_measurable N Lc P c₀ σ).comp hΦ
  have hj : Measurable fun (ω : candSet N P c₀ ⊕ Site N → exposedWindow_Coord Lc) k =>
      ω (exposedWindow_emb Lc P R c₀ x ρ (exposedWindow_memCand hPN hρ) k) :=
    Measurable.of_eval fun k => measurable_pi_apply _
  have hfun : ctWindow N R x ∘ (exposedMap N Lc P c₀ σ ∘ exposedWindow_split) =
      exposedWindow_local Lc P R σ ρ ∘ fun ω k =>
        ω (exposedWindow_emb Lc P R c₀ x ρ (exposedWindow_memCand hPN hρ) k) :=
    funext fun ω => exposedWindow_formula hLc hP hPN c₀ x σ ρ hρ ω
  rw [exposedWindow_law_split, Measure.map_map (ctWindow_measurable N R x) hE, hfun,
    ← Measure.map_map (exposedWindow_local_measurable Lc P R σ ρ) hj,
    exposedWindow_pi_comp _ _ (exposedWindow_emb_injective hLc hP hRN c₀ x ρ _)]

private theorem exposedWindow_one_le {M : ℝ} {N : ℕ} [NeZero N] (hN : candPeriod M ∣ N) :
    1 ≤ cellSide M := by
  rcases Nat.eq_zero_or_pos (cellSide M) with h | h
  · rw [candPeriod, h, mul_zero, zero_dvd_iff] at hN
    exact absurd hN (NeZero.ne N)
  · exact h

/-! ### Independence of distant windows -/

/-- The sample coordinates read by the window at `x`: the candidates whose cell meets the
window, and the sites of the window. -/
def exposedWindow_reads {N Lc P : ℕ} [NeZero N] (c₀ x : Site N) (R : ℕ) :
    candSet N P c₀ ⊕ Site N → Prop :=
  Sum.elim (fun c => ∃ v : Win R, ∃ q : CellSlot Lc,
      cellEmb N (c : Site N) (slotPlane Lc q) = winSite x R v)
    (fun z => ∃ v : Win R, winSite x R v = z)

/-- The window at `x` depends only on the coordinates it reads. -/
private theorem exposedWindow_dep {N Lc P R : ℕ} [NeZero N] (c₀ x : Site N) (σ : ℝ)
    (ω ω' : candSet N P c₀ ⊕ Site N → exposedWindow_Coord Lc)
    (h : ∀ i, exposedWindow_reads (Lc := Lc) c₀ x R i → ω i = ω' i) :
    ctWindow N R x (exposedMap N Lc P c₀ σ (exposedWindow_split ω)) =
      ctWindow N R x (exposedMap N Lc P c₀ σ (exposedWindow_split ω')) := by
  classical
  funext v
  unfold ctWindow exposedMap
  refine Prod.ext ?_ ?_
  · dsimp only
    by_cases hz : ∃ p : candSet N P c₀ × CellSlot Lc,
        cellEmb N (p.1 : Site N) (slotPlane Lc p.2) = winSite x R v
    · rw [dite_eq_left hz, dite_eq_left hz]
      have e := h (Sum.inl hz.choose.1) ⟨v, hz.choose.2, hz.choose_spec⟩
      have e' : (exposedWindow_split ω).1 hz.choose.1 = (exposedWindow_split ω').1 hz.choose.1 :=
        congrArg Prod.fst e
      rw [e']
    · rw [dite_eq_right hz, dite_eq_right hz]
      have e := h (Sum.inr (winSite x R v)) ⟨v, rfl⟩
      simp only [exposedWindow_split, e]
  · dsimp only
    by_cases hz : winSite x R v ∈ candSet N P c₀
    · rw [dite_eq_left hz, dite_eq_left hz]
      have e := h (Sum.inl ⟨_, hz⟩) ⟨v, none, by
        simp [cellEmb, slotPlane]⟩
      have e' : (exposedWindow_split ω).1 ⟨_, hz⟩ = (exposedWindow_split ω').1 ⟨_, hz⟩ :=
        congrArg Prod.fst e
      rw [e']
    · rw [dite_eq_right hz, dite_eq_right hz]

/-- Windows at torus distance `> 2R + 2P` read disjoint coordinates. -/
private theorem exposedWindow_reads_disjoint {N Lc P R : ℕ} [NeZero N] (hLc : 1 ≤ Lc)
    (hP : P = 100 * Lc) {c₀ x y : Site N} (hxy : 2 * R + 2 * P < torusDist x y)
    (i : candSet N P c₀ ⊕ Site N) (hx : exposedWindow_reads (Lc := Lc) c₀ x R i)
    (hy : exposedWindow_reads (Lc := Lc) c₀ y R i) : False := by
  rcases i with c | z
  · obtain ⟨v₁, q₁, h₁⟩ := hx
    obtain ⟨v₂, q₂, h₂⟩ := hy
    have b1 := exposedWindow_slot_bound hLc q₁
    have b2 := exposedWindow_slot_bound hLc q₂
    have o1 := exposedWindow_off_bound R v₁
    have o2 := exposedWindow_off_bound R v₂
    rw [exposedWindow_winSite_eq] at h₁ h₂
    set e : Plane := (slotPlane Lc q₁ - exposedWindow_off R v₁) -
      (slotPlane Lc q₂ - exposedWindow_off R v₂) with he
    have hxe : x = cellEmb N y e := by
      simp only [cellEmb] at h₁ h₂ ⊢
      have k1 := congrArg Prod.fst h₁
      have k2 := congrArg Prod.snd h₁
      have k3 := congrArg Prod.fst h₂
      have k4 := congrArg Prod.snd h₂
      simp only [Prod.fst_add, Prod.snd_add] at k1 k2 k3 k4
      refine Prod.ext ?_ ?_
      · simp only [he, Prod.fst_sub, Int.cast_sub, Prod.fst_add]
        linear_combination k3 - k1
      · simp only [he, Prod.snd_sub, Int.cast_sub, Prod.snd_add]
        linear_combination k4 - k2
    have hd := exposedWindow_torusDist_le y e (2 * R + 20 * Lc + 2)
      (by simp only [he, Prod.fst_sub]; push_cast; omega)
      (by simp only [he, Prod.fst_sub]; push_cast; omega)
      (by simp only [he, Prod.snd_sub]; push_cast; omega)
      (by simp only [he, Prod.snd_sub]; push_cast; omega)
    rw [← hxe] at hd
    omega
  · obtain ⟨v₁, h₁⟩ := hx
    obtain ⟨v₂, h₂⟩ := hy
    have o1 := exposedWindow_off_bound R v₁
    have o2 := exposedWindow_off_bound R v₂
    rw [exposedWindow_winSite_eq] at h₁ h₂
    set e : Plane := exposedWindow_off R v₂ - exposedWindow_off R v₁ with he
    have hxe : x = cellEmb N y e := by
      simp only [cellEmb] at h₁ h₂ ⊢
      have k1 := congrArg Prod.fst (h₁.trans h₂.symm)
      have k2 := congrArg Prod.snd (h₁.trans h₂.symm)
      simp only [Prod.fst_add, Prod.snd_add] at k1 k2
      refine Prod.ext ?_ ?_
      · simp only [he, Prod.fst_sub, Int.cast_sub, Prod.fst_add]
        linear_combination k1
      · simp only [he, Prod.snd_sub, Int.cast_sub, Prod.snd_add]
        linear_combination k2
    have hd := exposedWindow_torusDist_le y e (2 * R)
      (by simp only [he, Prod.fst_sub]; omega) (by simp only [he, Prod.fst_sub]; omega)
      (by simp only [he, Prod.snd_sub]; omega) (by simp only [he, Prod.snd_sub]; omega)
    rw [← hxe] at hd
    omega

/-- Functions of disjoint blocks of coordinates of an i.i.d. product are independent. -/
private theorem exposedWindow_indep_of_local {I X Y Z : Type*} [Fintype I] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] (α : Measure X) [IsProbabilityMeasure α] (x₀ : X)
    (S T : Finset I) (hST : Disjoint S T) {F : (I → X) → Y} {G : (I → X) → Z}
    (hF : Measurable F) (hG : Measurable G)
    (hFS : ∀ ω ω' : I → X, (∀ i ∈ S, ω i = ω' i) → F ω = F ω')
    (hGT : ∀ ω ω' : I → X, (∀ i ∈ T, ω i = ω' i) → G ω = G ω') :
    IndepFun F G (Measure.pi fun _ : I => α) := by
  classical
  let ext : ∀ U : Finset I, (U → X) → I → X := fun U r i => if h : i ∈ U then r ⟨i, h⟩ else x₀
  have hext : ∀ U, Measurable (ext U) := fun U => Measurable.of_eval fun i => by
    by_cases h : i ∈ U
    · simp only [ext, dite_eq_left h]
      exact measurable_pi_apply _
    · simp only [ext, dite_eq_right h]
      exact measurable_const
  have hrest : ∀ (U : Finset I) (ω : I → X), ∀ i ∈ U, ω i = ext U (fun j : U => ω j) i :=
    fun U ω i hi => by simp [ext, hi]
  have hI : iIndepFun (fun i (ω : I → X) => ω i) (Measure.pi fun _ : I => α) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have h2 := (hI.indepFun_finset S T hST fun i => measurable_pi_apply i).comp
    (hF.comp (hext S)) (hG.comp (hext T))
  have e1 : (F ∘ ext S) ∘ (fun (ω : I → X) (i : S) => ω i) = F :=
    funext fun ω => (hFS _ _ (hrest S ω)).symm
  have e2 : (G ∘ ext T) ∘ (fun (ω : I → X) (i : T) => ω i) = G :=
    funext fun ω => (hGT _ _ (hrest T ω)).symm
  rwa [e1, e2] at h2

/-- Independence passes to an image measure. -/
private theorem exposedWindow_indepFun_map {Ω E X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure Ω} {φ : Ω → E}
    (hφ : Measurable φ) {f : E → X} {g : E → Y} (hf : Measurable f) (hg : Measurable g)
    (h : IndepFun (f ∘ φ) (g ∘ φ) μ) : IndepFun f g (μ.map φ) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro A B hA hB
  rw [Measure.map_apply hφ ((hf hA).inter (hg hB)), Measure.map_apply hφ (hf hA),
    Measure.map_apply hφ (hg hB)]
  exact h A B hA hB

/-- (W2) Windows at distance `> 2R + 2P_*` are independent. -/
theorem ct_window_indep (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M))
    (hcell : IsProbabilityMeasure (stdCellLaw χ M D₁ D₂ Db cc))
    (s : Measure (ℝ × ℝ)) [IsProbabilityMeasure s] (N : ℕ) [NeZero N]
    (hN : candPeriod M ∣ N) (c₀ : Site N) (R : ℕ) (x y : Site N)
    (hxy : 2 * R + 2 * candPeriod M < torusDist x y) :
    IndepFun (ctWindow N R x) (ctWindow N R y) (stdExposed χ M D₁ D₂ Db cc N c₀ fun _ => s) := by
  classical
  have := hcell
  have := exposedWindow_cellStateLaw_prob (stdCellLaw χ M D₁ D₂ Db cc) s
  have hLc := exposedWindow_one_le hN
  have hΦ : Measurable (exposedWindow_split :
      (candSet N (candPeriod M) c₀ ⊕ Site N → exposedWindow_Coord (cellSide M)) → _) := by
    unfold exposedWindow_split
    fun_prop
  have hE := (exposedMap_measurable N (cellSide M) (candPeriod M) c₀ (markProb M)).comp hΦ
  change IndepFun _ _ (exposedLaw N (cellSide M) (candPeriod M) c₀ M (markProb M)
    (stdCellLaw χ M D₁ D₂ Db cc) fun _ => s)
  rw [exposedWindow_law_split]
  refine exposedWindow_indepFun_map hE (ctWindow_measurable N R x) (ctWindow_measurable N R y) ?_
  refine exposedWindow_indep_of_local _ (((false, 0), (0, 0)), 0)
    (Finset.univ.filter (exposedWindow_reads (Lc := cellSide M) c₀ x R))
    (Finset.univ.filter (exposedWindow_reads (Lc := cellSide M) c₀ y R)) ?_
    ((ctWindow_measurable N R x).comp hE) ((ctWindow_measurable N R y).comp hE) ?_ ?_
  · rw [Finset.disjoint_left]
    intro i hi hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact exposedWindow_reads_disjoint hLc rfl hxy i hi hj
  · intro ω ω' h
    exact exposedWindow_dep c₀ x _ ω ω' fun i hi => h i (by simpa using hi)
  · intro ω ω' h
    exact exposedWindow_dep c₀ y _ ω ω' fun i hi => h i (by simpa using hi)

/-! ### Period averages -/

private theorem exposedWindow_sum_zmod (N : ℕ) [NeZero N] (g : ℕ → ℝ≥0∞) :
    ∑ a : ZMod N, g a.val = ∑ i ∈ Finset.range N, g i := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_bijective (fun a : ZMod N => (⟨a.val, ZMod.val_lt a⟩ : Fin N))
    ⟨fun a b hab => ZMod.val_injective N (congrArg Fin.val hab), fun i =>
      ⟨((i : ℕ) : ZMod N), Fin.ext (ZMod.val_cast_of_lt i.isLt)⟩⟩ _ _ fun _ => rfl

/-- `P` consecutive integers form a complete residue system modulo `P`. -/
private theorem exposedWindow_sum_block (P : ℕ) (hP : 0 < P) (c : ℕ) (φ : ℕ → ℝ≥0∞) :
    ∑ i ∈ Finset.range P, φ ((c + i) % P) = ∑ n ∈ Finset.range P, φ n := by
  have : NeZero P := ⟨hP.ne'⟩
  rw [← exposedWindow_sum_zmod P (fun i => φ ((c + i) % P)), ← exposedWindow_sum_zmod P φ]
  have h : ∀ a : ZMod P, (c + a.val) % P = ((c : ZMod P) + a).val := by
    intro a
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_add_mod]
  simp only [h]
  exact Fintype.sum_equiv (Equiv.addLeft (c : ZMod P)) _ _ fun _ => rfl

private theorem exposedWindow_sum_periods (P : ℕ) (hP : 0 < P) (c m : ℕ) (φ : ℕ → ℝ≥0∞) :
    ∑ i ∈ Finset.range (m * P), φ ((c + i) % P) = m * ∑ n ∈ Finset.range P, φ n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have h : ∀ i, (c + (m * P + i)) % P = (c + m * P + i) % P := fun i => by
      rw [add_assoc]
    simp only [h, exposedWindow_sum_block P hP]
    push_cast
    ring

private theorem exposedWindow_sum_le (P : ℕ) (hP : 0 < P) (c l m : ℕ) (hl : l ≤ m * P)
    (φ : ℕ → ℝ≥0∞) :
    ∑ i ∈ Finset.range l, φ ((c + i) % P) ≤ m * ∑ n ∈ Finset.range P, φ n := by
  rw [← exposedWindow_sum_periods P hP c m φ]
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hl)

/-- Adding a natural number to a site of the torus adds it to the residue modulo a divisor `P`
of the side. -/
private theorem exposedWindow_val_add_mod {N P : ℕ} [NeZero N] (hPN : P ∣ N) (a : ZMod N)
    (n : ℕ) : (a + (n : ZMod N)).val % P = (a.val + n) % P := by
  obtain ⟨k, hk⟩ := hPN
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_mod_of_dvd _ ⟨k, hk⟩]
  have h1 := Nat.mod_add_div n N
  have h2 : a.val + n = a.val + n % N + P * (k * (n / N)) := by
    rw [← mul_assoc, ← hk]
    omega
  rw [h2, Nat.add_mul_mod_self_left]

/-- Sum over the torus of a function of the residue: each residue class has `(N/P)²` sites. -/
private theorem exposedWindow_period_sum {N P : ℕ} [NeZero N] (hPN : P ∣ N) (hP : 0 < P)
    (c₀ : Site N) (H : ℕ × ℕ → ℝ≥0∞) :
    ((N : ℝ≥0∞) ^ 2)⁻¹ * ∑ x, H (ctResid P c₀ x) =
      ((P : ℝ≥0∞) ^ 2)⁻¹ * ∑ a ∈ Finset.range P, ∑ b ∈ Finset.range P, H (a, b) := by
  obtain ⟨k, hk⟩ := hPN
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact NeZero.ne N (by simpa using hk)
  have e1 : ∑ x, H (ctResid P c₀ x) = ∑ y : Site N, H (y.1.val % P, y.2.val % P) :=
    Fintype.sum_equiv (Equiv.subRight c₀) _ _ fun x => rfl
  have e2 : ∑ y : Site N, H (y.1.val % P, y.2.val % P) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, H (i % P, j % P) := by
    rw [Fintype.sum_prod_type]
    rw [← exposedWindow_sum_zmod N (fun i => ∑ j ∈ Finset.range N, H (i % P, j % P))]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact exposedWindow_sum_zmod N (fun j => H (a.val % P, j % P))
  have e3 : ∀ φ : ℕ → ℝ≥0∞, ∑ i ∈ Finset.range N, φ (i % P) =
      k * ∑ n ∈ Finset.range P, φ n := by
    intro φ
    rw [← exposedWindow_sum_periods P hP 0 k φ, hk, mul_comm]
    simp only [zero_add]
  have e4 := e3 (fun a => ∑ j ∈ Finset.range N, H (a, j % P))
  have e5 : ∀ a, ∑ j ∈ Finset.range N, H (a, j % P) = k * ∑ b ∈ Finset.range P, H (a, b) :=
    fun a => e3 (fun b => H (a, b))
  rw [e1, e2, e4, Finset.sum_congr rfl fun a _ => e5 a, ← Finset.mul_sum, hk]
  push_cast
  have hk1 : ((k : ℝ≥0∞) ^ 2) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hk0)
  have hk2 : ((k : ℝ≥0∞) ^ 2) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top k)
  rw [mul_pow, ENNReal.mul_inv (Or.inr hk2) (Or.inr hk1)]
  calc ((P : ℝ≥0∞) ^ 2)⁻¹ * ((k : ℝ≥0∞) ^ 2)⁻¹ *
        (k * (k * ∑ a ∈ Finset.range P, ∑ b ∈ Finset.range P, H (a, b)))
      = ((P : ℝ≥0∞) ^ 2)⁻¹ * (((k : ℝ≥0∞) ^ 2)⁻¹ * (k : ℝ≥0∞) ^ 2) *
          ∑ a ∈ Finset.range P, ∑ b ∈ Finset.range P, H (a, b) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hk1 hk2, mul_one]

/-- A box of side `l ≥ P` meets each residue class at most `⌈l/P⌉²` times. -/
private theorem exposedWindow_box_sum {N P : ℕ} [NeZero N] (hPN : P ∣ N) (hP : 0 < P)
    (c₀ z : Site N) (H : ℕ × ℕ → ℝ≥0∞) (l : ℕ) (hl : P ≤ l) :
    ((l : ℝ≥0∞) ^ 2)⁻¹ * ∑ x ∈ boxSq N l z, H (ctResid P c₀ x) ≤
      (1 + (P : ℝ≥0∞) / l) ^ 2 *
        (((P : ℝ≥0∞) ^ 2)⁻¹ * ∑ a ∈ Finset.range P, ∑ b ∈ Finset.range P, H (a, b)) := by
  set m := (l + P - 1) / P with hm
  have hmP : l ≤ m * P ∧ m * P ≤ l + P := by
    have h1 := Nat.div_add_mod (l + P - 1) P
    have h2 := Nat.mod_lt (l + P - 1) hP
    rw [← hm, mul_comm P m] at h1
    constructor <;> omega
  set S := ∑ a ∈ Finset.range P, ∑ b ∈ Finset.range P, H (a, b) with hS
  have hbox : ∑ x ∈ boxSq N l z, H (ctResid P c₀ x) ≤ m * (m * S) := by
    unfold boxSq
    refine (Finset.sum_image_le_of_nonneg fun _ _ => by simp).trans ?_
    have hres : ∀ p : ℕ × ℕ, ctResid P c₀ (z.1 + (p.1 : ZMod N), z.2 + (p.2 : ZMod N)) =
        (((z.1 - c₀.1).val + p.1) % P, ((z.2 - c₀.2).val + p.2) % P) := by
      intro p
      simp only [ctResid]
      rw [show z.1 + (p.1 : ZMod N) - c₀.1 = (z.1 - c₀.1) + (p.1 : ZMod N) by ring,
        show z.2 + (p.2 : ZMod N) - c₀.2 = (z.2 - c₀.2) + (p.2 : ZMod N) by ring,
        exposedWindow_val_add_mod hPN, exposedWindow_val_add_mod hPN]
    simp only [hres]
    rw [Finset.sum_product]
    calc ∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l,
          H (((z.1 - c₀.1).val + i) % P, ((z.2 - c₀.2).val + j) % P)
        ≤ ∑ i ∈ Finset.range l, m * ∑ b ∈ Finset.range P,
          H (((z.1 - c₀.1).val + i) % P, b) :=
          Finset.sum_le_sum fun i _ => exposedWindow_sum_le P hP _ l m hmP.1
            (fun b => H (((z.1 - c₀.1).val + i) % P, b))
      _ = m * ∑ i ∈ Finset.range l, ∑ b ∈ Finset.range P,
          H (((z.1 - c₀.1).val + i) % P, b) := by rw [Finset.mul_sum]
      _ ≤ m * (m * S) := by
          gcongr
          exact exposedWindow_sum_le P hP _ l m hmP.1
            (fun a => ∑ b ∈ Finset.range P, H (a, b))
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hP.trans_le hl
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hreal : ((l : ℝ) ^ 2)⁻¹ * (m : ℝ) ^ 2 ≤ (1 + (P : ℝ) / l) ^ 2 * ((P : ℝ) ^ 2)⁻¹ := by
    have hmP' : (m : ℝ) * P ≤ l + P := by exact_mod_cast hmP.2
    have e1 : ((l : ℝ) ^ 2)⁻¹ * (m : ℝ) ^ 2 = ((m * P) / (l * P)) ^ 2 := by
      field_simp
    have e2 : (1 + (P : ℝ) / l) ^ 2 * ((P : ℝ) ^ 2)⁻¹ = ((l + P) / (l * P)) ^ 2 := by
      field_simp
    rw [e1, e2]
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hmP' (by positivity)) 2
  have key : ((l : ℝ≥0∞) ^ 2)⁻¹ * (m : ℝ≥0∞) ^ 2 ≤
      (1 + (P : ℝ≥0∞) / l) ^ 2 * ((P : ℝ≥0∞) ^ 2)⁻¹ := by
    have e1 : ((l : ℝ≥0∞) ^ 2)⁻¹ * (m : ℝ≥0∞) ^ 2 =
        ENNReal.ofReal (((l : ℝ) ^ 2)⁻¹ * (m : ℝ) ^ 2) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_pow hl0.le, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast]
    have e2 : (1 + (P : ℝ≥0∞) / l) ^ 2 * ((P : ℝ≥0∞) ^ 2)⁻¹ =
        ENNReal.ofReal ((1 + (P : ℝ) / l) ^ 2 * ((P : ℝ) ^ 2)⁻¹) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_div_of_pos hl0, ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_pow hP0.le, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    rw [e1, e2]
    exact ENNReal.ofReal_le_ofReal hreal
  calc ((l : ℝ≥0∞) ^ 2)⁻¹ * ∑ x ∈ boxSq N l z, H (ctResid P c₀ x)
      ≤ ((l : ℝ≥0∞) ^ 2)⁻¹ * (m * (m * S)) := by gcongr
    _ = ((l : ℝ≥0∞) ^ 2)⁻¹ * (m : ℝ≥0∞) ^ 2 * S := by ring
    _ ≤ (1 + (P : ℝ≥0∞) / l) ^ 2 * ((P : ℝ≥0∞) ^ 2)⁻¹ * S := by gcongr
    _ = _ := by ring

/-- (W3) Period averages of residue-indexed window functionals agree on the two tori, and a box
of side `l ≥ P_*` loses at most `(1 + P_*/l)²`. -/
theorem ct_window_average (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M))
    (hcell : IsProbabilityMeasure (stdCellLaw χ M D₁ D₂ Db cc))
    (s : Measure (ℝ × ℝ)) [IsProbabilityMeasure s] (N L : ℕ) [NeZero N] [NeZero L]
    (hN : candPeriod M ∣ N) (hL : candPeriod M ∣ L) (c₀ : Site N) (c₀' : Site L) (R : ℕ)
    (hRN : 2 * R + 2 * candPeriod M ≤ N) (hRL : 2 * R + 2 * candPeriod M ≤ L)
    (f : ℕ × ℕ → (Win R → ℝ × ℝ) → ℝ≥0∞) (hf : ∀ ρ, Measurable (f ρ)) :
    ((N : ℝ≥0∞) ^ 2)⁻¹ * ∑ x, ∫⁻ w, f (ctResid (candPeriod M) c₀ x) (ctWindow N R x w)
        ∂(stdExposed χ M D₁ D₂ Db cc N c₀ fun _ => s) =
      ((L : ℝ≥0∞) ^ 2)⁻¹ * ∑ x', ∫⁻ w, f (ctResid (candPeriod M) c₀' x') (ctWindow L R x' w)
        ∂(stdExposed χ M D₁ D₂ Db cc L c₀' fun _ => s) ∧
    ∀ l : ℕ, candPeriod M ≤ l → l ≤ N → ∀ z : Site N,
      ((l : ℝ≥0∞) ^ 2)⁻¹ * ∑ x ∈ boxSq N l z,
          ∫⁻ w, f (ctResid (candPeriod M) c₀ x) (ctWindow N R x w)
            ∂(stdExposed χ M D₁ D₂ Db cc N c₀ fun _ => s) ≤
        (1 + (candPeriod M : ℝ≥0∞) / l) ^ 2 * (((N : ℝ≥0∞) ^ 2)⁻¹ *
          ∑ x, ∫⁻ w, f (ctResid (candPeriod M) c₀ x) (ctWindow N R x w)
            ∂(stdExposed χ M D₁ D₂ Db cc N c₀ fun _ => s)) := by
  have := hcell
  have hLc := exposedWindow_one_le hN
  have hP : 0 < candPeriod M := by unfold candPeriod; omega
  let H : ℕ × ℕ → ℝ≥0∞ := fun ρ => ∫⁻ u, f ρ u
    ∂((Measure.pi fun _ : exposedWindow_Cand (cellSide M) (candPeriod M) R ρ ⊕ Win R =>
      (cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) s).prod
        (gaussianReal 0 (Real.toNNReal M⁻¹))).map
      (exposedWindow_local (cellSide M) (candPeriod M) R (markProb M) ρ))
  have hG : ∀ (K : ℕ) [NeZero K] (c : Site K), candPeriod M ∣ K →
      2 * R + 2 * candPeriod M ≤ K → ∀ z : Site K,
      ∫⁻ w, f (ctResid (candPeriod M) c z) (ctWindow K R z w)
        ∂(stdExposed χ M D₁ D₂ Db cc K c fun _ => s) = H (ctResid (candPeriod M) c z) := by
    intro K _ c hK hRK z
    rw [← lintegral_map (hf _) (ctWindow_measurable K R z)]
    exact congrArg (fun ν => ∫⁻ u, f (ctResid (candPeriod M) c z) u ∂ν)
      (exposedWindow_law hLc rfl hK hRK c z M (markProb M) _ s _ rfl)
  have sN : ∑ x, ∫⁻ w, f (ctResid (candPeriod M) c₀ x) (ctWindow N R x w)
      ∂(stdExposed χ M D₁ D₂ Db cc N c₀ fun _ => s) = ∑ x, H (ctResid (candPeriod M) c₀ x) :=
    Finset.sum_congr rfl fun x _ => hG N c₀ hN hRN x
  have sL : ∑ x', ∫⁻ w, f (ctResid (candPeriod M) c₀' x') (ctWindow L R x' w)
      ∂(stdExposed χ M D₁ D₂ Db cc L c₀' fun _ => s) = ∑ x', H (ctResid (candPeriod M) c₀' x') :=
    Finset.sum_congr rfl fun x _ => hG L c₀' hL hRL x
  refine ⟨?_, fun l hl _ z => ?_⟩
  · rw [sN, sL, exposedWindow_period_sum hN hP, exposedWindow_period_sum hL hP]
  · rw [sN, Finset.sum_congr rfl fun x _ => hG N c₀ hN hRN x, exposedWindow_period_sum hN hP]
    exact exposedWindow_box_sum hN hP c₀ z H l hl

end Anderson2D.Native
