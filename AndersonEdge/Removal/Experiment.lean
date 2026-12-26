module

public import AndersonEdge.MainDefs
public import AndersonEdge.Removal.Basic
public import AndersonEdge.Removal.CentralShift
public import AndersonEdge.Removal.TileLaw
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The removal experiment of a tile law

The torus has `m²` tiles of `b` units, `q` sites per unit: `N = b m` units and `N q` sites on a
side. The contacts lie on the lattice of the units. The experiment of §44.3 is stated on the sites
and, by elimination of the other sites, on the torus of units; the energy of the two is the same.
The local incident average is (44.2) [eq:A3], and the time-zero and terminal bounds are
(44.3)–(44.5) [eq:A4], [eq:A5], [eq:A6].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal ComplexOrder

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sampling

/-! ### Tiles on the torus -/

section Glue

variable {b q m : ℕ}

/-- The tile of a site. -/
def tileOf (b q m : ℕ) (x : Site (b * m * q)) : Site m :=
  ((x.1.val / (b * q) : ℕ), (x.2.val / (b * q) : ℕ))

/-- The position of a site in its tile. -/
def tilePos (b q m : ℕ) [NeZero b] [NeZero q] (x : Site (b * m * q)) : Fin (b * q) × Fin (b * q) :=
  (Fin.ofNat (b * q) x.1.val, Fin.ofNat (b * q) x.2.val)

/-- The site of the centre of a tile. -/
def centreSite (b q m : ℕ) (c : Site m) : Site (b * m * q) :=
  ((c.1.val * (b * q) + b / 2 * q : ℕ), (c.2.val * (b * q) + b / 2 * q : ℕ))

/-- The function on the sites with the values `f` at the centres of the tiles and zero elsewhere. -/
def atCentres (b q m : ℕ) [NeZero b] [NeZero q] (f : Site m → ℝ) (x : Site (b * m * q)) : ℝ :=
  if tilePos b q m x = tileCtr b q then f (tileOf b q m x) else 0

/-- The potential on the torus of the standardized fields of the tiles. -/
def gluePot (b q m : ℕ) [NeZero b] [NeZero q] (M : ℝ) (w : Site m → TileField (b * q))
    (x : Site (b * m * q)) : ℝ :=
  w (tileOf b q m x) (tilePos b q m x) / Real.sqrt M

/-- The site of a lattice point of the torus of units. -/
def contactSite (N q : ℕ) (z : Site N) : Site (N * q) := ((z.1.val * q : ℕ), (z.2.val * q : ℕ))

end Glue

/-! ### The contact matrix -/

section Contact

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

open Classical in
/-- The matrix `H - E` on the sites outside the range of `κ`. -/
def offBlock (κ : ι → V) (E : ℝ) (H : Matrix V V ℝ) :
    Matrix ↥(Set.range κ)ᶜ ↥(Set.range κ)ᶜ ℝ :=
  H.submatrix Subtype.val Subtype.val - E • 1

open Classical in
/-- The matrix on `ι` after elimination of the sites outside the range of `κ` at the energy `E`. -/
def contactHam (κ : ι → V) (E : ℝ) (H : Matrix V V ℝ) : Matrix ι ι ℝ :=
  H.submatrix κ κ - H.submatrix κ (Subtype.val : ↥(Set.range κ)ᶜ → V) * (offBlock κ E H)⁻¹ *
    H.submatrix (Subtype.val : ↥(Set.range κ)ᶜ → V) κ

end Contact

/-! ### The experiment -/

section Experiment

variable {b q : ℕ} [NeZero b] [NeZero q]

/-- The removal experiment of a tile law on the torus of sites (§44.3): strength `p` at the centres
of the marked tiles. -/
def tileSites (χ : ℝ → ℝ) (s : TileScale) (A τ : ℝ) (t : Tile b q) (ν : Measure ℝ) (m n : ℕ)
    [NeZero m] : Removal where
  χ := χ
  Astar := A
  sig := s.p
  E := s.E
  N := b * m * q
  Ω := Site m → t.Sample
  law := Measure.pi fun _ => t.law s ν
  ham w := torusHam (b * m * q) (gluePot b q m s.M fun c => (w c).2.2)
  str w := atCentres b q m fun c => if (w c).1 = 1 then s.p else 0
  ncp := n
  τ := τ

/-- The same experiment on the torus of units, of side `N = b m`: the other sites are eliminated.
For `q = 1` nothing is eliminated. -/
def tileRemoval (χ : ℝ → ℝ) (s : TileScale) (A τ : ℝ) (t : Tile b q) (ν : Measure ℝ) (m n : ℕ)
    [NeZero m] : Removal where
  χ := χ
  Astar := A
  sig := s.p
  E := s.E
  N := b * m
  Ω := Site m → t.Sample
  law := Measure.pi fun _ => t.law s ν
  ham w := contactHam (contactSite (b * m) q) s.E
    (torusHam (b * m * q) (gluePot b q m s.M fun c => (w c).2.2))
  str w z := atCentres b q m (fun c => if (w c).1 = 1 then s.p else 0) (contactSite (b * m) q z)
  ncp := n
  τ := τ

/-- The bounds (44.3)–(44.5) [eq:A4], [eq:A5], [eq:A6] at size `K`, for squares of side `l₀` and the
terminal time `T`. -/
structure TimeBounds (e : Removal) (K Cin Cbox Cst T : ℝ) (l₀ : ℕ) : Prop where
  /-- (44.3) [eq:A4]. -/
  fourth : ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy (e.initial w) ∂e.law ≤ Real.exp (2 * K)
  /-- The first half of (44.4) [eq:A5]. -/
  start : e.energy 0 ≤ Cin * K
  /-- The second half of (44.4) [eq:A5]. -/
  box : ∀ z : Site e.N, ∫ w, max (boxAvg e.N l₀ (siteEnergy (e.initial w)) z - Cbox * K) 0 ∂e.law ≤
    K ^ (-500 : ℝ)
  /-- (44.5) [eq:A6]. -/
  terminal : ((e.N : ℝ) ^ 2)⁻¹ * e.mean (fun w A y => ∑ i, scatAlpha (e.state w A y) i) T ≤
    Cst * Real.exp (-T + 2 * K)

end Experiment

/-! ### The local incident average -/

section Incident

variable {b q : ℕ} [NeZero b] [NeZero q]

/-- The inverse on one tile with field `x`, real shift `y` and strength `a` at the centre, and the
exterior term `Z`. -/
def localG (s : TileScale) (x : TileField (b * q)) (y a : ℝ)
    (Z : Matrix (Fin (b * q) × Fin (b * q)) (Fin (b * q) × Fin (b * q)) ℂ) :
    Matrix (Fin (b * q) × Fin (b * q)) (Fin (b * q) × Fin (b * q)) ℂ :=
  ((tileHop (b * q) + Matrix.diagonal fun i => x i / Real.sqrt s.M +
      if i = tileCtr b q then y else 0).map (fun r => (r : ℂ)) - (s.E : ℂ) • 1 -
    Complex.I • Matrix.diagonal (fun i => if i = tileCtr b q then (a : ℂ) else 0) + Z)⁻¹

/-- An exterior term `Z` and an incident source `g` (§47.1, §60.4): `Z` is complex symmetric, both
vanish on the core, and `g g^* ≤ -Im Z`. They arise by elimination of the other tiles, with any
fixed real shifts, contacts, probes and passive feedback there. -/
structure IsExterior (s : TileScale)
    (Z : Matrix (Fin (b * q) × Fin (b * q)) (Fin (b * q) × Fin (b * q)) ℂ)
    (g : Fin (b * q) × Fin (b * q) → ℂ) : Prop where
  /-- The exterior term is complex symmetric. -/
  symm : Zᵀ = Z
  /-- It vanishes on the core. -/
  core : ∀ i ∈ tileSquare b q s.rc, ∀ j, Z i j = 0
  /-- The source vanishes on the core. -/
  source : ∀ i ∈ tileSquare b q s.rc, g i = 0
  /-- The source is dominated by the dissipation of the exterior. -/
  passive : ((2 * Complex.I)⁻¹ • (Zᴴ - Z) - vecMulVec g (star g)).PosSemidef

/-- The local incident average (44.2) [eq:A3], (47.1) [eq:P51] on presence, with factor `ε`,
threshold `θ` and additive error `δ`, for every number `r` of surviving ordinary pieces, every
exterior and every source. The average is over the marked field and the shifts of the `n - r` closed
pieces. -/
def LocalIncident (χ : ℝ → ℝ) (s : TileScale) (A τ ξ ε θ δ : ℝ) (t : Tile b q) (n : ℕ) : Prop :=
  ∀ r ≤ n, ∀ Z g, IsExterior s Z g →
    let β := copyBeta τ n
    let a := s.p * (τ + β * r)
    let G := fun (w : t.Lab × TileField (b * q)) (y : ℝ) => localG s w.2 y a Z
    let o := tileCtr b q
    let amp := fun w y => 4 * a * ‖∑ j, G w y o j * g j‖ ^ 2
    let μ := fun w y => if 0 < r then closeMean (shiftLaw χ (A / s.p) β.toNNReal) β
      (1 + 2 * Complex.I * ((s.p * β : ℝ) : ℂ) * G w y o o) else 0
    let avg := fun f : t.Lab × TileField (b * q) → ℝ → ℝ =>
      ∫ w, ∫ y, f w y ∂partialShift χ A (s.p * β) (n - r) ∂t.present
    avg (fun w y => (‖μ w y‖ + (‖Complex.I + ξ * A * G w y o o‖ ^ 2)⁻¹ +
        if A * ‖G w y o o‖ ≤ θ then 1 else 0) * amp w y) ≤ ε * avg amp + δ

end Incident

/-! ### Elimination of sites -/

/-- Schur complement: the inverse on the retained sites. -/
private theorem experiment_schur_inv {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableEq ι] (κ : ι → V) [DecidablePred (· ∈ Set.range κ)] (hκ : Function.Injective κ)
    (A : Matrix V V ℂ)
    (hu : IsUnit (A.submatrix (Subtype.val : ↥(Set.range κ)ᶜ → V)
      (Subtype.val : ↥(Set.range κ)ᶜ → V)).det) (i j : ι) :
    (A.submatrix κ κ - A.submatrix κ (Subtype.val : ↥(Set.range κ)ᶜ → V) *
      (A.submatrix (Subtype.val : ↥(Set.range κ)ᶜ → V) (Subtype.val : ↥(Set.range κ)ᶜ → V))⁻¹ *
        A.submatrix Subtype.val κ : Matrix ι ι ℂ)⁻¹ i j = A⁻¹ (κ i) (κ j) := by
  let e : ι ⊕ ↥(Set.range κ)ᶜ ≃ V :=
    ((Equiv.ofInjective κ hκ).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range κ))
  have e1 : ∀ i, e (Sum.inl i) = κ i := fun i => by simp [e]
  have e2 : ∀ x : ↥(Set.range κ)ᶜ, e (Sum.inr x) = x := fun x => by simp [e]
  set D := A.submatrix (Subtype.val : ↥(Set.range κ)ᶜ → V) (Subtype.val : ↥(Set.range κ)ᶜ → V)
    with hD
  let := Matrix.invertibleOfIsUnitDet D hu
  have hb : A.submatrix e e = fromBlocks (A.submatrix κ κ)
      (A.submatrix κ Subtype.val) (A.submatrix Subtype.val κ) D := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;> simp [e1, e2, hD]
  have hr : A⁻¹ (κ i) (κ j) = (A.submatrix e e)⁻¹ (Sum.inl i) (Sum.inl j) := by
    rw [inv_submatrix_equiv, submatrix_apply, e1, e1]
  rw [hr, hb]
  by_cases h : IsUnit (A.submatrix κ κ - A.submatrix κ (Subtype.val : ↥(Set.range κ)ᶜ → V) *
      ⅟D * A.submatrix Subtype.val κ)
  · let := h.invertible
    let := fromBlocks₂₂Invertible (A.submatrix κ κ) (A.submatrix κ Subtype.val)
      (A.submatrix Subtype.val κ) D
    rw [← invOf_eq_nonsing_inv (fromBlocks _ _ _ _), invOf_fromBlocks₂₂_eq, fromBlocks_apply₁₁]
    simp only [invOf_eq_nonsing_inv]
  · have h2 : ¬ IsUnit (fromBlocks (A.submatrix κ κ) (A.submatrix κ Subtype.val)
        (A.submatrix Subtype.val κ) D) := by rwa [isUnit_fromBlocks_iff_of_invertible₂₂]
    rw [invOf_eq_nonsing_inv] at h
    rw [nonsing_inv_apply_not_isUnit _ (by rwa [← isUnit_iff_isUnit_det]),
      nonsing_inv_apply_not_isUnit _ (by rwa [← isUnit_iff_isUnit_det])]
    rfl

/-! ### The contact matrix: statements -/

section ContactFacts

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- The contact matrix of a symmetric matrix is symmetric. -/
theorem contactHam_transpose (κ : ι → V) (E : ℝ) {H : Matrix V V ℝ} (hH : Hᵀ = H) :
    (contactHam κ E H)ᵀ = contactHam κ E H := by
  classical
  have h1 : (offBlock κ E H)ᵀ = offBlock κ E H := by
    unfold offBlock
    rw [transpose_sub, transpose_smul, transpose_one, transpose_submatrix, hH]
  unfold contactHam
  simp only [transpose_sub, transpose_mul, transpose_submatrix, hH, transpose_nonsing_inv, h1,
    Matrix.mul_assoc]

/-- When every site is a contact position nothing is eliminated. -/
theorem contactHam_of_surjective (κ : ι → V) (hκ : Function.Surjective κ) (E : ℝ)
    (H : Matrix V V ℝ) : contactHam κ E H = H.submatrix κ κ := by
  classical
  have : IsEmpty ↥(Set.range κ)ᶜ := by rw [hκ.range_eq, Set.compl_univ]; infer_instance
  unfold contactHam
  ext i j
  simp [Matrix.mul_apply]

/-- Real shifts at the contact positions commute with the elimination. -/
theorem contactHam_add_diagonal (κ : ι → V) (hκ : Function.Injective κ) (E : ℝ)
    (H : Matrix V V ℝ) (v : V → ℝ) (hv : ∀ x ∉ Set.range κ, v x = 0) :
    contactHam κ E (H + Matrix.diagonal v) = contactHam κ E H + Matrix.diagonal (v ∘ κ) := by
  classical
  have h1 : (H + Matrix.diagonal v).submatrix (Subtype.val : ↥(Set.range κ)ᶜ → V) κ =
      H.submatrix Subtype.val κ := by
    ext x i
    have : (x : V) ≠ κ i := fun h => x.property ⟨i, h.symm⟩
    simp [Matrix.diagonal_apply_ne _ this]
  have h2 : offBlock κ E (H + Matrix.diagonal v) = offBlock κ E H := by
    ext x y
    by_cases h : x = y
    · subst h; simp [offBlock, hv x x.property]
    · have : (x : V) ≠ y := fun h' => h (Subtype.ext h')
      simp [offBlock, Matrix.diagonal_apply_ne _ this]
  have h3 : (H + Matrix.diagonal v).submatrix κ (Subtype.val : ↥(Set.range κ)ᶜ → V) =
      H.submatrix κ Subtype.val := by
    ext i x
    have : κ i ≠ (x : V) := fun h => x.property ⟨i, h⟩
    simp [Matrix.diagonal_apply_ne _ this]
  unfold contactHam
  simp only [h1, h2, h3, submatrix_add, Pi.add_apply, submatrix_diagonal _ _ hκ]
  abel

/-- The inverse and the scattering matrix on the contact positions are those of the matrix on the
sites. -/
theorem scatMatrix_contactHam {N L : ℕ} [NeZero N] [NeZero L] (κ : Site N → Site L)
    (hκ : Function.Injective κ) (E : ℝ) (H : Matrix (Site L) (Site L) ℝ) (a : Site L → ℝ)
    (ha : ∀ x ∉ Set.range κ, a x = 0) (hu : IsUnit (offBlock κ E H).det) (i j : Site N) :
    scatResolvent (contactHam κ E H) (a ∘ κ) E 0 i j = scatResolvent H a E 0 (κ i) (κ j) ∧
      scatMatrix (contactHam κ E H) (a ∘ κ) E 0 i j = scatMatrix H a E 0 (κ i) (κ j) := by
  classical
  have key : ∀ i j, scatResolvent (contactHam κ E H) (a ∘ κ) E 0 i j =
      scatResolvent H a E 0 (κ i) (κ j) := by
    intro i j
    rw [scatResolvent_eq, scatResolvent_eq]
    set A := scatArg H a E 0 with hA
    have hD : A.submatrix (Subtype.val : ↥(Set.range κ)ᶜ → Site L) Subtype.val =
        (offBlock κ E H).map (Complex.ofRealHom : ℝ → ℂ) := by
      ext x y
      by_cases h : x = y
      · subst h; simp [hA, scatArg, offBlock, ha x x.property]
      · have : (x : Site L) ≠ y := fun h' => h (Subtype.ext h')
        simp [hA, scatArg, offBlock, Matrix.diagonal_apply_ne _ this, Matrix.one_apply_ne this,
          Matrix.one_apply_ne h]
    have hu' : IsUnit (A.submatrix (Subtype.val : ↥(Set.range κ)ᶜ → Site L) Subtype.val).det := by
      rw [hD]
      have := hu.map Complex.ofRealHom
      rwa [RingHom.map_det] at this
    rw [← experiment_schur_inv κ hκ A hu' i j]
    refine congrFun (congrFun (congrArg (fun X : Matrix (Site N) (Site N) ℂ => X⁻¹) ?_) i) j
    have hi : ((offBlock κ E H).map (Complex.ofRealHom : ℝ → ℂ))⁻¹ =
        ((offBlock κ E H)⁻¹).map (Complex.ofRealHom : ℝ → ℂ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hu]
      ext x y
      simp only [Matrix.map_apply, Matrix.one_apply]
      split_ifs <;> simp
    rw [hD, hi]
    ext x y
    have hoff : ∀ (z : ↥(Set.range κ)ᶜ) (k : Site N), (z : Site L) ≠ κ k :=
      fun z k h => z.property ⟨k, h.symm⟩
    have e1 : ∀ (z : ↥(Set.range κ)ᶜ) k, A (z : Site L) (κ k) = ((H z (κ k) : ℝ) : ℂ) :=
      fun z k => by
        simp [hA, scatArg, Matrix.diagonal_apply_ne _ (hoff z k), Matrix.one_apply_ne (hoff z k)]
    have e2 : ∀ (z : ↥(Set.range κ)ᶜ) k, A (κ k) (z : Site L) = ((H (κ k) z : ℝ) : ℂ) :=
      fun z k => by
        simp [hA, scatArg, Matrix.diagonal_apply_ne _ (hoff z k).symm,
          Matrix.one_apply_ne (hoff z k).symm]
    have e3 : (A.submatrix κ (Subtype.val : ↥(Set.range κ)ᶜ → Site L) *
        ((offBlock κ E H)⁻¹).map (Complex.ofRealHom : ℝ → ℂ) * A.submatrix Subtype.val κ :
          Matrix (Site N) (Site N) ℂ) x y =
        (((H.submatrix κ (Subtype.val : ↥(Set.range κ)ᶜ → Site L) * (offBlock κ E H)⁻¹ *
          H.submatrix Subtype.val κ : Matrix (Site N) (Site N) ℝ) x y : ℝ) : ℂ) := by
      simp only [Matrix.mul_apply, submatrix_apply, e1, e2, Matrix.map_apply]
      push_cast
      rfl
    rw [Matrix.sub_apply, e3]
    simp only [hA, scatArg, contactHam, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply,
      submatrix_apply, Matrix.one_apply, Matrix.diagonal_apply, hκ.eq_iff, Function.comp_apply]
    push_cast
    ring
  refine ⟨key i j, ?_⟩
  simp only [scatMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, key, Function.comp_apply, Matrix.one_apply, hκ.eq_iff]

end ContactFacts

/-! ### Coordinates of the sites -/

/-- A coordinate of a site is fixed by its tile and its position in the tile. -/
private theorem experiment_coord_eq {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m]
    (u v : ZMod (b * m * q)) (h1 : ((u.val / (b * q) : ℕ) : ZMod m) = (v.val / (b * q) : ℕ))
    (h2 : Fin.ofNat (b * q) u.val = Fin.ofNat (b * q) v.val) : u = v := by
  have hlt : ∀ u : ZMod (b * m * q), u.val / (b * q) < m := fun u =>
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt u) (by ring))
  have e1 := congrArg ZMod.val h1
  rw [ZMod.val_natCast_of_lt (hlt u), ZMod.val_natCast_of_lt (hlt v)] at e1
  have e2 := congrArg Fin.val h2
  simp only [Fin.val_ofNat] at e2
  apply ZMod.val_injective
  rw [← Nat.div_add_mod u.val (b * q), ← Nat.div_add_mod v.val (b * q), e1, e2]

/-- A site is fixed by its tile and its position in the tile. -/
private theorem experiment_tile_injective (b q m : ℕ) [NeZero b] [NeZero q] [NeZero m] :
    Function.Injective fun x : Site (b * m * q) => (tileOf b q m x, tilePos b q m x) := by
  intro x y h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  simp only [tileOf, tilePos, Prod.ext_iff] at h1 h2
  exact Prod.ext (experiment_coord_eq _ _ h1.1 h2.1) (experiment_coord_eq _ _ h1.2 h2.2)

/-- A site at the centre of its tile lies on the lattice of the units. -/
private theorem experiment_mem_range (b q m : ℕ) [NeZero b] [NeZero q] [NeZero m]
    (x : Site (b * m * q)) (h : tilePos b q m x = tileCtr b q) :
    x ∈ Set.range (contactSite (b * m) q) := by
  have key : ∀ u : ZMod (b * m * q), Fin.ofNat (b * q) u.val = Fin.ofNat (b * q) (b / 2 * q) →
      ((((u.val / q : ℕ) : ZMod (b * m)).val * q : ℕ) : ZMod (b * m * q)) = u := by
    intro u hu
    have h1 := congrArg Fin.val hu
    simp only [Fin.val_ofNat] at h1
    have h2 : q ∣ u.val := by
      have h3 : q ∣ u.val % (b * q) := by
        rw [h1]
        exact (Nat.dvd_mod_iff (dvd_mul_left q b)).2 (dvd_mul_left q (b / 2))
      exact (Nat.dvd_mod_iff (dvd_mul_left q b)).1 h3
    have h4 : u.val / q < b * m :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt u) (by ring))
    rw [ZMod.val_natCast_of_lt h4, Nat.div_mul_cancel h2, ZMod.natCast_zmod_val]
  simp only [tilePos, tileCtr, Prod.ext_iff] at h
  exact ⟨(((x.1.val / q : ℕ) : ZMod (b * m)), ((x.2.val / q : ℕ) : ZMod (b * m))),
    Prod.ext (key _ h.1) (key _ h.2)⟩

/-- Off the lattice of the units a function supported on the tile centres vanishes. -/
private theorem experiment_str_off (b q m : ℕ) [NeZero b] [NeZero q] [NeZero m] (f : Site m → ℝ)
    (x : Site (b * m * q)) (hx : x ∉ Set.range (contactSite (b * m) q)) :
    atCentres b q m f x = 0 := by
  unfold atCentres
  split_ifs with h
  · exact absurd (experiment_mem_range b q m x h) hx
  · rfl

/-- The value of a coordinate of a lattice point of the units. -/
private theorem experiment_contact_val (N q : ℕ) [NeZero N] [NeZero q] (u : ZMod N) :
    (((u.val * q : ℕ)) : ZMod (N * q)).val = u.val * q :=
  ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right (ZMod.val_lt u) (Nat.pos_of_neZero q))

/-- The lattice of the units embeds in the sites. -/
private theorem experiment_contactSite_injective (N q : ℕ) [NeZero N] [NeZero q] :
    Function.Injective (contactSite N q) := by
  intro x y h
  have key : ∀ u v : ZMod N, ((u.val * q : ℕ) : ZMod (N * q)) = ((v.val * q : ℕ) : ZMod (N * q)) →
      u = v := fun u v h => by
    have := congrArg ZMod.val h
    rw [experiment_contact_val, experiment_contact_val] at this
    exact ZMod.val_injective N (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_neZero q) this)
  exact Prod.ext (key _ _ (congrArg Prod.fst h)) (key _ _ (congrArg Prod.snd h))

/-- Chords on the sites are `q` times the chords on the units. -/
private theorem experiment_chord (N q : ℕ) [NeZero N] [NeZero q] (i j : Site N) :
    chordSq (N * q) (contactSite N q i) (contactSite N q j) = (q : ℝ) ^ 2 * chordSq N i j := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_neZero q).ne'
  have h1 : ∀ z : Site N, 2 * Real.pi * (((contactSite N q z).1.val : ℕ) : ℝ) / ((N * q : ℕ) : ℝ) =
      2 * Real.pi * ((z.1.val : ℕ) : ℝ) / (N : ℝ) := fun z => by
    rw [show (contactSite N q z).1.val = z.1.val * q from experiment_contact_val N q z.1]
    push_cast
    field_simp
  have h2 : ∀ z : Site N, 2 * Real.pi * (((contactSite N q z).2.val : ℕ) : ℝ) / ((N * q : ℕ) : ℝ) =
      2 * Real.pi * ((z.2.val : ℕ) : ℝ) / (N : ℝ) := fun z => by
    rw [show (contactSite N q z).2.val = z.2.val * q from experiment_contact_val N q z.2]
    push_cast
    field_simp
  simp only [chordSq, h1, h2]
  push_cast
  ring

/-! ### Product measures -/

/-- The image of a product law under an injective choice of coordinates is the product law. -/
private theorem experiment_pi_map_comp {α γ β : Type*} [Fintype α] [Fintype γ] [MeasurableSpace β]
    (μ : α → Measure β) [∀ a, IsProbabilityMeasure (μ a)] (f : γ → α) (hf : Function.Injective f) :
    (Measure.pi μ).map (fun x c => x (f c)) = Measure.pi fun c => μ (f c) := by
  classical
  refine (Measure.pi_eq fun B hB => ?_).symm
  have hm : Measurable fun (x : α → β) (c : γ) => x (f c) :=
    Measurable.of_eval fun c => measurable_pi_apply (f c)
  rw [Measure.map_apply hm (.univ_pi hB)]
  set C : α → Set β := fun a => ⋂ c, ⋂ (_ : f c = a), B c with hC
  have hpre : (fun (x : α → β) (c : γ) => x (f c)) ⁻¹' Set.univ.pi B = Set.univ.pi C := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, hC, Set.mem_iInter]
    constructor
    · intro h a c hc
      have := h c
      rwa [hc] at this
    · intro h c
      exact h (f c) c rfl
  rw [hpre, Measure.pi_pi]
  refine (Fintype.prod_of_injective f hf _ _ (fun a ha => ?_) fun c => ?_).symm
  · have : C a = Set.univ := Set.eq_univ_of_forall fun y =>
      Set.mem_iInter₂.2 fun c hc => absurd ⟨c, hc⟩ ha
    rw [this, measure_univ]
  · have : C (f c) = B c := by
      ext y
      simp only [hC, Set.mem_iInter]
      exact ⟨fun h => h c rfl, fun h c' hc' => hf hc' ▸ h⟩
    rw [this]

/-- The same for a choice of coordinates among all sites of all tiles. -/
private theorem experiment_gauss_proj {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : γ → α × β) (hf : Function.Injective f) :
    (Measure.pi fun _ : α => Measure.pi fun _ : β => gaussianReal 0 1).map
        (fun z i => z (f i).1 (f i).2) =
      Measure.pi fun _ : γ => gaussianReal 0 1 := by
  classical
  refine (Measure.pi_eq fun B hB => ?_).symm
  have hm : Measurable fun (z : α → β → ℝ) (i : γ) => z (f i).1 (f i).2 :=
    Measurable.of_eval fun i => (measurable_pi_apply (f i).2).comp (measurable_pi_apply (f i).1)
  rw [Measure.map_apply hm (.univ_pi hB)]
  set C : α × β → Set ℝ := fun x => ⋂ i, ⋂ (_ : f i = x), B i with hC
  have hpre : (fun (z : α → β → ℝ) (i : γ) => z (f i).1 (f i).2) ⁻¹' Set.univ.pi B =
      Set.univ.pi fun a => Set.univ.pi fun b => C (a, b) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi, hC, Set.mem_iInter]
    constructor
    · intro h a b i hi
      have := h i
      rwa [hi] at this
    · intro h i
      exact h (f i).1 (f i).2 i rfl
  rw [hpre, Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [← Fintype.prod_prod_type' (f := fun a b => gaussianReal 0 1 (C (a, b)))]
  refine (Fintype.prod_of_injective f hf _ _ (fun x hx => ?_) fun i => ?_).symm
  · have : C x = Set.univ := Set.eq_univ_of_forall fun y =>
      Set.mem_iInter₂.2 fun i hi => absurd ⟨i, hi⟩ hx
    change gaussianReal 0 1 (C x) = 1
    rw [this, measure_univ]
  · have : C (f i) = B i := by
      ext y
      simp only [hC, Set.mem_iInter]
      exact ⟨fun h => h i rfl, fun h i' hi' => hf hi' ▸ h⟩
    change gaussianReal 0 1 (B i) = gaussianReal 0 1 (C (f i))
    rw [this]

/-- Absolute continuity passes to finite powers. -/
private theorem experiment_pi_ac_fin {β : Type*} [MeasurableSpace β] {μ ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : μ ≪ ν) (n : ℕ) :
    (Measure.pi fun _ : Fin n => μ) ≪ Measure.pi fun _ : Fin n => ν := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty (fun _ : Fin 0 => μ), Measure.pi_of_empty (fun _ : Fin 0 => ν)]
  | succ n ih =>
    have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm _
    have h2 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm _
    rw [← h1.map_eq, ← h2.map_eq]
    exact (h.prod ih).map (MeasurableEquiv.measurable _)

/-- Absolute continuity passes to powers over a finite index set. -/
private theorem experiment_pi_ac {α β : Type*} [Fintype α] [MeasurableSpace β] {μ ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : μ ≪ ν) :
    (Measure.pi fun _ : α => μ) ≪ Measure.pi fun _ : α => ν := by
  have h1 := measurePreserving_piCongrLeft (fun _ : α => μ) (Fintype.equivFin α).symm
  have h2 := measurePreserving_piCongrLeft (fun _ : α => ν) (Fintype.equivFin α).symm
  rw [← h1.map_eq, ← h2.map_eq]
  exact (experiment_pi_ac_fin h _).map (MeasurableEquiv.measurable _)

/-- Under independent standard Gaussians the determinant of a matrix with independent diagonal
entries is almost surely nonzero. -/
private theorem experiment_det_null (K : ℕ) (M0 : Matrix (Fin K) (Fin K) ℝ) {c : ℝ}
    (hc : c ≠ 0) :
    (Measure.pi fun _ : Fin K => gaussianReal 0 1)
      {v | (M0 + diagonal fun i => c * v i).det = 0} = 0 := by
  induction K with
  | zero =>
    have : {v : Fin 0 → ℝ | (M0 + diagonal fun i => c * v i).det = 0} = ∅ := by
      ext v
      simp
    rw [this, measure_empty]
  | succ K ih =>
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    set M1 := M0.submatrix Fin.succ Fin.succ with hM1
    -- expansion along the first row
    have hexp : ∀ (x : ℝ) (w : Fin K → ℝ),
        (M0 + diagonal fun i => c * (Fin.cons x w : Fin (K + 1) → ℝ) i).det =
          (M0 + diagonal fun i => c * (Fin.cons 0 w : Fin (K + 1) → ℝ) i).det +
            c * x * (M1 + diagonal fun i => c * w i).det := by
      intro x w
      set A := M0 + diagonal fun i => c * (Fin.cons x w : Fin (K + 1) → ℝ) i with hA
      set B := M0 + diagonal fun i => c * (Fin.cons 0 w : Fin (K + 1) → ℝ) i with hB
      have h00 : A 0 0 = B 0 0 + c * x := by simp [hA, hB]
      have h0j : ∀ j : Fin K, A 0 j.succ = B 0 j.succ := fun j => by
        simp [hA, hB, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j).symm]
      have hsub : ∀ j : Fin (K + 1),
          A.submatrix Fin.succ j.succAbove = B.submatrix Fin.succ j.succAbove := by
        intro j
        ext i k
        simp only [hA, hB, submatrix_apply, Matrix.add_apply, diagonal_apply]
        split_ifs with h
        · simp
        · rfl
      have hmin : B.submatrix Fin.succ (Fin.succAbove 0) = M1 + diagonal fun i => c * w i := by
        ext i k
        simp [hB, hM1, Fin.succAbove_zero, diagonal_apply]
      rw [det_succ_row_zero A, det_succ_row_zero B, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [h0j, hsub, h00]
      rw [hmin]
      simp
      ring
    set S : Set (Fin (K + 1) → ℝ) := {v | (M0 + diagonal fun i => c * v i).det = 0} with hS
    have hSm : MeasurableSet S := by
      have : Continuous fun v : Fin (K + 1) → ℝ => (M0 + diagonal fun i => c * v i).det :=
        Continuous.matrix_det (continuous_const.add (Continuous.matrix_diagonal (by fun_prop)))
      exact this.measurable (measurableSet_singleton 0)
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => ℝ) 0 with he
    have hmp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (K + 1) => gaussianReal 0 1) 0).symm e
    have hpre : e.symm ⁻¹' S = {p : ℝ × (Fin K → ℝ) |
        (M0 + diagonal fun i => c * (Fin.cons p.1 p.2 : Fin (K + 1) → ℝ) i).det = 0} := by
      ext p
      have : e.symm p = (Fin.cons p.1 p.2 : Fin (K + 1) → ℝ) := by
        change Fin.insertNth (α := fun _ => ℝ) 0 p.1 p.2 = _
        rw [Fin.insertNth_zero']
      simp only [Set.mem_preimage, hS, Set.mem_ofPred_eq, this]
    rw [← hmp.measure_preimage hSm.nullMeasurableSet,
      Measure.prod_apply_symm (e.symm.measurable hSm)]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (ih M1)] with w hw
    refine Set.Subsingleton.measure_zero (fun x hx x' hx' => ?_) _
    rw [hpre] at hx hx'
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx hx'
    rw [hexp] at hx hx'
    have hd : (M1 + diagonal fun i => c * w i).det ≠ 0 := hw
    have : c * x * (M1 + diagonal fun i => c * w i).det =
        c * x' * (M1 + diagonal fun i => c * w i).det := by linarith
    exact mul_left_cancel₀ hc (mul_right_cancel₀ hd this)

/-! ### Measurability -/

/-- The determinant of a measurably parametrised real matrix is measurable. -/
private theorem experiment_meas_det {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (M : Ω → Matrix ι ι ℝ) (hM : ∀ i j, Measurable fun w => M w i j) :
    Measurable fun w => (M w).det := by
  simp only [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    measurable_const.mul (Finset.measurable_prod _ fun i _ => hM _ _)

/-- The entries of the contact matrix of a measurably parametrised matrix are measurable. -/
private theorem experiment_meas_contact {Ω V ι : Type*} [MeasurableSpace Ω] [Fintype V]
    [DecidableEq V] [Fintype ι] (κ : ι → V) (E : ℝ) (H : Ω → Matrix V V ℝ)
    (hH : ∀ i j, Measurable fun w => H w i j) (i j : ι) :
    Measurable fun w => contactHam κ E (H w) i j := by
  classical
  have hoff : ∀ x y, Measurable fun w => offBlock κ E (H w) x y := fun x y => by
    simp only [offBlock, Matrix.sub_apply, Matrix.smul_apply, submatrix_apply]
    exact (hH _ _).sub measurable_const
  have hinv : ∀ x y, Measurable fun w => (offBlock κ E (H w))⁻¹ x y := fun x y => by
    simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      Matrix.adjugate_apply]
    refine (experiment_meas_det _ hoff).inv.mul (experiment_meas_det _ fun a c => ?_)
    by_cases h : a = y
    · simp [Matrix.updateRow_apply, h]
    · simp only [Matrix.updateRow_apply, h, ite_false]
      exact hoff a c
  simp only [contactHam, Matrix.sub_apply, Matrix.mul_apply, submatrix_apply]
  exact (hH _ _).sub (Finset.measurable_sum _ fun x _ =>
    (Finset.measurable_sum _ fun y _ => (hH _ _).mul (hinv y x)).mul (hH _ _))

/-- The nearest-neighbour matrix is symmetric. -/
private theorem experiment_ham_symm (L : ℕ) [NeZero L] (v : Site L → ℝ) :
    (torusHam L v)ᵀ = torusHam L v := by
  simpa [physHam] using physHam_symm (ncp := 0) v (fun _ => 0) ∅ (fun _ => 0)

/-! ### Clocks and the energy of one sample -/

/-- A state function that sees only the labels in the image of `ι` has the clock average of the
smaller label set. -/
private theorem experiment_clockMix_comp {M m : ℕ} (ι : Fin m → Fin M) (hι : Function.Injective ι)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (G : Finset (Fin m) → (Fin m → ℝ) → ℝ)
    (hG : ∀ B, Measurable (G B)) (r : ℝ) :
    clockMix (fun _ => ν) (fun A y => G (A.preimage ι hι.injOn) (y ∘ ι)) r =
      clockMix (fun _ => ν) G r := by
  classical
  set Ψ : Finset (Fin m) → ℝ := fun B => ∫ z, G B z ∂stateLaw (fun _ => ν) B with hΨ
  have hint : ∀ A : Finset (Fin M),
      ∫ y, G (A.preimage ι hι.injOn) (y ∘ ι) ∂stateLaw (fun _ => ν) A =
        Ψ (A.preimage ι hι.injOn) := by
    intro A
    have hm : Measurable fun (y : Fin M → ℝ) (b : Fin m) => y (ι b) :=
      Measurable.of_eval fun b => measurable_pi_apply (ι b)
    have hmap : (stateLaw (fun _ => ν) A).map (fun y b => y (ι b)) =
        stateLaw (fun _ => ν) (A.preimage ι hι.injOn) := by
      unfold stateLaw
      have hp : ∀ a : Fin M,
          IsProbabilityMeasure (if a ∈ A then ν else Measure.dirac (0 : ℝ)) := fun a => by
        split_ifs <;> infer_instance
      rw [experiment_pi_map_comp _ ι hι]
      congr 1
      funext b
      simp only [Finset.mem_preimage]
    simp only [hΨ]
    rw [← hmap, integral_map hm.aemeasurable (hG _).aestronglyMeasurable]
    rfl
  set R := {a : Fin M // a ∉ Set.range ι}
  let e : Fin m ⊕ R ≃ Fin M :=
    ((Equiv.ofInjective ι hι).sumCongr (Equiv.refl _)).trans
      (Equiv.sumCompl fun a => a ∈ Set.range ι)
  have el : ∀ b, e (Sum.inl b) = ι b := fun b => rfl
  have hpre : ∀ (B : Finset (Fin m)) (C : Finset R),
      ((B.disjSum C).map e.toEmbedding).preimage ι hι.injOn = B := by
    intro B C
    ext a
    rw [Finset.mem_preimage, ← el a]
    change e.toEmbedding (Sum.inl a) ∈ (B.disjSum C).map e.toEmbedding ↔ _
    rw [Finset.mem_map', Finset.inl_mem_disjSum]
  have hM : M = m + Fintype.card R := by
    have := Fintype.card_congr e
    rwa [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, eq_comm] at this
  have hw : ∀ (B : Finset (Fin m)) (C : Finset R),
      clockWeight M r ((B.disjSum C).map e.toEmbedding) =
        clockWeight m r B * ((1 - Real.exp (-r)) ^ C.card *
          Real.exp (-r) ^ (Fintype.card R - C.card)) := by
    intro B C
    have hB : B.card ≤ m := by simpa using B.card_le_univ
    have hC : C.card ≤ Fintype.card R := C.card_le_univ
    unfold clockWeight
    rw [Finset.card_map, Finset.card_disjSum,
      show M - (B.card + C.card) = (m - B.card) + (Fintype.card R - C.card) by omega,
      pow_add, pow_add]
    ring
  unfold clockMix
  simp only [hint]
  change ∑ A, clockWeight M r A * Ψ (A.preimage ι hι.injOn) = ∑ B, clockWeight m r B * Ψ B
  rw [← Equiv.sum_comp ((Finset.sumEquiv (α := Fin m) (β := R)).symm.toEquiv.trans
    e.finsetCongr), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun B _ => ?_
  have h1 : ∀ C : Finset R,
      ((Finset.sumEquiv (α := Fin m) (β := R)).symm.toEquiv.trans e.finsetCongr) (B, C) =
        (B.disjSum C).map e.toEmbedding := fun C => rfl
  simp only [h1, hpre, hw]
  have h2 : ∑ C : Finset R, (1 - Real.exp (-r)) ^ C.card *
      Real.exp (-r) ^ (Fintype.card R - C.card) = 1 := by
    rw [Fintype.sum_pow_mul_eq_add_pow]
    simp
  rw [← Finset.sum_mul, ← Finset.mul_sum, h2, mul_one]

/-- A label is closed when its clock index is. -/
private theorem experiment_mem_closed (e : Removal) (A : Finset (Fin e.m)) (x : e.Lab) :
    x ∈ e.closed A ↔ e.lab x ∈ A := by
  unfold Removal.closed
  rw [Finset.mem_map_equiv, Equiv.symm_symm]

/-- The transmission energy of a measurably parametrised matrix is measurable. -/
private theorem experiment_meas_trans {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    (S : Ω → Matrix (Site N) (Site N) ℂ) (hS : ∀ i j, Measurable fun x => S x i j) :
    Measurable fun x => transEnergy (S x) := by
  simp only [transEnergy, Matrix.sub_apply]
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  exact (((hS i j).sub measurable_const).norm.pow_const 2).mul measurable_const

/-- The transmission energy of the state is measurable in the shifts. -/
private theorem experiment_meas_state (e : Removal) [e.IsRegular] (w : e.Ω) (A : Finset (Fin e.m)) :
    Measurable fun z : Fin e.m → ℝ => transEnergy (e.state w A z) := by
  refine experiment_meas_trans (N := e.N) (fun z : Fin e.m → ℝ => e.state w A z) fun i j => ?_
  have h := (e.state_measurable A i j).comp (measurable_prodMk_left (x := w))
  simpa only [Function.comp_def] using h

/-- The energy of the state of one sample on the sites is `q²` times that of the state on the
lattice of the units. -/
private theorem experiment_energy_state {N L n : ℕ} [NeZero N] [NeZero L] (κ : Site N → Site L)
    (hκ : Function.Injective κ) (q : ℝ)
    (hchord : ∀ i j, chordSq L (κ i) (κ j) = q ^ 2 * chordSq N i j) (E : ℝ)
    (H : Matrix (Site L) (Site L) ℝ) (hu : IsUnit (offBlock κ E H).det) (σ : Site L → ℝ)
    (hσ : ∀ x ∉ Set.range κ, σ x = 0) (τ : ℝ) (Bs : Finset (Site L × Fin n))
    (ys : Site L × Fin n → ℝ) (Bu : Finset (Site N × Fin n)) (yu : Site N × Fin n → ℝ)
    (hB : ∀ z k, (z, k) ∈ Bu ↔ (κ z, k) ∈ Bs) (hy : ∀ z k, yu (z, k) = ys (κ z, k)) :
    transEnergy (physCopyState H σ τ Bs ys E) =
      q ^ 2 * transEnergy (physCopyState (contactHam κ E H) (σ ∘ κ) τ Bu yu E) := by
  classical
  set v : Site L → ℝ := fun x => ∑ k, if (x, k) ∈ Bs then σ x * ys (x, k) else 0 with hv
  have hv0 : ∀ x ∉ Set.range κ, v x = 0 := fun x hx => by simp [hv, hσ x hx]
  have hHs : physHam H σ Bs ys = H + diagonal v := rfl
  have hHu : physHam (contactHam κ E H) (σ ∘ κ) Bu yu = contactHam κ E (H + diagonal v) := by
    rw [contactHam_add_diagonal κ hκ E H v hv0]
    unfold physHam
    congr 2
    funext z
    simp only [hv, Function.comp_apply, hB, hy]
  set a : Site L → ℝ := physAbsorb σ τ Bs with ha
  have ha0 : ∀ x ∉ Set.range κ, a x = 0 := fun x hx => by simp [ha, physAbsorb, hσ x hx]
  have hau : physAbsorb (σ ∘ κ) τ Bu = a ∘ κ := by
    funext z
    have : openCount Bu z = openCount Bs (κ z) := by
      unfold openCount
      congr 1
      exact Finset.filter_congr fun k _ => not_congr (hB z k)
    simp only [physAbsorb, copyT, this, ha, Function.comp_apply]
  have hoff : offBlock κ E (H + diagonal v) = offBlock κ E H := by
    ext x y
    by_cases h : x = y
    · subst h; simp [offBlock, hv0 x x.property]
    · have : (x : Site L) ≠ y := fun h' => h (Subtype.ext h')
      simp [offBlock, Matrix.diagonal_apply_ne _ this]
  have hS : ∀ i j, scatMatrix (contactHam κ E (H + diagonal v)) (a ∘ κ) E 0 i j =
      scatMatrix (H + diagonal v) a E 0 (κ i) (κ j) := fun i j =>
    (scatMatrix_contactHam κ hκ E _ a ha0 (hoff.symm ▸ hu) i j).2
  set Ss := scatMatrix (H + diagonal v) a E 0 with hSs
  set Su := scatMatrix (contactHam κ E (H + diagonal v)) (a ∘ κ) E 0 with hSu
  have h1 : ∀ i j, (Su - 1) i j = (Ss - 1) (κ i) (κ j) := fun i j => by
    simp only [Matrix.sub_apply, hS, Matrix.one_apply, hκ.eq_iff]
  have h0 : ∀ x y, x ∉ Set.range κ ∨ y ∉ Set.range κ → (Ss - 1) x y = 0 := by
    intro x y hxy
    have : (Ss - 1) x y = 2 * Complex.I * (((Real.sqrt (a x) : ℝ) : ℂ) *
        scatResolvent (H + diagonal v) a E 0 x y * ((Real.sqrt (a y) : ℝ) : ℂ)) := by
      simp [hSs, scatMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [this]
    rcases hxy with h | h <;> simp [ha0 _ h]
  have hkey : transEnergy Ss = q ^ 2 * transEnergy Su := by
    unfold transEnergy
    rw [Finset.mul_sum]
    refine (Fintype.sum_of_injective κ hκ _ _ (fun x hx => ?_) fun i => ?_).symm
    · exact Finset.sum_eq_zero fun y _ => by rw [h0 x y (Or.inl hx)]; simp
    · rw [Finset.mul_sum]
      refine Fintype.sum_of_injective κ hκ _ _ (fun y hy => ?_) fun j => ?_
      · rw [h0 (κ i) y (Or.inr hy)]; simp
      · rw [h1, hchord]; ring
  unfold physCopyState
  rw [hHu, hau, hHs]
  exact hkey

/-- For independent standard Gaussian fields the eliminated block is almost surely invertible. -/
private theorem experiment_det_field (b q m : ℕ) [NeZero b] [NeZero q] [NeZero m] {M : ℝ}
    (hM : 0 < M) (E : ℝ) :
    ∀ᵐ z ∂(Measure.pi fun _ : Site m => tileGauss (b * q)),
      (offBlock (contactSite (b * m) q) E
        (torusHam (b * m * q) (gluePot b q m M z))).det ≠ 0 := by
  classical
  obtain ⟨K, ⟨e⟩⟩ : ∃ K, Nonempty (Fin K ≃ ↥(Set.range (contactSite (b * m) q))ᶜ) :=
    ⟨_, ⟨(Fintype.equivFin _).symm⟩⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin K → Site m × (Fin (b * q) × Fin (b * q)),
      ∀ i, f i = (tileOf b q m (e i).val, tilePos b q m (e i).val) := ⟨_, fun _ => rfl⟩
  have hfi : Function.Injective f := fun i j hij => by
    rw [hf, hf] at hij
    exact e.injective (Subtype.ext (experiment_tile_injective b q m hij))
  obtain ⟨M0, hM0⟩ : ∃ M0 : Matrix (Fin K) (Fin K) ℝ, ∀ i j, M0 i j =
      torusHam (b * m * q) 0 (e i).val (e j).val - E * (if i = j then 1 else 0) :=
    ⟨Matrix.of fun i j =>
      torusHam (b * m * q) 0 (e i).val (e j).val - E * (if i = j then 1 else 0), fun _ _ => rfl⟩
  have hdet : ∀ z : Site m → TileField (b * q),
      (offBlock (contactSite (b * m) q) E (torusHam (b * m * q) (gluePot b q m M z))).det =
        (M0 + diagonal fun i => (Real.sqrt M)⁻¹ * z (f i).1 (f i).2).det := by
    intro z
    rw [← det_submatrix_equiv_self e]
    congr 1
    ext i j
    simp only [offBlock, torusHam, submatrix_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, hM0, Matrix.one_apply, Matrix.diagonal_apply, Pi.zero_apply,
      Subtype.val_inj, e.injective.eq_iff, ite_self, add_zero]
    split_ifs with h
    · subst h
      simp only [gluePot, hf, div_eq_inv_mul]
      ring
    · ring
  have hγ : IsProbabilityMeasure (tileGauss (b * q)) := by
    unfold tileGauss
    infer_instance
  have hc : (Real.sqrt M)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hM).ne'
  have hSm : MeasurableSet {v : Fin K → ℝ |
      (M0 + diagonal fun i => (Real.sqrt M)⁻¹ * v i).det = 0} := by
    have : Continuous fun v : Fin K → ℝ => (M0 + diagonal fun i => (Real.sqrt M)⁻¹ * v i).det :=
      Continuous.matrix_det (continuous_const.add (Continuous.matrix_diagonal (by fun_prop)))
    exact this.measurable (measurableSet_singleton 0)
  have hproj : Measurable fun (z : Site m → TileField (b * q)) (i : Fin K) => z (f i).1 (f i).2 :=
    Measurable.of_eval fun i => (measurable_pi_apply (f i).2).comp (measurable_pi_apply (f i).1)
  have hmap : (Measure.pi fun _ : Site m => tileGauss (b * q)).map
      (fun z i => z (f i).1 (f i).2) = Measure.pi fun _ : Fin K => gaussianReal 0 1 :=
    experiment_gauss_proj f hfi
  have hset : {z : Site m → TileField (b * q) | ¬ (offBlock (contactSite (b * m) q) E
        (torusHam (b * m * q) (gluePot b q m M z))).det ≠ 0} =
      (fun z i => z (f i).1 (f i).2) ⁻¹'
        {v : Fin K → ℝ | (M0 + diagonal fun i => (Real.sqrt M)⁻¹ * v i).det = 0} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, ne_eq, not_not, hdet]
  rw [ae_iff, hset, ← Measure.map_apply hproj hSm, hmap]
  exact experiment_det_null K M0 hc

section ExperimentFacts

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m] {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ}
  {t : Tile b q} {ν : Measure ℝ} {n : ℕ}

/-- Almost surely the eliminated block is invertible. -/
theorem offBlock_isUnit (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) :
    ∀ᵐ w ∂(tileSites χ s A τ t ν m n).law,
      IsUnit (offBlock (contactSite (b * m) q) s.E ((tileSites χ s A τ t ν m n).ham w)).det := by
  have hprob := Tile.law_isProbability h hν hR
  have hγ : IsProbabilityMeasure (tileGauss (b * q)) := by
    unfold tileGauss
    infer_instance
  have h22 : Measurable fun w : t.Sample => w.2.2 := measurable_snd.comp measurable_snd
  have hlam : (t.law s ν).map (fun w => w.2.2) ≪ tileGauss (b * q) :=
    Measure.absolutelyContinuous_of_le_smul (Tile.law_field_le h hν hR)
  have hF : Measurable fun (w : Site m → t.Sample) (c : Site m) => (w c).2.2 :=
    Measurable.of_eval fun c => h22.comp (measurable_pi_apply c)
  have hmap : (Measure.pi fun _ : Site m => t.law s ν).map (fun w c => (w c).2.2) =
      Measure.pi fun _ : Site m => (t.law s ν).map fun w => w.2.2 :=
    Measure.pi_map_pi fun _ => h22.aemeasurable
  have hqm : QuasiMeasurePreserving (fun (w : Site m → t.Sample) (c : Site m) => (w c).2.2)
      (Measure.pi fun _ : Site m => t.law s ν) (Measure.pi fun _ : Site m => tileGauss (b * q)) :=
    ⟨hF.aemeasurable, hmap ▸ experiment_pi_ac hlam⟩
  exact (hqm.ae (experiment_det_field b q m h.M_pos s.E)).mono fun w hw => isUnit_iff_ne_zero.2 hw

/-- The experiment on the torus of units is regular. -/
theorem tileRemoval_isRegular (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (hA : 0 < A) : (tileRemoval χ s A τ t ν m n).IsRegular := by
  have hprob := Tile.law_isProbability h hν hR
  have hH : ∀ x y : Site (b * m * q), Measurable fun w : Site m → t.Sample =>
      torusHam (b * m * q) (gluePot b q m s.M fun c => (w c).2.2) x y := by
    intro x y
    simp only [torusHam, Matrix.add_apply, Matrix.diagonal_apply, gluePot]
    split_ifs <;> fun_prop
  refine
    { mass := ?_, meas_ham := ?_, meas_str := ?_, symm := ?_, marks := ?_, sig_pos := h.p_pos,
      astar_pos := hA }
  · change (Measure.pi fun _ : Site m => t.law s ν) Set.univ ≤ 1
    rw [measure_univ]
  · intro x y
    exact experiment_meas_contact _ _ _ hH x y
  · intro x
    change Measurable fun w : Site m → t.Sample =>
      atCentres b q m (fun c => if (w c).1 = 1 then s.p else 0) (contactSite (b * m) q x)
    unfold atCentres
    split_ifs
    · refine Measurable.ite ?_ measurable_const measurable_const
      exact (measurable_fst.comp (measurable_pi_apply _)) (measurableSet_singleton 1)
    · exact measurable_const
  · intro w
    exact contactHam_transpose _ _ (experiment_ham_symm _ _)
  · refine Filter.Eventually.of_forall fun w x => ?_
    change atCentres b q m (fun c => if (w c).1 = 1 then s.p else 0) (contactSite (b * m) q x) = 0 ∨
      atCentres b q m (fun c => if (w c).1 = 1 then s.p else 0) (contactSite (b * m) q x) = s.p
    unfold atCentres
    dsimp only
    split_ifs <;> first
      | exact Or.inl rfl
      | exact Or.inr rfl

/-- The energy `N⁻² E Σ d_i` in units on the torus of side `N = b m` equals the energy by lattice
area in sites on the torus of side `N q`. -/
theorem tileRemoval_energy (hχ : IsShiftCutoff χ) (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (hA : 0 < A) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hn : 1 ≤ n) (r : ℝ) :
    (tileRemoval χ s A τ t ν m n).energy r = (tileSites χ s A τ t ν m n).energy r := by
  have hreg := tileRemoval_isRegular (χ := χ) (A := A) (τ := τ) (t := t) (ν := ν) (m := m) (n := n)
    h hν hR hA
  have hshift : IsProbabilityMeasure (tileRemoval χ s A τ t ν m n).shift :=
    (tileRemoval χ s A τ t ν m n).shift_isProb hχ
  have hae := offBlock_isUnit (χ := χ) (A := A) (τ := τ) (t := t) (ν := ν) (m := m) (n := n) h hν hR
  set eu := tileRemoval χ s A τ t ν m n with heu
  set es := tileSites χ s A τ t ν m n with hes
  have key : ∀ᵐ w ∂es.law,
      clockMix (fun _ => es.shift) (fun B y => transEnergy (es.state w B y)) r =
        (q : ℝ) ^ 2 * clockMix (fun _ => eu.shift) (fun B y => transEnergy (eu.state w B y)) r := by
    filter_upwards [hae] with w hu
    let ι : Fin eu.m → Fin es.m := fun a =>
      es.lab (contactSite (b * m) q (eu.lab.symm a).1, (eu.lab.symm a).2)
    have hι : Function.Injective ι := fun a a' haa => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (es.lab.injective haa)
      exact eu.lab.symm.injective (Prod.ext (experiment_contactSite_injective _ _ h1) h2)
    have hιl : ∀ x : eu.Lab, ι (eu.lab x) = es.lab (contactSite (b * m) q x.1, x.2) := fun x => by
      change es.lab (contactSite (b * m) q (eu.lab.symm (eu.lab x)).1,
        (eu.lab.symm (eu.lab x)).2) = _
      rw [Equiv.symm_apply_apply]
    have hst : ∀ B y, transEnergy (es.state w B y) =
        (q : ℝ) ^ 2 * transEnergy (eu.state w (B.preimage ι hι.injOn) (y ∘ ι)) := by
      intro B y
      refine experiment_energy_state (contactSite (b * m) q)
        (experiment_contactSite_injective _ _) (q : ℝ) (experiment_chord _ _) s.E _ hu (es.str w)
        (fun x hx => experiment_str_off b q m (fun c => if (w c).1 = 1 then s.p else 0) x hx)
        τ (es.closed B) (y ∘ es.lab)
        (eu.closed (B.preimage ι hι.injOn)) ((y ∘ ι) ∘ eu.lab) (fun z k => ?_) (fun z k => ?_)
      · refine (experiment_mem_closed eu _ (z, k)).trans (Finset.mem_preimage.trans ?_)
        refine Iff.trans ?_ (experiment_mem_closed es B (contactSite (b * m) q z, k)).symm
        exact iff_of_eq (congrArg (· ∈ B) (hιl (z, k)))
      · exact congrArg y (hιl (z, k))
    have hm : ∀ B, Measurable fun z : Fin eu.m → ℝ => transEnergy (eu.state w B z) := fun B =>
      experiment_meas_state eu w B
    have hsm : es.shift = eu.shift := rfl
    rw [hsm, show (fun B y => transEnergy (es.state w B y)) = fun B y =>
        (q : ℝ) ^ 2 * transEnergy (eu.state w (B.preimage ι hι.injOn) (y ∘ ι)) by
      funext B y
      exact hst B y]
    have hmul : ∀ G : Finset (Fin es.m) → (Fin es.m → ℝ) → ℝ,
        clockMix (fun _ => eu.shift) (fun B y => (q : ℝ) ^ 2 * G B y) r =
          (q : ℝ) ^ 2 * clockMix (fun _ => eu.shift) G r := fun G => by
      unfold clockMix
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [integral_const_mul]
      ring
    rw [hmul, experiment_clockMix_comp ι hι eu.shift (fun B z => transEnergy (eu.state w B z)) hm r]
  have hmean : es.mean (fun w B y => transEnergy (es.state w B y)) r =
      (q : ℝ) ^ 2 * eu.mean (fun w B y => transEnergy (eu.state w B y)) r := by
    unfold Removal.mean
    rw [← integral_const_mul]
    exact integral_congr_ae key
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_neZero q).ne'
  have harea : ∀ X : ℝ, (((b * m : ℕ) : ℝ) ^ 2)⁻¹ * X =
      (((b * m * q : ℕ) : ℝ) ^ 2)⁻¹ * ((q : ℝ) ^ 2 * X) := fun X => by
    push_cast
    field_simp
  unfold Removal.energy
  rw [hmean]
  exact harea _

end ExperimentFacts

end AndersonEdge
