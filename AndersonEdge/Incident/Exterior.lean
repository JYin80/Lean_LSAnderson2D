module

public import AndersonEdge.Incident.Ideal
public import AndersonEdge.Removal.Experiment

/-!
# Passive exteriors of a tile

For every exterior term and source of a tile: the amplitude at the centre is at most one, the strip
between the core and the boundary can be eliminated, and the inverse on the core is bounded
outside a small set, §47 [sec:incident] and §47.2 [sub:incident-2].
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder

noncomputable section

namespace AndersonEdge.Incident

open Chart ProbabilityTheory

variable {b q : ℕ} [NeZero b] [NeZero q] {s : TileScale}
  {Z : Matrix (Fin (b * q) × Fin (b * q)) (Fin (b * q) × Fin (b * q)) ℂ}
  {g : Fin (b * q) × Fin (b * q) → ℂ}

/-! ### The matrix on a tile -/

/-- The inverse on a tile by the entries of the matrix: hopping, the real field minus the energy,
the central shift and absorption, and the exterior term. -/
private theorem exterior_localG (s : TileScale) (x : TileField (b * q)) (y a : ℝ)
    (Z : Matrix (Fin (b * q) × Fin (b * q)) (Fin (b * q) × Fin (b * q)) ℂ) :
    localG s x y a Z = (Matrix.of fun i j => ((tileHop (b * q) i j : ℝ) : ℂ) +
      (if i = j then ((x i / Real.sqrt s.M - s.E : ℝ) : ℂ) +
        (if i = tileCtr b q then (y : ℂ) - Complex.I * a else 0) else 0) + Z i j)⁻¹ := by
  rw [localG]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.diagonal_apply_eq, Matrix.of_apply, ite_true, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  · simp [h]

/-- The hopping of a square is symmetric. -/
private theorem exterior_hop_symm (P : ℕ) (i j : Fin P × Fin P) :
    tileHop P j i = tileHop P i j := by
  simp only [tileHop, Matrix.of_apply, abs_sub_comm (j.1 : ℤ), abs_sub_comm (j.2 : ℤ)]

/-- The matrix of a tile with an exterior term is passive, with the source of the exterior. -/
private theorem exterior_full (h : IsExterior s Z g) (x : TileField (b * q)) (y : ℝ) {a : ℝ}
    (ha : 0 ≤ a) :
    IsPassive (Matrix.of fun i j => ((tileHop (b * q) i j : ℝ) : ℂ) +
      (if i = j then ((x i / Real.sqrt s.M - s.E : ℝ) : ℂ) +
        (if i = tileCtr b q then (y : ℂ) - Complex.I * a else 0) else 0) + Z i j)
      (tileCtr b q) g a := by
  have hZ : ∀ i j, Z j i = Z i j := fun i j => congrFun (congrFun h.symm i) j
  refine ⟨?_, ha, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, exterior_hop_symm (b * q) i j, hZ i j]
    by_cases hij : i = j
    · rw [hij]
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]
  · convert h.passive using 1
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.single_apply, smul_eq_mul, exterior_hop_symm (b * q) i j]
    by_cases hij : i = j
    · subst hij
      by_cases ho : i = tileCtr b q
      · subst ho
        simp only [ite_true, and_self, Complex.star_def, map_add, map_sub, map_mul,
          Complex.conj_ofReal, Complex.conj_I]
        field_simp
        ring
      · have h3 : ¬ (tileCtr b q = i ∧ tileCtr b q = i) := fun e => ho e.1.symm
        simp only [ite_true, ite_eq_right ho, ite_eq_right h3, add_zero, star_add, Complex.star_def,
          Complex.conj_ofReal]
        ring
    · have h2 : ¬ (tileCtr b q = i ∧ tileCtr b q = j) := fun h => hij (h.1.symm.trans h.2)
      simp only [ite_eq_right hij, ite_eq_right (Ne.symm hij), ite_eq_right h2, add_zero, star_add,
        Complex.star_def, Complex.conj_ofReal]
      ring

/-- The incident amplitude at the centre is at most one, and the diagonal entry there has
`a |G_oo|² ≤ Im G_oo`, for every field and every shift, also for a singular matrix. -/
theorem localG_passive (h : IsExterior s Z g) (x : TileField (b * q)) (y : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    4 * a * ‖∑ j, localG s x y a Z (tileCtr b q) j * g j‖ ^ 2 ≤ 1 ∧
      a * ‖localG s x y a Z (tileCtr b q) (tileCtr b q)‖ ^ 2 ≤
        (localG s x y a Z (tileCtr b q) (tileCtr b q)).im := by
  have ht := pinT_le_one (exterior_full h x y ha) (Fin.elim0 : Fin 0 → _) 0 0
  have hG : ∀ A : Matrix (Fin (b * q) × Fin (b * q)) (Fin (b * q) × Fin (b * q)) ℂ,
      pinG A (Fin.elim0 : Fin 0 → _) 0 0 = A⁻¹ := fun A => by
    simp [pinG, pinned]
  rw [pinT, hG, ← exterior_localG] at ht
  refine ⟨?_, ht.2⟩
  have h1 := ht.1
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg a), Complex.norm_ofNat, mul_one] at h1
  have h2 := pow_le_one₀ (n := 2) (by positivity) h1
  rw [mul_pow, mul_pow, Real.sq_sqrt ha] at h2
  linarith

/-! ### Elimination of the sites off the core -/

/-- The two blocks of the inverse on the rows of the sites with `p`, through the Schur complement,
when the block off `p` is invertible. -/
private theorem exterior_block {V : Type*} [Fintype V] [DecidableEq V] (p : V → Prop)
    [DecidablePred p] (N : Matrix V V ℂ) (P : Matrix {v // p v} {v // p v} ℂ)
    (B : Matrix {v // p v} {v // ¬ p v} ℂ) (K : Matrix {v // ¬ p v} {v // ¬ p v} ℂ)
    (h11 : ∀ i j, N i.val j.val = P i j)
    (h12 : ∀ (i : {v // p v}) (j : {v // ¬ p v}), N i.val j.val = B i j)
    (h21 : ∀ (i : {v // ¬ p v}) (j : {v // p v}), N i.val j.val = B j i)
    (h22 : ∀ i j, N i.val j.val = K i j) (hu : IsUnit K.det) :
    (∀ i j, N⁻¹ i.val j.val = (P - B * K⁻¹ * Bᵀ)⁻¹ i j) ∧
      ∀ (i : {v // p v}) (l : {v // ¬ p v}),
        N⁻¹ i.val l.val = -((P - B * K⁻¹ * Bᵀ)⁻¹ * (B * K⁻¹)) i l := by
  let e := Equiv.sumCompl p
  have e1 : ∀ i : {v // p v}, e (Sum.inl i) = i.val := fun _ => rfl
  have e2 : ∀ l : {v // ¬ p v}, e (Sum.inr l) = l.val := fun _ => rfl
  have hb : N.submatrix e e = fromBlocks P B Bᵀ K := by
    ext c d
    rcases c with c | c <;> rcases d with d | d <;> simp [e1, e2, h11, h12, h21, h22]
  have hr : ∀ c d, N⁻¹ (e c) (e d) = (fromBlocks P B Bᵀ K)⁻¹ c d := fun c d => by
    rw [← hb, inv_submatrix_equiv, submatrix_apply]
  let := Matrix.invertibleOfIsUnitDet K hu
  by_cases h : IsUnit (P - B * ⅟K * Bᵀ)
  · let := h.invertible
    let := fromBlocks₂₂Invertible P B Bᵀ K
    have hi := invOf_fromBlocks₂₂_eq P B Bᵀ K
    simp only [invOf_eq_nonsing_inv] at hi
    constructor
    · intro i j
      rw [← e1 i, ← e1 j, hr, hi, fromBlocks_apply₁₁]
    · intro i l
      rw [← e1 i, ← e2 l, hr, hi, fromBlocks_apply₁₂, Matrix.mul_assoc]
      rfl
  · have h2 : ¬ IsUnit (fromBlocks P B Bᵀ K) := by rwa [isUnit_fromBlocks_iff_of_invertible₂₂]
    rw [invOf_eq_nonsing_inv] at h
    have h3 : (fromBlocks P B Bᵀ K)⁻¹ = 0 :=
      nonsing_inv_apply_not_isUnit _ (by rwa [← isUnit_iff_isUnit_det])
    have h4 : (P - B * K⁻¹ * Bᵀ)⁻¹ = 0 :=
      nonsing_inv_apply_not_isUnit _ (by rwa [← isUnit_iff_isUnit_det])
    constructor
    · intro i j
      rw [← e1 i, ← e1 j, hr, h3, h4]
      rfl
    · intro i l
      rw [← e1 i, ← e2 l, hr, h3, h4]
      simp

/-- The difference `K⁻¹ - (K⁻¹)ᴴ` in terms of `Kᴴ - K`. -/
private theorem exterior_resolvent {V : Type*} [Fintype V] [DecidableEq V] (K : Matrix V V ℂ)
    (hu : IsUnit K.det) : K⁻¹ - (K⁻¹)ᴴ = K⁻¹ * (Kᴴ - K) * (K⁻¹)ᴴ := by
  have h1 : Kᴴ * (K⁻¹)ᴴ = 1 := by
    rw [← conjTranspose_mul, nonsing_inv_mul K hu, conjTranspose_one]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h1, Matrix.mul_one, nonsing_inv_mul K hu,
    Matrix.one_mul]

/-- Passivity of the matrix `P - B K⁻¹ Bᵀ` and the source `-B K⁻¹ g'`, for a real matrix `B`, a
dissipative block `K` with source `g'` and a core block `P` with the absorption `a` at `o`. -/
private theorem exterior_passive {V W : Type*} [DecidableEq V] [Fintype W]
    [DecidableEq W] {P : Matrix V V ℂ} {B : Matrix V W ℂ} {K : Matrix W W ℂ} {g' : W → ℂ} {o : V}
    {a : ℝ} (ha : 0 ≤ a) (hP : Pᵀ = P) (hK : Kᵀ = K) (hB : Bᴴ = Bᵀ) (hu : IsUnit K.det)
    (hPim : Pᴴ - P = (2 * Complex.I * a) • Matrix.single o o 1)
    (hKim : ((2 * Complex.I)⁻¹ • (Kᴴ - K) - vecMulVec g' (star g')).PosSemidef) :
    IsPassive (P - B * K⁻¹ * Bᵀ) o (-(B * K⁻¹) *ᵥ g') a := by
  refine ⟨?_, ha, ?_⟩
  · rw [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv,
      hP, hK, Matrix.mul_assoc]
  · have hBT : (Bᵀ)ᴴ = B := by rw [← hB, conjTranspose_conjTranspose]
    have hW : (B * K⁻¹)ᴴ = (K⁻¹)ᴴ * Bᵀ := by rw [conjTranspose_mul, hB]
    have h1 : (P - B * K⁻¹ * Bᵀ)ᴴ - (P - B * K⁻¹ * Bᵀ) =
        (2 * Complex.I * a) • Matrix.single o o 1 + B * K⁻¹ * (Kᴴ - K) * (B * K⁻¹)ᴴ := by
      have h2 : (B * K⁻¹ * Bᵀ)ᴴ = B * (K⁻¹)ᴴ * Bᵀ := by
        rw [conjTranspose_mul, hBT, hW, Matrix.mul_assoc]
      have h3 : B * K⁻¹ * (Kᴴ - K) * (B * K⁻¹)ᴴ = B * (K⁻¹ - (K⁻¹)ᴴ) * Bᵀ := by
        rw [exterior_resolvent K hu, hW]
        simp only [Matrix.mul_assoc]
      rw [h3, conjTranspose_sub, h2, ← hPim, Matrix.mul_sub, Matrix.sub_mul]
      abel
    have h4 : vecMulVec (-(B * K⁻¹) *ᵥ g') (star (-(B * K⁻¹) *ᵥ g')) =
        B * K⁻¹ * vecMulVec g' (star g') * (B * K⁻¹)ᴴ := by
      rw [neg_mulVec, star_neg, neg_vecMulVec, vecMulVec_neg, neg_neg, mul_vecMulVec,
        vecMulVec_mul, star_mulVec]
    have h5 : (2 * Complex.I)⁻¹ • ((P - B * K⁻¹ * Bᵀ)ᴴ - (P - B * K⁻¹ * Bᵀ)) -
        vecMulVec (-(B * K⁻¹) *ᵥ g') (star (-(B * K⁻¹) *ᵥ g')) - (a : ℂ) • Matrix.single o o 1 =
        B * K⁻¹ * ((2 * Complex.I)⁻¹ • (Kᴴ - K) - vecMulVec g' (star g')) * (B * K⁻¹)ᴴ := by
      have h6 : (2 * Complex.I)⁻¹ * (2 * Complex.I * a) = (a : ℂ) := by
        rw [← mul_assoc, inv_mul_cancel₀ (by simp), one_mul]
      have h7 : B * K⁻¹ * ((2 * Complex.I)⁻¹ • (Kᴴ - K) - vecMulVec g' (star g')) *
          (B * K⁻¹)ᴴ = (2 * Complex.I)⁻¹ • (B * K⁻¹ * (Kᴴ - K) * (B * K⁻¹)ᴴ) -
            B * K⁻¹ * vecMulVec g' (star g') * (B * K⁻¹)ᴴ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [h7, h1, h4, smul_add, smul_smul, h6]
      abel
    rw [h5]
    exact hKim.mul_mul_conjTranspose_same _

open Classical in
/-- Elimination of the sites off the core at a field for which the strip is invertible: a matrix `F`
and a source `k` on the core, valid for every field that agrees with it off the core. -/
private theorem exterior_elim (h : IsExterior s Z g) (hr : tileCtr b q ∈ tileSquare b q s.rc)
    (x : TileField (b * q))
    (hu : IsUnit (Matrix.of fun i j : {i // i ∉ tileSquare b q s.rc} =>
      ((tileHop (b * q) i.val j.val : ℝ) : ℂ) +
        (if i = j then ((x i.val / Real.sqrt s.M - s.E : ℝ) : ℂ) else 0) + Z i.val j.val).det) :
    ∃ (F : Matrix (tileSquare b q s.rc) (tileSquare b q s.rc) ℂ)
      (k : tileSquare b q s.rc → ℂ), ∀ x' : TileField (b * q),
      (∀ i ∉ tileSquare b q s.rc, x' i = x i) →
      ∀ (y a : ℝ), 0 ≤ a →
        let A : Matrix (tileSquare b q s.rc) (tileSquare b q s.rc) ℂ := Matrix.of fun i j =>
          ((tileHop (b * q) i j : ℝ) : ℂ) + (if i = j then ((x' i / Real.sqrt s.M - s.E : ℝ) : ℂ) +
            (if i.val = tileCtr b q then (y : ℂ) - Complex.I * a else 0) else 0) + F i j
        IsPassive A ⟨tileCtr b q, hr⟩ k a ∧
          (∀ i j : tileSquare b q s.rc, localG s x' y a Z i j = A⁻¹ i j) ∧
          ∀ i : tileSquare b q s.rc, ∑ j, localG s x' y a Z i j * g j = ∑ j, A⁻¹ i j * k j := by
  have hZ : ∀ i j, Z j i = Z i j := fun i j => congrFun (congrFun h.symm i) j
  set K : Matrix {i // i ∉ tileSquare b q s.rc} {i // i ∉ tileSquare b q s.rc} ℂ :=
    Matrix.of fun i j => ((tileHop (b * q) i.val j.val : ℝ) : ℂ) +
      (if i = j then ((x i.val / Real.sqrt s.M - s.E : ℝ) : ℂ) else 0) + Z i.val j.val with hKdef
  set B : Matrix (tileSquare b q s.rc) {i // i ∉ tileSquare b q s.rc} ℂ :=
    Matrix.of fun i l => ((tileHop (b * q) i.val l.val : ℝ) : ℂ) with hBdef
  have hKs : Kᵀ = K := by
    ext i j
    simp only [hKdef, Matrix.transpose_apply, Matrix.of_apply,
      exterior_hop_symm (b * q) i.val j.val, hZ i.val j.val]
    by_cases hij : i = j
    · rw [hij]
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]
  have hBr : Bᴴ = Bᵀ := by
    ext i l
    simp only [hBdef, Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.of_apply,
      Complex.star_def, Complex.conj_ofReal]
  have hKim : ((2 * Complex.I)⁻¹ • (Kᴴ - K) -
      vecMulVec (fun l : {i // i ∉ tileSquare b q s.rc} => g l.val)
        (star fun l : {i // i ∉ tileSquare b q s.rc} => g l.val)).PosSemidef := by
    convert h.passive.submatrix
      (Subtype.val : {i // i ∉ tileSquare b q s.rc} → Fin (b * q) × Fin (b * q)) using 1
    ext i j
    simp only [hKdef, Matrix.sub_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.submatrix_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul,
      exterior_hop_symm (b * q) i.val j.val, star_add]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, Complex.star_def, Complex.conj_ofReal]
      ring
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]
      simp only [star_zero, Complex.star_def, Complex.conj_ofReal]
      ring
  refine ⟨-(B * K⁻¹ * Bᵀ), -(B * K⁻¹) *ᵥ fun l => g l.val, fun x' hx' y a ha => ?_⟩
  intro A
  set P : Matrix (tileSquare b q s.rc) (tileSquare b q s.rc) ℂ := Matrix.of fun i j =>
    ((tileHop (b * q) i j : ℝ) : ℂ) + (if i = j then ((x' i / Real.sqrt s.M - s.E : ℝ) : ℂ) +
      (if i.val = tileCtr b q then (y : ℂ) - Complex.I * a else 0) else 0) with hPdef
  have hA : A = P - B * K⁻¹ * Bᵀ := by
    rw [sub_eq_add_neg]
    rfl
  have hPs : Pᵀ = P := by
    ext i j
    simp only [hPdef, Matrix.transpose_apply, Matrix.of_apply,
      exterior_hop_symm (b * q) i.val j.val]
    by_cases hij : i = j
    · rw [hij]
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]
  have hPim : Pᴴ - P =
      (2 * Complex.I * a) • Matrix.single ⟨tileCtr b q, hr⟩ ⟨tileCtr b q, hr⟩ 1 := by
    ext i j
    simp only [hPdef, Matrix.sub_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.single_apply, smul_eq_mul, exterior_hop_symm (b * q) i.val j.val,
      star_add]
    by_cases hij : i = j
    · subst hij
      by_cases ho : i.val = tileCtr b q
      · have hi : (⟨tileCtr b q, hr⟩ : tileSquare b q s.rc) = i := Subtype.ext ho.symm
        simp only [ite_true, ite_eq_left ho, ite_eq_left (And.intro hi hi), Complex.star_def,
          map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
        ring
      · have hi : ¬ ((⟨tileCtr b q, hr⟩ : tileSquare b q s.rc) = i) := fun e =>
          ho (congrArg Subtype.val e).symm
        simp only [ite_true, ite_eq_right ho,
          ite_eq_right (fun e : _ ∧ _ => hi e.1), add_zero, Complex.star_def, Complex.conj_ofReal,
          mul_zero, sub_self]
    · have h2 : ¬ ((⟨tileCtr b q, hr⟩ : tileSquare b q s.rc) = i ∧
          (⟨tileCtr b q, hr⟩ : tileSquare b q s.rc) = j) := fun e => hij (e.1.symm.trans e.2)
      simp only [ite_eq_right hij, ite_eq_right (Ne.symm hij), ite_eq_right h2, star_zero, add_zero,
        Complex.star_def, Complex.conj_ofReal, mul_zero, sub_self]
  set N : Matrix (Fin (b * q) × Fin (b * q)) (Fin (b * q) × Fin (b * q)) ℂ :=
    Matrix.of fun i j => ((tileHop (b * q) i j : ℝ) : ℂ) +
      (if i = j then ((x' i / Real.sqrt s.M - s.E : ℝ) : ℂ) +
        (if i = tileCtr b q then (y : ℂ) - Complex.I * a else 0) else 0) + Z i j with hNdef
  have hN : localG s x' y a Z = N⁻¹ := exterior_localG s x' y a Z
  have hb := exterior_block (fun i => i ∈ tileSquare b q s.rc) N P B K
    (fun i j => by
      have hz : Z i.val j.val = 0 := h.core i.val i.property j.val
      simp only [hNdef, hPdef, Matrix.of_apply, hz, add_zero, Subtype.val_inj])
    (fun i l => by
      have hz : Z i.val l.val = 0 := h.core i.val i.property l.val
      have hne : i.val ≠ l.val := fun e => l.property (e ▸ i.property)
      simp only [hNdef, hBdef, Matrix.of_apply, hz, ite_eq_right hne, add_zero])
    (fun l i => by
      have hz : Z l.val i.val = 0 := (hZ i.val l.val).trans (h.core i.val i.property l.val)
      have hne : l.val ≠ i.val := fun e => l.property (e ▸ i.property)
      simp only [hNdef, hBdef, Matrix.of_apply, hz, ite_eq_right hne, add_zero,
        exterior_hop_symm (b * q) i.val l.val])
    (fun l m => by
      have ho : l.val ≠ tileCtr b q := fun e => l.property (e ▸ hr)
      simp only [hNdef, hKdef, Matrix.of_apply, ite_eq_right ho, add_zero, Subtype.val_inj,
        hx' l.val l.property]) hu
  rw [← hA, ← hN] at hb
  refine ⟨?_, hb.1, fun i => ?_⟩
  · rw [hA]
    exact exterior_passive ha hPs hKs hBr hu hPim hKim
  · rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ tileSquare b q s.rc)
      (fun j => localG s x' y a Z i.val j * g j)]
    have h1 : ∑ j : tileSquare b q s.rc, localG s x' y a Z i.val j.val * g j.val = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [h.source j.val j.property, mul_zero]
    have h2 : ∑ l : {i // i ∉ tileSquare b q s.rc}, localG s x' y a Z i.val l.val * g l.val =
        (A⁻¹ *ᵥ (-(B * K⁻¹) *ᵥ fun l => g l.val)) i := by
      rw [mulVec_mulVec, Matrix.mul_neg]
      exact Finset.sum_congr rfl fun l _ => by
        rw [hb.2 i l]
        rfl
    rw [h1, zero_add, h2]
    rfl

open Classical in
/-- For Gaussian fields off the core the strip block is almost surely invertible, also with fixed
real shifts `t`. -/
private theorem exterior_ae (s : TileScale) (hM : 0 < s.M)
    (Z : Matrix (Fin (b * q) × Fin (b * q)) (Fin (b * q) × Fin (b * q)) ℂ)
    (t : Fin (b * q) × Fin (b * q) → ℝ) :
    ∀ᵐ z ∂(Measure.pi fun _ : {i // i ∉ tileSquare b q s.rc} => gaussianReal 0 1),
      IsUnit (Matrix.of fun i j : {i // i ∉ tileSquare b q s.rc} =>
        ((tileHop (b * q) i.val j.val : ℝ) : ℂ) +
          (if i = j then (((z i + t i.val) / Real.sqrt s.M - s.E : ℝ) : ℂ) else 0) +
            Z i.val j.val).det := by
  filter_upwards [Anderson2D.finite_ae_isUnit_det
    (Matrix.of fun i j : {i // i ∉ tileSquare b q s.rc} => ((tileHop (b * q) i.val j.val : ℝ) : ℂ) +
      (if i = j then ((t i.val / Real.sqrt s.M - s.E : ℝ) : ℂ) else 0) + Z i.val j.val)
    (inv_ne_zero (Real.sqrt_pos.2 hM).ne')] with z hz
  convert hz using 2
  ext i j
  simp only [Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_apply]
  split_ifs <;> push_cast <;> ring

/-! ### The inverse on the core outside a small set -/

/-- The entries of the inverse of a measurably parametrised complex matrix are measurable. -/
private theorem exterior_meas_inv {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    (M : α → Matrix ι ι ℂ) (hM : ∀ i j, Measurable fun t => M t i j) (i j : ι) :
    Measurable fun t => (M t)⁻¹ i j := by
  have hd : ∀ N : α → Matrix ι ι ℂ, (∀ i j, Measurable fun t => N t i j) →
      Measurable fun t => (N t).det := fun N hN => by
    simp only [Matrix.det_apply']
    exact Finset.measurable_sum _ fun σ _ =>
      measurable_const.mul (Finset.measurable_prod _ fun i _ => hN _ _)
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine (hd M hM).inv.mul (hd _ fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact measurable_const
  · exact hM k l

open Classical in
/-- The compression of the inverse to the core is at most `1/v` outside a small set of the Gaussian
law, uniformly in the exterior and in fixed real shifts `h` at all sites (§47.2). -/
theorem localG_core_norm (h : IsExterior s Z g) (hM : 0 < s.M)
    (hr : tileCtr b q ∈ tileSquare b q s.rc) (shift : Fin (b * q) × Fin (b * q) → ℝ) (y : ℝ)
    {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) :
    let val : tileSquare b q s.rc → Fin (b * q) × Fin (b * q) := Subtype.val
    tileGauss (b * q) {x | ¬ OpLe ((localG s (x + shift) y a Z).submatrix val val) v⁻¹} ≤
      ENNReal.ofReal (6 * v * Real.sqrt s.M *
        (Fintype.card (tileSquare b q s.rc) : ℝ) ^ (3 / 2 : ℝ)) := by
  intro val
  have : Nonempty (tileSquare b q s.rc) := ⟨⟨_, hr⟩⟩
  set T : Set (TileField (b * q)) :=
    {x | ¬ OpLe ((localG s (x + shift) y a Z).submatrix val val) v⁻¹} with hTdef
  have hT : MeasurableSet T := by
    have hm : Measurable fun (x : TileField (b * q)) (i j : tileSquare b q s.rc) =>
        localG s (x + shift) y a Z i.val j.val := by
      refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
      simp only [exterior_localG]
      refine exterior_meas_inv _ (fun k l => ?_) _ _
      simp only [Matrix.of_apply, Pi.add_apply]
      by_cases hkl : k = l
      · simp only [ite_eq_left hkl]
        fun_prop
      · simp only [ite_eq_right hkl, add_zero]
        exact measurable_const
    have hc : IsClosed {f : tileSquare b q s.rc → tileSquare b q s.rc → ℂ |
        OpLe (Matrix.of f) v⁻¹} := by
      simp only [OpLe, Set.ofPred_forall]
      refine isClosed_iInter fun u => isClosed_le ?_ continuous_const
      have hmul : Continuous fun f : tileSquare b q s.rc → tileSquare b q s.rc → ℂ =>
          Matrix.of f *ᵥ u :=
        Continuous.matrix_mulVec continuous_id continuous_const
      exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
        (((continuous_apply i).comp hmul).norm).pow 2)
    exact (hm hc.measurableSet).compl
  have hmp := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin (b * q) × Fin (b * q) => gaussianReal 0 1) (· ∈ tileSquare b q s.rc)
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (b * q) × Fin (b * q) => ℝ)
    (· ∈ tileSquare b q s.rc) with he
  unfold tileGauss
  rw [← (hmp.symm e).measure_preimage_equiv T, Measure.prod_apply_symm (e.symm.measurable hT)]
  refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (6 * v * Real.sqrt s.M *
    (Fintype.card (tileSquare b q s.rc) : ℝ) ^ (3 / 2 : ℝ))) ?_).trans
    (by rw [lintegral_const, measure_univ, mul_one])
  filter_upwards [exterior_ae s hM Z shift] with w hw
  have hin : ∀ (z : {i // i ∈ tileSquare b q s.rc} → ℝ) (i) (hi : i ∈ tileSquare b q s.rc),
      e.symm (z, w) i = z ⟨i, hi⟩ := fun z i hi => by
    simp [he, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hi]
  have hout : ∀ (z : {i // i ∈ tileSquare b q s.rc} → ℝ) (i) (hi : i ∉ tileSquare b q s.rc),
      e.symm (z, w) i = w ⟨i, hi⟩ := fun z i hi => by
    simp [he, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hi]
  obtain ⟨F, k, hF⟩ := exterior_elim h hr (e.symm (0, w) + shift) (by
    convert hw using 2
    ext i j
    simp only [Matrix.of_apply, Pi.add_apply, hout 0 i.val i.property, Subtype.coe_eta])
  have hagree : ∀ z : {i // i ∈ tileSquare b q s.rc} → ℝ, ∀ i ∉ tileSquare b q s.rc,
      (e.symm (z, w) + shift) i = (e.symm (0, w) + shift) i := fun z i hi => by
    simp only [Pi.add_apply, hout z i hi, hout 0 i hi]
  set B₀ : Matrix (tileSquare b q s.rc) (tileSquare b q s.rc) ℂ := Matrix.of fun i j =>
    ((tileHop (b * q) i j : ℝ) : ℂ) + (if i = j then ((shift i / Real.sqrt s.M - s.E : ℝ) : ℂ) +
      (if i.val = tileCtr b q then (y : ℂ) - Complex.I * a else 0) else 0) + F i j with hB₀
  have hA : ∀ z : {i // i ∈ tileSquare b q s.rc} → ℝ,
      (Matrix.of fun i j : tileSquare b q s.rc => ((tileHop (b * q) i j : ℝ) : ℂ) +
        (if i = j then (((e.symm (z, w) + shift) i / Real.sqrt s.M - s.E : ℝ) : ℂ) +
          (if i.val = tileCtr b q then (y : ℂ) - Complex.I * a else 0) else 0) + F i j) =
      B₀ + Matrix.diagonal fun i => ((z i / Real.sqrt s.M : ℝ) : ℂ) := fun z => by
    ext i j
    simp only [hB₀, Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_apply, Pi.add_apply,
      hin z i.val i.property, Subtype.coe_eta]
    by_cases hij : i = j
    · simp only [ite_eq_left hij]
      push_cast
      ring
    · simp only [ite_eq_right hij, add_zero]
  have hB : ((2 * Complex.I)⁻¹ • (B₀ᴴ - B₀)).PosSemidef := by
    have h0 := (hF (e.symm (0, w) + shift) (fun _ _ => rfl) y a ha).1
    rw [hA 0] at h0
    have hz : (Matrix.diagonal fun i : tileSquare b q s.rc =>
        (((0 : {i // i ∈ tileSquare b q s.rc} → ℝ) i / Real.sqrt s.M : ℝ) : ℂ)) = 0 := by
      simp
    rw [hz, add_zero] at h0
    have h1 := (h0.passive.add (posSemidef_vecMulVec_self_star k)).add
      ((PosSemidef.diagonal (d := Pi.single (⟨tileCtr b q, hr⟩ : tileSquare b q s.rc) (a : ℂ))
        (Pi.single_nonneg.2 (Complex.zero_le_real.2 ha))))
    have h2 : Matrix.diagonal (Pi.single (⟨tileCtr b q, hr⟩ : tileSquare b q s.rc) (a : ℂ)) =
        (a : ℂ) • Matrix.single ⟨tileCtr b q, hr⟩ ⟨tileCtr b q, hr⟩ 1 := by
      rw [Matrix.diagonal_single, Matrix.smul_single, smul_eq_mul, mul_one]
    rw [h2] at h1
    convert h1 using 1
    abel
  have h3 : (Measure.pi fun _ : {i // i ∈ tileSquare b q s.rc} => gaussianReal 0 1)
      {z | ¬ (IsUnit (B₀ + Matrix.diagonal fun i => ((z i / Real.sqrt s.M : ℝ) : ℂ)).det ∧
        OpLe (B₀ + Matrix.diagonal fun i => ((z i / Real.sqrt s.M : ℝ) : ℂ))⁻¹ v⁻¹)} ≤
      ENNReal.ofReal (6 * v * Real.sqrt s.M *
        (Fintype.card (tileSquare b q s.rc) : ℝ) ^ (3 / 2 : ℝ)) := by
    convert dissipative_gauss B₀ hB hM hv
    unfold Anderson2D.Grid.stdGauss
    congr!
  refine le_trans (measure_mono ?_) h3
  intro z hz hgood
  refine hz ?_
  have h2 : (localG s (e.symm (z, w) + shift) y a Z).submatrix val val =
      (B₀ + Matrix.diagonal fun i => ((z i / Real.sqrt s.M : ℝ) : ℂ))⁻¹ := by
    ext i j
    rw [← hA z]
    exact (hF _ (hagree z) y a ha).2.1 i j
  rw [h2]
  exact hgood.2

end AndersonEdge.Incident
