module

public import AndersonEdge.Exposure.Fine
public import AndersonEdge.Exposure.Literal
public import AndersonEdge.Exposure.Main
public import AndersonEdge.Incident.Column
public import AndersonEdge.Incident.Defect
public import AndersonEdge.Incident.Exterior

/-!
# The incident average

The local incident average (47.1) [eq:P51] of the tile with pins, and the tile of §§45–47 with all
its properties in the order of the constants of Proposition 27 [pr:initial].
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission Exposure

/-! ### Norms -/

section Norms

open Chart Matrix

/-- The Euclidean norm `vlen` is the norm of `EuclideanSpace`. -/
private theorem incMain_vlen {ι : Type*} [Fintype ι] (v : ι → ℂ) : vlen v = ‖WithLp.toLp 2 v‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

/-- An entry is at most the norm. -/
private theorem incMain_entry_le {ι : Type*} [Fintype ι] (v : ι → ℂ) (i : ι) : ‖v i‖ ≤ vlen v := by
  rw [incMain_vlen]
  exact PiLp.norm_apply_le (WithLp.toLp 2 v) i

/-- The norm of the restriction along a one-to-one map. -/
private theorem incMain_vlen_comp {ι κ : Type*} [Fintype ι] [Fintype κ] {f : ι → κ}
    (hf : Function.Injective f) (v : κ → ℂ) : vlen (v ∘ f) ≤ vlen v := by
  classical
  refine Real.sqrt_le_sqrt ?_
  have h := Finset.sum_image (s := Finset.univ) (g := f) (f := fun k => ‖v k‖ ^ 2)
    fun a _ b _ h => hf h
  calc ∑ i, ‖(v ∘ f) i‖ ^ 2 = ∑ k ∈ Finset.univ.image f, ‖v k‖ ^ 2 := h.symm
    _ ≤ ∑ k, ‖v k‖ ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg _

/-- The compression of a bounded matrix. -/
private theorem incMain_opLe_sub {ι κ : Type*} [Fintype ι] [Fintype κ] {f : ι → κ}
    (hf : Function.Injective f) {A : Matrix κ κ ℂ} {t : ℝ} (h : OpLe A t) :
    OpLe (A.submatrix f f) t := by
  intro v
  set w : κ → ℂ := Function.extend f v 0 with hw
  have h0 : ∀ k ∉ Set.range f, w k = 0 := fun k hk =>
    Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hk ⟨a, ha⟩
  have h1 : ∀ i, w (f i) = v i := fun i => hf.extend_apply _ _ _
  have h2 : A.submatrix f f *ᵥ v = (A *ᵥ w) ∘ f := by
    funext i
    exact Fintype.sum_of_injective f hf _ _ (fun k hk => by rw [h0 k hk, mul_zero])
      fun j => by rw [h1]; rfl
  have h3 : vlen w = vlen v := by
    unfold vlen
    congr 1
    exact (Fintype.sum_of_injective f hf _ _ (fun k hk => by rw [h0 k hk]; simp)
      fun j => by rw [h1]).symm
  rw [h2, ← h3]
  exact (incMain_vlen_comp hf _).trans (h w)

/-- The square of the norm of a complex vector by its two parts. -/
private theorem incMain_vlen_split {ι : Type*} [Fintype ι] (v : ι → ℂ) : vlen v ^ 2 =
    vlen (fun i => (v i).re) ^ 2 + vlen (fun i => (v i).im) ^ 2 := by
  unfold vlen
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

/-- A bounded real matrix has the same bound on complex vectors. -/
private theorem incMain_opLe_map {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι κ ℝ} {t : ℝ}
    (ht : 0 ≤ t) (h : OpLe A t) : OpLe (A.map fun r => (r : ℂ)) t := by
  intro v
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg ht (Real.sqrt_nonneg _))).1 ?_
  change vlen _ ^ 2 ≤ (t * vlen v) ^ 2
  have hre : (fun i => ((A.map (fun r => (r : ℂ)) *ᵥ v) i).re) = A *ᵥ fun i => (v i).re := by
    funext i
    simp [Matrix.mulVec, dotProduct]
  have him : (fun i => ((A.map (fun r => (r : ℂ)) *ᵥ v) i).im) = A *ᵥ fun i => (v i).im := by
    funext i
    simp [Matrix.mulVec, dotProduct]
  rw [incMain_vlen_split, hre, him, mul_pow, incMain_vlen_split v, mul_add, ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (Real.sqrt_nonneg _) (h _) 2)
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (h _) 2)

end Norms

/-! ### Elimination of the chart squares -/

section Elim

open Chart Matrix Incident
open scoped ComplexOrder

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Elimination of a set of sites with an invertible block: the determinant and the inverse on the
other sites through the Schur complement. -/
private theorem incMain_schur (S : Set V) [Fintype S] [DecidableEq S] [Fintype ↥Sᶜ]
    [DecidableEq ↥Sᶜ] (N : Matrix V V ℂ) (K : Matrix S S ℂ)
    (hK : N.submatrix Subtype.val Subtype.val = K) (hu : IsUnit K.det) (B : Matrix ↥Sᶜ ↥Sᶜ ℂ)
    (hB : B = N.submatrix Subtype.val Subtype.val -
      N.submatrix Subtype.val (Subtype.val : S → V) * K⁻¹ *
        N.submatrix (Subtype.val : S → V) Subtype.val) :
    (IsUnit N.det ↔ IsUnit B.det) ∧ (IsUnit B.det → ∀ i j : ↥Sᶜ, N⁻¹ i j = B⁻¹ i j) := by
  classical
  let e : S ⊕ ↥Sᶜ ≃ V := Equiv.Set.sumCompl S
  have e1 : ∀ i : S, e (Sum.inl i) = i.val := fun i => by simp [e]
  have e2 : ∀ i : ↥Sᶜ, e (Sum.inr i) = i.val := fun i => by simp [e]
  let := Matrix.invertibleOfIsUnitDet K hu
  have hb : N.submatrix e e = fromBlocks K (N.submatrix Subtype.val Subtype.val)
      (N.submatrix Subtype.val Subtype.val) (N.submatrix Subtype.val Subtype.val) := by
    rw [← hK]
    ext a b
    rcases a with a | a <;> rcases b with b | b <;> simp [e1, e2]
  have hB' : B = N.submatrix (Subtype.val : ↥Sᶜ → V) Subtype.val -
      N.submatrix Subtype.val (Subtype.val : S → V) * ⅟K *
        N.submatrix (Subtype.val : S → V) Subtype.val := by
    rw [hB, invOf_eq_nonsing_inv]
  constructor
  · rw [← det_submatrix_equiv_self e N, hb, det_fromBlocks₁₁, ← hB', IsUnit.mul_iff]
    exact ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩
  · intro h i j
    let := (Matrix.isUnit_iff_isUnit_det B).2 h |>.invertible
    let : Invertible (N.submatrix (Subtype.val : ↥Sᶜ → V) Subtype.val -
      N.submatrix Subtype.val (Subtype.val : S → V) * ⅟K *
        N.submatrix (Subtype.val : S → V) Subtype.val) := Invertible.copy ‹Invertible B› _ hB'.symm
    let := fromBlocks₁₁Invertible K (N.submatrix (Subtype.val : S → V) (Subtype.val : ↥Sᶜ → V))
      (N.submatrix (Subtype.val : ↥Sᶜ → V) (Subtype.val : S → V))
      (N.submatrix (Subtype.val : ↥Sᶜ → V) Subtype.val)
    have hr : N⁻¹ i j = (N.submatrix e e)⁻¹ (Sum.inr i) (Sum.inr j) := by
      rw [inv_submatrix_equiv, submatrix_apply, e2, e2]
    rw [hr, hb, ← invOf_eq_nonsing_inv (fromBlocks _ _ _ _), invOf_fromBlocks₁₁_eq,
      fromBlocks_apply₂₂, invOf_eq_nonsing_inv, ← hB']

/-- The inverse of a real matrix in complex coordinates. -/
private theorem incMain_map_inv {S : Type*} [Fintype S] [DecidableEq S] {A : Matrix S S ℝ}
    (hu : IsUnit A.det) : (A.map fun r => (r : ℂ))⁻¹ = A⁻¹.map (fun r => (r : ℂ)) ∧
      IsUnit (A.map fun r => (r : ℂ)).det := by
  have h1 : (A.map fun r => (r : ℂ)) * A⁻¹.map (fun r => (r : ℂ)) = 1 := by
    have := (Matrix.map_mul (L := A) (M := A⁻¹) (f := Complex.ofRealHom)).symm
    rw [mul_nonsing_inv _ hu, Matrix.map_one _ (map_zero _) (map_one _)] at this
    exact this
  exact ⟨inv_eq_right_inv h1, isUnit_det_of_right_inverse h1⟩

open Classical in
/-- §47.4 [sub:incident-4]: two real matrices that differ in the block on `S` only, with a complex
symmetric term that vanishes on `S`. When their Schur terms on `S` are close, the responses at a
site `o ∉ S` are close. -/
private theorem incMain_perturb (S : Set V) {A A' : Matrix V V ℝ} {X N N' : Matrix V V ℂ}
    (hA : Aᵀ = A) (hN : N = A.map (fun r => (r : ℂ)) + X) (hN' : N' = A'.map (fun r => (r : ℂ)) + X)
    (hX : ∀ i j, (i ∈ S ∨ j ∈ S) → X i j = 0) (hAA : ∀ i j, (i ∉ S ∨ j ∉ S) → A' i j = A i j)
    {o : V} (ho : o ∉ S) {g : V → ℂ} {a : ℝ} (hP : IsPassive N o g a) (hg : ∀ i ∈ S, g i = 0)
    (hu : IsUnit (blockOf A S).det) (hu' : IsUnit (blockOf A' S).det) {L ε : ℝ} (hL : 0 ≤ L)
    (hε : 0 ≤ ε) (hD : OpLe (blockSchur A' S - blockSchur A S) ε) (hNu : IsUnit N.det)
    (hNL : OpLe N⁻¹ L) (hs : L * ε < 1 / 2) :
    ‖N'⁻¹ o o - N⁻¹ o o‖ ≤ 2 * L ^ 2 * ε ∧
      2 * Real.sqrt a * ‖∑ v, (N'⁻¹ o v - N⁻¹ o v) * g v‖ ≤
        4 * Real.sqrt a * L ^ (3 / 2 : ℝ) * ε := by
  cases Subsingleton.elim ‹DecidableEq V› (fun a b => Classical.propDecidable (a = b))
  have mapSchur : ∀ (B : Matrix V V ℝ) (T : Matrix V V ℂ), T = B.map (fun r => (r : ℂ)) + X →
      IsUnit (blockOf B S).det →
      T.submatrix (Subtype.val : S → V) Subtype.val = (blockOf B S).map (fun r => (r : ℂ)) ∧
      T.submatrix (Subtype.val : ↥Sᶜ → V) (Subtype.val : S → V) *
        ((blockOf B S).map fun r => (r : ℂ))⁻¹ * T.submatrix (Subtype.val : S → V) Subtype.val =
        (blockSchur B S).map fun r => (r : ℂ) := by
    intro B T hT hB
    have h1 : T.submatrix (Subtype.val : S → V) (Subtype.val : S → V) =
        (blockOf B S).map (fun r => (r : ℂ)) := by
      ext i j
      simp [hT, blockOf, hX i j (Or.inl i.property)]
    have h2 : T.submatrix (Subtype.val : ↥Sᶜ → V) (Subtype.val : S → V) =
        (B.submatrix (Subtype.val : ↥Sᶜ → V) (Subtype.val : S → V)).map (fun r => (r : ℂ)) := by
      ext i j
      simp [hT, hX i j (Or.inr j.property)]
    have h3 : T.submatrix (Subtype.val : S → V) (Subtype.val : ↥Sᶜ → V) =
        (B.submatrix (Subtype.val : S → V) (Subtype.val : ↥Sᶜ → V)).map (fun r => (r : ℂ)) := by
      ext i j
      simp [hT, hX i j (Or.inl i.property)]
    refine ⟨h1, ?_⟩
    rw [h2, h3, (incMain_map_inv hB).1, blockSchur]
    have hm : ∀ {α β γ : Type _} [Fintype β] (C : Matrix α β ℝ) (D : Matrix β γ ℝ),
        (C * D).map (fun r => (r : ℂ)) = C.map (fun r => (r : ℂ)) * D.map fun r => (r : ℂ) :=
      fun C D => Matrix.map_mul (f := Complex.ofRealHom)
    rw [hm, hm]
  obtain ⟨a1, a2⟩ := mapSchur A N hN hu
  obtain ⟨b1, b2⟩ := mapSchur A' N' hN' hu'
  set C := (blockSchur A S).map fun r => (r : ℂ) with hC
  set C' := (blockSchur A' S).map fun r => (r : ℂ) with hC'
  set F : Matrix ↥Sᶜ ↥Sᶜ ℂ := N.submatrix Subtype.val Subtype.val with hF
  have hF' : N'.submatrix (Subtype.val : ↥Sᶜ → V) Subtype.val = F := by
    ext i j
    simp [hF, hN, hN', hAA i j (Or.inl i.property)]
  obtain ⟨s1, s2⟩ := incMain_schur S N _ a1 (incMain_map_inv hu).2 (F - C) (by rw [← a2])
  obtain ⟨s3, s4⟩ := incMain_schur S N' _ b1 (incMain_map_inv hu').2 (F - C') (by rw [← b2, hF'])
  have hBS : (F - C) + -(C' - C) = F - C' := by abel
  have hDmap : -(C' - C) = (-(blockSchur A' S - blockSchur A S)).map (fun r => (r : ℂ)) := by
    ext i j
    simp [hC, hC']
  have hDε : OpLe (-(C' - C)) ε := by
    rw [hDmap]
    refine incMain_opLe_map hε fun v => ?_
    have h := hD v
    rw [neg_mulVec]
    have e : vlen (-((blockSchur A' S - blockSchur A S) *ᵥ v)) =
        vlen ((blockSchur A' S - blockSchur A S) *ᵥ v) := by simp [vlen]
    rw [e]
    exact h
  have hCs : ∀ i j, C j i = C i j := by
    have h : (blockSchur A S)ᵀ = blockSchur A S := by
      rw [blockSchur, transpose_mul, transpose_mul, transpose_nonsing_inv, blockOf,
        transpose_submatrix, transpose_submatrix, transpose_submatrix, hA, Matrix.mul_assoc]
    intro i j
    rw [hC, map_apply, map_apply]
    exact congrArg _ (congrFun (congrFun h i) j)
  have hP' : IsPassive (F - C) ⟨o, ho⟩ (fun i => g i.val) a := by
    refine ⟨?_, hP.nonneg, ?_⟩
    · ext i j
      rw [transpose_apply, Matrix.sub_apply, Matrix.sub_apply, hCs i j]
      exact congrArg (· - _) (congrFun (congrFun hP.symm i.val) j.val)
    · convert hP.passive.submatrix (Subtype.val : ↥Sᶜ → V) using 1
      ext i j
      have e3 : star (C j i) = C i j := by
        rw [hCs i j, hC, map_apply, Complex.star_def, Complex.conj_ofReal]
      have e4 : Matrix.single (⟨o, ho⟩ : ↥Sᶜ) (⟨o, ho⟩ : ↥Sᶜ) (1 : ℂ) i j =
          Matrix.single o o (1 : ℂ) i.val j.val := by
        simp only [single_apply, Subtype.ext_iff]
      simp only [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, submatrix_apply,
        vecMulVec_apply, Pi.star_apply, smul_eq_mul, star_sub, e3, e4, hF]
      ring
  have hinv := s2 (s1.1 hNu)
  have hopB : OpLe ((F - C)⁻¹.submatrix (Subtype.val : ↥(Finset.univ : Finset ↥Sᶜ) → ↥Sᶜ)
      (Subtype.val : ↥(Finset.univ : Finset ↥Sᶜ) → ↥Sᶜ)) L := by
    refine incMain_opLe_sub (f := (Subtype.val : ↥(Finset.univ : Finset ↥Sᶜ) → ↥Sᶜ))
      Subtype.val_injective ?_
    have : (F - C)⁻¹ = N⁻¹.submatrix (Subtype.val : ↥Sᶜ → V) Subtype.val := by
      ext i j
      exact (hinv i j).symm
    rw [this]
    exact incMain_opLe_sub (f := (Subtype.val : ↥Sᶜ → V)) Subtype.val_injective hNL
  obtain ⟨p1, p2, p3⟩ := perturb_response hP' (Finset.univ : Finset ↥Sᶜ)
    (Finset.mem_univ _) (fun i j h => absurd h (by simp only [Finset.mem_univ, not_true_eq_false,
      or_self, not_false_eq_true])) hL hε hopB hDε (s1.1 hNu) hs
  rw [hBS] at p1 p2 p3
  have hinv' := s4 p1
  rw [hinv' ⟨o, ho⟩ ⟨o, ho⟩, hinv ⟨o, ho⟩ ⟨o, ho⟩]
  refine ⟨p2, ?_⟩
  have hsum : ∑ v, (N'⁻¹ o v - N⁻¹ o v) * g v =
      ∑ v : ↥Sᶜ, ((F - C')⁻¹ ⟨o, ho⟩ v - (F - C)⁻¹ ⟨o, ho⟩ v) * g v.val := by
    refine (Fintype.sum_of_injective (Subtype.val : ↥Sᶜ → V) Subtype.val_injective _ _
      (fun i hi => ?_) fun j => ?_).symm
    · rw [Subtype.range_coe, Set.notMem_compl_iff] at hi
      rw [hg i hi, mul_zero]
    · rw [← hinv' ⟨o, ho⟩ j, ← hinv ⟨o, ho⟩ j]
  rw [hsum]
  exact p3

end Elim

/-! ### The matrix of a tile with an exterior -/

section Pencil

open Chart Matrix Incident
open scoped ComplexOrder

variable {P : ℕ} [NeZero P]

/-- The matrix `H - E` of a tile with field `x`, real shift `y` and absorption `a` at the centre and
the exterior term `Z` (§47.1 [sub:incident-1]). -/
def main_pencil (s : TileScale) (x : TileField (P * 1)) (y a : ℝ)
    (Z : Matrix (Fin (P * 1) × Fin (P * 1)) (Fin (P * 1) × Fin (P * 1)) ℂ) :
    Matrix (Fin (P * 1) × Fin (P * 1)) (Fin (P * 1) × Fin (P * 1)) ℂ :=
  (siteMat s.M s.E x).map (fun r => (r : ℂ)) +
    (Matrix.single (tileCtr P 1) (tileCtr P 1) ((y : ℂ) - Complex.I * a) + Z)

variable {s : TileScale} {Z : Matrix (Fin (P * 1) × Fin (P * 1)) (Fin (P * 1) × Fin (P * 1)) ℂ}
  {g : Fin (P * 1) × Fin (P * 1) → ℂ}

/-- The inverse on a tile is the inverse of the matrix with the exterior term. -/
private theorem incMain_localG (s : TileScale) (x : TileField (P * 1)) (y a : ℝ)
    (Z : Matrix (Fin (P * 1) × Fin (P * 1)) (Fin (P * 1) × Fin (P * 1)) ℂ) :
    localG s x y a Z = (main_pencil s x y a Z)⁻¹ := by
  have h : ∀ i j, ((tileHop (P * 1) + Matrix.diagonal fun i => x i / Real.sqrt s.M +
      if i = tileCtr P 1 then y else 0).map (fun r => (r : ℂ)) - (s.E : ℂ) • 1 -
      Complex.I • Matrix.diagonal (fun i => if i = tileCtr P 1 then (a : ℂ) else 0) + Z) i j =
      main_pencil s x y a Z i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      by_cases ho : i = tileCtr P 1
      · subst ho
        simp [main_pencil, siteMat]
        ring
      · have ho' : ¬ (tileCtr P 1 = i) := fun e => ho e.symm
        simp [main_pencil, siteMat, ho, ho']
    · have h3 : ¬ (tileCtr P 1 = i ∧ tileCtr P 1 = j) := fun e => hij (e.1.symm.trans e.2)
      simp [main_pencil, siteMat, hij, h3]
  rw [localG]
  exact congrArg _ (Matrix.ext h)

/-- The hopping is symmetric, hence the real part of the matrix too. -/
private theorem incMain_siteMat_symm {Q : ℕ} (M E : ℝ) (x : TileField Q) :
    (siteMat M E x)ᵀ = siteMat M E x := by
  have h : (tileHop Q)ᵀ = tileHop Q := by
    ext i j
    simp only [tileHop, transpose_apply, Matrix.of_apply, abs_sub_comm (j.1 : ℤ),
      abs_sub_comm (j.2 : ℤ)]
  rw [siteMat, transpose_sub, transpose_add, transpose_smul, transpose_one, diagonal_transpose, h]

/-- The matrix with an exterior is passive, with the source of the exterior. -/
private theorem incMain_passive (h : IsExterior s Z g) (x : TileField (P * 1)) (y : ℝ) {a : ℝ}
    (ha : 0 ≤ a) : IsPassive (main_pencil s x y a Z) (tileCtr P 1) g a := by
  have hS := incMain_siteMat_symm s.M s.E x
  refine ⟨?_, ha, ?_⟩
  · have hm : ((siteMat s.M s.E x).map fun r => (r : ℂ))ᵀ =
        (siteMat s.M s.E x).map fun r => (r : ℂ) := by
      ext i j
      have h1 : siteMat s.M s.E x j i = siteMat s.M s.E x i j := congrFun (congrFun hS i) j
      rw [transpose_apply, map_apply, map_apply, h1]
    rw [main_pencil, transpose_add, transpose_add, h.symm, transpose_single, hm]
  · convert h.passive using 1
    ext i j
    have h1 : siteMat s.M s.E x j i = siteMat s.M s.E x i j := congrFun (congrFun hS i) j
    simp only [main_pencil, Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply,
      Matrix.add_apply, map_apply, star_add, Complex.star_def, Complex.conj_ofReal, h1, smul_eq_mul,
      single_apply]
    by_cases ho : tileCtr P 1 = i ∧ tileCtr P 1 = j
    · rw [ite_eq_left ho, ite_eq_left ho.symm, ite_eq_left ho]
      simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
      field_simp
      ring
    · have ho' : ¬ (tileCtr P 1 = j ∧ tileCtr P 1 = i) := fun e => ho e.symm
      simp only [ho, ho', ite_false, map_zero]
      ring

/-- The real shift at the centre is a term at the centre. -/
private theorem incMain_shift (x : TileField (P * 1)) (y a : ℝ) : main_pencil s x y a Z =
    main_pencil s x 0 a Z + Matrix.single (tileCtr P 1) (tileCtr P 1) (y : ℂ) := by
  ext i j
  simp only [main_pencil, Matrix.add_apply, single_apply]
  split_ifs
  · push_cast
    ring
  · ring

/-- Literal shifts of the potential at the pins are shifts of the field by `√M` times them. -/
private theorem incMain_pinned {J : Type} [Fintype J] (hM : 0 < s.M)
    (pos : J → Fin (P * 1) × Fin (P * 1)) (δ : ℝ) (θ : J → ℝ) (x : TileField (P * 1)) (y a : ℝ) :
    main_pencil s (fun i => x i + Real.sqrt s.M * ∑ j, if pos j = i then δ * θ j else 0) y a Z =
      pinned (main_pencil s x y a Z) pos δ θ := by
  have hs : Real.sqrt s.M ≠ 0 := (Real.sqrt_pos.2 hM).ne'
  ext i j
  simp only [main_pencil, pinned, siteMat, Matrix.add_apply, map_apply, Matrix.sub_apply]
  by_cases hij : i = j
  · subst hij
    simp only [diagonal_apply_eq]
    rw [add_div, mul_div_cancel_left₀ _ hs]
    have : (∑ j, if pos j = i then ((δ * θ j : ℝ) : ℂ) else 0) =
        ((∑ j, if pos j = i then δ * θ j else 0 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [this]
    push_cast
    ring
  · simp only [diagonal_apply_ne _ hij]
    push_cast
    ring

/-- The entries of the matrix are continuous in the field and the shift. -/
private theorem incMain_cont (s : TileScale) (a : ℝ)
    (Z : Matrix (Fin (P * 1) × Fin (P * 1)) (Fin (P * 1) × Fin (P * 1)) ℂ) :
    Continuous fun q : TileField (P * 1) × ℝ => main_pencil s q.1 q.2 a Z := by
  refine continuous_matrix fun i j => ?_
  simp only [main_pencil, siteMat, Matrix.add_apply, map_apply, Matrix.sub_apply, single_apply,
    diagonal_apply]
  split_ifs <;> fun_prop

/-- The entries of the inverse are measurable in the field and the shift. -/
private theorem incMain_meas (s : TileScale) (a : ℝ)
    (Z : Matrix (Fin (P * 1) × Fin (P * 1)) (Fin (P * 1) × Fin (P * 1)) ℂ)
    (i j : Fin (P * 1) × Fin (P * 1)) :
    Measurable fun q : TileField (P * 1) × ℝ => (main_pencil s q.1 q.2 a Z)⁻¹ i j := by
  have hc := incMain_cont s a Z
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact hc.matrix_det.measurable.inv.mul (hc.matrix_adjugate.matrix_elem i j).measurable

/-- The amplitude and the response are measurable in the field and the shift. -/
private theorem incMain_meas_amp (s : TileScale) (a : ℝ)
    (Z : Matrix (Fin (P * 1) × Fin (P * 1)) (Fin (P * 1) × Fin (P * 1)) ℂ)
    (g : Fin (P * 1) × Fin (P * 1) → ℂ) (o : Fin (P * 1) × Fin (P * 1)) :
    (Measurable fun q : TileField (P * 1) × ℝ =>
      4 * a * ‖∑ j, (main_pencil s q.1 q.2 a Z)⁻¹ o j * g j‖ ^ 2) ∧
    Measurable fun q : TileField (P * 1) × ℝ => ‖(main_pencil s q.1 q.2 a Z)⁻¹ o o‖ := by
  have h1 : Measurable fun q : TileField (P * 1) × ℝ =>
      ∑ j, (main_pencil s q.1 q.2 a Z)⁻¹ o j * g j :=
    Finset.measurable_fun_sum _ fun j _ => (incMain_meas s a Z o j).mul_const (g j)
  exact ⟨(h1.norm.pow_const 2).const_mul (4 * a), (incMain_meas s a Z o o).norm⟩

/-- The set where the matrix is invertible with inverse at most `L`. -/
private theorem incMain_cap_meas (s : TileScale) (a L : ℝ)
    (Z : Matrix (Fin (P * 1) × Fin (P * 1)) (Fin (P * 1) × Fin (P * 1)) ℂ) :
    MeasurableSet {q : TileField (P * 1) × ℝ | IsUnit (main_pencil s q.1 q.2 a Z).det ∧
      OpLe (main_pencil s q.1 q.2 a Z)⁻¹ L} := by
  rw [Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · simp only [isUnit_iff_ne_zero]
    exact (measurableSet_eq_fun (incMain_cont s a Z).matrix_det.measurable measurable_const).compl
  · have hm : Measurable fun (q : TileField (P * 1) × ℝ) (i j : Fin (P * 1) × Fin (P * 1)) =>
        (main_pencil s q.1 q.2 a Z)⁻¹ i j :=
      Measurable.of_eval fun i => Measurable.of_eval fun j => incMain_meas s a Z i j
    have hc : IsClosed {f : Fin (P * 1) × Fin (P * 1) → Fin (P * 1) × Fin (P * 1) → ℂ |
        OpLe (Matrix.of f) L} := by
      simp only [OpLe, Set.ofPred_forall]
      refine isClosed_iInter fun u => isClosed_le ?_ continuous_const
      have hmul : Continuous fun f : Fin (P * 1) × Fin (P * 1) → Fin (P * 1) × Fin (P * 1) → ℂ =>
          Matrix.of f *ᵥ u := Continuous.matrix_mulVec continuous_id continuous_const
      exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
        (((continuous_apply i).comp hmul).norm).pow 2)
    exact hm hc.measurableSet

/-- The bound on the inverse for the Gaussian field with fixed real shifts, uniformly in the
exterior (§47.2 [sub:incident-2]). -/
private theorem incMain_cap (h : IsExterior s Z g) (hM : 0 < s.M) (sh : TileField (P * 1)) (y : ℝ)
    {a L : ℝ} (ha : 0 ≤ a) (hL : 0 < L) :
    tileGauss (P * 1) {x | ¬ (IsUnit (main_pencil s (fun i => x i + sh i) y a Z).det ∧
      OpLe (main_pencil s (fun i => x i + sh i) y a Z)⁻¹ L)} ≤
    ENNReal.ofReal (6 * L⁻¹ * Real.sqrt s.M * (P : ℝ) ^ 3) := by
  have : Nonempty (Fin (P * 1) × Fin (P * 1)) := ⟨tileCtr P 1⟩
  have hB : ((2 * Complex.I)⁻¹ •
      ((main_pencil s sh y a Z)ᴴ - main_pencil s sh y a Z)).PosSemidef := by
    have h0 := incMain_passive h sh y ha
    have h1 := (h0.passive.add (posSemidef_vecMulVec_self_star g)).add
      ((PosSemidef.diagonal (d := Pi.single (tileCtr P 1) (a : ℂ))
        (Pi.single_nonneg.2 (Complex.zero_le_real.2 ha))))
    have h2 : Matrix.diagonal (Pi.single (tileCtr P 1) (a : ℂ)) =
        (a : ℂ) • Matrix.single (tileCtr P 1) (tileCtr P 1) 1 := by
      simp only [Matrix.diagonal_single, Matrix.smul_single, smul_eq_mul, mul_one]
    rw [h2] at h1
    convert h1 using 1
    abel
  have h3 := dissipative_gauss _ hB hM (inv_pos.2 hL)
  have hcard : ((Fintype.card (Fin (P * 1) × Fin (P * 1)) : ℕ) : ℝ) ^ (3 / 2 : ℝ) =
      (P : ℝ) ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_fin, mul_one, Nat.cast_mul, ← sq, ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg P), ← Real.rpow_natCast]
    norm_num
  rw [hcard, inv_inv] at h3
  have hA : ∀ x : TileField (P * 1), main_pencil s sh y a Z +
      Matrix.diagonal (fun i => ((x i / Real.sqrt s.M : ℝ) : ℂ)) =
      main_pencil s (fun i => x i + sh i) y a Z := fun x => by
    ext i j
    simp only [main_pencil, siteMat, Matrix.add_apply, map_apply, Matrix.sub_apply]
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq, add_div]
      push_cast
      ring
    · simp only [diagonal_apply_ne _ hij]
      push_cast
      ring
  simp only [hA] at h3
  exact h3

end Pencil

/-! ### Functions on the torus of the core as vectors on the tile -/

section Core

open Chart Packet Matrix Incident

variable {n r P : ℕ} [NeZero n] [NeZero P]

/-- The coordinates of the position of a site of the core. -/
private theorem incMain_core_val (hn : n = 2 * r + 1)
    (hr : r + 1 ≤ P / 2 * 1 ∧ P / 2 * 1 + r + 2 ≤ P * 1) (z : Site n) :
    ((coreSite P z).1.val : ℤ) = (P / 2 * 1 : ℕ) + (cen z).1 ∧
      ((coreSite P z).2.val : ℤ) = (P / 2 * 1 : ℕ) + (cen z).2 ∧
      |(cen z).1| ≤ r ∧ |(cen z).2| ≤ r := by
  subst hn
  have h1 := ZMod.valMinAbs_mem_Ioc z.1
  have h2 := ZMod.valMinAbs_mem_Ioc z.2
  simp only [Set.mem_Ioc] at h1 h2
  have key : ∀ x : ℤ, -(r : ℤ) ≤ x → x ≤ r →
      ((Fin.ofNat (P * 1) (((P / 2 * 1 : ℕ) : ℤ) + x).toNat).val : ℤ) = (P / 2 * 1 : ℕ) + x := by
    intro x hx hx'
    have e : (Fin.ofNat (P * 1) (((P / 2 * 1 : ℕ) : ℤ) + x).toNat).val =
        (((P / 2 * 1 : ℕ) : ℤ) + x).toNat := Nat.mod_eq_of_lt (by omega)
    omega
  refine ⟨key _ ?_ ?_, key _ ?_ ?_, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;>
    simp only [cen] <;> omega

/-- The coordinates of the centre. -/
private theorem incMain_ctr (hr : r + 1 ≤ P / 2 * 1 ∧ P / 2 * 1 + r + 2 ≤ P * 1) :
    (tileCtr P 1).1.val = P / 2 * 1 ∧ (tileCtr P 1).2.val = P / 2 * 1 := by
  have h : P / 2 * 1 < P * 1 := by omega
  exact ⟨Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h⟩

omit [NeZero n] in
/-- A site is determined by its coordinates of least absolute value. -/
private theorem incMain_cen_inj {z z' : Site n} (h1 : (cen z).1 = (cen z').1)
    (h2 : (cen z).2 = (cen z').2) : z = z' :=
  Prod.ext (ZMod.injective_valMinAbs h1) (ZMod.injective_valMinAbs h2)

/-- The positions of the sites of the core: one-to-one, onto the core square, and the origin is at
the centre. -/
private theorem incMain_core (hn : n = 2 * r + 1)
    (hr : r + 1 ≤ P / 2 * 1 ∧ P / 2 * 1 + r + 2 ≤ P * 1) :
    Function.Injective (coreSite P : Site n → _) ∧
      Set.range (coreSite P : Site n → _) = tileSquare P 1 r ∧
        coreSite P (0 : Site n) = tileCtr P 1 := by
  have hc := incMain_ctr hr
  have h0 := incMain_core_val hn hr (0 : Site n)
  have e0 : (cen (0 : Site n)).1 = 0 ∧ (cen (0 : Site n)).2 = 0 :=
    ⟨ZMod.valMinAbs_zero _, ZMod.valMinAbs_zero _⟩
  refine ⟨fun z z' h => ?_, Set.Subset.antisymm ?_ fun i hi => ?_, ?_⟩
  · have h1 := incMain_core_val hn hr z
    have h2 := incMain_core_val hn hr z'
    rw [h] at h1
    exact incMain_cen_inj (by omega) (by omega)
  · rintro _ ⟨z, rfl⟩
    have h1 := incMain_core_val hn hr z
    simp only [tileSquare, Set.mem_ofPred_eq, h1.1, h1.2.1, hc.1, hc.2, add_sub_cancel_left]
    exact h1.2.2
  · simp only [tileSquare, Set.mem_ofPred_eq, hc.1, hc.2, abs_le] at hi
    have key : ∀ c : ℤ, -(r : ℤ) ≤ c → c ≤ r → ((c : ZMod n)).valMinAbs = c := by
      intro c h h'
      rw [ZMod.valMinAbs_spec]
      refine ⟨rfl, ?_⟩
      simp only [Set.mem_Ioc]
      omega
    refine ⟨(((i.1.val : ℤ) - (P / 2 * 1 : ℕ) : ℤ), ((i.2.val : ℤ) - (P / 2 * 1 : ℕ) : ℤ)), ?_⟩
    have h1 := incMain_core_val (P := P) hn hr
      ((((i.1.val : ℤ) - (P / 2 * 1 : ℕ) : ℤ), ((i.2.val : ℤ) - (P / 2 * 1 : ℕ) : ℤ)) : Site n)
    have h2 := key _ hi.1.1 hi.1.2
    have h3 := key _ hi.2.1 hi.2.2
    simp only [cen] at h1
    rw [h2, h3] at h1
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- One step in the coordinates of least absolute value, away from the seam. -/
private theorem incMain_step (hn : n = 2 * r + 1) {c d : ZMod n} {k : ℤ} (hk : |k| ≤ 1)
    (hd : |d.valMinAbs| + 1 ≤ r) : d = c + (k : ZMod n) ↔ c.valMinAbs = d.valMinAbs - k := by
  have h1 : (d - (k : ZMod n)).valMinAbs = d.valMinAbs - k := by
    rw [ZMod.valMinAbs_spec]
    refine ⟨by simp, ?_⟩
    simp only [Set.mem_Ioc]
    rw [abs_le] at hk
    have := abs_le.1 (show |d.valMinAbs| ≤ (r : ℤ) - 1 by omega)
    omega
  rw [← h1, ← sub_eq_iff_eq_add]
  exact ⟨fun h => by rw [h], fun h => (ZMod.injective_valMinAbs h).symm⟩

/-- The hopping on the tile, for a function on the torus of the core with support away from the
seam, is the sum over the four neighbours. -/
private theorem incMain_hop (hn : n = 2 * r + 1)
    (hr : r + 1 ≤ P / 2 * 1 ∧ P / 2 * 1 + r + 2 ≤ P * 1) {f : Site n → ℝ}
    (hf : ∀ z, f z ≠ 0 → |(cen z).1| + 1 ≤ r ∧ |(cen z).2| + 1 ≤ r) :
    (∀ x : Site n, (tileHop (P * 1) *ᵥ Function.extend (coreSite P) f 0) (coreSite P x) =
      f (x + (1, 0)) + f (x - (1, 0)) + f (x + (0, 1)) + f (x - (0, 1))) ∧
    ∀ v ∉ tileSquare P 1 r, (tileHop (P * 1) *ᵥ Function.extend (coreSite P) f 0) v = 0 := by
  obtain ⟨hinj, hran, -⟩ := incMain_core hn hr
  have h1 : ∀ v, (tileHop (P * 1) *ᵥ Function.extend (coreSite P) f 0) v =
      ∑ z, tileHop (P * 1) v (coreSite P z) * f z := fun v => by
    refine (Fintype.sum_of_injective _ hinj _ _ (fun i hi => ?_) fun z => ?_).symm
    · rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hi ⟨a, ha⟩, Pi.zero_apply, mul_zero]
    · rw [hinj.extend_apply]
  constructor
  · intro x
    have hx := incMain_core_val (P := P) hn hr x
    have single : ∀ w : Site n, f w = ∑ z, (if z = w then 1 else 0) * f z := fun w => by simp
    rw [h1, single (x + (1, 0)), single (x - (1, 0)), single (x + (0, 1)), single (x - (0, 1)),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : f z = 0
    · simp [hz]
    rw [← add_mul, ← add_mul, ← add_mul]
    congr 1
    obtain ⟨b1, b2⟩ := hf z hz
    have hzv := incMain_core_val (P := P) hn hr z
    have t1 : ∀ k : ℤ, |k| ≤ 1 → (z.1 = x.1 + (k : ZMod n) ↔ (cen x).1 = (cen z).1 - k) :=
      fun k hk => incMain_step hn hk b1
    have t2 : ∀ k : ℤ, |k| ≤ 1 → (z.2 = x.2 + (k : ZMod n) ↔ (cen x).2 = (cen z).2 - k) :=
      fun k hk => incMain_step hn hk b2
    have e1 : z = x + (1, 0) ↔ (cen x).1 = (cen z).1 - 1 ∧ (cen x).2 = (cen z).2 - 0 := by
      rw [← t1 1 (by norm_num), ← t2 0 (by norm_num), Prod.ext_iff]
      simp
    have e2 : z = x - (1, 0) ↔ (cen x).1 = (cen z).1 - -1 ∧ (cen x).2 = (cen z).2 - 0 := by
      rw [← t1 (-1) (by norm_num), ← t2 0 (by norm_num), Prod.ext_iff]
      simp [sub_eq_add_neg]
    have e3 : z = x + (0, 1) ↔ (cen x).1 = (cen z).1 - 0 ∧ (cen x).2 = (cen z).2 - 1 := by
      rw [← t1 0 (by norm_num), ← t2 1 (by norm_num), Prod.ext_iff]
      simp
    have e4 : z = x - (0, 1) ↔ (cen x).1 = (cen z).1 - 0 ∧ (cen x).2 = (cen z).2 - -1 := by
      rw [← t1 0 (by norm_num), ← t2 (-1) (by norm_num), Prod.ext_iff]
      simp [sub_eq_add_neg]
    have e5 : tileHop (P * 1) (coreSite P x) (coreSite P z) =
        if |(cen x).1 - (cen z).1| + |(cen x).2 - (cen z).2| = 1 then 1 else 0 := by
      simp only [tileHop, Matrix.of_apply, hx.1, hx.2.1, hzv.1, hzv.2.1, add_sub_add_left_eq_sub]
    rw [e5]
    simp only [e1, e2, e3, e4]
    generalize (cen x).1 = p
    generalize (cen x).2 = q
    generalize (cen z).1 = p'
    generalize (cen z).2 = q'
    by_cases h : |p - p'| + |q - q'| = 1
    · rw [ite_eq_left h]
      have : (p = p' - 1 ∧ q = q' - 0) ∨ (p = p' - -1 ∧ q = q' - 0) ∨
          (p = p' - 0 ∧ q = q' - 1) ∨ (p = p' - 0 ∧ q = q' - -1) := by
        rcases abs_cases (p - p') with h1 | h1 <;> rcases abs_cases (q - q') with h2 | h2 <;> omega
      rcases this with h | h | h | h
      · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
        norm_num
      · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
        norm_num
      · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
        norm_num
      · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
        norm_num
    · rw [ite_eq_right h, ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_right]
      · norm_num
      all_goals
        rintro ⟨rfl, rfl⟩
        exact h (by ring_nf; norm_num)
  · intro v hv
    rw [h1]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : f z = 0
    · rw [hz, mul_zero]
    obtain ⟨b1, b2⟩ := hf z hz
    have hzv := incMain_core_val (P := P) hn hr z
    have hc := incMain_ctr hr
    rw [tileHop, Matrix.of_apply, ite_eq_right, zero_mul]
    intro h
    refine hv ?_
    simp only [tileSquare, Set.mem_ofPred_eq, hc.1, hc.2]
    rw [hzv.1, hzv.2.1] at h
    generalize (cen z).1 = p at *
    generalize (cen z).2 = q at *
    generalize ((v.1.val : ℕ) : ℤ) = v1 at *
    generalize ((v.2.val : ℕ) : ℤ) = v2 at *
    generalize (((P / 2 * 1 : ℕ)) : ℤ) = c at *
    have k1 := abs_nonneg (v1 - (c + p))
    have k2 := abs_nonneg (v2 - (c + q))
    have k3 := abs_le.1 (show |v1 - (c + p)| ≤ 1 by omega)
    have k4 := abs_le.1 (show |v2 - (c + q)| ≤ 1 by omega)
    have k5 := abs_le.1 (show |p| ≤ (r : ℤ) - 1 by omega)
    have k6 := abs_le.1 (show |q| ≤ (r : ℤ) - 1 by omega)
    exact ⟨abs_le.2 (by omega), abs_le.2 (by omega)⟩

/-- The left side of (47.3) [eq:P53] on the tile: for a function with support in `D₀`, the matrix
`H - E` with an exterior is `-h² 𝒜_X` on the core and zero off the core. -/
private theorem incMain_column {s : TileScale}
    (hr : s.rc + 1 ≤ P / 2 * 1 ∧ P / 2 * 1 + s.rc + 2 ≤ P * 1)
    (hrc : s.rc = ⌈8 * Real.sqrt s.M⌉₊) (hM : 1 ≤ s.M) (hu : 0 < edgeU s.M s.E)
    {Z : Matrix (Fin (P * 1) × Fin (P * 1)) (Fin (P * 1) × Fin (P * 1)) ℂ}
    {g : Fin (P * 1) × Fin (P * 1) → ℂ} (h : IsExterior s Z g) (x : TileField (P * 1))
    {f F : Site (coreSide s.M) → ℝ} (hf : SuppIn (innerSq s.M (4 - s.E) 0) f)
    (hF : ∀ z, -(packH s.M (4 - s.E) ^ 2 *
      packOp s.M (4 - s.E) (fun z => x (coreSite P z)) f z) = F z)
    (v : Fin (P * 1) × Fin (P * 1)) :
    (main_pencil s x 0 0 Z *ᵥ fun v => ((Function.extend (coreSite P) f 0 v : ℝ) : ℂ)) v =
      ((Function.extend (coreSite P) F 0 v : ℝ) : ℂ) := by
  have hn : coreSide s.M = 2 * s.rc + 1 := by rw [hrc]; rfl
  obtain ⟨hinj, hran, -⟩ := incMain_core (P := P) hn hr
  have hM0 : 0 < s.M := by linarith
  have hsM : 0 < Real.sqrt s.M := Real.sqrt_pos.2 hM0
  have hsu : 0 < Real.sqrt (edgeU s.M s.E) := Real.sqrt_pos.2 hu
  have e4 : edgeU s.M (4 - (4 - s.E)) = edgeU s.M s.E := by rw [sub_sub_cancel]
  have hh : packH s.M (4 - s.E) = Real.sqrt (edgeU s.M s.E) / Real.sqrt s.M := by
    rw [packH, e4, Real.sqrt_div hu.le]
  have hh0 : 0 < packH s.M (4 - s.E) := by rw [hh]; positivity
  have hsupp : ∀ z, f z ≠ 0 → |(cen z).1| + 1 ≤ s.rc ∧ |(cen z).2| + 1 ≤ s.rc := by
    intro z hz
    have h1 : z ∈ innerSq s.M (4 - s.E) 0 := by
      by_contra hc
      exact hz (hf z hc)
    have h2 := Nat.le_ceil (8 * Real.sqrt s.M)
    rw [← hrc] at h2
    have h3 : 1 ≤ Real.sqrt s.M := Real.one_le_sqrt.2 hM
    have key : ∀ k : ℤ, packH s.M (4 - s.E) * |(k : ℝ)| ≤
        4 * Real.sqrt (edgeU s.M (4 - (4 - s.E))) - 0 → |k| + 1 ≤ s.rc := by
      intro k hk
      rw [e4, hh, sub_zero, div_mul_eq_mul_div, div_le_iff₀ hsM] at hk
      have h4 : |(k : ℝ)| ≤ 4 * Real.sqrt s.M :=
        le_of_mul_le_mul_left (by linarith) hsu
      have h5 : ((|k| + 1 : ℤ) : ℝ) ≤ ((s.rc : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h5
    exact ⟨key _ h1.1, key _ h1.2⟩
  obtain ⟨hop1, hop2⟩ := incMain_hop (P := P) hn hr hsupp
  set f' := Function.extend (coreSite P) f 0 with hf'
  have hoff : ∀ w ∉ tileSquare P 1 s.rc, f' w = 0 := fun w hw =>
    Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hw (hran ▸ ⟨a, ha⟩)
  have hZ : ∀ w, Z v w * (f' w : ℂ) = 0 := by
    intro w
    by_cases hw : w ∈ tileSquare P 1 s.rc
    · have : Z v w = Z w v := congrFun (congrFun h.symm w) v
      rw [this, h.core w hw, zero_mul]
    · rw [hoff w hw, Complex.ofReal_zero, mul_zero]
  have hreal : (main_pencil s x 0 0 Z *ᵥ fun v => ((f' v : ℝ) : ℂ)) v =
      (((siteMat s.M s.E x *ᵥ f') v : ℝ) : ℂ) := by
    simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [main_pencil, Matrix.add_apply, map_apply, add_mul, hZ, single_apply]
    simp
  rw [hreal]
  congr 1
  have hsite : (siteMat s.M s.E x *ᵥ f') v =
      (tileHop (P * 1) *ᵥ f') v + (x v / Real.sqrt s.M - s.E) * f' v := by
    rw [siteMat, sub_mulVec, add_mulVec, Pi.sub_apply, Pi.add_apply, mulVec_diagonal, smul_mulVec,
      one_mulVec, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsite]
  by_cases hv : v ∈ tileSquare P 1 s.rc
  · obtain ⟨z, rfl⟩ : v ∈ Set.range (coreSite P : Site (coreSide s.M) → _) := by rwa [hran]
    rw [hop1, hinj.extend_apply, hf', hinj.extend_apply, ← hF z, packOp, latLap, e4, hh]
    have hsM2 := Real.sq_sqrt hM0.le
    have hsu2 := Real.sq_sqrt hu.le
    field_simp
    ring
  · rw [hop2 v hv, hoff v hv, Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hv (hran ▸ ⟨a, ha⟩)]
    simp

/-- (47.3) [eq:P53] on the tile, with the coefficients at the pins. -/
private theorem incMain_relation {s : TileScale}
    (hr : s.rc + 1 ≤ P / 2 * 1 ∧ P / 2 * 1 + s.rc + 2 ≤ P * 1)
    (hrc : s.rc = ⌈8 * Real.sqrt s.M⌉₊) (hM : 1 ≤ s.M) (hu : 0 < edgeU s.M s.E)
    {Z : Matrix (Fin (P * 1) × Fin (P * 1)) (Fin (P * 1) × Fin (P * 1)) ℂ}
    {g : Fin (P * 1) × Fin (P * 1) → ℂ} (h : IsExterior s Z g) (x : TileField (P * 1))
    {J : Type} [Fintype J] {pos : J → Fin (P * 1) × Fin (P * 1)} (hpos : Function.Injective pos)
    {f c e : Site (coreSide s.M) → ℝ} {H : ℝ} (hH : 0 ≤ H)
    (hf : SuppIn (innerSq s.M (4 - s.E) 0) f) (hf0 : f 0 = 1) (hfH : ∀ z, |f z| ≤ H)
    (hc : ∀ z, coreSite P z ∉ Set.range pos → c z = 0)
    (hF : ∀ z, -(packH s.M (4 - s.E) ^ 2 *
      packOp s.M (4 - s.E) (fun z => x (coreSite P z)) f z) = c z + e z) :
    ∃ (w e' : Fin (P * 1) × Fin (P * 1) → ℂ) (c' : J → ℂ), w (tileCtr P 1) = 1 ∧
      (∀ v, (main_pencil s x 0 0 Z *ᵥ w) v = (∑ j, if pos j = v then c' j else 0) + e' v) ∧
      ∑ j, ‖c' j‖ ≤ ∑ z, |c z| ∧ (∀ v, ‖w v‖ ≤ H) ∧ vlen e' ≤ Real.sqrt (∑ z, e z ^ 2) := by
  have hn : coreSide s.M = 2 * s.rc + 1 := by rw [hrc]; rfl
  obtain ⟨hinj, hran, h0⟩ := incMain_core (P := P) hn hr
  have hoff : ∀ (F : Site (coreSide s.M) → ℝ) (v), v ∉ Set.range (coreSite P : Site _ → _) →
      Function.extend (coreSite P) F 0 v = 0 := fun F v hv =>
    Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hv ⟨a, ha⟩
  refine ⟨fun v => ((Function.extend (coreSite P) f 0 v : ℝ) : ℂ),
    fun v => ((Function.extend (coreSite P) e 0 v : ℝ) : ℂ),
    fun j => ((Function.extend (coreSite P) c 0 (pos j) : ℝ) : ℂ), ?_, fun v => ?_, ?_, fun v => ?_,
    ?_⟩
  · beta_reduce
    rw [← h0, hinj.extend_apply, hf0, Complex.ofReal_one]
  · rw [incMain_column hr hrc hM hu h x hf hF v]
    have h1 : (∑ j, if pos j = v then ((Function.extend (coreSite P) c 0 (pos j) : ℝ) : ℂ) else 0) =
        ((Function.extend (coreSite P) c 0 v : ℝ) : ℂ) := by
      by_cases hv : v ∈ Set.range pos
      · obtain ⟨j, rfl⟩ := hv
        rw [Finset.sum_eq_single j]
        · rw [ite_eq_left rfl]
        · intro i _ hi
          rw [ite_eq_right fun e => hi (hpos e)]
        · simp
      · rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun e => hv ⟨j, e⟩]
        by_cases hv' : v ∈ Set.range (coreSite P : Site (coreSide s.M) → _)
        · obtain ⟨z, rfl⟩ := hv'
          rw [hinj.extend_apply, hc z hv, Complex.ofReal_zero]
        · rw [hoff c v hv', Complex.ofReal_zero]
    rw [h1, ← Complex.ofReal_add]
    congr 1
    by_cases hv' : v ∈ Set.range (coreSite P : Site (coreSide s.M) → _)
    · obtain ⟨z, rfl⟩ := hv'
      rw [hinj.extend_apply, hinj.extend_apply, hinj.extend_apply]
    · rw [hoff _ v hv', hoff c v hv', hoff e v hv', add_zero]
  · have h2 : ∑ z, |c z| = ∑ v, |Function.extend (coreSite P) c 0 v| :=
      Fintype.sum_of_injective _ hinj _ _ (fun v hv => by rw [hoff c v hv, abs_zero])
        fun z => by rw [hinj.extend_apply]
    rw [h2]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    classical
    rw [← Finset.sum_image (s := Finset.univ) (g := pos)
      (f := fun v => |Function.extend (coreSite P) c 0 v|) fun a _ b _ h => hpos h]
    exact Finset.sum_le_univ_sum_of_nonneg fun v => abs_nonneg _
  · rw [Complex.norm_real, Real.norm_eq_abs]
    by_cases hv' : v ∈ Set.range (coreSite P : Site (coreSide s.M) → _)
    · obtain ⟨z, rfl⟩ := hv'
      rw [hinj.extend_apply]
      exact hfH z
    · rw [hoff f v hv', abs_zero]
      exact hH
  · refine Real.sqrt_le_sqrt (le_of_eq ?_)
    refine (Fintype.sum_of_injective _ hinj _ _ (fun v hv => ?_) fun z => ?_).symm
    · beta_reduce
      rw [hoff e v hv]
      simp
    · beta_reduce
      rw [hinj.extend_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end Core

/-! ### Small responses at small old shifts -/

section Small

open Chart Packet Matrix Incident

variable {P : ℕ} [NeZero P]

/-- Almost every point of the cube has coordinates in `[-1, 1]`. -/
private theorem incMain_ae_cube (J : Type) [Fintype J] : ∀ᵐ θ ∂cubeLaw J, ∀ j, |θ j| ≤ 1 := by
  have hp : IsProbabilityMeasure jitter := ⟨by
    rw [jitter, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
    norm_num
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩
  have h1 : ∀ᵐ t ∂jitter, |t| ≤ 1 := by
    rw [jitter]
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact abs_le.2 ht
  rw [ae_all_iff]
  intro j
  exact (measurePreserving_eval (fun _ : J => jitter) j).quasiMeasurePreserving.ae h1

/-- (47.6) [eq:P56] at a field with a column relation and at a small old shift: the exceptional set
is where the inverse is not bounded by `L`. -/
private theorem incMain_small {Ci : ℝ} (hCi : ∀ (V ι : Type) [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (A : Matrix V V ℂ) (o : V) (k : V → ℂ) (a : ℝ) (pos : ι → V)
    (δ B₁ H₁ η₁ q₀ : ℝ) (z₀ : ℂ) (R : (ι → ℝ) → ι → ℂ), IsPassive A o k a →
    Function.Injective pos → 0 < δ → 4 ≤ B₁ → 1 ≤ H₁ → 0 < η₁ → η₁ < 1 / 2 → 0 < q₀ →
    q₀ ≤ (Ci * Fintype.card ι * B₁ * H₁ / η₁) ^ (-Ci) →
    ∫ θ in {θ | ‖pinResp A pos o δ θ‖ ≤ q₀}, ‖pinT A pos o k a δ θ‖ ^ 2 ∂cubeLaw ι ≤
      η₁ * ∫ θ, ‖pinT A pos o k a δ θ‖ ^ 2 ∂cubeLaw ι + Real.exp (-B₁) +
        (cubeLaw ι).real {θ | ¬ PinData A pos o δ H₁ q₀ z₀ (R θ) θ})
    {s : TileScale} {Z : Matrix (Fin (P * 1) × Fin (P * 1)) (Fin (P * 1) × Fin (P * 1)) ℂ}
    {g : Fin (P * 1) × Fin (P * 1) → ℂ} (h : IsExterior s Z g) (x : TileField (P * 1))
    {J : Type} [Fintype J] [Nonempty J] {pos : J → Fin (P * 1) × Fin (P * 1)}
    (hpos : Function.Injective pos) {δ y a H L B₁ η₁ q₀ : ℝ} (hδ : 0 < δ) (hy : |y| ≤ δ)
    (ha : 0 ≤ a) (haδ : a ≤ δ) (hH : 0 ≤ H) (hB : 4 ≤ B₁) (hη : 0 < η₁)
    (hη' : η₁ < 1 / 2) (hq : 0 < q₀) (hq' : q₀ ≤ 1 / 8)
    (hq₀ : q₀ ≤ (Ci * Fintype.card J * B₁ * (2 + H + Fintype.card J * H) / η₁) ^ (-Ci))
    {w e : Fin (P * 1) × Fin (P * 1) → ℂ} {c : J → ℂ} (hw : w (tileCtr P 1) = 1)
    (hrel : ∀ v, (main_pencil s x 0 0 Z *ᵥ w) v = (∑ j, if pos j = v then c j else 0) + e v)
    (hc : ∑ j, ‖c j‖ ≤ δ) (hwH : ∀ v, ‖w v‖ ≤ H) (he : L * vlen e ≤ 1 / 4) :
    ∫ θ in {θ | ‖pinResp (main_pencil s x y a Z) pos (tileCtr P 1) δ θ‖ ≤ q₀},
        ‖pinT (main_pencil s x y a Z) pos (tileCtr P 1) g a δ θ‖ ^ 2 ∂cubeLaw J ≤
      η₁ * ∫ θ, ‖pinT (main_pencil s x y a Z) pos (tileCtr P 1) g a δ θ‖ ^ 2 ∂cubeLaw J +
        Real.exp (-B₁) + (cubeLaw J).real {θ |
          ¬ (IsUnit (pinned (main_pencil s x y a Z) pos δ θ).det ∧
            OpLe (pinned (main_pencil s x y a Z) pos δ θ)⁻¹ L)} := by
  classical
  have hP := incMain_passive h x y ha
  set A := main_pencil s x y a Z with hA
  set z₀ : ℂ := ((y : ℂ) - Complex.I * a) / δ with hz₀
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  have hrel' : ∀ v, (A *ᵥ w) v = (∑ j, if pos j = v then c j else 0) + e v +
      if v = tileCtr P 1 then (δ : ℂ) * z₀ else 0 := by
    intro v
    have h1 : A = main_pencil s x 0 0 Z +
        Matrix.single (tileCtr P 1) (tileCtr P 1) ((y : ℂ) - Complex.I * a) := by
      ext i j
      simp only [hA, main_pencil, Matrix.add_apply, single_apply]
      split_ifs
      · push_cast
        ring
      · ring
    rw [h1, add_mulVec, Pi.add_apply, hrel v]
    congr 1
    by_cases hv : v = tileCtr P 1
    · rw [ite_eq_left hv, hv, hz₀, mul_div_cancel₀ _ hδc]
      simp [Matrix.mulVec, dotProduct, single_apply, hw]
    · have hv' : ¬ (tileCtr P 1 = v) := fun e => hv e.symm
      rw [ite_eq_right hv]
      simp [Matrix.mulVec, dotProduct, hv']
  have hz : ‖z₀‖ ≤ 2 := by
    rw [hz₀, norm_div, Complex.norm_of_nonneg hδ.le, div_le_iff₀ hδ]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_of_nonneg ha,
      Real.norm_eq_abs]
    linarith
  have hH1 : 1 ≤ 2 + H + Fintype.card J * H := by
    have : 0 ≤ (Fintype.card J : ℝ) * H := by positivity
    linarith
  refine (hCi _ J A (tileCtr P 1) g a pos δ B₁ (2 + H + Fintype.card J * H) η₁ q₀ z₀
    (fun θ j => c j / δ + θ j * w (pos j)) hP hpos hδ hB hH1 hη hη' hq hq₀).trans ?_
  refine add_le_add le_rfl ?_
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [incMain_ae_cube J] with θ hθ hbad hgood
  refine hbad (pinData_of_relations hP.symm hpos hδ hq' hw hrel' hc hH (fun j => hwH _) hz hθ
    hgood.1 ?_)
  have hev : ∀ v, ‖(pinG A pos δ θ *ᵥ e) v‖ ≤ 1 / 4 := fun v =>
    (incMain_entry_le _ v).trans ((hgood.2 e).trans he)
  exact ⟨hev _, fun j => hev _⟩

end Small

/-! ### Exceptional sets in the average -/

section Average

open Set

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X} {ρ : Measure Θ}
  {ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]

/-- A measurable function with values in `[0, B]` is integrable. -/
private theorem incMain_int {Y : Type*} [MeasurableSpace Y] {π : Measure Y} [IsFiniteMeasure π]
    {f : Y → ℝ} (hf : Measurable f) {B : ℝ} (h : ∀ p, 0 ≤ f p ∧ f p ≤ B) : Integrable f π :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (h p).1]; exact (h p).2)

/-- The average of a sum with a constant. -/
private theorem incMain_sum {Y : Type*} [MeasurableSpace Y] {π : Measure Y}
    [IsProbabilityMeasure π] {f₁ f₂ f₃ : Y → ℝ} (h₁ : Integrable f₁ π) (h₂ : Integrable f₂ π)
    (h₃ : Integrable f₃ π) (η b : ℝ) : Integrable (fun y => η * f₁ y + b + f₂ y + f₃ y) π ∧
      ∫ y, (η * f₁ y + b + f₂ y + f₃ y) ∂π =
        η * ∫ y, f₁ y ∂π + b + ∫ y, f₂ y ∂π + ∫ y, f₃ y ∂π := by
  have i1 : Integrable (fun y => η * f₁ y) π := h₁.const_mul η
  have i2 : Integrable (fun y => η * f₁ y + b) π := i1.add (integrable_const b)
  have i3 : Integrable (fun y => η * f₁ y + b + f₂ y) π := i2.add h₂
  refine ⟨i3.add h₃, ?_⟩
  rw [integral_add i3 h₃, integral_add i2 h₂, integral_add i1 (integrable_const b),
    integral_const_mul, integral_const, probReal_univ, one_smul]

/-- The average of the amplitude on the small responses (§47.4 [sub:incident-4]). `T`, `R` are the
amplitude and the response with ideal pins, `T'`, `R'` those of the law; `K`, `W`, `C` are the
exceptional sets of the pin maps, of the witness and of the bound on the inverse. -/
private theorem incMain_average {T T' R R' : (X × Θ) × ℝ → ℝ} (hT : Measurable T)
    (hT' : Measurable T') (hR : Measurable R) (hR' : Measurable R')
    (h01 : ∀ p, 0 ≤ T p ∧ T p ≤ 1) (h01' : ∀ p, 0 ≤ T' p ∧ T' p ≤ 1) {K : Set (X × Θ)} {W : Set X}
    {C : Set ((X × Θ) × ℝ)} (hC : MeasurableSet C) {b η δ Q : ℝ} (hb : 0 ≤ b) (hη : 0 ≤ η)
    (hη' : 6 * η ≤ 1) (hK : (μ.prod ρ) K ≤ ENNReal.ofReal b) (hW : μ W ≤ ENNReal.ofReal b)
    (hCb : ∀ θ y, μ {w | ((w, θ), y) ∈ C} ≤ ENNReal.ofReal b)
    (h1 : ∀ w ∉ W, ∀ y, |y| ≤ δ → ∫ θ in {θ | R ((w, θ), y) ≤ 2 * Q}, T ((w, θ), y) ∂ρ ≤
      η * ∫ θ, T ((w, θ), y) ∂ρ + b + ρ.real {θ | ((w, θ), y) ∈ C})
    (h2 : ∀ v, ∫ y in {y | δ < |y| ∧ R (v, y) ≤ 2 * Q}, T (v, y) ∂ν ≤ η * ∫ y, T (v, y) ∂ν)
    (h3 : ∀ v y, v ∉ K → (v, y) ∉ C → |T' (v, y) - T (v, y)| ≤ b ∧
      (R' (v, y) ≤ Q → R (v, y) ≤ 2 * Q)) :
    ∫ v, ∫ y, (if R' (v, y) ≤ Q then T' (v, y) else 0) ∂ν ∂μ.prod ρ ≤
      2 * η * ∫ v, ∫ y, T' (v, y) ∂ν ∂μ.prod ρ + 7 * b := by
  classical
  set π := (μ.prod ρ).prod ν with hPi
  set K₁ := toMeasurable (μ.prod ρ) K with hK₁
  set W₁ := toMeasurable μ W with hW₁
  have mK : MeasurableSet K₁ := measurableSet_toMeasurable _ _
  have mW : MeasurableSet W₁ := measurableSet_toMeasurable _ _
  have hK' : (μ.prod ρ) K₁ ≤ ENNReal.ofReal b := by rwa [hK₁, measure_toMeasurable]
  have hW' : μ W₁ ≤ ENNReal.ofReal b := by rwa [hW₁, measure_toMeasurable]
  -- the indicators of the exceptional sets
  set k : (X × Θ) × ℝ → ℝ := (Prod.fst ⁻¹' K₁).indicator 1 with hk
  set w : (X × Θ) × ℝ → ℝ := ((fun p => p.1.1) ⁻¹' W₁).indicator 1 with hw
  set c : (X × Θ) × ℝ → ℝ := C.indicator 1 with hc
  have mk' : MeasurableSet (Prod.fst ⁻¹' K₁ : Set ((X × Θ) × ℝ)) := measurable_fst mK
  have mw' : MeasurableSet ((fun p => p.1.1) ⁻¹' W₁ : Set ((X × Θ) × ℝ)) :=
    (measurable_fst.comp measurable_fst) mW
  have ind01 : ∀ (S : Set ((X × Θ) × ℝ)) p, 0 ≤ S.indicator (1 : (X × Θ) × ℝ → ℝ) p ∧
      S.indicator (1 : (X × Θ) × ℝ → ℝ) p ≤ 1 := fun S p => by
    by_cases h : p ∈ S <;> simp [h]
  have mk : Measurable k := measurable_one.indicator mk'
  have mw : Measurable w := measurable_one.indicator mw'
  have mc : Measurable c := measurable_one.indicator hC
  have ik : Integrable k π := incMain_int mk (ind01 _)
  have iw : Integrable w π := incMain_int mw (ind01 _)
  have ic : Integrable c π := incMain_int mc (ind01 _)
  have iT : Integrable T π := incMain_int hT h01
  have iT' : Integrable T' π := incMain_int hT' h01'
  have toR : ∀ {S : Set ((X × Θ) × ℝ)}, π S ≤ ENNReal.ofReal b → π.real S ≤ b := fun h =>
    ENNReal.toReal_le_of_le_ofReal hb h
  have Ik : ∫ p, k p ∂π ≤ b := by
    rw [hk, integral_indicator_one mk']
    refine toR ?_
    rw [hPi, (measurePreserving_fst (μ := μ.prod ρ) (ν := ν)).measure_preimage mK.nullMeasurableSet]
    exact hK'
  have Iw : ∫ p, w p ∂π ≤ b := by
    rw [hw, integral_indicator_one mw']
    refine toR ?_
    have := ((measurePreserving_fst (μ := μ) (ν := ρ)).comp
      (measurePreserving_fst (μ := μ.prod ρ) (ν := ν))).measure_preimage mW.nullMeasurableSet
    rw [hPi]
    exact this.trans_le hW'
  have Ic : ∫ p, c p ∂π ≤ b := by
    rw [hc, integral_indicator_one hC]
    refine toR ?_
    rw [hPi, Measure.prod_apply_symm hC]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal b) fun y => ?_).trans (by simp)
    rw [Measure.prod_apply_symm (measurable_prodMk_right hC)]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal b) fun θ => ?_).trans (by simp)
    exact hCb θ y
  -- the amplitude on the small responses
  set S : (X × Θ) × ℝ → ℝ := fun p => if R p ≤ 2 * Q then T p else 0 with hS
  set S₁ : (X × Θ) × ℝ → ℝ := fun p => if |p.2| ≤ δ ∧ R p ≤ 2 * Q then T p else 0 with hS₁
  set S₂ : (X × Θ) × ℝ → ℝ := fun p => if δ < |p.2| ∧ R p ≤ 2 * Q then T p else 0 with hS₂
  set S' : (X × Θ) × ℝ → ℝ := fun p => if R' p ≤ Q then T' p else 0 with hS'
  have sR : MeasurableSet {p | R p ≤ 2 * Q} := measurableSet_le hR measurable_const
  have sR' : MeasurableSet {p | R' p ≤ Q} := measurableSet_le hR' measurable_const
  have sy : MeasurableSet {p : (X × Θ) × ℝ | |p.2| ≤ δ} :=
    measurableSet_le measurable_snd.norm measurable_const
  have sy' : MeasurableSet {p : (X × Θ) × ℝ | δ < |p.2|} :=
    measurableSet_lt measurable_const measurable_snd.norm
  have ite01 : ∀ (q : Prop) [Decidable q] (t : ℝ), 0 ≤ t ∧ t ≤ 1 →
      0 ≤ (if q then t else 0) ∧ (if q then t else 0) ≤ 1 := fun q _ t ht => by
    split_ifs
    · exact ht
    · norm_num
  have mS₁ : Measurable S₁ := Measurable.ite (sy.inter sR) hT measurable_const
  have mS₂ : Measurable S₂ := Measurable.ite (sy'.inter sR) hT measurable_const
  have iS₁ : Integrable S₁ π := incMain_int mS₁ fun p => ite01 _ _ (h01 p)
  have iS₂ : Integrable S₂ π := incMain_int mS₂ fun p => ite01 _ _ (h01 p)
  have mS' : Measurable S' := Measurable.ite sR' hT' measurable_const
  have iS' : Integrable S' π := incMain_int mS' fun p => ite01 _ _ (h01' p)
  have J₂ : ∫ p, S₂ p ∂π ≤ η * ∫ p, T p ∂π := by
    rw [hPi, integral_prod _ iS₂, integral_prod _ iT, ← integral_const_mul]
    refine integral_mono iS₂.integral_prod_left (iT.integral_prod_left.const_mul η) fun v => ?_
    refine le_trans (le_of_eq ?_) (h2 v)
    have hm : MeasurableSet {y | δ < |y| ∧ R (v, y) ≤ 2 * Q} :=
      measurable_prodMk_left (sy'.inter sR)
    rw [← integral_indicator hm]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hS₂, Set.indicator_apply, Set.mem_ofPred_eq]
  have J₁ : ∫ p, S₁ p ∂π ≤ η * ∫ p, T p ∂π + 3 * b := by
    set F : (X × Θ) × ℝ → ℝ := fun p => η * T p + b + c p + w p with hF
    have mF : Measurable F := (((hT.const_mul η).add_const b).add mc).add mw
    have bF : ∀ p, 0 ≤ F p ∧ F p ≤ η + b + 1 + 1 := fun p => by
      have h0 := h01 p
      have h4 : 0 ≤ c p ∧ c p ≤ 1 := ind01 C p
      have h5 : 0 ≤ w p ∧ w p ≤ 1 := ind01 _ p
      have h6 : 0 ≤ η * T p := mul_nonneg hη h0.1
      have h7 : η * T p ≤ η * 1 := mul_le_mul_of_nonneg_left h0.2 hη
      constructor <;> simp only [hF] <;> linarith
    have iF : Integrable F π := incMain_int mF bF
    have e1 : ∫ p, F p ∂π = η * ∫ p, T p ∂π + b + ∫ p, c p ∂π + ∫ p, w p ∂π :=
      (incMain_sum iT ic iw η b).2
    have e2 : ∫ p, S₁ p ∂π ≤ ∫ p, F p ∂π := by
      rw [hPi, integral_prod_symm _ iS₁, integral_prod_symm _ iF]
      refine integral_mono iS₁.integral_prod_right iF.integral_prod_right fun y => ?_
      have sl : ∀ {G : (X × Θ) × ℝ → ℝ} {B : ℝ}, Measurable G → (∀ p, 0 ≤ G p ∧ G p ≤ B) →
          Integrable (fun v => G (v, y)) (μ.prod ρ) := fun mG hG =>
        incMain_int (mG.comp measurable_prodMk_right) fun v => hG (v, y)
      have i1 := sl mS₁ fun p => ite01 _ _ (h01 p)
      have i2 := sl mF bF
      beta_reduce
      rw [integral_prod _ i1, integral_prod _ i2]
      refine integral_mono i1.integral_prod_left i2.integral_prod_left fun x => ?_
      beta_reduce
      have sl2 : ∀ {G : (X × Θ) × ℝ → ℝ} {B : ℝ}, Measurable G → (∀ p, 0 ≤ G p ∧ G p ≤ B) →
          Integrable (fun θ => G ((x, θ), y)) ρ := fun mG hG =>
        incMain_int (mG.comp (measurable_prodMk_right.comp measurable_prodMk_left))
          fun θ => hG ((x, θ), y)
      have j1 := sl2 mS₁ fun p => ite01 _ _ (h01 p)
      have j2 := sl2 mF bF
      have jT := sl2 hT h01
      have jc := sl2 mc (ind01 C)
      have jw := sl2 mw (ind01 _)
      by_cases hx : x ∈ W₁
      · calc ∫ θ, S₁ ((x, θ), y) ∂ρ ≤ ∫ _, (1 : ℝ) ∂ρ :=
              integral_mono j1 (integrable_const 1) fun θ => (ite01 _ _ (h01 _)).2
          _ ≤ ∫ θ, F ((x, θ), y) ∂ρ := by
              refine integral_mono (integrable_const 1) j2 fun θ => ?_
              have h5 : w ((x, θ), y) = 1 :=
                Set.indicator_of_mem (s := (fun p : (X × Θ) × ℝ => p.1.1) ⁻¹' W₁) hx _
              have h4 : 0 ≤ c ((x, θ), y) := (ind01 C _).1
              have h6 : 0 ≤ η * T ((x, θ), y) := mul_nonneg hη (h01 _).1
              simp only [hF, h5]
              linarith
      by_cases hy : |y| ≤ δ
      · have hxW : x ∉ W := fun h => hx (subset_toMeasurable _ _ h)
        have h4 := h1 x hxW y hy
        have hm : MeasurableSet {θ | R ((x, θ), y) ≤ 2 * Q} :=
          (measurable_prodMk_right.comp measurable_prodMk_left) sR
        have hmC : MeasurableSet {θ | ((x, θ), y) ∈ C} :=
          (measurable_prodMk_right.comp measurable_prodMk_left) hC
        have e3 : ∫ θ, S₁ ((x, θ), y) ∂ρ =
            ∫ θ in {θ | R ((x, θ), y) ≤ 2 * Q}, T ((x, θ), y) ∂ρ := by
          rw [← integral_indicator hm]
          refine integral_congr_ae (ae_of_all _ fun θ => ?_)
          simp only [hS₁, Set.indicator_apply, Set.mem_ofPred_eq, hy, true_and]
        have e4 : ∫ θ, c ((x, θ), y) ∂ρ = ρ.real {θ | ((x, θ), y) ∈ C} := by
          rw [← integral_indicator_one hmC]
          rfl
        have e5 : ∫ θ, F ((x, θ), y) ∂ρ = η * ∫ θ, T ((x, θ), y) ∂ρ + b +
            ∫ θ, c ((x, θ), y) ∂ρ + ∫ θ, w ((x, θ), y) ∂ρ := (incMain_sum jT jc jw η b).2
        have e6 : 0 ≤ ∫ θ, w ((x, θ), y) ∂ρ := integral_nonneg fun θ => (ind01 _ _).1
        rw [e3, e5, e4]
        linarith
      · refine integral_mono j1 j2 fun θ => ?_
        have h5 : S₁ ((x, θ), y) = 0 := ite_eq_right fun h => hy h.1
        beta_reduce
        rw [h5]
        exact (bF _).1
    linarith
  have hsum : ∫ p, S p ∂π = ∫ p, S₁ p ∂π + ∫ p, S₂ p ∂π := by
    rw [← integral_add iS₁ iS₂]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [hS, hS₁, hS₂]
    by_cases h : |p.2| ≤ δ
    · simp [h, not_lt.2 h]
    · simp [h, not_le.1 h]
  have iS : Integrable S π := incMain_int (Measurable.ite sR hT measurable_const)
    fun p => ite01 _ _ (h01 p)
  have ind1 : ∀ p : (X × Θ) × ℝ, p.1 ∈ K₁ ∨ p ∈ C → 1 ≤ k p + c p := by
    intro p hp
    have a1 := ind01 (Prod.fst ⁻¹' K₁) p
    have a2 := ind01 C p
    rcases hp with hp | hp
    · have : k p = 1 := Set.indicator_of_mem (s := (Prod.fst ⁻¹' K₁ : Set ((X × Θ) × ℝ))) hp _
      linarith [a2.1]
    · have : c p = 1 := Set.indicator_of_mem hp _
      linarith [a1.1]
  have hkc : ∀ p, 0 ≤ k p + c p := fun p => add_nonneg (ind01 _ p).1 (ind01 _ p).1
  have hgood : ∀ p : (X × Θ) × ℝ, ¬ (p.1 ∈ K₁ ∨ p ∈ C) → |T' p - T p| ≤ b ∧
      (R' p ≤ Q → R p ≤ 2 * Q) := fun p hp =>
    h3 p.1 p.2 (fun h => hp (Or.inl (subset_toMeasurable _ _ h))) fun h => hp (Or.inr h)
  have M₁ : ∫ p, S' p ∂π ≤ ∫ p, S p ∂π + b + ∫ p, k p ∂π + ∫ p, c p ∂π := by
    obtain ⟨i1, i2⟩ := incMain_sum iS ik ic 1 b
    rw [one_mul] at i2
    rw [← i2]
    refine integral_mono iS' i1 fun p => ?_
    beta_reduce
    rw [one_mul]
    have s0 := ite01 (R p ≤ 2 * Q) _ (h01 p)
    have s1 := ite01 (R' p ≤ Q) _ (h01' p)
    by_cases hp : p.1 ∈ K₁ ∨ p ∈ C
    · linarith [ind1 p hp, s0.1, s1.2]
    · obtain ⟨g1, g2⟩ := hgood p hp
      have h0 := hkc p
      by_cases hq : R' p ≤ Q
      · have a1 : S' p = T' p := ite_eq_left hq
        have a2 : S p = T p := ite_eq_left (g2 hq)
        rw [a1, a2]
        linarith [(abs_le.1 g1).2]
      · have a1 : S' p = 0 := ite_eq_right hq
        rw [a1]
        linarith [s0.1]
  have M₂ : ∫ p, T p ∂π ≤ ∫ p, T' p ∂π + b + ∫ p, k p ∂π + ∫ p, c p ∂π := by
    obtain ⟨i1, i2⟩ := incMain_sum iT' ik ic 1 b
    rw [one_mul] at i2
    rw [← i2]
    refine integral_mono iT i1 fun p => ?_
    beta_reduce
    rw [one_mul]
    by_cases hp : p.1 ∈ K₁ ∨ p ∈ C
    · linarith [ind1 p hp, (h01 p).2, (h01' p).1]
    · linarith [hkc p, (abs_le.1 (hgood p hp).1).1]
  have f1 : ∫ v, ∫ y, (if R' (v, y) ≤ Q then T' (v, y) else 0) ∂ν ∂μ.prod ρ = ∫ p, S' p ∂π :=
    (integral_prod _ iS').symm
  have f2 : ∫ v, ∫ y, T' (v, y) ∂ν ∂μ.prod ρ = ∫ p, T' p ∂π := (integral_prod _ iT').symm
  rw [f1, f2]
  have f3 : ∫ p, T p ∂π ≤ ∫ p, T' p ∂π + 3 * b := by linarith
  have f4 : η * ∫ p, T p ∂π ≤ η * (∫ p, T' p ∂π + 3 * b) := mul_le_mul_of_nonneg_left f3 hη
  have f5 : 6 * η * b ≤ 1 * b := mul_le_mul_of_nonneg_right hη' hb
  linarith

end Average

/-! ### The witness event -/

section Witness

open Chart Packet Matrix Incident

/-- There is a pin: the cells cover the core, and in the literal regime the centre is a pin. -/
private theorem incMain_nonempty {P : ℕ} [NeZero P] {s : TileScale} {D' a' c C₁ Cn W : ℝ}
    {p : PinTile P 1} (h : IsPinned s D' a' c C₁ Cn W p) : Nonempty p.J := by
  rcases h.net with h1 | ⟨-, -, -, B, a, m₁, m₂, S, h2, -, -, -, h3, -⟩
  · have h2 : tileCtr P 1 ∈ tileSquare P 1 s.rc := by simp [tileSquare]
    rw [← h1] at h2
    exact ⟨h2.choose⟩
  · obtain ⟨i, -⟩ := h2 0
    obtain ⟨z, ⟨-, hz⟩, -⟩ := h3 i
    exact ⟨hz.choose⟩

/-- (47.3) [eq:P53] in both regimes: a field with the witness of (45.2) [eq:P42] has a column
relation with coefficients at the pins. -/
private theorem incMain_exists : ∃ d₀ c₀ : ℝ, 0 < d₀ ∧ d₀ ≤ 1 ∧ 0 < c₀ ∧ ∀ Cn : ℝ, ∃ C' u₀ : ℝ,
    0 < C' ∧ ∀ (s : TileScale) (P : ℕ) [NeZero P], s.rc = ⌈8 * Real.sqrt s.M⌉₊ →
    s.v = edgeU s.M s.E → 1 ≤ s.M → 4 - d₀ ≤ s.E → s.E ≤ 4 → u₀ ≤ s.v →
    ∀ (D' a' c C₁ W : ℝ) (p : PinTile P 1), IsPinned s D' a' c C₁ Cn W p →
    Real.exp (-(c * s.v ^ (0.005 : ℝ))) ≤ s.v ^ (-C') →
    ∀ (Z : Matrix (Fin (P * 1) × Fin (P * 1)) (Fin (P * 1) × Fin (P * 1)) ℂ)
      (g : Fin (P * 1) × Fin (P * 1) → ℂ), IsExterior s Z g →
    ∀ (x : TileField (P * 1)) (ψ : Site (coreSide s.M) → ℝ),
      FormOK (1 / 2) (s.v ^ 6) s.M (4 - s.E)
        (fun z : Site (coreSide s.M) => x (coreSite P z)) →
      IsDualWitness (Real.exp (-(c * s.v ^ (0.005 : ℝ)))) s.M (4 - s.E)
        (fun z : Site (coreSide s.M) => x (coreSite P z)) ψ →
    ∃ (w e : Fin (P * 1) × Fin (P * 1) → ℂ) (c' : p.J → ℂ), w (tileCtr P 1) = 1 ∧
      (∀ v, (main_pencil s x 0 0 Z *ᵥ w) v = (∑ j, if p.pos j = v then c' j else 0) + e v) ∧
      ∑ j, ‖c' j‖ ≤ s.v ^ C' * Real.exp (-(c * s.v ^ (0.005 : ℝ))) ∧
      (∀ v, ‖w v‖ ≤ s.v ^ C') ∧ vlen e ≤ C' * Real.sqrt s.M *
        Real.exp (-(c₀ * s.v ^ (19.5 : ℝ))) * Real.exp (-(c * s.v ^ (0.005 : ℝ))) := by
  obtain ⟨d₁, c₀, hd₁, hc₀, HF⟩ := column_fine (4 * Real.pi) (by positivity)
  obtain ⟨d₂, hd₂, HL⟩ := column_literal
  refine ⟨min (min d₁ d₂) 1, c₀, lt_min (lt_min hd₁ hd₂) one_pos, min_le_right _ _, hc₀,
    fun Cn => ?_⟩
  obtain ⟨CF, uF, hCF, HF⟩ := HF Cn
  obtain ⟨CL, uL, hCL, HL⟩ := HL Cn
  refine ⟨max CF CL, max (max uF uL) 1, lt_max_of_lt_left hCF, ?_⟩
  intro s P _ hrc hv hM hE hE4 hu D' a' c C₁ W p hp hε Z g hZ x ψ hform hψ
  classical
  set ε := Real.exp (-(c * s.v ^ (0.005 : ℝ))) with hεdef
  have hε0 : 0 < ε := Real.exp_pos _
  have hv1 : 1 ≤ s.v := (le_max_right _ _).trans hu
  have hv0 : 0 < s.v := by linarith
  have huF : uF ≤ s.v := (le_max_left _ _).trans ((le_max_left _ _).trans hu)
  have huL : uL ≤ s.v := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
  have e4 : edgeU s.M (4 - (4 - s.E)) = s.v := by rw [sub_sub_cancel, hv]
  have hd0 : 0 ≤ 4 - s.E := by linarith
  have hd1 : 4 - s.E ≤ d₁ := by
    linarith [min_le_left (min d₁ d₂) 1, min_le_left d₁ d₂]
  have hd2 : 4 - s.E ≤ d₂ := by
    linarith [min_le_left (min d₁ d₂) 1, min_le_right d₁ d₂]
  have hE0 : 0 ≤ s.E := by linarith [min_le_right (min d₁ d₂) 1]
  have hroom := hp.tile.room
  have hM0 : 0 < s.M := by linarith
  have hsM : 0 < Real.sqrt s.M := Real.sqrt_pos.2 hM0
  have hpow : ∀ {C : ℝ}, C ≤ max CF CL → s.v ^ C ≤ s.v ^ max CF CL := fun h =>
    Real.rpow_le_rpow_of_exponent_le hv1 h
  have hn : coreSide s.M = 2 * s.rc + 1 := by rw [hrc]; rfl
  obtain ⟨hinj, hran, h0⟩ := incMain_core (P := P) hn hroom
  rcases hp.net with hnet | ⟨ho, hnet⟩
  · -- every core site is a pin
    have hcard : s.M ≤ s.v ^ Cn := by
      have h1 : Fintype.card (Site (coreSide s.M)) ≤ Fintype.card p.J := by
        have hf : ∀ z : Site (coreSide s.M), ∃ j, p.pos j = coreSite P z := fun z => by
          have : coreSite P z ∈ tileSquare P 1 s.rc := hran ▸ ⟨z, rfl⟩
          rw [← hnet] at this
          exact this
        choose F hF using hf
        exact Fintype.card_le_of_injective F fun a b hab => hinj (by rw [← hF a, ← hF b, hab])
      have h2 : (coreSide s.M : ℝ) ^ 2 ≤ Fintype.card p.J := by
        rw [Fintype.card_prod, ZMod.card, ← sq] at h1
        exact_mod_cast h1
      have h3 : Real.sqrt s.M ≤ coreSide s.M := by
        have := Nat.le_ceil (8 * Real.sqrt s.M)
        rw [coreSide]
        push_cast
        linarith
      calc s.M = Real.sqrt s.M ^ 2 := (Real.sq_sqrt hM0.le).symm
        _ ≤ (coreSide s.M : ℝ) ^ 2 := pow_le_pow_left₀ hsM.le h3 2
        _ ≤ _ := h2.trans hp.card_le
    have HL := HL s.M (4 - s.E) ε hM hd0 hd2
    simp only [e4] at HL
    obtain ⟨b1, b2⟩ := HL huL hcard hε0.le _ ψ hψ
    have hsupp : SuppIn (innerSq s.M (4 - s.E) 0) ψ := fun z hz => hψ.1 z fun h => hz
      ⟨by linarith [h.1], by linarith [h.2]⟩
    obtain ⟨w, e, c', r1, r2, r3, r4, r5⟩ := incMain_relation (H := s.v ^ CL)
      (c := fun z => -(packH s.M (4 - s.E) ^ 2 *
        packOp s.M (4 - s.E) (fun z => x (coreSite P z)) ψ z)) (e := fun _ => 0)
      hroom hrc hM (hv ▸ hv0) hZ x hp.pos_inj (Real.rpow_nonneg hv0.le _) hsupp hψ.2.1 b1
      (fun z hz => absurd (hnet ▸ hran ▸ ⟨z, rfl⟩) hz) fun z => (add_zero _).symm
    refine ⟨w, e, c', r1, r2, r3.trans ?_, fun v => (r4 v).trans (hpow (le_max_right _ _)),
      r5.trans ?_⟩
    · simp only [abs_neg]
      exact b2.trans (mul_le_mul_of_nonneg_right (hpow (le_max_right _ _)) hε0.le)
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
        Real.sqrt_zero]
      have : 0 ≤ max CF CL := hCF.le.trans (le_max_left _ _)
      positivity
  · -- one pin in each cell
    set Q : Finset (Site (coreSide s.M)) :=
      Finset.univ.filter fun z => coreSite P z ∈ Set.range p.pos with hQ
    have hQs : {z : Site (coreSide s.M) | coreSite P z ∈ Set.range p.pos} = {z | z ∈ Q} := by
      ext z
      simp [hQ]
    have hQc : (Q.card : ℝ) ≤ s.v ^ Cn := by
      refine le_trans ?_ hp.card_le
      have h1 : Q.card ≤ Fintype.card p.J := by
        have hf : ∀ z : Q, ∃ j, p.pos j = coreSite P z.val := fun z =>
          (Finset.mem_filter.1 z.property).2
        choose F hF using hf
        rw [← Fintype.card_coe]
        exact Fintype.card_le_of_injective F fun a b hab =>
          Subtype.ext (hinj (by rw [← hF a, ← hF b, hab]))
      exact_mod_cast h1
    have hQ0 : (0 : Site (coreSide s.M)) ∉ Q := fun h => ho (h0 ▸ (Finset.mem_filter.1 h).2)
    have hlog : Real.log s.M ≤ 4 * Real.pi * s.v := by
      have hpi := Real.pi_pos
      have h1 : 0 ≤ s.M * (4 - s.E) := mul_nonneg hM0.le hd0
      have h2 : 4 * Real.pi * (Real.log s.M / (4 * Real.pi)) = Real.log s.M := by field_simp
      rw [hv, edgeU, abs_of_nonneg hE0, mul_add, h2]
      have : 0 ≤ 4 * Real.pi * (s.M * (4 - s.E)) := by positivity
      linarith
    have hmesh : packH s.M (4 - s.E) ≤ s.v ^ (-20 : ℝ) := by
      have h1 := hnet.1
      rw [e4] at h1
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num))
    have hnet' := hnet.isPinNet
    rw [hQs] at hnet'
    have HF := HF s.M (4 - s.E) ε hM (by rwa [abs_of_nonneg hd0])
    simp only [e4] at HF
    have hεF : ε ≤ s.v ^ (-CF) := hε.trans
      (Real.rpow_le_rpow_of_exponent_le hv1 (neg_le_neg (le_max_left _ _)))
    obtain ⟨w₀, c₁, e₁, b1, b2, b3, b4, b5, b6, -, -, b9⟩ :=
      HF huF hlog hε0 hεF Q hQc hQ0 hmesh hnet' _ ψ hform hψ
    obtain ⟨w, e, c', r1, r2, r3, r4, r5⟩ := incMain_relation (H := s.v ^ CF)
      hroom hrc hM (hv ▸ hv0) hZ x hp.pos_inj (Real.rpow_nonneg hv0.le _) b2 b1 b3
      (fun z hz => b5 z fun h => hz (Finset.mem_filter.1 h).2) b4
    refine ⟨w, e, c', r1, r2, r3.trans (b6.trans
      (mul_le_mul_of_nonneg_right (hpow (le_max_left _ _)) hε0.le)),
      fun v => (r4 v).trans (hpow (le_max_left _ _)), r5.trans (b9.trans ?_)⟩
    have hh : (packH s.M (4 - s.E))⁻¹ ≤ Real.sqrt s.M := by
      rw [packH, e4, ← Real.sqrt_inv, inv_div]
      exact Real.sqrt_le_sqrt (div_le_self hM0.le hv1)
    have hh0 : 0 ≤ (packH s.M (4 - s.E))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    have hC : CF ≤ max CF CL := le_max_left _ _
    have hC0 : 0 ≤ max CF CL := hCF.le.trans hC
    gcongr

end Witness

/-! ### The thresholds -/

section Numbers

open Filter Topology

/-- A power is eventually large. -/
private theorem incMain_ev_pow (K : ℝ) {p : ℝ} (hp : 0 < p) : ∀ᶠ u : ℝ in atTop, K ≤ u ^ p :=
  (tendsto_rpow_atTop hp).eventually_ge_atTop K

/-- The exponential is eventually large. -/
private theorem incMain_ev_exp (K : ℝ) : ∀ᶠ u : ℝ in atTop, K ≤ Real.exp u :=
  Real.tendsto_exp_atTop.eventually_ge_atTop K

/-- A stretched exponential beats every power. -/
private theorem incMain_ev_beat (K p : ℝ) {k q : ℝ} (hk : 0 < k) (hq : 0 < q) :
    ∀ᶠ u : ℝ in atTop, K * (u ^ p * Real.exp (-(k * u ^ q))) ≤ 1 := by
  have h1 : Tendsto (fun u : ℝ => (u ^ q) ^ (p / q) * Real.exp (-k * u ^ q)) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p / q) k hk).comp (tendsto_rpow_atTop hq)
  have h2 := h1.const_mul K
  rw [mul_zero] at h2
  filter_upwards [h2.eventually_le_const one_pos, eventually_ge_atTop 0] with u hu hu0
  rwa [← Real.rpow_mul hu0, mul_div_cancel₀ _ hq.ne', neg_mul] at hu

/-- The exponential rows: the bound on the inverse for `L = e^{D₁u}`, the accuracy of the pins, the
residual of the column relation and the additive error, with `D₂ = D + 3`, `D₁ = D₂ + 28`. -/
private theorem incMain_rows_exp {D : ℝ} (hD : 0 < D) (C' Cd : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∀ᶠ u : ℝ in atTop,
      (∀ y P : ℝ, 0 ≤ y → y ≤ Real.exp (2 * Real.pi * u) → 0 ≤ P → P ≤ 102 * y →
        Real.exp (u ^ (0.85 : ℝ)) * (6 * (Real.exp ((D + 31) * u))⁻¹ * y * P ^ 3) ≤
          Real.exp (-((D + 3) * u))) ∧
      (∀ a' : ℝ, 3 * D + 67 ≤ a' → Real.exp ((D + 31) * u) * Real.exp (-(a' * u)) < 1 / 2 ∧
        2 * Real.exp ((D + 31) * u) ^ 2 * Real.exp (-(a' * u)) ≤ 1 ∧
        8 * (Real.exp ((D + 31) * u) ^ (3 / 2 : ℝ) * Real.exp (-(a' * u))) ≤
          Real.exp (-((D + 3) * u))) ∧
      (∀ y : ℝ, 0 ≤ y → y ≤ Real.exp (2 * Real.pi * u) →
        Real.exp ((D + 31) * u) * (C' * y * Real.exp (-(c₀ * u ^ (19.5 : ℝ)))) ≤ 1 / 4) ∧
      Cd * Real.exp (-((D + 3) * u)) ≤ Real.exp (-(D * u)) := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  filter_upwards [incMain_ev_exp (6 * 102 ^ 3), incMain_ev_exp (4 * |C'|), incMain_ev_exp |Cd|,
    incMain_ev_pow ((D + 39) / c₀) (show (0 : ℝ) < 18.5 by norm_num), eventually_ge_atTop 1]
    with u h1 h2 h3 h4 hu
  have hu0 : 0 < u := by linarith
  have hexp : 0 < Real.exp u := Real.exp_pos u
  refine ⟨fun y P hy hyu hP hPy => ?_, fun a' ha' => ?_, fun y hy hyu => ?_, ?_⟩
  · have e1 : u ^ (0.85 : ℝ) ≤ u := by
      have := Real.rpow_le_rpow_of_exponent_le hu (show (0.85 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    have e2 : y * P ^ 3 ≤ 102 ^ 3 * Real.exp (2 * Real.pi * u) ^ 4 := by
      calc y * P ^ 3 ≤ y * (102 * y) ^ 3 := by gcongr
        _ = 102 ^ 3 * y ^ 4 := by ring
        _ ≤ _ := by gcongr
    calc Real.exp (u ^ (0.85 : ℝ)) * (6 * (Real.exp ((D + 31) * u))⁻¹ * y * P ^ 3)
        = Real.exp (u ^ (0.85 : ℝ)) * (Real.exp ((D + 31) * u))⁻¹ * 6 * (y * P ^ 3) := by ring
      _ ≤ Real.exp u * (Real.exp ((D + 31) * u))⁻¹ * 6 *
          (102 ^ 3 * Real.exp (2 * Real.pi * u) ^ 4) := by gcongr
      _ = 6 * 102 ^ 3 * (Real.exp u * (Real.exp ((D + 31) * u))⁻¹ *
          Real.exp (2 * Real.pi * u) ^ 4) := by ring
      _ ≤ Real.exp u * (Real.exp u * (Real.exp ((D + 31) * u))⁻¹ *
          Real.exp (2 * Real.pi * u) ^ 4) := by gcongr
      _ = Real.exp (u + (u + -((D + 31) * u) + 4 * (2 * Real.pi * u))) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_neg, ← Real.exp_natCast_mul]
          norm_num
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · have e0 : 3 * D * u + 67 * u ≤ a' * u := by nlinarith
    have hDu : 0 < D * u := mul_pos hD hu0
    have h8 : (8 : ℝ) ≤ Real.exp u := le_trans (by norm_num) h1
    have key : ∀ t : ℝ, t ≤ -((D + 3) * u) - u → 8 * Real.exp t ≤ Real.exp (-((D + 3) * u)) := by
      intro t ht
      calc 8 * Real.exp t ≤ Real.exp u * Real.exp t := by gcongr
        _ = Real.exp (u + t) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have hb1 : Real.exp (-((D + 3) * u)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    refine ⟨?_, ?_, ?_⟩
    · rw [← Real.exp_add]
      have := key ((D + 31) * u + -(a' * u)) (by nlinarith)
      linarith
    · rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
      have := key (((2 : ℕ) : ℝ) * ((D + 31) * u) + -(a' * u)) (by push_cast; nlinarith)
      linarith [Real.exp_pos (((2 : ℕ) : ℝ) * ((D + 31) * u) + -(a' * u))]
    · rw [← Real.exp_mul, ← Real.exp_add]
      exact key _ (by nlinarith)
  · have e1 : (D + 39) * u ≤ c₀ * u ^ (19.5 : ℝ) := by
      have e2 : u ^ (19.5 : ℝ) = u ^ (18.5 : ℝ) * u := by
        rw [← Real.rpow_add_one hu0.ne']
        norm_num
      rw [div_le_iff₀ hc₀] at h4
      rw [e2]
      calc (D + 39) * u ≤ (u ^ (18.5 : ℝ) * c₀) * u := by gcongr
        _ = _ := by ring
    calc Real.exp ((D + 31) * u) * (C' * y * Real.exp (-(c₀ * u ^ (19.5 : ℝ))))
        ≤ Real.exp ((D + 31) * u) *
          (|C'| * Real.exp (2 * Real.pi * u) * Real.exp (-((D + 39) * u))) := by
          gcongr
          exact le_abs_self _
      _ = |C'| * Real.exp ((D + 31) * u + 2 * Real.pi * u + -((D + 39) * u)) := by
          rw [Real.exp_add, Real.exp_add]
          ring
      _ ≤ |C'| * Real.exp (-u) := by
          gcongr
          nlinarith
      _ ≤ 1 / 4 := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp]
          linarith
  · calc Cd * Real.exp (-((D + 3) * u)) ≤ Real.exp u * Real.exp (-((D + 3) * u)) := by
          gcongr
          exact (le_abs_self _).trans h3
      _ = Real.exp (u + -((D + 3) * u)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

/-- The rows of the powers: `σ = e^{-u^{0.9}}`, `A = u^{-C₀}`, `δ = u^{-W}`, `Q = u^{604 + C₀}`. -/
private theorem incMain_rows_pow (C₀ W C' Cs Cd : ℝ) {c cd : ℝ} (hc : 0 < c) (hcd : 0 < cd) :
    ∀ᶠ u : ℝ in atTop,
      12 * Real.exp (-(u ^ (9 / 10 : ℝ))) ≤ u ^ (-W) ∧
      4 * Real.exp (-(u ^ (9 / 10 : ℝ))) ≤ u ^ (-C₀) ∧
      Real.exp (-(u ^ (9 / 10 : ℝ))) ≤ cd * u ^ (-C₀) ∧
      Cs * (Real.exp (-(u ^ (9 / 10 : ℝ))) / u ^ (-W) +
        Real.exp (-(u ^ (9 / 10 : ℝ))) * u ^ (-C₀) * (2 * u ^ (604 + C₀)) ^ 2 +
        (u ^ (-W)) ^ 2 * (2 * u ^ (604 + C₀)) ^ 2 *
          (Real.exp (-(u ^ (9 / 10 : ℝ))) / u ^ (-W))) ≤ u ^ (-604 : ℝ) ∧
      u ^ C' * Real.exp (-(c * u ^ (0.005 : ℝ))) ≤ u ^ (-W) ∧
      Real.exp (-(c * u ^ (0.005 : ℝ))) ≤ u ^ (-C') ∧
      Cd * u ^ (-604 : ℝ) ≤ u ^ (-600 : ℝ) := by
  have h9 : (0 : ℝ) < 9 / 10 := by norm_num
  have h5 : (0 : ℝ) < 0.005 := by norm_num
  filter_upwards [incMain_ev_beat 12 W one_pos h9, incMain_ev_beat 4 C₀ one_pos h9,
    incMain_ev_beat cd⁻¹ C₀ one_pos h9, incMain_ev_beat (3 * |Cs|) (W + 604) one_pos h9,
    incMain_ev_beat (12 * |Cs|) (1812 + C₀) one_pos h9,
    incMain_ev_beat (12 * |Cs|) (1812 + 2 * C₀ - W) one_pos h9,
    incMain_ev_beat 1 (C' + W) hc h5, incMain_ev_beat 1 C' hc h5,
    incMain_ev_pow Cd (show (0 : ℝ) < 4 by norm_num), eventually_gt_atTop 0]
    with u h1 h2 h3 h4 h6 h7 h8 h10 h11 hu
  simp only [one_mul] at h1 h2 h3 h4 h6 h7 h8 h10
  set σ := Real.exp (-(u ^ (9 / 10 : ℝ))) with hσ
  have hσ0 : 0 < σ := Real.exp_pos _
  have hp : ∀ p : ℝ, 0 < u ^ p := fun p => Real.rpow_pos_of_pos hu p
  have move : ∀ {t p : ℝ}, t * u ^ p ≤ 1 → t ≤ u ^ (-p) := fun {t p} h => by
    rw [Real.rpow_neg hu.le, ← one_div, le_div_iff₀ (hp p)]
    exact h
  refine ⟨move (by linarith), move (by linarith), ?_, ?_, ?_, move (by linarith), ?_⟩
  · have h := move (t := cd⁻¹ * σ) (p := C₀) (by linarith)
    rwa [inv_mul_le_iff₀ hcd] at h
  · have e1 : σ / u ^ (-W) = σ * u ^ W := by
      rw [Real.rpow_neg hu.le, div_inv_eq_mul]
    have e2 : u ^ (-C₀) * (2 * u ^ (604 + C₀)) ^ 2 = 4 * u ^ (1208 + C₀) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hu.le, mul_left_comm, ← Real.rpow_add hu]
      norm_num
      ring_nf
    have e3 : (u ^ (-W)) ^ 2 * (2 * u ^ (604 + C₀)) ^ 2 * u ^ W =
        4 * u ^ (1208 + 2 * C₀ - W) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hu.le, ← Real.rpow_mul_natCast hu.le,
        show u ^ (-W * ((2 : ℕ) : ℝ)) * (2 ^ 2 * u ^ ((604 + C₀) * ((2 : ℕ) : ℝ))) * u ^ W =
          4 * (u ^ (-W * ((2 : ℕ) : ℝ)) * u ^ ((604 + C₀) * ((2 : ℕ) : ℝ)) * u ^ W) by ring,
        ← Real.rpow_add hu, ← Real.rpow_add hu]
      push_cast
      ring_nf
    have t : ∀ {K p q : ℝ}, q = p + 604 → 3 * K * (u ^ q * σ) ≤ 1 →
        K * (σ * u ^ p) ≤ u ^ (-604 : ℝ) / 3 := by
      intro K p q hq h
      rw [hq, Real.rpow_add hu] at h
      have := move (t := 3 * K * (σ * u ^ p)) (p := 604) (by linarith)
      linarith
    have t1 : |Cs| * (σ * u ^ W) ≤ u ^ (-604 : ℝ) / 3 := t rfl (by linarith)
    have t2 : (4 * |Cs|) * (σ * u ^ (1208 + C₀)) ≤ u ^ (-604 : ℝ) / 3 :=
      t (q := 1812 + C₀) (by ring) (by linarith)
    have t3 : (4 * |Cs|) * (σ * u ^ (1208 + 2 * C₀ - W)) ≤ u ^ (-604 : ℝ) / 3 :=
      t (q := 1812 + 2 * C₀ - W) (by ring) (by linarith)
    rw [e1]
    calc Cs * (σ * u ^ W + σ * u ^ (-C₀) * (2 * u ^ (604 + C₀)) ^ 2 +
          (u ^ (-W)) ^ 2 * (2 * u ^ (604 + C₀)) ^ 2 * (σ * u ^ W))
        = Cs * (σ * u ^ W + σ * (u ^ (-C₀) * (2 * u ^ (604 + C₀)) ^ 2) +
          σ * ((u ^ (-W)) ^ 2 * (2 * u ^ (604 + C₀)) ^ 2 * u ^ W)) := by ring
      _ = Cs * (σ * u ^ W + σ * (4 * u ^ (1208 + C₀)) + σ * (4 * u ^ (1208 + 2 * C₀ - W))) := by
          rw [e2, e3]
      _ ≤ |Cs| * (σ * u ^ W + σ * (4 * u ^ (1208 + C₀)) +
          σ * (4 * u ^ (1208 + 2 * C₀ - W))) := by
          have a1 := hp W
          have a2 := hp (1208 + C₀)
          have a3 := hp (1208 + 2 * C₀ - W)
          gcongr
          exact le_abs_self _
      _ ≤ _ := by linarith
  · refine move ?_
    rw [Real.rpow_add hu] at h8
    linarith
  · have e : u ^ (-600 : ℝ) = u ^ (4 : ℝ) * u ^ (-604 : ℝ) := by
      rw [← Real.rpow_add hu]
      norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right h11 (hp _).le

/-- The row of `q₀`: with `W` above a bound that depends on the other powers, `2δQ` is below the
threshold of (47.6) [eq:P56] for at most `u^{Cn}` pins. -/
private theorem incMain_rows_scalar {Ci : ℝ} (hCi : 1 ≤ Ci) {C' D₂ : ℝ} (hC' : 0 < C')
    (hD₂ : 3 < D₂) (C₀ Cn : ℝ) : ∃ W₀ : ℝ, ∀ W : ℝ, W₀ ≤ W → ∀ᶠ u : ℝ in atTop,
      4 ≤ D₂ * u ∧ u ^ (-604 : ℝ) ≤ 1 / 6 ∧ u ^ (-W) * (2 * u ^ (604 + C₀)) ≤ 1 / 8 ∧
      ∀ n : ℝ, 1 ≤ n → n ≤ u ^ Cn → u ^ (-W) * (2 * u ^ (604 + C₀)) ≤
        (Ci * n * (D₂ * u) * (2 + u ^ C' + n * u ^ C') / u ^ (-604 : ℝ)) ^ (-Ci) := by
  set m := max Cn 0 with hm
  have hm0 : 0 ≤ m := le_max_right _ _
  refine ⟨605 + C₀ + Ci * (2 * m + C' + 606), fun W hW => ?_⟩
  filter_upwards [eventually_ge_atTop (max 16 (4 * Ci * D₂))] with u hu
  have hu16 : 16 ≤ u := (le_max_left _ _).trans hu
  have huC : 4 * Ci * D₂ ≤ u := (le_max_right _ _).trans hu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hp : ∀ p : ℝ, 0 < u ^ p := fun p => Real.rpow_pos_of_pos hu0 p
  have mono : ∀ {p q : ℝ}, p ≤ q → u ^ p ≤ u ^ q := fun h =>
    Real.rpow_le_rpow_of_exponent_le hu1 h
  have hQ : ∀ {t : ℝ}, 0 ≤ t → 605 + C₀ + t ≤ W →
      u ^ (-W) * (2 * u ^ (604 + C₀)) ≤ 2 / u * u ^ (-t) := by
    intro t _ ht
    calc u ^ (-W) * (2 * u ^ (604 + C₀)) = 2 * (u ^ (-W) * u ^ (604 + C₀)) := by ring
      _ = 2 * u ^ (-W + (604 + C₀)) := by rw [Real.rpow_add hu0 (-W)]
      _ ≤ 2 * u ^ (-1 + -t) := by
          refine mul_le_mul_of_nonneg_left (mono (by linarith)) zero_le_two
      _ = _ := by rw [Real.rpow_add hu0, Real.rpow_neg_one]; ring
  have hCt : 0 ≤ Ci * (2 * m + C' + 606) := by positivity
  have h2u : 2 / u ≤ 1 / 8 := by rw [div_le_iff₀ hu0]; linarith
  refine ⟨by nlinarith, ?_, ?_, fun n hn hnu => ?_⟩
  · calc u ^ (-604 : ℝ) ≤ u ^ (-1 : ℝ) := mono (by norm_num)
      _ = 1 / u := by rw [Real.rpow_neg_one, one_div]
      _ ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  · refine (hQ hCt hW).trans ?_
    have h1 : u ^ (-(Ci * (2 * m + C' + 606))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith)
    calc 2 / u * u ^ (-(Ci * (2 * m + C' + 606))) ≤ 1 / 8 * 1 := by gcongr
      _ = _ := by norm_num
  · have hnm : n ≤ u ^ m := hnu.trans (mono (le_max_left _ _))
    have hm1 : 1 ≤ u ^ m := Real.one_le_rpow hu1 hm0
    have hC1 : 1 ≤ u ^ C' := Real.one_le_rpow hu1 hC'.le
    have hprod : 1 ≤ u ^ m * u ^ C' := one_le_mul_of_one_le_of_one_le hm1 hC1
    have hH : 2 + u ^ C' + n * u ^ C' ≤ 4 * (u ^ m * u ^ C') := by
      have h1 : n * u ^ C' ≤ u ^ m * u ^ C' := by gcongr
      have h2 : 1 * u ^ C' ≤ u ^ m * u ^ C' := by gcongr
      linarith
    set B := Ci * n * (D₂ * u) * (2 + u ^ C' + n * u ^ C') / u ^ (-604 : ℝ) with hB
    have hB0 : 0 < B := by
      have := hp (-604)
      have := hp C'
      positivity
    have hBle : B ≤ u ^ (2 * m + C' + 606) := by
      have e1 : u ^ (2 * m + C' + 606) = u * (u ^ m * u * (u ^ m * u ^ C') * u ^ (604 : ℝ)) := by
        rw [show 2 * m + C' + 606 = 1 + (m + 1 + (m + C') + 604) by ring, Real.rpow_add hu0,
          Real.rpow_add hu0, Real.rpow_add hu0, Real.rpow_add hu0, Real.rpow_add hu0,
          Real.rpow_one]
      have h604 := hp 604
      have hH0 : 0 ≤ 2 + u ^ C' + n * u ^ C' := by have := hp C'; positivity
      rw [hB, Real.rpow_neg hu0.le, div_inv_eq_mul, e1]
      calc Ci * n * (D₂ * u) * (2 + u ^ C' + n * u ^ C') * u ^ (604 : ℝ)
          ≤ Ci * u ^ m * (D₂ * u) * (4 * (u ^ m * u ^ C')) * u ^ (604 : ℝ) := by gcongr
        _ = (4 * Ci * D₂) * (u ^ m * u * (u ^ m * u ^ C') * u ^ (604 : ℝ)) := by ring
        _ ≤ _ := by
            have := hp m
            have := hp C'
            gcongr
    calc u ^ (-W) * (2 * u ^ (604 + C₀)) ≤ 2 / u * u ^ (-(Ci * (2 * m + C' + 606))) := hQ hCt hW
      _ ≤ 1 * u ^ (-(Ci * (2 * m + C' + 606))) := by
          have := hp (-(Ci * (2 * m + C' + 606)))
          gcongr
          linarith
      _ = (u ^ (2 * m + C' + 606)) ^ (-Ci) := by
          rw [one_mul, ← Real.rpow_mul hu0.le]
          ring_nf
      _ ≤ B ^ (-Ci) := Real.rpow_le_rpow_of_nonpos hB0 hBle (by linarith)

end Numbers

/-! ### Shifts and defects at a fixed field -/

section Pointwise

open Chart Matrix Incident ProbabilityTheory

/-- (47.2) [eq:P52] for the shifts of any number of closed pieces, also of scale zero. -/
private theorem incMain_partial {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {A b σ : ℝ} {k : ℕ}
    (hb : 0 ≤ b) (hσ : 0 < σ) (hA : 4 * σ ≤ A) (hk : k * b ≤ σ) :
    ∃ R, IsCentralShift 3 A σ R (partialShift χ A b k) := by
  rcases hb.lt_or_eq with hb | rfl
  · exact ⟨_, partialShift_isCentralShift hχ hb hσ hA hk⟩
  have hA0 : 0 < A := by linarith
  have hdirac : shiftLaw χ A (0 : ℝ).toNNReal = Measure.dirac 0 := by
    have h1 : χ (0 / A) = 1 := hχ.2.2.2.1 _ (by norm_num)
    rw [shiftLaw, Real.toNNReal_zero, cauchyMeasure_zero_scale, dirac_withDensity, h1]
    simp
  set ν := partialShift χ A 0 k with hν
  have hsm : Measurable fun y : Fin k → ℝ => ∑ i, y i := by fun_prop
  have hprob : IsProbabilityMeasure ν := by
    rw [hν, partialShift, hdirac]
    infer_instance
  have h0 : ∀ᵐ y ∂ν, y = 0 := by
    rw [hν, partialShift, hdirac, ae_map_iff hsm.aemeasurable (measurableSet_singleton 0)]
    have h1 : ∀ᵐ y : Fin k → ℝ ∂Measure.pi fun _ => Measure.dirac 0, ∀ i, y i = 0 := by
      rw [ae_all_iff]
      intro i
      have h2 : ∀ᵐ t : ℝ ∂Measure.dirac 0, t = 0 := by
        rw [ae_dirac_iff (measurableSet_singleton 0)]
      exact (measurePreserving_eval (fun _ : Fin k => Measure.dirac (0 : ℝ))
        i).quasiMeasurePreserving.ae h2
    filter_upwards [h1] with y hy
    exact Finset.sum_eq_zero fun i _ => hy i
  have hlog : 0 ≤ Real.log (A / σ) := Real.log_nonneg (by rw [le_div_iff₀ hσ]; linarith)
  refine ⟨0, hprob, h0.mono fun y hy => by rw [hy, abs_zero], ?_, fun x hx => ?_, ?_, ?_⟩
  · have h1 : (fun y : ℝ => -y) =ᵐ[ν] id := h0.mono fun y hy => by simp [hy]
    rw [Measure.map_congr h1, Measure.map_id]
  · have h1 : ν {y | x < |y|} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [h0] with y hy h
      have h : x < |y| := h
      rw [hy, abs_zero] at h
      linarith
    rw [measureReal_def, h1, ENNReal.toReal_zero]
    have : 0 < σ / x := div_pos hσ hx
    positivity
  · rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (h0.mono fun y hy => by simp [hy]),
      integral_zero]
    positivity
  · rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (h0.mono fun y hy => by simp [hy]),
      integral_zero]
    positivity

/-- §47.4 [sub:incident-4]: the two continuous defects cost `u^{-604}` on the large responses and a
constant on the small ones. -/
private theorem incMain_defect {χ : ℝ → ℝ} {ξ cd Cd : ℝ} (hCd : 0 < Cd)
    (hd : ∀ σ β A : ℝ, 0 < σ → 0 < β → 0 < A → σ * β ≤ cd * A → ∀ G : ℂ, σ * β * ‖G‖ ^ 2 ≤ G.im →
      ‖closeMean (shiftLaw χ (A / σ) β.toNNReal) β
        (1 + 2 * Complex.I * ((σ * β : ℝ) : ℂ) * G)‖ ≤ Cd / (1 + A * ‖G‖) ∧
      1 + A * ‖G‖ ≤ Cd * ‖Complex.I + ξ * A * G‖ ^ 2)
    {σ A τ β θ t : ℝ} {r : ℕ} (hσ : 0 < σ) (hA : 0 < A) (hσA : σ ≤ cd * A) (hτ : 0 < τ)
    (hβ : 0 ≤ β) (hr : τ + β * r ≤ 1) (hθ : 0 < θ) (ht : 0 ≤ t) {G : ℂ}
    (hG : σ * (τ + β * r) * ‖G‖ ^ 2 ≤ G.im) :
    0 ≤ (‖(if 0 < r then closeMean (shiftLaw χ (A / σ) β.toNNReal) β
        (1 + 2 * Complex.I * ((σ * β : ℝ) : ℂ) * G) else 0)‖ +
        (‖Complex.I + ξ * A * G‖ ^ 2)⁻¹ + if A * ‖G‖ ≤ θ then 1 else 0) * t ∧
    (‖(if 0 < r then closeMean (shiftLaw χ (A / σ) β.toNNReal) β
        (1 + 2 * Complex.I * ((σ * β : ℝ) : ℂ) * G) else 0)‖ +
        (‖Complex.I + ξ * A * G‖ ^ 2)⁻¹ + if A * ‖G‖ ≤ θ then 1 else 0) * t ≤
      2 * Cd * θ⁻¹ * t + (2 * Cd + 1) * if A * ‖G‖ ≤ θ then t else 0 := by
  have hβr : 0 ≤ β * r := by positivity
  have hAG : 0 ≤ A * ‖G‖ := by positivity
  have h1 : ‖(if 0 < r then closeMean (shiftLaw χ (A / σ) β.toNNReal) β
      (1 + 2 * Complex.I * ((σ * β : ℝ) : ℂ) * G) else 0)‖ ≤ Cd / (1 + A * ‖G‖) := by
    have h0 : 0 ≤ Cd / (1 + A * ‖G‖) := by positivity
    by_cases hr0 : 0 < r
    · rw [ite_eq_left hr0]
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr0
      rcases hβ.lt_or_eq with hβ | rfl
      · have h2 : β * 1 ≤ β * r := by gcongr
        refine (hd σ β A hσ hβ hA ?_ G ?_).1
        · calc σ * β ≤ σ * 1 := by gcongr; linarith
            _ ≤ _ := by rwa [mul_one]
        · refine le_trans ?_ hG
          gcongr
          linarith
      · have : closeMean (shiftLaw χ (A / σ) (0 : ℝ).toNNReal) 0
            (1 + 2 * Complex.I * ((σ * 0 : ℝ) : ℂ) * G) = 0 := by
          rw [closeMean, ite_eq_left (by simp)]
        rw [this, norm_zero]
        exact h0
    · rw [ite_eq_right hr0, norm_zero]
      exact h0
  have h2 : (‖Complex.I + ξ * A * G‖ ^ 2)⁻¹ ≤ Cd / (1 + A * ‖G‖) := by
    have h3 := (hd σ (τ + β * r) A hσ (by linarith) hA ((mul_le_of_le_one_right hσ.le hr).trans
      hσA) G hG).2
    have h4 : 0 < ‖Complex.I + ξ * A * G‖ ^ 2 := by
      by_contra hc
      have h5 : ‖Complex.I + ξ * A * G‖ ^ 2 = 0 := le_antisymm (not_lt.1 hc) (sq_nonneg _)
      rw [h5, mul_zero] at h3
      linarith
    rw [inv_eq_one_div, div_le_div_iff₀ h4 (by linarith)]
    linarith
  have h5 : 0 ≤ (‖Complex.I + ξ * A * G‖ ^ 2)⁻¹ := by positivity
  constructor
  · refine mul_nonneg ?_ ht
    split_ifs <;> positivity
  by_cases hs : A * ‖G‖ ≤ θ
  · simp only [ite_eq_left hs]
    have h6 : Cd / (1 + A * ‖G‖) ≤ Cd := div_le_self hCd.le (by linarith)
    have h7 : 0 ≤ 2 * Cd * θ⁻¹ * t := by positivity
    have h8 := mul_le_mul_of_nonneg_right (add_le_add (h1.trans h6) (h2.trans h6)) ht
    linarith
  · simp only [ite_eq_right hs, add_zero, mul_zero]
    have h6 : Cd / (1 + A * ‖G‖) ≤ Cd * θ⁻¹ := by
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hCd.le hθ (by linarith [not_le.1 hs])
    calc _ ≤ (Cd * θ⁻¹ + Cd * θ⁻¹) * t := by gcongr <;> [exact h1.trans h6; exact h2.trans h6]
      _ = _ := by ring

/-- A bound for the Gaussian field is a bound for the base law, up to the density
(45.1) [eq:P41]. -/
private theorem incMain_base {P : ℕ} [NeZero P] {s : TileScale} {D' a' c C₁ Cn W : ℝ}
    {p : PinTile P 1} (h : IsPinned s D' a' c C₁ Cn W p) {S : Set (TileField (P * 1))}
    (hS : MeasurableSet S) {t : ℝ} (ht : tileGauss (P * 1) S ≤ ENNReal.ofReal t) :
    p.base {w | w.2 ∈ S} ≤ ENNReal.ofReal (Real.exp (s.v ^ (0.85 : ℝ)) * t) := by
  have := h.prior
  have : IsProbabilityMeasure (tileGauss (P * 1)) := by
    unfold tileGauss
    infer_instance
  have hm : MeasurableSet {w : p.Sk × TileField (P * 1) | w.2 ∈ S} := measurable_snd hS
  rw [PinTile.base, withDensity_apply _ hm]
  calc ∫⁻ w in {w | w.2 ∈ S}, p.baseDens w ∂p.skLaw.prod (tileGauss (P * 1))
      ≤ ∫⁻ _ in {w | w.2 ∈ S}, ENNReal.ofReal (Real.exp (s.v ^ (0.85 : ℝ)))
          ∂p.skLaw.prod (tileGauss (P * 1)) := lintegral_mono fun w => h.base_le w
    _ = ENNReal.ofReal (Real.exp (s.v ^ (0.85 : ℝ))) *
          (p.skLaw.prod (tileGauss (P * 1))) {w | w.2 ∈ S} := setLIntegral_const _ _
    _ = ENNReal.ofReal (Real.exp (s.v ^ (0.85 : ℝ))) * tileGauss (P * 1) S := by
        congr 1
        exact measurePreserving_snd.measure_preimage hS.nullMeasurableSet
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
        gcongr

end Pointwise

/-! ### Small responses for the law of the tile -/

section Actual

open Chart Packet Matrix Incident

/-- Amplitudes at most one with close transmissions are close. -/
private theorem incMain_amp {a x x' r : ℝ} {S S' : ℂ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hx : x = 4 * a * ‖S‖ ^ 2) (hx' : x' = 4 * a * ‖S'‖ ^ 2) (h1 : x ≤ 1) (h1' : x' ≤ 1)
    (hr : 0 ≤ r) (h : 2 * Real.sqrt a * ‖S' - S‖ ≤ 4 * Real.sqrt a * r) : |x' - x| ≤ 8 * r := by
  have hs : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have hs1 : Real.sqrt a ≤ 1 := Real.sqrt_le_one.2 ha1
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  set p := 2 * Real.sqrt a * ‖S‖ with hp
  set p' := 2 * Real.sqrt a * ‖S'‖ with hp'
  have e : x = p ^ 2 := by rw [hx, hp, mul_pow, mul_pow, hsq]; ring
  have e' : x' = p' ^ 2 := by rw [hx', hp', mul_pow, mul_pow, hsq]; ring
  have p0 : 0 ≤ p := by positivity
  have p0' : 0 ≤ p' := by positivity
  have p1 : p ≤ 1 := by rw [e] at h1; nlinarith
  have p1' : p' ≤ 1 := by rw [e'] at h1'; nlinarith
  have hd : |p' - p| ≤ 4 * r := by
    have h2 : |‖S'‖ - ‖S‖| ≤ ‖S' - S‖ := abs_norm_sub_norm_le _ _
    have h3 : p' - p = 2 * Real.sqrt a * (‖S'‖ - ‖S‖) := by rw [hp, hp']; ring
    rw [h3, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt a)]
    calc 2 * Real.sqrt a * |‖S'‖ - ‖S‖| ≤ 2 * Real.sqrt a * ‖S' - S‖ := by gcongr
      _ ≤ 4 * Real.sqrt a * r := h
      _ ≤ 4 * 1 * r := by gcongr
      _ = _ := by ring
  have hf : x' - x = (p' - p) * (p' + p) := by rw [e, e']; ring
  rw [hf, abs_mul, abs_of_nonneg (by positivity : 0 ≤ p' + p)]
  calc |p' - p| * (p' + p) ≤ 4 * r * 2 := by gcongr; linarith
    _ = _ := by ring

/-- The small-response estimate for the law with pins (§47.4 [sub:incident-4]), under the numerical
conditions: `b` is the size of the exceptional sets, `L` the bound on the inverse, `ε` the accuracy
of the pins, `δ` their amplitude and `Q ≥ 1` the threshold of the response. -/
private theorem incMain_actual {Ci : ℝ} (hCi : ∀ (V ι : Type) [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (A : Matrix V V ℂ) (o : V) (k : V → ℂ) (a : ℝ)
    (pos : ι → V) (δ B₁ H₁ η₁ q₀ : ℝ) (z₀ : ℂ) (R : (ι → ℝ) → ι → ℂ), IsPassive A o k a →
    Function.Injective pos → 0 < δ → 4 ≤ B₁ → 1 ≤ H₁ → 0 < η₁ → η₁ < 1 / 2 → 0 < q₀ →
    q₀ ≤ (Ci * Fintype.card ι * B₁ * H₁ / η₁) ^ (-Ci) →
    ∫ θ in {θ | ‖pinResp A pos o δ θ‖ ≤ q₀}, ‖pinT A pos o k a δ θ‖ ^ 2 ∂cubeLaw ι ≤
      η₁ * ∫ θ, ‖pinT A pos o k a δ θ‖ ^ 2 ∂cubeLaw ι + Real.exp (-B₁) +
        (cubeLaw ι).real {θ | ¬ PinData A pos o δ H₁ q₀ z₀ (R θ) θ})
    {Cs : ℝ} (hCs : ∀ (V : Type) [Fintype V] [DecidableEq V] (B : Matrix V V ℂ)
    (o : V) (k : V → ℂ) (a σ A R δ Q : ℝ) (ν : Measure ℝ), IsPassive B o k a → 0 < σ → 0 < A →
    12 * σ ≤ δ → 0 ≤ Q → IsCentralShift 3 A σ R ν →
    let G := fun y : ℝ => (B + Matrix.single o o (y : ℂ))⁻¹
    let T := fun y : ℝ => a * ‖∑ v, G y o v * k v‖ ^ 2
    ∫ y in {y | δ < |y| ∧ ‖G y o o‖ ≤ Q}, T y ∂ν ≤
      Cs * (σ / δ + σ * A * Q ^ 2 + δ ^ 2 * Q ^ 2 * (σ / δ)) * ∫ y, T y ∂ν)
    {P : ℕ} [NeZero P] {s : TileScale} {D' a' c C₁ Cn W : ℝ} {p : PinTile P 1}
    (hp : IsPinned s D' a' c C₁ Cn W p)
    {Z : Matrix (Fin (P * 1) × Fin (P * 1)) (Fin (P * 1) × Fin (P * 1)) ℂ}
    {g : Fin (P * 1) × Fin (P * 1) → ℂ} (h : IsExterior s Z g) {ν : Measure ℝ}
    {σ A R a b L B₁ η₁ Q H : ℝ} (hν : IsCentralShift 3 A σ R ν)
    (hσ : 0 < σ) (hA : 0 < A) (ha : 0 ≤ a) (ha1 : a ≤ 1) (haδ : a ≤ p.amp) (hδ : 0 < p.amp)
    (hσδ : 12 * σ ≤ p.amp) (hb : 0 ≤ b) (hL : 0 < L) (hB : 4 ≤ B₁) (hBb : Real.exp (-B₁) ≤ b)
    (hη : 0 < η₁) (hη' : η₁ ≤ 1 / 6) (hQ : 1 ≤ Q) (hH : 0 ≤ H)
    (hDb : Real.exp (-(D' * s.v)) ≤ b)
    (hcap : Real.exp (s.v ^ (0.85 : ℝ)) * (6 * L⁻¹ * Real.sqrt s.M * (P : ℝ) ^ 3) ≤ b)
    (hLε : L * Real.exp (-(a' * s.v)) < 1 / 2)
    (hLε' : 2 * L ^ 2 * Real.exp (-(a' * s.v)) ≤ 1)
    (hLε'' : 8 * (L ^ (3 / 2 : ℝ) * Real.exp (-(a' * s.v))) ≤ b)
    (hold : Cs * (σ / p.amp + σ * A * (2 * Q) ^ 2 + p.amp ^ 2 * (2 * Q) ^ 2 * (σ / p.amp)) ≤ η₁)
    (hq : p.amp * (2 * Q) ≤ 1 / 8)
    (hq₀ : p.amp * (2 * Q) ≤
      (Ci * Fintype.card p.J * B₁ * (2 + H + Fintype.card p.J * H) / η₁) ^ (-Ci))
    (hcol : ∀ (x : TileField (P * 1)) (ψ : Site (coreSide s.M) → ℝ),
      FormOK (1 / 2) (s.v ^ 6) s.M (4 - s.E)
        (fun z : Site (coreSide s.M) => x (coreSite P z)) →
      IsDualWitness (Real.exp (-(c * s.v ^ (0.005 : ℝ)))) s.M (4 - s.E)
        (fun z : Site (coreSide s.M) => x (coreSite P z)) ψ →
      ∃ (w e : Fin (P * 1) × Fin (P * 1) → ℂ) (c' : p.J → ℂ), w (tileCtr P 1) = 1 ∧
        (∀ v, (main_pencil s x 0 0 Z *ᵥ w) v = (∑ j, if p.pos j = v then c' j else 0) + e v) ∧
        ∑ j, ‖c' j‖ ≤ p.amp ∧ (∀ v, ‖w v‖ ≤ H) ∧ L * vlen e ≤ 1 / 4) :
    let G := fun (v : (p.Sk × TileField (P * 1)) × (p.J → ℝ)) (y : ℝ) =>
      localG s (p.pinMap (fun j => p.amp * v.2 j) v.1) y a Z
    let amp := fun v y => 4 * a * ‖∑ j, G v y (tileCtr P 1) j * g j‖ ^ 2
    ∫ v, ∫ y, (if ‖G v y (tileCtr P 1) (tileCtr P 1)‖ ≤ Q then amp v y else 0) ∂ν
        ∂p.base.prod (cubeLaw p.J) ≤
      2 * η₁ * ∫ v, ∫ y, amp v y ∂ν ∂p.base.prod (cubeLaw p.J) + 7 * b := by
  intro G amp
  classical
  have hJ : Nonempty p.J := incMain_nonempty hp
  have hbase : IsProbabilityMeasure p.base := ⟨hp.base_mass⟩
  have hνp : IsProbabilityMeasure ν := hν.prob
  have hM : 0 < s.M := hp.tile.M_pos
  set o := tileCtr P 1 with ho
  -- the field with literal shifts at the pins
  set X : (p.Sk × TileField (P * 1)) × (p.J → ℝ) → TileField (P * 1) := fun v i =>
    v.1.2 i + Real.sqrt s.M * ∑ j, if p.pos j = i then p.amp * v.2 j else 0 with hX
  have mX : Measurable X := by
    refine Measurable.of_eval fun i => ?_
    refine ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).add
      (Measurable.const_mul (Finset.measurable_sum _ fun j _ => ?_) _)
    split_ifs
    · exact ((measurable_pi_apply j).comp measurable_snd).const_mul _
    · exact measurable_const
  have mX' : Measurable fun v : (p.Sk × TileField (P * 1)) × (p.J → ℝ) =>
      p.pinMap (fun j => p.amp * v.2 j) v.1 := by
    refine hp.meas_pin.comp (Measurable.prodMk ?_ measurable_fst)
    exact Measurable.of_eval fun j => ((measurable_pi_apply j).comp measurable_snd).const_mul _
  set I : (p.Sk × TileField (P * 1)) × (p.J → ℝ) → ℝ →
      Matrix (Fin (P * 1) × Fin (P * 1)) (Fin (P * 1) × Fin (P * 1)) ℂ :=
    fun v y => main_pencil s (X v) y a Z with hI
  have hIpin : ∀ w θ y, I (w, θ) y = pinned (main_pencil s w.2 y a Z) p.pos p.amp θ :=
    fun w θ y => incMain_pinned hM p.pos p.amp θ w.2 y a
  set T' : ((p.Sk × TileField (P * 1)) × (p.J → ℝ)) × ℝ → ℝ := fun q => amp q.1 q.2 with hT'
  set R' : ((p.Sk × TileField (P * 1)) × (p.J → ℝ)) × ℝ → ℝ := fun q => ‖G q.1 q.2 o o‖ with hR'
  set T : ((p.Sk × TileField (P * 1)) × (p.J → ℝ)) × ℝ → ℝ :=
    fun q => 4 * a * ‖∑ j, (I q.1 q.2)⁻¹ o j * g j‖ ^ 2 with hT
  set R₀ : ((p.Sk × TileField (P * 1)) × (p.J → ℝ)) × ℝ → ℝ :=
    fun q => ‖(I q.1 q.2)⁻¹ o o‖ with hR₀
  have mV : Measurable fun q : ((p.Sk × TileField (P * 1)) × (p.J → ℝ)) × ℝ => (X q.1, q.2) :=
    (mX.comp measurable_fst).prodMk measurable_snd
  have mV' : Measurable fun q : ((p.Sk × TileField (P * 1)) × (p.J → ℝ)) × ℝ =>
      (p.pinMap (fun j => p.amp * q.1.2 j) q.1.1, q.2) :=
    (mX'.comp measurable_fst).prodMk measurable_snd
  obtain ⟨mA, mB⟩ := incMain_meas_amp s a Z g o
  have eG : ∀ v y, G v y = (main_pencil s (p.pinMap (fun j => p.amp * v.2 j) v.1) y a Z)⁻¹ :=
    fun v y => incMain_localG s _ y a Z
  have mT : Measurable T := by
    have e : T = (fun q : TileField (P * 1) × ℝ => 4 * a *
        ‖∑ j, (main_pencil s q.1 q.2 a Z)⁻¹ o j * g j‖ ^ 2) ∘ fun q => (X q.1, q.2) := rfl
    rw [e]
    exact mA.comp mV
  have mR : Measurable R₀ := by
    have e : R₀ = (fun q : TileField (P * 1) × ℝ =>
        ‖(main_pencil s q.1 q.2 a Z)⁻¹ o o‖) ∘ fun q => (X q.1, q.2) := rfl
    rw [e]
    exact mB.comp mV
  have mT' : Measurable T' := by
    have e : T' = (fun q : TileField (P * 1) × ℝ => 4 * a *
        ‖∑ j, (main_pencil s q.1 q.2 a Z)⁻¹ o j * g j‖ ^ 2) ∘
          fun q => (p.pinMap (fun j => p.amp * q.1.2 j) q.1.1, q.2) := by
      funext q
      simp only [hT', amp, eG, Function.comp_apply, ho]
    rw [e]
    exact mA.comp mV'
  have mR' : Measurable R' := by
    have e : R' = (fun q : TileField (P * 1) × ℝ => ‖(main_pencil s q.1 q.2 a Z)⁻¹ o o‖) ∘
          fun q => (p.pinMap (fun j => p.amp * q.1.2 j) q.1.1, q.2) := by
      funext q
      simp only [hR', eG, Function.comp_apply]
    rw [e]
    exact mB.comp mV'
  have T01 : ∀ q, 0 ≤ T q ∧ T q ≤ 1 := fun q => by
    refine ⟨by simp only [hT]; positivity, ?_⟩
    have h1 := (localG_passive h (X q.1) q.2 ha).1
    rwa [incMain_localG] at h1
  have T01' : ∀ q, 0 ≤ T' q ∧ T' q ≤ 1 := fun q =>
    ⟨by simp only [hT', amp]; positivity, (localG_passive h _ q.2 ha).1⟩
  set C : Set (((p.Sk × TileField (P * 1)) × (p.J → ℝ)) × ℝ) :=
    {q | ¬ (IsUnit (I q.1 q.2).det ∧ OpLe (I q.1 q.2)⁻¹ L)} with hC
  have mC : MeasurableSet C := (mV (incMain_cap_meas s a L Z)).compl
  have hID : ∀ w θ, p.ideal s (fun j => p.amp * θ j) w.2 = siteMat s.M s.E (X (w, θ)) := by
    intro w θ
    have hs : Real.sqrt s.M ≠ 0 := (Real.sqrt_pos.2 hM).ne'
    ext i j
    simp only [PinTile.ideal, siteMat, Matrix.add_apply, Matrix.sub_apply, hX]
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq]
      rw [add_div, mul_div_cancel_left₀ _ hs]
      ring_nf
    · simp only [diagonal_apply_ne _ hij]
      ring
  refine incMain_average (T := T) (R := R₀) (T' := T') (R' := R')
    (K := {w | ¬ p.PinsOK s (Real.exp (-(a' * s.v))) (fun j => p.amp * w.2 j) w.1})
    (W := {w | ¬ ∃ ψ : Site (coreSide s.M) → ℝ,
      let X : Site (coreSide s.M) → ℝ := fun z => w.2 (coreSite P z)
      FormOK (1 / 2) (s.v ^ 6) s.M (4 - s.E) X ∧
        IsDualWitness (Real.exp (-(c * s.v ^ (0.005 : ℝ)))) s.M (4 - s.E) X ψ})
    (δ := p.amp) mT mT' mR mR' T01 T01' mC hb hη.le (by linarith)
    (hp.compare.trans (ENNReal.ofReal_le_ofReal hDb))
    (hp.witness.trans (ENNReal.ofReal_le_ofReal hDb)) (fun θ y => ?_) (fun w hw y hy => ?_)
    (fun v => ?_) fun v y hK hCv => ?_
  · -- the bound on the inverse at fixed shifts
    set sh : TileField (P * 1) :=
      fun i => Real.sqrt s.M * ∑ j, if p.pos j = i then p.amp * θ j else 0 with hsh
    have hms : MeasurableSet {x : TileField (P * 1) |
        ¬ (IsUnit (main_pencil s (fun i => x i + sh i) y a Z).det ∧
          OpLe (main_pencil s (fun i => x i + sh i) y a Z)⁻¹ L)} := by
      have hm : Measurable fun x : TileField (P * 1) =>
          ((fun i => x i + sh i : TileField (P * 1)), y) :=
        (Measurable.of_eval fun i => (measurable_pi_apply i).add_const _).prodMk measurable_const
      exact (hm (incMain_cap_meas s a L Z)).compl
    exact (incMain_base hp hms (incMain_cap h hM sh y ha hL)).trans (ENNReal.ofReal_le_ofReal hcap)
  · -- small old shifts
    obtain ⟨ψ, hψ1, hψ2⟩ := not_not.1 hw
    obtain ⟨w₀, e, c', r1, r2, r3, r4, r5⟩ := hcol w.2 ψ hψ1 hψ2
    have key := incMain_small hCi h w.2 hp.pos_inj hδ hy ha haδ hH hB hη (by linarith)
      (by positivity) hq hq₀ r1 r2 r3 r4 r5
    have e1 : ∀ θ, ‖pinT (main_pencil s w.2 y a Z) p.pos o g a p.amp θ‖ ^ 2 = T ((w, θ), y) := by
      intro θ
      simp only [hT, hIpin, pinT, pinG]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg a), Complex.norm_ofNat, mul_one, mul_pow, mul_pow,
        Real.sq_sqrt ha]
      norm_num
    have e2 : {θ | ‖pinResp (main_pencil s w.2 y a Z) p.pos o p.amp θ‖ ≤ p.amp * (2 * Q)} =
        {θ | R₀ ((w, θ), y) ≤ 2 * Q} := by
      ext θ
      simp only [Set.mem_ofPred_eq, hR₀, hIpin, pinResp, pinG]
      rw [norm_mul, Complex.norm_of_nonneg hδ.le, mul_le_mul_iff_right₀ hδ]
    have e3 : {θ | ((w, θ), y) ∈ C} = {θ |
        ¬ (IsUnit (pinned (main_pencil s w.2 y a Z) p.pos p.amp θ).det ∧
          OpLe (pinned (main_pencil s w.2 y a Z) p.pos p.amp θ)⁻¹ L)} := by
      ext θ
      simp only [hC, Set.mem_ofPred_eq, hIpin]
    simp only [← ho, e1, e2, ← e3] at key
    linarith
  · -- large old shifts
    have key := hCs _ (main_pencil s (X v) 0 a Z) o g a σ A R p.amp (2 * Q) ν
      (incMain_passive h (X v) 0 ha) hσ hA hσδ (by linarith) hν
    simp only [ho, ← incMain_shift] at key
    have e1 : ∀ y, T (v, y) = 4 * (a * ‖∑ j, (main_pencil s (X v) y a Z)⁻¹ (tileCtr P 1) j *
        g j‖ ^ 2) := fun y => by simp only [hT, hI, ho]; ring
    simp only [e1, integral_const_mul]
    have h0 : 0 ≤ ∫ y, a * ‖∑ j, (main_pencil s (X v) y a Z)⁻¹ (tileCtr P 1) j * g j‖ ^ 2 ∂ν :=
      integral_nonneg fun y => by positivity
    have := key.trans (mul_le_mul_of_nonneg_right hold h0)
    simp only [hR₀, hI, ho]
    simp only [integral_const_mul] at this
    linarith
  · -- the pin maps against literal shifts
    obtain ⟨w, θ⟩ := v
    obtain ⟨k1, k2, k3⟩ := not_not.1 hK
    obtain ⟨c1, c2⟩ := not_not.1 hCv
    rw [hID] at k2 k3
    have hreg := hp.region_core
    have hXz : ∀ i j, (i ∈ p.region ∨ j ∈ p.region) →
        ((Matrix.single (tileCtr P 1) (tileCtr P 1) ((y : ℂ) - Complex.I * a) + Z) :
          Matrix _ _ ℂ) i j = 0 := by
      intro i j hij
      have hz : Z i j = 0 := by
        rcases hij with hi | hj
        · exact h.core i (hreg.1 hi) j
        · have : Z i j = Z j i := congrFun (congrFun h.symm j) i
          rw [this]
          exact h.core j (hreg.1 hj) i
      have hn : ¬ (tileCtr P 1 = i ∧ tileCtr P 1 = j) := by
        rintro ⟨rfl, rfl⟩
        exact hreg.2 (hij.elim id id)
      rw [Matrix.add_apply, hz, single_apply, ite_eq_right hn, add_zero]
    have hAA : ∀ i j, (i ∉ p.region ∨ j ∉ p.region) →
        siteMat s.M s.E (p.pinMap (fun j => p.amp * θ j) w) i j =
          siteMat s.M s.E (X (w, θ)) i j := by
      intro i j hij
      by_cases hd : i = j
      · subst hd
        have hi : i ∉ p.region := hij.elim id id
        have : p.pinMap (fun j => p.amp * θ j) w i = X (w, θ) i := by
          rw [hp.pin_off _ _ i hi]
        simp only [siteMat, Matrix.sub_apply, Matrix.add_apply, diagonal_apply_eq, this]
      · simp only [siteMat, Matrix.sub_apply, Matrix.add_apply, diagonal_apply_ne _ hd]
    obtain ⟨p1, p2⟩ := incMain_perturb p.region (o := o) (g := g) (a := a) (L := L)
      (incMain_siteMat_symm s.M s.E (X (w, θ)))
      (N := I (w, θ) y) (N' := main_pencil s (p.pinMap (fun j => p.amp * θ j) w) y a Z)
      rfl rfl hXz hAA hreg.2 (incMain_passive h (X (w, θ)) y ha)
      (fun i hi => h.source i (hreg.1 hi)) (by convert k2) (by convert k1) hL.le
      (Real.exp_nonneg _) (by convert k3) c1 c2 hLε
    constructor
    · refine le_trans ?_ hLε''
      refine incMain_amp ha ha1 (S := ∑ j, (I (w, θ) y)⁻¹ o j * g j)
        (S' := ∑ j, G (w, θ) y o j * g j) rfl rfl (T01 ((w, θ), y)).2 (T01' ((w, θ), y)).2
        (by positivity) ?_
      rw [← Finset.sum_sub_distrib, eG]
      simp only [← sub_mul]
      rw [← mul_assoc (4 * Real.sqrt a)]
      exact p2
    · intro hR
      have h1 : ‖G (w, θ) y o o‖ ≤ Q := hR
      rw [eG] at h1
      change ‖(I (w, θ) y)⁻¹ o o‖ ≤ 2 * Q
      have h2 := norm_sub_norm_le ((I (w, θ) y)⁻¹ o o)
        ((main_pencil s (p.pinMap (fun j => p.amp * θ j) w) y a Z)⁻¹ o o)
      rw [norm_sub_rev] at h2
      linarith

end Actual

/-- The scale `u` near the edge. -/
private theorem incMain_scale {M E K : ℝ} (hM : 1 < M) (hE : 0 ≤ E) (hE' : E ≤ 4)
    (hK : 4 * Real.pi * K ≤ edgeScale M E) :
    K ≤ edgeU M E ∧ Real.log M ≤ 4 * Real.pi * edgeU M E := by
  have hpi := Real.pi_gt_three
  have h1 : 0 ≤ M * (4 - E) := mul_nonneg (by linarith) (by linarith)
  have h2 : 4 * Real.pi * edgeU M E = 4 * Real.pi * (M * (4 - E)) + Real.log M := by
    rw [edgeU, abs_of_nonneg hE]
    field_simp
  have h3 : edgeScale M E = M * (4 - E) + Real.log M := by rw [edgeScale, abs_of_nonneg hE]
  have h5 : M * (4 - E) ≤ 4 * Real.pi * (M * (4 - E)) :=
    le_mul_of_one_le_left h1 (by linarith)
  exact ⟨le_of_mul_le_mul_left (by linarith) (show 0 < 4 * Real.pi by positivity), by linarith⟩

/-! ### Results -/

/-- (44.2) [eq:A3], (47.1) [eq:P51] for the tile with pins. The exceptional order `D'` and the
accuracy `a'` depend on the error `e^{-Du}` only; the power `W` of the pin amplitude is chosen after
all other powers; the threshold is chosen before the energy, the tile, the residual fraction and the
number of pieces. -/
theorem pinned_incident {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) : ∃ d₀ : ℝ, 0 < d₀ ∧
    ∀ D : ℝ, 0 < D → ∃ D₂ a₂ : ℝ, ∀ D' a' c ξ C₁ Cn η a₀ Bch CΘ C₀ : ℝ, D₂ ≤ D' → a₂ ≤ a' →
      0 < c → 0 < ξ → 0 < C₁ → 0 < η → η ≤ 1 / 2 → 0 < Bch → 0 < C₀ →
    ∃ W₀ : ℝ, ∀ W : ℝ, W₀ ≤ W → ∃ K₀ : ℝ,
    ∀ M E : ℝ, 1 < M → 4 - d₀ ≤ E → E ≤ 4 → K₀ ≤ edgeScale M E → ∀ (P : ℕ) [NeZero P],
      IsPitch M P →
      let u := edgeU M E
      let s := edgeTile M E η a₀ Bch CΘ C₀
      ∀ p : PinTile P 1, IsPinned s D' a' c C₁ Cn W p → ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ n : ℕ, 1 ≤ n →
        LocalIncident χ s (u ^ (-C₀)) τ ξ (u ^ (-600 : ℝ)) (u ^ (604 : ℝ)) (Real.exp (-(D * u)))
          p.toTile n := by
  obtain ⟨d₀, c₀, hd₀, hd₁, hc₀, HC⟩ := incMain_exists
  obtain ⟨Ci, hCi1, hCi⟩ := Incident.incident_scalar
  obtain ⟨Cs, -, hCs⟩ := Incident.old_shift_le
  refine ⟨d₀, hd₀, fun D hD => ⟨D + 3, 3 * D + 67, ?_⟩⟩
  intro D' a' c ξ C₁ Cn η a₀ Bch CΘ C₀ hD' ha' hc hξ _ _ _ _ hC₀
  obtain ⟨cd, Cd, hcd, hCd, hd⟩ := Incident.defect_le hχ hξ
  obtain ⟨C', u₀, hC', HC⟩ := HC Cn
  obtain ⟨W₀, hW₀⟩ := incMain_rows_scalar hCi1 hC' (show 3 < D + 3 by linarith) C₀ Cn
  refine ⟨W₀, fun W hW => ?_⟩
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.1 (((incMain_rows_exp hD C' (7 * (2 * Cd + 1))
    hc₀).and (incMain_rows_pow C₀ W C' Cs (6 * Cd + 2) hc hcd)).and (hW₀ W hW))
  refine ⟨4 * Real.pi * max U (max u₀ 1), ?_⟩
  intro M E hM hE hE4 hK P _ hP u s p hp τ hτ hτ1 n hn r hr Z g hZ β a G o amp μ avg
  obtain ⟨hu, hlog⟩ := incMain_scale hM (by linarith) hE4 hK
  simp only [max_le_iff] at hu
  obtain ⟨huU, hu0, hu1⟩ := hu
  obtain ⟨⟨⟨x1, x2, x3, x4⟩, y1, y2, y3, y4, y5, y6, y7⟩, z1, z2, z3, z4⟩ := hU _ huU
  have hup : 0 < u := by linarith
  have hpow : ∀ q : ℝ, 0 < u ^ q := fun q => Real.rpow_pos_of_pos hup q
  have hM0 : 0 < M := by linarith
  have hsM1 : 1 ≤ Real.sqrt M := Real.one_le_sqrt.2 hM.le
  have hsM : Real.sqrt M ≤ Real.exp (2 * Real.pi * u) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hM0]
    exact Real.exp_le_exp.2 (by linarith)
  have hPM : (P : ℝ) ≤ 102 * Real.sqrt M := by linarith [(abs_le.1 hP.2).2]
  -- the strength of the residual piece and of the surviving pieces
  have hσ : 0 < s.p := Real.exp_pos _
  have hσ1 : s.p ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.rpow_nonneg hup.le _))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hβ : 0 ≤ β := div_nonneg (by linarith) hn0.le
  have hβn : β * n = 1 - τ := div_mul_cancel₀ _ hn0.ne'
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast hr
  have hβr : τ + β * r ≤ 1 := by
    have : β * r ≤ β * n := by gcongr
    linarith
  have hβr0 : 0 < τ + β * r := by positivity
  have ha0 : 0 ≤ a := mul_nonneg hσ.le hβr0.le
  have haσ : a ≤ s.p := mul_le_of_le_one_right hσ.le hβr
  have hA : 0 < u ^ (-C₀) := hpow _
  obtain ⟨R, hν⟩ := incMain_partial (k := n - r) hχ (mul_nonneg hσ.le hβ) hσ y2 (by
    calc ((n - r : ℕ) : ℝ) * (s.p * β) ≤ n * (s.p * β) := by
          gcongr
          exact Nat.sub_le n r
      _ = s.p * (β * n) := by ring
      _ ≤ s.p * 1 := by
          gcongr
          linarith
      _ = s.p := mul_one _)
  have hνp := hν.prob
  set ν := partialShift χ (u ^ (-C₀)) (s.p * β) (n - r) with hνdef
  have hamp : p.amp = u ^ (-W) := hp.amp_eq
  have hδ : 0 < p.amp := by rw [hamp]; exact hpow _
  have hrc : s.rc = ⌈8 * Real.sqrt s.M⌉₊ := rfl
  have hε : 0 < Real.exp (-(c * u ^ (0.005 : ℝ))) := Real.exp_pos _
  have hε1 : Real.exp (-(c * u ^ (0.005 : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc.le (Real.rpow_nonneg hup.le _)))
  have ha'u : 3 * D + 67 ≤ a' := ha'
  obtain ⟨w1, w2, w3⟩ := x2 a' ha'u
  have hcard1 : (1 : ℝ) ≤ Fintype.card p.J := by
    have := incMain_nonempty hp
    exact_mod_cast Fintype.card_pos (α := p.J)
  have y1' : 12 * s.p ≤ u ^ (-W) := y1
  have hQ1 : 1 ≤ u ^ (604 + C₀) := Real.one_le_rpow hu1 (by linarith)
  have small := incMain_actual hCi hCs hp hZ (a := a) (b := Real.exp (-((D + 3) * u)))
    (L := Real.exp ((D + 31) * u)) (B₁ := (D + 3) * u) (η₁ := u ^ (-604 : ℝ))
    (Q := u ^ (604 + C₀)) (H := u ^ C') hν hσ hA ha0 (haσ.trans hσ1)
    (by rw [hamp]; exact haσ.trans (by linarith)) hδ (by rw [hamp]; exact y1) (Real.exp_nonneg _)
    (Real.exp_pos _) z1 le_rfl (hpow _) z2 hQ1 (hpow _).le
    (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hD' hup.le)))
    (x1 _ _ (Real.sqrt_nonneg M) hsM (Nat.cast_nonneg P) hPM) w1 (w2.trans le_rfl) w3
    (by rw [hamp]; exact y4) (by rw [hamp]; exact z3)
    (by rw [hamp]; exact z4 _ hcard1 hp.card_le) (fun x ψ h1 h2 => by
      obtain ⟨w, e, c', r1, r2, r3, r4, r5⟩ := HC s P hrc rfl hM.le hE hE4 hu0 D' a' c C₁ W p hp y6
        Z g hZ x ψ h1 h2
      refine ⟨w, e, c', r1, r2, r3.trans (by rw [hamp]; exact y5), r4, ?_⟩
      refine le_trans ?_ (x3 _ (Real.sqrt_nonneg M) hsM)
      refine mul_le_mul_of_nonneg_left (r5.trans (mul_le_of_le_one_right ?_ hε1))
        (Real.exp_nonneg _)
      exact mul_nonneg (mul_nonneg hC'.le (Real.sqrt_nonneg _)) (Real.exp_nonneg _))
  -- the defects at a fixed field
  have hθ : 0 < u ^ (604 : ℝ) := hpow _
  have hθinv : (u ^ (604 : ℝ))⁻¹ = u ^ (-604 : ℝ) := (Real.rpow_neg hup.le _).symm
  have hiff : ∀ x : ℝ, u ^ (-C₀) * x ≤ u ^ (604 : ℝ) ↔ x ≤ u ^ (604 + C₀) := fun x => by
    rw [Real.rpow_neg hup.le, inv_mul_le_iff₀ (hpow C₀), Real.rpow_add hup, mul_comm (u ^ C₀)]
  set S : p.toTile.Lab × TileField (P * 1) → ℝ → ℝ :=
    fun w y => if ‖G w y o o‖ ≤ u ^ (604 + C₀) then amp w y else 0 with hS
  have hamp0 : ∀ w y, 0 ≤ amp w y ∧ amp w y ≤ 1 := fun w y =>
    ⟨mul_nonneg (mul_nonneg zero_le_four ha0) (sq_nonneg _),
      (Incident.localG_passive hZ w.2 y ha0).1⟩
  have hS0 : ∀ w y, 0 ≤ S w y ∧ S w y ≤ 1 := fun w y => by
    simp only [hS]
    split_ifs
    · exact hamp0 w y
    · norm_num
  have hpt := fun (w : p.toTile.Lab × TileField (P * 1)) (y : ℝ) =>
    incMain_defect (χ := χ) (ξ := ξ) hCd hd hσ hA y3 hτ hβ hβr hθ (hamp0 w y).1
      (Incident.localG_passive hZ w.2 y ha0).2
  -- measurability
  obtain ⟨mA, mB⟩ := incMain_meas_amp s a Z g o
  have mV : Measurable fun q : (p.toTile.Lab × TileField (P * 1)) × ℝ => (q.1.2, q.2) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have mamp : Measurable (Function.uncurry amp) := by
    have e : Function.uncurry amp = (fun q : TileField (P * 1) × ℝ => 4 * a *
        ‖∑ j, (main_pencil s q.1 q.2 a Z)⁻¹ o j * g j‖ ^ 2) ∘ fun q => (q.1.2, q.2) := by
      funext q
      simp only [Function.uncurry, amp, G, incMain_localG, Function.comp_apply]
    rw [e]
    exact mA.comp mV
  have mresp : Measurable fun q : (p.toTile.Lab × TileField (P * 1)) × ℝ => ‖G q.1 q.2 o o‖ := by
    have e : (fun q : (p.toTile.Lab × TileField (P * 1)) × ℝ => ‖G q.1 q.2 o o‖) =
        (fun q : TileField (P * 1) × ℝ => ‖(main_pencil s q.1 q.2 a Z)⁻¹ o o‖) ∘
          fun q => (q.1.2, q.2) := by
      funext q
      simp only [G, incMain_localG, Function.comp_apply]
    rw [e]
    exact mB.comp mV
  have mS : Measurable (Function.uncurry S) :=
    Measurable.ite (measurableSet_le mresp measurable_const) mamp measurable_const
  have hprob : IsProbabilityMeasure p.toTile.present := ⟨hp.tile.mass⟩
  -- the averages over the law of the tile
  have inner : ∀ {f : p.toTile.Lab × TileField (P * 1) → ℝ → ℝ}, Measurable (Function.uncurry f) →
      (∀ w y, 0 ≤ f w y ∧ f w y ≤ 1) → (∀ w, Integrable (f w) ν) ∧
        Measurable (fun w => ∫ y, f w y ∂ν) ∧
        (∀ w, 0 ≤ ∫ y, f w y ∂ν ∧ ∫ y, f w y ∂ν ≤ 1) := by
    intro f mf hf
    have h1 : ∀ w, Integrable (f w) ν := fun w =>
      incMain_int (mf.comp measurable_prodMk_left) (hf w)
    refine ⟨h1, mf.stronglyMeasurable.integral_prod_right.measurable, fun w =>
      ⟨integral_nonneg fun y => (hf w y).1, ?_⟩⟩
    refine (integral_mono (h1 w) (integrable_const 1) fun y => (hf w y).2).trans_eq ?_
    simp
  obtain ⟨i1, i2, i3⟩ := inner mamp hamp0
  obtain ⟨j1, j2, j3⟩ := inner mS hS0
  have i4 : Integrable (fun w => ∫ y, amp w y ∂ν) p.toTile.present := incMain_int i2 i3
  have j4 : Integrable (fun w => ∫ y, S w y ∂ν) p.toTile.present := incMain_int j2 j3
  have step1 : avg (fun w y => (‖μ w y‖ + (‖Complex.I + ξ * (u ^ (-C₀) : ℝ) * G w y o o‖ ^ 2)⁻¹ +
        if u ^ (-C₀) * ‖G w y o o‖ ≤ u ^ (604 : ℝ) then 1 else 0) * amp w y) ≤
      2 * Cd * u ^ (-604 : ℝ) * avg amp + (2 * Cd + 1) * avg S := by
    have e1 : 2 * Cd * u ^ (-604 : ℝ) * avg amp + (2 * Cd + 1) * avg S =
        ∫ w, (2 * Cd * u ^ (-604 : ℝ) * ∫ y, amp w y ∂ν + (2 * Cd + 1) * ∫ y, S w y ∂ν)
          ∂p.toTile.present := by
      rw [integral_add (i4.const_mul _) (j4.const_mul _), integral_const_mul, integral_const_mul]
    rw [e1]
    refine integral_mono_of_nonneg (ae_of_all _ fun w => integral_nonneg fun y => (hpt w y).1)
      ((i4.const_mul _).add (j4.const_mul _)) (ae_of_all _ fun w => ?_)
    have e2 : 2 * Cd * u ^ (-604 : ℝ) * ∫ y, amp w y ∂ν + (2 * Cd + 1) * ∫ y, S w y ∂ν =
        ∫ y, (2 * Cd * u ^ (-604 : ℝ) * amp w y + (2 * Cd + 1) * S w y) ∂ν := by
      rw [integral_add ((i1 w).const_mul _) ((j1 w).const_mul _), integral_const_mul _ (amp w),
        integral_const_mul _ (S w)]
    beta_reduce
    rw [e2]
    refine integral_mono_of_nonneg (ae_of_all _ fun y => (hpt w y).1)
      (((i1 w).const_mul _).add ((j1 w).const_mul _)) (ae_of_all _ fun y => ?_)
    have h2 := (hpt w y).2
    simp only [hθinv, hiff] at h2
    simp only [hS, hiff]
    exact h2
  -- the law of the tile as the image of the base law and of the cube
  have mPhi : Measurable fun w : (p.Sk × TileField (P * 1)) × (p.J → ℝ) =>
      ((w.1.1, w.2), p.pinMap (fun j => p.amp * w.2 j) w.1) := by
    refine ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk ?_
    refine hp.meas_pin.comp (Measurable.prodMk ?_ measurable_fst)
    exact Measurable.of_eval fun j => ((measurable_pi_apply j).comp measurable_snd).const_mul _
  have image : ∀ {F : p.toTile.Lab × TileField (P * 1) → ℝ}, Measurable F →
      ∫ w, F w ∂p.toTile.present = ∫ v : (p.Sk × TileField (P * 1)) × (p.J → ℝ),
        F ((v.1.1, v.2), p.pinMap (fun j => p.amp * v.2 j) v.1) ∂p.base.prod (cubeLaw p.J) := by
    intro F mF
    rw [hp.present]
    exact integral_map mPhi.aemeasurable mF.aestronglyMeasurable
  have step2 : avg S ≤ 2 * u ^ (-604 : ℝ) * avg amp + 7 * Real.exp (-((D + 3) * u)) := by
    have e1 : avg S = _ := image j2
    have e2 : avg amp = _ := image i2
    rw [e1, e2]
    exact small
  have havg0 : 0 ≤ avg amp := integral_nonneg fun w => (i3 w).1
  have h604 : 0 < u ^ (-604 : ℝ) := hpow _
  have last := mul_le_mul_of_nonneg_left step2 (show 0 ≤ 2 * Cd + 1 by linarith)
  have last' := mul_le_mul_of_nonneg_right y7 havg0
  refine step1.trans ?_
  linarith

/-- The tile with pins in both regimes. -/
theorem pinned_exists : PinnedTileExists fun _ => True := by
  obtain ⟨d, c, hd, hd1, hc, h⟩ := pinned_fine
  obtain ⟨d', c', hd', _, hc', h'⟩ := pinned_literal
  refine ⟨min d d', min c c', lt_min hd hd', (min_le_left _ _).trans hd1, lt_min hc hc', ?_⟩
  intro e D' η a₀ a' he hec hη hη' ha ha'
  obtain ⟨B, hB, h⟩ := h e D' η a₀ a' he (hec.trans (min_le_left _ _)) hη hη' ha ha'
  obtain ⟨B', _, h'⟩ := h' e D' η a₀ a' he (hec.trans (min_le_right _ _)) hη hη' ha ha'
  refine ⟨max B B', lt_max_of_lt_left hB, fun Bch hBch => ?_⟩
  obtain ⟨C, hC, h⟩ := h Bch ((le_max_left _ _).trans hBch)
  obtain ⟨C', _, h'⟩ := h' Bch ((le_max_right _ _).trans hBch)
  refine ⟨max C C', lt_max_of_lt_left hC, fun C₁ hC₁ => ?_⟩
  obtain ⟨m, hm, h⟩ := h C₁ ((le_max_left _ _).trans hC₁)
  obtain ⟨m', _, h'⟩ := h' C₁ ((le_max_right _ _).trans hC₁)
  refine ⟨max m m', lt_max_of_lt_left hm, fun Cn CΘ C₀ W h1 h2 h3 h4 => ?_⟩
  have l := le_max_left m m'
  have l' := le_max_right m m'
  obtain ⟨K, h⟩ := h Cn CΘ C₀ W (l.trans h1) (l.trans h2) (l.trans h3) (l.trans h4)
  obtain ⟨K', h'⟩ := h' Cn CΘ C₀ W (l'.trans h1) (l'.trans h2) (l'.trans h3) (l'.trans h4)
  refine ⟨max K K', fun M E hM hE hE4 hK P _ hP _ => ?_⟩
  by_cases hf : (edgeTile M E η a₀ Bch CΘ C₀).IsFine
  · exact h M E hM (by linarith [min_le_left d d']) hE4 ((le_max_left _ _).trans hK) P hP hf
  · exact h' M E hM (by linarith [min_le_right d d']) hE4 ((le_max_right _ _).trans hK) P hP hf

end AndersonEdge
