module

public import AndersonEdge.Hybrid.Lifted

/-!
# The signed blocks on the physical lattice

§33.2 [sub:hybrid-2]: the factorization `UW_I` of the lifted blocks with the same signs, rank and
`2 → 1` norm, the rank rows of §32.4 [sub:admission-5] on every set of supertiles, and the scaled
norm of the signed sum.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Assign Anderson2D.Spatial Anderson2D.Stage

noncomputable section

namespace AndersonEdge

/-- The factor form (32.3) [eq:L8] of a signed residual `D` on a set of sites in physical units,
with the rank rows of (32.2) [eq:L7] for the cost `b`: the form on a tile of §32 with the tile
replaced by any set, for the physical tiles that are unions of fibers. -/
def BlockFactor {l : ℕ} [NeZero l] {κ : Type} (C u 𝔟 Y b : ℝ) (cell : Site l → κ)
    (Tile : Site l → Prop) (D : Matrix (Site l) (Site l) ℂ) : Prop :=
  ∃ (r : ℕ) (W : Matrix (Site l) (Fin r) ℝ) (sg : Fin r → ℝ), (∀ i, sg i = 1 ∨ sg i = -1) ∧
    D = (W * diagonal sg * Wᵀ).map Complex.ofReal ∧
    (∀ x i, W x i ≠ 0 → Tile x) ∧
    (∀ x z i, W x i ≠ 0 → W z i ≠ 0 → cell x = cell z) ∧
    (b ≤ selAct u → r = 0) ∧ (r : ℝ) ≤ 𝔟 ^ (0.000016 : ℝ) * b ∧
    (b ≤ u * 𝔟 ^ (-(0.0105 : ℝ)) → (r : ℝ) ≤ 𝔟 ^ (-(0.00018 : ℝ)) * b) ∧
    ∀ w : Fin r → ℝ, (∑ x, |(W *ᵥ w) x|) ^ 2 ≤
      C * 𝔟 ^ (bcExp + bjExp) * b / Y * ∑ i, w i ^ 2

variable {Ω : Type} {l l' : ℕ} [NeZero l] [NeZero l']

/-- The sum of the individual ranks of the lifted blocks on the unmarked tiles of a set `S` of
supertiles, §33.2 [sub:hybrid-2]. -/
def SelObj.sRank (W : SelObj Ω l l') (ω : Ω) (S : Finset (Tl W.q)) (M : Finset (Tl W.k)) : ℝ :=
  open Classical in ∑ a ∈ Finset.univ.filter fun a => a ∉ M ∧ ∃ A ∈ S, InSuper W.k W.q A a,
    ∑ j, ((liftMat W.a₀ (W.Bl ω j a)).rank : ℝ)

/-- The entries of the lifted block of (33.1) [eq:L11]. -/
private lemma factor_entry (a₀ : ZMod l → ZMod l') (T : Matrix (Site l') (Site l') ℂ)
    (x y : Site l) :
    liftMat a₀ T x y = ((fibreCard a₀ (fibreSite a₀ x) : ℂ))⁻¹ *
      T (fibreSite a₀ x) (fibreSite a₀ y) * ((fibreCard a₀ (fibreSite a₀ y) : ℂ))⁻¹ := by
  simp only [liftMat, liftU, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  simp [ite_mul, mul_ite]

/-- The factorization of a lifted block uses `UW_I` with the same signs and rank, and the `2 → 1`
norm is unchanged, §33.2 [sub:hybrid-2]. -/
theorem factor_lift {a₀ : ZMod l → ZMod l'} (ha : Function.Surjective a₀) {κ : Type}
    {C u 𝔟 Y b : ℝ} {cell : Site l' → κ} {Tile : Site l' → Prop}
    {D : Matrix (Site l') (Site l') ℂ} (hD : BlockFactor C u 𝔟 Y b cell Tile D) :
    BlockFactor C u 𝔟 Y b (fun x => cell (fibreSite a₀ x)) (fun x => Tile (fibreSite a₀ x))
      (liftMat a₀ D) := by
  obtain ⟨r, W, sg, hsg, hDW, htile, hcell, h0, h1, h2, h3⟩ := hD
  obtain ⟨V, hV⟩ : ∃ V : Matrix (Site l) (Fin r) ℝ, V = Matrix.of fun x i =>
      W (fibreSite a₀ x) i / fibreCard a₀ (fibreSite a₀ x) := ⟨_, rfl⟩
  have hne : ∀ x i, V x i ≠ 0 → W (fibreSite a₀ x) i ≠ 0 := fun x i h h' =>
    h (by rw [hV, of_apply, h', zero_div])
  refine ⟨r, V, sg, hsg, ?_, fun x i h => htile _ i (hne x i h),
    fun x z i hx hz => hcell _ _ i (hne x i hx) (hne z i hz), h0, h1, h2, fun w => ?_⟩
  · ext x y
    have e : (V * diagonal sg * Vᵀ) x y = (fibreCard a₀ (fibreSite a₀ x) : ℝ)⁻¹ *
        (W * diagonal sg * Wᵀ) (fibreSite a₀ x) (fibreSite a₀ y) *
          (fibreCard a₀ (fibreSite a₀ y) : ℝ)⁻¹ := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_diagonal, mul_diagonal, transpose_apply, transpose_apply, hV, of_apply, of_apply]
      ring
    rw [factor_entry, hDW, map_apply, map_apply, e]
    push_cast
    ring
  · have e : ∀ x, (V *ᵥ w) x = liftDiag a₀ (W *ᵥ w) x := fun x => by
      simp only [hV, mulVec, dotProduct, of_apply, liftDiag, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h := (lift_fibre_sum ha (W *ᵥ w) Finset.univ).2.1
    simp only [Finset.mem_univ, Finset.filter_true] at h
    simp only [e, h]
    exact h3 w

omit [NeZero l] [NeZero l'] in
/-- The cell of a site in the lifted partition is the cell of its image, §33.2 [sub:hybrid-2]. -/
private lemma factor_lifted_cell (a₀ : ZMod l → ZMod l') (cg : CellGrid l') :
    (liftCells a₀ cg).cell = fun x => cg.cell (fibreSite a₀ x) := by
  funext x
  simp only [CellGrid.cell, liftCells, fibreSite]

/-- (32.3) [eq:L8] on the physical lattice for every stage and tile, with the lifted cells,
§33.2 [sub:hybrid-2]. -/
theorem hybrid_factor {C : ℝ} {W : SelObj Ω l l'} (hR : SelResid C W)
    (ha : Function.Surjective W.a₀) {ω : Ω} (hω : ω ∈ W.A) (j : Fin W.nl) (a : Tl W.k) :
    BlockFactor C W.u (glueBase W.u) W.m.im (W.bp ω j a) (liftCells W.a₀ (W.cg j)).cell
      (W.Above a) (liftMat W.a₀ (W.Bl ω j a)) := by
  have h : BlockFactor C W.u (glueBase W.u) W.m.im (W.bp ω j a) (W.cg j).cell
      (InTile l' W.k a) (W.Bl ω j a) := hR.factor ω hω j a
  rw [factor_lifted_cell]
  exact factor_lift ha h

/-- The columns of a factor, before (42.1) [eq:L35]: if `‖Wv‖₁² ≤ t‖v‖²` for all `v`, the squared
first norms of the `r` columns sum to at most `rt`. -/
theorem factor_columns {ι : Type} [Fintype ι] {r : ℕ} {t : ℝ} (W : Matrix ι (Fin r) ℝ)
    (hW : ∀ v : Fin r → ℝ, (∑ x, |(W *ᵥ v) x|) ^ 2 ≤ t * ∑ i, v i ^ 2) :
    ∑ i, (∑ x, |W x i|) ^ 2 ≤ r * t := by
  have h : ∀ i, (∑ x, |W x i|) ^ 2 ≤ t := fun i => by
    have h1 := hW (Pi.single i 1)
    have e : ∑ k, (Pi.single i 1 : Fin r → ℝ) k ^ 2 = 1 := by
      simp [Pi.single_apply]
    rw [e, mul_one, mulVec_single_one] at h1
    exact h1
  refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The rank of a sum of two matrices is at most the sum of the ranks, §33.2 [sub:hybrid-2]. -/
private lemma factor_rank_add {n : Type} [Finite n] (A B : Matrix n n ℂ) :
    (A + B).rank ≤ A.rank + B.rank := by
  have := Fintype.ofFinite n
  have e : ∀ M : Matrix n n ℂ, M.rank = Module.finrank ℂ (LinearMap.range M.mulVecLin) :=
    fun M => by rw [Matrix.range_mulVecLin, Matrix.finrank_span_range_col]
  rw [e, e, e, mulVecLin_add]
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rintro _ ⟨v, rfl⟩
  exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩

/-- The rank of a finite sum of matrices is at most the sum of the ranks, §33.2 [sub:hybrid-2]. -/
private lemma factor_rank_sum {ι n : Type} [Finite n] (s : Finset ι) (A : ι → Matrix n n ℂ) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.rank_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (factor_rank_add _ _).trans (Nat.add_le_add_left ih _)

/-- The rank rows on the physical lattice, §33.2 [sub:hybrid-2] and §33.6 [sub:hybrid-6], for every
mask and every set of supertiles: the individual ranks and the rank of the sum are at most
`𝔟^{.000016}B(S)`, and at most `𝔟^{−.00018}B(S)` when the endpoint charges on the unmarked tiles of
`S` are at most `u𝔟^{−.0105}`. -/
theorem hybrid_rank {C : ℝ} {W : SelObj Ω l l'} (hR : SelResid C W)
    (ha : Function.Surjective W.a₀) {ω : Ω} (hω : ω ∈ W.A) (S : Finset (Tl W.q))
    (M : Finset (Tl W.k)) : open Classical in
    let U := Finset.univ.filter fun a => a ∉ M ∧ ∃ A ∈ S, InSuper W.k W.q A a
    ((∑ a ∈ U, ∑ j, liftMat W.a₀ (W.Bl ω j a)).rank : ℝ) ≤ W.sRank ω S M ∧
      W.sRank ω S M ≤ glueBase W.u ^ (0.000016 : ℝ) * W.BS ω S ∧
      ((∀ a ∈ U, ∀ j, W.bp ω j a ≤ W.u * glueBase W.u ^ (-(0.0105 : ℝ))) →
        W.sRank ω S M ≤ glueBase W.u ^ (-(0.00018 : ℝ)) * W.BS ω S) := by
  classical
  intro U
  have e : W.sRank ω S M = ∑ a ∈ U, ∑ j, ((W.Bl ω j a).rank : ℝ) := by
    unfold SelObj.sRank
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by
      rw [(lift_algebra ha).2.2.2.2]
  refine ⟨?_, ?_, ?_⟩
  · have h : (∑ a ∈ U, ∑ j, liftMat W.a₀ (W.Bl ω j a)).rank ≤
        ∑ a ∈ U, ∑ j, (liftMat W.a₀ (W.Bl ω j a)).rank :=
      (factor_rank_sum _ _).trans (Finset.sum_le_sum fun a _ => factor_rank_sum _ _)
    unfold SelObj.sRank
    exact_mod_cast h
  · rw [e]
    exact (hR.rank ω hω S M).1
  · rw [e]
    exact (hR.rank ω hω S M).2

end AndersonEdge
