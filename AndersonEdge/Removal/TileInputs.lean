module

public import AndersonEdge.Removal.Experiment
public import AndersonEdge.Removal.Inputs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# From tile bounds to the hypotheses of Proposition 29

The local incident average of a tile law and the bounds (44.3)–(44.5) give the hypotheses of the
abstract Proposition 29 [pr:decay], in the unit of the contact lattice. The three cases are the law
of §44, the law of §§60, 65 at bounded shifted energy, and the late law of §66.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission

/-! ### Scales -/

/-- `P = u^{0.9}` with `u = M(4 - |E|) + log M/(4π)` (§44.1). -/
def edgeP (M E : ℝ) : ℝ := edgeU M E ^ (9 / 10 : ℝ)

/-- `h = √(u/M)` (§3). -/
def edgeMesh (M E : ℝ) : ℝ := Real.sqrt (edgeU M E / M)

/-- `P_*`: an even integer within two of `100 √M` (§44.1). -/
def IsPitch (M : ℝ) (P : ℕ) : Prop := Even P ∧ |(P : ℝ) - 100 * Real.sqrt M| ≤ 2

/-- The parameters of the tile law of §44 at the energy `E`: `v = u`, `p = σ = e^{-P}`, densities at
most `e^{ηP}`, central shifts up to `u³ A_*` with `A_* = u^{-C₀}`. -/
def edgeTile (M E η a₀ Bch CΘ C₀ : ℝ) : TileScale where
  M := M
  E := E
  v := edgeU M E
  p := Real.exp (-edgeP M E)
  Λ := Real.exp (η * edgeP M E)
  R := edgeU M E ^ 3 * edgeU M E ^ (-C₀)
  a₀ := a₀
  Bch := Bch
  CΘ := CΘ
  p' := 0
  σ' := 0
  Λ' := 1
  rc := ⌈8 * Real.sqrt M⌉₊

/-- `h_k⁻¹ = ⌈e^{Ak}⌉` (§64). -/
def meshInv (A k : ℝ) : ℕ := ⌈Real.exp (A * k)⌉₊

/-- The energy `4 + a²(c_a - u)` with `c_a = log(1/a)/(2π)` at the mesh `a` (§§60, 64–66). -/
def meshEnergy (a u : ℝ) : ℝ := 4 + a ^ 2 * (Real.log (1 / a) / (2 * Real.pi) - u)

/-- The parameters of the tile law of §60 at mesh `h_k` and bounded shifted energy `u`: `v = k²`,
`p = σ = e^{-k^{0.9}}`, densities at most `e^{k^{0.85}}`, central shifts up to `k³ A_*` with
`A_* = k^{-C₀}`. -/
def nearTile (A k u a₀ Bch CΘ C₀ : ℝ) : TileScale where
  M := (meshInv A k : ℝ) ^ 2
  E := meshEnergy (meshInv A k : ℝ)⁻¹ u
  v := k ^ 2
  p := Real.exp (-k ^ (9 / 10 : ℝ))
  Λ := Real.exp (k ^ (17 / 20 : ℝ))
  R := k ^ 3 * k ^ (-C₀)
  a₀ := a₀
  Bch := Bch
  CΘ := CΘ
  p' := 0
  σ' := 0
  Λ' := 1
  rc := 8 * meshInv A k

/-- The parameters of the late law of §66.1 at mesh `a` and shifted energy `u`: full variance,
`v = u²`, `p = σ = e^{-100 P}`, `P = u^{0.9}`, densities at most `e^{ηP}`, central shifts up to
`u³ A_*` with `A_* = u^{-C₀}`. -/
def growTile (a u η a₀ Bch CΘ C₀ : ℝ) : TileScale where
  M := (a ^ 2)⁻¹
  E := meshEnergy a u
  v := u ^ 2
  p := Real.exp (-(100 * u ^ (9 / 10 : ℝ)))
  Λ := Real.exp (η * u ^ (9 / 10 : ℝ))
  R := u ^ 3 * u ^ (-C₀)
  a₀ := a₀
  Bch := Bch
  CΘ := CΘ
  p' := 0
  σ' := 0
  Λ' := 1
  rc := ⌈8 / a⌉₊

/-- `τ = e^{-s_*}`, `s_* = 1000 B₀ (T + log (10 N²))` (§44.3). -/
def edgeTau (B₀ T : ℝ) (N : ℕ) : ℝ := Real.exp (-(1000 * B₀ * (T + Real.log (10 * (N : ℝ) ^ 2))))

section Elimination

open ProbabilityTheory Matrix Anderson2D Anderson2D.Variation Anderson2D.Sampling
open scoped ENNReal ComplexOrder

/-! ### Linear systems -/

/-- Passivity: for a solution of `(R + Z) v = c` with hermitian `R` and a complex symmetric exterior
term `Z` that dominates the source `g`, the source pairing is at most `-Im (v* ⬝ c)`. -/
private theorem tileInputs_dissipation {ι : Type*} [Fintype ι]
    {R Z : Matrix ι ι ℂ} {g v c : ι → ℂ} (hR : Rᴴ = R) (hZ : Zᵀ = Z)
    (hP : ((2 * Complex.I)⁻¹ • (Zᴴ - Z) - vecMulVec g (star g)).PosSemidef)
    (hv : (R + Z) *ᵥ v = c) : ‖g ⬝ᵥ v‖ ^ 2 ≤ -(star v ⬝ᵥ c).im := by
  have h1 := hP.dotProduct_mulVec_nonneg (star v)
  rw [star_star] at h1
  set w : ℂ := v ⬝ᵥ (Z *ᵥ star v) with hw
  have h2 : v ⬝ᵥ (Zᴴ *ᵥ star v) = star w := by
    rw [hw, ← star_dotProduct_star, star_mulVec, star_star, ← dotProduct_mulVec]
  have h3 : v ⬝ᵥ (vecMulVec g (star g) *ᵥ star v) = ((‖g ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := by
    have e1 : star g ⬝ᵥ star v = star (g ⬝ᵥ v) := by
      rw [star_dotProduct_star, dotProduct_comm]
    rw [vecMulVec_mulVec, e1, dotProduct_smul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, dotProduct_comm v g, Complex.star_def, Complex.mul_conj']
    push_cast
    ring
  have h4 : (2 * Complex.I)⁻¹ * (star w - w) = ((-w.im : ℝ) : ℂ) := by
    have : star w - w = -(2 * Complex.I) * (w.im : ℂ) := by
      apply Complex.ext <;> simp
      ring
    rw [this]
    push_cast
    field_simp
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, sub_mulVec, dotProduct_sub, h2,
    h3, ← hw, smul_eq_mul, h4, ← Complex.ofReal_sub, Complex.zero_le_real] at h1
  have h5 : w = star v ⬝ᵥ (Z *ᵥ v) := by
    rw [hw, dotProduct_mulVec, ← mulVec_transpose, hZ, dotProduct_comm]
  have h6 : (star v ⬝ᵥ (R *ᵥ v)).im = 0 :=
    (show R.IsHermitian from hR).im_star_dotProduct_mulVec_self v
  have h7 : (star v ⬝ᵥ c).im = w.im := by
    rw [← hv, add_mulVec, dotProduct_add, Complex.add_im, h6, zero_add, h5]
  rw [h7]
  linarith

/-- The inverse on a tile with a passive exterior term and a dissipation `a` at the site `o`: the
transmitted source is at most `Im G_oo - a |G_oo|²`. -/
private theorem tileInputs_amp {ι : Type*} [Fintype ι] [DecidableEq ι] {H Z : Matrix ι ι ℂ}
    {g : ι → ℂ} (hH : Hᴴ = H) (hHt : Hᵀ = H) (hZ : Zᵀ = Z)
    (hP : ((2 * Complex.I)⁻¹ • (Zᴴ - Z) - vecMulVec g (star g)).PosSemidef) (o : ι) (a : ℝ)
    (G : Matrix ι ι ℂ)
    (hG : G = (H - Complex.I • diagonal (fun i => if i = o then (a : ℂ) else 0) + Z)⁻¹) :
    ‖∑ j, G o j * g j‖ ^ 2 ≤ (G o o).im - a * ‖G o o‖ ^ 2 := by
  set M := H - Complex.I • diagonal (fun i => if i = o then (a : ℂ) else 0) + Z with hM
  by_cases h : IsUnit M.det
  swap
  · have h0 : G = 0 := by rw [hG, nonsing_inv_apply_not_isUnit _ h]
    simp [h0]
  set v : ι → ℂ := G *ᵥ Pi.single o 1 with hv
  have hMv : M *ᵥ v = Pi.single o 1 := by
    rw [hv, hG, mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec]
  have hvj : ∀ j, v j = G j o := fun j => by simp [hv]
  have hMs : Mᵀ = M := by
    rw [hM, transpose_add, transpose_sub, transpose_smul, diagonal_transpose, hHt, hZ]
  have hGs : Gᵀ = G := by rw [hG, transpose_nonsing_inv, hMs]
  have hrow : ∑ j, G o j * g j = g ⬝ᵥ v := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hvj, mul_comm, ← transpose_apply G j o, hGs]
  have hsys : (H + Z) *ᵥ v = Pi.single o 1 + Pi.single o (Complex.I * a * v o) := by
    have : H + Z = M + Complex.I • diagonal (fun i => if i = o then (a : ℂ) else 0) := by
      rw [hM]; abel
    rw [this, add_mulVec, hMv, smul_mulVec]
    congr 1
    funext j
    rw [Pi.smul_apply, mulVec_diagonal]
    by_cases hj : j = o
    · subst hj; simp [mul_assoc]
    · simp [hj]
  have key := tileInputs_dissipation hH hZ hP hsys
  have e : -(star v ⬝ᵥ (Pi.single o 1 + Pi.single o (Complex.I * a * v o))).im =
      (v o).im - a * ‖v o‖ ^ 2 := by
    rw [dotProduct_add, dotProduct_single, dotProduct_single, mul_one, Pi.star_apply,
      Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.add_im, Complex.mul_im, Complex.mul_re]
    ring
  rw [hrow, ← hvj o]
  exact key.trans_eq e

/-- Elimination of a set of sites whose exterior matrix `Q = R₀ - iD` is invertible: the exterior
term `-R Q⁻¹ Rᵀ` is complex symmetric and dominates the source of the column `x₀`. -/
private theorem tileInputs_passive {T X : Type*} [Fintype X] [DecidableEq X] (R : Matrix T X ℂ)
    (hR : Rᴴ = Rᵀ) (Q : Matrix X X ℂ) (d : X → ℝ)
    (hd : ∀ x, 0 ≤ d x) (x0 : X) (hQs : Qᵀ = Q)
    (hQ : Qᴴ - Q = (2 * Complex.I) • diagonal (fun x => (d x : ℂ))) (hu : IsUnit Q.det)
    (g : T → ℂ) (hg : g = fun t => (Real.sqrt (d x0) : ℂ) * (R * Q⁻¹) t x0) :
    (-(R * Q⁻¹ * Rᵀ))ᵀ = -(R * Q⁻¹ * Rᵀ) ∧
      ((2 * Complex.I)⁻¹ • ((-(R * Q⁻¹ * Rᵀ))ᴴ - -(R * Q⁻¹ * Rᵀ)) -
        vecMulVec g (star g)).PosSemidef := by
  set P := Q⁻¹ with hP
  have hPt : Pᵀ = P := by rw [hP, transpose_nonsing_inv, hQs]
  have h1 : P * Q = 1 := nonsing_inv_mul _ hu
  have h4 : Qᴴ * Pᴴ = 1 := by rw [← conjTranspose_mul, h1, conjTranspose_one]
  have h5 : P - Pᴴ = P * ((2 * Complex.I) • diagonal (fun x => (d x : ℂ))) * Pᴴ := by
    rw [← hQ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc P Qᴴ Pᴴ, h4, Matrix.mul_one, h1,
      Matrix.one_mul]
  have hRt : (Rᵀ)ᴴ = R := by
    ext t x
    have := congrFun (congrFun hR x) t
    simpa [conjTranspose_apply] using this
  refine ⟨by rw [transpose_neg, transpose_mul, transpose_mul, transpose_transpose, hPt,
    Matrix.mul_assoc], ?_⟩
  have h6 : (2 * Complex.I)⁻¹ • ((-(R * P * Rᵀ))ᴴ - -(R * P * Rᵀ)) =
      (R * P) * diagonal (fun x => (d x : ℂ)) * (R * P)ᴴ := by
    have e1 : (R * P * Rᵀ)ᴴ = R * Pᴴ * Rᵀ := by
      rw [conjTranspose_mul, conjTranspose_mul, hRt, hR, Matrix.mul_assoc]
    have e2 : (-(R * P * Rᵀ))ᴴ - -(R * P * Rᵀ) = R * (P - Pᴴ) * Rᵀ := by
      rw [conjTranspose_neg, e1, Matrix.mul_sub, Matrix.sub_mul]
      abel
    have e3 : (R * P)ᴴ = Pᴴ * Rᵀ := by rw [conjTranspose_mul, hR]
    rw [e2, h5, e3, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero), one_smul]
    simp only [Matrix.mul_assoc]
  have h7 : vecMulVec g (star g) =
      (R * P) * diagonal (fun x => ((Pi.single x0 (d x0) : X → ℝ) x : ℂ)) * (R * P)ᴴ := by
    ext t t'
    have hs : (Real.sqrt (d x0) : ℂ) * (Real.sqrt (d x0) : ℂ) = (d x0 : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd x0)]
    rw [Matrix.mul_apply, Finset.sum_eq_single x0]
    · rw [mul_diagonal, vecMulVec_apply, hg, conjTranspose_apply, Pi.star_apply, star_mul',
        Complex.star_def, Complex.conj_ofReal, Pi.single_eq_same, ← hs]
      ring
    · intro x _ hx
      rw [mul_diagonal, Pi.single_eq_of_ne hx]
      simp
    · simp
  rw [h6, h7, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  refine (PosSemidef.diagonal fun x => ?_).mul_mul_conjTranspose_same _
  simp only [Pi.zero_apply, sub_nonneg, Complex.real_le_real]
  by_cases hx : x = x0
  · subst hx; simp
  · rw [Pi.single_eq_of_ne hx]; exact hd x

/-- Elimination of the indices outside the range of `ι`: the two blocks of the inverse on the rows
of `ι`, through the matrix `Q` on the eliminated indices. -/
private theorem tileInputs_block {V T : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [DecidableEq T] (ι : T → V) (hι : Function.Injective ι) [DecidablePred (· ∈ Set.range ι)]
    (N : Matrix V V ℂ) (R : Matrix T ↥(Set.range ι)ᶜ ℂ)
    (Q : Matrix ↥(Set.range ι)ᶜ ↥(Set.range ι)ᶜ ℂ) (D : Matrix T T ℂ)
    (hR : ∀ t (x : ↥(Set.range ι)ᶜ), N (ι t) x.val = R t x)
    (hRt : ∀ t (x : ↥(Set.range ι)ᶜ), N x.val (ι t) = R t x)
    (hQ : ∀ x x' : ↥(Set.range ι)ᶜ, N x.val x'.val = Q x x')
    (hD : ∀ t t', N (ι t) (ι t') = D t t') (hu : IsUnit Q.det) :
    (∀ t t', N⁻¹ (ι t) (ι t') = (D + -(R * Q⁻¹ * Rᵀ))⁻¹ t t') ∧
      ∀ t (x : ↥(Set.range ι)ᶜ),
        N⁻¹ (ι t) x.val = -((D + -(R * Q⁻¹ * Rᵀ))⁻¹ * (R * Q⁻¹)) t x := by
  classical
  set e : T ⊕ ↥(Set.range ι)ᶜ ≃ V :=
    ((Equiv.ofInjective ι hι).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range ι))
    with he
  have e1 : ∀ t, e (Sum.inl t) = ι t := fun t => by simp [e]
  have e2 : ∀ x : ↥(Set.range ι)ᶜ, e (Sum.inr x) = x := fun x => by simp [e]
  set P := D + -(R * Q⁻¹ * Rᵀ) with hP
  let := Matrix.invertibleOfIsUnitDet Q hu
  have hdet : N.det = Q.det * P.det := by
    rw [← det_submatrix_equiv_self e]
    have : N.submatrix e e = fromBlocks D R Rᵀ Q := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [e1, e2, hD, hR, hQ, hRt]
    rw [this, det_fromBlocks₂₂, invOf_eq_nonsing_inv, hP, sub_eq_add_neg]
  by_cases hPu : IsUnit P.det
  swap
  · have hN : ¬ IsUnit N.det := by
      rw [hdet, IsUnit.mul_iff]; exact fun h => hPu h.2
    simp [nonsing_inv_apply_not_isUnit _ hN, nonsing_inv_apply_not_isUnit _ hPu]
  have hN : IsUnit N.det := hdet ▸ hu.mul hPu
  have hsum : ∀ f : V → ℂ, ∑ v, f v = (∑ t, f (ι t)) + ∑ x : ↥(Set.range ι)ᶜ, f x := fun f => by
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    simp only [e1, e2]
  have hkey : ∀ u v, ∑ w, N⁻¹ u w * N w v = if u = v then 1 else 0 := fun u v => by
    have := congrFun (congrFun (nonsing_inv_mul N hN) u) v
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  set X : Matrix T T ℂ := Matrix.of fun t t' => N⁻¹ (ι t) (ι t') with hX
  set Y : Matrix T ↥(Set.range ι)ᶜ ℂ := Matrix.of fun t x => N⁻¹ (ι t) x.val with hY
  have h1 : X * R + Y * Q = 0 := by
    ext t x
    have := hkey (ι t) x.val
    rw [hsum, ite_eq_right (fun h => x.property ⟨t, h⟩)] at this
    simpa only [hR, hQ, Matrix.add_apply, Matrix.mul_apply, hX, hY, Matrix.of_apply,
      Matrix.zero_apply] using this
  have h2 : X * D + Y * Rᵀ = 1 := by
    ext t t'
    have := hkey (ι t) (ι t')
    rw [hsum] at this
    simpa only [hD, hRt, hι.eq_iff, Matrix.add_apply, Matrix.mul_apply, hX, hY, Matrix.of_apply,
      Matrix.one_apply, Matrix.transpose_apply] using this
  have h3 : Y = -(X * (R * Q⁻¹)) := by
    have h4 : Y * Q = -(X * R) := eq_neg_of_add_eq_zero_right h1
    calc Y = Y * Q * Q⁻¹ := by rw [Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = -(X * (R * Q⁻¹)) := by rw [h4, Matrix.neg_mul, Matrix.mul_assoc]
  have h5 : X * P = 1 := by
    rw [hP, Matrix.mul_add, Matrix.mul_neg, ← h2, h3, Matrix.neg_mul]
    simp only [Matrix.mul_assoc]
  have h6 : P⁻¹ = X := inv_eq_left_inv h5
  refine ⟨fun t t' => by rw [h6]; rfl, fun t x => ?_⟩
  rw [h6]
  exact congrFun (congrFun h3 t) x

/-- Rows of a unitary matrix: an off-diagonal entry is at most the defect of the diagonal one. -/
private theorem tileInputs_rows {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) {i j : ι} (hij : i ≠ j) : ‖S i j‖ ^ 2 ≤ 1 - ‖S i i‖ ^ 2 := by
  have h1 : ∑ j, ‖S i j‖ ^ 2 = 1 := by
    have h := congrFun (congrFun (mem_unitaryGroup_iff.1 hS) i) i
    simp only [Matrix.mul_apply, star_apply, Matrix.one_apply_eq] at h
    have h2 : ∀ j, S i j * star (S i j) = ((‖S i j‖ ^ 2 : ℝ) : ℂ) := fun j => by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    simp only [h2] at h
    exact_mod_cast h
  have h3 := Finset.add_le_sum (f := fun j => ‖S i j‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i) (Finset.mem_univ j) hij
  linarith

/-- Squared chords are between zero and `N²`, and vanish on the diagonal. -/
private theorem tileInputs_chord (N : ℕ) [NeZero N] (x y : Site N) :
    0 ≤ chordSq N x y ∧ chordSq N x y ≤ (N : ℝ) ^ 2 ∧ chordSq N x x = 0 := by
  have key : ∀ u v : ℝ, (Real.cos u - Real.cos v) ^ 2 + (Real.sin u - Real.sin v) ^ 2 ≤ 4 := by
    intro u v
    nlinarith [Real.sin_sq_add_cos_sq u, Real.sin_sq_add_cos_sq v, sq_nonneg (Real.cos u +
      Real.cos v), sq_nonneg (Real.sin u + Real.sin v)]
  refine ⟨?_, ?_, ?_⟩
  · simp only [chordSq]; positivity
  · simp only [chordSq]
    have h1 := key (2 * Real.pi * (x.1.val : ℝ) / N) (2 * Real.pi * (y.1.val : ℝ) / N)
    have h2 := key (2 * Real.pi * (x.2.val : ℝ) / N) (2 * Real.pi * (y.2.val : ℝ) / N)
    have h3 : 8 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  · simp [chordSq]

/-- The mean update coefficient of the reflection `1 + p(S - 1)`, times a transmission that is at
most `1 - |S|²`, is at most `2/p`. -/
private theorem tileInputs_mean_amp {ν : Measure ℝ} [IsProbabilityMeasure ν] {β p : ℝ}
    (hβ : 0 < β) (hp : 0 < p) (hp1 : p ≤ 1) {S : ℂ} {T : ℝ} (hT0 : 0 ≤ T)
    (hT : T ≤ 1 - ‖S‖ ^ 2) : ‖closeMean ν β (1 + (p : ℂ) * (S - 1))‖ * T ≤ 2 / p := by
  have hS : ‖S‖ ≤ 1 := by nlinarith [norm_nonneg S]
  set z : ℂ := 1 + (p : ℂ) * (S - 1) with hz
  have hz1 : ‖z‖ ≤ (1 - p) + p * ‖S‖ := by
    have : z = ((1 - p : ℝ) : ℂ) + (p : ℂ) * S := by rw [hz]; push_cast; ring
    rw [this]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_of_nonneg (by linarith), Complex.norm_of_nonneg hp.le]
  have hz2 : ‖z‖ ≤ 1 := by nlinarith
  have hz3 : ‖z‖ ^ 2 ≤ (1 - p) + p * ‖S‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hz1 2).trans ?_
    nlinarith [mul_nonneg (mul_nonneg hp.le (sub_nonneg.2 hp1)) (sq_nonneg (1 - ‖S‖))]
  by_cases h : ‖z‖ = 1
  · rw [closeMean, ite_eq_left h, norm_zero, zero_mul]; positivity
  have hlt : ‖z‖ < 1 := lt_of_le_of_ne hz2 h
  have hμ : ‖closeMean ν β z‖ ≤ 1 / (1 - ‖z‖) := by
    rw [closeMean, ite_eq_right h]
    have hpt : ∀ y, ‖closeGamma z (closePhase β y)‖ ≤ 1 / (1 - ‖z‖) := fun y => by
      have hw := norm_closePhase hβ y
      have hden : 1 - ‖z‖ ≤ ‖1 - z * closePhase β y‖ := by
        have := norm_sub_norm_le (1 : ℂ) (z * closePhase β y)
        rw [norm_one, norm_mul, hw, mul_one] at this
        linarith
      rw [closeGamma, norm_div, hw]
      exact one_div_le_one_div_of_le (by linarith) hden
    have := norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all _ hpt)
    rwa [probReal_univ, mul_one] at this
  refine (mul_le_mul_of_nonneg_right hμ hT0).trans ?_
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by linarith) hp]
  have : p * T ≤ 1 - ‖z‖ ^ 2 := by nlinarith
  nlinarith [norm_nonneg z]

/-! ### Measurability -/

/-- The determinant of a measurably parametrised complex matrix is measurable. -/
private theorem tileInputs_meas_det {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    (M : α → Matrix ι ι ℂ) (hM : ∀ i j, Measurable fun x => M x i j) :
    Measurable fun x => (M x).det := by
  simp only [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    measurable_const.mul (Finset.measurable_prod _ fun i _ => hM _ _)

/-- The entries of the inverse of a measurably parametrised complex matrix are measurable. -/
private theorem tileInputs_meas_inv {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    (M : α → Matrix ι ι ℂ) (hM : ∀ i j, Measurable fun x => M x i j) (i j : ι) :
    Measurable fun x => (M x)⁻¹ i j := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine (tileInputs_meas_det M hM).inv.mul (tileInputs_meas_det _ fun a c => ?_)
  by_cases h : a = j
  · simp [Matrix.updateRow_apply, h]
  · simp only [Matrix.updateRow_apply, h, ite_false]
    exact hM a c

/-- The mean update coefficient is measurable in the reflection. -/
private theorem tileInputs_meas_closeMean (ν : Measure ℝ) [SFinite ν] (β : ℝ) :
    Measurable (closeMean ν β) := by
  unfold closeMean
  refine Measurable.ite (measurableSet_eq_fun measurable_norm measurable_const) measurable_const ?_
  have h : Measurable fun w : ℂ × ℝ => closeGamma w.1 (closePhase β w.2) := by
    unfold closeGamma closePhase
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

/-- An extension by zero of a measurably parametrised function is measurable. -/
private theorem tileInputs_meas_extend {α ι V : Type*} [MeasurableSpace α] (κ : ι → V)
    (hκ : Function.Injective κ) (f : α → ι → ℝ) (hf : ∀ z, Measurable fun a => f a z) (x : V) :
    Measurable fun a => Function.extend κ (f a) 0 x := by
  by_cases h : ∃ z, κ z = x
  · obtain ⟨z, rfl⟩ := h
    simp only [hκ.extend_apply]
    exact hf z
  · simp only [Function.extend_apply' _ _ _ h]
    exact measurable_const

/-! ### Product measures -/

/-- The image of a product law under an injective choice of coordinates is the product law. -/
private theorem tileInputs_pi_map_comp {α γ β : Type*} [Fintype α] [Fintype γ] [MeasurableSpace β]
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

/-- Absolute continuity passes to finite powers. -/
private theorem tileInputs_pi_ac_fin {β : Type*} [MeasurableSpace β] {μ ν : Measure β}
    [IsProbabilityMeasure μ] [SigmaFinite ν] (h : μ ≪ ν) (n : ℕ) :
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
private theorem tileInputs_pi_ac {α β : Type*} [Fintype α] [MeasurableSpace β] {μ ν : Measure β}
    [IsProbabilityMeasure μ] [SigmaFinite ν] (h : μ ≪ ν) :
    (Measure.pi fun _ : α => μ) ≪ Measure.pi fun _ : α => ν := by
  have h1 := measurePreserving_piCongrLeft (fun _ : α => μ) (Fintype.equivFin α).symm
  have h2 := measurePreserving_piCongrLeft (fun _ : α => ν) (Fintype.equivFin α).symm
  rw [← h1.map_eq, ← h2.map_eq]
  exact (tileInputs_pi_ac_fin h _).map (MeasurableEquiv.measurable _)

/-- Independent Gaussian coordinates in two indices. -/
private theorem tileInputs_curry {α β : Type*} [Fintype α] [Fintype β] :
    (Measure.pi fun _ : α => Measure.pi fun _ : β => gaussianReal 0 1).map
        (fun z (i : α × β) => z i.1 i.2) = Measure.pi fun _ : α × β => gaussianReal 0 1 := by
  refine (Measure.pi_eq fun S hS => ?_).symm
  have hm : Measurable fun (z : α → β → ℝ) (i : α × β) => z i.1 i.2 :=
    Measurable.of_eval fun i => (measurable_pi_apply i.2).comp (measurable_pi_apply i.1)
  rw [Measure.map_apply hm (.univ_pi hS)]
  have : (fun (z : α → β → ℝ) (i : α × β) => z i.1 i.2) ⁻¹' Set.univ.pi S =
      Set.univ.pi fun a => Set.univ.pi fun b => S (a, b) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi, Prod.forall]
  rw [this, Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [Fintype.prod_prod_type]

/-- The product standard Gaussian is absolutely continuous with respect to Lebesgue measure. -/
private theorem tileInputs_gauss_ac (α : Type*) [Fintype α] :
    (Measure.pi fun _ : α => gaussianReal 0 1) ≪ (volume : Measure (α → ℝ)) := by
  rw [volume_pi]
  exact tileInputs_pi_ac (gaussianReal_absolutelyContinuous 0 one_ne_zero)

/-- A matrix with independent Gaussian diagonal entries is almost surely invertible. -/
private theorem tileInputs_det_ae {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (f : ι → α) (C : Matrix ι ι ℂ) {M : ℝ} (hM : 0 < M) (E : ℝ) :
    ∀ᵐ x ∂(Measure.pi fun _ : α => gaussianReal 0 1),
      (diagonal (fun i => ((x (f i) / Real.sqrt M - E : ℝ) : ℂ)) + C).det ≠ 0 := by
  classical
  have hsM : Real.sqrt M ≠ 0 := (Real.sqrt_pos.2 hM).ne'
  set Z : Set (α → ℝ) :=
    {x | (diagonal (fun i => ((x (f i) / Real.sqrt M - E : ℝ) : ℂ)) + C).det = 0} with hZ
  have hZm : MeasurableSet Z := by
    have : Continuous fun x : α → ℝ =>
        (diagonal (fun i => ((x (f i) / Real.sqrt M - E : ℝ) : ℂ)) + C).det :=
      Continuous.matrix_det ((Continuous.matrix_diagonal (continuous_pi fun i =>
        Complex.continuous_ofReal.comp
          (((continuous_apply (f i)).div_const _).sub continuous_const))).add continuous_const)
    exact this.measurable (measurableSet_singleton 0)
  set w : α → ℝ := fun _ => Real.sqrt M with hw
  have hline : ∀ x : α → ℝ, volume {lam : ℝ | x + lam • w ∈ Z} = 0 := by
    intro x
    set N := diagonal (fun i => ((x (f i) / Real.sqrt M - E : ℝ) : ℂ)) + C with hN
    have h1 : {lam : ℝ | x + lam • w ∈ Z} ⊆ Complex.ofReal ⁻¹' {u | (-N).charpoly.IsRoot u} := by
      intro lam hlam
      have h2 : scalar ι (lam : ℂ) - -N =
          diagonal (fun i => (((x + lam • w) (f i) / Real.sqrt M - E : ℝ) : ℂ)) + C := by
        rw [sub_neg_eq_add, hN, ← add_assoc, scalar_apply, diagonal_add]
        congr 2
        funext i
        simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        have : (Real.sqrt M : ℂ) ≠ 0 := by exact_mod_cast hsM
        field_simp
        ring
      change (-N).charpoly.eval (lam : ℂ) = 0
      rw [eval_charpoly, h2]
      exact hlam
    refine measure_mono_null h1 (Set.Finite.measure_zero ?_ _)
    exact (Polynomial.finite_setOfPred_isRoot (charpoly_monic _).ne_zero).preimage
      Complex.ofReal_injective.injOn
  have hvol : volume Z = 0 := by
    have hm : Measurable fun p : (α → ℝ) × ℝ => p.1 + p.2 • w := by fun_prop
    have h1 : ∀ lam : ℝ, ∫⁻ x, Z.indicator 1 (x + lam • w) = volume Z := fun lam => by
      rw [lintegral_add_right_eq_self (fun x => Z.indicator (1 : (α → ℝ) → ℝ≥0∞) x) (lam • w),
        lintegral_indicator_one hZm]
    have h2 : ∫⁻ lam in Set.Icc (0 : ℝ) 1, ∫⁻ x, Z.indicator 1 (x + lam • w) = volume Z := by
      simp only [h1, setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
    rw [← h2, lintegral_lintegral_swap]
    · refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x => ?_)
      refine lintegral_eq_zero_of_ae_eq_zero (ae_restrict_of_ae ?_)
      exact (measure_eq_zero_iff_ae_notMem.1 (hline x)).mono fun lam hlam =>
        Set.indicator_of_notMem (show x + lam • w ∉ Z from hlam) _
    · exact ((measurable_one.indicator hZm).comp
        (hm.comp measurable_swap)).aemeasurable
  exact measure_eq_zero_iff_ae_notMem.1 (tileInputs_gauss_ac α hvol)

/-- Resampling one coordinate of a product law from its marginal leaves the law unchanged. -/
private theorem tileInputs_mix_update {α β : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace β] (μ : Measure β) [IsProbabilityMeasure μ] (c : α) :
    ((Measure.pi fun _ : α => μ).prod μ).map (fun p => Function.update p.1 c p.2) =
      Measure.pi fun _ : α => μ := by
  refine (Measure.pi_eq fun S hS => ?_).symm
  have hm : Measurable fun p : (α → β) × β => Function.update p.1 c p.2 := measurable_update'
  rw [Measure.map_apply hm (.univ_pi hS)]
  have : (fun p : (α → β) × β => Function.update p.1 c p.2) ⁻¹' Set.univ.pi S =
      (Set.univ.pi (Function.update S c Set.univ)) ×ˢ S c := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun a => ?_, by simpa using h c⟩
      by_cases ha : a = c
      · subst ha; simp
      · simpa [Function.update_of_ne ha] using h a
    · rintro ⟨h1, h2⟩ a
      by_cases ha : a = c
      · subst ha; simpa using h2
      · simpa [Function.update_of_ne ha] using h1 a
  rw [this, Measure.prod_prod, Measure.pi_pi,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ c),
    ← Finset.prod_erase_mul Finset.univ (fun a => μ (S a)) (Finset.mem_univ c),
    Function.update_self, measure_univ, mul_one]
  congr 1
  exact Finset.prod_congr rfl fun a ha => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]

/-- Resampling a set of coordinates of a product law from an independent copy leaves the law
unchanged. -/
private theorem tileInputs_mix {α : Type*} [Fintype α] [DecidableEq α] {β : α → Type*}
    [∀ a, MeasurableSpace (β a)] (μ : ∀ a, Measure (β a)) [∀ a, IsProbabilityMeasure (μ a)]
    (S : Finset α) :
    ((Measure.pi μ).prod (Measure.pi μ)).map (fun p => S.piecewise p.2 p.1) = Measure.pi μ := by
  refine (Measure.pi_eq fun B hB => ?_).symm
  have hm : Measurable fun p : (∀ a, β a) × (∀ a, β a) => S.piecewise p.2 p.1 := by
    refine measurable_pi_iff.2 fun a => ?_
    by_cases ha : a ∈ S
    · simp only [Finset.piecewise_eq_of_mem _ _ _ ha]; fun_prop
    · simp only [Finset.piecewise_eq_of_notMem _ _ _ ha]; fun_prop
  rw [Measure.map_apply hm (.univ_pi hB)]
  have : (fun p : (∀ a, β a) × (∀ a, β a) => S.piecewise p.2 p.1) ⁻¹' Set.univ.pi B =
      (Set.univ.pi fun a => if a ∈ S then Set.univ else B a) ×ˢ
        (Set.univ.pi fun a => if a ∈ S then B a else Set.univ) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun a => ?_, fun a => ?_⟩
      · by_cases ha : a ∈ S
        · simp [ha]
        · simpa [ha, Finset.piecewise_eq_of_notMem] using h a
      · by_cases ha : a ∈ S
        · simpa [ha, Finset.piecewise_eq_of_mem] using h a
        · simp [ha]
    · rintro ⟨h1, h2⟩ a
      by_cases ha : a ∈ S
      · simpa [ha, Finset.piecewise_eq_of_mem] using h2 a
      · simpa [ha, Finset.piecewise_eq_of_notMem] using h1 a
  rw [this, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  split_ifs <;> simp

/-- The two integrals of a bounded nonnegative function as nonnegative integrals. -/
private theorem tileInputs_lintegral_two {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → β → ℝ) (hf : Measurable (Function.uncurry f)) (h0 : ∀ x y, 0 ≤ f x y) (C : ℝ)
    (hC : ∀ x y, f x y ≤ C) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f x y) ∂ν ∂μ = ENNReal.ofReal (∫ x, ∫ y, f x y ∂ν ∂μ) := by
  have hint : Integrable (Function.uncurry f) (μ.prod ν) :=
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun p => by
      change ‖f p.1 p.2‖ ≤ C
      rw [Real.norm_of_nonneg (h0 _ _)]; exact hC _ _)
  rw [integral_integral hint]
  change _ = ENNReal.ofReal (∫ z, Function.uncurry f z ∂μ.prod ν)
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun p => h0 _ _),
    lintegral_prod _ hf.ennreal_ofReal.aemeasurable]
  rfl

/-- A function of one tile that vanishes off presence is integrated against the marked law. -/
private theorem tileInputs_marked {b q : ℕ} [NeZero b] [NeZero q] {t : Tile b q} {s : TileScale}
    {ν : Measure ℝ} (ht : t.IsTileLaw s) (hp' : s.p' = 0) (f : t.Sample → ℝ≥0∞)
    (hf : Measurable f) (h0 : ∀ z, f (0, z) = 0) :
    ∫⁻ u, f u ∂t.law s ν = ENNReal.ofReal s.p * ∫⁻ z, f (1, z) ∂t.present := by
  have := ht.prior
  have : IsProbabilityMeasure t.present := ⟨ht.mass⟩
  have : IsProbabilityMeasure (tileGauss (b * q)) := by unfold tileGauss; infer_instance
  unfold Tile.law
  rw [hp', ENNReal.ofReal_zero, zero_smul, Measure.prod_zero, add_zero, lintegral_add_measure,
    lintegral_prod _ hf.aemeasurable, lintegral_prod _ hf.aemeasurable, lintegral_dirac,
    lintegral_dirac]
  simp [h0, lintegral_smul_measure]

/-- The marked law of one tile is absolutely continuous with respect to its law. -/
private theorem tileInputs_marked_ac {b q : ℕ} [NeZero b] [NeZero q] {t : Tile b q}
    {s : TileScale} {ν : Measure ℝ} (ht : t.IsTileLaw s) :
    t.present.map (Prod.mk (1 : Fin 3)) ≪ t.law s ν := by
  have : IsProbabilityMeasure t.present := ⟨ht.mass⟩
  have hc : ENNReal.ofReal s.p ≠ 0 := by simpa using ht.p_pos
  rw [← Measure.dirac_prod]
  unfold Tile.law
  rw [Measure.prod_smul_right]
  exact (Measure.absolutelyContinuous_smul hc).trans
    (Measure.absolutelyContinuous_of_le
      (MeasureTheory.Measure.le_add_right (MeasureTheory.Measure.le_add_right le_rfl)))

/-- The sum of the closed shifts of one contact, in units of the energy, has the law
`partialShift`. -/
private theorem tileInputs_shift_sum {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {A p β : ℝ} (hp : 0 < p)
    (hβ : 0 ≤ β) {M k : ℕ} (B S : Finset (Fin M)) (hSB : S ⊆ B) (hk : S.card = k)
    [IsProbabilityMeasure (shiftLaw χ (A / p) β.toNNReal)] :
    (stateLaw (fun _ => shiftLaw χ (A / p) β.toNNReal) B).map (fun y => ∑ a ∈ S, p * y a) =
      partialShift χ A (p * β) k := by
  set ν := shiftLaw χ (A / p) β.toNNReal with hν
  have hm : Measurable χ := (hχ.2.1.choose_spec).continuous.measurable
  set f : Fin k → Fin M := fun j => S.orderEmbOfFin hk j with hf
  have hfi : Function.Injective f := (S.orderEmbOfFin hk).injective
  have hfS : Finset.univ.image f = S := Finset.image_orderEmbOfFin_univ S hk
  have h1 : (stateLaw (fun _ => ν) B).map (fun y j => y (f j)) =
      Measure.pi fun _ : Fin k => ν := by
    unfold stateLaw
    have : ∀ a : Fin M, IsProbabilityMeasure (if a ∈ B then ν else Measure.dirac (0 : ℝ)) :=
      fun a => by split_ifs <;> infer_instance
    rw [tileInputs_pi_map_comp _ f hfi]
    congr 1
    funext j
    rw [ite_eq_left (hSB (Finset.orderEmbOfFin_mem S hk j))]
  have h2 : ν.map (fun y => p * y) = shiftLaw χ A (p * β).toNNReal := shiftLaw_map_mul χ hm hp hβ
  have : IsProbabilityMeasure (ν.map (fun y => p * y)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  unfold partialShift
  rw [← h2, ← Measure.pi_map_pi (fun _ => (measurable_const_mul p).aemeasurable), ← h1,
    Measure.map_map, Measure.map_map]
  · congr 1
    funext y
    simp only [Function.comp_apply]
    rw [← hfS, Finset.sum_image hfi.injOn]
  all_goals fun_prop

/-! ### Tiles on the torus -/

/-- The site at the position `t` of the tile `c`. -/
def tileInputs_emb (b q m : ℕ) (c : Site m) (t : Fin (b * q) × Fin (b * q)) : Site (b * m * q) :=
  (((c.1.val * (b * q) + t.1.val : ℕ) : ZMod (b * m * q)),
    ((c.2.val * (b * q) + t.2.val : ℕ) : ZMod (b * m * q)))

/-- A coordinate of a tile site is below the side. -/
private theorem tileInputs_coord_lt {b q m : ℕ} [NeZero m] (c : ZMod m) (u : Fin (b * q)) :
    c.val * (b * q) + u.val < b * m * q := by
  have h1 : (c.val + 1) * (b * q) ≤ m * (b * q) := Nat.mul_le_mul_right _ (ZMod.val_lt c)
  have h2 := u.isLt
  rw [Nat.add_mul, one_mul] at h1
  rw [Nat.mul_right_comm b m q, Nat.mul_comm (b * q) m]
  omega

private theorem tileInputs_emb_tile {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m] (c : Site m)
    (t : Fin (b * q) × Fin (b * q)) : tileOf b q m (tileInputs_emb b q m c t) = c := by
  have key : ∀ (c : ZMod m) (u : Fin (b * q)),
      ((((c.val * (b * q) + u.val : ℕ) : ZMod (b * m * q)).val / (b * q) : ℕ) : ZMod m) = c :=
    fun c u => by
      rw [ZMod.val_natCast_of_lt (tileInputs_coord_lt c u), Nat.mul_comm,
        Nat.mul_add_div (Nat.pos_of_neZero _), Nat.div_eq_of_lt u.isLt, add_zero,
        ZMod.natCast_zmod_val]
  exact Prod.ext (key _ _) (key _ _)

private theorem tileInputs_emb_pos {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m] (c : Site m)
    (t : Fin (b * q) × Fin (b * q)) : tilePos b q m (tileInputs_emb b q m c t) = t := by
  have key : ∀ (c : ZMod m) (u : Fin (b * q)),
      Fin.ofNat (b * q) (((c.val * (b * q) + u.val : ℕ) : ZMod (b * m * q)).val) = u :=
    fun c u => by
      apply Fin.ext
      rw [Fin.val_ofNat, ZMod.val_natCast_of_lt (tileInputs_coord_lt c u), Nat.mul_comm,
        Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
  exact Prod.ext (key _ _) (key _ _)

private theorem tileInputs_emb_eq {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m]
    (x : Site (b * m * q)) : tileInputs_emb b q m (tileOf b q m x) (tilePos b q m x) = x := by
  have key : ∀ u : ZMod (b * m * q),
      ((((u.val / (b * q) : ℕ) : ZMod m).val * (b * q) + (Fin.ofNat (b * q) u.val).val : ℕ) :
        ZMod (b * m * q)) = u := fun u => by
    have h : u.val / (b * q) < m := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt u) (by ring))
    rw [ZMod.val_natCast_of_lt h, Fin.val_ofNat, Nat.div_add_mod', ZMod.natCast_zmod_val]
  exact Prod.ext (key _) (key _)

/-- With at least two tiles in each direction, hopping inside a tile is hopping on the square. -/
private theorem tileInputs_hop_in {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m] (hm : 2 ≤ m)
    (c : Site m) (t t' : Fin (b * q) × Fin (b * q)) :
    torusHam (b * m * q) 0 (tileInputs_emb b q m c t) (tileInputs_emb b q m c t') =
      tileHop (b * q) t t' := by
  have hbq : 0 < b * q := Nat.pos_of_neZero _
  have hL : b * q < b * m * q := by
    rw [Nat.mul_right_comm]
    exact lt_mul_of_one_lt_right hbq (by omega)
  have hs : ∀ (c : ℕ) (u u' : Fin (b * q)),
      (((c * (b * q) + u'.val : ℕ) : ZMod (b * m * q)) =
        ((c * (b * q) + u.val : ℕ) : ZMod (b * m * q)) + 1 ↔ u'.val = u.val + 1) :=
    fun c u u' => by
      have h1 := u.isLt
      have h2 := u'.isLt
      rw [Nat.cast_add (c * (b * q)) u'.val, Nat.cast_add (c * (b * q)) u.val, add_assoc,
        add_right_inj, ← Nat.cast_add_one, ZMod.natCast_eq_natCast_iff',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h0 : ∀ (c : ℕ) (u u' : Fin (b * q)),
      (((c * (b * q) + u'.val : ℕ) : ZMod (b * m * q)) =
        ((c * (b * q) + u.val : ℕ) : ZMod (b * m * q)) ↔ u'.val = u.val) :=
    fun c u u' => by
      have h1 := u.isLt
      have h2 := u'.isLt
      rw [Nat.cast_add (c * (b * q)) u'.val, Nat.cast_add (c * (b * q)) u.val,
        add_right_inj, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
  set x := tileInputs_emb b q m c t with hx
  set y := tileInputs_emb b q m c t' with hy
  have e1 : y = x + (1, 0) ↔ t'.1.val = t.1.val + 1 ∧ t'.2.val = t.2.val := by
    simp only [hx, hy, tileInputs_emb, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero, hs, h0]
  have e2 : y = x - (1, 0) ↔ t.1.val = t'.1.val + 1 ∧ t.2.val = t'.2.val := by
    rw [eq_sub_iff_add_eq, eq_comm]
    simp only [hx, hy, tileInputs_emb, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero, hs, h0]
  have e3 : y = x + (0, 1) ↔ t'.1.val = t.1.val ∧ t'.2.val = t.2.val + 1 := by
    simp only [hx, hy, tileInputs_emb, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero, hs, h0]
  have e4 : y = x - (0, 1) ↔ t.1.val = t'.1.val ∧ t.2.val = t'.2.val + 1 := by
    rw [eq_sub_iff_add_eq, eq_comm]
    simp only [hx, hy, tileInputs_emb, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero, hs, h0]
  have hv : torusHam (b * m * q) 0 x y = (Anderson2D.hopping (b * m * q) x y).re := by
    simp only [torusHam, Matrix.add_apply, Matrix.map_apply, Matrix.diagonal_apply, Pi.zero_apply,
      ite_self, add_zero]
  rw [hv]
  simp only [Anderson2D.hopping, Matrix.of_apply, Complex.add_re, apply_ite Complex.re,
    Complex.one_re, Complex.zero_re, e1, e2, e3, e4, tileHop, Int.abs_eq_natAbs]
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- An interior site of a tile has no neighbour outside the tile. -/
private theorem tileInputs_hop_out {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m] (c : Site m)
    (t : Fin (b * q) × Fin (b * q)) (h1 : 1 ≤ t.1.val) (h2 : t.1.val + 2 ≤ b * q)
    (h3 : 1 ≤ t.2.val) (h4 : t.2.val + 2 ≤ b * q) (x : Site (b * m * q))
    (hx : tileOf b q m x ≠ c) : torusHam (b * m * q) 0 (tileInputs_emb b q m c t) x = 0 := by
  have hne : ∀ t', x ≠ tileInputs_emb b q m c t' := fun t' h =>
    hx (h ▸ tileInputs_emb_tile c t')
  have p1 : tileInputs_emb b q m c t + (1, 0) =
      tileInputs_emb b q m c (⟨t.1.val + 1, by omega⟩, t.2) := by
    simp only [tileInputs_emb, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero, and_true]
    push_cast; ring
  have m1 : tileInputs_emb b q m c t - (1, 0) =
      tileInputs_emb b q m c (⟨t.1.val - 1, by omega⟩, t.2) := by
    simp only [tileInputs_emb, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, sub_zero, and_true]
    rw [Nat.cast_add _ (t.1.val - 1), Nat.cast_add _ t.1.val, Nat.cast_sub h1, Nat.cast_one]
    ring
  have p2 : tileInputs_emb b q m c t + (0, 1) =
      tileInputs_emb b q m c (t.1, ⟨t.2.val + 1, by omega⟩) := by
    simp only [tileInputs_emb, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero, true_and]
    push_cast; ring
  have m2 : tileInputs_emb b q m c t - (0, 1) =
      tileInputs_emb b q m c (t.1, ⟨t.2.val - 1, by omega⟩) := by
    simp only [tileInputs_emb, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, sub_zero, true_and]
    rw [Nat.cast_add _ (t.2.val - 1), Nat.cast_add _ t.2.val, Nat.cast_sub h3, Nat.cast_one]
    ring
  simp only [torusHam, Matrix.add_apply, Matrix.map_apply, Matrix.diagonal_apply, Pi.zero_apply,
    ite_self, add_zero, Anderson2D.hopping, Matrix.of_apply, p1, m1, p2, m2, hne, ite_false,
    Complex.zero_re]

/-- Under `room` the core of a tile consists of interior sites. -/
private theorem tileInputs_core {b q rc : ℕ} [NeZero b] [NeZero q] (h1 : rc + 1 ≤ b / 2 * q)
    (h2 : b / 2 * q + rc + 2 ≤ b * q) {t : Fin (b * q) × Fin (b * q)}
    (ht : t ∈ tileSquare b q rc) :
    1 ≤ t.1.val ∧ t.1.val + 2 ≤ b * q ∧ 1 ≤ t.2.val ∧ t.2.val + 2 ≤ b * q := by
  have hc1 : (tileCtr b q).1.val = b / 2 * q := by
    simp only [tileCtr, Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hc2 : (tileCtr b q).2.val = b / 2 * q := by
    simp only [tileCtr, Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨a, a'⟩ := ht
  rw [abs_le, hc1] at a
  rw [abs_le, hc2] at a'
  omega

/-- Distinct points of the lattice of the units are distinct sites. -/
private theorem tileInputs_contact_injective (N q : ℕ) [NeZero N] [NeZero q] :
    Function.Injective (contactSite N q) := by
  intro x y h
  have hval : ∀ u : ZMod N, (((u.val * q : ℕ)) : ZMod (N * q)).val = u.val * q := fun u =>
    ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right (ZMod.val_lt u) (Nat.pos_of_neZero q))
  have key : ∀ u v : ZMod N, ((u.val * q : ℕ) : ZMod (N * q)) = ((v.val * q : ℕ) : ZMod (N * q)) →
      u = v := fun u v h => by
    have := congrArg ZMod.val h
    rw [hval, hval] at this
    exact ZMod.val_injective N (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_neZero q) this)
  exact Prod.ext (key _ _ (congrArg Prod.fst h)) (key _ _ (congrArg Prod.snd h))

/-! ### The angular input for one pair of contacts -/

/-- The transmission between two contacts vanishes when one of them carries no strength. -/
private theorem tileInputs_state_zero (e : Removal) (w : e.Ω) (B : Finset (Fin e.m))
    (y : Fin e.m → ℝ) {i j : Site e.N} (hij : i ≠ j) (h : e.str w i = 0 ∨ e.str w j = 0) :
    e.state w B y i j = 0 := by
  have ha : ∀ x, e.str w x = 0 → physAbsorb (e.str w) e.τ (e.closed B) x = 0 := fun x hx => by
    simp [physAbsorb, hx]
  unfold Removal.state physCopyState scatMatrix
  simp only [Matrix.add_apply, Matrix.one_apply_ne hij, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, zero_add]
  rcases h with h | h <;> simp [ha _ h]

/-- The state and the inverse of an experiment whose matrix is a contact matrix, through the matrix
on all sites. -/
private theorem tileInputs_full (e : Removal) {L : ℕ} [NeZero L] (κ : Site e.N → Site L)
    (hκ : Function.Injective κ) (H : Matrix (Site L) (Site L) ℝ) (w : e.Ω)
    (hham : e.ham w = contactHam κ e.E H) (hu : IsUnit (offBlock κ e.E H).det)
    (B : Finset (Fin e.m)) (y : Fin e.m → ℝ) (v : Site e.N → ℝ)
    (hv : ∀ z, v z = ∑ k, if (z, k) ∈ e.closed B then e.str w z * y (e.lab (z, k)) else 0)
    (i j : Site e.N) :
    e.state w B y i j = scatMatrix (H + Matrix.diagonal (Function.extend κ v 0))
        (Function.extend κ (e.absorb w B) 0) e.E 0 (κ i) (κ j) ∧
      e.resolvent w B y i j = scatResolvent (H + Matrix.diagonal (Function.extend κ v 0))
        (Function.extend κ (e.absorb w B) 0) e.E 0 (κ i) (κ j) := by
  set V := Function.extend κ v 0 with hV
  set a := Function.extend κ (e.absorb w B) 0 with ha
  have hV0 : ∀ x ∉ Set.range κ, V x = 0 := fun x hx => Function.extend_apply' _ _ _ hx
  have ha0 : ∀ x ∉ Set.range κ, a x = 0 := fun x hx => Function.extend_apply' _ _ _ hx
  have hVκ : V ∘ κ = v := funext fun z => hκ.extend_apply _ _ z
  have haκ : a ∘ κ = e.absorb w B := funext fun z => hκ.extend_apply _ _ z
  have hoff : offBlock κ e.E (H + Matrix.diagonal V) = offBlock κ e.E H := by
    classical
    ext x z
    by_cases h : x = z
    · subst h; simp [offBlock, hV0 x x.property]
    · have : (x : Site L) ≠ z := fun h' => h (Subtype.ext h')
      simp [offBlock, Matrix.diagonal_apply_ne _ this]
  have hp : physHam (e.ham w) (e.str w) (e.closed B) (y ∘ e.lab) =
      contactHam κ e.E (H + Matrix.diagonal V) := by
    rw [contactHam_add_diagonal κ hκ e.E H V hV0, hVκ, ← hham, funext hv]
    rfl
  have h := scatMatrix_contactHam κ hκ e.E (H + Matrix.diagonal V) a ha0 (hoff.symm ▸ hu) i j
  rw [haκ, ← hp] at h
  exact ⟨h.2, h.1⟩

/-- The angular input (54.2) [eq:C1] for one ordered pair of contacts, from the local incident
average (44.2) [eq:A3] of the tile of the first one. -/
private theorem tileInputs_pair {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m] {χ : ℝ → ℝ}
    (hχ : IsShiftCutoff χ) {s : TileScale} {A τ ξ ε θ θ' δ : ℝ} {t : Tile b q} {ν : Measure ℝ}
    (ht : t.IsTileLaw s) (hp' : s.p' = 0) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (hA : 0 < A) (hξ : 0 < ξ) (hn : 1 ≤ n) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hθ : θ' ≤ θ) (hinc : LocalIncident χ s A τ ξ ε θ δ t n)
    (B : Finset (Fin (tileRemoval χ s A τ t ν m n).m)) (i j : Site (b * m)) (hij : i ≠ j) :
    let e := tileRemoval χ s A τ t ν m n
    let μ := e.law.prod (stateLaw (fun _ => e.shift) B)
    let T := fun p : e.Ω × (Fin e.m → ℝ) => ‖e.state p.1 B p.2 i j‖ ^ 2
    let c := fun p : e.Ω × (Fin e.m → ℝ) => ‖e.copyMean p.1 B p.2 i‖ +
      if A * ‖e.resolvent p.1 B p.2 i i‖ ≤ θ' then 1 else 0
    ∫⁻ p, ENNReal.ofReal (c p * T p) ∂μ ≤
      ENNReal.ofReal ε * ∫⁻ p, ENNReal.ofReal (T p) ∂μ + ENNReal.ofReal δ := by
  intro e μ T c
  classical
  have hreg : e.IsRegular := tileRemoval_isRegular ht hν hR hA
  have hshift : IsProbabilityMeasure e.shift := e.shift_isProb hχ
  have hlam : IsProbabilityMeasure (t.law s ν) := Tile.law_isProbability ht hν hR
  have hpres : IsProbabilityMeasure t.present := ⟨ht.mass⟩
  have hβ0 : 0 < copyBeta τ n := by
    unfold copyBeta
    exact div_pos (by linarith) (by exact_mod_cast hn)
  set κ := contactSite (b * m) q with hκdef
  have hκ : Function.Injective κ := tileInputs_contact_injective (b * m) q
  have hstr : ∀ (w : Site m → t.Sample) z, e.str w z =
      atCentres b q m (fun c => if (w c).1 = 1 then s.p else 0) (κ z) := fun _ _ => rfl
  by_cases hc : tilePos b q m (κ i) = tileCtr b q ∧ tilePos b q m (κ j) = tileCtr b q
  swap
  · have h0 : ∀ p : e.Ω × (Fin e.m → ℝ), T p = 0 := fun p => by
      have : e.str p.1 i = 0 ∨ e.str p.1 j = 0 := by
        rcases not_and_or.1 hc with h | h
        · left; exact (hstr p.1 i).trans (by unfold atCentres; exact ite_eq_right h)
        · right; exact (hstr p.1 j).trans (by unfold atCentres; exact ite_eq_right h)
      simp only [T, tileInputs_state_zero e p.1 B p.2 hij this, norm_zero]
      norm_num
    simp [h0]
  obtain ⟨hci, hcj⟩ := hc
  -- the tile of the first contact
  set c0 : Site m := tileOf b q m (κ i) with hc0
  set ι : Fin (b * q) × Fin (b * q) → Site (b * m * q) := tileInputs_emb b q m c0 with hιdef
  have hιi : ι (tileCtr b q) = κ i := by
    rw [hιdef, hc0, ← hci]
    exact tileInputs_emb_eq (κ i)
  have hc1 : tileOf b q m (κ j) ≠ c0 := fun h => by
    have hj : ι (tileCtr b q) = κ j := by
      rw [hιdef, ← h, ← hcj]
      exact tileInputs_emb_eq (κ j)
    exact hij (hκ (hιi.symm.trans hj))
  have hm2 : 2 ≤ m := by
    by_contra h
    have hm1 : m = 1 := by have := Nat.pos_of_neZero m; omega
    have : Subsingleton (ZMod m) := hm1 ▸ (inferInstance : Subsingleton (ZMod 1))
    exact hc1 (Subsingleton.elim _ _)
  have hrange : ∀ x : Site (b * m * q), x ∈ Set.range ι ↔ tileOf b q m x = c0 := fun x => by
    constructor
    · rintro ⟨u, rfl⟩; exact tileInputs_emb_tile c0 u
    · intro h; exact ⟨tilePos b q m x, by rw [hιdef, ← h]; exact tileInputs_emb_eq x⟩
  have hιinj : Function.Injective ι := fun u u' h => by
    have := congrArg (tilePos b q m) h
    rwa [hιdef, tileInputs_emb_pos, tileInputs_emb_pos] at this
  set x0 : ↥(Set.range ι)ᶜ := ⟨κ j, fun h => hc1 ((hrange _).1 h)⟩ with hx0
  -- the closed pieces at the first contact
  set r := openCount (e.closed B) i with hr
  have hrn : r ≤ n := by
    rw [hr]
    unfold openCount
    exact (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, Fintype.card_fin]; rfl)
  set a : ℝ := s.p * (τ + copyBeta τ n * r) with ha
  have htr : 0 < τ + copyBeta τ n * r :=
    lt_of_lt_of_le hτ0 (le_add_of_nonneg_right (mul_nonneg hβ0.le (Nat.cast_nonneg _)))
  have ha0 : 0 < a := mul_pos ht.p_pos htr
  have htr1 : τ + copyBeta τ n * r ≤ 1 := by
    have h1 : copyBeta τ n * r ≤ copyBeta τ n * n :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hrn) hβ0.le
    have h2 : copyBeta τ n * n = 1 - τ := by
      unfold copyBeta
      have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      field_simp
    linarith
  set pc : ℝ := copyBeta τ n / (τ + copyBeta τ n * r) with hpc
  have hpc0 : 0 < pc := div_pos hβ0 htr
  have hpc1 : r ≠ 0 → pc ≤ 1 := fun h => by
    have h1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.pos_of_ne_zero h
    have h2 : copyBeta τ n * 1 ≤ copyBeta τ n * r := mul_le_mul_of_nonneg_left h1 hβ0.le
    rw [hpc, div_le_one htr]
    linarith
  set K : Finset (Fin n) := Finset.univ.filter fun k => e.lab (i, k) ∈ B with hK
  set S : Finset (Fin e.m) := K.image fun k => e.lab (i, k) with hS
  have hlabinj : Function.Injective fun k : Fin n => e.lab (i, k) := fun k k' h =>
    (Prod.mk.inj (e.lab.injective h)).2
  have hSB : S ⊆ B := fun x hx => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    exact (Finset.mem_filter.1 hk).2
  have hmem : ∀ z (k : Fin n), (z, k) ∈ e.closed B ↔ e.lab (z, k) ∈ B := fun z k =>
    Finset.mem_map_equiv
  have hScard : S.card = n - r := by
    have h1 : S.card = K.card := Finset.card_image_of_injective _ hlabinj
    have h2 : r = (Finset.univ.filter fun k : Fin n => ¬ e.lab (i, k) ∈ B).card := by
      rw [hr]
      unfold openCount
      exact congrArg Finset.card (Finset.filter_congr fun k _ => not_congr (hmem i k))
    have h3 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun k : Fin n => e.lab (i, k) ∈ B)
    rw [Finset.card_univ, Fintype.card_fin, ← hK, ← h2] at h3
    omega
  -- the matrices
  set v : (Site m → t.Sample) → (Fin e.m → ℝ) → Site (b * m) → ℝ := fun w y z =>
    ∑ k : Fin n, if (z, k) ∈ e.closed B then e.str w z * y (e.lab (z, k)) else 0 with hv
  set V : (Site m → t.Sample) → (Fin e.m → ℝ) → Site (b * m * q) → ℝ := fun w y =>
    Function.extend κ (v w y) 0 with hV
  set Af : (Site m → t.Sample) → Site (b * m * q) → ℝ := fun w =>
    Function.extend κ (e.absorb w B) 0 with hAf
  set H : (Site m → t.Sample) → Matrix (Site (b * m * q)) (Site (b * m * q)) ℝ := fun w =>
    torusHam (b * m * q) (gluePot b q m s.M fun c => (w c).2.2) with hH
  set N : (Site m → t.Sample) → (Fin e.m → ℝ) → Matrix (Site (b * m * q)) (Site (b * m * q)) ℂ :=
    fun w y => scatArg (H w + Matrix.diagonal (V w y)) (Af w) s.E 0 with hNdef
  have hN : ∀ w y x x', N w y x x' = (torusHam (b * m * q) 0 x x' : ℂ) +
      if x = x' then ((gluePot b q m s.M (fun c => (w c).2.2) x + V w y x : ℝ) : ℂ) - s.E -
        Complex.I * Af w x else 0 := fun w y x x' => by
    have h1 : H w x x' = torusHam (b * m * q) 0 x x' +
        if x = x' then gluePot b q m s.M (fun c => (w c).2.2) x else 0 := by
      simp only [hH, torusHam, Matrix.add_apply, Matrix.diagonal_apply, Pi.zero_apply, ite_self,
        add_zero]
    simp only [hNdef, scatArg, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, h1]
    split_ifs with h
    · subst h
      push_cast
      simp only [smul_eq_mul]
      ring
    · push_cast
      simp only [smul_eq_mul]
      ring
  have hsym : ∀ x x', torusHam (b * m * q) 0 x x' = torusHam (b * m * q) 0 x' x := fun x x' => by
    have h := (Anderson2D.hopping_isHermitian (l := b * m * q)).apply x x'
    have h' := congrArg Complex.re h
    rw [Complex.star_def, Complex.conj_re] at h'
    simp only [torusHam, Matrix.add_apply, Matrix.map_apply, Matrix.diagonal_apply, Pi.zero_apply,
      ite_self, add_zero]
    exact h'.symm
  set R : Matrix (Fin (b * q) × Fin (b * q)) ↥(Set.range ι)ᶜ ℂ :=
    Matrix.of fun u x => (torusHam (b * m * q) 0 (ι u) x.val : ℂ) with hRdef
  set Q : (Site m → t.Sample) → (Fin e.m → ℝ) → Matrix ↥(Set.range ι)ᶜ ↥(Set.range ι)ᶜ ℂ :=
    fun w y => Matrix.of fun x x' => N w y x.val x'.val with hQdef
  have hne : ∀ u (x : ↥(Set.range ι)ᶜ), ι u ≠ x.val := fun u x h => x.property ⟨u, h⟩
  have hNR : ∀ w y u (x : ↥(Set.range ι)ᶜ), N w y (ι u) x.val = R u x := fun w y u x => by
    rw [hN, ite_eq_right (hne u x), add_zero]; rfl
  have hNRt : ∀ w y u (x : ↥(Set.range ι)ᶜ), N w y x.val (ι u) = R u x := fun w y u x => by
    rw [hN, ite_eq_right (hne u x).symm, add_zero, hsym]; rfl
  set Z : (Site m → t.Sample) → (Fin e.m → ℝ) →
      Matrix (Fin (b * q) × Fin (b * q)) (Fin (b * q) × Fin (b * q)) ℂ :=
    fun w y => -(R * (Q w y)⁻¹ * Rᵀ) with hZdef
  set g : (Site m → t.Sample) → (Fin e.m → ℝ) → Fin (b * q) × Fin (b * q) → ℂ :=
    fun w y u => (Real.sqrt (Af w (κ j)) : ℂ) * (R * (Q w y)⁻¹) u x0 with hgdef
  have hstr0 : ∀ (w : Site m → t.Sample) z, 0 ≤ e.str w z := fun w z => by
    change 0 ≤ atCentres b q m (fun c => if (w c).1 = 1 then s.p else 0) (κ z)
    unfold atCentres
    dsimp only
    split_ifs
    exacts [ht.p_pos.le, le_rfl, le_rfl]
  have habs0 : ∀ (w : Site m → t.Sample) z, 0 ≤ e.absorb w B z := fun w z => by
    refine mul_nonneg (hstr0 w z) ?_
    exact add_nonneg hτ0.le (mul_nonneg hβ0.le (Nat.cast_nonneg _))
  have hAf0 : ∀ (w : Site m → t.Sample) x, 0 ≤ Af w x := fun w x => by
    change 0 ≤ Function.extend κ (fun z => e.absorb w B z) 0 x
    by_cases h : ∃ z, κ z = x
    · obtain ⟨z, rfl⟩ := h
      rw [hκ.extend_apply]
      exact habs0 w z
    · rw [Function.extend_apply' _ _ _ h]
      exact le_rfl
  have hext : ∀ w y, IsUnit (Q w y).det → IsExterior s (Z w y) (g w y) := fun w y hu => by
    have hQs : (Q w y)ᵀ = Q w y := by
      ext x x'
      simp only [hQdef, Matrix.transpose_apply, Matrix.of_apply, hN, hsym x'.val x.val]
      by_cases h : x = x'
      · rw [h]
      · rw [ite_eq_right (fun h' => h (Subtype.ext h'.symm)),
          ite_eq_right (fun h' => h (Subtype.ext h'))]
    have hQQ : (Q w y)ᴴ - Q w y =
        (2 * Complex.I) • Matrix.diagonal (fun x : ↥(Set.range ι)ᶜ => (Af w x.val : ℂ)) := by
      ext x x'
      rw [Matrix.sub_apply, Matrix.conjTranspose_apply, ← Matrix.transpose_apply (Q w y), hQs,
        Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      simp only [hQdef, Matrix.of_apply, hN]
      by_cases h : x = x'
      · subst h
        rw [ite_eq_left rfl, ite_eq_left rfl, Complex.star_def, map_add, Complex.conj_ofReal,
          map_sub, map_sub, Complex.conj_ofReal, Complex.conj_ofReal, map_mul, Complex.conj_I,
          Complex.conj_ofReal]
        ring
      · rw [ite_eq_right (fun h' => h (Subtype.ext h')), ite_eq_right h, add_zero, Complex.star_def,
          Complex.conj_ofReal, mul_zero, sub_self]
    have hRr : Rᴴ = Rᵀ := by
      ext x u
      rw [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      exact Complex.conj_ofReal _
    have hcore : ∀ u ∈ tileSquare b q s.rc, ∀ x : ↥(Set.range ι)ᶜ,
        (R * (Q w y)⁻¹) u x = 0 := fun u hu x => by
      refine Finset.sum_eq_zero fun x' _ => ?_
      change R u x' * (Q w y)⁻¹ x' x = 0
      obtain ⟨k1, k2, k3, k4⟩ := tileInputs_core ht.room.1 ht.room.2 hu
      have : R u x' = 0 := by
        simp only [hRdef, Matrix.of_apply, hιdef]
        rw [tileInputs_hop_out c0 u k1 k2 k3 k4 x'.val (fun h => x'.property ((hrange _).2 h)),
          Complex.ofReal_zero]
      rw [this, zero_mul]
    obtain ⟨hZs, hZP⟩ := tileInputs_passive R hRr (Q w y) (fun x => Af w x.val)
      (fun x => hAf0 w x.val) x0 hQs hQQ hu (g w y) rfl
    refine ⟨hZs, fun u hu x => ?_, fun u hu => ?_, hZP⟩
    · simp only [hZdef, Matrix.neg_apply]
      rw [neg_eq_zero]
      refine Finset.sum_eq_zero fun x' _ => ?_
      change (R * (Q w y)⁻¹) u x' * Rᵀ x' x = 0
      rw [hcore u hu x', zero_mul]
    · simp only [hgdef]
      rw [hcore u hu x0, mul_zero]
  -- the tile with its own field, shift and marked strength
  set D : TileField (b * q) → ℝ →
      Matrix (Fin (b * q) × Fin (b * q)) (Fin (b * q) × Fin (b * q)) ℂ := fun x Y =>
    (tileHop (b * q) + Matrix.diagonal fun u => x u / Real.sqrt s.M +
        if u = tileCtr b q then Y else 0).map (fun r => (r : ℂ)) - (s.E : ℂ) • 1 -
      Complex.I • Matrix.diagonal (fun u => if u = tileCtr b q then (a : ℂ) else 0) with hD
  set G : (Site m → t.Sample) → (Fin e.m → ℝ) → t.Lab × TileField (b * q) → ℝ →
      Matrix (Fin (b * q) × Fin (b * q)) (Fin (b * q) × Fin (b * q)) ℂ := fun w y z Y =>
    localG s z.2 Y a (Z w y) with hG
  have hGD : ∀ w y z Y, G w y z Y = (D z.2 Y + Z w y)⁻¹ := fun _ _ _ _ => rfl
  set μf : (Site m → t.Sample) → (Fin e.m → ℝ) → t.Lab × TileField (b * q) → ℝ → ℂ :=
    fun w y z Y => if 0 < r then closeMean (shiftLaw χ (A / s.p) (copyBeta τ n).toNNReal)
      (copyBeta τ n) (1 + 2 * Complex.I * ((s.p * copyBeta τ n : ℝ) : ℂ) *
        G w y z Y (tileCtr b q) (tileCtr b q)) else 0 with hμf
  set amp : (Site m → t.Sample) → (Fin e.m → ℝ) → t.Lab × TileField (b * q) → ℝ → ℝ :=
    fun w y z Y => 4 * a * ‖∑ u, G w y z Y (tileCtr b q) u * g w y u‖ ^ 2 with hamp
  set Φ : (Site m → t.Sample) → (Fin e.m → ℝ) → t.Lab × TileField (b * q) → ℝ → ℝ :=
    fun w y z Y => (‖μf w y z Y‖ +
      if A * ‖G w y z Y (tileCtr b q) (tileCtr b q)‖ ≤ θ' then 1 else 0) * amp w y z Y with hΦ
  set Ψ : (Site m → t.Sample) → (Fin e.m → ℝ) → t.Lab × TileField (b * q) → ℝ → ℝ :=
    fun w y z Y => (‖μf w y z Y‖ +
      (‖Complex.I + ξ * A * G w y z Y (tileCtr b q) (tileCtr b q)‖ ^ 2)⁻¹ +
      if A * ‖G w y z Y (tileCtr b q) (tileCtr b q)‖ ≤ θ then 1 else 0) * amp w y z Y with hΨ
  -- the states of the experiment through the tile
  have hdep : ∀ (w w' : Site m → t.Sample) z, w' (tileOf b q m (κ z)) = w (tileOf b q m (κ z)) →
      e.str w' z = e.str w z := fun w w' z h => by
    refine (hstr w' z).trans (Eq.trans ?_ (hstr w z).symm)
    simp only [atCentres, h]
  have hmatch : ∀ (w : Site m → t.Sample) (y y' : Fin e.m → ℝ) (z : t.Lab × TileField (b * q)),
      IsUnit (Q w y).det →
      IsUnit (offBlock κ s.E (H (Function.update w c0 (1, z)))).det →
      T (Function.update w c0 (1, z), S.piecewise y' y) = amp w y z (∑ x ∈ S, s.p * y' x) ∧
      c (Function.update w c0 (1, z), S.piecewise y' y) *
          T (Function.update w c0 (1, z), S.piecewise y' y) =
        Φ w y z (∑ x ∈ S, s.p * y' x) := by
    intro w y y' z hQu hoff
    set w' := Function.update w c0 (1, z) with hw'
    set y'' := S.piecewise y' y with hy''
    set Y := ∑ x ∈ S, s.p * y' x with hY
    have hw'0 : w' c0 = (1, z) := by rw [hw', Function.update_self]
    have hw'ne : ∀ d, d ≠ c0 → w' d = w d := fun d hd => by rw [hw', Function.update_of_ne hd]
    have hstri : e.str w' i = s.p := by
      refine (hstr w' i).trans ?_
      unfold atCentres
      rw [ite_eq_left hci]
      change (if (w' (tileOf b q m (κ i))).1 = 1 then s.p else 0) = s.p
      rw [← hc0, hw'0]
      exact ite_eq_left rfl
    have habsi : e.absorb w' B i = a := by
      change e.str w' i * (τ + copyBeta τ n * r) = a
      rw [hstri]
    have hvi : v w' y'' i = Y := by
      have h1 : ∀ k : Fin n, (if (i, k) ∈ e.closed B then e.str w' i * y'' (e.lab (i, k)) else 0) =
          if e.lab (i, k) ∈ B then s.p * y' (e.lab (i, k)) else 0 := fun k =>
        ite_congr (propext (hmem i k)) (fun h => congrArg₂ (· * ·) hstri
          (Finset.piecewise_eq_of_mem S y' y (Finset.mem_image_of_mem _
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)))) fun _ => rfl
      refine (Finset.sum_congr rfl fun k _ => h1 k).trans ?_
      exact (Finset.sum_filter _ _).symm.trans
        (Finset.sum_image (f := fun x => s.p * y' x) hlabinj.injOn).symm
    have hcen : ∀ (f : Site (b * m) → ℝ), (∀ z', e.str w' z' = 0 → f z' = 0) → ∀ u,
        Function.extend κ f 0 (ι u) = if u = tileCtr b q then f i else 0 := by
      intro f hf u
      split_ifs with h
      · rw [h, hιi, hκ.extend_apply]
      · by_cases hz : ∃ z', κ z' = ι u
        · obtain ⟨z', hz'⟩ := hz
          rw [← hz', hκ.extend_apply]
          refine hf z' ((hstr w' z').trans ?_)
          rw [hz']
          unfold atCentres
          exact ite_eq_right (by rw [hιdef, tileInputs_emb_pos]; exact h)
        · rw [Function.extend_apply' _ _ _ hz, Pi.zero_apply]
    have hVι : ∀ u, V w' y'' (ι u) = if u = tileCtr b q then Y else 0 := fun u => by
      rw [← hvi]
      refine hcen (v w' y'') (fun z' h => Finset.sum_eq_zero fun k _ => ?_) u
      exact (ite_congr rfl (fun _ => (congrArg (· * _) h).trans (zero_mul _))
        fun _ => rfl).trans (ite_self _)
    have hAfι : ∀ u, Af w' (ι u) = if u = tileCtr b q then a else 0 := fun u => by
      rw [← habsi]
      exact hcen (fun z => e.absorb w' B z)
        (fun z' h => (congrArg (· * _) h).trans (zero_mul _)) u
    have hglue : ∀ u, gluePot b q m s.M (fun c => (w' c).2.2) (ι u) = z.2 u / Real.sqrt s.M :=
      fun u => by
        simp only [gluePot, hιdef, tileInputs_emb_tile, tileInputs_emb_pos, hw'0]
    have hND : ∀ u u', N w' y'' (ι u) (ι u') = D z.2 Y u u' := fun u u' => by
      have h1 : torusHam (b * m * q) 0 (ι u) (ι u') = tileHop (b * q) u u' :=
        tileInputs_hop_in hm2 c0 u u'
      rw [hN, h1, hglue, hVι, hAfι]
      simp only [hD, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.diagonal_apply, hιinj.eq_iff, smul_eq_mul]
      by_cases h : u = u'
      · subst h
        by_cases hu : u = tileCtr b q <;> simp [hu] <;> ring
      · simp [h]
    have hout : ∀ x : ↥(Set.range ι)ᶜ, gluePot b q m s.M (fun c => (w' c).2.2) x.val =
          gluePot b q m s.M (fun c => (w c).2.2) x.val ∧ V w' y'' x.val = V w y x.val ∧
        Af w' x.val = Af w x.val := fun x => by
      have hx : tileOf b q m x.val ≠ c0 := fun h => x.property ((hrange _).2 h)
      have hz : ∀ z', κ z' = x.val → e.str w' z' = e.str w z' ∧ v w' y'' z' = v w y z' := by
        intro z' hz'
        have hs' : e.str w' z' = e.str w z' := hdep w w' z' (hw'ne _ (hz' ▸ hx))
        have hzi : z' ≠ i := fun h => hx (by rw [← hz', h])
        refine ⟨hs', Finset.sum_congr rfl fun k _ => ?_⟩
        have hlab : e.lab (z', k) ∉ S := fun h => by
          obtain ⟨k', -, h'⟩ := Finset.mem_image.1 h
          exact hzi (Prod.mk.inj (e.lab.injective h')).1.symm
        rw [hs', hy'', Finset.piecewise_eq_of_notMem _ _ _ hlab]
      refine ⟨by simp only [gluePot, hw'ne _ hx], ?_, ?_⟩
      · change Function.extend κ (v w' y'') 0 x.val = Function.extend κ (v w y) 0 x.val
        by_cases h : ∃ z', κ z' = x.val
        · obtain ⟨z', hz'⟩ := h
          rw [← hz', hκ.extend_apply, hκ.extend_apply, (hz z' hz').2]
        · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]
      · change Function.extend κ (fun z => e.absorb w' B z) 0 x.val =
          Function.extend κ (fun z => e.absorb w B z) 0 x.val
        by_cases h : ∃ z', κ z' = x.val
        · obtain ⟨z', hz'⟩ := h
          rw [← hz', hκ.extend_apply, hκ.extend_apply]
          exact congrArg (· * _) (hz z' hz').1
        · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]
    have hQQ : ∀ x x' : ↥(Set.range ι)ᶜ, N w' y'' x.val x'.val = Q w y x x' := fun x x' => by
      have h := hout x
      simp only [hQdef, Matrix.of_apply, hN, h.1, h.2.1, h.2.2]
    have hAfj : Af w' (κ j) = Af w (κ j) := (hout x0).2.2
    obtain ⟨hTT, hTX⟩ := tileInputs_block ι hιinj (N w' y'') R (Q w y) (D z.2 Y)
      (hNR w' y'') (hNRt w' y'') hQQ hND hQu
    have hGoo : ∀ u u', (N w' y'')⁻¹ (ι u) (ι u') = G w y z Y u u' := fun u u' => by
      rw [hTT, hGD]
    have hfull := fun i' j' => tileInputs_full e κ hκ (H w') w' rfl hoff B y'' (v w' y'')
      (fun _ => Finset.sum_congr rfl fun _ _ => ite_congr rfl (fun _ => rfl) fun _ => rfl) i' j'
    have hS1 : ∀ (X : Matrix (Site (b * m * q)) (Site (b * m * q)) ℝ) (f : Site (b * m * q) → ℝ)
        (x x' : Site (b * m * q)), scatMatrix X f s.E 0 x x' = (1 : Matrix _ _ ℂ) x x' +
          2 * Complex.I * ((Real.sqrt (f x) : ℂ) * (scatArg X f s.E 0)⁻¹ x x' *
            (Real.sqrt (f x') : ℂ)) := fun X f x x' => by
      simp only [scatMatrix, scatResolvent_eq, Matrix.add_apply, Matrix.smul_apply,
        Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
    have hsa : (Real.sqrt a : ℂ) * (Real.sqrt a : ℂ) = (a : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha0.le]
    have hAfi : Af w' (κ i) = a := by
      rw [← hιi, hAfι, ite_eq_left rfl]
    have hii : e.state w' B y'' i i = 1 + 2 * Complex.I * (a : ℂ) *
        G w y z Y (tileCtr b q) (tileCtr b q) := by
      have h : e.state w' B y'' i i =
          scatMatrix (H w' + Matrix.diagonal (V w' y'')) (Af w') s.E 0 (κ i) (κ i) := (hfull i i).1
      rw [h, hS1, Matrix.one_apply_eq, hAfi]
      have h' : (scatArg (H w' + Matrix.diagonal (V w' y'')) (Af w') s.E 0)⁻¹ (κ i) (κ i) =
          G w y z Y (tileCtr b q) (tileCtr b q) := by rw [← hιi]; exact hGoo _ _
      rw [h', ← hsa]
      ring
    have hres : e.resolvent w' B y'' i i = G w y z Y (tileCtr b q) (tileCtr b q) := by
      have h : e.resolvent w' B y'' i i =
          (scatArg (H w' + Matrix.diagonal (V w' y'')) (Af w') s.E 0)⁻¹ (κ i) (κ i) := (hfull i i).2
      rw [h, ← hιi]
      exact hGoo _ _
    have hij' : e.state w' B y'' i j = -(2 * Complex.I * (Real.sqrt a : ℂ) *
        ∑ u, G w y z Y (tileCtr b q) u * g w y u) := by
      have h : e.state w' B y'' i j =
          scatMatrix (H w' + Matrix.diagonal (V w' y'')) (Af w') s.E 0 (κ i) (κ j) := (hfull i j).1
      have h' : (scatArg (H w' + Matrix.diagonal (V w' y'')) (Af w') s.E 0)⁻¹ (κ i) (κ j) =
          -∑ u, G w y z Y (tileCtr b q) u * (R * (Q w y)⁻¹) u x0 := by
        rw [← hιi]
        exact (hTX (tileCtr b q) x0).trans rfl
      rw [h, hS1, Matrix.one_apply_ne (hκ.ne hij), zero_add, h', hAfi, hAfj]
      simp only [hgdef]
      rw [mul_neg, neg_mul, mul_neg, neg_inj, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    have hT : T (w', y'') = amp w y z Y := by
      change ‖e.state w' B y'' i j‖ ^ 2 = 4 * a * ‖∑ u, G w y z Y (tileCtr b q) u * g w y u‖ ^ 2
      rw [hij', norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_two, Complex.norm_I,
        Complex.norm_of_nonneg (Real.sqrt_nonneg a), mul_one, mul_pow, mul_pow,
        Real.sq_sqrt ha0.le]
      ring
    have hμ : e.copyMean w' B y'' i = μf w y z Y := by
      change (if 0 < r then closeMean e.shift (copyBeta τ n)
          (1 + (pc : ℂ) * (e.state w' B y'' - 1) i i) else 0) = μf w y z Y
      have harg : 1 + (pc : ℂ) * (e.state w' B y'' - 1) i i = 1 + 2 * Complex.I *
          ((s.p * copyBeta τ n : ℝ) : ℂ) * G w y z Y (tileCtr b q) (tileCtr b q) := by
        have h1 : pc * a = s.p * copyBeta τ n := by
          rw [hpc, ha]; field_simp
        have h2 : (e.state w' B y'' - 1) i i = 2 * Complex.I * (a : ℂ) *
            G w y z Y (tileCtr b q) (tileCtr b q) := by
          change e.state w' B y'' i i - (1 : Matrix (Site e.N) (Site e.N) ℂ) i i = _
          exact (congrArg₂ (· - ·) hii (Matrix.one_apply_eq i)).trans (add_sub_cancel_left _ _)
        refine (congrArg (fun x => 1 + (pc : ℂ) * x) h2).trans ?_
        rw [← h1]
        push_cast
        ring
      rw [harg]
      rfl
    refine ⟨hT, ?_⟩
    rw [hT]
    change (‖e.copyMean w' B y'' i‖ + if A * ‖e.resolvent w' B y'' i i‖ ≤ θ' then 1 else 0) *
      amp w y z Y = Φ w y z Y
    rw [hμ, hres]
  -- bounds on the tile
  have hbd : ∀ w y, IsUnit (Q w y).det → ∀ z Y, 0 ≤ (G w y z Y (tileCtr b q) (tileCtr b q)).im ∧
      amp w y z Y ≤ 1 - ‖1 + 2 * Complex.I * (a : ℂ) *
        G w y z Y (tileCtr b q) (tileCtr b q)‖ ^ 2 := by
    intro w y hu z Y
    have hZ := hext w y hu
    set H0 : Matrix (Fin (b * q) × Fin (b * q)) (Fin (b * q) × Fin (b * q)) ℂ :=
      (tileHop (b * q) + Matrix.diagonal fun u => z.2 u / Real.sqrt s.M +
        if u = tileCtr b q then Y else 0).map (fun r => (r : ℂ)) - (s.E : ℂ) • 1 with hH0
    have hHop : (tileHop (b * q))ᵀ = tileHop (b * q) := by
      ext u u'
      simp only [Matrix.transpose_apply, tileHop, Matrix.of_apply]
      rw [abs_sub_comm (u'.1 : ℤ), abs_sub_comm (u'.2 : ℤ)]
    have hHt : H0ᵀ = H0 := by
      rw [hH0, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
        ← Matrix.transpose_map, Matrix.transpose_add, Matrix.diagonal_transpose, hHop]
    have hHh : H0ᴴ = H0 := by
      ext u u'
      rw [Matrix.conjTranspose_apply, ← Matrix.transpose_apply H0, hHt]
      simp only [hH0, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      split_ifs <;> simp [Complex.conj_ofReal]
    have h := tileInputs_amp hHh hHt hZ.symm hZ.passive (tileCtr b q) a (G w y z Y) (hGD w y z Y)
    set x := G w y z Y (tileCtr b q) (tileCtr b q) with hx
    have h0 : 0 ≤ x.im := by
      have : 0 ≤ a * ‖x‖ ^ 2 := mul_nonneg ha0.le (sq_nonneg _)
      linarith [sq_nonneg ‖∑ u, G w y z Y (tileCtr b q) u * g w y u‖]
    have e1 : ‖1 + 2 * Complex.I * (a : ℂ) * x‖ ^ 2 = 1 - 4 * a * x.im + 4 * a ^ 2 * ‖x‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp [Complex.mul_re, Complex.mul_im]
      ring
    refine ⟨h0, ?_⟩
    rw [e1]
    have := mul_le_mul_of_nonneg_left h (show 0 ≤ 4 * a by linarith)
    calc amp w y z Y ≤ 4 * a * (x.im - a * ‖x‖ ^ 2) := this
      _ = _ := by ring
  have hamp0 : ∀ w y z Y, 0 ≤ amp w y z Y := fun w y z Y =>
    mul_nonneg (by linarith) (sq_nonneg _)
  have hΨbd : ∀ w y, IsUnit (Q w y).det → ∀ z Y, 0 ≤ Φ w y z Y ∧ Φ w y z Y ≤ Ψ w y z Y ∧
      Ψ w y z Y ≤ 2 / pc + 1 + 1 := by
    intro w y hu z Y
    obtain ⟨h0, h1⟩ := hbd w y hu z Y
    set x := G w y z Y (tileCtr b q) (tileCtr b q) with hx
    have ha1 : amp w y z Y ≤ 1 := h1.trans (sub_le_self _ (sq_nonneg _))
    have hinv : (‖Complex.I + ξ * A * x‖ ^ 2)⁻¹ ≤ 1 := by
      refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
      refine le_trans ?_ (Complex.im_le_norm _)
      have : (Complex.I + ξ * A * x).im = 1 + ξ * A * x.im := by
        simp [Complex.mul_im]
      rw [this]
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hξ.le hA.le) h0)
    have hμamp : ‖μf w y z Y‖ * amp w y z Y ≤ 2 / pc := by
      by_cases hr0 : 0 < r
      swap
      · simp only [hμf, ite_eq_right hr0, norm_zero, zero_mul]
        positivity
      have harg : 1 + 2 * Complex.I * ((s.p * copyBeta τ n : ℝ) : ℂ) * x =
          1 + (pc : ℂ) * ((1 + 2 * Complex.I * (a : ℂ) * x) - 1) := by
        have h1 : pc * a = s.p * copyBeta τ n := by
          rw [hpc, ha]; field_simp
        rw [← h1]
        push_cast
        ring
      have hprob : IsProbabilityMeasure (shiftLaw χ (A / s.p) (copyBeta τ n).toNNReal) := hshift
      simp only [hμf, ite_eq_left hr0]
      rw [← hx, harg]
      exact tileInputs_mean_amp hβ0 hpc0 (hpc1 (by omega)) (hamp0 w y z Y) h1
    have hind : ∀ κ' : ℝ, (0 : ℝ) ≤ (if A * ‖x‖ ≤ κ' then 1 else 0) ∧
        (if A * ‖x‖ ≤ κ' then (1 : ℝ) else 0) ≤ 1 := fun κ' => by
      split_ifs <;> norm_num
    have hmono : (if A * ‖x‖ ≤ θ' then (1 : ℝ) else 0) ≤ if A * ‖x‖ ≤ θ then 1 else 0 := by
      by_cases h : A * ‖x‖ ≤ θ'
      · rw [ite_eq_left h, ite_eq_left (h.trans hθ)]
      · rw [ite_eq_right h]; exact (hind θ).1
    have hinv0 : 0 ≤ (‖Complex.I + ξ * A * x‖ ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg _)
    refine ⟨mul_nonneg (add_nonneg (norm_nonneg _) (hind θ').1) (hamp0 w y z Y), ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_right (add_le_add (le_add_of_nonneg_right hinv0) hmono)
        (hamp0 w y z Y)
    · have h2 : ((‖Complex.I + ξ * A * x‖ ^ 2)⁻¹) * amp w y z Y ≤ 1 :=
        (mul_le_mul hinv ha1 (hamp0 w y z Y) zero_le_one).trans_eq (one_mul 1)
      have h3 : (if A * ‖x‖ ≤ θ then (1 : ℝ) else 0) * amp w y z Y ≤ 1 :=
        (mul_le_mul (hind θ).2 ha1 (hamp0 w y z Y) zero_le_one).trans_eq (one_mul 1)
      change (‖μf w y z Y‖ + (‖Complex.I + ξ * A * x‖ ^ 2)⁻¹ +
        if A * ‖x‖ ≤ θ then 1 else 0) * amp w y z Y ≤ 2 / pc + 1 + 1
      rw [add_mul, add_mul]
      exact add_le_add (add_le_add hμamp h2) h3
  -- measurability on the tile
  have hGm : ∀ w y u u', Measurable fun x : (t.Lab × TileField (b * q)) × ℝ =>
      G w y x.1 x.2 u u' := fun w y u u' => by
    simp only [hGD]
    refine tileInputs_meas_inv _ (fun k l => ?_) u u'
    simp only [hD, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply,
      Matrix.diagonal_apply]
    by_cases hkl : k = l
    · simp only [hkl, ite_true]
      by_cases hl : l = tileCtr b q <;> simp only [hl, ite_true, ite_false] <;> fun_prop
    · simp only [hkl, ite_false]
      fun_prop
  have hampm : ∀ w y, Measurable fun x : (t.Lab × TileField (b * q)) × ℝ =>
      amp w y x.1 x.2 := fun w y => by
    refine (((Finset.measurable_sum _ fun u _ => ?_).norm.pow_const 2).const_mul (4 * a))
    exact (hGm w y _ u).mul measurable_const
  have hμm : ∀ w y, Measurable fun x : (t.Lab × TileField (b * q)) × ℝ => μf w y x.1 x.2 := by
    intro w y
    have hprob : IsProbabilityMeasure (shiftLaw χ (A / s.p) (copyBeta τ n).toNNReal) := hshift
    by_cases hr0 : 0 < r
    · simp only [hμf, ite_eq_left hr0]
      exact (tileInputs_meas_closeMean _ _).comp
        (measurable_const.add (measurable_const.mul (hGm w y _ _)))
    · simp only [hμf, ite_eq_right hr0]
      exact measurable_const
  have hindm : ∀ w y (κ' : ℝ), Measurable fun x : (t.Lab × TileField (b * q)) × ℝ =>
      if A * ‖G w y x.1 x.2 (tileCtr b q) (tileCtr b q)‖ ≤ κ' then (1 : ℝ) else 0 :=
    fun w y κ' => Measurable.ite (measurableSet_le ((hGm w y _ _).norm.const_mul A)
      measurable_const) measurable_const measurable_const
  have hΦm : ∀ w y, Measurable fun x : (t.Lab × TileField (b * q)) × ℝ => Φ w y x.1 x.2 :=
    fun w y => ((hμm w y).norm.add (hindm w y θ')).mul (hampm w y)
  have hΨm : ∀ w y, Measurable fun x : (t.Lab × TileField (b * q)) × ℝ => Ψ w y x.1 x.2 :=
    fun w y => (((hμm w y).norm.add
      (((measurable_const.add (measurable_const.mul (hGm w y _ _))).norm.pow_const 2).inv)).add
        (hindm w y θ)).mul (hampm w y)
  -- the law of the closed shifts of the first contact
  set ρ : Measure (Fin e.m → ℝ) := stateLaw (fun _ => e.shift) B with hρ
  set ps : Measure ℝ := partialShift χ A (s.p * copyBeta τ n) (n - r) with hps
  have hsum : ρ.map (fun y => ∑ x ∈ S, s.p * y x) = ps := by
    have hprob : IsProbabilityMeasure (shiftLaw χ (A / s.p) (copyBeta τ n).toNNReal) := hshift
    exact tileInputs_shift_sum (A := A) hχ ht.p_pos hβ0.le B S hSB hScard
  have hρp : IsProbabilityMeasure ρ := by rw [hρ]; infer_instance
  have hsumm : Measurable fun y : Fin e.m → ℝ => ∑ x ∈ S, s.p * y x :=
    Finset.measurable_sum _ fun x _ => (measurable_pi_apply x).const_mul _
  have hpsp : IsProbabilityMeasure ps :=
    hsum ▸ (Measure.isProbabilityMeasure_map_iff hsumm.aemeasurable).2 inferInstance
  -- measurability on the experiment
  have hμlaw : e.law = Measure.pi fun _ : Site m => t.law s ν := rfl
  have hTm : Measurable T := (e.state_measurable B i j).norm.pow_const 2
  have hcm : Measurable c := by
    have h1 : Measurable fun p : e.Ω × (Fin e.m → ℝ) => e.copyMean p.1 B p.2 i := by
      unfold Removal.copyMean
      by_cases h : 0 < openCount (e.closed B) i
      · simp only [ite_eq_left h]
        exact (tileInputs_meas_closeMean _ _).comp (measurable_const.add
          (measurable_const.mul ((e.state_measurable B i i).sub measurable_const)))
      · simp only [ite_eq_right h]
        exact measurable_const
    have h2 : Measurable fun p : e.Ω × (Fin e.m → ℝ) => e.resolvent p.1 B p.2 i i := by
      refine tileInputs_meas_inv (fun p : e.Ω × (Fin e.m → ℝ) => scatArg
        (physHam (e.ham p.1) (e.str p.1) (e.closed B) (p.2 ∘ e.lab)) (e.absorb p.1 B) e.E 0)
        (fun k l => ?_) i i
      simp only [scatArg, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply,
        Matrix.diagonal_apply, smul_eq_mul]
      refine (((Complex.measurable_ofReal.comp (e.ham_measurable B k l)).sub
        measurable_const).sub (measurable_const.mul ?_)).sub measurable_const
      by_cases hkl : k = l
      · simp only [hkl, ite_true]
        exact Complex.measurable_ofReal.comp (e.absorb_measurable B l)
      · simp only [hkl, ite_false]
        exact measurable_const
    exact h1.norm.add (Measurable.ite (measurableSet_le (h2.norm.const_mul A) measurable_const)
      measurable_const measurable_const)
  have hHm : ∀ x x', Measurable fun w : Site m → t.Sample => H w x x' := fun x x' => by
    simp only [hH, torusHam, Matrix.add_apply, Matrix.diagonal_apply, gluePot]
    split_ifs <;> fun_prop
  have hstrm : ∀ z, Measurable fun w : Site m → t.Sample => e.str w z := fun z => hreg.meas_str z
  have hQm : ∀ x x' : ↥(Set.range ι)ᶜ,
      Measurable fun p : (Site m → t.Sample) × (Fin e.m → ℝ) => Q p.1 p.2 x x' := by
    intro x x'
    have hVm : Measurable fun p : (Site m → t.Sample) × (Fin e.m → ℝ) => V p.1 p.2 x.val := by
      refine tileInputs_meas_extend κ hκ (fun p : (Site m → t.Sample) × (Fin e.m → ℝ) =>
        v p.1 p.2) (fun z => ?_) x.val
      refine Finset.measurable_sum _ fun k _ => ?_
      split_ifs
      · exact ((hstrm z).comp measurable_fst).mul
          ((measurable_pi_apply (e.lab (z, k))).comp measurable_snd)
      · exact measurable_const
    have hAfm : Measurable fun p : (Site m → t.Sample) × (Fin e.m → ℝ) => Af p.1 x.val :=
      tileInputs_meas_extend κ hκ (fun p : (Site m → t.Sample) × (Fin e.m → ℝ) => e.absorb p.1 B)
        (fun z => ((hstrm z).comp measurable_fst).mul measurable_const) x.val
    have hgm : Measurable fun p : (Site m → t.Sample) × (Fin e.m → ℝ) =>
        gluePot b q m s.M (fun c => (p.1 c).2.2) x.val := by
      unfold gluePot
      fun_prop
    simp only [hQdef, Matrix.of_apply, hN]
    refine measurable_const.add ?_
    split_ifs
    · exact ((Complex.measurable_ofReal.comp (hgm.add hVm)).sub measurable_const).sub
        (measurable_const.mul (Complex.measurable_ofReal.comp hAfm))
    · exact measurable_const
  -- the exterior matrix is almost surely invertible
  have hQae : ∀ᵐ p ∂(e.law.prod ρ), IsUnit (Q p.1 p.2).det := by
    have hfield : MeasureTheory.QuasiMeasurePreserving
        (fun (w : Site m → t.Sample) (x : Site m × (Fin (b * q) × Fin (b * q))) =>
          (w x.1).2.2 x.2)
        (Measure.pi fun _ : Site m => t.law s ν) (Measure.pi fun _ => gaussianReal 0 1) := by
      have h22 : Measurable fun u : t.Sample => u.2.2 := measurable_snd.comp measurable_snd
      have hγ : IsProbabilityMeasure (tileGauss (b * q)) := by unfold tileGauss; infer_instance
      have hmp : IsProbabilityMeasure ((t.law s ν).map fun u => u.2.2) :=
        (Measure.isProbabilityMeasure_map_iff h22.aemeasurable).2 inferInstance
      have hac : (t.law s ν).map (fun u => u.2.2) ≪ tileGauss (b * q) :=
        Measure.absolutelyContinuous_of_le_smul (Tile.law_field_le ht hν hR)
      have h1m : Measurable fun (w : Site m → t.Sample) (c : Site m) => (w c).2.2 :=
        Measurable.of_eval fun c => h22.comp (measurable_pi_apply c)
      have h1 : MeasureTheory.QuasiMeasurePreserving (fun (w : Site m → t.Sample) (c : Site m) =>
          (w c).2.2) (Measure.pi fun _ : Site m => t.law s ν)
          (Measure.pi fun _ : Site m => tileGauss (b * q)) := by
        refine ⟨h1m.aemeasurable, ?_⟩
        rw [Measure.pi_map_pi fun _ => h22.aemeasurable]
        exact tileInputs_pi_ac hac
      have h2 : MeasureTheory.QuasiMeasurePreserving
          (fun (z : Site m → TileField (b * q)) (x : Site m × (Fin (b * q) × Fin (b * q))) =>
            z x.1 x.2) (Measure.pi fun _ : Site m => tileGauss (b * q))
          (Measure.pi fun _ => gaussianReal 0 1) := by
        have h2m : Measurable fun (z : Site m → TileField (b * q))
            (x : Site m × (Fin (b * q) × Fin (b * q))) => z x.1 x.2 :=
          Measurable.of_eval fun x => (measurable_pi_apply x.2).comp (measurable_pi_apply x.1)
        refine ⟨h2m.aemeasurable, ?_⟩
        unfold tileGauss
        rw [tileInputs_curry]
      exact h2.comp h1
    have hy : ∀ y, ∀ᵐ w ∂e.law, IsUnit (Q w y).det := by
      intro y
      set st : (Site m → Fin 3) → Site (b * m) → ℝ := fun k z =>
        atCentres b q m (fun c => if k c = 1 then s.p else 0) (κ z) with hst
      set C : (Site m → Fin 3) → Matrix ↥(Set.range ι)ᶜ ↥(Set.range ι)ᶜ ℂ := fun k =>
        Matrix.of fun x x' => (torusHam (b * m * q) 0 x.val x'.val : ℂ) +
          if x = x' then ((Function.extend κ (fun z => ∑ l : Fin n,
              if (z, l) ∈ e.closed B then st k z * y (e.lab (z, l)) else 0) 0 x.val : ℝ) : ℂ) -
            Complex.I * ((Function.extend κ (fun z =>
              st k z * (τ + copyBeta τ n * openCount (e.closed B) z)) 0 x.val : ℝ) : ℂ)
          else 0 with hC
      have hQC : ∀ w, Q w y = Matrix.diagonal (fun x : ↥(Set.range ι)ᶜ =>
          (((w (tileOf b q m x.val)).2.2 (tilePos b q m x.val) / Real.sqrt s.M - s.E : ℝ) : ℂ)) +
            C fun c => (w c).1 := by
        intro w
        have hV' : V w y = Function.extend κ (fun z => ∑ l : Fin n,
            if (z, l) ∈ e.closed B then st (fun c => (w c).1) z * y (e.lab (z, l)) else 0) 0 := rfl
        have hAf' : Af w = Function.extend κ (fun z =>
            st (fun c => (w c).1) z * (τ + copyBeta τ n * openCount (e.closed B) z)) 0 := rfl
        ext x x'
        simp only [hQdef, hC, Matrix.of_apply, Matrix.add_apply, Matrix.diagonal_apply, hN]
        by_cases h : x = x'
        · subst h
          simp only [ite_true]
          rw [hV', hAf']
          simp only [gluePot]
          push_cast
          ring
        · rw [ite_eq_right (fun h' => h (Subtype.ext h')), ite_eq_right h, ite_eq_right h, zero_add]
      have h1 : ∀ᵐ w ∂(Measure.pi fun _ : Site m => t.law s ν), ∀ k : Site m → Fin 3,
          (Matrix.diagonal (fun x : ↥(Set.range ι)ᶜ =>
            (((w (tileOf b q m x.val)).2.2 (tilePos b q m x.val) / Real.sqrt s.M - s.E : ℝ) : ℂ)) +
              C k).det ≠ 0 := by
        rw [ae_all_iff]
        intro k
        exact hfield.ae (tileInputs_det_ae (fun x : ↥(Set.range ι)ᶜ =>
          (tileOf b q m x.val, tilePos b q m x.val)) (C k) ht.M_pos s.E)
      refine h1.mono fun w hw => ?_
      rw [hQC]
      exact isUnit_iff_ne_zero.2 (hw _)
    have hm : MeasurableSet {p : e.Ω × (Fin e.m → ℝ) | ¬ IsUnit (Q p.1 p.2).det} := by
      have : Measurable fun p : (Site m → t.Sample) × (Fin e.m → ℝ) => (Q p.1 p.2).det :=
        tileInputs_meas_det _ hQm
      have h : {p : (Site m → t.Sample) × (Fin e.m → ℝ) | ¬ IsUnit (Q p.1 p.2).det} =
          (fun p => (Q p.1 p.2).det) ⁻¹' {0} := by
        ext p
        simp [isUnit_iff_ne_zero]
      change MeasurableSet {p : (Site m → t.Sample) × (Fin e.m → ℝ) | ¬ IsUnit (Q p.1 p.2).det}
      rw [h]
      exact this (measurableSet_singleton 0)
    have : IsProbabilityMeasure e.law :=
      (inferInstance : IsProbabilityMeasure (Measure.pi fun _ : Site m => t.law s ν))
    rw [ae_iff, Measure.prod_apply_symm hm]
    refine (lintegral_congr fun y => ?_).trans lintegral_zero
    exact ae_iff.1 (hy y)
  -- almost every exterior allows the elimination of the other sites
  have hoffae : ∀ᵐ w ∂(Measure.pi fun _ : Site m => t.law s ν), ∀ᵐ z ∂t.present,
      IsUnit (offBlock κ s.E (H (Function.update w c0 (1, z)))).det := by
    have h1 : ∀ᵐ w ∂(Measure.pi fun _ : Site m => t.law s ν), IsUnit (offBlock κ s.E (H w)).det :=
      offBlock_isUnit (χ := χ) (A := A) (τ := τ) (m := m) (n := n) ht hν hR
    rw [← tileInputs_mix_update (t.law s ν) c0] at h1
    have h2 := Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_update'.aemeasurable h1)
    refine h2.mono fun w hw => ?_
    exact ae_of_ae_map measurable_prodMk_left.aemeasurable
      ((tileInputs_marked_ac ht).ae_le hw)
  -- resampling the tile and the closed shifts of the first contact
  have hupd : Measurable fun x : ((Site m → t.Sample) × t.Sample) =>
      Function.update x.1 c0 x.2 := measurable_update'
  have hpw : Measurable fun x : (Fin e.m → ℝ) × (Fin e.m → ℝ) => S.piecewise x.2 x.1 := by
    refine measurable_pi_iff.2 fun k => ?_
    by_cases hk : k ∈ S
    · simp only [Finset.piecewise_eq_of_mem _ _ _ hk]; fun_prop
    · simp only [Finset.piecewise_eq_of_notMem _ _ _ hk]; fun_prop
  have hsplit : ∀ F : (Site m → t.Sample) × (Fin e.m → ℝ) → ℝ≥0∞, Measurable F →
      ∫⁻ p, F p ∂(e.law.prod ρ) = ∫⁻ p, (∫⁻ u, ∫⁻ y', F (Function.update p.1 c0 u,
        S.piecewise y' p.2) ∂ρ ∂t.law s ν) ∂(e.law.prod ρ) := by
    intro F hF
    have hF4 : Measurable fun x : (((Site m → t.Sample) × (Fin e.m → ℝ)) × t.Sample) ×
        (Fin e.m → ℝ) => F (Function.update x.1.1.1 c0 x.1.2, S.piecewise x.2 x.1.1.2) := by
      refine hF.comp (Measurable.prodMk ?_ ?_)
      · exact hupd.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst))
      · exact hpw.comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
          measurable_snd)
    have hF3 := hF4.lintegral_prod_right' (ν := ρ)
    have hF2 := hF3.lintegral_prod_right' (ν := t.law s ν)
    have : ∀ a', IsProbabilityMeasure (if a' ∈ B then e.shift else Measure.dirac (0 : ℝ)) :=
      fun a' => by split_ifs <;> infer_instance
    have hmixy : ∀ w', ∫⁻ y, F (w', y) ∂ρ =
        ∫⁻ y, ∫⁻ y', F (w', S.piecewise y' y) ∂ρ ∂ρ := fun w' => by
      have h := tileInputs_mix (fun a' => if a' ∈ B then e.shift else Measure.dirac (0 : ℝ)) S
      change (ρ.prod ρ).map (fun p => S.piecewise p.2 p.1) = ρ at h
      conv_lhs => rw [← h]
      rw [lintegral_map (f := fun y => F (w', y)) (hF.comp measurable_prodMk_left) hpw,
        lintegral_prod (fun z => F (w', S.piecewise z.2 z.1))]
      exact ((hF.comp measurable_prodMk_left).comp hpw).aemeasurable
    have hlawp : IsProbabilityMeasure e.law :=
      (inferInstance : IsProbabilityMeasure (Measure.pi fun _ : Site m => t.law s ν))
    refine (lintegral_prod _ hF.aemeasurable).trans
      (Eq.trans ?_ (lintegral_prod _ hF2.aemeasurable).symm)
    have hFw : Measurable fun w => ∫⁻ y, F (w, y) ∂ρ := hF.lintegral_prod_right' (ν := ρ)
    have hmixw : ∫⁻ w, ∫⁻ y, F (w, y) ∂ρ ∂(Measure.pi fun _ : Site m => t.law s ν) =
        ∫⁻ w, ∫⁻ u, ∫⁻ y, F (Function.update w c0 u, y) ∂ρ ∂t.law s ν
          ∂(Measure.pi fun _ : Site m => t.law s ν) := by
      conv_lhs => rw [← tileInputs_mix_update (t.law s ν) c0]
      rw [lintegral_map hFw hupd,
        lintegral_prod (fun z => ∫⁻ y, F (Function.update z.1 c0 z.2, y) ∂ρ)]
      exact (hFw.comp hupd).aemeasurable
    refine hmixw.trans (lintegral_congr fun w => ?_)
    refine (lintegral_congr fun u => hmixy _).trans (lintegral_lintegral_swap ?_)
    have : Measurable fun x : t.Sample × (Fin e.m → ℝ) =>
        ∫⁻ y', F (Function.update w c0 x.1, S.piecewise y' x.2) ∂ρ :=
      hF3.comp (((measurable_const.prodMk measurable_snd).prodMk measurable_fst))
    exact this.aemeasurable
  -- the integral over the tile and the closed shifts for one exterior
  have hinner : ∀ (w : Site m → t.Sample) (y : Fin e.m → ℝ)
      (F : (Site m → t.Sample) × (Fin e.m → ℝ) → ℝ≥0∞) (f : t.Lab × TileField (b * q) → ℝ → ℝ),
      Measurable F → Measurable (Function.uncurry f) →
      (∀ w' y'', T (w', y'') = 0 → F (w', y'') = 0) →
      (∀ z y', IsUnit (offBlock κ s.E (H (Function.update w c0 (1, z)))).det →
        F (Function.update w c0 (1, z), S.piecewise y' y) =
          ENNReal.ofReal (f z (∑ x ∈ S, s.p * y' x))) →
      (∀ᵐ z ∂t.present, IsUnit (offBlock κ s.E (H (Function.update w c0 (1, z)))).det) →
      ∫⁻ u, ∫⁻ y', F (Function.update w c0 u, S.piecewise y' y) ∂ρ ∂t.law s ν =
        ENNReal.ofReal s.p * ∫⁻ z, ∫⁻ Y, ENNReal.ofReal (f z Y) ∂ps ∂t.present := by
    intro w y F f hF hf hF0 hFf hae
    have hFm : Measurable fun x : t.Sample × (Fin e.m → ℝ) =>
        F (Function.update w c0 x.1, S.piecewise x.2 y) :=
      hF.comp ((hupd.comp (measurable_const.prodMk measurable_fst)).prodMk
        (hpw.comp (measurable_const.prodMk measurable_snd)))
    rw [tileInputs_marked ht hp' (fun u => ∫⁻ y', F (Function.update w c0 u, S.piecewise y' y) ∂ρ)
      (hFm.lintegral_prod_right' (ν := ρ))]
    · congr 1
      refine lintegral_congr_ae (hae.mono fun z hz => ?_)
      change ∫⁻ y', F (Function.update w c0 (1, z), S.piecewise y' y) ∂ρ =
        ∫⁻ Y, ENNReal.ofReal (f z Y) ∂ps
      rw [← hsum, lintegral_map (f := fun Y => ENNReal.ofReal (f z Y))
        ((hf.comp measurable_prodMk_left).ennreal_ofReal) hsumm]
      exact lintegral_congr fun y' => hFf z y' hz
    · intro z
      refine (lintegral_congr fun y' => ?_).trans lintegral_zero
      refine hF0 _ _ ?_
      have h0 : e.str (Function.update w c0 (0, z)) i = 0 := by
        refine (hstr _ i).trans ?_
        unfold atCentres
        rw [ite_eq_left hci]
        change (if (Function.update w c0 (0, z) (tileOf b q m (κ i))).1 = 1 then s.p else 0) = 0
        rw [← hc0, Function.update_self]
        exact ite_eq_right (show (0 : Fin 3) ≠ 1 by decide)
      change ‖e.state _ B _ i j‖ ^ 2 = 0
      rw [tileInputs_state_zero e _ B _ hij (Or.inl h0), norm_zero]
      norm_num
  -- the local incident average of the tile
  have hF1 : Measurable fun p => ENNReal.ofReal (c p * T p) := (hcm.mul hTm).ennreal_ofReal
  have hF2 : Measurable fun p => ENNReal.ofReal (T p) := hTm.ennreal_ofReal
  have hlawp : IsProbabilityMeasure e.law :=
    (inferInstance : IsProbabilityMeasure (Measure.pi fun _ : Site m => t.law s ν))
  have hoffae' : ∀ᵐ p ∂(e.law.prod ρ), ∀ᵐ z ∂t.present,
      IsUnit (offBlock κ s.E (H (Function.update p.1 c0 (1, z)))).det :=
    Measure.quasiMeasurePreserving_fst.ae hoffae
  change ∫⁻ p, ENNReal.ofReal (c p * T p) ∂(e.law.prod ρ) ≤
    ENNReal.ofReal ε * ∫⁻ p, ENNReal.ofReal (T p) ∂(e.law.prod ρ) + ENNReal.ofReal δ
  rw [hsplit _ hF1, hsplit _ hF2]
  refine (lintegral_mono_ae (g := fun p => ENNReal.ofReal ε * (∫⁻ u, ∫⁻ y',
      ENNReal.ofReal (T (Function.update p.1 c0 u, S.piecewise y' p.2)) ∂ρ ∂t.law s ν) +
      ENNReal.ofReal δ) ?_).trans (le_of_eq ?_)
  swap
  · rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const, measure_univ, mul_one]
  filter_upwards [hQae, hoffae'] with p hQu hae
  obtain ⟨w, y⟩ := p
  have hT0 : ∀ w' y'', T (w', y'') = 0 → ENNReal.ofReal (T (w', y'')) = 0 := fun w' y'' h => by
    rw [h, ENNReal.ofReal_zero]
  have hcT0 : ∀ w' y'', T (w', y'') = 0 → ENNReal.ofReal (c (w', y'') * T (w', y'')) = 0 :=
    fun w' y'' h => by rw [h, mul_zero, ENNReal.ofReal_zero]
  rw [hinner w y (fun p => ENNReal.ofReal (c p * T p)) (Φ w y) hF1 (hΦm w y) hcT0
      (fun z y' h => congrArg ENNReal.ofReal (hmatch w y y' z hQu h).2) hae,
    hinner w y (fun p => ENNReal.ofReal (T p)) (amp w y) hF2 (hampm w y) hT0
      (fun z y' h => congrArg ENNReal.ofReal (hmatch w y y' z hQu h).1) hae]
  have hJT : ∫⁻ z, ∫⁻ Y, ENNReal.ofReal (amp w y z Y) ∂ps ∂t.present =
      ENNReal.ofReal (∫ z, ∫ Y, amp w y z Y ∂ps ∂t.present) :=
    tileInputs_lintegral_two (amp w y) (hampm w y) (hamp0 w y) 1
      (fun z Y => (hbd w y hQu z Y).2.trans (sub_le_self _ (sq_nonneg _)))
  have hJΨ : ∫⁻ z, ∫⁻ Y, ENNReal.ofReal (Ψ w y z Y) ∂ps ∂t.present =
      ENNReal.ofReal (∫ z, ∫ Y, Ψ w y z Y ∂ps ∂t.present) :=
    tileInputs_lintegral_two (Ψ w y) (hΨm w y)
      (fun z Y => (hΨbd w y hQu z Y).1.trans (hΨbd w y hQu z Y).2.1) _
      (fun z Y => (hΨbd w y hQu z Y).2.2)
  have hLI : (∫ z, ∫ Y, Ψ w y z Y ∂ps ∂t.present) ≤
      ε * (∫ z, ∫ Y, amp w y z Y ∂ps ∂t.present) + δ :=
    hinc r hrn (Z w y) (g w y) (hext w y hQu)
  have hJ : ∫⁻ z, ∫⁻ Y, ENNReal.ofReal (Φ w y z Y) ∂ps ∂t.present ≤
      ENNReal.ofReal ε * (∫⁻ z, ∫⁻ Y, ENNReal.ofReal (amp w y z Y) ∂ps ∂t.present) +
        ENNReal.ofReal δ := by
    refine (lintegral_mono fun z => lintegral_mono fun Y =>
      ENNReal.ofReal_le_ofReal (hΨbd w y hQu z Y).2.1).trans ?_
    rw [hJΨ, hJT, ← ENNReal.ofReal_mul' (integral_nonneg fun z => integral_nonneg fun Y =>
      hamp0 w y z Y)]
    exact (ENNReal.ofReal_le_ofReal hLI).trans ENNReal.ofReal_add_le
  have hsp : ENNReal.ofReal s.p ≤ 1 := by
    have hΛ : 1 ≤ s.Λ := by
      have hprior := ht.prior
      have hγ : IsProbabilityMeasure (tileGauss (b * q)) := by unfold tileGauss; infer_instance
      have h1 : t.present Set.univ ≤ ENNReal.ofReal s.Λ := by
        unfold Tile.present
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        refine (lintegral_mono ht.sup_dens).trans_eq ?_
        rw [lintegral_const, measure_univ, mul_one]
      rw [ht.mass] at h1
      exact ENNReal.one_le_ofReal.1 h1
    refine ENNReal.ofReal_le_one.2 ?_
    have h1 := ht.small
    rw [hp', zero_mul, add_zero] at h1
    nlinarith [ht.p_pos]
  calc ENNReal.ofReal s.p * ∫⁻ z, ∫⁻ Y, ENNReal.ofReal (Φ w y z Y) ∂ps ∂t.present
      ≤ ENNReal.ofReal s.p * (ENNReal.ofReal ε *
          (∫⁻ z, ∫⁻ Y, ENNReal.ofReal (amp w y z Y) ∂ps ∂t.present) + ENNReal.ofReal δ) :=
        mul_le_mul_right hJ _
    _ = ENNReal.ofReal ε * (ENNReal.ofReal s.p *
          (∫⁻ z, ∫⁻ Y, ENNReal.ofReal (amp w y z Y) ∂ps ∂t.present)) +
          ENNReal.ofReal s.p * ENNReal.ofReal δ := by rw [mul_add, mul_left_comm]
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left' hsp)

/-- The mean of a family of state functions as one integral for each set of closures. -/
private theorem tileInputs_mean_eq (e : Removal) [IsProbabilityMeasure e.shift]
    [IsFiniteMeasure e.law] (F : Finset (Fin e.m) → e.Ω × (Fin e.m → ℝ) → ℝ) (r : ℝ)
    (hF : ∀ B, Integrable (F B) (e.law.prod (stateLaw (fun _ => e.shift) B))) :
    e.mean (fun w B y => F B (w, y)) r =
      ∑ B, clockWeight e.m r B * ∫ p, F B p ∂(e.law.prod (stateLaw (fun _ => e.shift) B)) := by
  unfold Removal.mean clockMix
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun B _ => by rw [integral_const_mul, integral_prod _ (hF B)]
  · exact fun B _ => ((hF B).integral_prod_left).const_mul _

/-- The angular input (54.2) [eq:C1] of the experiment of a tile law. -/
private theorem tileInputs_angular {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m] {χ : ℝ → ℝ}
    (hχ : IsShiftCutoff χ) {s : TileScale} {A τ ξ w K D : ℝ} {t : Tile b q} {ν : Measure ℝ}
    (ht : t.IsTileLaw s) (hp' : s.p' = 0) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (hA : 0 < A) (hξ : 0 < ξ) (hn : 1 ≤ n) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hD : 8 ≤ D) (hw : 0 ≤ w ^ (-600 : ℝ)) (hrow1 : w ^ (-600 : ℝ) ≤ K ^ (-401 : ℝ))
    (hrow2 : K ^ (401 : ℝ) ≤ w ^ (604 : ℝ))
    (hinc : LocalIncident χ s A τ ξ (w ^ (-600 : ℝ)) (w ^ (604 : ℝ))
      (((b * m : ℕ) : ℝ) ^ (-D)) t n) (r : ℝ) (hr : 0 ≤ r) :
    let e := tileRemoval χ s A τ t ν m n
    e.mean (fun w' B y => ∑ i, (‖e.copyMean w' B y i‖ +
        if e.Astar * ‖e.resolvent w' B y i i‖ ≤ K ^ (401 : ℝ) then 1 else 0) *
          siteEnergy (e.state w' B y) i) r ≤
      K ^ (-401 : ℝ) * e.mean (fun w' B y => transEnergy (e.state w' B y)) r +
        (e.N : ℝ) ^ (-2 : ℝ) := by
  intro e
  classical
  have hreg : e.IsRegular := tileRemoval_isRegular ht hν hR hA
  have hshift : IsProbabilityMeasure e.shift := e.shift_isProb hχ
  have hlam : IsProbabilityMeasure (t.law s ν) := Tile.law_isProbability ht hν hR
  have hlaw : IsProbabilityMeasure e.law :=
    (inferInstance : IsProbabilityMeasure (Measure.pi fun _ : Site m => t.law s ν))
  have hβ0 : 0 < copyBeta τ n := by
    unfold copyBeta
    exact div_pos (by linarith) (by exact_mod_cast hn)
  have hN0 : 0 < (e.N : ℝ) := by
    exact_mod_cast Nat.pos_of_neZero e.N
  have hN1 : (1 : ℝ) ≤ (e.N : ℝ) := by
    exact_mod_cast Nat.pos_of_neZero e.N
  have hstr0 : ∀ (w' : e.Ω) z, 0 ≤ e.str w' z := fun w' z => by
    change 0 ≤ atCentres b q m (fun c => if (w' c).1 = 1 then s.p else 0) _
    unfold atCentres
    dsimp only
    split_ifs
    exacts [ht.p_pos.le, le_rfl, le_rfl]
  have huni : ∀ (w' : e.Ω) (B : Finset (Fin e.m)) (y : Fin e.m → ℝ),
      e.state w' B y ∈ unitaryGroup (Site e.N) ℂ := fun w' B y =>
    (e.state_unitary hτ0.le hτ1.le (hstr0 w') B y).1
  set c : Finset (Fin e.m) → Site e.N → e.Ω × (Fin e.m → ℝ) → ℝ := fun B i p =>
    ‖e.copyMean p.1 B p.2 i‖ +
      if A * ‖e.resolvent p.1 B p.2 i i‖ ≤ K ^ (401 : ℝ) then 1 else 0 with hc
  set T : Finset (Fin e.m) → Site e.N → Site e.N → e.Ω × (Fin e.m → ℝ) → ℝ := fun B i j p =>
    ‖(e.state p.1 B p.2 - 1) i j‖ ^ 2 with hT
  set F : Finset (Fin e.m) → e.Ω × (Fin e.m → ℝ) → ℝ := fun B p =>
    ∑ i, ∑ j, c B i p * T B i j p * chordSq e.N i j with hF
  set G : Finset (Fin e.m) → e.Ω × (Fin e.m → ℝ) → ℝ := fun B p =>
    ∑ i, ∑ j, T B i j p * chordSq e.N i j with hG
  have hL : (fun (w' : e.Ω) (B : Finset (Fin e.m)) (y : Fin e.m → ℝ) =>
      ∑ i, (‖e.copyMean w' B y i‖ +
        if e.Astar * ‖e.resolvent w' B y i i‖ ≤ K ^ (401 : ℝ) then 1 else 0) *
          siteEnergy (e.state w' B y) i) = fun w' B y => F B (w', y) := by
    funext w' B y
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold siteEnergy scatW
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  have hRr : (fun (w' : e.Ω) (B : Finset (Fin e.m)) (y : Fin e.m → ℝ) =>
      transEnergy (e.state w' B y)) = fun w' B y => G B (w', y) := by
    funext w' B y
    rfl
  -- measurability and bounds
  have hcm : ∀ B i, Measurable (c B i) := fun B i => by
    have h1 : Measurable fun p : e.Ω × (Fin e.m → ℝ) => e.copyMean p.1 B p.2 i := by
      unfold Removal.copyMean
      by_cases h : 0 < openCount (e.closed B) i
      · simp only [ite_eq_left h, Matrix.sub_apply]
        exact (tileInputs_meas_closeMean _ _).comp (measurable_const.add
          (measurable_const.mul ((e.state_measurable B i i).sub measurable_const)))
      · simp only [ite_eq_right h]
        exact measurable_const
    have h2 : Measurable fun p : e.Ω × (Fin e.m → ℝ) => e.resolvent p.1 B p.2 i i := by
      refine tileInputs_meas_inv (fun p : e.Ω × (Fin e.m → ℝ) => scatArg
        (physHam (e.ham p.1) (e.str p.1) (e.closed B) (p.2 ∘ e.lab)) (e.absorb p.1 B) e.E 0)
        (fun k l => ?_) i i
      simp only [scatArg, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply,
        Matrix.diagonal_apply, smul_eq_mul]
      refine (((Complex.measurable_ofReal.comp (e.ham_measurable B k l)).sub
        measurable_const).sub (measurable_const.mul ?_)).sub measurable_const
      by_cases hkl : k = l
      · simp only [hkl, ite_true]
        exact Complex.measurable_ofReal.comp (e.absorb_measurable B l)
      · simp only [hkl, ite_false]
        exact measurable_const
    exact h1.norm.add (Measurable.ite (measurableSet_le (h2.norm.const_mul A) measurable_const)
      measurable_const measurable_const)
  have hTm : ∀ B i j, Measurable (T B i j) := fun B i j => by
    simp only [hT, Matrix.sub_apply]
    exact ((e.state_measurable B i j).sub measurable_const).norm.pow_const 2
  have hTij : ∀ B i j p, i ≠ j → T B i j p = ‖e.state p.1 B p.2 i j‖ ^ 2 := fun B i j p h => by
    simp only [hT, Matrix.sub_apply, Matrix.one_apply_ne h, sub_zero]
  have hT1 : ∀ B i j p, i ≠ j → T B i j p ≤ 1 := fun B i j p h => by
    rw [hTij B i j p h]
    exact (tileInputs_rows (huni _ _ _) h).trans (sub_le_self _ (sq_nonneg _))
  have hc0 : ∀ B i p, 0 ≤ c B i p := fun B i p => by
    refine add_nonneg (norm_nonneg _) ?_
    split_ifs <;> norm_num
  have hcT : ∀ B i j p, i ≠ j → c B i p * T B i j p ≤ 2 / copyBeta τ n + 1 := by
    intro B i j p h
    have hind : (if A * ‖e.resolvent p.1 B p.2 i i‖ ≤ K ^ (401 : ℝ) then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    have hT0 : 0 ≤ T B i j p := sq_nonneg _
    have hμ : ‖e.copyMean p.1 B p.2 i‖ * T B i j p ≤ 2 / copyBeta τ n := by
      unfold Removal.copyMean
      split_ifs with hr0
      swap
      · rw [norm_zero, zero_mul]; positivity
      set k := openCount (e.closed B) i with hk
      have hkn : k ≤ n := by
        rw [hk]
        unfold openCount
        exact (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, Fintype.card_fin]; rfl)
      have htk : copyT e.τ (e.closed B) i = τ + copyBeta τ n * k := rfl
      have htk0 : 0 < τ + copyBeta τ n * k :=
        lt_of_lt_of_le hτ0 (le_add_of_nonneg_right (mul_nonneg hβ0.le (Nat.cast_nonneg _)))
      have htk1 : τ + copyBeta τ n * k ≤ 1 := by
        have h1 : copyBeta τ n * k ≤ copyBeta τ n * n :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hkn) hβ0.le
        have h2 : copyBeta τ n * n = 1 - τ := by
          unfold copyBeta
          have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
          field_simp
        linarith
      have hP : copyP e.τ (e.closed B) i = copyBeta τ n / (τ + copyBeta τ n * k) := rfl
      have hP0 : 0 < copyP e.τ (e.closed B) i := by rw [hP]; exact div_pos hβ0 htk0
      have hP1 : copyP e.τ (e.closed B) i ≤ 1 := by
        have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hr0
        have h2 : copyBeta τ n * 1 ≤ copyBeta τ n * k := mul_le_mul_of_nonneg_left h1 hβ0.le
        rw [hP, div_le_one htk0]
        linarith
      have hPβ : copyBeta τ n ≤ copyP e.τ (e.closed B) i := by
        rw [hP, le_div_iff₀ htk0]
        exact mul_le_of_le_one_right hβ0.le htk1
      rw [Matrix.sub_apply, Matrix.one_apply_eq]
      refine (tileInputs_mean_amp (ν := e.shift) (β := copyBeta τ n) hβ0 hP0 hP1 hT0 ?_).trans ?_
      · rw [hTij B i j p h]
        exact tileInputs_rows (huni _ _ _) h
      · exact div_le_div_of_nonneg_left zero_le_two hβ0 hPβ
    have h2 : (if A * ‖e.resolvent p.1 B p.2 i i‖ ≤ K ^ (401 : ℝ) then (1 : ℝ) else 0) *
        T B i j p ≤ 1 := (mul_le_mul hind (hT1 B i j p h) hT0 zero_le_one).trans_eq (one_mul 1)
    simp only [hc]
    rw [add_mul]
    exact add_le_add hμ h2
  have hint : ∀ B i j, Integrable (fun p => c B i p * T B i j p * chordSq e.N i j)
      (e.law.prod (stateLaw (fun _ => e.shift) B)) := by
    intro B i j
    refine Integrable.of_bound
      (((hcm B i).mul (hTm B i j)).mul measurable_const).aestronglyMeasurable
      ((2 / copyBeta τ n + 1) * chordSq e.N i j) (ae_of_all _ fun p => ?_)
    have h0 := (tileInputs_chord e.N i j).1
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hc0 B i p) (sq_nonneg _)) h0)]
    by_cases h : i = j
    · subst h
      rw [(tileInputs_chord e.N i i).2.2, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (hcT B i j p h) h0
  have hintT : ∀ B i j, Integrable (fun p => T B i j p * chordSq e.N i j)
      (e.law.prod (stateLaw (fun _ => e.shift) B)) := by
    intro B i j
    refine Integrable.of_bound ((hTm B i j).mul measurable_const).aestronglyMeasurable
      (chordSq e.N i j) (ae_of_all _ fun p => ?_)
    have h0 := (tileInputs_chord e.N i j).1
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) h0)]
    by_cases h : i = j
    · subst h
      rw [(tileInputs_chord e.N i i).2.2, mul_zero]
    · exact mul_le_of_le_one_left h0 (hT1 B i j p h)
  have hFi : ∀ B, Integrable (F B) (e.law.prod (stateLaw (fun _ => e.shift) B)) := fun B =>
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint B i j
  have hGi : ∀ B, Integrable (G B) (e.law.prod (stateLaw (fun _ => e.shift) B)) := fun B =>
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hintT B i j
  -- one set of closures
  have hB : ∀ B, ∫ p, F B p ∂(e.law.prod (stateLaw (fun _ => e.shift) B)) ≤
      K ^ (-401 : ℝ) * ∫ p, G B p ∂(e.law.prod (stateLaw (fun _ => e.shift) B)) +
        (e.N : ℝ) ^ (-2 : ℝ) := by
    intro B
    set μ := e.law.prod (stateLaw (fun _ => e.shift) B) with hμ
    have hprob : ∀ a', IsProbabilityMeasure (if a' ∈ B then e.shift else Measure.dirac (0 : ℝ)) :=
      fun a' => by split_ifs <;> infer_instance
    have hμp : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
    set δ : ℝ := (e.N : ℝ) ^ (-D) with hδ
    have hδ0 : 0 ≤ δ := Real.rpow_nonneg hN0.le _
    have hK0 : 0 ≤ K ^ (-401 : ℝ) := hw.trans hrow1
    have hpair : ∀ i j, ∫ p, c B i p * T B i j p * chordSq e.N i j ∂μ ≤
        K ^ (-401 : ℝ) * ∫ p, T B i j p * chordSq e.N i j ∂μ + δ * chordSq e.N i j := by
      intro i j
      have h0 := (tileInputs_chord e.N i j).1
      by_cases h : i = j
      · subst h
        simp only [(tileInputs_chord e.N i i).2.2, mul_zero, integral_zero, add_zero, le_refl]
      rw [integral_mul_const, integral_mul_const, ← mul_assoc, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ h0
      have hcTm : Integrable (fun p => c B i p * T B i j p) μ :=
        Integrable.of_bound ((hcm B i).mul (hTm B i j)).aestronglyMeasurable
          (2 / copyBeta τ n + 1) (ae_of_all _ fun p => by
            rw [Real.norm_of_nonneg (mul_nonneg (hc0 B i p) (sq_nonneg _))]
            exact hcT B i j p h)
      have hTi : Integrable (T B i j) μ :=
        Integrable.of_bound (hTm B i j).aestronglyMeasurable 1 (ae_of_all _ fun p => by
          rw [Real.norm_of_nonneg (show 0 ≤ T B i j p from sq_nonneg _)]
          exact hT1 B i j p h)
      have hTeq : T B i j = fun p => ‖e.state p.1 B p.2 i j‖ ^ 2 := funext fun p => hTij B i j p h
      have key : ∫⁻ p, ENNReal.ofReal (c B i p * T B i j p) ∂μ ≤
          ENNReal.ofReal (w ^ (-600 : ℝ)) * ∫⁻ p, ENNReal.ofReal (T B i j p) ∂μ +
            ENNReal.ofReal δ := by
        rw [hTeq]
        exact tileInputs_pair hχ ht hp' hν hR hA hξ hn hτ0 hτ1 hrow2 hinc B i j h
      have hT0 : 0 ≤ ∫ p, T B i j p ∂μ := integral_nonneg fun p => sq_nonneg _
      rw [← ofReal_integral_eq_lintegral_ofReal hcTm
          (ae_of_all _ fun p => mul_nonneg (hc0 B i p) (sq_nonneg _)),
        ← ofReal_integral_eq_lintegral_ofReal hTi (ae_of_all _ fun p => sq_nonneg _),
        ← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_add (mul_nonneg hw hT0) hδ0,
        ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hw hT0) hδ0)] at key
      exact key.trans (add_le_add (mul_le_mul_of_nonneg_right hrow1 hT0) le_rfl)
    have hsumF : ∫ p, F B p ∂μ = ∑ i, ∑ j, ∫ p, c B i p * T B i j p * chordSq e.N i j ∂μ := by
      simp only [hF]
      rw [integral_finsetSum]
      · exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hint B i j
      · exact fun i _ => integrable_finsetSum _ fun j _ => hint B i j
    have hsumG : ∫ p, G B p ∂μ = ∑ i, ∑ j, ∫ p, T B i j p * chordSq e.N i j ∂μ := by
      simp only [hG]
      rw [integral_finsetSum]
      · exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hintT B i j
      · exact fun i _ => integrable_finsetSum _ fun j _ => hintT B i j
    have hchord : ∑ i, ∑ j, δ * chordSq e.N i j ≤ (e.N : ℝ) ^ (-2 : ℝ) := by
      have hcard : (Fintype.card (Site e.N) : ℝ) = (e.N : ℝ) ^ 2 := by
        rw [Fintype.card_prod, ZMod.card, sq]
        push_cast
        ring
      have h1 : ∑ i, ∑ j, δ * chordSq e.N i j ≤
          ∑ _i : Site e.N, ∑ _j : Site e.N, δ * (e.N : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (tileInputs_chord e.N i j).2.1 hδ0
      refine h1.trans ?_
      rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, hcard]
      have h2 : (e.N : ℝ) ^ 2 * ((e.N : ℝ) ^ 2 * (δ * (e.N : ℝ) ^ 2)) = (e.N : ℝ) ^ (6 - D) := by
        rw [hδ, show (6 : ℝ) - D = ((6 : ℕ) : ℝ) + -D by push_cast; ring,
          Real.rpow_add hN0, Real.rpow_natCast]
        ring
      rw [h2]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    rw [hsumF, hsumG]
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j).trans ?_
    simp only [Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    refine add_le_add (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hchord
    rw [Finset.mul_sum]
  -- the clock average
  have hw0 : ∀ B : Finset (Fin e.m), 0 ≤ clockWeight e.m r B := fun B => by
    have h1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (Real.exp_pos _).le _)
  have hw1 : ∑ B : Finset (Fin e.m), clockWeight e.m r B = 1 := by
    unfold clockWeight
    have h := Fintype.sum_pow_mul_eq_add_pow (Fin e.m) (1 - Real.exp (-r)) (Real.exp (-r))
    rwa [Fintype.card_fin, sub_add_cancel, one_pow] at h
  rw [hL, hRr, tileInputs_mean_eq e F r hFi, tileInputs_mean_eq e G r hGi]
  refine (Finset.sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (hB B) (hw0 B)).trans
    (le_of_eq ?_)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun B _ => by ring

/-- The rows of the angular exponents: `w^{-600} ≤ K^{-401}` and `K^{401} ≤ w^{604}`. -/
private theorem tileInputs_exponents {K w : ℝ} (hK : (4 * Real.pi) ^ (4 : ℕ) ≤ K)
    (h2 : K ≤ 4 * Real.pi * w) :
    0 < w ∧ w ^ (-600 : ℝ) ≤ K ^ (-401 : ℝ) ∧ K ^ (401 : ℝ) ≤ w ^ (604 : ℝ) := by
  have hc : (12 : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
  set c := 4 * Real.pi with hcdef
  have hc0 : 0 < c := by linarith
  have hK0 : 0 < K := (by positivity : 0 < c ^ 4).trans_le hK
  have hw : K / c ≤ w := by rw [div_le_iff₀ hc0]; linarith
  have hKc : 0 < K / c := by positivity
  have hw0 : 0 < w := hKc.trans_le hw
  have hlc : 0 < Real.log c := Real.log_pos (by linarith)
  have hlK : 4 * Real.log c ≤ Real.log K := by
    have := Real.log_le_log (by positivity) hK
    rwa [Real.log_pow] at this
  have hlw : Real.log K - Real.log c ≤ Real.log w := by
    rw [← Real.log_div hK0.ne' hc0.ne']; exact Real.log_le_log hKc hw
  refine ⟨hw0, ?_, ?_⟩
  · rw [Real.rpow_def_of_pos hw0, Real.rpow_def_of_pos hK0]
    exact Real.exp_le_exp.2 (by nlinarith)
  · rw [Real.rpow_def_of_pos hw0, Real.rpow_def_of_pos hK0]
    exact Real.exp_le_exp.2 (by nlinarith)

end Elimination

/-! ### The adapter -/

/-- The incident average with factor `w^{-600}`, threshold `w^{604}` and additive error `N^{-D}`,
`D ≥ 8`, and the bounds (44.3)–(44.5) at size `K` give the hypotheses of Proposition 29 [pr:decay]
when `w ≤ K ≤ 4πw`. The threshold on `K` does not depend on the mesh, the number `q` of sites per
unit, the density bound, the strength or the law. -/
theorem inputs_of_tile {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (CT CN : ℝ) (hCT : 1 ≤ CT)
    (hCN : 0 < CN) : ∃ K₀ : ℝ, ∀ K w : ℝ, K₀ ≤ K → w ≤ K → K ≤ 4 * Real.pi * w →
    ∀ (Cin Cbox Cst D ξ A τ : ℝ) (b q m n l₀ : ℕ) [NeZero b] [NeZero q] [NeZero m] (s : TileScale)
      (t : Tile b q) (ν : Measure ℝ), 8 ≤ D → 0 < ξ → 0 < A → 1 ≤ n → t.IsTileLaw s → s.p' = 0 →
      IsProbabilityMeasure ν → (∀ᵐ y ∂ν, |y| ≤ s.R) →
      0 < τ → τ ≤ Real.exp (-(2 * (CT * K))) →
      Real.exp (CN * K) ≤ (b * m : ℕ) → ((b * m : ℕ) : ℝ) ≤ 2 * Real.exp (CN * K) →
      1 ≤ l₀ → (l₀ : ℝ) ≤ Real.exp (2 * K) →
      LocalIncident χ s A τ ξ (w ^ (-600 : ℝ)) (w ^ (604 : ℝ)) (((b * m : ℕ) : ℝ) ^ (-D)) t n →
      TimeBounds (tileRemoval χ s A τ t ν m n) K Cin Cbox Cst (CT * K) l₀ →
      (tileRemoval χ s A τ t ν m n).Inputs χ Cin Cbox Cst CT CN K := by
  refine ⟨(4 * Real.pi) ^ (4 : ℕ), fun K w hK hwK hKw Cin Cbox Cst D ξ A τ b q m n l₀ _ _ _ s t ν
    hD hξ hA hn ht hp' hνp hνR hτ0 hτ hN1 hN2 hl1 hl2 hinc htb => ?_⟩
  obtain ⟨hw0, hrow1, hrow2⟩ := tileInputs_exponents hK hKw
  have hK0 : 0 < K := (by positivity : (0 : ℝ) < (4 * Real.pi) ^ (4 : ℕ)).trans_le hK
  have hτ1 : τ < 1 := hτ.trans_lt
    (Real.exp_lt_one_iff.2 (by have := mul_pos (lt_of_lt_of_le one_pos hCT) hK0; linarith))
  refine
    { chi := rfl
      regular := tileRemoval_isRegular ht hνp hνR hA
      clock := ⟨hτ0, hτ⟩
      side := ⟨hN1, hN2⟩
      start := htb.start
      box := ⟨l₀, hl1, hl2, ?_⟩
      fourth := htb.fourth
      terminal := htb.terminal
      angular := fun r hr => tileInputs_angular hχ ht hp' hνp hνR hA hξ hn hτ0 hτ1 hD
        (Real.rpow_nonneg hw0.le _) hrow1 hrow2 hinc r hr.1 }
  set e := tileRemoval χ s A τ t ν m n with he
  have hN0 : (e.N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne e.N)
  have hcard : (Fintype.card (Anderson2D.Site e.N) : ℝ) = (e.N : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, sq]
    push_cast
    ring
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => htb.box z)
    (inv_nonneg.2 (sq_nonneg _))).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
    inv_mul_cancel_left₀ (pow_ne_zero 2 hN0)]

/-! ### The three cases -/

/-- A larger additive error keeps the local incident average. -/
private theorem tileInputs_incident_mono {b q : ℕ} [NeZero b] [NeZero q] {χ : ℝ → ℝ}
    {s : TileScale} {A τ ξ ε θ δ δ' : ℝ} {t : Tile b q} {n : ℕ} (h : δ ≤ δ')
    (H : LocalIncident χ s A τ ξ ε θ δ t n) : LocalIncident χ s A τ ξ ε θ δ' t n :=
  fun r hr Z g hZ => (H r hr Z g hZ).trans (by gcongr)

/-- The side `P ⌈X/P⌉` lies in `[X, 2X]`. -/
private theorem tileInputs_ceil_range {X : ℝ} {P : ℕ} (hP : 0 < P) (hX : (P : ℝ) ≤ X) :
    X ≤ (P * ⌈X / P⌉₊ : ℕ) ∧ ((P * ⌈X / P⌉₊ : ℕ) : ℝ) ≤ 2 * X := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have h0 : 0 ≤ X / P := div_nonneg (hP'.le.trans hX) hP'.le
  have h1 := Nat.le_ceil (X / P)
  have h2 := Nat.ceil_lt_add_one h0
  have h3 : (P : ℝ) * (X / P) = X := by field_simp
  push_cast
  constructor
  · nlinarith
  · nlinarith

/-- The box side `⌈e^K⌉` is at most `e^{2K}`. -/
private theorem tileInputs_ceil_exp {K : ℝ} (hK : 1 ≤ K) :
    ((⌈Real.exp K⌉₊ : ℕ) : ℝ) ≤ Real.exp (2 * K) := by
  have h2 := Nat.ceil_lt_add_one (Real.exp_pos K).le
  have h3 : (2 : ℝ) ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
  have h4 : Real.exp (2 * K) = Real.exp K * Real.exp K := by rw [← Real.exp_add]; ring_nf
  nlinarith

/-- The additive error `e^{-D'k}` is at most `N^{-8}`. -/
private theorem tileInputs_small_error {CN D' k : ℝ} {N : ℝ} (hCN : 500 ≤ CN) (hD : 9 * CN ≤ D')
    (hk : 1 ≤ k) (h0 : 0 < N) (hN : N ≤ 2 * Real.exp (CN * k)) :
    Real.exp (-(D' * k)) ≤ N ^ (-(8 : ℝ)) := by
  rw [Real.rpow_def_of_pos h0]
  refine Real.exp_le_exp.2 ?_
  have h1 := Real.log_le_log h0 hN
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
  have h2 := Real.log_two_lt_d9
  nlinarith

/-- The case of §44: `K = K_E`, `w = u`, one site per unit, `N = P_* ⌈e^{C_N K}/P_*⌉`,
`l₀ = ⌈h⁻¹ e^u⌉`, `τ = e^{-s_*}`. The powers are those of (44.2)–(44.5) [eq:A3], [eq:A4], [eq:A5],
[eq:A6]. -/
theorem edge_inputs {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (CT CN B₀ : ℝ) (hCT : 1 ≤ CT)
    (hCN : 100 * (4 + CT) ≤ CN) (hB₀ : 1 ≤ B₀) :
    ∃ K₀ : ℝ, ∀ M E : ℝ, 1 < M → 0 ≤ E → E ≤ 4 → K₀ ≤ edgeScale M E →
    ∀ (Cin Cbox Cst D ξ η a₀ Bch CΘ C₀ : ℝ) (P m n : ℕ) [NeZero P] [NeZero m], IsPitch M P →
      m = ⌈Real.exp (CN * edgeScale M E) / P⌉₊ → 200 * B₀ + 20 < D → 0 < ξ → 1 ≤ n →
    let K := edgeScale M E
    let u := edgeU M E
    let s := edgeTile M E η a₀ Bch CΘ C₀
    let τ := edgeTau B₀ (CT * K) (P * m)
    ∀ (t : Tile P 1) (ν : Measure ℝ), t.IsTileLaw s → IsCentralShift 3 (u ^ (-C₀)) s.p s.R ν →
      LocalIncident χ s (u ^ (-C₀)) τ ξ (u ^ (-600 : ℝ)) (u ^ (604 : ℝ))
        (((P * m : ℕ) : ℝ) ^ (-D)) t n →
      TimeBounds (tileRemoval χ s (u ^ (-C₀)) τ t ν m n) K Cin Cbox Cst (CT * K)
        ⌈(edgeMesh M E)⁻¹ * Real.exp u⌉₊ →
      (tileRemoval χ s (u ^ (-C₀)) τ t ν m n).Inputs χ Cin Cbox Cst CT CN K := by
  obtain ⟨K₀, h⟩ := inputs_of_tile hχ CT CN hCT (by linarith)
  refine ⟨max K₀ (4 * Real.pi + 5), fun M E hM hE0 hE4 hK Cin Cbox Cst D ξ η a₀ Bch CΘ C₀ P m n
    _ _ hP hm hD hξ hn => ?_⟩
  intro K u s τ t ν ht hν hinc htb
  have hπ := Real.pi_gt_three
  have hK1 : K₀ ≤ K := (le_max_left _ _).trans hK
  have hK2 : 4 * Real.pi + 5 ≤ K := (le_max_right _ _).trans hK
  have hM0 : 0 < M := by linarith
  have hlM : 0 < Real.log M := Real.log_pos hM
  have hE : |E| = E := abs_of_nonneg hE0
  have hKe : K = M * (4 - E) + Real.log M := by simp only [K, edgeScale, hE]
  have hue : u = M * (4 - E) + Real.log M / (4 * Real.pi) := by simp only [u, edgeU, hE]
  have hd : 0 ≤ M * (4 - E) := mul_nonneg hM0.le (by linarith)
  have hq : Real.log M / (4 * Real.pi) ≤ Real.log M / 12 := by gcongr; linarith
  have huK : u ≤ K := by linarith
  have hKu : K ≤ 4 * Real.pi * u := by
    have : 4 * Real.pi * u = 4 * Real.pi * (M * (4 - E)) + Real.log M := by
      rw [hue]; field_simp
    rw [this, hKe]; nlinarith
  have hu1 : 1 ≤ u := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hsq : Real.sqrt M ≤ Real.exp (K / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hM0]
    exact Real.exp_le_exp.2 (by linarith)
  have hP0 : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have hPle : (P : ℝ) ≤ Real.exp (CN * K) := by
    have h1 := (abs_le.1 hP.2).2
    have h2 : (1 : ℝ) ≤ Real.exp (K / 2) := Real.one_le_exp (by linarith)
    have h3 : (102 : ℝ) ≤ Real.exp K := by
      have h4 := Real.add_one_le_exp (K / 4)
      have h5 : Real.exp K = Real.exp (K / 4) ^ 4 := by rw [← Real.exp_natCast_mul]; ring_nf
      have h6 : (4 : ℝ) ≤ Real.exp (K / 4) := by linarith
      rw [h5]
      calc (102 : ℝ) ≤ 4 ^ 4 := by norm_num
        _ ≤ _ := by gcongr
    calc (P : ℝ) ≤ 102 * Real.exp (K / 2) := by linarith
      _ ≤ Real.exp K * Real.exp (K / 2) := by gcongr
      _ = Real.exp (K + K / 2) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  have hN := tileInputs_ceil_range hP0 hPle
  rw [← hm] at hN
  have hNge : (1 : ℝ) ≤ ((P * m : ℕ) : ℝ) := (Real.one_le_exp (by nlinarith)).trans hN.1
  have hmesh : 0 < edgeMesh M E := Real.sqrt_pos.2 (div_pos (by linarith) hM0)
  have hl : (edgeMesh M E)⁻¹ * Real.exp u ≤ Real.exp K := by
    have h1 : (edgeMesh M E)⁻¹ ≤ Real.sqrt M := by
      unfold edgeMesh
      rw [← Real.sqrt_inv]
      refine Real.sqrt_le_sqrt ?_
      rw [inv_div]
      exact div_le_self hM0.le hu1
    calc _ ≤ Real.exp (Real.log M / 2) * Real.exp u := by
          gcongr
          refine h1.trans (le_of_eq ?_)
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hM0]; ring_nf
      _ = Real.exp (Real.log M / 2 + u) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  refine h K u hK1 huK hKu Cin Cbox Cst D ξ _ τ P 1 m n _ s t ν (by linarith) hξ
    (Real.rpow_pos_of_pos (by linarith) _) hn ht rfl hν.prob hν.support (Real.exp_pos _) ?_ hN.1
    hN.2 (Nat.one_le_ceil_iff.2 (by positivity)) ?_ hinc htb
  · refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have h1 : 0 ≤ Real.log (10 * ((P * m : ℕ) : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
    have h2 : 0 ≤ CT * K := by nlinarith
    nlinarith
  · exact (Nat.cast_le.2 (Nat.ceil_mono hl)).trans (tileInputs_ceil_exp (by linarith))

/-- The case of §65: `K = w = k`, mesh `h_k = 1/⌈e^{Ak}⌉`, pitch `100`, `N = 100 ⌈e^{C_N k}/100⌉`,
`l₀ = ⌈e^k⌉`, `τ = e^{-C_* k}` with `B₀ = 10⁶`, and both coefficients of (64.5)
[disp:recursion:5] equal to one. The threshold on `k` does not depend on `A`, `U` or the density
bound. -/
theorem near_inputs {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (CT CN Cs : ℝ) (hCT : 1 ≤ CT)
    (hCN : 100 * (4 + CT) ≤ CN) (hCs : 1000 * 10 ^ 6 * (CT + 2 * CN + 1) ≤ Cs) :
    ∃ k₀ : ℝ, ∀ k : ℝ, k₀ ≤ k →
    ∀ (A u Cst D' ξ a₀ Bch CΘ C₀ : ℝ) (m n : ℕ) [NeZero (meshInv A k)] [NeZero m],
      m = ⌈Real.exp (CN * k) / 100⌉₊ → 9 * CN ≤ D' → 0 < ξ → 1 ≤ n →
    let s := nearTile A k u a₀ Bch CΘ C₀
    let τ := Real.exp (-(Cs * k))
    ∀ (t : Tile 100 (meshInv A k)) (ν : Measure ℝ), t.IsTileLaw s →
      IsCentralShift 3 (k ^ (-C₀)) s.p s.R ν →
      LocalIncident χ s (k ^ (-C₀)) τ ξ (k ^ (-600 : ℝ)) (k ^ (604 : ℝ))
        (Real.exp (-(D' * k))) t n →
      TimeBounds (tileRemoval χ s (k ^ (-C₀)) τ t ν m n) k 1 1 Cst (CT * k) ⌈Real.exp k⌉₊ →
      (tileRemoval χ s (k ^ (-C₀)) τ t ν m n).Inputs χ 1 1 Cst CT CN k := by
  obtain ⟨K₀, h⟩ := inputs_of_tile hχ CT CN hCT (by linarith)
  refine ⟨max K₀ 1, fun k hk A u Cst D' ξ a₀ Bch CΘ C₀ m n _ _ hm hD hξ hn => ?_⟩
  intro s τ t ν ht hν hinc htb
  have hk1 : K₀ ≤ k := (le_max_left _ _).trans hk
  have hk2 : 1 ≤ k := (le_max_right _ _).trans hk
  have h100 : ((100 : ℕ) : ℝ) ≤ Real.exp (CN * k) := by
    push_cast; nlinarith [Real.add_one_le_exp (CN * k)]
  have hN := tileInputs_ceil_range (P := 100) (by norm_num) h100
  rw [show ⌈Real.exp (CN * k) / (100 : ℕ)⌉₊ = m by rw [hm]; norm_num] at hN
  refine h k k hk1 le_rfl (by nlinarith [Real.pi_gt_three]) 1 1 Cst 8 ξ _ τ 100 _ m n _ s t ν le_rfl
    hξ (Real.rpow_pos_of_pos (by linarith) _) hn ht rfl hν.prob hν.support (Real.exp_pos _) ?_ hN.1
    hN.2 (Nat.one_le_ceil_iff.2 (Real.exp_pos _)) (tileInputs_ceil_exp hk2)
    (tileInputs_incident_mono (tileInputs_small_error (by linarith) hD hk2
      ((Real.exp_pos _).trans_le hN.1) hN.2) hinc) htb
  exact Real.exp_le_exp.2 (by nlinarith)

/-- The case of §66: `K = w = u`, mesh `a`, `⌈1/a⌉` sites per unit, pitch `100`,
`N = 100 ⌈e^{C_N u}/100⌉`, `l₀ = ⌈e^u⌉`, `τ = e^{-C_τ u}`, the late law of full variance with
`p = σ = e^{-100P}`, and both coefficients equal to `3 C_in + 1`. The threshold on `u` does not
depend on the mesh. -/
theorem grow_inputs {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (CT CN Cs : ℝ) (hCT : 1 ≤ CT)
    (hCN : 100 * (4 + CT) ≤ CN) (hCs : 1000 * 10 ^ 6 * (CT + 2 * CN + 1) ≤ Cs) :
    ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u →
    ∀ (a Cin Cst D' ξ η a₀ Bch CΘ C₀ : ℝ) (m n : ℕ) [NeZero ⌈1 / a⌉₊] [NeZero m],
      0 < a → 2 * Real.pi * u ≤ Real.log (1 / a) → m = ⌈Real.exp (CN * u) / 100⌉₊ →
      9 * CN ≤ D' → 0 < ξ → 1 ≤ n →
    let s := growTile a u η a₀ Bch CΘ C₀
    let τ := Real.exp (-(Cs * u))
    ∀ (t : Tile 100 ⌈1 / a⌉₊) (ν : Measure ℝ), t.IsTileLaw s →
      IsCentralShift 3 (u ^ (-C₀)) s.p s.R ν →
      LocalIncident χ s (u ^ (-C₀)) τ ξ (u ^ (-600 : ℝ)) (u ^ (604 : ℝ))
        (Real.exp (-(D' * u))) t n →
      TimeBounds (tileRemoval χ s (u ^ (-C₀)) τ t ν m n) u (3 * Cin + 1) (3 * Cin + 1) Cst (CT * u)
        ⌈Real.exp u⌉₊ →
      (tileRemoval χ s (u ^ (-C₀)) τ t ν m n).Inputs χ (3 * Cin + 1) (3 * Cin + 1) Cst CT CN u := by
  obtain ⟨K₀, h⟩ := inputs_of_tile hχ CT CN hCT (by linarith)
  refine ⟨max K₀ 1, fun u hu a Cin Cst D' ξ η a₀ Bch CΘ C₀ m n _ _ _ _ hm hD hξ hn => ?_⟩
  intro s τ t ν ht hν hinc htb
  have hk1 : K₀ ≤ u := (le_max_left _ _).trans hu
  have hk2 : 1 ≤ u := (le_max_right _ _).trans hu
  have h100 : ((100 : ℕ) : ℝ) ≤ Real.exp (CN * u) := by
    push_cast; nlinarith [Real.add_one_le_exp (CN * u)]
  have hN := tileInputs_ceil_range (P := 100) (by norm_num) h100
  rw [show ⌈Real.exp (CN * u) / (100 : ℕ)⌉₊ = m by rw [hm]; norm_num] at hN
  refine h u u hk1 le_rfl (by nlinarith [Real.pi_gt_three]) _ _ Cst 8 ξ _ τ 100 _ m n _ s t ν le_rfl
    hξ (Real.rpow_pos_of_pos (by linarith) _) hn ht rfl hν.prob hν.support (Real.exp_pos _) ?_ hN.1
    hN.2 (Nat.one_le_ceil_iff.2 (Real.exp_pos _)) (tileInputs_ceil_exp hk2)
    (tileInputs_incident_mono (tileInputs_small_error (by linarith) hD hk2
      ((Real.exp_pos _).trans_le hN.1) hN.2) hinc) htb
  exact Real.exp_le_exp.2 (by nlinarith)

end AndersonEdge
