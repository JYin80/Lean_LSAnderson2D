module

public import AndersonEdge.Incident.Defect
public import AndersonEdge.Incident.Exterior
public import AndersonEdge.Well.PinLaw

/-!
# Small responses on a tile with pins

The four steps of §§47.2–47.4 on a tile with any number of sites per unit, with free powers, as they
are used in §60.4 [ss:well:4]: the bound of the inverse on the core under a law with bounded
density, the small responses for literal pins, the large old shifts, and the passage from literal
pins to the pin maps. All bounds are uniform in the exterior and in the source.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Well

open Chart Incident

/-- The compression of the inverse to the core of a tile. -/
def coreInv {b q : ℕ} (s : TileScale) [NeZero b] [NeZero q]
    (G : Matrix (Fin (b * q) × Fin (b * q)) (Fin (b * q) × Fin (b * q)) ℂ) :
    Matrix (tileSquare b q s.rc) (tileSquare b q s.rc) ℂ := G.submatrix Subtype.val Subtype.val

/-- The incident intensity `4 a |(G g)(o)|²` at the centre (§47 [sec:incident]). -/
def tileAmp {b q : ℕ} [NeZero b] [NeZero q] (s : TileScale) (x : TileField (b * q)) (y a : ℝ)
    (Z : Matrix (Fin (b * q) × Fin (b * q)) (Fin (b * q) × Fin (b * q)) ℂ)
    (g : Fin (b * q) × Fin (b * q) → ℂ) : ℝ :=
  4 * a * ‖∑ j, localG s x y a Z (tileCtr b q) j * g j‖ ^ 2

/-! ### Euclidean norms and compressions -/

private theorem response_vlen_nonneg {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (v : ι → 𝕜) :
    0 ≤ vlen v := Real.sqrt_nonneg _

/-- An entry is at most the Euclidean norm. -/
private theorem response_norm_le_vlen {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (v : ι → 𝕜) (i : ι) :
    ‖v i‖ ≤ vlen v :=
  Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- The restriction along an injective map does not increase the norm. -/
private theorem response_vlen_comp {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [RCLike 𝕜] {f : κ → ι}
    (hf : Function.Injective f) (v : ι → 𝕜) : vlen (v ∘ f) ≤ vlen v := by
  classical
  refine Real.sqrt_le_sqrt ?_
  have h := Finset.sum_image (s := Finset.univ) (f := fun i => ‖v i‖ ^ 2) (g := f)
    fun i _ j _ hij => hf hij
  exact h.symm.trans_le (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)

/-- A submatrix along injective maps has no larger operator norm. -/
private theorem response_opLe_sub {ι κ ι' κ' 𝕜 : Type*} [Fintype ι] [Fintype κ] [Fintype ι']
    [Fintype κ'] [RCLike 𝕜] {A : Matrix ι κ 𝕜} {t : ℝ} (h : OpLe A t) {f : ι' → ι} {k : κ' → κ}
    (hf : Function.Injective f) (hk : Function.Injective k) : OpLe (A.submatrix f k) t := by
  intro v
  have h1 : ∀ j, Function.extend k v 0 (k j) = v j := hk.extend_apply v 0
  have h2 : ∀ i, i ∉ Set.range k → Function.extend k v 0 i = 0 := fun i hi =>
    Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hi ⟨a, ha⟩
  have h3 : A.submatrix f k *ᵥ v = (A *ᵥ Function.extend k v 0) ∘ f := by
    funext i
    exact Fintype.sum_of_injective k hk _ (fun j => A (f i) j * Function.extend k v 0 j)
      (fun j hj => by rw [h2 j hj, mul_zero]) fun j => congrArg (A (f i) (k j) * ·) (h1 j).symm
  have h4 : vlen (Function.extend k v 0) = vlen v := by
    refine congrArg Real.sqrt (Fintype.sum_of_injective k hk _ _ (fun j hj => ?_) fun j => ?_).symm
    · rw [h2 j hj, norm_zero, zero_pow two_ne_zero]
    · rw [h1]
  rw [h3, ← h4]
  exact (response_vlen_comp hf _).trans (h _)

private theorem response_vlen_re_im {ι : Type*} [Fintype ι] (w : ι → ℂ) :
    vlen w ^ 2 = vlen (fun i => (w i).re) ^ 2 + vlen (fun i => (w i).im) ^ 2 := by
  rw [vlen, vlen, vlen, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, sq, sq]

/-- The operator norm of a real matrix is the same on complex vectors. -/
private theorem response_opLe_map {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι κ ℝ} {t : ℝ}
    (ht : 0 ≤ t) (h : OpLe A t) : OpLe (A.map fun r => (r : ℂ)) t := by
  intro v
  have hre : (fun i => ((A.map (fun r => (r : ℂ)) *ᵥ v) i).re) = A *ᵥ fun j => (v j).re := by
    funext i
    simp [Matrix.mulVec, dotProduct]
  have him : (fun i => ((A.map (fun r => (r : ℂ)) *ᵥ v) i).im) = A *ᵥ fun j => (v j).im := by
    funext i
    simp [Matrix.mulVec, dotProduct]
  refine le_of_sq_le_sq ?_ (mul_nonneg ht (response_vlen_nonneg v))
  have hv : vlen v ^ 2 = vlen (fun j => (v j).re) ^ 2 + vlen (fun j => (v j).im) ^ 2 :=
    response_vlen_re_im v
  rw [response_vlen_re_im, hre, him, mul_pow, hv, mul_add, ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (response_vlen_nonneg _) (h _) 2)
    (pow_le_pow_left₀ (response_vlen_nonneg _) (h _) 2)

/-! ### Elimination of a block with real entries -/

/-- The Schur term with arbitrary instances. -/
private theorem response_blockSchur {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (S : Set ι)
    [Fintype S] [DecidableEq S] : blockSchur A S = A.submatrix Subtype.val (Subtype.val : S → ι) *
      (blockOf A S)⁻¹ * A.submatrix (Subtype.val : S → ι) Subtype.val := by
  unfold blockSchur
  congr!

/-- Elimination of a set `S` of sites on whose rows and columns a complex matrix `N` is a real
matrix `A` with invertible block: the inverse on the other sites is that of the Schur complement. -/
private theorem response_schur {V : Type*} [Fintype V] [DecidableEq V] {S : Set V}
    [Fintype S] [DecidableEq S] [Fintype ↥Sᶜ] [DecidableEq ↥Sᶜ]
    {N : Matrix V V ℂ} {A : Matrix V V ℝ} (hu : IsUnit (blockOf A S).det)
    (h : ∀ i j, (i ∈ S ∨ j ∈ S) → N i j = A i j) :
    let B : Matrix ↥Sᶜ ↥Sᶜ ℂ := N.submatrix Subtype.val Subtype.val -
      (blockSchur A S).map fun r => (r : ℂ)
    (IsUnit N.det ↔ IsUnit B.det) ∧ ∀ i j : ↥Sᶜ, N⁻¹ i j = B⁻¹ i j := by
  classical
  intro B
  let e := Equiv.Set.sumCompl S
  have e1 : ∀ i : S, e (Sum.inl i) = i := fun i => Equiv.Set.sumCompl_apply_inl S i
  have e2 : ∀ i : ↥Sᶜ, e (Sum.inr i) = i := fun i => Equiv.Set.sumCompl_apply_inr S i
  let K : Matrix S S ℂ := (blockOf A S).map Complex.ofRealHom
  let K' : Matrix S S ℂ := ((blockOf A S)⁻¹).map Complex.ofRealHom
  let P : Matrix S ↥Sᶜ ℂ := (A.submatrix Subtype.val Subtype.val).map Complex.ofRealHom
  let Q : Matrix ↥Sᶜ S ℂ := (A.submatrix Subtype.val Subtype.val).map Complex.ofRealHom
  let R : Matrix ↥Sᶜ ↥Sᶜ ℂ := N.submatrix Subtype.val Subtype.val
  have hb : N.submatrix e e = fromBlocks K P Q R := by
    ext c d
    rcases c with c | c <;> rcases d with d | d
    · rw [submatrix_apply, e1, e1, h _ _ (Or.inl c.property)]; rfl
    · rw [submatrix_apply, e1, e2, h _ _ (Or.inl c.property)]; rfl
    · rw [submatrix_apply, e2, e1, h _ _ (Or.inr d.property)]; rfl
    · rw [submatrix_apply, e2, e2]; rfl
  have hK1 : K * K' = 1 := by
    simp only [K, K', ← Matrix.map_mul, mul_nonsing_inv _ hu, Matrix.map_one _ (map_zero _)
      (map_one _)]
  have hK2 : K' * K = 1 := mul_eq_one_comm.1 hK1
  let : Invertible K := ⟨K', hK2, hK1⟩
  have hKi : ⅟K = K' := invOf_eq_right_inv hK1
  have hB : R - Q * ⅟K * P = B := by
    rw [hKi, show B = R - (blockSchur A S).map Complex.ofRealHom from rfl, response_blockSchur A S,
      Matrix.map_mul, Matrix.map_mul]
  have hdet : IsUnit N.det ↔ IsUnit (fromBlocks K P Q R) := by
    rw [← hb, isUnit_iff_isUnit_det, det_submatrix_equiv_self]
  have hiff : IsUnit N.det ↔ IsUnit B.det := by
    rw [hdet, isUnit_fromBlocks_iff_of_invertible₁₁, hB, isUnit_iff_isUnit_det]
  refine ⟨hiff, fun i j => ?_⟩
  by_cases hN : IsUnit N.det
  · have hBu : IsUnit (R - Q * ⅟K * P) := by
      rw [hB, isUnit_iff_isUnit_det]; exact hiff.1 hN
    let := hBu.invertible
    let := (hdet.1 hN).invertible
    have hi := invOf_fromBlocks₁₁_eq K P Q R
    simp only [invOf_eq_nonsing_inv] at hi
    rw [← e2 i, ← e2 j, ← submatrix_apply (A := N⁻¹) (r := e) (c := e), ← inv_submatrix_equiv, hb,
      hi, fromBlocks_apply₂₂, ← invOf_eq_nonsing_inv K, hB]
  · rw [nonsing_inv_apply_not_isUnit _ hN, nonsing_inv_apply_not_isUnit _ fun h => hN (hiff.2 h)]
    rfl

/-! ### The matrix of a tile -/

section Tile

variable {b q : ℕ} [NeZero b] [NeZero q] {s : TileScale}
  {Z : Matrix (Fin (b * q) × Fin (b * q)) (Fin (b * q) × Fin (b * q)) ℂ}
  {g : Fin (b * q) × Fin (b * q) → ℂ}

/-- The matrix of a tile with an exterior term: `localG` is its inverse. -/
def response_mat (s : TileScale) (x : TileField (b * q)) (y a : ℝ)
    (Z : Matrix (Fin (b * q) × Fin (b * q)) (Fin (b * q) × Fin (b * q)) ℂ) :
    Matrix (Fin (b * q) × Fin (b * q)) (Fin (b * q) × Fin (b * q)) ℂ :=
  (siteMat s.M s.E x).map (fun r => (r : ℂ)) +
    Matrix.diagonal (fun i => if i = tileCtr b q then (y : ℂ) - Complex.I * a else 0) + Z

private theorem response_localG (x : TileField (b * q)) (y a : ℝ) :
    localG s x y a Z = (response_mat s x y a Z)⁻¹ := by
  rw [localG]
  refine congrArg _ ?_
  ext i j
  by_cases h : i = j
  · subst h
    simp only [response_mat, siteMat, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  · simp [response_mat, siteMat, h]

private theorem response_hop_symm (P : ℕ) (i j : Fin P × Fin P) :
    tileHop P j i = tileHop P i j := by
  simp only [tileHop, Matrix.of_apply, abs_sub_comm (j.1 : ℤ), abs_sub_comm (j.2 : ℤ)]

private theorem response_site_symm {P : ℕ} (M E : ℝ) (x : TileField P) :
    (siteMat M E x)ᵀ = siteMat M E x := by
  have h : (tileHop P)ᵀ = tileHop P := by
    ext i j
    exact response_hop_symm P i j
  rw [siteMat, transpose_sub, transpose_add, h, diagonal_transpose, transpose_smul, transpose_one]

private theorem response_site_ne {P : ℕ} (M E : ℝ) (x : TileField P) {i j : Fin P × Fin P}
    (h : i ≠ j) : siteMat M E x i j = tileHop P i j := by
  simp [siteMat, h]

/-- The matrix of a tile is passive, with the source of the exterior. -/
private theorem response_passive (h : IsExterior s Z g) (x : TileField (b * q)) (y : ℝ) {a : ℝ}
    (ha : 0 ≤ a) : IsPassive (response_mat s x y a Z) (tileCtr b q) g a := by
  refine ⟨?_, ha, ?_⟩
  · rw [response_mat, transpose_add, transpose_add, h.symm, diagonal_transpose, ← transpose_map,
      response_site_symm]
  · have h1 : ((siteMat s.M s.E x).map fun r => (r : ℂ))ᴴ =
        (siteMat s.M s.E x).map fun r => (r : ℂ) := by
      ext i j
      rw [conjTranspose_apply, map_apply, map_apply, Complex.star_def, Complex.conj_ofReal]
      exact congrArg _ (congrFun (congrFun (response_site_symm s.M s.E x) i) j)
    convert h.passive using 1
    rw [response_mat, conjTranspose_add, conjTranspose_add, h1, diagonal_conjTranspose]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply,
      Matrix.diagonal_apply, Pi.star_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      by_cases ho : i = tileCtr b q
      · subst ho
        simp only [ite_true, and_self, Complex.star_def, map_sub, map_mul, Complex.conj_ofReal,
          Complex.conj_I]
        field_simp
        ring
      · have h3 : ¬ (tileCtr b q = i ∧ tileCtr b q = i) := fun e => ho e.1.symm
        simp only [ite_true, ite_eq_right ho, ite_eq_right h3, star_zero]
        ring
    · have h2 : ¬ (tileCtr b q = i ∧ tileCtr b q = j) := fun h => hij (h.1.symm.trans h.2)
      simp only [ite_eq_right hij, ite_eq_right h2]
      ring

private theorem response_ctr_mem (r : ℕ) : tileCtr b q ∈ tileSquare b q r := by
  constructor <;> simp

/-- The real shift at the centre as an added matrix unit. -/
private theorem response_shift (x : TileField (b * q)) (y a : ℝ) : response_mat s x y a Z =
    response_mat s x 0 a Z + Matrix.single (tileCtr b q) (tileCtr b q) (y : ℂ) := by
  ext i j
  simp only [response_mat, Matrix.add_apply, Matrix.diagonal_apply, Matrix.single_apply]
  by_cases hij : i = j
  · subst hij
    by_cases ho : i = tileCtr b q
    · subst ho
      simp
      ring
    · simp [ho, Ne.symm ho]
  · have h2 : ¬ (tileCtr b q = i ∧ tileCtr b q = j) := fun h => hij (h.1.symm.trans h.2)
    simp [hij, h2]

private theorem response_pinField {P : ℕ} {J : Type*} [Fintype J] (pos : J → Fin P × Fin P)
    (M : ℝ) (t : J → ℝ) (x : TileField P) :
    pinField pos M t x = x + pinField pos M t 0 := by
  rw [pinField, pinField, zero_add]

/-- Literal shifts of the field are shifts of the diagonal of `H`. -/
private theorem response_site_pin {P : ℕ} {J : Type*} [Fintype J] (pos : J → Fin P × Fin P)
    {M : ℝ} (hM : 0 < M) (E : ℝ) (t : J → ℝ) (x : TileField P) :
    siteMat M E (pinField pos M t x) =
      siteMat M E x + Matrix.diagonal fun i => ∑ j, if pos j = i then t j else 0 := by
  have hs : Real.sqrt M ≠ 0 := (Real.sqrt_pos.2 hM).ne'
  have h : ∀ i, pinField pos M t x i / Real.sqrt M =
      x i / Real.sqrt M + ∑ j, if pos j = i then t j else 0 := fun i => by
    rw [pinField, Pi.add_apply, Finset.sum_apply, add_div, Finset.sum_div]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [Pi.single_apply]
    by_cases hj : pos j = i
    · rw [ite_eq_left hj, ite_eq_left hj.symm, mul_div_cancel_left₀ _ hs]
    · rw [ite_eq_right hj, ite_eq_right (Ne.symm hj), zero_div]
  simp only [siteMat, h]
  rw [← Matrix.diagonal_add]
  abel

/-- The matrix with literal pins of amplitude `δ`. -/
private theorem response_pinned {J : Type*} [Fintype J] (hM : 0 < s.M)
    (pos : J → Fin (b * q) × Fin (b * q)) (δ : ℝ) (t : J → ℝ) (x : TileField (b * q)) (y a : ℝ) :
    response_mat s (pinField pos s.M (fun j => δ * t j) x) y a Z =
      pinned (response_mat s x y a Z) pos δ t := by
  have h : ((Matrix.diagonal fun i => ∑ j, if pos j = i then δ * t j else 0).map
      fun r => (r : ℂ)) = Matrix.diagonal fun v => ∑ j, if pos j = v then ((δ * t j : ℝ) : ℂ)
        else 0 := by
    rw [Matrix.diagonal_map Complex.ofReal_zero]
    refine congrArg _ (funext fun i => ?_)
    push_cast
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [pinned, response_mat, response_mat, response_site_pin pos hM,
    Matrix.map_add _ Complex.ofReal_add, h]
  abel

/-! ### Measurability -/

private theorem response_meas_det {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    (N : α → Matrix ι ι ℂ) (hN : ∀ i j, Measurable fun t => N t i j) :
    Measurable fun t => (N t).det := by
  simp only [Matrix.det_apply']
  exact Finset.measurable_fun_sum _ fun σ _ =>
    measurable_const.mul (Finset.measurable_fun_prod _ fun i _ => hN _ _)

private theorem response_meas_inv {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    (N : α → Matrix ι ι ℂ) (hN : ∀ i j, Measurable fun t => N t i j) (i j : ι) :
    Measurable fun t => (N t)⁻¹ i j := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine (response_meas_det N hN).inv.mul (response_meas_det _ fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact measurable_const
  · exact hN k l

private theorem response_meas_mat {α : Type*} [MeasurableSpace α] {f : α → TileField (b * q)}
    (hf : Measurable f) {y : α → ℝ} (hy : Measurable y) (a : ℝ) (i j : Fin (b * q) × Fin (b * q)) :
    Measurable fun w => response_mat s (f w) (y w) a Z i j := by
  simp only [response_mat, siteMat, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply,
    Matrix.diagonal_apply]
  have h : Measurable fun w => f w i := (measurable_pi_apply i).comp hf
  split_ifs <;> fun_prop

private theorem response_meas_G {α : Type*} [MeasurableSpace α] {f : α → TileField (b * q)}
    (hf : Measurable f) {y : α → ℝ} (hy : Measurable y) (a : ℝ) (i j : Fin (b * q) × Fin (b * q)) :
    Measurable fun w => localG s (f w) (y w) a Z i j := by
  simp only [response_localG]
  exact response_meas_inv _ (response_meas_mat hf hy a) i j

open Classical in
private theorem response_meas_cap {α : Type*} [MeasurableSpace α] {f : α → TileField (b * q)}
    (hf : Measurable f) {y : α → ℝ} (hy : Measurable y) (a t : ℝ) :
    MeasurableSet {w | OpLe (coreInv s (localG s (f w) (y w) a Z)) t} := by
  have hm : Measurable fun (w : α) (i j : tileSquare b q s.rc) =>
      localG s (f w) (y w) a Z i.val j.val :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => response_meas_G hf hy a _ _
  have hc : IsClosed {f : tileSquare b q s.rc → tileSquare b q s.rc → ℂ |
      OpLe (Matrix.of f) t} := by
    simp only [OpLe, Set.ofPred_forall]
    refine isClosed_iInter fun u => isClosed_le ?_ continuous_const
    have hmul : Continuous fun f : tileSquare b q s.rc → tileSquare b q s.rc → ℂ =>
        Matrix.of f *ᵥ u := Continuous.matrix_mulVec continuous_id continuous_const
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      (((continuous_apply i).comp hmul).norm).pow 2)
  exact hm hc.measurableSet

private theorem response_meas_amp {α : Type*} [MeasurableSpace α] {f : α → TileField (b * q)}
    (hf : Measurable f) {y : α → ℝ} (hy : Measurable y) (a : ℝ) :
    Measurable fun w => tileAmp s (f w) (y w) a Z g := by
  unfold tileAmp
  exact ((Finset.measurable_fun_sum _ fun j _ =>
    (response_meas_G hf hy a _ j).mul_const _).norm.pow_const 2).const_mul _

private theorem response_amp_mem (h : IsExterior s Z g) (x : TileField (b * q)) (y : ℝ) {a : ℝ}
    (ha : 0 ≤ a) : 0 ≤ tileAmp s x y a Z g ∧ tileAmp s x y a Z g ≤ 1 :=
  ⟨mul_nonneg (by linarith) (sq_nonneg _), (localG_passive h x y ha).1⟩

/-- For fixed shifts the matrix of a Gaussian field is almost surely invertible. -/
private theorem response_unit (hM : 0 < s.M) (z : TileField (b * q)) (y a : ℝ) :
    tileGauss (b * q) {x | ¬ IsUnit (response_mat s (x + z) y a Z).det} = 0 := by
  have h := Anderson2D.finite_ae_isUnit_det (response_mat s z y a Z)
    (inv_ne_zero (Real.sqrt_pos.2 hM).ne')
  rw [ae_iff] at h
  refine measure_mono_null ?_ h
  intro x hx hu
  apply hx
  convert hu using 2
  ext i j
  simp only [response_mat, siteMat, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply,
    Matrix.diagonal_apply, Pi.add_apply]
  split_ifs <;> push_cast <;> ring

end Tile

private theorem response_gauss_prob (P : ℕ) : IsProbabilityMeasure (tileGauss P) := by
  unfold tileGauss
  infer_instance

/-- A set of small Gaussian mass for every fixed shift has small mass under a law of labels and
field with bounded density and independent shifts. -/
private theorem response_prior {F Θ L : Type*} [MeasurableSpace F] [MeasurableSpace Θ]
    [MeasurableSpace L] {π : Measure L} [IsProbabilityMeasure π] {γ : Measure F}
    [IsProbabilityMeasure γ] {μ : Measure (L × F)} {Λ₀ : ℝ}
    (hμ : μ ≤ ENNReal.ofReal Λ₀ • π.prod γ) (ρ : Measure Θ) [IsProbabilityMeasure ρ]
    {S : Set (F × Θ)} (hS : MeasurableSet S) {K : ℝ≥0∞} (hK : ∀ θ, γ {x | (x, θ) ∈ S} ≤ K) :
    (μ.prod ρ) {w | (w.1.2, w.2) ∈ S} ≤ ENNReal.ofReal Λ₀ * K := by
  have h1 : (μ.prod ρ) {w | (w.1.2, w.2) ∈ S} ≤
      ENNReal.ofReal Λ₀ * ((π.prod γ).prod ρ) {w | (w.1.2, w.2) ∈ S} := by
    refine (Measure.prod_mono hμ le_rfl _).trans_eq ?_
    rw [Measure.prod_smul_left, smul_apply, smul_eq_mul]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  have hmp : MeasurePreserving (fun w : (L × F) × Θ => (w.1.2, w.2)) ((π.prod γ).prod ρ)
      (γ.prod ρ) := measurePreserving_snd.prod (MeasurePreserving.id ρ)
  rw [show {w : (L × F) × Θ | (w.1.2, w.2) ∈ S} = (fun w => (w.1.2, w.2)) ⁻¹' S from rfl,
    hmp.measure_preimage hS.nullMeasurableSet, Measure.prod_apply_symm hS]
  refine (lintegral_mono (g := fun _ => K) fun θ => hK θ).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- The uniform variables of the pins are almost surely at most one in modulus. -/
private theorem response_cube (J : Type*) [Fintype J] :
    ∀ᵐ t ∂cubeLaw J, ∀ j, |t j| ≤ 1 := by
  have h : ∀ᵐ r ∂jitter, |r| ≤ 1 := by
    unfold jitter
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact abs_le.2 hr
  have : IsProbabilityMeasure jitter := ⟨by
    rw [jitter, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
    norm_num
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩
  rw [ae_all_iff]
  exact fun j => (Measure.quasiMeasurePreserving_eval (fun _ : J => jitter) j).ae h

section Tile

variable {b q : ℕ} [NeZero b] [NeZero q] {s : TileScale}
  {Z : Matrix (Fin (b * q) × Fin (b * q)) (Fin (b * q) × Fin (b * q)) ℂ}
  {g : Fin (b * q) × Fin (b * q) → ℂ}

/-- The data (47.5) [eq:P55] from the column relation (47.3) [eq:P53] and the bound of the inverse
on the core, for the matrix of the whole tile. -/
private theorem response_data (h : IsExterior s Z g) (hM : 0 < s.M) {J : Type*} [Fintype J]
    [DecidableEq J] {pos : J → Fin (b * q) × Fin (b * q)} (hpos : Function.Injective pos)
    (hcore : ∀ j, pos j ∈ tileSquare b q s.rc) {δ a y H q₀ ε v : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a)
    (haδ : a ≤ δ) (hy : |y| ≤ δ) (hH : 0 ≤ H) (hq : q₀ ≤ 1 / 8) (hv : 0 < v) (hε : ε ≤ v / 4)
    {x : TileField (b * q)} {_ : Fintype (tileSquare b q s.rc)}
    (hcol : PinColumn s.M s.E pos (tileCtr b q) (tileSquare b q s.rc) H δ ε x) :
    ∃ R : (J → ℝ) → J → ℂ, ∀ t : J → ℝ, (∀ j, |t j| ≤ 1) →
      IsUnit (response_mat s (pinField pos s.M (fun j => δ * t j) x) y a Z).det →
      OpLe (coreInv s (localG s (pinField pos s.M (fun j => δ * t j) x) y a Z)) v⁻¹ →
      PinData (response_mat s x y a Z) pos (tileCtr b q) δ (2 + H + Fintype.card J * H) q₀
        (((y : ℂ) - Complex.I * a) / δ) (R t) t := by
  obtain ⟨w₀, c, e, hw, hw0, hwH, hrel, hc0, hc, he0, he⟩ := hcol
  have hδ' : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  refine ⟨_, fun t ht hu hcap => pinData_of_relations (response_passive h x y ha).symm hpos hδ hq
    (w := fun i => (w₀ i : ℂ)) (e := fun i => (e i : ℂ)) (c := fun j => (c (pos j) : ℂ))
    (by rw [hw, Complex.ofReal_one]) (fun i => ?_) ?_ hH (fun j => ?_) ?_ ht
    (by rwa [← response_pinned hM]) ?_⟩
  · have h1 : ((siteMat s.M s.E x).map (fun r => (r : ℂ)) *ᵥ fun i => (w₀ i : ℂ)) i =
        (c i : ℂ) + e i := by
      have h2 := congrArg (fun r : ℝ => (r : ℂ)) (congrFun hrel i)
      rw [← Complex.ofReal_add]
      refine Eq.trans ?_ h2
      simp [Matrix.mulVec, dotProduct]
    have h3 : (Z *ᵥ fun i => (w₀ i : ℂ)) i = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j ∈ tileSquare b q s.rc
      · have h4 : Z i j = 0 := (congrFun (congrFun h.symm j) i).trans (h.core j hj i)
        simp only [h4, zero_mul]
      · simp only [hw0 j hj, Complex.ofReal_zero, mul_zero]
    have h5 : (∑ j, if pos j = i then (c (pos j) : ℂ) else 0) = c i := by
      by_cases hi : i ∈ Set.range pos
      · obtain ⟨k, rfl⟩ := hi
        rw [Finset.sum_eq_single k (fun j _ hj => ite_eq_right fun h => hj (hpos h))
          fun h => absurd (Finset.mem_univ k) h, ite_eq_left rfl]
      · rw [hc0 i hi, Complex.ofReal_zero]
        exact Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hi ⟨j, h⟩
    rw [response_mat, Matrix.add_mulVec, Matrix.add_mulVec, Pi.add_apply, Pi.add_apply, h1, h3, h5,
      Matrix.mulVec_diagonal, add_zero]
    refine congrArg _ ?_
    by_cases hi : i = tileCtr b q
    · rw [ite_eq_left hi, ite_eq_left hi, hi, hw, Complex.ofReal_one, mul_one,
        mul_div_cancel₀ _ hδ']
    · rw [ite_eq_right hi, ite_eq_right hi, zero_mul]
  · refine le_trans ?_ hc
    simp only [Complex.norm_real, Real.norm_eq_abs]
    exact (Fintype.sum_of_injective pos hpos _ (fun i => |c i|)
      (fun i hi => by rw [hc0 i hi, abs_zero]) fun _ => rfl).le
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact hwH _
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hδ.le, div_le_iff₀ hδ]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg ha]
    linarith
  · have key : ∀ i ∈ tileSquare b q s.rc,
        ‖(pinG (response_mat s x y a Z) pos δ t *ᵥ fun i => (e i : ℂ)) i‖ ≤ 1 / 4 := by
      intro i hi
      let e' : tileSquare b q s.rc → ℂ := fun j => (e j : ℂ)
      have h1 : (pinG (response_mat s x y a Z) pos δ t *ᵥ fun i => (e i : ℂ)) i =
          (coreInv s (localG s (pinField pos s.M (fun j => δ * t j) x) y a Z) *ᵥ e') ⟨i, hi⟩ := by
        rw [response_localG, response_pinned hM]
        refine (Fintype.sum_of_injective (Subtype.val : tileSquare b q s.rc → _)
          Subtype.val_injective _ _ (fun j hj => ?_) fun j => rfl).symm
        have h2 : e j = 0 := he0 j fun hc => hj ⟨⟨j, hc⟩, rfl⟩
        simp only [h2, Complex.ofReal_zero, mul_zero]
      have h2 : vlen e' ≤ ε := by
        refine (response_vlen_comp Subtype.val_injective fun i => (e i : ℂ)).trans ?_
        refine le_trans (le_of_eq ?_) he
        simp only [vlen, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [h1]
      refine (response_norm_le_vlen _ _).trans ((hcap e').trans ?_)
      rw [inv_mul_le_iff₀ hv]
      linarith
    exact ⟨key _ (response_ctr_mem _), fun j => key _ (hcore j)⟩

/-- On a region in the core without the centre the matrix of the tile is real. -/
private theorem response_real (h : IsExterior s Z g) {S : Set (Fin (b * q) × Fin (b * q))}
    (hS : ∀ i ∈ S, i ∈ tileSquare b q s.rc) (ho : tileCtr b q ∉ S) (x : TileField (b * q))
    (y a : ℝ) (i j : Fin (b * q) × Fin (b * q)) (hij : i ∈ S ∨ j ∈ S) :
    response_mat s x y a Z i j = (siteMat s.M s.E x i j : ℂ) := by
  have hZ : Z i j = 0 := hij.elim (fun hi => h.core i (hS i hi) j) fun hj =>
    (congrFun (congrFun h.symm j) i).trans (h.core j (hS j hj) i)
  have hd : (Matrix.diagonal fun i => if i = tileCtr b q then (y : ℂ) - Complex.I * a else 0) i j =
      0 := by
    by_cases h1 : i = j
    · subst h1
      have h2 : i ≠ tileCtr b q := fun h2 => ho (h2 ▸ hij.elim id id)
      rw [Matrix.diagonal_apply_eq, ite_eq_right h2]
    · exact Matrix.diagonal_apply_ne _ h1
  rw [response_mat, Matrix.add_apply, Matrix.add_apply, hZ, hd, add_zero, add_zero,
    Matrix.map_apply]

/-- The Schur term of a region that stays one site away from the boundary of the core vanishes off
the core. -/
private theorem response_schur_off {M E : ℝ} {r : ℕ} {S : Set (Fin (b * q) × Fin (b * q))}
    (hS : S ⊆ tileSquare b q (r - 1)) (ho : tileCtr b q ∉ S) (x : TileField (b * q)) {i j : ↥Sᶜ}
    (hij : i.val ∉ tileSquare b q r ∨ j.val ∉ tileSquare b q r) :
    blockSchur (siteMat M E x) S i j = 0 := by
  classical
  have key : ∀ k : Fin (b * q) × Fin (b * q), k ∉ tileSquare b q r → ∀ l ∈ S,
      tileHop (b * q) k l = 0 := by
    intro k hk l hl
    rw [tileHop, Matrix.of_apply]
    refine ite_eq_right fun h1 => hk ?_
    have h2 := hS hl
    have h3 : 1 ≤ r := by
      by_contra h3
      have h4 : r = 0 := by omega
      subst h4
      refine ho ?_
      have h5 : l = tileCtr b q := by
        have h6 := abs_le.1 h2.1
        have h7 := abs_le.1 h2.2
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> push_cast at h6 h7 <;> omega
      exact h5 ▸ hl
    have h6 := abs_le.1 h2.1
    have h7 := abs_le.1 h2.2
    have h8 := abs_nonneg ((k.1 : ℤ) - l.1)
    have h9 := abs_nonneg ((k.2 : ℤ) - l.2)
    have h10 := abs_le.1 (show |(k.1 : ℤ) - l.1| ≤ 1 by linarith)
    have h11 := abs_le.1 (show |(k.2 : ℤ) - l.2| ≤ 1 by linarith)
    constructor <;> rw [abs_le] <;> constructor <;> push_cast [Nat.cast_sub h3] at * <;> omega
  rw [response_blockSchur]
  rcases hij with hi | hj
  · rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    have h1 : (i : Fin (b * q) × Fin (b * q)) ≠ l := fun h => i.property (h ▸ l.property)
    rw [submatrix_apply, response_site_ne _ _ _ h1, key _ hi l l.property, zero_mul]
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    have h1 : (l : Fin (b * q) × Fin (b * q)) ≠ j := fun h => j.property (h ▸ l.property)
    rw [submatrix_apply, response_site_ne _ _ _ h1, response_hop_symm, key _ hj l l.property,
      mul_zero]

end Tile

/-- Subtracting the Schur term of a real symmetric matrix keeps a matrix passive on the other
sites. -/
private theorem response_passive_schur {V : Type*} [Fintype V] [DecidableEq V] {S : Set V}
    [DecidableEq ↥Sᶜ] {N : Matrix V V ℂ} {A : Matrix V V ℝ} {o : V} {k : V → ℂ} {a : ℝ}
    (h : IsPassive N o k a) (hA : Aᵀ = A) (ho : o ∉ S) :
    IsPassive (N.submatrix Subtype.val Subtype.val - (blockSchur A S).map fun r => (r : ℂ) :
      Matrix ↥Sᶜ ↥Sᶜ ℂ) ⟨o, ho⟩ (fun i => k i) a := by
  classical
  have h1 : (blockSchur A S)ᵀ = blockSchur A S := by
    have h2 : (blockOf A S)ᵀ = blockOf A S := by
      ext i j
      exact congrFun (congrFun hA i) j
    have h3 : (A.submatrix (Subtype.val : ↥Sᶜ → V) (Subtype.val : S → V))ᵀ =
        A.submatrix Subtype.val Subtype.val := by
      ext i j
      exact congrFun (congrFun hA i) j
    have h4 : (A.submatrix (Subtype.val : S → V) (Subtype.val : ↥Sᶜ → V))ᵀ =
        A.submatrix Subtype.val Subtype.val := by
      ext i j
      exact congrFun (congrFun hA i) j
    rw [response_blockSchur, transpose_mul, transpose_mul, h3, h4, transpose_nonsing_inv, h2,
      Matrix.mul_assoc]
  refine ⟨?_, h.nonneg, ?_⟩
  · rw [transpose_sub, transpose_submatrix, h.symm, ← transpose_map, h1]
  · have h5 : ((blockSchur A S).map fun r => (r : ℂ))ᴴ = (blockSchur A S).map fun r => (r : ℂ) := by
      ext i j
      rw [conjTranspose_apply, map_apply, map_apply, Complex.star_def, Complex.conj_ofReal]
      exact congrArg _ (congrFun (congrFun h1 i) j)
    convert h.passive.submatrix (Subtype.val : ↥Sᶜ → V) using 1
    rw [conjTranspose_sub, h5, sub_sub_sub_cancel_right]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, Matrix.single_apply, vecMulVec_apply, Pi.star_apply, Subtype.ext_iff]

/-! ### The four statements -/

open Classical in
/-- (47.6) [eq:P56] on a tile with literal pins of amplitude `δ`, averaged over a law `μ` of labels
and field with density at most `Λ₀`, for one old shift `|y| ≤ δ` and one strength `a ≤ δ`. The
column relation may fail with probability `θ`; `v⁻¹` is the bound of the inverse on the core, and
`C` is an absolute power. -/
theorem ideal_response : ∃ C : ℝ, 1 ≤ C ∧ ∀ (b q : ℕ) [NeZero b] [NeZero q] (s : TileScale)
    (Z : Matrix (Fin (b * q) × Fin (b * q)) (Fin (b * q) × Fin (b * q)) ℂ)
    (g : Fin (b * q) × Fin (b * q) → ℂ) (L J : Type) [MeasurableSpace L] [Fintype J] [Nonempty J]
    (π : Measure L) (μ : Measure (L × TileField (b * q))) (pos : J → Fin (b * q) × Fin (b * q))
    (Λ₀ δ a y B₁ H η₁ q₀ ε v θ : ℝ), IsExterior s Z g → 0 < s.M → Function.Injective pos →
    (∀ j, pos j ∈ tileSquare b q s.rc) → IsProbabilityMeasure π → IsProbabilityMeasure μ →
    0 ≤ Λ₀ → μ ≤ ENNReal.ofReal Λ₀ • π.prod (tileGauss (b * q)) → 0 < δ → 0 ≤ a → a ≤ δ →
    |y| ≤ δ → 4 ≤ B₁ → 0 ≤ H → 0 < η₁ → η₁ < 1 / 2 → 0 < q₀ → q₀ ≤ 1 / 8 →
    q₀ ≤ (C * Fintype.card J * B₁ * (2 + H + Fintype.card J * H) / η₁) ^ (-C) → 0 < v →
    ε ≤ v / 4 → 0 ≤ θ → μ {w | ¬ PinColumn s.M s.E pos (tileCtr b q) (tileSquare b q s.rc) H δ ε
      w.2} ≤ ENNReal.ofReal θ →
    let x := fun (w : L × TileField (b * q)) (t : J → ℝ) => pinField pos s.M (fun j => δ * t j) w.2
    ∫ w, ∫ t, (if δ * ‖localG s (x w t) y a Z (tileCtr b q) (tileCtr b q)‖ ≤ q₀ then
        tileAmp s (x w t) y a Z g else 0) ∂cubeLaw J ∂μ ≤
      η₁ * ∫ w, ∫ t, tileAmp s (x w t) y a Z g ∂cubeLaw J ∂μ + Real.exp (-B₁) + θ +
        Λ₀ * (6 * v * Real.sqrt s.M * (Fintype.card (tileSquare b q s.rc) : ℝ) ^ (3 / 2 : ℝ)) := by
  obtain ⟨C, hC, hI⟩ := incident_scalar
  refine ⟨C, hC, ?_⟩
  intro b q _ _ s Z g L J _ _ _ π μ pos Λ₀ δ a y B₁ H η₁ q₀ ε v θ h hM hpos hcore hπ hμ1 hΛ hμ hδ ha
    haδ hy hB hH hη0 hη hq0 hq8 hq hv hε hθ hcol x
  have := response_gauss_prob (b * q)
  set K : ℝ := 6 * v * Real.sqrt s.M * (Fintype.card (tileSquare b q s.rc) : ℝ) ^ (3 / 2 : ℝ)
    with hK
  have hK0 : 0 ≤ K := by positivity
  let V : TileField (b * q) × (J → ℝ) → TileField (b * q) := fun p =>
    p.1 + pinField pos s.M (fun j => δ * p.2 j) 0
  have hV : Measurable V := by
    refine measurable_fst.add (Measurable.of_eval fun i => ?_)
    simp only [pinField, Pi.add_apply, Finset.sum_apply, Pi.single_apply]
    refine measurable_const.add (Finset.measurable_fun_sum _ fun j _ => ?_)
    split_ifs <;> fun_prop
  have hxV : ∀ w t, x w t = V (w.2, t) := fun w t => response_pinField _ _ _ _
  -- the points without the bound of the inverse
  let S : Set (TileField (b * q) × (J → ℝ)) := {p | ¬ (IsUnit (response_mat s (V p) y a Z).det ∧
    OpLe (coreInv s (localG s (V p) y a Z)) v⁻¹)}
  have hS : MeasurableSet S := by
    have hu : MeasurableSet {p | IsUnit (response_mat s (V p) y a Z).det} := by
      simp only [isUnit_iff_ne_zero]
      exact (response_meas_det _ (response_meas_mat hV measurable_const a))
        (measurableSet_singleton (0 : ℂ)).compl
    exact (hu.inter (response_meas_cap hV measurable_const a _)).compl
  have hSK : (μ.prod (cubeLaw J)) {w | (w.1.2, w.2) ∈ S} ≤ ENNReal.ofReal (Λ₀ * K) := by
    rw [ENNReal.ofReal_mul hΛ]
    refine response_prior hμ (cubeLaw J) hS fun t => ?_
    let z := pinField pos s.M (fun j => δ * t j) 0
    refine (measure_mono (t := {x | ¬ IsUnit (response_mat s (x + z) y a Z).det} ∪
      {x | ¬ OpLe (coreInv s (localG s (x + z) y a Z)) v⁻¹}) fun x hx => not_and_or.1 hx).trans ?_
    refine (measure_union_le _ _).trans ?_
    rw [response_unit hM, zero_add]
    exact localG_core_norm h hM (response_ctr_mem _) z y ha hv
  set S' : Set ((L × TileField (b * q)) × (J → ℝ)) := {w | (w.1.2, w.2) ∈ S} with hS'
  have hS'm : MeasurableSet S' :=
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd) hS
  set F := toMeasurable μ {w | ¬ PinColumn s.M s.E pos (tileCtr b q) (tileSquare b q s.rc) H δ ε
    w.2} with hF
  have hFm : MeasurableSet F := measurableSet_toMeasurable _ _
  have hFθ : μ.real F ≤ θ := by
    rw [measureReal_def, hF, measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hθ hcol
  -- the scalar statement at a fixed field
  have hT : ∀ w t, tileAmp s (x w t) y a Z g =
      ‖pinT (response_mat s w.2 y a Z) pos (tileCtr b q) g a δ t‖ ^ 2 := fun w t => by
    rw [tileAmp, response_localG, response_pinned hM, pinT, pinG, norm_mul, norm_mul, norm_mul,
      Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg a),
      Complex.norm_ofNat, mul_one, mul_pow, mul_pow, Real.sq_sqrt ha]
    norm_num
  have hg : ∀ w t, δ * ‖localG s (x w t) y a Z (tileCtr b q) (tileCtr b q)‖ =
      ‖pinResp (response_mat s w.2 y a Z) pos (tileCtr b q) δ t‖ := fun w t => by
    rw [response_localG, response_pinned hM, pinResp, pinG, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hδ.le]
  have hxm : ∀ w, Measurable (x w) := fun w => by
    rw [show x w = fun t => V (w.2, t) from funext (hxV w)]
    exact hV.comp measurable_prodMk_left
  let I : L × TileField (b * q) → ℝ := fun w => ∫ t, tileAmp s (x w t) y a Z g ∂cubeLaw J
  have hpt : ∀ w, ∫ t, (if δ * ‖localG s (x w t) y a Z (tileCtr b q) (tileCtr b q)‖ ≤ q₀ then
      tileAmp s (x w t) y a Z g else 0) ∂cubeLaw J ≤ η₁ * I w + Real.exp (-B₁) +
        F.indicator (fun _ => 1) w + ((cubeLaw J) (Prod.mk w ⁻¹' S')).toReal := by
    intro w
    have hE : MeasurableSet
        {t | ‖pinResp (response_mat s w.2 y a Z) pos (tileCtr b q) δ t‖ ≤ q₀} := by
      simp only [← hg]
      exact measurableSet_le ((response_meas_G (hxm w) measurable_const a _ _).norm.const_mul δ)
        measurable_const
    have hl : ∫ t, (if δ * ‖localG s (x w t) y a Z (tileCtr b q) (tileCtr b q)‖ ≤ q₀ then
        tileAmp s (x w t) y a Z g else 0) ∂cubeLaw J =
          ∫ t in {t | ‖pinResp (response_mat s w.2 y a Z) pos (tileCtr b q) δ t‖ ≤ q₀},
            ‖pinT (response_mat s w.2 y a Z) pos (tileCtr b q) g a δ t‖ ^ 2 ∂cubeLaw J := by
      rw [← integral_indicator hE]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only [hg, hT, Set.indicator_apply, Set.mem_ofPred_eq]
    obtain ⟨R, hR⟩ : ∃ R : (J → ℝ) → J → ℂ, PinColumn s.M s.E pos (tileCtr b q)
        (tileSquare b q s.rc) H δ ε w.2 → ∀ t : J → ℝ, (∀ j, |t j| ≤ 1) → (w.2, t) ∉ S →
          PinData (response_mat s w.2 y a Z) pos (tileCtr b q) δ (2 + H + Fintype.card J * H) q₀
            (((y : ℂ) - Complex.I * a) / δ) (R t) t := by
      by_cases hc : PinColumn s.M s.E pos (tileCtr b q) (tileSquare b q s.rc) H δ ε w.2
      · obtain ⟨R, hR⟩ := response_data h hM hpos hcore hδ ha haδ hy hH hq8 hv hε hc
        refine ⟨R, fun _ t ht hS => ?_⟩
        have h2 := not_not.1 hS
        have h3 : V (w.2, t) = pinField pos s.M (fun j => δ * t j) w.2 := (hxV w t).symm
        rw [h3] at h2
        exact hR t ht h2.1 h2.2
      · exact ⟨0, fun h => absurd h hc⟩
    have h1 := hI _ J (response_mat s w.2 y a Z) (tileCtr b q) g a pos δ B₁
      (2 + H + Fintype.card J * H) η₁ q₀ (((y : ℂ) - Complex.I * a) / δ) R
      (response_passive h w.2 y ha) hpos hδ hB (by
        have : 0 ≤ (Fintype.card J : ℝ) * H := by positivity
        linarith) hη0 hη hq0 hq
    rw [hl]
    refine h1.trans ?_
    have h2 : ∫ t, ‖pinT (response_mat s w.2 y a Z) pos (tileCtr b q) g a δ t‖ ^ 2 ∂cubeLaw J =
        I w := by simp only [I, hT]
    rw [h2, add_assoc _ (F.indicator _ w)]
    refine add_le_add_right ?_ _
    by_cases hw : w ∈ F
    · rw [Set.indicator_of_mem hw]
      exact measureReal_le_one.trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)
    · rw [Set.indicator_of_notMem hw, zero_add]
      have hc : PinColumn s.M s.E pos (tileCtr b q) (tileSquare b q s.rc) H δ ε w.2 :=
        not_not.1 fun hc => hw (subset_toMeasurable _ _ hc)
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [response_cube J] with t ht hP
      by_contra hS
      exact hP (hR hc t ht hS)
  -- integration over the field
  have hIm : StronglyMeasurable I := by
    refine StronglyMeasurable.integral_prod_right'
      (f := fun p : (L × TileField (b * q)) × (J → ℝ) => tileAmp s (x p.1 p.2) y a Z g)
      (Measurable.stronglyMeasurable ?_)
    simp only [hxV]
    exact response_meas_amp (hV.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      measurable_const a
  have hIi : Integrable I μ := by
    refine Integrable.of_bound (C := 1) hIm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    refine (norm_integral_le_of_norm_le_const (C := 1)
      (Filter.Eventually.of_forall fun t => ?_)).trans (by simp)
    rw [Real.norm_of_nonneg (response_amp_mem h _ y ha).1]
    exact (response_amp_mem h _ y ha).2
  have hSi : Integrable (fun w => ((cubeLaw J) (Prod.mk w ⁻¹' S')).toReal) μ :=
    Integrable.of_bound (C := 1)
      (measurable_measure_prodMk_left hS'm).ennreal_toReal.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact measureReal_le_one)
  have hFi : Integrable (F.indicator fun _ => (1 : ℝ)) μ := (integrable_const _).indicator hFm
  have hSr : ∫ w, ((cubeLaw J) (Prod.mk w ⁻¹' S')).toReal ∂μ ≤ Λ₀ * K := by
    rw [integral_toReal (measurable_measure_prodMk_left hS'm).aemeasurable
      (Filter.Eventually.of_forall fun w => measure_lt_top _ _), ← Measure.prod_apply hS'm]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hΛ hK0) hSK
  have hi1 : Integrable (fun w => η₁ * I w + Real.exp (-B₁)) μ :=
    (hIi.const_mul _).add (integrable_const _)
  have hi2 : Integrable (fun w => η₁ * I w + Real.exp (-B₁) + F.indicator (fun _ => 1) w) μ :=
    hi1.add hFi
  have hi3 : Integrable (fun w => η₁ * I w + Real.exp (-B₁) + F.indicator (fun _ => 1) w +
      ((cubeLaw J) (Prod.mk w ⁻¹' S')).toReal) μ := hi2.add hSi
  have h4 : ∫ w, (η₁ * I w + Real.exp (-B₁) + F.indicator (fun _ => 1) w +
      ((cubeLaw J) (Prod.mk w ⁻¹' S')).toReal) ∂μ = η₁ * ∫ w, I w ∂μ + Real.exp (-B₁) + μ.real F +
        ∫ w, ((cubeLaw J) (Prod.mk w ⁻¹' S')).toReal ∂μ := by
    rw [integral_add hi2 hSi, integral_add hi1 hFi,
      integral_add (hIi.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      integral_indicator hFm, setIntegral_const]
    simp
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => integral_nonneg fun t => ?_)
    hi3 (Filter.Eventually.of_forall hpt)).trans ?_
  · dsimp only
    split_ifs
    · exact (response_amp_mem h _ y ha).1
    · exact le_rfl
  · rw [h4]
    linarith

/-- Large old shifts on the small responses, §60.4 [ss:well:4], for every field and every exterior
of a tile: `old_shift_le` for the matrix of the whole tile. -/
theorem old_shift_tile : ∃ C : ℝ, 0 < C ∧ ∀ (b q : ℕ) [NeZero b] [NeZero q] (s : TileScale)
    (Z : Matrix (Fin (b * q) × Fin (b * q)) (Fin (b * q) × Fin (b * q)) ℂ)
    (g : Fin (b * q) × Fin (b * q) → ℂ) (a σ A R δ Q : ℝ) (ν : Measure ℝ), IsExterior s Z g →
    0 ≤ a → 0 < σ → 0 < A → 12 * σ ≤ δ → 0 ≤ Q → IsCentralShift 3 A σ R ν →
    ∀ x : TileField (b * q),
      ∫ y in {y | δ < |y| ∧ ‖localG s x y a Z (tileCtr b q) (tileCtr b q)‖ ≤ Q},
          tileAmp s x y a Z g ∂ν ≤
        C * (σ / δ + σ * A * Q ^ 2 + δ ^ 2 * Q ^ 2 * (σ / δ)) * ∫ y, tileAmp s x y a Z g ∂ν := by
  obtain ⟨C, hC, h⟩ := old_shift_le
  refine ⟨C, hC, ?_⟩
  intro b q _ _ s Z g a σ A R δ Q ν hZ ha hσ hA hδ hQ hν x
  have h1 := h _ (response_mat s x 0 a Z) (tileCtr b q) g a σ A R δ Q ν
    (response_passive hZ x 0 ha) hσ hA hδ hQ hν
  simp only [← response_shift, ← response_localG, integral_const_mul] at h1
  simp only [tileAmp, mul_assoc (4 : ℝ), integral_const_mul]
  linarith

open Classical in
/-- From literal pins to the pin maps, §§47.4, 60.4 [ss:well:4]: where (29.9) [eq:P34] holds at the
pins with error `acc` and the inverse with literal pins is at most `L` on the core, the diagonal
entry changes by at most `2 L² acc` and the transmission by at most `4 √a L^{3/2} acc`. -/
theorem map_response {b q : ℕ} [NeZero b] [NeZero q] {s : TileScale}
    {Z : Matrix (Fin (b * q) × Fin (b * q)) (Fin (b * q) × Fin (b * q)) ℂ}
    {g : Fin (b * q) × Fin (b * q) → ℂ} (h : IsExterior s Z g) (hM : 0 < s.M) (p : PinTile b q)
    (hreg : p.region ⊆ tileSquare b q (s.rc - 1) ∧ tileCtr b q ∉ p.region) {t : p.J → ℝ}
    {w : p.Sk × TileField (b * q)}
    (hoff : ∀ i ∉ p.region, p.pinMap t w i = pinField p.pos s.M t w.2 i) {acc L y a : ℝ}
    (ha : 0 ≤ a) (hacc : 0 ≤ acc) (hOK : p.PinsOK s acc t w) (hL : 0 ≤ L)
    (hcap : OpLe (coreInv s (localG s (pinField p.pos s.M t w.2) y a Z)) L)
    (hu : IsUnit (localG s (pinField p.pos s.M t w.2) y a Z).det) (hsmall : L * acc < 1 / 2) :
    let G' := localG s (p.pinMap t w) y a Z
    let G := localG s (pinField p.pos s.M t w.2) y a Z
    ‖G' (tileCtr b q) (tileCtr b q) - G (tileCtr b q) (tileCtr b q)‖ ≤ 2 * L ^ 2 * acc ∧
      2 * Real.sqrt a * ‖∑ j, (G' (tileCtr b q) j - G (tileCtr b q) j) * g j‖ ≤
        4 * Real.sqrt a * L ^ (3 / 2 : ℝ) * acc := by
  intro G' G
  set S := p.region with hSdef
  have hSc : ∀ i ∈ S, i ∈ tileSquare b q s.rc := fun i hi => by
    have h1 := hreg.1 hi
    have h2 : ((s.rc - 1 : ℕ) : ℤ) ≤ s.rc := by omega
    exact ⟨h1.1.trans h2, h1.2.trans h2⟩
  let X := pinField p.pos s.M t w.2
  let X' := p.pinMap t w
  let A := siteMat s.M s.E X
  let A' := siteMat s.M s.E X'
  have hid : p.ideal s t w.2 = A := (response_site_pin p.pos hM s.E t w.2).symm
  obtain ⟨hu', huA, hD⟩ := hOK
  rw [hid] at huA hD
  let N := response_mat s X y a Z
  let N' := response_mat s X' y a Z
  have hG : G = N⁻¹ := response_localG _ _ _
  have hG' : G' = N'⁻¹ := response_localG _ _ _
  obtain ⟨hdet, hinv⟩ := response_schur (N := N) huA (response_real h hSc hreg.2 X y a)
  obtain ⟨-, hinv'⟩ := response_schur (N := N') hu' (response_real h hSc hreg.2 X' y a)
  set B : Matrix ↥Sᶜ ↥Sᶜ ℂ := N.submatrix Subtype.val Subtype.val -
    (blockSchur A S).map fun r => (r : ℂ) with hB
  set B' : Matrix ↥Sᶜ ↥Sᶜ ℂ := N'.submatrix Subtype.val Subtype.val -
    (blockSchur A' S).map fun r => (r : ℂ) with hB'
  let D : Matrix ↥Sᶜ ↥Sᶜ ℂ := (-(blockSchur A' S - blockSchur A S)).map fun r => (r : ℂ)
  have hBD : B' = B + D := by
    ext i j
    have h1 : N' i j = N i j := by
      simp only [N, N', response_mat, siteMat, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply,
        Matrix.diagonal_apply]
      rw [show X' i = X i from hoff i i.property]
    simp only [hB, hB', D, Matrix.add_apply, Matrix.sub_apply, Matrix.submatrix_apply,
      Matrix.map_apply, Matrix.neg_apply, h1]
    push_cast
    ring
  let o : ↥Sᶜ := ⟨tileCtr b q, hreg.2⟩
  have hpass : IsPassive B o (fun i => g i) a :=
    response_passive_schur (response_passive h X y ha) (response_site_symm _ _ _) hreg.2
  let T : Finset ↥Sᶜ := Finset.univ.filter fun i => i.val ∈ tileSquare b q s.rc
  have hT : ∀ i : ↥Sᶜ, i ∉ T → i.val ∉ tileSquare b q s.rc := fun i hi hc =>
    hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
  have hDs : ∀ i j, (i ∉ T ∨ j ∉ T) → D i j = 0 := fun i j hij => by
    have h1 := response_schur_off (M := s.M) (E := s.E) hreg.1 hreg.2 X (hij.imp (hT i) (hT j))
    have h2 := response_schur_off (M := s.M) (E := s.E) hreg.1 hreg.2 X' (hij.imp (hT i) (hT j))
    change ((-(blockSchur A' S i j - blockSchur A S i j) : ℝ) : ℂ) = 0
    rw [h1, h2]
    simp
  have hBu : IsUnit B.det := hdet.1 (isUnit_nonsing_inv_det_iff.1 (hG ▸ hu))
  have hcap' : OpLe (B⁻¹.submatrix (Subtype.val : T → ↥Sᶜ) (Subtype.val : T → ↥Sᶜ)) L := by
    let f : T → tileSquare b q s.rc := fun i => ⟨i.val.val, (Finset.mem_filter.1 i.property).2⟩
    have hf : Function.Injective f := fun i j hij =>
      Subtype.ext (Subtype.ext (congrArg (fun k : tileSquare b q s.rc => k.val) hij))
    have h1 := response_opLe_sub hcap hf hf
    convert h1 using 1
    ext i j
    change B⁻¹ i.val j.val = G i.val.val j.val.val
    rw [hG, hinv]
  have hDn : OpLe D acc := response_opLe_map hacc fun v => by
    have h1 := hD v
    rw [Matrix.neg_mulVec]
    have h2 : ∀ u : ↥Sᶜ → ℝ, vlen (-u) = vlen u := fun u => by
      simp only [vlen, Pi.neg_apply, norm_neg]
    rw [h2]
    exact h1
  obtain ⟨-, h1, h2⟩ := perturb_response hpass T
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, response_ctr_mem _⟩) hDs hL hacc hcap' hDn hBu hsmall
  rw [← hBD] at h1 h2
  have hsum : ∑ j, (G' (tileCtr b q) j - G (tileCtr b q) j) * g j =
      ∑ j : ↥Sᶜ, (B'⁻¹ o j - B⁻¹ o j) * g j := by
    refine (Fintype.sum_of_injective (Subtype.val : ↥Sᶜ → _) Subtype.val_injective _ _
      (fun j hj => ?_) fun j => ?_).symm
    · have hjS : j ∈ S := by
        by_contra hc
        exact hj ⟨⟨j, hc⟩, rfl⟩
      rw [h.source j (hSc j hjS), mul_zero]
    · rw [← hinv, ← hinv', ← hG, ← hG']
  refine ⟨?_, ?_⟩
  · rw [← hinv, ← hinv', ← hG, ← hG'] at h1
    exact h1
  · rw [hsum]
    exact h2

end AndersonEdge.Well

