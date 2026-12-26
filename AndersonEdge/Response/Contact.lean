module

public import AndersonEdge.Response.Objects

/-!
# The good times of a frame

§34.2 [sub:response-2]: when the four centered chord errors of the normalized frame are at most one
and `Tr W*W ≥ d₁/2`, the frame has mass in a fixed scaled ball, so that `D₂ ≥ c₃d₁²`.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe Anderson2D.Resp

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The matrix `R G diag(w) U` for the chord `i` centered at the site `x₁`. -/
def centMat (d : RespData l) {n : ℕ} (U : Matrix (Site l) (Fin n) ℝ) (x₁ : Site l) (i : Fin 4) :
    Matrix (Site l) (Fin n) ℂ :=
  Rmat d * d.G * diagonal (fun x => ((chord (ellOf d) i x - chord (ellOf d) i x₁ : ℝ) : ℂ)) * toC U

/-- The centered chord error of §34.2 [sub:response-2]: `‖R G diag(w) U B^{−1/2}‖²` in the
Hilbert–Schmidt norm, as `Tr (Y B^{−1} Y*)` for `Y = R G diag(w) U`. -/
def centErr (κ₀ lam : ℝ) (d : RespData l) {n : ℕ} (U : Matrix (Site l) (Fin n) ℝ) (x₁ : Site l)
    (i : Fin 4) : ℝ :=
  (centMat d U x₁ i * frameBi κ₀ lam U d * (centMat d U x₁ i)ᴴ).trace.re

/-! ### The form `B` on real coefficients -/

/-- The quadratic form of a real matrix at a real vector, computed over `ℂ`. -/
private theorem contact_realForm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    star (fun i => (v i : ℂ)) ⬝ᵥ ((A.map (fun t => (t : ℂ))) *ᵥ fun i => (v i : ℂ)) =
      ((v ⬝ᵥ (A *ᵥ v) : ℝ) : ℂ) := by
  simp only [dotProduct, mulVec, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
    Matrix.map_apply]
  push_cast
  rfl

/-- `Uᵗ(Im G)U` is positive semidefinite, by the Gram identity (Ward). -/
private theorem contact_formNonneg {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) {n : ℕ} (U : Matrix (Site l) (Fin n) ℝ) (t : Fin n → ℝ) :
    0 ≤ t ⬝ᵥ ((Uᵀ * d.G.map Complex.im * U) *ᵥ t) := by
  have hgram := (frame_gram (lam := 0) hd one_pos U).1
  have h1 : star (fun i => (t i : ℂ)) ⬝ᵥ
        (((frameX U d)ᴴ * frameX U d) *ᵥ fun i => (t i : ℂ)) =
      star (frameX U d *ᵥ fun i => (t i : ℂ)) ⬝ᵥ (frameX U d *ᵥ fun i => (t i : ℂ)) := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  have h2 : ∀ z : Site l → ℂ, star z ⬝ᵥ z = ((∑ a, ‖z a‖ ^ 2 : ℝ) : ℂ) := fun z => by
    simp [dotProduct, Complex.conj_mul']
  rw [hgram, contact_realForm, h2] at h1
  rw [Complex.ofReal_inj.mp h1]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The form `B_s` of (34.2) [eq:restr] at a real coefficient vector `t` is `tᵗBt`. -/
private theorem contact_mapForm (d : RespData l) (κ₀ lam : ℝ) {n : ℕ}
    (U : Matrix (Site l) (Fin n) ℝ) (t : Fin n → ℝ) :
    mapForm d (regOf κ₀ lam d) (toC U) (fun i => (t i : ℂ)) =
      t ⬝ᵥ (frameB κ₀ lam U d *ᵥ t) := by
  have hv : (toC U *ᵥ fun i => (t i : ℂ)) = fun x => (((U *ᵥ t) x : ℝ) : ℂ) := by
    funext x
    simp [toC, mulVec, dotProduct]
  have him : ∀ v : Site l → ℝ,
      (star (fun a => (v a : ℂ)) ⬝ᵥ (d.G *ᵥ fun a => (v a : ℂ))).im =
        v ⬝ᵥ (d.G.map Complex.im *ᵥ v) := fun v => by
    simp only [dotProduct, mulVec, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
      Matrix.map_apply, Complex.im_sum, Complex.im_ofReal_mul, Complex.im_mul_ofReal]
  have hcong : (U *ᵥ t) ⬝ᵥ (d.G.map Complex.im *ᵥ (U *ᵥ t)) =
      t ⬝ᵥ ((Uᵀ * d.G.map Complex.im * U) *ᵥ t) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec t, vecMul_transpose]
  have hsq : ∑ i, ‖(t i : ℂ)‖ ^ 2 = t ⬝ᵥ t :=
    Finset.sum_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
  unfold mapForm frameB
  rw [hv, him, hcong, hsq, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul]

/-- A real factorization `B⁻¹ = TTᵗ` with `TᵗBT = 1`. -/
private theorem contact_factor {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) :
    ∃ T : Matrix (Fin n) (Fin n) ℝ, B⁻¹ = T * Tᵀ ∧ Tᵀ * B * T = 1 := by
  have hBi := hB.inv
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = hBi.1.eigenvalues := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Matrix (Fin n) (Fin n) ℝ,
      V = (hBi.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := ⟨_, rfl⟩
  have hsp : B⁻¹ = V * diagonal μ * Vᵀ := by
    have h := hBi.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    rw [hμ, hV]
    simpa [star_eq_conjTranspose] using h
  have hμ0 : ∀ i, 0 < μ i := fun i => hμ ▸ hBi.eigenvalues_pos i
  have hs : (diagonal fun i => Real.sqrt (μ i)) * (diagonal fun i => Real.sqrt (μ i)) =
      diagonal μ := by
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => Real.mul_self_sqrt (hμ0 i).le)
  have h1 : B⁻¹ = (V * diagonal fun i => Real.sqrt (μ i)) *
      (V * diagonal fun i => Real.sqrt (μ i))ᵀ := by
    rw [transpose_mul, diagonal_transpose, hsp, ← hs]
    simp only [Matrix.mul_assoc]
  refine ⟨_, h1, ?_⟩
  rw [Matrix.mul_assoc]
  refine mul_eq_one_comm.mp ?_
  rw [Matrix.mul_assoc, ← h1, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB.det_pos.ne')]

/-- `(YB⁻¹Y*)_{xx} = ∑_k |(YT)_{xk}|²` for `B⁻¹ = TTᵗ`. -/
private theorem contact_frameRows {κ₀ lam : ℝ} {d : RespData l} {n : ℕ}
    {U : Matrix (Site l) (Fin n) ℝ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : (frameB κ₀ lam U d)⁻¹ = T * Tᵀ) (Y : Matrix (Site l) (Fin n) ℂ) (x : Site l) :
    ((Y * frameBi κ₀ lam U d * Yᴴ) x x).re = ∑ k, ‖(Y * toC T) x k‖ ^ 2 := by
  have hBi : frameBi κ₀ lam U d = toC T * (toC T)ᵀ := by
    unfold frameBi toC
    rw [hT]
    change (T * Tᵀ).map Complex.ofRealHom =
      T.map Complex.ofRealHom * (T.map Complex.ofRealHom)ᵀ
    rw [Matrix.map_mul, transpose_map]
  have hTH : (toC T)ᴴ = (toC T)ᵀ := by
    ext i j
    simp [toC, conjTranspose_apply]
  have h : Y * frameBi κ₀ lam U d * Yᴴ = (Y * toC T) * (Y * toC T)ᴴ := by
    rw [hBi, conjTranspose_mul, hTH]
    simp only [Matrix.mul_assoc]
  rw [h, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj']
  norm_cast

/-- The centered error is `‖YT‖²_HS`. -/
private theorem contact_errEq {κ₀ lam : ℝ} {d : RespData l} {n : ℕ}
    {U : Matrix (Site l) (Fin n) ℝ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : (frameB κ₀ lam U d)⁻¹ = T * Tᵀ) (x₁ : Site l) (i : Fin 4) :
    centErr κ₀ lam d U x₁ i = hsSq (centMat d U x₁ i * toC T) := by
  unfold centErr hsSq
  rw [Matrix.trace, Complex.re_sum]
  exact Finset.sum_congr rfl fun x _ => contact_frameRows hT _ x

/-- `B⁻¹ ≤ κ⁻¹` on real row vectors: `κ|Tᵗa|² ≤ |a|²`. -/
private theorem contact_rowReal {n : ℕ} {A T : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hA : ∀ t : Fin n → ℝ, 0 ≤ t ⬝ᵥ (A *ᵥ t))
    (hT : Tᵀ * (A + κ • (1 : Matrix (Fin n) (Fin n) ℝ)) * T = 1) (a : Fin n → ℝ) :
    κ * ∑ k, (a ᵥ* T) k ^ 2 ≤ ∑ j, a j ^ 2 := by
  have hsq : ∀ v : Fin n → ℝ, ∑ k, v k ^ 2 = v ⬝ᵥ v := fun v =>
    Finset.sum_congr rfl fun k _ => sq _
  obtain ⟨z, hz⟩ : ∃ z, z = a ᵥ* T := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = T *ᵥ z := ⟨_, rfl⟩
  have h1 : a ⬝ᵥ w = z ⬝ᵥ z := by rw [hw, dotProduct_mulVec, ← hz]
  have h2 : w ⬝ᵥ ((A + κ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ w) = z ⬝ᵥ z := by
    have h3 : (Tᵀ * (A + κ • (1 : Matrix (Fin n) (Fin n) ℝ)) * T) *ᵥ z = z := by
      rw [hT, one_mulVec]
    conv_rhs => arg 2; rw [← h3]
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hw, dotProduct_mulVec z, vecMul_transpose, ← hw]
  have h4 : κ * (w ⬝ᵥ w) ≤ z ⬝ᵥ z := by
    rw [← h2, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    have := hA w
    linarith
  have h5 : 0 ≤ ∑ j, (a j - κ * w j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h6 : ∑ j, (a j - κ * w j) ^ 2 =
      a ⬝ᵥ a - 2 * κ * (a ⬝ᵥ w) + κ * (κ * (w ⬝ᵥ w)) := by
    simp only [dotProduct, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [← hz, hsq, hsq]
  have h7 := mul_le_mul_of_nonneg_left h4 hκ.le
  rw [h6, h1] at h5
  linarith

/-- `‖YT‖²_HS ≤ κ⁻¹‖Y‖²_HS` for `TᵗBT = 1`. -/
private theorem contact_hsBound {n : ℕ} {A T : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hA : ∀ t : Fin n → ℝ, 0 ≤ t ⬝ᵥ (A *ᵥ t))
    (hT : Tᵀ * (A + κ • (1 : Matrix (Fin n) (Fin n) ℝ)) * T = 1)
    (Y : Matrix (Site l) (Fin n) ℂ) : hsSq (Y * toC T) ≤ κ⁻¹ * hsSq Y := by
  unfold hsSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hsplit : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hre : ∀ k, ((Y * toC T) x k).re = ((fun j => (Y x j).re) ᵥ* T) k := fun k => by
    simp [Matrix.mul_apply, vecMul, dotProduct, toC, Complex.re_sum]
  have him : ∀ k, ((Y * toC T) x k).im = ((fun j => (Y x j).im) ᵥ* T) k := fun k => by
    simp [Matrix.mul_apply, vecMul, dotProduct, toC, Complex.im_sum]
  rw [inv_mul_eq_div, le_div_iff₀' hκ]
  simp only [hsplit, hre, him, Finset.sum_add_distrib, mul_add]
  exact add_le_add (contact_rowReal hκ hA hT _) (contact_rowReal hκ hA hT _)

/-- `‖R G diag(w) U B^{−1/2}‖² ≤ κ^{−1}‖R G diag(w) U‖²`, §34.2 [sub:response-2]. -/
theorem centErr_le {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l} (hd : StatePt H E d)
    {κ₀ lam : ℝ} (hκ : 0 < κ₀) {n : ℕ} (U : Matrix (Site l) (Fin n) ℝ) (x₁ : Site l) (i : Fin 4) :
    0 ≤ centErr κ₀ lam d U x₁ i ∧
      centErr κ₀ lam d U x₁ i ≤ (regOf κ₀ lam d)⁻¹ * hsSq (centMat d U x₁ i) := by
  have hreg : 0 < regOf κ₀ lam d :=
    mul_pos hκ (Real.rpow_pos_of_pos (mul_pos hd.2.1 hd.2.2.1) _)
  obtain ⟨T, hT, hTB⟩ := contact_factor (frame_gram (lam := lam) hd hκ U).2.1
  rw [contact_errEq hT]
  refine ⟨Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
  exact contact_hsBound hreg (contact_formNonneg hd U) hTB _

/-! ### The centered chords -/

/-- The chord of length scale `ℓ_s` is the function of the commutator at unit length scale. -/
private theorem contact_lipW (d : RespData l) (i : Fin 4) (x : Site l) :
    lipW d (chord 1 i) x = chord (ellOf d) i x := by
  unfold lipW ellOf chord
  simp only [div_eq_mul_inv, mul_inv, inv_one, inv_inv, mul_one]
  ring

/-- `diag(w) RGU = R(∂G)U + RG diag(w)U` for the centered chord `w`. -/
private theorem contact_split (d : RespData l) {n : ℕ} (U : Matrix (Site l) (Fin n) ℝ)
    (x₁ : Site l) (i : Fin 4) :
    diagonal (fun x => ((chord (ellOf d) i x - chord (ellOf d) i x₁ : ℝ) : ℂ)) * frameX U d =
      Rmat d * srcDer d (chord 1 i) 1 false * toC U + centMat d U x₁ i := by
  have h : diagonal (fun x => ((chord (ellOf d) i x - chord (ellOf d) i x₁ : ℝ) : ℂ)) *
        (Rmat d * d.G) =
      Rmat d * srcDer d (chord 1 i) 1 false +
        Rmat d * d.G *
          diagonal (fun x => ((chord (ellOf d) i x - chord (ellOf d) i x₁ : ℝ) : ℂ)) := by
    have hder : srcDer d (chord 1 i) 1 false = der (lipW d (chord 1 i)) d.G := by
      simp [srcDer, derIter]
    ext a b
    simp only [hder, der, diagR, Rmat, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, contact_lipW]
    push_cast
    ring
  have hX : frameX U d = Rmat d * d.G * toC U := by
    unfold frameX toC
    rfl
  rw [hX, centMat, ← Matrix.mul_assoc, h, Matrix.add_mul]

/-- The centered chords of the normalized frame: `∑_x |w_x|² l_x ≤ 2C₁²d₁ + 2 err` for each chord,
from the commutator in (34.2) [eq:restr] and the centered error. -/
theorem chord_mass {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l} (hd : StatePt H E d)
    {κ₀ lam : ℝ} (hκ : 0 < κ₀) {n : ℕ} (U : Matrix (Site l) (Fin n) ℝ) {C : ℕ → ℝ}
    (hU : RestrAt d (regOf κ₀ lam d) 1 C U) (x₁ : Site l) (i : Fin 4) :
    ∑ x, (chord (ellOf d) i x - chord (ellOf d) i x₁) ^ 2 * framel κ₀ lam U d x ≤
      2 * C 1 ^ 2 * n + 2 * centErr κ₀ lam d U x₁ i := by
  obtain ⟨T, hT, hTB⟩ := contact_factor (frame_gram (lam := lam) hd hκ U).2.1
  -- the commutator part, column by column
  have hcol : ∀ k, ∑ x, ‖(Rmat d * srcDer d (chord 1 i) 1 false * toC U * toC T) x k‖ ^ 2 ≤
      C 1 ^ 2 := by
    intro k
    have hx : ∀ x, (Rmat d * srcDer d (chord 1 i) 1 false * toC U * toC T) x k =
        srcOut d (chord 1 i) 1 false (toC U *ᵥ fun j => (T j k : ℂ)) x := by
      intro x
      rw [srcOut, mulVec_mulVec]
      rfl
    have hone : mapForm d (regOf κ₀ lam d) (toC U) (fun j => (T j k : ℂ)) = 1 := by
      have h1 : (fun j => T j k) ⬝ᵥ (frameB κ₀ lam U d *ᵥ fun j => T j k) =
          (Tᵀ * frameB κ₀ lam U d * T) k k := by
        rw [Matrix.mul_assoc]
        rfl
      rw [contact_mapForm d κ₀ lam U (fun j => T j k), h1, hTB, Matrix.one_apply_eq]
    have h2 := (hU i false (fun j => (T j k : ℂ))).1 1 le_rfl
    rw [hone, Real.sqrt_one, mul_one] at h2
    have hw : 0 ≤ wNorm 4 d.mass
        (srcOut d (chord 1 i) 1 false (toC U *ᵥ fun j => (T j k : ℂ))) := by
      have hm : ∀ a, 0 ≤ d.mass a := fun a =>
        mul_nonneg (div_pos hd.2.2.1 hd.2.1).le (sq_nonneg _)
      exact Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
        mul_nonneg (Real.rpow_nonneg (hm a) _) (Real.rpow_nonneg (norm_nonneg _) _)) _
    simp only [hx]
    have h3 := (le_add_of_nonneg_right hw).trans h2
    exact (Real.sqrt_le_left ((Real.sqrt_nonneg _).trans h3)).1 h3
  -- the sum over the sites
  have hentry : ∀ x k,
      (chord (ellOf d) i x - chord (ellOf d) i x₁) ^ 2 * ‖(frameX U d * toC T) x k‖ ^ 2 ≤
        2 * ‖(Rmat d * srcDer d (chord 1 i) 1 false * toC U * toC T) x k‖ ^ 2 +
          2 * ‖(centMat d U x₁ i * toC T) x k‖ ^ 2 := by
    intro x k
    have h1 := congrArg (fun M : Matrix (Site l) (Fin n) ℂ => (M * toC T) x k)
      (contact_split d U x₁ i)
    simp only [Matrix.mul_assoc (diagonal _), Matrix.diagonal_mul, Matrix.add_mul,
      Matrix.add_apply] at h1
    have h2 := congrArg (fun z : ℂ => ‖z‖ ^ 2) h1
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h2
    rw [h2]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    exact add_sq_le.trans_eq (mul_add _ _ _)
  have hl : ∀ x, framel κ₀ lam U d x = ∑ k, ‖(frameX U d * toC T) x k‖ ^ 2 := fun x =>
    contact_frameRows hT _ x
  have hA : ∑ x, ∑ k, ‖(Rmat d * srcDer d (chord 1 i) 1 false * toC U * toC T) x k‖ ^ 2 ≤
      C 1 ^ 2 * n := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun k _ => hcol k).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hsum : ∑ x, (chord (ellOf d) i x - chord (ellOf d) i x₁) ^ 2 * framel κ₀ lam U d x ≤
      2 * (∑ x, ∑ k, ‖(Rmat d * srcDer d (chord 1 i) 1 false * toC U * toC T) x k‖ ^ 2) +
        2 * hsSq (centMat d U x₁ i * toC T) := by
    unfold hsSq
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hl, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hentry x k
  rw [contact_errEq hT]
  linarith

/-! ### The chord coordinates on the torus -/

/-- The cosine of a difference of two angles is a function of the cyclic distance. -/
private theorem contact_cosVal (a b : ZMod l) :
    Real.cos (2 * Real.pi * (a.val : ℝ) / l - 2 * Real.pi * (b.val : ℝ) / l) =
      Real.cos (2 * Real.pi * (cyclicDist a b : ℝ) / l) := by
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have key : ∀ a b : ZMod l,
      Real.cos (2 * Real.pi * (a.val : ℝ) / l - 2 * Real.pi * (b.val : ℝ) / l) =
        Real.cos (2 * Real.pi * ((a - b).val : ℝ) / l) := fun a b => by
    have h : ((((a - b).val : ℤ) - ((a.val : ℤ) - (b.val : ℤ)) : ℤ) : ZMod l) = 0 := by
      push_cast
      simp only [ZMod.natCast_zmod_val, sub_self]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
    have hk' : ((a - b).val : ℝ) = (a.val : ℝ) - b.val + l * k := by
      have h' := congrArg (fun z : ℤ => (z : ℝ)) hk
      push_cast at h'
      linarith
    rw [hk', show 2 * Real.pi * ((a.val : ℝ) - b.val + l * k) / l =
      (2 * Real.pi * a.val / l - 2 * Real.pi * b.val / l) + k * (2 * Real.pi) by
        field_simp, Real.cos_add_int_mul_two_pi]
  unfold cyclicDist
  rcases min_choice (a - b).val (b - a).val with h | h
  · rw [h]
    exact key a b
  · rw [h, ← key b a, ← Real.cos_neg]
    congr 1
    ring

/-- The squared distance of two points of the circle. -/
private theorem contact_circle (a b : ZMod l) :
    (Real.cos (2 * Real.pi * (a.val : ℝ) / l) - Real.cos (2 * Real.pi * (b.val : ℝ) / l)) ^ 2 +
      (Real.sin (2 * Real.pi * (a.val : ℝ) / l) - Real.sin (2 * Real.pi * (b.val : ℝ) / l)) ^ 2 =
      4 * Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) ^ 2 := by
  have h1 : ∀ θ φ : ℝ, (Real.cos θ - Real.cos φ) ^ 2 + (Real.sin θ - Real.sin φ) ^ 2 =
      2 - 2 * Real.cos (θ - φ) := fun θ φ => by
    rw [Real.cos_sub]
    linear_combination Real.sin_sq_add_cos_sq θ + Real.sin_sq_add_cos_sq φ
  rw [h1, contact_cosVal, show 2 * Real.pi * (cyclicDist a b : ℝ) / l =
    2 * (Real.pi * (cyclicDist a b : ℝ) / l) by ring, Real.cos_two_mul]
  linear_combination (-4 : ℝ) *
    Real.sin_sq_add_cos_sq (Real.pi * (cyclicDist a b : ℝ) / l)

/-- `sin x ≥ 2x/π` at half the angle of the cyclic distance. -/
private theorem contact_sinLower (a b : ZMod l) :
    2 * (cyclicDist a b : ℝ) / l ≤ Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (NeZero.pos l)
  have hhalf : 2 * cyclicDist a b ≤ l := by
    unfold cyclicDist
    rw [show b - a = -(a - b) by ring, ZMod.neg_val]
    have := ZMod.val_lt (a - b)
    split_ifs with h
    · simp [h]
    · omega
  have hhalf' : (2 : ℝ) * cyclicDist a b ≤ l := by exact_mod_cast hhalf
  have h0 : 0 ≤ Real.pi * (cyclicDist a b : ℝ) / l := by positivity
  have h1 : Real.pi * (cyclicDist a b : ℝ) / l ≤ Real.pi / 2 := by
    rw [div_le_iff₀ hl]
    nlinarith [Real.pi_pos]
  refine le_trans (le_of_eq ?_) (Real.mul_le_sin h0 h1)
  have := Real.pi_ne_zero
  field_simp

/-- The four chords control the distance on the torus. -/
private theorem contact_chordLower {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : Site l) :
    4 / Real.pi ^ 2 * ((torusDist a b : ℝ) / ℓ) ^ 2 ≤
      ∑ i : Fin 4, (chord ℓ i a - chord ℓ i b) ^ 2 := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (NeZero.pos l)
  have hπ := Real.pi_pos
  have key : ∀ x y : ZMod l, 4 / Real.pi ^ 2 * ((cyclicDist x y : ℝ) / ℓ) ^ 2 ≤
      ((l : ℝ) / (2 * Real.pi * ℓ)) ^ 2 *
        (4 * Real.sin (Real.pi * (cyclicDist x y : ℝ) / l) ^ 2) := fun x y => by
    have h := pow_le_pow_left₀ (by positivity) (contact_sinLower x y) 2
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg _))
    field_simp
  have h1 := key a.1 b.1
  have h2 := key a.2 b.2
  have e1 : (chord ℓ 0 a - chord ℓ 0 b) ^ 2 + (chord ℓ 1 a - chord ℓ 1 b) ^ 2 =
      ((l : ℝ) / (2 * Real.pi * ℓ)) ^ 2 *
        (4 * Real.sin (Real.pi * (cyclicDist a.1 b.1 : ℝ) / l) ^ 2) := by
    rw [← contact_circle a.1 b.1]
    simp only [chord, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have e2 : (chord ℓ 2 a - chord ℓ 2 b) ^ 2 + (chord ℓ 3 a - chord ℓ 3 b) ^ 2 =
      ((l : ℝ) / (2 * Real.pi * ℓ)) ^ 2 *
        (4 * Real.sin (Real.pi * (cyclicDist a.2 b.2 : ℝ) / l) ^ 2) := by
    rw [← contact_circle a.2 b.2]
    simp only [chord, Matrix.cons_val]
    ring
  rw [← e1] at h1
  rw [← e2] at h2
  rw [Fin.sum_univ_four]
  have hmax : 4 / Real.pi ^ 2 * ((torusDist a b : ℝ) / ℓ) ^ 2 ≤
      4 / Real.pi ^ 2 * ((cyclicDist a.1 b.1 : ℝ) / ℓ) ^ 2 +
        4 / Real.pi ^ 2 * ((cyclicDist a.2 b.2 : ℝ) / ℓ) ^ 2 := by
    have h0 : ∀ x : ℝ, 0 ≤ 4 / Real.pi ^ 2 * (x / ℓ) ^ 2 := fun x => by positivity
    rcases max_choice (cyclicDist a.1 b.1) (cyclicDist a.2 b.2) with h | h <;>
      rw [torusDist, h]
    · exact le_add_of_nonneg_right (h0 _)
    · exact le_add_of_nonneg_left (h0 _)
  linarith

/-! ### A good time -/

/-- The good times of §34.2 [sub:response-2]: four centered errors at most one and
`Tr W*W ≥ d₁/2` give `D₂ ≥ c₃d₁²`, with `c₃` fixed by the source constant and the mass constant. -/
theorem frame_goodtime (S₀ KV : ℝ) (hS : 1 ≤ S₀) (hKV : 1 ≤ KV) : ∃ c₃ : ℝ, 0 < c₃ ∧ c₃ ≤ 1 ∧
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (H : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (κ₀ lam : ℝ) (U : Matrix (Site l) (Fin n) ℝ) (C : ℕ → ℝ) (x₁ : Site l),
      StatePt H E d → 0 < κ₀ → 1 ≤ n → C 1 ≤ S₀ → RestrAt d (regOf κ₀ lam d) 1 C U →
      (∀ a, ∀ R : ℝ, 1 ≤ R → ∑ b, (if d.rho a b ≤ R then d.mass b else 0) ≤ KV * R ^ 2) →
      (∀ i, centErr κ₀ lam d U x₁ i ≤ 1) → (n : ℝ) / 2 ≤ ∑ x, framel κ₀ lam U d x →
      c₃ * (n : ℝ) ^ 2 ≤ frameD κ₀ lam U d := by
  have hπ := Real.pi_pos
  have hS0 : 0 < S₀ := one_pos.trans_le hS
  have hKV0 : 0 < KV := one_pos.trans_le hKV
  refine ⟨1 / (256 * Real.pi ^ 2 * KV * (S₀ + 1) ^ 2), by positivity, ?_, ?_⟩
  · rw [div_le_one (by positivity)]
    have h1 : (1 : ℝ) ≤ Real.pi ^ 2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
    have h2 : (1 : ℝ) ≤ (S₀ + 1) ^ 2 := one_le_pow₀ (by linarith)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) h1) hKV) h2
  intro l _ n H E d κ₀ lam U C x₁ hd hκ hn hC hU hmass herr htr
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hB := (frame_gram (lam := lam) hd hκ U).2.1
  have hh : 0 < d.h := div_pos hd.2.2.1 hd.2.1
  have hm : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hd.2.2.2.1.2.2 a) 2)
  -- the source constant is nonnegative
  have hC0 : 0 ≤ C 1 := by
    obtain ⟨t, ht⟩ : ∃ t : Fin n → ℝ, t = Pi.single ⟨0, hn⟩ 1 := ⟨_, rfl⟩
    have ht0 : t ≠ 0 := fun h => by
      have := congrFun h ⟨0, hn⟩
      simp [ht] at this
    have hpos : 0 < mapForm d (regOf κ₀ lam d) (toC U) (fun i => (t i : ℂ)) := by
      rw [contact_mapForm]
      simpa using hB.dotProduct_mulVec_pos ht0
    have h1 := (hU 0 false (fun i => (t i : ℂ))).1 1 le_rfl
    have hw : 0 ≤ wNorm 4 d.mass
        (srcOut d (chord 1 0) 1 false (toC U *ᵥ fun i => (t i : ℂ))) :=
      Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
        mul_nonneg (Real.rpow_nonneg (hm a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _
    exact nonneg_of_mul_nonneg_left ((add_nonneg (Real.sqrt_nonneg _) hw).trans h1)
      (Real.sqrt_pos.2 hpos)
  have hC2 : C 1 ^ 2 ≤ S₀ ^ 2 := pow_le_pow_left₀ hC0 hC 2
  obtain ⟨T, hT, -⟩ := contact_factor hB
  have hl0 : ∀ x, 0 ≤ framel κ₀ lam U d x := fun x => by
    rw [framel, contact_frameRows hT]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- the second moment of `l` about the anchor
  have hmom : ∑ x, d.rho x₁ x ^ 2 * framel κ₀ lam U d x ≤
      2 * Real.pi ^ 2 * (S₀ ^ 2 + 1) * n := by
    have hℓ : 0 < ellOf d := one_div_pos.2 (Real.sqrt_pos.2 hh)
    have h1 : ∀ x, d.rho x₁ x ^ 2 ≤ Real.pi ^ 2 / 4 *
        ∑ i : Fin 4, (chord (ellOf d) i x - chord (ellOf d) i x₁) ^ 2 := fun x => by
      have h2 := contact_chordLower hℓ x₁ x
      have h3 : (torusDist x₁ x : ℝ) / ellOf d = d.rho x₁ x := by
        unfold ellOf RespData.rho
        rw [div_div_eq_mul_div, div_one]
      have h4 : ∑ i : Fin 4, (chord (ellOf d) i x₁ - chord (ellOf d) i x) ^ 2 =
          ∑ i : Fin 4, (chord (ellOf d) i x - chord (ellOf d) i x₁) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [h3, h4] at h2
      have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / 4)
      refine le_trans (le_of_eq ?_) h5
      field_simp
    have h6 : ∀ i : Fin 4,
        ∑ x, (chord (ellOf d) i x - chord (ellOf d) i x₁) ^ 2 * framel κ₀ lam U d x ≤
          2 * (S₀ ^ 2 + 1) * n := fun i => by
      refine (chord_mass hd hκ U hU x₁ i).trans ?_
      have := mul_le_mul_of_nonneg_right hC2 (Nat.cast_nonneg (α := ℝ) n)
      have := herr i
      linarith
    calc ∑ x, d.rho x₁ x ^ 2 * framel κ₀ lam U d x
        ≤ ∑ x, Real.pi ^ 2 / 4 * ∑ i : Fin 4,
            (chord (ellOf d) i x - chord (ellOf d) i x₁) ^ 2 * framel κ₀ lam U d x :=
          Finset.sum_le_sum fun x _ => by
            refine (mul_le_mul_of_nonneg_right (h1 x) (hl0 x)).trans_eq ?_
            rw [mul_assoc, Finset.sum_mul]
      _ = Real.pi ^ 2 / 4 * ∑ i : Fin 4, ∑ x,
            (chord (ellOf d) i x - chord (ellOf d) i x₁) ^ 2 * framel κ₀ lam U d x := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ Real.pi ^ 2 / 4 * ∑ _i : Fin 4, 2 * (S₀ ^ 2 + 1) * n :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h6 i) (by positivity)
      _ = 2 * Real.pi ^ 2 * (S₀ ^ 2 + 1) * n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  -- the mass of `l` in the ball of radius `R`
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 4 * Real.pi * (S₀ + 1) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by
    rw [hR]
    exact one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) (by linarith)
  have hR0 : 0 < R := one_pos.trans_le hR1
  obtain ⟨Bs, hBs⟩ : ∃ Bs : Finset (Site l),
      Bs = Finset.univ.filter fun x => d.rho x₁ x ≤ R := ⟨_, rfl⟩
  have hout : ∑ x ∈ Finset.univ.filter (fun x => ¬ d.rho x₁ x ≤ R), framel κ₀ lam U d x ≤
      (n : ℝ) / 8 := by
    have h1 : R ^ 2 * ∑ x ∈ Finset.univ.filter (fun x => ¬ d.rho x₁ x ≤ R), framel κ₀ lam U d x ≤
        ∑ x, d.rho x₁ x ^ 2 * framel κ₀ lam U d x := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun x hx => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun x _ _ => mul_nonneg (sq_nonneg _) (hl0 x))
      have hx' := (not_le.1 (Finset.mem_filter.1 hx).2).le
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR0.le hx' 2) (hl0 x)
    have h2 : 2 * Real.pi ^ 2 * (S₀ ^ 2 + 1) * n ≤ R ^ 2 * ((n : ℝ) / 8) := by
      have h3 : S₀ ^ 2 + 1 ≤ (S₀ + 1) ^ 2 := by nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3
        (by positivity : (0 : ℝ) ≤ 2 * Real.pi ^ 2 * n)
      have h5 : R ^ 2 * ((n : ℝ) / 8) = 2 * Real.pi ^ 2 * n * (S₀ + 1) ^ 2 := by
        rw [hR]
        ring
      rw [h5]
      linarith
    exact le_of_mul_le_mul_left (h1.trans (hmom.trans h2)) (pow_pos hR0 2)
  have hin : 3 * (n : ℝ) / 8 ≤ ∑ x ∈ Bs, framel κ₀ lam U d x := by
    have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => d.rho x₁ x ≤ R)
      (fun x => framel κ₀ lam U d x)
    rw [← hBs] at h1
    linarith
  -- Cauchy–Schwarz on the ball
  have hcs : (∑ x ∈ Bs, framel κ₀ lam U d x) ^ 2 ≤
      (∑ x ∈ Bs, framel κ₀ lam U d x ^ 2 / d.mass x) * ∑ x ∈ Bs, d.mass x :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Bs
      (fun x _ => div_nonneg (sq_nonneg _) (hm x).le) (fun x _ => (hm x).le)
      (fun x _ => (div_mul_cancel₀ _ (hm x).ne').ge)
  have hD : ∑ x ∈ Bs, framel κ₀ lam U d x ^ 2 / d.mass x ≤ frameD κ₀ lam U d :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun x _ _ => div_nonneg (sq_nonneg _) (hm x).le
  have hc : ∑ x ∈ Bs, d.mass x ≤ KV * R ^ 2 := by
    rw [hBs, Finset.sum_filter]
    exact hmass x₁ R hR1
  have hD0 : 0 ≤ frameD κ₀ lam U d :=
    Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hm x).le
  have hfin : (3 * (n : ℝ) / 8) ^ 2 ≤ frameD κ₀ lam U d * (KV * R ^ 2) :=
    (pow_le_pow_left₀ (by positivity) hin 2).trans
      (hcs.trans (mul_le_mul hD hc (Finset.sum_nonneg fun x _ => (hm x).le) hD0))
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  have h1 : frameD κ₀ lam U d * (256 * Real.pi ^ 2 * KV * (S₀ + 1) ^ 2) =
      16 * (frameD κ₀ lam U d * (KV * R ^ 2)) := by
    rw [hR]
    ring
  rw [h1]
  nlinarith [sq_nonneg (n : ℝ)]

end AndersonEdge
