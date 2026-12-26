module

public import AndersonEdge.Layers.Telescope

/-!
# The compression through a successful layer

At a successful exterior the compression through the next layer is bounded at every internal point,
also after a unit damping of a subset; the determinant on a real fiber, (50.2) [eq:P71]; §50.1
[sub:propagation-1].
-/

@[expose] public section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace AndersonEdge.Layers

open Pins

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-! ### Forms and norms -/

/-- The form of a vector with itself is the square of its Euclidean norm. -/
private theorem success_norm_sq {n : Type*} [Fintype n] (x : n → ℂ) :
    star x ⬝ᵥ x = ((‖WithLp.toLp 2 x‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Complex.conj_mul']

/-- The Cauchy-Schwarz inequality for the form. -/
private theorem success_dot_le {n : Type*} [Fintype n] (x y : n → ℂ) :
    ‖star x ⬝ᵥ y‖ ≤ ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  rwa [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h

/-- The form of the imaginary part of a matrix is the imaginary part of its form. -/
private theorem success_form_im {n : Type*} [Fintype n] (X : Matrix n n ℂ) (v : n → ℂ) :
    star v ⬝ᵥ (((2 * Complex.I)⁻¹ • (X - Xᴴ)) *ᵥ v) = ((star v ⬝ᵥ (X *ᵥ v)).im : ℂ) := by
  have h : star v ⬝ᵥ (Xᴴ *ᵥ v) = star (star v ⬝ᵥ (X *ᵥ v)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, Matrix.star_dotProduct]
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, h, Complex.star_def,
    Complex.sub_conj, smul_eq_mul]
  push_cast
  field_simp

/-- A bound on the images bounds the operator norm. -/
private theorem success_opNorm_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : n → ℂ, ‖WithLp.toLp 2 (M *ᵥ x)‖ ≤ c * ‖WithLp.toLp 2 x‖) : ‖M‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  have h1 := h x.ofLp
  rw [WithLp.toLp_ofLp] at h1
  simpa [Matrix.toLpLin_apply] using h1

/-- The norm of an image. -/
private theorem success_mulVec_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) (x : n → ℂ) :
    ‖WithLp.toLp 2 (M *ᵥ x)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 x‖ := by
  simpa using M.l2_opNorm_mulVec (WithLp.toLp 2 x)

/-- The entrywise conjugate of a vector has the same length. -/
private theorem success_norm_star {n : Type*} [Fintype n] (x : n → ℂ) :
    ‖WithLp.toLp 2 (star x)‖ = ‖WithLp.toLp 2 x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp

/-- The transpose does not increase the norm. -/
private theorem success_norm_transpose_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (M : Matrix m n ℂ) : ‖Mᵀ‖ ≤ ‖M‖ := by
  rw [← Matrix.l2_opNorm_conjTranspose Mᵀ]
  refine success_opNorm_le _ (norm_nonneg _) fun x => ?_
  have e : (Mᵀ)ᴴ *ᵥ x = star (M *ᵥ star x) := by
    have h1 : (Mᵀ)ᴴ = (Mᴴ)ᵀ := by
      ext i j
      simp
    rw [h1, Matrix.mulVec_transpose, Matrix.star_mulVec, star_star]
  rw [e, success_norm_star, ← success_norm_star x]
  exact success_mulVec_le M (star x)

/-! ### The compression -/

/-- The compression of a symmetric matrix at real columns is symmetric. -/
private theorem success_symm {ε : ℝ} {A : Matrix V V ℂ} (h : HasHeight ε A) (J : Matrix V ι ℝ)
    (z : ι → ℂ) : (arrY A J z)ᵀ = arrY A J z := by
  have hM : (arrA A J z)ᵀ = arrA A J z := by
    simp [arrA, Matrix.transpose_add, Matrix.transpose_mul, h.symm, Matrix.mul_assoc]
  simp [arrY, arrG, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hM, Matrix.mul_assoc]

section

open scoped ComplexOrder

/-- At passive coefficients every principal submatrix of the compression is passive. -/
private theorem success_passive {ε : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ} (h : HasHeight ε A)
    (J : Matrix V ι ℝ) {z : ι → ℂ} (hz : ∀ j, (z j).im ≤ 0) {n : Type*} (e : n → ι) :
    ((2 * Complex.I)⁻¹ •
      ((arrY A J z).submatrix e e - ((arrY A J z).submatrix e e)ᴴ)).PosSemidef := by
  have hCH : (colC J)ᴴ = (colC J)ᵀ := by
    ext i j
    simp [colC]
  have hCT : ((colC J)ᵀ)ᴴ = colC J := by
    ext i j
    simp [colC]
  have hu := (arr_isUnit hε h J hz).1
  have hMG : arrA A J z * arrG A J z = 1 := Matrix.mul_nonsing_inv _ hu
  have hGM : (arrG A J z)ᴴ * (arrA A J z)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hMG, Matrix.conjTranspose_one]
  have hY : arrY A J z = (colC J)ᴴ * arrG A J z * colC J := by
    rw [hCH, arrY]
  have hA : ((2 * Complex.I)⁻¹ • (Aᴴ - A)).PosSemidef := by
    have h1 := h.height.add ((Matrix.PosSemidef.one (n := V) (R := ℂ)).smul (a := (ε : ℂ))
      (Complex.zero_le_real.2 hε.le))
    rwa [sub_add_cancel] at h1
  have hd : (2 * Complex.I)⁻¹ • ((diagonal z)ᴴ - diagonal z) =
      diagonal fun j => ((-(z j).im : ℝ) : ℂ) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_sub, ← Matrix.diagonal_smul]
    refine congrArg diagonal (funext fun j => ?_)
    rw [Pi.smul_apply, Pi.star_apply, Complex.star_def, smul_eq_mul, inv_mul_eq_iff_eq_mul₀
      (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    apply Complex.ext <;> simp
    ring
  have hMM : (arrA A J z)ᴴ - arrA A J z =
      (Aᴴ - A) + colC J * ((diagonal z)ᴴ - diagonal z) * (colC J)ᴴ := by
    rw [arrA, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hCT,
      hCH, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc]
    abel
  have hpencil : ((2 * Complex.I)⁻¹ • ((arrA A J z)ᴴ - arrA A J z)).PosSemidef := by
    rw [hMM, smul_add, ← Matrix.smul_mul, ← Matrix.mul_smul, hd]
    exact hA.add ((Matrix.PosSemidef.diagonal fun j =>
      Complex.zero_le_real.2 (neg_nonneg.2 (hz j))).mul_mul_conjTranspose_same _)
  have hfull : ((2 * Complex.I)⁻¹ • (arrY A J z - (arrY A J z)ᴴ)).PosSemidef := by
    have h1 := hpencil.conjTranspose_mul_mul_same (arrG A J z * colC J)
    have ha : (arrG A J z * colC J)ᴴ * (arrA A J z)ᴴ * (arrG A J z * colC J) = arrY A J z := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc (colC J)ᴴ, hGM, Matrix.mul_one,
        ← Matrix.mul_assoc, hY]
    have hb : (arrG A J z * colC J)ᴴ * arrA A J z * (arrG A J z * colC J) =
        (arrY A J z)ᴴ := by
      rw [Matrix.mul_assoc _ (arrA A J z), ← Matrix.mul_assoc (arrA A J z), hMG, Matrix.one_mul,
        hY, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rwa [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, ha, hb] at h1
  have e2 : (2 * Complex.I)⁻¹ • ((arrY A J z).submatrix e e - ((arrY A J z).submatrix e e)ᴴ) =
      ((2 * Complex.I)⁻¹ • (arrY A J z - (arrY A J z)ᴴ)).submatrix e e := by
    ext i j
    simp
  rw [e2]
  exact hfull.submatrix e

/-- A passive matrix has a form with nonnegative imaginary part. -/
private theorem success_form_nonneg {n : Type*} [Fintype n] {X : Matrix n n ℂ}
    (hX : ((2 * Complex.I)⁻¹ • (X - Xᴴ)).PosSemidef) (v : n → ℂ) :
    0 ≤ (star v ⬝ᵥ (X *ᵥ v)).im := by
  have h1 := hX.dotProduct_mulVec_nonneg v
  rw [success_form_im] at h1
  exact Complex.zero_le_real.1 h1

end

/-! ### Blocks -/

omit [Fintype ι] in
/-- A sum over `P` is the sum over `R ⊆ P` plus the sum over `P \ R`. -/
private theorem success_sum_split {β : Type*} [AddCommMonoid β] {R P : Finset ι} (hRP : R ⊆ P)
    (f : ι → β) : ∑ k : P, f k = (∑ k : R, f k) + ∑ k : ↥(P \ R), f k := by
  rw [Finset.sum_coe_sort P f, Finset.sum_coe_sort R f, Finset.sum_coe_sort (P \ R) f, add_comm,
    Finset.sum_sdiff hRP]

omit [Fintype ι] in
/-- The square of the length of a vector on `P` splits along `R ⊆ P`. -/
private theorem success_sq_split {R P : Finset ι} (hRP : R ⊆ P) (v : ι → ℂ) :
    ‖WithLp.toLp 2 (fun k : P => v k)‖ ^ 2 =
      ‖WithLp.toLp 2 (fun k : R => v k)‖ ^ 2 +
        ‖WithLp.toLp 2 (fun k : ↥(P \ R) => v k)‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  exact success_sum_split hRP fun k => ‖v k‖ ^ 2

omit [Fintype ι] in
/-- A block applied to the values of a vector on `P` splits along `R ⊆ P`. -/
private theorem success_blk_split {R P : Finset ι} (hRP : R ⊆ P) (Y : Matrix ι ι ℂ) (S : Finset ι)
    (v : ι → ℂ) :
    (blkOn Y S P *ᵥ fun k : P => v k) =
      (blkOn Y S R *ᵥ fun k : R => v k) + blkOn Y S (P \ R) *ᵥ fun k : ↥(P \ R) => v k := by
  funext j
  exact success_sum_split hRP fun k => Y j k * v k

omit [Fintype ι] in
/-- Fewer rows do not increase the norm of a block. -/
private theorem success_blk_rows_le {K P : Finset ι} (hK : K ⊆ P) (Y : Matrix ι ι ℂ)
    (Q : Finset ι) : ‖blkOn Y K Q‖ ≤ ‖blkOn Y P Q‖ := by
  refine success_opNorm_le _ (norm_nonneg _) fun x => ?_
  refine le_trans ?_ (success_mulVec_le (blkOn Y P Q) x)
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq
    (success_sq_split hK fun j => ∑ k : Q, Y j k * x k).symm

omit [Fintype ι] in
/-- For a symmetric matrix a block is no larger than the block with the two sets exchanged. -/
private theorem success_blk_swap_le {Y : Matrix ι ι ℂ} (hY : Yᵀ = Y) (P Q : Finset ι) :
    ‖blkOn Y P Q‖ ≤ ‖blkOn Y Q P‖ := by
  have e : blkOn Y P Q = (blkOn Y Q P)ᵀ := by
    rw [blkOn, blkOn, Matrix.transpose_submatrix, hY]
  rw [e]
  exact success_norm_transpose_le _

omit [Fintype ι] in
/-- The norm of the block on `P` from the four blocks on `R ⊆ P` and `P \ R`. -/
private theorem success_blk_join {R P : Finset ι} (hRP : R ⊆ P) (Y : Matrix ι ι ℂ) {β s : ℝ}
    (hβ : 0 ≤ β) (hRR : ‖blkOn Y R R‖ ≤ β) (hRE : ‖blkOn Y R (P \ R)‖ ≤ s * β)
    (hER : ‖blkOn Y (P \ R) R‖ ≤ s * β) (hEE : ‖blkOn Y (P \ R) (P \ R)‖ ≤ s ^ 2 * β) :
    ‖blkOn Y P P‖ ≤ (1 + s ^ 2) * β := by
  refine success_opNorm_le _ (by positivity) fun x => ?_
  obtain ⟨v, hv⟩ : ∃ v : ι → ℂ, (fun k : P => v k) = x :=
    ⟨Function.extend Subtype.val x 0, funext fun k => Subtype.val_injective.extend_apply _ _ k⟩
  have hrow : ∀ (S : Finset ι) (cR cE : ℝ), ‖blkOn Y S R‖ ≤ cR → ‖blkOn Y S (P \ R)‖ ≤ cE →
      ‖WithLp.toLp 2 (blkOn Y S P *ᵥ x)‖ ≤
        cR * ‖WithLp.toLp 2 (fun k : R => v k)‖ +
          cE * ‖WithLp.toLp 2 (fun k : ↥(P \ R) => v k)‖ := by
    intro S cR cE h1 h2
    rw [← hv, success_blk_split hRP Y S v, WithLp.toLp_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (success_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    · exact (success_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have hsplit : ‖WithLp.toLp 2 (blkOn Y P P *ᵥ x)‖ ^ 2 =
      ‖WithLp.toLp 2 (blkOn Y R P *ᵥ x)‖ ^ 2 +
        ‖WithLp.toLp 2 (blkOn Y (P \ R) P *ᵥ x)‖ ^ 2 :=
    success_sq_split hRP fun j => ∑ k : P, Y j k * x k
  have hx : ‖WithLp.toLp 2 x‖ ^ 2 =
      ‖WithLp.toLp 2 (fun k : R => v k)‖ ^ 2 +
        ‖WithLp.toLp 2 (fun k : ↥(P \ R) => v k)‖ ^ 2 := by
    rw [← hv]
    exact success_sq_split hRP v
  have h1 := hrow R β (s * β) hRR hRE
  have h2 := hrow (P \ R) (s * β) (s ^ 2 * β) hER hEE
  set p := ‖WithLp.toLp 2 (fun k : R => v k)‖
  set q := ‖WithLp.toLp 2 (fun k : ↥(P \ R) => v k)‖
  have h3 : ‖WithLp.toLp 2 (blkOn Y R P *ᵥ x)‖ ≤ β * (p + s * q) := h1.trans_eq (by ring)
  have h4 : ‖WithLp.toLp 2 (blkOn Y (P \ R) P *ᵥ x)‖ ≤ s * β * (p + s * q) :=
    h2.trans_eq (by ring)
  have h5 : (p + s * q) ^ 2 ≤ (1 + s ^ 2) * (p ^ 2 + q ^ 2) := by
    nlinarith [sq_nonneg (s * p - q)]
  refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (norm_nonneg _))
  calc ‖WithLp.toLp 2 (blkOn Y P P *ᵥ x)‖ ^ 2
      ≤ (β * (p + s * q)) ^ 2 + (s * β * (p + s * q)) ^ 2 := by
        rw [hsplit]
        exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h3 2)
          (pow_le_pow_left₀ (norm_nonneg _) h4 2)
    _ = β ^ 2 * (1 + s ^ 2) * (p + s * q) ^ 2 := by ring
    _ ≤ β ^ 2 * (1 + s ^ 2) * ((1 + s ^ 2) * (p ^ 2 + q ^ 2)) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = ((1 + s ^ 2) * β * ‖WithLp.toLp 2 x‖) ^ 2 := by
        rw [← hx]
        ring

/-- A submatrix of `Y₁ diag(d) Y₂` when `d` vanishes off `R`. -/
private theorem success_sub_diag {R : Finset ι} {d : ι → ℂ} (hd : ∀ l ∉ R, d l = 0)
    (Y₁ Y₂ : Matrix ι ι ℂ) {m n : Type*} (e : m → ι) (f : n → ι) :
    (Y₁ * diagonal d * Y₂).submatrix e f =
      Y₁.submatrix e (Subtype.val : R → ι) * diagonal (fun k : R => d k) *
        Y₂.submatrix Subtype.val f := by
  ext i j
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.submatrix_apply]
  rw [Finset.sum_coe_sort R fun k => Y₁ (e i) k * d k * Y₂ k (f j)]
  exact (Finset.sum_subset (Finset.subset_univ R) fun k _ hk => by simp [hd k hk]).symm

/-! ### Damped coefficients -/

omit [Fintype ι] in
/-- A damped coefficient is passive. -/
private theorem success_damp_im (t : ι → ℝ) {a₁ : ℝ} (ha : 0 ≤ a₁) (S : Finset ι) (j : ι) :
    (dampAt t a₁ S j).im ≤ 0 := by
  unfold dampAt
  split_ifs <;> simp [ha]

omit [Fintype ι] in
/-- With the same damped columns the two coefficients differ by the difference of the pins. -/
private theorem success_damp_sub (t s : ι → ℝ) (a₁ : ℝ) (S : Finset ι) (j : ι) :
    dampAt t a₁ S j - dampAt s a₁ S j = ((t j - s j : ℝ) : ℂ) := by
  simp only [dampAt, Complex.ofReal_sub]
  ring

/-! ### The three bounds -/

/-- On a successful exterior the compression through `P ⊇ R` is bounded at every internal point.
-/
theorem success_norm {ε w a₁ B : ℝ} {a b : ι → ℝ} (hε : 0 < ε) (ha : 0 < a₁) {A : Matrix V V ℂ}
    (h : HasHeight ε A) (J : Matrix V ι ℝ) (hB : PinBox w a b) {R P : Finset ι} (hRP : R ⊆ P)
    {t : ι → ℝ} (ht : t ∈ Set.Icc a b) (hs : t ∈ SuccessExt A J a₁ B a b R P) :
    ‖blkOn (arrY A J (dampAt t a₁ R)) P P‖ ≤ (B + 2) / a₁ * (1 + 4 * w / a₁) ^ 2 := by
  obtain ⟨t', ht', heq, hdet⟩ := hs
  have hw := hB.pos
  have hai : 0 ≤ a₁⁻¹ := inv_nonneg.2 ha.le
  have h4w : 0 ≤ 4 * w := by linarith
  have hz := success_damp_im t ha.le R
  have hz' := success_damp_im t' ha.le R
  have hR : ∀ s : ι → ℝ, ∀ j ∈ R, (dampAt s a₁ R j).im ≤ -a₁ := fun s j hj => by
    simp [dampAt, hj]
  -- the point of success
  have hdp := det_passive (success_passive hε h J hz' (Subtype.val : ↥(P \ R) → ι)) ha.le
    (δ := 0) (Δ := 0) (fun _ => by simp)
  have hdetB : ‖(1 - ((a₁ : ℂ) * Complex.I) •
      blkOn (arrY A J (dampAt t' a₁ R)) (P \ R) (P \ R)).det‖ ≤ B := hdet
  have hB1 : 1 ≤ B := hdp.1.trans hdetB
  have hEE : a₁ * ‖blkOn (arrY A J (dampAt t' a₁ R)) (P \ R) (P \ R)‖ - 1 ≤ B :=
    hdp.2.1.trans hdetB
  have hblE := arr_blocks hε h J hz' ha (hR t') (P \ R)
  have hblP := arr_blocks hε h J hz' ha (hR t') P
  have hsymm := success_symm h J (dampAt t' a₁ R)
  -- the change of the pins
  have hRR := (arr_blocks hε h J hz ha (hR t) R).1
  have u1 := (arr_update hε h J hz' hz 0).1
  have u2 := (arr_update hε h J hz hz' 0).1
  obtain ⟨d, hd⟩ : ∃ d : ι → ℂ, d = dampAt t a₁ R - dampAt t' a₁ R := ⟨_, rfl⟩
  have hneg : diagonal (dampAt t' a₁ R - dampAt t a₁ R) = -diagonal d := by
    rw [Matrix.diagonal_neg, hd]
    exact congrArg diagonal (funext fun l => (neg_sub _ _).symm)
  have hdR : ∀ l ∉ R, d l = 0 := fun l hl => by
    rw [hd, Pi.sub_apply, success_damp_sub, heq l hl, sub_self, Complex.ofReal_zero]
  have hdw : ∀ l : R, ‖d l‖ ≤ 4 * w := fun l => by
    have h1 := ht.1 l
    have h2 := ht.2 l
    have h3 := ht'.1 l
    have h4 := ht'.2 l
    have h5 := (hB.left l).1
    have h6 := (hB.right l).2
    rw [hd, Pi.sub_apply, success_damp_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  rw [← hd] at u1
  rw [hneg, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add] at u2
  generalize arrY A J (dampAt t a₁ R) = Y at u1 u2 hRR ⊢
  generalize arrY A J (dampAt t' a₁ R) = Y' at u1 u2 hEE hblE hblP hsymm
  -- the bound at the point of success
  obtain ⟨s, hs0, hs2⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = B + 1 :=
    ⟨Real.sqrt (B + 1), Real.sqrt_nonneg _, Real.sq_sqrt (by linarith)⟩
  have hEE' : ‖blkOn Y' (P \ R) (P \ R)‖ ≤ s ^ 2 * a₁⁻¹ := by
    rw [hs2, ← div_eq_mul_inv, le_div_iff₀ ha]
    linarith
  have hRE : ‖blkOn Y' R (P \ R)‖ ≤ s * a₁⁻¹ := by
    refine le_of_sq_le_sq (hblE.2.trans ?_) (mul_nonneg hs0 hai)
    exact (mul_le_mul_of_nonneg_left hEE' hai).trans_eq (by ring)
  have hPP : ‖blkOn Y' P P‖ ≤ (1 + s ^ 2) * a₁⁻¹ :=
    success_blk_join hRP Y' hai hblE.1 hRE ((success_blk_swap_le hsymm _ _).trans hRE) hEE'
  -- the change from the point of success
  have u2' : Y = Y' - Y * diagonal d * Y' := eq_sub_of_add_eq u2.symm
  have u3 : Y = Y' - (Y' * diagonal d * Y' - Y' * diagonal d * (Y * diagonal d * Y')) := by
    calc Y = Y' - Y' * diagonal d * Y := u1
      _ = Y' - Y' * diagonal d * (Y' - Y * diagonal d * Y') := by rw [← u2']
      _ = _ := by rw [Matrix.mul_sub]
  have hblk : blkOn Y P P = blkOn Y' P P - blkOn Y' P R *
      (diagonal (fun k : R => d k) -
        diagonal (fun k : R => d k) * blkOn Y R R * diagonal (fun k : R => d k)) *
          blkOn Y' R P := by
    have h1 := success_sub_diag hdR Y' Y' (Subtype.val : P → ι) (Subtype.val : P → ι)
    have h2 := success_sub_diag hdR Y' (Y * diagonal d * Y') (Subtype.val : P → ι)
      (Subtype.val : P → ι)
    rw [success_sub_diag hdR Y Y' (Subtype.val : R → ι) (Subtype.val : P → ι)] at h2
    have hsub : ∀ X Z : Matrix ι ι ℂ, blkOn (X - Z) P P = blkOn X P P - blkOn Z P P :=
      fun X Z => by
        ext i j
        simp [blkOn]
    conv_lhs => rw [u3]
    rw [hsub, hsub]
    unfold blkOn
    rw [h1, h2]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hD : ‖diagonal (fun k : R => d k)‖ ≤ 4 * w := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg h4w).2 hdw
  have hX : ‖diagonal (fun k : R => d k) -
      diagonal (fun k : R => d k) * blkOn Y R R * diagonal (fun k : R => d k)‖ ≤
        4 * w + 4 * w * a₁⁻¹ * (4 * w) := by
    refine (norm_sub_le _ _).trans (add_le_add hD ?_)
    refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ?_ hD (norm_nonneg _)
      (mul_nonneg h4w hai))
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hD hRR (norm_nonneg _) h4w)
  have hprod : ‖blkOn Y' P R * (diagonal (fun k : R => d k) -
      diagonal (fun k : R => d k) * blkOn Y R R * diagonal (fun k : R => d k)) *
        blkOn Y' R P‖ ≤ a₁⁻¹ * ‖blkOn Y' P P‖ * (4 * w + 4 * w * a₁⁻¹ * (4 * w)) := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (success_blk_swap_le hsymm P R) hX (norm_nonneg _) (norm_nonneg _)))
      (norm_nonneg _)).trans ?_
    refine le_of_eq_of_le (b := ‖blkOn Y' R P‖ ^ 2 * (4 * w + 4 * w * a₁⁻¹ * (4 * w)))
      (by ring) ?_
    exact mul_le_mul_of_nonneg_right hblP.2
      (add_nonneg h4w (mul_nonneg (mul_nonneg h4w hai) h4w))
  obtain ⟨x, hx0, hx⟩ : ∃ x : ℝ, 0 ≤ x ∧ x = 4 * w * a₁⁻¹ := ⟨_, mul_nonneg h4w hai, rfl⟩
  rw [hblk]
  refine (norm_sub_le _ _).trans ((add_le_add le_rfl hprod).trans ?_)
  calc ‖blkOn Y' P P‖ + a₁⁻¹ * ‖blkOn Y' P P‖ * (4 * w + 4 * w * a₁⁻¹ * (4 * w))
      = ‖blkOn Y' P P‖ * (1 + x + x ^ 2) := by
        rw [hx]
        ring
    _ ≤ (1 + s ^ 2) * a₁⁻¹ * (1 + x) ^ 2 :=
        mul_le_mul hPP (by nlinarith) (by positivity) (mul_nonneg (by positivity) hai)
    _ = (B + 2) / a₁ * (1 + 4 * w / a₁) ^ 2 := by
        rw [hs2, hx]
        ring

/-- Unit damping at a subset `K` of `P` keeps the compression to `P` bounded. -/
theorem unit_damped {ε : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ} (h : HasHeight ε A)
    (J : Matrix V ι ℝ) {z : ι → ℂ} (hz : ∀ l, (z l).im ≤ 0) {K P : Finset ι} (hK : K ⊆ P) :
    ‖blkOn (arrY A J fun l => z l - if l ∈ K then Complex.I else 0) P P‖ ≤
      ‖blkOn (arrY A J z) P P‖ + ‖blkOn (arrY A J z) P P‖ ^ 2 := by
  have hz' : ∀ l, (z l - if l ∈ K then Complex.I else 0).im ≤ 0 := fun l => by
    have h1 := hz l
    split_ifs
    · rw [Complex.sub_im, Complex.I_im]
      linarith
    · rwa [sub_zero]
  have u := (arr_update hε h J hz hz' 0).1
  have hsymm := success_symm h J z
  have hpas := success_passive hε h J hz (Subtype.val : K → ι)
  obtain ⟨d, hd⟩ : ∃ d : ι → ℂ, d = (fun l => z l - if l ∈ K then Complex.I else 0) - z :=
    ⟨_, rfl⟩
  rw [← hd] at u
  have hd0 : ∀ l ∉ K, d l = 0 := fun l hl => by simp [hd, hl]
  have hdK : diagonal (fun k : K => d k) = -(Complex.I • (1 : Matrix K K ℂ)) := by
    have e : (fun k : K => d k) = fun _ => -Complex.I := funext fun k => by simp [hd, k.property]
    rw [e, Matrix.smul_one_eq_diagonal, Matrix.diagonal_neg]
  generalize arrY A J z = Y at u hsymm hpas ⊢
  generalize arrY A J (fun l => z l - if l ∈ K then Complex.I else 0) = Y' at u ⊢
  have hblk : ∀ Q : Finset ι,
      blkOn Y' Q P = blkOn Y Q P + Complex.I • (blkOn Y Q K * blkOn Y' K P) := fun Q => by
    have h1 := success_sub_diag hd0 Y Y' (Subtype.val : Q → ι) (Subtype.val : P → ι)
    have h2 : blkOn (Y - Y * diagonal d * Y') Q P = blkOn Y Q P -
        (Y * diagonal d * Y').submatrix Subtype.val Subtype.val := by
      ext i j
      simp [blkOn]
    conv_lhs => rw [u]
    rw [h2, h1, hdK, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul]
    simp only [blkOn]
  have hKP : ‖blkOn Y K P‖ ≤ ‖blkOn Y P P‖ := success_blk_rows_le hK Y P
  have hPK : ‖blkOn Y P K‖ ≤ ‖blkOn Y P P‖ := (success_blk_swap_le hsymm P K).trans hKP
  have hY' : ‖blkOn Y' K P‖ ≤ ‖blkOn Y P P‖ := by
    refine success_opNorm_le _ (norm_nonneg _) fun x => ?_
    have h1 := congrArg (fun M => M *ᵥ x) (hblk K)
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at h1
    refine le_trans ?_ ((success_mulVec_le (blkOn Y K P) x).trans
      (mul_le_mul_of_nonneg_right hKP (norm_nonneg _)))
    generalize blkOn Y' K P *ᵥ x = y at h1 ⊢
    generalize blkOn Y K P *ᵥ x = r at h1 ⊢
    have hr : r = y - Complex.I • (blkOn Y K K *ᵥ y) := eq_sub_of_add_eq h1.symm
    have hform : ‖WithLp.toLp 2 y‖ ^ 2 ≤ (star y ⬝ᵥ r).re := by
      rw [hr, dotProduct_sub, dotProduct_smul, success_norm_sq, smul_eq_mul, Complex.sub_re,
        Complex.ofReal_re, Complex.I_mul_re]
      have h2 : 0 ≤ (star y ⬝ᵥ (blkOn Y K K *ᵥ y)).im := success_form_nonneg hpas y
      linarith
    have h3 := hform.trans ((Complex.re_le_norm _).trans (success_dot_le y r))
    rcases (norm_nonneg (WithLp.toLp 2 y)).eq_or_lt with h4 | h4
    · rw [← h4]
      exact norm_nonneg _
    · exact le_of_mul_le_mul_left (by rwa [← sq]) h4
  rw [hblk P]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Complex.norm_I, one_mul, sq]
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hPK hY' (norm_nonneg _) (norm_nonneg _))

end AndersonEdge.Layers
