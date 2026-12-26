module

public import AndersonEdge.Pins.Response
public import AndersonEdge.Pins.Scalar

/-!
# The average of the quotient for one pair

The pointwise bound, (48.4) [eq:P62] and (48.3) [eq:P61] for a complex symmetric matrix with a
height and real columns, under an entry test, §48.2 [sub:fractional-2].
-/

@[expose] public section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace AndersonEdge.Pins

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- The coefficients of §48.2 [sub:fractional-2]: `-i w` at the pair `i, j`, and `t - i β` at the
other pins. -/
def pairZ (w β : ℝ) (i j : ι) (t : ι → ℝ) : ι → ℂ := fun l =>
  if l = i ∨ l = j then -((w : ℂ) * Complex.I) else (t l : ℂ) - (β : ℂ) * Complex.I

/-- The capped quotient `min (H, (1 + ‖Y‖)/|Y_ij|)`; it is `H` where `Y_ij = 0`. -/
def pairQuot (H : ℝ) (Y : Matrix ι ι ℂ) (i j : ι) : ℝ≥0∞ :=
  min (ENNReal.ofReal H) (ENNReal.ofReal (1 + ‖Y‖) / ENNReal.ofReal ‖Y i j‖)

/-! ### Norms of blocks -/

/-- A bound on the images bounds the operator norm. -/
private theorem pair_opNorm_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : n → ℂ, ‖WithLp.toLp 2 (M *ᵥ x)‖ ≤ c * ‖WithLp.toLp 2 x‖) : ‖M‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  have h1 := h x.ofLp
  rw [WithLp.toLp_ofLp] at h1
  simpa [Matrix.toLpLin_apply] using h1

/-- The transpose does not increase the operator norm. -/
private theorem pair_norm_transpose {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (M : Matrix m n ℂ) : ‖Mᵀ‖ ≤ ‖M‖ := by
  refine pair_opNorm_le _ (norm_nonneg _) fun x => ?_
  have e : Mᵀ *ᵥ x = star (Mᴴ *ᵥ star x) := by
    rw [Matrix.mulVec_conjTranspose, star_star, star_star, Matrix.mulVec_transpose]
  have hm : ‖WithLp.toLp 2 (star (Mᴴ *ᵥ star x))‖ = ‖WithLp.toLp 2 (Mᴴ *ᵥ star x)‖ := by
    simp [EuclideanSpace.norm_eq]
  have hn : ‖WithLp.toLp 2 (star x)‖ = ‖WithLp.toLp 2 x‖ := by
    simp [EuclideanSpace.norm_eq]
  have h1 : ‖WithLp.toLp 2 (Mᴴ *ᵥ star x)‖ ≤ ‖Mᴴ‖ * ‖WithLp.toLp 2 (star x)‖ := by
    simpa using Mᴴ.l2_opNorm_mulVec (WithLp.toLp 2 (star x))
  rw [Matrix.l2_opNorm_conjTranspose, hn] at h1
  rw [e, hm]
  exact h1

/-- The columns of the identity at a set have norm at most one. -/
private theorem pair_norm_columns (s : Finset ι) :
    ‖(1 : Matrix ι ι ℂ).submatrix id (Subtype.val : s → ι)‖ ≤ 1 := by
  obtain ⟨E, hE⟩ : ∃ E : Matrix ι s ℂ, E = (1 : Matrix ι ι ℂ).submatrix id Subtype.val :=
    ⟨_, rfl⟩
  rw [← hE]
  have h1 : Eᴴ * E = 1 := by
    rw [hE, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
    ext k l
    rw [Matrix.mul_apply]
    simp only [Matrix.submatrix_apply, Matrix.one_apply, id_eq, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Subtype.ext_iff]
  have h2 := Matrix.l2_opNorm_conjTranspose_mul_self E
  have h3 : ‖(1 : Matrix s s ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp
  rw [h1] at h2
  nlinarith [norm_nonneg E]

/-- A block placed back in the full matrix does not increase the norm. -/
private theorem pair_norm_embed (s t : Finset ι) (B : Matrix s t ℂ) :
    ‖(1 : Matrix ι ι ℂ).submatrix id (Subtype.val : s → ι) * B *
      ((1 : Matrix ι ι ℂ).submatrix id (Subtype.val : t → ι))ᴴ‖ ≤ ‖B‖ := by
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  refine (mul_le_of_le_one_right (norm_nonneg _) (pair_norm_columns t)).trans ?_
  exact (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (pair_norm_columns s))

/-- The norm is at most the sum of the norms of the four blocks for a set and its complement. -/
private theorem pair_norm_four (Y : Matrix ι ι ℂ) (S : Finset ι) :
    ‖Y‖ ≤ ‖blkOn Y S S‖ + ‖blkOn Y S Sᶜ‖ + ‖blkOn Y Sᶜ S‖ + ‖blkOn Y Sᶜ Sᶜ‖ := by
  obtain ⟨E, hE⟩ : ∃ E : (s : Finset ι) → Matrix ι s ℂ,
      E = fun s => (1 : Matrix ι ι ℂ).submatrix id Subtype.val := ⟨_, rfl⟩
  have hblk : ∀ s t : Finset ι, (E s)ᴴ * Y * E t = blkOn Y s t := fun s t => by
    ext k l
    simp [hE, blkOn, Matrix.mul_apply, Matrix.one_apply]
  have hone : E S * (E S)ᴴ + E Sᶜ * (E Sᶜ)ᴴ = 1 := by
    have h1 : ∀ (s : Finset ι) (k l : ι), (E s * (E s)ᴴ) k l =
        ∑ m ∈ s, (1 : Matrix ι ι ℂ) k m * (1 : Matrix ι ι ℂ) m l := fun s k l => by
      rw [← Finset.sum_coe_sort s, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [hE, Matrix.one_apply, eq_comm]
    ext k l
    rw [Matrix.add_apply, h1, h1, Finset.sum_add_sum_compl, ← Matrix.mul_apply, Matrix.mul_one]
  have e : Y = E S * blkOn Y S S * (E S)ᴴ + E S * blkOn Y S Sᶜ * (E Sᶜ)ᴴ +
      E Sᶜ * blkOn Y Sᶜ S * (E S)ᴴ + E Sᶜ * blkOn Y Sᶜ Sᶜ * (E Sᶜ)ᴴ := by
    have h1 : Y = (E S * (E S)ᴴ + E Sᶜ * (E Sᶜ)ᴴ) * Y * (E S * (E S)ᴴ + E Sᶜ * (E Sᶜ)ᴴ) := by
      rw [hone, Matrix.one_mul, Matrix.mul_one]
    conv_lhs => rw [h1]
    simp only [← hblk, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  have hle : ∀ s t : Finset ι, ‖E s * blkOn Y s t * (E t)ᴴ‖ ≤ ‖blkOn Y s t‖ := fun s t => by
    rw [hE]
    exact pair_norm_embed s t _
  conv_lhs => rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hle _ _))
  refine (norm_add_le _ _).trans (add_le_add ?_ (hle _ _))
  exact (norm_add_le _ _).trans (add_le_add (hle _ _) (hle _ _))

/-! ### Passivity of the compression -/

open scoped ComplexOrder in
omit [Fintype V] in
/-- The pencil with passive coefficients is passive. -/
private theorem pair_psd_pencil {ε : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ} (h : HasHeight ε A)
    (J : Matrix V ι ℝ) {z : ι → ℂ} (hz : ∀ l, (z l).im ≤ 0) :
    ((2 * Complex.I)⁻¹ • ((arrA A J z)ᴴ - arrA A J z)).PosSemidef := by
  have hC : (colC J)ᵀ = (colC J)ᴴ := by
    ext i j
    simp [colC]
  have hd : (2 * Complex.I)⁻¹ • ((diagonal z)ᴴ - diagonal z) =
      diagonal fun l => ((-(z l).im : ℝ) : ℂ) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_sub, ← Matrix.diagonal_smul]
    refine congrArg diagonal (funext fun l => ?_)
    rw [Pi.smul_apply, Pi.star_apply, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ (by simp)]
    apply Complex.ext <;> simp [two_mul]
    ring
  have e : (2 * Complex.I)⁻¹ • ((arrA A J z)ᴴ - arrA A J z) =
      ((2 * Complex.I)⁻¹ • (Aᴴ - A) - (ε : ℂ) • (1 : Matrix V V ℂ)) +
        (ε : ℂ) • (1 : Matrix V V ℂ) +
        colC J * (diagonal fun l => ((-(z l).im : ℝ) : ℂ)) * (colC J)ᴴ := by
    rw [sub_add_cancel, ← hd, arrA, hC, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_smul,
      Matrix.smul_mul, ← smul_add, Matrix.mul_sub, Matrix.sub_mul]
    refine congrArg _ ?_
    simp only [Matrix.mul_assoc]
    abel
  rw [e]
  refine (h.height.add (Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 hε.le))).add ?_
  refine (Matrix.PosSemidef.diagonal fun l => ?_).mul_mul_conjTranspose_same _
  exact Complex.zero_le_real.2 (neg_nonneg.2 (hz l))

open scoped ComplexOrder in
/-- The compression with passive coefficients is passive. -/
private theorem pair_psd_Y {ε : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ} (h : HasHeight ε A)
    (J : Matrix V ι ℝ) {z : ι → ℂ} (hz : ∀ l, (z l).im ≤ 0) :
    ((2 * Complex.I)⁻¹ • (arrY A J z - (arrY A J z)ᴴ)).PosSemidef := by
  have hC : (colC J)ᴴ = (colC J)ᵀ := by
    ext i j
    simp [colC]
  have hC' : ((colC J)ᵀ)ᴴ = colC J := by rw [← hC, Matrix.conjTranspose_conjTranspose]
  have hu := (arr_isUnit hε h J hz).1
  have h2 : arrA A J z * arrG A J z = 1 := Matrix.mul_nonsing_inv _ hu
  have h1 : (arrG A J z)ᴴ * (arrA A J z)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, h2, Matrix.conjTranspose_one]
  have a : (arrG A J z * colC J)ᴴ * (arrA A J z)ᴴ * (arrG A J z * colC J) = arrY A J z := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc (colC J)ᴴ, h1, Matrix.mul_one, hC, arrY,
      Matrix.mul_assoc]
  have b : (arrG A J z * colC J)ᴴ * arrA A J z * (arrG A J z * colC J) = (arrY A J z)ᴴ := by
    rw [arrY, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hC',
      Matrix.mul_assoc _ (arrA A J z), ← Matrix.mul_assoc (arrA A J z), h2, Matrix.one_mul,
      Matrix.mul_assoc]
  have e : (2 * Complex.I)⁻¹ • (arrY A J z - (arrY A J z)ᴴ) =
      (arrG A J z * colC J)ᴴ * ((2 * Complex.I)⁻¹ • ((arrA A J z)ᴴ - arrA A J z)) *
        (arrG A J z * colC J) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, a, b]
  rw [e]
  exact (pair_psd_pencil hε h J hz).conjTranspose_mul_mul_same _

open scoped ComplexOrder in
/-- The principal blocks of the compression are passive. -/
private theorem pair_psd_blk {ε : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ} (h : HasHeight ε A)
    (J : Matrix V ι ℝ) {z : ι → ℂ} (hz : ∀ l, (z l).im ≤ 0) (S : Finset ι) :
    ((2 * Complex.I)⁻¹ •
      (blkOn (arrY A J z) S S - (blkOn (arrY A J z) S S)ᴴ)).PosSemidef := by
  have h1 := (pair_psd_Y hε h J hz).submatrix (Subtype.val : S → ι)
  unfold blkOn
  rw [Matrix.conjTranspose_submatrix]
  exact h1

/-- The compression is symmetric. -/
private theorem pair_Y_symm {ε : ℝ} {A : Matrix V V ℂ} (h : HasHeight ε A) (J : Matrix V ι ℝ)
    (z : ι → ℂ) : (arrY A J z)ᵀ = arrY A J z := by
  have hM : (arrA A J z)ᵀ = arrA A J z := by
    simp [arrA, Matrix.transpose_add, Matrix.transpose_mul, h.symm, Matrix.mul_assoc]
  simp [arrY, arrG, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hM, Matrix.mul_assoc]

/-! ### Determinants -/

/-- A change of the coefficients in one set gives the determinant of one block. -/
private theorem pair_det_blk (Y : Matrix ι ι ℂ) (S : Finset ι) {Δ : ι → ℂ}
    (hΔ : ∀ l ∉ S, Δ l = 0) :
    (1 + diagonal Δ * Y).det = (1 + diagonal (fun k : S => Δ k) * blkOn Y S S).det := by
  rw [Matrix.twoBlockTriangular_det (1 + diagonal Δ * Y) (fun l => l ∈ S)]
  · have h1 : (1 + diagonal Δ * Y).toSquareBlockProp (fun l => l ∉ S) = 1 := by
      ext k l
      rw [Matrix.toSquareBlockProp_def, Matrix.of_apply, Matrix.add_apply, Matrix.diagonal_mul,
        hΔ k k.prop, zero_mul, add_zero]
      rcases eq_or_ne k l with rfl | hkl
      · rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
      · rw [Matrix.one_apply_ne hkl, Matrix.one_apply_ne (Subtype.coe_injective.ne hkl)]
    have h2 : (1 + diagonal Δ * Y).toSquareBlockProp (fun l => l ∈ S) =
        1 + diagonal (fun k : {l // l ∈ S} => Δ k) *
          Y.submatrix Subtype.val Subtype.val := by
      ext k l
      rw [Matrix.toSquareBlockProp_def, Matrix.of_apply, Matrix.add_apply, Matrix.add_apply,
        Matrix.diagonal_mul, Matrix.diagonal_mul, Matrix.submatrix_apply]
      refine congrArg (· + _) ?_
      rcases eq_or_ne k l with rfl | hkl
      · rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
      · rw [Matrix.one_apply_ne hkl, Matrix.one_apply_ne (Subtype.coe_injective.ne hkl)]
    rw [h1, h2, Matrix.det_one, mul_one]
    unfold blkOn
    convert rfl
  · intro k hk l hl
    have hkl : k ≠ l := fun e => hk (e ▸ hl)
    simp [Matrix.diagonal_mul, hΔ k hk, hkl]

/-- The determinant after a change of the coefficients in one set. -/
private theorem pair_arrD_change {ε : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ} (h : HasHeight ε A)
    (J : Matrix V ι ℝ) {z z' : ι → ℂ} (hz : ∀ l, (z l).im ≤ 0) (hz' : ∀ l, (z' l).im ≤ 0)
    (S : Finset ι) (hS : ∀ l ∉ S, z' l = z l) :
    arrD A J z' = arrD A J z *
      (1 + diagonal (fun k : S => z' k - z k) * blkOn (arrY A J z) S S).det := by
  rw [(arr_update hε h J hz hz' 0).2.2, pair_det_blk (arrY A J z) S (Δ := z' - z)]
  · simp only [Pi.sub_apply]
  · intro l hl
    simp [hS l hl]

/-- The bordered determinant at two columns is the determinant times the entry. -/
private theorem pair_arrB (A : Matrix V V ℂ) (J : Matrix V ι ℝ) {z : ι → ℂ} (hz : arrD A J z ≠ 0)
    (i j : ι) : arrB A J z (fun x => (J x j : ℂ)) (fun x => J x i) =
      arrD A J z * arrY A J z i j := by
  rw [(arr_multiAffine A J _ _).2.2 z hz]
  refine congrArg (arrD A J z * ·) ?_
  simp only [arrV, arrY, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
    colC, Matrix.map_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring

omit [Fintype ι] in
/-- A multiaffine function stays multiaffine when each variable is either unused or is one
coefficient up to a constant. -/
private theorem pair_multiAffine_comp {κ : Type*} [DecidableEq κ] {F : (ι → ℂ) → ℂ}
    (hF : MultiAffine F) (g : (κ → ℂ) → ι → ℂ)
    (hg : ∀ (u : κ → ℂ) (k : κ), (∀ s, g (Function.update u k s) = g u) ∨
      ∃ (l : ι) (c : ℂ), ∀ s, g (Function.update u k s) = Function.update (g u) l (s - c)) :
    MultiAffine fun u => F (g u) := by
  intro u k s
  rcases hg u k with h | ⟨l, c, h⟩
  · simp only [h]
    ring
  · simp only [h]
    rw [hF (g u) l (s - c), hF (g u) l (0 - c), hF (g u) l (1 - c)]
    ring

omit [Fintype ι] in
/-- The substitution which freezes the pair and translates the other variables. -/
private theorem pair_coef_update (i j : ι) (x a : ℂ) (z : ι → ℂ) (k : ι) :
    (∀ s, (fun l => if l = i ∨ l = j then x else Function.update z k s l - a) =
        fun l => if l = i ∨ l = j then x else z l - a) ∨
      ∃ (m : ι) (c : ℂ), ∀ s, (fun l => if l = i ∨ l = j then x else Function.update z k s l - a) =
        Function.update (fun l => if l = i ∨ l = j then x else z l - a) m (s - c) := by
  by_cases hk : k = i ∨ k = j
  · refine Or.inl fun s => funext fun l => ?_
    by_cases hl : l = i ∨ l = j
    · simp only [hl, ite_true]
    · have hlk : l ≠ k := fun e => hl (e ▸ hk)
      simp only [hl, ite_false, Function.update_of_ne hlk]
  · refine Or.inr ⟨k, a, fun s => funext fun l => ?_⟩
    by_cases hlk : l = k
    · subst hlk
      simp only [hk, ite_false, Function.update_self]
    · simp only [Function.update_of_ne hlk]

/-! ### Continuity and the laws of the pins -/

omit [Fintype V] [DecidableEq V] in
/-- The pencil is continuous in the coefficients. -/
private theorem pair_continuous_arrA (A : Matrix V V ℂ) (J : Matrix V ι ℝ) :
    Continuous fun z : ι → ℂ => arrA A J z :=
  continuous_const.add
    ((continuous_const.matrix_mul continuous_id.matrix_diagonal).matrix_mul continuous_const)

/-- The determinant is continuous in the coefficients. -/
private theorem pair_continuous_arrD (A : Matrix V V ℂ) (J : Matrix V ι ℝ) :
    Continuous fun z : ι → ℂ => arrD A J z :=
  (pair_continuous_arrA A J).matrix_det

/-- The bordered determinant is continuous in the coefficients. -/
private theorem pair_continuous_arrB (A : Matrix V V ℂ) (J : Matrix V ι ℝ) (q : V → ℂ)
    (g : V → ℝ) : Continuous fun z : ι → ℂ => arrB A J z q g :=
  continuous_const.dotProduct
    ((pair_continuous_arrA A J).matrix_adjugate.matrix_mulVec continuous_const)

omit [Fintype ι] in
/-- The coefficients of the pair are passive. -/
private theorem pair_im {w β : ℝ} (hw : 0 ≤ w) (hβ : 0 ≤ β) (i j : ι) (t : ι → ℝ) (l : ι) :
    (pairZ w β i j t l).im ≤ 0 := by
  unfold pairZ
  split_ifs <;> simp [hw, hβ]

/-- The entry of the compression is continuous in the pins. -/
private theorem pair_continuous_entry {ε w β : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ}
    (h : HasHeight ε A) (J : Matrix V ι ℝ) (hw : 0 ≤ w) (hβ : 0 ≤ β) (i j : ι) :
    Continuous fun t : ι → ℝ => arrY A J (pairZ w β i j t) i j := by
  have hZ : Continuous fun t : ι → ℝ => pairZ w β i j t := by
    refine continuous_pi fun l => ?_
    unfold pairZ
    split_ifs
    exacts [continuous_const,
      (Complex.continuous_ofReal.comp (continuous_apply l)).sub continuous_const]
  have hD : ∀ t, arrD A J (pairZ w β i j t) ≠ 0 := fun t =>
    (arr_isUnit hε h J (pair_im hw hβ i j t)).1.ne_zero
  have e : (fun t => arrY A J (pairZ w β i j t) i j) = fun t =>
      arrB A J (pairZ w β i j t) (fun x => (J x j : ℂ)) (fun x => J x i) /
        arrD A J (pairZ w β i j t) := by
    funext t
    rw [pair_arrB A J (hD t), mul_div_cancel_left₀ _ (hD t)]
  rw [e]
  exact ((pair_continuous_arrB A J _ _).comp hZ).div ((pair_continuous_arrD A J).comp hZ) hD

omit [Fintype ι] [DecidableEq ι] in
/-- The laws of the pins of a box are probability measures. -/
private theorem pair_prob {w : ℝ} {a b : ι → ℝ} (h : PinBox w a b) (l : ι) :
    IsProbabilityMeasure (pinLaw (a l) (b l)) := by
  have hab : a l < b l := by
    have h1 := (h.left l).2
    have h2 := (h.right l).1
    have h3 := h.pos
    linarith
  constructor
  rw [pinLaw, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
    ENNReal.inv_mul_cancel (by simpa using hab) ENNReal.ofReal_ne_top]

omit [DecidableEq ι] in
/-- Almost every choice of the pins lies in the box. -/
private theorem pair_ae_box {w : ℝ} {a b : ι → ℝ} (h : PinBox w a b) :
    ∀ᵐ t ∂boxLaw a b, t ∈ Set.Icc a b := by
  have := pair_prob h
  have h1 : ∀ l, ∀ᵐ t ∂boxLaw a b, t l ∈ Set.Icc (a l) (b l) := fun l => by
    have h2 : ∀ᵐ x ∂pinLaw (a l) (b l), x ∈ Set.Icc (a l) (b l) :=
      Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
    exact (measurePreserving_eval (fun l => pinLaw (a l) (b l)) l).quasiMeasurePreserving.ae h2
  filter_upwards [ae_all_iff.2 h1] with t ht
  exact ⟨fun l => (ht l).1, fun l => (ht l).2⟩

/-- A multiaffine function which is not zero vanishes only on a null set of the box. -/
private theorem pair_ae_ne {w s : ℝ} {a b : ι → ℝ} (hB : PinBox w a b) (hs : 0 < s)
    (hs1 : s < 1) {Q : (ι → ℂ) → ℂ} (hQ : MultiAffine Q) (hQc : Continuous Q)
    (hQ0 : ∃ z, Q z ≠ 0) : ∀ᵐ t ∂boxLaw a b, Q (pinC t) ≠ 0 := by
  obtain ⟨z, hz⟩ := hQ0
  have h1 := inverse_moment hB hs hs1 hQ (z := z) (R := ‖z‖) (fun l => norm_le_pi_norm z l) hz
  have h2 : ∫⁻ t, ENNReal.ofReal ‖Q (pinC t)‖ ^ (-s) ∂boxLaw a b ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) h1
    rw [ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hz)]
    exact ENNReal.ofReal_ne_top
  have hc : Continuous fun t : ι → ℝ => Q (pinC t) :=
    hQc.comp (continuous_pi fun l => Complex.continuous_ofReal.comp (continuous_apply l))
  have hm : Measurable fun t : ι → ℝ => ENNReal.ofReal ‖Q (pinC t)‖ ^ (-s) :=
    (ENNReal.measurable_ofReal.comp hc.norm.measurable).pow_const _
  filter_upwards [ae_lt_top hm h2] with t ht h0
  rw [h0, norm_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (neg_neg_of_pos hs)] at ht
  exact lt_irrefl _ ht

/-! ### Real powers -/

/-- The cap and the quotient interpolate. -/
private theorem pair_min_le {H X s : ℝ} (hH : 0 < H) (hX : 0 < X) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    min H X ≤ H ^ (1 - s) * X ^ s := by
  have hm : 0 < min H X := lt_min hH hX
  calc min H X = min H X ^ (1 - s) * min H X ^ s := by
        rw [← Real.rpow_add hm, sub_add_cancel, Real.rpow_one]
    _ ≤ H ^ (1 - s) * X ^ s :=
        mul_le_mul (Real.rpow_le_rpow hm.le (min_le_left _ _) (sub_nonneg.2 hs1))
          (Real.rpow_le_rpow hm.le (min_le_right _ _) hs) (Real.rpow_nonneg hm.le _)
          (Real.rpow_nonneg hH.le _)

/-- A factor `ρ ≤ N` inside a negative power costs at most `N ^ s`. -/
private theorem pair_neg_rpow {ρ N s y : ℝ} (hy : 0 ≤ y) (hρ : 0 < ρ) (hρN : ρ ≤ N)
    (hs : 0 < s) :
    ENNReal.ofReal y ^ (-s) ≤ ENNReal.ofReal (N ^ s) * ENNReal.ofReal (ρ * y) ^ (-s) := by
  have hN : 0 < N := hρ.trans_le hρN
  rcases hy.eq_or_lt with rfl | hy
  · rw [mul_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (neg_neg_of_pos hs),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hN _)).ne']
  · rw [ENNReal.ofReal_rpow_of_pos hy, ENNReal.ofReal_rpow_of_pos (mul_pos hρ hy),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hN.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.mul_rpow hρ.le hy.le, ← mul_assoc]
    refine le_mul_of_one_le_left (Real.rpow_nonneg hy.le _) ?_
    rw [Real.rpow_neg hρ.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hρ _)]
    exact Real.rpow_le_rpow hρ.le hρN hs.le

/-! ### The estimates for one pair -/

/-- The displayed bound before (48.4) [eq:P62]: `(1 + ‖Y‖) |D₀| ≤ 7 β⁻¹ |D₋|`. -/
theorem pair_pointwise {ε w β : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ} (h : HasHeight ε A)
    (J : Matrix V ι ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1) (hβw : β ≤ w) (i j : ι) (t : ι → ℝ) :
    (1 + ‖arrY A J (pairZ w 0 i j t)‖) * ‖arrD A J (pairZ w 0 i j t)‖ ≤
      7 / β * ‖arrD A J (pairZ w β i j t)‖ := by
  have hw : 0 < w := hβ.trans_le hβw
  have hz0 : ∀ l, (pairZ w 0 i j t l).im ≤ 0 := pair_im hw.le le_rfl i j t
  have hzβ : ∀ l, (pairZ w β i j t l).im ≤ 0 := pair_im hw.le hβ.le i j t
  obtain ⟨P, hP⟩ : ∃ P : Finset ι, P = {i, j} := ⟨_, rfl⟩
  have hmem : ∀ l, l ∈ P ↔ l = i ∨ l = j := fun l => by simp [hP]
  have hdiss : ∀ l ∈ P, (pairZ w 0 i j t l).im ≤ -w := fun l hl => by
    simp [pairZ, (hmem l).1 hl]
  -- the determinant of the displaced pencil
  have hD := pair_arrD_change hε h J hz0 hzβ Pᶜ (fun l hl => by
    have hl' := (hmem l).1 (not_not.1 fun hn => hl (Finset.mem_compl.2 hn))
    simp [pairZ, hl'])
  have hT : 1 + diagonal (fun k : (Pᶜ : Finset ι) => pairZ w β i j t k - pairZ w 0 i j t k) *
      blkOn (arrY A J (pairZ w 0 i j t)) Pᶜ Pᶜ =
      1 - ((β : ℂ) * Complex.I) • blkOn (arrY A J (pairZ w 0 i j t)) Pᶜ Pᶜ := by
    have hd : (fun k : (Pᶜ : Finset ι) => pairZ w β i j t k - pairZ w 0 i j t k) =
        fun _ => -((β : ℂ) * Complex.I) := by
      funext k
      have hk : ¬((k : ι) = i ∨ (k : ι) = j) := fun hk =>
        (Finset.mem_compl.1 k.prop) ((hmem k).2 hk)
      simp only [pairZ, hk, ite_false, Complex.ofReal_zero, zero_mul, sub_zero]
      ring
    rw [hd, sub_eq_add_neg, ← neg_smul]
    refine congrArg (1 + ·) ?_
    ext k l
    simp [Matrix.diagonal_mul]
  rw [hT] at hD
  have hpass := det_passive (pair_psd_blk hε h J hz0 Pᶜ) hβ.le (δ := 0) (Δ := 0) (by simp)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ‖(1 - ((β : ℂ) * Complex.I) •
      blkOn (arrY A J (pairZ w 0 i j t)) Pᶜ Pᶜ).det‖ := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := hm ▸ hpass.1
  have hm2 : β * ‖blkOn (arrY A J (pairZ w 0 i j t)) Pᶜ Pᶜ‖ - 1 ≤ m := hm ▸ hpass.2.1
  -- the norm of the compression
  have hblocks := arr_blocks hε h J hz0 hw hdiss Pᶜ
  have hIP : ‖blkOn (arrY A J (pairZ w 0 i j t)) Pᶜ P‖ ≤
      ‖blkOn (arrY A J (pairZ w 0 i j t)) P Pᶜ‖ := by
    have e : blkOn (arrY A J (pairZ w 0 i j t)) Pᶜ P =
        (blkOn (arrY A J (pairZ w 0 i j t)) P Pᶜ)ᵀ := by
      unfold blkOn
      rw [Matrix.transpose_submatrix, pair_Y_symm h]
    rw [e]
    exact pair_norm_transpose _
  have h4 := pair_norm_four (arrY A J (pairZ w 0 i j t)) P
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = ‖blkOn (arrY A J (pairZ w 0 i j t)) Pᶜ Pᶜ‖ := ⟨_, rfl⟩
  rw [← hd] at h4 hm2 hblocks
  have hd0 : 0 ≤ d := hd ▸ norm_nonneg _
  have hw' : 0 ≤ w⁻¹ := inv_nonneg.2 hw.le
  have hcross : ‖blkOn (arrY A J (pairZ w 0 i j t)) P Pᶜ‖ ≤ (w⁻¹ + d) / 2 := by
    refine le_of_sq_le_sq (hblocks.2.trans ?_) (by linarith)
    nlinarith [sq_nonneg (w⁻¹ - d)]
  have hY : ‖arrY A J (pairZ w 0 i j t)‖ ≤ 2 * w⁻¹ + 2 * d := by
    linarith [hblocks.1]
  have hβw' : β * w⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hw]
    exact hβw
  have hfinal : 1 + ‖arrY A J (pairZ w 0 i j t)‖ ≤ 7 / β * m := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ]
    nlinarith [mul_le_mul_of_nonneg_right hY hβ.le]
  rw [hD, norm_mul, ← hm]
  calc (1 + ‖arrY A J (pairZ w 0 i j t)‖) * ‖arrD A J (pairZ w 0 i j t)‖
      ≤ 7 / β * m * ‖arrD A J (pairZ w 0 i j t)‖ :=
        mul_le_mul_of_nonneg_right hfinal (norm_nonneg _)
    _ = 7 / β * (‖arrD A J (pairZ w 0 i j t)‖ * m) := by ring

/-- (48.4) [eq:P62] with explicit constants, `b_* = w r²`. -/
theorem pair_shifted {ε w r s H : ℝ} {a b : ι → ℝ} (hε : 0 < ε) {A : Matrix V V ℂ}
    (h : HasHeight ε A) (J : Matrix V ι ℝ) (hB : PinBox w a b) (hw : w ≤ 1) (hr : 0 < r)
    (hr1 : r ≤ 1) (hs : 1 / 2 ≤ s) (hs1 : s < 1) (hH : 0 < H) {i j : ι} (hij : i ≠ j) :
    ∫⁻ t, pairQuot H (arrY A J (pairZ w 0 i j t)) i j ∂boxLaw a b ≤
      ENNReal.ofReal (H ^ (1 - s) * (7 / (w * r ^ 2)) ^ s *
          (1 + r + 48 * r ^ (1 - s) / (1 - s)) ^ Fintype.card ι) *
        ∫⁻ t, ENNReal.ofReal ‖arrY A J (pairZ w (w * r ^ 2) i j t) i j‖ ^ (-s) ∂boxLaw a b := by
  have hw0 : 0 < w := hB.pos
  have hs0 : 0 < s := lt_of_lt_of_le one_half_pos hs
  obtain ⟨β, hβdef⟩ : ∃ β, β = w * r ^ 2 := ⟨_, rfl⟩
  rw [← hβdef]
  have hβ : 0 < β := hβdef ▸ mul_pos hw0 (pow_pos hr 2)
  have hβw : β ≤ w := hβdef ▸ mul_le_of_le_one_right hw0.le (pow_le_one₀ hr.le hr1)
  have hβ1 : β ≤ 1 := hβw.trans hw
  have hK : 0 < 1 + r + 48 * r ^ (1 - s) / (1 - s) := by
    have h1 : 0 ≤ 48 * r ^ (1 - s) / (1 - s) :=
      div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hr.le _)) (sub_pos.2 hs1).le
    linarith
  obtain ⟨c, hc⟩ : ∃ c : (ι → ℂ) → ι → ℂ, c = fun z l =>
      if l = i ∨ l = j then -((w : ℂ) * Complex.I) else z l := ⟨_, rfl⟩
  have hc0 : ∀ t : ι → ℝ, c (pinC t) = pairZ w 0 i j t := fun t => by
    funext l
    simp [hc, pairZ, pinC]
  have hcβ : ∀ t : ι → ℝ, c (fun k => (t k : ℂ) - (β : ℂ) * Complex.I) = pairZ w β i j t :=
    fun t => by
      funext l
      simp [hc, pairZ]
  have hzβ : ∀ t l, (pairZ w β i j t l).im ≤ 0 := fun t => pair_im hw0.le hβ.le i j t
  have hDβ : ∀ t, arrD A J (pairZ w β i j t) ≠ 0 := fun t =>
    (arr_isUnit hε h J (hzβ t)).1.ne_zero
  have hcu : ∀ (x : ℂ) (z : ι → ℂ) (k : ι),
      (∀ s, c (fun l => Function.update z k s l - x) = c (fun l => z l - x)) ∨
        ∃ (m : ι) (y : ℂ), ∀ s, c (fun l => Function.update z k s l - x) =
          Function.update (c (fun l => z l - x)) m (s - y) := fun x z k => by
    simp only [hc]
    exact pair_coef_update i j _ x z k
  -- the two multiaffine functions
  obtain ⟨N, hN⟩ : ∃ N : (ι → ℂ) → ℂ, N = fun z =>
      arrD A J (c fun k => z k - (β : ℂ) * Complex.I) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : (ι → ℂ) → ℂ, Q = fun z =>
      arrB A J (c z) (fun x => (J x j : ℂ)) (fun x => J x i) := ⟨_, rfl⟩
  have hNm : MultiAffine N := by
    rw [hN]
    exact pair_multiAffine_comp (arr_multiAffine A J 0 0).1 _ (hcu _)
  have hQm : MultiAffine Q := by
    rw [hQ]
    refine pair_multiAffine_comp (arr_multiAffine A J _ _).2.1 _ fun z k => ?_
    simpa only [sub_zero] using hcu 0 z k
  have hQc : Continuous Q := by
    rw [hQ]
    refine (pair_continuous_arrB A J _ _).comp (continuous_pi fun l => ?_)
    simp only [hc]
    split_ifs
    exacts [continuous_const, continuous_apply l]
  have hQβ : ∀ t : ι → ℝ, Q (fun k => (t k : ℂ) - (β : ℂ) * Complex.I) =
      arrD A J (pairZ w β i j t) * arrY A J (pairZ w β i j t) i j := fun t => by
    simp only [hQ, hcβ]
    exact pair_arrB A J (hDβ t) i j
  have hNt : ∀ t : ι → ℝ, N (pinC t) = arrD A J (pairZ w β i j t) := fun t => by
    simp only [hN, pinC, hcβ]
  by_cases hQ0 : ∃ z, Q z ≠ 0
  swap
  · have h0 : ∀ t : ι → ℝ, arrY A J (pairZ w β i j t) i j = 0 := fun t => by
      have h1 : Q (fun k => (t k : ℂ) - (β : ℂ) * Complex.I) = 0 := by
        by_contra h2
        exact hQ0 ⟨_, h2⟩
      rw [hQβ] at h1
      exact (mul_eq_zero.1 h1).resolve_left (hDβ t)
    have := pair_prob hB
    have hprob : IsProbabilityMeasure (boxLaw a b) := by
      unfold boxLaw
      infer_instance
    have h1 : ∫⁻ t, ENNReal.ofReal ‖arrY A J (pairZ w β i j t) i j‖ ^ (-s) ∂boxLaw a b = ∞ := by
      simp only [h0, norm_zero, ENNReal.ofReal_zero,
        ENNReal.zero_rpow_of_neg (neg_neg_of_pos hs0), lintegral_const, measure_univ, mul_one]
    have h2 : 0 < H ^ (1 - s) * (7 / β) ^ s *
        (1 + r + 48 * r ^ (1 - s) / (1 - s)) ^ Fintype.card ι :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos hH _)
        (Real.rpow_pos_of_pos (div_pos (by norm_num) hβ) _)) (pow_pos hK _)
    rw [h1, ENNReal.mul_top (ENNReal.ofReal_pos.2 h2).ne']
    exact le_top
  have hratio := ratio_shift hB hr hr1 hs hs1 hNm hQm hQ0
  rw [← hβdef] at hratio
  have hC : 0 ≤ H ^ (1 - s) * (7 / β) ^ s :=
    mul_nonneg (Real.rpow_nonneg hH.le _) (Real.rpow_nonneg (div_nonneg (by norm_num) hβ.le) _)
  have hpt : ∀ᵐ t ∂boxLaw a b, pairQuot H (arrY A J (pairZ w 0 i j t)) i j ≤
      ENNReal.ofReal (H ^ (1 - s) * (7 / β) ^ s) *
        ENNReal.ofReal ((‖N (pinC t)‖ / ‖Q (pinC t)‖) ^ s) := by
    filter_upwards [pair_ae_ne hB hs0 hs1 hQm hQc hQ0] with t ht
    have hD0 : arrD A J (pairZ w 0 i j t) ≠ 0 :=
      (arr_isUnit hε h J (pair_im hw0.le le_rfl i j t)).1.ne_zero
    have hQt : Q (pinC t) =
        arrD A J (pairZ w 0 i j t) * arrY A J (pairZ w 0 i j t) i j := by
      simp only [hQ, hc0]
      exact pair_arrB A J hD0 i j
    have hy : 0 < ‖arrY A J (pairZ w 0 i j t) i j‖ := by
      refine norm_pos_iff.2 fun h0 => ht ?_
      rw [hQt, h0, mul_zero]
    have hd : 0 < ‖arrD A J (pairZ w 0 i j t)‖ := norm_pos_iff.2 hD0
    have hX : 0 < (1 + ‖arrY A J (pairZ w 0 i j t)‖) / ‖arrY A J (pairZ w 0 i j t) i j‖ :=
      div_pos (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)) hy
    have hXle : (1 + ‖arrY A J (pairZ w 0 i j t)‖) / ‖arrY A J (pairZ w 0 i j t) i j‖ ≤
        7 / β * (‖N (pinC t)‖ / ‖Q (pinC t)‖) := by
      have h1 := pair_pointwise hε h J hβ hβ1 hβw i j t
      rw [hNt, hQt, norm_mul, ← mul_div_assoc, div_le_div_iff₀ hy (mul_pos hd hy)]
      calc (1 + ‖arrY A J (pairZ w 0 i j t)‖) *
            (‖arrD A J (pairZ w 0 i j t)‖ * ‖arrY A J (pairZ w 0 i j t) i j‖)
          = (1 + ‖arrY A J (pairZ w 0 i j t)‖) * ‖arrD A J (pairZ w 0 i j t)‖ *
              ‖arrY A J (pairZ w 0 i j t) i j‖ := by ring
        _ ≤ 7 / β * ‖arrD A J (pairZ w β i j t)‖ * ‖arrY A J (pairZ w 0 i j t) i j‖ :=
          mul_le_mul_of_nonneg_right h1 hy.le
    rw [pairQuot, ← ENNReal.ofReal_div_of_pos hy, ← ENNReal.ofReal_min, ← ENNReal.ofReal_mul hC]
    refine ENNReal.ofReal_le_ofReal ((pair_min_le hH hX hs0.le hs1.le).trans ?_)
    rw [mul_assoc, ← Real.mul_rpow (div_nonneg (by norm_num) hβ.le)
      (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hX.le hXle hs0.le)
      (Real.rpow_nonneg hH.le _)
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hC, mul_assoc]
  refine mul_le_mul_right (hratio.trans (mul_le_mul_right (lintegral_mono fun t => ?_) _)) _
  have hd : 0 < ‖arrD A J (pairZ w β i j t)‖ := norm_pos_iff.2 (hDβ t)
  rw [hNt, hQβ, norm_mul, div_mul_cancel_left₀ hd.ne']
  rcases (norm_nonneg (arrY A J (pairZ w β i j t) i j)).eq_or_lt with h0 | h0
  · rw [← h0, _root_.inv_zero, Real.zero_rpow hs0.ne', ENNReal.ofReal_zero]
    exact zero_le
  · rw [ENNReal.ofReal_rpow_of_pos h0, Real.inv_rpow h0.le, Real.rpow_neg h0.le]

/-- The inverse moment in (48.4) [eq:P62] under an entry test: at every real base the further
damping `-i R₀` at the pins of a fixed set `K` gives an entry of modulus at least `c`. -/
theorem pair_sparse {ε w β s R₀ c : ℝ} {a b : ι → ℝ} (hε : 0 < ε) {A : Matrix V V ℂ}
    (h : HasHeight ε A) (J : Matrix V ι ℝ) (hB : PinBox w a b) (hβ : 0 < β) (hβw : β ≤ w)
    (hs : 0 < s) (hs1 : s < 1) (hR : 0 ≤ R₀) (hc : 0 < c) {i j : ι} (hij : i ≠ j) {K : Finset ι}
    (hiK : i ∉ K) (hjK : j ∉ K)
    (htest : ∀ t ∈ Set.Icc a b, c ≤ ‖arrY A J (fun l => pairZ w β i j t l -
      if l ∈ K then (R₀ : ℂ) * Complex.I else 0) i j‖) :
    ∫⁻ t, ENNReal.ofReal ‖arrY A J (pairZ w β i j t) i j‖ ^ (-s) ∂boxLaw a b ≤
      ENNReal.ofReal (((1 + 4 * w / β) ^ s * (8 * (3 + R₀ / w) / (1 - s))) ^ K.card *
        c ^ (-s)) := by
  have hw : 0 < w := hB.pos
  have := pair_prob hB
  have hKP : ∀ k ∈ K, ¬(k = i ∨ k = j) := fun k hk => by
    rintro (rfl | rfl)
    exacts [hiK hk, hjK hk]
  obtain ⟨M, hM⟩ : ∃ M, M = 1 + 4 * w / β := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = 8 * (3 + R₀ / w) / (1 - s) := ⟨_, rfl⟩
  rw [← hM, ← hE]
  have hM0 : 0 < M := hM ▸ add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (mul_nonneg (by norm_num) hw.le) hβ.le)
  have hRw : 0 ≤ R₀ / w := div_nonneg hR hw.le
  have h1s : 0 < 1 - s := sub_pos.2 hs1
  have hE0 : 0 ≤ E := hE ▸ div_nonneg (by linarith) h1s.le
  -- split the pins into those of the set and the others
  obtain ⟨f, hf⟩ : ∃ f : (ι → ℝ) → ℝ≥0∞, f = fun t =>
      ENNReal.ofReal ‖arrY A J (pairZ w β i j t) i j‖ ^ (-s) := ⟨_, rfl⟩
  have hfm : Measurable f := by
    rw [hf]
    exact (ENNReal.measurable_ofReal.comp
      (pair_continuous_entry hε h J hw.le hβ.le i j).norm.measurable).pow_const _
  have hgoal : ∫⁻ t, ENNReal.ofReal ‖arrY A J (pairZ w β i j t) i j‖ ^ (-s) ∂boxLaw a b =
      ∫⁻ t, f t ∂Measure.pi (fun l => pinLaw (a l) (b l)) := by
    rw [hf]
    rfl
  rw [hgoal]
  have hmp := (measurePreserving_piEquivPiSubtypeProd (fun l => pinLaw (a l) (b l))
    (fun l => l ∈ K)).symm _
  rw [← hmp.lintegral_comp hfm]
  refine (lintegral_prod_symm' _ (hfm.comp (MeasurableEquiv.measurable _))).trans_le ?_
  have hBc : PinBox w (fun l : {l // l ∉ K} => a l) (fun l => b l) :=
    ⟨hw, fun l => hB.left l, fun l => hB.right l⟩
  have hBK : PinBox w (fun k : K => a k) (fun k => b k) :=
    ⟨hw, fun k => hB.left k, fun k => hB.right k⟩
  refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal ((M ^ s * E) ^ K.card * c ^ (-s)))
    ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  have haec : ∀ᵐ y ∂Measure.pi (fun l : {l // l ∉ K} => pinLaw (a l) (b l)),
      y ∈ Set.Icc (fun l : {l // l ∉ K} => a l) (fun l => b l) := by
    have h1 := pair_ae_box hBc
    unfold boxLaw at h1
    convert h1
  filter_upwards [haec] with y hy
  obtain ⟨T, hT⟩ : ∃ T : (K → ℝ) → ι → ℝ, T = fun x =>
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun l => l ∈ K)).symm (x, y) :=
    ⟨_, rfl⟩
  have hTv : ∀ (x : K → ℝ) (l : ι),
      T x l = if hl : l ∈ K then x ⟨l, hl⟩ else y ⟨l, hl⟩ := fun x l => by
    rw [hT]
    rfl
  have hinner : ∫⁻ x, f (T x) ∂boxLaw (fun k : K => a k) (fun k => b k) ≤
      ENNReal.ofReal ((M ^ s * E) ^ K.card * c ^ (-s)) := by
    -- the coefficients as a function of the pins of the set
    obtain ⟨ζ, hζ⟩ : ∃ ζ : (K → ℂ) → ι → ℂ, ζ = fun u l =>
        if l = i ∨ l = j then -((w : ℂ) * Complex.I)
        else (if hl : l ∈ K then u ⟨l, hl⟩ else (y ⟨l, hl⟩ : ℂ)) - (β : ℂ) * Complex.I :=
      ⟨_, rfl⟩
    have hζx : ∀ x : K → ℝ, ζ (pinC x) = pairZ w β i j (T x) := fun x => by
      funext l
      simp only [hζ, pairZ, pinC, hTv]
      split_ifs <;> rfl
    have hζP : ∀ (u : K → ℂ) (l : ι), l = i ∨ l = j → ζ u l = -((w : ℂ) * Complex.I) :=
      fun u l hl => by simp only [hζ, hl, ite_true]
    have hζK : ∀ (u : K → ℂ) (l : ι) (hl : l ∈ K), ζ u l = u ⟨l, hl⟩ - (β : ℂ) * Complex.I :=
      fun u l hl => by simp only [hζ, hKP l hl, ite_false, hl, dite_true]
    have hζc : ∀ (u u' : K → ℂ) (l : ι), l ∉ K → ζ u l = ζ u' l := fun u u' l hl => by
      simp only [hζ, hl, dite_false]
    have hζ0x : ζ 0 = pairZ w β i j (T 0) := by
      have h0 : pinC (0 : K → ℝ) = 0 := by
        funext k
        simp [pinC]
      rw [← hζx, h0]
    have hz0 : ∀ l, (ζ 0 l).im ≤ 0 := fun l => by
      rw [hζ0x]
      exact pair_im hw.le hβ.le i j _ l
    have hzx : ∀ (x : K → ℝ) (l : ι), (ζ (pinC x) l).im ≤ 0 := fun x l => by
      rw [hζx]
      exact pair_im hw.le hβ.le i j _ l
    obtain ⟨z1, hz1⟩ : ∃ z1 : K → ℂ, z1 = fun _ => -((R₀ : ℂ) * Complex.I) := ⟨_, rfl⟩
    have hz1i : ∀ l, (ζ z1 l).im ≤ 0 := fun l => by
      by_cases hl : l ∈ K
      · rw [hζK z1 l hl, hz1]
        simp only [Complex.sub_im, Complex.neg_im, Complex.mul_I_im, Complex.ofReal_re]
        linarith
      · rw [hζc z1 0 l hl]
        exact hz0 l
    have hD0 : arrD A J (ζ 0) ≠ 0 := (arr_isUnit hε h J hz0).1.ne_zero
    have hD1 : arrD A J (ζ z1) ≠ 0 := (arr_isUnit hε h J hz1i).1.ne_zero
    have hDx : ∀ x : K → ℝ, arrD A J (ζ (pinC x)) ≠ 0 := fun x =>
      (arr_isUnit hε h J (hzx x)).1.ne_zero
    have hd0 : 0 < ‖arrD A J (ζ 0)‖ := norm_pos_iff.2 hD0
    -- the normalized bordered determinant
    obtain ⟨Q, hQ⟩ : ∃ Q : (K → ℂ) → ℂ, Q = fun u =>
        arrB A J (ζ u) (fun x => (J x j : ℂ)) (fun x => J x i) / arrD A J (ζ 0) := ⟨_, rfl⟩
    have hQm : MultiAffine Q := by
      have h1 : MultiAffine fun u : K → ℂ =>
          arrB A J (ζ u) (fun x => (J x j : ℂ)) (fun x => J x i) := by
        refine pair_multiAffine_comp (arr_multiAffine A J _ _).2.1 ζ fun u k => Or.inr ?_
        refine ⟨k, (β : ℂ) * Complex.I, fun t => funext fun l => ?_⟩
        by_cases hlk : l = k
        · subst hlk
          rw [Function.update_self, hζK _ _ k.prop, Subtype.coe_eta, Function.update_self]
        · rw [Function.update_of_ne hlk]
          by_cases hl : l ∈ K
          · have hne : (⟨l, hl⟩ : K) ≠ k := fun e => hlk (congrArg Subtype.val e)
            rw [hζK _ _ hl, hζK _ _ hl, Function.update_of_ne hne]
          · exact hζc _ _ _ hl
      intro u k t
      have h2 := h1 u k t
      simp only at h2
      simp only [hQ]
      rw [h2]
      ring
    have hQv : ∀ u : K → ℂ, arrD A J (ζ u) ≠ 0 →
        ‖Q u‖ = ‖arrD A J (ζ u)‖ / ‖arrD A J (ζ 0)‖ * ‖arrY A J (ζ u) i j‖ := fun u hu => by
      simp only [hQ]
      rw [pair_arrB A J hu, norm_div, norm_mul, div_mul_eq_mul_div]
    -- the lower bound at the test point
    have ht0 : T 0 ∈ Set.Icc a b := by
      have h0 : ∀ l, a l ≤ T 0 l ∧ T 0 l ≤ b l := fun l => by
        rw [hTv]
        split_ifs with hl
        · have h1 := (hB.left l).2
          have h2 := (hB.right l).1
          simp only [Pi.zero_apply]
          constructor <;> linarith
        · exact ⟨hy.1 ⟨l, hl⟩, hy.2 ⟨l, hl⟩⟩
      exact ⟨fun l => (h0 l).1, fun l => (h0 l).2⟩
    have htest1 : c ≤ ‖arrY A J (ζ z1) i j‖ := by
      have e : (fun l => pairZ w β i j (T 0) l -
          if l ∈ K then (R₀ : ℂ) * Complex.I else 0) = ζ z1 := by
        funext l
        rw [← hζ0x]
        by_cases hl : l ∈ K
        · rw [ite_eq_left hl, hζK _ _ hl, hζK _ _ hl, hz1]
          simp only [Pi.zero_apply]
          ring
        · rw [ite_eq_right hl, sub_zero]
          exact hζc _ _ _ hl
      rw [← e]
      exact htest _ ht0
    have hdamp : ‖arrD A J (ζ 0)‖ ≤ ‖arrD A J (ζ z1)‖ := by
      have h1 := arr_det_damp hε h J hz0 (c := fun l => if l ∈ K then R₀ else 0)
        (fun l => by split_ifs <;> simp [hR])
      have e : (fun l => ζ 0 l - ((if l ∈ K then R₀ else 0 : ℝ) : ℂ) * Complex.I) = ζ z1 := by
        funext l
        by_cases hl : l ∈ K
        · rw [ite_eq_left hl, hζK _ _ hl, hζK _ _ hl, hz1]
          simp only [Pi.zero_apply]
          ring
        · rw [ite_eq_right hl, Complex.ofReal_zero, zero_mul, sub_zero]
          exact hζc _ _ _ hl
      rwa [e] at h1
    have hQz : c ≤ ‖Q z1‖ := by
      rw [hQv z1 hD1]
      exact htest1.trans (le_mul_of_one_le_left (norm_nonneg _) ((one_le_div hd0).2 hdamp))
    -- the upper bound of the determinant on the box
    have hup : ∀ x ∈ Set.Icc (fun k : K => a k) (fun k => b k),
        ‖arrD A J (ζ (pinC x))‖ / ‖arrD A J (ζ 0)‖ ≤ M ^ K.card := by
      intro x hx
      have h1 := pair_arrD_change hε h J hz0 (hzx x) K (fun l hl => hζc _ _ _ hl)
      have hΔ : ∀ k : K, ‖ζ (pinC x) k - ζ 0 k‖ ≤ 2 * w := fun k => by
        rw [hζK _ _ k.prop, hζK _ _ k.prop, sub_sub_sub_cancel_right]
        simp only [Pi.zero_apply, sub_zero, pinC, Complex.norm_real, Real.norm_eq_abs,
          Subtype.coe_eta]
        refine abs_le.2 ⟨?_, ?_⟩
        · exact (hB.left k).1.trans (hx.1 k)
        · exact (hx.2 k).trans (hB.right k).2
      have h2 := (det_passive (pair_psd_blk hε h J hz0 K) (a := 0) le_rfl hΔ).2.2
      have h3 : ‖blkOn (arrY A J (ζ 0)) K K‖ ≤ β⁻¹ := by
        refine (arr_blocks hε h J hz0 hβ (P := K) (fun l hl => ?_) K).1
        rw [hζK _ _ hl]
        simp
      have h4 : 1 + 2 * w * ‖blkOn (arrY A J (ζ 0)) K K‖ ≤ M := by
        have h5 : 2 * w * β⁻¹ ≤ 4 * w / β := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hβ.le)
        rw [hM]
        exact add_le_add le_rfl
          ((mul_le_mul_of_nonneg_left h3 (mul_nonneg zero_le_two hw.le)).trans h5)
      rw [h1, norm_mul, mul_div_cancel_left₀ _ hd0.ne']
      refine h2.trans ?_
      rw [Fintype.card_coe]
      exact pow_le_pow_left₀ (add_nonneg zero_le_one
        (mul_nonneg (mul_nonneg zero_le_two hw.le) (norm_nonneg _))) h4 _
    -- the inverse moment on the pins of the set
    have hpt : ∀ᵐ x ∂boxLaw (fun k : K => a k) (fun k => b k),
        f (T x) ≤ ENNReal.ofReal ((M ^ K.card) ^ s) * ENNReal.ofReal ‖Q (pinC x)‖ ^ (-s) := by
      filter_upwards [pair_ae_box hBK] with x hx
      simp only [hf]
      rw [← hζx, hQv _ (hDx x)]
      exact pair_neg_rpow (norm_nonneg _) (div_pos (norm_pos_iff.2 (hDx x)) hd0) (hup x hx) hs
    have hmom := inverse_moment hBK hs hs1 hQm (z := z1) (R := R₀)
      (fun k => by simp [hz1, abs_of_nonneg hR])
      (norm_pos_iff.1 (hc.trans_le hQz))
    rw [Fintype.card_coe] at hmom
    have hlow : ENNReal.ofReal ‖Q z1‖ ^ (-s) ≤ ENNReal.ofReal (c ^ (-s)) := by
      rw [← ENNReal.ofReal_rpow_of_pos hc, ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hQz) hs.le)
    have hEle : (8 * (1 + R₀ / w) / (1 - s)) ^ K.card ≤ E ^ K.card := by
      refine pow_le_pow_left₀ (div_nonneg (by linarith) h1s.le) ?_ _
      rw [hE]
      exact div_le_div_of_nonneg_right (by linarith) h1s.le
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (hmom.trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hEle) hlow)) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg hE0 _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (pow_nonneg hM0.le _) _), ← mul_assoc,
      mul_pow, Real.rpow_pow_comm hM0.le]
  unfold boxLaw at hinner
  rw [hT] at hinner
  convert hinner using 4
  rfl

/-- (48.3) [eq:P61] with explicit constants, under the entry test of `pair_sparse` at the
displacement `b_* = w r²`. -/
theorem pair_moment {ε w r s H R₀ c : ℝ} {a b : ι → ℝ} (hε : 0 < ε) {A : Matrix V V ℂ}
    (h : HasHeight ε A) (J : Matrix V ι ℝ) (hB : PinBox w a b) (hw : w ≤ 1) (hr : 0 < r)
    (hr1 : r ≤ 1) (hs : 1 / 2 ≤ s) (hs1 : s < 1) (hH : 0 < H) (hR : 0 ≤ R₀) (hc : 0 < c)
    {i j : ι} (hij : i ≠ j) {K : Finset ι} (hiK : i ∉ K) (hjK : j ∉ K)
    (htest : ∀ t ∈ Set.Icc a b, c ≤ ‖arrY A J (fun l => pairZ w (w * r ^ 2) i j t l -
      if l ∈ K then (R₀ : ℂ) * Complex.I else 0) i j‖) :
    ∫⁻ t, pairQuot H (arrY A J (pairZ w 0 i j t)) i j ∂boxLaw a b ≤
      ENNReal.ofReal (H ^ (1 - s) * (7 / (w * r ^ 2)) ^ s *
        (1 + r + 48 * r ^ (1 - s) / (1 - s)) ^ Fintype.card ι *
        (((1 + 4 / r ^ 2) ^ s * (8 * (3 + R₀ / w) / (1 - s))) ^ K.card * c ^ (-s))) := by
  have hw0 : 0 < w := hB.pos
  have hs0 : 0 < s := lt_of_lt_of_le one_half_pos hs
  have hβ : 0 < w * r ^ 2 := mul_pos hw0 (pow_pos hr 2)
  have hβw : w * r ^ 2 ≤ w := mul_le_of_le_one_right hw0.le (pow_le_one₀ hr.le hr1)
  have h1 := pair_shifted hε h J hB hw hr hr1 hs hs1 hH hij
  have h2 := pair_sparse hε h J hB hβ hβw hs0 hs1 hR hc hij hiK hjK htest
  have e : 1 + 4 * w / (w * r ^ 2) = 1 + 4 / r ^ 2 := by
    rw [mul_comm 4 w, mul_div_mul_left _ _ hw0.ne']
  rw [e] at h2
  have hK : 0 ≤ 1 + r + 48 * r ^ (1 - s) / (1 - s) := by
    have h3 : 0 ≤ 48 * r ^ (1 - s) / (1 - s) :=
      div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hr.le _)) (sub_pos.2 hs1).le
    linarith
  have hC : 0 ≤ H ^ (1 - s) * (7 / (w * r ^ 2)) ^ s *
      (1 + r + 48 * r ^ (1 - s) / (1 - s)) ^ Fintype.card ι :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hH.le _)
      (Real.rpow_nonneg (div_nonneg (by norm_num) hβ.le) _)) (pow_nonneg hK _)
  refine h1.trans ((mul_le_mul_right h2 _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul hC]

end AndersonEdge.Pins
