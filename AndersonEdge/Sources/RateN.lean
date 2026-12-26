module

public import AndersonEdge.Sources.Commute
public import AndersonEdge.Leg.Noise
public import AndersonEdge.Leg.Rates

/-!
# The drift and the bracket of the second powers

(16.3) [eq:F60], first two lines, §16.2 [sub:sources-2]: `N_j = ‖R₀∂^jGξ‖₂²` with errors relative
to the second powers themselves, and the form with the provisional ceilings.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-! ### Elementary inequalities -/

/-- `‖v‖₂² ≥ 0`. -/
private theorem rateN_l2sq_nonneg (v : Site l → ℂ) : 0 ≤ l2sq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Cauchy–Schwarz for two families on the sites. -/
private theorem rateN_cs (p q : Site l → Site l → ℝ) :
    ∑ i, ∑ x, p i x * q i x ≤
      Real.sqrt (∑ i, ∑ x, p i x ^ 2) * Real.sqrt (∑ i, ∑ x, q i x ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun a : Site l × Site l => p a.1 a.2)
    (fun a => q a.1 a.2)
  simpa only [Fintype.sum_prod_type] using h

/-- Young's inequality for the square of a sum. -/
private theorem rateN_young (u v : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖u + v‖ ^ 2 ≤ (1 + t) * ‖u‖ ^ 2 + (1 + t⁻¹) * ‖v‖ ^ 2 := by
  have h1 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  have h3 : 0 ≤ t⁻¹ * (t * ‖u‖ - ‖v‖) ^ 2 := mul_nonneg (inv_nonneg.2 ht.le) (sq_nonneg _)
  have h4 : t⁻¹ * (t * ‖u‖ - ‖v‖) ^ 2 =
      t * ‖u‖ ^ 2 - 2 * ‖u‖ * ‖v‖ + t⁻¹ * ‖v‖ ^ 2 := by
    field_simp
    ring
  nlinarith

/-- The square of a sum of functions on the sites. -/
private theorem rateN_l2sq_sum (s : Finset ℕ) (f : ℕ → Site l → ℂ) :
    l2sq (∑ a ∈ s, f a) ≤ s.card * ∑ a ∈ s, l2sq (f a) := by
  unfold l2sq
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_apply]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq

/-- `‖c v‖₂² = |c|² ‖v‖₂²`. -/
private theorem rateN_l2sq_smul (c : ℂ) (v : Site l → ℂ) : l2sq (c • v) = ‖c‖ ^ 2 * l2sq v := by
  unfold l2sq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

/-- `γ ≤ √γ` for `0 < γ ≤ 1`. -/
private theorem rateN_le_sqrt {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : γ ≤ Real.sqrt γ :=
  (Real.le_sqrt h0 h0).2 (by nlinarith)

/-- `‖rg‖² = r²‖g‖²` for real `r`. -/
private theorem rateN_norm_mul (r : ℝ) (g : ℂ) : ‖(r : ℂ) * g‖ ^ 2 = r ^ 2 * ‖g‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- `Re((rg)‾(rw)) = r² Re(g‾w)` for real `r`. -/
private theorem rateN_re_mul (r : ℝ) (g w : ℂ) :
    (star ((r : ℂ) * g) * ((r : ℂ) * w)).re = r ^ 2 * (star g * w).re := by
  have e : star ((r : ℂ) * g) * ((r : ℂ) * w) = ((r ^ 2 : ℝ) : ℂ) * (star g * w) := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  rw [e, Complex.re_ofReal_mul]

/-- `(M diag f) z = M(fz)`. -/
private theorem rateN_mulVec_diag (M : Matrix (Site l) (Site l) ℂ) (f z : Site l → ℂ) :
    (M * diagonal f) *ᵥ z = M *ᵥ fun x => f x * z x := by
  rw [← mulVec_mulVec]
  refine congrArg (M *ᵥ ·) (funext fun x => ?_)
  rw [mulVec_diagonal]

/-! ### Ward's identity and the matrices `C_a` at one state -/

/-- At a state of the domain `G` is symmetric, `G − G* = 2iβG*yG = 2iβGyG*` and `Im G_xx = y_x`. -/
private theorem rateN_ward {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) {d : RespData l}
    (hd : d = stateData' H0 E γ (Z, s)) :
    d.Gᵀ = d.G ∧
      d.G - d.Gᴴ = (2 * Complex.I * d.β) • (d.Gᴴ * diagonal (fun x => (d.y x : ℂ)) * d.G) ∧
      d.G - d.Gᴴ = (2 * Complex.I * d.β) • (d.G * diagonal (fun x => (d.y x : ℂ)) * d.Gᴴ) ∧
      (∀ x, (d.G x x).im = d.y x) ∧ (∀ x, 0 < d.y x) ∧ 0 < d.m ∧ 0 < d.β := by
  obtain ⟨hHerm, hreal, hm, hβ, hroot, hG⟩ := commOps_root hH hγ hp
  rw [← hd] at hm hβ hroot hG
  obtain ⟨hU, hν, hpos⟩ := hroot
  set P := fieldPencil (respHam' H0 Z) E d.β d.ν with hP
  have hPG : P * d.G = 1 := by rw [hG]; exact Matrix.mul_nonsing_inv P hU
  have hGP : d.G * P = 1 := by rw [hG]; exact Matrix.nonsing_inv_mul P hU
  have hGPh : d.Gᴴ * Pᴴ = 1 := by rw [← conjTranspose_mul, hPG, conjTranspose_one]
  have hPGh : Pᴴ * d.Gᴴ = 1 := by rw [← conjTranspose_mul, hGP, conjTranspose_one]
  have hsym : (respHam' H0 Z)ᵀ = respHam' H0 Z := by
    ext a b
    rw [transpose_apply, ← hHerm.apply a b, Complex.star_def,
      Complex.conj_eq_iff_im.2 (hreal b a)]
  have hPt : Pᵀ = P := by
    rw [hP]
    unfold fieldPencil
    rw [transpose_sub, transpose_sub, transpose_smul, transpose_smul, transpose_one,
      diagonal_transpose, hsym]
  have hPP : Pᴴ - P = (2 * Complex.I * d.β) • diagonal (fun x => (d.y x : ℂ)) := by
    rw [hP]
    unfold fieldPencil
    rw [conjTranspose_sub, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul,
      conjTranspose_one, diagonal_conjTranspose, hHerm.eq, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_ofReal]
    ext a b
    by_cases h : a = b
    · subst h
      have e : (starRingEnd ℂ) (d.ν a) = d.ν a - (2 * (d.ν a).im : ℝ) * Complex.I := by
        rw [← Complex.sub_conj]
        ring
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply_eq,
        Pi.star_apply, Complex.star_def, RespData.y, e]
      push_cast
      ring
    · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply_ne _ h,
        one_apply_ne h]
      ring
  have hW1 : d.G - d.Gᴴ = (2 * Complex.I * d.β) •
      (d.Gᴴ * diagonal (fun x => (d.y x : ℂ)) * d.G) := by
    have e : d.Gᴴ * (Pᴴ - P) * d.G = d.G - d.Gᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hGPh, Matrix.one_mul, Matrix.mul_assoc, hPG,
        Matrix.mul_one]
    rw [← e, hPP, Matrix.mul_smul, Matrix.smul_mul]
  have hW2 : d.G - d.Gᴴ = (2 * Complex.I * d.β) •
      (d.G * diagonal (fun x => (d.y x : ℂ)) * d.Gᴴ) := by
    have e : d.G * (Pᴴ - P) * d.Gᴴ = d.G - d.Gᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hPGh, Matrix.mul_one, hGP,
        Matrix.one_mul]
    rw [← e, hPP, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨?_, hW1, hW2, fun x => ?_, hpos, hm, hβ⟩
  · rw [hG, transpose_nonsing_inv, hPt]
  · rw [hG, ← hν x]
    simp only [RespData.y]

/-- `R₀ = diag √(βy)` is Hermitian. -/
private theorem rateN_Rmat_herm (d : RespData l) : (Rmat d)ᴴ = Rmat d := by
  unfold Rmat
  rw [diagonal_conjTranspose]
  exact congrArg diagonal (funext fun a => Complex.conj_ofReal _)

/-- `R₀² = β diag y`. -/
private theorem rateN_Rmat_sq (d : RespData l) (hβ : 0 ≤ d.β) (hy : ∀ x, 0 ≤ d.y x) :
    Rmat d * Rmat d = (d.β : ℂ) • diagonal (fun x => (d.y x : ℂ)) := by
  unfold Rmat
  rw [diagonal_mul_diagonal, ← diagonal_smul]
  refine congrArg diagonal (funext fun x => ?_)
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg hβ (hy x)), Pi.smul_apply,
    smul_eq_mul, Complex.ofReal_mul]

/-- `C = R₀GR₀`. -/
private theorem rateN_C (d : RespData l) (hβ : 0 ≤ d.β) : d.C = Rmat d * d.G * Rmat d := by
  ext a b
  simp only [Rmat, RespData.C, of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [Real.sqrt_mul hβ, Real.sqrt_mul hβ]
  have h : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
  rw [← h]
  push_cast
  ring

/-- The output of order `0` is `R₀Gξ`, or `R₀G*ξ` in the reverse orientation. -/
private theorem rateN_out_zero (d : RespData l) (φ : Site l → ℝ) (rev : Bool) (ξ : Site l → ℂ) :
    srcOut d φ 0 rev ξ = (Rmat d * (if rev then d.Gᴴ else d.G)) *ᵥ ξ := by
  unfold srcOut srcDer derIter
  rw [Function.iterate_zero_apply]

/-- Ward's identity for the outputs of order `0`: in both orientations `C′* z₀ = (Z⁺ − Z⁻)/(2i)`,
where `C′ = C` or `C*` and `Z^±` are the outputs in the two orientations. -/
private theorem rateN_ward_C {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) {d : RespData l}
    (hd : d = stateData' H0 E γ (Z, s)) (φ : Site l → ℝ) (rev : Bool) (ξ : Site l → ℂ) :
    (if rev then d.C else d.Cᴴ) *ᵥ srcOut d φ 0 rev ξ =
      (2 * Complex.I)⁻¹ • (srcOut d φ 0 false ξ - srcOut d φ 0 true ξ) := by
  obtain ⟨-, hW1, hW2, -, hy, -, hβ⟩ := rateN_ward hH hγ hp hd
  have hRR := rateN_Rmat_sq d hβ.le fun x => (hy x).le
  have h2 : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have key : ∀ A B : Matrix (Site l) (Site l) ℂ,
      d.G - d.Gᴴ = (2 * Complex.I * d.β) • (A * diagonal (fun x => (d.y x : ℂ)) * B) →
      (Rmat d * A * Rmat d) * (Rmat d * B) =
        (2 * Complex.I)⁻¹ • (Rmat d * d.G - Rmat d * d.Gᴴ) := by
    intro A B h
    have e1 : (Rmat d * A * Rmat d) * (Rmat d * B) =
        (d.β : ℂ) • (Rmat d * (A * diagonal (fun x => (d.y x : ℂ)) * B)) := by
      have : (Rmat d * A * Rmat d) * (Rmat d * B) = Rmat d * (A * (Rmat d * Rmat d) * B) := by
        simp only [Matrix.mul_assoc]
      rw [this, hRR, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
    rw [e1, ← Matrix.mul_sub, h, Matrix.mul_smul, smul_smul]
    refine congrArg (· • (Rmat d * (A * diagonal (fun x => (d.y x : ℂ)) * B))) ?_
    rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
  have hCh : d.Cᴴ = Rmat d * d.Gᴴ * Rmat d := by
    rw [rateN_C d hβ.le, conjTranspose_mul, conjTranspose_mul, rateN_Rmat_herm, Matrix.mul_assoc]
  rw [rateN_out_zero, rateN_out_zero, rateN_out_zero]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← sub_mulVec, ← smul_mulVec]
  cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [mulVec_mulVec, hCh, key _ _ hW1]
  · simp only [↓reduceIte]
    rw [mulVec_mulVec, rateN_C d hβ.le, key _ _ hW2]

/-- `(∂^aC′)_xy = (w_x − w_y)^a C′_xy` with `C′ = C` or `C*`. -/
private theorem rateN_cOp_apply (d : RespData l) (φ : Site l → ℝ) (a : ℕ) (rev : Bool)
    (x y : Site l) :
    cOp d φ a rev x y = ((lipW d φ x - lipW d φ y : ℝ) : ℂ) ^ a *
      (if rev then d.Cᴴ else d.C) x y := by
  unfold cOp
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    simp only [commW, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, ih]
    push_cast
    ring

/-- `|C′_xy| = |C_yx|` for a symmetric `G`. -/
private theorem rateN_norm_symm (d : RespData l) (hG : d.Gᵀ = d.G) (rev : Bool) (x y : Site l) :
    ‖(if rev then d.Cᴴ else d.C) x y‖ = ‖d.C y x‖ := by
  have hC : d.C x y = d.C y x := by
    have h : d.G y x = d.G x y := congrFun (congrFun hG x) y
    simp only [RespData.C, of_apply, h]
    ring
  cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte, hC]
  · simp only [↓reduceIte, conjTranspose_apply, norm_star]

/-- `(∂^aC′)* = (−1)^a ∂^aC″`, `C″` in the opposite orientation. -/
private theorem rateN_cOp_adj (d : RespData l) (φ : Site l → ℝ) (a : ℕ) (rev : Bool) :
    (cOp d φ a rev)ᴴ = (-1 : ℂ) ^ a • cOp d φ a (!rev) := by
  ext x y
  rw [conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, rateN_cOp_apply, rateN_cOp_apply]
  have h : star ((if rev then d.Cᴴ else d.C) y x) = (if !rev then d.Cᴴ else d.C) x y := by
    cases rev
    · simp [conjTranspose_apply]
    · simp [conjTranspose_apply]
  have e : ((lipW d φ y - lipW d φ x : ℝ) : ℂ) =
      -1 * ((lipW d φ x - lipW d φ y : ℝ) : ℂ) := by
    push_cast
    ring
  rw [star_mul', h, star_pow, Complex.star_def, Complex.conj_ofReal, e, mul_pow]
  ring

/-! ### The columns of `C_aZ` -/

/-- `‖M Z(i) z‖₂² = (∑_x |M_xi|²/(𝔪c_i)) |z_i|²` for the noise direction `Z(i)`. -/
private theorem rateN_dir (d : RespData l) (M : Matrix (Site l) (Site l) ℂ) (i : Site l)
    (hc : 0 ≤ d.m * d.mass i) (z : Site l → ℂ) :
    l2sq ((M * diagonal (d.Zdir i)) *ᵥ z) =
      (∑ x, ‖M x i‖ ^ 2 / (d.m * d.mass i)) * ‖z i‖ ^ 2 := by
  have h : ∀ x, ((M * diagonal (d.Zdir i)) *ᵥ z) x = M x i * (d.Zdir i i * z i) := by
    intro x
    rw [rateN_mulVec_diag, mulVec, dotProduct, Finset.sum_eq_single i]
    · intro y _ hy
      simp [RespData.Zdir, hy]
    · simp
  have hZ : ‖d.Zdir i i‖ ^ 2 = 1 / (d.m * d.mass i) := by
    simp only [RespData.Zdir, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
      one_pow, Real.sq_sqrt hc]
  unfold l2sq
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [h, norm_mul, norm_mul, mul_pow, mul_pow, hZ]
  ring

/-- `∑_x |C_ix|²/(𝔪c_i) = 1`, Ward's identity. -/
private theorem rateN_column_one {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) {d : RespData l}
    (hd : d = stateData' H0 E γ (Z, s)) (i : Site l) :
    ∑ x, ‖d.C i x‖ ^ 2 / (d.m * d.mass i) = 1 := by
  obtain ⟨-, -, hW, him, hy, hm, hβ⟩ := rateN_ward hH hγ hp hd
  have h1 : d.β * ∑ x, d.y x * ‖d.G i x‖ ^ 2 = d.y i := by
    have h := congrFun (congrFun hW i) i
    rw [Matrix.sub_apply, conjTranspose_apply, Matrix.smul_apply, Matrix.mul_apply] at h
    simp only [Matrix.mul_diagonal, conjTranspose_apply, smul_eq_mul] at h
    have e : ∑ x, d.G i x * (d.y x : ℂ) * star (d.G i x) =
        ((∑ x, d.y x * ‖d.G i x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', Complex.star_def]
      ring
    rw [e, Complex.star_def, Complex.sub_conj, him] at h
    have e1 : 2 * Complex.I * (d.β : ℂ) * ((∑ x, d.y x * ‖d.G i x‖ ^ 2 : ℝ) : ℂ) =
        ((2 * (d.β * ∑ x, d.y x * ‖d.G i x‖ ^ 2) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.ofReal_mul, Complex.ofReal_mul]
      push_cast
      ring
    rw [e1] at h
    have h' := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h)
    linarith
  have h2 : ∀ x, ‖d.C i x‖ ^ 2 / (d.m * d.mass i) = d.β * (d.y x * ‖d.G i x‖ ^ 2) / d.y i := by
    intro x
    have hmc : d.m * d.mass i = d.β * d.y i ^ 2 := by
      unfold RespData.mass RespData.h
      field_simp
    have hC : ‖d.C i x‖ ^ 2 = d.β ^ 2 * d.y i * d.y x * ‖d.G i x‖ ^ 2 := by
      simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
        sq_abs, Real.sq_sqrt (hy i).le, Real.sq_sqrt (hy x).le]
      ring
    have := (hy i).ne'
    have := hβ.ne'
    rw [hC, hmc]
    field_simp
  rw [Finset.sum_congr rfl fun x _ => h2 x, ← Finset.sum_div, ← Finset.mul_sum, h1,
    div_self (hy i).ne']

/-- `∑_x |(∂^aC′)_xi|²/(𝔪c_i) = ∑_x (w_x − w_i)^{2a} |C_ix|²/(𝔪c_i)`. -/
private theorem rateN_column (d : RespData l) (hG : d.Gᵀ = d.G) (φ : Site l → ℝ) (a : ℕ)
    (rev : Bool) (i : Site l) :
    ∑ x, ‖cOp d φ a rev x i‖ ^ 2 / (d.m * d.mass i) =
      ∑ x, (lipW d φ x - lipW d φ i) ^ (2 * a) * (‖d.C i x‖ ^ 2 / (d.m * d.mass i)) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [rateN_cOp_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    ← pow_mul, mul_comm a 2, (even_two_mul a).pow_abs, rateN_norm_symm d hG rev x i,
    mul_div_assoc]

/-- The column weights are at most `I_{2a}`. -/
private theorem rateN_column_le (d : RespData l) (hmass : ∀ x, 0 < d.mass x) (hm : 0 < d.m)
    {φ : Site l → ℝ} (hφ : IsLip φ) (a : ℕ) (i : Site l) :
    ∑ x, (lipW d φ x - lipW d φ i) ^ (2 * a) * (‖d.C i x‖ ^ 2 / (d.m * d.mass i)) ≤
      d.I (2 * a) := by
  unfold RespData.I
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) (le_ciSup (Finite.bddAbove_range
    (fun a' => ∑ b, d.mass b * (1 + d.rho a' b) ^ (2 * a) * d.D a' b)) i)
  have hD : d.mass x * d.D i x = ‖d.C i x‖ ^ 2 / (d.m * d.mass i) := by
    have := (hmass x).ne'
    have := (hmass i).ne'
    have := hm.ne'
    unfold RespData.D
    field_simp
  have hD0 : 0 ≤ d.D i x :=
    div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hm.le (hmass i).le) (hmass x).le)
  have hw : |lipW d φ x - lipW d φ i| ≤ d.rho i x := by
    unfold lipW RespData.rho
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm (torusDist i x : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rw [abs_sub_comm]
    exact hφ i x
  have hpow : (lipW d φ x - lipW d φ i) ^ (2 * a) ≤ (1 + d.rho i x) ^ (2 * a) := by
    rw [← (even_two_mul a).pow_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hw.trans (le_add_of_nonneg_left zero_le_one)) _
  rw [← hD]
  calc (lipW d φ x - lipW d φ i) ^ (2 * a) * (d.mass x * d.D i x)
      ≤ (1 + d.rho i x) ^ (2 * a) * (d.mass x * d.D i x) :=
        mul_le_mul_of_nonneg_right hpow (mul_nonneg (hmass x).le hD0)
    _ = d.mass x * (1 + d.rho i x) ^ (2 * a) * d.D i x := by ring

/-- The columns of `Z` with `C_0 = C′` are orthonormal: the bare square of order `0`. -/
private theorem rateN_zero {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) {d : RespData l}
    (hd : d = stateData' H0 E γ (Z, s)) (φ : Site l → ℝ) (rev : Bool) (z : Site l → ℂ) :
    ∑ i, l2sq ((cOp d φ 0 rev * diagonal (d.Zdir i)) *ᵥ z) = l2sq z := by
  obtain ⟨hGs, -, -, -, hy, hm, hβ⟩ := rateN_ward hH hγ hp hd
  have hmass : ∀ x, 0 < d.mass x := fun x => mul_pos (div_pos hβ hm) (pow_pos (hy x) 2)
  have h : ∀ i, l2sq ((cOp d φ 0 rev * diagonal (d.Zdir i)) *ᵥ z) = ‖z i‖ ^ 2 := by
    intro i
    rw [rateN_dir d _ i (mul_pos hm (hmass i)).le, rateN_column d hGs]
    simp only [Nat.mul_zero, pow_zero, one_mul]
    rw [rateN_column_one hH hγ hp hd i, one_mul]
  rw [Finset.sum_congr rfl fun i _ => h i]
  rfl

/-- The bare square of §16.2 [sub:sources-2]: `E‖C_a[Z]z‖₂² ≤ I_{2a}‖z‖₂²` for the white noise `Z`
of the potential, with constant one for `a = 0`. -/
theorem noise_bare {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) {d : RespData l}
    (hd : d = stateData' H0 E γ (Z, s)) {φ : Site l → ℝ} (hφ : IsLip φ) (a : ℕ)
    (rev : Bool) (z : Site l → ℂ) :
    ∑ i, l2sq ((cOp d φ a rev * diagonal (d.Zdir i)) *ᵥ z) ≤
      (if a = 0 then 1 else d.I (2 * a)) * l2sq z := by
  obtain ⟨hGs, -, -, -, hy, hm, hβ⟩ := rateN_ward hH hγ hp hd
  have hh : 0 < d.h := div_pos hβ hm
  have hmass : ∀ x, 0 < d.mass x := fun x => mul_pos hh (pow_pos (hy x) 2)
  split_ifs with ha
  · subst ha
    rw [rateN_zero hH hγ hp hd, one_mul]
  · have hcol : ∀ i, l2sq ((cOp d φ a rev * diagonal (d.Zdir i)) *ᵥ z) ≤
        d.I (2 * a) * ‖z i‖ ^ 2 := by
      intro i
      rw [rateN_dir d _ i (mul_pos hm (hmass i)).le, rateN_column d hGs]
      exact mul_le_mul_of_nonneg_right (rateN_column_le d hmass hm hφ a i) (sq_nonneg _)
    refine (Finset.sum_le_sum fun i _ => hcol i).trans_eq ?_
    rw [← Finset.mul_sum]
    rfl

/-! ### The noise and the drift along the states -/

/-- `𝔪 = 1/γ` at every state. -/
private theorem rateN_state_m (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) : (stateData' H0 E γ p).m = 1 / γ := by
  simp only [stateData']

/-- `∂^jG′ = 𝔪∂^jG` for `G′ = 𝔪G`, either orientation. -/
private theorem rateN_gj (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool) :
    gj d (lipW d φ) j rev = (d.m : ℂ) • srcDer d φ j rev := by
  have h : (if rev then (gPr d)ᴴ else gPr d) = (d.m : ℂ) • (if rev then d.Gᴴ else d.G) := by
    cases rev
    · simp [gPr]
    · simp [gPr, conjTranspose_smul]
  unfold gj srcDer derIter
  rw [h]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    unfold commW der diagR
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- The noise coefficients and the generator of a constant multiple. -/
private theorem rateN_const_mul {γ : ℝ} (hγ : 0 < γ) (c : ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    (∀ i, noiseCoef γ (fun p' => c * F p') p i = c * noiseCoef γ F p i) ∧
      gen γ (fun p' => c * F p') p = c * gen γ F p := by
  have h := gen_prod_rule hγ (contDiffAt_const (c := c)) hF
  have h0 : ∀ i, noiseCoef γ (fun _ : (Site l → ℝ) × ℝ => c) p i = 0 := fun i => by
    simp [noiseCoef]
  have h1 : gen γ (fun _ : (Site l → ℝ) × ℝ => c) p = 0 := by
    simp [gen, iteratedFDeriv_const_of_ne two_ne_zero]
  refine ⟨fun i => by rw [h.1 i, h0 i, zero_mul, zero_add], ?_⟩
  rw [h.2, h1]
  simp [h0]

/-- The noise and the drift of (16.2) [eq:F59] for the entries of `∂^jG′ξ′` with `G′ = 𝔪G` and
`ξ′ = √γ ξ`, multiplied by `√(hy)`. -/
private theorem rateN_entry {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) {d : RespData l}
    (hd : d = stateData' H0 E γ (Z, s)) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (ξ : Site l → ℂ) (x : Site l) :
    (Real.sqrt (d.h * d.y x) : ℂ) *
        gEnt H0 E γ φ j rev (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • ξ) x (Z, s) =
          srcOut d φ j rev ξ x ∧
    (∀ i, (Real.sqrt (d.h * d.y x) : ℂ) *
        noiseCoef γ (gEnt H0 E γ φ j rev (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • ξ) x) (Z, s) i =
          -(∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
            ((cOp d φ a rev * diagonal (srcXi d rev i)) *ᵥ srcOut d φ (j - a) rev ξ)) x) ∧
    (Real.sqrt (d.h * d.y x) : ℂ) *
        gen γ (gEnt H0 E γ φ j rev (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • ξ) x) (Z, s) =
          -((j : ℂ) / 2) * srcOut d φ j rev ξ x + srcDrift d φ j rev ξ x := by
  obtain ⟨-, -, -, -, hy, hm, hβ⟩ := rateN_ward hH hγ hp hd
  have hmγ : d.m = 1 / γ := by rw [hd]; exact rateN_state_m H0 E γ (Z, s)
  have hh : 0 < d.h := div_pos hβ hm
  set r := Real.sqrt (1 / γ) with hr
  have hr0 : (r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (one_div_pos.2 hγ)).ne'
  have hr2 : ((1 / γ : ℝ) : ℂ) = (r : ℂ) * (r : ℂ) := by
    rw [← Complex.ofReal_mul, hr, Real.mul_self_sqrt (one_div_pos.2 hγ).le]
  have hfun : gEnt H0 E γ φ j rev ((r : ℂ)⁻¹ • ξ) x =
      fun p => (r : ℂ) * (srcDer (stateData' H0 E γ p) φ j rev *ᵥ ξ) x := by
    funext p
    unfold gEnt
    rw [rateN_gj, rateN_state_m, smul_mulVec, mulVec_smul, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, hr2, mul_inv_cancel_right₀ hr0]
  have hF : ContDiffAt ℝ 2 (fun p => (srcDer (stateData' H0 E γ p) φ j rev *ᵥ ξ) x) (Z, s) := by
    have h := (contDiffAt_const (c := (r : ℂ)⁻¹)).mul
      (sgen_gEnt_smooth hH hγ hp φ j rev ((r : ℂ)⁻¹ • ξ) x)
    rw [hfun] at h
    simpa only [inv_mul_cancel_left₀ hr0] using h
  have hs : Real.sqrt (d.h * d.y x) * r = Real.sqrt (d.β * d.y x) := by
    have e : d.h * d.y x * (1 / γ) = d.β * d.y x := by
      have := hγ.ne'
      unfold RespData.h
      rw [hmγ]
      field_simp
    rw [hr, ← Real.sqrt_mul (mul_nonneg hh.le (hy x).le), e]
  have hsC : (Real.sqrt (d.h * d.y x) : ℂ) * (r : ℂ) = (Real.sqrt (d.β * d.y x) : ℂ) := by
    rw [← Complex.ofReal_mul, hs]
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [hfun]
    dsimp only
    rw [← mul_assoc, hsC, ← hd]
    unfold srcOut Rmat
    rw [← mulVec_mulVec, mulVec_diagonal]
  · rw [hfun, (rateN_const_mul hγ _ hF).1 i, ← mul_assoc, hsC, hd]
    exact srcOut_noise hH hγ hp φ j rev ξ x i
  · rw [hfun, (rateN_const_mul hγ _ hF).2, ← mul_assoc, hsC, hd]
    exact srcOut_drift hH hγ hp φ j rev ξ x

/-- The generator and the bracket rate of `N_j` in terms of `Z_j`, the drift sum and the noise
`n_i` of `Z_j`, §16.2 [sub:sources-2]. -/
private theorem rateN_formula {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) {d : RespData l}
    (hd : d = stateData' H0 E γ (Z, s)) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (ξ : Site l → ℂ) (n : Site l → Site l → ℂ)
    (hn : ∀ i, n i = -(∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
      ((cOp d φ a rev * diagonal (srcXi d rev i)) *ᵥ srcOut d φ (j - a) rev ξ))) :
    genAt H0 E γ (fun d' => outN d' φ j rev ξ) Z s =
        ∑ x, ((-1 - (j : ℝ) + (d.v x).im) * ‖srcOut d φ j rev ξ x‖ ^ 2 +
          2 * (star (srcOut d φ j rev ξ x) * srcDrift d φ j rev ξ x).re +
          (∑ i, ‖n i x‖ ^ 2) +
          2 * ∑ i, (d.u i x).im * (star (srcOut d φ j rev ξ x) * n i x).re) ∧
      bracketAt H0 E γ (fun d' => outN d' φ j rev ξ) Z s =
        ∑ i, (∑ x, ((d.u i x).im * ‖srcOut d φ j rev ξ x‖ ^ 2 +
          2 * (star (srcOut d φ j rev ξ x) * n i x).re)) ^ 2 := by
  obtain ⟨-, -, -, -, hy, hm, hβ⟩ := rateN_ward hH hγ hp hd
  have hh : 0 < d.h := div_pos hβ hm
  set ξ' := (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹) • ξ with hξ'
  have hf : fOf H0 E γ (fun d' => outN d' φ j rev ξ) =
      fOf H0 E γ (fun d' => sqSum (zj d' (lipW d' φ) j rev ξ')) := by
    funext t Y
    have h := (srcOut_dictionary (stateData' H0 E γ (Y, t))
      (by rw [rateN_state_m]; exact one_div_pos.2 hγ) φ j rev ξ ξ).1
    rw [rateN_state_m, ← hξ'] at h
    simp only [fOf, outN, sqSum, l2sq, h]
  have hg : genAt H0 E γ (fun d' => outN d' φ j rev ξ) Z s =
      genAt H0 E γ (fun d' => sqSum (zj d' (lipW d' φ) j rev ξ')) Z s := by
    unfold genAt
    rw [hf]
  have hb : bracketAt H0 E γ (fun d' => outN d' φ j rev ξ) Z s =
      bracketAt H0 E γ (fun d' => sqSum (zj d' (lipW d' φ) j rev ξ')) Z s := by
    unfold bracketAt
    rw [hf]
  obtain ⟨h1, h2⟩ := srcN_genAt H0 E γ Z s hH hγ hp φ j rev ξ'
  rw [hg, hb, h1, h2, ← hd]
  have hentry := fun x => rateN_entry hH hγ hp hd φ j rev ξ x
  have hr2 : ∀ x, Real.sqrt (d.h * d.y x) ^ 2 = d.h * d.y x := fun x =>
    Real.sq_sqrt (mul_pos hh (hy x)).le
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    obtain ⟨e1, e2, e3⟩ := hentry x
    rw [← hξ'] at e1 e2 e3
    have e2' : ∀ i, (Real.sqrt (d.h * d.y x) : ℂ) *
        noiseCoef γ (gEnt H0 E γ φ j rev ξ' x) (Z, s) i = n i x := fun i => by
      rw [e2 i, hn i]
      rfl
    have eD : srcDrift d φ j rev ξ x = (Real.sqrt (d.h * d.y x) : ℂ) *
        gen γ (gEnt H0 E γ φ j rev ξ' x) (Z, s) +
          (j : ℂ) / 2 * ((Real.sqrt (d.h * d.y x) : ℂ) *
            gEnt H0 E γ φ j rev ξ' x (Z, s)) := by
      rw [e3, e1]
      ring
    have hj : ∀ g : ℂ, (star ((Real.sqrt (d.h * d.y x) : ℂ) * g) *
        ((j : ℂ) / 2 * ((Real.sqrt (d.h * d.y x) : ℂ) * g))).re =
          (j : ℝ) / 2 * (Real.sqrt (d.h * d.y x) ^ 2 * ‖g‖ ^ 2) := by
      intro g
      have e : star ((Real.sqrt (d.h * d.y x) : ℂ) * g) *
          ((j : ℂ) / 2 * ((Real.sqrt (d.h * d.y x) : ℂ) * g)) =
          (((j : ℝ) / 2 * (Real.sqrt (d.h * d.y x) ^ 2 * ‖g‖ ^ 2) : ℝ) : ℂ) := by
        rw [star_mul', Complex.star_def, Complex.conj_ofReal]
        push_cast
        rw [← Complex.conj_mul']
        ring
      rw [e, Complex.ofReal_re]
    simp only [eD, ← e1, ← e2', mul_add, Complex.add_re, rateN_norm_mul, rateN_re_mul, hj]
    have s1 : ∑ i, Real.sqrt (d.h * d.y x) ^ 2 *
          ‖noiseCoef γ (gEnt H0 E γ φ j rev ξ' x) (Z, s) i‖ ^ 2 =
        Real.sqrt (d.h * d.y x) ^ 2 *
          ∑ i, ‖noiseCoef γ (gEnt H0 E γ φ j rev ξ' x) (Z, s) i‖ ^ 2 := by
      rw [Finset.mul_sum]
    have s2 : ∑ i, (d.u i x).im * (Real.sqrt (d.h * d.y x) ^ 2 *
          (star (gEnt H0 E γ φ j rev ξ' x (Z, s)) *
            noiseCoef γ (gEnt H0 E γ φ j rev ξ' x) (Z, s) i).re) =
        Real.sqrt (d.h * d.y x) ^ 2 * ∑ i, (d.u i x).im *
          (star (gEnt H0 E γ φ j rev ξ' x (Z, s)) *
            noiseCoef γ (gEnt H0 E γ φ j rev ξ' x) (Z, s) i).re := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [s1, s2, hr2]
    ring
  · refine Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    obtain ⟨e1, e2, -⟩ := hentry x
    rw [← hξ'] at e1 e2
    have e2' : (Real.sqrt (d.h * d.y x) : ℂ) *
        noiseCoef γ (gEnt H0 E γ φ j rev ξ' x) (Z, s) i = n i x := by
      rw [e2 i, hn i]
      rfl
    rw [← e1, ← e2', rateN_norm_mul, rateN_re_mul, hr2]
    ring

/-! ### The response fields at a node -/

/-- At a state with the hypotheses of §16: `|Im v| ≤ C/√u`, `∑_i |u_i|² ≤ C/u`, the covariance of
`ξ` of (14.3) [eq:F22], and `ξ = Z − u`. The constants depend on the guard only. -/
private theorem rateN_state (gp : GuardPar) (hq : 0 ≤ gp.q ∧ gp.q < 1) :
    ∃ Cv Ku Kc : ℝ, 0 ≤ Cv ∧ 0 ≤ Ku ∧ 0 ≤ Kc ∧ ∀ (l : ℕ) [NeZero l] (sc : Schedule)
      (KV KJ : ℝ) (ν : ℕ) (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ)
      (G : Spatial.CellGrid l), SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ d : RespData l,
      d = stateData' H0 E γ (Z, s) →
      (∀ x, |(d.v x).im| ≤ Cv * Real.sqrt γ) ∧ (∀ x, ∑ i, ‖d.u i x‖ ^ 2 ≤ Ku * γ) ∧
      (∀ h : Site l → ℂ, ∑ j, ‖∑ a, (d.mass a : ℂ) * h a * d.ξ j a‖ ^ 2 ≤
        Kc * γ * ∑ a, d.mass a * ‖h a‖ ^ 2) ∧
      ∀ i, d.ξ i = d.Zdir i - d.u i := by
  obtain ⟨Cr, hCr, hrat⟩ := rates_logy gp.q (max gp.J 1) (max |gp.Ac| 1) gp.KV gp.K40 hq
    (le_max_right _ _) (le_max_right _ _)
  have h1q : 0 < 1 - gp.q := by linarith [hq.2]
  have hJ : 0 < max gp.J 1 := lt_max_of_lt_right one_pos
  set Ku := max gp.J 1 / (1 - gp.q) ^ 2 with hKu
  have hKu0 : 0 ≤ Ku := by positivity
  refine ⟨Cr + Ku / 2, Ku, 2 / (1 - gp.q) ^ 2, by positivity, hKu0, by positivity, ?_⟩
  intro l _ sc KV KJ ν H0 E γ s Z G hN d hd
  have hγ := hN.width.1
  obtain ⟨hHerm, hreal, hm, hβ, hroot, hG⟩ := commOps_root hN.sym hγ hN.dom
  rw [← hd] at hm hβ hroot hG
  have hmγ : d.m = 1 / γ := by rw [hd]; exact rateN_state_m H0 E γ (Z, s)
  have hg : RespGuard d gp.q gp.J gp.Ac gp.KV gp.K40 40 := by rw [hd]; exact hN.guard
  have hmass : ∀ a, 0 ≤ d.mass a := fun a => mul_nonneg (div_pos hβ hm).le (sq_nonneg _)
  have hg' : RespGuard d gp.q (max gp.J 1) (max |gp.Ac| 1) gp.KV gp.K40 40 := by
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hg
    refine ⟨g1, g2.trans (le_max_left _ _), fun x => (g3 x).trans ?_, g4, g5, g6⟩
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
      mul_nonneg (Real.rpow_nonneg (hmass a) _) (Real.rpow_nonneg (norm_nonneg _) _)) _)
    rw [← sq_abs gp.Ac]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
  have hcov := noise_covariance (H := respHam' H0 Z) ⟨hHerm, hreal⟩ d hm hβ hroot hG hq hg.1
    hg'.2.1
  obtain ⟨-, -, -, -, -, -, -, -, hdet, -⟩ :=
    resp_markov hHerm hreal d hm hβ hroot hG hq hg.1
  have hu : ∀ x, ∑ i, ‖d.u i x‖ ^ 2 ≤ Ku * γ := fun x => by
    refine (hcov.2 x).trans_eq ?_
    rw [hmγ, hKu, div_div_eq_mul_div, div_one]
  refine ⟨fun x => ?_, hu, fun h => ?_, (drift_matrix d hdet).1⟩
  · have h1 := (hrat l H0 E γ (Z, s) hN.sym hγ hN.width.2 hN.dom (by rw [← hd]; exact hg') x).2
    rw [(logY_response' hN.sym hγ hN.dom x x).2.1, ← hd, Complex.norm_real,
      Real.norm_eq_abs] at h1
    have h2 : ∑ i, (d.u i x).im ^ 2 ≤ Ku * γ := by
      refine (Finset.sum_le_sum fun i _ => ?_).trans (hu x)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
    have h3 : 0 ≤ ∑ i, (d.u i x).im ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h4 := mul_le_mul_of_nonneg_left (rateN_le_sqrt hγ.le hN.width.2) hKu0
    have h5 := abs_le.1 h1
    have h6 : 0 ≤ Ku * Real.sqrt γ := mul_nonneg hKu0 (Real.sqrt_nonneg _)
    have h7 : 0 ≤ Cr * Real.sqrt γ := mul_nonneg hCr.le (Real.sqrt_nonneg _)
    rw [abs_le]
    constructor <;> nlinarith [h5.1, h5.2]
  · refine (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
      ((hcov.1 h).trans_eq ?_)
    rw [hmγ, div_div_eq_mul_div, div_one]

/-! ### The error terms of the drift -/

/-- The drift of `N_j` is `−(1+c)‖Z‖₂² + ∑_i‖b_i‖₂²` up to the terms with `Im v`, the drift sum,
the response part `e_i` of the noise and the cross term. -/
private theorem rateN_error (Z D : Site l → ℂ) (b e u : Site l → Site l → ℂ) (v : Site l → ℝ)
    (V U c : ℝ) (hv : ∀ x, |v x| ≤ V) (hu : ∀ x, ∑ i, ‖u i x‖ ^ 2 ≤ U) :
    |(∑ x, ((-1 - c + v x) * ‖Z x‖ ^ 2 + 2 * (star (Z x) * D x).re +
          (∑ i, ‖-b i x + e i x‖ ^ 2) +
          2 * ∑ i, (u i x).im * (star (Z x) * (-b i x + e i x)).re)) -
        ((-1 - c) * l2sq Z + ∑ i, l2sq (b i))| ≤
      V * l2sq Z + 2 * (Real.sqrt (l2sq Z) * Real.sqrt (l2sq D)) +
        (2 * (Real.sqrt (∑ i, l2sq (b i)) * Real.sqrt (∑ i, l2sq (e i))) + ∑ i, l2sq (e i)) +
        2 * (Real.sqrt (U * l2sq Z) * Real.sqrt (∑ i, l2sq (fun x => -b i x + e i x))) := by
  set n : Site l → Site l → ℂ := fun i x => -b i x + e i x with hn
  have hsplit : (∑ x, ((-1 - c + v x) * ‖Z x‖ ^ 2 + 2 * (star (Z x) * D x).re +
          (∑ i, ‖n i x‖ ^ 2) + 2 * ∑ i, (u i x).im * (star (Z x) * n i x).re)) -
        ((-1 - c) * l2sq Z + ∑ i, l2sq (b i)) =
      (∑ x, v x * ‖Z x‖ ^ 2) + (2 * ∑ x, (star (Z x) * D x).re) +
        ((∑ i, l2sq (n i)) - ∑ i, l2sq (b i)) +
        2 * ∑ x, ∑ i, (u i x).im * (star (Z x) * n i x).re := by
    have hc : ∑ x, ∑ i, ‖n i x‖ ^ 2 = ∑ i, l2sq (n i) := Finset.sum_comm
    have h1 : ∑ x, (-1 - c + v x) * ‖Z x‖ ^ 2 = (-1 - c) * l2sq Z + ∑ x, v x * ‖Z x‖ ^ 2 := by
      unfold l2sq
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, h1,
      ← Finset.mul_sum, ← Finset.mul_sum, hc]
    ring
  have hZ : 0 ≤ l2sq Z := rateN_l2sq_nonneg Z
  have T1 : |∑ x, v x * ‖Z x‖ ^ 2| ≤ V * l2sq Z := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold l2sq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖Z x‖)]
    exact mul_le_mul_of_nonneg_right (hv x) (sq_nonneg _)
  have T2 : |∑ x, (star (Z x) * D x).re| ≤ Real.sqrt (l2sq Z) * Real.sqrt (l2sq D) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
    refine (Complex.abs_re_le_norm _).trans_eq ?_
    rw [norm_mul, norm_star]
  have T3 : |(∑ i, l2sq (n i)) - ∑ i, l2sq (b i)| ≤
      2 * (Real.sqrt (∑ i, l2sq (b i)) * Real.sqrt (∑ i, l2sq (e i))) + ∑ i, l2sq (e i) := by
    have h : (∑ i, l2sq (n i)) - ∑ i, l2sq (b i) =
        (-2 * ∑ i, ∑ x, (b i x * star (e i x)).re) + ∑ i, l2sq (e i) := by
      unfold l2sq
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hn, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      ring
    have hcross : |∑ i, ∑ x, (b i x * star (e i x)).re| ≤
        Real.sqrt (∑ i, l2sq (b i)) * Real.sqrt (∑ i, l2sq (e i)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun x _ => ?_)) (rateN_cs (fun i x => ‖b i x‖) fun i x => ‖e i x‖)
      refine (Complex.abs_re_le_norm _).trans_eq ?_
      rw [norm_mul, norm_star]
    have he : 0 ≤ ∑ i, l2sq (e i) := Finset.sum_nonneg fun i _ => rateN_l2sq_nonneg _
    rw [h, abs_le]
    have := abs_le.1 hcross
    constructor <;> linarith [this.1, this.2]
  have T4 : |∑ x, ∑ i, (u i x).im * (star (Z x) * n i x).re| ≤
      Real.sqrt (U * l2sq Z) * Real.sqrt (∑ i, l2sq (n i)) := by
    rw [Finset.sum_comm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∑ i, |∑ x, (u i x).im * (star (Z x) * n i x).re| ≤
        ∑ i, ∑ x, (‖u i x‖ * ‖Z x‖) * ‖n i x‖ := by
      refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun x _ => ?_)
      rw [abs_mul, mul_assoc]
      refine mul_le_mul (Complex.abs_im_le_norm _) ?_ (abs_nonneg _) (norm_nonneg _)
      refine (Complex.abs_re_le_norm _).trans_eq ?_
      rw [norm_mul, norm_star]
    refine h1.trans ((rateN_cs (fun i x => ‖u i x‖ * ‖Z x‖) fun i x => ‖n i x‖).trans ?_)
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    rw [Finset.sum_comm]
    unfold l2sq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have e : ∑ i, (‖u i x‖ * ‖Z x‖) ^ 2 = (∑ i, ‖u i x‖ ^ 2) * ‖Z x‖ ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (hu x) (sq_nonneg _)
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add T1 ?_)) T3)) ?_)
  · rw [abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left T2 zero_le_two
  · rw [abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left T4 zero_le_two

/-- The sizes of the error terms of the drift in terms of `N_{≤j} = S`. -/
private theorem rateN_sum_le {γ S P B Ee N D Cv CD Kb Ke Ku : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hS : 0 ≤ S) (hPS : P ≤ S) (hCv : 0 ≤ Cv) (hKb : 0 ≤ Kb)
    (hKe : 0 ≤ Ke) (hKu : 0 ≤ Ku) (hD : Real.sqrt D ≤ CD * Real.sqrt (γ * S))
    (hB : B ≤ Kb * S) (hE : Ee ≤ Ke * γ * S) (hN : N ≤ 2 * B + 2 * Ee) :
    Cv * Real.sqrt γ * P + 2 * (Real.sqrt P * Real.sqrt D) +
        (2 * (Real.sqrt B * Real.sqrt Ee) + Ee) +
        2 * (Real.sqrt (Ku * γ * P) * Real.sqrt N) ≤
      (Cv + 2 * CD + 2 * Real.sqrt (Kb * Ke) + Ke + 2 * Real.sqrt (2 * Ku * (Kb + Ke))) *
        Real.sqrt γ * S := by
  have hg : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg _
  have hγg : γ ≤ Real.sqrt γ := rateN_le_sqrt hγ0 hγ1
  have hSS : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS
  have h1 : Cv * Real.sqrt γ * P ≤ Cv * Real.sqrt γ * S :=
    mul_le_mul_of_nonneg_left hPS (mul_nonneg hCv hg)
  have h2 : Real.sqrt P * Real.sqrt D ≤ CD * Real.sqrt γ * S := by
    refine (mul_le_mul (Real.sqrt_le_sqrt hPS) hD (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.sqrt_mul hγ0]
    linear_combination (CD * Real.sqrt γ) * hSS
  have h3 : Real.sqrt B * Real.sqrt Ee ≤ Real.sqrt (Kb * Ke) * Real.sqrt γ * S := by
    refine (mul_le_mul (Real.sqrt_le_sqrt hB) (Real.sqrt_le_sqrt hE) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.sqrt_mul hKb, Real.sqrt_mul hKb, Real.sqrt_mul (mul_nonneg hKe hγ0),
      Real.sqrt_mul hKe]
    linear_combination (Real.sqrt Kb * Real.sqrt Ke * Real.sqrt γ) * hSS
  have h4 : Ee ≤ Ke * Real.sqrt γ * S :=
    hE.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγg hKe) hS)
  have h5 : Real.sqrt (Ku * γ * P) * Real.sqrt N ≤
      Real.sqrt (2 * Ku * (Kb + Ke)) * Real.sqrt γ * S := by
    have hN' : N ≤ 2 * (Kb + Ke) * S := by
      have : Ke * γ * S ≤ Ke * S :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hKe hγ1) hS
      linarith
    have hP' : Ku * γ * P ≤ Ku * γ * S := mul_le_mul_of_nonneg_left hPS (mul_nonneg hKu hγ0)
    refine (mul_le_mul (Real.sqrt_le_sqrt hP') (Real.sqrt_le_sqrt hN') (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)).trans_eq ?_
    have e : Ku * γ * S * (2 * (Kb + Ke) * S) = 2 * Ku * (Kb + Ke) * γ * (S * S) := by ring
    rw [← Real.sqrt_mul (mul_nonneg (mul_nonneg hKu hγ0) hS), e,
      Real.sqrt_mul (mul_nonneg (by positivity) hγ0), Real.sqrt_mul_self hS,
      Real.sqrt_mul (by positivity)]
  nlinarith [h1, h2, h3, h4, h5]

/-- The part of the noise with the response field: `∑_i‖∑_a C(j,a) C_a[U_i]Z_{j−a}‖₂² ≤
(j+1)(∑_a C(j,a)²) C² K N_{≤j}` when `‖C_a‖ ≤ C` and `∑_i |U_i|² ≤ K`. -/
private theorem rateN_resp (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (ξ : Site l → ℂ) (C K : ℝ) (hC : ∀ a ≤ j, OpNormLe (cOp d φ a rev) C)
    (U : Site l → Site l → ℂ) (hU : ∀ x, ∑ i, ‖U i x‖ ^ 2 ≤ K) (hK : 0 ≤ K) :
    ∑ i, l2sq (∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
        ((cOp d φ a rev * diagonal (U i)) *ᵥ srcOut d φ (j - a) rev ξ)) ≤
      (j + 1) * (∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) ^ 2) * C ^ 2 * K *
        ∑ a ∈ Finset.range (j + 1), outN d φ a rev ξ := by
  set S := ∑ a ∈ Finset.range (j + 1), outN d φ a rev ξ with hS
  have h1 : ∀ i, l2sq (∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
        ((cOp d φ a rev * diagonal (U i)) *ᵥ srcOut d φ (j - a) rev ξ)) ≤
      (j + 1) * ∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) ^ 2 *
        (C ^ 2 * l2sq (fun x => U i x * srcOut d φ (j - a) rev ξ x)) := by
    intro i
    refine (rateN_l2sq_sum _ _).trans ?_
    rw [Finset.card_range]
    push_cast
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha => ?_) (by positivity)
    have haj : a ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    rw [rateN_l2sq_smul, Complex.norm_natCast, rateN_mulVec_diag]
    exact mul_le_mul_of_nonneg_left (hC a haj _) (sq_nonneg _)
  have h2 : ∀ a ∈ Finset.range (j + 1),
      ∑ i, l2sq (fun x => U i x * srcOut d φ (j - a) rev ξ x) ≤ K * S := by
    intro a ha
    have haS : outN d φ (j - a) rev ξ ≤ S :=
      Finset.single_le_sum (f := fun c => outN d φ c rev ξ)
        (fun c _ => rateN_l2sq_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.sub_le j a)))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left haS hK)
    unfold l2sq outN l2sq
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have e : ∑ i, ‖U i x * srcOut d φ (j - a) rev ξ x‖ ^ 2 =
        (∑ i, ‖U i x‖ ^ 2) * ‖srcOut d φ (j - a) rev ξ x‖ ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [norm_mul, mul_pow]
    rw [e]
    exact mul_le_mul_of_nonneg_right (hU x) (sq_nonneg _)
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h3 : ∑ a ∈ Finset.range (j + 1), ∑ i, (j.choose a : ℝ) ^ 2 *
        (C ^ 2 * l2sq (fun x => U i x * srcOut d φ (j - a) rev ξ x)) ≤
      (∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) ^ 2) * (C ^ 2 * (K * S)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h2 a ha) (sq_nonneg _))
      (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
  ring

/-- The noise splits into the part of the white noise and the part of the response. -/
private theorem rateN_split (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (ξ : Site l → ℂ) (hxi : ∀ i, d.ξ i = d.Zdir i - d.u i) (i : Site l) :
    (fun x => -(∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
          ((cOp d φ a rev * diagonal (d.Zdir i)) *ᵥ srcOut d φ (j - a) rev ξ)) x +
        (∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
          ((cOp d φ a rev * diagonal (if rev then star (d.u i) else d.u i)) *ᵥ
            srcOut d φ (j - a) rev ξ)) x) =
      -(∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
        ((cOp d φ a rev * diagonal (srcXi d rev i)) *ᵥ srcOut d φ (j - a) rev ξ)) := by
  have hZ : star (d.Zdir i) = d.Zdir i := by
    funext x
    simp only [RespData.Zdir, Pi.star_apply]
    split_ifs
    · rw [Complex.star_def, Complex.conj_ofReal]
    · exact star_zero _
  have hXi : srcXi d rev i = fun x => d.Zdir i x - (if rev then star (d.u i) else d.u i) x := by
    funext x
    unfold srcXi
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte, hxi i, Pi.sub_apply]
    · simp only [↓reduceIte, hxi i, star_sub, hZ, Pi.sub_apply]
  have hM : ∀ (M : Matrix (Site l) (Site l) ℂ) (w : Site l → ℂ),
      (M * diagonal (srcXi d rev i)) *ᵥ w = (M * diagonal (d.Zdir i)) *ᵥ w -
        (M * diagonal (if rev then star (d.u i) else d.u i)) *ᵥ w := by
    intro M w
    rw [hXi, ← sub_mulVec, ← Matrix.mul_sub, diagonal_sub]
  funext x
  simp only [hM, smul_sub, Finset.sum_sub_distrib, neg_sub, Pi.sub_apply, Pi.neg_apply]
  ring

/-- The drift of `N_j` is `−(1+j)N_j` plus the bare square `∑_i‖∑_a C(j,a) C_a[Z(i)]Z_{j−a}‖₂²`
up to `CN_{≤j}/√u`, when the bare square is at most `K_b N_{≤j}`. -/
private theorem rateN_main (gp : GuardPar) (sc : Schedule) (δ Amin KV KJ : ℝ)
    (hsc : sc.Valid δ Amin) (hq : 0 ≤ gp.q ∧ gp.q < 1) (j : ℕ) (hj : j + 3 ≤ sc.k) (Kb : ℝ)
    (hKb : 0 ≤ Kb) : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (ν : ℕ)
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ φ : Site l → ℝ, IsLip φ → ∀ (rev : Bool) (ξ : Site l → ℂ),
      ∑ i, l2sq (∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
          ((cOp d φ a rev * diagonal (d.Zdir i)) *ᵥ srcOut d φ (j - a) rev ξ)) ≤
        Kb * ∑ a ∈ Finset.range (j + 1), outN d φ a rev ξ →
      |genAt H0 E γ (fun d' => outN d' φ j rev ξ) Z s - ((-1 - (j : ℝ)) * outN d φ j rev ξ +
          ∑ i, l2sq (∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
            ((cOp d φ a rev * diagonal (d.Zdir i)) *ᵥ srcOut d φ (j - a) rev ξ)))| ≤
        C * Real.sqrt γ * ∑ a ∈ Finset.range (j + 1), outN d φ a rev ξ := by
  obtain ⟨Cv, Ku, Kc, hCv, hKu, -, hst⟩ := rateN_state gp hq
  obtain ⟨C0, hC0, hop⟩ := srcOp_bound gp sc δ Amin KV KJ hsc hq
  obtain ⟨CD, hCD, hdr⟩ := srcDrift_le gp sc δ Amin KV KJ hsc hq j hj
  set Ke := (j + 1) * (∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) ^ 2) * C0 ^ 2 * Ku with hKe
  have hKe0 : 0 ≤ Ke := by positivity
  refine ⟨Cv + 2 * CD + 2 * Real.sqrt (Kb * Ke) + Ke + 2 * Real.sqrt (2 * Ku * (Kb + Ke)) + 1,
    by positivity, ?_⟩
  intro l _ ν H0 E γ s Z G hN d hd φ hφ rev ξ hB
  obtain ⟨hv, hu, -, hxi⟩ := hst l sc KV KJ ν H0 E γ s Z G hN d hd
  have hopd : ∀ a ≤ j, OpNormLe (cOp d φ a rev) C0 := fun a ha => by
    rw [hd]
    exact (hop l ν H0 E γ s Z G hN φ hφ rev a (by omega)).1
  have hU : ∀ x, ∑ i, ‖(if rev then star (d.u i) else d.u i) x‖ ^ 2 ≤ Ku * γ := by
    intro x
    refine (Finset.sum_congr rfl fun i _ => ?_).trans_le (hu x)
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte, Pi.star_apply, norm_star]
  have hγ := hN.width.1.le
  set S := ∑ a ∈ Finset.range (j + 1), outN d φ a rev ξ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => rateN_l2sq_nonneg _
  have hPS : outN d φ j rev ξ ≤ S :=
    Finset.single_le_sum (f := fun c => outN d φ c rev ξ) (fun c _ => rateN_l2sq_nonneg _)
      (Finset.self_mem_range_succ j)
  set b : Site l → Site l → ℂ := fun i => ∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
    ((cOp d φ a rev * diagonal (d.Zdir i)) *ᵥ srcOut d φ (j - a) rev ξ) with hbdef
  set e : Site l → Site l → ℂ := fun i => ∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
    ((cOp d φ a rev * diagonal (if rev then star (d.u i) else d.u i)) *ᵥ
      srcOut d φ (j - a) rev ξ) with hedef
  have hE : ∑ i, l2sq (e i) ≤ Ke * γ * S := by
    refine (rateN_resp d φ j rev ξ C0 (Ku * γ) hopd _ hU (mul_nonneg hKu hγ)).trans_eq ?_
    rw [hKe, ← hS]
    ring
  have hform := (rateN_formula hN.sym hN.width.1 hN.dom hd φ j rev ξ
    (fun i x => -b i x + e i x) fun i => rateN_split d φ j rev ξ hxi i).1
  have hD : Real.sqrt (l2sq (srcDrift d φ j rev ξ)) ≤ CD * Real.sqrt (γ * S) := by
    have h := hdr l ν H0 E γ s Z G hN φ hφ rev ξ
    rw [← hd, ← hS] at h
    refine le_trans (le_add_of_nonneg_right ?_) h
    refine Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg ?_ _)
      (Real.rpow_nonneg (norm_nonneg _) _)) _
    obtain ⟨-, -, -, -, -, hm, hβ⟩ := rateN_ward hN.sym hN.width.1 hN.dom hd
    exact mul_nonneg (div_pos hβ hm).le (sq_nonneg _)
  have hNn : ∑ i, l2sq (fun x => -b i x + e i x) ≤
      (2 * ∑ i, l2sq (b i)) + 2 * ∑ i, l2sq (e i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold l2sq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have h := rateN_young (-b i x) (e i x) one_pos
    rw [norm_neg, inv_one] at h
    linarith
  have herr := rateN_error (srcOut d φ j rev ξ) (srcDrift d φ j rev ξ) b e d.u
    (fun x => (d.v x).im) (Cv * Real.sqrt γ) (Ku * γ) j hv hu
  rw [hform]
  have h := rateN_sum_le (P := outN d φ j rev ξ) (B := ∑ i, l2sq (b i)) (Ee := ∑ i, l2sq (e i))
    (N := ∑ i, l2sq (fun x => -b i x + e i x)) (D := l2sq (srcDrift d φ j rev ξ))
    hγ hN.width.2 hS0 hPS hCv hKb hKe0 hKu hD hB hE hNn
  refine herr.trans (h.trans ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)) hS0

/-! ### The brackets -/

/-- `‖v‖²_{4,c} = (∑ |v|⁴/c)^{1/2}`. -/
private theorem rateN_wNorm {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (v : Site l → ℂ) :
    wNorm 4 c v ^ 2 = Real.sqrt (∑ a, (‖v a‖ ^ 2) ^ 2 / c a) := by
  have h0 : 0 ≤ ∑ a, (‖v a‖ ^ 2) ^ 2 / c a :=
    Finset.sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (hc a).le
  have e : ∑ a, c a ^ (1 - (4 : ℝ) / 2) * ‖v a‖ ^ (4 : ℝ) = ∑ a, (‖v a‖ ^ 2) ^ 2 / c a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have h4 : ‖v a‖ ^ (4 : ℝ) = (‖v a‖ ^ 2) ^ 2 := by
      rw [← pow_mul, ← Real.rpow_natCast]
      norm_num
    rw [h4, show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one, inv_mul_eq_div]
  unfold wNorm
  rw [e, ← Real.rpow_natCast, ← Real.rpow_mul h0, Real.sqrt_eq_rpow]
  norm_num

/-- `√F_a = ‖Z_a‖²_{4,c}`. -/
private theorem rateN_sqrt_outF (d : RespData l) (φ : Site l → ℝ) (a : ℕ) (rev : Bool)
    (ξ : Site l → ℂ) :
    Real.sqrt (outF d φ a rev ξ) = wNorm 4 d.mass (srcOut d φ a rev ξ) ^ 2 := by
  unfold outF
  rw [show ∀ t : ℝ, t ^ 4 = (t ^ 2) ^ 2 from fun t => by ring, Real.sqrt_sq (sq_nonneg _)]

/-- The covariance of (14.3) [eq:F22] tested with a product of two fields. -/
private theorem rateN_cov (d : RespData l) (hmass : ∀ a, 0 < d.mass a) (K : ℝ) (hK : 0 ≤ K)
    (hcov : ∀ h : Site l → ℂ, ∑ j, ‖∑ a, (d.mass a : ℂ) * h a * d.ξ j a‖ ^ 2 ≤
      K * ∑ a, d.mass a * ‖h a‖ ^ 2) (W Y : Site l → ℂ) :
    ∑ i, ‖∑ y, star (W y) * d.ξ i y * Y y‖ ^ 2 ≤
      K * (wNorm 4 d.mass W ^ 2 * wNorm 4 d.mass Y ^ 2) := by
  have h := hcov fun y => star (W y) * Y y / (d.mass y : ℂ)
  have e1 : ∀ i, ∑ a, (d.mass a : ℂ) * (star (W a) * Y a / (d.mass a : ℂ)) * d.ξ i a =
      ∑ y, star (W y) * d.ξ i y * Y y := fun i => by
    refine Finset.sum_congr rfl fun a _ => ?_
    have : (d.mass a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hmass a).ne'
    field_simp
  have e2 : ∑ a, d.mass a * ‖star (W a) * Y a / (d.mass a : ℂ)‖ ^ 2 =
      ∑ a, (‖W a‖ ^ 2 / Real.sqrt (d.mass a)) * (‖Y a‖ ^ 2 / Real.sqrt (d.mass a)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have h0 := (hmass a).ne'
    rw [norm_div, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hmass a), div_mul_div_comm, Real.mul_self_sqrt (hmass a).le, div_pow, mul_pow]
    field_simp
  simp only [e1] at h
  rw [e2] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hK)
  rw [rateN_wNorm hmass, rateN_wNorm hmass]
  have e3 : ∀ v : Site l → ℂ, ∑ a, (‖v a‖ ^ 2 / Real.sqrt (d.mass a)) ^ 2 =
      ∑ a, (‖v a‖ ^ 2) ^ 2 / d.mass a := fun v =>
    Finset.sum_congr rfl fun a _ => by rw [div_pow, Real.sq_sqrt (hmass a).le]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_
  rw [e3, e3]

/-- The covariance for the response field of either orientation. -/
private theorem rateN_cov_rev (d : RespData l) (hmass : ∀ a, 0 < d.mass a) (K : ℝ) (hK : 0 ≤ K)
    (hcov : ∀ h : Site l → ℂ, ∑ j, ‖∑ a, (d.mass a : ℂ) * h a * d.ξ j a‖ ^ 2 ≤
      K * ∑ a, d.mass a * ‖h a‖ ^ 2) (rev : Bool) (W Y : Site l → ℂ) :
    ∑ i, ‖∑ y, star (W y) * srcXi d rev i y * Y y‖ ^ 2 ≤
      K * (wNorm 4 d.mass W ^ 2 * wNorm 4 d.mass Y ^ 2) := by
  cases rev
  · exact rateN_cov d hmass K hK hcov W Y
  · have hs : ∀ v : Site l → ℂ, wNorm 4 d.mass (star v) = wNorm 4 d.mass v := fun v => by
      unfold wNorm
      simp only [Pi.star_apply, norm_star]
    have h := rateN_cov d hmass K hK hcov (star W) (star Y)
    rw [hs, hs] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h
    have e : ∑ y, star (W y) * srcXi d true i y * Y y =
        star (∑ y, star ((star W) y) * d.ξ i y * (star Y) y) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [srcXi, ↓reduceIte, Pi.star_apply, star_mul', star_star]
    rw [e, norm_star]

/-- `⟨Z, M diag(f) Y⟩ = ∑_y (M*Z)‾_y f_y Y_y`. -/
private theorem rateN_pair (M : Matrix (Site l) (Site l) ℂ) (z f y : Site l → ℂ) :
    ∑ x, star (z x) * ((M * diagonal f) *ᵥ y) x = ∑ x, star ((Mᴴ *ᵥ z) x) * f x * y x := by
  have h : star z ⬝ᵥ (M *ᵥ fun x => f x * y x) =
      star (Mᴴ *ᵥ z) ⬝ᵥ fun x => f x * y x := by
    rw [dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]
  rw [rateN_mulVec_diag]
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · exact Finset.sum_congr rfl fun x _ => (mul_assoc _ _ _).symm

/-- The noise of `N₀` in the direction `i` is `−Im⟨Z⁻, Ξ_i Z⁺⟩` in both orientations. -/
private theorem rateN_noise_zero {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ}
    {Z : Site l → ℝ} (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ)
    {d : RespData l} (hd : d = stateData' H0 E γ (Z, s)) (hxi : ∀ i, d.ξ i = d.Zdir i - d.u i)
    (φ : Site l → ℝ) (rev : Bool) (ξ : Site l → ℂ) (i : Site l) :
    ∑ x, ((d.u i x).im * ‖srcOut d φ 0 rev ξ x‖ ^ 2 +
        2 * (star (srcOut d φ 0 rev ξ x) *
          (-((cOp d φ 0 rev * diagonal (srcXi d rev i)) *ᵥ srcOut d φ 0 rev ξ)) x).re) =
      -(∑ y, star (srcOut d φ 0 true ξ y) * d.ξ i y * srcOut d φ 0 false ξ y).im := by
  have hcOp : (cOp d φ 0 rev)ᴴ = if rev then d.C else d.Cᴴ := by
    unfold cOp
    cases rev <;> simp
  set W := (cOp d φ 0 rev)ᴴ *ᵥ srcOut d φ 0 rev ξ with hW
  have hWard : W = (2 * Complex.I)⁻¹ • (srcOut d φ 0 false ξ - srcOut d φ 0 true ξ) := by
    rw [hW, hcOp]
    exact rateN_ward_C hH hγ hp hd φ rev ξ
  have hinv : (2 * Complex.I)⁻¹ = -(Complex.I / 2) := by
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination (-1 : ℂ) * Complex.I_sq
  have hsum : ∑ x, star (srcOut d φ 0 rev ξ x) *
        (-((cOp d φ 0 rev * diagonal (srcXi d rev i)) *ᵥ srcOut d φ 0 rev ξ)) x =
      -∑ y, star (W y) * srcXi d rev i y * srcOut d φ 0 rev ξ y := by
    rw [hW, ← rateN_pair, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [Pi.neg_apply, mul_neg]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum, hsum, Complex.neg_re,
    Complex.re_sum, Complex.im_sum, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hZim : (d.Zdir i y).im = 0 := by
    unfold RespData.Zdir
    split_ifs
    · exact Complex.ofReal_im _
    · exact Complex.zero_im
  have hXi : d.ξ i y = d.Zdir i y - d.u i y := by rw [hxi i, Pi.sub_apply]
  rw [hWard, hinv]
  cases rev
  · simp only [srcXi, Bool.false_eq_true, ↓reduceIte, hXi, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.mul_re,
      Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
      Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.I_re, Complex.I_im, hZim]
    ring
  · simp only [srcXi, ↓reduceIte, hXi, Pi.smul_apply, Pi.sub_apply, Pi.star_apply,
      smul_eq_mul, Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.mul_re,
      Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
      Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.I_re, Complex.I_im, hZim]
    ring

/-- (16.3) [eq:F60], first line, with the bracket: `|drift N₀| ≤ CN₀/√u`, and the bracket rate is at
most `C(F₀F₀*)^{1/2}/u`, `F₀*` in the opposite orientation. -/
theorem srcN0_rate (KV KJ : ℝ) (ν : ℕ) (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ)
    (hsc : sc.Valid δ Amin) (hq : 0 ≤ gp.q ∧ gp.q < 1) : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ φ : Site l → ℝ, IsLip φ →
    ∀ (rev : Bool) (ξ : Site l → ℂ),
      |genAt H0 E γ (fun d' => outN d' φ 0 rev ξ) Z s| ≤
          C * Real.sqrt γ * outN d φ 0 rev ξ ∧
        bracketAt H0 E γ (fun d' => outN d' φ 0 rev ξ) Z s ≤
          C * γ * (Real.sqrt (outF d φ 0 rev ξ) *
            Real.sqrt (outF d φ 0 (!rev) ξ)) := by
  have hj : 0 + 3 ≤ sc.k := by
    have := hsc.1
    omega
  obtain ⟨C1, hC1, h1⟩ := rateN_main gp sc δ Amin KV KJ hsc hq 0 hj 1 zero_le_one
  obtain ⟨Cv, Ku, Kc, -, -, hKc, hst⟩ := rateN_state gp hq
  refine ⟨C1 + Kc, by positivity, ?_⟩
  intro l _ H0 E γ s Z G hN d hd φ hφ rev ξ
  have hγ := hN.width.1.le
  obtain ⟨-, -, hcov, hxi⟩ := hst l sc KV KJ ν H0 E γ s Z G hN d hd
  have hN0 : 0 ≤ outN d φ 0 rev ξ := rateN_l2sq_nonneg _
  constructor
  · have hb : ∑ i, l2sq (∑ a ∈ Finset.range (0 + 1), (Nat.choose 0 a : ℂ) •
        ((cOp d φ a rev * diagonal (d.Zdir i)) *ᵥ srcOut d φ (0 - a) rev ξ)) =
          outN d φ 0 rev ξ := by
      simp only [zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_smul,
        Nat.sub_zero]
      exact rateN_zero hN.sym hN.width.1 hN.dom hd φ rev _
    have h := h1 l ν H0 E γ s Z G hN d hd φ hφ rev ξ (by
      rw [hb, zero_add, Finset.sum_range_one, one_mul])
    rw [hb, zero_add, Finset.sum_range_one] at h
    have e : (-1 - ((0 : ℕ) : ℝ)) * outN d φ 0 rev ξ + outN d φ 0 rev ξ = 0 := by
      push_cast
      ring
    rw [e, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hKc) (Real.sqrt_nonneg _)) hN0)
  · obtain ⟨-, -, -, -, hy, hm, hβ⟩ := rateN_ward hN.sym hN.width.1 hN.dom hd
    have hmass : ∀ x, 0 < d.mass x := fun x => mul_pos (div_pos hβ hm) (pow_pos (hy x) 2)
    have hn : ∀ i, -((cOp d φ 0 rev * diagonal (srcXi d rev i)) *ᵥ srcOut d φ 0 rev ξ) =
        -(∑ a ∈ Finset.range (0 + 1), (Nat.choose 0 a : ℂ) •
          ((cOp d φ a rev * diagonal (srcXi d rev i)) *ᵥ srcOut d φ (0 - a) rev ξ)) := by
      intro i
      simp only [zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_smul,
        Nat.sub_zero]
    have h := (rateN_formula hN.sym hN.width.1 hN.dom hd φ 0 rev ξ _ hn).2
    rw [h]
    have h2 : ∑ i, (∑ x, ((d.u i x).im * ‖srcOut d φ 0 rev ξ x‖ ^ 2 +
          2 * (star (srcOut d φ 0 rev ξ x) *
            (-((cOp d φ 0 rev * diagonal (srcXi d rev i)) *ᵥ srcOut d φ 0 rev ξ)) x).re)) ^ 2 ≤
        Kc * γ * (wNorm 4 d.mass (srcOut d φ 0 true ξ) ^ 2 *
          wNorm 4 d.mass (srcOut d φ 0 false ξ) ^ 2) := by
      refine le_trans (Finset.sum_le_sum fun i _ => ?_)
        (rateN_cov d hmass (Kc * γ) (mul_nonneg hKc hγ) hcov (srcOut d φ 0 true ξ)
          (srcOut d φ 0 false ξ))
      rw [rateN_noise_zero hN.sym hN.width.1 hN.dom hd hxi φ rev ξ i, neg_sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
    have e : wNorm 4 d.mass (srcOut d φ 0 true ξ) ^ 2 *
          wNorm 4 d.mass (srcOut d φ 0 false ξ) ^ 2 =
        Real.sqrt (outF d φ 0 rev ξ) * Real.sqrt (outF d φ 0 (!rev) ξ) := by
      rw [rateN_sqrt_outF, rateN_sqrt_outF]
      cases rev
      · exact mul_comm _ _
      · simp only [Bool.not_true]
    rw [e] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC1.le) hγ) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

/-! ### The orders `j ≥ 1` -/

/-- The bare square of order `j ≥ 1`: at most `(1+j/2)N_j` plus lower orders, by Young's inequality
with the weight `j/2`, §16.2 [sub:sources-2]. -/
private theorem rateN_bare (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (hj : 1 ≤ j) (rev : Bool)
    (ξ : Site l → ℂ) (M : ℕ → ℝ) (hM0 : ∀ a, 0 ≤ M a)
    (h0 : ∀ z, ∑ i, l2sq ((cOp d φ 0 rev * diagonal (d.Zdir i)) *ᵥ z) ≤ l2sq z)
    (hM : ∀ k < j, ∀ z, ∑ i, l2sq ((cOp d φ (k + 1) rev * diagonal (d.Zdir i)) *ᵥ z) ≤
      M (k + 1) * l2sq z) :
    ∑ i, l2sq (∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
        ((cOp d φ a rev * diagonal (d.Zdir i)) *ᵥ srcOut d φ (j - a) rev ξ)) ≤
      (1 + (j : ℝ) / 2) * outN d φ j rev ξ +
        (((j : ℝ) + 2) * ∑ k ∈ Finset.range j, (j.choose (k + 1) : ℝ) ^ 2 * M (k + 1)) *
          ∑ a ∈ Finset.range j, outN d φ a rev ξ := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  set T := ∑ a ∈ Finset.range j, outN d φ a rev ξ with hT
  set B1 : Site l → Site l → ℂ := fun i => ∑ k ∈ Finset.range j, (j.choose (k + 1) : ℂ) •
    ((cOp d φ (k + 1) rev * diagonal (d.Zdir i)) *ᵥ srcOut d φ (j - (k + 1)) rev ξ) with hB1
  set B0 : Site l → Site l → ℂ := fun i =>
    (cOp d φ 0 rev * diagonal (d.Zdir i)) *ᵥ srcOut d φ j rev ξ with hB0
  have hsplit : ∀ i, ∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
      ((cOp d φ a rev * diagonal (d.Zdir i)) *ᵥ srcOut d φ (j - a) rev ξ) = B0 i + B1 i := by
    intro i
    rw [Finset.sum_range_succ', add_comm]
    simp only [hB0, hB1, Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.sub_zero]
  have hY : ∀ i, l2sq (B0 i + B1 i) ≤
      (1 + (j : ℝ) / 2) * l2sq (B0 i) + (1 + ((j : ℝ) / 2)⁻¹) * l2sq (B1 i) := by
    intro i
    unfold l2sq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => rateN_young _ _ (by positivity)
  have hB1le : ∑ i, l2sq (B1 i) ≤
      (j : ℝ) * ((∑ k ∈ Finset.range j, (j.choose (k + 1) : ℝ) ^ 2 * M (k + 1)) * T) := by
    have h1 : ∀ i, l2sq (B1 i) ≤ (j : ℝ) * ∑ k ∈ Finset.range j, (j.choose (k + 1) : ℝ) ^ 2 *
        l2sq ((cOp d φ (k + 1) rev * diagonal (d.Zdir i)) *ᵥ
          srcOut d φ (j - (k + 1)) rev ξ) := by
      intro i
      refine (rateN_l2sq_sum _ _).trans (le_of_eq ?_)
      rw [Finset.card_range]
      refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
      rw [rateN_l2sq_smul, Complex.norm_natCast]
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) hj0.le
    have hkj := Finset.mem_range.1 hk
    rw [← Finset.mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hM k hkj _).trans
      (mul_le_mul_of_nonneg_left ?_ (hM0 _))) (sq_nonneg _)
    exact Finset.single_le_sum (f := fun c => outN d φ c rev ξ) (fun c _ => rateN_l2sq_nonneg _)
      (Finset.mem_range.2 (by omega))
  have hB0le : ∑ i, l2sq (B0 i) ≤ outN d φ j rev ξ := h0 _
  rw [Finset.sum_congr rfl fun i _ => congrArg l2sq (hsplit i)]
  refine (Finset.sum_le_sum fun i _ => hY i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left hB0le (by positivity))
    (mul_le_mul_of_nonneg_left hB1le (by positivity))).trans (le_of_eq ?_)
  have e : (1 + ((j : ℝ) / 2)⁻¹) * (j : ℝ) = (j : ℝ) + 2 := by
    have := hj0.ne'
    field_simp
  rw [← mul_assoc (1 + ((j : ℝ) / 2)⁻¹), e, ← mul_assoc]

/-- The bracket rate of `N_j` is at most `C(N_j² + N_j∑_{a≤j}√F_a)/u`. -/
private theorem rateN_bracket (gp : GuardPar) (sc : Schedule) (δ Amin KV KJ : ℝ)
    (hsc : sc.Valid δ Amin) (hq : 0 ≤ gp.q ∧ gp.q < 1) (j : ℕ) (hj : j + 3 ≤ sc.k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (ν : ℕ)
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ φ : Site l → ℝ, IsLip φ → ∀ (rev : Bool) (ξ : Site l → ℂ),
      bracketAt H0 E γ (fun d' => outN d' φ j rev ξ) Z s ≤
        C * γ * (outN d φ j rev ξ ^ 2 +
          outN d φ j rev ξ * ∑ a ∈ Finset.range (j + 1),
            Real.sqrt (outF d φ a rev ξ)) := by
  obtain ⟨Cv, Ku, Kc, -, hKu, hKc, hst⟩ := rateN_state gp hq
  obtain ⟨C0, hC0, hop⟩ := srcOp_bound gp sc δ Amin KV KJ hsc hq
  set Q := ∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set K2 := 8 * (j + 1) * Q * Kc * C0 ^ 2 with hK2
  have hK20 : 0 ≤ K2 := by positivity
  refine ⟨2 * Ku + K2 + 1, by positivity, ?_⟩
  intro l _ ν H0 E γ s Z G hN d hd φ hφ rev ξ
  have hγ := hN.width.1.le
  obtain ⟨-, hu, hcov, -⟩ := hst l sc KV KJ ν H0 E γ s Z G hN d hd
  obtain ⟨-, -, -, -, hy, hm, hβ⟩ := rateN_ward hN.sym hN.width.1 hN.dom hd
  have hmass : ∀ x, 0 < d.mass x := fun x => mul_pos (div_pos hβ hm) (pow_pos (hy x) 2)
  set P := outN d φ j rev ξ with hP
  have hP0 : 0 ≤ P := rateN_l2sq_nonneg _
  set Sg := ∑ a ∈ Finset.range (j + 1), Real.sqrt (outF d φ a rev ξ) with hSg
  have hSg0 : 0 ≤ Sg := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hw : ∀ v : Site l → ℂ, 0 ≤ wNorm 4 d.mass v := fun v =>
    Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg
      (Real.rpow_nonneg (hmass a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _
  have hWa : ∀ a ∈ Finset.range (j + 1),
      wNorm 4 d.mass ((cOp d φ a rev)ᴴ *ᵥ srcOut d φ j rev ξ) ^ 2 ≤ C0 ^ 2 * P := by
    intro a ha
    have haj : a ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have hsign : ∀ v : Site l → ℂ, wNorm 4 d.mass ((-1 : ℂ) ^ a • v) = wNorm 4 d.mass v := by
      intro v
      unfold wNorm
      simp only [Pi.smul_apply, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have h := ((hop l ν H0 E γ s Z G hN φ hφ (!rev) a (by omega)).2.2 (srcOut d φ j rev ξ)).2
    rw [← hd] at h
    rw [rateN_cOp_adj, smul_mulVec, hsign]
    refine (pow_le_pow_left₀ (hw _) h 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (rateN_l2sq_nonneg _), hP]
    rfl
  set n : Site l → Site l → ℂ := fun i => -(∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
    ((cOp d φ a rev * diagonal (srcXi d rev i)) *ᵥ srcOut d φ (j - a) rev ξ)) with hn
  set A : Site l → ℝ := fun i => ∑ x, (d.u i x).im * ‖srcOut d φ j rev ξ x‖ ^ 2 with hA
  set B : Site l → ℂ := fun i => ∑ x, star (srcOut d φ j rev ξ x) * n i x with hB
  have hbr := (rateN_formula hN.sym hN.width.1 hN.dom hd φ j rev ξ n fun i => by rw [hn]).2
  have hterm : ∀ i, ∑ x, ((d.u i x).im * ‖srcOut d φ j rev ξ x‖ ^ 2 +
      2 * (star (srcOut d φ j rev ξ x) * n i x).re) = A i + 2 * (B i).re := by
    intro i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum]
  have hsq : ∀ i, (A i + 2 * (B i).re) ^ 2 ≤ 2 * A i ^ 2 + 8 * ‖B i‖ ^ 2 := by
    intro i
    have h1 : (B i).re ^ 2 ≤ ‖B i‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    nlinarith [sq_nonneg (A i - 2 * (B i).re)]
  have hAsum : ∑ i, A i ^ 2 ≤ Ku * γ * P ^ 2 := by
    have h1 : ∀ i, A i ^ 2 ≤ P * ∑ x, (‖d.u i x‖ * ‖srcOut d φ j rev ξ x‖) ^ 2 := by
      intro i
      have h2 : |A i| ≤ ∑ x, ‖srcOut d φ j rev ξ x‖ *
          (‖d.u i x‖ * ‖srcOut d φ j rev ξ x‖) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖srcOut d φ j rev ξ x‖)]
        refine (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) (sq_nonneg _)).trans_eq ?_
        ring
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans ?_
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h3 : ∑ x, ∑ i, (‖d.u i x‖ * ‖srcOut d φ j rev ξ x‖) ^ 2 ≤ Ku * γ * P := by
      have e : P = ∑ x, ‖srcOut d φ j rev ξ x‖ ^ 2 := by
        rw [hP]
        rfl
      rw [e, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have e2 : ∑ i, (‖d.u i x‖ * ‖srcOut d φ j rev ξ x‖) ^ 2 =
          (∑ i, ‖d.u i x‖ ^ 2) * ‖srcOut d φ j rev ξ x‖ ^ 2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e2]
      exact mul_le_mul_of_nonneg_right (hu x) (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left h3 hP0).trans_eq ?_
    ring
  set Br : ℕ → Site l → ℂ := fun a i => ∑ y,
    star (((cOp d φ a rev)ᴴ *ᵥ srcOut d φ j rev ξ) y) * srcXi d rev i y *
      srcOut d φ (j - a) rev ξ y with hBr
  have hBeq : ∀ i, B i = -∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) * Br a i := by
    intro i
    have h1 : ∀ x, star (srcOut d φ j rev ξ x) * n i x =
        -∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) * (star (srcOut d φ j rev ξ x) *
          ((cOp d φ a rev * diagonal (srcXi d rev i)) *ᵥ srcOut d φ (j - a) rev ξ) x) := by
      intro x
      simp only [hn, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_neg,
        Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun a _ => by ring)
    simp only [hB, h1]
    rw [Finset.sum_neg_distrib, Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    rw [← Finset.mul_sum, rateN_pair]
  have hBsum : ∑ i, ‖B i‖ ^ 2 ≤ (j + 1) * Q * Kc * C0 ^ 2 * γ * (P * Sg) := by
    have h1 : ∀ i, ‖B i‖ ^ 2 ≤
        (j + 1) * ∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) ^ 2 * ‖Br a i‖ ^ 2 := by
      intro i
      rw [hBeq i, norm_neg]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
        (sq_sum_le_card_mul_sum_sq.trans_eq ?_)
      rw [Finset.card_range]
      push_cast
      refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
      rw [norm_mul, Complex.norm_natCast, mul_pow]
    have h2 : ∀ a ∈ Finset.range (j + 1), ∑ i, ‖Br a i‖ ^ 2 ≤ Kc * γ * (C0 ^ 2 * P * Sg) := by
      intro a ha
      refine (rateN_cov_rev d hmass (Kc * γ) (mul_nonneg hKc hγ) hcov rev _ _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hKc hγ)
      refine mul_le_mul (hWa a ha) ?_ (sq_nonneg _) (mul_nonneg (sq_nonneg _) hP0)
      rw [← rateN_sqrt_outF, hSg]
      exact Finset.single_le_sum (f := fun c => Real.sqrt (outF d φ c rev ξ))
        (fun c _ => Real.sqrt_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.sub_le j a)))
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h3 : ∑ a ∈ Finset.range (j + 1), ∑ i, (j.choose a : ℝ) ^ 2 * ‖Br a i‖ ^ 2 ≤
        Q * (Kc * γ * (C0 ^ 2 * P * Sg)) := by
      rw [hQ, Finset.sum_mul]
      refine Finset.sum_le_sum fun a ha => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h2 a ha) (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
    ring
  rw [hbr]
  have hsum : ∑ i, (∑ x, ((d.u i x).im * ‖srcOut d φ j rev ξ x‖ ^ 2 +
        2 * (star (srcOut d φ j rev ξ x) * n i x).re)) ^ 2 ≤
      2 * (Ku * γ * P ^ 2) + 8 * ((j + 1) * Q * Kc * C0 ^ 2 * γ * (P * Sg)) := by
    refine (Finset.sum_le_sum fun i _ => (congrArg (· ^ 2) (hterm i)).trans_le (hsq i)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left hAsum (by norm_num))
      (mul_le_mul_of_nonneg_left hBsum (by norm_num))
  refine hsum.trans ?_
  have e : 8 * ((j + 1) * Q * Kc * C0 ^ 2 * γ * (P * Sg)) = K2 * γ * (P * Sg) := by
    rw [hK2]
    ring
  rw [e]
  have h1 : 0 ≤ γ * P ^ 2 := mul_nonneg hγ (sq_nonneg _)
  have h2 : 0 ≤ γ * (P * Sg) := mul_nonneg hγ (mul_nonneg hP0 hSg0)
  nlinarith [mul_nonneg hK20 h1, mul_nonneg hKu h2]

/-- (16.3) [eq:F60], second line, with errors relative to `N_{≤j}` in the place of `B`: the drift
of `N_j` is at most `−jN_j/2 + C_j⁰∑_{d<j}N_d + CN_{≤j}/√u`, the bracket rate at most
`C(N_j² + N_j∑_{d≤j}√F_d)/u`. `C_j⁰` depends on `K_V`, `K_J`, `j` only. These are the forms used
in (37.1) [eq:L22]. -/
theorem srcN_rate (KV KJ : ℝ) (j ν : ℕ) (hj : 1 ≤ j) (hν : 2 * j + 2 ≤ ν) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ), sc.Valid δ Amin →
    0 ≤ gp.q → gp.q < 1 → j + 3 ≤ sc.k → ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ φ : Site l → ℝ, IsLip φ →
    ∀ (rev : Bool) (ξ : Site l → ℂ),
      genAt H0 E γ (fun d' => outN d' φ j rev ξ) Z s ≤
          -((j : ℝ) / 2) * outN d φ j rev ξ +
            C1 * (∑ a ∈ Finset.range j, outN d φ a rev ξ) +
            C * Real.sqrt γ * ∑ a ∈ Finset.range (j + 1), outN d φ a rev ξ ∧
        bracketAt H0 E γ (fun d' => outN d' φ j rev ξ) Z s ≤
          C * γ * (outN d φ j rev ξ ^ 2 +
            outN d φ j rev ξ * ∑ a ∈ Finset.range (j + 1),
              Real.sqrt (outF d φ a rev ξ)) := by
  choose Cm hCm hmom using fun a : ℕ => moment_kernel KV a
  set M : ℕ → ℝ := fun a => Cm a * Real.sqrt (2 * max KJ 0) with hM
  have hM0 : ∀ a, 0 ≤ M a := fun a => mul_nonneg (hCm a).le (Real.sqrt_nonneg _)
  set S1 := ((j : ℝ) + 2) * ∑ k ∈ Finset.range j, (j.choose (k + 1) : ℝ) ^ 2 * M (k + 1)
    with hS1
  have hS10 : 0 ≤ S1 := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (hM0 _))
  refine ⟨S1 + 1, by positivity, ?_⟩
  intro gp sc δ Amin hsc hq0 hq1 hjk
  obtain ⟨Cd, hCd, hdr⟩ := rateN_main gp sc δ Amin KV KJ hsc ⟨hq0, hq1⟩ j hjk
    (1 + (j : ℝ) / 2 + S1) (by positivity)
  obtain ⟨Cb, hCb, hbr⟩ := rateN_bracket gp sc δ Amin KV KJ hsc ⟨hq0, hq1⟩ j hjk
  refine ⟨Cd + Cb, by positivity, ?_⟩
  intro l _ H0 E γ s Z G hN d hd φ hφ rev ξ
  have hγ := hN.width.1.le
  obtain ⟨-, -, -, -, hy, hm, hβ⟩ := rateN_ward hN.sym hN.width.1 hN.dom hd
  have hMbound : ∀ k < j, ∀ z, ∑ i, l2sq ((cOp d φ (k + 1) rev * diagonal (d.Zdir i)) *ᵥ z) ≤
      M (k + 1) * l2sq z := by
    intro k hk z
    refine (noise_bare hN.sym hN.width.1 hN.dom hd hφ (k + 1) rev z).trans ?_
    rw [ite_eq_right (Nat.succ_ne_zero k)]
    refine mul_le_mul_of_nonneg_right ?_ (rateN_l2sq_nonneg _)
    have hmass : ∀ a, ∀ R : ℝ, 1 ≤ R →
        ∑ b, (if d.rho a b ≤ R then d.mass b else 0) ≤ KV * R ^ 2 := by
      rw [hd]
      exact hN.mass
    have hJ : d.J 0 ≤ KJ ∧ d.J ν ≤ KJ := by
      rw [hd]
      exact hN.moments
    refine (hmom (k + 1) l d ν hm (div_pos hβ hm).le (by omega) hmass).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (hCm _).le
    have := le_max_left KJ 0
    linarith [hJ.1, hJ.2]
  have h0 : ∀ z, ∑ i, l2sq ((cOp d φ 0 rev * diagonal (d.Zdir i)) *ᵥ z) ≤ l2sq z := fun z =>
    (rateN_zero hN.sym hN.width.1 hN.dom hd φ rev z).le
  have hbare := rateN_bare d φ j hj rev ξ M hM0 h0 hMbound
  rw [← hS1] at hbare
  set S := ∑ a ∈ Finset.range (j + 1), outN d φ a rev ξ with hS
  set T := ∑ a ∈ Finset.range j, outN d φ a rev ξ with hT
  set P := outN d φ j rev ξ with hP
  have hP0 : 0 ≤ P := rateN_l2sq_nonneg _
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => rateN_l2sq_nonneg _
  have hST : S = T + P := Finset.sum_range_succ _ _
  have hS0 : 0 ≤ S := by
    rw [hST]
    exact add_nonneg hT0 hP0
  have hbS : (1 + (j : ℝ) / 2) * P + S1 * T ≤ (1 + (j : ℝ) / 2 + S1) * S := by
    have h1 : 0 ≤ (1 + (j : ℝ) / 2) * T := mul_nonneg (by positivity) hT0
    have h2 : 0 ≤ S1 * P := mul_nonneg hS10 hP0
    rw [hST]
    nlinarith
  refine ⟨?_, ?_⟩
  · have h := abs_le.1 (hdr l ν H0 E γ s Z G hN d hd φ hφ rev ξ (hbare.trans hbS))
    have h1 : 0 ≤ Cb * Real.sqrt γ * S :=
      mul_nonneg (mul_nonneg hCb.le (Real.sqrt_nonneg _)) hS0
    rw [← hP, ← hS] at h
    nlinarith [h.2, hbare]
  · refine (hbr l ν H0 E γ s Z G hN d hd φ hφ rev ξ).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hCd.le) hγ) (add_nonneg (sq_nonneg _)
        (mul_nonneg hP0 (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)))

/-- (16.3) [eq:F60], second line, under provisional ceilings `N_d ≤ H_dB`, `F_d ≤ H_dB²`, `d ≤ j`:
the drift error is at most `CB/√u` and the bracket rate at most `CB²/u`. -/
theorem srcN_rate_ceil (KV KJ : ℝ) (j ν : ℕ) (hj : 1 ≤ j) (hν : 2 * j + 2 ≤ ν) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ), sc.Valid δ Amin →
    0 ≤ gp.q → gp.q < 1 → j + 3 ≤ sc.k → ∀ H : ℕ → ℝ, ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ φ : Site l → ℝ, IsLip φ →
    ∀ (rev : Bool) (ξ : Site l → ℂ) (B : ℝ), 0 ≤ B →
      (∀ a ≤ j, outN d φ a rev ξ ≤ H a * B ∧
        outF d φ a rev ξ ≤ H a * B ^ 2) →
      genAt H0 E γ (fun d' => outN d' φ j rev ξ) Z s ≤
          -((j : ℝ) / 2) * outN d φ j rev ξ +
            C1 * (∑ a ∈ Finset.range j, outN d φ a rev ξ) +
            C * Real.sqrt γ * B ∧
        bracketAt H0 E γ (fun d' => outN d' φ j rev ξ) Z s ≤ C * γ * B ^ 2 := by
  obtain ⟨C1, hC1, h⟩ := srcN_rate KV KJ j ν hj hν
  refine ⟨C1, hC1, fun gp sc δ Amin hsc hq0 hq1 hjk H => ?_⟩
  obtain ⟨C, hC, hr⟩ := h gp sc δ Amin hsc hq0 hq1 hjk
  set A1 := ∑ a ∈ Finset.range (j + 1), |H a| with hA1
  set A2 := ∑ a ∈ Finset.range (j + 1), Real.sqrt |H a| with hA2
  have hA10 : 0 ≤ A1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA20 : 0 ≤ A2 := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  refine ⟨C * (A1 + |H j| ^ 2 + |H j| * A2 + 1), by positivity, ?_⟩
  intro l _ H0 E γ s Z G hN d hd φ hφ rev ξ B hB hceil
  have hγ := hN.width.1.le
  obtain ⟨hdr, hbr⟩ := hr l H0 E γ s Z G hN d hd φ hφ rev ξ
  have hNa : ∀ a ∈ Finset.range (j + 1), outN d φ a rev ξ ≤ |H a| * B := fun a ha =>
    (hceil a (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))).1.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) hB)
  have hS : ∑ a ∈ Finset.range (j + 1), outN d φ a rev ξ ≤ A1 * B := by
    rw [hA1, Finset.sum_mul]
    exact Finset.sum_le_sum hNa
  have hFa : ∑ a ∈ Finset.range (j + 1), Real.sqrt (outF d φ a rev ξ) ≤ A2 * B := by
    rw [hA2, Finset.sum_mul]
    refine Finset.sum_le_sum fun a ha => ?_
    have h1 : outF d φ a rev ξ ≤ |H a| * B ^ 2 :=
      (hceil a (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))).2.trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
    refine (Real.sqrt_le_sqrt h1).trans_eq ?_
    rw [Real.sqrt_mul (abs_nonneg _), Real.sqrt_sq hB]
  set P := outN d φ j rev ξ with hP
  have hP0 : 0 ≤ P := rateN_l2sq_nonneg _
  have hPj : P ≤ |H j| * B := hNa j (Finset.self_mem_range_succ j)
  have hHj : 0 ≤ |H j| := abs_nonneg _
  refine ⟨hdr.trans (add_le_add le_rfl ?_), hbr.trans ?_⟩
  · have h1 : A1 ≤ A1 + |H j| ^ 2 + |H j| * A2 + 1 := by
      have := mul_nonneg hHj hA20
      nlinarith [sq_nonneg |H j|]
    refine (mul_le_mul_of_nonneg_left hS (mul_nonneg hC.le (Real.sqrt_nonneg _))).trans ?_
    calc C * Real.sqrt γ * (A1 * B) = C * A1 * Real.sqrt γ * B := by ring
      _ ≤ C * (A1 + |H j| ^ 2 + |H j| * A2 + 1) * Real.sqrt γ * B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 hC.le) (Real.sqrt_nonneg _)) hB
  · have h1 : P ^ 2 + P * ∑ a ∈ Finset.range (j + 1), Real.sqrt (outF d φ a rev ξ) ≤
        (|H j| ^ 2 + |H j| * A2) * B ^ 2 := by
      have h2 := pow_le_pow_left₀ hP0 hPj 2
      have h3 := mul_le_mul hPj hFa (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
        (mul_nonneg hHj hB)
      nlinarith
    have h4 : |H j| ^ 2 + |H j| * A2 ≤ A1 + |H j| ^ 2 + |H j| * A2 + 1 := by linarith
    refine (mul_le_mul_of_nonneg_left h1 (mul_nonneg hC.le hγ)).trans ?_
    calc C * γ * ((|H j| ^ 2 + |H j| * A2) * B ^ 2)
        = C * (|H j| ^ 2 + |H j| * A2) * γ * B ^ 2 := by ring
      _ ≤ C * (A1 + |H j| ^ 2 + |H j| * A2 + 1) * γ * B ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h4 hC.le) hγ) (sq_nonneg _)

end AndersonEdge
