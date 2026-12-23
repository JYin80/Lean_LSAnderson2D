module

public import Anderson2D.Source.Defs
public import Anderson2D.Stage.AsmStmts
public import Anderson2D.Return.Lists
public import Anderson2D.Stage.Scalar

/-!
# The two drift estimates

(16.7) [pa:ito] of Proposition 12 [pa:prop] at one state.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Lists
open Anderson2D.Fourier (freeKernel)

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-! ### Finite sums -/

/-- The `ℓ²` bound of a matrix passes to its transpose. -/
private theorem dr_transpose {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ) {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ v : κ → ℂ, ∑ x, ‖(M *ᵥ v) x‖ ^ 2 ≤ t * ∑ i, ‖v i‖ ^ 2) (b : ι → ℂ) :
    ∑ i, ‖∑ x, b x * M x i‖ ^ 2 ≤ t * ∑ x, ‖b x‖ ^ 2 := by
  set a : κ → ℂ := fun i => star (∑ x, b x * M x i) with ha
  have hna : ∀ i, ‖∑ x, b x * M x i‖ = ‖a i‖ := fun i => by rw [ha]; exact (norm_star _).symm
  simp only [hna]
  set N := ∑ i, ‖a i‖ ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB0 : 0 ≤ ∑ x, ‖b x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e : (N : ℂ) = ∑ x, b x * (M *ᵥ a) x := by
    have e1 : ∀ i, ((‖a i‖ ^ 2 : ℝ) : ℂ) = ∑ x, b x * M x i * a i := fun i => by
      rw [← Finset.sum_mul]
      have : ∑ x, b x * M x i = star (a i) := by rw [ha]; exact (star_star _).symm
      rw [this, Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    rw [hN]
    push_cast at e1 ⊢
    simp only [e1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h1 : N ≤ ∑ x, ‖b x‖ * ‖(M *ᵥ a) x‖ := by
    have : N = ‖(N : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hN0]
    rw [this, e]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _)
  have h2 : N * N ≤ (t * ∑ x, ‖b x‖ ^ 2) * N := by
    calc N * N = N ^ 2 := by ring
      _ ≤ (∑ x, ‖b x‖ * ‖(M *ᵥ a) x‖) ^ 2 := pow_le_pow_left₀ hN0 h1 2
      _ ≤ (∑ x, ‖b x‖ ^ 2) * ∑ x, ‖(M *ᵥ a) x‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (∑ x, ‖b x‖ ^ 2) * (t * N) := mul_le_mul_of_nonneg_left (h a) hB0
      _ = _ := by ring
  rcases hN0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg ht hB0
  · exact le_of_mul_le_mul_right h2 h0

/-- Cauchy–Schwarz with a pointwise factorization. -/
private theorem dr_cs {ι : Type*} [Fintype ι] (g r p e : ι → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hp : ∀ x, 0 ≤ p x) (he : ∀ x, 0 ≤ e x) (h : ∀ x, r x ^ 2 ≤ p x * e x) :
    ∑ x, g x * r x ≤ Real.sqrt ((∑ x, g x * p x) * ∑ x, g x * e x) := by
  refine Real.le_sqrt_of_sq_le ?_
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => mul_nonneg (hg x) (hp x))
    (fun x _ => mul_nonneg (hg x) (he x)) fun x _ => ?_
  calc (g x * r x) ^ 2 = g x ^ 2 * r x ^ 2 := by ring
    _ ≤ g x ^ 2 * (p x * e x) := mul_le_mul_of_nonneg_left (h x) (sq_nonneg _)
    _ = _ := by ring

/-- The row pairing is bounded by the row norms. -/
private theorem dr_pair {κ : Type*} [Fintype κ] (a b : κ → ℂ) :
    ‖∑ i, star (a i) * b i‖ ^ 2 ≤ (∑ i, ‖a i‖ ^ 2) * ∑ i, ‖b i‖ ^ 2 := by
  have h1 : ‖∑ i, star (a i) * b i‖ ≤ ∑ i, ‖a i‖ * ‖b i‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => by rw [norm_mul, norm_star])
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- The expansion of a square sum, with the cross term in the norms. -/
private theorem dr_add_sq {κ : Type*} [Fintype κ] (a b : κ → ℂ) :
    ∑ i, ‖a i + b i‖ ^ 2 ≤
      (∑ i, ‖a i‖ ^ 2) + 2 * (∑ i, ‖a i‖ * ‖b i‖) + ∑ i, ‖b i‖ ^ 2 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans_eq (by ring)

/-! ### The state -/

/-- The Ward identities of a positive solution, from `C⁻¹ = L − i`. -/
private theorem dr_ward (d : RespData l) (hd : SrcRoot d) :
    (∀ x, 0 < jumpW d x) ∧ (∀ a b, d.C a b = d.C b a) ∧
      d.C - d.Cᴴ = (2 * Complex.I) • (d.Cᴴ * d.C) ∧
      ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = jumpW d x := by
  obtain ⟨-, hβ, hy, hν, hL, hC⟩ := hd
  set A : Matrix (Site l) (Site l) ℂ :=
    (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) with hA
  have hdet : IsUnit d.C.det := by
    by_contra h
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h] at hC
    have := congrArg Complex.im (congrFun (congrFun hC 0) 0)
    simp [hA] at this
  have hAC : A * d.C = 1 := by rw [← hC]; exact nonsing_inv_mul _ hdet
  have hAT : Aᵀ = A := by
    rw [hA, transpose_sub, transpose_smul, transpose_one, ← transpose_map, hL.eq]
  have hAH : Aᴴ - A = (2 * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ) := by
    ext a b
    have hs : realL d b a = realL d a b := hL.apply a b
    by_cases h : a = b
    · subst h
      simp [hA]
      ring
    · simp [hA, h, hs]
  have hsym : d.Cᵀ = d.C := by
    have h1 : d.Cᵀ * A = 1 := by
      rw [← transpose_one, ← hAC, transpose_mul, hAT]
    calc d.Cᵀ = d.Cᵀ * (A * d.C) := by rw [hAC, Matrix.mul_one]
      _ = d.C := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hskew : d.C - d.Cᴴ = (2 * Complex.I) • (d.Cᴴ * d.C) := by
    have h1 : d.Cᴴ * Aᴴ = 1 := by rw [← conjTranspose_mul, hAC, conjTranspose_one]
    have h2 : d.Cᴴ * (Aᴴ - A) * d.C = d.C - d.Cᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, h1, Matrix.one_mul, Matrix.mul_assoc, hAC,
        Matrix.mul_one]
    rw [← h2, hAH, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hs : ∀ a b, d.C a b = d.C b a := fun a b => (congrFun (congrFun hsym a) b).symm
  refine ⟨fun x => mul_pos hβ (pow_pos (hy x) 2), hs, hskew, fun x => ?_⟩
  have h1 := congrArg Complex.im (congrFun (congrFun hskew x) x)
  have h2 : (d.Cᴴ * d.C) x x = ((∑ z, ‖d.C x z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply]
    push_cast
    exact Finset.sum_congr rfl fun z _ => by
      rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul', hs z x]
  have h3 : (d.C x x).im = jumpW d x := by
    have hsq : (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
    have hCa : d.C x x = ((d.β * d.y x : ℝ) : ℂ) * d.ν x := by
      simp only [RespData.C, of_apply, ← hν]
      push_cast
      linear_combination (d.β : ℂ) * d.ν x * hsq
    rw [hCa, Complex.im_ofReal_mul]
    change d.β * d.y x * d.y x = d.β * d.y x ^ 2
    ring
  rw [Matrix.sub_apply, Matrix.smul_apply, h2, conjTranspose_apply, smul_eq_mul] at h1
  simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.mul_im, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
    Complex.im_ofNat] at h1
  rw [← h3]
  linarith

/-- The Gram of `U = RGS` is `𝒜 = Sᵀ(Im G)S`. -/
private theorem dr_gram (d : RespData l) (hd : SrcRoot d) (S : Matrix (Site l) (Fin kk) ℝ)
    (i j : Fin kk) : ∑ x, star (srcU d S x i) * srcU d S x j = (srcGram d S i j : ℂ) := by
  obtain ⟨-, hs, hskew, -⟩ := dr_ward d hd
  obtain ⟨-, hβ, hy, -, -, -⟩ := hd
  set r : Site l → ℝ := fun x => Real.sqrt (d.β * d.y x) with hr
  have hr0 : ∀ x, (r x : ℂ) ≠ 0 := fun x =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hβ (hy x))).ne'
  have hCr : ∀ a b, d.C a b = r a * d.G a b * r b := fun a b => by
    have hsq : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    simp only [hr, RespData.C, of_apply, Real.sqrt_mul hβ.le]
    push_cast
    linear_combination -(Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ) * hsq
  have hGs : ∀ a b, d.G a b = d.G b a := fun a b => by
    have := hs a b
    rw [hCr, hCr] at this
    have h2 : (r a * r b : ℂ) * d.G a b = (r a * r b : ℂ) * d.G b a := by
      linear_combination this
    exact mul_left_cancel₀ (mul_ne_zero (hr0 a) (hr0 b)) h2
  have hW : ∀ a b, ∑ x, star (r x * d.G x a) * (r x * d.G x b) = ((d.G a b).im : ℂ) :=
    fun a b => by
    have h1 := congrFun (congrFun hskew a) b
    rw [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, Matrix.mul_apply,
      smul_eq_mul] at h1
    simp only [conjTranspose_apply, hCr, star_mul', Complex.star_def, Complex.conj_ofReal] at h1
    have h2 : d.G b a = d.G a b := hGs b a
    have h3 : d.G a b - (starRingEnd ℂ) (d.G a b) = 2 * Complex.I * ((d.G a b).im : ℂ) := by
      rw [Complex.sub_conj]; push_cast; ring
    have h4 : (r a * r b * (2 * Complex.I) : ℂ) *
        ∑ x, star (r x * d.G x a) * (r x * d.G x b) =
        (r a * r b * (2 * Complex.I) : ℂ) * ((d.G a b).im : ℂ) := by
      have h5 : ∑ x, (r x : ℂ) * (starRingEnd ℂ) (d.G x a) * r a * (r x * d.G x b * r b) =
          (r a * r b : ℂ) * ∑ x, star (r x * d.G x a) * (r x * d.G x b) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
        ring
      rw [h5, h2] at h1
      linear_combination -h1 + (r a * r b : ℂ) * h3
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (hr0 a) (hr0 b))
      (mul_ne_zero two_ne_zero Complex.I_ne_zero)) h4
  have hU : ∀ x i, srcU d S x i = ∑ a, (r x * d.G x a) * (S a i : ℂ) := fun x i => by
    rw [srcU, Matrix.mul_apply]
    simp only [diagonal_mul, map_apply, hr]
  have e : (srcGram d S i j : ℂ) = ∑ b, ∑ a, (S a i : ℂ) * ((d.G a b).im : ℂ) * (S b j : ℂ) := by
    simp only [srcGram, Matrix.mul_apply, transpose_apply, map_apply, Finset.sum_mul]
    push_cast
    rfl
  rw [e]
  simp only [← hW, hU, star_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun b a => (S a i : ℂ) * (∑ x, star (r x * d.G x a) * (r x * d.G x b)) * (S b j : ℂ))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

/-- `‖U‖² ≤ 2` from `𝒜 ≤ 2` on real vectors. -/
private theorem dr_U (d : RespData l) (hd : SrcRoot d) (S : Matrix (Site l) (Fin kk) ℝ)
    (hA : ∀ v : Fin kk → ℝ, v ⬝ᵥ (srcGram d S *ᵥ v) ≤ 2 * ∑ j, v j ^ 2) (v : Fin kk → ℂ) :
    ∑ x, ‖(srcU d S *ᵥ v) x‖ ^ 2 ≤ 2 * ∑ i, ‖v i‖ ^ 2 := by
  have e : ((∑ x, ‖(srcU d S *ᵥ v) x‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, (srcGram d S i j : ℂ) * (star (v i) * v j) := by
    push_cast
    have e1 : ∀ x, ((‖(srcU d S *ᵥ v) x‖ : ℂ)) ^ 2 =
        ∑ i, ∑ j, star (srcU d S x i) * srcU d S x j * (star (v i) * v j) := fun x => by
      rw [← Complex.conj_mul', ← Complex.star_def, mulVec, dotProduct, star_sum,
        Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul']
      ring
    simp only [e1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← dr_gram d hd S i j, Finset.sum_mul]
  have e2 := congrArg Complex.re e
  rw [Complex.ofReal_re] at e2
  have e3 : ∑ x, ‖(srcU d S *ᵥ v) x‖ ^ 2 =
      (fun i => (v i).re) ⬝ᵥ (srcGram d S *ᵥ fun i => (v i).re) +
        (fun i => (v i).im) ⬝ᵥ (srcGram d S *ᵥ fun i => (v i).im) := by
    rw [e2]
    simp only [Complex.re_sum, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib,
      Complex.re_ofReal_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [e3]
  refine (add_le_add (hA _) (hA _)).trans_eq ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- `|𝒬_xz| = |C_xz|²/w_x`, and `ξ(j)_z = T_zj/√w_z` with `T = (1 − Q)⁻¹`; the equation
`ξ = Z + 𝒬ξ`. -/
private theorem dr_xi_form (d : RespData l) (hd : SrcRoot d)
    (hu : IsUnit (1 - analyticQ d.G d.β).det) :
    (∀ x z, ‖d.Qd x z‖ = ‖d.C x z‖ ^ 2 / jumpW d x) ∧
    (∀ j z, d.ξ j z = ((Real.sqrt (jumpW d z) : ℝ) : ℂ)⁻¹ * (1 - analyticQ d.G d.β)⁻¹ z j) ∧
    ∀ j z, d.ξ j z = (if z = j then ((Real.sqrt (jumpW d z) : ℝ) : ℂ)⁻¹ else 0) +
      ∑ b, d.Qd z b * d.ξ j b := by
  obtain ⟨hm, hβ, hy, -, -, -⟩ := hd
  set T := (1 - analyticQ d.G d.β)⁻¹ with hT
  have hy0 : ∀ x, (d.y x : ℂ) ≠ 0 := fun x => Complex.ofReal_ne_zero.2 (hy x).ne'
  have hmc : ∀ x, d.m * d.mass x = jumpW d x := fun x => by
    rw [RespData.mass, RespData.h, jumpW]; field_simp
  have hsw : ∀ x, Real.sqrt (jumpW d x) = Real.sqrt d.β * d.y x := fun x => by
    rw [jumpW, Real.sqrt_mul hβ.le, Real.sqrt_sq (hy x).le]
  have hsβ : (Real.sqrt d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hβ).ne'
  set Y : Matrix (Site l) (Site l) ℂ := diagonal fun a => (d.y a : ℂ) with hY
  set Yi : Matrix (Site l) (Site l) ℂ := diagonal fun a => (d.y a : ℂ)⁻¹ with hYi
  have hYY : Y * Yi = 1 := by
    rw [hY, hYi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    exact mul_inv_cancel₀ (hy0 a)
  have hYY' : Yi * Y = 1 := by
    rw [hY, hYi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    exact inv_mul_cancel₀ (hy0 a)
  have hQ : 1 - d.Qd = Yi * (1 - analyticQ d.G d.β) * Y := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hYY']
    congr 1
    ext a b
    rw [hY, hYi, mul_diagonal, diagonal_mul]
    simp only [RespData.Qd, analyticQ, of_apply]
    push_cast
    ring
  have hr : (1 - d.Qd) * (Yi * T * Y) = 1 := by
    calc (1 - d.Qd) * (Yi * T * Y) =
        Yi * ((1 - analyticQ d.G d.β) * (Y * Yi) * T) * Y := by
          rw [hQ]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hYY, Matrix.mul_one, hT, mul_nonsing_inv _ hu, Matrix.mul_one, hYY']
  have hS : d.S = Yi * T * Y := Matrix.inv_eq_right_inv hr
  have hξ : ∀ j z, d.ξ j z = d.S z j * ((Real.sqrt (jumpW d j) : ℝ) : ℂ)⁻¹ := fun j z => by
    rw [RespData.ξ, mulVec, dotProduct, Finset.sum_eq_single j]
    · simp [RespData.Zdir, hmc]
    · intro b _ hb
      simp [RespData.Zdir, hb]
    · exact fun h => absurd (Finset.mem_univ j) h
  refine ⟨fun x z => ?_, fun j z => ?_, fun j z => ?_⟩
  · have h1 : ‖d.C x z‖ ^ 2 = d.β ^ 2 * d.y x * d.y z * ‖d.G x z‖ ^ 2 := by
      simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
        sq_abs, Real.sq_sqrt (hy x).le, Real.sq_sqrt (hy z).le]
      ring
    have h2 : ‖d.Qd x z‖ = d.β * ‖d.G x z‖ ^ 2 * (d.y z / d.y x) := by
      simp only [RespData.Qd, of_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hβ, abs_of_pos (div_pos (hy z) (hy x))]
    have := (hy x).ne'
    rw [h1, h2, jumpW]
    field_simp
  · rw [hξ, hS, hY, hYi, mul_diagonal, diagonal_mul, hsw, hsw]
    push_cast
    have := hy0 j
    have := hy0 z
    field_simp
  · have h1 : d.S = 1 + d.Qd * d.S := by
      have : (1 - d.Qd) * d.S = 1 := by rw [hS]; exact hr
      rw [Matrix.sub_mul, Matrix.one_mul] at this
      rw [← this]; abel
    have h2 : d.S z j = (if z = j then 1 else 0) + ∑ b, d.Qd z b * d.S b j := by
      conv_lhs => rw [h1]
      rw [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
    simp only [hξ]
    rw [h2, add_mul, Finset.sum_mul]
    congr 1
    · by_cases h : z = j
      · simp [h]
      · simp [h]
    · exact Finset.sum_congr rfl fun b _ => by ring

/-- The covariance bound of the noise: `Σ_j|Σ_z a_zξ(j)_z|² ≤ C₁²Σ_z|a_z|²/w_z`. -/
private theorem dr_xi (d : RespData l) (hd : SrcRoot d) {C₁ : ℝ}
    (hu : IsUnit (1 - analyticQ d.G d.β).det) (hC : OpNormLe (1 - analyticQ d.G d.β)⁻¹ C₁)
    (a : Site l → ℂ) :
    ∑ j, ‖∑ z, a z * d.ξ j z‖ ^ 2 ≤ C₁ ^ 2 * ∑ z, ‖a z‖ ^ 2 / jumpW d z := by
  have hw := (dr_ward d hd).1
  have h := dr_transpose _ (sq_nonneg C₁) hC fun z => a z * ((Real.sqrt (jumpW d z) : ℝ) : ℂ)⁻¹
  simp only [(dr_xi_form d hd hu).2.1]
  refine (le_of_eq ?_).trans (h.trans_eq ?_)
  · simp only [mul_assoc]
  · congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
      Real.sq_sqrt (hw z).le, div_eq_mul_inv]

/-- `Σ_z c_zD_xz² ≤ J₀`. -/
private theorem dr_J (d : RespData l) (x : Site l) : ∑ z, d.mass z * d.D x z ^ 2 ≤ d.J 0 := by
  have h := le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
    (Set.finite_range _).bddAbove x
  refine (le_of_eq ?_).trans h
  exact Finset.sum_congr rfl fun z _ => by rw [mul_zero, pow_zero, mul_one]

/-- `Σ_j|(𝒬ξ(j))_z|² ≤ C₁²ε`. -/
private theorem dr_xi_rest (d : RespData l) (hd : SrcRoot d) {C₁ : ℝ}
    (hu : IsUnit (1 - analyticQ d.G d.β).det) (hC : OpNormLe (1 - analyticQ d.G d.β)⁻¹ C₁)
    (z : Site l) : ∑ j, ‖∑ b, d.Qd z b * d.ξ j b‖ ^ 2 ≤ C₁ ^ 2 * (d.J 0 / d.m) := by
  have hw := (dr_ward d hd).1
  have hm := hd.1
  refine (dr_xi d hd hu hC fun b => d.Qd z b).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (dr_J d z) hm.le)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hmc : ∀ x, d.mass x = jumpW d x / d.m := fun x => by
    rw [RespData.mass, RespData.h, jumpW]; ring
  have := (hw z).ne'
  have := (hw b).ne'
  rw [(dr_xi_form d hd hu).1, RespData.D, hmc, hmc]
  field_simp

/-! ### The row norms -/

/-- `‖U_x‖² = w_xφ_x`. -/
private theorem dr_row (d : RespData l) (hd : SrcRoot d) (S : Matrix (Site l) (Fin kk) ℝ)
    (x : Site l) : ∑ i, ‖srcU d S x i‖ ^ 2 = jumpW d x * srcPhi d S x := by
  rw [srcPhi, mul_div_cancel₀ _ ((dr_ward d hd).1 x).ne']

/-- `φ ≥ 0`. -/
private theorem dr_phi_nonneg (d : RespData l) (hd : SrcRoot d) (S : Matrix (Site l) (Fin kk) ℝ)
    (x : Site l) : 0 ≤ srcPhi d S x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) ((dr_ward d hd).1 x).le

/-- `c_x = w_x/K`. -/
private theorem dr_mass (d : RespData l) (x : Site l) : d.mass x = jumpW d x / d.m := by
  rw [RespData.mass, RespData.h, jumpW]; ring

/-- `Σ_x‖U_x‖² ≤ 2k`. -/
private theorem dr_hs (d : RespData l) (hd : SrcRoot d) (S : Matrix (Site l) (Fin kk) ℝ)
    (hA : ∀ v : Fin kk → ℝ, v ⬝ᵥ (srcGram d S *ᵥ v) ≤ 2 * ∑ j, v j ^ 2) :
    ∑ x, ∑ i, ‖srcU d S x i‖ ^ 2 ≤ 2 * kk := by
  rw [Finset.sum_comm]
  have h : ∀ i, ∑ x, ‖srcU d S x i‖ ^ 2 ≤ 2 := fun i => by
    have h1 := dr_U d hd S hA (Pi.single i 1)
    have h2 : ∑ j, ‖(Pi.single i (1 : ℂ) : Fin kk → ℂ) j‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single i] <;> simp +contextual
    rw [h2, mul_one] at h1
    simpa only [mulVec_single_one, col_apply] using h1
  refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- `Σ_xc_xφ_x ≤ 2μ`. -/
private theorem dr_mass_phi (d : RespData l) (hd : SrcRoot d) (S : Matrix (Site l) (Fin kk) ℝ)
    (hA : ∀ v : Fin kk → ℝ, v ⬝ᵥ (srcGram d S *ᵥ v) ≤ 2 * ∑ j, v j ^ 2) :
    ∑ x, d.mass x * srcPhi d S x ≤ 2 * (kk / d.m) := by
  have h := div_le_div_of_nonneg_right (dr_hs d hd S hA) hd.1.le
  rw [Finset.sum_div] at h
  refine (le_of_eq ?_).trans (h.trans_eq (by ring))
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dr_row d hd, dr_mass]
  ring

/-- `⟨φ, 𝒫φ⟩_c ≤ I`. -/
private theorem dr_contract (d : RespData l) (hd : SrcRoot d) (S : Matrix (Site l) (Fin kk) ℝ) :
    ∑ x, d.mass x * srcPhi d S x * (pKer d *ᵥ srcPhi d S) x ≤ srcI d S := by
  obtain ⟨hw, hs, -, hrow⟩ := dr_ward d hd
  have hm := hd.1
  set φ := srcPhi d S with hφ
  have hP : ∀ x z, d.mass x * pKer d x z = ‖d.C x z‖ ^ 2 / d.m := fun x z => by
    have := (hw x).ne'
    have := (hw z).ne'
    rw [pKer, of_apply, RespData.P, RespData.D, dr_mass, dr_mass]
    field_simp
  have h1 : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 / d.m * φ x ^ 2 = d.mass x * φ x ^ 2 := fun x => by
    rw [← Finset.sum_mul, ← Finset.sum_div, hrow, dr_mass]
  have h2 : ∑ x, ∑ z, ‖d.C x z‖ ^ 2 / d.m * φ z ^ 2 = srcI d S := by
    rw [Finset.sum_comm, srcI]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← h1]
    exact Finset.sum_congr rfl fun z _ => by rw [hs z x]
  have h3 : ∑ x, ∑ z, ‖d.C x z‖ ^ 2 / d.m * φ x ^ 2 = srcI d S :=
    Finset.sum_congr rfl fun x _ => h1 x
  have h4 : ∑ x, d.mass x * φ x * (pKer d *ᵥ φ) x ≤
      ∑ x, ∑ z, (‖d.C x z‖ ^ 2 / d.m * φ x ^ 2 + ‖d.C x z‖ ^ 2 / d.m * φ z ^ 2) / 2 := by
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    calc d.mass x * φ x * (pKer d x z * φ z) = d.mass x * pKer d x z * (φ x * φ z) := by ring
      _ = ‖d.C x z‖ ^ 2 / d.m * (φ x * φ z) := by rw [hP]
      _ ≤ ‖d.C x z‖ ^ 2 / d.m * ((φ x ^ 2 + φ z ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (φ x - φ z)]) (by positivity)
      _ = _ := by ring
  refine h4.trans_eq ?_
  simp only [← Finset.sum_div, Finset.sum_add_distrib]
  rw [h2, h3]
  ring

/-! ### The first line -/

/-- The noise of the row `x`: `Σ_j‖N(j)_x‖²/w_x ≤ (𝒫φ)_x + 2q + 2C₁²ε` with
`q² ≤ 2C₁²ε(𝒫φ)_x`. -/
private theorem dr_noise (d : RespData l) (hd : SrcRoot d) (S : Matrix (Site l) (Fin kk) ℝ)
    {C₁ : ℝ} (hu : IsUnit (1 - analyticQ d.G d.β).det)
    (hC : OpNormLe (1 - analyticQ d.G d.β)⁻¹ C₁)
    (hA : ∀ v : Fin kk → ℝ, v ⬝ᵥ (srcGram d S *ᵥ v) ≤ 2 * ∑ j, v j ^ 2) (x : Site l) :
    ∃ q : ℝ, q ^ 2 ≤ (pKer d *ᵥ srcPhi d S) x * (2 * C₁ ^ 2 * (d.J 0 / d.m)) ∧
      ∑ j, srcRowRe d (srcN d S j) (srcN d S j) x ≤
        (pKer d *ᵥ srcPhi d S) x + 2 * q + 2 * C₁ ^ 2 * (d.J 0 / d.m) := by
  obtain ⟨hw, hs, -, hrow⟩ := dr_ward d hd
  have hm := hd.1
  set E := 2 * C₁ ^ 2 * (d.J 0 / d.m) with hE
  set r : Site l → Site l → ℂ := fun j z => ∑ b, d.Qd z b * d.ξ j b with hr
  set a : Site l × Fin kk → ℂ := fun p =>
    d.C x p.1 * ((Real.sqrt (jumpW d p.1) : ℝ) : ℂ)⁻¹ * srcU d S p.1 p.2 with ha
  set b : Site l × Fin kk → ℂ := fun p => ∑ z, (d.C x z * r p.1 z) * srcU d S z p.2 with hb
  have hN : ∀ j i, srcN d S j x i = -(a (j, i) + b (j, i)) := fun j i => by
    rw [srcN, Matrix.neg_apply, Matrix.mul_apply]
    congr 1
    simp only [mul_diagonal, ha, hb]
    have e : ∀ z, d.C x z * d.ξ j z * srcU d S z i =
        (if z = j then d.C x z * ((Real.sqrt (jumpW d z) : ℝ) : ℂ)⁻¹ * srcU d S z i else 0) +
          d.C x z * r j z * srcU d S z i := fun z => by
      rw [(dr_xi_form d hd hu).2.2 j z]
      by_cases h : z = j
      · simp only [h, ite_true, hr]; ring
      · simp only [h, ite_false, hr]; ring
    simp only [e]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j]
    simp
  have hRe : ∀ j, srcRowRe d (srcN d S j) (srcN d S j) x =
      (∑ i, ‖a (j, i) + b (j, i)‖ ^ 2) / jumpW d x := fun j => by
    rw [srcRowRe]
    congr 1
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hN, Complex.star_def, Complex.conj_mul', norm_neg]
    norm_cast
  have hsa : ∑ p, ‖a p‖ ^ 2 = jumpW d x * (pKer d *ᵥ srcPhi d S) x := by
    rw [Fintype.sum_prod_type, mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : ∀ i, ‖a (j, i)‖ ^ 2 =
        ‖d.C x j‖ ^ 2 * (jumpW d j)⁻¹ * ‖srcU d S j i‖ ^ 2 := fun i => by
      simp only [ha]
      rw [norm_mul, norm_mul, mul_pow, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        inv_pow, sq_abs, Real.sq_sqrt (hw j).le]
    simp only [e]
    rw [← Finset.mul_sum, dr_row d hd, pKer, of_apply, RespData.P, RespData.D, dr_mass, dr_mass]
    have := (hw x).ne'
    have := (hw j).ne'
    field_simp
  have hsb : ∑ p, ‖b p‖ ^ 2 ≤ jumpW d x * E := by
    rw [Fintype.sum_prod_type]
    calc ∑ j, ∑ i, ‖b (j, i)‖ ^ 2 ≤ ∑ j, 2 * ∑ z, ‖d.C x z * r j z‖ ^ 2 :=
          Finset.sum_le_sum fun j _ =>
            dr_transpose (srcU d S) zero_le_two (dr_U d hd S hA) fun z => d.C x z * r j z
      _ = 2 * ∑ z, ‖d.C x z‖ ^ 2 * ∑ j, ‖r j z‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [norm_mul, mul_pow, Finset.mul_sum]
      _ ≤ 2 * ∑ z, ‖d.C x z‖ ^ 2 * (C₁ ^ 2 * (d.J 0 / d.m)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) zero_le_two
          exact mul_le_mul_of_nonneg_left (dr_xi_rest d hd hu hC z) (sq_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, hrow, hE]; ring
  have hsa0 : 0 ≤ ∑ p, ‖a p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨(∑ p, ‖a p‖ * ‖b p‖) / jumpW d x, ?_, ?_⟩
  · rw [div_pow, div_le_iff₀ (pow_pos (hw x) 2)]
    calc (∑ p, ‖a p‖ * ‖b p‖) ^ 2 ≤ (∑ p, ‖a p‖ ^ 2) * ∑ p, ‖b p‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (∑ p, ‖a p‖ ^ 2) * (jumpW d x * E) := mul_le_mul_of_nonneg_left hsb hsa0
      _ = _ := by rw [hsa]; ring
  · simp only [hRe]
    rw [← Finset.sum_div, ← Fintype.sum_prod_type (f := fun p => ‖a p + b p‖ ^ 2),
      div_le_iff₀ (hw x)]
    refine (dr_add_sq a b).trans ?_
    rw [hsa]
    have e : ((pKer d *ᵥ srcPhi d S) x + 2 * ((∑ p, ‖a p‖ * ‖b p‖) / jumpW d x) + E) *
        jumpW d x = jumpW d x * (pKer d *ᵥ srcPhi d S) x + 2 * (∑ p, ‖a p‖ * ‖b p‖) +
          jumpW d x * E := by
      have := (hw x).ne'
      field_simp
    rw [e]
    linarith

/-- The drift of a row: `(Re⟨U_x, (C𝒱U)_x⟩/w_x)² ≤ 2‖𝒱‖²φ_x`. -/
private theorem dr_drift (d : RespData l) (hd : SrcRoot d) (S : Matrix (Site l) (Fin kk) ℝ)
    (hA : ∀ v : Fin kk → ℝ, v ⬝ᵥ (srcGram d S *ᵥ v) ≤ 2 * ∑ j, v j ^ 2) (x : Site l) :
    srcRowRe d (srcU d S) (d.C * d.Vc * srcU d S) x ^ 2 ≤
      srcPhi d S x * (2 * opNorm d.Vc ^ 2) := by
  obtain ⟨hw, -, -, hrow⟩ := dr_ward d hd
  have h1 : ∑ i, ‖(d.C * d.Vc * srcU d S) x i‖ ^ 2 ≤ 2 * (opNorm d.Vc ^ 2 * jumpW d x) := by
    simp only [Matrix.mul_apply (M := d.C * d.Vc)]
    refine (dr_transpose _ zero_le_two (dr_U d hd S hA) _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    simp only [Matrix.mul_apply]
    refine (dr_transpose _ (sq_nonneg _) (opNormLe_opNorm d.Vc) _).trans_eq ?_
    rw [hrow]
  rw [srcRowRe, div_pow, div_le_iff₀ (pow_pos (hw x) 2)]
  have h2 := dr_pair (srcU d S x) ((d.C * d.Vc * srcU d S) x)
  rw [dr_row d hd] at h2
  have h3 := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm
    (∑ i, star (srcU d S x i) * (d.C * d.Vc * srcU d S) x i)) 2
  rw [sq_abs] at h3
  refine h3.trans (h2.trans ?_)
  refine (mul_le_mul_of_nonneg_left h1
    (mul_nonneg (hw x).le (dr_phi_nonneg d hd S x))).trans_eq (by ring)

/-- `Σ_xz|Π_xz|² ≤ 4k` for `Π = UU*`. -/
private theorem dr_Pi (d : RespData l) (hd : SrcRoot d) (S : Matrix (Site l) (Fin kk) ℝ)
    (hA : ∀ v : Fin kk → ℝ, v ⬝ᵥ (srcGram d S *ᵥ v) ≤ 2 * ∑ j, v j ^ 2) :
    ∑ x, ∑ z, ‖∑ i, star (srcU d S x i) * srcU d S z i‖ ^ 2 ≤ 4 * kk := by
  calc ∑ x, ∑ z, ‖∑ i, star (srcU d S x i) * srcU d S z i‖ ^ 2 ≤
      ∑ x, 2 * ∑ i, ‖srcU d S x i‖ ^ 2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        have h := dr_U d hd S hA fun i => star (srcU d S x i)
        simp only [norm_star] at h
        refine (le_of_eq ?_).trans h
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [mulVec, dotProduct]
        congr 2
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        linarith [dr_hs d hd S hA]

/-- `Σ_xzD_xz|Π_xz|² ≤ 2K²√ε√(μI)`. -/
private theorem dr_DPi (d : RespData l) (hd : SrcRoot d) (S : Matrix (Site l) (Fin kk) ℝ)
    (hA : ∀ v : Fin kk → ℝ, v ⬝ᵥ (srcGram d S *ᵥ v) ≤ 2 * ∑ j, v j ^ 2) :
    ∑ x, ∑ z, d.D x z * ‖∑ i, star (srcU d S x i) * srcU d S z i‖ ^ 2 ≤
      2 * d.m ^ 2 * (Real.sqrt (d.J 0 / d.m) * Real.sqrt (kk / d.m * srcI d S)) := by
  obtain ⟨hw, hs, -, -⟩ := dr_ward d hd
  have hm := hd.1
  set φ := srcPhi d S with hφ
  have hφ0 : ∀ x, 0 ≤ φ x := dr_phi_nonneg d hd S
  have hc0 : ∀ x, 0 ≤ d.mass x := fun x => by rw [dr_mass]; exact (div_pos (hw x) hm).le
  set Q : Site l × Site l → ℝ := fun p =>
    ‖∑ i, star (srcU d S p.1 i) * srcU d S p.2 i‖ ^ 2 with hQ
  have hQ0 : ∀ p, 0 ≤ Q p := fun p => sq_nonneg _
  have h1 := dr_cs Q (fun p => d.D p.1 p.2) (fun _ => 1) (fun p => d.D p.1 p.2 ^ 2) hQ0
    (fun _ => zero_le_one) (fun _ => sq_nonneg _) fun p => by rw [one_mul]
  have hJ0 : 0 ≤ d.J 0 := le_trans
    (Finset.sum_nonneg fun z _ => mul_nonneg (hc0 z) (sq_nonneg _)) (dr_J d 0)
  have hI0 : 0 ≤ srcI d S := Finset.sum_nonneg fun x _ => mul_nonneg (hc0 x) (sq_nonneg _)
  have h2 : ∑ p, Q p * 1 ≤ 4 * kk := by
    simp only [mul_one]
    rw [Fintype.sum_prod_type]
    exact dr_Pi d hd S hA
  have hDs : ∀ x z, d.D x z = d.D z x := fun x z => by
    rw [RespData.D, RespData.D, hs x z]; ring
  have h3 : ∑ p, Q p * d.D p.1 p.2 ^ 2 ≤ d.m ^ 2 * (d.J 0 * srcI d S) := by
    have e1 : ∀ x, ∑ z, d.mass x * d.mass z * d.D x z ^ 2 * φ x ^ 2 ≤
        d.J 0 * (d.mass x * φ x ^ 2) := fun x => by
      calc ∑ z, d.mass x * d.mass z * d.D x z ^ 2 * φ x ^ 2 =
          (∑ z, d.mass z * d.D x z ^ 2) * (d.mass x * φ x ^ 2) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun z _ => by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (dr_J d x) (mul_nonneg (hc0 x) (sq_nonneg _))
    have e2 : ∑ x, ∑ z, d.mass x * d.mass z * d.D x z ^ 2 * φ x ^ 2 ≤ d.J 0 * srcI d S := by
      rw [srcI, Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => e1 x
    have e3 : ∑ x, ∑ z, d.mass x * d.mass z * d.D x z ^ 2 * φ z ^ 2 ≤ d.J 0 * srcI d S := by
      rw [Finset.sum_comm]
      refine (le_of_eq ?_).trans e2
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
      rw [hDs z x]; ring
    have e4 : ∑ p, Q p * d.D p.1 p.2 ^ 2 ≤ ∑ x, ∑ z, d.m ^ 2 *
        ((d.mass x * d.mass z * d.D x z ^ 2 * φ x ^ 2 +
          d.mass x * d.mass z * d.D x z ^ 2 * φ z ^ 2) / 2) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => ?_
      have h := dr_pair (srcU d S x) (srcU d S z)
      rw [dr_row d hd, dr_row d hd] at h
      have hwm : ∀ x, jumpW d x = d.m * d.mass x := fun x => by
        rw [dr_mass, mul_div_cancel₀ _ hm.ne']
      rw [hwm, hwm] at h
      have hpos : 0 ≤ d.m ^ 2 * (d.mass x * d.mass z * d.D x z ^ 2) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (hc0 x) (hc0 z)) (sq_nonneg _))
      calc Q (x, z) * d.D x z ^ 2 ≤
          (d.m * d.mass x * φ x * (d.m * d.mass z * φ z)) * d.D x z ^ 2 :=
            mul_le_mul_of_nonneg_right h (sq_nonneg _)
        _ = d.m ^ 2 * (d.mass x * d.mass z * d.D x z ^ 2) * (φ x * φ z) := by ring
        _ ≤ d.m ^ 2 * (d.mass x * d.mass z * d.D x z ^ 2) * ((φ x ^ 2 + φ z ^ 2) / 2) :=
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (φ x - φ z)]) hpos
        _ = _ := by ring
    refine e4.trans ?_
    simp only [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have h4 : ∑ x, ∑ z, d.D x z * ‖∑ i, star (srcU d S x i) * srcU d S z i‖ ^ 2 =
      ∑ p, Q p * d.D p.1 p.2 := by
    rw [Fintype.sum_prod_type (f := fun p => Q p * d.D p.1 p.2)]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ =>
      mul_comm (d.D x z) (Q (x, z))
  rw [h4]
  refine h1.trans ?_
  rw [← Real.sqrt_mul (div_nonneg hJ0 hm.le)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc (∑ p, Q p * 1) * ∑ p, Q p * d.D p.1 p.2 ^ 2 ≤
      4 * kk * (d.m ^ 2 * (d.J 0 * srcI d S)) :=
        mul_le_mul h2 h3 (Finset.sum_nonneg fun p _ => mul_nonneg (hQ0 p) (sq_nonneg _))
          (by positivity)
    _ = _ := by field_simp; ring

/-- The second Hessian term: `Σ_xc_xΣ_j(2Re⟨U_x, N(j)_x⟩/w_x)² ≤ 8C₁²√ε√(μI)`. -/
private theorem dr_hess (d : RespData l) (hd : SrcRoot d) (S : Matrix (Site l) (Fin kk) ℝ)
    {C₁ : ℝ} (hu : IsUnit (1 - analyticQ d.G d.β).det)
    (hC : OpNormLe (1 - analyticQ d.G d.β)⁻¹ C₁)
    (hA : ∀ v : Fin kk → ℝ, v ⬝ᵥ (srcGram d S *ᵥ v) ≤ 2 * ∑ j, v j ^ 2) :
    ∑ x, d.mass x * ∑ j, (2 * srcRowRe d (srcU d S) (srcN d S j) x) ^ 2 ≤
      8 * C₁ ^ 2 * (Real.sqrt (d.J 0 / d.m) * Real.sqrt (kk / d.m * srcI d S)) := by
  obtain ⟨hw, -, -, -⟩ := dr_ward d hd
  have hm := hd.1
  set Pm : Site l → Site l → ℂ := fun x z => ∑ i, star (srcU d S x i) * srcU d S z i with hPm
  have h1 : ∀ x, d.mass x * ∑ j, (2 * srcRowRe d (srcU d S) (srcN d S j) x) ^ 2 ≤
      4 * C₁ ^ 2 / d.m ^ 2 * ∑ z, d.D x z * ‖Pm x z‖ ^ 2 := fun x => by
    have e1 : ∀ j, ∑ i, star (srcU d S x i) * srcN d S j x i =
        -∑ z, (d.C x z * Pm x z) * d.ξ j z := fun j => by
      have : ∀ i, srcN d S j x i = -∑ z, d.C x z * d.ξ j z * srcU d S z i := fun i => by
        rw [srcN, Matrix.neg_apply, Matrix.mul_apply]
        simp only [mul_diagonal]
      simp only [this, mul_neg, Finset.sum_neg_distrib, hPm, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine congrArg _ (Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => ?_)
      ring
    have e2 : ∀ j, (2 * srcRowRe d (srcU d S) (srcN d S j) x) ^ 2 ≤
        4 / jumpW d x ^ 2 * ‖∑ z, (d.C x z * Pm x z) * d.ξ j z‖ ^ 2 := fun j => by
      rw [srcRowRe, e1, mul_pow, div_pow]
      have h3 := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm
        (-∑ z, (d.C x z * Pm x z) * d.ξ j z)) 2
      rw [sq_abs, norm_neg] at h3
      calc _ = 4 / jumpW d x ^ 2 * (-∑ z, (d.C x z * Pm x z) * d.ξ j z).re ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    have hmx : 0 ≤ d.mass x := by rw [dr_mass]; exact (div_pos (hw x) hm).le
    calc d.mass x * ∑ j, (2 * srcRowRe d (srcU d S) (srcN d S j) x) ^ 2 ≤
        d.mass x * (4 / jumpW d x ^ 2 *
          (C₁ ^ 2 * ∑ z, ‖d.C x z * Pm x z‖ ^ 2 / jumpW d z)) := by
          refine mul_le_mul_of_nonneg_left ?_ hmx
          refine (Finset.sum_le_sum fun j _ => e2 j).trans ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (dr_xi d hd hu hC _) (by positivity)
      _ = _ := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          have := (hw x).ne'
          have := (hw z).ne'
          rw [norm_mul, mul_pow, RespData.D, dr_mass, dr_mass]
          field_simp
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (dr_DPi d hd S hA) (by positivity)).trans_eq ?_
  field_simp
  ring

/-- The first line of (16.7) [pa:ito] with explicit constants. -/
private theorem dr_first (d : RespData l) (hd : SrcRoot d) (S : Matrix (Site l) (Fin kk) ℝ)
    {C₁ : ℝ} (hC₁ : 1 ≤ C₁) (hu : IsUnit (1 - analyticQ d.G d.β).det)
    (hC : OpNormLe (1 - analyticQ d.G d.β)⁻¹ C₁)
    (hA : ∀ v : Fin kk → ℝ, v ⬝ᵥ (srcGram d S *ᵥ v) ≤ 2 * ∑ j, v j ^ 2) :
    driftI d S ≤ -srcI d S + 2 * (∑ x, d.mass x * srcPhi d S x * (pKer d *ᵥ srcPhi d S) x) +
      17 * C₁ ^ 2 * (Real.sqrt (d.J 0 / d.m) + opNorm d.Vc) * Real.sqrt (kk / d.m * srcI d S) +
      17 * C₁ ^ 2 * (d.J 0 / d.m) * (kk / d.m) := by
  obtain ⟨hw, -, -, -⟩ := dr_ward d hd
  have hm := hd.1
  have hc0 : ∀ x, 0 ≤ d.mass x := fun x => by rw [dr_mass]; exact (div_pos (hw x) hm).le
  have hφ0 := dr_phi_nonneg d hd S
  have hJ0 : 0 ≤ d.J 0 := le_trans
    (Finset.sum_nonneg fun z _ => mul_nonneg (hc0 z) (sq_nonneg _)) (dr_J d 0)
  have hI0 : 0 ≤ srcI d S := Finset.sum_nonneg fun x _ => mul_nonneg (hc0 x) (sq_nonneg _)
  have hV0 : 0 ≤ opNorm d.Vc := Real.sInf_nonneg fun _ h => h.1
  choose q hq1 hq2 using dr_noise d hd S hu hC hA
  set φ := srcPhi d S with hφ
  set p := pKer d *ᵥ φ with hp
  set ε := d.J 0 / d.m with hε
  set μ := (kk : ℝ) / d.m with hμ
  set V := opNorm d.Vc with hV
  set I := srcI d S with hI
  have hε0 : 0 ≤ ε := div_nonneg hJ0 hm.le
  have hμ0 : 0 ≤ μ := by positivity
  have hp0 : ∀ x, 0 ≤ p x := fun x => by
    rw [hp, mulVec, dotProduct]
    refine Finset.sum_nonneg fun z _ => mul_nonneg ?_ (hφ0 z)
    rw [pKer, of_apply, RespData.P, RespData.D]
    exact mul_nonneg (hc0 z) (div_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg hm.le (hc0 x)) (hc0 z)))
  have hg0 : ∀ x, 0 ≤ d.mass x * φ x := fun x => mul_nonneg (hc0 x) (hφ0 x)
  have hcφ : ∑ x, d.mass x * φ x ≤ 2 * μ := dr_mass_phi d hd S hA
  have hcφφ : ∑ x, d.mass x * φ x * φ x = I := by
    rw [hI, srcI]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hcp : ∑ x, d.mass x * φ x * p x ≤ I := dr_contract d hd S
  set α : Site l → ℝ := srcRowRe d (srcU d S) (d.C * d.Vc * srcU d S) with hα
  -- the drift
  have T1 : ∑ x, d.mass x * φ x * α x ≤ 2 * V * Real.sqrt (μ * I) := by
    refine (dr_cs _ α φ (fun _ => 2 * V ^ 2) hg0 hφ0 (fun _ => by positivity)
      (dr_drift d hd S hA)).trans ?_
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [hcφφ, ← Finset.sum_mul, mul_pow, Real.sq_sqrt (by positivity)]
    have := mul_le_mul_of_nonneg_left hcφ (show 0 ≤ I * (2 * V ^ 2) by positivity)
    linarith
  -- the cross term of the noise
  have T2 : ∑ x, d.mass x * φ x * q x ≤ 2 * C₁ * (Real.sqrt ε * Real.sqrt (μ * I)) := by
    refine (dr_cs _ q p (fun _ => 2 * C₁ ^ 2 * ε) hg0 hp0 (fun _ => by positivity) hq1).trans ?_
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [← Finset.sum_mul, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hε0, Real.sq_sqrt (by positivity)]
    calc (∑ x, d.mass x * φ x * p x) * ((∑ x, d.mass x * φ x) * (2 * C₁ ^ 2 * ε)) ≤
        I * (2 * μ * (2 * C₁ ^ 2 * ε)) :=
          mul_le_mul hcp (mul_le_mul_of_nonneg_right hcφ (by positivity))
            (mul_nonneg (Finset.sum_nonneg fun x _ => hg0 x) (by positivity)) hI0
      _ = _ := by ring
  have T3 := dr_hess d hd S hu hC hA
  have T4 : ∑ x, d.mass x * φ x * ∑ j, srcRowRe d (srcN d S j) (srcN d S j) x ≤
      (∑ x, d.mass x * φ x * p x) + 2 * (∑ x, d.mass x * φ x * q x) + 4 * C₁ ^ 2 * ε * μ := by
    calc _ ≤ ∑ x, d.mass x * φ x * (p x + 2 * q x + 2 * C₁ ^ 2 * ε) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hq2 x) (hg0 x)
      _ = (∑ x, d.mass x * φ x * p x) + 2 * (∑ x, d.mass x * φ x * q x) +
          (∑ x, d.mass x * φ x) * (2 * C₁ ^ 2 * ε) := by
          rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_right hcφ (show 0 ≤ 2 * C₁ ^ 2 * ε by positivity)
          linarith
  have hD : driftI d S = -I + (4 * (∑ x, d.mass x * φ x * α x) +
      2 * (∑ x, d.mass x * φ x * ∑ j, srcRowRe d (srcN d S j) (srcN d S j) x) +
      ∑ x, d.mass x * ∑ j, (2 * srcRowRe d (srcU d S) (srcN d S j) x) ^ 2) := by
    rw [driftI, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hD]
  set s := Real.sqrt (μ * I) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hes : 0 ≤ Real.sqrt ε * s := mul_nonneg (Real.sqrt_nonneg _) hs0
  have hVs : 0 ≤ V * s := mul_nonneg hV0 hs0
  have hC2 : C₁ ≤ C₁ ^ 2 := by nlinarith
  have hC3 : 1 ≤ C₁ ^ 2 := hC₁.trans hC2
  have k1 : 8 * (V * s) ≤ 17 * C₁ ^ 2 * (V * s) :=
    mul_le_mul_of_nonneg_right (by linarith) hVs
  have k2 : (8 * C₁ + 8 * C₁ ^ 2) * (Real.sqrt ε * s) ≤ 17 * C₁ ^ 2 * (Real.sqrt ε * s) :=
    mul_le_mul_of_nonneg_right (by linarith) hes
  have k3 : 8 * C₁ ^ 2 * (ε * μ) ≤ 17 * C₁ ^ 2 * (ε * μ) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hε0 hμ0)
  linarith

/-! ### The second line -/

/-- `ℋ ≤ k`. -/
private theorem dr_H_le (d : RespData l) (hd : SrcRoot d) (q : Src l kk) (hP : IsOrthProj q.2)
    (hq : q.1 * q.2 = q.1)
    (hA : ∀ v : Fin kk → ℝ, v ⬝ᵥ (srcGram d q.1 *ᵥ v) ≤ 2 * ∑ j, v j ^ 2) :
    srcH d q ≤ kk := by
  set A := srcGram d q.1 with hAdef
  set P := q.2 with hPdef
  have hPs : ∀ i j, P i j = P j i := fun i j => hP.1.apply j i
  have hPP : ∀ i, P i i = ∑ j, P i j ^ 2 := fun i => by
    have := congrFun (congrFun hP.2 i) i
    rw [Matrix.mul_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => by rw [hPs j i]; ring
  have hP1 : ∀ i, P i i ≤ 1 := fun i => by
    have h : P i i ^ 2 ≤ P i i := by
      conv_rhs => rw [hPP i]
      exact Finset.single_le_sum (f := fun j => P i j ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    nlinarith
  have hAP : ∀ i, ∑ j, A i j * P i j = A i i := fun i => by
    have h : A * P = A := by rw [hAdef, srcGram, Matrix.mul_assoc, hq]
    have := congrFun (congrFun h i) i
    rw [Matrix.mul_apply] at this
    conv_rhs => rw [← this]
    exact Finset.sum_congr rfl fun j _ => by rw [hPs i j]
  have hAA : ∀ i, ∑ j, A i j ^ 2 ≤ 2 * A i i := fun i => by
    have h := dr_transpose _ zero_le_two (dr_U d hd q.1 hA) fun x => star (srcU d q.1 x i)
    simp only [dr_gram d hd, norm_star, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    refine h.trans_eq ?_
    congr 1
    have h2 := congrArg Complex.re (dr_gram d hd q.1 i i)
    rw [Complex.ofReal_re, Complex.re_sum] at h2
    rw [hAdef, ← h2]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
    norm_cast
  have h1 : ∀ i, ∑ j, (A - P) i j ^ 2 ≤ 1 := fun i => by
    have e : ∑ j, (A - P) i j ^ 2 =
        (∑ j, A i j ^ 2) - 2 * (∑ j, A i j * P i j) + ∑ j, P i j ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [Matrix.sub_apply]; ring
    rw [e, hAP, ← hPP]
    linarith [hAA i, hP1 i]
  rw [srcH]
  refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
  simp

/-- The second line of (16.7) [pa:ito] with explicit constants. -/
private theorem dr_second (d : RespData l) (hd : SrcRoot d) (q : Src l kk)
    {C₁ : ℝ} (hC₁ : 1 ≤ C₁) (hu : IsUnit (1 - analyticQ d.G d.β).det)
    (hC : OpNormLe (1 - analyticQ d.G d.β)⁻¹ C₁) (hP : IsOrthProj q.2) (hq : q.1 * q.2 = q.1)
    (hA : ∀ v : Fin kk → ℝ, v ⬝ᵥ (srcGram d q.1 *ᵥ v) ≤ 2 * ∑ j, v j ^ 2) :
    driftH d q ≤ 17 * C₁ ^ 2 * d.m * srcI d q.1 +
      min (17 * C₁ ^ 2 * kk * opNorm d.Vc) (srcH d q + 17 * C₁ ^ 2 * kk * opNorm d.Vc ^ 2) := by
  obtain ⟨hw, -, -, -⟩ := dr_ward d hd
  have hm := hd.1
  have hc0 : ∀ x, 0 ≤ d.mass x := fun x => by rw [dr_mass]; exact (div_pos (hw x) hm).le
  have hI0 : 0 ≤ srcI d q.1 := Finset.sum_nonneg fun x _ => mul_nonneg (hc0 x) (sq_nonneg _)
  have hV0 : 0 ≤ opNorm d.Vc := Real.sInf_nonneg fun _ h => h.1
  have hC3 : 1 ≤ C₁ ^ 2 := by nlinarith
  have hH1 := dr_H_le d hd q hP hq hA
  set V := opNorm d.Vc with hV
  set U := srcU d q.1 with hU
  set R := srcGram d q.1 - q.2 with hR
  set T : Fin kk → Fin kk → ℝ := fun i i' => ((Uᵀ * d.Vc * U) i i').im with hT
  -- the noise
  have hN : ∑ i, ∑ i', ∑ j, ((Uᵀ * diagonal (d.ξ j) * U) i i').im ^ 2 ≤
      C₁ ^ 2 * (d.m * srcI d q.1) := by
    have h1 : ∀ i i', ∑ j, ((Uᵀ * diagonal (d.ξ j) * U) i i').im ^ 2 ≤
        C₁ ^ 2 * ∑ z, ‖U z i * U z i'‖ ^ 2 / jumpW d z := fun i i' => by
      refine le_trans (Finset.sum_le_sum fun j _ => ?_)
        (dr_xi d hd hu hC fun z => U z i * U z i')
      have e : (Uᵀ * diagonal (d.ξ j) * U) i i' = ∑ z, U z i * U z i' * d.ξ j z := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [mul_diagonal, transpose_apply]
        ring
      rw [e, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => h1 i i').trans_eq ?_
    simp only [← Finset.mul_sum]
    congr 1
    have e2 : ∀ i, ∑ i', ∑ z, ‖U z i * U z i'‖ ^ 2 / jumpW d z =
        ∑ z, ‖U z i‖ ^ 2 * srcPhi d q.1 z := fun i => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [norm_mul, mul_pow]
      rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
      rfl
    simp only [e2]
    rw [Finset.sum_comm, srcI, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_mul, dr_row d hd, dr_mass]
    field_simp
  -- the drift matrix
  have hT2 : ∑ i, ∑ i', T i i' ^ 2 ≤ 4 * kk * V ^ 2 := by
    have h1 : ∀ i, ∑ i', T i i' ^ 2 ≤ 2 * (V ^ 2 * ∑ z, ‖U z i‖ ^ 2) := fun i => by
      calc ∑ i', T i i' ^ 2 ≤ ∑ i', ‖∑ x, (Uᵀ * d.Vc) i x * U x i'‖ ^ 2 := by
            refine Finset.sum_le_sum fun i' _ => ?_
            rw [← Matrix.mul_apply, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
        _ ≤ 2 * ∑ x, ‖(Uᵀ * d.Vc) i x‖ ^ 2 :=
            dr_transpose _ zero_le_two (dr_U d hd q.1 hA) _
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le_two
            simp only [Matrix.mul_apply, transpose_apply]
            exact dr_transpose _ (sq_nonneg _) (opNormLe_opNorm d.Vc) _
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    have := mul_le_mul_of_nonneg_left (dr_hs d hd q.1 hA) (sq_nonneg V)
    linarith
  have hD : driftH d q = (∑ i, ∑ i', ∑ j, ((Uᵀ * diagonal (d.ξ j) * U) i i').im ^ 2) +
      2 * ∑ i, ∑ i', R i i' * T i i' := by
    rw [driftH, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i' _ => by rw [mul_assoc]
  have hH : srcH d q = ∑ i, ∑ i', R i i' ^ 2 := rfl
  -- the two bounds of the pairing
  have a1 : 2 * ∑ i, ∑ i', R i i' * T i i' ≤ srcH d q + 4 * kk * V ^ 2 := by
    refine le_trans ?_ (add_le_add_right hT2 _)
    rw [hH, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i' _ => by nlinarith [sq_nonneg (R i i' - T i i')]
  have a2 : ∑ i, ∑ i', R i i' * T i i' ≤ 2 * kk * V := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin kk × Fin kk))
      (fun p => R p.1 p.2) fun p => T p.1 p.2
    simp only [Fintype.sum_prod_type] at h
    rw [← hH] at h
    refine h.trans ((mul_le_mul hH1 hT2 (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring))
  rw [hD, add_comm, add_comm (17 * C₁ ^ 2 * d.m * srcI d q.1)]
  have hkV : 0 ≤ (kk : ℝ) * V := by positivity
  have hkV2 : 0 ≤ (kk : ℝ) * V ^ 2 := by positivity
  refine add_le_add (le_min ?_ ?_) (hN.trans ?_)
  · have := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ 17 * C₁ ^ 2 by linarith) hkV
    linarith
  · have := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ 17 * C₁ ^ 2 by linarith) hkV2
    linarith
  · have := mul_le_mul_of_nonneg_right (show C₁ ^ 2 ≤ 17 * C₁ ^ 2 by linarith)
      (mul_nonneg hm.le hI0)
    linarith

/-- (16.7) [pa:ito] at a state, with `ε = J₀/K`, `μ = kk/K`. -/
theorem src_drift (C₁ : ℝ) (hC₁ : 1 ≤ C₁) : ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℕ) [NeZero l] (kk : ℕ) (d : RespData l) (q : Src l kk), 1 ≤ kk → SrcRoot d →
    IsUnit (1 - analyticQ d.G d.β).det → OpNormLe (1 - analyticQ d.G d.β)⁻¹ C₁ →
    IsOrthProj q.2 → q.1 * q.2 = q.1 →
    (∀ v : Fin kk → ℝ, v ⬝ᵥ (srcGram d q.1 *ᵥ v) ≤ 2 * ∑ j, v j ^ 2) →
    let ε := d.J 0 / d.m
    let μ := kk / d.m
    let V := opNorm d.Vc
    driftI d q.1 ≤ -srcI d q.1 +
        2 * (∑ x, d.mass x * srcPhi d q.1 x * (pKer d *ᵥ srcPhi d q.1) x) +
        C * (Real.sqrt ε + V) * Real.sqrt (μ * srcI d q.1) + C * ε * μ ∧
      driftH d q ≤ C * d.m * srcI d q.1 + min (C * kk * V) (srcH d q + C * kk * V ^ 2) := by
  refine ⟨17 * C₁ ^ 2, by positivity, ?_⟩
  intro l _ kk d q _ hd hu hC hP hq hA
  exact ⟨dr_first d hd q.1 hC₁ hu hC hA, dr_second d hd q hC₁ hu hC hP hq hA⟩

end Anderson2D.Stage
