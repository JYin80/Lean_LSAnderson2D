module

public import Anderson2D.Return.JumpLegs
public import Anderson2D.Return.JumpDefsSigned
public import Anderson2D.Evol.PassiveTools
public import Anderson2D.Evol.Reference
public import Anderson2D.Stage.Interp

/-!
# The unweighted column and mixed changes of a jump

(15.13) [co:unweighted] in the weights `c` and `c⁺`, at error `C_uK_Qρ¹³(δ + t)`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### Counting-vector norms -/

/-- `‖x‖_{p,c} = (Σ (c^{1/p − 1/2}|x|)^p)^{1/p}`. -/
private theorem unw_wNorm_eq {p : ℝ} (hp : 0 < p) {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    (x : Site l → ℂ) :
    wNorm p c x = (∑ a, (c a ^ (1 / p - 1 / 2) * ‖x a‖) ^ p) ^ (1 / p) := by
  unfold wNorm
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _), ← Real.rpow_mul (hc a).le]
  congr 2
  field_simp

private theorem unw_wNorm_nonneg (p : ℝ) {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    (x : Site l → ℂ) : 0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- Comparison of two counting-vector norms from a pointwise bound of the terms. -/
private theorem unw_wNorm_cmp {p : ℝ} (hp : 0 < p) {c c' : Site l → ℝ} {k : ℝ} (hk : 0 ≤ k)
    {u v : Site l → ℂ}
    (h : ∀ a, c' a ^ (1 - p / 2) * ‖v a‖ ^ p ≤ k ^ p * (c a ^ (1 - p / 2) * ‖u a‖ ^ p))
    (hc : ∀ a, 0 < c a) (hc' : ∀ a, 0 < c' a) :
    wNorm p c' v ≤ k * wNorm p c u := by
  unfold wNorm
  have hS : 0 ≤ ∑ a, c a ^ (1 - p / 2) * ‖u a‖ ^ p :=
    Finset.sum_nonneg fun a _ =>
      mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hS' : 0 ≤ ∑ a, c' a ^ (1 - p / 2) * ‖v a‖ ^ p :=
    Finset.sum_nonneg fun a _ =>
      mul_nonneg (Real.rpow_nonneg (hc' a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  calc (∑ a, c' a ^ (1 - p / 2) * ‖v a‖ ^ p) ^ (1 / p)
      ≤ (k ^ p * ∑ a, c a ^ (1 - p / 2) * ‖u a‖ ^ p) ^ (1 / p) := by
        refine Real.rpow_le_rpow hS' ?_ (by positivity)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun a _ => h a
    _ = k * (∑ a, c a ^ (1 - p / 2) * ‖u a‖ ^ p) ^ (1 / p) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hk _) hS, ← Real.rpow_mul hk,
          mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Pointwise domination `|v| ≤ k|u|` gives `‖v‖_{p,c} ≤ k‖u‖_{p,c}`. -/
private theorem unw_wNorm_mono {p : ℝ} (hp : 0 < p) {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    {k : ℝ} (hk : 0 ≤ k) {u v : Site l → ℂ} (h : ∀ a, ‖v a‖ ≤ k * ‖u a‖) :
    wNorm p c v ≤ k * wNorm p c u := by
  refine unw_wNorm_cmp hp hk (fun a => ?_) hc hc
  rw [← mul_assoc, mul_comm (k ^ p), mul_assoc, ← Real.mul_rpow hk (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (h a) hp.le)
    (Real.rpow_nonneg (hc a).le _)

/-- Minkowski's inequality for `p ≥ 1`. -/
private theorem unw_wNorm_add {p : ℝ} (hp : 1 ≤ p) {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    (u v : Site l → ℂ) : wNorm p c (u + v) ≤ wNorm p c u + wNorm p c v := by
  have hp0 : 0 < p := by linarith
  rw [unw_wNorm_eq hp0 hc, unw_wNorm_eq hp0 hc, unw_wNorm_eq hp0 hc]
  have h := Real.Lp_add_le Finset.univ (fun a => c a ^ (1 / p - 1 / 2) * ‖u a‖)
    (fun a => c a ^ (1 / p - 1 / 2) * ‖v a‖) hp
  have e : ∀ f : Site l → ℝ, (∀ a, 0 ≤ f a) → ∀ a, |f a| = f a := fun f hf a => abs_of_nonneg (hf a)
  have h1 : ∀ a, 0 ≤ c a ^ (1 / p - 1 / 2) * ‖u a‖ := fun a =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _)
  have h2 : ∀ a, 0 ≤ c a ^ (1 / p - 1 / 2) * ‖v a‖ := fun a =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _)
  simp only [e _ h1, e _ h2] at h
  have h3 : ∀ a, 0 ≤ c a ^ (1 / p - 1 / 2) * ‖u a‖ + c a ^ (1 / p - 1 / 2) * ‖v a‖ := fun a =>
    add_nonneg (h1 a) (h2 a)
  simp only [abs_of_nonneg (h3 _)] at h
  refine le_trans (Real.rpow_le_rpow (Finset.sum_nonneg fun a _ =>
    Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _)) _) ?_
    (by positivity)) h
  refine Finset.sum_le_sum fun a _ => Real.rpow_le_rpow (mul_nonneg
    (Real.rpow_nonneg (hc a).le _) (norm_nonneg _)) ?_ hp0.le
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg (hc a).le _)

/-- Hölder's inequality for the unweighted pairing of `‖·‖_{4/3,c}` and `‖·‖_{4,c}`. -/
private theorem unw_holder {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (u v : Site l → ℂ) :
    ∑ a, ‖u a‖ * ‖v a‖ ≤ wNorm (4 / 3) c u * wNorm 4 c v := by
  have hhc : (4 / 3 : ℝ).HolderConjugate 4 := ⟨by norm_num, by norm_num, by norm_num⟩
  rw [unw_wNorm_eq (by norm_num) hc, unw_wNorm_eq (by norm_num) hc]
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hhc
    (f := fun a => c a ^ (1 / (4 / 3 : ℝ) - 1 / 2) * ‖u a‖)
    (g := fun a => c a ^ (1 / (4 : ℝ) - 1 / 2) * ‖v a‖)
    (fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _))
    (fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _))
  have e : ∀ a, (c a ^ (1 / (4 / 3 : ℝ) - 1 / 2) * ‖u a‖) *
      (c a ^ (1 / (4 : ℝ) - 1 / 2) * ‖v a‖) = ‖u a‖ * ‖v a‖ := fun a => by
    have : c a ^ (1 / (4 / 3 : ℝ) - 1 / 2) * c a ^ (1 / (4 : ℝ) - 1 / 2) = 1 := by
      rw [← Real.rpow_add (hc a)]
      have : 1 / (4 / 3 : ℝ) - 1 / 2 + (1 / (4 : ℝ) - 1 / 2) = 0 := by norm_num
      rw [this, Real.rpow_zero]
    calc _ = (c a ^ (1 / (4 / 3 : ℝ) - 1 / 2) * c a ^ (1 / (4 : ℝ) - 1 / 2)) *
          (‖u a‖ * ‖v a‖) := by ring
      _ = _ := by rw [this, one_mul]
  simp only [e] at h
  exact h


/-- The Euclidean norm: `‖x‖_{2,c} = (Σ|x|²)^{1/2}`. -/
private theorem unw_wNorm_two (c : Site l → ℝ) (x : Site l → ℂ) :
    wNorm 2 c x = Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  unfold wNorm
  rw [Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  norm_num

/-- The fourth power of `‖x‖_{4,c}`. -/
private theorem unw_wNorm_four_pow {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (x : Site l → ℂ) :
    wNorm 4 c x ^ 4 = ∑ a, (c a)⁻¹ * ‖x a‖ ^ 4 := by
  have h0 : 0 ≤ ∑ a, c a ^ (1 - (4 : ℝ) / 2) * ‖x a‖ ^ (4 : ℝ) :=
    Finset.sum_nonneg fun a _ =>
      mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  unfold wNorm
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.rpow_neg_one]


/-- `Σ|y|² = Re ⟨y, y⟩`. -/
private theorem unw_sum_sq_eq_re {ι : Type*} [Fintype ι] (y : ι → ℂ) :
    ∑ a, ‖y a‖ ^ 2 = (star y ⬝ᵥ y).re := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

/-- `Re ⟨u, v⟩ ≤ Σ|u||v|`. -/
private theorem unw_re_dot_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    (star u ⬝ᵥ v).re ≤ ∑ a, ‖u a‖ * ‖v a‖ :=
  calc (star u ⬝ᵥ v).re ≤ ‖star u ⬝ᵥ v‖ := Complex.re_le_norm _
    _ ≤ ∑ a, ‖star (u a) * v a‖ := norm_sum_le _ _
    _ = _ := by simp

/-- The dual vector of `z` for the pairing of `‖·‖_{4,c}` and `‖·‖_{4/3,c}`. -/
private theorem unw_dual_vec {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (z : Site l → ℂ) :
    ∃ y : Site l → ℂ, star y ⬝ᵥ z = ((wNorm 4 c z ^ 4 : ℝ) : ℂ) ∧
      wNorm (4 / 3) c y = wNorm 4 c z ^ 3 := by
  set N := wNorm 4 c z with hN
  have hN0 : 0 ≤ N := unw_wNorm_nonneg 4 hc z
  have hN4 : N ^ 4 = ∑ a, (c a)⁻¹ * ‖z a‖ ^ 4 := unw_wNorm_four_pow hc z
  refine ⟨fun a => (((c a)⁻¹ * ‖z a‖ ^ 2 : ℝ) : ℂ) * z a, ?_, ?_⟩
  · rw [hN4]
    have key : ∀ a, star ((((c a)⁻¹ * ‖z a‖ ^ 2 : ℝ) : ℂ) * z a) * z a =
        (((c a)⁻¹ * ‖z a‖ ^ 4 : ℝ) : ℂ) := fun a => by
      have h1 : star z a * z a = ((‖z a‖ ^ 2 : ℝ) : ℂ) := by
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
        norm_cast
      calc star ((((c a)⁻¹ * ‖z a‖ ^ 2 : ℝ) : ℂ) * z a) * z a
          = (((c a)⁻¹ * ‖z a‖ ^ 2 : ℝ) : ℂ) * (star (z a) * z a) := by
            have h3 : star ((((c a)⁻¹ * ‖z a‖ ^ 2 : ℝ) : ℂ)) =
                (((c a)⁻¹ * ‖z a‖ ^ 2 : ℝ) : ℂ) := Complex.conj_ofReal _
            rw [star_mul', h3]
            ring
        _ = _ := by
            have h2 : star (z a) * z a = ((‖z a‖ ^ 2 : ℝ) : ℂ) := h1
            rw [h2, ← Complex.ofReal_mul]
            congr 1
            ring
    simp only [dotProduct]
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun a _ => key a
  · have hya : ∀ a, ‖(((c a)⁻¹ * ‖z a‖ ^ 2 : ℝ) : ℂ) * z a‖ = (c a)⁻¹ * ‖z a‖ ^ 3 := fun a => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by have := hc a; positivity)]
      ring
    have hsum : ∑ a, c a ^ (1 - (4 / 3 : ℝ) / 2) *
        ‖(((c a)⁻¹ * ‖z a‖ ^ 2 : ℝ) : ℂ) * z a‖ ^ (4 / 3 : ℝ) = N ^ 4 := by
      rw [hN4]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hya, Real.mul_rpow (inv_nonneg.2 (hc a).le) (by positivity), Real.inv_rpow (hc a).le,
        ← Real.rpow_natCast (‖z a‖) 3, ← Real.rpow_mul (norm_nonneg _)]
      have e1 : (1 - (4 / 3 : ℝ) / 2) = 1 / 3 := by norm_num
      have e2 : ((3 : ℕ) : ℝ) * (4 / 3 : ℝ) = (4 : ℕ) := by norm_num
      rw [e2, Real.rpow_natCast, e1]
      have e3 : c a ^ (1 / 3 : ℝ) * (c a ^ (4 / 3 : ℝ))⁻¹ = (c a)⁻¹ := by
        rw [← Real.rpow_neg (hc a).le, ← Real.rpow_add (hc a), ← Real.rpow_neg_one]
        norm_num
      calc c a ^ (1 / 3 : ℝ) * ((c a ^ (4 / 3 : ℝ))⁻¹ * ‖z a‖ ^ 4)
          = (c a ^ (1 / 3 : ℝ) * (c a ^ (4 / 3 : ℝ))⁻¹) * ‖z a‖ ^ 4 := by ring
        _ = _ := by rw [e3]
    unfold wNorm
    rw [hsum, ← Real.rpow_natCast, ← Real.rpow_mul hN0]
    norm_num


/-- Hilbert–Hölder: for a Hermitian `H` with `‖Hy‖₂² ≤ T‖y‖²_{4/3,c}` for every `y`,
`‖Hv‖_{4,c} ≤ √T‖v‖₂`. -/
private theorem unw_dual {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {H : Matrix (Site l) (Site l) ℂ}
    (hH : Hᴴ = H) {T : ℝ} (hT0 : 0 ≤ T)
    (hT : ∀ y : Site l → ℂ, ∑ a, ‖(H *ᵥ y) a‖ ^ 2 ≤ T * wNorm (4 / 3) c y ^ 2)
    (v : Site l → ℂ) : wNorm 4 c (H *ᵥ v) ≤ Real.sqrt T * Real.sqrt (∑ a, ‖v a‖ ^ 2) := by
  obtain ⟨y, hyz, hyN⟩ := unw_dual_vec hc (H *ᵥ v)
  set N := wNorm 4 c (H *ᵥ v) with hN
  have hN0 : 0 ≤ N := unw_wNorm_nonneg 4 hc _
  have hpair : star y ⬝ᵥ (H *ᵥ v) = star (H *ᵥ y) ⬝ᵥ v := by
    rw [dotProduct_mulVec, star_mulVec, hH]
  have h1 : N ^ 4 ≤ ∑ a, ‖(H *ᵥ y) a‖ * ‖v a‖ := by
    have := unw_re_dot_le (H *ᵥ y) v
    rw [← hpair, hyz, Complex.ofReal_re] at this
    exact this
  have h2 : ∑ a, ‖(H *ᵥ y) a‖ * ‖v a‖ ≤
      Real.sqrt (∑ a, ‖(H *ᵥ y) a‖ ^ 2) * Real.sqrt (∑ a, ‖v a‖ ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have h3 : Real.sqrt (∑ a, ‖(H *ᵥ y) a‖ ^ 2) ≤ Real.sqrt T * N ^ 3 := by
    calc _ ≤ Real.sqrt (T * wNorm (4 / 3) c y ^ 2) := Real.sqrt_le_sqrt (hT y)
      _ = Real.sqrt T * N ^ 3 := by
        rw [Real.sqrt_mul hT0, Real.sqrt_sq (unw_wNorm_nonneg _ hc y), hyN]
  have h4 : N ^ 4 ≤ N ^ 3 * (Real.sqrt T * Real.sqrt (∑ a, ‖v a‖ ^ 2)) := by
    calc N ^ 4 ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ (Real.sqrt T * N ^ 3) * Real.sqrt (∑ a, ‖v a‖ ^ 2) :=
          mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
      _ = _ := by ring
  rcases hN0.eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · have h5 : 0 < N ^ 3 := by positivity
    refine le_of_mul_le_mul_left ?_ h5
    calc N ^ 3 * N = N ^ 4 := by ring
      _ ≤ _ := h4


/-! ### Spectral calculus of a real symmetric matrix -/

section Spec

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem unw_sp_apply (U : Matrix ι ι ℂ) (ψ : ι → ℂ) (a b : ι) :
    (U * diagonal ψ * Uᵀ) a b = ∑ i, U a i * ψ i * U b i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]

private theorem unw_sp_mul {U : Matrix ι ι ℂ} (hU : Uᵀ * U = 1) (ψ χ : ι → ℂ) :
    U * diagonal ψ * Uᵀ * (U * diagonal χ * Uᵀ) = U * diagonal (fun i => ψ i * χ i) * Uᵀ := by
  calc U * diagonal ψ * Uᵀ * (U * diagonal χ * Uᵀ)
      = U * diagonal ψ * (Uᵀ * U) * diagonal χ * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]

private theorem unw_sp_const {U : Matrix ι ι ℂ} (hU : U * Uᵀ = 1) (z : ℂ) :
    U * diagonal (fun _ => z) * Uᵀ = z • (1 : Matrix ι ι ℂ) := by
  rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]

private theorem unw_sp_sub (U : Matrix ι ι ℂ) (ψ χ : ι → ℂ) :
    U * diagonal (fun i => ψ i - χ i) * Uᵀ = U * diagonal ψ * Uᵀ - U * diagonal χ * Uᵀ := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]

private theorem unw_sp_smul (U : Matrix ι ι ℂ) (z : ℂ) (ψ : ι → ℂ) :
    U * diagonal (fun i => z * ψ i) * Uᵀ = z • (U * diagonal ψ * Uᵀ) := by
  ext a b
  simp only [unw_sp_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private theorem unw_sp_inv {U : Matrix ι ι ℂ} (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (ψ : ι → ℂ)
    (h : ∀ i, ψ i ≠ 0) :
    (U * diagonal ψ * Uᵀ)⁻¹ = U * diagonal (fun i => (ψ i)⁻¹) * Uᵀ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [unw_sp_mul hU]
  have : (fun i => ψ i * (ψ i)⁻¹) = fun _ => (1 : ℂ) := funext fun i => mul_inv_cancel₀ (h i)
  rw [this, unw_sp_const hU', one_smul]


omit [Fintype ι] [DecidableEq ι] in
private theorem unw_map_mul {n m : Type*} [Fintype n] (M : Matrix ι n ℝ) (N : Matrix n m ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- The complexified orthonormal eigenbasis of a real symmetric matrix and the spectral form of
its functional calculus. -/
private theorem unw_eigen {L : Matrix ι ι ℝ} (hL : L.IsSymm) :
    ∃ (U : Matrix ι ι ℂ) (μ : ι → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ U.map star = U ∧
      L.map Complex.ofReal = U * diagonal (fun i => ((μ i : ℝ) : ℂ)) * Uᵀ ∧
      ∀ f : ℝ → ℝ, (cfc f L).map Complex.ofReal =
        U * diagonal (fun i => ((f (μ i) : ℝ) : ℂ)) * Uᵀ := by
  have hA : L.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hL
  have h1 := Matrix.mem_unitaryGroup_iff'.1 hA.eigenvectorUnitary.property
  have h2 := Matrix.mem_unitaryGroup_iff.1 hA.eigenvectorUnitary.property
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h1 h2
  set Ur : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ) with hUr
  have hcfc : ∀ f : ℝ → ℝ, cfc f L = Ur * diagonal (fun i => f (hA.eigenvalues i)) * Urᵀ := by
    intro f
    rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial]
    rfl
  have hmap : ∀ f : ℝ → ℝ, (cfc f L).map Complex.ofReal =
      Ur.map Complex.ofReal * diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) *
        (Ur.map Complex.ofReal)ᵀ := fun f => by
    rw [hcfc, unw_map_mul, unw_map_mul, diagonal_map Complex.ofReal_zero, Matrix.transpose_map]
  refine ⟨Ur.map Complex.ofReal, hA.eigenvalues, ?_, ?_, ?_, ?_, hmap⟩
  · rw [← Matrix.transpose_map, ← unw_map_mul, h1]
    exact Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  · rw [← Matrix.transpose_map, ← unw_map_mul, h2]
    exact Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  · ext a b
    simp [Complex.conj_ofReal]
  · have := hmap (fun x => x)
    rwa [cfc_id' ℝ L (show IsSelfAdjoint L from hA)] at this


omit [Fintype ι] [DecidableEq ι] in
private theorem unw_real_entry {U : Matrix ι ι ℂ} (hreal : U.map star = U) (a b : ι) :
    star (U a b) = U a b := by
  have := congrFun (congrFun hreal a) b
  simpa using this

/-- The adjoint of `U diag(ψ) Uᵀ` for a real `U`. -/
private theorem unw_sp_conj {U : Matrix ι ι ℂ} (hreal : U.map star = U) (ψ : ι → ℂ) :
    (U * diagonal ψ * Uᵀ)ᴴ = U * diagonal (fun i => star (ψ i)) * Uᵀ := by
  ext a b
  rw [conjTranspose_apply, unw_sp_apply, unw_sp_apply, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_mul', star_mul', unw_real_entry hreal, unw_real_entry hreal]
  ring

/-- `Σ|(Vb)_a|² = Σ|b_i|²` for `VᴴV = 1`. -/
private theorem unw_unitary_sq {V : Matrix ι ι ℂ} (hV : Vᴴ * V = 1) (b : ι → ℂ) :
    ∑ a, ‖(V *ᵥ b) a‖ ^ 2 = ∑ i, ‖b i‖ ^ 2 := by
  rw [unw_sum_sq_eq_re, unw_sum_sq_eq_re, star_mulVec, ← dotProduct_mulVec,
    mulVec_mulVec, hV, one_mulVec]

private theorem unw_sp_quad {U : Matrix ι ι ℂ} (hreal : U.map star = U) (ψ y : ι → ℂ) :
    star y ⬝ᵥ ((U * diagonal ψ * Uᵀ) *ᵥ y) =
      ∑ i, star ((Uᵀ *ᵥ y) i) * (ψ i * (Uᵀ *ᵥ y) i) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec]
  have hstar : star y ᵥ* U = star (Uᵀ *ᵥ y) := by
    rw [star_mulVec, transpose_conjTranspose, hreal]
  rw [hstar]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]

/-- The quadratic form of `U diag(φ) Uᵀ` for a real function `φ`. -/
private theorem unw_sp_quad_re {U : Matrix ι ι ℂ} (hreal : U.map star = U) (φ : ι → ℝ)
    (y : ι → ℂ) :
    (star y ⬝ᵥ ((U * diagonal (fun i => ((φ i : ℝ) : ℂ)) * Uᵀ) *ᵥ y)).re =
      ∑ i, φ i * ‖(Uᵀ *ᵥ y) i‖ ^ 2 := by
  rw [unw_sp_quad hreal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : star ((Uᵀ *ᵥ y) i) * (((φ i : ℝ) : ℂ) * (Uᵀ *ᵥ y) i) =
      (((φ i * ‖(Uᵀ *ᵥ y) i‖ ^ 2 : ℝ)) : ℂ) := by
    have h1 : star ((Uᵀ *ᵥ y) i) * (Uᵀ *ᵥ y) i = ((‖(Uᵀ *ᵥ y) i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']
      norm_cast
    calc _ = ((φ i : ℝ) : ℂ) * (star ((Uᵀ *ᵥ y) i) * (Uᵀ *ᵥ y) i) := by ring
      _ = _ := by rw [h1]; push_cast; ring
  rw [this, Complex.ofReal_re]

/-- Parseval for `U diag(ψ) Uᵀ`: `‖(U diag(ψ) Uᵀ)y‖² = Σ|ψ_i|²|(Uᵀy)_i|²`. -/
private theorem unw_sp_norm_sq {U : Matrix ι ι ℂ} (hU : Uᵀ * U = 1) (hreal : U.map star = U)
    (ψ y : ι → ℂ) :
    ∑ a, ‖((U * diagonal ψ * Uᵀ) *ᵥ y) a‖ ^ 2 = ∑ i, ‖ψ i‖ ^ 2 * ‖(Uᵀ *ᵥ y) i‖ ^ 2 := by
  have hUH : Uᴴ = Uᵀ := by
    ext a b
    rw [conjTranspose_apply, transpose_apply, unw_real_entry hreal]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, unw_unitary_sq (by rw [hUH]; exact hU)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_diagonal, norm_mul, mul_pow]

/-- Parseval for the coordinates `Uᵀy`. -/
private theorem unw_coord_sq {U : Matrix ι ι ℂ} (hU' : U * Uᵀ = 1) (hreal : U.map star = U)
    (y : ι → ℂ) : ∑ i, ‖(Uᵀ *ᵥ y) i‖ ^ 2 = ∑ a, ‖y a‖ ^ 2 := by
  refine unw_unitary_sq ?_ y
  rw [transpose_conjTranspose, hreal]
  exact hU'


omit [DecidableEq ι] in
/-- The dyadic comparison (15.6) [co:dyad] at `p = 1.02` in the coordinates `a` of a vector:
if `Σ_i ω/(μ_i² + ω²)|a_i|² ≤ B` for every `ω = 2^k`, then
`Σ_i (1 + μ_i²)^{−.51}|a_i|² ≤ 2^{p+1}/(1 − 2^{1−p}) B`. -/
private theorem unw_dyad_form (μ : ι → ℝ) (a : ι → ℂ) (B : ℝ)
    (hB : ∀ k : ℕ, ∑ i, (2 : ℝ) ^ k / (μ i ^ 2 + ((2 : ℝ) ^ k) ^ 2) * ‖a i‖ ^ 2 ≤ B) :
    ∑ i, (1 + μ i ^ 2) ^ (-(1.02 : ℝ) / 2) * ‖a i‖ ^ 2 ≤
      2 ^ ((1.02 : ℝ) + 1) / (1 - 2 ^ (1 - (1.02 : ℝ))) * B := by
  set p : ℝ := 1.02 with hp
  have hp1 : 0 < p := by norm_num [hp]
  have hp2 : p < 2 := by norm_num [hp]
  set t : ℝ := 2 ^ (1 - p) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos two_pos _
  have ht1 : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num [hp])
  set c : ι → ℝ := fun i => ‖a i‖ ^ 2 with hc
  set g : ι → ℕ → ℝ := fun i k => (2 : ℝ) ^ ((2 - p) * k) / (μ i ^ 2 + 4 ^ k) with hg
  have hgsum : ∀ i, Summable (g i) := fun i => (dyad_scalar hp1 hp2 (μ i)).1
  have hsplit : ∀ k : ℕ, ∑ i, c i * g i k =
      t ^ k * ∑ i, (2 : ℝ) ^ k / (μ i ^ 2 + ((2 : ℝ) ^ k) ^ 2) * ‖a i‖ ^ 2 := by
    intro k
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (2 : ℝ) ^ ((2 - p) * k) = t ^ k * 2 ^ k := by
      rw [ht, ← Real.rpow_mul_natCast two_pos.le, ← Real.rpow_natCast 2 k,
        ← Real.rpow_add two_pos]
      congr 1
      ring
    have h4 : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    simp only [hg, hc, h2, h4]
    ring
  have hmain : ∀ i, (1 + μ i ^ 2) ^ (-p / 2) ≤ 2 ^ (p + 1) * ∑' k, g i k := by
    intro i
    have h := (dyad_scalar hp1 hp2 (μ i)).2.1
    rw [Real.rpow_neg two_pos.le, inv_mul_le_iff₀ (by positivity)] at h
    exact h
  have hsumc : Summable (fun k => ∑ i, c i * g i k) :=
    summable_sum fun i _ => (hgsum i).mul_left _
  calc ∑ i, (1 + μ i ^ 2) ^ (-p / 2) * ‖a i‖ ^ 2
      = ∑ i, c i * (1 + μ i ^ 2) ^ (-p / 2) := Finset.sum_congr rfl fun i _ => by
        simp only [hc]; ring
    _ ≤ ∑ i, c i * (2 ^ (p + 1) * ∑' k, g i k) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hmain i) (sq_nonneg _)
    _ = 2 ^ (p + 1) * ∑' k, ∑ i, c i * g i k := by
        rw [Summable.tsum_finsetSum fun i _ => (hgsum i).mul_left _, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [tsum_mul_left]
        ring
    _ ≤ 2 ^ (p + 1) * ∑' k : ℕ, t ^ k * B := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Summable.tsum_le_tsum (fun k => ?_) hsumc
          ((summable_geometric_of_lt_one ht0.le ht1).mul_right _)
        rw [hsplit k]
        exact mul_le_mul_of_nonneg_left (hB k) (pow_nonneg ht0.le k)
    _ = 2 ^ (p + 1) / (1 - t) * B := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one ht0.le ht1]
        ring

end Spec

/-- The scalar identity behind `N_ω = Im C_ω`: `Im (λ − iω)⁻¹ = ω/(λ² + ω²)`. -/
private theorem unw_scalar (μ w : ℝ) (hw : 0 < w) :
    (2 * Complex.I)⁻¹ * (((μ : ℂ) - Complex.I * w)⁻¹ - star (((μ : ℂ) - Complex.I * w)⁻¹)) =
      ((w / (μ ^ 2 + w ^ 2) : ℝ) : ℂ) := by
  have h1 : (μ : ℂ) - Complex.I * w ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have h2 : (μ : ℂ) + Complex.I * w ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have h3 : star ((μ : ℂ) - Complex.I * w) = (μ : ℂ) + Complex.I * w := by
    simp [Complex.conj_ofReal]
  have hw' : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw.ne'
  have h4 : ((μ : ℂ) ^ 2 + (w : ℂ) ^ 2) ≠ 0 := by
    have : (μ : ℂ) ^ 2 + (w : ℂ) ^ 2 = ((μ ^ 2 + w ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this]
    exact Complex.ofReal_ne_zero.2 (by positivity)
  rw [star_inv₀, h3]
  push_cast
  field_simp
  ring_nf
  linear_combination (2 * Complex.I * (w : ℂ) ^ 3) * Complex.I_sq

/-- `C = (L − i)⁻¹` and `N_ω = Im C_ω = ω(L² + ω²)⁻¹` in the eigenbasis of `L`. -/
private theorem unw_passive_spec {C : Matrix (Site l) (Site l) ℂ} {L : Matrix (Site l) (Site l) ℝ}
    {U : Matrix (Site l) (Site l) ℂ} {μ : Site l → ℝ}
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (hreal : U.map star = U)
    (hLμ : L.map Complex.ofReal = U * diagonal (fun i => ((μ i : ℝ) : ℂ)) * Uᵀ)
    (hdet : IsUnit C.det)
    (hroot : C⁻¹ = L.map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ)) :
    C = U * diagonal (fun i => (((μ i : ℝ) : ℂ) - Complex.I)⁻¹) * Uᵀ ∧
      ∀ w : ℝ, 0 < w → passiveN C w =
        U * diagonal (fun i => ((w / (μ i ^ 2 + w ^ 2) : ℝ) : ℂ)) * Uᵀ := by
  have hne : ∀ (x w : ℝ), 0 < w → (x : ℂ) - Complex.I * w ≠ 0 := by
    intro x w hw h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hne1 : ∀ x : ℝ, (x : ℂ) - Complex.I ≠ 0 := fun x => by
    simpa using hne x 1 one_pos
  have hCi : C⁻¹ = U * diagonal (fun i => ((μ i : ℝ) : ℂ) - Complex.I) * Uᵀ := by
    rw [hroot, hLμ, ← unw_sp_const hU', unw_sp_sub]
  have hC : C = U * diagonal (fun i => (((μ i : ℝ) : ℂ) - Complex.I)⁻¹) * Uᵀ := by
    rw [← Matrix.nonsing_inv_nonsing_inv C hdet, hCi, unw_sp_inv hU hU' _ (fun i => hne1 (μ i))]
  refine ⟨hC, fun w hw => ?_⟩
  have hpc : passiveC C w =
      U * diagonal (fun i => (((μ i : ℝ) : ℂ) - Complex.I * w)⁻¹) * Uᵀ := by
    unfold passiveC
    rw [hCi, ← unw_sp_const hU', ← unw_sp_sub,
      unw_sp_inv hU hU' _ (fun i => by
        have e : ((μ i : ℝ) : ℂ) - Complex.I - Complex.I * ((w - 1 : ℝ) : ℂ) =
            ((μ i : ℝ) : ℂ) - Complex.I * w := by push_cast; ring
        rw [e]
        exact hne _ w hw)]
    congr 3
    funext i
    congr 1
    push_cast
    ring
  rw [passiveN, hpc, unw_sp_conj hreal, ← unw_sp_sub, ← unw_sp_smul]
  congr 3
  funext i
  exact unw_scalar (μ i) w hw


/-- The quadratic form of a passive inverse is bounded by its mixed norm:
`Re ⟨y, N y⟩ ≤ T‖y‖²_{4/3,c}` when `‖N‖_mix ≤ T`. -/
private theorem unw_mix_form {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    {N : Matrix (Site l) (Site l) ℂ} {T : ℝ} (hN : MixLe c N T) (y : Site l → ℂ) :
    (star y ⬝ᵥ (N *ᵥ y)).re ≤ T * wNorm (4 / 3) c y ^ 2 :=
  calc (star y ⬝ᵥ (N *ᵥ y)).re ≤ ∑ a, ‖y a‖ * ‖(N *ᵥ y) a‖ := unw_re_dot_le _ _
    _ ≤ wNorm (4 / 3) c y * wNorm 4 c (N *ᵥ y) := unw_holder hc _ _
    _ ≤ wNorm (4 / 3) c y * (T * wNorm (4 / 3) c y) :=
        mul_le_mul_of_nonneg_left (hN y) (unw_wNorm_nonneg _ hc y)
    _ = T * wNorm (4 / 3) c y ^ 2 := by ring

/-- The operator `𝔥^{1/2} = |C|^{.51}`: self-adjoint, a contraction, of mixed-norm square
`‖𝔥‖_mix ≤ 2^{p+1}(1 − 2^{1−p})⁻¹ ‖N_ω‖_mix` (the dyadic comparison (15.6) [co:dyad]), and with
columns `‖𝔥^{1/2}e_x‖₂² = 𝔥_xx`. -/
private theorem unw_hh (d : RespData l) (hL : (realL d).IsSymm) (hdet : IsUnit d.C.det)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hmass : ∀ x, 0 < d.mass x) (C₇ T₁ : ℝ)
    (h𝔥 : ∀ x, dpow 1.02 (realL d) x x ≤ C₇ * jumpW d x)
    (hmix : ∀ w : ℝ, 1 ≤ w → MixLe d.mass (passiveN d.C w) T₁) :
    ((dpow 0.51 (realL d)).map Complex.ofReal)ᴴ = (dpow 0.51 (realL d)).map Complex.ofReal ∧
    (∀ y : Site l → ℂ,
      ∑ a, ‖((dpow 0.51 (realL d)).map Complex.ofReal *ᵥ y) a‖ ^ 2 ≤ ∑ a, ‖y a‖ ^ 2) ∧
    (∀ y : Site l → ℂ,
      ∑ a, ‖((dpow 0.51 (realL d)).map Complex.ofReal *ᵥ y) a‖ ^ 2 ≤
        2 ^ ((1.02 : ℝ) + 1) / (1 - 2 ^ (1 - (1.02 : ℝ))) * T₁ * wNorm (4 / 3) d.mass y ^ 2) ∧
    (∀ x, ∑ a, ‖((dpow 0.51 (realL d)).map Complex.ofReal *ᵥ Pi.single x (1 : ℂ)) a‖ ^ 2 ≤
      C₇ * jumpW d x) := by
  obtain ⟨U, μ, hU, hU', hreal, hLμ, hf⟩ := unw_eigen hL
  obtain ⟨-, hN⟩ := unw_passive_spec hU hU' hreal hLμ hdet hroot
  have hdp : ∀ p : ℝ, (dpow p (realL d)).map Complex.ofReal =
      U * diagonal (fun i => (((1 + μ i ^ 2) ^ (-p / 2) : ℝ) : ℂ)) * Uᵀ := fun p => hf _
  have hsq : ∀ i, ((1 + μ i ^ 2) ^ (-(0.51 : ℝ) / 2)) ^ 2 = (1 + μ i ^ 2) ^ (-(1.02 : ℝ) / 2) :=
    fun i => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
  have hpar : ∀ y : Site l → ℂ,
      ∑ a, ‖((dpow 0.51 (realL d)).map Complex.ofReal *ᵥ y) a‖ ^ 2 =
        ∑ i, (1 + μ i ^ 2) ^ (-(1.02 : ℝ) / 2) * ‖(Uᵀ *ᵥ y) i‖ ^ 2 := fun y => by
    rw [hdp, unw_sp_norm_sq hU hreal]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), ← hsq i]
  refine ⟨?_, fun y => ?_, fun y => ?_, fun x => ?_⟩
  · rw [hdp, unw_sp_conj hreal]
    congr 3
    funext i
    exact Complex.conj_ofReal _
  · rw [hpar, ← unw_coord_sq hU' hreal y]
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_of_le_one_left (sq_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg (μ i)]) (by norm_num))
  · rw [hpar]
    have := unw_dyad_form μ (Uᵀ *ᵥ y) (T₁ * wNorm (4 / 3) d.mass y ^ 2) fun k => by
      have hw : (0 : ℝ) < 2 ^ k := by positivity
      have h1 := unw_sp_quad_re hreal (fun i => (2 : ℝ) ^ k / (μ i ^ 2 + ((2 : ℝ) ^ k) ^ 2)) y
      rw [← hN _ hw] at h1
      rw [← h1]
      exact unw_mix_form hmass (hmix _ (one_le_pow₀ (by norm_num))) y
    rw [mul_assoc]
    exact this
  · have h1 := unw_sp_quad_re hreal (fun i => (1 + μ i ^ 2) ^ (-(1.02 : ℝ) / 2)) (Pi.single x 1)
    rw [← hdp] at h1
    have h2 : (star (Pi.single x (1 : ℂ)) ⬝ᵥ
        ((dpow 1.02 (realL d)).map Complex.ofReal *ᵥ Pi.single x (1 : ℂ))).re =
          dpow 1.02 (realL d) x x := by
      have hst : star (Pi.single x (1 : ℂ) : Site l → ℂ) = Pi.single x 1 := by
        ext z
        by_cases h : z = x <;> simp [h]
      rw [Matrix.mulVec_single_one, hst, single_dotProduct]
      simp [Matrix.col]
    rw [h2] at h1
    rw [hpar, ← h1]
    exact h𝔥 x


/-! ### The columns of the given state -/

/-- `Im (λ − i)⁻¹ = |(λ − i)⁻¹|²`. -/
private theorem unw_im_inv (μ : ℝ) :
    (((μ : ℂ) - Complex.I)⁻¹).im = ‖((μ : ℂ) - Complex.I)⁻¹‖ ^ 2 := by
  rw [norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq, Complex.inv_im]
  simp [Complex.normSq_apply]

/-- At the positive solution (`C = (L − i)⁻¹`, `ν = diag G`): `C` is complex symmetric and
`Σ_z|C_{zx}|² = (Im C)_{xx} = βy_x²`, so the column `Y_x` has Euclidean norm `1`. -/
private theorem unw_old_column (d : RespData l) (hL : (realL d).IsSymm) (hdet : IsUnit d.C.det)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hy : ∀ x, 0 < d.y x) (hdiag : ∀ x, d.ν x = d.G x x) :
    (∀ x z, d.C z x = d.C x z) ∧ ∀ x, ∑ z, ‖d.C z x‖ ^ 2 = d.β * d.y x ^ 2 := by
  obtain ⟨U, μ, hU, hU', hreal, hLμ, -⟩ := unw_eigen hL
  obtain ⟨hC, -⟩ := unw_passive_spec hU hU' hreal hLμ hdet hroot
  have hsymm : ∀ x z, d.C z x = d.C x z := fun x z => by
    rw [hC, unw_sp_apply, unw_sp_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨hsymm, fun x => ?_⟩
  have h1 : ∑ z, ‖d.C z x‖ ^ 2 = ∑ z, ‖(d.C *ᵥ Pi.single x (1 : ℂ)) z‖ ^ 2 := by
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.mulVec_single_one]
    rfl
  have h2 : ∑ z, ‖(d.C *ᵥ Pi.single x (1 : ℂ)) z‖ ^ 2 =
      ∑ i, ‖(((μ i : ℝ) : ℂ) - Complex.I)⁻¹‖ ^ 2 * ‖U x i‖ ^ 2 := by
    conv_lhs => rw [hC]
    rw [unw_sp_norm_sq hU hreal]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_single_one]
    rfl
  have h3 : (d.C x x).im = ∑ i, ‖(((μ i : ℝ) : ℂ) - Complex.I)⁻¹‖ ^ 2 * ‖U x i‖ ^ 2 := by
    rw [hC, unw_sp_apply, Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hu : U x i * U x i = ((‖U x i‖ ^ 2 : ℝ) : ℂ) := by
      have := unw_real_entry hreal x i
      calc U x i * U x i = star (U x i) * U x i := by rw [this]
        _ = _ := by rw [Complex.star_def, Complex.conj_mul']; norm_cast
    have : U x i * (((μ i : ℝ) : ℂ) - Complex.I)⁻¹ * U x i =
        ((‖U x i‖ ^ 2 : ℝ) : ℂ) * (((μ i : ℝ) : ℂ) - Complex.I)⁻¹ := by
      rw [← hu]; ring
    rw [this, Complex.im_ofReal_mul, unw_im_inv]
    ring
  have h4 : (d.C x x).im = d.β * d.y x ^ 2 := by
    have hsq : ((Real.sqrt (d.y x) : ℝ) : ℂ) * ((Real.sqrt (d.y x) : ℝ) : ℂ) = (d.y x : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
    have hCxx : d.C x x = ((d.β * d.y x : ℝ) : ℂ) * d.ν x := by
      rw [hdiag x]
      simp only [RespData.C, Matrix.of_apply]
      push_cast
      linear_combination ((d.β : ℂ) * d.G x x) * hsq
    rw [hCxx, Complex.im_ofReal_mul]
    change d.β * d.y x * d.y x = _
    ring
  rw [h1, h2, ← h3, h4]


/-- `𝔪c_x = βy_x²` (§14). -/
private theorem unw_mass_eq (d : RespData l) (hm : 0 < d.m) (x : Site l) :
    d.m * d.mass x = d.β * d.y x ^ 2 := by
  simp only [RespData.mass, RespData.h]
  field_simp

private theorem unw_colY_norm (d : RespData l) (x z : Site l) :
    ‖colY d x z‖ = ‖d.C z x‖ / Real.sqrt (d.m * d.mass x) := by
  simp [colY, Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- The column `Y_x` of the given state has Euclidean norm `1`. -/
private theorem unw_old_two (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ x, 0 < d.y x) (hsum : ∀ x, ∑ z, ‖d.C z x‖ ^ 2 = d.β * d.y x ^ 2)
    (c : Site l → ℝ) (x : Site l) : wNorm 2 c (colY d x) = 1 := by
  rw [unw_wNorm_two]
  have hpos : 0 < d.m * d.mass x := by rw [unw_mass_eq d hm]; have := hy x; positivity
  have e : ∀ z, ‖colY d x z‖ ^ 2 = ‖d.C z x‖ ^ 2 / (d.m * d.mass x) := fun z => by
    rw [unw_colY_norm, div_pow, Real.sq_sqrt hpos.le]
  have : ∑ z, ‖colY d x z‖ ^ 2 = 1 := by
    simp only [e, ← Finset.sum_div, hsum x, unw_mass_eq d hm]
    have := hy x
    field_simp
  rw [this, Real.sqrt_one]

/-- `‖Y_x‖_{4,c}⁴ ≤ J₀` (§14, (5.10)). -/
private theorem unw_old_four (d : RespData l) (hm : 0 < d.m) (hmass : ∀ x, 0 < d.mass x)
    (hsymm : ∀ x z, d.C z x = d.C x z) (x : Site l) :
    wNorm 4 d.mass (colY d x) ^ 4 ≤ d.J 0 := by
  rw [unw_wNorm_four_pow hmass]
  have hpos : 0 < d.m * d.mass x := mul_pos hm (hmass x)
  have hterm : ∀ z, (d.mass z)⁻¹ * ‖colY d x z‖ ^ 4 =
      d.mass z * d.rho x z ^ (2 * 0) * d.D x z ^ 2 := fun z => by
    rw [unw_colY_norm, div_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul (Real.sqrt _),
      Real.sq_sqrt hpos.le, hsymm x z]
    simp only [RespData.D, mul_zero, pow_zero, mul_one]
    have := hmass z
    field_simp
  rw [Finset.sum_congr rfl fun z _ => hterm z]
  exact le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
    (Set.finite_range _).bddAbove x


/-- Changing the weight `c` into `c' = c r⁴` with `r ≥ 2/3` changes the norms by a factor `≤ 2`. -/
private theorem unw_weight_transfer {c c' : Site l → ℝ} (hc : ∀ a, 0 < c a) (hc' : ∀ a, 0 < c' a)
    {r : Site l → ℝ} (hr : ∀ a, 2 / 3 ≤ r a) (h : ∀ a, c' a = c a * r a ^ 4) :
    (∀ v, wNorm 2 c' v = wNorm 2 c v) ∧ (∀ v, wNorm 4 c' v ≤ 2 * wNorm 4 c v) ∧
      ∀ v, wNorm (4 / 3) c v ≤ 2 * wNorm (4 / 3) c' v := by
  have hr4 : ∀ a, 1 / 16 ≤ r a ^ 4 := fun a => by
    have h1 : (2 / 3 : ℝ) ^ 4 ≤ r a ^ 4 := pow_le_pow_left₀ (by norm_num) (hr a) 4
    linarith [show (1 / 16 : ℝ) ≤ (2 / 3) ^ 4 by norm_num]
  have hr4' : ∀ a, 0 < r a ^ 4 := fun a => lt_of_lt_of_le (by norm_num) (hr4 a)
  have e4 : ∀ x : ℝ, x ^ (4 : ℝ) = x ^ 4 := fun x => by
    rw [← Real.rpow_natCast]
    norm_num
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
  · rw [unw_wNorm_two, unw_wNorm_two]
  · refine unw_wNorm_cmp (by norm_num) (by norm_num) (fun a => ?_) hc hc'
    rw [show (1 : ℝ) - 4 / 2 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one, e4, e4, h a,
      mul_inv]
    have hca := hc a
    have hrr := hr4' a
    have : (r a ^ 4)⁻¹ ≤ 16 := by
      rw [inv_le_comm₀ hrr (by norm_num)]
      linarith [hr4 a]
    have h2 : (c a)⁻¹ * (r a ^ 4)⁻¹ ≤ (c a)⁻¹ * 16 :=
      mul_le_mul_of_nonneg_left this (inv_nonneg.2 hca.le)
    have h3 : 0 ≤ ‖v a‖ ^ 4 := by positivity
    calc (c a)⁻¹ * (r a ^ 4)⁻¹ * ‖v a‖ ^ 4 ≤ (c a)⁻¹ * 16 * ‖v a‖ ^ 4 :=
          mul_le_mul_of_nonneg_right h2 h3
      _ = 2 ^ 4 * ((c a)⁻¹ * ‖v a‖ ^ 4) := by ring
  · refine unw_wNorm_cmp (c := c') (c' := c) (by norm_num) (by norm_num) (fun a => ?_) hc' hc
    rw [show (1 : ℝ) - (4 / 3) / 2 = 1 / 3 by norm_num]
    have hca := hc a
    have hrr := hr4' a
    have h1 : c a ≤ 16 * c' a := by
      rw [h a]
      nlinarith [hr4 a, hca]
    have h2 : c a ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (4 / 3 : ℝ) * c' a ^ (1 / 3 : ℝ) := by
      calc c a ^ (1 / 3 : ℝ) ≤ (16 * c' a) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow hca.le h1 (by norm_num)
        _ = (2 : ℝ) ^ (4 / 3 : ℝ) * c' a ^ (1 / 3 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (hc' a).le]
            congr 1
            rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
            norm_num
    calc c a ^ (1 / 3 : ℝ) * ‖v a‖ ^ (4 / 3 : ℝ)
        ≤ (2 : ℝ) ^ (4 / 3 : ℝ) * c' a ^ (1 / 3 : ℝ) * ‖v a‖ ^ (4 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (norm_nonneg _) _)
      _ = _ := by ring


/-- The masses of the continued state: `c⁺ = c r⁴` when `y⁺ = y r²` and `𝔪, β` are kept. -/
private theorem unw_mass_new (d d' : RespData l) (r : Site l → ℝ) (hm' : d'.m = d.m)
    (hβ' : d'.β = d.β) (hy' : ∀ x, d'.y x = d.y x * r x ^ 2) (x : Site l) :
    d'.mass x = d.mass x * r x ^ 4 := by
  simp only [RespData.mass, RespData.h, hm', hβ', hy']
  ring

/-- The change of the column `Y_x` under `C⁺ = r(C + X)r`, `y⁺ = yr²` and `𝔪, β` kept:
`Y⁺_x − Y_x = (r/r_x)·X e_x/√(𝔪c_x) + (r/r_x − 1)Y_x`. -/
private theorem unw_col_diff (d d' : RespData l) (X : Matrix (Site l) (Site l) ℂ)
    (r : Site l → ℝ) (hm : 0 < d.m) (hmass : ∀ x, 0 < d.mass x) (hr : ∀ x, 0 < r x)
    (hm' : d'.m = d.m) (hβ' : d'.β = d.β) (hy' : ∀ x, d'.y x = d.y x * r x ^ 2)
    (hC' : d'.C = diagonal (fun x => ((r x : ℝ) : ℂ)) * (d.C + X) *
      diagonal (fun x => ((r x : ℝ) : ℂ))) (x z : Site l) :
    colY d' x z - colY d x z =
      ((r z / r x : ℝ) : ℂ) * (X z x / ((Real.sqrt (d.m * d.mass x) : ℝ) : ℂ)) +
        ((r z / r x - 1 : ℝ) : ℂ) * colY d x z := by
  have hpos : 0 < d.m * d.mass x := mul_pos hm (hmass x)
  have hsq : Real.sqrt (d'.m * d'.mass x) = Real.sqrt (d.m * d.mass x) * r x ^ 2 := by
    rw [unw_mass_new d d' r hm' hβ' hy', hm', show d.m * (d.mass x * r x ^ 4) =
      (d.m * d.mass x) * (r x ^ 2) ^ 2 by ring, Real.sqrt_mul hpos.le,
      Real.sqrt_sq (by have := hr x; positivity)]
  have hs0 : Real.sqrt (d.m * d.mass x) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hrx := (hr x).ne'
  have hrz := (hr z).ne'
  have hCzx : d'.C z x = ((r z : ℝ) : ℂ) * (d.C z x + X z x) * ((r x : ℝ) : ℂ) := by
    rw [hC']
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul]
  unfold colY
  rw [hsq, hCzx]
  push_cast
  have h1 : ((Real.sqrt (d.m * d.mass x) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0
  have h2 : ((r x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hrx
  have h3 : ((r z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hrz
  field_simp
  ring


/-- Multiplication by a bounded diagonal. -/
private theorem unw_diag_norm {p : ℝ} (hp : 0 < p) {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    (a : Site l → ℝ) {k : ℝ} (hk : 0 ≤ k) (ha : ∀ z, |a z| ≤ k) (v : Site l → ℂ) :
    wNorm p c (diagonal (fun z => ((a z : ℝ) : ℂ)) *ᵥ v) ≤ k * wNorm p c v := by
  refine unw_wNorm_mono hp hc hk fun z => ?_
  rw [Matrix.mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (ha z) (norm_nonneg _)


/-- The Euclidean and fourth-norm changes of one column at the base weight. -/
private theorem unw_cols (d d' : RespData l) (H F : Matrix (Site l) (Site l) ℂ) (r : Site l → ℝ)
    (t q T s0 K4 : ℝ) (hm : 0 < d.m) (hmass : ∀ x, 0 < d.mass x)
    (hr : ∀ x, 2 / 3 ≤ r x ∧ r x ≤ 5 / 4) (hrt : ∀ x, |r x - 1| ≤ t) (ht : 0 ≤ t)
    (hq : 0 ≤ q) (hm' : d'.m = d.m) (hβ' : d'.β = d.β)
    (hy' : ∀ x, d'.y x = d.y x * r x ^ 2)
    (hC' : d'.C = diagonal (fun x => ((r x : ℝ) : ℂ)) * (d.C + H * F * H) *
      diagonal (fun x => ((r x : ℝ) : ℂ)))
    (hY2 : ∀ x, wNorm 2 d.mass (colY d x) = 1) (hY4 : ∀ x, wNorm 4 d.mass (colY d x) ≤ K4)
    (hdualH : ∀ v, wNorm 4 d.mass (H *ᵥ v) ≤ Real.sqrt T * wNorm 2 d.mass v)
    (hHc : ∀ y, wNorm 2 d.mass (H *ᵥ y) ≤ wNorm 2 d.mass y)
    (hFq : ∀ f, wNorm 2 d.mass (F *ᵥ f) ≤ q * wNorm 2 d.mass f)
    (hcolH : ∀ x, wNorm 2 d.mass (H *ᵥ Pi.single x 1) ≤ s0 * Real.sqrt (d.m * d.mass x))
    (x : Site l) :
    wNorm 2 d.mass (colY d' x - colY d x) ≤ 2 * (q * s0) + 3 * t ∧
      wNorm 4 d.mass (colY d' x - colY d x) ≤ 2 * (Real.sqrt T * (q * s0)) + 3 * t * K4 := by
  have hr0 : ∀ x, 0 < r x := fun x => lt_of_lt_of_le (by norm_num) (hr x).1
  set σ := Real.sqrt (d.m * d.mass x) with hσ
  have hσpos : 0 < σ := Real.sqrt_pos.2 (mul_pos hm (hmass x))
  set e : Site l → ℂ := Pi.single x 1 with he
  set Xv : Site l → ℂ := H *ᵥ (F *ᵥ (H *ᵥ e)) with hXv
  set V : Site l → ℂ := fun z => Xv z / (σ : ℂ) with hV
  have hXz : ∀ z, (H * F * H) z x = Xv z := fun z => by
    have h1 : ((H * F * H) *ᵥ e) z = (H * F * H) z x :=
      congrFun (Matrix.mulVec_single_one (H * F * H) x) z
    rw [← h1, hXv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hdiff : colY d' x - colY d x =
      (fun z => ((r z / r x : ℝ) : ℂ) * V z) +
        (fun z => ((r z / r x - 1 : ℝ) : ℂ) * colY d x z) := by
    funext z
    have := unw_col_diff d d' (H * F * H) r hm hmass hr0 hm' hβ' hy' hC' x z
    rw [Pi.sub_apply, Pi.add_apply, this, hXz z]
  have ha : ∀ z, |r z / r x| ≤ 2 := fun z => by
    rw [abs_of_pos (div_pos (hr0 z) (hr0 x)), div_le_iff₀ (hr0 x)]
    linarith [(hr z).2, (hr x).1]
  have hb : ∀ z, |r z / r x - 1| ≤ 3 * t := fun z => by
    have h1 : r z / r x - 1 = (r z - r x) / r x := by rw [sub_div, div_self (hr0 x).ne']
    have h2 : |r z - r x| ≤ 2 * t := by
      have := hrt z
      have := hrt x
      calc |r z - r x| = |(r z - 1) - (r x - 1)| := by ring_nf
        _ ≤ |r z - 1| + |r x - 1| := abs_sub _ _
        _ ≤ 2 * t := by linarith
    rw [h1, abs_div, abs_of_pos (hr0 x), div_le_iff₀ (hr0 x)]
    have := mul_le_mul_of_nonneg_left (hr x).1 ht
    linarith
  have hVn : ∀ p : ℝ, 0 < p → wNorm p d.mass V ≤ σ⁻¹ * wNorm p d.mass Xv := fun p hp => by
    refine unw_wNorm_mono hp hmass (inv_nonneg.2 hσpos.le) fun z => ?_
    rw [hV, norm_div, Complex.norm_real, Real.norm_of_nonneg hσpos.le, div_eq_inv_mul]
  have hHe : wNorm 2 d.mass (H *ᵥ e) ≤ s0 * σ := hcolH x
  have hFHe : wNorm 2 d.mass (F *ᵥ (H *ᵥ e)) ≤ q * (s0 * σ) :=
    (hFq _).trans (mul_le_mul_of_nonneg_left hHe hq)
  have hX2 : wNorm 2 d.mass Xv ≤ q * (s0 * σ) := (hHc _).trans hFHe
  have hX4 : wNorm 4 d.mass Xv ≤ Real.sqrt T * (q * (s0 * σ)) :=
    (hdualH _).trans (mul_le_mul_of_nonneg_left hFHe (Real.sqrt_nonneg _))
  have hV2 : wNorm 2 d.mass V ≤ q * s0 := by
    refine (hVn 2 (by norm_num)).trans ?_
    calc σ⁻¹ * wNorm 2 d.mass Xv ≤ σ⁻¹ * (q * (s0 * σ)) :=
          mul_le_mul_of_nonneg_left hX2 (inv_nonneg.2 hσpos.le)
      _ = q * s0 := by field_simp
  have hV4 : wNorm 4 d.mass V ≤ Real.sqrt T * (q * s0) := by
    refine (hVn 4 (by norm_num)).trans ?_
    calc σ⁻¹ * wNorm 4 d.mass Xv ≤ σ⁻¹ * (Real.sqrt T * (q * (s0 * σ))) :=
          mul_le_mul_of_nonneg_left hX4 (inv_nonneg.2 hσpos.le)
      _ = Real.sqrt T * (q * s0) := by field_simp
  have hnorm : ∀ (p : ℝ) (hp : 1 ≤ p), wNorm p d.mass (colY d' x - colY d x) ≤
      2 * wNorm p d.mass V + 3 * t * wNorm p d.mass (colY d x) := fun p hp => by
    have hp0 : 0 < p := by linarith
    rw [hdiff]
    refine (unw_wNorm_add hp hmass _ _).trans (add_le_add ?_ ?_)
    · refine unw_wNorm_mono hp0 hmass (by norm_num) fun z => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (ha z) (norm_nonneg _)
    · refine unw_wNorm_mono hp0 hmass (by linarith) fun z => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)
  refine ⟨?_, ?_⟩
  · refine (hnorm 2 (by norm_num)).trans ?_
    rw [hY2 x]
    linarith
  · refine (hnorm 4 (by norm_num)).trans ?_
    have := hY4 x
    have h3 : 3 * t * wNorm 4 d.mass (colY d x) ≤ 3 * t * K4 :=
      mul_le_mul_of_nonneg_left this (by linarith)
    linarith


/-- The mixed-norm change `‖C⁺ − C‖_mix ≤ 4‖𝔥‖_mix‖F‖ + 3t‖C‖_mix` at the base weight. -/
private theorem unw_mix (d d' : RespData l) (H F : Matrix (Site l) (Site l) ℂ) (r : Site l → ℝ)
    (t q T X : ℝ) (hmass : ∀ x, 0 < d.mass x)
    (hr : ∀ x, 2 / 3 ≤ r x ∧ r x ≤ 5 / 4) (hrt : ∀ x, |r x - 1| ≤ t) (ht : 0 ≤ t)
    (hq : 0 ≤ q) (hT0 : 0 ≤ T) (hX : 0 ≤ X)
    (hC' : d'.C = diagonal (fun x => ((r x : ℝ) : ℂ)) * (d.C + H * F * H) *
      diagonal (fun x => ((r x : ℝ) : ℂ)))
    (hmixC : MixLe d.mass d.C X)
    (hdualH : ∀ v, wNorm 4 d.mass (H *ᵥ v) ≤ Real.sqrt T * wNorm 2 d.mass v)
    (hH2 : ∀ y, wNorm 2 d.mass (H *ᵥ y) ≤ Real.sqrt T * wNorm (4 / 3) d.mass y)
    (hFq : ∀ f, wNorm 2 d.mass (F *ᵥ f) ≤ q * wNorm 2 d.mass f) :
    MixLe d.mass (d'.C - d.C) (4 * T * q + 3 * t * X) := by
  set dr : Matrix (Site l) (Site l) ℂ := diagonal (fun x => ((r x : ℝ) : ℂ)) with hdr
  set dm : Matrix (Site l) (Site l) ℂ := diagonal (fun x => ((r x - 1 : ℝ) : ℂ)) with hdm
  have hdm' : dm = dr - 1 := by
    rw [hdr, hdm, ← Matrix.diagonal_one, Matrix.diagonal_sub]
    congr 1
    funext x
    push_cast
    ring
  have hmat : d'.C - d.C = dr * (H * F * H) * dr + dm * d.C * dr + d.C * dm := by
    rw [hC', hdm']
    noncomm_ring
  have hr0 : ∀ x, 0 < r x := fun x => lt_of_lt_of_le (by norm_num) (hr x).1
  have hdr2 : ∀ z, |r z| ≤ 2 := fun z => by
    rw [abs_of_pos (hr0 z)]
    linarith [(hr z).2]
  intro v
  set w := wNorm (4 / 3) d.mass v with hw
  have hw0 : 0 ≤ w := unw_wNorm_nonneg _ hmass v
  have hdrv : wNorm (4 / 3) d.mass (dr *ᵥ v) ≤ 2 * w :=
    unw_diag_norm (by norm_num) hmass r (by norm_num) hdr2 v
  have hdmv : wNorm (4 / 3) d.mass (dm *ᵥ v) ≤ t * w :=
    unw_diag_norm (by norm_num) hmass (fun z => r z - 1) ht hrt v
  have h1 : wNorm 4 d.mass ((dr * (H * F * H) * dr) *ᵥ v) ≤ 4 * T * q * w := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    refine (unw_diag_norm (by norm_num) hmass r (by norm_num) hdr2 _).trans ?_
    have h2 := (hdualH _).trans (mul_le_mul_of_nonneg_left
      ((hFq _).trans (mul_le_mul_of_nonneg_left ((hH2 _).trans
        (mul_le_mul_of_nonneg_left hdrv (Real.sqrt_nonneg _))) hq)) (Real.sqrt_nonneg _))
    have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)
    have h4 : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT0
    have h5 : 2 * (Real.sqrt T * (q * (Real.sqrt T * (2 * w)))) =
        4 * (Real.sqrt T * Real.sqrt T) * q * w := by ring
    rw [h4] at h5
    linarith
  have h2 : wNorm 4 d.mass ((dm * d.C * dr) *ᵥ v) ≤ 2 * t * X * w := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    refine (unw_diag_norm (by norm_num) hmass (fun z => r z - 1) ht hrt _).trans ?_
    have := mul_le_mul_of_nonneg_left ((hmixC _).trans (mul_le_mul_of_nonneg_left hdrv hX)) ht
    calc _ ≤ _ := this
      _ = 2 * t * X * w := by ring
  have h3 : wNorm 4 d.mass ((d.C * dm) *ᵥ v) ≤ t * X * w := by
    rw [← Matrix.mulVec_mulVec]
    refine (hmixC _).trans ?_
    calc X * wNorm (4 / 3) d.mass (dm *ᵥ v) ≤ X * (t * w) :=
          mul_le_mul_of_nonneg_left hdmv hX
      _ = t * X * w := by ring
  rw [hmat, Matrix.add_mulVec, Matrix.add_mulVec]
  have e1 := unw_wNorm_add (p := 4) (by norm_num) hmass
    ((dr * (H * F * H) * dr) *ᵥ v + (dm * d.C * dr) *ᵥ v) ((d.C * dm) *ᵥ v)
  have e2 := unw_wNorm_add (p := 4) (by norm_num) hmass ((dr * (H * F * H) * dr) *ᵥ v)
    ((dm * d.C * dr) *ᵥ v)
  linarith


/-- (15.13) [co:unweighted] for an explicit continued state: the three changes at both weights
in terms of `‖F‖ ≤ q`, `‖𝔥^{1/2}‖`-bounds and `|r − 1| ≤ t`. -/
private theorem unw_main (d d' : RespData l) (H F : Matrix (Site l) (Site l) ℂ) (r : Site l → ℝ)
    (C₇ C A T t q : ℝ) (hβ : 0 < d.β) (hm : 0 < d.m) (hy : ∀ x, 0 < d.y x)
    (hL : (realL d).IsSymm) (hdet : IsUnit d.C.det)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hdiag : ∀ x, d.ν x = d.G x x)
    (hr : ∀ x, 2 / 3 ≤ r x ∧ r x ≤ 5 / 4) (hrt : ∀ x, |r x - 1| ≤ t) (ht : 0 ≤ t)
    (hq : 0 ≤ q) (hT0 : 0 ≤ T) (hm' : d'.m = d.m) (hβ' : d'.β = d.β)
    (hy' : ∀ x, d'.y x = d.y x * r x ^ 2)
    (hC' : d'.C = diagonal (fun x => ((r x : ℝ) : ℂ)) * (d.C + H * F * H) *
      diagonal (fun x => ((r x : ℝ) : ℂ)))
    (hHerm : Hᴴ = H) (hcontr : ∀ y : Site l → ℂ, ∑ a, ‖(H *ᵥ y) a‖ ^ 2 ≤ ∑ a, ‖y a‖ ^ 2)
    (hquad : ∀ y : Site l → ℂ, ∑ a, ‖(H *ᵥ y) a‖ ^ 2 ≤ T * wNorm (4 / 3) d.mass y ^ 2)
    (hcol : ∀ x, ∑ a, ‖(H *ᵥ Pi.single x (1 : ℂ)) a‖ ^ 2 ≤ C₇ * jumpW d x)
    (hF : ∀ f : Site l → ℂ, ∑ a, ‖(F *ᵥ f) a‖ ^ 2 ≤ q ^ 2 * ∑ a, ‖f a‖ ^ 2)
    (hJ : d.J 0 ≤ C * A ^ 4) (hmixC : MixLe d.mass d.C (C * A ^ 2)) (hC : 0 < C) (hA : 0 < A) :
    ∀ c ∈ ({d.mass, d'.mass} : Set (Site l → ℝ)),
      (∀ x, wNorm 2 c (colY d' x - colY d x) ≤ 2 * (q * Real.sqrt (max C₇ 0)) + 3 * t ∧
        wNorm 4 c (colY d' x - colY d x) ≤ 2 * (2 * (Real.sqrt T * (q * Real.sqrt (max C₇ 0))) +
          3 * t * (Real.sqrt (Real.sqrt C) * A))) ∧
      MixLe c (d'.C - d.C) (4 * (4 * T * q + 3 * t * (C * A ^ 2))) := by
  have hmass : ∀ x, 0 < d.mass x := fun x => by
    simp only [RespData.mass, RespData.h]
    have := hy x
    positivity
  have hr0 : ∀ x, 0 < r x := fun x => lt_of_lt_of_le (by norm_num) (hr x).1
  have hmassr : ∀ x, d'.mass x = d.mass x * r x ^ 4 := unw_mass_new d d' r hm' hβ' hy'
  have hmass' : ∀ x, 0 < d'.mass x := fun x => by
    rw [hmassr]
    have := hmass x
    have := hr0 x
    positivity
  obtain ⟨hTr1, hTr4, hTr43⟩ := unw_weight_transfer hmass hmass' (fun a => (hr a).1) hmassr
  obtain ⟨hsymm, hsum⟩ := unw_old_column d hL hdet hroot hy hdiag
  have hY2 := unw_old_two d hm hβ hy hsum d.mass
  have hK4 : 0 ≤ Real.sqrt (Real.sqrt C) * A := by positivity
  have hY4 : ∀ x, wNorm 4 d.mass (colY d x) ≤ Real.sqrt (Real.sqrt C) * A := fun x => by
    have h1 := (unw_old_four d hm hmass hsymm x).trans hJ
    have h2 : (Real.sqrt (Real.sqrt C) * A) ^ 4 = C * A ^ 4 := by
      rw [mul_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul (Real.sqrt (Real.sqrt C)),
        Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hC.le]
    exact (pow_le_pow_iff_left₀ (n := 4) (unw_wNorm_nonneg _ hmass _) hK4 (by norm_num)).1
      (by rw [h2]; exact h1)
  have hdualH : ∀ v, wNorm 4 d.mass (H *ᵥ v) ≤ Real.sqrt T * wNorm 2 d.mass v := fun v => by
    rw [unw_wNorm_two]
    exact unw_dual hmass hHerm hT0 hquad v
  have hH2 : ∀ y, wNorm 2 d.mass (H *ᵥ y) ≤ Real.sqrt T * wNorm (4 / 3) d.mass y := fun y => by
    rw [unw_wNorm_two]
    calc Real.sqrt (∑ a, ‖(H *ᵥ y) a‖ ^ 2) ≤ Real.sqrt (T * wNorm (4 / 3) d.mass y ^ 2) :=
          Real.sqrt_le_sqrt (hquad y)
      _ = Real.sqrt T * wNorm (4 / 3) d.mass y := by
          rw [Real.sqrt_mul hT0, Real.sqrt_sq (unw_wNorm_nonneg _ hmass y)]
  have hHc : ∀ y, wNorm 2 d.mass (H *ᵥ y) ≤ wNorm 2 d.mass y := fun y => by
    rw [unw_wNorm_two, unw_wNorm_two]
    exact Real.sqrt_le_sqrt (hcontr y)
  have hFq : ∀ f, wNorm 2 d.mass (F *ᵥ f) ≤ q * wNorm 2 d.mass f := fun f => by
    rw [unw_wNorm_two, unw_wNorm_two]
    calc Real.sqrt (∑ a, ‖(F *ᵥ f) a‖ ^ 2) ≤ Real.sqrt (q ^ 2 * ∑ a, ‖f a‖ ^ 2) :=
          Real.sqrt_le_sqrt (hF f)
      _ = q * Real.sqrt (∑ a, ‖f a‖ ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq]
  have hcolH : ∀ x, wNorm 2 d.mass (H *ᵥ Pi.single x 1) ≤
      Real.sqrt (max C₇ 0) * Real.sqrt (d.m * d.mass x) := fun x => by
    rw [unw_wNorm_two, ← Real.sqrt_mul (le_max_right _ _)]
    refine Real.sqrt_le_sqrt ((hcol x).trans ?_)
    rw [jumpW, ← unw_mass_eq d hm x]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_pos hm (hmass x)).le
  have hcols := fun x => unw_cols d d' H F r t q T (Real.sqrt (max C₇ 0))
    (Real.sqrt (Real.sqrt C) * A) hm hmass hr hrt ht hq hm' hβ' hy' hC' hY2 hY4 hdualH hHc hFq
    hcolH x
  have hmixb := unw_mix d d' H F r t q T (C * A ^ 2) hmass hr hrt ht hq hT0 (by positivity) hC'
    hmixC hdualH hH2 hFq
  have hs : 0 ≤ Real.sqrt (max C₇ 0) := Real.sqrt_nonneg _
  have hE4 : 0 ≤ 2 * (Real.sqrt T * (q * Real.sqrt (max C₇ 0))) +
      3 * t * (Real.sqrt (Real.sqrt C) * A) := by positivity
  have hM0 : 0 ≤ 4 * T * q + 3 * t * (C * A ^ 2) := by positivity
  intro c hc
  rcases hc with rfl | hc
  · refine ⟨fun x => ⟨(hcols x).1, (hcols x).2.trans ?_⟩, fun v => (hmixb v).trans ?_⟩
    · linarith
    · have := unw_wNorm_nonneg (4 / 3) hmass v
      nlinarith
  · have hc' : c = d'.mass := hc
    subst hc'
    refine ⟨fun x => ⟨?_, ?_⟩, fun v => ?_⟩
    · rw [hTr1]
      exact (hcols x).1
    · refine (hTr4 _).trans ?_
      have := (hcols x).2
      linarith
    · calc wNorm 4 d'.mass ((d'.C - d.C) *ᵥ v) ≤ 2 * wNorm 4 d.mass ((d'.C - d.C) *ᵥ v) :=
          hTr4 _
        _ ≤ 2 * ((4 * T * q + 3 * t * (C * A ^ 2)) * wNorm (4 / 3) d.mass v) :=
          mul_le_mul_of_nonneg_left (hmixb v) (by norm_num)
        _ ≤ 2 * ((4 * T * q + 3 * t * (C * A ^ 2)) * (2 * wNorm (4 / 3) d'.mass v)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hTr43 v) hM0) (by norm_num)
        _ = 4 * (4 * T * q + 3 * t * (C * A ^ 2)) * wNorm (4 / 3) d'.mass v := by ring


/-- The pencil of (15.10) [co:wood] depends on `(J, Φ)` only through `J Φ Jᵀ`. -/
private theorem unw_pencil_eq (L J Φ M : Matrix (Site l) (Site l) ℝ) (hM : M = J * Φ * Jᵀ)
    (v : Site l → ℂ) : CommonJump.pencil L J Φ v = CommonJump.pencil L 1 M v := by
  subst hM
  simp [CommonJump.pencil]

/-- The continued state of Proposition 9 [co:jump] with a constant `C₀(C₇)` independent of the
size of the torus: the fixed point `u`, the field and resolvent of the continued state, and
`L₁(u) − C = 𝔥^{1/2}F𝔥^{1/2}` with `‖F‖ ≤ 4ρ(δ + t)`. -/
private theorem unw_spec (C₇ : ℝ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l)
      (ℰ J Φ : Matrix (Site l) (Site l) ℝ) (ρ δ t KQ : ℝ),
      0 < d.β → (∀ x, 0 < d.y x) → IsUnit d.C.det →
      d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) →
      (realL d).IsSymm → Φ.IsSymm → jumpPhi d ℰ = J * Φ * Jᵀ →
      1 ≤ ρ → 0 ≤ δ → 0 ≤ t → 1 ≤ KQ →
      (∀ u : Site l → ℝ, ∑ x, (Jᵀ *ᵥ u) x ^ 2 ≤ ρ * (u ⬝ᵥ (dpow (-0.98) (realL d) *ᵥ u))) →
      (∀ u : Site l → ℝ, ∑ x, (Φ *ᵥ u) x ^ 2 ≤ δ ^ 2 * ∑ x, u x ^ 2) →
      (∀ x, dpow 1.02 (realL d) x x ≤ C₇ * jumpW d x) →
      (∀ (f : Site l → ℂ) (B : ℝ), (∀ x, ‖((1 - transfer (realL d) (jumpW d)) *ᵥ f) x‖ ≤ B) →
        ∀ x, ‖f x‖ ≤ KQ * B) →
      C₀ * KQ * ρ * (δ + t) ≤ 1 → C₀ * KQ * ρ * δ ≤ t →
      ∃ (u : Site l → ℂ) (F : Matrix (Site l) (Site l) ℂ),
        (∀ x, ‖u x‖ ≤ t) ∧ (∀ x, 0 < 1 + (u x).im) ∧
        (jumpState d ℰ t).m = d.m ∧ (jumpState d ℰ t).β = d.β ∧
        (jumpState d ℰ t).ν = (fun x => d.ν x + (d.y x : ℂ) * u x) ∧
        (jumpState d ℰ t).C =
          diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)) *
            (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u)⁻¹ *
            diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)) ∧
        (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u)⁻¹ - d.C =
          (dpow 0.51 (realL d)).map Complex.ofReal * F *
            (dpow 0.51 (realL d)).map Complex.ofReal ∧
        ∀ f : Site l → ℂ, ∑ x, ‖(F *ᵥ f) x‖ ^ 2 ≤ (4 * ρ * (δ + t)) ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  classical
  obtain ⟨C₀, hC₀, hcont⟩ := CommonJump.continuation C₇
  refine ⟨C₀, hC₀, ?_⟩
  intro l _ d ℰ J Φ ρ δ t KQ hβ hy hdet hroot hL hΦs hΦJ hρ hδ ht hKQ hJ hΦ h𝔥 hQ hc1 hc2
  have hw : ∀ x, 0 < jumpW d x := fun x => by
    have := hy x
    simp only [jumpW]
    positivity
  obtain ⟨u, hu, hpos, hfix, huniq, -, F, hF, hFn⟩ :=
    hcont (realL d) J Φ (jumpW d) ρ δ t KQ hL hΦs hw hρ hδ ht hKQ hJ hΦ h𝔥 hQ hc1 hc2
  have hres : CommonJump.resolvent (realL d) = d.C := by
    rw [CommonJump.resolvent, ← hroot]
    exact Matrix.nonsing_inv_nonsing_inv _ hdet
  have hFM : ∀ v, fieldMap (realL d) J Φ (jumpW d) v =
      fieldMap (realL d) 1 (jumpPhi d ℰ) (jumpW d) v := fun v => by
    unfold CommonJump.fieldMap
    rw [unw_pencil_eq (realL d) J Φ _ hΦJ v]
  have hfix' : fieldMap (realL d) 1 (jumpPhi d ℰ) (jumpW d) u = u := by
    rw [← hFM]
    exact hfix
  have hok : JumpOk d ℰ t :=
    ⟨u, ⟨hu, hfix'⟩, fun v hv => huniq v hv.1 (by rw [hFM]; exact hv.2)⟩
  have hch : hok.exists.choose = u := hok.unique hok.exists.choose_spec ⟨hu, hfix'⟩
  have hjs : jumpState d ℰ t =
      ⟨d.m, d.β, (diagonal (jumpRinv d)).map Complex.ofReal *
        (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u)⁻¹ *
        (diagonal (jumpRinv d)).map Complex.ofReal,
        fun x => d.ν x + (d.y x : ℂ) * u x⟩ := by
    rw [jumpState, dite_eq_left_of_eq_true (eq_true hok)]
    simp only [hch]
  refine ⟨u, F, hu, hpos, by rw [hjs], by rw [hjs], by rw [hjs], ?_, ?_, hFn⟩
  · rw [hjs]
    have hy' : ∀ (G' : Matrix (Site l) (Site l) ℂ) (a : Site l),
        ({ m := d.m, β := d.β, G := G', ν := fun x => d.ν x + (d.y x : ℂ) * u x } :
          RespData l).y a = d.y a * (1 + (u a).im) := fun G' a => by
      change (d.ν a + (d.y a : ℂ) * u a).im = _
      simp [RespData.y]
      ring
    rw [Matrix.diagonal_map (by simp)]
    ext a b
    simp only [RespData.C, Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [hy', hy']
    have hβs := Real.sqrt_pos.2 hβ
    have ha := Real.sqrt_pos.2 (hy a)
    have hb := Real.sqrt_pos.2 (hy b)
    have hβ' : ((d.β : ℝ) : ℂ) = ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    simp only [jumpRinv, Real.sqrt_mul hβ.le, Real.sqrt_mul (hy a).le, Real.sqrt_mul (hy b).le, hβ']
    have h1 : ((Real.sqrt d.β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβs.ne'
    have h2 : ((Real.sqrt (d.y a) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    have h3 : ((Real.sqrt (d.y b) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
    push_cast
    field_simp
  · rw [← unw_pencil_eq _ J Φ _ hΦJ, ← hres]
    exact hF


/-- The constant bookkeeping of (15.13) [co:unweighted]: the three explicit bounds are at most
`C_uK_Qρ¹³M₁(δ + t)` times `1`, `A`, `A²`. -/
private theorem unw_arith (C₇ C Ch Cu KQ ρ δ t A M₁ : ℝ) (hC : 0 < C) (hCh0 : 0 < Ch)
    (hCu2 : 2 ≤ Cu)
    (hCu3 : (8 * Real.sqrt (max C₇ 0) + 3) + (16 * Real.sqrt Ch * Real.sqrt (max C₇ 0) +
      6 * Real.sqrt (Real.sqrt C)) + (64 * Ch + 12 * C) ≤ Cu)
    (hρ : 1 ≤ ρ) (hδ : 0 ≤ δ) (ht : 0 ≤ t) (hKQ : 1 ≤ KQ) (hA : 0 < A) (hM₁ : 1 ≤ M₁) :
    2 * (4 * ρ * (δ + t) * Real.sqrt (max C₇ 0)) + 3 * t ≤ Cu * KQ * ρ ^ 13 * M₁ * (δ + t) ∧
    2 * (2 * (Real.sqrt (Ch * (M₁ * A ^ 2)) * (4 * ρ * (δ + t) * Real.sqrt (max C₇ 0))) +
      3 * t * (Real.sqrt (Real.sqrt C) * A)) ≤ Cu * KQ * ρ ^ 13 * M₁ * (δ + t) * A ∧
    4 * (4 * (Ch * (M₁ * A ^ 2)) * (4 * ρ * (δ + t)) + 3 * t * (C * A ^ 2)) ≤
      Cu * KQ * ρ ^ 13 * M₁ * (δ + t) * A ^ 2 := by
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = Cu * KQ * ρ ^ 13 * M₁ * (δ + t) := ⟨_, rfl⟩
  rw [← hη]
  have hE : 0 ≤ δ + t := by linarith
  have hKρ0 : 0 ≤ KQ * ρ := mul_nonneg (by linarith) (by linarith)
  have hs0 : 0 ≤ Real.sqrt (max C₇ 0) := Real.sqrt_nonneg _
  have hsCh : 0 ≤ Real.sqrt Ch := Real.sqrt_nonneg _
  have hK4 : 0 ≤ Real.sqrt (Real.sqrt C) := Real.sqrt_nonneg _
  have hρ0 : 0 ≤ ρ := by linarith
  have hM0 : 0 ≤ M₁ := by linarith
  have hρM : 1 ≤ ρ * M₁ := one_le_mul_of_one_le_of_one_le hρ hM₁
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ρ * M₁ * (δ + t) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hEP : δ + t ≤ P := by rw [hP]; nlinarith
  have htP : t ≤ P := by linarith
  have hρEP : ρ * (δ + t) ≤ P := by rw [hP]; nlinarith [mul_nonneg hρ0 hE]
  have hρ13 : ρ ≤ KQ * ρ ^ 13 := by
    calc ρ ≤ ρ ^ 13 := le_self_pow₀ hρ (by norm_num)
      _ ≤ KQ * ρ ^ 13 := le_mul_of_one_le_left (by positivity) hKQ
  have hCuP : Cu * P ≤ η := by
    rw [hP, hη]
    have h1 : 0 ≤ Cu := by linarith
    have h2 : 0 ≤ M₁ * (δ + t) := by positivity
    calc Cu * (ρ * M₁ * (δ + t)) = Cu * ρ * (M₁ * (δ + t)) := by ring
      _ ≤ Cu * (KQ * ρ ^ 13) * (M₁ * (δ + t)) := by gcongr
      _ = _ := by ring
  have hcoef1 : 8 * Real.sqrt (max C₇ 0) + 3 ≤ Cu := by
    linarith [hCu3, mul_nonneg hsCh hs0, hK4, hCh0, hC]
  have hcoef2 : 16 * Real.sqrt Ch * Real.sqrt (max C₇ 0) + 6 * Real.sqrt (Real.sqrt C) ≤ Cu := by
    linarith [hCu3, mul_nonneg hsCh hs0, hK4, hCh0, hC]
  have hcoef3 : 64 * Ch + 12 * C ≤ Cu := by
    linarith [hCu3, mul_nonneg hsCh hs0, hK4, hCh0, hC]
  have hsT : Real.sqrt (Ch * (M₁ * A ^ 2)) ≤ Real.sqrt Ch * M₁ * A := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 : Real.sqrt Ch ^ 2 = Ch := Real.sq_sqrt hCh0.le
    calc Ch * (M₁ * A ^ 2) ≤ Ch * (M₁ ^ 2 * A ^ 2) := by
          have : M₁ ≤ M₁ ^ 2 := by nlinarith
          gcongr
      _ = (Real.sqrt Ch * M₁ * A) ^ 2 := by rw [mul_pow, mul_pow, h1]; ring
  have hq4 : 0 ≤ 4 * ρ * (δ + t) := by positivity
  have hη2 : 2 * (4 * ρ * (δ + t) * Real.sqrt (max C₇ 0)) + 3 * t ≤ η := by
    have a1 : Real.sqrt (max C₇ 0) * (ρ * (δ + t)) ≤ Real.sqrt (max C₇ 0) * P :=
      mul_le_mul_of_nonneg_left hρEP hs0
    calc 2 * (4 * ρ * (δ + t) * Real.sqrt (max C₇ 0)) + 3 * t
        = 8 * (Real.sqrt (max C₇ 0) * (ρ * (δ + t))) + 3 * t := by ring
      _ ≤ 8 * (Real.sqrt (max C₇ 0) * P) + 3 * P := by linarith
      _ = (8 * Real.sqrt (max C₇ 0) + 3) * P := by ring
      _ ≤ Cu * P := mul_le_mul_of_nonneg_right hcoef1 hP0
      _ ≤ η := hCuP
  have hη4 : 2 * (2 * (Real.sqrt (Ch * (M₁ * A ^ 2)) * (4 * ρ * (δ + t) * Real.sqrt (max C₇ 0))) +
      3 * t * (Real.sqrt (Real.sqrt C) * A)) ≤ η * A := by
    have b1 : Real.sqrt (Ch * (M₁ * A ^ 2)) * (4 * ρ * (δ + t) * Real.sqrt (max C₇ 0)) ≤
        (Real.sqrt Ch * M₁ * A) * (4 * ρ * (δ + t) * Real.sqrt (max C₇ 0)) :=
      mul_le_mul_of_nonneg_right hsT (by positivity)
    have b1' : (Real.sqrt Ch * M₁ * A) * (4 * ρ * (δ + t) * Real.sqrt (max C₇ 0)) =
        4 * Real.sqrt Ch * Real.sqrt (max C₇ 0) * A * P := by rw [hP]; ring
    have b2 : t * (Real.sqrt (Real.sqrt C) * A) ≤ P * (Real.sqrt (Real.sqrt C) * A) :=
      mul_le_mul_of_nonneg_right htP (by positivity)
    have hηA : Cu * P * A ≤ η * A := mul_le_mul_of_nonneg_right hCuP hA.le
    have hcA : (16 * Real.sqrt Ch * Real.sqrt (max C₇ 0) + 6 * Real.sqrt (Real.sqrt C)) * P * A ≤
        Cu * P * A := by
      have := mul_le_mul_of_nonneg_right hcoef2 (mul_nonneg hP0 hA.le)
      linarith
    calc _ ≤ 2 * (2 * ((Real.sqrt Ch * M₁ * A) * (4 * ρ * (δ + t) * Real.sqrt (max C₇ 0))) +
          3 * (P * (Real.sqrt (Real.sqrt C) * A))) := by linarith
      _ = (16 * Real.sqrt Ch * Real.sqrt (max C₇ 0) + 6 * Real.sqrt (Real.sqrt C)) * P * A := by
          rw [b1']
          ring
      _ ≤ η * A := hcA.trans hηA
  have hη6 : 4 * (4 * (Ch * (M₁ * A ^ 2)) * (4 * ρ * (δ + t)) + 3 * t * (C * A ^ 2)) ≤
      η * A ^ 2 := by
    have c1 : t * (C * A ^ 2) ≤ P * (C * A ^ 2) := mul_le_mul_of_nonneg_right htP (by positivity)
    have c1' : 4 * (Ch * (M₁ * A ^ 2)) * (4 * ρ * (δ + t)) = 16 * Ch * A ^ 2 * P := by
      rw [hP]
      ring
    have hηA : Cu * P * A ^ 2 ≤ η * A ^ 2 := mul_le_mul_of_nonneg_right hCuP (by positivity)
    have hcA : (64 * Ch + 12 * C) * P * A ^ 2 ≤ Cu * P * A ^ 2 := by
      have := mul_le_mul_of_nonneg_right hcoef3 (mul_nonneg hP0 (sq_nonneg A))
      linarith
    calc 4 * (4 * (Ch * (M₁ * A ^ 2)) * (4 * ρ * (δ + t)) + 3 * t * (C * A ^ 2))
        ≤ 4 * (4 * (Ch * (M₁ * A ^ 2)) * (4 * ρ * (δ + t)) + 3 * (P * (C * A ^ 2))) := by
          linarith
      _ = (64 * Ch + 12 * C) * P * A ^ 2 := by
          rw [c1']
          ring
      _ ≤ η * A ^ 2 := hcA.trans hηA
  exact ⟨hη2, hη4, hη6⟩

/-- (15.13) [co:unweighted] in the weights `c ∈ {c, c⁺}`: the Euclidean and fourth column changes
and the mixed change, at error `C_uK_Qρ¹³(δ + t)`, with `J ≤ CA⁴`, `‖C‖_mix ≤ CA²` and
`‖N_ω‖_mix ≤ M₁A²`. -/
theorem jump_unweighted (C₇ C : ℝ) (hC : 0 < C) :
    ∃ Cu : ℝ, 0 < Cu ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l) (ℰ J Φ : Matrix (Site l) (Site l) ℝ)
      (ρ δ t KQ A M₁ : ℝ), ContHyp C₇ Cu d ℰ J Φ ρ δ t KQ → (∀ x, d.ν x = d.G x x) →
      (∀ x, C⁻¹ ≤ d.y x ∧ d.y x ≤ C) → 0 < d.m → 0 < A → 1 ≤ M₁ → d.J 0 ≤ C * A ^ 4 →
      MixLe d.mass d.C (C * A ^ 2) →
      (∀ w : ℝ, 1 ≤ w → MixLe d.mass (passiveN d.C w) (M₁ * A ^ 2)) →
      let d' := jumpState d ℰ t
      let η := Cu * KQ * ρ ^ 13 * M₁ * (δ + t)
      ∀ c ∈ ({d.mass, d'.mass} : Set (Site l → ℝ)),
        (∀ x, wNorm 2 c (colY d' x - colY d x) ≤ η ∧ wNorm 4 c (colY d' x - colY d x) ≤ η * A) ∧
        MixLe c (d'.C - d.C) (η * A ^ 2) := by
  classical
  obtain ⟨C₀, hC₀, hspec⟩ := unw_spec C₇
  obtain ⟨Ch, hCh⟩ : ∃ Ch : ℝ, Ch = 2 ^ ((1.02 : ℝ) + 1) / (1 - 2 ^ (1 - (1.02 : ℝ))) := ⟨_, rfl⟩
  have hCh0 : 0 < Ch := by
    have : (2 : ℝ) ^ (1 - (1.02 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
    rw [hCh]
    exact div_pos (Real.rpow_pos_of_pos two_pos _) (by linarith)
  obtain ⟨Cu, hCu⟩ : ∃ Cu : ℝ, Cu = max (max C₀ 2)
      ((8 * Real.sqrt (max C₇ 0) + 3) + (16 * Real.sqrt Ch * Real.sqrt (max C₇ 0) +
        6 * Real.sqrt (Real.sqrt C)) + (64 * Ch + 12 * C)) := ⟨_, rfl⟩
  have hCu0 : C₀ ≤ Cu := hCu ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hCu2 : 2 ≤ Cu := hCu ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hCu3 : (8 * Real.sqrt (max C₇ 0) + 3) + (16 * Real.sqrt Ch * Real.sqrt (max C₇ 0) +
      6 * Real.sqrt (Real.sqrt C)) + (64 * Ch + 12 * C) ≤ Cu := hCu ▸ le_max_right _ _
  refine ⟨Cu, by linarith, ?_⟩
  intro l _ d ℰ J Φ ρ δ t KQ A M₁ hCont hν hyb hm hA hM₁ hJ hmixC hmixN d' η
  obtain ⟨hβ, hy, hdet, hroot, hL, hΦs, hΦJ, hρ, hδ, ht, hKQ, hJ', hΦ', h𝔥, hQ, hc1, hc2⟩ :=
    hCont
  have hmass : ∀ x, 0 < d.mass x := fun x => by
    simp only [RespData.mass, RespData.h]
    have := hy x
    positivity
  have hE : 0 ≤ δ + t := by linarith
  have hKρ : 1 ≤ KQ * ρ := one_le_mul_of_one_le_of_one_le hKQ hρ
  have hKρ0 : 0 ≤ KQ * ρ := by linarith
  have hc1' : C₀ * KQ * ρ * (δ + t) ≤ 1 := by
    refine le_trans ?_ hc1
    have : C₀ * (KQ * ρ * (δ + t)) ≤ Cu * (KQ * ρ * (δ + t)) :=
      mul_le_mul_of_nonneg_right hCu0 (by positivity)
    linarith
  have hc2' : C₀ * KQ * ρ * δ ≤ t := by
    refine le_trans ?_ hc2
    have : C₀ * (KQ * ρ * δ) ≤ Cu * (KQ * ρ * δ) :=
      mul_le_mul_of_nonneg_right hCu0 (by positivity)
    linarith
  have htle : t ≤ 1 / 2 := by
    have h1 : t ≤ KQ * ρ * (δ + t) := by nlinarith
    have h2 : Cu * (KQ * ρ * (δ + t)) ≤ 1 := by linarith
    nlinarith
  obtain ⟨u, F, hu, hpos, hm', hβ', hν', hC', hP, hF⟩ := hspec l d ℰ J Φ ρ δ t KQ hβ hy hdet hroot
    hL hΦs hΦJ hρ hδ ht hKQ hJ' hΦ' h𝔥 hQ hc1' hc2'
  obtain ⟨r, hr_def⟩ : ∃ r : Site l → ℝ, r = fun x => Real.sqrt (1 + (u x).im) := ⟨_, rfl⟩
  have hr_x : ∀ x, r x = Real.sqrt (1 + (u x).im) := fun x => by rw [hr_def]
  have him : ∀ x, |(u x).im| ≤ t := fun x => (Complex.abs_im_le_norm _).trans (hu x)
  have hs1 : ∀ x, 1 / 2 ≤ 1 + (u x).im ∧ 1 + (u x).im ≤ 3 / 2 := fun x => by
    have := abs_le.1 (him x)
    constructor <;> linarith [this.1, this.2]
  have hrsq : ∀ x, r x ^ 2 = 1 + (u x).im := fun x => by
    rw [hr_x]
    exact Real.sq_sqrt (hpos x).le
  have hr0 : ∀ x, 0 ≤ r x := fun x => by rw [hr_x]; exact Real.sqrt_nonneg _
  have hrb : ∀ x, 2 / 3 ≤ r x ∧ r x ≤ 5 / 4 := fun x => by
    have h0 := hr0 x
    have h2 := hrsq x
    have h3 := hs1 x
    constructor <;> nlinarith
  have hrt : ∀ x, |r x - 1| ≤ t := fun x => by
    have h0 := hr0 x
    have h1 : |r x - 1| * (r x + 1) = |(u x).im| := by
      rw [← abs_of_pos (show 0 < r x + 1 by linarith), ← abs_mul]
      congr 1
      nlinarith [hrsq x]
    calc |r x - 1| ≤ |r x - 1| * (r x + 1) :=
          le_mul_of_one_le_right (abs_nonneg _) (by linarith)
      _ = |(u x).im| := h1
      _ ≤ t := him x
  have hy'' : ∀ x, d'.y x = d.y x * r x ^ 2 := fun x => by
    change ((jumpState d ℰ t).ν x).im = _
    rw [hν', hrsq x]
    simp [RespData.y]
    ring
  have hPinv : (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u)⁻¹ =
      d.C + (dpow 0.51 (realL d)).map Complex.ofReal * F *
        (dpow 0.51 (realL d)).map Complex.ofReal := (sub_eq_iff_eq_add'.1 hP)
  have hC'' : d'.C = diagonal (fun x => ((r x : ℝ) : ℂ)) *
      (d.C + (dpow 0.51 (realL d)).map Complex.ofReal * F *
        (dpow 0.51 (realL d)).map Complex.ofReal) * diagonal (fun x => ((r x : ℝ) : ℂ)) := by
    have e : (diagonal fun x => ((r x : ℝ) : ℂ)) =
        diagonal fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ) := by
      congr 1
      funext x
      rw [hr_x]
    rw [e, ← hPinv]
    exact hC'
  obtain ⟨hHerm, hcontr, hquad0, hcol⟩ := unw_hh d hL hdet hroot hmass C₇ (M₁ * A ^ 2) h𝔥 hmixN
  have hquad : ∀ y : Site l → ℂ, ∑ a, ‖((dpow 0.51 (realL d)).map Complex.ofReal *ᵥ y) a‖ ^ 2 ≤
      Ch * (M₁ * A ^ 2) * wNorm (4 / 3) d.mass y ^ 2 := fun y => by
    rw [hCh]
    exact hquad0 y
  have hq : 0 ≤ 4 * ρ * (δ + t) := by positivity
  have hT0 : 0 ≤ Ch * (M₁ * A ^ 2) := by positivity
  have hmain := unw_main d d' ((dpow 0.51 (realL d)).map Complex.ofReal) F r C₇ C A
    (Ch * (M₁ * A ^ 2)) t (4 * ρ * (δ + t)) hβ hm hy hL hdet hroot hν hrb hrt ht hq hT0 hm' hβ'
    hy'' hC'' hHerm hcontr hquad hcol hF hJ hmixC hC hA
  obtain ⟨hη2, hη4, hη6⟩ := unw_arith C₇ C Ch Cu KQ ρ δ t A M₁ hC hCh0 hCu2 hCu3 hρ hδ ht hKQ hA hM₁
  have hηA : 0 ≤ η * A ^ 2 := le_trans (by positivity) hη6
  intro c hc
  obtain ⟨hmain1, hmain2⟩ := hmain c hc
  refine ⟨fun x => ⟨(hmain1 x).1.trans hη2, (hmain1 x).2.trans hη4⟩, fun v => ?_⟩
  exact (hmain2 v).trans (mul_le_mul_of_nonneg_right (by linarith)
    (unw_wNorm_nonneg _ (by
      rcases hc with rfl | hc
      · exact hmass
      · have hc' : c = d'.mass := hc
        subst hc'
        intro a
        have hmassr := unw_mass_new d d' r hm' hβ' hy'' a
        have := hmass a
        have := hrb a
        rw [hmassr]
        have h0 : 0 < r a := lt_of_lt_of_le (by norm_num) this.1
        positivity) v))

end Anderson2D.Stage
