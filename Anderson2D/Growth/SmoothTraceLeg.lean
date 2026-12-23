module

public import Anderson2D.Growth.Schedule
public import Anderson2D.Growth.Noise
public import Anderson2D.Growth.TraceCalc

/-!
# Exponential moments along a leg for traces of a weighted resolvent

The exponential moment of `f(√w G √w)` along one leg, for the functionals `f` whose increments are
dominated by a contraction pairing plus half a squared Hilbert–Schmidt norm. It is used for
(32.7) [growth:trace].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Probe Anderson2D.TwoGauss
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace Anderson2D.Growth

/-! ### Bilinear contractions -/

/-- The bilinear form `∑ B_xz p_x q_z` is bounded by `‖p‖₂‖q‖₂`. -/
def smoothTraceLeg_contr {ι : Type*} [Fintype ι] (B : Matrix ι ι ℂ) : Prop :=
  ∀ p q : ι → ℂ, ‖∑ x, ∑ z, B x z * p x * q z‖ ≤
    √(∑ x, ‖p x‖ ^ 2) * √(∑ z, ‖q z‖ ^ 2)

section Contr

variable {ι : Type*} [Fintype ι]

/-- A contraction against a sum of rank-one terms: Cauchy–Schwarz in the Hilbert–Schmidt norms. -/
theorem smoothTraceLeg_contr_sum {κ : Type*} [Fintype κ] {B : Matrix ι ι ℂ}
    (hB : smoothTraceLeg_contr B) (p q : κ → ι → ℂ) :
    ‖∑ k, ∑ x, ∑ z, B x z * p k x * q k z‖ ≤
      √(∑ k, ∑ x, ‖p k x‖ ^ 2) * √(∑ k, ∑ z, ‖q k z‖ ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k => √(∑ x, ‖p k x‖ ^ 2))
    (fun k => √(∑ z, ‖q k z‖ ^ 2))
  have e : ∀ f : κ → ι → ℂ, ∑ k, √(∑ x, ‖f k x‖ ^ 2) ^ 2 = ∑ k, ∑ x, ‖f k x‖ ^ 2 := fun f =>
    Finset.sum_congr rfl fun k _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [e, e] at h
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hB _ _).trans h)

/-- The entries of a contraction have modulus at most one. -/
private theorem trace_contr_entry {B : Matrix ι ι ℂ} (hB : smoothTraceLeg_contr B)
    (x z : ι) : ‖B x z‖ ≤ 1 := by
  classical
  have h := hB (Pi.single x 1) (Pi.single z 1)
  have e : ∀ y : ι, ∑ a, ‖(Pi.single y (1 : ℂ) : ι → ℂ) a‖ ^ 2 = 1 := fun y => by
    rw [Finset.sum_eq_single y (fun b _ hb => by simp [Pi.single_eq_of_ne hb])
      (fun hy => absurd (Finset.mem_univ y) hy)]
    simp
  rw [e, e, Real.sqrt_one, one_mul] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  rw [Finset.sum_eq_single x, Finset.sum_eq_single z]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro hz
    exact absurd (Finset.mem_univ z) hz
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

/-- A scalar of modulus at most one is a contraction. -/
theorem smoothTraceLeg_contr_scalar [DecidableEq ι] {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    smoothTraceLeg_contr (ζ • (1 : Matrix ι ι ℂ)) := by
  intro p q
  have e : ∑ x, ∑ z, (ζ • (1 : Matrix ι ι ℂ)) x z * p x * q z = ζ * ∑ x, p x * q x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · simp [mul_assoc]
    · intro b _ hb
      simp [one_apply_ne hb.symm]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  rw [e, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hζ).trans ((norm_sum_le _ _).trans ?_)
  simp only [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- The entrywise conjugate of a matrix of operator norm at most one, read through a bijection
of the indices, is a contraction. -/
theorem smoothTraceLeg_contr_of_norm {N : ℕ} (e : Fin N ≃ ι) (B : Matrix (Fin N) (Fin N) ℂ)
    (hB : ‖B‖ ≤ 1) : smoothTraceLeg_contr (of fun x z : ι => star (B (e.symm x) (e.symm z))) := by
  intro p q
  have h1 : ∑ x, ∑ z, (of fun x z : ι => star (B (e.symm x) (e.symm z))) x z * p x * q z =
      star (∑ i, star (p (e i)) * (B *ᵥ fun j => star (q (e j))) i) := by
    rw [← Equiv.sum_comp e]
    simp only [star_sum, star_mul', star_star, mulVec, dotProduct, of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
    ring
  have h2 : ∀ f : ι → ℂ, ∑ x, ‖f x‖ ^ 2 = ∑ i, ‖f (e i)‖ ^ 2 := fun f =>
    (Equiv.sum_comp e fun x => ‖f x‖ ^ 2).symm
  have h3 : √(∑ i, ‖(B *ᵥ fun j => star (q (e j))) i‖ ^ 2) ≤ √(∑ j, ‖q (e j)‖ ^ 2) := by
    have h := Matrix.l2_opNorm_mulVec B (WithLp.toLp 2 fun j => star (q (e j)))
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h
    have h' := h.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) hB)
    simpa using h'
  rw [h1, norm_star, h2, h2]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, norm_star]
  exact (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
    (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _))

end Contr

section State

variable {l : ℕ} [NeZero l]

/-- `W = ∑ σ_x²` columns of an operator bound: `∑_a ∑_z σ_z²|M_az|² ≤ t²∑σ_z²`. -/
theorem smoothTraceLeg_op_cols {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (hM : OpNormLe M t)
    (L : Matrix (Site l) (Site l) ℂ) (σ : Site l → ℝ) :
    ∑ a, ∑ z, ‖(σ z : ℂ) * (M * L) a z‖ ^ 2 ≤ t ^ 2 * ∑ a, ∑ z, ‖(σ z : ℂ) * L a z‖ ^ 2 := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun a z => ‖(σ z : ℂ) * L a z‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have h := hM fun a => (σ z : ℂ) * L a z
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) h
  congr 2
  simp only [mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- The Ward identity in one column: `∑_a βy_a|G_ax|² = y_x`. -/
private theorem trace_ward_col {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) {E : ℝ}
    (d : RespData l) (hβ : 0 < d.β) (hν : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (x : Site l) :
    ∑ a, d.β * d.y a * ‖d.G a x‖ ^ 2 = d.y x := by
  have h := dynGenR_ward_data hH d hβ hν hG (Pi.single x 1)
  have h1 : Rq d (Pi.single x 1) = ∑ a, d.β * d.y a * ‖d.G a x‖ ^ 2 := by
    rw [Rq, l2sq]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [dynGenR_RG_sq d hβ.le hν.2.2]
    simp
  rw [← h1, h]
  have h2 : star (Pi.single x (1 : ℂ) : Site l → ℂ) ⬝ᵥ (d.G *ᵥ Pi.single x 1) = d.ν x := by
    rw [hν.2.1 x, ← hG]
    simp [dotProduct, Pi.single_apply, apply_ite star]
  rw [h2]
  rfl

/-- The fourth moments of the columns: `𝔪β∑_a|G_xa|⁴ ≤ J y_x²`. -/
private theorem trace_fourth_col (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a)
    {J : ℝ} (hJ : d.J 0 ≤ J) (x : Site l) :
    d.m * d.β * ∑ a, (‖d.G x a‖ ^ 2) ^ 2 ≤ J * d.y x ^ 2 := by
  have h1 : ∑ b, d.mass b * d.rho x b ^ (2 * 0) * d.D x b ^ 2 ≤ d.J 0 :=
    le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove x
  have h2 : ∑ b, d.mass b * d.rho x b ^ (2 * 0) * d.D x b ^ 2 =
      d.m * d.β * (∑ a, (‖d.G x a‖ ^ 2) ^ 2) / d.y x ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hx := hy x
    have hb := hy b
    have hC : ‖d.C x b‖ ^ 2 = d.β ^ 2 * d.y x * ‖d.G x b‖ ^ 2 * d.y b := by
      simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hβ, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hx.le,
        Real.sq_sqrt hb.le]
    simp only [RespData.D, hC, RespData.mass, RespData.h, mul_zero, pow_zero, mul_one]
    field_simp
  rw [h2] at h1
  exact (div_le_iff₀ (by have := hy x; positivity)).1 (h1.trans hJ)

/-- The fourth moment of the weighted columns: with `a = ∑σ_x²y_x`,
`𝔪β∑_a(∑_xσ_x²|G_xa|²)² ≤ J a²`. -/
private theorem trace_fourth_sum (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a)
    {J : ℝ} (hJ : d.J 0 ≤ J) (σ : Site l → ℝ) :
    d.m * d.β * ∑ a, (∑ x, σ x ^ 2 * ‖d.G x a‖ ^ 2) ^ 2 ≤ J * (∑ x, σ x ^ 2 * d.y x) ^ 2 := by
  have hmβ : 0 < d.m * d.β := mul_pos hm hβ
  set A := ∑ x, σ x ^ 2 * d.y x with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (hy x).le
  have h1 : ∀ a, (∑ x, σ x ^ 2 * ‖d.G x a‖ ^ 2) ^ 2 ≤
      A * ∑ x, σ x ^ 2 / d.y x * (‖d.G x a‖ ^ 2) ^ 2 := fun a => by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun x _ => mul_nonneg (sq_nonneg _) (hy x).le)
      (fun x _ => mul_nonneg (div_nonneg (sq_nonneg _) (hy x).le) (sq_nonneg _))
      fun x _ => le_of_eq ?_
    have := (hy x).ne'
    field_simp
  calc d.m * d.β * ∑ a, (∑ x, σ x ^ 2 * ‖d.G x a‖ ^ 2) ^ 2
      ≤ d.m * d.β * ∑ a, A * ∑ x, σ x ^ 2 / d.y x * (‖d.G x a‖ ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => h1 a) hmβ.le
    _ = A * ∑ x, σ x ^ 2 / d.y x * (d.m * d.β * ∑ a, (‖d.G x a‖ ^ 2) ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.mul_sum]
        ring
    _ ≤ A * ∑ x, σ x ^ 2 / d.y x * (J * d.y x ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (trace_fourth_col d hm hβ hy hJ x) (div_nonneg (sq_nonneg _) (hy x).le)) hA0
    _ = J * A ^ 2 := by
        rw [sq A, ← mul_assoc, mul_comm J A, mul_assoc]
        congr 1
        rw [hA, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have := (hy x).ne'
        field_simp

/-- The drift of `∑B_xzσ_xσ_zG'_xz`: at most `𝔪‖𝒱‖∑σ_x²y_x` for a contraction `B`. -/
private theorem trace_drift {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E : ℝ} (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) {t₂ : ℝ}
    (ht : 0 ≤ t₂) (hV : OpNormLe d.Vc t₂) {B : Matrix (Site l) (Site l) ℂ}
    (hB : smoothTraceLeg_contr B) (σ : Site l → ℝ) :
    ‖∑ x, ∑ z, B x z * (σ x : ℂ) * (σ z : ℂ) * driftG d x z‖ ≤
      d.m * t₂ * ∑ x, σ x ^ 2 * d.y x := by
  have hy : ∀ a, 0 < d.y a := hν.2.2
  have hGs := dynGenR_G_symm hH hHr d hν hG
  set L : Matrix (Site l) (Site l) ℂ := rootR d * gPr d with hL
  have hLt : Lᵀ = gPr d * rootR d := by
    rw [hL, transpose_mul, rootR, diagonal_transpose, gPr, transpose_smul, hGs]
  have hdr : driftG d = Lᵀ * (d.Vc * L) := by
    rw [driftG, hLt, hL]
    simp only [mul_assoc]
  have hLe : ∀ a x, ‖L a x‖ ^ 2 = d.m * (d.β * d.y a * ‖d.G a x‖ ^ 2) := fun a x => by
    rw [hL, rootR, diagonal_mul, gPr, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hm, mul_pow, mul_pow,
      Real.sq_sqrt (show 0 ≤ d.h * d.y a from
        mul_nonneg (div_nonneg hβ.le hm.le) (hy a).le), RespData.h]
    field_simp
  have hS : ∑ a, ∑ x, ‖(σ x : ℂ) * L a x‖ ^ 2 = d.m * ∑ x, σ x ^ 2 * d.y x := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← trace_ward_col hH d hβ hν hG x, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [norm_mul, mul_pow, hLe, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have hA0 : 0 ≤ d.m * ∑ x, σ x ^ 2 * d.y x :=
    mul_nonneg hm.le (Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (hy x).le)
  have e : ∑ x, ∑ z, B x z * (σ x : ℂ) * (σ z : ℂ) * driftG d x z =
      ∑ a, ∑ x, ∑ z, B x z * ((σ x : ℂ) * L a x) * ((σ z : ℂ) * (d.Vc * L) a z) := by
    simp only [hdr, Matrix.mul_apply (M := Lᵀ), transpose_apply, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun z _ => ?_
    ring
  rw [e]
  refine (smoothTraceLeg_contr_sum hB _ _).trans ?_
  have h2 := Real.sqrt_le_sqrt (smoothTraceLeg_op_cols hV L σ)
  rw [hS, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht] at h2
  rw [hS]
  calc √(d.m * ∑ x, σ x ^ 2 * d.y x) * √(∑ a, ∑ z, ‖(σ z : ℂ) * (d.Vc * L) a z‖ ^ 2)
      ≤ √(d.m * ∑ x, σ x ^ 2 * d.y x) * (t₂ * √(d.m * ∑ x, σ x ^ 2 * d.y x)) :=
        mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = t₂ * (√(d.m * ∑ x, σ x ^ 2 * d.y x) * √(d.m * ∑ x, σ x ^ 2 * d.y x)) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hA0]; ring

/-- The white-noise bound for `∑M_xz(N_i)_xz` with the noise matrices of `G'`:
`∑_i|∑M_xz(N_i)_xz|² ≤ β𝔪²∑_a|∑M_xzG_xaG_az|²/(1−q)²`. -/
private theorem trace_white {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E q : ℝ} (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (hq : 0 ≤ q ∧ q < 1) (hgap : AnalyticGap (analyticQ d.G d.β) q)
    (M : Matrix (Site l) (Site l) ℂ) :
    ∑ i, ‖∑ x, ∑ z, M x z * noiseG d i x z‖ ^ 2 ≤
      d.β * d.m ^ 2 * (∑ a, ‖∑ x, ∑ z, M x z * (d.G x a * d.G a z)‖ ^ 2) / (1 - q) ^ 2 := by
  have hy : ∀ a, 0 < d.y a := hν.2.2
  set S : Site l → ℂ := fun a => ∑ x, ∑ z, M x z * (d.G x a * d.G a z) with hS
  set f : Site l → ℂ := fun a => (d.m : ℂ) ^ 2 * S a / (d.y a : ℂ) with hf
  have hW := (resp_white hH hHr d hm hβ hν hG hq hgap).1 f
  have e1 : ∀ i, ∑ x, ∑ z, M x z * noiseG d i x z =
      -∑ a, (d.mass a : ℂ) * f a * d.ξ i a := fun i => by
    have hent : ∀ x z, noiseG d i x z = -∑ a, (d.m : ℂ) ^ 2 * (d.h * d.y a : ℝ) * d.ξ i a *
        (d.G x a * d.G a z) := fun x z => by
      rw [noiseG, Matrix.neg_apply, Matrix.mul_apply]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_diagonal, gPr, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    simp only [hent, mul_neg, Finset.sum_neg_distrib]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hya : (d.y a : ℂ) ≠ 0 := by exact_mod_cast (hy a).ne'
    have : (d.mass a : ℂ) * f a * d.ξ i a = (d.m : ℂ) ^ 2 * (d.h * d.y a : ℝ) * d.ξ i a * S a := by
      rw [hf, RespData.mass]
      push_cast
      field_simp
    rw [this, hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  have e2 : ∑ a, d.mass a * ‖f a‖ ^ 2 = d.β * d.m ^ 3 * ∑ a, ‖S a‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hya := (hy a).ne'
    rw [hf, RespData.mass, RespData.h]
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm,
      abs_of_pos (hy a)]
    field_simp
  have h1q : (1 - q) ≠ 0 := (sub_pos.2 hq.2).ne'
  calc ∑ i, ‖∑ x, ∑ z, M x z * noiseG d i x z‖ ^ 2
      = ∑ i, ‖∑ a, (d.mass a : ℂ) * f a * d.ξ i a‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => by rw [e1, norm_neg]
    _ ≤ _ := hW
    _ = _ := by
        change _ = d.β * d.m ^ 2 * (∑ a, ‖S a‖ ^ 2) / (1 - q) ^ 2
        rw [e2]
        field_simp

end State

/-! ### One frozen step of a functional -/

section Frozen

variable {l : ℕ} [NeZero l]

/-- The mean value bound of a joint cap on the product ball of radius `r`. -/
private theorem trace_jointCap_lip {F : (Site l → ℝ) × ℝ → ℝ} {Z : Site l → ℝ} {s r K : ℝ}
    (hF : JointCap F Z s r K) (Z' : Site l → ℝ) (s' : ℝ) (h1 : ‖Z' - Z‖ ≤ r)
    (h2 : |s' - s| ≤ r) : |F (Z', s') - F (Z, s)| ≤ K * max ‖Z' - Z‖ |s' - s| := by
  have hr : 0 ≤ r := (norm_nonneg _).trans h1
  have hmem : ∀ p ∈ Metric.closedBall (Z, s) r, ‖p.1 - Z‖ ≤ r ∧ |p.2 - s| ≤ r := fun p hp => by
    rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def] at hp
    exact ⟨le_of_max_le_left hp, by simpa [Real.norm_eq_abs] using le_of_max_le_right hp⟩
  have hin : ∀ (Z'' : Site l → ℝ) (s'' : ℝ), ‖Z'' - Z‖ ≤ r → |s'' - s| ≤ r →
      (Z'', s'') ∈ Metric.closedBall (Z, s) r := fun Z'' s'' h1 h2 => by
    rw [Metric.mem_closedBall, dist_eq_norm, Prod.mk_sub_mk, Prod.norm_mk, Real.norm_eq_abs]
    exact max_le h1 h2
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := F)
    (s := Metric.closedBall (Z, s) r)
    (fun p hp => ((hF p.1 p.2 (hmem p hp).1 (hmem p hp).2).1).differentiableAt (by simp))
    (fun p hp => by
      rw [← norm_iteratedFDeriv_one]
      exact (hF p.1 p.2 (hmem p hp).1 (hmem p hp).2).2 1 (by simp))
    (convex_closedBall _ _) (hin Z s (by simp [hr]) (by simp [hr])) (hin Z' s' h1 h2)
  rw [Real.norm_eq_abs, Prod.mk_sub_mk, Prod.norm_mk, Real.norm_eq_abs] at h
  exact h

/-- The truncation box is measurable. -/
private theorem trace_box_measurable (x : ℝ) : MeasurableSet (gaussFreezeSet (ι := Site l) x) := by
  have e : gaussFreezeSet (ι := Site l) x = ⋂ y, {w : Site l → ℝ | |w y| ≤ x} := by
    ext w
    simp [gaussFreezeSet]
  rw [e]
  exact MeasurableSet.iInter fun y =>
    measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const

open scoped Classical in
/-- The displacement of one frozen step: `√v w` on the box and `0` off it. -/
def smoothTraceLeg_move (v x : ℝ) (w : Site l → ℝ) : Site l → ℝ :=
  if w ∈ gaussFreezeSet x then √v • w else 0

/-- One frozen step moves by at most `√v x`. -/
private theorem trace_move_le {v x : ℝ} (hx : 0 ≤ x) (w : Site l → ℝ) :
    ‖smoothTraceLeg_move v x w‖ ≤ √v * x := by
  unfold smoothTraceLeg_move
  split_ifs with h
  · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hx).2 fun y => ?_)
      (Real.sqrt_nonneg _)
    rw [Real.norm_eq_abs]
    exact h y
  · rw [norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) hx

/-- One frozen step is a measurable function of the draw. -/
private theorem trace_move_measurable (v x : ℝ) : Measurable (smoothTraceLeg_move
    (l := l) v x) := by
  unfold smoothTraceLeg_move
  exact Measurable.ite (trace_box_measurable x) (by fun_prop) measurable_const

/-- One frozen step of a functional with a joint cap `K` at `(Z, s)`: size, mean and second moment
of the increment. -/
private theorem trace_frozen {F : (Site l → ℝ) × ℝ → ℝ} (hFm : Measurable F) {Z : Site l → ℝ}
    {s r K Δ v x : ℝ} (hcap : JointCap F Z s r K) (hK : 0 ≤ K) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hv0 : 0 ≤ v) (hvΔ : v ≤ Δ) (hx : 1 ≤ x) (hΔr : Δ ≤ r) (hvr : √v * x ≤ r) :
    (Measurable fun w => F (Z + smoothTraceLeg_move v x w, s + Δ) - F (Z, s)) ∧
    (∀ w, |F (Z + smoothTraceLeg_move v x w, s + Δ) - F (Z, s)| ≤ K * max (√v * x) Δ) ∧
    |(∫ w, (F (Z + smoothTraceLeg_move v x w, s + Δ) - F (Z, s)) ∂stdGauss (Site l)) -
        (Δ * deriv (fun t => F (Z, t)) s + v / 2 * laplacianAt (fun Z' => F (Z', s)) Z)| ≤
      K * (Δ ^ 2 + v * (Fintype.card (Site l) : ℝ) * Δ / 2 +
        ((Fintype.card (Site l) : ℝ) ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 +
          v * gaussTail (Fintype.card (Site l)) x)) ∧
    ∫ w, (F (Z + smoothTraceLeg_move v x w, s + Δ) - F (Z, s)) ^ 2 ∂stdGauss (Site l) ≤
      8 * v * (∑ y, (fderiv ℝ (fun Z' => F (Z', s)) Z (Pi.single y 1)) ^ 2) +
        14 * K ^ 2 * (Fintype.card (Site l) : ℝ) ^ 2 * Δ ^ 2 := by
  classical
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have hx0 : 0 ≤ x := by linarith
  have hr0 : 0 ≤ r := hΔ0.trans hΔr
  set d : ℝ := (Fintype.card (Site l) : ℝ) with hd
  have hd1 : 1 ≤ d := by
    rw [hd]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Site l))
  set R := K * max (√v * x) Δ with hR
  set D : (Site l → ℝ) → ℝ := fun w => F (Z + smoothTraceLeg_move v x w, s + Δ) - F (Z, s) with hD
  have hs'r : |s + Δ - s| ≤ r := by rw [add_sub_cancel_left, abs_of_nonneg hΔ0]; exact hΔr
  have hDm : Measurable D := by
    refine (hFm.comp (Measurable.prodMk ?_ measurable_const)).sub_const _
    exact (trace_move_measurable v x).const_add Z
  have hDb : ∀ w, |D w| ≤ R := fun w => by
    have h1 : ‖Z + smoothTraceLeg_move v x w - Z‖ ≤ √v * x := by
      rw [add_sub_cancel_left]
      exact trace_move_le hx0 w
    refine (trace_jointCap_lip hcap _ _ (h1.trans hvr) hs'r).trans
      (mul_le_mul_of_nonneg_left (max_le_max h1 ?_) hK)
    rw [add_sub_cancel_left, abs_of_nonneg hΔ0]
  obtain ⟨cap1, cap2, cap3, cap4, -⟩ := jointCap_step F Z s r K Δ (√v * x) hcap hΔ0 hΔr hvr
  set U : Set (Site l → ℝ) := {z | ContDiffAt ℝ 3 (fun Z' => F (Z', s + Δ)) z} with hUdef
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun z hz =>
    (show ContDiffAt ℝ 3 (fun Z' => F (Z', s + Δ)) z from hz).eventually (by decide)
  have hF3 : ContDiffOn ℝ 3 (fun Z' => F (Z', s + Δ)) U := fun z hz =>
    (show ContDiffAt ℝ 3 (fun Z' => F (Z', s + Δ)) z from hz).contDiffWithinAt
  have hball : Metric.closedBall Z (√v * x) ⊆ U := fun z hz => (cap1 z hz).1
  have hKz : ∀ z ∈ Metric.closedBall Z (√v * x), ∀ i ∈ Finset.Icc 1 3,
      ‖iteratedFDeriv ℝ i (fun Z' => F (Z', s + Δ)) z‖ ≤ K := fun z hz => (cap1 z hz).2
  have htay := gaussStep_taylor_sharp hU hF3 Z hv0 hx hball hKz
  have hsq := gaussStep_sq hU hF3 Z hv0 hx hball hKz
  -- the increment is the time part plus the frozen Gaussian step
  set c := F (Z, s + Δ) - F (Z, s) with hc
  have hcK : |c| ≤ K * Δ := by
    have h := trace_jointCap_lip hcap Z (s + Δ) (by rw [sub_self, norm_zero]; exact hr0) hs'r
    rwa [sub_self, norm_zero, add_sub_cancel_left, abs_of_nonneg hΔ0, max_eq_right hΔ0] at h
  have hif : ∀ w, F (Z + smoothTraceLeg_move v x w, s + Δ) =
      if w ∈ gaussFreezeSet x then F (Z + √v • w, s + Δ) else F (Z, s + Δ) := fun w => by
    unfold smoothTraceLeg_move
    split_ifs
    · rfl
    · rw [add_zero]
  have hDi : Integrable D (stdGauss (Site l)) :=
    Integrable.of_bound hDm.aestronglyMeasurable R (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs]; exact hDb w)
  have hE : ∀ w, D w - c = if w ∈ gaussFreezeSet x then F (Z + √v • w, s + Δ) - F (Z, s + Δ)
      else 0 := fun w => by
    simp only [hD, hc, hif]
    split_ifs <;> ring
  refine ⟨hDm, hDb, ?_, ?_⟩
  · have hm : (∫ w, (if w ∈ gaussFreezeSet x then F (Z + √v • w, s + Δ) else F (Z, s + Δ))
        ∂stdGauss (Site l)) - F (Z, s) = ∫ w, D w ∂stdGauss (Site l) := by
      have : ∀ w, D w = (if w ∈ gaussFreezeSet x then F (Z + √v • w, s + Δ)
          else F (Z, s + Δ)) - F (Z, s) := fun w => by simp only [hD, hif]
      have hi : Integrable (fun w => if w ∈ gaussFreezeSet x then F (Z + √v • w, s + Δ)
          else F (Z, s + Δ)) (stdGauss (Site l)) := by
        refine (hDi.add (integrable_const (F (Z, s)))).congr (ae_of_all _ fun w => ?_)
        simp only [Pi.add_apply, this]
        ring
      rw [integral_congr_ae (ae_of_all _ this), integral_sub hi (integrable_const _),
        integral_const, probReal_univ, one_smul]
    set I := ∫ w, (if w ∈ gaussFreezeSet x then F (Z + √v • w, s + Δ) else F (Z, s + Δ))
        ∂stdGauss (Site l) with hI
    rw [← hm]
    have e : I - F (Z, s) - (Δ * deriv (fun t => F (Z, t)) s +
        v / 2 * laplacianAt (fun Z' => F (Z', s)) Z) =
        (F (Z, s + Δ) - F (Z, s) - Δ * deriv (fun t => F (Z, t)) s) +
        (I - F (Z, s + Δ) - v / 2 * laplacianAt (fun Z' => F (Z', s + Δ)) Z) +
        v / 2 * (laplacianAt (fun Z' => F (Z', s + Δ)) Z -
          laplacianAt (fun Z' => F (Z', s)) Z) := by ring
    rw [e]
    have h3' : |v / 2 * (laplacianAt (fun Z' => F (Z', s + Δ)) Z -
        laplacianAt (fun Z' => F (Z', s)) Z)| ≤ v / 2 * (d * K * Δ) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ v / 2)]
      exact mul_le_mul_of_nonneg_left cap3 (by positivity)
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add cap2 htay))
      h3').trans (le_of_eq ?_))
    ring
  · have hEm : Measurable fun w => D w - c := hDm.sub_const _
    have hEb : ∀ w, |D w - c| ≤ R + |c| := fun w =>
      (abs_sub _ _).trans (add_le_add (hDb w) le_rfl)
    have hE2i : Integrable (fun w => (D w - c) ^ 2) (stdGauss (Site l)) :=
      Integrable.of_bound (hEm.pow_const 2).aestronglyMeasurable ((R + |c|) ^ 2)
        (ae_of_all _ fun w => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hEb w) 2)
    have hD2i : Integrable (fun w => D w ^ 2) (stdGauss (Site l)) :=
      Integrable.of_bound (hDm.pow_const 2).aestronglyMeasurable (R ^ 2)
        (ae_of_all _ fun w => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hDb w) 2)
    have h1 : ∫ w, D w ^ 2 ∂stdGauss (Site l) ≤
        2 * (∫ w, (D w - c) ^ 2 ∂stdGauss (Site l)) + 2 * c ^ 2 := by
      have h := integral_mono hD2i ((hE2i.const_mul 2).add (integrable_const (2 * c ^ 2)))
        (fun w => by
          simp only [Pi.add_apply]
          nlinarith [sq_nonneg (D w - 2 * c)])
      simp only [Pi.add_apply] at h
      rwa [integral_add (hE2i.const_mul 2) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul] at h
    have hEi : ∫ w, (D w - c) ^ 2 ∂stdGauss (Site l) = ∫ w, (if w ∈ gaussFreezeSet x then
        F (Z + √v • w, s + Δ) - F (Z, s + Δ) else 0) ^ 2 ∂stdGauss (Site l) :=
      integral_congr_ae (ae_of_all _ fun w => by
        change (D w - c) ^ 2 = _
        rw [hE w])
    rw [hEi] at h1
    have hS : ∑ y, (fderiv ℝ (fun Z' => F (Z', s + Δ)) Z (Pi.single y 1)) ^ 2 ≤
        2 * (∑ y, (fderiv ℝ (fun Z' => F (Z', s)) Z (Pi.single y 1)) ^ 2) +
          2 * d * (K * Δ) ^ 2 := by
      have hy : ∀ y, (fderiv ℝ (fun Z' => F (Z', s + Δ)) Z (Pi.single y 1)) ^ 2 ≤
          2 * (fderiv ℝ (fun Z' => F (Z', s)) Z (Pi.single y 1)) ^ 2 + 2 * (K * Δ) ^ 2 :=
        fun y => by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) (cap4 y) 2
          rw [sq_abs] at h1
          nlinarith [sq_nonneg (fderiv ℝ (fun Z' => F (Z', s + Δ)) Z (Pi.single y 1) -
            2 * fderiv ℝ (fun Z' => F (Z', s)) Z (Pi.single y 1))]
      refine (Finset.sum_le_sum fun y _ => hy y).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hd]
      ring
    have hsq' : ∫ w, (if w ∈ gaussFreezeSet x then F (Z + √v • w, s + Δ) - F (Z, s + Δ)
        else 0) ^ 2 ∂stdGauss (Site l) ≤
        2 * v * (∑ y, (fderiv ℝ (fun Z' => F (Z', s + Δ)) Z (Pi.single y 1)) ^ 2) +
          2 * K ^ 2 * v ^ 2 * d ^ 2 := by
      refine hsq.trans (le_of_eq ?_)
      congr!
    set S := ∑ y, (fderiv ℝ (fun Z' => F (Z', s)) Z (Pi.single y 1)) ^ 2 with hSdef
    have hc2 : c ^ 2 ≤ (K * Δ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hcK 2
    have h4 := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 2 * v)
    have hKΔ : 0 ≤ (K * Δ) ^ 2 := sq_nonneg _
    have hv1 : v ≤ 1 := hvΔ.trans hΔ1
    have h5 : v * d * (K * Δ) ^ 2 ≤ d ^ 2 * (K * Δ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) hKΔ
    have h6 : K ^ 2 * v ^ 2 * d ^ 2 ≤ d ^ 2 * (K * Δ) ^ 2 := by
      have : v ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ hv0 hvΔ 2
      calc K ^ 2 * v ^ 2 * d ^ 2 = (K ^ 2 * d ^ 2) * v ^ 2 := by ring
        _ ≤ (K ^ 2 * d ^ 2) * Δ ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have h7 : (K * Δ) ^ 2 ≤ d ^ 2 * (K * Δ) ^ 2 :=
      le_mul_of_one_le_left hKΔ (one_le_pow₀ hd1)
    calc ∫ w, D w ^ 2 ∂stdGauss (Site l) ≤ _ := h1
      _ ≤ 2 * (2 * v * (2 * S + 2 * d * (K * Δ) ^ 2) + 2 * K ^ 2 * v ^ 2 * d ^ 2) +
          2 * (K * Δ) ^ 2 := by linarith
      _ = 8 * v * S + (8 * (v * d * (K * Δ) ^ 2) + 4 * (K ^ 2 * v ^ 2 * d ^ 2) +
          2 * (K * Δ) ^ 2) := by ring
      _ ≤ 8 * v * S + 14 * (d ^ 2 * (K * Δ) ^ 2) := by linarith
      _ = _ := by ring

end Frozen

/-! ### The linear functionals of the resolvent -/

section Lin

/-- The derivatives of the real part of a linear combination. -/
private theorem trace_iter {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
    (M : κ → ℂ) (h : κ → E → ℂ) {e : E} (hh : ∀ k, ContDiffAt ℝ 3 (h k) e) {i : ℕ} (hi : i ≤ 3)
    (v : Fin i → E) :
    iteratedFDeriv ℝ i (fun e => (∑ k, M k * h k e).re) e v =
      (∑ k, M k * iteratedFDeriv ℝ i (h k) e v).re := by
  have hh' : ∀ k, ContDiffAt ℝ i (h k) e := fun k => (hh k).of_le (by exact_mod_cast hi)
  set L : κ → ℂ →L[ℝ] ℝ := fun k =>
    Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ) (M k)) with hL
  have e1 : (fun e => (∑ k, M k * h k e).re) = fun e => ∑ k, (L k ∘ h k) e := by
    funext e
    rw [Complex.re_sum]
    rfl
  rw [e1, iteratedFDeriv_fun_sum_apply fun k _ => (L k).contDiff.contDiffAt.comp e (hh' k),
    _root_.sum_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(L k).iteratedFDeriv_comp_left (hh' k) le_rfl]
  rfl

end Lin

section Caps

variable {l : ℕ} [NeZero l]

/-- The functional `Re ∑ M_xz G_xz` of a matrix. -/
def smoothTraceLeg_lin (M G : Matrix (Site l) (Site l) ℂ) : ℝ := (∑ x, ∑ z, M x z * G x z).re

/-- The functional as a single sum. -/
private theorem trace_lin_eq (M G : Matrix (Site l) (Site l) ℂ) :
    smoothTraceLeg_lin M G = (∑ k : Site l × Site l, M k.1 k.2 * G k.1 k.2).re := by
  rw [smoothTraceLeg_lin, Fintype.sum_prod_type fun k : Site l × Site l => M k.1 k.2 * G k.1 k.2]

/-- Joint caps of the functionals `Re ∑ M_xz G_xz` at a capped gapped point. -/
private theorem trace_caps (q : ℝ) (hq : 0 ≤ q ∧ q < 1) (aH : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ a₀ a₂ C : ℝ, 0 ≤ a₂ ∧ 1 ≤ C ∧
      ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ V s : ℝ) (Z : Site l → ℝ),
      BaseMat H0 aH V → |E| ≤ 4 → 0 < γ → γ ≤ 1 → 1 ≤ V → 1 / γ ≤ V → (l : ℝ) ^ 2 ≤ V → 0 ≤ s →
      s ≤ 1 + Real.log V → CappedPt H0 E γ q V Z s →
      (∀ x z, ContDiffAt ℝ 3 (fun p => stateG' H0 E γ p x z) (Z, s)) ∧
      ∀ (M : Matrix (Site l) (Site l) ℂ) (μ : ℝ), (∀ x z, ‖M x z‖ ≤ μ) →
        JointCap (fun p => smoothTraceLeg_lin M (stateG' H0 E γ p)) Z s (c * V ^ (-a₀))
          (V ^ 2 * μ * (C * V ^ a₂)) := by
  obtain ⟨c, hc, a₀, a₂, C, h⟩ := stateG_jointDeriv_le' q hq.2 aH
  refine ⟨c, hc, a₀, max a₂ 0, max C 1, le_max_right _ _, le_max_right _ _, ?_⟩
  intro l _ H0 E γ V s Z hB hE hγ hγ1 hV hγV hl hs hsV hcp
  have hroot : IsGappedRoot (respHam' H0 Z) E (remVar γ s) q (rootField' H0 E γ (Z, s)) := by
    obtain ⟨ν, q', hν⟩ := hcp.1
    have hr := (rootField_eq' (p := (Z, s)) hB.1 hν hγ).2
    refine ⟨?_, hq.1, hq.2, hcp.2.1⟩
    rw [hr]
    exact hν.1
  have hbase := h l H0 E γ V s Z _ hB hE hγ hγ1 hV hγV hl hs hsV hroot hcp.2.2
  have hr0 : 0 ≤ c * V ^ (-a₀) := mul_nonneg hc.le (Real.rpow_nonneg (by linarith) _)
  have hC' : C * V ^ a₂ ≤ max C 1 * V ^ max a₂ 0 :=
    mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hV (le_max_left _ _))
      (Real.rpow_nonneg (by linarith) _) (zero_le_one.trans (le_max_right _ _))
  refine ⟨fun x z => (hbase Z s (by simpa using hr0) (by simpa using hr0) x z).1, ?_⟩
  intro M μ hM Z' s' h1 h2
  have hp := hbase Z' s' h1 h2
  set K := max C 1 * V ^ max a₂ 0 with hK
  have hK0 : 0 ≤ K := mul_nonneg (zero_le_one.trans (le_max_right _ _))
    (Real.rpow_nonneg (by linarith) _)
  have e : (fun p => smoothTraceLeg_lin M (stateG' H0 E γ p)) = fun p =>
      (∑ k : Site l × Site l, M k.1 k.2 * stateG' H0 E γ p k.1 k.2).re :=
    funext fun p => trace_lin_eq _ _
  rw [e]
  refine ⟨?_, fun i hi => ?_⟩
  · refine Complex.reCLM.contDiff.contDiffAt.comp (Z', s') ?_
    exact ContDiffAt.sum fun k _ => contDiffAt_const.mul (hp k.1 k.2).1
  · refine ContinuousMultilinearMap.opNorm_le_bound (by
      have := (norm_nonneg _).trans (hM 0 0)
      positivity) fun v => ?_
    rw [trace_iter (fun k : Site l × Site l => M k.1 k.2) (fun k p => stateG' H0 E γ p k.1 k.2)
      (fun k => (hp k.1 k.2).1) (Finset.mem_Icc.1 hi).2 v, Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    have hP : 0 ≤ ∏ j, ‖v j‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have h3 : ∀ k : Site l × Site l, ‖M k.1 k.2 *
        iteratedFDeriv ℝ i (fun p => stateG' H0 E γ p k.1 k.2) (Z', s') v‖ ≤
        μ * (K * ∏ j, ‖v j‖) := fun k => by
      rw [norm_mul]
      refine mul_le_mul (hM _ _) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hM k.1 k.2))
      exact (ContinuousMultilinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (((hp k.1 k.2).2 i hi).trans hC') hP)
    refine (Finset.sum_le_sum fun k _ => h3 k).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod]
    have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
      simp [Site, ZMod.card, Fintype.card_prod, sq]
    have hμ : 0 ≤ μ := (norm_nonneg _).trans (hM 0 0)
    push_cast
    rw [hcard]
    calc (l : ℝ) ^ 2 * (l : ℝ) ^ 2 * (μ * (K * ∏ j, ‖v j‖))
        ≤ V * V * (μ * (K * ∏ j, ‖v j‖)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hl hl (by positivity) (by linarith))
            (by positivity)
      _ = _ := by ring

/-- The generator and the gradient of `Re ∑ M_xz G_xz` in terms of the drift and the noise
matrices of `G'`. -/
private theorem trace_lin_gen {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} {Z : Site l → ℝ} {s : ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ)
    (hC : ∀ x z, ContDiffAt ℝ 3 (fun p => stateG' H0 E γ p x z) (Z, s))
    (M : Matrix (Site l) (Site l) ℂ) :
    deriv (fun t => smoothTraceLeg_lin M (stateG' H0 E γ (Z, t))) s +
        remVar γ s / 2 * laplacianAt (fun Z' => smoothTraceLeg_lin M (stateG' H0 E γ (Z', s))) Z =
      γ * (∑ x, ∑ z, M x z * driftG (stateData' H0 E γ (Z, s)) x z).re ∧
    ∀ i, √(remVar γ s) * fderiv ℝ (fun Z' => smoothTraceLeg_lin M (stateG' H0 E γ (Z', s))) Z
        (Pi.single i 1) =
      γ * (∑ x, ∑ z, M x z * noiseG (stateData' H0 E γ (Z, s)) i x z).re := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : Site l × Site l → (Site l → ℝ) × ℝ → ℂ, g = fun k =>
    gEnt H0 E γ 0 0 false (Pi.single k.2 1) k.1 := ⟨_, rfl⟩
  set N : Site l × Site l → ℂ := fun k => (γ : ℂ) * M k.1 k.2 with hN
  have hγC : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
  have hge : ∀ k p, g k p = (γ : ℂ)⁻¹ * stateG' H0 E γ p k.1 k.2 := fun k p => by
    simp [hg, gEnt, gj, gPr, stateData']
  have hgC : ∀ k, ContDiffAt ℝ 3 (g k) (Z, s) := fun k => by
    rw [show g k = fun p => (γ : ℂ)⁻¹ * stateG' H0 E γ p k.1 k.2 from funext (hge k)]
    exact contDiffAt_const.mul (hC k.1 k.2)
  have hF : ∀ p, smoothTraceLeg_lin M (stateG' H0 E γ p) = (∑ k, N k * g k p).re := fun p => by
    rw [trace_lin_eq]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hge, hN]
    field_simp
  have hgZ : ∀ k, ContDiffAt ℝ 3 (fun Z' => g k (Z', s)) Z := fun k =>
    (hgC k).comp Z (contDiffAt_id.prodMk contDiffAt_const)
  have hgs : ∀ k, ContDiffAt ℝ 3 (fun t => g k (Z, t)) s := fun k =>
    (hgC k).comp s (contDiffAt_const.prodMk contDiffAt_id)
  have hgen : ∀ k, gen γ (g k) (Z, s) = driftG (stateData' H0 E γ (Z, s)) k.1 k.2 := fun k => by
    rw [hg, gEnt_gen H0 E γ Z s hH hγ hp]
    simp
  have hnoi : ∀ k i, noiseCoef γ (g k) (Z, s) i =
      noiseG (stateData' H0 E γ (Z, s)) i k.1 k.2 := fun k i => by
    rw [hg, gEnt_noise H0 E γ Z s hH hγ hp]
    simp
  have hsum : ∀ f : Matrix (Site l) (Site l) ℂ, (γ : ℂ) * ∑ x, ∑ z, M x z * f x z =
      ∑ k : Site l × Site l, N k * f k.1 k.2 := fun f => by
    rw [Fintype.sum_prod_type fun k : Site l × Site l => N k * f k.1 k.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by rw [hN]; ring
  have hγre : ∀ w : ℂ, γ * w.re = ((γ : ℂ) * w).re := fun w => (Complex.re_ofReal_mul _ _).symm
  have hdF : deriv (fun t => smoothTraceLeg_lin M (stateG' H0 E γ (Z, t))) s =
      (∑ k, N k * deriv (fun t => g k (Z, t)) s).re := by
    have h := trace_iter N (fun k t => g k (Z, t)) hgs (i := 1) (by norm_num) (fun _ => 1)
    simp only [iteratedFDeriv_one_apply, fderiv_apply_one_eq_deriv] at h
    rw [← h]
    congr 1
    exact funext fun t => hF _
  have hfF : ∀ i, fderiv ℝ (fun Z' => smoothTraceLeg_lin M (stateG' H0 E γ (Z', s))) Z
      (Pi.single i 1) = (∑ k, N k * fderiv ℝ (fun Z' => g k (Z', s)) Z (Pi.single i 1)).re :=
    fun i => by
      have h := trace_iter N (fun k Z' => g k (Z', s)) hgZ (i := 1) (by norm_num)
        (fun _ => Pi.single i 1)
      simp only [iteratedFDeriv_one_apply] at h
      rw [← h]
      congr 2
      exact funext fun t => hF _
  have hlF : laplacianAt (fun Z' => smoothTraceLeg_lin M (stateG' H0 E γ (Z', s))) Z =
      ∑ j, (∑ k, N k * iteratedFDeriv ℝ 2 (fun Z' => g k (Z', s)) Z
        (fun _ => Pi.single j 1)).re := by
    unfold laplacianAt
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := trace_iter N (fun k Z' => g k (Z', s)) hgZ (i := 2) (by norm_num)
        (fun _ => Pi.single j 1)
    rw [← h]
    have : (fun Z' => smoothTraceLeg_lin M (stateG' H0 E γ (Z', s))) =
      fun Z' => (∑ k, N k * g k (Z', s)).re := funext fun t => hF _
    rw [this]
    congr!
  refine ⟨?_, fun i => ?_⟩
  · rw [hγre, hsum (driftG _), hdF, hlF, ← Complex.re_sum, ← Complex.re_ofReal_mul,
      ← Complex.add_re]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hgen, gen, ← Finset.mul_sum]
    ring
  · rw [hγre, hsum (noiseG _ i), hfF, ← Complex.re_ofReal_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hnoi, noiseCoef]
    ring

end Caps

/-! ### The exponential moment of one step -/

section OneStep

variable {l : ℕ} [NeZero l]

/-- The one-step convexity class of the traces: the increment is at most a contraction pairing
plus half the squared Hilbert–Schmidt norm. -/
def smoothTraceLeg_StepF (f : Matrix (Site l) (Site l) ℂ → ℝ) : Prop :=
  ∀ Z, ∃ B : Matrix (Site l) (Site l) ℂ, smoothTraceLeg_contr B ∧ ∀ Z' : Matrix (Site l) (Site l) ℂ,
    f Z' - f Z ≤ (∑ x, ∑ z, B x z * (Z' x z - Z x z)).re + 1 / 2 * ∑ x, ∑ z, ‖Z' x z - Z x z‖ ^ 2

/-- The matrix `σ_xG_xzσ_z`. -/
def smoothTraceLeg_wt (σ : Site l → ℝ) (G : Matrix (Site l) (Site l) ℂ) :
    Matrix (Site l) (Site l) ℂ := of fun x z => (σ x : ℂ) * G x z * (σ z : ℂ)

/-- A single entry against a matrix. -/
private theorem trace_single_sum (a b : Site l) (c : ℂ) (g : Site l → Site l → ℂ) :
    ∑ x, ∑ z, (Matrix.single a b c : Matrix (Site l) (Site l) ℂ) x z * g x z = c * g a b := by
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro z _ hz
    simp [hz.symm]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    simp [hx.symm]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The gradient of `Re ∑M_xzG_xz` at a gapped state, summed over the directions. -/
private theorem trace_grad {H0 : Matrix (Site l) (Site l) ℂ} {E γ q : ℝ} {Z : Site l → ℝ} {s : ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) (hq : 0 ≤ q ∧ q < 1)
    (hgap : AnalyticGap (analyticQ (stateG' H0 E γ (Z, s)) (remVar γ s)) q)
    (hC : ∀ x z, ContDiffAt ℝ 3 (fun p => stateG' H0 E γ p x z) (Z, s))
    (M : Matrix (Site l) (Site l) ℂ) :
    ∑ i, (fderiv ℝ (fun Z' => smoothTraceLeg_lin M (stateG' H0 E γ (Z', s))) Z
        (Pi.single i 1)) ^ 2 ≤
      (∑ a, ‖∑ x, ∑ z, M x z * (stateG' H0 E γ (Z, s) x a * stateG' H0 E γ (Z, s) a z)‖ ^ 2) /
        (1 - q) ^ 2 := by
  obtain ⟨hm, hβ, hν, hG, -⟩ := dynGenR_state H0 E γ Z s hH hγ hp
  obtain ⟨hHh, hHr⟩ := dynGenR_ham H0 hH Z
  have hW := trace_white hHh hHr (stateData' H0 E γ (Z, s)) hm hβ hν hG hq hgap M
  have h2 := (trace_lin_gen hH hγ hp hC M).2
  have hβ' : 0 < remVar γ s := hβ
  set D := fun i => fderiv ℝ (fun Z' => smoothTraceLeg_lin M (stateG' H0 E γ (Z', s))) Z
    (Pi.single i 1) with hD
  set T := ∑ a, ‖∑ x, ∑ z, M x z * (stateG' H0 E γ (Z, s) x a * stateG' H0 E γ (Z, s) a z)‖ ^ 2
    with hT
  have h3 : remVar γ s * ∑ i, D i ^ 2 ≤ remVar γ s * (T / (1 - q) ^ 2) := by
    calc remVar γ s * ∑ i, D i ^ 2
        = ∑ i, (γ * (∑ x, ∑ z, M x z * noiseG (stateData' H0 E γ (Z, s)) i x z).re) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← h2 i, mul_pow, Real.sq_sqrt hβ'.le]
      _ ≤ γ ^ 2 * ∑ i, ‖∑ x, ∑ z, M x z * noiseG (stateData' H0 E γ (Z, s)) i x z‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [mul_pow, ← sq_abs (Complex.re _)]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2) (sq_nonneg _)
      _ ≤ γ ^ 2 * (remVar γ s * (1 / γ) ^ 2 * T / (1 - q) ^ 2) :=
          mul_le_mul_of_nonneg_left hW (sq_nonneg _)
      _ = _ := by field_simp
  exact le_of_mul_le_mul_left h3 hβ'

/-- The generator of `Re ∑B_xzσ_xσ_zG_xz` for a contraction `B`. -/
private theorem trace_gen_le {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} {Z : Site l → ℝ} {s : ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ)
    (hC : ∀ x z, ContDiffAt ℝ 3 (fun p => stateG' H0 E γ p x z) (Z, s)) {t₂ : ℝ} (ht : 0 ≤ t₂)
    (hV : OpNormLe (stateData' H0 E γ (Z, s)).Vc t₂) {B : Matrix (Site l) (Site l) ℂ}
    (hB : smoothTraceLeg_contr B) (σ : Site l → ℝ) :
    deriv (fun t =>
          smoothTraceLeg_lin (of fun x z => B x z * σ x * σ z) (stateG' H0 E γ (Z, t))) s +
        remVar γ s / 2 * laplacianAt (fun Z' =>
          smoothTraceLeg_lin (of fun x z => B x z * σ x * σ z) (stateG' H0 E γ (Z', s))) Z ≤
      t₂ * ∑ x, σ x ^ 2 * (stateData' H0 E γ (Z, s)).y x := by
  obtain ⟨hm, hβ, hν, hG, -⟩ := dynGenR_state H0 E γ Z s hH hγ hp
  obtain ⟨hHh, hHr⟩ := dynGenR_ham H0 hH Z
  rw [(trace_lin_gen hH hγ hp hC _).1]
  have h := trace_drift hHh hHr (stateData' H0 E γ (Z, s)) hm hβ hν hG ht hV hB σ
  have h2 : (∑ x, ∑ z, (of fun x z => B x z * (σ x : ℂ) * (σ z : ℂ)) x z *
      driftG (stateData' H0 E γ (Z, s)) x z).re ≤
      1 / γ * t₂ * ∑ x, σ x ^ 2 * (stateData' H0 E γ (Z, s)).y x :=
    (Complex.re_le_norm _).trans h
  refine (mul_le_mul_of_nonneg_left h2 hγ.le).trans (le_of_eq ?_)
  field_simp

/-- The exponential moment of a bounded increment: linear part `L` and squares of `Q_k`. -/
private theorem trace_mgf {κ : Type*} [Fintype κ] {X L : (Site l → ℝ) → ℝ}
    {Q : κ → (Site l → ℝ) → ℝ} (hL : Measurable L) (hQ : ∀ k, Measurable (Q k)) {t R : ℝ}
    (ht : 0 ≤ t) (hLR : ∀ w, |L w| ≤ R) (hQR : ∀ k w, |Q k w| ≤ R) (h1 : t * R ≤ 1 / 2)
    (h2 : t * ((Fintype.card κ : ℝ) * R ^ 2) ≤ 1)
    (hX : ∀ w, X w ≤ L w + 1 / 2 * ∑ k, Q k w ^ 2) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (t * X w)) ∂stdGauss (Site l) ≤
      ENNReal.ofReal (1 + t * (∫ w, L w ∂stdGauss (Site l)) +
        2 * t ^ 2 * (∫ w, L w ^ 2 ∂stdGauss (Site l)) +
        t * ∑ k, ∫ w, Q k w ^ 2 ∂stdGauss (Site l)) := by
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have hiL : Integrable L (stdGauss (Site l)) :=
    Integrable.of_bound hL.aestronglyMeasurable R (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs]; exact hLR w)
  have hsq : ∀ (g : (Site l → ℝ) → ℝ), Measurable g → (∀ w, |g w| ≤ R) →
      Integrable (fun w => g w ^ 2) (stdGauss (Site l)) := fun g hg hgR =>
    Integrable.of_bound (hg.pow_const 2).aestronglyMeasurable (R ^ 2) (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hgR w) 2)
  have hiL2 := hsq L hL hLR
  have hiQ : ∀ k, Integrable (fun w => Q k w ^ 2) (stdGauss (Site l)) := fun k =>
    hsq (Q k) (hQ k) (hQR k)
  have hpt : ∀ w, Real.exp (t * X w) ≤
      1 + t * L w + 2 * t ^ 2 * L w ^ 2 + t * ∑ k, Q k w ^ 2 := fun w => by
    set S := ∑ k, Q k w ^ 2 with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hSR : S ≤ (Fintype.card κ : ℝ) * R ^ 2 := by
      refine (Finset.sum_le_sum fun k _ => (?_ : Q k w ^ 2 ≤ R ^ 2)).trans (le_of_eq ?_)
      · rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hQR k w) 2
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    set A := t * S / 2 with hA
    have hA0 : 0 ≤ A := by positivity
    have hA1 : A ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hSR ht
      rw [hA]
      linarith
    have htL : |t * L w| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg ht]
      exact (mul_le_mul_of_nonneg_left (hLR w) ht).trans h1
    have h3 := Real.abs_exp_sub_one_sub_id_le (x := t * L w + A)
      ((abs_add_le _ _).trans (by rw [abs_of_nonneg hA0]; linarith))
    have h4 := (abs_le.1 h3).2
    have h5 : t * X w ≤ t * L w + A := by
      have := mul_le_mul_of_nonneg_left (hX w) ht
      rw [hA]
      linarith
    have h6 := Real.exp_le_exp.2 h5
    have h7 : 2 * A ^ 2 ≤ A := by nlinarith
    have h8 : (t * L w + A) ^ 2 ≤ 2 * (t * L w) ^ 2 + 2 * A ^ 2 := by
      nlinarith [sq_nonneg (t * L w - A)]
    have h9 : A + A = t * S := by rw [hA]; ring
    nlinarith
  have hiR : Integrable (fun w => 1 + t * L w + 2 * t ^ 2 * L w ^ 2 + t * ∑ k, Q k w ^ 2)
      (stdGauss (Site l)) :=
    (((integrable_const 1).add (hiL.const_mul t)).add (hiL2.const_mul _)).add
      ((integrable_finsetSum Finset.univ fun k _ => hiQ k).const_mul t)
  refine (lintegral_mono fun w => ENNReal.ofReal_le_ofReal (hpt w)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hiR
    (ae_of_all _ fun w => (Real.exp_pos _).le.trans (hpt w))]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have j1 := integral_add (((integrable_const (1 : ℝ)).add (hiL.const_mul t)).add
    (hiL2.const_mul (2 * t ^ 2))) ((integrable_finsetSum Finset.univ fun k _ => hiQ k).const_mul t)
  have j2 := integral_add ((integrable_const (1 : ℝ)).add (hiL.const_mul t))
    (hiL2.const_mul (2 * t ^ 2))
  have j3 := integral_add (μ := stdGauss (Site l)) (integrable_const (1 : ℝ)) (hiL.const_mul t)
  simp only [Pi.add_apply] at j1 j2 j3
  rw [j1, j2, j3, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_finsetSum Finset.univ fun k _ => hiQ k, integral_const,
    probReal_univ, one_smul]

open scoped Classical in
/-- The Laplacian is at most `|ι|` times the norm of the second derivative. -/
private theorem trace_lap_le {F : (Site l → ℝ) → ℝ} {b : Site l → ℝ} {K : ℝ}
    (h : ‖iteratedFDeriv ℝ 2 F b‖ ≤ K) :
    |laplacianAt F b| ≤ (Fintype.card (Site l) : ℝ) * K := by
  unfold laplacianAt
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ y : Site l, |iteratedFDeriv ℝ 2 F b (fun _ => Pi.single y 1)| ≤ K := fun y => by
    rw [← Real.norm_eq_abs]
    refine ((iteratedFDeriv ℝ 2 F b).le_opNorm _).trans ?_
    have hs : ‖(Pi.single y (1 : ℝ) : Site l → ℝ)‖ ≤ 1 := by
      rw [Pi.norm_single, norm_one]
    have hp : ∏ _i : Fin 2, ‖(Pi.single y (1 : ℝ) : Site l → ℝ)‖ ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hs
    calc ‖iteratedFDeriv ℝ 2 F b‖ * ∏ _i : Fin 2, ‖(Pi.single y (1 : ℝ) : Site l → ℝ)‖
        ≤ ‖iteratedFDeriv ℝ 2 F b‖ * 1 := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ ≤ K := by rw [mul_one]; exact h
  refine (Finset.sum_le_sum fun y _ => ?_).trans (le_of_eq (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
  convert! hterm y

/-- The second derivative of the potential slice of a joint cap. -/
private theorem trace_slice_two {F : (Site l → ℝ) × ℝ → ℝ} {Z : Site l → ℝ} {s r K : ℝ}
    (h : JointCap F Z s r K) (hr : 0 ≤ r) :
    ‖iteratedFDeriv ℝ 2 (fun Z' => F (Z', s)) Z‖ ≤ K := by
  obtain ⟨h1, -⟩ := jointCap_step F Z s r K 0 0 h le_rfl hr (by simpa using hr)
  have := (h1 Z (by simp)).2 2 (by simp)
  simpa using this

/-- The coefficient matrix `B_xzσ_xσ_z`. -/
def smoothTraceLeg_lft (B : Matrix (Site l) (Site l) ℂ) (σ : Site l → ℝ) :
    Matrix (Site l) (Site l) ℂ := of fun x z => B x z * σ x * σ z

/-- The two units `1`, `-i`, which read the real and the imaginary part. -/
def smoothTraceLeg_unit (j : Fin 2) : ℂ := ![1, -Complex.I] j

/-- The coefficient matrix that reads one real component of one entry of `σGσ`. -/
def smoothTraceLeg_ent (σ : Site l → ℝ) (k : (Site l × Site l) × Fin 2) :
    Matrix (Site l) (Site l) ℂ :=
  Matrix.single k.1.1 k.1.2 (smoothTraceLeg_unit k.2 * ((σ k.1.1 * σ k.1.2 : ℝ) : ℂ))

/-- The two units have modulus one. -/
private theorem trace_unit_norm (j : Fin 2) : ‖smoothTraceLeg_unit j‖ = 1 := by
  fin_cases j <;> simp [smoothTraceLeg_unit]

/-- The functional of a one-entry coefficient matrix. -/
private theorem trace_ent_lin (σ : Site l → ℝ) (k : (Site l × Site l) × Fin 2)
    (G : Matrix (Site l) (Site l) ℂ) : smoothTraceLeg_lin (smoothTraceLeg_ent σ k) G =
      (smoothTraceLeg_unit k.2 * ((σ k.1.1 * σ k.1.2 : ℝ) : ℂ) * G k.1.1 k.1.2).re := by
  rw [smoothTraceLeg_lin, smoothTraceLeg_ent, trace_single_sum _ _ _ G]

/-- The increment of a functional of the convexity class along `σGσ`, in terms of the linear
functionals of `G`. -/
private theorem trace_split {f : Matrix (Site l) (Site l) ℂ → ℝ} {σ : Site l → ℝ}
    {G₀ B : Matrix (Site l) (Site l) ℂ}
    (hB : ∀ Z' : Matrix (Site l) (Site l) ℂ, f Z' - f (smoothTraceLeg_wt σ G₀) ≤
      (∑ x, ∑ z, B x z * (Z' x z - smoothTraceLeg_wt σ G₀ x z)).re +
        1 / 2 * ∑ x, ∑ z, ‖Z' x z - smoothTraceLeg_wt σ G₀ x z‖ ^ 2)
    (G' : Matrix (Site l) (Site l) ℂ) :
    f (smoothTraceLeg_wt σ G') - f (smoothTraceLeg_wt σ G₀) ≤
      (smoothTraceLeg_lin (smoothTraceLeg_lft B σ) G' -
        smoothTraceLeg_lin (smoothTraceLeg_lft B σ) G₀) +
      1 / 2 * ∑ k, (smoothTraceLeg_lin (smoothTraceLeg_ent σ k) G' -
        smoothTraceLeg_lin (smoothTraceLeg_ent σ k) G₀) ^ 2 := by
  refine (hB (smoothTraceLeg_wt σ G')).trans (le_of_eq ?_)
  congr 1
  · rw [smoothTraceLeg_lin, smoothTraceLeg_lin, ← Complex.sub_re, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [smoothTraceLeg_lft, of_apply, smoothTraceLeg_wt]
    ring
  · congr 1
    rw [Fintype.sum_prod_type fun k : (Site l × Site l) × Fin 2 =>
      (smoothTraceLeg_lin (smoothTraceLeg_ent σ k) G' -
        smoothTraceLeg_lin (smoothTraceLeg_ent σ k) G₀) ^ 2,
      Fintype.sum_prod_type fun p : Site l × Site l => ∑ j : Fin 2,
        (smoothTraceLeg_lin (smoothTraceLeg_ent σ (p, j)) G' -
          smoothTraceLeg_lin (smoothTraceLeg_ent σ (p, j)) G₀) ^ 2]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    rw [Fin.sum_univ_two]
    simp only [trace_ent_lin, ← Complex.sub_re, ← mul_sub]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [smoothTraceLeg_unit, smoothTraceLeg_wt, of_apply]
    simp
    ring

/-- The two quadratic variations of one step: of the linear part and of the squares. -/
private theorem trace_brackets {H0 : Matrix (Site l) (Site l) ℂ} {E γ q J : ℝ} {Z : Site l → ℝ}
    {s : ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) (hq : 0 ≤ q ∧ q < 1)
    (hgap : AnalyticGap (analyticQ (stateG' H0 E γ (Z, s)) (remVar γ s)) q)
    (hC : ∀ x z, ContDiffAt ℝ 3 (fun p => stateG' H0 E γ p x z) (Z, s))
    (hJ : (stateData' H0 E γ (Z, s)).J 0 ≤ J) (hJ0 : 0 ≤ J) (σ : Site l → ℝ) {Δ v : ℝ}
    (hΔ0 : 0 ≤ Δ) (hvβ : v ≤ remVar γ s * Δ) {B : Matrix (Site l) (Site l) ℂ}
    (hB : smoothTraceLeg_contr B) :
    v * ∑ i, (fderiv ℝ (fun Z' => smoothTraceLeg_lin (smoothTraceLeg_lft B σ)
        (stateG' H0 E γ (Z', s))) Z (Pi.single i 1)) ^ 2 ≤
      Δ * (γ * J * (∑ x, σ x ^ 2 * (stateData' H0 E γ (Z, s)).y x) ^ 2 / (1 - q) ^ 2) ∧
    v * ∑ k, ∑ i, (fderiv ℝ (fun Z' => smoothTraceLeg_lin (smoothTraceLeg_ent σ k)
        (stateG' H0 E γ (Z', s))) Z (Pi.single i 1)) ^ 2 ≤
      2 * (Δ * (γ * J * (∑ x, σ x ^ 2 * (stateData' H0 E γ (Z, s)).y x) ^ 2 / (1 - q) ^ 2)) := by
  obtain ⟨hm, hβ, hν, hG, -⟩ := dynGenR_state H0 E γ Z s hH hγ hp
  obtain ⟨hHh, hHr⟩ := dynGenR_ham H0 hH Z
  have hβ' : 0 < remVar γ s := hβ
  set A := ∑ x, σ x ^ 2 * (stateData' H0 E γ (Z, s)).y x with hA
  set G₀ := stateG' H0 E γ (Z, s) with hG₀
  have hsym : ∀ a b, G₀ a b = G₀ b a := fun a b =>
    congrFun (congrFun (dynGenR_G_symm hHh hHr (stateData' H0 E γ (Z, s)) hν hG) b) a
  set b := γ * J * A ^ 2 / (1 - q) ^ 2 with hb
  have hb0 : 0 ≤ b := by positivity
  have h4 := trace_fourth_sum (stateData' H0 E γ (Z, s)) hm hβ hν.2.2 hJ σ
  set Pa : Site l → ℝ := fun a => ∑ x, σ x ^ 2 * ‖G₀ x a‖ ^ 2 with hPa
  have hP4 : remVar γ s * (∑ a, Pa a ^ 2) ≤ γ * J * A ^ 2 := by
    have : 1 / γ * remVar γ s * ∑ a, Pa a ^ 2 ≤ J * A ^ 2 := h4
    calc _ = γ * (1 / γ * remVar γ s * ∑ a, Pa a ^ 2) := by field_simp
      _ ≤ γ * (J * A ^ 2) := mul_le_mul_of_nonneg_left this hγ.le
      _ = _ := by ring
  have h1q : 0 < (1 - q) ^ 2 := by have := sub_pos.2 hq.2; positivity
  have hvb : ∀ S : ℝ, 0 ≤ S → S ≤ (∑ a, Pa a ^ 2) / (1 - q) ^ 2 → v * S ≤ Δ * b := fun S hS0 hS =>
    calc v * S ≤ remVar γ s * Δ * ((∑ a, Pa a ^ 2) / (1 - q) ^ 2) :=
          mul_le_mul hvβ hS hS0 (by positivity)
      _ = Δ * (remVar γ s * (∑ a, Pa a ^ 2) / (1 - q) ^ 2) := by ring
      _ ≤ Δ * b := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hP4 h1q.le) hΔ0
  constructor
  · refine hvb _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      ((trace_grad hH hγ hp hq hgap hC _).trans (div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2) h1q.le))
    have h := hB (fun x => (σ x : ℂ) * G₀ x a) (fun z => (σ z : ℂ) * G₀ a z)
    have e1 : ∑ x, ‖(σ x : ℂ) * G₀ x a‖ ^ 2 = Pa a := Finset.sum_congr rfl fun x _ => by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have e2 : ∑ z, ‖(σ z : ℂ) * G₀ a z‖ ^ 2 = Pa a := by
      rw [← e1]
      exact Finset.sum_congr rfl fun z _ => by rw [hsym a z]
    rw [e1, e2, Real.mul_self_sqrt (Finset.sum_nonneg fun x _ => by positivity)] at h
    refine le_trans (le_of_eq ?_) h
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    rw [smoothTraceLeg_lft, of_apply]
    ring
  · have h1 : ∀ j : Fin 2, v * ∑ p : Site l × Site l, ∑ i,
        (fderiv ℝ (fun Z' => smoothTraceLeg_lin (smoothTraceLeg_ent σ (p, j))
          (stateG' H0 E γ (Z', s))) Z (Pi.single i 1)) ^ 2 ≤ Δ * b := fun j => by
      refine hvb _ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        ((Finset.sum_le_sum fun p _ => trace_grad hH hγ hp hq hgap hC
          (smoothTraceLeg_ent σ (p, j))).trans (le_of_eq ?_))
      rw [← Finset.sum_div, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type fun p : Site l × Site l =>
        ‖∑ x, ∑ z, smoothTraceLeg_ent σ (p, j) x z *
        (stateG' H0 E γ (Z, s) x a * stateG' H0 E γ (Z, s) a z)‖ ^ 2, sq, hPa,
        Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
      rw [smoothTraceLeg_ent, trace_single_sum x z _
        fun x z => stateG' H0 E γ (Z, s) x a * stateG' H0 E γ (Z, s) a z,
        ← hG₀, hsym a z, norm_mul, norm_mul, norm_mul, trace_unit_norm, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, one_mul, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]
      ring
    rw [Fintype.sum_prod_type_right fun k : (Site l × Site l) × Fin 2 => ∑ i,
      (fderiv ℝ (fun Z' => smoothTraceLeg_lin (smoothTraceLeg_ent σ k) (stateG' H0 E γ (Z', s))) Z
        (Pi.single i 1)) ^ 2, Fin.sum_univ_two, mul_add]
    linarith [h1 0, h1 1]

/-- The arithmetic of one step: the three moments against the exponential. -/
private theorem trace_step_arith {t Δ v β DS LP T A b K d e1 I1 I2 S3 SL : ℝ}
    (hgen : DS + β / 2 * LP ≤ T * A) (hlap : |LP| ≤ d * K)
    (hmean : I1 - (Δ * DS + v / 2 * LP) ≤ K * e1)
    (hL2 : I2 ≤ 8 * v * SL + 14 * K ^ 2 * d ^ 2 * Δ ^ 2) (hgL : v * SL ≤ Δ * b)
    (hQ2 : S3 ≤ 16 * (Δ * b) + 2 * d ^ 2 * (14 * K ^ 2 * d ^ 2 * Δ ^ 2))
    (hΔ0 : 0 ≤ Δ) (ht : 0 ≤ t)
    (hs3 : t * (K * e1 + |v - β * Δ| / 2 * (d * K)) +
      2 * t ^ 2 * (14 * K ^ 2 * d ^ 2 * Δ ^ 2) +
      t * (2 * d ^ 2 * (14 * K ^ 2 * d ^ 2 * Δ ^ 2)) ≤ Δ) :
    1 + t * I1 + 2 * t ^ 2 * I2 + t * S3 ≤
      Real.exp (Δ * (t * (T * A) + 16 * (t ^ 2 + t) * b + 1)) := by
  have hcl : (v - β * Δ) / 2 * LP ≤ |v - β * Δ| / 2 * (d * K) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_div, abs_two]
    exact mul_le_mul_of_nonneg_left hlap (by positivity)
  have hgΔ := mul_le_mul_of_nonneg_left hgen hΔ0
  have hsplit : Δ * DS + v / 2 * LP = Δ * (DS + β / 2 * LP) + (v - β * Δ) / 2 * LP := by ring
  rw [hsplit] at hmean
  have hI1' : t * I1 ≤ t * (Δ * (T * A) + (|v - β * Δ| / 2 * (d * K) + K * e1)) :=
    mul_le_mul_of_nonneg_left (by linarith) ht
  have hI2' : 2 * t ^ 2 * I2 ≤ 2 * t ^ 2 * (8 * (Δ * b) + 14 * K ^ 2 * d ^ 2 * Δ ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hQ2' := mul_le_mul_of_nonneg_left hQ2 ht
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith

/-- The one-step exponential moment of `t(f(σGσ') - f(σGσ))` at a state inside the guard. -/
private theorem trace_step {H0 : Matrix (Site l) (Site l) ℂ} {E γ q J t₂ : ℝ} {Z : Site l → ℝ}
    {s : ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) (hq : 0 ≤ q ∧ q < 1)
    (hgap : AnalyticGap (analyticQ (stateG' H0 E γ (Z, s)) (remVar γ s)) q)
    (hC : ∀ x z, ContDiffAt ℝ 3 (fun p => stateG' H0 E γ p x z) (Z, s))
    (hJ : (stateData' H0 E γ (Z, s)).J 0 ≤ J) (hJ0 : 0 ≤ J) (ht₂ : 0 ≤ t₂)
    (hV : OpNormLe (stateData' H0 E γ (Z, s)).Vc t₂)
    (hGm : Measurable fun p => stateG' H0 E γ p)
    {f : Matrix (Site l) (Site l) ℂ → ℝ} (hf : smoothTraceLeg_StepF f) (σ : Site l → ℝ)
    {μ r K Δ v x t d : ℝ} (hd : d = Fintype.card (Site l)) (hσ : ∀ x z, |σ x * σ z| ≤ μ)
    (hcap : ∀ M : Matrix (Site l) (Site l) ℂ, (∀ x z, ‖M x z‖ ≤ μ) →
      JointCap (fun p => smoothTraceLeg_lin M (stateG' H0 E γ p)) Z s r K)
    (hK : 0 ≤ K) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hv0 : 0 ≤ v) (hvΔ : v ≤ Δ)
    (hvβ : v ≤ remVar γ s * Δ) (hx : 1 ≤ x) (hΔr : Δ ≤ r) (hvr : √v * x ≤ r) (ht : 0 ≤ t)
    (hs1 : t * (K * max (√v * x) Δ) ≤ 1 / 2)
    (hs2 : t * (2 * d ^ 2 * (K * max (√v * x) Δ) ^ 2) ≤ 1)
    (hs3 : t * (K * (Δ ^ 2 + v * d * Δ / 2 + (d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 +
        v * gaussTail d x)) + |v - remVar γ s * Δ| / 2 * (d * K)) +
      2 * t ^ 2 * (14 * K ^ 2 * d ^ 2 * Δ ^ 2) +
      t * (2 * d ^ 2 * (14 * K ^ 2 * d ^ 2 * Δ ^ 2)) ≤ Δ) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (t * (f (smoothTraceLeg_wt σ
        (stateG' H0 E γ (Z + smoothTraceLeg_move v x w, s + Δ))) -
        f (smoothTraceLeg_wt σ (stateG' H0 E γ (Z, s)))))) ∂stdGauss (Site l) ≤
      ENNReal.ofReal (Real.exp (Δ * (t * (t₂ * ∑ x, σ x ^ 2 * (stateData' H0 E γ (Z, s)).y x) +
        16 * (t ^ 2 + t) * (γ * J * (∑ x, σ x ^ 2 * (stateData' H0 E γ (Z, s)).y x) ^ 2 /
          (1 - q) ^ 2) + 1))) := by
  obtain ⟨B, hB, hBf⟩ := hf (smoothTraceLeg_wt σ (stateG' H0 E γ (Z, s)))
  obtain ⟨hgL, hgQ⟩ := trace_brackets hH hγ hp hq hgap hC hJ hJ0 σ hΔ0 hvβ hB
  have hgen : _ ≤ _ := trace_gen_le hH hγ hp hC ht₂ hV hB σ
  rw [← smoothTraceLeg_lft] at hgen
  set A := ∑ x, σ x ^ 2 * (stateData' H0 E γ (Z, s)).y x with hA
  set b := γ * J * A ^ 2 / (1 - q) ^ 2 with hb
  have hμ0 : 0 ≤ μ := (abs_nonneg _).trans (hσ 0 0)
  have hMLμ : ∀ x z, ‖smoothTraceLeg_lft B σ x z‖ ≤ μ := fun x z => by
    rw [smoothTraceLeg_lft, of_apply, mul_assoc, norm_mul, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (trace_contr_entry hB x z)).trans (hσ x z)
  have hMQμ : ∀ k x z, ‖smoothTraceLeg_ent σ k x z‖ ≤ μ := fun k x z => by
    rw [smoothTraceLeg_ent, Matrix.single_apply]
    split_ifs
    · rw [norm_mul, trace_unit_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hσ _ _
    · rw [norm_zero]
      exact hμ0
  have hFm : ∀ M : Matrix (Site l) (Site l) ℂ,
      Measurable fun p => smoothTraceLeg_lin M (stateG' H0 E γ p) := fun M => by
    unfold smoothTraceLeg_lin
    refine Complex.measurable_re.comp (Finset.measurable_sum _ fun x _ =>
      Finset.measurable_sum _ fun z _ => measurable_const.mul ?_)
    exact hGm.eval_matrix
  have hL := trace_frozen (hFm _) (hcap _ hMLμ) hK hΔ0 hΔ1 hv0 hvΔ hx hΔr hvr
  have hQ := fun k => trace_frozen (hFm _) (hcap _ (hMQμ k)) hK hΔ0 hΔ1 hv0 hvΔ hx hΔr hvr
  rw [← hd] at hL
  simp only [← hd] at hQ
  have hr0 : 0 ≤ r := hΔ0.trans hΔr
  have hcardk : (Fintype.card ((Site l × Site l) × Fin 2) : ℝ) = 2 * d ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, hd]
    push_cast
    ring
  refine (trace_mgf hL.1 (fun k => (hQ k).1) ht hL.2.1 (fun k => (hQ k).2.1) hs1
    (by rw [hcardk]; linarith) (fun w => trace_split hBf _)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hlap := trace_lap_le (trace_slice_two (hcap _ hMLμ) hr0)
  rw [← hd] at hlap
  have hmean := (abs_le.1 hL.2.2.1).2
  have hL2 := hL.2.2.2
  have hQ2 : ∑ k, ∫ w, (smoothTraceLeg_lin (smoothTraceLeg_ent σ k)
        (stateG' H0 E γ (Z + smoothTraceLeg_move v x w, s + Δ)) -
        smoothTraceLeg_lin (smoothTraceLeg_ent σ k)
          (stateG' H0 E γ (Z, s))) ^ 2 ∂stdGauss (Site l) ≤
      16 * (Δ * b) + 2 * d ^ 2 * (14 * K ^ 2 * d ^ 2 * Δ ^ 2) := by
    refine (Finset.sum_le_sum fun k _ => (hQ k).2.2.2).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardk,
      ← Finset.mul_sum]
    linarith
  exact trace_step_arith hgen hlap hmean hL2 hgL hQ2 hΔ0 ht hs3

end OneStep

/-! ### Sizes and freezing -/

section Sizes

/-- `x^{3/2} = x√x` for `x ≥ 0`. -/
private theorem trace_rpow32 {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
  rcases hx.eq_or_lt with h | h
  · subst h
    rw [Real.zero_rpow (by norm_num), zero_mul]
  · rw [Real.rpow_add h, Real.rpow_one]

/-- The step variance before the last node: `v_k = β_{s_k} − β_{s_{k+1}}`. -/
private theorem trace_stepVar {n : ℕ} (g : GridNodes n) (γ : ℝ) {k : ℕ} (hk : k < n) :
    g.stepVarN γ k = remVar γ (gridTime g k) - remVar γ (gridTime g (k + 1)) := by
  have e1 : gridTime g (k + 1) = g.time (⟨k, hk⟩ : Fin n).succ := by
    unfold gridTime
    congr 1
    ext
    simp only [Fin.val_succ]
    omega
  have e0 : gridTime g k = g.time (⟨k, hk⟩ : Fin n).castSucc := by
    unfold gridTime
    congr 1
    ext
    simp only [Fin.val_castSucc]
    omega
  rw [e0, e1]
  simp [GridNodes.stepVarN, hk, GridNodes.stepVar]

/-- The Gaussian tail at a truncation level above `truncCap`: at most `2N_g^{-(A_F+5)}`. -/
private theorem trace_gT {d n : ℕ} {Ng x AF D : ℝ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hdN : (d : ℝ) ≤ Ng)
    (hx : 1 ≤ x) (hxN : x ^ 2 ≤ Ng)
    (htr : truncCap d n Ng (max (D + 2) (AF + 4)) ≤ x) :
    gaussTail d x ≤ 2 * Ng ^ (-(AF + 5)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hNg : 1 ≤ Ng := hd1.trans hdN
  have hN0 : 0 < Ng := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2nd : (1 : ℝ) ≤ 2 * n * d := by nlinarith
  have hl1 : 0 ≤ Real.log (2 * n * d) := Real.log_nonneg h2nd
  have hlN : 0 ≤ Real.log Ng := Real.log_nonneg hNg
  have hmax : AF + 4 ≤ max (D + 2) (AF + 4) := le_max_right _ _
  unfold truncCap at htr
  have hLx := (Real.sqrt_le_left (by linarith)).1 htr
  have hL' : Real.log (2 * n * d) + (AF + 6) * Real.log Ng ≤ x ^ 2 / 2 := by nlinarith
  have hexp : Real.exp (-x ^ 2 / 2) ≤ (2 * (n : ℝ) * (d : ℝ))⁻¹ * Ng ^ (-(AF + 6)) := by
    rw [Real.rpow_def_of_pos hN0,
      ← Real.exp_log (show 0 < (2 * (n : ℝ) * (d : ℝ))⁻¹ by positivity), ← Real.exp_add,
      Real.log_inv]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hT : Ng * Ng ^ (-(AF + 6)) = Ng ^ (-(AF + 5)) := by
    rw [show -(AF + 5) = 1 + -(AF + 6) by ring, Real.rpow_add hN0, Real.rpow_one]
  have hTp : 0 ≤ Ng ^ (-(AF + 6)) := Real.rpow_nonneg hN0.le _
  have hxle : x ≤ Ng := by nlinarith
  unfold gaussTail
  calc (d : ℝ) * (x + 1 + d) * Real.exp (-x ^ 2 / 2)
      ≤ d * (x + 1 + d) * ((2 * (n : ℝ) * (d : ℝ))⁻¹ * Ng ^ (-(AF + 6))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (x + 1 + d) / (2 * n) * Ng ^ (-(AF + 6)) := by
        field_simp
    _ ≤ (3 * Ng / 2) * Ng ^ (-(AF + 6)) := by
        refine mul_le_mul_of_nonneg_right ?_ hTp
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
    _ = 3 / 2 * (Ng * Ng ^ (-(AF + 6))) := by ring
    _ ≤ 2 * Ng ^ (-(AF + 5)) := by
        rw [hT]
        nlinarith [Real.rpow_nonneg hN0.le (-(AF + 5))]

/-- The error of one step against `Δ·N_g^{-(A_F+5)}`: the time Taylor term, the Laplacian shift,
the clock defect, the cubic and the tail terms of the frozen Gaussian step. -/
private theorem trace_err {Ng AF Δ v β γ d gT K : ℝ} (hNg : 1 ≤ Ng) (hAF : 0 ≤ AF) (hΔ0 : 0 ≤ Δ)
    (hΔM : Δ ≤ Ng ^ (-(2 * AF + 36))) (hv0 : 0 ≤ v) (hvΔ : v ≤ Δ)
    (hβv : |v - β * Δ| ≤ γ * Δ ^ 2) (hγ1 : γ ≤ 1) (hd1 : 1 ≤ d) (hdN : d ≤ Ng)
    (hgT : gT ≤ 2 * Ng ^ (-(AF + 5))) (hK : 0 ≤ K) :
    K * (Δ ^ 2 + v * d * Δ / 2 + (d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 + v * gT)) +
      |v - β * Δ| / 2 * (d * K) ≤ 6 * K * Δ * Ng ^ (-(AF + 5)) := by
  have hN0 : 0 < Ng := by linarith
  have hd0 : 0 ≤ d := by linarith
  have hT0 : 0 ≤ Ng ^ (-(AF + 5)) := Real.rpow_nonneg hN0.le _
  have hM0 : 0 ≤ Ng ^ (-(2 * AF + 36)) := Real.rpow_nonneg hN0.le _
  have hNM : Ng * Ng ^ (-(2 * AF + 36)) ≤ Ng ^ (-(AF + 5)) := by
    calc Ng * Ng ^ (-(2 * AF + 36)) = Ng ^ (1 + -(2 * AF + 36)) := by
          rw [Real.rpow_add hN0, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hNg (by linarith)
  have hMT : Ng ^ (-(2 * AF + 36)) ≤ Ng ^ (-(AF + 5)) :=
    le_trans (le_mul_of_one_le_left hM0 hNg) hNM
  have hN3 : Ng ^ 2 * Ng * Ng ^ (-(2 * AF + 36)) ≤ (Ng ^ (-(AF + 5))) ^ 2 := by
    calc Ng ^ 2 * Ng * Ng ^ (-(2 * AF + 36)) =
          Ng ^ (1 + 1 + 1 + -(2 * AF + 36)) := by
          rw [Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_one]
          ring
      _ ≤ Ng ^ (-(AF + 5) + -(AF + 5)) := Real.rpow_le_rpow_of_exponent_le hNg (by linarith)
      _ = _ := by rw [Real.rpow_add hN0]; ring
  have h32 : d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) ≤ Δ * Ng ^ (-(AF + 5)) := by
    rw [trace_rpow32 hd0, trace_rpow32 hv0]
    have hsv : Real.sqrt v ≤ Real.sqrt Δ := Real.sqrt_le_sqrt hvΔ
    have hsq : d * Real.sqrt d * Real.sqrt Δ ≤ Ng ^ (-(AF + 5)) := by
      have hsq2 : (d * Real.sqrt d * Real.sqrt Δ) ^ 2 ≤ (Ng ^ (-(AF + 5))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hd0, Real.sq_sqrt hΔ0]
        refine le_trans ?_ hN3
        have h1 : d ^ 2 * d ≤ Ng ^ 2 * Ng :=
          mul_le_mul (pow_le_pow_left₀ hd0 hdN 2) hdN hd0 (by positivity)
        exact mul_le_mul h1 hΔM hΔ0 (by positivity)
      exact (pow_le_pow_iff_left₀ (by positivity) hT0 two_ne_zero).1 hsq2
    have hsv0 : 0 ≤ Real.sqrt v := Real.sqrt_nonneg _
    calc d * Real.sqrt d * (v * Real.sqrt v) ≤ d * Real.sqrt d * (Δ * Real.sqrt Δ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hvΔ hsv hsv0 hΔ0) (by positivity)
      _ = Δ * (d * Real.sqrt d * Real.sqrt Δ) := by ring
      _ ≤ Δ * Ng ^ (-(AF + 5)) := mul_le_mul_of_nonneg_left hsq hΔ0
  have hΔ2 : Δ ^ 2 ≤ Δ * Ng ^ (-(AF + 5)) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hΔM.trans hMT) hΔ0
  have hdΔ : d * Δ ≤ Ng ^ (-(AF + 5)) :=
    le_trans (mul_le_mul hdN hΔM hΔ0 (by linarith)) hNM
  have hvd : v * d * Δ / 2 ≤ Δ * Ng ^ (-(AF + 5)) := by
    have : v * (d * Δ) ≤ Δ * Ng ^ (-(AF + 5)) :=
      mul_le_mul hvΔ hdΔ (by positivity) hΔ0
    nlinarith
  have hvg : v * gT ≤ 2 * Δ * Ng ^ (-(AF + 5)) := by
    rcases le_or_gt 0 gT with hg | hg
    · calc v * gT ≤ Δ * (2 * Ng ^ (-(AF + 5))) := mul_le_mul hvΔ hgT hg hΔ0
        _ = _ := by ring
    · nlinarith
  have hβd : |v - β * Δ| / 2 * d ≤ Δ * Ng ^ (-(AF + 5)) := by
    have h1 : |v - β * Δ| ≤ Δ ^ 2 := hβv.trans (by nlinarith [sq_nonneg Δ])
    have h2 : |v - β * Δ| * d ≤ Δ * (d * Δ) := by
      calc |v - β * Δ| * d ≤ Δ ^ 2 * d := mul_le_mul_of_nonneg_right h1 hd0
        _ = Δ * (d * Δ) := by ring
    have h3 : Δ * (d * Δ) ≤ Δ * Ng ^ (-(AF + 5)) := mul_le_mul_of_nonneg_left hdΔ hΔ0
    nlinarith [abs_nonneg (v - β * Δ)]
  have hsum : Δ ^ 2 + v * d * Δ / 2 + (d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 + v * gT) +
      |v - β * Δ| / 2 * d ≤ 6 * Δ * Ng ^ (-(AF + 5)) := by
    have : 0 ≤ Δ * Ng ^ (-(AF + 5)) := mul_nonneg hΔ0 hT0
    linarith
  calc K * (Δ ^ 2 + v * d * Δ / 2 + (d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 + v * gT)) +
        |v - β * Δ| / 2 * (d * K) =
        K * (Δ ^ 2 + v * d * Δ / 2 + (d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 + v * gT) +
          |v - β * Δ| / 2 * d) := by ring
    _ ≤ K * (6 * Δ * Ng ^ (-(AF + 5))) := mul_le_mul_of_nonneg_left hsum hK
    _ = 6 * K * Δ * Ng ^ (-(AF + 5)) := by ring

/-- The step stays in the cap ball: `Δ ≤ cV^{-a₀}` and `√v·x ≤ cV^{-a₀}`. -/
private theorem trace_ball {Ng AF V Δ v x c a₀ : ℝ} (hNg : 1 ≤ Ng) (hV : 1 ≤ V) (hVN : V ≤ Ng)
    (hc : 0 < c) (hcN : 1 / c ≤ Ng) (hAF : max a₀ 0 + 1 ≤ AF) (hΔ0 : 0 ≤ Δ)
    (hΔM : Δ ≤ Ng ^ (-(2 * AF + 36))) (hv0 : 0 ≤ v) (hvΔ : v ≤ Δ) (hx : 0 ≤ x)
    (hxN : x ^ 2 ≤ Ng) :
    Δ ≤ c * V ^ (-a₀) ∧ Real.sqrt v * x ≤ c * V ^ (-a₀) := by
  have hN0 : 0 < Ng := by linarith
  have hb0 : 0 ≤ max a₀ 0 := le_max_right _ _
  have hVb : Ng ^ (-max a₀ 0) ≤ V ^ (-a₀) :=
    (Real.rpow_le_rpow_of_nonpos (by linarith) hVN (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hV (neg_le_neg (le_max_left _ _)))
  have hcinv : Ng⁻¹ ≤ c := by
    rw [one_div] at hcN
    exact (inv_le_comm₀ hc hN0).1 hcN
  have hQ : Ng ^ (-1 + -max a₀ 0) ≤ c * V ^ (-a₀) := by
    rw [Real.rpow_add hN0, Real.rpow_neg_one]
    exact mul_le_mul hcinv hVb (Real.rpow_nonneg hN0.le _) hc.le
  have hQ0 : 0 ≤ Ng ^ (-1 + -max a₀ 0) := Real.rpow_nonneg hN0.le _
  have hMQ : Ng ^ (-(2 * AF + 36)) ≤ Ng ^ (-1 + -max a₀ 0) :=
    Real.rpow_le_rpow_of_exponent_le hNg (by linarith)
  refine ⟨hΔM.trans (hMQ.trans hQ), ?_⟩
  refine le_trans ?_ hQ
  have hsq : (Real.sqrt v * x) ^ 2 ≤ (Ng ^ (-1 + -max a₀ 0)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hv0]
    calc v * x ^ 2 ≤ Δ * Ng := mul_le_mul hvΔ hxN (sq_nonneg _) hΔ0
      _ ≤ Ng ^ (-(2 * AF + 36)) * Ng := mul_le_mul_of_nonneg_right hΔM hN0.le
      _ = Ng ^ (-(2 * AF + 36) + 1) := by rw [Real.rpow_add hN0, Real.rpow_one]
      _ ≤ Ng ^ ((-1 + -max a₀ 0) + (-1 + -max a₀ 0)) :=
          Real.rpow_le_rpow_of_exponent_le hNg (by linarith)
      _ = _ := by rw [Real.rpow_add hN0]; ring
  exact (pow_le_pow_iff_left₀ (by positivity) hQ0 two_ne_zero).1 hsq

/-- The three smallness conditions of one step, from the mesh. -/
private theorem trace_sizes {Ng AF V C a K Δ v β γ x t : ℝ} (hNg : 2 ≤ Ng) (hV : 1 ≤ V)
    (hVN : V ≤ Ng)
    (ha : 0 ≤ a) (hC : 1 ≤ C) (hCN : C ≤ Ng) (hAF : a + 8 ≤ AF)
    (hKdef : K = V ^ 2 * V ^ 2 * (C * V ^ a)) (ht0 : 0 ≤ t) (htV : t ≤ V)
    (hΔ0 : 0 ≤ Δ) (hΔM : Δ ≤ Ng ^ (-(2 * AF + 36))) (hv0 : 0 ≤ v) (hvΔ : v ≤ Δ)
    (hβv : |v - β * Δ| ≤ γ * Δ ^ 2) (hγ1 : γ ≤ 1) (hx : 1 ≤ x) (hxN : x ^ 2 ≤ Ng)
    (hgT : gaussTail V x ≤ 2 * Ng ^ (-(AF + 5))) :
    t * (K * max (√v * x) Δ) ≤ 1 / 2 ∧
    t * (2 * V ^ 2 * (K * max (√v * x) Δ) ^ 2) ≤ 1 ∧
    t * (K * (Δ ^ 2 + v * V * Δ / 2 + (V ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 +
        v * gaussTail V x)) + |v - β * Δ| / 2 * (V * K)) +
      2 * t ^ 2 * (14 * K ^ 2 * V ^ 2 * Δ ^ 2) + t * (2 * V ^ 2 * (14 * K ^ 2 * V ^ 2 * Δ ^ 2)) ≤
        Δ := by
  have hN1 : 1 ≤ Ng := by linarith
  have hN0 : 0 < Ng := by linarith
  have hV0 : 0 < V := by linarith
  have hAF0 : 0 ≤ AF := by linarith
  have hPa0 : 0 ≤ V ^ a := Real.rpow_nonneg hV0.le _
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  set Y := Ng ^ (AF + 1) with hY
  have hY0 : 0 ≤ Y := Real.rpow_nonneg hN0.le _
  have hU : V * (K * V ^ 2) ≤ Y := by
    have h1 : V ^ a ≤ Ng ^ a := Real.rpow_le_rpow hV0.le hVN ha
    have h2 : V ^ 7 ≤ Ng ^ 7 := pow_le_pow_left₀ hV0.le hVN 7
    calc V * (K * V ^ 2) = V ^ 7 * (C * V ^ a) := by rw [hKdef]; ring
      _ ≤ Ng ^ 7 * (Ng * Ng ^ a) := mul_le_mul h2 (mul_le_mul hCN h1 hPa0 hN0.le)
          (by positivity) (by positivity)
      _ = Ng ^ (((8 : ℕ) : ℝ) + a) := by
          rw [Real.rpow_add hN0, Real.rpow_natCast]
          ring
      _ ≤ Y := Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)
  have hU0 : 0 ≤ K * V ^ 2 := by positivity
  have hU1 : K * V ^ 2 ≤ Y := (le_mul_of_one_le_left hU0 hV).trans hU
  have htU : t * (K * V ^ 2) ≤ Y := (mul_le_mul_of_nonneg_right htV hU0).trans hU
  have hV2 : 1 ≤ V ^ 2 := one_le_pow₀ hV
  have hKU : K ≤ K * V ^ 2 := le_mul_of_one_le_right hK0 hV2
  have hKY : K ≤ Y := hKU.trans hU1
  have htK : t * K ≤ Y := (mul_le_mul_of_nonneg_left hKU ht0).trans htU
  have htK0 : 0 ≤ t * K := mul_nonneg ht0 hK0
  -- the powers of `Ng`
  have hi : ∀ k : ℕ, Ng ^ (-(k : ℝ)) ≤ 1 / 2 ^ k := fun k => by
    rw [Real.rpow_neg hN0.le, Real.rpow_natCast, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) hNg k)
  have hYΔ : Y ^ 2 * Δ * Ng ≤ 1 / 2 ^ 8 := by
    calc Y ^ 2 * Δ * Ng ≤ Y ^ 2 * Ng ^ (-(2 * AF + 36)) * Ng := by gcongr
      _ = Ng ^ ((AF + 1) + (AF + 1) + -(2 * AF + 36) + 1) := by
          rw [Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_add hN0 (AF + 1) (AF + 1),
            Real.rpow_one]
          ring
      _ ≤ Ng ^ (-((8 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)
      _ ≤ _ := hi 8
  have hYΔ' : Y ^ 2 * Δ ≤ 1 / 2 ^ 8 :=
    (le_mul_of_one_le_right (by positivity) hN1).trans hYΔ
  set ρ := max (√v * x) Δ with hρ
  have hx0 : 0 ≤ x := by linarith
  have hρ0 : 0 ≤ ρ := le_max_of_le_right hΔ0
  have hΔ1 : Δ ≤ 1 := hΔM.trans (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith))
  have hρ2 : ρ ^ 2 ≤ Δ * Ng := by
    rcases max_cases (√v * x) Δ with ⟨h, -⟩ | ⟨h, -⟩
    · rw [hρ, h, mul_pow, Real.sq_sqrt hv0]
      exact mul_le_mul hvΔ hxN (sq_nonneg _) hΔ0
    · rw [hρ, h, sq]
      exact mul_le_mul_of_nonneg_left (hΔ1.trans hN1) hΔ0
  have hYρ : (Y * ρ) ^ 2 ≤ 1 / 2 ^ 8 := by
    calc (Y * ρ) ^ 2 = Y ^ 2 * ρ ^ 2 := mul_pow _ _ _
      _ ≤ Y ^ 2 * (Δ * Ng) := mul_le_mul_of_nonneg_left hρ2 (sq_nonneg _)
      _ = Y ^ 2 * Δ * Ng := by ring
      _ ≤ _ := hYΔ
  have hYρ0 : 0 ≤ Y * ρ := mul_nonneg hY0 hρ0
  refine ⟨?_, ?_, ?_⟩
  · have h1 : t * (K * ρ) ≤ Y * ρ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right htK hρ0
    refine h1.trans ?_
    by_contra h
    push Not at h
    nlinarith
  · calc t * (2 * V ^ 2 * (K * ρ) ^ 2) = 2 * (t * (K * V ^ 2)) * K * ρ ^ 2 := by ring
      _ ≤ 2 * Y * Y * ρ ^ 2 := by gcongr
      _ = 2 * (Y * ρ) ^ 2 := by ring
      _ ≤ 1 := by linarith
  · have h1 := trace_err (β := β) (K := K) hN1 hAF0 hΔ0 hΔM hv0 hvΔ hβv hγ1 hV hVN hgT hK0
    have h2 := mul_le_mul_of_nonneg_left h1 ht0
    have h3 : t * (6 * K * Δ * Ng ^ (-(AF + 5))) ≤ 6 / 2 ^ 4 * Δ := by
      have hq0 : 0 ≤ Ng ^ (-(AF + 5)) := Real.rpow_nonneg hN0.le _
      have h4 : Y * Ng ^ (-(AF + 5)) ≤ 1 / 2 ^ 4 := by
        rw [hY, ← Real.rpow_add hN0]
        refine le_trans (le_of_eq ?_) (hi 4)
        congr 1
        push_cast
        ring
      calc t * (6 * K * Δ * Ng ^ (-(AF + 5))) = 6 * Δ * (t * K * Ng ^ (-(AF + 5))) := by ring
        _ ≤ 6 * Δ * (Y * Ng ^ (-(AF + 5))) := by gcongr
        _ ≤ 6 * Δ * (1 / 2 ^ 4) := by gcongr
        _ = _ := by ring
    have h5 : 2 * t ^ 2 * (14 * K ^ 2 * V ^ 2 * Δ ^ 2) ≤ 28 / 2 ^ 8 * Δ := by
      have hY2 : (t * K) * (t * (K * V ^ 2)) ≤ Y * Y := mul_le_mul htK htU (by positivity) hY0
      calc 2 * t ^ 2 * (14 * K ^ 2 * V ^ 2 * Δ ^ 2)
          = 28 * ((t * K) * (t * (K * V ^ 2))) * Δ * Δ := by ring
        _ ≤ 28 * (Y * Y) * Δ * Δ := by gcongr
        _ = 28 * (Y ^ 2 * Δ) * Δ := by ring
        _ ≤ 28 * (1 / 2 ^ 8) * Δ := by gcongr
        _ = _ := by ring
    have h6 : t * (2 * V ^ 2 * (14 * K ^ 2 * V ^ 2 * Δ ^ 2)) ≤ 28 / 2 ^ 8 * Δ := by
      calc t * (2 * V ^ 2 * (14 * K ^ 2 * V ^ 2 * Δ ^ 2))
          = 28 * ((t * (K * V ^ 2)) * (K * V ^ 2)) * Δ * Δ := by ring
        _ ≤ 28 * (Y * Y) * Δ * Δ := by gcongr
        _ = 28 * (Y ^ 2 * Δ) * Δ := by ring
        _ ≤ 28 * (1 / 2 ^ 8) * Δ := by gcongr
        _ = _ := by ring
    linarith

end Sizes

section Freezing

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- Freezing one draw in a nonnegative integral: the draw of step `k` is a standard Gaussian
vector independent of the past. -/
private theorem trace_lfreeze (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k : Fin n)
    {β : Type*} [MeasurableSpace β] (Y : GridSpace (Site l) n Ωs → β)
    (hY : Measurable[gridPast k] Y) (f : β → (Site l → ℝ) → ENNReal)
    (hf : Measurable (Function.uncurry f)) :
    ∫⁻ ω, f (Y ω) (ω.2.1 k) ∂gridMeasure P =
      ∫⁻ ω, ∫⁻ w, f (Y ω) w ∂stdGauss (Site l) ∂gridMeasure P := by
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hm := gridPast_le (ι := Site l) (n := n) (Ωs := Ωs) k
  set G : GridSpace (Site l) n Ωs → Site l → ℝ := fun ω => ω.2.1 k with hGdef
  have hG : Measurable G := (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  have hY' : Measurable Y := hY.mono hm le_rfl
  have hlaw : (gridMeasure P).map G = stdGauss (Site l) :=
    ((measurePreserving_eval (fun _ : Fin n => stdGauss (Site l)) k).comp
      (measurePreserving_fst.comp measurePreserving_snd)).map_eq
  have hfut : MeasurableSpace.comap G inferInstance ≤ gridFuture k := by
    refine le_sup_of_le_left (le_sup_of_le_right ?_)
    exact le_iSup₂_of_le k le_rfl le_rfl
  have hind : IndepFun Y G (gridMeasure P) :=
    indep_of_indep_of_le_right (indep_of_indep_of_le_left (gridFuture_indep P k) hY.comap_le) hfut
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hY'.aemeasurable hG.aemeasurable).1 hind
  rw [hlaw] at hmap
  calc ∫⁻ ω, f (Y ω) (ω.2.1 k) ∂gridMeasure P
      = ∫⁻ p, Function.uncurry f p ∂((gridMeasure P).map fun ω => (Y ω, G ω)) :=
        (lintegral_map hf (hY'.prodMk hG)).symm
    _ = ∫⁻ y, ∫⁻ w, f y w ∂stdGauss (Site l) ∂((gridMeasure P).map Y) := by
        rw [hmap, lintegral_prod _ hf.aemeasurable]
        rfl
    _ = _ := lintegral_map hf.lintegral_prod_right' hY'

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- One step of the frozen run while alive and inside the guard, before the last node. -/
private theorem trace_st_succ (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (hk : r.k₀ + j < n) (h1 : (r.st ω j).1 = true) (h2 : (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) :
    (r.st ω (j + 1)).2 = (r.st ω j).2 +
      smoothTraceLeg_move (r.g.stepVarN r.γ (r.k₀ + j)) r.x (ω.2.1 ⟨r.k₀ + j, hk⟩) := by
  have hd : drawAt ω (r.k₀ + j) = ω.2.1 ⟨r.k₀ + j, hk⟩ := dite_eq_left hk
  change (frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω (j + 1)).2 = _
  rw [frozenSeq]
  simp only
  rw [hd]
  unfold smoothTraceLeg_move
  by_cases hb : ω.2.1 ⟨r.k₀ + j, hk⟩ ∈ gaussFreezeSet r.x
  · rw [ite_eq_left hb, ite_eq_left ⟨h1, h2, hb⟩]
    rfl
  · rw [ite_eq_right hb, ite_eq_right fun hc => hb hc.2.2, add_zero]
    rfl

end Freezing

/-! ### The exponential moment along a leg -/

section Leg

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The good event of one node of a leg: alive, inside the guard, and the weighted mass
`∑w_xy_x` at most `ā`. -/
def smoothTraceLeg_good (r : Run l n Ωs) (w : GridSpace (Site l) n Ωs → Site l → ℝ) (ā : ℝ)
    (j : ℕ) : Set (GridSpace (Site l) n Ωs) :=
  {ω | ((r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) ∧
    ∑ x, w ω x * (r.dat ω j).y x ≤ ā ∧ ∀ x, w ω x ≤ ((l : ℝ) ^ 2) ^ 2}

/-- The weighted resolvent `√w G √w` at a node of a leg. -/
def smoothTraceLeg_mat (r : Run l n Ωs) (w : GridSpace (Site l) n Ωs → Site l → ℝ) (j : ℕ)
    (ω : GridSpace (Site l) n Ωs) : Matrix (Site l) (Site l) ℂ :=
  smoothTraceLeg_wt (fun x => √(w ω x)) (r.dat ω j).G

omit [NeZero l] in
/-- The weighted resolvent is jointly measurable in the weight and the matrix. -/
private theorem trace_wt_measurable : Measurable fun p : (Site l → ℝ) × Matrix (Site l)
    (Site l) ℂ =>
    smoothTraceLeg_wt (fun x => √(p.1 x)) p.2 := by
  refine measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun z => ?_
  simp only [smoothTraceLeg_wt, of_apply]
  have h1 : ∀ y : Site l, Measurable fun p : (Site l → ℝ) × Matrix (Site l) (Site l) ℂ =>
      ((√(p.1 y) : ℝ) : ℂ) := fun y =>
    Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp
      ((measurable_pi_apply y).comp measurable_fst))
  exact ((h1 x).mul (measurable_snd.eval_matrix)).mul (h1 z)

/-- The root field and the resolvent at a random state are measurable. -/
private theorem trace_state_measurable {Ω : Type*} [MeasurableSpace Ω] {E γ : ℝ} (hγ : 0 < γ)
    {θ : Ω → {H : Matrix (Site l) (Site l) ℂ // RealSym H}} (hθ : Measurable θ)
    {p : Ω → (Site l → ℝ) × ℝ} (hp : Measurable p) :
    Measurable (fun ω => rootField' (θ ω).val E γ (p ω)) ∧
      Measurable fun ω => stateG' (θ ω).val E γ (p ω) := by
  obtain ⟨-, hν, hG⟩ := rootField_smooth' (l := l) E γ hγ
  have h := hθ.prodMk hp
  have h1 := hν.comp h
  have h2 := hG.comp h
  constructor
  · simpa only [Function.comp_def] using h1
  · simpa only [Function.comp_def] using h2

/-- The good events and the weighted resolvents are measurable for the past of their node. -/
private theorem trace_leg_measurable {r : Run l n Ωs} {gp : GuardPar} {aH Ng N0 AF D : ℝ}
    (hR : RunHyps r gp aH Ng N0 AF D) {w : GridSpace (Site l) n Ωs → Site l → ℝ}
    (hw : Measurable[gridPast r.k₀] w) (ā : ℝ) (j : ℕ) :
    MeasurableSet[gridPast (r.k₀ + j)] (smoothTraceLeg_good r w ā j) ∧
    Measurable[gridPast (r.k₀ + j)] (smoothTraceLeg_mat r w j) := by
  obtain ⟨hZ, hA, -, -⟩ := run_adapted gp aH D l n Ωs r Ng N0 AF (fun _ _ => 0) j hR
    measurable_const
  have hγ : 0 < r.γ := hR.2.2.2.2.1.1
  have hB := hR.2.1
  have hle := gridPast_mono (ι := Site l) (n := n) (Ωs := Ωs) (Nat.le_add_right r.k₀ j)
  have hw' : Measurable[gridPast (r.k₀ + j)] w := hw.mono hle le_rfl
  have hθ : Measurable[gridPast (r.k₀ + j)] fun ω =>
      (⟨r.H0 ω, hB.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
    (hB.1.mono hle le_rfl).subtype_mk
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
  obtain ⟨hν', hG'⟩ := trace_state_measurable (E := r.E) hγ hθ (hZ.prodMk measurable_const)
  refine ⟨?_, ?_⟩
  swap
  · have h1 := trace_wt_measurable.comp (hw'.prodMk hG')
    simp only [Function.comp_def] at h1
    have e : smoothTraceLeg_mat r w j = fun ω => smoothTraceLeg_wt (fun x => √(w ω x))
      (stateG' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)) := rfl
    rw [e]
    exact h1
  have e : smoothTraceLeg_good r w ā j =
      {ω | (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)} ∩
      ({ω | ∑ x, w ω x * (r.dat ω j).y x ≤ ā} ∩ {ω | ∀ x, w ω x ≤ ((l : ℝ) ^ 2) ^ 2}) := rfl
  rw [e]
  refine hA.inter (MeasurableSet.inter ?_ ?_)
  · refine measurableSet_le (Finset.measurable_sum _ fun x _ => ?_) measurable_const
    exact ((measurable_pi_apply x).comp hw').mul
      (Complex.measurable_im.comp ((measurable_pi_apply x).comp hν'))
  · have : {ω | ∀ x, w ω x ≤ ((l : ℝ) ^ 2) ^ 2} = ⋂ x, {ω | w ω x ≤ ((l : ℝ) ^ 2) ^ 2} := by
      ext ω
      simp
    rw [this]
    exact MeasurableSet.iInter fun x =>
      measurableSet_le ((measurable_pi_apply x).comp hw') measurable_const

/-- The growth rate of the exponential moment along a leg. -/
def smoothTraceLeg_rate (CV q J γ ā t : ℝ) : ℝ :=
  t * (CV * J * √γ * ā) + 16 * (t ^ 2 + t) * (γ * J * ā ^ 2 / (1 - q) ^ 2) + 1

set_option maxHeartbeats 400000 in
-- The hypotheses of the one-step lemma are matched at long expressions of the run state.
/-- One node of a leg: the conditional exponential moment on the good event. -/
private theorem trace_leg_step (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (aH : ℝ) :
    ∃ CV : ℝ, 0 < CV ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (r : Run l n Ωs) (Ng D : ℝ) (f : Matrix (Site l) (Site l) ℂ → ℝ)
      (w : GridSpace (Site l) n Ωs → Site l → ℝ) (ā t : ℝ) (j : ℕ),
      RunHyps r gp aH Ng N0 AF D → smoothTraceLeg_StepF f → (∀ ω x, 0 ≤ w ω x) →
      0 ≤ t → t ≤ (l : ℝ) ^ 2 → r.k₀ + j < n → ∀ ω ∈ smoothTraceLeg_good r w ā j,
      ∫⁻ z, ENNReal.ofReal (Real.exp (t * (f (smoothTraceLeg_wt (fun x => √(w ω x))
          (stateG' (r.H0 ω) r.E r.γ ((r.st ω j).2 +
            smoothTraceLeg_move (r.g.stepVarN r.γ (r.k₀ + j)) r.x z, r.t (j + 1)))) -
          f (smoothTraceLeg_mat r w j ω)))) ∂stdGauss (Site l) ≤
        ENNReal.ofReal (Real.exp (smoothTraceLeg_rate CV gp.q gp.J r.γ ā t *
          (r.t (j + 1) - r.t j))) := by
  have hq : 0 ≤ gp.q ∧ gp.q < 1 := ⟨hgp.1.le, hgp.2.1⟩
  obtain ⟨CV, hCV, hsup⟩ := resp_supNorm gp.q gp.KV gp.K40 hq
  obtain ⟨c, hc, a₀, a, C, ha, hC1, hcap⟩ := trace_caps gp.q hq aH
  refine ⟨CV, hCV, max a₀ 0 + a + 8, fun AF hAF => ⟨max (max 2 (1 / c)) C, ?_⟩⟩
  intro l _ n Ωs _ r Ng D f w ā t j hRH hf hw0 ht0 htV hk ω hω
  obtain ⟨hgpr, hB, hz, hBase, hGS, hE, hgn⟩ := hRH
  obtain ⟨hγ0, hγ1, hγV, hN0, hVNg, hmesh, hx1, htrunc, hxNg⟩ := hGS
  have hb0 : 0 ≤ max a₀ 0 := le_max_right _ _
  have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    nlinarith
  have hNg2 : 2 ≤ Ng := ((le_max_left 2 _).trans (le_max_left _ _)).trans hN0
  have hcN : 1 / c ≤ Ng := ((le_max_right 2 _).trans (le_max_left _ _)).trans hN0
  have hCN : C ≤ Ng := (le_max_right _ _).trans hN0
  have hNg1 : 1 ≤ Ng := by linarith
  have hn1 : 1 ≤ n := by omega
  have hs0 : 0 ≤ r.t j := chain_time_nonneg _ _
  have hsV : r.t j ≤ 1 + Real.log ((l : ℝ) ^ 2) := (i9_time_le_end r.g _).trans hgn
  obtain ⟨hlt, hstepM⟩ := i9_step r.g hk
  obtain ⟨dt, hdt⟩ : ∃ dt, dt = r.t (j + 1) - r.t j := ⟨_, rfl⟩
  have hdt' : dt = gridTime r.g (r.k₀ + j + 1) - gridTime r.g (r.k₀ + j) := hdt
  have hΔ0 : 0 ≤ dt := by rw [hdt']; linarith
  have hΔM : dt ≤ Ng ^ (-(2 * AF + 36)) := by rw [hdt']; exact hstepM.trans hmesh
  have hΔ1 : dt ≤ 1 := hΔM.trans (Real.rpow_le_one_of_one_le_of_nonpos hNg1 (by linarith))
  have hvstep : r.g.stepVarN r.γ (r.k₀ + j) = remVar r.γ (r.t j) * (1 - Real.exp (-dt)) := by
    rw [trace_stepVar r.g r.γ hk, hdt']
    unfold remVar Run.t
    rw [show -gridTime r.g (r.k₀ + j + 1) = -gridTime r.g (r.k₀ + j) +
      -(gridTime r.g (r.k₀ + j + 1) - gridTime r.g (r.k₀ + j)) by ring, Real.exp_add]
    ring
  have hβ0 : 0 < remVar r.γ (r.t j) := mul_pos hγ0 (Real.exp_pos _)
  have hβγ : remVar r.γ (r.t j) ≤ r.γ := by
    unfold remVar
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hs0)
    nlinarith
  have he1 : 0 ≤ 1 - Real.exp (-dt) := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hΔ0)
    linarith
  have he2 : 1 - Real.exp (-dt) ≤ dt := by linarith [Real.add_one_le_exp (-dt)]
  have hv0 : 0 ≤ r.g.stepVarN r.γ (r.k₀ + j) := by rw [hvstep]; exact mul_nonneg hβ0.le he1
  have hvβ : r.g.stepVarN r.γ (r.k₀ + j) ≤ remVar r.γ (r.t j) * dt := by
    rw [hvstep]
    exact mul_le_mul_of_nonneg_left he2 hβ0.le
  have hvΔ : r.g.stepVarN r.γ (r.k₀ + j) ≤ dt := hvβ.trans (by nlinarith)
  have hβv : |r.g.stepVarN r.γ (r.k₀ + j) - remVar r.γ (r.t j) * dt| ≤ r.γ * dt ^ 2 := by
    rw [hvstep]
    have h := Real.abs_exp_sub_one_sub_id_le (x := -dt)
      (by rw [abs_neg, abs_of_nonneg hΔ0]; exact hΔ1)
    have e : remVar r.γ (r.t j) * (1 - Real.exp (-dt)) - remVar r.γ (r.t j) * dt =
        -(remVar r.γ (r.t j) * (Real.exp (-dt) - 1 - -dt)) := by ring
    rw [e, abs_neg, abs_mul, abs_of_pos hβ0]
    calc remVar r.γ (r.t j) * |Real.exp (-dt) - 1 - -dt| ≤ remVar r.γ (r.t j) * (-dt) ^ 2 :=
          mul_le_mul_of_nonneg_left h hβ0.le
      _ ≤ r.γ * dt ^ 2 := by rw [neg_sq]; exact mul_le_mul_of_nonneg_right hβγ (sq_nonneg _)
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
    simp [Site, ZMod.card, Fintype.card_prod, sq]
  have hcard1 : 1 ≤ Fintype.card (Site l) := Fintype.card_pos
  have hgT := trace_gT hn1 hcard1 (by rw [hcard]; exact hVNg) hx1 hxNg htrunc
  rw [hcard] at hgT
  obtain ⟨hΔr, hvr⟩ := trace_ball (a₀ := a₀) hNg1 hl1 hVNg hc hcN (by linarith)
    hΔ0 hΔM hv0 hvΔ (by linarith) hxNg
  obtain ⟨hs1, hs2, hs3⟩ := trace_sizes hNg2 hl1 hVNg ha hC1 hCN (by linarith) rfl ht0 htV
    hΔ0 hΔM hv0 hvΔ hβv hγ1 hx1 hxNg hgT
  -- the state
  obtain ⟨⟨-, hgd⟩, hā, hwV⟩ := hω
  have hg : (r.st ω j).2 ∈ respGuardSet' (r.H0 ω) r.E r.γ gp.q gp.J gp.Ac gp.KV gp.K40
      ((l : ℝ) ^ 2) 40 r.g (r.k₀ + j) := by
    rw [← hgpr]
    exact hgd
  have hg8 := i9_guard_order _ _ _ _ _ _ _ _ _ hγ0 _ _ hg
  have hcp : CappedPt (r.H0 ω) r.E r.γ gp.q ((l : ℝ) ^ 2) ((r.st ω j).2) (r.t j) :=
    ⟨hg.1, hg.2.1.1, hg.2.2⟩
  obtain ⟨hC3, hJc⟩ := hcap l (r.H0 ω) r.E r.γ ((l : ℝ) ^ 2) (r.t j) ((r.st ω j).2)
    (hBase ω) hE hγ0 hγ1 hl1 hγV le_rfl hs0 hsV hcp
  obtain ⟨hm, hβ, hν, hG, -⟩ := dynGenR_state (r.H0 ω) r.E r.γ ((r.st ω j).2) (r.t j)
    (hB.2 ω) hγ0 hg.1
  obtain ⟨hHh, hHr⟩ := dynGenR_ham (r.H0 ω) (hB.2 ω) ((r.st ω j).2)
  obtain ⟨-, t₁, t₂, ht₂, ht12, hvt, hVt⟩ := hsup l _ r.E gp.J gp.Ac
    (stateData' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)) hHh hHr hβ hm hgp.2.2.1 hν hG hg8.2.1
  have ht₁ : 0 ≤ t₁ := (norm_nonneg _).trans (hvt 0)
  have ht₂' : t₂ ≤ CV * gp.J * √r.γ := by
    have e : CV * gp.J / √(1 / r.γ) = CV * gp.J * √r.γ := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, div_div_eq_mul_div, div_one]
    have h : t₁ + t₂ ≤ CV * gp.J / √(1 / r.γ) := ht12
    rw [e] at h
    linarith
  have hsq : ∀ x, √(w ω x) ^ 2 = w ω x := fun x => Real.sq_sqrt (hw0 ω x)
  have hσ : ∀ x z, |√(w ω x) * √(w ω z)| ≤ ((l : ℝ) ^ 2) ^ 2 := fun x z => by
    rw [abs_of_nonneg (by positivity), ← Real.sqrt_mul (hw0 ω x)]
    refine (Real.sqrt_le_sqrt (mul_le_mul (hwV x) (hwV z) (hw0 ω z) (by positivity))).trans ?_
    rw [Real.sqrt_mul_self (by positivity)]
  have hGm : Measurable fun p => stateG' (r.H0 ω) r.E r.γ p :=
    (trace_state_measurable (E := r.E) hγ0 (measurable_const (a := (⟨r.H0 ω, hB.2 ω⟩ :
        {H : Matrix (Site l) (Site l) ℂ // RealSym H}))) measurable_id).2
  have hstep := trace_step (s := r.t j) (hB.2 ω) hγ0 hg.1 hq hg.2.1.1 hC3 hg.2.1.2.1
    (by linarith [hgp.2.2.1]) ht₂ hVt hGm hf (fun x => √(w ω x)) hcard.symm hσ
    (fun M hM => hJc M _ hM)
    (by positivity) hΔ0 hΔ1 hv0 hvΔ hvβ hx1 hΔr hvr ht0 hs1 hs2 hs3
  have ht1 : r.t j + dt = r.t (j + 1) := by rw [hdt]; ring
  rw [ht1] at hstep
  refine hstep.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  simp only [hsq]
  have hA0 : 0 ≤ ∑ x, w ω x * (stateData' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)).y x :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hw0 ω x) (hν.2.2 x).le
  have hā' : ∑ x, w ω x * (stateData' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)).y x ≤ ā := hā
  have h1q : 0 < (1 - gp.q) ^ 2 := by have := sub_pos.2 hq.2; positivity
  have hJ1 := hgp.2.2.1
  rw [← hdt, mul_comm _ dt]
  refine mul_le_mul_of_nonneg_left ?_ hΔ0
  unfold smoothTraceLeg_rate
  gcongr

/-- The tail bound along a leg: the probability that the nodes before `L` are good and
`f_L - f_0 ≥ lam` is at most the exponential of `-t·lam` plus the rate times the elapsed clock. -/
theorem smoothTraceLeg_bound (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (aH : ℝ) :
    ∃ CV : ℝ, 0 < CV ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (r : Run l n Ωs) (Ng D : ℝ) (f : Matrix (Site l) (Site l) ℂ → ℝ)
      (w : GridSpace (Site l) n Ωs → Site l → ℝ) (ā t lam : ℝ) (L : ℕ),
      RunHyps r gp aH Ng N0 AF D → smoothTraceLeg_StepF f → Measurable f →
      Measurable[gridPast r.k₀] w → (∀ ω x, 0 ≤ w ω x) →
      0 ≤ t → t ≤ (l : ℝ) ^ 2 → r.k₀ + L ≤ n →
      gridMeasure P {ω | (∀ i < L, ω ∈ smoothTraceLeg_good r w ā i) ∧
        lam ≤ f (smoothTraceLeg_mat r w L ω) - f (smoothTraceLeg_mat r w 0 ω)} ≤
        ENNReal.ofReal (Real.exp (-(t * lam) +
          smoothTraceLeg_rate CV gp.q gp.J r.γ ā t * (r.t L - r.t 0))) := by
  obtain ⟨CV, hCV, AF0, H⟩ := trace_leg_step gp hgp aH
  refine ⟨CV, hCV, AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, H⟩ := H AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ r Ng D f w ā t lam L hRH hf hfm hw hw0 ht0 htV hL
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hγ0 : 0 < r.γ := hRH.2.2.2.2.1.1
  have hB := hRH.2.1
  set κ := smoothTraceLeg_rate CV gp.q gp.J r.γ ā t with hκ
  set G : ℕ → Set (GridSpace (Site l) n Ωs) := fun j =>
    {ω | ∀ i < j, ω ∈ smoothTraceLeg_good r w ā i} with hGdef
  set F : ℕ → GridSpace (Site l) n Ωs → ℝ := fun j ω => f (smoothTraceLeg_mat r w j ω) with hFdef
  have hGm : ∀ j, MeasurableSet[gridPast (r.k₀ + j)] (G (j + 1)) := fun j => by
    have e : G (j + 1) = ⋂ i, ⋂ (_ : i < j + 1), smoothTraceLeg_good r w ā i := by
      ext ω
      simp [hGdef]
    rw [e]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => ?_
    exact gridPast_mono (Nat.add_le_add_left (Nat.lt_succ_iff.1 hi) _) _
      (trace_leg_measurable hRH hw ā i).1
  have hFm : ∀ i j, i ≤ j → Measurable[gridPast (r.k₀ + j)] (F i) := fun i j hij =>
    hfm.comp ((trace_leg_measurable hRH hw ā i).2.mono
      (gridPast_mono (Nat.add_le_add_left hij _)) le_rfl)
  set I : ℕ → ENNReal := fun j => ∫⁻ ω, (G j).indicator (fun _ => 1) ω *
    ENNReal.ofReal (Real.exp (t * (F j ω - F 0 ω))) ∂gridMeasure P with hI
  have hstep : ∀ j, r.k₀ + j < n →
      I (j + 1) ≤ ENNReal.ofReal (Real.exp (κ * (r.t (j + 1) - r.t j))) * I j := by
    intro j hk
    -- the frozen integrand
    set Y : GridSpace (Site l) n Ωs → {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
        (Site l → ℝ) × (Site l → ℝ) × ENNReal × ℝ := fun ω =>
      (⟨r.H0 ω, hB.2 ω⟩, w ω, (r.st ω j).2, (G (j + 1)).indicator (fun _ => 1) ω, F 0 ω) with hY
    set v := r.g.stepVarN r.γ (r.k₀ + j) with hv
    set Ψ : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
        (Site l → ℝ) × (Site l → ℝ) × ENNReal × ℝ → (Site l → ℝ) → ENNReal := fun p z =>
      p.2.2.2.1 * ENNReal.ofReal (Real.exp (t * (f (smoothTraceLeg_wt (fun x => √(p.2.1 x))
        (stateG' p.1.val r.E r.γ (p.2.2.1 + smoothTraceLeg_move v r.x z, r.t (j + 1)))) -
          p.2.2.2.2))) with hΨ
    have hYm : Measurable[gridPast (r.k₀ + j)] Y := by
      have hle := gridPast_mono (ι := Site l) (n := n) (Ωs := Ωs) (Nat.le_add_right r.k₀ j)
      have hZ := (run_adapted gp aH D l n Ωs r Ng N0 AF (fun _ _ => 0) j hRH measurable_const).1
      have h0 := hFm 0 j (Nat.zero_le _)
      have h1 := hGm j
      have hθ : Measurable[gridPast (r.k₀ + j)] fun ω =>
          (⟨r.H0 ω, hB.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
        (hB.1.mono hle le_rfl).subtype_mk
      have hw' : Measurable[gridPast (r.k₀ + j)] w := hw.mono hle le_rfl
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
      exact hθ.prodMk (hw'.prodMk (hZ.prodMk ((measurable_const.indicator h1).prodMk h0)))
    have hΨm : Measurable (Function.uncurry Ψ) := by
      have h1 : Measurable fun q : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
          (Site l → ℝ) × (Site l → ℝ) × ENNReal × ℝ) × (Site l → ℝ) =>
          stateG' q.1.1.val r.E r.γ (q.1.2.2.1 + smoothTraceLeg_move v r.x q.2, r.t (j + 1)) := by
        refine (trace_state_measurable (E := r.E) hγ0 measurable_fst.fst
          (Measurable.prodMk ?_ measurable_const)).2
        exact measurable_fst.snd.snd.fst.add ((trace_move_measurable v r.x).comp measurable_snd)
      have h2 := hfm.comp (trace_wt_measurable.comp (measurable_fst.snd.fst.prodMk h1))
      exact (measurable_fst.snd.snd.snd.fst).mul (ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (measurable_const.mul
          (h2.sub measurable_fst.snd.snd.snd.snd))))
    have e1 : I (j + 1) = ∫⁻ ω, Ψ (Y ω) (ω.2.1 ⟨r.k₀ + j, hk⟩) ∂gridMeasure P := by
      refine lintegral_congr fun ω => ?_
      simp only [hΨ, hY]
      by_cases hω : ω ∈ G (j + 1)
      · have hgj := (hω j (Nat.lt_succ_self j)).1
        rw [← trace_st_succ r ω j hk hgj.1 hgj.2]
        rfl
      · rw [Set.indicator_of_notMem hω, zero_mul, zero_mul]
    rw [e1, trace_lfreeze P ⟨r.k₀ + j, hk⟩ Y hYm Ψ hΨm,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω => ?_
    simp only [hΨ, hY]
    by_cases hω : ω ∈ G (j + 1)
    swap
    · simp [Set.indicator_of_notMem hω]
    have hωj : ω ∈ G j := fun i hi => hω i (Nat.lt_succ_of_lt hi)
    simp only [Set.indicator_of_mem hω, Set.indicator_of_mem hωj, one_mul]
    have h := H l n Ωs r Ng D f w ā t j hRH hf hw0 ht0 htV hk ω (hω j (Nat.lt_succ_self j))
    have e2 : ∀ z, ENNReal.ofReal (Real.exp (t * (f (smoothTraceLeg_wt (fun x => √(w ω x))
        (stateG' (r.H0 ω) r.E r.γ ((r.st ω j).2 + smoothTraceLeg_move v r.x z, r.t (j + 1)))) -
          F 0 ω))) = ENNReal.ofReal (Real.exp (t * (F j ω - F 0 ω))) *
        ENNReal.ofReal (Real.exp (t * (f (smoothTraceLeg_wt (fun x => √(w ω x))
          (stateG' (r.H0 ω) r.E r.γ ((r.st ω j).2 + smoothTraceLeg_move v r.x z, r.t (j + 1)))) -
            f (smoothTraceLeg_mat r w j ω)))) := fun z => by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      simp only [hFdef]
      ring
    simp only [e2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm]
    exact mul_le_mul_left h _
  have hind : ∀ j, r.k₀ + j ≤ n → I j ≤ ENNReal.ofReal (Real.exp (κ * (r.t j - r.t 0))) := by
    intro j
    induction j with
    | zero =>
      intro _
      have : I 0 ≤ ∫⁻ _, 1 ∂gridMeasure (ι := Site l) P := by
        refine lintegral_mono fun ω => ?_
        simp only [sub_self, mul_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one]
        exact Set.indicator_le_self' (fun _ _ => zero_le) _
      simpa using this
    | succ j ih =>
      intro hj
      refine (hstep j (by omega)).trans ?_
      refine (mul_le_mul_right (ih (by omega)) _).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
  -- Markov's inequality
  have hIL := hind L hL
  have hmeas : Measurable fun ω => (G L).indicator (fun _ => (1 : ENNReal)) ω *
      ENNReal.ofReal (Real.exp (t * (F L ω - F 0 ω))) := by
    have hG' : MeasurableSet (G L) := by
      cases L with
      | zero =>
        have : G 0 = Set.univ := by
          ext ω
          simp [hGdef]
        rw [this]
        exact MeasurableSet.univ
      | succ j => exact gridPast_le _ _ (hGm j)
    have h1 := (hFm L L le_rfl).mono (gridPast_le _) le_rfl
    have h2 := (hFm 0 L (Nat.zero_le _)).mono (gridPast_le _) le_rfl
    exact (measurable_const.indicator hG').mul (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul (h1.sub h2))))
  have hMk := mul_meas_ge_le_lintegral (μ := gridMeasure P) hmeas
    (ENNReal.ofReal (Real.exp (t * lam)))
  have hsub : gridMeasure P {ω | (∀ i < L, ω ∈ smoothTraceLeg_good r w ā i) ∧
      lam ≤ f (smoothTraceLeg_mat r w L ω) - f (smoothTraceLeg_mat r w 0 ω)} ≤
      gridMeasure P {ω | ENNReal.ofReal (Real.exp (t * lam)) ≤
        (G L).indicator (fun _ => (1 : ENNReal)) ω *
          ENNReal.ofReal (Real.exp (t * (F L ω - F 0 ω)))} := by
    refine measure_mono fun ω hω => ?_
    have h1 : ω ∈ G L := hω.1
    simp only [Set.mem_ofPred_eq, Set.indicator_of_mem h1, one_mul]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω.2 ht0))
  have hc : ENNReal.ofReal (Real.exp (-(t * lam))) * ENNReal.ofReal (Real.exp (t * lam)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp
  calc _ ≤ _ := hsub
    _ = ENNReal.ofReal (Real.exp (-(t * lam))) * (ENNReal.ofReal (Real.exp (t * lam)) * _) := by
        rw [← mul_assoc, hc, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-(t * lam))) *
        ENNReal.ofReal (Real.exp (κ * (r.t L - r.t 0))) :=
        mul_le_mul_right (hMk.trans hIL) _
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]

end Leg

end Anderson2D.Growth
