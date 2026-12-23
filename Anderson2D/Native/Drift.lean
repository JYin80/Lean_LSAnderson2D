module

public import Anderson2D.Native.TwoCopy
public import Anderson2D.Native.Budget
public import Anderson2D.Native.Contact
public import Anderson2D.Native.Interval1
public import Anderson2D.Native.Interval2Reg
public import Anderson2D.Native.History
public import Anderson2D.Native.Shift
public import Anderson2D.Native.Rows
public import Anderson2D.Native.RootAnalytic
public import Anderson2D.Flow.SourceGen
public import Anderson2D.Flow.GridStep
public import Anderson2D.Grid.Trunc
public import Anderson2D.Host.Spatial

/-!
# The drift bounds of the regularized state

(40.10) [ct:drift] with the covariance, `u` and `𝒮` bounds at a state where the regularized
tests hold, and the Hölder pairing (40.15) [ct:pair].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Native

variable {L : ℕ} [NeZero L]

/-! ### Bounds on counting vectors -/

/-- The triangle inequality for the counting `ℓ²` norm. -/
private lemma drift_l2_add (x z : Site L → ℂ) :
    Real.sqrt (∑ a, ‖(x + z) a‖ ^ 2) ≤
      Real.sqrt (∑ a, ‖x a‖ ^ 2) + Real.sqrt (∑ a, ‖z a‖ ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 x : EuclideanSpace ℂ (Site L)) (WithLp.toLp 2 z)
  rw [← WithLp.toLp_add, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    EuclideanSpace.norm_eq] at h
  simpa using h

/-- An operator bound `‖A‖ ≤ t` in the square-root form. -/
private lemma drift_op_sqrt {A : Matrix (Site L) (Site L) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hA : OpNormLe A t) (x : Site L → ℂ) :
    Real.sqrt (∑ a, ‖(A *ᵥ x) a‖ ^ 2) ≤ t * Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  calc Real.sqrt (∑ a, ‖(A *ᵥ x) a‖ ^ 2) ≤ Real.sqrt (t ^ 2 * ∑ a, ‖x a‖ ^ 2) :=
        Real.sqrt_le_sqrt (hA x)
    _ = t * Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

/-- If `y = r + Ay` and `‖A‖ ≤ t < 1`, then `‖y‖² ≤ (1 − t)⁻²‖r‖²`. -/
private lemma drift_solve {A : Matrix (Site L) (Site L) ℂ} {t : ℝ} (ht : 0 ≤ t ∧ t < 1)
    (hA : OpNormLe A t) {y r : Site L → ℂ} (hy : y = r + A *ᵥ y) :
    ∑ a, ‖y a‖ ^ 2 ≤ (1 - t)⁻¹ ^ 2 * ∑ a, ‖r a‖ ^ 2 := by
  have h1 : Real.sqrt (∑ a, ‖y a‖ ^ 2) ≤
      Real.sqrt (∑ a, ‖r a‖ ^ 2) + t * Real.sqrt (∑ a, ‖y a‖ ^ 2) := by
    calc Real.sqrt (∑ a, ‖y a‖ ^ 2) = Real.sqrt (∑ a, ‖(r + A *ᵥ y) a‖ ^ 2) := by rw [← hy]
      _ ≤ _ := drift_l2_add _ _
      _ ≤ _ := add_le_add_right (drift_op_sqrt ht.1 hA y) _
  have h1t : 0 < 1 - t := by linarith
  have h2 : Real.sqrt (∑ a, ‖y a‖ ^ 2) ≤ (1 - t)⁻¹ * Real.sqrt (∑ a, ‖r a‖ ^ 2) := by
    rw [inv_mul_eq_div, le_div_iff₀ h1t]
    linarith
  have hY := Real.sq_sqrt (Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => sq_nonneg ‖y a‖)
  have hR := Real.sq_sqrt (Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => sq_nonneg ‖r a‖)
  rw [← hY, ← hR, ← mul_pow]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2

/-- `‖A + B‖ ≤ s + t` from `‖A‖ ≤ s` and `‖B‖ ≤ t`. -/
private lemma drift_op_add {A B : Matrix (Site L) (Site L) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hA : OpNormLe A s) (hB : OpNormLe B t) : OpNormLe (A + B) (s + t) := by
  intro x
  have h := drift_l2_add (A *ᵥ x) (B *ᵥ x)
  rw [← add_mulVec] at h
  have h2 : Real.sqrt (∑ a, ‖((A + B) *ᵥ x) a‖ ^ 2) ≤ (s + t) * Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
    have := drift_op_sqrt hs hA x
    have := drift_op_sqrt ht hB x
    nlinarith
  have hY := Real.sq_sqrt (Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) =>
    sq_nonneg ‖((A + B) *ᵥ x) a‖)
  have hR := Real.sq_sqrt (Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => sq_nonneg ‖x a‖)
  rw [← hY, ← hR, ← mul_pow]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2

/-- A diagonal matrix with entries of modulus `≤ t` has norm `≤ t`. -/
private lemma drift_op_diag {v : Site L → ℂ} {t : ℝ} (hv : ∀ a, ‖v a‖ ≤ t) :
    OpNormLe (diagonal v) t := by
  intro x
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mulVec_diagonal, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hv a) 2) (sq_nonneg _)

/-- The Schur test: if `|K_ab| ≤ p_a p_b M_ab` with `M` symmetric and `∑_b p_b² M_ab ≤ λ`,
then `‖K‖ ≤ λ`. -/
private lemma drift_schur (K : Matrix (Site L) (Site L) ℂ) (p : Site L → ℝ)
    (M : Site L → Site L → ℝ) (lam : ℝ) (hp : ∀ a, 0 ≤ p a) (hM : ∀ a b, 0 ≤ M a b)
    (hMs : ∀ a b, M a b = M b a) (hK : ∀ a b, ‖K a b‖ ≤ p a * p b * M a b)
    (hrow : ∀ a, ∑ b, p b ^ 2 * M a b ≤ lam) : OpNormLe K lam := by
  intro x
  have hlam : 0 ≤ lam := by
    obtain ⟨a⟩ := (inferInstance : Nonempty (Site L))
    exact (Finset.sum_nonneg fun b _ => mul_nonneg (sq_nonneg _) (hM a b)).trans (hrow a)
  have hpt : ∀ a, ‖(K *ᵥ x) a‖ ^ 2 ≤ p a ^ 2 * (lam * ∑ b, M a b * ‖x b‖ ^ 2) := by
    intro a
    have h1 : ‖(K *ᵥ x) a‖ ≤ p a * ∑ b, (p b * Real.sqrt (M a b)) *
        (Real.sqrt (M a b) * ‖x b‖) := by
      rw [mulVec, dotProduct]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [norm_mul]
      have hs : Real.sqrt (M a b) * Real.sqrt (M a b) = M a b := Real.mul_self_sqrt (hM a b)
      calc ‖K a b‖ * ‖x b‖ ≤ p a * p b * M a b * ‖x b‖ :=
            mul_le_mul_of_nonneg_right (hK a b) (norm_nonneg _)
        _ = p a * p b * (Real.sqrt (M a b) * Real.sqrt (M a b)) * ‖x b‖ := by rw [hs]
        _ = p a * ((p b * Real.sqrt (M a b)) * (Real.sqrt (M a b) * ‖x b‖)) := by ring
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun b => p b * Real.sqrt (M a b)) (fun b => Real.sqrt (M a b) * ‖x b‖)
    have e1 : ∀ b, (p b * Real.sqrt (M a b)) ^ 2 = p b ^ 2 * M a b := fun b => by
      rw [mul_pow, Real.sq_sqrt (hM a b)]
    have e2 : ∀ b, (Real.sqrt (M a b) * ‖x b‖) ^ 2 = M a b * ‖x b‖ ^ 2 := fun b => by
      rw [mul_pow, Real.sq_sqrt (hM a b)]
    simp only [e1, e2] at h2
    have h3 : 0 ≤ ∑ b, (p b * Real.sqrt (M a b)) * (Real.sqrt (M a b) * ‖x b‖) :=
      Finset.sum_nonneg fun b _ => mul_nonneg (mul_nonneg (hp b) (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    have h4 : 0 ≤ ∑ b, M a b * ‖x b‖ ^ 2 :=
      Finset.sum_nonneg fun b _ => mul_nonneg (hM a b) (sq_nonneg _)
    calc ‖(K *ᵥ x) a‖ ^ 2 ≤ (p a * ∑ b, (p b * Real.sqrt (M a b)) *
          (Real.sqrt (M a b) * ‖x b‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = p a ^ 2 * (∑ b, (p b * Real.sqrt (M a b)) * (Real.sqrt (M a b) * ‖x b‖)) ^ 2 := by
          ring
      _ ≤ p a ^ 2 * ((∑ b, p b ^ 2 * M a b) * ∑ b, M a b * ‖x b‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ ≤ p a ^ 2 * (lam * ∑ b, M a b * ‖x b‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hrow a) h4) (sq_nonneg _)
  calc ∑ a, ‖(K *ᵥ x) a‖ ^ 2 ≤ ∑ a, p a ^ 2 * (lam * ∑ b, M a b * ‖x b‖ ^ 2) :=
        Finset.sum_le_sum fun a _ => hpt a
    _ = lam * ∑ b, ‖x b‖ ^ 2 * ∑ a, p a ^ 2 * M b a := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        rw [hMs b a]
        ring
    _ ≤ lam * ∑ b, ‖x b‖ ^ 2 * lam := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) hlam
        exact mul_le_mul_of_nonneg_left (hrow b) (sq_nonneg _)
    _ = lam ^ 2 * ∑ b, ‖x b‖ ^ 2 := by
        rw [← Finset.sum_mul, sq]
        ring

/-- If `‖A‖ ≤ t < 1`, then `1 − A` is invertible. -/
private lemma drift_det {A : Matrix (Site L) (Site L) ℂ} {t : ℝ} (ht : 0 ≤ t ∧ t < 1)
    (hA : OpNormLe A t) : IsUnit (1 - A).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at hv
  have h1 := hA v
  rw [← hv] at h1
  have hnn : ∀ b ∈ Finset.univ, 0 ≤ ‖v b‖ ^ 2 := fun b _ => sq_nonneg _
  have hS : ∑ a, ‖v a‖ ^ 2 ≤ 0 := by
    have hq2 : t ^ 2 < 1 := pow_lt_one₀ ht.1 ht.2 two_ne_zero
    by_contra hc
    push Not at hc
    have := mul_lt_of_lt_one_left hc hq2
    linarith
  apply hv0
  funext a
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
    (le_antisymm hS (Finset.sum_nonneg hnn)) a (Finset.mem_univ a)
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp this)

/-- With `‖A‖ ≤ t < 1`, the inverse of `1 − A` has `‖(1 − A)⁻¹r‖² ≤ (1 − t)⁻²‖r‖²`. -/
private lemma drift_inv_bound {A : Matrix (Site L) (Site L) ℂ} {t : ℝ} (ht : 0 ≤ t ∧ t < 1)
    (hA : OpNormLe A t) (r : Site L → ℂ) :
    ∑ a, ‖((1 - A)⁻¹ *ᵥ r) a‖ ^ 2 ≤ (1 - t)⁻¹ ^ 2 * ∑ a, ‖r a‖ ^ 2 := by
  refine drift_solve ht hA ?_
  have h := mul_nonsing_inv (1 - A) (drift_det ht hA)
  have e : (1 - A) *ᵥ ((1 - A)⁻¹ *ᵥ r) = r := by rw [mulVec_mulVec, h, one_mulVec]
  rw [sub_mulVec, one_mulVec] at e
  exact sub_eq_iff_eq_add.mp e



/-! ### The objects of (5.12) through the symmetric matrix `Q` -/

section State

variable (d : RespData L)

/-- `|C_ab|² = β² y_a y_b |G_ab|²`. -/
private lemma drift_normC_sq (hy : ∀ a, 0 < d.y a) (a b : Site L) :
    ‖d.C a b‖ ^ 2 = d.β ^ 2 * d.y a * d.y b * ‖d.G a b‖ ^ 2 := by
  simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, Real.sq_sqrt (hy a).le, Real.sq_sqrt (hy b).le]
  ring

/-- `|Q_ab| = β|G_ab|²`. -/
private lemma drift_normQ (hβ : 0 ≤ d.β) (a b : Site L) :
    ‖analyticQ d.G d.β a b‖ = d.β * ‖d.G a b‖ ^ 2 := by
  simp only [analyticQ, of_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hβ]

/-- `𝔪c_a = βy_a²`. -/
private lemma drift_mass_m (hm : 0 < d.m) (a : Site L) : d.m * d.mass a = d.β * d.y a ^ 2 := by
  simp only [RespData.mass, RespData.h]
  field_simp

/-- `c_b D_ab = |Q_ab| y_b/y_a`. -/
private lemma drift_massD (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a) (a b : Site L) :
    d.mass b * d.D a b = ‖analyticQ d.G d.β a b‖ * d.y b / d.y a := by
  rw [drift_normQ d hβ.le, RespData.D, drift_normC_sq d hy]
  simp only [RespData.mass, RespData.h]
  have := hy a
  have := hy b
  field_simp

/-- `c_b D_ab² = |Q_ab|²/(h y_a²)`. -/
private lemma drift_massD2 (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (a b : Site L) :
    d.mass b * d.D a b ^ 2 = ‖analyticQ d.G d.β a b‖ ^ 2 / (d.h * d.y a ^ 2) := by
  have hmb : 0 < d.mass b := mul_pos (div_pos hβ hm) (pow_pos (hy b) 2)
  have e : d.mass b * d.D a b ^ 2 = (d.mass b * d.D a b) ^ 2 / d.mass b := by
    field_simp
  rw [e, drift_massD d hm hβ hy]
  simp only [RespData.mass]
  have := hy a
  have := hy b
  have : 0 < d.h := div_pos hβ hm
  field_simp

/-- The `J_j` line at a site: `∑_b ρ_ab^{2j}|Q_ab|² ≤ J_j h y_a²`. -/
private lemma drift_J_row (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a) (j : ℕ)
    (a : Site L) :
    ∑ b, d.rho a b ^ (2 * j) * ‖analyticQ d.G d.β a b‖ ^ 2 ≤ d.J j * (d.h * d.y a ^ 2) := by
  have hle : ∑ b, d.mass b * d.rho a b ^ (2 * j) * d.D a b ^ 2 ≤ d.J j :=
    le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * j) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove a
  have hc : 0 < d.h * d.y a ^ 2 := mul_pos (div_pos hβ hm) (pow_pos (hy a) 2)
  rw [← div_le_iff₀ hc, Finset.sum_div]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)) hle
  rw [mul_right_comm, drift_massD2 d hm hβ hy]
  ring

/-- `J_j ≥ 0`. -/
private lemma drift_J_nonneg (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a) (j : ℕ) :
    0 ≤ d.J j := by
  obtain ⟨a⟩ := (inferInstance : Nonempty (Site L))
  have h := drift_J_row d hm hβ hy j a
  have hc : 0 < d.h * d.y a ^ 2 := mul_pos (div_pos hβ hm) (pow_pos (hy a) 2)
  have h0 : 0 ≤ ∑ b, d.rho a b ^ (2 * j) * ‖analyticQ d.G d.β a b‖ ^ 2 :=
    Finset.sum_nonneg fun b _ => mul_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Real.sqrt_nonneg _)) _) (sq_nonneg _)
  by_contra hn
  push Not at hn
  nlinarith

/-- `diag(y)·diag(1/y) = 1`. -/
private lemma drift_DyDi (hy : ∀ a, 0 < d.y a) :
    diagonal (fun a => ((d.y a : ℝ) : ℂ)) * diagonal (fun a => ((1 / d.y a : ℝ) : ℂ)) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext a
  have : ((d.y a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy a).ne'
  push_cast
  field_simp

/-- `diag(1/y)·diag(y) = 1`. -/
private lemma drift_DiDy (hy : ∀ a, 0 < d.y a) :
    diagonal (fun a => ((1 / d.y a : ℝ) : ℂ)) * diagonal (fun a => ((d.y a : ℝ) : ℂ)) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext a
  have : ((d.y a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy a).ne'
  push_cast
  field_simp

/-- `𝒬 = diag(1/y)·Q·diag(y)`. -/
private lemma drift_Qd_eq : d.Qd = diagonal (fun a => ((1 / d.y a : ℝ) : ℂ)) *
    analyticQ d.G d.β * diagonal (fun a => ((d.y a : ℝ) : ℂ)) := by
  ext a b
  rw [mul_diagonal, diagonal_mul]
  simp only [RespData.Qd, analyticQ, of_apply]
  push_cast
  ring

/-- `𝒮 = diag(1/y)·(1 − Q)⁻¹·diag(y)`. -/
private lemma drift_S_eq (hy : ∀ a, 0 < d.y a) (hu : IsUnit (1 - analyticQ d.G d.β).det) :
    d.S = diagonal (fun a => ((1 / d.y a : ℝ) : ℂ)) * (1 - analyticQ d.G d.β)⁻¹ *
      diagonal (fun a => ((d.y a : ℝ) : ℂ)) := by
  set Di := diagonal (fun a => ((1 / d.y a : ℝ) : ℂ)) with hDi
  set Dy := diagonal (fun a => ((d.y a : ℝ) : ℂ)) with hDy
  have h1 : Dy * Di = 1 := drift_DyDi d hy
  have h2 : Di * Dy = 1 := drift_DiDy d hy
  have hQ : 1 - d.Qd = Di * (1 - analyticQ d.G d.β) * Dy := by
    rw [drift_Qd_eq d, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h2]
  rw [RespData.S, hQ]
  apply Matrix.inv_eq_right_inv
  calc Di * (1 - analyticQ d.G d.β) * Dy * (Di * (1 - analyticQ d.G d.β)⁻¹ * Dy) =
      Di * ((1 - analyticQ d.G d.β) * (Dy * Di) * (1 - analyticQ d.G d.β)⁻¹) * Dy := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h1, Matrix.mul_one, mul_nonsing_inv _ hu, Matrix.mul_one, h2]

/-- The entries of `𝒮`: `𝒮_ab = ((1 − Q)⁻¹)_ab y_b/y_a`. -/
private lemma drift_S_apply (hy : ∀ a, 0 < d.y a) (hu : IsUnit (1 - analyticQ d.G d.β).det)
    (a b : Site L) :
    d.S a b = ((1 / d.y a : ℝ) : ℂ) * (1 - analyticQ d.G d.β)⁻¹ a b * ((d.y b : ℝ) : ℂ) := by
  rw [drift_S_eq d hy hu, mul_diagonal, diagonal_mul]

/-- `Q` is symmetric when `G` is. -/
private lemma drift_Q_symm (hsym : ∀ a b, d.G a b = d.G b a) :
    (analyticQ d.G d.β)ᵀ = analyticQ d.G d.β := by
  ext a b
  simp only [transpose_apply, analyticQ, of_apply, hsym a b]

/-- `(1 − Q)⁻¹` is symmetric when `G` is. -/
private lemma drift_St_symm (hsym : ∀ a b, d.G a b = d.G b a) (a b : Site L) :
    (1 - analyticQ d.G d.β)⁻¹ a b = (1 - analyticQ d.G d.β)⁻¹ b a := by
  have h : ((1 - analyticQ d.G d.β)⁻¹)ᵀ = (1 - analyticQ d.G d.β)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_sub, transpose_one, drift_Q_symm d hsym]
  exact (congrFun (congrFun h b) a)

/-- `(1 − Q)⁻¹ = 1 + Q(1 − Q)⁻¹`. -/
private lemma drift_St_left (hu : IsUnit (1 - analyticQ d.G d.β).det) :
    (1 - analyticQ d.G d.β)⁻¹ = 1 + analyticQ d.G d.β * (1 - analyticQ d.G d.β)⁻¹ := by
  have h := mul_nonsing_inv (1 - analyticQ d.G d.β) hu
  rw [Matrix.sub_mul, Matrix.one_mul] at h
  exact sub_eq_iff_eq_add.mp h

/-- `(1 − Q)⁻¹ = 1 + (1 − Q)⁻¹Q`. -/
private lemma drift_St_right (hu : IsUnit (1 - analyticQ d.G d.β).det) :
    (1 - analyticQ d.G d.β)⁻¹ = 1 + (1 - analyticQ d.G d.β)⁻¹ * analyticQ d.G d.β := by
  have h := nonsing_inv_mul (1 - analyticQ d.G d.β) hu
  rw [Matrix.mul_sub, Matrix.mul_one] at h
  exact sub_eq_iff_eq_add.mp h

/-- `Z(j)_a = δ_aj/(√β y_j)`. -/
private lemma drift_Zdir (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a) (j a : Site L) :
    d.Zdir j a = if a = j then (((Real.sqrt d.β * d.y j)⁻¹ : ℝ) : ℂ) else 0 := by
  simp only [RespData.Zdir]
  split_ifs with h
  · rw [drift_mass_m d hm, Real.sqrt_mul hβ.le, Real.sqrt_sq (hy j).le, one_div]
  · rfl

/-- `ξ(j)_a = ((1 − Q)⁻¹)_aj/(√β y_a)`. -/
private lemma drift_xi (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hu : IsUnit (1 - analyticQ d.G d.β).det) (j a : Site L) :
    d.ξ j a = (1 - analyticQ d.G d.β)⁻¹ a j * (((Real.sqrt d.β * d.y a)⁻¹ : ℝ) : ℂ) := by
  simp only [RespData.ξ, mulVec, dotProduct, drift_Zdir d hm hβ hy, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, drift_S_apply d hy hu]
  have : ((d.y a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy a).ne'
  have : ((d.y j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy j).ne'
  have : ((Real.sqrt d.β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hβ).ne'
  push_cast
  field_simp

/-- `𝒮𝒬 = 𝒮 − 1`. -/
private lemma drift_SQ (hy : ∀ a, 0 < d.y a) (hu : IsUnit (1 - analyticQ d.G d.β).det) :
    d.S * d.Qd = d.S - 1 := by
  set Di := diagonal (fun a => ((1 / d.y a : ℝ) : ℂ)) with hDi
  set Dy := diagonal (fun a => ((d.y a : ℝ) : ℂ)) with hDy
  have h1 : Dy * Di = 1 := drift_DyDi d hy
  have h2 : Di * Dy = 1 := drift_DiDy d hy
  have hSQ : (1 - analyticQ d.G d.β)⁻¹ * analyticQ d.G d.β = (1 - analyticQ d.G d.β)⁻¹ - 1 := by
    have := drift_St_right d hu
    exact (eq_sub_of_add_eq' this.symm)
  rw [drift_S_eq d hy hu, drift_Qd_eq d]
  calc Di * (1 - analyticQ d.G d.β)⁻¹ * Dy * (Di * analyticQ d.G d.β * Dy) =
      Di * ((1 - analyticQ d.G d.β)⁻¹ * (Dy * Di) * analyticQ d.G d.β) * Dy := by
        simp only [Matrix.mul_assoc]
    _ = Di * ((1 - analyticQ d.G d.β)⁻¹ - 1) * Dy := by rw [h1, Matrix.mul_one, hSQ]
    _ = Di * (1 - analyticQ d.G d.β)⁻¹ * Dy - 1 := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h2]

/-- `u(j) = Z(j) − ξ(j)`. -/
private lemma drift_u (hy : ∀ a, 0 < d.y a) (hu : IsUnit (1 - analyticQ d.G d.β).det)
    (j a : Site L) : d.u j a = d.Zdir j a - d.ξ j a := by
  simp only [RespData.u, RespData.ξ, drift_SQ d hy hu, sub_mulVec, one_mulVec, Pi.neg_apply,
    Pi.sub_apply]
  ring

end State

/-- Cauchy–Schwarz for real sums. -/
private lemma drift_cs (f g : Site L → ℝ) :
    ∑ a, f a * g a ≤ Real.sqrt (∑ a, f a ^ 2) * Real.sqrt (∑ a, g a ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun a _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- Cauchy–Schwarz for the bilinear pairing of counting vectors. -/
private lemma drift_cs_c (r z : Site L → ℂ) :
    ‖∑ a, r a * z a‖ ≤ Real.sqrt (∑ a, ‖r a‖ ^ 2) * Real.sqrt (∑ a, ‖z a‖ ^ 2) := by
  refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) (drift_cs _ _))
  exact Finset.sum_congr rfl fun a _ => norm_mul _ _

section State2

variable (d : RespData L)

/-- `ℬ_ab = C_ab∑_j(ξ(j)_aξ(j)_b − Z(j)_aZ(j)_b)` in (5.12). -/
private lemma drift_B_entry (hy : ∀ a, 0 < d.y a) (hu : IsUnit (1 - analyticQ d.G d.β).det)
    (a b : Site L) :
    d.B a b = d.C a b * ∑ j, (d.ξ j a * d.ξ j b - d.Zdir j a * d.Zdir j b) := by
  simp only [RespData.B, Matrix.sum_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul,
    Finset.mul_sum, drift_u d hy hu]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `∑_j(ξ(j)_aξ(j)_b − Z(j)_aZ(j)_b) = ((1 − Q)⁻² − 1)_ab/(βy_ay_b)`. -/
private lemma drift_B_sum (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hu : IsUnit (1 - analyticQ d.G d.β).det) (hsym : ∀ a b, d.G a b = d.G b a) (a b : Site L) :
    ∑ j, (d.ξ j a * d.ξ j b - d.Zdir j a * d.Zdir j b) =
      ((1 - analyticQ d.G d.β)⁻¹ * (1 - analyticQ d.G d.β)⁻¹ - 1) a b *
        (((Real.sqrt d.β * d.y a)⁻¹ * (Real.sqrt d.β * d.y b)⁻¹ : ℝ) : ℂ) := by
  rw [Finset.sum_sub_distrib, Matrix.sub_apply, Matrix.mul_apply, sub_mul, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [drift_xi d hm hβ hy hu, drift_xi d hm hβ hy hu, drift_St_symm d hsym b j]
    push_cast
    ring
  · simp only [drift_Zdir d hm hβ hy, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      simp only [ite_true, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, one_mul]
      push_cast
      ring
    · simp only [hab, ite_false, zero_mul, ite_mul, mul_ite, mul_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h1 : a = j
      · subst h1
        simp [Ne.symm hab]
      · simp [h1]

/-- `ℬ_ab = G_ab ((1 − Q)⁻² − 1)_ab/√(y_ay_b)`. -/
private lemma drift_B_eq (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hu : IsUnit (1 - analyticQ d.G d.β).det) (hsym : ∀ a b, d.G a b = d.G b a) (a b : Site L) :
    d.B a b = d.G a b * ((1 - analyticQ d.G d.β)⁻¹ * (1 - analyticQ d.G d.β)⁻¹ - 1) a b *
      (((Real.sqrt (d.y a) * Real.sqrt (d.y b))⁻¹ : ℝ) : ℂ) := by
  rw [drift_B_entry d hy hu, drift_B_sum d hm hβ hy hu hsym]
  have hr : d.β * Real.sqrt (d.y a) * Real.sqrt (d.y b) *
      ((Real.sqrt d.β * d.y a)⁻¹ * (Real.sqrt d.β * d.y b)⁻¹) =
      (Real.sqrt (d.y a) * Real.sqrt (d.y b))⁻¹ := by
    obtain ⟨sa, hsa0, hsa⟩ : ∃ sa, 0 < sa ∧ d.y a = sa ^ 2 :=
      ⟨Real.sqrt (d.y a), Real.sqrt_pos.2 (hy a), (Real.sq_sqrt (hy a).le).symm⟩
    obtain ⟨sb, hsb0, hsb⟩ : ∃ sb, 0 < sb ∧ d.y b = sb ^ 2 :=
      ⟨Real.sqrt (d.y b), Real.sqrt_pos.2 (hy b), (Real.sq_sqrt (hy b).le).symm⟩
    obtain ⟨sβ, hsβ0, hsβ⟩ : ∃ sβ, 0 < sβ ∧ d.β = sβ ^ 2 :=
      ⟨Real.sqrt d.β, Real.sqrt_pos.2 hβ, (Real.sq_sqrt hβ.le).symm⟩
    rw [hsa, hsb, hsβ, Real.sqrt_sq hsa0.le, Real.sqrt_sq hsb0.le, Real.sqrt_sq hsβ0.le]
    field_simp
  simp only [RespData.C, of_apply]
  rw [← hr]
  push_cast
  ring

/-- `C` is symmetric when `G` is. -/
private lemma drift_C_symm (hsym : ∀ a b, d.G a b = d.G b a) (a b : Site L) :
    d.C a b = d.C b a := by
  simp only [RespData.C, of_apply, hsym a b]
  ring

/-- The column norm `∑_a |C_ax|² ≤ 𝔪c_x` from the sub-Markov bound. -/
private lemma drift_colC (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hsym : ∀ a b, d.G a b = d.G b a)
    (hW : ∀ a, ∑ b, d.β * d.y b * ‖d.G a b‖ ^ 2 ≤ d.y a) (x : Site L) :
    ∑ a, ‖d.C a x‖ ^ 2 ≤ d.m * d.mass x := by
  rw [drift_mass_m d hm]
  have e : ∑ a, ‖d.C a x‖ ^ 2 = d.β * d.y x * ∑ a, d.β * d.y a * ‖d.G x a‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [drift_normC_sq d hy, hsym a x]
    ring
  rw [e, sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hW x) (mul_pos hβ (hy x)).le

/-- `|g_x| ≤ ‖ℬ‖` in (5.12): `(CℬC)_xx` is the bilinear form of `ℬ` at the column `Ce_x`. -/
private lemma drift_gd_le (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hsym : ∀ a b, d.G a b = d.G b a)
    (hW : ∀ a, ∑ b, d.β * d.y b * ‖d.G a b‖ ^ 2 ≤ d.y a) {lam : ℝ} (hlam : 0 ≤ lam)
    (hB : OpNormLe d.B lam) (x : Site L) : ‖d.gd x‖ ≤ lam := by
  set r : Site L → ℂ := fun a => d.C a x with hr
  have hnum : (d.C * d.B * d.C) x x = ∑ a, r a * (d.B *ᵥ r) a := by
    simp only [Matrix.mul_apply, mulVec, dotProduct, hr, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [drift_C_symm d hsym x a]
    ring
  have hpos : 0 < d.m * d.mass x := by rw [drift_mass_m d hm]; exact mul_pos hβ (pow_pos (hy x) 2)
  have hcol := drift_colC d hm hβ hy hsym hW x
  have h1 : ‖(d.C * d.B * d.C) x x‖ ≤ lam * ∑ a, ‖r a‖ ^ 2 := by
    rw [hnum]
    refine (drift_cs_c _ _).trans ?_
    have := drift_op_sqrt hlam hB r
    have h0 := Real.sqrt_nonneg (∑ a, ‖r a‖ ^ 2)
    calc Real.sqrt (∑ a, ‖r a‖ ^ 2) * Real.sqrt (∑ a, ‖(d.B *ᵥ r) a‖ ^ 2) ≤
        Real.sqrt (∑ a, ‖r a‖ ^ 2) * (lam * Real.sqrt (∑ a, ‖r a‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left this h0
      _ = lam * ∑ a, ‖r a‖ ^ 2 := by
          rw [mul_left_comm, Real.mul_self_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)]
  rw [RespData.gd, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
    div_le_iff₀ hpos]
  exact h1.trans (mul_le_mul_of_nonneg_left hcol hlam)

/-- The covariance bound in (40.10) [ct:drift]:
`∑_j |∑_x b_x ξ(j)_x|² ≤ (1 − q)⁻² ∑_x |b_x|²/(βy_x²)`. -/
private lemma drift_conj4 (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hsym : ∀ a b, d.G a b = d.G b a) {q : ℝ} (hq : 0 ≤ q ∧ q < 1)
    (hQ : OpNormLe (analyticQ d.G d.β) q) (b : Site L → ℂ) :
    ∑ j, ‖∑ x, b x * d.ξ j x‖ ^ 2 ≤
      (1 - q)⁻¹ ^ 2 * ∑ x, ‖b x‖ ^ 2 / (d.β * d.y x ^ 2) := by
  have hu := drift_det hq hQ
  set f : Site L → ℂ := fun x => b x * (((Real.sqrt d.β * d.y x)⁻¹ : ℝ) : ℂ) with hf
  have e : ∀ j, ∑ x, b x * d.ξ j x = ((1 - analyticQ d.G d.β)⁻¹ *ᵥ f) j := by
    intro j
    simp only [mulVec, dotProduct, drift_xi d hm hβ hy hu, hf]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [drift_St_symm d hsym x j]
    ring
  have e2 : ∑ x, ‖b x‖ ^ 2 / (d.β * d.y x ^ 2) = ∑ x, ‖f x‖ ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have := hy x
    simp only [hf, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
      Real.sq_sqrt hβ.le]
    field_simp
  simp only [e]
  rw [e2]
  exact drift_inv_bound hq hQ f

/-- The `u` bound in (40.10) [ct:drift]: `∑_j |u(j)_x|² ≤ (1 − q)⁻²J₀/𝔪`. -/
private lemma drift_conj5 (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hsym : ∀ a b, d.G a b = d.G b a) {q : ℝ} (hq : 0 ≤ q ∧ q < 1)
    (hQ : OpNormLe (analyticQ d.G d.β) q) (x : Site L) :
    ∑ j, ‖d.u j x‖ ^ 2 ≤ (1 - q)⁻¹ ^ 2 * d.J 0 / d.m := by
  have hu := drift_det hq hQ
  set c : ℂ := (((Real.sqrt d.β * d.y x)⁻¹ : ℝ) : ℂ) with hc
  set w : Site L → ℂ := fun t => analyticQ d.G d.β t x with hw
  have e : ∀ j, d.u j x = -(((1 - analyticQ d.G d.β)⁻¹ *ᵥ w) j * c) := by
    intro j
    rw [drift_u d hy hu, drift_Zdir d hm hβ hy, drift_xi d hm hβ hy hu,
      drift_St_symm d hsym x j]
    have h2 : (1 - analyticQ d.G d.β)⁻¹ j x =
        (1 : Matrix (Site L) (Site L) ℂ) j x +
          ((1 - analyticQ d.G d.β)⁻¹ * analyticQ d.G d.β) j x := by
      conv_lhs => rw [drift_St_right d hu]
      rfl
    have h3 : ((1 - analyticQ d.G d.β)⁻¹ * analyticQ d.G d.β) j x =
        ((1 - analyticQ d.G d.β)⁻¹ *ᵥ w) j := by
      simp only [Matrix.mul_apply, mulVec, dotProduct, hw]
    rw [h2, h3, Matrix.one_apply]
    by_cases hxj : x = j
    · subst hxj
      simp only [ite_true, hc]
      ring
    · simp only [hxj, Ne.symm hxj, ite_false, hc]
      ring
  have hc2 : ‖c‖ ^ 2 = (d.β * d.y x ^ 2)⁻¹ := by
    simp only [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, mul_pow,
      Real.sq_sqrt hβ.le]
  have hsum : ∑ j, ‖d.u j x‖ ^ 2 = ‖c‖ ^ 2 * ∑ j, ‖((1 - analyticQ d.G d.β)⁻¹ *ᵥ w) j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [e j, norm_neg, norm_mul]
    ring
  have hw2 : ∑ t, ‖w t‖ ^ 2 ≤ d.J 0 * (d.h * d.y x ^ 2) := by
    have := drift_J_row d hm hβ hy 0 x
    simp only [mul_zero, pow_zero, one_mul] at this
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun t _ => ?_)) this
    have := congrFun (congrFun (drift_Q_symm d hsym) x) t
    simp only [transpose_apply] at this
    exact congrArg (fun z => ‖z‖ ^ 2) this
  have hJ0 := drift_J_nonneg d hm hβ hy 0
  rw [hsum, hc2]
  have hpos : 0 < d.β * d.y x ^ 2 := mul_pos hβ (pow_pos (hy x) 2)
  calc (d.β * d.y x ^ 2)⁻¹ * ∑ j, ‖((1 - analyticQ d.G d.β)⁻¹ *ᵥ w) j‖ ^ 2 ≤
      (d.β * d.y x ^ 2)⁻¹ * ((1 - q)⁻¹ ^ 2 * (d.J 0 * (d.h * d.y x ^ 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hpos.le)
        exact (drift_inv_bound hq hQ w).trans
          (mul_le_mul_of_nonneg_left hw2 (sq_nonneg _))
    _ = (1 - q)⁻¹ ^ 2 * d.J 0 / d.m := by
        simp only [RespData.h]
        have := hy x
        field_simp

end State2

/-! ### Cells and planar sums (the covering by cells in §40.5) -/

/-- The triangle inequality for the cyclic distance. -/
private lemma drift_cyc_tri (a b c : ZMod L) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  rw [combesThomas_cyc_eq, combesThomas_cyc_eq, combesThomas_cyc_eq]
  have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
  rw [sub_add_sub_cancel] at h
  omega

/-- The triangle inequality for the torus distance. -/
private lemma drift_dist_tri (x y z : Site L) : torusDist x z ≤ torusDist x y + torusDist y z := by
  have h1 := drift_cyc_tri x.1 y.1 z.1
  have h2 := drift_cyc_tri x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- The triangle inequality for `ρ`. -/
private lemma drift_rho_tri (d : RespData L) (a b c : Site L) :
    d.rho a c ≤ d.rho a b + d.rho b c := by
  simp only [RespData.rho]
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast drift_dist_tri a b c) (Real.sqrt_nonneg _)

/-- `ρ` is symmetric. -/
private lemma drift_rho_comm (d : RespData L) (a b : Site L) : d.rho a b = d.rho b a := by
  simp only [RespData.rho, testsDetSteps_dist_comm a b]

/-- `ρ ≥ 0`. -/
private lemma drift_rho_nonneg (d : RespData L) (a b : Site L) : 0 ≤ d.rho a b :=
  mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- An arc `{t : (t − a).val < len}` with `len ≤ L` has `len` points. -/
private lemma drift_card_arc (a : ZMod L) (len : ℕ) (hlen : len ≤ L) :
    (Finset.univ.filter fun t : ZMod L => (t - a).val < len).card = len := by
  have h1 : (Finset.univ.filter fun t : ZMod L => (t - a).val < len).card =
      (Finset.univ.filter fun t : ZMod L => t.val < len).card :=
    Finset.card_equiv (Equiv.subRight a) fun t => by simp
  rw [h1, ← Fintype.card_subtype]
  refine (Fintype.card_congr ?_).trans (Fintype.card_fin len)
  exact {
    toFun := fun t => ⟨(t : ZMod L).val, t.property⟩
    invFun := fun k => ⟨((k : ℕ) : ZMod L), by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le k.isLt hlen)]
      exact k.isLt⟩
    left_inv := fun t => Subtype.ext (ZMod.natCast_zmod_val (t : ZMod L))
    right_inv := fun k => Fin.ext (by
      simp only
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le k.isLt hlen)]) }

/-- Two points of an arc of length `len` are at cyclic distance `< len`. -/
private lemma drift_arc_dist (a t t' : ZMod L) (len : ℕ) (ht : (t - a).val < len)
    (ht' : (t' - a).val < len) : cyclicDist t t' < len := by
  set s := (t - a).val with hs
  set s' := (t' - a).val with hs'
  have hsL : s < L := ZMod.val_lt _
  have hs'L : s' < L := ZMod.val_lt _
  have et : t - a = (s : ZMod L) := (ZMod.natCast_zmod_val _).symm
  have et' : t' - a = (s' : ZMod L) := (ZMod.natCast_zmod_val _).symm
  rcases le_total s' s with h | h
  · have e : t - t' = ((s - s' : ℕ) : ZMod L) := by
      rw [Nat.cast_sub h, ← et, ← et']
      ring
    have hv : (t - t').val = s - s' := by
      rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have : cyclicDist t t' ≤ (t - t').val := min_le_left _ _
    omega
  · have e : t' - t = ((s' - s : ℕ) : ZMod L) := by
      rw [Nat.cast_sub h, ← et, ← et']
      ring
    have hv : (t' - t).val = s' - s := by
      rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have : cyclicDist t t' ≤ (t' - t).val := min_le_right _ _
    omega

section Cells

variable {κm κp ℓ : ℝ}

/-- The points of one arc of a comparable partition are at cyclic distance `≤ κ₊ℓ`, and the
arc has at least `min(κ₋, 1)ℓ` points when `ℓ ≤ L`. -/
private lemma drift_arc {k : ℕ} {cz : ZMod L → Fin k} (h : ArcComparable cz κm κp ℓ)
    (hℓ0 : 0 ≤ ℓ) (hℓL : ℓ ≤ L) (i : Fin k) :
    (∀ t t', cz t = i → cz t' = i → (cyclicDist t t' : ℝ) ≤ κp * ℓ) ∧
      min κm 1 * ℓ ≤ ((Finset.univ.filter fun t => cz t = i).card : ℝ) ∧
      ∃ t, cz t = i := by
  obtain ⟨a, len, hlen0, hlenL, hmem, hlow, hup⟩ := h i
  refine ⟨fun t t' ht ht' => ?_, ?_, ⟨a, (hmem a).2 (by simpa using hlen0)⟩⟩
  · have := drift_arc_dist a t t' len ((hmem t).1 ht) ((hmem t').1 ht')
    have : (cyclicDist t t' : ℝ) ≤ len := by exact_mod_cast this.le
    linarith
  · have e : (Finset.univ.filter fun t => cz t = i) =
        (Finset.univ.filter fun t : ZMod L => (t - a).val < len) := by
      ext t
      simp [hmem t]
    rw [e, drift_card_arc a len hlenL]
    rcases hlow with hl | hl
    · calc min κm 1 * ℓ ≤ κm * ℓ := mul_le_mul_of_nonneg_right (min_le_left _ _) hℓ0
        _ ≤ len := hl
    · calc min κm 1 * ℓ ≤ 1 * ℓ := mul_le_mul_of_nonneg_right (min_le_right _ _) hℓ0
        _ = ℓ := one_mul ℓ
        _ ≤ L := hℓL
        _ = len := by rw [hl]

variable (G : CellGrid L)

/-- Two sites of one cell are at torus distance `≤ κ₊ℓ`. -/
private lemma drift_cell_dist (hG : G.Comparable κm κp ℓ) (hℓ0 : 0 ≤ ℓ) (hℓL : ℓ ≤ L)
    (b b' : Site L)
    (h : G.cell b = G.cell b') : (torusDist b b' : ℝ) ≤ κp * ℓ := by
  have h1 : G.cx b.1 = G.cx b'.1 := congrArg Prod.fst h
  have h2 : G.cy b.2 = G.cy b'.2 := congrArg Prod.snd h
  have e1 := (drift_arc hG.1 hℓ0 hℓL (G.cx b.1)).1 b.1 b'.1 rfl h1.symm
  have e2 := (drift_arc hG.2 hℓ0 hℓL (G.cy b.2)).1 b.2 b'.2 rfl h2.symm
  simp only [torusDist, Nat.cast_max]
  exact max_le e1 e2

/-- A cell has at least `(min(κ₋, 1)ℓ)²` sites when `ℓ ≤ L`. -/
private lemma drift_cell_card (hG : G.Comparable κm κp ℓ) (hκ : 0 < κm) (hℓ0 : 0 ≤ ℓ)
    (hℓL : ℓ ≤ L) (b : Site L) :
    (min κm 1 * ℓ) ^ 2 ≤ ((cellSet G (G.cell b)).card : ℝ) := by
  have e : cellSet G (G.cell b) = (Finset.univ.filter fun t => G.cx t = G.cx b.1) ×ˢ
      (Finset.univ.filter fun t => G.cy t = G.cy b.2) := by
    ext ⟨u, v⟩
    simp [cellSet, CellGrid.cell, Prod.ext_iff]
  rw [e, Finset.card_product, Nat.cast_mul, sq]
  have h1 := (drift_arc hG.1 hℓ0 hℓL (G.cx b.1)).2.1
  have h2 := (drift_arc hG.2 hℓ0 hℓL (G.cy b.2)).2.1
  have hκ' : 0 ≤ min κm 1 * ℓ := mul_nonneg (le_min hκ.le zero_le_one) hℓ0
  exact mul_le_mul h1 h2 hκ' (Nat.cast_nonneg _)

/-- Every cell is nonempty. -/
private lemma drift_cell_nonempty (hG : G.Comparable κm κp ℓ) (hℓ0 : 0 ≤ ℓ) (hℓL : ℓ ≤ L)
    (I : Fin G.k₁ × Fin G.k₂) : (cellSet G I).Nonempty := by
  obtain ⟨t1, h1⟩ := (drift_arc hG.1 hℓ0 hℓL I.1).2.2
  obtain ⟨t2, h2⟩ := (drift_arc hG.2 hℓ0 hℓL I.2).2.2
  exact ⟨(t1, t2), Finset.mem_filter.2 ⟨Finset.mem_univ _, Prod.ext h1 h2⟩⟩

/-- Averaging over cells: if `g ≥ 0` varies by at most the factor `A` inside each cell and each
cell has `c`-mass `≤ C₀²`, then `∑_b c_b g_b ≤ A C₀²/(min(κ₋, 1)ℓ)² ∑_b g_b`. -/
private lemma drift_cell_avg (hG : G.Comparable κm κp ℓ) (hℓL : ℓ ≤ L) (hκ : 0 < κm)
    (hℓ : 0 < ℓ) (c : Site L → ℝ) (hc : ∀ b, 0 ≤ c b) (C₀ : ℝ)
    (hcell : ∀ I, ∑ b ∈ cellSet G I, c b ≤ C₀ ^ 2) (g : Site L → ℝ) (hg : ∀ b, 0 ≤ g b)
    (A : ℝ) (hA0 : 0 ≤ A) (hA : ∀ b b', G.cell b = G.cell b' → g b ≤ A * g b') :
    ∑ b, c b * g b ≤ A * C₀ ^ 2 / (min κm 1 * ℓ) ^ 2 * ∑ b, g b := by
  have hμ : 0 < min κm 1 * ℓ := mul_pos (lt_min hκ one_pos) hℓ
  have hμ2 : 0 < (min κm 1 * ℓ) ^ 2 := pow_pos hμ 2
  have hpt : ∀ b, g b ≤ A / (min κm 1 * ℓ) ^ 2 *
      ∑ b', if G.cell b' = G.cell b then g b' else 0 := by
    intro b
    have hcard := drift_cell_card G hG hκ hℓ.le hℓL b
    have hcpos : 0 < ((cellSet G (G.cell b)).card : ℝ) := lt_of_lt_of_le hμ2 hcard
    have h1 : ((cellSet G (G.cell b)).card : ℝ) * g b ≤
        A * ∑ b', if G.cell b' = G.cell b then g b' else 0 := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      have : ∑ b' ∈ Finset.univ.filter (fun b' => G.cell b' = G.cell b), g b =
          ((cellSet G (G.cell b)).card : ℝ) * g b := by
        rw [Finset.sum_const, nsmul_eq_mul]
        rfl
      rw [← this]
      exact Finset.sum_le_sum fun b' hb' => hA b b' (Finset.mem_filter.1 hb').2.symm
    have hS : 0 ≤ ∑ b', if G.cell b' = G.cell b then g b' else 0 :=
      Finset.sum_nonneg fun b' _ => by split_ifs <;> simp [hg b']
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ2]
    calc g b * (min κm 1 * ℓ) ^ 2 ≤ g b * ((cellSet G (G.cell b)).card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard (hg b)
      _ ≤ _ := by linarith
  calc ∑ b, c b * g b ≤ ∑ b, c b * (A / (min κm 1 * ℓ) ^ 2 *
        ∑ b', if G.cell b' = G.cell b then g b' else 0) :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hpt b) (hc b)
    _ = A / (min κm 1 * ℓ) ^ 2 * ∑ b', g b' *
          ∑ b ∈ cellSet G (G.cell b'), c b := by
        simp only [cellSet, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b _ => ?_
        by_cases h : G.cell b' = G.cell b
        · simp only [h, ite_true]
          ring
        · simp only [h, Ne.symm h, ite_false]
    _ ≤ A / (min κm 1 * ℓ) ^ 2 * ∑ b', g b' * C₀ ^ 2 := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b' _ =>
          mul_le_mul_of_nonneg_left (hcell _) (hg b')) (div_nonneg hA0 hμ2.le)
    _ = A * C₀ ^ 2 / (min κm 1 * ℓ) ^ 2 * ∑ b, g b := by
        rw [← Finset.sum_mul]
        ring

end Cells

/-- The telescoping bound `∑_{k ≤ N} (1 + ks)⁻² ≤ 1 + 1/s − 1/(s(1 + Ns))`. -/
private lemma drift_tele (s : ℝ) (hs : 0 < s) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), 1 / (1 + (k : ℝ) * s) ^ 2 ≤
      1 + 1 / s - 1 / (s * (1 + (N : ℝ) * s)) := by
  suffices h : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), ((1 + (k : ℝ) * s) ^ 2)⁻¹ ≤
      1 + 1 / s - 1 / (s * (1 + (N : ℝ) * s)) by simpa only [one_div] using h N
  intro N
  induction N with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul,
      add_zero, one_pow, inv_one, mul_one]
    linarith
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h1 : 0 < 1 + (N : ℝ) * s := by positivity
    have h2 : 0 < 1 + ((N + 1 : ℕ) : ℝ) * s := by positivity
    have e : 1 / (s * (1 + (N : ℝ) * s)) - 1 / (s * (1 + ((N + 1 : ℕ) : ℝ) * s)) =
        1 / ((1 + (N : ℝ) * s) * (1 + ((N + 1 : ℕ) : ℝ) * s)) := by
      push_cast
      field_simp
      ring
    have hstep : ((1 + ((N + 1 : ℕ) : ℝ) * s) ^ 2)⁻¹ ≤
        1 / ((1 + (N : ℝ) * s) * (1 + ((N + 1 : ℕ) : ℝ) * s)) := by
      rw [inv_eq_one_div, sq]
      refine one_div_le_one_div_of_le (mul_pos h1 h2) ?_
      refine mul_le_mul_of_nonneg_right ?_ h2.le
      push_cast
      nlinarith
    linarith

/-- The values of `ZMod.val` are `0, …, L − 1`. -/
private lemma drift_image_val :
    (Finset.univ : Finset (ZMod L)).image ZMod.val = Finset.range L := by
  refine Finset.eq_of_subset_of_card_le (fun k hk => ?_) ?_
  · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hk
    exact Finset.mem_range.2 (ZMod.val_lt t)
  · rw [Finset.card_image_of_injective _ (ZMod.val_injective L), Finset.card_range,
      Finset.card_univ, ZMod.card]

/-- A sum over `ZMod L` of a function of `val` is a sum over `range L`. -/
private lemma drift_sum_val (f : ℕ → ℝ) :
    ∑ t : ZMod L, f t.val = ∑ k ∈ Finset.range L, f k := by
  rw [← drift_image_val, Finset.sum_image (fun x _ y _ h => ZMod.val_injective L h)]

/-- The one-dimensional lattice sum `∑_t (1 + s·dist(a, t))⁻² ≤ 4/s` for `0 < s ≤ 1`. -/
private lemma drift_lat1 (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (a : ZMod L) :
    ∑ t : ZMod L, 1 / (1 + (cyclicDist a t : ℝ) * s) ^ 2 ≤ 4 / s := by
  simp only [one_div]
  set f : ℕ → ℝ := fun k => ((1 + (k : ℝ) * s) ^ 2)⁻¹ with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k => by positivity
  have hpt : ∀ t : ZMod L, ((1 + (cyclicDist a t : ℝ) * s) ^ 2)⁻¹ ≤
      f (a - t).val + f (t - a).val := by
    intro t
    have e : ((1 + (cyclicDist a t : ℝ) * s) ^ 2)⁻¹ = f (cyclicDist a t) := rfl
    rw [e]
    simp only [cyclicDist]
    rcases min_choice ((a - t).val) ((t - a).val) with h | h <;> rw [h]
    · linarith [hf0 (t - a).val]
    · linarith [hf0 (a - t).val]
  have hS : ∑ k ∈ Finset.range L, f k ≤ 1 + 1 / s := by
    obtain ⟨N, hN⟩ : ∃ N, L = N + 1 := ⟨L - 1, (Nat.succ_pred_eq_of_pos
      (Nat.pos_of_ne_zero (NeZero.ne L))).symm⟩
    rw [hN]
    have h1 := drift_tele s hs N
    have h2 : 0 ≤ 1 / (s * (1 + (N : ℝ) * s)) := by positivity
    simp only [hf]
    simp only [one_div] at h1 h2 ⊢
    linarith
  have e1 : ∑ t : ZMod L, f (a - t).val = ∑ k ∈ Finset.range L, f k := by
    rw [← drift_sum_val f]
    exact Fintype.sum_equiv (Equiv.subLeft a) _ _ fun t => rfl
  have e2 : ∑ t : ZMod L, f (t - a).val = ∑ k ∈ Finset.range L, f k := by
    rw [← drift_sum_val f]
    exact Fintype.sum_equiv (Equiv.subRight a) _ _ fun t => rfl
  have h1s : 1 ≤ 1 / s := by rw [le_div_iff₀ hs]; linarith
  calc ∑ t : ZMod L, ((1 + (cyclicDist a t : ℝ) * s) ^ 2)⁻¹ ≤
      ∑ t : ZMod L, (f (a - t).val + f (t - a).val) := Finset.sum_le_sum fun t _ => hpt t
    _ = 2 * ∑ k ∈ Finset.range L, f k := by rw [Finset.sum_add_distrib, e1, e2]; ring
    _ ≤ 2 * (1 + 1 / s) := by linarith
    _ ≤ 4 / s := by
        rw [show (4 : ℝ) / s = 2 * (1 / s) + 2 * (1 / s) by ring]
        linarith

/-- The planar lattice sum `∑_b (1 + ρ_ab)⁻⁴ ≤ 16/h` for `0 < h ≤ 1`. -/
private lemma drift_lat2 (d : RespData L) (hh : 0 < d.h) (hh1 : d.h ≤ 1) (a : Site L) :
    ∑ b, 1 / (1 + d.rho a b) ^ 4 ≤ 16 / d.h := by
  simp only [one_div]
  set s := Real.sqrt d.h with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hh
  have hs1 : s ≤ 1 := by rw [hs, Real.sqrt_le_one]; exact hh1
  have hpt : ∀ b : Site L, ((1 + d.rho a b) ^ 4)⁻¹ ≤
      ((1 + (cyclicDist a.1 b.1 : ℝ) * s) ^ 2)⁻¹ * ((1 + (cyclicDist a.2 b.2 : ℝ) * s) ^ 2)⁻¹ := by
    intro b
    rw [← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    have hx : (cyclicDist a.1 b.1 : ℝ) * s ≤ d.rho a b := by
      simp only [RespData.rho, torusDist, Nat.cast_max, ← hs]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hs0.le
    have hy : (cyclicDist a.2 b.2 : ℝ) * s ≤ d.rho a b := by
      simp only [RespData.rho, torusDist, Nat.cast_max, ← hs]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hs0.le
    have hx0 : 0 ≤ (cyclicDist a.1 b.1 : ℝ) * s := by positivity
    have hy0 : 0 ≤ (cyclicDist a.2 b.2 : ℝ) * s := by positivity
    calc (1 + (cyclicDist a.1 b.1 : ℝ) * s) ^ 2 * (1 + (cyclicDist a.2 b.2 : ℝ) * s) ^ 2 ≤
        (1 + d.rho a b) ^ 2 * (1 + d.rho a b) ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2)
            (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by positivity) (by positivity)
      _ = (1 + d.rho a b) ^ 4 := by ring
  calc ∑ b, ((1 + d.rho a b) ^ 4)⁻¹ ≤ ∑ b : Site L,
      ((1 + (cyclicDist a.1 b.1 : ℝ) * s) ^ 2)⁻¹ * ((1 + (cyclicDist a.2 b.2 : ℝ) * s) ^ 2)⁻¹ :=
        Finset.sum_le_sum fun b _ => hpt b
    _ = (∑ t : ZMod L, ((1 + (cyclicDist a.1 t : ℝ) * s) ^ 2)⁻¹) *
          ∑ t : ZMod L, ((1 + (cyclicDist a.2 t : ℝ) * s) ^ 2)⁻¹ := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    _ ≤ (4 / s) * (4 / s) := by
        have l1 := drift_lat1 s hs0 hs1 a.1
        have l2 := drift_lat1 s hs0 hs1 a.2
        simp only [one_div] at l1 l2
        exact mul_le_mul l1 l2
          (Finset.sum_nonneg fun t _ => by positivity) (by positivity)
    _ = 16 / d.h := by
        rw [← Real.sq_sqrt hh.le, ← hs]
        field_simp
        ring

/-- The cell test bounds the `c`-mass of a cell by `C₀²`. -/
private lemma drift_cellmass (d : RespData L) (G : CellGrid L) (C₀ : ℝ) (hh : 0 < d.h)
    (hcell : ∀ I, Real.sqrt d.h * Real.sqrt (∑ a ∈ cellSet G I, ‖d.ν a‖ ^ 2) ≤ C₀)
    (I : Fin G.k₁ × Fin G.k₂) : ∑ b ∈ cellSet G I, d.mass b ≤ C₀ ^ 2 := by
  have h1 : ∑ b ∈ cellSet G I, d.mass b ≤ d.h * ∑ a ∈ cellSet G I, ‖d.ν a‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ hh.le
    rw [← sq_abs (d.y b)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
  have h2 : d.h * ∑ a ∈ cellSet G I, ‖d.ν a‖ ^ 2 =
      (Real.sqrt d.h * Real.sqrt (∑ a ∈ cellSet G I, ‖d.ν a‖ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hh.le, Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)]
  have h3 := hcell I
  have h0 : 0 ≤ Real.sqrt d.h * Real.sqrt (∑ a ∈ cellSet G I, ‖d.ν a‖ ^ 2) := by positivity
  rw [h2] at h1
  exact h1.trans (pow_le_pow_left₀ h0 h3 2)

section Planar

variable (d : RespData L) (G : CellGrid L) {κm κp : ℝ}

/-- `ℓ = h^{−1/2}` lies in `(0, L]` when `1/h ≤ L²`. -/
private lemma drift_ell (hh : 0 < d.h) (hhL : 1 / d.h ≤ (L : ℝ) ^ 2) :
    0 < ellOf d ∧ ellOf d ≤ L ∧ ellOf d * Real.sqrt d.h = 1 := by
  have hs := Real.sqrt_pos.2 hh
  refine ⟨by unfold ellOf; positivity, ?_, by unfold ellOf; field_simp⟩
  unfold ellOf
  rw [div_le_iff₀ hs]
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h1 : 1 ≤ (L : ℝ) ^ 2 * d.h := by
    rw [div_le_iff₀ hh] at hhL
    linarith
  have h2 : (1 : ℝ) ≤ ((L : ℝ) * Real.sqrt d.h) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hh.le]
    exact h1
  have h0 : 0 ≤ (L : ℝ) * Real.sqrt d.h := by positivity
  by_contra hc
  push Not at hc
  have := pow_lt_one₀ h0 hc two_ne_zero
  linarith

/-- Within a cell, `ρ ≤ κ₊`. -/
private lemma drift_cell_rho (hh : 0 < d.h) (hhL : 1 / d.h ≤ (L : ℝ) ^ 2)
    (hG : G.Comparable κm κp (ellOf d)) (b b' : Site L) (h : G.cell b = G.cell b') :
    d.rho b b' ≤ κp := by
  obtain ⟨hℓ0, hℓL, hℓs⟩ := drift_ell d hh hhL
  have := drift_cell_dist G hG hℓ0.le hℓL b b' h
  simp only [RespData.rho]
  calc (torusDist b b' : ℝ) * Real.sqrt d.h ≤ κp * ellOf d * Real.sqrt d.h :=
        mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
    _ = κp := by rw [mul_assoc, hℓs, mul_one]

/-- The planar sum `∑_b c_b(1 + ρ_ab)⁻⁴ ≤ 16(1 + κ₊)⁴C₀²/min(κ₋, 1)²` from the cell test. -/
private lemma drift_planar (hκ : 0 < κm) (hκp : 0 ≤ κp) (hh : 0 < d.h) (hh1 : d.h ≤ 1)
    (hhL : 1 / d.h ≤ (L : ℝ) ^ 2) (hG : G.Comparable κm κp (ellOf d)) (C₀ : ℝ)
    (hcell : ∀ I, ∑ b ∈ cellSet G I, d.mass b ≤ C₀ ^ 2) (a : Site L) :
    ∑ b, d.mass b * (1 / (1 + d.rho a b) ^ 4) ≤ 16 * (1 + κp) ^ 4 * C₀ ^ 2 / min κm 1 ^ 2 := by
  simp only [one_div]
  obtain ⟨hℓ0, hℓL, hℓs⟩ := drift_ell d hh hhL
  have hmass : ∀ b, 0 ≤ d.mass b := fun b => mul_nonneg hh.le (sq_nonneg _)
  have hA : ∀ b b', G.cell b = G.cell b' →
      ((1 + d.rho a b) ^ 4)⁻¹ ≤ (1 + κp) ^ 4 * ((1 + d.rho a b') ^ 4)⁻¹ := by
    intro b b' hbb
    have h1 := drift_rho_tri d a b b'
    have h2 := drift_cell_rho d G hh hhL hG b b' hbb
    have h0 := drift_rho_nonneg d a b
    have h0' := drift_rho_nonneg d a b'
    have h3 : 1 + d.rho a b' ≤ (1 + κp) * (1 + d.rho a b) := by nlinarith
    have h4 : (1 + d.rho a b') ^ 4 ≤ (1 + κp) ^ 4 * (1 + d.rho a b) ^ 4 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) h3 4
    have hp : 0 < (1 + d.rho a b) ^ 4 := by positivity
    have hp' : 0 < (1 + d.rho a b') ^ 4 := by positivity
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hp hp']
    linarith
  have hav := drift_cell_avg G hG hℓL hκ hℓ0 d.mass hmass C₀ hcell
    (fun b => ((1 + d.rho a b) ^ 4)⁻¹) (fun b => by positivity
      ) ((1 + κp) ^ 4) (by positivity) hA
  refine hav.trans ?_
  have hμ : 0 < min κm 1 := lt_min hκ one_pos
  have hl2 := drift_lat2 d hh hh1 a
  simp only [one_div] at hl2
  have hℓ2 : ellOf d ^ 2 * d.h = 1 := by
    rw [← Real.sq_sqrt hh.le, ← mul_pow, hℓs, one_pow]
  calc (1 + κp) ^ 4 * C₀ ^ 2 / (min κm 1 * ellOf d) ^ 2 * ∑ b, ((1 + d.rho a b) ^ 4)⁻¹ ≤
      (1 + κp) ^ 4 * C₀ ^ 2 / (min κm 1 * ellOf d) ^ 2 * (16 / d.h) :=
        mul_le_mul_of_nonneg_left hl2 (by positivity)
    _ = 16 * (1 + κp) ^ 4 * C₀ ^ 2 / min κm 1 ^ 2 := by
        field_simp
        rw [mul_assoc, hℓ2, mul_one]

end Planar

section Planar2

variable (d : RespData L) (G : CellGrid L) {κm κp : ℝ}

/-- The total mass `∑_b c_b ≤ C₀² hL²/min(κ₋, 1)²` (the stopped bound `∑ c ≲ hV_*` of §40.5,
from `ℓ ≤ L`). -/
private lemma drift_total (hκ : 0 < κm) (hh : 0 < d.h) (hhL : 1 / d.h ≤ (L : ℝ) ^ 2)
    (hG : G.Comparable κm κp (ellOf d)) (C₀ : ℝ)
    (hcell : ∀ I, ∑ b ∈ cellSet G I, d.mass b ≤ C₀ ^ 2) :
    ∑ b, d.mass b ≤ C₀ ^ 2 * (d.h * (L : ℝ) ^ 2) / min κm 1 ^ 2 := by
  obtain ⟨hℓ0, hℓL, hℓs⟩ := drift_ell d hh hhL
  have hmass : ∀ b, 0 ≤ d.mass b := fun b => mul_nonneg hh.le (sq_nonneg _)
  have hav := drift_cell_avg G hG hℓL hκ hℓ0 d.mass hmass C₀ hcell (fun _ => 1)
    (fun _ => zero_le_one) 1 zero_le_one (fun b b' _ => by norm_num)
  simp only [mul_one] at hav
  refine hav.trans (le_of_eq ?_)
  have hℓ2 : ellOf d ^ 2 * d.h = 1 := by
    rw [← Real.sq_sqrt hh.le, ← mul_pow, hℓs, one_pow]
  have hμ : 0 < min κm 1 := lt_min hκ one_pos
  have hμℓ : (min κm 1 * ellOf d) ^ 2 = min κm 1 ^ 2 / d.h := by
    rw [mul_pow, eq_div_iff hh.ne', mul_assoc, hℓ2, mul_one]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul, hμℓ]
  push_cast
  field_simp

/-- The cell sum `∑_U (1 + ρ_{yU})⁻⁴ ≤ 16(1 + κ₊)⁴/min(κ₋, 1)²` used in the block summation
after (40.5) [ct:fixednorm]. -/
private lemma drift_cellsum (hκ : 0 < κm) (hκp : 0 ≤ κp) (hh : 0 < d.h) (hh1 : d.h ≤ 1)
    (hhL : 1 / d.h ≤ (L : ℝ) ^ 2) (hG : G.Comparable κm κp (ellOf d)) (y : Site L) :
    ∑ U, 1 / (1 + rhoSet d (cellSet G U) y) ^ 4 ≤ 16 * (1 + κp) ^ 4 / min κm 1 ^ 2 := by
  simp only [one_div]
  have hl2 := drift_lat2 d hh hh1 y
  simp only [one_div] at hl2
  obtain ⟨hℓ0, hℓL, hℓs⟩ := drift_ell d hh hhL
  set F : Fin G.k₁ × Fin G.k₂ → ℝ := fun U => ((1 + rhoSet d (cellSet G U) y) ^ 4)⁻¹ with hFdef
  have hcard : ∀ U, 0 < ((cellSet G U).card : ℝ) := fun U => by
    exact_mod_cast (drift_cell_nonempty G hG hℓ0.le hℓL U).card_pos
  have e : ∑ U, F U = ∑ b, F (G.cell b) / ((cellSet G (G.cell b)).card : ℝ) := by
    rw [← Finset.sum_fiberwise Finset.univ G.cell
      (fun b => F (G.cell b) / ((cellSet G (G.cell b)).card : ℝ))]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => F U / ((cellSet G U).card : ℝ))
      (fun b hb => by rw [(Finset.mem_filter.1 hb).2])]
    rw [Finset.sum_const, nsmul_eq_mul]
    change F U = ((cellSet G U).card : ℝ) * (F U / ((cellSet G U).card : ℝ))
    have := (hcard U).ne'
    field_simp
  have hrs : ∀ U, 0 ≤ rhoSet d (cellSet G U) y := fun U => by
    have hne := drift_cell_nonempty G hG hℓ0.le hℓL U
    obtain ⟨b', -, heq⟩ := Finset.exists_mem_eq_inf' hne (d.rho y)
    simp only [rhoSet, hne, ↓reduceDIte, heq]
    exact drift_rho_nonneg d y b'
  have hF : ∀ b, F (G.cell b) ≤ (1 + κp) ^ 4 * ((1 + d.rho y b) ^ 4)⁻¹ := by
    intro b
    have hne := drift_cell_nonempty G hG hℓ0.le hℓL (G.cell b)
    obtain ⟨b', hb', heq⟩ := Finset.exists_mem_eq_inf' hne (d.rho y)
    have hr : rhoSet d (cellSet G (G.cell b)) y = d.rho y b' := by
      simp only [rhoSet, hne, ↓reduceDIte, heq]
    have hcb : G.cell b' = G.cell b := (Finset.mem_filter.1 hb').2
    have h1 := drift_rho_tri d y b' b
    have h2 := drift_cell_rho d G hh hhL hG b' b hcb
    have h0 := drift_rho_nonneg d y b'
    have h3 : 1 + d.rho y b ≤ (1 + κp) * (1 + d.rho y b') := by nlinarith
    have h4 : (1 + d.rho y b) ^ 4 ≤ (1 + κp) ^ 4 * (1 + d.rho y b') ^ 4 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith [drift_rho_nonneg d y b]) h3 4
    have hp : 0 < (1 + d.rho y b') ^ 4 := by positivity
    have hp' : 0 < (1 + d.rho y b) ^ 4 := pow_pos (by linarith [drift_rho_nonneg d y b]) 4
    simp only [hFdef, hr]
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hp hp']
    linarith
  have hμ : 0 < min κm 1 := lt_min hκ one_pos
  have hℓ2 : ellOf d ^ 2 * d.h = 1 := by
    rw [← Real.sq_sqrt hh.le, ← mul_pow, hℓs, one_pow]
  have hb : ∀ b, F (G.cell b) / ((cellSet G (G.cell b)).card : ℝ) ≤
      (1 + κp) ^ 4 * ((1 + d.rho y b) ^ 4)⁻¹ / (min κm 1 * ellOf d) ^ 2 := by
    intro b
    refine div_le_div₀ (by positivity) (hF b) (pow_pos (mul_pos hμ hℓ0) 2)
      (drift_cell_card G hG hκ hℓ0.le hℓL b)
  rw [e]
  calc ∑ b, F (G.cell b) / ((cellSet G (G.cell b)).card : ℝ) ≤
      ∑ b, (1 + κp) ^ 4 * ((1 + d.rho y b) ^ 4)⁻¹ / (min κm 1 * ellOf d) ^ 2 :=
        Finset.sum_le_sum fun b _ => hb b
    _ = (1 + κp) ^ 4 / (min κm 1 * ellOf d) ^ 2 * ∑ b, ((1 + d.rho y b) ^ 4)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
    _ ≤ (1 + κp) ^ 4 / (min κm 1 * ellOf d) ^ 2 * (16 / d.h) :=
        mul_le_mul_of_nonneg_left hl2 (by positivity)
    _ = 16 * (1 + κp) ^ 4 / min κm 1 ^ 2 := by
        have hμℓ : (min κm 1 * ellOf d) ^ 2 = min κm 1 ^ 2 / d.h := by
          rw [mul_pow, eq_div_iff hh.ne', mul_assoc, hℓ2, mul_one]
        rw [hμℓ]
        field_simp

end Planar2

/-- `(1 + ρ)^N ≤ 2^N(1 + ρ^N)` for `ρ ≥ 0`. -/
private lemma drift_pow_split (r : ℝ) (hr : 0 ≤ r) (N : ℕ) :
    (1 + r) ^ N ≤ 2 ^ N * (1 + r ^ N) := by
  rcases le_total r 1 with h | h
  · calc (1 + r) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      _ ≤ 2 ^ N * (1 + r ^ N) := by
          have : 0 ≤ r ^ N := pow_nonneg hr N
          nlinarith [pow_pos (two_pos (α := ℝ)) N]
  · calc (1 + r) ^ N ≤ (2 * r) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      _ = 2 ^ N * r ^ N := mul_pow 2 r N
      _ ≤ 2 ^ N * (1 + r ^ N) := by nlinarith [pow_pos (two_pos (α := ℝ)) N]

section Moments

variable (d : RespData L)

/-- The weighted fourth-row bound `∑_b (1 + ρ_ab)^{4n}|Q_ab|² ≤ 2^{4n}(J₀ + J_{2n})hy_a²`. -/
private lemma drift_mom2 (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a) (n : ℕ)
    (a : Site L) :
    ∑ b, (1 + d.rho a b) ^ (4 * n) * ‖analyticQ d.G d.β a b‖ ^ 2 ≤
      2 ^ (4 * n) * (d.J 0 + d.J (2 * n)) * (d.h * d.y a ^ 2) := by
  have h0 := drift_J_row d hm hβ hy 0 a
  have h1 := drift_J_row d hm hβ hy (2 * n) a
  simp only [mul_zero, pow_zero, one_mul] at h0
  rw [show 2 * (2 * n) = 4 * n by ring] at h1
  calc ∑ b, (1 + d.rho a b) ^ (4 * n) * ‖analyticQ d.G d.β a b‖ ^ 2 ≤
      ∑ b, 2 ^ (4 * n) * (‖analyticQ d.G d.β a b‖ ^ 2 +
        d.rho a b ^ (4 * n) * ‖analyticQ d.G d.β a b‖ ^ 2) := by
        refine Finset.sum_le_sum fun b _ => ?_
        have := drift_pow_split (d.rho a b) (drift_rho_nonneg d a b) (4 * n)
        nlinarith [sq_nonneg ‖analyticQ d.G d.β a b‖]
    _ = 2 ^ (4 * n) * ((∑ b, ‖analyticQ d.G d.β a b‖ ^ 2) +
        ∑ b, d.rho a b ^ (4 * n) * ‖analyticQ d.G d.β a b‖ ^ 2) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 ^ (4 * n) * (d.J 0 * (d.h * d.y a ^ 2) + d.J (2 * n) * (d.h * d.y a ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add h0 h1) (by positivity)
    _ = 2 ^ (4 * n) * (d.J 0 + d.J (2 * n)) * (d.h * d.y a ^ 2) := by ring

/-- The first moment of the sub-Markov walk `∑_b |Q_ab|y_b(1 + ρ_ab)^p ≤ y_a√(K_m K_P)` for
`2p + 4 ≤ 4n`, from the fourth-row bound and the planar sum (Cauchy–Schwarz in §40.5). -/
private lemma drift_mom1 (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a) (n p : ℕ)
    (hp : 2 * p + 4 ≤ 4 * n) {Km KP : ℝ} (hKm0 : 0 ≤ Km)
    (hKm : ∀ a, ∑ b, (1 + d.rho a b) ^ (4 * n) * ‖analyticQ d.G d.β a b‖ ^ 2 ≤
      Km * (d.h * d.y a ^ 2))
    (hKP : ∀ a, ∑ b, d.mass b * (1 / (1 + d.rho a b) ^ 4) ≤ KP) (a : Site L) :
    ∑ b, ‖analyticQ d.G d.β a b‖ * d.y b * (1 + d.rho a b) ^ p ≤
      d.y a * Real.sqrt (Km * KP) := by
  have hh : 0 < d.h := div_pos hβ hm
  have hr1 : ∀ b, 1 ≤ 1 + d.rho a b := fun b => by linarith [drift_rho_nonneg d a b]
  have e : ∀ b, ‖analyticQ d.G d.β a b‖ * d.y b * (1 + d.rho a b) ^ p =
      (‖analyticQ d.G d.β a b‖ * (1 + d.rho a b) ^ (p + 2)) *
        (d.y b * ((1 + d.rho a b) ^ 2)⁻¹) := by
    intro b
    have : 1 + d.rho a b ≠ 0 := by linarith [hr1 b]
    rw [pow_add]
    field_simp
  rw [Finset.sum_congr rfl fun b _ => e b]
  refine (drift_cs _ _).trans ?_
  have hA : ∑ b, (‖analyticQ d.G d.β a b‖ * (1 + d.rho a b) ^ (p + 2)) ^ 2 ≤
      Km * (d.h * d.y a ^ 2) := by
    refine le_trans (Finset.sum_le_sum fun b _ => ?_) (hKm a)
    rw [mul_pow, ← pow_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (hr1 b) (by omega)) (sq_nonneg _)
  have hB : ∑ b, (d.y b * ((1 + d.rho a b) ^ 2)⁻¹) ^ 2 ≤ KP / d.h := by
    rw [le_div_iff₀ hh, Finset.sum_mul]
    have hKP' : ∑ b, d.mass b * ((1 + d.rho a b) ^ 4)⁻¹ ≤ KP := by
      simpa only [one_div] using hKP a
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)) hKP'
    simp only [RespData.mass]
    rw [mul_pow, inv_pow, ← pow_mul]
    ring
  have hya := hy a
  calc Real.sqrt (∑ b, (‖analyticQ d.G d.β a b‖ * (1 + d.rho a b) ^ (p + 2)) ^ 2) *
      Real.sqrt (∑ b, (d.y b * ((1 + d.rho a b) ^ 2)⁻¹) ^ 2) ≤
      Real.sqrt (Km * (d.h * d.y a ^ 2)) * Real.sqrt (KP / d.h) :=
        mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = d.y a * Real.sqrt (Km * KP) := by
        rw [← Real.sqrt_mul (by positivity : 0 ≤ Km * (d.h * d.y a ^ 2))]
        rw [show Km * (d.h * d.y a ^ 2) * (KP / d.h) = d.y a ^ 2 * (Km * KP) by field_simp]
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hya.le]

end Moments

/-- `OpNormLe` is monotone in the bound. -/
private lemma drift_op_mono {A : Matrix (Site L) (Site L) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (hA : OpNormLe A s) : OpNormLe A t := fun x =>
  (hA x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The ratio bound `|s_a²/s_b² − 1| ≤ 2(1 + u)²/R` for `s_a, s_b ≥ 1`, `|s_a − s_b| ≤ u/R`,
`R ≥ 1`. -/
private lemma drift_wratio (u sa sb R : ℝ) (hR : 1 ≤ R) (hu : 0 ≤ u) (ha : 1 ≤ sa)
    (hb : 1 ≤ sb) (hab : |sa - sb| ≤ u / R) :
    |sa ^ 2 / sb ^ 2 - 1| ≤ 2 * (1 + u) ^ 2 / R := by
  have hR0 : 0 < R := by linarith
  have hb2 : 0 < sb ^ 2 := by positivity
  have huR : u / R ≤ u := div_le_self hu hR
  have hsa : sa ≤ sb + u := by linarith [(abs_le.1 hab).2]
  have h1 : |sa ^ 2 - sb ^ 2| = |sa - sb| * (sa + sb) := by
    rw [sq_sub_sq, abs_mul, abs_of_pos (by linarith : 0 < sa + sb), mul_comm]
  have h2 : sa + sb ≤ (2 + u) * sb ^ 2 := by
    have e1 : sb ≤ sb ^ 2 := by nlinarith
    have e2 : u ≤ u * sb ^ 2 := le_mul_of_one_le_right hu (by nlinarith)
    nlinarith
  have h3 : |sa ^ 2 - sb ^ 2| ≤ u / R * ((2 + u) * sb ^ 2) := by
    rw [h1]
    exact mul_le_mul hab h2 (by linarith) (div_nonneg hu hR0.le)
  rw [div_sub_one hb2.ne', abs_div, abs_of_pos hb2, div_le_iff₀ hb2]
  refine h3.trans ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hR0]
  nlinarith [sq_nonneg sb]

/-- The supremum-norm bound on `𝒮` in (40.10) [ct:drift], by a Combes–Thomas estimate at the
scale `Rℓ`: `∑_z |𝒮_xz| ≤ 1 + 2R²√(K_mK_P)/(1 − q)` once `2K_I/R ≤ (1 − q)/2`. -/
private lemma drift_conj6 (d : RespData L) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (hsym : ∀ a b, d.G a b = d.G b a) {q : ℝ} (hq : 0 ≤ q ∧ q < 1)
    (hQ : OpNormLe (analyticQ d.G d.β) q) (n : ℕ) (hn : 1 ≤ n) {Km KP KI R : ℝ}
    (hKm0 : 0 ≤ Km) (hR : 1 ≤ R)
    (hKm : ∀ a, ∑ b, (1 + d.rho a b) ^ (4 * n) * ‖analyticQ d.G d.β a b‖ ^ 2 ≤
      Km * (d.h * d.y a ^ 2))
    (hKP : ∀ a, ∑ b, d.mass b * (1 / (1 + d.rho a b) ^ 4) ≤ KP)
    (hKI : ∀ a, ∑ b, ‖analyticQ d.G d.β a b‖ * d.y b * (1 + d.rho a b) ^ 2 ≤ d.y a * KI)
    (hε : 2 * KI / R ≤ (1 - q) / 2) (x : Site L) :
    ∑ z, ‖d.S x z‖ ≤ 1 + 2 * R ^ 2 * Real.sqrt (Km * KP) / (1 - q) := by
  set Q := analyticQ d.G d.β with hQdef
  have hu := drift_det hq hQ
  have hh : 0 < d.h := div_pos hβ hm
  have hR0 : 0 < R := by linarith
  have hKI0 : 0 ≤ KI := by
    have h := hKI x
    have h0 : 0 ≤ ∑ b, ‖Q x b‖ * d.y b * (1 + d.rho x b) ^ 2 :=
      Finset.sum_nonneg fun b _ => mul_nonneg (mul_nonneg (norm_nonneg _) (hy b).le) (sq_nonneg _)
    by_contra hc
    push Not at hc
    nlinarith [hy x]
  set r : Site L → ℂ := fun t => Q x t with hr
  set Y : Site L → ℂ := (1 - Q)⁻¹ *ᵥ r with hYdef
  have hY : Y = r + Q *ᵥ Y := by
    rw [hYdef]
    conv_lhs => rw [drift_St_left d hu]
    rw [add_mulVec, one_mulVec, ← mulVec_mulVec]
  set w : Site L → ℝ := fun a => (1 + d.rho x a / R) ^ 2 with hw
  have hs1 : ∀ a, 1 ≤ 1 + d.rho x a / R := fun a => by
    have := div_nonneg (drift_rho_nonneg d x a) hR0.le
    linarith
  have hw1 : ∀ a, 1 ≤ w a := fun a => one_le_pow₀ (hs1 a)
  have hw0 : ∀ a, (w a : ℂ) ≠ 0 := fun a =>
    Complex.ofReal_ne_zero.2 (by linarith [hw1 a])
  set K : Matrix (Site L) (Site L) ℂ :=
    Matrix.of fun a b => Q a b * (((w a / w b - 1 : ℝ)) : ℂ) with hK
  set Qw : Matrix (Site L) (Site L) ℂ := Q + K with hQw
  have hwY : (fun a => (w a : ℂ) * Y a) = (fun a => (w a : ℂ) * r a) +
      Qw *ᵥ (fun a => (w a : ℂ) * Y a) := by
    funext a
    have hYa := congrFun hY a
    simp only [Pi.add_apply] at hYa ⊢
    rw [hYa, mul_add]
    congr 1
    simp only [hQw, hK, mulVec, dotProduct, Matrix.add_apply, of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := hw0 b
    push_cast
    field_simp
    ring
  -- the commutator is small
  have hKop : OpNormLe K (2 * KI / R) := by
    refine drift_schur K d.y (fun a b => ‖Q a b‖ * (2 * (1 + d.rho a b) ^ 2 / R) /
      (d.y a * d.y b)) _ (fun a => (hy a).le) (fun a b => by
        have := hy a; have := hy b; positivity) (fun a b => ?_) (fun a b => ?_) (fun a => ?_)
    · have hQs : Q b a = Q a b := by
        have := congrFun (congrFun (drift_Q_symm d hsym) a) b
        simpa only [transpose_apply, hQdef] using this
      rw [hQs, drift_rho_comm d b a]
      ring
    · have hab : |(1 + d.rho x a / R) - (1 + d.rho x b / R)| ≤ d.rho a b / R := by
        rw [show (1 + d.rho x a / R) - (1 + d.rho x b / R) = (d.rho x a - d.rho x b) / R by ring,
          abs_div, abs_of_pos hR0]
        refine div_le_div_of_nonneg_right ?_ hR0.le
        rw [abs_le]
        constructor
        · have := drift_rho_tri d x a b
          have := drift_rho_comm d a b
          linarith [drift_rho_tri d x a b, drift_rho_tri d x b a, drift_rho_comm d a b]
        · linarith [drift_rho_tri d x a b, drift_rho_tri d x b a, drift_rho_comm d a b]
      have hrat := drift_wratio (d.rho a b) _ _ R hR (drift_rho_nonneg d a b) (hs1 a) (hs1 b) hab
      have hya := hy a
      have hyb := hy b
      simp only [hK, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖Q a b‖ * |w a / w b - 1| ≤ ‖Q a b‖ * (2 * (1 + d.rho a b) ^ 2 / R) :=
            mul_le_mul_of_nonneg_left hrat (norm_nonneg _)
        _ = d.y a * d.y b * (‖Q a b‖ * (2 * (1 + d.rho a b) ^ 2 / R) / (d.y a * d.y b)) := by
            field_simp
    · have hya := hy a
      calc ∑ b, d.y b ^ 2 * (‖Q a b‖ * (2 * (1 + d.rho a b) ^ 2 / R) / (d.y a * d.y b)) =
          2 / R / d.y a * ∑ b, ‖Q a b‖ * d.y b * (1 + d.rho a b) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            have := hy b
            field_simp
        _ ≤ 2 / R / d.y a * (d.y a * KI) :=
            mul_le_mul_of_nonneg_left (hKI a) (by positivity)
        _ = 2 * KI / R := by field_simp
  have hQwop : OpNormLe Qw ((1 + q) / 2) := by
    have hKI' : 0 ≤ 2 * KI / R := div_nonneg (mul_nonneg zero_le_two hKI0) hR0.le
    exact drift_op_mono (add_nonneg hq.1 hKI') (by linarith) (drift_op_add hq.1 hKI' hQ hKop)
  have hsolve := drift_solve (t := (1 + q) / 2) ⟨by linarith, by linarith⟩ hQwop hwY
  have hwr : ∑ a, ‖(w a : ℂ) * r a‖ ^ 2 ≤ Km * (d.h * d.y x ^ 2) := by
    refine le_trans (Finset.sum_le_sum fun a _ => ?_) (hKm x)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hw1 a]), mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h1 : w a ≤ (1 + d.rho x a) ^ 2 := by
      refine pow_le_pow_left₀ (by linarith [hs1 a]) ?_ 2
      have := div_le_self (drift_rho_nonneg d x a) hR
      linarith
    calc w a ^ 2 ≤ ((1 + d.rho x a) ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith [hw1 a]) h1 2
      _ = (1 + d.rho x a) ^ 4 := by ring
      _ ≤ (1 + d.rho x a) ^ (4 * n) :=
          pow_le_pow_right₀ (by linarith [drift_rho_nonneg d x a]) (by omega)
  have hwpos : ∀ z, 0 < w z := fun z => by linarith [hw1 z]
  have hyw : ∑ z, (d.y z / w z) ^ 2 ≤ R ^ 4 * (KP / d.h) := by
    have hpt : ∀ z, (d.y z / w z) ^ 2 ≤
        R ^ 4 / d.h * (d.mass z * ((1 + d.rho x z) ^ 4)⁻¹) := by
      intro z
      have hp : 0 < 1 + d.rho x z := by linarith [drift_rho_nonneg d x z]
      have h1 : 1 + d.rho x z ≤ R * (1 + d.rho x z / R) := by
        rw [mul_add, mul_one, mul_div_cancel₀ _ hR0.ne']
        linarith
      have h2 : (1 + d.rho x z) ^ 4 ≤ R ^ 4 * w z ^ 2 := by
        calc (1 + d.rho x z) ^ 4 ≤ (R * (1 + d.rho x z / R)) ^ 4 :=
              pow_le_pow_left₀ hp.le h1 4
          _ = R ^ 4 * w z ^ 2 := by rw [hw]; ring
      have e : R ^ 4 / d.h * (d.mass z * ((1 + d.rho x z) ^ 4)⁻¹) =
          d.y z ^ 2 * (R ^ 4 * w z ^ 2 / (1 + d.rho x z) ^ 4) / w z ^ 2 := by
        simp only [RespData.mass]
        have := hwpos z
        field_simp
      rw [e, div_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact le_mul_of_one_le_right (sq_nonneg _) ((one_le_div (by positivity)).2 h2)
    calc ∑ z, (d.y z / w z) ^ 2 ≤ ∑ z, R ^ 4 / d.h * (d.mass z * ((1 + d.rho x z) ^ 4)⁻¹) :=
          Finset.sum_le_sum fun z _ => hpt z
      _ ≤ R ^ 4 / d.h * KP := by
          rw [← Finset.mul_sum]
          have hKP' : ∑ b, d.mass b * ((1 + d.rho x b) ^ 4)⁻¹ ≤ KP := by
            simpa only [one_div] using hKP x
          exact mul_le_mul_of_nonneg_left hKP' (by positivity)
      _ = R ^ 4 * (KP / d.h) := by ring
  have h1q : 0 < 1 - q := by linarith
  have hYy : ∑ z, ‖Y z‖ * d.y z ≤ d.y x * (2 * R ^ 2 * Real.sqrt (Km * KP) / (1 - q)) := by
    have e : ∀ z, ‖Y z‖ * d.y z = ‖(w z : ℂ) * Y z‖ * (d.y z / w z) := by
      intro z
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hwpos z)]
      have := hwpos z
      field_simp
    rw [Finset.sum_congr rfl fun z _ => e z]
    refine (drift_cs _ _).trans ?_
    have hA : ∑ a, ‖(w a : ℂ) * Y a‖ ^ 2 ≤ (2 / (1 - q)) ^ 2 * (Km * (d.h * d.y x ^ 2)) := by
      refine hsolve.trans ?_
      rw [show (1 - (1 + q) / 2) = (1 - q) / 2 by ring, inv_div]
      exact mul_le_mul_of_nonneg_left hwr (sq_nonneg _)
    have hyx := hy x
    calc Real.sqrt (∑ z, ‖(w z : ℂ) * Y z‖ ^ 2) * Real.sqrt (∑ z, (d.y z / w z) ^ 2) ≤
        Real.sqrt ((2 / (1 - q)) ^ 2 * (Km * (d.h * d.y x ^ 2))) *
          Real.sqrt (R ^ 4 * (KP / d.h)) :=
          mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hyw) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = d.y x * (2 * R ^ 2 * Real.sqrt (Km * KP) / (1 - q)) := by
          rw [← Real.sqrt_mul (by positivity)]
          rw [show (2 / (1 - q)) ^ 2 * (Km * (d.h * d.y x ^ 2)) * (R ^ 4 * (KP / d.h)) =
              (d.y x * (2 * R ^ 2 / (1 - q))) ^ 2 * (Km * KP) by field_simp]
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
          ring
  have hSx : ∀ z, ‖d.S x z‖ = ‖(1 - Q)⁻¹ x z‖ * d.y z / d.y x := by
    intro z
    rw [drift_S_apply d hy hu, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by have := hy x; positivity),
      abs_of_pos (hy z)]
    ring
  have hSt : ∀ z, ‖(1 - Q)⁻¹ x z‖ ≤ (if x = z then 1 else 0) + ‖Y z‖ := by
    intro z
    have e : (1 - Q)⁻¹ x z = (1 : Matrix (Site L) (Site L) ℂ) x z + Y z := by
      conv_lhs => rw [drift_St_left d hu]
      rw [Matrix.add_apply]
      congr 1
      simp only [hYdef, hr, Matrix.mul_apply, mulVec, dotProduct]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [drift_St_symm d hsym t z]
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have hyx := hy x
  calc ∑ z, ‖d.S x z‖ = (∑ z, ‖(1 - Q)⁻¹ x z‖ * d.y z) / d.y x := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun z _ => hSx z
    _ ≤ (∑ z, ((if x = z then 1 else 0) * d.y z + ‖Y z‖ * d.y z)) / d.y x := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ => ?_) hyx.le
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (hSt z) (hy z).le
    _ ≤ (d.y x + d.y x * (2 * R ^ 2 * Real.sqrt (Km * KP) / (1 - q))) / d.y x := by
        refine div_le_div_of_nonneg_right ?_ hyx.le
        rw [Finset.sum_add_distrib]
        have e : ∑ z, (if x = z then (1 : ℝ) else 0) * d.y z = d.y x := by
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [e]
        linarith
    _ = 1 + 2 * R ^ 2 * Real.sqrt (Km * KP) / (1 - q) := by
        field_simp

/-- `OpNormLe` is submultiplicative. -/
private lemma drift_op_mul {A B : Matrix (Site L) (Site L) ℂ} {s t : ℝ} (hA : OpNormLe A s)
    (hB : OpNormLe B t) : OpNormLe (A * B) (s * t) := by
  intro x
  rw [← mulVec_mulVec]
  calc ∑ a, ‖(A *ᵥ (B *ᵥ x)) a‖ ^ 2 ≤ s ^ 2 * ∑ a, ‖(B *ᵥ x) a‖ ^ 2 := hA _
    _ ≤ s ^ 2 * (t ^ 2 * ∑ a, ‖x a‖ ^ 2) := mul_le_mul_of_nonneg_left (hB x) (sq_nonneg s)
    _ = (s * t) ^ 2 * ∑ a, ‖x a‖ ^ 2 := by ring

section State3

variable (d : RespData L)

/-- `(1 − Q)⁻¹` has operator norm `≤ (1 − q)⁻¹`. -/
private lemma drift_St_op {q : ℝ} (hq : 0 ≤ q ∧ q < 1) (hQ : OpNormLe (analyticQ d.G d.β) q) :
    OpNormLe (1 - analyticQ d.G d.β)⁻¹ (1 - q)⁻¹ := fun x => drift_inv_bound hq hQ x

/-- The row bound `∑_b |(𝒮̃² − 1)_ab|² ≤ K_E² J₀ h y_a²`, `K_E = (1 − q)⁻² + (1 − q)⁻¹`, from
`𝒮̃² − 1 = Q𝒮̃(𝒮̃ + 1)` (the step `𝒮² − 1 = 𝒬𝒮(𝒮 + 1)` of §40.5). -/
private lemma drift_E_row (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hsym : ∀ a b, d.G a b = d.G b a) {q : ℝ} (hq : 0 ≤ q ∧ q < 1)
    (hQ : OpNormLe (analyticQ d.G d.β) q) (a : Site L) :
    ∑ b, ‖((1 - analyticQ d.G d.β)⁻¹ * (1 - analyticQ d.G d.β)⁻¹ - 1) a b‖ ^ 2 ≤
      ((1 - q)⁻¹ ^ 2 + (1 - q)⁻¹) ^ 2 * (d.J 0 * (d.h * d.y a ^ 2)) := by
  have hu := drift_det hq hQ
  set Q := analyticQ d.G d.β with hQdef
  set St := (1 - Q)⁻¹ with hSt
  set M := St * St + St with hM
  have hs0 : 0 ≤ (1 - q)⁻¹ := inv_nonneg.2 (by linarith)
  have hMop : OpNormLe M ((1 - q)⁻¹ ^ 2 + (1 - q)⁻¹) := by
    have h1 : OpNormLe (St * St) ((1 - q)⁻¹ ^ 2) := by
      rw [sq]
      exact drift_op_mul (drift_St_op d hq hQ) (drift_St_op d hq hQ)
    exact drift_op_add (sq_nonneg _) hs0 h1 (drift_St_op d hq hQ)
  have hE : St * St - 1 = Q * M := by
    have h1 : St = 1 + Q * St := drift_St_left d hu
    calc St * St - 1 = (St - 1) * (St + 1) := by noncomm_ring
      _ = Q * St * (St + 1) := by
          congr 1
          nth_rewrite 1 [h1]
          abel
      _ = Q * M := by rw [hM, Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_one]
  have hSts : ∀ i j, St i j = St j i := fun i j => drift_St_symm d hsym i j
  have hMs : ∀ t b, M t b = M b t := by
    intro t b
    simp only [hM, Matrix.add_apply, Matrix.mul_apply]
    rw [hSts t b]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hSts t z, hSts z b]
    ring
  set r : Site L → ℂ := fun t => Q a t with hr
  have e : ∀ b, (St * St - 1) a b = (M *ᵥ r) b := by
    intro b
    rw [hE, Matrix.mul_apply]
    simp only [mulVec, dotProduct, hr]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hMs]
    ring
  simp_rw [e]
  refine (hMop r).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have := drift_J_row d hm hβ hy 0 a
  simpa only [mul_zero, pow_zero, one_mul, hr] using this

/-- `(𝒮̃² − 1)` is symmetric. -/
private lemma drift_E_symm (hsym : ∀ a b, d.G a b = d.G b a) (a b : Site L) :
    ((1 - analyticQ d.G d.β)⁻¹ * (1 - analyticQ d.G d.β)⁻¹ - 1) a b =
      ((1 - analyticQ d.G d.β)⁻¹ * (1 - analyticQ d.G d.β)⁻¹ - 1) b a := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply]
  congr 1
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [drift_St_symm d hsym a z, drift_St_symm d hsym z b]
    ring
  · by_cases h : a = b
    · rw [h]
    · simp only [h, Ne.symm h, ite_false]

/-- The weighted drift bound behind (40.10) [ct:drift]: for weights with
`ω_a/ω_b ≤ (1 + ρ_ab)^{k'}`, `‖[ω]B[ω]⁻¹‖ ≤ (K_mK_P)^{1/4}K_E J₀^{1/2}/√𝔪`, by the Schur test
with the vector `y` (§40.5). -/
private lemma drift_Bw (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hsym : ∀ a b, d.G a b = d.G b a) {q : ℝ} (hq : 0 ≤ q ∧ q < 1)
    (hQ : OpNormLe (analyticQ d.G d.β) q) (n k' : ℕ) (hk : 4 * k' + 4 ≤ 4 * n)
    {Km KP J0 : ℝ} (hKm0 : 0 ≤ Km)
    (hKm : ∀ a, ∑ b, (1 + d.rho a b) ^ (4 * n) * ‖analyticQ d.G d.β a b‖ ^ 2 ≤
      Km * (d.h * d.y a ^ 2))
    (hKP : ∀ a, ∑ b, d.mass b * (1 / (1 + d.rho a b) ^ 4) ≤ KP) (hJ : d.J 0 ≤ J0)
    (ω : Site L → ℝ) (hω : ∀ a, 0 < ω a) (hωr : ∀ a b, ω a / ω b ≤ (1 + d.rho a b) ^ k') :
    OpNormLe (diagonal (fun a => ((ω a : ℝ) : ℂ)) * d.B * diagonal (fun a => (((ω a)⁻¹ : ℝ) : ℂ)))
      (Real.sqrt (Real.sqrt (Km * KP)) * ((1 - q)⁻¹ ^ 2 + (1 - q)⁻¹) * Real.sqrt J0 /
        Real.sqrt d.m) := by
  have hu := drift_det hq hQ
  have hh : 0 < d.h := div_pos hβ hm
  set Q := analyticQ d.G d.β with hQdef
  set E := (1 - Q)⁻¹ * (1 - Q)⁻¹ - 1 with hEdef
  set KE := (1 - q)⁻¹ ^ 2 + (1 - q)⁻¹ with hKE
  have hKE0 : 0 ≤ KE := by have : 0 ≤ (1 - q)⁻¹ := inv_nonneg.2 (by linarith); positivity
  have hJ0 : 0 ≤ d.J 0 := drift_J_nonneg d hm hβ hy 0
  set M : Site L → Site L → ℝ := fun a b => ‖d.G a b‖ * ‖E a b‖ * (1 + d.rho a b) ^ k' /
    (d.y a * d.y b * Real.sqrt (d.y a * d.y b)) with hMdef
  refine drift_schur _ d.y M _ (fun a => (hy a).le) (fun a b => ?_) (fun a b => ?_)
    (fun a b => ?_) (fun a => ?_)
  · have := hy a; have := hy b
    have := drift_rho_nonneg d a b
    positivity
  · have hEs : ∀ i j, E i j = E j i := fun i j => drift_E_symm d hsym i j
    simp only [hMdef]
    rw [hsym a b, hEs a b, drift_rho_comm d a b, mul_comm (d.y a) (d.y b)]
  · have hya := hy a
    have hyb := hy b
    rw [mul_diagonal, diagonal_mul, drift_B_eq d hm hβ hy hu hsym]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hω a),
      abs_of_pos (inv_pos.2 (hω b)), abs_of_pos (inv_pos.2 (mul_pos (Real.sqrt_pos.2 hya)
        (Real.sqrt_pos.2 hyb)))]
    have hr := hωr a b
    have hsq : Real.sqrt (d.y a) * Real.sqrt (d.y b) = Real.sqrt (d.y a * d.y b) :=
      (Real.sqrt_mul hya.le _).symm
    have hs : 0 < Real.sqrt (d.y a * d.y b) := Real.sqrt_pos.2 (mul_pos hya hyb)
    rw [hsq]
    have e : ω a * (‖d.G a b‖ * ‖E a b‖ * (Real.sqrt (d.y a * d.y b))⁻¹) * (ω b)⁻¹ =
        ω a / ω b * (‖d.G a b‖ * ‖E a b‖ / Real.sqrt (d.y a * d.y b)) := by
      field_simp
    rw [e]
    calc ω a / ω b * (‖d.G a b‖ * ‖E a b‖ / Real.sqrt (d.y a * d.y b)) ≤
        (1 + d.rho a b) ^ k' * (‖d.G a b‖ * ‖E a b‖ / Real.sqrt (d.y a * d.y b)) :=
          mul_le_mul_of_nonneg_right hr (by positivity)
      _ = d.y a * d.y b * M a b := by
          simp only [hMdef]
          field_simp
  · have hya := hy a
    -- `|G_ab| = √(|Q_ab|/β)`
    have hG : ∀ b, ‖d.G a b‖ = Real.sqrt (‖Q a b‖) / Real.sqrt d.β := by
      intro b
      rw [hQdef, drift_normQ d hβ.le, Real.sqrt_mul hβ.le, Real.sqrt_sq (norm_nonneg _)]
      field_simp
    have e : ∀ b, d.y b ^ 2 * M a b = (d.y a * Real.sqrt (d.y a) * Real.sqrt d.β)⁻¹ *
        (Real.sqrt (‖Q a b‖ * d.y b * (1 + d.rho a b) ^ (2 * k')) * ‖E a b‖) := by
      intro b
      have hyb := hy b
      have hp : 0 ≤ (1 + d.rho a b) := by linarith [drift_rho_nonneg d a b]
      simp only [hMdef]
      rw [hG b, Real.sqrt_mul (mul_nonneg (norm_nonneg _) hyb.le), Real.sqrt_mul (norm_nonneg _),
        pow_mul', Real.sqrt_sq (pow_nonneg hp _), Real.sqrt_mul hya.le]
      have := Real.sqrt_pos.2 hya
      have := Real.sqrt_pos.2 hyb
      have := Real.sqrt_pos.2 hβ
      have hb2 : Real.sqrt (d.y b) ^ 2 = d.y b := Real.sq_sqrt hyb.le
      field_simp
      rw [hb2]
      ring
    rw [Finset.sum_congr rfl fun b _ => e b, ← Finset.mul_sum]
    have h1 : ∑ b, Real.sqrt (‖Q a b‖ * d.y b * (1 + d.rho a b) ^ (2 * k')) * ‖E a b‖ ≤
        Real.sqrt (d.y a * Real.sqrt (Km * KP)) * (KE * Real.sqrt (J0 * (d.h * d.y a ^ 2))) := by
      refine (drift_cs _ _).trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      · refine Real.sqrt_le_sqrt (le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
          (drift_mom1 d hm hβ hy n (2 * k') (by omega) hKm0 hKm hKP a))
        rw [Real.sq_sqrt]
        have := hy b
        have := drift_rho_nonneg d a b
        positivity
      · rw [← Real.sqrt_sq hKE0, ← Real.sqrt_mul (sq_nonneg _)]
        refine Real.sqrt_le_sqrt ((drift_E_row d hm hβ hy hsym hq hQ a).trans ?_)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJ (by positivity))
          (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
    have hJ0' : 0 ≤ J0 := hJ0.trans hJ
    rw [Real.sqrt_mul hya.le, Real.sqrt_mul hJ0', Real.sqrt_mul hh.le, Real.sqrt_sq hya.le]
    have hsh : Real.sqrt d.h * Real.sqrt d.m = Real.sqrt d.β := by
      rw [← Real.sqrt_mul hh.le, RespData.h, div_mul_cancel₀ _ hm.ne']
    have := Real.sqrt_pos.2 hya
    have := Real.sqrt_pos.2 hβ
    have := Real.sqrt_pos.2 hm
    rw [← hsh]
    field_simp

end State3

/-- `t^{1/4} = √√t` for `t ≥ 0`. -/
private lemma drift_rp14 (t : ℝ) (ht : 0 ≤ t) : t ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt t) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht]
  norm_num

/-- `t^{3/4} = √t·√√t` for `t ≥ 0`. -/
private lemma drift_rp34 (t : ℝ) (ht : 0 ≤ t) :
    t ^ (1 / (4 / 3) : ℝ) = Real.sqrt t * Real.sqrt (Real.sqrt t) := by
  rw [← drift_rp14 t ht, Real.sqrt_eq_rpow, ← Real.rpow_add' ht (by norm_num)]
  norm_num

/-- The `L⁴` weighted norm `‖x‖_{4,c} = (∑ c⁻¹|x|⁴)^{1/4}`. -/
private lemma drift_wNorm4 (c : Site L → ℝ) (hc : ∀ x, 0 < c x) (x : Site L → ℂ) :
    wNorm 4 c x = Real.sqrt (Real.sqrt (∑ a, (c a)⁻¹ * ‖x a‖ ^ 4)) := by
  unfold wNorm
  rw [← drift_rp14 _ (Finset.sum_nonneg fun a _ => mul_nonneg (inv_nonneg.2 (hc a).le)
    (pow_nonneg (norm_nonneg _) 4))]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (1 : ℝ) - 4 / 2 = -1 by norm_num, Real.rpow_neg_one,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Hölder with exponents `2, 4, 4` against `c`, in counting coordinates. -/
private lemma drift_holder3 (c : Site L → ℝ) (hc : ∀ x, 0 < c x) (X Y Z : Site L → ℝ) :
    ∑ x, X x * Y x * Z x ≤ Real.sqrt (∑ x, c x * X x ^ 2) *
      Real.sqrt (Real.sqrt (∑ x, (c x)⁻¹ * Y x ^ 4)) *
        Real.sqrt (Real.sqrt (∑ x, (c x)⁻¹ * Z x ^ 4)) := by
  have e1 : ∀ x, X x * Y x * Z x = (Real.sqrt (c x) * X x) *
      (Y x * Z x / Real.sqrt (c x)) := by
    intro x
    have := Real.sqrt_pos.2 (hc x)
    field_simp
  rw [Finset.sum_congr rfl fun x _ => e1 x]
  refine (drift_cs _ _).trans ?_
  have h1 : ∑ x, (Real.sqrt (c x) * X x) ^ 2 = ∑ x, c x * X x ^ 2 :=
    Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (hc x).le]
  have h2 : ∑ x, (Y x * Z x / Real.sqrt (c x)) ^ 2 =
      ∑ x, (Real.sqrt (c x)⁻¹ * Y x ^ 2) * (Real.sqrt (c x)⁻¹ * Z x ^ 2) :=
    Finset.sum_congr rfl fun x _ => by
      have := Real.sqrt_pos.2 (hc x)
      rw [Real.sqrt_inv]
      field_simp
  have h3 : ∑ x, (Real.sqrt (c x)⁻¹ * Y x ^ 2) * (Real.sqrt (c x)⁻¹ * Z x ^ 2) ≤
      Real.sqrt (∑ x, (c x)⁻¹ * Y x ^ 4) * Real.sqrt (∑ x, (c x)⁻¹ * Z x ^ 4) := by
    refine (drift_cs _ _).trans (le_of_eq ?_)
    congr 2 <;> refine Finset.sum_congr rfl fun x _ => ?_ <;>
      rw [mul_pow, Real.sq_sqrt (inv_nonneg.2 (hc x).le)] <;> ring
  rw [h1, h2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [← Real.sqrt_mul (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt h3

/-- Hölder with exponents `4/3, 4` against `c`, written with the weights of `wNorm`. -/
private lemma drift_holder43 (c : Site L → ℝ) (hc : ∀ x, 0 < c x) (X Y : Site L → ℝ)
    (hX : ∀ x, 0 ≤ X x) (hY : ∀ x, 0 ≤ Y x) :
    ∑ x, X x * Y x ≤ (∑ x, c x ^ (1 - (4 / 3 : ℝ) / 2) * X x ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3 : ℝ)) *
      (∑ x, c x ^ (1 - (4 : ℝ) / 2) * Y x ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) := by
  have hpq : (4 / 3 : ℝ).HolderConjugate 4 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have e : ∀ x, X x * Y x = (c x ^ (1 / 4 : ℝ) * X x) * (c x ^ (-(1 / 4) : ℝ) * Y x) := by
    intro x
    rw [Real.rpow_neg (hc x).le]
    have : 0 < c x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (hc x) _
    field_simp
  rw [Finset.sum_congr rfl fun x _ => e x]
  refine (Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (fun x _ => mul_nonneg (Real.rpow_nonneg (hc x).le _) (hX x))
    (fun x _ => mul_nonneg (Real.rpow_nonneg (hc x).le _) (hY x))).trans (le_of_eq ?_)
  congr 2
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Real.mul_rpow (Real.rpow_nonneg (hc x).le _) (hX x), ← Real.rpow_mul (hc x).le]
    norm_num
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Real.mul_rpow (Real.rpow_nonneg (hc x).le _) (hY x), ← Real.rpow_mul (hc x).le]
    norm_num

/-- `c^{1/3}(c⁻¹z³)^{4/3} = c⁻¹z⁴`. -/
private lemma drift_rp_cube (c z : ℝ) (hc : 0 < c) (hz : 0 ≤ z) :
    c ^ (1 - (4 / 3 : ℝ) / 2) * (c⁻¹ * z ^ 3) ^ (4 / 3 : ℝ) = c⁻¹ * z ^ 4 := by
  rw [Real.mul_rpow (inv_nonneg.2 hc.le) (pow_nonneg hz 3), Real.inv_rpow hc.le,
    ← Real.rpow_natCast z 3, ← Real.rpow_mul hz, ← mul_assoc, ← div_eq_mul_inv,
    ← Real.rpow_sub hc, ← Real.rpow_natCast z 4]
  norm_num
  rw [Real.rpow_neg_one]
  exact Or.inl rfl

/-- For a symmetric matrix `M`, the imaginary part of `∑ conj(uᵢ) Mᵢⱼ uⱼ` is
`∑ conj(uᵢ) (Im Mᵢⱼ) uⱼ`. -/
private lemma drift_im_quad {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ)
    (hM : ∀ i j, M i j = M j i) (u : ι → ℂ) :
    (((∑ i, ∑ j, starRingEnd ℂ (u i) * M i j * u j).im : ℝ) : ℂ) =
      ∑ i, ∑ j, starRingEnd ℂ (u i) * (((M i j).im : ℝ) : ℂ) * u j := by
  set q := ∑ i, ∑ j, starRingEnd ℂ (u i) * M i j * u j with hq
  have hconj : starRingEnd ℂ q = ∑ i, ∑ j, starRingEnd ℂ (u i) * starRingEnd ℂ (M i j) * u j := by
    simp only [hq, map_sum, map_mul, Complex.conj_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hM i j]
    ring
  have h1 : q - starRingEnd ℂ q =
      ∑ i, ∑ j, starRingEnd ℂ (u i) * (((2 * (M i j).im : ℝ) : ℂ) * Complex.I) * u j := by
    rw [hconj, hq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.sub_conj]
    ring
  rw [Complex.sub_conj] at h1
  have h2 : (2 * Complex.I) * (((q.im : ℝ)) : ℂ) =
      (2 * Complex.I) * ∑ i, ∑ j, starRingEnd ℂ (u i) * (((M i j).im : ℝ) : ℂ) * u j := by
    have e1 : ((2 * q.im : ℝ) : ℂ) * Complex.I = (2 * Complex.I) * ((q.im : ℝ) : ℂ) := by
      push_cast; ring
    rw [← e1, h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  exact mul_left_cancel₀ (by simp) h2

/-- For symmetric `T` with `Im T = T*T`, `‖Tu‖² = Im⟨u, Tu⟩`. -/
private lemma drift_quad {ι : Type*} [Fintype ι] (T : Matrix ι ι ℂ) (hTs : Tᵀ = T)
    (hIm : (Matrix.of fun i j => (((T i j).im : ℝ) : ℂ)) = Tᴴ * T) (u : ι → ℂ) :
    ∑ i, ‖(T *ᵥ u) i‖ ^ 2 = (∑ i, starRingEnd ℂ (u i) * (T *ᵥ u) i).im := by
  have hTsym : ∀ i j, T i j = T j i := fun i j => (congrFun (congrFun hTs j) i)
  set v := T *ᵥ u with hv
  have hN2 : ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, starRingEnd ℂ (u i) * (((T i j).im : ℝ) : ℂ) * u j := by
    have e1 : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    have e2 : star v ⬝ᵥ v = star u ⬝ᵥ ((Tᴴ * T) *ᵥ u) := by
      rw [hv, Matrix.star_mulVec, ← Matrix.mulVec_mulVec, ← dotProduct_mulVec]
    rw [← e1, e2, ← hIm]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Complex.star_def,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hq := drift_im_quad T hTsym u
  have hqv : ∑ i, ∑ j, starRingEnd ℂ (u i) * T i j * u j = ∑ i, starRingEnd ℂ (u i) * v i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hv, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have := hN2.trans hq.symm
  rw [hqv] at this
  exact Complex.ofReal_injective this

/-- The facts of (40.8) [ct:full] used for the drift: `G` is symmetric, the sub-Markov bound
`∑_b βy_b|G_ab|² ≤ y_a`, and `‖Cw‖² ≤ ∑|w||Cw|` from `Im 𝒯 = 𝒯*𝒯`. -/
private lemma drift_full (Y E δ γ s : ℝ) (v a : Site L → ℝ) (hY : 0 < Y) (hδ : 0 < δ)
    (hγ : 0 < γ) (ha : ∀ x, 0 ≤ a x)
    (hy : ∀ x, 0 < (ctRegState Y E δ γ s v a (-Complex.I)).y x) :
    (∀ x z, (ctRegState Y E δ γ s v a (-Complex.I)).G x z =
        (ctRegState Y E δ γ s v a (-Complex.I)).G z x) ∧
      (∀ x, ∑ z, (ctRegState Y E δ γ s v a (-Complex.I)).β *
          (ctRegState Y E δ γ s v a (-Complex.I)).y z *
          ‖(ctRegState Y E δ γ s v a (-Complex.I)).G x z‖ ^ 2 ≤
        (ctRegState Y E δ γ s v a (-Complex.I)).y x) ∧
      ∀ w : Site L → ℂ, ∑ x, ‖((ctRegState Y E δ γ s v a (-Complex.I)).C *ᵥ w) x‖ ^ 2 ≤
        ∑ x, ‖w x‖ * ‖((ctRegState Y E δ γ s v a (-Complex.I)).C *ᵥ w) x‖ := by
  set d := ctRegState Y E δ γ s v a (-Complex.I) with hd
  obtain ⟨hTs, hIm, -, -, hcol⟩ := ct_full Y E δ γ s v a hY hδ hγ ha
  rw [← hd] at hTs hIm hcol
  set T := ctTwo Y δ a d with hT
  have hβ : 0 < d.β := by
    change 0 < remVar γ s
    unfold remVar
    positivity
  have hA : ∀ x, 0 < Real.sqrt (Y * (a x + δ)) := fun x =>
    Real.sqrt_pos.2 (mul_pos hY (by linarith [ha x]))
  have hGs : ∀ x z, d.G x z = d.G z x := by
    intro x z
    have h := congrFun (congrFun hTs (Sum.inr z)) (Sum.inr x)
    simp only [transpose_apply, hT, ctTwo, of_apply, twoW, twoSite, Sum.elim_inr, id] at h
    have h1 := (hA x).ne'
    have h2 := (hA z).ne'
    have : ((Real.sqrt (Y * (a x + δ)) : ℝ) : ℂ) * ((Real.sqrt (Y * (a z + δ)) : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 h1) (Complex.ofReal_ne_zero.2 h2)
    apply mul_left_cancel₀ this
    linear_combination h
  have hTinl : ∀ x z, T (Sum.inl x) (Sum.inl z) = d.C x z := by
    intro x z
    simp only [hT, ctTwo, of_apply, twoW, twoSite, Sum.elim_inl, id, RespData.C]
    rw [Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
    have : ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    push_cast
    linear_combination (((Real.sqrt (d.y x) : ℝ) : ℂ) * d.G x z *
      ((Real.sqrt (d.y z) : ℝ) : ℂ)) * this
  refine ⟨hGs, fun x => ?_, fun w => ?_⟩
  · have h := hcol x
    rw [Fintype.sum_sum_type] at h
    have hinr : 0 ≤ ∑ z, ‖T (Sum.inr z) (Sum.inl x)‖ ^ 2 :=
      Finset.sum_nonneg fun z _ => sq_nonneg _
    have hle : ∑ z, ‖T (Sum.inl z) (Sum.inl x)‖ ^ 2 ≤ d.β * d.y x ^ 2 := by linarith
    have e : ∑ z, ‖T (Sum.inl z) (Sum.inl x)‖ ^ 2 =
        d.β * d.y x * ∑ z, d.β * d.y z * ‖d.G x z‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hTinl, drift_normC_sq d hy, hGs z x]
      ring
    rw [e] at hle
    have hp : 0 < d.β * d.y x := mul_pos hβ (hy x)
    have : d.β * d.y x * ∑ z, d.β * d.y z * ‖d.G x z‖ ^ 2 ≤ d.β * d.y x * d.y x := by
      linarith [show d.β * d.y x ^ 2 = d.β * d.y x * d.y x by ring]
    exact le_of_mul_le_mul_left this hp
  · set u : Site L ⊕ Site L → ℂ := Sum.elim w 0 with hu
    have hTu : ∀ x, (T *ᵥ u) (Sum.inl x) = (d.C *ᵥ w) x := by
      intro x
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, hu, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, hTinl]
    have hq := drift_quad T hTs hIm u
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hq
    simp only [hTu] at hq
    simp only [hu, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, map_zero, zero_mul,
      Finset.sum_const_zero, add_zero] at hq
    have hinr : 0 ≤ ∑ z, ‖(T *ᵥ u) (Sum.inr z)‖ ^ 2 := Finset.sum_nonneg fun z _ => sq_nonneg _
    have h1 : ∑ x, ‖(d.C *ᵥ w) x‖ ^ 2 ≤
        (∑ x, starRingEnd ℂ (w x) * (d.C *ᵥ w) x).im := by
      rw [← hq]
      simp only [hu] at hinr
      linarith
    refine h1.trans ((Complex.im_le_norm _).trans ((norm_sum_le _ _).trans (le_of_eq ?_)))
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [norm_mul, Complex.norm_conj]

/-- `ρ_{xB} ≥ 0`. -/
private lemma drift_rhoSet_nonneg (d : RespData L) (B : Finset (Site L)) (x : Site L) :
    0 ≤ rhoSet d B x := by
  unfold rhoSet
  split_ifs with h
  · exact Finset.le_inf' h _ fun b _ => drift_rho_nonneg d x b
  · exact le_rfl

/-- `√(GF)·√√(GF) ≤ ((G + F)/2)·√((G + F)/2)`. -/
private lemma drift_amgm (G F : ℝ) (hG : 0 ≤ G) (hF : 0 ≤ F) :
    Real.sqrt G * Real.sqrt (Real.sqrt G) * (Real.sqrt F * Real.sqrt (Real.sqrt F)) ≤
      (G + F) / 2 * Real.sqrt ((G + F) / 2) := by
  have h1 : Real.sqrt (G * F) ≤ (G + F) / 2 := by
    rw [show (G + F) / 2 = Real.sqrt (((G + F) / 2) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (G - F)])
  have h2 : Real.sqrt (Real.sqrt (G * F)) ≤ Real.sqrt ((G + F) / 2) := Real.sqrt_le_sqrt h1
  have e : Real.sqrt G * Real.sqrt (Real.sqrt G) * (Real.sqrt F * Real.sqrt (Real.sqrt F)) =
      Real.sqrt (G * F) * Real.sqrt (Real.sqrt (G * F)) := by
    rw [Real.sqrt_mul hG, Real.sqrt_mul (Real.sqrt_nonneg _)]
    ring
  rw [e]
  exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)

section L4

variable (d : RespData L) (G : CellGrid L)

/-- The cells partition the sites: `∑_U 1_U x = x`. -/
private lemma drift_restrict_sum (x : Site L → ℂ) :
    ∑ U, restrictTo (cellSet G U) x = x := by
  funext b
  rw [Finset.sum_apply]
  simp only [restrictTo, cellSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Finset.sum_ite_eq]
  simp

/-- The bilinear block bound behind (40.5) [ct:fixednorm]: for `ψ = c⁻¹|x|²x̄`,
`∑_b |ψ_b||(Cψ)_b| ≤ A F^{3/2}`, `F = ∑ c⁻¹|x|⁴`, from `CellWeighted` and the cell sum `Λ`. -/
private lemma drift_bil (hh : 0 < d.h) (hy : ∀ a, 0 < d.y a) (n : ℕ) (hn : 3 ≤ n) {Cn Λ : ℝ}
    (hCn : 0 ≤ Cn) (hΛ0 : 0 ≤ Λ) (hCW : CellWeighted d n Cn G)
    (hΛ : ∀ b, ∑ U, 1 / (1 + rhoSet d (cellSet G U) b) ^ 4 ≤ Λ) (x : Site L → ℂ) :
    ∑ b, ‖(((d.mass b)⁻¹ * ‖x b‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (x b)‖ *
        ‖(d.C *ᵥ fun b => (((d.mass b)⁻¹ * ‖x b‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (x b)) b‖ ≤
      Cn * ((1 + Λ) / 2 * Real.sqrt ((1 + Λ) / 2)) *
        ((∑ b, (d.mass b)⁻¹ * ‖x b‖ ^ 4) * Real.sqrt (∑ b, (d.mass b)⁻¹ * ‖x b‖ ^ 4)) := by
  set ψ : Site L → ℂ := fun b => (((d.mass b)⁻¹ * ‖x b‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (x b)
    with hψ
  have hc : ∀ b, 0 < d.mass b := fun b => mul_pos hh (pow_pos (hy b) 2)
  set f : Site L → ℝ := fun b => (d.mass b)⁻¹ * ‖x b‖ ^ 4 with hf
  have hf0 : ∀ b, 0 ≤ f b := fun b => mul_nonneg (inv_nonneg.2 (hc b).le) (by positivity)
  have hψn : ∀ b, ‖ψ b‖ = (d.mass b)⁻¹ * ‖x b‖ ^ 3 := by
    intro b
    simp only [hψ, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
    rw [abs_of_nonneg (inv_nonneg.2 (hc b).le), abs_of_nonneg (sq_nonneg _)]
    ring
  set ρ : (Fin G.k₁ × Fin G.k₂) → Site L → ℝ := fun U b => rhoSet d (cellSet G U) b with hρ
  have hρ0 : ∀ U b, 0 ≤ ρ U b := fun U b => drift_rhoSet_nonneg d _ b
  set FU : (Fin G.k₁ × Fin G.k₂) → ℝ := fun U => ∑ b ∈ cellSet G U, f b with hFU
  set GU : (Fin G.k₁ × Fin G.k₂) → ℝ := fun U => ∑ b, f b * ((1 + ρ U b) ^ 4)⁻¹ with hGU
  have hFU0 : ∀ U, 0 ≤ FU U := fun U => Finset.sum_nonneg fun b _ => hf0 b
  have hGU0 : ∀ U, 0 ≤ GU U := fun U => Finset.sum_nonneg fun b _ =>
    mul_nonneg (hf0 b) (inv_nonneg.2 (pow_nonneg (by linarith [hρ0 U b]) 4))
  -- one cell
  have hcell : ∀ U, ∑ b, ‖ψ b‖ * ‖(d.C *ᵥ restrictTo (cellSet G U) ψ) b‖ ≤
      Cn * ((Real.sqrt (GU U) * Real.sqrt (Real.sqrt (GU U))) *
        (Real.sqrt (FU U) * Real.sqrt (Real.sqrt (FU U)))) := by
    intro U
    have hp : ∀ b, 0 < 1 + ρ U b := fun b => by linarith [hρ0 U b]
    set z : Site L → ℂ := fun b => (((1 + rhoSet d (cellSet G U) b) ^ n : ℝ) : ℂ) *
      (d.C *ᵥ restrictTo (cellSet G U) ψ) b with hz
    have hzn : ∀ b, ‖z b‖ = (1 + ρ U b) ^ n * ‖(d.C *ᵥ restrictTo (cellSet G U) ψ) b‖ := by
      intro b
      simp only [hz, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (pow_nonneg (hp b).le n)]
    have e : ∀ b, ‖ψ b‖ * ‖(d.C *ᵥ restrictTo (cellSet G U) ψ) b‖ =
        (‖ψ b‖ * ((1 + ρ U b) ^ n)⁻¹) * ‖z b‖ := by
      intro b
      rw [hzn]
      have := pow_pos (hp b) n
      field_simp
    rw [Finset.sum_congr rfl fun b _ => e b]
    refine (drift_holder43 d.mass hc _ _ (fun b => mul_nonneg (norm_nonneg _)
      (inv_nonneg.2 (pow_nonneg (hp b).le n))) (fun b => norm_nonneg _)).trans ?_
    have hW := hCW d.C (Set.mem_insert _ _) U ψ
    have h2 : (∑ b, d.mass b ^ (1 - (4 : ℝ) / 2) * ‖z b‖ ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) ≤
        Cn * (FU U) ^ (1 / (4 / 3 : ℝ)) := by
      refine hW.trans (le_of_eq ?_)
      unfold wNorm
      congr 2
      rw [hFU]
      simp only []
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => b ∈ cellSet G U),
        Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [Finset.sum_eq_zero (s := Finset.univ.filter fun b => b ∉ cellSet G U)
        (fun b hb => ?_), add_zero]
      · refine Finset.sum_congr rfl fun b hb => ?_
        simp only [restrictTo, hb, ite_true, hψn]
        exact drift_rp_cube _ _ (hc b) (norm_nonneg _)
      · have hb' : b ∉ cellSet G U := (Finset.mem_filter.1 hb).2
        simp only [restrictTo, hb', ite_false, norm_zero]
        rw [Real.zero_rpow (by norm_num), mul_zero]
    have h1 : (∑ b, d.mass b ^ (1 - (4 / 3 : ℝ) / 2) *
        (‖ψ b‖ * ((1 + ρ U b) ^ n)⁻¹) ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3 : ℝ)) ≤
        (GU U) ^ (1 / (4 / 3 : ℝ)) := by
      refine Real.rpow_le_rpow (Finset.sum_nonneg fun b _ => mul_nonneg
        (Real.rpow_nonneg (hc b).le _) (Real.rpow_nonneg (mul_nonneg (norm_nonneg _)
          (inv_nonneg.2 (pow_nonneg (hp b).le n))) _)) ?_ (by norm_num)
      refine Finset.sum_le_sum fun b _ => ?_
      have hzb : 0 ≤ ‖x b‖ / (1 + ρ U b) := div_nonneg (norm_nonneg _) (hp b).le
      have hX : ‖ψ b‖ * ((1 + ρ U b) ^ n)⁻¹ ≤ (d.mass b)⁻¹ * (‖x b‖ / (1 + ρ U b)) ^ 3 := by
        rw [hψn, div_pow, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (hc b).le)
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact inv_anti₀ (pow_pos (hp b) 3) (pow_le_pow_right₀ (by linarith [hρ0 U b]) hn)
      calc d.mass b ^ (1 - (4 / 3 : ℝ) / 2) * (‖ψ b‖ * ((1 + ρ U b) ^ n)⁻¹) ^ (4 / 3 : ℝ) ≤
          d.mass b ^ (1 - (4 / 3 : ℝ) / 2) *
            ((d.mass b)⁻¹ * (‖x b‖ / (1 + ρ U b)) ^ 3) ^ (4 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg (norm_nonneg _)
              (inv_nonneg.2 (pow_nonneg (hp b).le n))) hX (by norm_num))
              (Real.rpow_nonneg (hc b).le _)
        _ = (d.mass b)⁻¹ * (‖x b‖ / (1 + ρ U b)) ^ 4 := drift_rp_cube _ _ (hc b) hzb
        _ = f b * ((1 + ρ U b) ^ 4)⁻¹ := by
            simp only [hf]
            rw [div_pow, div_eq_mul_inv]
            ring
    calc _ ≤ (GU U) ^ (1 / (4 / 3 : ℝ)) * (Cn * (FU U) ^ (1 / (4 / 3 : ℝ))) :=
          mul_le_mul h1 h2 (Real.rpow_nonneg (Finset.sum_nonneg fun b _ =>
            mul_nonneg (Real.rpow_nonneg (hc b).le _) (Real.rpow_nonneg (norm_nonneg (z b)) _)) _)
            (Real.rpow_nonneg (hGU0 U) _)
      _ = Cn * ((Real.sqrt (GU U) * Real.sqrt (Real.sqrt (GU U))) *
          (Real.sqrt (FU U) * Real.sqrt (Real.sqrt (FU U)))) := by
          rw [drift_rp34 _ (hGU0 U), drift_rp34 _ (hFU0 U)]
          ring
  -- sum over cells
  have hsplit : ∀ b, ‖(d.C *ᵥ ψ) b‖ ≤ ∑ U, ‖(d.C *ᵥ restrictTo (cellSet G U) ψ) b‖ := by
    intro b
    conv_lhs => rw [← drift_restrict_sum G ψ, Matrix.mulVec_sum, Finset.sum_apply]
    exact norm_sum_le _ _
  set S := ∑ U, (GU U + FU U) / 2 with hS
  have hF : ∑ U, FU U = ∑ b, f b := by
    simp only [hFU, cellSet]
    exact Finset.sum_fiberwise Finset.univ G.cell f
  have hGsum : ∑ U, GU U ≤ Λ * ∑ b, f b := by
    simp only [hGU]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [← Finset.mul_sum, mul_comm]
    have hΛ' : ∑ U, ((1 + rhoSet d (cellSet G U) b) ^ 4)⁻¹ ≤ Λ := by
      simpa only [one_div] using hΛ b
    exact mul_le_mul_of_nonneg_right hΛ' (hf0 b)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun U _ => by linarith [hGU0 U, hFU0 U]
  have hSle : S ≤ (1 + Λ) / 2 * ∑ b, f b := by
    rw [hS, ← Finset.sum_div, Finset.sum_add_distrib, hF]
    linarith
  have hFs0 : 0 ≤ ∑ b, f b := Finset.sum_nonneg fun b _ => hf0 b
  calc ∑ b, ‖ψ b‖ * ‖(d.C *ᵥ ψ) b‖ ≤
      ∑ b, ‖ψ b‖ * ∑ U, ‖(d.C *ᵥ restrictTo (cellSet G U) ψ) b‖ :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hsplit b) (norm_nonneg _)
    _ = ∑ U, ∑ b, ‖ψ b‖ * ‖(d.C *ᵥ restrictTo (cellSet G U) ψ) b‖ := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ U, Cn * ((GU U + FU U) / 2 * Real.sqrt ((GU U + FU U) / 2)) :=
        Finset.sum_le_sum fun U _ => (hcell U).trans
          (mul_le_mul_of_nonneg_left (drift_amgm _ _ (hGU0 U) (hFU0 U)) hCn)
    _ ≤ ∑ U, Cn * ((GU U + FU U) / 2 * Real.sqrt S) := by
        refine Finset.sum_le_sum fun U _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by linarith [hGU0 U, hFU0 U])) hCn
        exact Finset.single_le_sum (f := fun U => (GU U + FU U) / 2)
          (fun U _ => by linarith [hGU0 U, hFU0 U]) (Finset.mem_univ U)
    _ = Cn * (S * Real.sqrt S) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ Cn * ((1 + Λ) / 2 * (∑ b, f b) * Real.sqrt ((1 + Λ) / 2 * ∑ b, f b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hSle (Real.sqrt_le_sqrt hSle)
          (Real.sqrt_nonneg _) (by positivity)) hCn
    _ = Cn * ((1 + Λ) / 2 * Real.sqrt ((1 + Λ) / 2)) *
        ((∑ b, f b) * Real.sqrt (∑ b, f b)) := by
        rw [Real.sqrt_mul (by positivity)]
        ring

/-- The `ℓ² → L⁴(c)` bound of `C` (the `TT*` step of §40.5): `∑ c⁻¹|Cw|⁴ ≤ A²(∑|w|²)²`. -/
private lemma drift_L4 (hh : 0 < d.h) (hy : ∀ a, 0 < d.y a) (hsym : ∀ a b, d.G a b = d.G b a)
    (hTT : ∀ w : Site L → ℂ, ∑ x, ‖(d.C *ᵥ w) x‖ ^ 2 ≤ ∑ x, ‖w x‖ * ‖(d.C *ᵥ w) x‖)
    (n : ℕ) (hn : 3 ≤ n) {Cn Λ : ℝ} (hCn : 0 ≤ Cn) (hΛ0 : 0 ≤ Λ) (hCW : CellWeighted d n Cn G)
    (hΛ : ∀ b, ∑ U, 1 / (1 + rhoSet d (cellSet G U) b) ^ 4 ≤ Λ) (w : Site L → ℂ) :
    ∑ b, (d.mass b)⁻¹ * ‖(d.C *ᵥ w) b‖ ^ 4 ≤
      (Cn * ((1 + Λ) / 2 * Real.sqrt ((1 + Λ) / 2))) ^ 2 * (∑ b, ‖w b‖ ^ 2) ^ 2 := by
  set A := Cn * ((1 + Λ) / 2 * Real.sqrt ((1 + Λ) / 2)) with hA
  have hA0 : 0 ≤ A := by positivity
  set x := d.C *ᵥ w with hx
  set ψ : Site L → ℂ := fun b => (((d.mass b)⁻¹ * ‖x b‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (x b)
    with hψ
  set F := ∑ b, (d.mass b)⁻¹ * ‖x b‖ ^ 4 with hFdef
  have hc : ∀ b, 0 < d.mass b := fun b => mul_pos hh (pow_pos (hy b) 2)
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun b _ =>
    mul_nonneg (inv_nonneg.2 (hc b).le) (by positivity)
  have hbil := drift_bil d G hh hy n hn hCn hΛ0 hCW hΛ x
  have hCsym : ∀ a b, d.C a b = d.C b a := drift_C_symm d hsym
  have hpair : ((F : ℝ) : ℂ) = ∑ t, (d.C *ᵥ ψ) t * w t := by
    have e1 : ((F : ℝ) : ℂ) = ∑ b, ψ b * x b := by
      rw [hFdef]
      push_cast
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [hψ]
      rw [mul_assoc, Complex.conj_mul']
      push_cast
      ring
    rw [e1]
    simp only [hx, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hCsym b t]
    ring
  have hFle : F ≤ Real.sqrt (∑ t, ‖(d.C *ᵥ ψ) t‖ ^ 2) * Real.sqrt (∑ t, ‖w t‖ ^ 2) := by
    have := drift_cs_c (d.C *ᵥ ψ) w
    rw [← hpair, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hF0] at this
    exact this
  have hCψ : ∑ t, ‖(d.C *ᵥ ψ) t‖ ^ 2 ≤ A * (F * Real.sqrt F) := (hTT ψ).trans hbil
  rcases hF0.eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · have hW0 : 0 ≤ ∑ t, ‖w t‖ ^ 2 := Finset.sum_nonneg fun t _ => sq_nonneg _
    have h2 : F ^ 2 ≤ A * (F * Real.sqrt F) * ∑ t, ‖w t‖ ^ 2 := by
      calc F ^ 2 ≤ (Real.sqrt (∑ t, ‖(d.C *ᵥ ψ) t‖ ^ 2) * Real.sqrt (∑ t, ‖w t‖ ^ 2)) ^ 2 :=
            pow_le_pow_left₀ hF0 hFle 2
        _ = (∑ t, ‖(d.C *ᵥ ψ) t‖ ^ 2) * ∑ t, ‖w t‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun t _ => sq_nonneg _),
              Real.sq_sqrt hW0]
        _ ≤ A * (F * Real.sqrt F) * ∑ t, ‖w t‖ ^ 2 := mul_le_mul_of_nonneg_right hCψ hW0
    have hsF : 0 < Real.sqrt F := Real.sqrt_pos.2 hpos
    have h3 : Real.sqrt F ≤ A * ∑ t, ‖w t‖ ^ 2 := by
      have hF2 : F ^ 2 = F * Real.sqrt F * Real.sqrt F := by
        rw [mul_assoc, Real.mul_self_sqrt hF0, sq]
      rw [hF2] at h2
      have : F * Real.sqrt F * Real.sqrt F ≤ F * Real.sqrt F * (A * ∑ t, ‖w t‖ ^ 2) := by
        linarith
      exact le_of_mul_le_mul_left this (mul_pos hpos hsF)
    calc F = Real.sqrt F ^ 2 := (Real.sq_sqrt hF0).symm
      _ ≤ (A * ∑ t, ‖w t‖ ^ 2) ^ 2 := pow_le_pow_left₀ hsF.le h3 2
      _ = A ^ 2 * (∑ t, ‖w t‖ ^ 2) ^ 2 := by ring

end L4

section Conj3

variable (d : RespData L)

/-- `B_ab = C_ab(𝒮̃² − 1)_ab/(βy_ay_b)`, i.e. `B = 𝔪⁻¹C∘ℋ` of (40.9) [ct:response]. -/
private lemma drift_B_C (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hu : IsUnit (1 - analyticQ d.G d.β).det) (hsym : ∀ a b, d.G a b = d.G b a) (a b : Site L) :
    d.B a b = d.C a b * ((1 - analyticQ d.G d.β)⁻¹ * (1 - analyticQ d.G d.β)⁻¹ - 1) a b *
      (((d.β * d.y a * d.y b)⁻¹ : ℝ) : ℂ) := by
  rw [drift_B_eq d hm hβ hy hu hsym]
  simp only [RespData.C, of_apply]
  have ha := Real.sqrt_pos.2 (hy a)
  have hb := Real.sqrt_pos.2 (hy b)
  have hya : d.y a = Real.sqrt (d.y a) ^ 2 := (Real.sq_sqrt (hy a).le).symm
  have hyb : d.y b = Real.sqrt (d.y b) ^ 2 := (Real.sq_sqrt (hy b).le).symm
  have e : ((d.β * d.y a * d.y b)⁻¹ : ℝ) =
      (d.β)⁻¹ * (Real.sqrt (d.y a))⁻¹ * (Real.sqrt (d.y b))⁻¹ *
        (Real.sqrt (d.y a) * Real.sqrt (d.y b))⁻¹ := by
    rw [hya, hyb]
    field_simp
    rw [Real.sqrt_sq ha.le, Real.sqrt_sq hb.le]
  rw [e]
  push_cast
  have : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
  have : ((Real.sqrt (d.y a) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have : ((Real.sqrt (d.y b) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  field_simp

/-- The trace pairing of (40.10) [ct:drift] (§40.5): `‖g‖_{L²(c)} ≤ K_E J₀^{3/4}A^{1/2}(∑c)^{1/2}/𝔪`
from the `ℓ² → L⁴(c)` bound `A` of `C` and Hölder with exponents `2, 4, 4`. -/
private lemma drift_gd_L2 (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hsym : ∀ a b, d.G a b = d.G b a)
    (hW : ∀ a, ∑ b, d.β * d.y b * ‖d.G a b‖ ^ 2 ≤ d.y a) {q : ℝ} (hq : 0 ≤ q ∧ q < 1)
    (hQ : OpNormLe (analyticQ d.G d.β) q) {J0 A : ℝ} (hJ : d.J 0 ≤ J0) (hA0 : 0 ≤ A)
    (hL4 : ∀ w : Site L → ℂ,
      ∑ b, (d.mass b)⁻¹ * ‖(d.C *ᵥ w) b‖ ^ 4 ≤ A ^ 2 * (∑ b, ‖w b‖ ^ 2) ^ 2) :
    Real.sqrt (∑ x, d.mass x * ‖d.gd x‖ ^ 2) ≤
      ((1 - q)⁻¹ ^ 2 + (1 - q)⁻¹) * Real.sqrt J0 * Real.sqrt (Real.sqrt J0) * Real.sqrt A *
        Real.sqrt (∑ x, d.mass x) / d.m := by
  have hu := drift_det hq hQ
  have hh : 0 < d.h := div_pos hβ hm
  have hc : ∀ b, 0 < d.mass b := fun b => mul_pos hh (pow_pos (hy b) 2)
  set E := (1 - analyticQ d.G d.β)⁻¹ * (1 - analyticQ d.G d.β)⁻¹ - 1 with hEdef
  set KE := (1 - q)⁻¹ ^ 2 + (1 - q)⁻¹ with hKE
  have hKE0 : 0 ≤ KE := by have : 0 ≤ (1 - q)⁻¹ := inv_nonneg.2 (by linarith); positivity
  have hJ00 : 0 ≤ d.J 0 := drift_J_nonneg d hm hβ hy 0
  have hJ0 : 0 ≤ J0 := hJ00.trans hJ
  set K' := KE * Real.sqrt J0 * Real.sqrt (Real.sqrt J0) * Real.sqrt A with hK'
  have hK'0 : 0 ≤ K' := by positivity
  have hCs : ∀ a b, d.C a b = d.C b a := drift_C_symm d hsym
  -- the pairing bound for any `α`
  have hpair : ∀ α : Site L → ℂ, ‖∑ x, α x * (d.C * d.B * d.C) x x‖ ≤
      K' * Real.sqrt (∑ x, d.mass x) * Real.sqrt (∑ x, d.mass x * ‖α x‖ ^ 2) := by
    intro α
    set φ : Site L → Site L → ℂ := fun a x => α x * d.C x a with hφ
    have e : ∑ x, α x * (d.C * d.B * d.C) x x =
        ∑ a, ∑ b, d.C a b * E a b * (((d.β * d.y a * d.y b)⁻¹ : ℝ) : ℂ) * (d.C *ᵥ φ a) b := by
      simp only [Matrix.mul_apply, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, hφ]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [drift_B_C d hm hβ hy hu hsym b a, drift_E_symm d hsym b a, ← hEdef, hCs b a, hCs x b,
        hCs a x,
        show d.β * d.y b * d.y a = d.β * d.y a * d.y b by ring]
      ring
    rw [e]
    have hrow : ∀ a, ‖∑ b, d.C a b * E a b * (((d.β * d.y a * d.y b)⁻¹ : ℝ) : ℂ) *
        (d.C *ᵥ φ a) b‖ ≤ K' / d.m * (Real.sqrt d.β * d.y a) *
          Real.sqrt (∑ x, ‖φ a x‖ ^ 2) := by
      intro a
      have hya := hy a
      refine (norm_sum_le _ _).trans ?_
      have e1 : ∀ b, ‖d.C a b * E a b * (((d.β * d.y a * d.y b)⁻¹ : ℝ) : ℂ) * (d.C *ᵥ φ a) b‖ =
          ‖E a b‖ * (d.β * d.y a * d.y b)⁻¹ * ‖d.C a b‖ * ‖(d.C *ᵥ φ a) b‖ := by
        intro b
        have := hy b
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity : 0 < (d.β * d.y a * d.y b)⁻¹)]
        ring
      rw [Finset.sum_congr rfl fun b _ => e1 b]
      refine (drift_holder3 d.mass hc _ _ _).trans ?_
      -- the three factors
      have f1 : Real.sqrt (∑ b, d.mass b * (‖E a b‖ * (d.β * d.y a * d.y b)⁻¹) ^ 2) ≤
          KE * Real.sqrt J0 / d.m := by
        have e2 : ∑ b, d.mass b * (‖E a b‖ * (d.β * d.y a * d.y b)⁻¹) ^ 2 =
            d.h / (d.β ^ 2 * d.y a ^ 2) * ∑ b, ‖E a b‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          have := hy b
          simp only [RespData.mass]
          field_simp
        rw [e2]
        have h1 := drift_E_row d hm hβ hy hsym hq hQ a
        have h2 : d.h / (d.β ^ 2 * d.y a ^ 2) * ∑ b, ‖E a b‖ ^ 2 ≤
            (KE * Real.sqrt J0 / d.m) ^ 2 := by
          calc d.h / (d.β ^ 2 * d.y a ^ 2) * ∑ b, ‖E a b‖ ^ 2 ≤
              d.h / (d.β ^ 2 * d.y a ^ 2) * (KE ^ 2 * (J0 * (d.h * d.y a ^ 2))) :=
                mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hJ (by positivity)) (sq_nonneg _)))
                  (by positivity)
            _ = (KE * Real.sqrt J0 / d.m) ^ 2 := by
                rw [div_pow, mul_pow, Real.sq_sqrt hJ0, RespData.h]
                field_simp
        rw [← Real.sqrt_sq (by positivity : 0 ≤ KE * Real.sqrt J0 / d.m)]
        exact Real.sqrt_le_sqrt h2
      have f2 : Real.sqrt (Real.sqrt (∑ b, (d.mass b)⁻¹ * ‖d.C a b‖ ^ 4)) ≤
          Real.sqrt d.β * Real.sqrt (Real.sqrt J0) * d.y a := by
        have e2 : ∑ b, (d.mass b)⁻¹ * ‖d.C a b‖ ^ 4 =
            d.β ^ 2 * d.y a ^ 2 / d.h * ∑ b, ‖analyticQ d.G d.β a b‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          have := hy b
          rw [show ‖d.C a b‖ ^ 4 = (‖d.C a b‖ ^ 2) ^ 2 by ring, drift_normC_sq d hy,
            drift_normQ d hβ.le]
          simp only [RespData.mass]
          field_simp
        have h1 := drift_J_row d hm hβ hy 0 a
        simp only [mul_zero, pow_zero, one_mul] at h1
        have h2 : ∑ b, (d.mass b)⁻¹ * ‖d.C a b‖ ^ 4 ≤
            (Real.sqrt d.β * Real.sqrt (Real.sqrt J0) * d.y a) ^ 4 := by
          rw [e2]
          calc d.β ^ 2 * d.y a ^ 2 / d.h * ∑ b, ‖analyticQ d.G d.β a b‖ ^ 2 ≤
              d.β ^ 2 * d.y a ^ 2 / d.h * (J0 * (d.h * d.y a ^ 2)) :=
                mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hJ
                  (by positivity))) (by positivity)
            _ = (Real.sqrt d.β * Real.sqrt (Real.sqrt J0) * d.y a) ^ 4 := by
                have hb4 : Real.sqrt d.β ^ 4 = d.β ^ 2 := by
                  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hβ.le]
                have hj4 : Real.sqrt (Real.sqrt J0) ^ 4 = J0 := by
                  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
                    Real.sq_sqrt hJ0]
                rw [mul_pow, mul_pow, hb4, hj4]
                field_simp
        have h3 : 0 ≤ Real.sqrt d.β * Real.sqrt (Real.sqrt J0) * d.y a := by positivity
        calc Real.sqrt (Real.sqrt (∑ b, (d.mass b)⁻¹ * ‖d.C a b‖ ^ 4)) ≤
            Real.sqrt (Real.sqrt ((Real.sqrt d.β * Real.sqrt (Real.sqrt J0) * d.y a) ^ 4)) :=
              Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h2)
          _ = _ := by
              rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sqrt_sq (by positivity),
                Real.sqrt_sq h3]
      have f3 : Real.sqrt (Real.sqrt (∑ b, (d.mass b)⁻¹ * ‖(d.C *ᵥ φ a) b‖ ^ 4)) ≤
          Real.sqrt A * Real.sqrt (∑ x, ‖φ a x‖ ^ 2) := by
        have h0 : 0 ≤ ∑ x, ‖φ a x‖ ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
        calc Real.sqrt (Real.sqrt (∑ b, (d.mass b)⁻¹ * ‖(d.C *ᵥ φ a) b‖ ^ 4)) ≤
            Real.sqrt (Real.sqrt (A ^ 2 * (∑ x, ‖φ a x‖ ^ 2) ^ 2)) :=
              Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (hL4 _))
          _ = _ := by
              rw [← mul_pow, Real.sqrt_sq (by positivity), Real.sqrt_mul hA0]
      calc _ ≤ KE * Real.sqrt J0 / d.m * (Real.sqrt d.β * Real.sqrt (Real.sqrt J0) * d.y a) *
            (Real.sqrt A * Real.sqrt (∑ x, ‖φ a x‖ ^ 2)) :=
            mul_le_mul (mul_le_mul f1 f2 (Real.sqrt_nonneg _) (by positivity)) f3
              (Real.sqrt_nonneg _) (by positivity)
        _ = K' / d.m * (Real.sqrt d.β * d.y a) * Real.sqrt (∑ x, ‖φ a x‖ ^ 2) := by
            rw [hK']
            ring
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => hrow a).trans ?_)
    -- sum over `a` by Cauchy–Schwarz and the column bound
    have hcol : ∑ a, ∑ x, ‖φ a x‖ ^ 2 ≤ d.m * ∑ x, d.mass x * ‖α x‖ ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have h := drift_colC d hm hβ hy hsym hW x
      have e2 : ∑ a, ‖φ a x‖ ^ 2 = ‖α x‖ ^ 2 * ∑ a, ‖d.C a x‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [hφ, norm_mul, mul_pow]
        rw [hCs x a]
      rw [e2]
      calc ‖α x‖ ^ 2 * ∑ a, ‖d.C a x‖ ^ 2 ≤ ‖α x‖ ^ 2 * (d.m * d.mass x) :=
            mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ = d.m * (d.mass x * ‖α x‖ ^ 2) := by ring
    have hcs := drift_cs (fun a => d.y a) (fun a => Real.sqrt (∑ x, ‖φ a x‖ ^ 2))
    have hsq : ∑ a, Real.sqrt (∑ x, ‖φ a x‖ ^ 2) ^ 2 = ∑ a, ∑ x, ‖φ a x‖ ^ 2 :=
      Finset.sum_congr rfl fun a _ => Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _)
    rw [hsq] at hcs
    have hy2 : ∑ a, d.y a ^ 2 = (∑ a, d.mass a) / d.h := by
      simp only [RespData.mass]
      rw [← Finset.mul_sum]
      field_simp
    calc ∑ a, K' / d.m * (Real.sqrt d.β * d.y a) * Real.sqrt (∑ x, ‖φ a x‖ ^ 2) =
        K' / d.m * Real.sqrt d.β * ∑ a, d.y a * Real.sqrt (∑ x, ‖φ a x‖ ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
      _ ≤ K' / d.m * Real.sqrt d.β * (Real.sqrt (∑ a, d.y a ^ 2) *
            Real.sqrt (d.m * ∑ x, d.mass x * ‖α x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt hcol) (Real.sqrt_nonneg _))) (by positivity)
      _ = K' * Real.sqrt (∑ x, d.mass x) * Real.sqrt (∑ x, d.mass x * ‖α x‖ ^ 2) := by
          rw [hy2, Real.sqrt_div (Finset.sum_nonneg fun a _ => (hc a).le),
            Real.sqrt_mul hm.le]
          have hsh : Real.sqrt d.h * Real.sqrt d.m = Real.sqrt d.β := by
            rw [← Real.sqrt_mul hh.le, RespData.h, div_mul_cancel₀ _ hm.ne']
          rw [← hsh]
          have := Real.sqrt_pos.2 hh
          have := Real.sqrt_pos.2 hm
          have hmm : Real.sqrt d.m * Real.sqrt d.m = d.m := Real.mul_self_sqrt hm.le
          field_simp
          rw [Real.sq_sqrt hm.le]
  -- apply with `α = conj g`
  set g := d.gd with hg
  set N := ∑ x, d.mass x * ‖g x‖ ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun x _ => mul_nonneg (hc x).le (sq_nonneg _)
  have hNeq : ((N : ℝ) : ℂ) = ((d.m)⁻¹ : ℂ) * ∑ x, starRingEnd ℂ (g x) *
      (d.C * d.B * d.C) x x := by
    rw [hN, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    have hgx : (d.C * d.B * d.C) x x = ((d.m * d.mass x : ℝ) : ℂ) * g x := by
      simp only [hg, RespData.gd]
      have : ((d.m * d.mass x : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (mul_pos hm (hc x)).ne'
      field_simp
    rw [hgx]
    have hm0 : (d.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
    push_cast
    rw [show (d.m : ℂ)⁻¹ * (starRingEnd ℂ (g x) * ((d.m : ℂ) * (d.mass x : ℂ) * g x)) =
        (d.m : ℂ)⁻¹ * d.m * d.mass x * (starRingEnd ℂ (g x) * g x) by ring, Complex.conj_mul',
      inv_mul_cancel₀ hm0, one_mul]
  have hNle : N ≤ (d.m)⁻¹ * (K' * Real.sqrt (∑ x, d.mass x) * Real.sqrt N) := by
    have h := hpair (fun x => starRingEnd ℂ (g x))
    have e2 : ∑ x, d.mass x * ‖starRingEnd ℂ (g x)‖ ^ 2 = N := by
      simp only [Complex.norm_conj, hN]
    rw [e2] at h
    have hN' : N = ‖((N : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hN0]
    calc N = ‖((N : ℝ) : ℂ)‖ := hN'
      _ = (d.m)⁻¹ * ‖∑ x, starRingEnd ℂ (g x) * (d.C * d.B * d.C) x x‖ := by
          rw [hNeq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hm.le)
  rcases hN0.eq_or_lt with h0 | hpos
  · rw [← h0, Real.sqrt_zero]
    have := Real.sqrt_nonneg (∑ x, d.mass x)
    rw [← hK'] at *
    positivity
  · have hsN := Real.sqrt_pos.2 hpos
    have h2 : Real.sqrt N * Real.sqrt N ≤ Real.sqrt N * (K' * Real.sqrt (∑ x, d.mass x) / d.m) := by
      rw [Real.mul_self_sqrt hN0]
      refine hNle.trans (le_of_eq ?_)
      field_simp
    have h3 := le_of_mul_le_mul_left h2 hsN
    refine h3.trans (le_of_eq ?_)
    rw [hK']

end Conj3

/-- `‖v‖_{L²(c)} ≤ (1 − q)⁻¹‖g‖_{L²(c)}`, since `v = 𝒮g` and `‖𝒮‖_{L²(c)} ≤ (1 − q)⁻¹`. -/
private lemma drift_v_L2 (d : RespData L) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    {q : ℝ} (hq : 0 ≤ q ∧ q < 1) (hQ : OpNormLe (analyticQ d.G d.β) q) :
    ∑ x, d.mass x * ‖d.v x‖ ^ 2 ≤ (1 - q)⁻¹ ^ 2 * ∑ x, d.mass x * ‖d.gd x‖ ^ 2 := by
  have hu := drift_det hq hQ
  have hh : 0 < d.h := div_pos hβ hm
  set r : Site L → ℂ := fun z => ((d.y z : ℝ) : ℂ) * d.gd z with hr
  have e : ∀ x, ((d.y x : ℝ) : ℂ) * d.v x = ((1 - analyticQ d.G d.β)⁻¹ *ᵥ r) x := by
    intro x
    have : ((d.y x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy x).ne'
    simp only [RespData.v, mulVec, dotProduct, drift_S_apply d hy hu, Finset.mul_sum, hr]
    refine Finset.sum_congr rfl fun z _ => ?_
    push_cast
    field_simp
  have e2 : ∀ x, d.mass x * ‖d.v x‖ ^ 2 = d.h * ‖((1 - analyticQ d.G d.β)⁻¹ *ᵥ r) x‖ ^ 2 := by
    intro x
    rw [← e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hy x), RespData.mass]
    ring
  have e3 : ∀ x, d.mass x * ‖d.gd x‖ ^ 2 = d.h * ‖r x‖ ^ 2 := by
    intro x
    simp only [hr, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hy x),
      RespData.mass]
    ring
  simp_rw [e2, e3, ← Finset.mul_sum]
  calc d.h * ∑ x, ‖((1 - analyticQ d.G d.β)⁻¹ *ᵥ r) x‖ ^ 2 ≤
      d.h * ((1 - q)⁻¹ ^ 2 * ∑ x, ‖r x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (drift_inv_bound hq hQ r) hh.le
    _ = _ := by ring

/-- `(1 + ρ_ao)/(1 + ρ_bo) ≤ 1 + ρ_ab`. -/
private lemma drift_ratio (d : RespData L) (o a b : Site L) :
    (1 + d.rho a o) / (1 + d.rho b o) ≤ 1 + d.rho a b := by
  have h1 := drift_rho_tri d a b o
  have h0 := drift_rho_nonneg d b o
  have h0' := drift_rho_nonneg d a b
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- The weight ratio of (40.10) [ct:drift]: `R_ao^{ek/2}/R_bo^{ek/2} ≤ R_ab^{k/2}` for
`e ∈ {−1, 0, 1}`, `k = 2k'`. -/
private lemma drift_wt (d : RespData L) (o a b : Site L) (k' : ℕ) (e : ℝ)
    (he : e ∈ ({-1, 0, 1} : Set ℝ)) :
    (1 + d.rho a o) ^ (e * ((k' + k' : ℕ) : ℝ) / 2) /
        (1 + d.rho b o) ^ (e * ((k' + k' : ℕ) : ℝ) / 2) ≤ (1 + d.rho a b) ^ k' := by
  have ha : 0 < 1 + d.rho a o := by linarith [drift_rho_nonneg d a o]
  have hb : 0 < 1 + d.rho b o := by linarith [drift_rho_nonneg d b o]
  have hab : 1 ≤ 1 + d.rho a b := by linarith [drift_rho_nonneg d a b]
  rw [← Real.div_rpow ha.le hb.le]
  rcases he with h | h | h
  · rw [h, show (-1 : ℝ) * ((k' + k' : ℕ) : ℝ) / 2 = -(k' : ℝ) by push_cast; ring,
      Real.rpow_neg (div_pos ha hb).le, ← Real.inv_rpow (div_pos ha hb).le, inv_div,
      Real.rpow_natCast]
    refine pow_le_pow_left₀ (div_pos hb ha).le ?_ k'
    rw [drift_rho_comm d a b]
    exact drift_ratio d o b a
  · rw [h, zero_mul, zero_div, Real.rpow_zero]
    exact one_le_pow₀ hab
  · rw [Set.mem_singleton_iff] at h
    rw [h, show (1 : ℝ) * ((k' + k' : ℕ) : ℝ) / 2 = (k' : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    exact pow_le_pow_left₀ (div_pos ha hb).le (drift_ratio d o a b) k'

/-- (40.10) [ct:drift] with the covariance, `u` and `𝒮` bounds of §40.5, at a state where the
tests at level `(q, env, C₀, C_n, n)` hold, `C_*` independent of `env`. -/
theorem ct_drift (q : ℝ) (k n : ℕ) (C₀ Cn κm κp : ℝ) (hq : 0 ≤ q ∧ q < 1)
    (hk : Even k ∧ 12 ≤ k) (hn : k + 20 ≤ n) (hC : 0 < C₀ ∧ 0 < Cn) (hκ : 0 < κm ∧ κm ≤ κp) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ (L : ℕ) [NeZero L] (Y E δ γ s env : ℝ) (v a : Site L → ℝ)
      (G : CellGrid L), 0 < Y → 0 < δ → 0 < γ → γ ≤ 1 → 0 ≤ s → (∀ x, 0 ≤ a x) →
      CtRegTests (ctRegState Y E δ γ s v a (-Complex.I)) q env C₀ Cn n G →
      G.Comparable κm κp (ellOf (ctRegState Y E δ γ s v a (-Complex.I))) →
      1 / (ctRegState Y E δ γ s v a (-Complex.I)).h ≤ (L : ℝ) ^ 2 →
      (∀ x, ‖(ctRegState Y E δ γ s v a (-Complex.I)).v x‖ ≤
        Cst * (ctRegState Y E δ γ s v a (-Complex.I)).m ^ (-(1 / 2 : ℝ))) ∧
      (∀ (o : Site L) (e : ℝ), e ∈ ({-1, 0, 1} : Set ℝ) →
        OpNormLe (diagonal (fun b => ((((1 + (ctRegState Y E δ γ s v a (-Complex.I)).rho b o) ^
              (e * k / 2) : ℝ)) : ℂ)) * (ctRegState Y E δ γ s v a (-Complex.I)).Vc *
            diagonal (fun b => ((((1 + (ctRegState Y E δ γ s v a (-Complex.I)).rho b o) ^
              (-(e * k / 2)) : ℝ)) : ℂ)))
          (Cst * (ctRegState Y E δ γ s v a (-Complex.I)).m ^ (-(1 / 2 : ℝ)))) ∧
      Real.sqrt (∑ x, (ctRegState Y E δ γ s v a (-Complex.I)).mass x *
          ‖(ctRegState Y E δ γ s v a (-Complex.I)).v x‖ ^ 2) ≤
        Cst * Real.sqrt ((ctRegState Y E δ γ s v a (-Complex.I)).h * (L : ℝ) ^ 2) /
          (ctRegState Y E δ γ s v a (-Complex.I)).m ∧
      (∀ b : Site L → ℂ, ∑ j, ‖∑ x, b x * (ctRegState Y E δ γ s v a (-Complex.I)).ξ j x‖ ^ 2 ≤
        (1 - q)⁻¹ ^ 2 * ∑ x, ‖b x‖ ^ 2 / ((ctRegState Y E δ γ s v a (-Complex.I)).β *
          (ctRegState Y E δ γ s v a (-Complex.I)).y x ^ 2)) ∧
      (∀ x, ∑ j, ‖(ctRegState Y E δ γ s v a (-Complex.I)).u j x‖ ^ 2 ≤
        Cst / (ctRegState Y E δ γ s v a (-Complex.I)).m) ∧
      ∀ x, ∑ z, ‖(ctRegState Y E δ γ s v a (-Complex.I)).S x z‖ ≤ Cst := by
  obtain ⟨k', hk'⟩ := hk.1
  subst hk'
  have h1q : 0 < 1 - q := by linarith [hq.2]
  have hsi : 0 ≤ (1 - q)⁻¹ := inv_nonneg.2 h1q.le
  have hCn0 : 0 ≤ Cn := hC.2.le
  have hκp0 : 0 ≤ κp := hκ.1.le.trans hκ.2
  set μ := min κm 1 with hμ
  have hμ0 : 0 < μ := lt_min hκ.1 one_pos
  set KP := 16 * (1 + κp) ^ 4 * C₀ ^ 2 / μ ^ 2 with hKP
  have hKP0 : 0 ≤ KP := by positivity
  set Km := 2 ^ (4 * n) * Cn with hKm
  have hKm0 : 0 ≤ Km := by positivity
  set KI := Real.sqrt (Km * KP) with hKI
  have hKI0 : 0 ≤ KI := Real.sqrt_nonneg _
  set R := 1 + 4 * KI / (1 - q) with hR
  have hR1 : 1 ≤ R := by have : 0 ≤ 4 * KI / (1 - q) := by positivity
                         linarith
  set C6 := 1 + 2 * R ^ 2 * Real.sqrt (Km * KP) / (1 - q) with hC6
  have hC60 : 0 ≤ C6 := by have : 0 ≤ 2 * R ^ 2 * Real.sqrt (Km * KP) / (1 - q) := by positivity
                           linarith
  set KE := (1 - q)⁻¹ ^ 2 + (1 - q)⁻¹ with hKE
  have hKE0 : 0 ≤ KE := by positivity
  set Kb := Real.sqrt (Real.sqrt (Km * KP)) * KE * Real.sqrt Cn with hKb
  have hKb0 : 0 ≤ Kb := by positivity
  set Λ := 16 * (1 + κp) ^ 4 / μ ^ 2 with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set A := Cn * ((1 + Λ) / 2 * Real.sqrt ((1 + Λ) / 2)) with hA
  have hA0 : 0 ≤ A := by positivity
  set K' := KE * Real.sqrt Cn * Real.sqrt (Real.sqrt Cn) * Real.sqrt A with hK'
  have hK'0 : 0 ≤ K' := by positivity
  set C3 := (1 - q)⁻¹ * K' * (C₀ / μ) with hC3
  have hC30 : 0 ≤ C3 := by have := hC.1.le; positivity
  set C5 := (1 - q)⁻¹ ^ 2 * Cn with hC5
  have hC50 : 0 ≤ C5 := by positivity
  have hCK : 0 ≤ C6 * Kb := mul_nonneg hC60 hKb0
  have hCK1 : 0 ≤ (C6 + 1) * Kb := mul_nonneg (by linarith) hKb0
  refine ⟨1 + C6 * Kb + (C6 + 1) * Kb + C3 + C5 + C6, by linarith, ?_⟩
  intro L _ Y E δ γ s env v a G hY hδ hγ hγ1 hs ha hT hG hhL
  set Cst := 1 + C6 * Kb + (C6 + 1) * Kb + C3 + C5 + C6 with hCst
  set d := ctRegState Y E δ γ s v a (-Complex.I) with hd
  obtain ⟨hQ, henv, hcellν, hJ, hCW⟩ := hT
  have hy : ∀ x, 0 < d.y x := fun x => (henv x).1
  obtain ⟨hsym, hW, hTT⟩ := drift_full Y E δ γ s v a hY hδ hγ ha hy
  have hm : 0 < d.m := by
    change 0 < 1 / γ
    positivity
  have hβ : 0 < d.β := by
    change 0 < remVar γ s
    unfold remVar
    positivity
  have hh : 0 < d.h := div_pos hβ hm
  have hh1 : d.h ≤ 1 := by
    change remVar γ s / (1 / γ) ≤ 1
    unfold remVar
    have he : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have he0 : 0 < Real.exp (-s) := Real.exp_pos _
    rw [div_div_eq_mul_div, div_one]
    calc γ * Real.exp (-s) * γ ≤ γ * 1 * γ := by gcongr
      _ ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by ring
  have hJ2 : 0 ≤ d.J (2 * n) := drift_J_nonneg d hm hβ hy _
  have hJ0 : d.J 0 ≤ Cn := by linarith
  have hcm := drift_cellmass d G C₀ hh hcellν
  have hKPb : ∀ a, ∑ b, d.mass b * (1 / (1 + d.rho a b) ^ 4) ≤ KP :=
    drift_planar d G hκ.1 hκp0 hh hh1 hhL hG C₀ hcm
  have hKmb : ∀ a, ∑ b, (1 + d.rho a b) ^ (4 * n) * ‖analyticQ d.G d.β a b‖ ^ 2 ≤
      Km * (d.h * d.y a ^ 2) := by
    intro a
    refine (drift_mom2 d hm hβ hy n a).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hJ (by positivity)) (by have := hy a; positivity))
  have hKIb : ∀ a, ∑ b, ‖analyticQ d.G d.β a b‖ * d.y b * (1 + d.rho a b) ^ 2 ≤ d.y a * KI :=
    drift_mom1 d hm hβ hy n 2 (by omega) hKm0 hKmb hKPb
  have hε : 2 * KI / R ≤ (1 - q) / 2 := by
    rw [div_le_iff₀ (by linarith), hR]
    have : (1 - q) / 2 * (1 + 4 * KI / (1 - q)) = (1 - q) / 2 + 2 * KI := by
      field_simp
      ring
    rw [this]
    linarith
  have hS : ∀ x, ∑ z, ‖d.S x z‖ ≤ C6 := fun x =>
    drift_conj6 d hm hβ hy hsym hq hQ n (by omega) hKm0 hR1 hKmb hKPb hKIb hε x
  have hsm : 0 < Real.sqrt d.m := Real.sqrt_pos.2 hm
  have hmr : d.m ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt d.m := by
    rw [Real.rpow_neg hm.le, ← Real.sqrt_eq_rpow, one_div]
  have hB : OpNormLe d.B (Kb / Real.sqrt d.m) := by
    have h := drift_Bw d hm hβ hy hsym hq hQ n k' (by omega) hKm0 hKmb hKPb hJ0 (fun _ => 1)
      (fun _ => one_pos) (fun a b => by
        rw [div_one]
        exact one_le_pow₀ (by linarith [drift_rho_nonneg d a b]))
    have e : diagonal (fun _ : Site L => ((1 : ℝ) : ℂ)) * d.B *
        diagonal (fun _ : Site L => (((1 : ℝ)⁻¹ : ℝ) : ℂ)) = d.B := by
      simp only [inv_one, Complex.ofReal_one, diagonal_one, Matrix.one_mul, Matrix.mul_one]
    rw [e] at h
    exact h
  have hgd : ∀ x, ‖d.gd x‖ ≤ Kb / Real.sqrt d.m := fun x =>
    drift_gd_le d hm hβ hy hsym hW (by positivity) hB x
  have hv : ∀ x, ‖d.v x‖ ≤ C6 * (Kb / Real.sqrt d.m) := by
    intro x
    simp only [RespData.v, mulVec, dotProduct]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ z, ‖d.S x z * d.gd z‖ ≤ ∑ z, ‖d.S x z‖ * (Kb / Real.sqrt d.m) :=
          Finset.sum_le_sum fun z _ => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hgd z) (norm_nonneg _)
      _ = (∑ z, ‖d.S x z‖) * (Kb / Real.sqrt d.m) := by rw [Finset.sum_mul]
      _ ≤ C6 * (Kb / Real.sqrt d.m) := mul_le_mul_of_nonneg_right (hS x) (by positivity)
  have hKbm : 0 ≤ Kb / Real.sqrt d.m := by positivity
  refine ⟨fun x => ?_, fun o e he => ?_, ?_, fun b => drift_conj4 d hm hβ hy hsym hq hQ b,
    fun x => ?_, fun x => (hS x).trans (by linarith)⟩
  · -- conjunct 1
    rw [hmr]
    calc ‖d.v x‖ ≤ C6 * (Kb / Real.sqrt d.m) := hv x
      _ = C6 * Kb * (1 / Real.sqrt d.m) := by ring
      _ ≤ Cst * (1 / Real.sqrt d.m) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · -- conjunct 2
    set x := e * ((k' + k' : ℕ) : ℝ) / 2 with hx
    set ω : Site L → ℝ := fun b => (1 + d.rho b o) ^ x with hω
    have hω0 : ∀ b, 0 < ω b := fun b =>
      Real.rpow_pos_of_pos (by linarith [drift_rho_nonneg d b o]) _
    have hdiag2 : diagonal (fun b => ((((1 + d.rho b o) ^ (-x)) : ℝ) : ℂ)) =
        diagonal (fun b => (((ω b)⁻¹ : ℝ) : ℂ)) := by
      congr 1
      funext b
      rw [Real.rpow_neg (by linarith [drift_rho_nonneg d b o])]
    change OpNormLe (diagonal (fun b => ((ω b : ℝ) : ℂ)) * d.Vc *
      diagonal (fun b => ((((1 + d.rho b o) ^ (-x)) : ℝ) : ℂ))) _
    rw [hdiag2, RespData.Vc, Matrix.mul_add, Matrix.add_mul]
    have hdv : diagonal (fun b => ((ω b : ℝ) : ℂ)) * diagonal d.v *
        diagonal (fun b => (((ω b)⁻¹ : ℝ) : ℂ)) = diagonal d.v := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1
      funext b
      have : ((ω b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hω0 b).ne'
      push_cast
      field_simp
    rw [hdv]
    have hBw := drift_Bw d hm hβ hy hsym hq hQ n k' (by omega) hKm0 hKmb hKPb hJ0 ω hω0
      (fun a b => drift_wt d o a b k' e he)
    have hsum := drift_op_add (by positivity) hKbm (drift_op_diag hv) hBw
    refine drift_op_mono (by positivity) ?_ hsum
    rw [hmr]
    have e1 : C6 * (Kb / Real.sqrt d.m) + Kb / Real.sqrt d.m =
        (C6 + 1) * Kb * (1 / Real.sqrt d.m) := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · -- conjunct 3
    have hL4 := drift_L4 d G hh hy hsym hTT n (by omega) hCn0 hΛ0 hCW
      (drift_cellsum d G hκ.1 hκp0 hh hh1 hhL hG)
    have hg := drift_gd_L2 d hm hβ hy hsym hW hq hQ hJ0 hA0 hL4
    have hvl := drift_v_L2 d hm hβ hy hq hQ
    have htot := drift_total d G hκ.1 hh hhL hG C₀ hcm
    have hc0 : 0 ≤ ∑ x, d.mass x := Finset.sum_nonneg fun x _ =>
      mul_nonneg hh.le (sq_nonneg _)
    have hg0 : 0 ≤ ∑ x, d.mass x * ‖d.gd x‖ ^ 2 := Finset.sum_nonneg fun x _ =>
      mul_nonneg (mul_nonneg hh.le (sq_nonneg _)) (sq_nonneg _)
    have h1 : Real.sqrt (∑ x, d.mass x * ‖d.v x‖ ^ 2) ≤
        (1 - q)⁻¹ * Real.sqrt (∑ x, d.mass x * ‖d.gd x‖ ^ 2) := by
      calc Real.sqrt (∑ x, d.mass x * ‖d.v x‖ ^ 2) ≤
          Real.sqrt ((1 - q)⁻¹ ^ 2 * ∑ x, d.mass x * ‖d.gd x‖ ^ 2) := Real.sqrt_le_sqrt hvl
        _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsi]
    have h2 : Real.sqrt (∑ x, d.mass x) ≤ C₀ / μ * Real.sqrt (d.h * (L : ℝ) ^ 2) := by
      calc Real.sqrt (∑ x, d.mass x) ≤ Real.sqrt (C₀ ^ 2 * (d.h * (L : ℝ) ^ 2) / μ ^ 2) :=
            Real.sqrt_le_sqrt htot
        _ = _ := by
            rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC.1.le,
              Real.sqrt_sq hμ0.le]
            ring
    have h3 : Real.sqrt (∑ x, d.mass x * ‖d.v x‖ ^ 2) ≤
        C3 * Real.sqrt (d.h * (L : ℝ) ^ 2) / d.m := by
      calc Real.sqrt (∑ x, d.mass x * ‖d.v x‖ ^ 2) ≤
          (1 - q)⁻¹ * (K' * Real.sqrt (∑ x, d.mass x) / d.m) :=
            h1.trans (mul_le_mul_of_nonneg_left hg hsi)
        _ ≤ (1 - q)⁻¹ * (K' * (C₀ / μ * Real.sqrt (d.h * (L : ℝ) ^ 2)) / d.m) := by
            refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2 hK'0) hm.le) hsi
        _ = C3 * Real.sqrt (d.h * (L : ℝ) ^ 2) / d.m := by
            rw [hC3]
            ring
    refine h3.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (Real.sqrt_nonneg _)) hm.le)
  · -- conjunct 5
    refine (drift_conj5 d hm hβ hy hsym hq hQ x).trans ?_
    rw [mul_div_assoc]
    calc (1 - q)⁻¹ ^ 2 * (d.J 0 / d.m) ≤ (1 - q)⁻¹ ^ 2 * (Cn / d.m) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hJ0 hm.le) (sq_nonneg _)
      _ = C5 / d.m := by rw [hC5]; ring
      _ ≤ Cst / d.m := div_le_div_of_nonneg_right (by linarith) hm.le


/-- (40.15) [ct:pair]: Hölder with exponents `2, 4, 4` against the measure `c`. -/
theorem ct_pair (c : Site L → ℝ) (hc : ∀ x, 0 < c x) (K b e : Site L → ℂ) :
    ‖∑ x, K x * b x * e x‖ ≤
      Real.sqrt (∑ x, c x * ‖K x‖ ^ 2) * wNorm 4 c b * wNorm 4 c e := by
  rw [drift_wNorm4 c hc, drift_wNorm4 c hc]
  refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_)
    (drift_holder3 c hc (fun x => ‖K x‖) (fun x => ‖b x‖) (fun x => ‖e x‖)))
  exact Finset.sum_congr rfl fun x _ => by rw [norm_mul, norm_mul]

end Anderson2D.Native
