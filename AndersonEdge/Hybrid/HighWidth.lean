module

public import AndersonEdge.Hybrid.FormTest
public import AndersonEdge.Lift.Exact

/-!
# High passive widths on the physical lattice

§33.5 [sub:hybrid-5]: the resolvent with the absorption `ωβy` as the inverse of
`L_h − V + iτ[y]` in counting units, the form norm of the real perturbation `V` in `‖·‖_τ`, the
second norm of a point column, and the passive diagonal at every width `ω ≥ u^{200}`.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Evol

noncomputable section

namespace AndersonEdge

variable {l l' : ℕ} [NeZero l] [NeZero l']

/-- The real perturbation `V = X + d − β Re ν − T_*` of `4 − A` at the physical root, §33.5
[sub:hybrid-5], in counting units. -/
def LiftData.wV (P : LiftData l l') : Matrix (Site l) (Site l) ℂ :=
  (diagonal fun x => ((P.X x + P.d - warmBeta P.u P.h * (P.dat.ν x).re : ℝ) : ℂ)) - P.resid

/-- The inverse `(4 − A − V + i[a])⁻¹` with the absorption `a`, §33.5 [sub:hybrid-5]; for
`a = ωβy` it is `−G_ω`. -/
def LiftData.absG (P : LiftData l l') (a : Site l → ℝ) : Matrix (Site l) (Site l) ℂ :=
  ((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l - P.wV +
    diagonal fun x => (a x : ℂ) * Complex.I)⁻¹

/-- What §33.5 [sub:hybrid-5] reads of the physical state at `s_w`, for the constants `C_g` of the
form test and `C_q` of the local second norm: the root, `Im ν` in `[1/32, 1]`, the center `m + c`,
the signed sum of scaled norm `32u^{128}`, the marked diagonal, and the test of the potential. -/
structure HybridPt (Cg Cq : ℝ) (P : LiftData l l') : Prop where
  /-- The ranges of the size, the mesh and the side. -/
  scale : RestartScale l P.u P.h 4
  /-- `0 ≤ d ≤ h²`. -/
  energy : 0 ≤ P.d ∧ P.d ≤ P.h ^ 2
  /-- The base matrix is real symmetric. -/
  real : RealSym P.base
  /-- The state is that of the positive root at the size `u` and the width `β_w`. -/
  state : P.dat.m = P.u ∧ P.dat.β = warmBeta P.u P.h ∧ P.dat.G = (P.pen P.dat.ν)⁻¹ ∧
    IsPositiveRoot (respHam' P.base P.X) (4 - P.d) (warmBeta P.u P.h) P.dat.ν
  /-- `1/32 ≤ y ≤ 1`. -/
  range : ∀ x, 1 / 32 ≤ P.dat.y x ∧ P.dat.y x ≤ 1
  /-- The physical center `m₀ = m + c`. -/
  center : 1 / 8 ≤ P.m.im ∧ P.m.im ≤ 1 / 2 ∧ |P.m.re + P.c| ≤ 2 * P.u
  /-- The field near the center. -/
  near : ∀ x, ‖P.dat.ν x - (P.m + (P.c : ℂ))‖ ≤ 1 / 8
  /-- The signed sum. -/
  signed : OpNormLe (∑ j, liftMat P.a₀ (P.Bl j)) (32 * P.u ^ 128 * P.h ^ 2)
  /-- The marked diagonal. -/
  diag : LocalDiag P.h Cq (liftDiag P.a₀ P.q)
  /-- The form test of the potential. -/
  form : HybridForm Cg P.u P.h P.X

/-! ### The operator `4 − A − V + i[a]` -/

/-- `Re⟨f, (4 − A)f⟩` is the gradient term of `‖f‖_τ²`, §33.5 [sub:hybrid-5]. -/
private lemma high_energy_hop {n : ℕ} [NeZero n] (f : Site n → ℂ) :
    (star f ⬝ᵥ (((4 : ℂ) • (1 : Matrix (Site n) (Site n) ℂ) - Anderson2D.hopping n) *ᵥ f)).re =
      gridEnergy f := by
  have hmul : ∀ x : Site n, (Anderson2D.hopping n *ᵥ f) x =
      f (x + (1, 0)) + f (x - (1, 0)) + f (x + (0, 1)) + f (x - (0, 1)) := fun x => by
    simp [Anderson2D.hopping, mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
  set c : Site n → Site n → ℝ := fun e x => (star (f x) * f (x + e)).re with hc
  have hshift : ∀ e : Site n, ∑ x, ‖f (x + e)‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := fun e =>
    Equiv.sum_comp (Equiv.addRight e) (fun x => ‖f x‖ ^ 2)
  have hback : ∀ e : Site n, ∑ x, (star (f x) * f (x - e)).re = ∑ x, c e x := fun e => by
    rw [← Equiv.sum_comp (Equiv.addRight e) (fun x => (star (f x) * f (x - e)).re)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right, hc, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  have hsq : ∀ e x : Site n, ‖f (x + e) - f x‖ ^ 2 =
      ‖f (x + e)‖ ^ 2 + ‖f x‖ ^ 2 - 2 * c e x := fun e x => by
    simp only [hc, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hE : gridEnergy f = 4 * (∑ x, ‖f x‖ ^ 2) -
      (2 * (∑ x, c (1, 0) x) + 2 * (∑ x, c (0, 1) x)) := by
    simp only [gridEnergy, hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hshift]
    ring
  have hA : ∑ x, (star (f x) * (Anderson2D.hopping n *ᵥ f) x).re =
      2 * (∑ x, c (1, 0) x) + 2 * (∑ x, c (0, 1) x) := by
    simp only [hmul, mul_add, Complex.add_re, Finset.sum_add_distrib, hback]
    simp only [hc]
    ring
  have h4 : ∑ x, (star (f x) * ((4 : ℂ) * f x)).re = 4 * ∑ x, ‖f x‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hE, ← hA, ← h4, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re]
  simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.re_sum]

/-- The form of a real diagonal. -/
private lemma high_diag_form {n : ℕ} [NeZero n] (r : Site n → ℝ) (f : Site n → ℂ) :
    star f ⬝ᵥ ((diagonal fun x => (r x : ℂ)) *ᵥ f) = ((∑ x, r x * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mulVec_diagonal, Pi.star_apply, mul_left_comm, Complex.star_def, Complex.conj_mul',
    Complex.ofReal_mul, Complex.ofReal_pow]

/-- The diagonal `i[a]` splits the form of `K + i[a]` into the real and the imaginary part. -/
private lemma high_form_abs {n : ℕ} [NeZero n] {K : Matrix (Site n) (Site n) ℂ}
    (hK : K.IsHermitian) (a : Site n → ℝ) (v : Site n → ℂ) :
    (star v ⬝ᵥ ((K + diagonal fun x => (a x : ℂ) * Complex.I) *ᵥ v)).im =
        ∑ z, a z * ‖v z‖ ^ 2 ∧
      (star v ⬝ᵥ ((K + diagonal fun x => (a x : ℂ) * Complex.I) *ᵥ v)).re =
        (star v ⬝ᵥ (K *ᵥ v)).re := by
  have e : (diagonal fun x => (a x : ℂ) * Complex.I) =
      Complex.I • diagonal fun x => (a x : ℂ) := by
    rw [← diagonal_smul]
    congr 1
    funext x
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  have h : star v ⬝ᵥ ((diagonal fun x => (a x : ℂ) * Complex.I) *ᵥ v) =
      Complex.I * ((∑ x, a x * ‖v x‖ ^ 2 : ℝ) : ℂ) := by
    rw [e, smul_mulVec, dotProduct_smul, smul_eq_mul, high_diag_form]
  have h0 : (star v ⬝ᵥ (K *ᵥ v)).im = 0 := hK.im_star_dotProduct_mulVec_self v
  rw [add_mulVec, dotProduct_add, h, Complex.add_im, Complex.add_re, h0, zero_add,
    Complex.I_mul_im, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, add_zero]
  exact ⟨rfl, rfl⟩

/-- `K + i[a]` is invertible for Hermitian `K` and a positive absorption `a`. -/
private lemma high_inverse {n : ℕ} [NeZero n] {K : Matrix (Site n) (Site n) ℂ}
    (hK : K.IsHermitian) {a : Site n → ℝ} (ha : ∀ x, 0 < a x) :
    (K + diagonal fun x => (a x : ℂ) * Complex.I) *
      (K + diagonal fun x => (a x : ℂ) * Complex.I)⁻¹ = 1 := by
  refine mul_nonsing_inv _ (isUnit_iff_ne_zero.2 fun h0 => ?_)
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 := (high_form_abs hK a v).1
  rw [hMv, dotProduct_zero, Complex.zero_im] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ =>
    mul_nonneg (ha z).le (sq_nonneg ‖v z‖)).1 h1.symm
  refine hv (funext fun z => ?_)
  rcases mul_eq_zero.1 (h2 z (Finset.mem_univ z)) with h | h
  · exact absurd h (ha z).ne'
  · simpa using h

/-- Ward's identity for a column of the inverse of `K + i[a]`: `Im G_xx = −∑_z a_z|G_zx|²`. -/
private lemma high_ward {n : ℕ} [NeZero n] {K : Matrix (Site n) (Site n) ℂ}
    (hK : K.IsHermitian) {a : Site n → ℝ} (ha : ∀ x, 0 < a x) (x : Site n) :
    (((K + diagonal fun x => (a x : ℂ) * Complex.I)⁻¹) x x).im =
      -∑ z, a z * ‖((K + diagonal fun x => (a x : ℂ) * Complex.I)⁻¹) z x‖ ^ 2 := by
  have h1 := high_inverse hK ha
  obtain ⟨G, hG⟩ : ∃ G, G = (K + diagonal fun x => (a x : ℂ) * Complex.I)⁻¹ := ⟨_, rfl⟩
  rw [← hG] at h1 ⊢
  have hcol : (K + diagonal fun x => (a x : ℂ) * Complex.I) *ᵥ (fun z => G z x) =
      Pi.single x 1 := by
    funext z
    have h := congrFun (congrFun h1 z) x
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [Pi.single_apply]
    exact h
  have h2 := (high_form_abs hK a (fun z => G z x)).1
  rw [hcol, dotProduct_single, mul_one, Pi.star_apply, Complex.star_def, Complex.conj_im] at h2
  linarith

/-! ### The matrix of the physical state -/

/-- `4 − A − V = 4 − (A − T_*) − (X + d − β Re ν)`. -/
private lemma high_base_eq (P : LiftData l l') :
    (4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l - P.wV =
      (4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - P.base -
        diagonal fun x => ((P.X x + P.d - warmBeta P.u P.h * (P.dat.ν x).re : ℝ) : ℂ) := by
  unfold LiftData.wV LiftData.base
  abel

/-- `4 − A − V` is Hermitian and symmetric, and so is `V`. -/
private lemma high_herm {Cg Cq : ℝ} {P : LiftData l l'} (hP : HybridPt Cg Cq P) :
    ((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l - P.wV).IsHermitian ∧
      ((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l - P.wV)ᵀ =
        (4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l - P.wV ∧
      P.wV.IsHermitian := by
  have h4 : ((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofNat]
  have hD : (diagonal fun x =>
      ((P.X x + P.d - warmBeta P.u P.h * (P.dat.ν x).re : ℝ) : ℂ)).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal _)
  have hbt : P.baseᵀ = P.base := by
    ext x y
    rw [transpose_apply, ← hP.real.1.apply x y, Complex.star_def]
    exact (Complex.conj_eq_iff_im.2 (hP.real.2 y x)).symm
  have hK : ((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l -
      P.wV).IsHermitian := by
    rw [high_base_eq]
    exact (h4.sub hP.real.1).sub hD
  refine ⟨hK, ?_, ?_⟩
  · rw [high_base_eq, transpose_sub, transpose_sub, transpose_smul, transpose_one, hbt,
      diagonal_transpose]
  · have e : P.wV = ((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l) -
        ((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l - P.wV) := by
      abel
    rw [e]
    exact (h4.sub Anderson2D.hopping_isHermitian).sub hK

/-- The positivity of the width, the mesh and `y` at a state. -/
private lemma high_pos {Cg Cq : ℝ} {P : LiftData l l'} (hP : HybridPt Cg Cq P) :
    0 < P.h ∧ 0 < P.u ∧ 0 < P.dat.β ∧ ∀ x, 0 < P.dat.y x := by
  have hh := hP.scale.mesh.1
  have hu : 0 < P.u := lt_of_lt_of_le one_pos hP.scale.size
  refine ⟨hh, hu, ?_, fun x => lt_of_lt_of_le (by norm_num) (hP.range x).1⟩
  rw [hP.state.2.1]
  unfold warmBeta
  positivity

/-- The pencil at the field `ν + i(ω − 1)y` is `−(4 − A − V + iωβ[y])`, §33.5 [sub:hybrid-5]. -/
private lemma high_pencil {Cg Cq : ℝ} {P : LiftData l l'} (hP : HybridPt Cg Cq P) (ω : ℝ) :
    P.pen (fun x => P.dat.ν x + (((ω - 1) * P.dat.y x : ℝ) : ℂ) * Complex.I) =
      -((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l - P.wV +
        diagonal fun x => ((ω * P.dat.β * P.dat.y x : ℝ) : ℂ) * Complex.I) := by
  have hβ := hP.state.2.1
  ext x z
  by_cases hxz : x = z
  · subst hxz
    have e : P.dat.ν x = ((P.dat.ν x).re : ℂ) + (P.dat.y x : ℂ) * Complex.I :=
      (Complex.re_add_im _).symm
    simp only [LiftData.pen, fieldPencil, respHam', LiftData.base, LiftData.wV, hβ,
      Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, one_apply_eq,
      diagonal_apply_eq, smul_eq_mul]
    conv_lhs => rw [e]
    push_cast
    ring
  · simp only [LiftData.pen, fieldPencil, respHam', LiftData.base, LiftData.wV, Matrix.sub_apply,
      Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, one_apply_ne hxz,
      diagonal_apply_ne _ hxz, smul_eq_mul]
    ring

/-- The diagonal of `N_ω = (C_ω − C_ω^*)/(2i)` is the imaginary part of that of `C_ω`, for every
matrix `C`. -/
private lemma high_passive_im {n : ℕ} [NeZero n] (C : Matrix (Site n) (Site n) ℂ) (ω : ℝ)
    (x : Site n) : (passiveN C ω x x).re = (passiveC C ω x x).im := by
  unfold passiveN
  rw [Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, Complex.star_def,
    Complex.sub_conj, smul_eq_mul]
  have e : (2 * Complex.I)⁻¹ * (((2 * (passiveC C ω x x).im : ℝ) : ℂ) * Complex.I) =
      ((passiveC C ω x x).im : ℂ) := by
    have := Complex.I_ne_zero
    push_cast
    field_simp
  rw [e, Complex.ofReal_re]

/-- `C_ω = β[√y]G_ω[√y]`, where `G_ω` is the inverse of the pencil at `ν + i(ω − 1)y`,
§33.5 [sub:hybrid-5]. -/
private lemma high_passive_C {Cg Cq : ℝ} {P : LiftData l l'} (hP : HybridPt Cg Cq P) {ω : ℝ}
    (hN : IsUnit (P.pen fun x => P.dat.ν x +
      (((ω - 1) * P.dat.y x : ℝ) : ℂ) * Complex.I).det) :
    passiveC P.dat.C ω = (P.dat.β : ℂ) •
      (diagonal (fun x => (Real.sqrt (P.dat.y x) : ℂ)) *
        (P.pen fun x => P.dat.ν x + (((ω - 1) * P.dat.y x : ℝ) : ℂ) * Complex.I)⁻¹ *
        diagonal fun x => (Real.sqrt (P.dat.y x) : ℂ)) := by
  obtain ⟨-, -, hβ0, hy⟩ := high_pos hP
  have hβ := hP.state.2.1
  have hP0 : IsUnit (P.pen P.dat.ν).det := hP.state.2.2.2.1
  obtain ⟨S, hS⟩ : ∃ S : Matrix (Site l) (Site l) ℂ,
      S = diagonal fun x => (Real.sqrt (P.dat.y x) : ℂ) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Site l) (Site l) ℂ,
      T = diagonal fun x => ((Real.sqrt (P.dat.y x) : ℂ))⁻¹ := ⟨_, rfl⟩
  have hr : ∀ x, (Real.sqrt (P.dat.y x) : ℂ) ≠ 0 := fun x => by
    exact_mod_cast (Real.sqrt_pos.2 (hy x)).ne'
  have hST : S * T = 1 := by
    rw [hS, hT, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun x => mul_inv_cancel₀ (hr x))
  have hTS : T * S = 1 := by
    rw [hS, hT, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun x => inv_mul_cancel₀ (hr x))
  have hC : P.dat.C = (P.dat.β : ℂ) • (S * (P.pen P.dat.ν)⁻¹ * S) := by
    rw [← hP.state.2.2.1, hS]
    ext a b
    simp only [RespData.C, of_apply, Matrix.smul_apply, mul_diagonal, diagonal_mul, smul_eq_mul]
    ring
  have hNT : T * (P.pen fun x => P.dat.ν x +
        (((ω - 1) * P.dat.y x : ℝ) : ℂ) * Complex.I) * T =
      T * P.pen P.dat.ν * T -
        ((P.dat.β : ℂ) * (Complex.I * ((ω - 1 : ℝ) : ℂ))) • 1 := by
    have e : (P.pen fun x => P.dat.ν x + (((ω - 1) * P.dat.y x : ℝ) : ℂ) * Complex.I) =
        P.pen P.dat.ν - diagonal fun x =>
          (P.dat.β : ℂ) * ((((ω - 1) * P.dat.y x : ℝ) : ℂ) * Complex.I) := by
      unfold LiftData.pen
      rw [root_pencil_eq, root_pencil_eq, ← hβ, sub_sub, diagonal_add]
      congr 1
      refine congrArg diagonal (funext fun x => ?_)
      ring
    rw [e, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    rw [hT, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one, ← diagonal_smul]
    refine congrArg diagonal (funext fun x => ?_)
    have h2 : (Real.sqrt (P.dat.y x) : ℂ) ^ 2 = (P.dat.y x : ℂ) := by
      exact_mod_cast Real.sq_sqrt (hy x).le
    have h3 := hr x
    rw [Pi.smul_apply, smul_eq_mul, mul_one]
    push_cast
    rw [← h2]
    field_simp
  have hβc : (P.dat.β : ℂ) ≠ 0 := by exact_mod_cast hβ0.ne'
  have hCinv : (P.dat.C)⁻¹ = (P.dat.β : ℂ)⁻¹ • (T * P.pen P.dat.ν * T) := by
    refine inv_eq_right_inv ?_
    rw [hC, smul_mul_smul_comm, mul_inv_cancel₀ hβc, one_smul]
    calc S * (P.pen P.dat.ν)⁻¹ * S * (T * P.pen P.dat.ν * T)
        = S * (P.pen P.dat.ν)⁻¹ * (S * T) * P.pen P.dat.ν * T := by
          simp only [Matrix.mul_assoc]
      _ = S * ((P.pen P.dat.ν)⁻¹ * P.pen P.dat.ν) * T := by
          rw [hST, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul _ hP0, Matrix.mul_one, hST]
  have hdiff : (P.dat.C)⁻¹ - (Complex.I * ((ω - 1 : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) =
      (P.dat.β : ℂ)⁻¹ • (T * (P.pen fun x => P.dat.ν x +
        (((ω - 1) * P.dat.y x : ℝ) : ℂ) * Complex.I) * T) := by
    rw [hNT, smul_sub, ← hCinv, smul_smul, inv_mul_cancel_left₀ hβc]
  unfold passiveC
  rw [← hS, hdiff]
  refine inv_eq_right_inv ?_
  rw [smul_mul_smul_comm, inv_mul_cancel₀ hβc, one_smul]
  obtain ⟨N, hNd⟩ : ∃ N, N = P.pen fun x => P.dat.ν x +
      (((ω - 1) * P.dat.y x : ℝ) : ℂ) * Complex.I := ⟨_, rfl⟩
  rw [← hNd] at hN ⊢
  calc T * N * T * (S * N⁻¹ * S) = T * N * (T * S) * N⁻¹ * S := by
        simp only [Matrix.mul_assoc]
    _ = T * (N * N⁻¹) * S := by
        rw [hTS, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [mul_nonsing_inv _ hN, Matrix.mul_one, hTS]

/-- The resolvent at the width `ω` is `−(4 − A − V + iωβ[y])⁻¹`, and the passive diagonal is the
absorption of its column, by Ward's identity at that width, §33.5 [sub:hybrid-5]. -/
theorem width_ward {Cg Cq : ℝ} {P : LiftData l l'} (hP : HybridPt Cg Cq P) {ω : ℝ} (hω : 1 ≤ ω) :
    let G := P.absG fun x => ω * P.dat.β * P.dat.y x
    (P.pen fun x => P.dat.ν x + (((ω - 1) * P.dat.y x : ℝ) : ℂ) * Complex.I)⁻¹ = -G ∧
      ∀ x, (passiveN P.dat.C ω x x).re / (P.dat.m * P.dat.mass x) =
        ω * P.dat.β * (∑ z, P.dat.y z * ‖G z x‖ ^ 2) / P.dat.y x := by
  intro G
  obtain ⟨-, hu, hβ0, hy⟩ := high_pos hP
  have hK := (high_herm hP).1
  have ha : ∀ x, 0 < ω * P.dat.β * P.dat.y x := fun x =>
    mul_pos (mul_pos (lt_of_lt_of_le one_pos hω) hβ0) (hy x)
  have h1 := high_inverse hK ha
  have hpen := high_pencil hP ω
  have hG : G = ((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l - P.wV +
      diagonal fun x => ((ω * P.dat.β * P.dat.y x : ℝ) : ℂ) * Complex.I)⁻¹ := rfl
  have hNG : (P.pen fun x => P.dat.ν x + (((ω - 1) * P.dat.y x : ℝ) : ℂ) * Complex.I) *
      (-G) = 1 := by
    rw [hpen, neg_mul_neg, hG]
    exact h1
  have hinv : (P.pen fun x => P.dat.ν x + (((ω - 1) * P.dat.y x : ℝ) : ℂ) * Complex.I)⁻¹ = -G :=
    inv_eq_right_inv hNG
  refine ⟨hinv, fun x => ?_⟩
  have hN := isUnit_det_of_right_inverse hNG
  have hward := high_ward hK ha x
  rw [← hG] at hward
  have hCx : passiveC P.dat.C ω x x = -((P.dat.β : ℂ) * (P.dat.y x : ℂ) * G x x) := by
    rw [high_passive_C hP hN, hinv, Matrix.smul_apply, mul_diagonal, diagonal_mul,
      Matrix.neg_apply, smul_eq_mul]
    have h2 : (Real.sqrt (P.dat.y x) : ℂ) * (Real.sqrt (P.dat.y x) : ℂ) = (P.dat.y x : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hy x).le
    rw [← h2]
    ring
  have hre : (passiveN P.dat.C ω x x).re =
      P.dat.β * P.dat.y x * ∑ z, ω * P.dat.β * P.dat.y z * ‖G z x‖ ^ 2 := by
    rw [high_passive_im, hCx, Complex.neg_im, ← Complex.ofReal_mul, Complex.im_ofReal_mul, hward]
    ring
  have hsum : ∑ z, ω * P.dat.β * P.dat.y z * ‖G z x‖ ^ 2 =
      ω * P.dat.β * ∑ z, P.dat.y z * ‖G z x‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  have hmass : P.dat.m * P.dat.mass x = P.dat.β * P.dat.y x ^ 2 := by
    have hm : P.dat.m ≠ 0 := by rw [hP.state.1]; exact hu.ne'
    unfold RespData.mass RespData.h
    field_simp
  have hyx := (hy x).ne'
  have hb := hβ0.ne'
  rw [hre, hsum, hmass]
  field_simp

/-! ### The norm `‖·‖_τ` -/

private lemma high_tau_nonneg {n : ℕ} [NeZero n] {h τ : ℝ} (hτ : 0 ≤ τ) (f : Site n → ℂ) :
    0 ≤ tauSq h τ f := by
  have hE : 0 ≤ gridEnergy f := by
    unfold gridEnergy
    positivity
  exact add_nonneg hE (mul_nonneg hτ (by positivity))

private lemma high_tau_mass {n : ℕ} [NeZero n] (h τ : ℝ) (f : Site n → ℂ) :
    τ * (h ^ 2 * ∑ x, ‖f x‖ ^ 2) ≤ tauSq h τ f := by
  have hE : 0 ≤ gridEnergy f := by
    unfold gridEnergy
    positivity
  unfold tauSq
  linarith

private lemma high_tau_smul {n : ℕ} [NeZero n] (h τ : ℝ) (c : ℂ) (f : Site n → ℂ) :
    tauSq h τ (c • f) = ‖c‖ ^ 2 * tauSq h τ f := by
  unfold tauSq gridEnergy
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, norm_mul, mul_pow, ← mul_add,
    ← Finset.mul_sum]
  ring

private lemma high_tau_parallelogram {n : ℕ} [NeZero n] (h τ : ℝ) (f g : Site n → ℂ) :
    tauSq h τ (f + g) + tauSq h τ (f - g) = 2 * tauSq h τ f + 2 * tauSq h τ g := by
  have key : ∀ a b : ℂ, ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b => by
    rw [parallelogram_law_with_norm ℂ a b]
    ring
  have hE : gridEnergy (f + g) + gridEnergy (f - g) =
      2 * gridEnergy f + 2 * gridEnergy g := by
    unfold gridEnergy
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e : ∀ e : Site n,
        ‖(f + g) (x + e) - (f + g) x‖ ^ 2 + ‖(f - g) (x + e) - (f - g) x‖ ^ 2 =
          2 * ‖f (x + e) - f x‖ ^ 2 + 2 * ‖g (x + e) - g x‖ ^ 2 := fun e => by
      have e1 : (f + g) (x + e) - (f + g) x = (f (x + e) - f x) + (g (x + e) - g x) := by
        rw [Pi.add_apply, Pi.add_apply]
        ring
      have e2 : (f - g) (x + e) - (f - g) x = (f (x + e) - f x) - (g (x + e) - g x) := by
        rw [Pi.sub_apply, Pi.sub_apply]
        ring
      rw [e1, e2]
      exact key _ _
    linear_combination e (1, 0) + e (0, 1)
  have hM : (∑ x, ‖(f + g) x‖ ^ 2) + (∑ x, ‖(f - g) x‖ ^ 2) =
      2 * (∑ x, ‖f x‖ ^ 2) + 2 * ∑ x, ‖g x‖ ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => key _ _
  unfold tauSq
  linear_combination hE + τ * h ^ 2 * hM

/-- Polarization in `‖·‖_τ`: a Hermitian form bounded by `κ‖f‖_τ²` on the diagonal is bounded by
`κ‖f‖_τ‖g‖_τ`. -/
private lemma high_polar {n : ℕ} [NeZero n] {h τ κ : ℝ} (hh : 0 < h) (hτ : 0 < τ) (hκ : 0 ≤ κ)
    {V : Matrix (Site n) (Site n) ℂ} (hV : V.IsHermitian)
    (H : ∀ f : Site n → ℂ, |(star f ⬝ᵥ (V *ᵥ f)).re| ≤ κ * tauSq h τ f) (f g : Site n → ℂ) :
    ‖star f ⬝ᵥ (V *ᵥ g)‖ ≤ κ * (Real.sqrt (tauSq h τ f) * Real.sqrt (tauSq h τ g)) := by
  have hsym : ∀ f g : Site n → ℂ, (star g ⬝ᵥ (V *ᵥ f)).re = (star f ⬝ᵥ (V *ᵥ g)).re :=
    fun f g => by
    have e : star (star f ⬝ᵥ (V *ᵥ g)) = star g ⬝ᵥ (V *ᵥ f) := by
      rw [star_dotProduct, star_star, star_mulVec, hV.eq, ← dotProduct_mulVec]
    rw [← e, Complex.star_def, Complex.conj_re]
  have key : ∀ f g : Site n → ℂ,
      (star f ⬝ᵥ (V *ᵥ g)).re ≤ κ * (tauSq h τ f + tauSq h τ g) / 2 := fun f g => by
    have e : (star (f + g) ⬝ᵥ (V *ᵥ (f + g))).re - (star (f - g) ⬝ᵥ (V *ᵥ (f - g))).re =
        4 * (star f ⬝ᵥ (V *ᵥ g)).re := by
      simp only [star_add, star_sub, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct,
        dotProduct_add, dotProduct_sub, Complex.add_re, Complex.sub_re, hsym f g]
      ring
    have h1 := (abs_le.1 (H (f + g))).2
    have h2 := (abs_le.1 (H (f - g))).1
    have h3 := congrArg (κ * ·) (high_tau_parallelogram h τ f g)
    simp only [mul_add] at h3
    linarith
  have zero : ∀ f : Site n → ℂ, tauSq h τ f = 0 → f = 0 := fun f hf => by
    have h1 := high_tau_mass h τ f
    rw [hf] at h1
    have h2 : 0 < τ * h ^ 2 := mul_pos hτ (pow_pos hh 2)
    have h3 : ∑ x, ‖f x‖ ^ 2 ≤ 0 := by
      refine le_of_mul_le_mul_left ?_ h2
      rw [mul_zero, mul_assoc]
      exact h1
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg ‖f x‖).1
      (le_antisymm h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    funext x
    have h5 := h4 x (Finset.mem_univ x)
    simpa using h5
  have re_le : ∀ f g : Site n → ℂ, (star f ⬝ᵥ (V *ᵥ g)).re ≤
      κ * (Real.sqrt (tauSq h τ f) * Real.sqrt (tauSq h τ g)) := fun f g => by
    have nf := high_tau_nonneg (h := h) hτ.le f
    have ng := high_tau_nonneg (h := h) hτ.le g
    have r0 : 0 ≤ κ * (Real.sqrt (tauSq h τ f) * Real.sqrt (tauSq h τ g)) :=
      mul_nonneg hκ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rcases nf.eq_or_lt with hf | hf
    · rw [zero f hf.symm, star_zero, zero_dotProduct, Complex.zero_re]
      rwa [zero f hf.symm] at r0
    rcases ng.eq_or_lt with hg | hg
    · rw [zero g hg.symm, mulVec_zero, dotProduct_zero, Complex.zero_re]
      rwa [zero g hg.symm] at r0
    obtain ⟨a, ha⟩ : ∃ a, a = Real.sqrt (tauSq h τ f) := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = Real.sqrt (tauSq h τ g) := ⟨_, rfl⟩
    have a0 : 0 < a := ha ▸ Real.sqrt_pos.2 hf
    have b0 : 0 < b := hb ▸ Real.sqrt_pos.2 hg
    have a2 : tauSq h τ f = a ^ 2 := by rw [ha, Real.sq_sqrt nf]
    have b2 : tauSq h τ g = b ^ 2 := by rw [hb, Real.sq_sqrt ng]
    obtain ⟨t, ht⟩ : ∃ t, t = Real.sqrt (b / a) := ⟨_, rfl⟩
    have t0 : 0 < t := ht ▸ Real.sqrt_pos.2 (div_pos b0 a0)
    have t2 : t ^ 2 = b / a := by rw [ht, Real.sq_sqrt (div_pos b0 a0).le]
    have tc : (t : ℂ) ≠ 0 := by exact_mod_cast t0.ne'
    have e : star ((t : ℂ) • f) ⬝ᵥ (V *ᵥ ((t : ℂ)⁻¹ • g)) = star f ⬝ᵥ (V *ᵥ g) := by
      rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, Complex.star_def,
        Complex.conj_ofReal, smul_smul, mul_inv_cancel₀ tc, one_smul]
    have h1 := key ((t : ℂ) • f) ((t : ℂ)⁻¹ • g)
    rw [e, high_tau_smul, high_tau_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg t0.le, inv_pow, t2, a2, b2] at h1
    have h2 : b / a * a ^ 2 + (b / a)⁻¹ * b ^ 2 = 2 * (a * b) := by
      have := a0.ne'
      have := b0.ne'
      field_simp
      ring
    rw [h2] at h1
    rw [← ha, ← hb]
    linarith
  obtain ⟨z, hz⟩ : ∃ z, z = star f ⬝ᵥ (V *ᵥ g) := ⟨_, rfl⟩
  rw [← hz]
  by_cases h0 : z = 0
  · rw [h0, norm_zero]
    exact mul_nonneg hκ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (starRingEnd ℂ) z / (‖z‖ : ℂ) := ⟨_, rfl⟩
  have hc1 : ‖c‖ = 1 := by
    rw [hc, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hn.le,
      div_self hn.ne']
  have hcz : c * z = (‖z‖ : ℂ) := by
    have h1 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [hc, div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_assoc, div_self h1, mul_one]
  have h2 := re_le f (c • g)
  rw [mulVec_smul, dotProduct_smul, ← hz, smul_eq_mul, hcz, Complex.ofReal_re,
    high_tau_smul, hc1, one_pow, one_mul] at h2
  exact h2

/-- `|⟨f, Mf⟩| ≤ t‖f‖²` for `‖M‖ ≤ t`. -/
private lemma high_opForm {n : ℕ} [NeZero n] {M : Matrix (Site n) (Site n) ℂ} {t : ℝ}
    (ht : 0 ≤ t) (hM : OpNormLe M t) (f : Site n → ℂ) :
    ‖star f ⬝ᵥ (M *ᵥ f)‖ ≤ t * ∑ x, ‖f x‖ ^ 2 := by
  have h0 : 0 ≤ ∑ x, ‖f x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ‖star f ⬝ᵥ (M *ᵥ f)‖ ≤ ∑ x, ‖f x‖ * ‖(M *ᵥ f) x‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [Pi.star_apply, norm_mul, norm_star]
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => ‖f x‖) fun x => ‖(M *ᵥ f) x‖
  have h3 : Real.sqrt (∑ x, ‖(M *ᵥ f) x‖ ^ 2) ≤ t * Real.sqrt (∑ x, ‖f x‖ ^ 2) := by
    have e : Real.sqrt (t ^ 2 * ∑ x, ‖f x‖ ^ 2) = t * Real.sqrt (∑ x, ‖f x‖ ^ 2) := by
      rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
    rw [← e]
    exact Real.sqrt_le_sqrt (hM f)
  refine h1.trans (h2.trans ((mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)).trans_eq ?_))
  rw [mul_left_comm, Real.mul_self_sqrt h0]

/-! ### The form of the real perturbation -/

/-- The quadratic form of `V`, split into the potential minus the marked diagonal, the energy and
field shift, and the signed sum. -/
private lemma high_wV_form (P : LiftData l l') (f : Site l → ℂ) :
    (star f ⬝ᵥ (P.wV *ᵥ f)).re =
      (∑ x, (P.X x - liftDiag P.a₀ P.q x) * ‖f x‖ ^ 2) +
        (∑ x, (P.d - warmBeta P.u P.h * (P.dat.ν x).re) * ‖f x‖ ^ 2) -
        (star f ⬝ᵥ ((∑ j, liftMat P.a₀ (P.Bl j)) *ᵥ f)).re := by
  have e : P.wV = (diagonal fun x => ((P.X x - liftDiag P.a₀ P.q x : ℝ) : ℂ)) +
      (diagonal fun x => ((P.d - warmBeta P.u P.h * (P.dat.ν x).re : ℝ) : ℂ)) -
      ∑ j, liftMat P.a₀ (P.Bl j) := by
    have e2 : (diagonal fun x =>
          ((P.X x + P.d - warmBeta P.u P.h * (P.dat.ν x).re : ℝ) : ℂ)) =
        (diagonal fun x => ((P.X x - liftDiag P.a₀ P.q x : ℝ) : ℂ)) +
          (diagonal fun x => ((P.d - warmBeta P.u P.h * (P.dat.ν x).re : ℝ) : ℂ)) +
          diagonal fun x => ((liftDiag P.a₀ P.q x : ℝ) : ℂ) := by
      rw [diagonal_add, diagonal_add]
      refine congrArg diagonal (funext fun x => ?_)
      push_cast
      ring
    unfold LiftData.wV LiftData.resid residSum
    rw [e2]
    abel
  rw [e, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, high_diag_form,
    high_diag_form, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]

/-- The shift of the energy and of the field is at most `2h²`, §33.5 [sub:hybrid-5]. -/
private lemma high_shift {Cg Cq : ℝ} {P : LiftData l l'} (hP : HybridPt Cg Cq P)
    (hu : 40 ≤ P.u) (x : Site l) :
    |P.d - warmBeta P.u P.h * (P.dat.ν x).re| ≤ 2 * P.h ^ 2 := by
  have hu0 : 0 < P.u := by linarith
  have hh := hP.scale.mesh.1
  have hre : |(P.dat.ν x).re| ≤ 3 * P.u := by
    have h1 := (Complex.abs_re_le_norm _).trans (hP.near x)
    rw [Complex.sub_re, Complex.add_re, Complex.ofReal_re] at h1
    have h2 := hP.center.2.2
    have h3 := abs_add_le ((P.dat.ν x).re - (P.m.re + P.c)) (P.m.re + P.c)
    rw [sub_add_cancel] at h3
    linarith
  have hβ : warmBeta P.u P.h = P.h ^ 2 / P.u ^ 61 := by
    unfold warmBeta
    have e : Real.exp (-(60 * Real.log P.u)) = (P.u ^ 60)⁻¹ := by
      rw [Real.exp_neg, show (60 : ℝ) * Real.log P.u = Real.log (P.u ^ 60) by
        rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos hu0 60)]
    rw [e, show P.u ^ 61 = P.u * P.u ^ 60 by ring]
    field_simp
  have hβν : |warmBeta P.u P.h * (P.dat.ν x).re| ≤ P.h ^ 2 := by
    have hb : 0 ≤ warmBeta P.u P.h := by rw [hβ]; positivity
    rw [abs_mul, abs_of_nonneg hb]
    refine (mul_le_mul_of_nonneg_left hre hb).trans ?_
    have h60 : 3 ≤ P.u ^ 60 := by
      have := le_self_pow₀ (show 1 ≤ P.u by linarith) (show (60 : ℕ) ≠ 0 by norm_num)
      linarith
    rw [hβ, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hu0 61)]
    have e : P.u ^ 61 = P.u * P.u ^ 60 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by
      have := mul_le_mul_of_nonneg_right h60 hu0.le
      linarith) (sq_nonneg _)
  have hd : |P.d| ≤ P.h ^ 2 := by
    rw [abs_of_nonneg hP.energy.1]
    exact hP.energy.2
  have h1 := abs_sub P.d (warmBeta P.u P.h * (P.dat.ν x).re)
  linarith

/-- The bound of the quadratic form of `V` from the bound `κ₀` of the potential minus the marked
diagonal, the signed norm and the shifts divided by `τ`, §33.5 [sub:hybrid-5]. -/
private lemma high_wV_bound {Cg Cq : ℝ} {P : LiftData l l'} (hP : HybridPt Cg Cq P)
    (hu : 40 ≤ P.u) {τ κ₀ : ℝ} (hτ : 0 < τ)
    (h0 : ∀ f : Site l → ℂ, |∑ x, (P.X x - liftDiag P.a₀ P.q x) * ‖f x‖ ^ 2| ≤
      κ₀ * tauSq P.h τ f) (f : Site l → ℂ) :
    |(star f ⬝ᵥ (P.wV *ᵥ f)).re| ≤ (κ₀ + (32 * P.u ^ 128 + 2) / τ) * tauSq P.h τ f := by
  have hu0 : 0 < P.u := by linarith
  have hh := hP.scale.mesh.1
  set M := ∑ x, ‖f x‖ ^ 2 with hM
  have M0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 := h0 f
  have h2 : |∑ x, (P.d - warmBeta P.u P.h * (P.dat.ν x).re) * ‖f x‖ ^ 2| ≤ 2 * P.h ^ 2 * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hM, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖f x‖)]
    exact mul_le_mul_of_nonneg_right (high_shift hP hu x) (sq_nonneg _)
  have h3 : |(star f ⬝ᵥ ((∑ j, liftMat P.a₀ (P.Bl j)) *ᵥ f)).re| ≤
      32 * P.u ^ 128 * P.h ^ 2 * M :=
    (Complex.abs_re_le_norm _).trans (high_opForm (by positivity) hP.signed f)
  have h4 : P.h ^ 2 * M ≤ tauSq P.h τ f / τ := by
    rw [le_div_iff₀ hτ, mul_comm]
    exact high_tau_mass P.h τ f
  have h5 : (32 * P.u ^ 128 + 2) * (P.h ^ 2 * M) ≤
      (32 * P.u ^ 128 + 2) / τ * tauSq P.h τ f := by
    have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 32 * P.u ^ 128 + 2 by positivity)
    exact this.trans_eq (by ring)
  rw [high_wV_form]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linear_combination h1 + h2 + h3 + h5

/-- The size above which `L ≥ 200 log u`, §33.5 [sub:hybrid-5]. -/
private lemma high_list : ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → 200 * Real.log u ≤ Lower.listCost u := by
  obtain ⟨u₀, H⟩ := Lower.scaleOrder_eventually 0 (show (0 : ℝ) < 1 / 200 by norm_num)
  refine ⟨u₀, fun u hu => ?_⟩
  have h := (H u hu).insert_list
  rw [pow_zero, one_mul] at h
  have := Real.sqrt_nonneg (Lower.insertTime u)
  linarith

/-- The form norm of the real perturbation in `‖·‖_τ`, §33.5 [sub:hybrid-5], as a bilinear bound:
`u^{−8}` for `τ ≥ u^{139}` and a mesh below `u^{−12}/8`, and `u⁴e^{−L}` at `τ = e^{4L}` for a mesh
below `e^{−L}/8`. -/
theorem width_form (Cg Cq : ℝ) (hg : 1 ≤ Cg) (hq : 0 ≤ Cq) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ (l l' : ℕ) [NeZero l] [NeZero l'] (P : LiftData l l'), u₀ ≤ P.u → HybridPt Cg Cq P →
      (8 * P.h ≤ P.u ^ (-(12 : ℝ)) → ∀ τ : ℝ, P.u ^ (139 : ℝ) ≤ τ → ∀ f g : Site l → ℂ,
        ‖star f ⬝ᵥ (P.wV *ᵥ g)‖ ≤ P.u ^ (-(8 : ℝ)) *
          (Real.sqrt (tauSq P.h τ f) * Real.sqrt (tauSq P.h τ g))) ∧
      (8 * P.h ≤ Real.exp (-Lower.listCost P.u) → ∀ f g : Site l → ℂ,
        ‖star f ⬝ᵥ (P.wV *ᵥ g)‖ ≤ P.u ^ 4 * Real.exp (-Lower.listCost P.u) *
          (Real.sqrt (tauSq P.h (Real.exp (4 * Lower.listCost P.u)) f) *
            Real.sqrt (tauSq P.h (Real.exp (4 * Lower.listCost P.u)) g))) := by
  obtain ⟨u₁, hu₁, H1⟩ := hybrid_small Cg Cq hg hq
  obtain ⟨u₂, H2⟩ := high_list
  refine ⟨max (max 100 u₁) u₂, le_trans (by norm_num : (1 : ℝ) ≤ 100)
    ((le_max_left _ _).trans (le_max_left _ _)), fun l l' _ _ P hu hP => ?_⟩
  have hu100 : 100 ≤ P.u := (le_max_left _ _).trans ((le_max_left _ _).trans hu)
  have huu₁ : u₁ ≤ P.u := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
  have hL := H2 P.u ((le_max_right _ _).trans hu)
  have hu0 : 0 < P.u := by linarith
  have hu1 : 1 ≤ P.u := by linarith
  have hh := hP.scale.mesh.1
  obtain ⟨a1, a2⟩ := H1 l P.u P.h 4 huu₁ hP.scale P.X (liftDiag P.a₀ P.q) hP.form hP.diag
  have herm := (high_herm hP).2.2
  refine ⟨fun hmesh τ hτ f g => ?_, fun hmesh f g => ?_⟩
  · have hτ' : P.u ^ 139 ≤ τ := by rwa [Real.rpow_ofNat] at hτ
    have hτ0 : 0 < τ := lt_of_lt_of_le (pow_pos hu0 139) hτ'
    have e8 : P.u ^ (-(8 : ℝ)) = (P.u ^ 8)⁻¹ := by
      rw [Real.rpow_neg hu0.le, Real.rpow_ofNat]
    have e9 : P.u ^ (-(9 : ℝ)) = (P.u ^ 9)⁻¹ := by
      rw [Real.rpow_neg hu0.le, Real.rpow_ofNat]
    have hk : (P.u ^ 9)⁻¹ + (32 * P.u ^ 128 + 2) / τ ≤ (P.u ^ 8)⁻¹ := by
      have h1 : (32 * P.u ^ 128 + 2) / τ ≤ 34 * P.u ^ 128 / P.u ^ 139 := by
        have h2 : 1 ≤ P.u ^ 128 := one_le_pow₀ hu1
        exact div_le_div₀ (by positivity) (by linarith) (pow_pos hu0 139) hτ'
      have h3 : 34 * P.u ^ 128 / P.u ^ 139 = 34 / P.u ^ 11 := by
        rw [show P.u ^ 139 = P.u ^ 128 * P.u ^ 11 by ring]
        field_simp
      have h4 : (P.u ^ 9)⁻¹ + 34 / P.u ^ 11 ≤ (P.u ^ 8)⁻¹ := by
        have h5 : (P.u ^ 8)⁻¹ - ((P.u ^ 9)⁻¹ + 34 / P.u ^ 11) =
            (P.u ^ 3 - P.u ^ 2 - 34) / P.u ^ 11 := by
          have := hu0.ne'
          field_simp
          ring
        have h6 : 0 ≤ P.u ^ 3 - P.u ^ 2 - 34 := by
          have h7 : 100 * P.u ^ 2 ≤ P.u ^ 3 := by
            rw [show P.u ^ 3 = P.u * P.u ^ 2 by ring]
            exact mul_le_mul_of_nonneg_right hu100 (sq_nonneg _)
          have h8 : (100 : ℝ) ^ 2 ≤ P.u ^ 2 := pow_le_pow_left₀ (by norm_num) hu100 2
          nlinarith
        have h9 : 0 ≤ (P.u ^ 3 - P.u ^ 2 - 34) / P.u ^ 11 := div_nonneg h6 (by positivity)
        linarith
      linarith
    have key : ∀ f : Site l → ℂ,
        |(star f ⬝ᵥ (P.wV *ᵥ f)).re| ≤ (P.u ^ 8)⁻¹ * tauSq P.h τ f := fun f => by
      refine (high_wV_bound hP (by linarith) hτ0 (fun g => ?_) f).trans
        (mul_le_mul_of_nonneg_right hk (high_tau_nonneg hτ0.le f))
      rw [← e9]
      exact a1 hmesh τ hτ g
    rw [e8]
    exact high_polar hh hτ0 (by positivity) herm key f g
  · set L := Lower.listCost P.u with hLdef
    have hlog : 0 ≤ Real.log P.u := Real.log_nonneg hu1
    have hexp : P.u ^ 600 ≤ Real.exp (3 * L) := by
      rw [show P.u ^ 600 = Real.exp (600 * Real.log P.u) by
        rw [show (600 : ℝ) * Real.log P.u = Real.log (P.u ^ 600) by rw [Real.log_pow]; norm_num,
          Real.exp_log (pow_pos hu0 600)]]
      exact Real.exp_le_exp.2 (by linarith)
    have hk : P.u ^ 3 * Real.exp (-L) + (32 * P.u ^ 128 + 2) / Real.exp (4 * L) ≤
        P.u ^ 4 * Real.exp (-L) := by
      have h1 : 32 * P.u ^ 128 + 2 ≤ P.u ^ 3 * Real.exp (3 * L) := by
        have h2 : 1 ≤ P.u ^ 128 := one_le_pow₀ hu1
        have h3 : 34 * P.u ^ 128 ≤ P.u ^ 600 := by
          have h4 : (34 : ℝ) ≤ P.u ^ 472 := by
            have := le_self_pow₀ hu1 (show (472 : ℕ) ≠ 0 by norm_num)
            linarith
          rw [show P.u ^ 600 = P.u ^ 472 * P.u ^ 128 by rw [← pow_add]]
          exact mul_le_mul_of_nonneg_right h4 (by positivity)
        have h5 : Real.exp (3 * L) ≤ P.u ^ 3 * Real.exp (3 * L) :=
          le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hu1)
        linarith
      have h6 : (32 * P.u ^ 128 + 2) / Real.exp (4 * L) ≤ P.u ^ 3 * Real.exp (-L) := by
        rw [div_le_iff₀ (Real.exp_pos _), mul_assoc, ← Real.exp_add,
          show -L + 4 * L = 3 * L by ring]
        exact h1
      have h7 : 2 * P.u ^ 3 ≤ P.u ^ 4 := by
        rw [show P.u ^ 4 = P.u * P.u ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h8 := mul_le_mul_of_nonneg_right h7 (Real.exp_pos (-L)).le
      linarith
    have key : ∀ f : Site l → ℂ, |(star f ⬝ᵥ (P.wV *ᵥ f)).re| ≤
        P.u ^ 4 * Real.exp (-L) * tauSq P.h (Real.exp (4 * L)) f := fun f =>
      (high_wV_bound hP (by linarith) (Real.exp_pos _) (fun g => a2 hmesh g) f).trans
        (mul_le_mul_of_nonneg_right hk (high_tau_nonneg (Real.exp_pos _).le f))
    exact high_polar hh (Real.exp_pos _) (by positivity) herm key f g

/-! ### The point column -/

/-- The energy of a solution of `(4 − A − V + i[a])g = F` with `a = h²τη`, `η ≥ 1/32`, and a
perturbation of form at most `1/2` in `‖·‖_τ`: the imaginary and the real form test. -/
private lemma high_energy {Cg Cq : ℝ} {P : LiftData l l'} (hP : HybridPt Cg Cq P) {τ κ : ℝ}
    (hτ : 0 < τ) (hκ : κ ≤ 1 / 2) {η : Site l → ℝ} (hη : ∀ x, 1 / 32 ≤ η x)
    (g F : Site l → ℂ)
    (heq : ((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l - P.wV +
      diagonal fun x => ((P.h ^ 2 * (τ * η x) : ℝ) : ℂ) * Complex.I) *ᵥ g = F)
    (hV : ‖star g ⬝ᵥ (P.wV *ᵥ g)‖ ≤ κ * tauSq P.h τ g) :
    tauSq P.h τ g ≤ 66 * ‖star g ⬝ᵥ F‖ ∧
      τ * (P.h ^ 2 * ∑ z, ‖g z‖ ^ 2) ≤ 32 * ‖star g ⬝ᵥ F‖ := by
  have hh := hP.scale.mesh.1
  have hK := (high_herm hP).1
  have h1 := high_form_abs hK (fun x => P.h ^ 2 * (τ * η x)) g
  rw [heq] at h1
  obtain ⟨him, hre⟩ := h1
  have hn := high_tau_nonneg (h := P.h) hτ.le g
  have hmass : τ * (P.h ^ 2 * ∑ z, ‖g z‖ ^ 2) ≤ 32 * ‖star g ⬝ᵥ F‖ := by
    have h2 : τ * P.h ^ 2 * (1 / 32) * ∑ z, ‖g z‖ ^ 2 ≤
        ∑ z, P.h ^ 2 * (τ * η z) * ‖g z‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have := mul_le_mul_of_nonneg_left (hη z) (show 0 ≤ P.h ^ 2 * τ by positivity)
      linear_combination this
    have h3 := (le_abs_self _).trans (Complex.abs_im_le_norm (star g ⬝ᵥ F))
    linear_combination 32 * h2 + 32 * h3 + 32 * him.symm.le
  have hgrad : gridEnergy g ≤ ‖star g ⬝ᵥ F‖ + κ * tauSq P.h τ g := by
    have e : (star g ⬝ᵥ (((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l -
        P.wV) *ᵥ g)).re = gridEnergy g - (star g ⬝ᵥ (P.wV *ᵥ g)).re := by
      rw [sub_mulVec, dotProduct_sub, Complex.sub_re, high_energy_hop]
    have h2 := (le_abs_self _).trans (Complex.abs_re_le_norm (star g ⬝ᵥ F))
    have h3 := (le_abs_self _).trans ((Complex.abs_re_le_norm (star g ⬝ᵥ (P.wV *ᵥ g))).trans hV)
    linarith
  refine ⟨?_, hmass⟩
  have h4 : tauSq P.h τ g = gridEnergy g + τ * (P.h ^ 2 * ∑ z, ‖g z‖ ^ 2) := rfl
  have h5 := mul_le_mul_of_nonneg_right hκ hn
  linarith

/-- The point column at `τ ≥ u^{139}` for every absorption `h²τη` with `1/32 ≤ η ≤ 1`, §33.5
[sub:hybrid-5]: the inverse exists and is symmetric, `‖f‖_τ² ≤ Cu` and `τ‖f‖²_{2,μ} ≤ C`. The
constant does not depend on the constants of the point. -/
theorem width_point : ∃ C : ℝ, 0 < C ∧ ∀ Cg Cq : ℝ, 1 ≤ Cg → 0 ≤ Cq → ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ (l l' : ℕ) [NeZero l] [NeZero l'] (P : LiftData l l'), u₀ ≤ P.u → HybridPt Cg Cq P →
    8 * P.h ≤ P.u ^ (-(12 : ℝ)) → ∀ (τ : ℝ) (η : Site l → ℝ), P.u ^ (139 : ℝ) ≤ τ →
    (∀ x, 1 / 32 ≤ η x ∧ η x ≤ 1) →
      let K := P.absG fun x => P.h ^ 2 * (τ * η x)
      ((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l - P.wV +
          diagonal fun x => ((P.h ^ 2 * (τ * η x) : ℝ) : ℂ) * Complex.I) * K = 1 ∧ Kᵀ = K ∧
        ∀ x, tauSq P.h τ (fun z => K z x) ≤ C * P.u ∧
          τ * (P.h ^ 2 * ∑ z, ‖K z x‖ ^ 2) ≤ C := by
  obtain ⟨C1, hC1, H1⟩ := tau_point
  obtain ⟨C2, hC2, H2⟩ := absorb_energy
  obtain ⟨C3, hC3, H3⟩ := absorb_l2
  set B := Real.sqrt C2 + Real.sqrt C3 with hB
  have hB0 : 0 ≤ B := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨4356 * C1 + 2 * C3 + 8712 * B ^ 2, by positivity, fun Cg Cq hg hq => ?_⟩
  obtain ⟨u₁, -, H4⟩ := width_form Cg Cq hg hq
  refine ⟨max 2 u₁, le_trans one_le_two (le_max_left _ _),
    fun l l' _ _ P hu hP hmesh τ η hτ hη => ?_⟩
  intro K
  have hu2 : 2 ≤ P.u := (le_max_left _ _).trans hu
  have hu0 : 0 < P.u := by linarith
  have hu1 : 1 ≤ P.u := by linarith
  have hh := hP.scale.mesh.1
  have hτ1 : 1 ≤ τ := le_trans (Real.one_le_rpow hu1 (by norm_num)) hτ
  have hτ0 : 0 < τ := by linarith
  have hK := (high_herm hP).1
  have ha : ∀ x, 0 < P.h ^ 2 * (τ * η x) := fun x =>
    mul_pos (pow_pos hh 2) (mul_pos hτ0 (lt_of_lt_of_le (by norm_num) (hη x).1))
  have hMK := high_inverse hK ha
  have hKdef : K = ((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l - P.wV +
      diagonal fun x => ((P.h ^ 2 * (τ * η x) : ℝ) : ℂ) * Complex.I)⁻¹ := rfl
  rw [← hKdef] at hMK
  have hKt : Kᵀ = K := by
    rw [hKdef, transpose_nonsing_inv, transpose_add, (high_herm hP).2.1, diagonal_transpose]
  -- the form of the perturbation
  have h8 : P.u ^ (-(8 : ℝ)) = (P.u ^ 8)⁻¹ := by
    rw [Real.rpow_neg hu0.le, Real.rpow_ofNat]
  have hκ : P.u ^ (-(8 : ℝ)) ≤ 1 / 2 := by
    rw [h8, one_div]
    refine inv_anti₀ two_pos (hu2.trans (le_self_pow₀ hu1 (by norm_num)))
  have hform := (H4 l l' P ((le_max_right _ _).trans hu) hP).1 hmesh τ hτ
  have hformd : ∀ g : Site l → ℂ, ‖star g ⬝ᵥ (P.wV *ᵥ g)‖ ≤
      P.u ^ (-(8 : ℝ)) * tauSq P.h τ g := fun g => by
    have h1 := hform g g
    rwa [Real.mul_self_sqrt (high_tau_nonneg hτ0.le g)] at h1
  refine ⟨hMK, hKt, fun x => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f : Site l → ℂ, f = fun z => K z x := ⟨_, rfl⟩
  have hfs : (fun z => K z x) = f := hf.symm
  have hfa : ∀ z, K z x = f z := fun z => (congrFun hfs z)
  simp only [hfa]
  have hcol : ((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l - P.wV +
      diagonal fun x => ((P.h ^ 2 * (τ * η x) : ℝ) : ℂ) * Complex.I) *ᵥ f = Pi.single x 1 := by
    funext z
    have h := congrFun (congrFun hMK z) x
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [Pi.single_apply, hf]
    exact h
  have h1 := high_energy hP hτ0 hκ (fun z => (hη z).1) f _ hcol (hformd f)
  have hsrc : ‖star f ⬝ᵥ (Pi.single x 1 : Site l → ℂ)‖ = ‖f x‖ := by
    rw [dotProduct_single, mul_one, Pi.star_apply, norm_star]
  rw [hsrc] at h1
  have hpoint : ‖f x‖ ≤ 66 * C1 * P.u := by
    have h2 := H1 l P.u P.h 4 τ hP.scale hτ1 f x
    have h3 := mul_le_mul_of_nonneg_left h1.1 (show 0 ≤ C1 * P.u by positivity)
    rcases (norm_nonneg (f x)).eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    refine le_of_mul_le_mul_right ?_ h0
    calc ‖f x‖ * ‖f x‖ = ‖f x‖ ^ 2 := (sq _).symm
      _ ≤ C1 * P.u * (66 * ‖f x‖) := h2.trans h3
      _ = 66 * C1 * P.u * ‖f x‖ := by ring
  have hfirst : tauSq P.h τ f ≤ 4356 * C1 * P.u := by
    refine h1.1.trans ?_
    linear_combination 66 * hpoint
  refine ⟨hfirst.trans (mul_le_mul_of_nonneg_right
    (by linarith [sq_nonneg B]) hu0.le), ?_⟩
  -- the second norm, by comparison with the free kernel at `Y = 1/4`
  obtain ⟨hA0, -, hE0⟩ := H2 l P.u P.h 4 τ (1 / 4) hP.scale hτ1 (by norm_num) (by norm_num)
  have hl2 := H3 l P.h τ (1 / 4) hh hP.scale.mesh.2 (le_trans one_le_two hP.scale.side) hτ1
    (by norm_num) (by norm_num) x
  set a₀ := P.h ^ 2 * (τ * (1 / 4)) with ha₀
  obtain ⟨f0, hf0⟩ : ∃ f0 : Site l → ℂ, f0 = fun z => absKernel l a₀ z x := ⟨_, rfl⟩
  have hf0s : ∀ z, absKernel l a₀ z x = f0 z := fun z => (congrFun hf0 z).symm
  simp only [hf0s] at hl2
  have hE0x : tauSq P.h τ f0 ≤ C2 * P.u := by
    have := hE0 x
    rwa [← hf0] at this
  have hcol0 : ((4 + (a₀ : ℂ) * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ) -
      Anderson2D.hopping l) *ᵥ f0 = Pi.single x 1 := by
    funext z
    have h := congrFun (congrFun hA0 z) x
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [Pi.single_apply, hf0]
    exact h
  set g := f - f0 with hgdef
  set D : Matrix (Site l) (Site l) ℂ :=
    diagonal fun z => (((a₀ - P.h ^ 2 * (τ * η z) : ℝ)) : ℂ) * Complex.I with hD
  have hMdec : ((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l - P.wV +
        diagonal fun x => ((P.h ^ 2 * (τ * η x) : ℝ) : ℂ) * Complex.I) =
      ((4 + (a₀ : ℂ) * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l) -
        P.wV - D := by
    have e : (diagonal fun x => ((P.h ^ 2 * (τ * η x) : ℝ) : ℂ) * Complex.I) =
        ((a₀ : ℂ) * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ) - D := by
      rw [hD, ← diagonal_one, ← diagonal_smul, diagonal_sub]
      refine congrArg diagonal (funext fun z => ?_)
      rw [Pi.smul_apply, smul_eq_mul, mul_one]
      push_cast
      ring
    rw [e, add_smul]
    abel
  have hgeq : ((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l - P.wV +
      diagonal fun x => ((P.h ^ 2 * (τ * η x) : ℝ) : ℂ) * Complex.I) *ᵥ g =
        P.wV *ᵥ f0 + D *ᵥ f0 := by
    rw [hgdef, mulVec_sub, hcol, hMdec, sub_mulVec, sub_mulVec, hcol0]
    abel
  have h2 := high_energy hP hτ0 hκ (fun z => (hη z).1) g _ hgeq (hformd g)
  have hn := high_tau_nonneg (h := P.h) hτ0.le g
  have hsq0 : Real.sqrt (tauSq P.h τ f0) ≤ Real.sqrt C2 * Real.sqrt P.u := by
    rw [← Real.sqrt_mul hC2.le]
    exact Real.sqrt_le_sqrt hE0x
  have hsmall : P.u ^ (-(8 : ℝ)) * Real.sqrt P.u ≤ 1 := by
    have h3 : Real.sqrt P.u ≤ P.u ^ 8 := by
      have h4 : Real.sqrt P.u ≤ P.u := by
        refine Real.sqrt_le_iff.2 ⟨hu0.le, ?_⟩
        rw [sq]
        exact le_mul_of_one_le_left hu0.le hu1
      exact h4.trans (le_self_pow₀ hu1 (by norm_num))
    rw [h8, inv_mul_le_iff₀ (pow_pos hu0 8), mul_one]
    exact h3
  have hV0 : ‖star g ⬝ᵥ (P.wV *ᵥ f0)‖ ≤ Real.sqrt (tauSq P.h τ g) * Real.sqrt C2 := by
    refine (hform g f0).trans ?_
    have h3 := mul_le_mul_of_nonneg_left hsq0 (show 0 ≤ P.u ^ (-(8 : ℝ)) *
      Real.sqrt (tauSq P.h τ g) from mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.sqrt_nonneg _))
    have h4 := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ Real.sqrt (tauSq P.h τ g) *
      Real.sqrt C2 from mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    linear_combination h3 + h4
  have hDf : ‖star g ⬝ᵥ (D *ᵥ f0)‖ ≤ Real.sqrt (tauSq P.h τ g) * Real.sqrt C3 := by
    have h3 : ‖star g ⬝ᵥ (D *ᵥ f0)‖ ≤ (P.h ^ 2 * τ) * ∑ z, ‖g z‖ * ‖f0 z‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      rw [hD, mulVec_diagonal, Pi.star_apply, norm_mul, norm_mul, norm_mul, norm_star,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have h4 : |a₀ - P.h ^ 2 * (τ * η z)| ≤ P.h ^ 2 * τ := by
        have h5 : a₀ - P.h ^ 2 * (τ * η z) = P.h ^ 2 * τ * (1 / 4 - η z) := by
          rw [ha₀]
          ring
        rw [h5, abs_mul, abs_of_nonneg (by positivity : 0 ≤ P.h ^ 2 * τ)]
        refine mul_le_of_le_one_right (by positivity) (abs_le.2 ⟨?_, ?_⟩)
        · linarith [(hη z).2]
        · linarith [(hη z).1]
      have h6 := mul_le_mul_of_nonneg_right h4
        (mul_nonneg (norm_nonneg (g z)) (norm_nonneg (f0 z)))
      linear_combination h6
    have h7 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun z => ‖g z‖) fun z => ‖f0 z‖
    have h8' : ∀ v : Site l → ℂ, Real.sqrt (τ * (P.h ^ 2 * ∑ z, ‖v z‖ ^ 2)) =
        Real.sqrt (P.h ^ 2 * τ) * Real.sqrt (∑ z, ‖v z‖ ^ 2) := fun v => by
      rw [show τ * (P.h ^ 2 * ∑ z, ‖v z‖ ^ 2) = (P.h ^ 2 * τ) * ∑ z, ‖v z‖ ^ 2 by ring,
        Real.sqrt_mul (by positivity)]
    have h9 : (P.h ^ 2 * τ) * (Real.sqrt (∑ z, ‖g z‖ ^ 2) * Real.sqrt (∑ z, ‖f0 z‖ ^ 2)) =
        Real.sqrt (τ * (P.h ^ 2 * ∑ z, ‖g z‖ ^ 2)) *
          Real.sqrt (τ * (P.h ^ 2 * ∑ z, ‖f0 z‖ ^ 2)) := by
      rw [h8', h8']
      linear_combination -(Real.sqrt (∑ z, ‖g z‖ ^ 2) * Real.sqrt (∑ z, ‖f0 z‖ ^ 2)) *
        Real.mul_self_sqrt (show 0 ≤ P.h ^ 2 * τ by positivity)
    refine h3.trans ((mul_le_mul_of_nonneg_left h7 (by positivity)).trans (h9.le.trans ?_))
    exact mul_le_mul (Real.sqrt_le_sqrt (high_tau_mass _ _ _)) (Real.sqrt_le_sqrt hl2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hF : ‖star g ⬝ᵥ (P.wV *ᵥ f0 + D *ᵥ f0)‖ ≤ Real.sqrt (tauSq P.h τ g) * B := by
    rw [dotProduct_add, hB, mul_add]
    exact (norm_add_le _ _).trans (add_le_add hV0 hDf)
  have hroot : Real.sqrt (tauSq P.h τ g) ≤ 66 * B := by
    have h3 : tauSq P.h τ g ≤ 66 * (Real.sqrt (tauSq P.h τ g) * B) :=
      h2.1.trans (mul_le_mul_of_nonneg_left hF (by norm_num))
    rcases (Real.sqrt_nonneg (tauSq P.h τ g)).eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    refine le_of_mul_le_mul_right ?_ h0
    rw [Real.mul_self_sqrt hn]
    linear_combination h3
  have hg2 : tauSq P.h τ g ≤ (66 * B) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2
    rwa [Real.sq_sqrt hn] at this
  have hsum : ∑ z, ‖f z‖ ^ 2 ≤ 2 * (∑ z, ‖f0 z‖ ^ 2) + 2 * ∑ z, ‖g z‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    have h3 : f z = f0 z + g z := by
      rw [hgdef, Pi.sub_apply]
      ring
    have h4 := pow_le_pow_left₀ (norm_nonneg (f z)) (h3 ▸ norm_add_le (f0 z) (g z)) 2
    linarith [sq_nonneg (‖f0 z‖ - ‖g z‖)]
  have h5 := mul_le_mul_of_nonneg_left hsum (show 0 ≤ τ * P.h ^ 2 by positivity)
  have h6 := (high_tau_mass P.h τ g).trans hg2
  have h7 : (0 : ℝ) ≤ 4356 * C1 := by positivity
  linear_combination h5 + 2 * hl2 + 2 * h6 + h7

/-! ### The passive diagonal and the removal of the perturbation -/

/-- The passive diagonal at every width `ω ≥ u^{200}`, §33.5 [sub:hybrid-5], with one constant for
all widths and all masks; the absorption is `τ = ωu^{−61} ≥ u^{139}`. -/
theorem width_passive : ∃ C : ℝ, 0 < C ∧ ∀ Cg Cq : ℝ, 1 ≤ Cg → 0 ≤ Cq → ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ (l l' : ℕ) [NeZero l] [NeZero l'] (P : LiftData l l'), u₀ ≤ P.u → HybridPt Cg Cq P →
    8 * P.h ≤ P.u ^ (-(12 : ℝ)) → ∀ ω : ℝ, P.u ^ (200 : ℝ) ≤ ω → ∀ x : Site l,
      (passiveN P.dat.C ω x x).re / (P.dat.m * P.dat.mass x) ≤ C := by
  obtain ⟨C, hC, H⟩ := width_point
  refine ⟨32 * C, by positivity, fun Cg Cq hg hq => ?_⟩
  obtain ⟨u₀, hu₀, H1⟩ := H Cg Cq hg hq
  refine ⟨u₀, hu₀, fun l l' _ _ P hu hP hmesh ω hω x => ?_⟩
  have hu1 : 1 ≤ P.u := hu₀.trans hu
  have hu0 : 0 < P.u := by linarith
  have hh := hP.scale.mesh.1
  have hω1 : 1 ≤ ω := le_trans (Real.one_le_rpow hu1 (by norm_num)) hω
  have hτ : P.u ^ (139 : ℝ) ≤ ω / P.u ^ 61 := by
    rw [le_div_iff₀ (pow_pos hu0 61), Real.rpow_ofNat, ← pow_add]
    rwa [Real.rpow_ofNat] at hω
  obtain ⟨-, -, H2⟩ := H1 l l' P hu hP hmesh _ P.dat.y hτ hP.range
  have h2 := (H2 x).2
  have habs : (fun x => ω * P.dat.β * P.dat.y x) =
      fun x => P.h ^ 2 * (ω / P.u ^ 61 * P.dat.y x) := by
    funext z
    have e : Real.exp (-(60 * Real.log P.u)) = (P.u ^ 60)⁻¹ := by
      rw [Real.exp_neg, show (60 : ℝ) * Real.log P.u = Real.log (P.u ^ 60) by
        rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos hu0 60)]
    rw [hP.state.2.1]
    unfold warmBeta
    rw [e, show P.u ^ 61 = P.u * P.u ^ 60 by ring]
    field_simp
  rw [((width_ward hP hω1).2 x), habs]
  set G := P.absG fun x => P.h ^ 2 * (ω / P.u ^ 61 * P.dat.y x) with hG
  have hy := (high_pos hP).2.2.2
  have hsum : ∑ z, P.dat.y z * ‖G z x‖ ^ 2 ≤ ∑ z, ‖G z x‖ ^ 2 :=
    Finset.sum_le_sum fun z _ => mul_le_of_le_one_left (sq_nonneg _) (hP.range z).2
  have h0 : 0 ≤ ∑ z, ‖G z x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hβ : ω * P.dat.β = P.h ^ 2 * (ω / P.u ^ 61) := by
    have h3 := congrFun habs x
    have h4 := (hy x).ne'
    refine mul_right_cancel₀ h4 ?_
    linear_combination h3
  rw [hβ, div_le_iff₀ (hy x)]
  have h5 : P.h ^ 2 * (ω / P.u ^ 61) * ∑ z, P.dat.y z * ‖G z x‖ ^ 2 ≤
      P.h ^ 2 * (ω / P.u ^ 61) * ∑ z, ‖G z x‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_left hsum (mul_nonneg (sq_nonneg _) (div_nonneg ?_ ?_))
    · linarith
    · positivity
  have h6 : P.h ^ 2 * (ω / P.u ^ 61) * ∑ z, ‖G z x‖ ^ 2 ≤ C := by
    linear_combination h2
  have h7 := mul_le_mul_of_nonneg_left (hP.range x).1 (show 0 ≤ 32 * C by positivity)
  linarith

/-- The change of an entry when the real perturbation is removed at `τ = e^{4L}`, §33.5
[sub:hybrid-5], by point duality on both sides, for a constant absorption `Y`. -/
theorem width_remove (Cg Cq : ℝ) (hg : 1 ≤ Cg) (hq : 0 ≤ Cq) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ (l l' : ℕ) [NeZero l] [NeZero l'] (P : LiftData l l'), u₀ ≤ P.u → HybridPt Cg Cq P →
    8 * P.h ≤ Real.exp (-Lower.listCost P.u) → ∀ Y : ℝ, 1 / 8 ≤ Y → Y ≤ 1 / 2 →
      let a := P.h ^ 2 * (Real.exp (4 * Lower.listCost P.u) * Y)
      ∀ x z : Site l, ‖(P.absG fun _ => a) x z - absKernel l a x z‖ ≤
        P.u ^ 6 * Real.exp (-Lower.listCost P.u) := by
  obtain ⟨Cp, hCp, Hp⟩ := width_point
  obtain ⟨Ca, hCa, Ha⟩ := absorb_energy
  obtain ⟨u₁, -, H1⟩ := Hp Cg Cq hg hq
  obtain ⟨u₂, -, H2⟩ := width_form Cg Cq hg hq
  obtain ⟨u₃, H3⟩ := high_list
  refine ⟨max (max u₁ u₂) (max u₃ (max 2 (Cp * Ca))),
    le_trans one_le_two ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    fun l l' _ _ P hu hP hmesh Y hY hY' => ?_⟩
  intro a x z
  have huu₁ : u₁ ≤ P.u := (le_max_left _ _).trans ((le_max_left _ _).trans hu)
  have huu₂ : u₂ ≤ P.u := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
  have huu₃ : u₃ ≤ P.u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have hu2 : 2 ≤ P.u := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hu))
  have huC : Cp * Ca ≤ P.u := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hu))
  have hu0 : 0 < P.u := by linarith
  have hu1 : 1 ≤ P.u := by linarith
  have hh := hP.scale.mesh.1
  have hL := H3 P.u huu₃
  set L := Lower.listCost P.u with hLdef
  have hlog : 0 ≤ Real.log P.u := Real.log_nonneg hu1
  have hrpow : ∀ n : ℝ, n * Real.log P.u ≤ 4 * L → P.u ^ n ≤ Real.exp (4 * L) := fun n hn => by
    rw [Real.rpow_def_of_pos hu0, mul_comm]
    exact Real.exp_le_exp.2 hn
  have hτ : P.u ^ (139 : ℝ) ≤ Real.exp (4 * L) := hrpow 139 (by linarith)
  have hτ1 : 1 ≤ Real.exp (4 * L) := Real.one_le_exp (by linarith)
  have hmesh12 : 8 * P.h ≤ P.u ^ (-(12 : ℝ)) := by
    refine hmesh.trans ?_
    rw [Real.rpow_def_of_pos hu0]
    exact Real.exp_le_exp.2 (by linarith)
  have hY32 : 1 / 32 ≤ Y := le_trans (by norm_num) hY
  have hY1 : Y ≤ 1 := le_trans hY' (by norm_num)
  obtain ⟨hMG, hGt, hGcol⟩ := H1 l l' P huu₁ hP hmesh12 (Real.exp (4 * L)) (fun _ => Y) hτ
    fun _ => ⟨hY32, hY1⟩
  obtain ⟨hA0, -, hE0⟩ := Ha l P.u P.h 4 (Real.exp (4 * L)) Y hP.scale hτ1 hY hY'
  have hGdef : (P.absG fun _ => P.h ^ 2 * (Real.exp (4 * L) * Y)) = P.absG fun _ => a := rfl
  have hAdef : absKernel l (P.h ^ 2 * (Real.exp (4 * L) * Y)) = absKernel l a := rfl
  rw [hGdef] at hMG hGt hGcol
  rw [hAdef] at hA0 hE0
  set G := P.absG fun _ => a with hG
  set G0 := absKernel l a with hG0
  -- the resolvent identity
  have hM : ((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l - P.wV +
        diagonal fun _ => ((a : ℝ) : ℂ) * Complex.I) =
      ((4 + (a : ℂ) * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l) -
        P.wV := by
    have e : (diagonal fun _ : Site l => (a : ℂ) * Complex.I) =
        ((a : ℂ) * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ) := by
      rw [← diagonal_one, ← diagonal_smul]
      refine congrArg diagonal (funext fun _ => ?_)
      rw [Pi.smul_apply, smul_eq_mul, mul_one]
    rw [e, add_smul]
    abel
  have hMG' : (((4 + (a : ℂ) * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ) -
      Anderson2D.hopping l) - P.wV) * G = 1 := by
    rw [← hM]
    exact hMG
  have hGM := mul_eq_one_comm.1 hMG'
  have hres : G - G0 = G * (P.wV * G0) := by
    set M0 := (4 + (a : ℂ) * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ) -
      Anderson2D.hopping l with hM0
    have h1 : G * (M0 - P.wV) * G0 = G0 := by rw [hGM, Matrix.one_mul]
    have h2 : G * M0 * G0 = G := by rw [Matrix.mul_assoc, hA0, Matrix.mul_one]
    calc G - G0 = G * M0 * G0 - G * (M0 - P.wV) * G0 := by rw [h1, h2]
      _ = G * (P.wV * G0) := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub, sub_sub_cancel, Matrix.mul_assoc]
  set f : Site l → ℂ := fun y => star (G y x) with hfdef
  set g : Site l → ℂ := fun y => G0 y z with hgdef
  have hentry : G x z - G0 x z = star f ⬝ᵥ (P.wV *ᵥ g) := by
    have h1 : (G - G0) x z = (G * (P.wV * G0)) x z := by rw [hres]
    rw [Matrix.sub_apply] at h1
    rw [h1, Matrix.mul_apply, dotProduct]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h2 : G x y = G y x := by
      have := congrFun (congrFun hGt y) x
      rwa [transpose_apply] at this
    have h3 : (P.wV * G0) y z = (P.wV *ᵥ g) y := by
      simp only [hgdef, Matrix.mul_apply, mulVec, dotProduct]
    rw [h2, h3, hfdef, Pi.star_apply, star_star]
  have hfn : tauSq P.h (Real.exp (4 * L)) f = tauSq P.h (Real.exp (4 * L)) fun y => G y x := by
    unfold tauSq gridEnergy
    simp only [hfdef, ← star_sub, norm_star]
  rw [hentry]
  refine ((H2 l l' P huu₂ hP).2 hmesh f g).trans ?_
  have h1 : Real.sqrt (tauSq P.h (Real.exp (4 * L)) f) ≤ Real.sqrt (Cp * P.u) :=
    Real.sqrt_le_sqrt (hfn ▸ (hGcol x).1)
  have h2 : Real.sqrt (tauSq P.h (Real.exp (4 * L)) g) ≤ Real.sqrt (Ca * P.u) :=
    Real.sqrt_le_sqrt (hE0 z)
  have h3 : Real.sqrt (Cp * P.u) * Real.sqrt (Ca * P.u) ≤ P.u ^ 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.2 ⟨sq_nonneg _, ?_⟩
    have h4 : Cp * Ca ≤ P.u ^ 2 := huC.trans (le_self_pow₀ hu1 two_ne_zero)
    have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg P.u)
    linear_combination h5
  have h6 := (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans h3
  refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq ?_
  ring

end AndersonEdge
