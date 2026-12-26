module

public import Anderson2D.Source.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The rows of the normalized trace of the Gram matrix

§25.4 [sub:common-path-4], the part before (25.4) [eq:G98]: the fourth norm of the rows of a list of
probability columns, the inverse rule for `Tr(1 + Y)⁻¹`, and the passage from the trace to a number
of eigenvalues and to a subspace.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Stage

noncomputable section

namespace AndersonEdge

/-- The transpose of a real contraction is a contraction on real vectors. -/
private theorem gramRow_transpose_real {q r : ℕ} {D : Matrix (Fin q) (Fin r) ℝ}
    (hD : ∀ v : Fin r → ℝ, ∑ i, (D *ᵥ v) i ^ 2 ≤ ∑ j, v j ^ 2) (a : Fin q → ℝ) :
    ∑ j, (∑ i, a i * D i j) ^ 2 ≤ ∑ i, a i ^ 2 := by
  obtain ⟨c, hc⟩ : ∃ c : Fin r → ℝ, c = fun j => ∑ i, a i * D i j := ⟨_, rfl⟩
  have key : ∑ j, c j ^ 2 = ∑ i, a i * (D *ᵥ c) i := by
    have e1 : ∀ j, c j ^ 2 = ∑ i, a i * (D i j * c j) := fun j => by
      have : c j = ∑ i, a i * D i j := by rw [hc]
      rw [pow_two]
      conv_lhs => arg 1; rw [this]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [e1, mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_comm
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (D *ᵥ c)
  rw [← key] at cs
  have h2 : (∑ j, c j ^ 2) ^ 2 ≤ (∑ i, a i ^ 2) * ∑ j, c j ^ 2 :=
    cs.trans (mul_le_mul_of_nonneg_left (hD c) (Finset.sum_nonneg fun i _ => sq_nonneg _))
  have h3 : ∑ j, c j ^ 2 ≤ ∑ i, a i ^ 2 := by
    rcases (Finset.sum_nonneg fun j _ => sq_nonneg (c j) : (0 : ℝ) ≤ ∑ j, c j ^ 2).eq_or_lt
      with h | h
    · rw [← h]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
    · rw [pow_two] at h2; exact le_of_mul_le_mul_right h2 h
  simpa only [hc] using h3

/-- The transpose of a real contraction is a contraction on complex vectors. -/
private theorem gramRow_transpose_complex {q r : ℕ} {D : Matrix (Fin q) (Fin r) ℝ}
    (hD : ∀ v : Fin r → ℝ, ∑ i, (D *ᵥ v) i ^ 2 ≤ ∑ j, v j ^ 2) (w : Fin q → ℂ) :
    ∑ j, ‖∑ i, w i * (D i j : ℂ)‖ ^ 2 ≤ ∑ i, ‖w i‖ ^ 2 := by
  have e : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hre : ∀ j, (∑ i, w i * (D i j : ℂ)).re = ∑ i, (w i).re * D i j := fun j => by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [Complex.mul_re]
  have him : ∀ j, (∑ i, w i * (D i j : ℂ)).im = ∑ i, (w i).im * D i j := fun j => by
    rw [Complex.im_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [Complex.mul_im]
  simp only [e, hre, him, Finset.sum_add_distrib]
  exact add_le_add (gramRow_transpose_real hD _) (gramRow_transpose_real hD _)

/-- Jensen for the square and a probability weight. -/
private theorem gramRow_jensen_sq {ι : Type*} [Fintype ι] (s f : ι → ℝ) (hs : ∀ z, 0 ≤ s z)
    (h1 : ∑ z, s z = 1) : (∑ z, s z * f z) ^ 2 ≤ ∑ z, s z * f z ^ 2 := by
  have := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (r := fun z => s z * f z)
    (f := s) (g := fun z => s z * f z ^ 2) (fun z _ => hs z)
    (fun z _ => mul_nonneg (hs z) (sq_nonneg _)) (fun z _ => le_of_eq (by ring))
  rwa [h1, one_mul] at this

/-- The fourth power of the rows of a symmetric resolvent, summed over one column, is bounded by
`J₀` (5.10). -/
private theorem gramRow_column {l : ℕ} [NeZero l] {d : RespData l} {Y : ℝ} (hm : 0 < d.m)
    (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x ∧ d.y x ≤ Y) (hG : d.Gᵀ = d.G) (z : Site l) :
    ∑ x, d.β * d.m * (‖d.G x z‖ ^ 2) ^ 2 ≤ Y ^ 2 * d.J 0 := by
  have hmass : ∀ a, d.mass a = d.β / d.m * d.y a ^ 2 := fun a => rfl
  have hsym : ∀ x, d.G x z = d.G z x := fun x => congrFun (congrFun hG z) x
  have hC : ∀ x, ‖d.C z x‖ ^ 2 = d.β ^ 2 * d.y z * d.y x * ‖d.G z x‖ ^ 2 := by
    intro x
    have e : d.C z x = (d.β : ℂ) * (Real.sqrt (d.y z) : ℂ) * d.G z x *
        (Real.sqrt (d.y x) : ℂ) := rfl
    rw [e, norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg hβ.le,
      Complex.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hy z).1.le, Real.sq_sqrt (hy x).1.le]
    ring
  have hterm : ∀ x, d.β * d.m * (‖d.G x z‖ ^ 2) ^ 2 =
      d.y z ^ 2 * (d.mass x * d.rho z x ^ (2 * 0) * d.D z x ^ 2) := by
    intro x
    have hz := (hy z).1.ne'
    have hx := (hy x).1.ne'
    have hm' := hm.ne'
    have hβ' := hβ.ne'
    rw [hsym x, Nat.mul_zero, pow_zero, mul_one]
    unfold RespData.D
    rw [hC x, hmass x, hmass z]
    field_simp
  have hJ : ∑ x, d.mass x * d.rho z x ^ (2 * 0) * d.D z x ^ 2 ≤ d.J 0 :=
    le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
      (Finite.bddAbove_range _) z
  have h0 : 0 ≤ ∑ x, d.mass x * d.rho z x ^ (2 * 0) * d.D z x ^ 2 := by
    refine Finset.sum_nonneg fun x _ => ?_
    rw [Nat.mul_zero, pow_zero, mul_one, hmass x]
    have : 0 ≤ d.β / d.m := (div_pos hβ hm).le
    positivity
  rw [Finset.sum_congr rfl fun x _ => hterm x, ← Finset.mul_sum]
  exact mul_le_mul (pow_le_pow_left₀ (hy z).1.le (hy z).2 2) hJ h0 (sq_nonneg _)

/-- Column Jensen for `Z = RGS₀D`, §25.4 [sub:common-path-4]: for `q` probability columns and a
contraction `D`, `∑_x ‖Z_x‖⁴/c_x ≤ q²J₀(max y)²`. -/
theorem gram_jensen {l : ℕ} [NeZero l] {d : RespData l} {Y : ℝ} (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ x, 0 < d.y x ∧ d.y x ≤ Y) (hG : d.Gᵀ = d.G) {q r : ℕ}
    {S₀ : Matrix (Site l) (Fin q) ℝ} (h0 : ∀ x i, 0 ≤ S₀ x i)
    (h1 : ∀ i, ∑ x, S₀ x i = 1) {D : Matrix (Fin q) (Fin r) ℝ}
    (hD : ∀ v : Fin r → ℝ, ∑ i, (D *ᵥ v) i ^ 2 ≤ ∑ j, v j ^ 2) :
    ∑ x, (∑ j, ‖srcU d (S₀ * D) x j‖ ^ 2) ^ 2 / d.mass x ≤ (q : ℝ) ^ 2 * d.J 0 * Y ^ 2 := by
  have hZ : ∀ x j, srcU d (S₀ * D) x j = ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) *
      ∑ i, (∑ z, d.G x z * (S₀ z i : ℂ)) * (D i j : ℂ) := by
    intro x j
    have e : (S₀ * D).map Complex.ofReal = S₀.map Complex.ofReal * D.map Complex.ofReal :=
      Matrix.map_mul (f := Complex.ofRealHom)
    unfold srcU
    rw [e, Matrix.mul_assoc, diagonal_mul, ← Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.map_apply]
  obtain ⟨a, ha⟩ : ∃ a : Site l → ℝ, a = fun x => ∑ i, ∑ z, S₀ z i * ‖d.G x z‖ ^ 2 :=
    ⟨_, rfl⟩
  have hax : ∀ x, a x = ∑ i, ∑ z, S₀ z i * ‖d.G x z‖ ^ 2 := fun x => by rw [ha]
  have hcol : ∀ x i, ‖∑ z, d.G x z * (S₀ z i : ℂ)‖ ^ 2 ≤ ∑ z, S₀ z i * ‖d.G x z‖ ^ 2 := by
    intro x i
    have h2 : ‖∑ z, d.G x z * (S₀ z i : ℂ)‖ ≤ ∑ z, S₀ z i * ‖d.G x z‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => le_of_eq ?_)
      rw [norm_mul, Complex.norm_of_nonneg (h0 z i), mul_comm]
    exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans
      (gramRow_jensen_sq (fun z => S₀ z i) (fun z => ‖d.G x z‖) (fun z => h0 z i) (h1 i))
  have hrow : ∀ x, ∑ j, ‖srcU d (S₀ * D) x j‖ ^ 2 ≤ d.β * d.y x * a x := by
    intro x
    have hβy : 0 ≤ d.β * d.y x := mul_nonneg hβ.le (hy x).1.le
    have e : ∀ j, ‖srcU d (S₀ * D) x j‖ ^ 2 =
        d.β * d.y x * ‖∑ i, (∑ z, d.G x z * (S₀ z i : ℂ)) * (D i j : ℂ)‖ ^ 2 := fun j => by
      rw [hZ, norm_mul, mul_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt hβy]
    rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum, hax]
    refine mul_le_mul_of_nonneg_left ?_ hβy
    exact (gramRow_transpose_complex hD _).trans (Finset.sum_le_sum fun i _ => hcol x i)
  have hsq : ∀ x, a x ^ 2 ≤ (q : ℝ) * ∑ i, ∑ z, S₀ z i * (‖d.G x z‖ ^ 2) ^ 2 := by
    intro x
    have h2 : (∑ i, ∑ z, S₀ z i * ‖d.G x z‖ ^ 2) ^ 2 ≤
        (q : ℝ) * ∑ i, (∑ z, S₀ z i * ‖d.G x z‖ ^ 2) ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun i : Fin q => ∑ z, S₀ z i * ‖d.G x z‖ ^ 2)
      rwa [Finset.card_univ, Fintype.card_fin] at this
    rw [hax]
    exact h2.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      gramRow_jensen_sq (fun z => S₀ z i) (fun z => ‖d.G x z‖ ^ 2) (fun z => h0 z i) (h1 i))
      (Nat.cast_nonneg _))
  have hmass : ∀ x, d.mass x = d.β / d.m * d.y x ^ 2 := fun x => rfl
  have hx : ∀ x, (∑ j, ‖srcU d (S₀ * D) x j‖ ^ 2) ^ 2 / d.mass x ≤
      (q : ℝ) * ∑ i, ∑ z, S₀ z i * (d.β * d.m * (‖d.G x z‖ ^ 2) ^ 2) := by
    intro x
    have hyx := (hy x).1
    have hpos : 0 < d.mass x := by
      rw [hmass]; exact mul_pos (div_pos hβ hm) (pow_pos hyx 2)
    have h2 : (∑ j, ‖srcU d (S₀ * D) x j‖ ^ 2) ^ 2 ≤ (d.β * d.y x * a x) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => sq_nonneg _) (hrow x) 2
    have h3 : (d.β * d.y x * a x) ^ 2 / d.mass x = d.β * d.m * a x ^ 2 := by
      have := hyx.ne'
      have := hm.ne'
      have := hβ.ne'
      rw [hmass]; field_simp
    have h4 : (q : ℝ) * ∑ i, ∑ z, S₀ z i * (d.β * d.m * (‖d.G x z‖ ^ 2) ^ 2) =
        d.β * d.m * ((q : ℝ) * ∑ i, ∑ z, S₀ z i * (‖d.G x z‖ ^ 2) ^ 2) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ => by ring
    rw [h4]
    refine (div_le_div_of_nonneg_right h2 hpos.le).trans (h3.le.trans ?_)
    exact mul_le_mul_of_nonneg_left (hsq x) (mul_nonneg hβ.le hm.le)
  refine (Finset.sum_le_sum fun x _ => hx x).trans ?_
  have hswap : ∑ x, ∑ i, ∑ z, S₀ z i * (d.β * d.m * (‖d.G x z‖ ^ 2) ^ 2) =
      ∑ i, ∑ z, S₀ z i * ∑ x, d.β * d.m * (‖d.G x z‖ ^ 2) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => by rw [Finset.mul_sum]
  have hbound : ∑ i, ∑ z, S₀ z i * ∑ x, d.β * d.m * (‖d.G x z‖ ^ 2) ^ 2 ≤
      (q : ℝ) * (Y ^ 2 * d.J 0) := by
    have h2 : ∀ i, ∑ z, S₀ z i * ∑ x, d.β * d.m * (‖d.G x z‖ ^ 2) ^ 2 ≤ Y ^ 2 * d.J 0 := by
      intro i
      refine (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
        (gramRow_column hm hβ hy hG z) (h0 z i)).trans (le_of_eq ?_)
      rw [← Finset.sum_mul, h1, one_mul]
    refine (Finset.sum_le_sum fun i _ => h2 i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, hswap]
  refine (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  ring

/-- The inverse of `1 + Y` for a positive semidefinite `Y`: both products and the symmetry. -/
private theorem gramRow_inv {n : Type*} [Fintype n] [DecidableEq n] {Y : Matrix n n ℝ}
    (hY : Y.PosSemidef) : (1 + Y)⁻¹ * (1 + Y) = 1 ∧ (1 + Y) * (1 + Y)⁻¹ = 1 ∧
      ((1 + Y)⁻¹)ᵀ = (1 + Y)⁻¹ ∧ ((1 + Y)⁻¹).PosSemidef := by
  have hpd : (1 + Y).PosDef := PosDef.one.add_posSemidef hY
  have hu := (isUnit_iff_isUnit_det _).1 hpd.isUnit
  refine ⟨nonsing_inv_mul _ hu, mul_nonsing_inv _ hu, ?_, hpd.inv.posSemidef⟩
  have := hpd.inv.isHermitian.eq
  rwa [conjTranspose_eq_transpose_of_trivial] at this

/-- `(1 + M)⁻¹ ≤ 1` for a positive semidefinite `M`. -/
private theorem gramRow_one_sub_inv {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) : (1 - (1 + M)⁻¹).PosSemidef := by
  obtain ⟨h1, h2, h3, -⟩ := gramRow_inv hM
  obtain ⟨B, hB⟩ : ∃ B : Matrix n n ℝ, B = (1 + M)⁻¹ := ⟨_, rfl⟩
  rw [← hB] at h1 h2 h3 ⊢
  have hMt : Mᵀ = M := by
    have := hM.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hMB : M * B = 1 - B := by
    rw [Matrix.add_mul, Matrix.one_mul] at h2
    rw [← h2]; abel
  have hBM : B * M = 1 - B := by
    rw [Matrix.mul_add, Matrix.mul_one] at h1
    rw [← h1]; abel
  have e : 1 - B = Bᴴ * M * B + (M * B)ᴴ * (M * B) := by
    rw [conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
      transpose_mul, h3, hMt, hBM, hMB]
    noncomm_ring
  rw [e]
  exact (hM.conjTranspose_mul_mul_same B).add (posSemidef_conjTranspose_mul_self _)

/-- `(1 + Y)⁻² ≤ 1` for a positive semidefinite `Y`. -/
private theorem gramRow_one_sub_inv_sq {n : Type*} [Fintype n] [DecidableEq n]
    {Y : Matrix n n ℝ} (hY : Y.PosSemidef) : (1 - (1 + Y)⁻¹ * (1 + Y)⁻¹).PosSemidef := by
  obtain ⟨h1, h2, h3, -⟩ := gramRow_inv hY
  obtain ⟨A, hA⟩ : ∃ A : Matrix n n ℝ, A = (1 + Y)⁻¹ := ⟨_, rfl⟩
  rw [← hA] at h1 h2 h3 ⊢
  have hYt : Yᵀ = Y := by
    have := hY.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hYA : Y * A = 1 - A := by
    rw [Matrix.add_mul, Matrix.one_mul] at h2
    rw [← h2]; abel
  have hAY : A * Y = 1 - A := by
    rw [Matrix.mul_add, Matrix.mul_one] at h1
    rw [← h1]; abel
  have e : 1 - A * A = (Aᴴ * Y * A + Aᴴ * Y * A) + (Y * A)ᴴ * (Y * A) := by
    rw [conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
      transpose_mul, h3, hYt, hAY, hYA]
    noncomm_ring
  rw [e]
  exact ((hY.conjTranspose_mul_mul_same A).add (hY.conjTranspose_mul_mul_same A)).add
    (posSemidef_conjTranspose_mul_self _)

/-- The inverse rule of §25.4 [sub:common-path-4] for one step: the second order term of
`Tr(1 + Y)⁻¹` is at most the squared Hilbert–Schmidt norm of the increment. -/
theorem trace_inverse_step {r : ℕ} {Y F : Matrix (Fin r) (Fin r) ℝ} (hY : Y.PosSemidef)
    (hF : (Y + F).PosSemidef) :
    |((1 + (Y + F))⁻¹).trace - ((1 + Y)⁻¹).trace + ((1 + Y)⁻¹ * F * (1 + Y)⁻¹).trace| ≤
      ∑ i, ∑ j, F i j ^ 2 := by
  obtain ⟨hA1, hA2, hAt, -⟩ := gramRow_inv hY
  obtain ⟨hB1, -, -, hBp⟩ := gramRow_inv hF
  have hB1le := gramRow_one_sub_inv hF
  have hA2le := gramRow_one_sub_inv_sq hY
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin r) (Fin r) ℝ, A = (1 + Y)⁻¹ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin r) (Fin r) ℝ, B = (1 + (Y + F))⁻¹ := ⟨_, rfl⟩
  rw [← hA] at hA1 hA2 hAt hA2le ⊢
  rw [← hB] at hB1 hBp hB1le ⊢
  have hFt : Fᵀ = F := by
    have h := (hF.isHermitian.sub hY.isHermitian).eq
    rwa [add_sub_cancel_left, conjTranspose_eq_transpose_of_trivial] at h
  have r1 : B = A - B * F * A := by
    have h : B * (1 + (Y + F)) * A = A := by rw [hB1, Matrix.one_mul]
    have h' : B * (1 + (Y + F)) * A = B * ((1 + Y) * A) + B * F * A := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_assoc]
    rw [hA2, Matrix.mul_one] at h'
    rw [h'] at h
    exact eq_sub_of_add_eq h
  have r2 : B = A - A * F * B := by
    have h : A * (1 + (Y + F)) * B = A := by
      rw [Matrix.mul_assoc, hB, (gramRow_inv hF).2.1, Matrix.mul_one]
    have h' : A * (1 + (Y + F)) * B = A * (1 + Y) * B + A * F * B := by
      rw [← add_assoc, Matrix.mul_add, Matrix.add_mul]
    rw [hA1, Matrix.one_mul] at h'
    rw [h'] at h
    exact eq_sub_of_add_eq h
  have key : B - A + A * F * A = A * F * B * F * A := by
    have h : A * F * B = A * F * A - A * F * B * F * A := by
      conv_lhs => rw [r1]
      simp only [Matrix.mul_sub, Matrix.mul_assoc]
    have h' : B - A = -(A * F * B) := by
      conv_lhs => arg 1; rw [r2]
      abel
    rw [h']
    conv_lhs => rw [h]
    abel
  have e1 : B.trace - A.trace + (A * F * A).trace = (A * F * B * F * A).trace := by
    rw [← key, trace_add, trace_sub]
  have hT : (F * A)ᵀ = A * F := by rw [transpose_mul, hAt, hFt]
  have e2 : (F * A)ᴴ * B * (F * A) = A * F * B * F * A := by
    rw [conjTranspose_eq_transpose_of_trivial, hT]
    simp only [Matrix.mul_assoc]
  have low : 0 ≤ (A * F * B * F * A).trace := by
    rw [← e2]; exact (hBp.conjTranspose_mul_mul_same (F * A)).trace_nonneg
  have up1 : (A * F * B * F * A).trace ≤ (A * F * (F * A)).trace := by
    have h := (hB1le.conjTranspose_mul_mul_same (F * A)).trace_nonneg
    have e3 : (F * A)ᴴ * (1 - B) * (F * A) = A * F * (F * A) - A * F * B * F * A := by
      rw [Matrix.mul_sub, Matrix.sub_mul, e2, Matrix.mul_one,
        conjTranspose_eq_transpose_of_trivial, hT]
    rw [e3, trace_sub] at h
    linarith
  have up2 : (A * F * (F * A)).trace ≤ (Fᵀ * F).trace := by
    have h := (hA2le.conjTranspose_mul_mul_same F).trace_nonneg
    have e3 : Fᴴ * (1 - A * A) * F = Fᵀ * F - F * (A * A) * F := by
      rw [conjTranspose_eq_transpose_of_trivial, hFt, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one]
    have e4 : (F * (A * A) * F).trace = (A * F * (F * A)).trace := by
      have e5 : F * (A * A) * F = F * A * (A * F) := by simp only [Matrix.mul_assoc]
      rw [e5, trace_mul_comm]
    rw [e3, trace_sub, e4] at h
    linarith
  have hsum : (Fᵀ * F).trace = ∑ i, ∑ j, F i j ^ 2 := by
    have e : ∀ i, (Fᵀ * F) i i = ∑ j, F j i ^ 2 := fun i =>
      Matrix.mul_apply.trans (Finset.sum_congr rfl fun j _ => (pow_two (F j i)).symm)
    unfold trace diag
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_comm]
  rw [e1, abs_of_nonneg low]
  exact up1.trans (up2.trans hsum.le)

/-- A real symmetric matrix in an orthonormal basis of eigenvectors. -/
private theorem gramRow_diag {n : Type*} [Fintype n] [DecidableEq n] {Y : Matrix n n ℝ}
    (hY : Y.IsHermitian) : ∃ U : Matrix n n ℝ, Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      Y = U * diagonal hY.eigenvalues * Uᵀ := by
  have hs : star (hY.eigenvectorUnitary : Matrix n n ℝ) =
      (hY.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  refine ⟨(hY.eigenvectorUnitary : Matrix n n ℝ), ?_, ?_, ?_⟩
  · rw [← hs]; exact Unitary.coe_star_mul_self hY.eigenvectorUnitary
  · rw [← hs]; exact Unitary.coe_mul_star_self hY.eigenvectorUnitary
  · rw [← hs]
    conv_lhs => rw [hY.spectral_theorem, Unitary.conjStarAlgAut_apply]
    simp only [RCLike.ofReal_real_eq_id, Function.id_comp]

/-- A gap of the normalized trace from one gives a fraction of the eigenvalues, §25.4
[sub:common-path-4]. -/
theorem trace_count {r : ℕ} {Y : Matrix (Fin r) (Fin r) ℝ} (hY : Y.PosSemidef) {δ : ℝ}
    (hδ : 0 < δ ∧ δ < 1) (h : ((1 + Y)⁻¹).trace ≤ (1 - δ) * r) :
    δ / 2 * r ≤ (Fintype.card {i // δ / 2 ≤ hY.isHermitian.eigenvalues i} : ℝ) := by
  obtain ⟨U, h1, h2, h3⟩ := gramRow_diag hY.isHermitian
  have h0 : ∀ i, 0 ≤ hY.isHermitian.eigenvalues i := hY.eigenvalues_nonneg
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = hY.isHermitian.eigenvalues := ⟨_, rfl⟩
  rw [← hlam] at h3 h0 ⊢
  have htr : ((1 + Y)⁻¹).trace = ∑ i, (1 + lam i)⁻¹ := by
    have e1 : 1 + Y = U * diagonal (fun i => 1 + lam i) * Uᵀ := by
      have e0 : diagonal (fun i => 1 + lam i) = 1 + diagonal lam := by
        rw [← diagonal_one, diagonal_add]
      rw [e0, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h2, ← h3]
    have e2 : (1 + Y)⁻¹ = U * diagonal (fun i => (1 + lam i)⁻¹) * Uᵀ := by
      refine inv_eq_right_inv ?_
      have e3 : diagonal (fun i => 1 + lam i) * diagonal (fun i => (1 + lam i)⁻¹) = 1 := by
        rw [diagonal_mul_diagonal, ← diagonal_one]
        exact congrArg diagonal (funext fun i =>
          mul_inv_cancel₀ (add_pos_of_pos_of_nonneg one_pos (h0 i)).ne')
      calc (1 + Y) * (U * diagonal (fun i => (1 + lam i)⁻¹) * Uᵀ)
          = U * diagonal (fun i => 1 + lam i) * (Uᵀ * U) *
              diagonal (fun i => (1 + lam i)⁻¹) * Uᵀ := by
            rw [e1]; simp only [Matrix.mul_assoc]
        _ = U * (diagonal (fun i => 1 + lam i) * diagonal (fun i => (1 + lam i)⁻¹)) * Uᵀ := by
            rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [e3, Matrix.mul_one, h2]
    rw [e2, trace_mul_cycle, h1, Matrix.one_mul, trace_diagonal]
  have hpt : ∀ i, (1 + δ / 2)⁻¹ * (1 - if δ / 2 ≤ lam i then 1 else 0) ≤ (1 + lam i)⁻¹ := by
    intro i
    have hi : 0 < 1 + lam i := add_pos_of_pos_of_nonneg one_pos (h0 i)
    split_ifs with hc
    · rw [sub_self, mul_zero]; exact (inv_pos.2 hi).le
    · rw [sub_zero, mul_one]
      exact inv_anti₀ hi (by linarith [not_le.1 hc])
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
  rw [← htr, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Fintype.card_subtype] at hsum
  have hfin := hsum.trans h
  have hpos : 0 < 1 + δ / 2 := by linarith [hδ.1]
  rw [inv_mul_le_iff₀ hpos] at hfin
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith [mul_nonneg (sq_nonneg δ) hr]

/-- The quadratic form on the range of `D`. -/
private theorem gramRow_form {m n : Type*} [Fintype m] [Fintype n] (D : Matrix m n ℝ)
    (X : Matrix m m ℝ) (v : n → ℝ) :
    (D *ᵥ v) ⬝ᵥ (X *ᵥ (D *ᵥ v)) = v ⬝ᵥ ((Dᵀ * X * D) *ᵥ v) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]

/-- The quadratic form of a diagonal matrix. -/
private theorem gramRow_diag_form {n : Type*} [Fintype n] [DecidableEq n] (μ v : n → ℝ) :
    v ⬝ᵥ (diagonal μ *ᵥ v) = ∑ j, μ j * v j ^ 2 := by
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The spectral space of low trace, §25.4 [sub:common-path-4]: if at least `N` eigenvalues of `Y`
are at least `c` and the form `M` has trace at most `K`, then on a space of dimension at least
`N − δ` the form of `Y` is at least `c` and that of `M` at most `K/δ`. -/
theorem span_of_trace {r N : ℕ} {Y M : Matrix (Fin r) (Fin r) ℝ} (hY : Y.PosSemidef)
    (hM : M.PosSemidef) {c K δ : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (hN : N ≤ Fintype.card {i // c ≤ hY.isHermitian.eigenvalues i}) (hK : M.trace ≤ K) :
    ∃ (r' : ℕ) (D : Matrix (Fin r) (Fin r') ℝ), (N : ℝ) - δ ≤ r' ∧ Dᵀ * D = 1 ∧
      ∀ v : Fin r' → ℝ, c * ∑ j, v j ^ 2 ≤ (D *ᵥ v) ⬝ᵥ (Y *ᵥ (D *ᵥ v)) ∧
        (D *ᵥ v) ⬝ᵥ (M *ᵥ (D *ᵥ v)) ≤ K / δ * ∑ j, v j ^ 2 := by
  obtain ⟨U, h1, h2, h3⟩ := gramRow_diag hY.isHermitian
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = hY.isHermitian.eigenvalues := ⟨_, rfl⟩
  rw [← hlam] at h3 hN
  -- the eigenvectors of `Y` with eigenvalue at least `c`
  obtain ⟨V, hV⟩ : ∃ V : Matrix (Fin r) {i // c ≤ lam i} ℝ, V = U.submatrix id Subtype.val :=
    ⟨_, rfl⟩
  have hcomp : ∀ X : Matrix (Fin r) (Fin r) ℝ,
      Vᵀ * X * V = (Uᵀ * X * U).submatrix Subtype.val Subtype.val := fun X => by
    subst hV; rfl
  have hVV : Vᵀ * V = 1 := by
    have h := hcomp 1
    rw [Matrix.mul_one, Matrix.mul_one, h1, submatrix_one _ Subtype.val_injective] at h
    exact h
  have hUYU : Uᵀ * Y * U = diagonal lam := by
    rw [h3]
    calc Uᵀ * (U * diagonal lam * Uᵀ) * U = (Uᵀ * U) * diagonal lam * (Uᵀ * U) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal lam := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  have hVY : Vᵀ * Y * V = diagonal (fun a : {i // c ≤ lam i} => lam a) := by
    rw [hcomp, hUYU, submatrix_diagonal _ _ Subtype.val_injective]
    rfl
  -- the compression of `M`, in an orthonormal basis of its eigenvectors
  have hMV : (Vᵀ * M * V).PosSemidef := by
    have h := hM.conjTranspose_mul_mul_same V
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have htrace : (Vᵀ * M * V).trace ≤ K := by
    have hUMU : (Uᵀ * M * U).PosSemidef := by
      have h := hM.conjTranspose_mul_mul_same U
      rwa [conjTranspose_eq_transpose_of_trivial] at h
    have htr : (Uᵀ * M * U).trace = M.trace := by
      rw [trace_mul_cycle, h2, Matrix.one_mul]
    have hle : (Vᵀ * M * V).trace ≤ (Uᵀ * M * U).trace := by
      have e : (Vᵀ * M * V).trace =
          ∑ i ∈ Finset.univ.filter (fun i => c ≤ lam i), (Uᵀ * M * U) i i := by
        rw [hcomp]
        exact (Finset.sum_subtype (Finset.univ.filter (fun i => c ≤ lam i))
          (p := fun i => c ≤ lam i) (fun i => by simp) (fun i => (Uᵀ * M * U) i i)).symm
      rw [e]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i _ _ => hUMU.diag_nonneg
    exact hle.trans (htr.le.trans hK)
  obtain ⟨W, w1, -, w3⟩ := gramRow_diag hMV.isHermitian
  have hμ0 : ∀ j, 0 ≤ hMV.isHermitian.eigenvalues j := hMV.eigenvalues_nonneg
  have hμsum : ∑ j, hMV.isHermitian.eigenvalues j ≤ K := by
    have h := hMV.isHermitian.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at h
    exact h.symm.le.trans htrace
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = hMV.isHermitian.eigenvalues := ⟨_, rfl⟩
  rw [← hμ] at w3 hμ0 hμsum
  have hWMW : Wᵀ * (Vᵀ * M * V) * W = diagonal μ := by
    obtain ⟨MV, hMVdef⟩ : ∃ MV, MV = Vᵀ * M * V := ⟨_, rfl⟩
    rw [← hMVdef] at w3 ⊢
    rw [w3]
    calc Wᵀ * (W * diagonal μ * Wᵀ) * W = (Wᵀ * W) * diagonal μ * (Wᵀ * W) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal μ := by rw [w1, Matrix.one_mul, Matrix.mul_one]
  -- at most `δ` eigenvalues of the compression exceed `K / δ`
  have hbad : ((Finset.univ.filter fun j => K / δ < μ j).card : ℝ) ≤ δ := by
    by_contra hcon
    rw [not_le] at hcon
    have hne : (Finset.univ.filter fun j => K / δ < μ j).Nonempty :=
      Finset.card_pos.1 (by exact_mod_cast hδ.trans hcon)
    have s1 := Finset.sum_lt_sum_of_nonempty hne (f := fun _ => K / δ) (g := μ)
      fun j hj => (Finset.mem_filter.1 hj).2
    have s2 : ∑ j ∈ Finset.univ.filter (fun j => K / δ < μ j), μ j ≤ ∑ j, μ j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => hμ0 j
    rw [Finset.sum_const, nsmul_eq_mul] at s1
    have hK0 : 0 ≤ K := (Finset.sum_nonneg fun j _ => hμ0 j).trans hμsum
    have s3 := mul_le_mul_of_nonneg_right hcon.le (div_nonneg hK0 hδ.le)
    rw [mul_div_cancel₀ K hδ.ne'] at s3
    linarith
  obtain ⟨r', hr'⟩ : ∃ r', r' = Fintype.card {j // μ j ≤ K / δ} := ⟨_, rfl⟩
  obtain ⟨f, hf, hfμ⟩ : ∃ f : Fin r' → {i // c ≤ lam i}, Function.Injective f ∧
      ∀ t, μ (f t) ≤ K / δ := by
    have eqv : Fin r' ≃ {j // μ j ≤ K / δ} :=
      (finCongr hr').trans (Fintype.equivFin _).symm
    exact ⟨fun t => (eqv t).val, Subtype.val_injective.comp eqv.injective,
      fun t => (eqv t).property⟩
  obtain ⟨E, hE⟩ : ∃ E : Matrix {i // c ≤ lam i} (Fin r') ℝ, E = W.submatrix id f := ⟨_, rfl⟩
  have hEcomp : ∀ X : Matrix {i // c ≤ lam i} {i // c ≤ lam i} ℝ,
      Eᵀ * X * E = (Wᵀ * X * W).submatrix f f := fun X => by subst hE; rfl
  have hEE : Eᵀ * E = 1 := by
    have h := hEcomp 1
    rw [Matrix.mul_one, Matrix.mul_one, w1, submatrix_one _ hf] at h
    exact h
  have hDX : ∀ X : Matrix (Fin r) (Fin r) ℝ,
      (V * E)ᵀ * X * (V * E) = Eᵀ * (Vᵀ * X * V) * E := fun X => by
    simp only [transpose_mul, Matrix.mul_assoc]
  refine ⟨r', V * E, ?_, ?_, fun v => ⟨?_, ?_⟩⟩
  · have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset {i // c ≤ lam i})) (fun j => K / δ < μ j)
    have e : (Finset.univ.filter fun j => ¬K / δ < μ j).card = r' := by
      rw [hr', Fintype.card_subtype]
      simp only [not_lt]
    rw [e, Finset.card_univ] at hsplit
    have hN' : (N : ℝ) ≤ ((Finset.univ.filter fun j => K / δ < μ j).card : ℝ) + r' := by
      exact_mod_cast hN.trans hsplit.ge
    linarith
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hVV, Matrix.one_mul, hEE]
  · have e : (V * E) *ᵥ v = V *ᵥ (E *ᵥ v) := (mulVec_mulVec _ _ _).symm
    have hnorm : ∑ a, (E *ᵥ v) a ^ 2 = ∑ j, v j ^ 2 := by
      have h := gramRow_form E 1 v
      rw [Matrix.mul_one, hEE, one_mulVec, one_mulVec] at h
      simpa only [dotProduct, ← pow_two] using h
    rw [e, gramRow_form V, hVY, gramRow_diag_form, ← hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right a.property (sq_nonneg _)
  · rw [gramRow_form, hDX, hEcomp, hWMW, submatrix_diagonal _ _ hf, gramRow_diag_form,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hfμ t) (sq_nonneg _)

end AndersonEdge
