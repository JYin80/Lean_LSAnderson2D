module

public import Anderson2D.Evol.Root
public import Anderson2D.Evol.Inverse
public import Anderson2D.Grid.Tools
public import Anderson2D.Fourier.Torus

/-!
# Fourier multipliers and translation covariance of the continuation

The operator norm of a Fourier multiplier and the reference bounds of §13.2, the translation
covariance of the pencil, the continuation step and the root path, and the measurability of the
continuation step.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-! ### Fourier multipliers -/

/-- The character is multiplicative in the site. -/
private theorem rootShift_phase_add (k x y : Site l) :
    phase l k (x + y) = phase l k x * phase l k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

/-- The character is symmetric in the frequency and the site. -/
private theorem rootShift_phase_comm (k x : Site l) : phase l k x = phase l x k := by
  simp only [phase, mul_comm]

/-- The character has modulus one. -/
private theorem rootShift_norm_phase (k x : Site l) : ‖phase l k x‖ = 1 := by
  simp [phase, ZMod.stdAddChar_apply]

/-- Parseval for a character expansion: `Σ_b |Σ_k c_k e^{ip_k·b}|² = l² Σ_k |c_k|²`. -/
private theorem rootShift_parseval (c : Site l → ℂ) :
    ∑ b, ‖∑ k, c k * phase l k b‖ ^ 2 = (l : ℝ) ^ 2 * ∑ k, ‖c k‖ ^ 2 := by
  have h := sum_norm_sq_fourier c 0
  have hre : ∑ b : Site l, ‖((l : ℂ) ^ 2)⁻¹ * ∑ k : Site l, phase l k (0 - b) * c k‖ ^ 2 =
      ∑ b : Site l, ((l : ℝ) ^ 2)⁻¹ ^ 2 * ‖∑ k, c k * phase l k b‖ ^ 2 := by
    refine Fintype.sum_equiv (Equiv.neg (Site l)) _ _ fun b => ?_
    simp only [Equiv.neg_apply, zero_sub, norm_mul, mul_pow, norm_inv, norm_pow,
      Complex.norm_natCast, mul_comm (c _)]
  rw [hre, ← Finset.mul_sum] at h
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  calc ∑ b, ‖∑ k, c k * phase l k b‖ ^ 2 =
        ((l : ℝ) ^ 2) ^ 2 * (((l : ℝ) ^ 2)⁻¹ ^ 2 * ∑ b, ‖∑ k, c k * phase l k b‖ ^ 2) := by
        field_simp
    _ = ((l : ℝ) ^ 2) ^ 2 * (((l : ℝ) ^ 2)⁻¹ * ∑ k, ‖c k‖ ^ 2) := by rw [h]
    _ = (l : ℝ) ^ 2 * ∑ k, ‖c k‖ ^ 2 := by
        field_simp

/-- Fourier inversion: `x_a = l^{−2} Σ_k x̂_k e^{ip_k·a}` with `x̂_k = Σ_b x_b e^{−ip_k·b}`. -/
private theorem rootShift_inversion (x : Site l → ℂ) (a : Site l) :
    x a = ∑ k, ((l : ℂ) ^ 2)⁻¹ * (∑ b, x b * phase l k (-b)) * phase l k a := by
  have horth : ∀ b, ∑ k : Site l, phase l k (-b) * phase l k a =
      if b = a then (l : ℂ) ^ 2 else 0 := by
    intro b
    have h := phase_sum (L := l) (a - b)
    simp only [sub_eq_zero] at h
    rw [if_congr eq_comm rfl rfl, ← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← rootShift_phase_add, rootShift_phase_comm, neg_add_eq_sub]
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  calc x a = ((l : ℂ) ^ 2)⁻¹ * ∑ b, x b * ∑ k : Site l, phase l k (-b) * phase l k a := by
        simp only [horth, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        field_simp
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
        ring

/-- Parseval for the Fourier coefficients: `Σ_k |x̂_k|² = l² Σ_b |x_b|²`. -/
private theorem rootShift_parseval_coeff (x : Site l → ℂ) :
    ∑ k, ‖∑ b, x b * phase l k (-b)‖ ^ 2 = (l : ℝ) ^ 2 * ∑ b, ‖x b‖ ^ 2 := by
  rw [← rootShift_parseval]
  refine Fintype.sum_equiv (Equiv.neg (Site l)) _ _ fun k => ?_
  congr 2
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Equiv.neg_apply, phase, Prod.fst_neg, Prod.snd_neg, mul_neg, mul_comm]

/-- A matrix that acts on every character `x ↦ e^{ip_ξ·x}` of the torus by a multiplier of
modulus at most `t` has counting operator norm at most `t` (§13.2, after (13.7)
[cl:integrals]). -/
theorem opNormLe_of_phase_eigen (M : Matrix (Site l) (Site l) ℂ) (lam : Site l → ℂ) (t : ℝ)
    (hM : ∀ ξ, M *ᵥ phase l ξ = lam ξ • phase l ξ) (ht : ∀ ξ, ‖lam ξ‖ ≤ t) : OpNormLe M t := by
  intro x
  set xh : Site l → ℂ := fun k => ∑ b, x b * phase l k (-b) with hxh
  have hMx : ∀ a, (M *ᵥ x) a = ∑ k, (((l : ℂ) ^ 2)⁻¹ * xh k * lam k) * phase l k a := by
    have hx : x = ∑ k, (((l : ℂ) ^ 2)⁻¹ * xh k) • phase l k := by
      funext a
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      exact rootShift_inversion x a
    intro a
    rw [hx, Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, hM k, smul_smul, Pi.smul_apply, smul_eq_mul]
  simp only [hMx]
  rw [rootShift_parseval]
  have hco := rootShift_parseval_coeff x
  have hle : ∑ k, ‖((l : ℂ) ^ 2)⁻¹ * xh k * lam k‖ ^ 2 ≤
      ((l : ℝ) ^ 2)⁻¹ ^ 2 * t ^ 2 * ∑ k, ‖xh k‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul, norm_mul, mul_pow, mul_pow, norm_inv, norm_pow, Complex.norm_natCast]
    have h1 : ‖lam k‖ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (ht k) 2
    have h2 : 0 ≤ ((l : ℝ) ^ 2)⁻¹ ^ 2 * ‖xh k‖ ^ 2 := by positivity
    nlinarith
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have hl : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
  calc (l : ℝ) ^ 2 * ∑ k, ‖((l : ℂ) ^ 2)⁻¹ * xh k * lam k‖ ^ 2 ≤
        (l : ℝ) ^ 2 * (((l : ℝ) ^ 2)⁻¹ ^ 2 * t ^ 2 * ∑ k, ‖xh k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hle hl.le
    _ = t ^ 2 * ∑ a, ‖x a‖ ^ 2 := by
        rw [hco]
        field_simp

/-- A matrix that multiplies every character by a nonzero multiplier is invertible, and its
inverse multiplies every character by the inverse multiplier. -/
private theorem rootShift_eigen_inv (A : Matrix (Site l) (Site l) ℂ) (μ : Site l → ℂ)
    (hA : ∀ ξ, A *ᵥ phase l ξ = μ ξ • phase l ξ) (hμ : ∀ ξ, μ ξ ≠ 0) :
    IsUnit A.det ∧ ∀ ξ, A⁻¹ *ᵥ phase l ξ = (μ ξ)⁻¹ • phase l ξ := by
  have hsurj : Function.Surjective A.mulVec := by
    intro x
    refine ⟨∑ k, (((l : ℂ) ^ 2)⁻¹ * (∑ b, x b * phase l k (-b)) * (μ k)⁻¹) • phase l k, ?_⟩
    rw [Matrix.mulVec_sum]
    funext a
    rw [Finset.sum_apply, rootShift_inversion x a]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, hA k, smul_smul, Pi.smul_apply, smul_eq_mul,
      inv_mul_cancel_right₀ (hμ k)]
  have hdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_surjective_iff_isUnit.mp hsurj)
  refine ⟨hdet, fun ξ => ?_⟩
  have h : A *ᵥ ((μ ξ)⁻¹ • phase l ξ) = phase l ξ := by
    rw [Matrix.mulVec_smul, hA, smul_smul, inv_mul_cancel₀ (hμ ξ), one_smul]
  rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, h]

/-- The free kernel depends on the difference of its sites. -/
private theorem rootShift_kernel_trans (z : ℂ) (x y : Site l) :
    freeKernel l z x y = freeKernel l z 0 (y - x) := by
  simp only [freeKernel, of_apply, zero_sub, neg_sub]

/-- The reference matrix `Q₀` of (13.1) [cl:reference] at the free root is `γF∘F`. -/
private theorem rootShift_Q0 (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : 0 < m.im) :
    let d0 := clData E γ m.im ((0 : Site l → ℝ), 0) (fun _ => m)
    analyticQ d0.G d0.β =
      of fun x y => (γ : ℂ) * freeKernel l ((E : ℂ) + (γ : ℂ) * m) x y ^ 2 := by
  intro d0
  set z : ℂ := (E : ℂ) + (γ : ℂ) * m with hz
  have hzim : z.im ≠ 0 := by
    have : z.im = γ * m.im := by simp [hz]
    rw [this]
    positivity
  have hP : fieldPencil (respHam (0 : Site l → ℝ)) E γ (fun _ => m) =
      hopping l - z • (1 : Matrix (Site l) (Site l) ℂ) := by
    ext x y
    simp only [fieldPencil, respHam, Pi.zero_apply,
      Complex.ofReal_zero, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      diagonal_apply, Matrix.one_apply, smul_eq_mul, hz]
    split_ifs <;> ring
  have hinv : (fieldPencil (respHam (0 : Site l → ℝ)) E γ (fun _ => m))⁻¹ =
      freeKernel l z := by
    rw [hP]
    exact Matrix.inv_eq_right_inv (hopping_sub_smul_mul_freeKernel z hzim)
  have hY : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  ext x y
  simp only [d0, clData, analyticQ, of_apply, Matrix.smul_apply, smul_eq_mul, remVar,
    neg_zero, Real.exp_zero, mul_one, hinv]
  push_cast
  field_simp

/-- `Q₀` multiplies the character `e^{ip_ξ·x}` by the free multiplier `q̂(ξ)` of Lemma 3
[fr:gap]. -/
private theorem rootShift_Q0_eigen (γ : ℝ) (z : ℂ) (ξ : Site l) :
    (of fun x y => (γ : ℂ) * freeKernel l z x y ^ 2) *ᵥ phase l ξ =
      freeQhat l γ z ξ • phase l ξ := by
  funext a
  simp only [mulVec, dotProduct, of_apply, Pi.smul_apply, smul_eq_mul, freeQhat,
    Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun y => ?_
  rw [Equiv.subRight_apply, rootShift_kernel_trans z a y,
    show phase l ξ y = phase l ξ (y - a) * phase l ξ a by
      rw [← rootShift_phase_add, sub_add_cancel]]
  ring

/-- The free multiplier has modulus at most one at the free root (Ward identity). -/
private theorem rootShift_qhat_le (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : 0 < m.im)
    (hroot : m = freeGreenAvg l ((E : ℂ) + (γ : ℂ) * m)) (ξ : Site l) :
    ‖freeQhat l γ ((E : ℂ) + (γ : ℂ) * m) ξ‖ ≤ 1 := by
  set z : ℂ := (E : ℂ) + (γ : ℂ) * m with hz
  have hzim : z.im = γ * m.im := by simp [hz]
  have hward := freeKernel_ward (L := l) z 0
  rw [freeKernel_diag, ← hroot, hzim] at hward
  have hsym : ∑ x : Site l, ‖freeKernel l z 0 x‖ ^ 2 = ∑ x : Site l, ‖freeKernel l z x 0‖ ^ 2 := by
    refine Fintype.sum_equiv (Equiv.neg (Site l)) _ _ fun x => ?_
    rw [Equiv.neg_apply, rootShift_kernel_trans z (-x) 0, zero_sub, neg_neg]
  have hS : γ * ∑ x : Site l, ‖freeKernel l z 0 x‖ ^ 2 = 1 := by
    rw [hsym]
    have h2 : (γ * ∑ x : Site l, ‖freeKernel l z x 0‖ ^ 2) * m.im = 1 * m.im := by
      linarith
    exact mul_right_cancel₀ hm.ne' h2
  calc ‖freeQhat l γ z ξ‖ ≤ ∑ x : Site l, ‖(γ : ℂ) * freeKernel l z 0 x ^ 2 * phase l ξ x‖ :=
        norm_sum_le _ _
    _ = γ * ∑ x : Site l, ‖freeKernel l z 0 x‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [norm_mul, norm_mul, rootShift_norm_phase, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hγ.le, mul_one]
    _ = 1 := hS

/-- The reference multipliers of (13.1) [cl:reference] at the free root: with
`c = min(1, c_g)`, `‖Q₀‖ ≤ 1`, `‖Q̄_s‖ ≤ e^{−s}/c`, and `I − Q̄_s` is invertible with
`‖(I − Q̄_s)⁻¹‖ ≤ 2/c` for `s ≥ 0` (§13.2, after (13.7) [cl:integrals]). -/
theorem refQ_multiplier (𝔪 : ℝ) (h𝔪 : 0 < 𝔪) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (cg Cg : ℝ)
    (hcg : 0 < cg) (hm : FreeRoot l E (1 / 𝔪) m) (hgap : FreeGapHyp l 𝔪 E m cg Cg) (s : ℝ)
    (hs : 0 ≤ s) :
    let d0 := clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)
    let Q₀ := analyticQ d0.G d0.β
    OpNormLe Q₀ 1 ∧ OpNormLe (refQ Q₀ s) (Real.exp (-s) / min 1 cg) ∧
      IsUnit (1 - refQ Q₀ s).det ∧ OpNormLe (1 - refQ Q₀ s)⁻¹ (2 / min 1 cg) := by
  intro d0 Q₀
  have hγ : 0 < 1 / 𝔪 := one_div_pos.mpr h𝔪
  obtain ⟨hzpos, hroot⟩ := hm
  have hmim : 0 < m.im := by
    have : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im = 1 / 𝔪 * m.im := by simp
    rw [this] at hzpos
    exact pos_of_mul_pos_right hzpos hγ.le
  set z : ℂ := (E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m with hz
  set q : Site l → ℂ := fun ξ => freeQhat l (1 / 𝔪) z ξ with hqdef
  have hQ0 : Q₀ = of fun x y => ((1 / 𝔪 : ℝ) : ℂ) * freeKernel l z x y ^ 2 :=
    rootShift_Q0 E (1 / 𝔪) hγ m hmim
  have hQ : ∀ ξ, Q₀ *ᵥ phase l ξ = q ξ • phase l ξ := fun ξ => by
    rw [hQ0]
    exact rootShift_Q0_eigen (1 / 𝔪) z ξ
  have hq : ∀ ξ, ‖q ξ‖ ≤ 1 := fun ξ => rootShift_qhat_le E (1 / 𝔪) hγ m hmim hroot ξ
  set c : ℝ := min 1 cg with hc
  have hc0 : 0 < c := lt_min one_pos hcg
  have hc1 : c ≤ 1 := min_le_left _ _
  have hre : ∀ ξ, c ≤ 1 - (q ξ).re := fun ξ => (min_le_right _ _).trans (hgap ξ).1
  have hsc := fun ξ => refQ_scalar c hc0 hc1 (q ξ) (hq ξ) (hre ξ) s hs
  set e : ℂ := ((Real.exp (-s) : ℝ) : ℂ) with he
  set t : ℂ := ((1 - Real.exp (-s) : ℝ) : ℂ) with ht
  have h1 : ∀ ξ, (1 - t • Q₀) *ᵥ phase l ξ = (1 - t * q ξ) • phase l ξ := fun ξ => by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hQ, smul_smul, sub_smul,
      one_smul]
  obtain ⟨-, h1inv⟩ := rootShift_eigen_inv _ _ h1 fun ξ => (hsc ξ).1
  set μ : Site l → ℂ := fun ξ => e * q ξ / (1 - t * q ξ) with hμ
  have hR : ∀ ξ, refQ Q₀ s *ᵥ phase l ξ = μ ξ • phase l ξ := fun ξ => by
    simp only [refQ]
    rw [← Matrix.mulVec_mulVec, h1inv, Matrix.mulVec_smul, Matrix.smul_mulVec, hQ, smul_smul,
      smul_smul]
    congr 1
    simp only [hμ, div_eq_mul_inv]
    ring
  have h2 : ∀ ξ, (1 - refQ Q₀ s) *ᵥ phase l ξ = (1 - μ ξ) • phase l ξ := fun ξ => by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hR, sub_smul, one_smul]
  obtain ⟨h2det, h2inv⟩ := rootShift_eigen_inv _ _ h2 fun ξ => (hsc ξ).2.1
  exact ⟨opNormLe_of_phase_eigen Q₀ q 1 hQ hq,
    opNormLe_of_phase_eigen _ μ _ hR fun ξ => (hsc ξ).2.2.1, h2det,
    opNormLe_of_phase_eigen _ (fun ξ => (1 - μ ξ)⁻¹) _ h2inv fun ξ => (hsc ξ).2.2.2⟩

/-! ### Translation covariance -/

/-- The hopping matrix is invariant under the translation `y ↦ y + a`. -/
private theorem rootShift_hopping (a x y : Site l) : hopping l (x + a) (y + a) = hopping l x y := by
  simp only [hopping, of_apply, add_right_comm x a, add_sub_right_comm x a, add_left_inj]

/-- The pencil of (4.2) under the translation `y ↦ y + a` of the potential and of the field is
the translated pencil, with the same determinant and the translated inverse (§13.6, before
(13.25) [cl:translation]). -/
theorem fieldPencil_shift (Z : Site l → ℝ) (E β : ℝ) (ν : Site l → ℂ) (a : Site l) :
    let P := fieldPencil (respHam Z) E β ν
    let Pa := fieldPencil (respHam fun y => Z (y + a)) E β fun y => ν (y + a)
    Pa = P.submatrix (· + a) (· + a) ∧ Pa.det = P.det ∧
      Pa⁻¹ = P⁻¹.submatrix (· + a) (· + a) := by
  intro P Pa
  have hP : Pa = P.submatrix (Equiv.addRight a) (Equiv.addRight a) := by
    ext x y
    simp only [Pa, P, fieldPencil, respHam, submatrix_apply, Equiv.coe_addRight,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, diagonal_apply, Matrix.one_apply,
      add_left_inj, rootShift_hopping]
  refine ⟨hP, ?_, ?_⟩
  · rw [hP, det_submatrix_equiv_self]
  · rw [hP, inv_submatrix_equiv]
    rfl

/-- A positive root is transported by the translation `y ↦ y + a`. -/
private theorem rootShift_root_iff (Z : Site l → ℝ) (E β : ℝ) (μ : Site l → ℂ) (a : Site l) :
    IsPositiveRoot (respHam fun y => Z (y + a)) E β (fun y => μ (y + a)) ↔
      IsPositiveRoot (respHam Z) E β μ := by
  obtain ⟨-, hdet, hinv⟩ := fieldPencil_shift Z E β μ a
  simp only [IsPositiveRoot]
  rw [hdet, hinv]
  simp only [submatrix_apply]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · exact ⟨fun h x => by simpa using h (x - a), fun h x => h (x + a)⟩
  · exact ⟨fun h x => by simpa using h (x - a), fun h x => h (x + a)⟩

/-- One continuation step commutes with the translation `y ↦ y + a` of the potential and of
the previous root (§13.6, (13.25) [cl:translation]). -/
theorem contStep_shift (E γ ρ : ℝ) (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ) (a : Site l) :
    contStep E γ ρ (fun y => p.1 (y + a), p.2) (fun y => ν₀ (y + a)) =
      (contStep E γ ρ p ν₀).map fun ν y => ν (y + a) := by
  set S : (Site l → ℂ) → Prop := fun ν =>
    IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν ∧ ∀ x, ‖ν x - ν₀ x‖ ≤ ρ with hSdef
  set Sa : (Site l → ℂ) → Prop := fun ν =>
    IsPositiveRoot (respHam fun y => p.1 (y + a)) E (remVar γ p.2) ν ∧
      ∀ x, ‖ν x - ν₀ (x + a)‖ ≤ ρ with hSadef
  have hS : ∀ μ, Sa (fun y => μ (y + a)) ↔ S μ := by
    intro μ
    simp only [Sa, S, rootShift_root_iff]
    exact and_congr Iff.rfl ⟨fun h x => by simpa using h (x - a), fun h x => h (x + a)⟩
  have hSa : ∀ ν, Sa ν ↔ S fun y => ν (y - a) := by
    intro ν
    rw [← hS]
    simp
  have hu : (∃! ν, Sa ν) ↔ ∃! μ, S μ := by
    constructor
    · rintro ⟨ν, hν, huniq⟩
      refine ⟨fun y => ν (y - a), (hSa ν).1 hν, fun μ hμ => funext fun y => ?_⟩
      have := congrFun (huniq _ ((hS μ).2 hμ)) (y - a)
      simpa using this
    · rintro ⟨μ, hμ, huniq⟩
      refine ⟨fun y => μ (y + a), (hS μ).2 hμ, fun ν hν => funext fun y => ?_⟩
      have := congrFun (huniq _ ((hSa ν).1 hν)) (y + a)
      simpa using this
  unfold contStep
  split_ifs with h1 h2 h2
  · simp only [Option.map_some, Option.some.injEq]
    exact h1.unique h1.exists.choose_spec ((hS _).2 h2.exists.choose_spec)
  · exact absurd (hu.1 h1) h2
  · exact absurd (hu.2 h2) h1
  · rfl

section Path

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The native diagonal of the shifted sample is the translated diagonal. -/
theorem gridX_siteShift (g : GridNodes n) (γ : ℝ) (k : ℕ) (a : Site l)
    (ω : GridSpace (Site l) n Ωs) :
    gridX g γ k (siteShift a ω) = fun y => gridX g γ k ω (y + a) := by
  funext y
  simp [gridX, siteShift]

/-- Translation covariance of the continued solution: on the shifted sample the positive
solution at every node is the translated solution (§13.6, (13.25) [cl:translation] and (13.28)
[cl:typical]). -/
theorem rootPath_siteShift (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n) (a : Site l)
    (ω : GridSpace (Site l) n Ωs) (k : ℕ) :
    rootPath E γ ρ m g (siteShift a ω) k = (rootPath E γ ρ m g ω k).map fun ν y => ν (y + a) := by
  induction k with
  | zero =>
    simp only [rootPath]
    rw [gridX_siteShift]
    exact contStep_shift E γ ρ (gridX g γ 0 ω, gridTime g 0) (fun _ => m) a
  | succ k ih =>
    simp only [rootPath]
    rw [ih, gridX_siteShift]
    cases rootPath E γ ρ m g ω k with
    | none => rfl
    | some ν =>
      exact contStep_shift E γ ρ (gridX g γ (k + 1) ω, gridTime g (k + 1)) ν a

end Path


/-! ### Measurability of the continuation step -/

/-- The intersection of an open and a closed set of a σ-compact metric space is σ-compact. -/
private theorem rootShift_sigma {Y : Type*} [MetricSpace Y] [SigmaCompactSpace Y] {U F : Set Y}
    (hU : IsOpen U) (hF : IsClosed F) : IsSigmaCompact (U ∩ F) := by
  obtain ⟨G, hG, -, hUn, -⟩ := hU.exists_iUnion_isClosed
  rw [← hUn, Set.iUnion_inter]
  exact isSigmaCompact_iUnion _ fun n =>
    isSigmaCompact_univ.of_isClosed_subset ((hG n).inter hF) (Set.subset_univ _)

/-- A σ-compact set of a Hausdorff space with open sets measurable is measurable. -/
private theorem rootShift_sigma_meas {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {s : Set Y} (hs : IsSigmaCompact s) :
    MeasurableSet s := by
  obtain ⟨K, hK, rfl⟩ := hs
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

/-- A positive root of (4.2) in polynomial form: the determinant of the pencil is nonzero,
`Im ν > 0`, and `ν_x det P = (adj P)_xx`. -/
private theorem rootShift_root_iff_adj (H : Matrix (Site l) (Site l) ℂ) (E β : ℝ)
    (ν : Site l → ℂ) :
    IsPositiveRoot H E β ν ↔ (fieldPencil H E β ν).det ≠ 0 ∧ (∀ x, 0 < (ν x).im) ∧
      ∀ x, ν x * (fieldPencil H E β ν).det = adjugate (fieldPencil H E β ν) x x := by
  set P := fieldPencil H E β ν with hPdef
  simp only [IsPositiveRoot, isUnit_iff_ne_zero, ← hPdef]
  constructor
  · rintro ⟨hd, hν, him⟩
    refine ⟨hd, him, fun x => ?_⟩
    rw [hν x, inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    field_simp
  · rintro ⟨hd, him, hadj⟩
    refine ⟨hd, fun x => ?_, him⟩
    rw [inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, ← hadj x]
    field_simp

/-- The continuation step succeeds exactly when the root in the ball is unique. -/
private theorem rootShift_isSome (E γ ρ : ℝ) (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ) :
    (contStep E γ ρ p ν₀).isSome = true ↔
      ∃! ν, IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν ∧ ∀ x, ‖ν x - ν₀ x‖ ≤ ρ := by
  unfold contStep
  split_ifs with h
  · simp only [Option.isSome_some, true_iff]
    exact h
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact h

/-- On success the continuation step is the unique root in the ball. -/
private theorem rootShift_getD (E γ ρ : ℝ) (p : (Site l → ℝ) × ℝ) (ν₀ ν : Site l → ℂ)
    (h : ∃! ν, IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν ∧ ∀ x, ‖ν x - ν₀ x‖ ≤ ρ)
    (hν : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν ∧ ∀ x, ‖ν x - ν₀ x‖ ≤ ρ) :
    (contStep E γ ρ p ν₀).getD 0 = ν := by
  unfold contStep
  split_ifs
  rw [Option.getD_some]
  exact h.unique h.exists.choose_spec hν

/-- On failure the continuation step has value `0`. -/
private theorem rootShift_getD_none (E γ ρ : ℝ) (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ)
    (h : ¬∃! ν, IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν ∧ ∀ x, ‖ν x - ν₀ x‖ ≤ ρ) :
    (contStep E γ ρ p ν₀).getD 0 = 0 := by
  unfold contStep
  split_ifs
  rw [Option.getD_none]

/-- One continuation step is Borel in the state and the previous root: its success and its
value (`0` on failure). -/
theorem contStep_measurable (E γ ρ : ℝ) :
    Measurable (fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => (contStep E γ ρ q.1 q.2).isSome) ∧
      Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => (contStep E γ ρ q.1 q.2).getD 0 := by
  let S : ((Site l → ℝ) × ℝ) × (Site l → ℂ) → (Site l → ℂ) → Prop := fun q ν =>
    IsPositiveRoot (respHam q.1.1) E (remVar γ q.1.2) ν ∧ ∀ x, ‖ν x - q.2 x‖ ≤ ρ
  let P : (((Site l → ℝ) × ℝ) × (Site l → ℂ)) × (Site l → ℂ) → Matrix (Site l) (Site l) ℂ :=
    fun y => fieldPencil (respHam y.1.1.1) E (remVar γ y.1.1.2) y.2
  have hP : Continuous P := by
    simp only [P, fieldPencil, respHam, remVar]
    fun_prop
  let O : Set ((((Site l → ℝ) × ℝ) × (Site l → ℂ)) × (Site l → ℂ)) :=
    {y | (P y).det ≠ 0} ∩ ⋂ x, {y | 0 < (y.2 x).im}
  let K : Set ((((Site l → ℝ) × ℝ) × (Site l → ℂ)) × (Site l → ℂ)) :=
    (⋂ x, {y | y.2 x * (P y).det = adjugate (P y) x x}) ∩ ⋂ x, {y | ‖y.2 x - y.1.2 x‖ ≤ ρ}
  have hO : IsOpen O :=
    (isOpen_ne_fun hP.matrix_det continuous_const).inter
      (isOpen_iInter_of_finite fun x => isOpen_lt continuous_const (by fun_prop))
  have hK : IsClosed K :=
    (isClosed_iInter fun x => isClosed_eq ((continuous_apply x).comp continuous_snd |>.mul
      hP.matrix_det) (hP.matrix_adjugate.matrix_elem x x)).inter
      (isClosed_iInter fun x => isClosed_le (by fun_prop) continuous_const)
  have hmem : ∀ q ν, (q, ν) ∈ O ∩ K ↔ S q ν := by
    intro q ν
    simp only [O, K, S, P, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      rootShift_root_iff_adj]
    tauto
  have hA1 : MeasurableSet {q | ∃ ν, S q ν} := by
    have h : {q | ∃ ν, S q ν} = Prod.fst '' (O ∩ K) := by
      ext q
      constructor
      · rintro ⟨ν, hν⟩
        exact ⟨(q, ν), (hmem q ν).2 hν, rfl⟩
      · rintro ⟨⟨q', ν⟩, h, rfl⟩
        exact ⟨ν, (hmem q' ν).1 h⟩
    rw [h]
    exact rootShift_sigma_meas ((rootShift_sigma hO hK).image continuous_fst)
  have hA2 : MeasurableSet {q | ∃ ν ν', S q ν ∧ S q ν' ∧ ν ≠ ν'} := by
    let f₁ : (((Site l → ℝ) × ℝ) × (Site l → ℂ)) × (Site l → ℂ) × (Site l → ℂ) →
        (((Site l → ℝ) × ℝ) × (Site l → ℂ)) × (Site l → ℂ) := fun y => (y.1, y.2.1)
    let f₂ : (((Site l → ℝ) × ℝ) × (Site l → ℂ)) × (Site l → ℂ) × (Site l → ℂ) →
        (((Site l → ℝ) × ℝ) × (Site l → ℂ)) × (Site l → ℂ) := fun y => (y.1, y.2.2)
    have hf₁ : Continuous f₁ := by fun_prop
    have hf₂ : Continuous f₂ := by fun_prop
    have hO2 : IsOpen (f₁ ⁻¹' O ∩ f₂ ⁻¹' O ∩ {y | y.2.1 ≠ y.2.2}) :=
      ((hO.preimage hf₁).inter (hO.preimage hf₂)).inter
        (isOpen_ne_fun (by fun_prop) (by fun_prop))
    have hK2 : IsClosed (f₁ ⁻¹' K ∩ f₂ ⁻¹' K) := (hK.preimage hf₁).inter (hK.preimage hf₂)
    have h : {q | ∃ ν ν', S q ν ∧ S q ν' ∧ ν ≠ ν'} =
        Prod.fst '' ((f₁ ⁻¹' O ∩ f₂ ⁻¹' O ∩ {y | y.2.1 ≠ y.2.2}) ∩ (f₁ ⁻¹' K ∩ f₂ ⁻¹' K)) := by
      ext q
      constructor
      · rintro ⟨ν, ν', h, h', hne⟩
        have a := (hmem q ν).2 h
        have b := (hmem q ν').2 h'
        exact ⟨(q, ν, ν'), ⟨⟨⟨a.1, b.1⟩, hne⟩, a.2, b.2⟩, rfl⟩
      · rintro ⟨⟨q', ν, ν'⟩, ⟨⟨⟨a1, b1⟩, hne⟩, a2, b2⟩, rfl⟩
        exact ⟨ν, ν', (hmem q' ν).1 ⟨a1, a2⟩, (hmem q' ν').1 ⟨b1, b2⟩, hne⟩
    rw [h]
    exact rootShift_sigma_meas ((rootShift_sigma hO2 hK2).image continuous_fst)
  have hU : MeasurableSet {q | ∃! ν, S q ν} := by
    have h : {q | ∃! ν, S q ν} =
        {q | ∃ ν, S q ν} \ {q | ∃ ν ν', S q ν ∧ S q ν' ∧ ν ≠ ν'} := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
      constructor
      · rintro ⟨ν, hν, huniq⟩
        refine ⟨⟨ν, hν⟩, ?_⟩
        rintro ⟨a, b, ha, hb, hne⟩
        exact hne ((huniq a ha).trans (huniq b hb).symm)
      · rintro ⟨⟨ν, hν⟩, hno⟩
        refine ⟨ν, hν, fun μ hμ => ?_⟩
        by_contra hne
        exact hno ⟨μ, ν, hμ, hν, hne⟩
    rw [h]
    exact hA1.diff hA2
  refine ⟨measurable_to_bool ?_, measurable_of_isClosed fun F hF => ?_⟩
  · have h : (fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => (contStep E γ ρ q.1 q.2).isSome) ⁻¹'
        {true} = {q | ∃! ν, S q ν} := by
      ext q
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      exact rootShift_isSome E γ ρ q.1 q.2
    rw [h]
    exact hU
  · have hKF : IsClosed (K ∩ Prod.snd ⁻¹' F) := hK.inter (hF.preimage continuous_snd)
    have hmemF : ∀ q, q ∈ Prod.fst '' (O ∩ (K ∩ Prod.snd ⁻¹' F)) ↔ ∃ μ, S q μ ∧ μ ∈ F := by
      intro q
      constructor
      · rintro ⟨⟨q', μ⟩, ⟨hO', hK', hF'⟩, rfl⟩
        exact ⟨μ, (hmem q' μ).1 ⟨hO', hK'⟩, hF'⟩
      · rintro ⟨μ, hμ, hμF⟩
        have a := (hmem q μ).2 hμ
        exact ⟨(q, μ), ⟨a.1, a.2, hμF⟩, rfl⟩
    have h : (fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => (contStep E γ ρ q.1 q.2).getD 0) ⁻¹'
        F = ({q | ∃! ν, S q ν} ∩ Prod.fst '' (O ∩ (K ∩ Prod.snd ⁻¹' F))) ∪
          ({q | ∃! ν, S q ν}ᶜ ∩ {_q | (0 : Site l → ℂ) ∈ F}) := by
      ext q
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
        Set.mem_preimage, hmemF]
      by_cases h : ∃! ν, S q ν
      · obtain ⟨ν, hν, huniq⟩ := h
        rw [rootShift_getD E γ ρ q.1 q.2 ν ⟨ν, hν, huniq⟩ hν]
        constructor
        · intro hνF
          exact Or.inl ⟨⟨ν, hν, huniq⟩, ν, hν, hνF⟩
        · rintro (⟨-, μ, hμ, hμF⟩ | ⟨hn, -⟩)
          · rwa [← huniq μ hμ]
          · exact absurd ⟨ν, hν, huniq⟩ hn
      · rw [rootShift_getD_none E γ ρ q.1 q.2 h]
        constructor
        · intro h0
          exact Or.inr ⟨h, h0⟩
        · rintro (⟨hu, -⟩ | ⟨-, h0⟩)
          · exact absurd hu h
          · exact h0
    rw [h]
    exact (hU.inter (rootShift_sigma_meas ((rootShift_sigma hO hKF).image continuous_fst))).union
      (hU.compl.inter (MeasurableSet.const _))


end Anderson2D.Evol
