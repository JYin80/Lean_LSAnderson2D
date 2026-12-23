module

public import Anderson2D.Stage.StepTests

/-!
# The base continuation branch and node success

Proposition 7 [cl:out] for a real symmetric base `H₀ + diag Z`, the existence of the base step
without a bound on `‖H₀‖`, and the success of the root at each node inside a stage.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### Elementary facts on the base shifted by a diagonal -/

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal is Hermitian. -/
private theorem bbr_herm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) (Z : Site l → ℝ) :
    (respHam' H0 Z).IsHermitian :=
  hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal has real entries. -/
private theorem bbr_real {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) (Z : Site l → ℝ) :
    ∀ x z, (respHam' H0 Z x z).im = 0 := by
  intro x z
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [hH.2 x z, h2, add_zero]

/-- The number of sites is `l²`. -/
private theorem bbr_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

private theorem bbr_inv_sub {K K' : Matrix (Site l) (Site l) ℂ} (hK : IsUnit K.det)
    (hK' : IsUnit K'.det) : K⁻¹ - K'⁻¹ = K⁻¹ * (K' - K) * K'⁻¹ := by
  rw [mul_sub, sub_mul, nonsing_inv_mul _ hK, one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hK',
    mul_one]

omit [NeZero l] in
/-- `|β' − β| ≤ 2β|s' − s|` for `β = γe^{−s}`, `β' = γe^{−s'}` and `|s' − s| ≤ 1`. -/
private theorem bbr_remVar_sub {γ s t : ℝ} (hγ : 0 < γ) (ht : |t - s| ≤ 1) :
    |remVar γ t - remVar γ s| ≤ 2 * remVar γ s * |t - s| := by
  have e : remVar γ t - remVar γ s = remVar γ s * (Real.exp (-(t - s)) - 1) := by
    simp only [remVar]
    rw [mul_sub, mul_one, mul_assoc, ← Real.exp_add]
    ring_nf
  have h0 : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
  rw [e, abs_mul, abs_of_pos h0]
  have h1 : |-(t - s)| ≤ 1 := by rwa [abs_neg]
  have := Real.abs_exp_sub_one_le h1
  rw [abs_neg] at this
  nlinarith

section NewtonKantorovich

attribute [local instance] Matrix.linftyOpNormedAddCommGroup

/-- An entry is bounded by the `ℓ^∞` operator norm. -/
private theorem bbr_nk_entry_le (A : Matrix (Site l) (Site l) ℂ) (i j : Site l) :
    ‖A i j‖ ≤ ‖A‖ := by
  have h1 : ‖A i j‖₊ ≤ ∑ k, ‖A i k‖₊ :=
    Finset.single_le_sum (f := fun k => ‖A i k‖₊) (fun _ _ => by positivity) (Finset.mem_univ j)
  have h2 : ∑ k, ‖A i k‖₊ ≤ ‖A‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    exact Finset.le_sup (f := fun i => ∑ k, ‖A i k‖₊) (Finset.mem_univ i)
  exact_mod_cast h1.trans h2

/-- Entries bounded by `K` give `‖A‖ ≤ (number of sites) · K`. -/
private theorem bbr_nk_norm_le_of_entry {A : Matrix (Site l) (Site l) ℂ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i j, ‖A i j‖ ≤ K) : ‖A‖ ≤ (Fintype.card (Site l) : ℝ) * K := by
  have hc : 0 ≤ (Fintype.card (Site l) : ℝ) * K := by positivity
  have hs : (Finset.univ.sup fun i => ∑ j, ‖A i j‖₊) ≤
      ((Fintype.card (Site l) : ℝ) * K).toNNReal := by
    refine Finset.sup_le fun i _ => ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hc, NNReal.coe_sum]
    calc ∑ j, (‖A i j‖₊ : ℝ) = ∑ j, ‖A i j‖ := rfl
      _ ≤ ∑ _j : Site l, K := Finset.sum_le_sum fun j _ => h i j
      _ = _ := by simp
  rw [Matrix.linfty_opNorm_def]
  exact (NNReal.coe_le_coe.mpr hs).trans_eq (Real.coe_toNNReal _ hc)

/-- `‖ABC‖ ≤ ‖A‖‖B‖‖C‖`. -/
private theorem bbr_nk_norm_mul3 (A B C : Matrix (Site l) (Site l) ℂ) :
    ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (Matrix.linfty_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _))

/-- `‖diag(c u)‖ ≤ |c| ‖u‖_∞` for real `c`. -/
private theorem bbr_nk_diag_smul (c : ℝ) (u : Site l → ℂ) :
    ‖diagonal (fun z => (c : ℂ) * u z)‖ ≤ |c| * ‖u‖ := by
  rw [Matrix.linfty_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun z => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u z) (abs_nonneg c)

/-- Ward bound at a positive root: `β y_z |G_zx|² ≤ y_x`. -/
private theorem bbr_nk_ward {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {Z : Site l → ℝ}
    {E β : ℝ} {ν : Site l → ℂ} (hβ : 0 < β)
    (hν : IsPositiveRoot (respHam' H0 Z) E β ν) (z x : Site l) :
    β * (ν z).im * ‖(fieldPencil (respHam' H0 Z) E β ν)⁻¹ z x‖ ^ 2 ≤ (ν x).im := by
  have hKG : (respHam' H0 Z - diagonal (fun z => (E : ℂ) + (β : ℂ) * ν z)) *
      (fieldPencil (respHam' H0 Z) E β ν)⁻¹ = 1 := by
    rw [← root_pencil_eq]
    exact mul_nonsing_inv _ hν.1
  have hw := Ward.weighted_column (bbr_herm hH Z) hKG x
  have him : ∀ i, (((E : ℂ) + (β : ℂ) * ν i)).im = β * (ν i).im := fun i => by simp
  rw [← hν.2.1 x] at hw
  rw [hw]
  simp only [him]
  exact Finset.single_le_sum
    (f := fun i => β * (ν i).im * ‖(fieldPencil (respHam' H0 Z) E β ν)⁻¹ i x‖ ^ 2)
    (fun i _ => mul_nonneg (mul_pos hβ (hν.2.2 i)).le (sq_nonneg _)) (Finset.mem_univ z)

omit [NeZero l] in
/-- The pencil at `(Z', β', ν)` is the pencil at `(Z, β, ν₀)` plus a diagonal. -/
private theorem bbr_nk_pencil_shift (H0 : Matrix (Site l) (Site l) ℂ) (Z Z' : Site l → ℝ)
    (E β β' : ℝ) (ν₀ ν : Site l → ℂ) :
    fieldPencil (respHam' H0 Z') E β' ν = fieldPencil (respHam' H0 Z) E β ν₀ +
      diagonal (fun x => ((Z' x - Z x : ℝ) : ℂ) - ((β' : ℂ) * ν x - (β : ℂ) * ν₀ x)) := by
  ext x z
  by_cases h : x = z
  · subst h
    simp [fieldPencil, respHam']
    ring
  · simp [fieldPencil, respHam', h]

omit [NeZero l] in
/-- `(H − E − β[μ]) − (H − E − β[ν]) = β[ν − μ]`. -/
private theorem bbr_nk_pencil_sub (H : Matrix (Site l) (Site l) ℂ) (E β : ℝ) (ν μ : Site l → ℂ) :
    fieldPencil H E β μ - fieldPencil H E β ν = diagonal (fun x => (β : ℂ) * (ν x - μ x)) := by
  ext x z
  by_cases h : x = z
  · subst h
    simp [fieldPencil]
    ring
  · simp [fieldPencil, h]

/-- A diagonal perturbation `D` with `‖P₀⁻¹‖‖D‖ ≤ 1/2` at most doubles the resolvent, and moves it
by at most `2‖P₀⁻¹‖²‖D‖`. -/
private theorem bbr_nk_perturb {P₀ D : Matrix (Site l) (Site l) ℂ} {a : ℝ}
    (h₀ : IsUnit P₀.det) (h₁ : IsUnit (P₀ + D).det) (ha : ‖P₀⁻¹‖ ≤ a) (hab : a * ‖D‖ ≤ 1 / 2) :
    ‖(P₀ + D)⁻¹‖ ≤ 2 * a ∧ ‖(P₀ + D)⁻¹ - P₀⁻¹‖ ≤ 2 * a ^ 2 * ‖D‖ := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hid : P₀⁻¹ - (P₀ + D)⁻¹ = P₀⁻¹ * D * (P₀ + D)⁻¹ := by
    rw [bbr_inv_sub h₀ h₁, add_sub_cancel_left]
  have hn : ‖P₀⁻¹ * D * (P₀ + D)⁻¹‖ ≤ a * ‖D‖ * ‖(P₀ + D)⁻¹‖ :=
    (bbr_nk_norm_mul3 _ _ _).trans (by gcongr)
  have hG : ‖(P₀ + D)⁻¹‖ ≤ 2 * a := by
    have e : (P₀ + D)⁻¹ = P₀⁻¹ - P₀⁻¹ * D * (P₀ + D)⁻¹ := by
      rw [← hid]
      abel
    have h2 : ‖(P₀ + D)⁻¹‖ ≤ ‖P₀⁻¹‖ + ‖P₀⁻¹ * D * (P₀ + D)⁻¹‖ :=
      (congrArg norm e).trans_le (norm_sub_le _ _)
    nlinarith [norm_nonneg (P₀ + D)⁻¹]
  refine ⟨hG, ?_⟩
  rw [← norm_neg, neg_sub, hid]
  calc _ ≤ a * ‖D‖ * ‖(P₀ + D)⁻¹‖ := hn
    _ ≤ a * ‖D‖ * (2 * a) := by gcongr
    _ = _ := by ring

/-- The inverse cap `‖𝒮‖_{L²(c)} ≤ C₀` with `𝒬 = Y⁻¹QY` gives a right inverse `M = Y𝒮Y⁻¹` of
`I − Q` with `‖M‖_{∞→∞} ≤ C₀ K` once the number of sites is at most `K`. -/
private theorem bbr_nk_inv_map {d : RespData l} {C₀ K : ℝ} (hh : 0 < d.h) (hy : ∀ a, 0 < d.y a)
    (hinv : InvBound d C₀) (hC₀ : 0 ≤ C₀) (hcard : (Fintype.card (Site l) : ℝ) ≤ K)
    (hK : 1 ≤ K) :
    ∃ M : Matrix (Site l) (Site l) ℂ, (1 - analyticQ d.G d.β) * M = 1 ∧
      ∀ g : Site l → ℂ, ‖M *ᵥ g‖ ≤ C₀ * K * ‖g‖ := by
  set Y := diagonal (fun a => ((d.y a : ℝ) : ℂ)) with hY
  set Yi := diagonal (fun a => (((d.y a)⁻¹ : ℝ) : ℂ)) with hYi
  have hy0 : ∀ a, ((d.y a : ℝ) : ℂ) ≠ 0 := fun a => Complex.ofReal_ne_zero.mpr (hy a).ne'
  have hYY : Y * Yi = 1 := by
    rw [hY, hYi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hy a).ne', Complex.ofReal_one]
  have hcomm : (1 - analyticQ d.G d.β) * Y = Y * (1 - d.Qd) := by
    ext a b
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply,
      Matrix.sub_apply, hY, mul_diagonal, diagonal_mul]
    simp only [analyticQ, RespData.Qd, of_apply, Complex.ofReal_div]
    field_simp [hy0 a]
  refine ⟨Y * d.S * Yi, ?_, fun g => ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc Y, RespData.S,
      mul_nonsing_inv _ hinv.1, Matrix.mul_one, hYY]
  · set f := Yi *ᵥ g with hf
    have hMg : ∀ a, ((Y * d.S * Yi) *ᵥ g) a = ((d.y a : ℝ) : ℂ) * (d.S *ᵥ f) a := fun a => by
      rw [hf, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hY, mulVec_diagonal]
    have hfa : ∀ a, f a = (((d.y a)⁻¹ : ℝ) : ℂ) * g a := fun a => by
      rw [hf, hYi, mulVec_diagonal]
    have hL := hinv.2 f
    have e1 : ∀ a, d.mass a * ‖(d.S *ᵥ f) a‖ ^ 2 = d.h * ‖((Y * d.S * Yi) *ᵥ g) a‖ ^ 2 :=
      fun a => by
        rw [hMg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hy a), RespData.mass]
        ring
    have e2 : ∀ a, d.mass a * ‖f a‖ ^ 2 = d.h * ‖g a‖ ^ 2 := fun a => by
      rw [hfa, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hy a)),
        RespData.mass]
      field_simp [(hy a).ne']
    simp only [e1, e2, ← Finset.mul_sum] at hL
    have hsum : ∑ a, ‖((Y * d.S * Yi) *ᵥ g) a‖ ^ 2 ≤ C₀ ^ 2 * ∑ a, ‖g a‖ ^ 2 := by
      have : d.h * ∑ a, ‖((Y * d.S * Yi) *ᵥ g) a‖ ^ 2 ≤ d.h * (C₀ ^ 2 * ∑ a, ‖g a‖ ^ 2) := by
        linarith
      exact le_of_mul_le_mul_left this hh
    have hg2 : ∑ a, ‖g a‖ ^ 2 ≤ K ^ 2 * ‖g‖ ^ 2 := by
      calc ∑ a, ‖g a‖ ^ 2 ≤ ∑ _a : Site l, ‖g‖ ^ 2 :=
            Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm g a) 2
        _ = (Fintype.card (Site l) : ℝ) * ‖g‖ ^ 2 := by simp
        _ ≤ K * ‖g‖ ^ 2 := by gcongr
        _ ≤ K ^ 2 * ‖g‖ ^ 2 := by gcongr; nlinarith
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
    have h1 : ‖((Y * d.S * Yi) *ᵥ g) a‖ ^ 2 ≤ (C₀ * K * ‖g‖) ^ 2 := by
      calc _ ≤ ∑ b, ‖((Y * d.S * Yi) *ᵥ g) b‖ ^ 2 :=
            Finset.single_le_sum (f := fun b => ‖((Y * d.S * Yi) *ᵥ g) b‖ ^ 2)
              (fun _ _ => by positivity) (Finset.mem_univ a)
        _ ≤ C₀ ^ 2 * (K ^ 2 * ‖g‖ ^ 2) := hsum.trans (by gcongr)
        _ = _ := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h1

/-- A step with base `H₀` returns the unique positive root of the ball. -/
private theorem bbr_nk_contStep_eq {H0 : Matrix (Site l) (Site l) ℂ} {E γ ρ : ℝ}
    {p : (Site l → ℝ) × ℝ} {ν₀ ν : Site l → ℂ}
    (h : ∃! μ : Site l → ℂ,
      IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) μ ∧ ∀ x, ‖μ x - ν₀ x‖ ≤ ρ)
    (hν : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν ∧ ∀ x, ‖ν x - ν₀ x‖ ≤ ρ) :
    baseStep H0 E γ ρ p ν₀ = some ν := by
  unfold baseStep
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg some (h.unique h.exists.choose_spec hν)

set_option maxHeartbeats 400000 in
-- one declaration carries all the matrix-norm estimates of the step
/-- The Newton–Kantorovich step in normalized form: with `‖G₀‖ ≤ K`, `β ≤ K`, `β|ν₀| ≤ K`,
`Im ν₀ ≥ 1/K`, a right inverse `M` of `I − Q₀` with `‖M‖_{∞→∞} ≤ C₀K`, a radius
`ρ ≤ (1000C₀K⁶)⁻¹` and a state step `δ ≤ (1000C₀K⁶)⁻¹ρ`, the unique positive root of the
`ρ`-ball lies in the `ρ/2`-ball. -/
private theorem bbr_nk_core {H0 : Matrix (Site l) (Site l) ℂ} {C₀ K E γ ρ δ : ℝ}
    {p p' : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    {M : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) (hC₀ : 1 ≤ C₀) (hK : 1 ≤ K)
    (hγ : 0 < γ)
    (hroot : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀)
    (hβK : remVar γ p.2 ≤ K) (hβν : ∀ x, remVar γ p.2 * ‖ν₀ x‖ ≤ K)
    (hyK : ∀ x, K⁻¹ ≤ (ν₀ x).im)
    (hGK : ‖(fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν₀)⁻¹‖ ≤ K)
    (hM : (1 - analyticQ (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν₀)⁻¹
      (remVar γ p.2)) * M = 1)
    (hMg : ∀ g : Site l → ℂ, ‖M *ᵥ g‖ ≤ C₀ * K * ‖g‖)
    (hρ : 0 < ρ) (hρK : ρ * (1000 * C₀ * K ^ 6) ≤ 1) (hδρ : δ * (1000 * C₀ * K ^ 6) ≤ ρ)
    (hZ : ‖p'.1 - p.1‖ ≤ δ) (hs : |p'.2 - p.2| ≤ δ) :
    ∃ ν, baseStep H0 E γ ρ p' ν₀ = some ν ∧ ∀ x, ‖ν x - ν₀ x‖ ≤ ρ / 2 := by
  classical
  set β := remVar γ p.2 with hβdef
  set β' := remVar γ p'.2 with hβ'def
  set G₀ := (fieldPencil (respHam' H0 p.1) E β ν₀)⁻¹ with hG₀def
  set Q := analyticQ G₀ β with hQdef
  set P' : (Site l → ℂ) → Matrix (Site l) (Site l) ℂ :=
    fun ν => fieldPencil (respHam' H0 p'.1) E β' ν with hP'def
  set Dv : (Site l → ℂ) → Site l → ℂ :=
    fun ν x => ((p'.1 x - p.1 x : ℝ) : ℂ) - ((β' : ℂ) * ν x - (β : ℂ) * ν₀ x) with hDvdef
  -- scalar facts
  have hβ : 0 < β := mul_pos hγ (Real.exp_pos _)
  have hβ' : 0 < β' := mul_pos hγ (Real.exp_pos _)
  have hK0 : 0 < K := by linarith
  have hK2 : K ^ 2 ≤ K ^ 6 := pow_le_pow_right₀ hK (by norm_num)
  have hK3 : K ^ 3 ≤ K ^ 6 := pow_le_pow_right₀ hK (by norm_num)
  have hK4 : K ^ 4 ≤ K ^ 6 := pow_le_pow_right₀ hK (by norm_num)
  have hK1 : K ≤ K ^ 6 := le_self_pow₀ hK (by norm_num)
  have hK35 : K ^ 3 ≤ K ^ 5 := pow_le_pow_right₀ hK (by norm_num)
  have hK6 : 1 ≤ K ^ 6 := one_le_pow₀ hK
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hs
  have hA : 1000 ≤ 1000 * C₀ * K ^ 6 := by nlinarith
  have hρs : ρ * K ^ 6 * C₀ ≤ 1 / 1000 := by nlinarith
  have hρ1 : ρ ≤ 1 / 1000 := by nlinarith
  have hδs : δ * K ^ 6 * C₀ ≤ ρ / 1000 := by nlinarith
  have hδ1 : δ ≤ ρ / 1000 := by nlinarith
  have hρK1 : ρ * K < 1 := by nlinarith
  have hββ : |β' - β| ≤ 2 * β * δ :=
    (bbr_remVar_sub hγ (hs.trans (by linarith))).trans (by gcongr)
  have hβ'K : β' ≤ 2 * K := by
    have := (abs_le.mp hββ).2
    nlinarith
  -- the resolvent at `ν₀` is symmetric
  have hsym : ∀ x z, G₀ z x = G₀ x z := fun x z =>
    root_resolvent_symm (bbr_herm hH _) (bbr_real hH _) hroot.1 x z
  -- the diagonal perturbation of the pencil
  have hshift : ∀ ν, P' ν = fieldPencil (respHam' H0 p.1) E β ν₀ + diagonal (Dv ν) := fun ν =>
    bbr_nk_pencil_shift H0 p.1 p'.1 E β β' ν₀ ν
  have hDv : ∀ ν, ‖diagonal (Dv ν)‖ ≤ 3 * K * δ + 2 * K * ‖ν - ν₀‖ := by
    intro ν
    rw [Matrix.linfty_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x => ?_
    have e : Dv ν x = ((p'.1 x - p.1 x : ℝ) : ℂ) -
        ((((β' - β : ℝ)) : ℂ) * ν₀ x + (β' : ℂ) * (ν x - ν₀ x)) := by
      simp only [hDvdef]
      push_cast
      ring
    rw [e]
    have h1 : ‖((p'.1 x - p.1 x : ℝ) : ℂ)‖ ≤ δ := by
      rw [Complex.norm_real]
      exact (norm_le_pi_norm (p'.1 - p.1) x).trans hZ
    have h2 : ‖(((β' - β : ℝ)) : ℂ) * ν₀ x‖ ≤ 2 * K * δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |β' - β| * ‖ν₀ x‖ ≤ 2 * β * δ * ‖ν₀ x‖ := by gcongr
        _ = 2 * δ * (β * ‖ν₀ x‖) := by ring
        _ ≤ 2 * δ * K := by gcongr; exact hβν x
        _ = _ := by ring
    have h3 : ‖(β' : ℂ) * (ν x - ν₀ x)‖ ≤ 2 * K * ‖ν - ν₀‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ']
      exact mul_le_mul hβ'K (norm_le_pi_norm (ν - ν₀) x) (norm_nonneg _) (by positivity)
    calc _ ≤ ‖((p'.1 x - p.1 x : ℝ) : ℂ)‖ +
          (‖(((β' - β : ℝ)) : ℂ) * ν₀ x‖ + ‖(β' : ℂ) * (ν x - ν₀ x)‖) :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ ≤ δ + (2 * K * δ + 2 * K * ‖ν - ν₀‖) := add_le_add h1 (add_le_add h2 h3)
      _ ≤ _ := by nlinarith
  -- on the `ρ`-ball: positive imaginary parts, invertible pencil, resolvent bounds
  have him : ∀ ν : Site l → ℂ, ‖ν - ν₀‖ ≤ ρ → ∀ x, 0 < (ν x).im := by
    intro ν hν x
    have h1 : |(ν x).im - (ν₀ x).im| ≤ ρ := by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm (ν - ν₀) x).trans hν)
    have h2 : ρ < K⁻¹ := by
      calc ρ = ρ * K * K⁻¹ := by field_simp
        _ < 1 * K⁻¹ := by gcongr
        _ = K⁻¹ := one_mul _
    linarith [(abs_le.mp h1).1, hyK x]
  have hdet : ∀ ν, ‖ν - ν₀‖ ≤ ρ → IsUnit (P' ν).det := fun ν hν =>
    isUnit_iff_ne_zero.mpr (root_det_ne_zero (bbr_herm hH p'.1) hβ' (him ν hν))
  have hDρ : ∀ ν, ‖ν - ν₀‖ ≤ ρ → ‖diagonal (Dv ν)‖ ≤ 5 * K * ρ := fun ν hν =>
    (hDv ν).trans (by nlinarith)
  have hpert : ∀ ν, ‖ν - ν₀‖ ≤ ρ →
      ‖(P' ν)⁻¹‖ ≤ 2 * K ∧ ‖(P' ν)⁻¹ - G₀‖ ≤ 2 * K ^ 2 * ‖diagonal (Dv ν)‖ := by
    intro ν hν
    have hd := hdet ν hν
    rw [hshift ν] at hd ⊢
    refine bbr_nk_perturb hroot.1 hd hGK ?_
    have := hDρ ν hν
    calc K * ‖diagonal (Dv ν)‖ ≤ K * (5 * K * ρ) := by gcongr
      _ = 5 * (ρ * K ^ 2) := by ring
      _ ≤ 5 * (ρ * K ^ 6 * C₀) := by
        have h1 := mul_le_mul_of_nonneg_left hK2 hρ.le
        have h2 : 0 ≤ ρ * K ^ 6 := by positivity
        nlinarith
      _ ≤ 1 / 2 := by linarith
  have hGd : ∀ ν, ‖ν - ν₀‖ ≤ ρ → ‖(P' ν)⁻¹ - G₀‖ ≤ 10 * K ^ 3 * ρ := fun ν hν => by
    calc _ ≤ 2 * K ^ 2 * ‖diagonal (Dv ν)‖ := (hpert ν hν).2
      _ ≤ 2 * K ^ 2 * (5 * K * ρ) := by gcongr; exact hDρ ν hν
      _ = _ := by ring
  have hC0 : 0 < C₀ := by linarith
  -- the Newton map
  set F : (Site l → ℂ) → Site l → ℂ := fun ν => ν - fun x => (P' ν)⁻¹ x x with hFdef
  set T : (Site l → ℂ) → Site l → ℂ := fun ν => ν - M *ᵥ F ν with hTdef
  have hMQ : M * Q = M - 1 := by
    have h := mul_eq_one_comm.mp hM
    rw [Matrix.mul_sub, Matrix.mul_one] at h
    rw [← h]
    abel
  have hTdiff : ∀ ν μ, T ν - T μ =
      M *ᵥ (((fun x => (P' ν)⁻¹ x x) - fun x => (P' μ)⁻¹ x x) - Q *ᵥ (ν - μ)) := by
    intro ν μ
    simp only [hTdef, hFdef, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hMQ, Matrix.sub_mulVec,
      Matrix.one_mulVec]
    abel
  have hw : ∀ ν μ, ‖ν - ν₀‖ ≤ ρ → ‖μ - ν₀‖ ≤ ρ →
      ‖((fun x => (P' ν)⁻¹ x x) - fun x => (P' μ)⁻¹ x x) - Q *ᵥ (ν - μ)‖ ≤
        54 * K ^ 5 * ρ * ‖ν - μ‖ := by
    intro ν μ hν hμ
    set u := ν - μ with hu
    set A' := diagonal (fun z => (β' : ℂ) * u z) with hA'
    set A := diagonal (fun z => (β : ℂ) * u z) with hAdef
    have hsub : P' μ - P' ν = A' := bbr_nk_pencil_sub (respHam' H0 p'.1) E β' ν μ
    have hres : (P' ν)⁻¹ - (P' μ)⁻¹ = (P' ν)⁻¹ * A' * (P' μ)⁻¹ := by
      rw [bbr_inv_sub (hdet ν hν) (hdet μ hμ), hsub]
    have hQu : ∀ x, (Q *ᵥ u) x = (G₀ * A * G₀) x x := fun x => by
      rw [Matrix.mul_apply]
      simp only [hQdef, hAdef, mulVec, dotProduct, analyticQ, of_apply, mul_diagonal]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hsym x z]
      ring
    have hdec : (P' ν)⁻¹ * A' * (P' μ)⁻¹ - G₀ * A * G₀ =
        ((P' ν)⁻¹ - G₀) * A' * (P' μ)⁻¹ + G₀ * (A' - A) * (P' μ)⁻¹ +
          G₀ * A * ((P' μ)⁻¹ - G₀) := by
      noncomm_ring
    have hAA : A' - A = diagonal (fun z => ((β' - β : ℝ) : ℂ) * u z) := by
      rw [hA', hAdef, diagonal_sub]
      congr 1
      funext z
      push_cast
      ring
    have hu0 : 0 ≤ ‖u‖ := norm_nonneg _
    have nA' : ‖A'‖ ≤ 2 * K * ‖u‖ :=
      (bbr_nk_diag_smul β' u).trans (by rw [abs_of_pos hβ']; gcongr)
    have nAA : ‖A' - A‖ ≤ 2 * K * δ * ‖u‖ := by
      rw [hAA]
      refine (bbr_nk_diag_smul _ u).trans ?_
      calc |β' - β| * ‖u‖ ≤ 2 * β * δ * ‖u‖ := by gcongr
        _ ≤ 2 * K * δ * ‖u‖ := by gcongr
    have nA : ‖A‖ ≤ K * ‖u‖ := (bbr_nk_diag_smul β u).trans (by rw [abs_of_pos hβ]; gcongr)
    have hGμ := (hpert μ hμ).1
    have hdν := hGd ν hν
    have hdμ := hGd μ hμ
    have e1 : ‖((P' ν)⁻¹ - G₀) * A' * (P' μ)⁻¹‖ ≤ (10 * K ^ 3 * ρ) * (2 * K * ‖u‖) * (2 * K) :=
      (bbr_nk_norm_mul3 _ _ _).trans (by gcongr)
    have e2 : ‖G₀ * (A' - A) * (P' μ)⁻¹‖ ≤ K * (2 * K * δ * ‖u‖) * (2 * K) :=
      (bbr_nk_norm_mul3 _ _ _).trans (by gcongr)
    have e3 : ‖G₀ * A * ((P' μ)⁻¹ - G₀)‖ ≤ K * (K * ‖u‖) * (10 * K ^ 3 * ρ) :=
      (bbr_nk_norm_mul3 _ _ _).trans (by gcongr)
    have hX : ‖(P' ν)⁻¹ * A' * (P' μ)⁻¹ - G₀ * A * G₀‖ ≤ 54 * K ^ 5 * ρ * ‖u‖ := by
      rw [hdec]
      refine (norm_add₃_le).trans ?_
      have h1 : K ^ 3 * δ ≤ K ^ 5 * ρ := mul_le_mul hK35 (by linarith) hδ0 (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 hu0
      nlinarith [e1, e2, e3]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x => ?_
    have hx : (((fun x => (P' ν)⁻¹ x x) - fun x => (P' μ)⁻¹ x x) - Q *ᵥ u) x =
        ((P' ν)⁻¹ * A' * (P' μ)⁻¹ - G₀ * A * G₀) x x := by
      rw [Pi.sub_apply, Pi.sub_apply, hQu x, Matrix.sub_apply, ← hres, Matrix.sub_apply]
    rw [hx]
    exact (bbr_nk_entry_le _ x x).trans hX
  have hcontr : ∀ ν μ, ‖ν - ν₀‖ ≤ ρ → ‖μ - ν₀‖ ≤ ρ → ‖T ν - T μ‖ ≤ 1 / 2 * ‖ν - μ‖ := by
    intro ν μ hν hμ
    rw [hTdiff]
    have hn := norm_nonneg (ν - μ)
    calc _ ≤ C₀ * K * (54 * K ^ 5 * ρ * ‖ν - μ‖) := (hMg _).trans (by gcongr; exact hw ν μ hν hμ)
      _ = 54 * (ρ * K ^ 6 * C₀) * ‖ν - μ‖ := by ring
      _ ≤ 54 * (1 / 1000) * ‖ν - μ‖ := by gcongr
      _ ≤ _ := by nlinarith
  have hν₀ : ‖ν₀ - ν₀‖ ≤ ρ := by rw [sub_self, norm_zero]; exact hρ.le
  have hT0 : ‖T ν₀ - ν₀‖ ≤ ρ / 4 := by
    have e : T ν₀ - ν₀ = -(M *ᵥ F ν₀) := by
      simp only [hTdef]
      abel
    have hν₀G : ∀ x, ν₀ x = G₀ x x := hroot.2.1
    have hF : ‖F ν₀‖ ≤ 6 * K ^ 3 * δ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x => ?_
      have hx : F ν₀ x = -(((P' ν₀)⁻¹ - G₀) x x) := by
        simp only [hFdef, Pi.sub_apply, Matrix.sub_apply]
        rw [hν₀G x]
        ring
      rw [hx, norm_neg]
      have hD0 : ‖diagonal (Dv ν₀)‖ ≤ 3 * K * δ := by
        have h := hDv ν₀
        rw [sub_self, norm_zero, mul_zero, add_zero] at h
        exact h
      calc _ ≤ ‖(P' ν₀)⁻¹ - G₀‖ := bbr_nk_entry_le _ x x
        _ ≤ 2 * K ^ 2 * ‖diagonal (Dv ν₀)‖ := (hpert ν₀ hν₀).2
        _ ≤ 2 * K ^ 2 * (3 * K * δ) := mul_le_mul_of_nonneg_left hD0 (by positivity)
        _ = _ := by ring
    rw [e, norm_neg]
    calc _ ≤ C₀ * K * (6 * K ^ 3 * δ) := (hMg _).trans (by gcongr)
      _ = 6 * (δ * K ^ 4 * C₀) := by ring
      _ ≤ 6 * (δ * K ^ 6 * C₀) := by
        gcongr
      _ ≤ ρ / 4 := by linarith
  -- the fixed point in the `ρ/2`-ball
  have hball : ∀ ν, ν ∈ Metric.closedBall ν₀ (ρ / 2) → ‖ν - ν₀‖ ≤ ρ := fun ν hν => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hν
    linarith
  have hsf : Set.MapsTo T (Metric.closedBall ν₀ (ρ / 2)) (Metric.closedBall ν₀ (ρ / 2)) := by
    intro ν hν
    have h1 := hcontr ν ν₀ (hball ν hν) hν₀
    rw [Metric.mem_closedBall, dist_eq_norm] at hν ⊢
    calc ‖T ν - ν₀‖ = ‖(T ν - T ν₀) + (T ν₀ - ν₀)‖ := by congr 1; abel
      _ ≤ ‖T ν - T ν₀‖ + ‖T ν₀ - ν₀‖ := norm_add_le _ _
      _ ≤ 1 / 2 * (ρ / 2) + ρ / 4 := add_le_add (h1.trans (by gcongr)) hT0
      _ = ρ / 2 := by ring
  have hcw : ContractingWith (1 / 2 : NNReal) (hsf.restrict T _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, Set.MapsTo.val_restrict_apply,
      Set.MapsTo.val_restrict_apply, dist_eq_norm, dist_eq_norm]
    push_cast
    exact hcontr a b (hball a a.property) (hball b b.property)
  obtain ⟨ν, hνs, hfix, -⟩ := hcw.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hsf
    (Metric.mem_closedBall_self (by positivity : (0 : ℝ) ≤ ρ / 2)) (edist_ne_top _ _)
  have hfix' : T ν = ν := hfix
  have hνρ : ‖ν - ν₀‖ ≤ ρ := hball ν hνs
  -- fixed points of `T` in the `ρ`-ball are the positive roots there
  have hroot' : ∀ μ, ‖μ - ν₀‖ ≤ ρ → (IsPositiveRoot (respHam' H0 p'.1) E β' μ ↔ T μ = μ) := by
    intro μ hμ
    constructor
    · intro hr
      have hF0 : F μ = 0 := by
        funext x
        simp only [hFdef, Pi.sub_apply, Pi.zero_apply]
        rw [sub_eq_zero]
        exact hr.2.1 x
      simp only [hTdef, hF0, Matrix.mulVec_zero, sub_zero]
    · intro hT
      have h1 : M *ᵥ F μ = 0 := by
        have e : M *ᵥ F μ = μ - (μ - M *ᵥ F μ) := by abel
        rw [e]
        exact sub_eq_zero.mpr hT.symm
      have hF0 : F μ = 0 := by
        calc F μ = ((1 - Q) * M) *ᵥ F μ := by rw [hM, Matrix.one_mulVec]
          _ = 0 := by rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
      refine ⟨hdet μ hμ, fun x => ?_, him μ hμ⟩
      have := congrFun hF0 x
      simp only [hFdef, Pi.sub_apply, Pi.zero_apply] at this
      exact sub_eq_zero.mp this
  have hrootν : IsPositiveRoot (respHam' H0 p'.1) E β' ν := (hroot' ν hνρ).mpr hfix'
  have hin : ∀ x, ‖ν x - ν₀ x‖ ≤ ρ / 2 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hνs
    exact fun x => (norm_le_pi_norm (ν - ν₀) x).trans hνs
  have hinρ : ∀ x, ‖ν x - ν₀ x‖ ≤ ρ := fun x => (hin x).trans (by linarith)
  have huniq : ∃! μ : Site l → ℂ,
      IsPositiveRoot (respHam' H0 p'.1) E (remVar γ p'.2) μ ∧ ∀ x, ‖μ x - ν₀ x‖ ≤ ρ := by
    refine ⟨ν, ⟨hrootν, hinρ⟩, fun μ hμ => ?_⟩
    have hμρ : ‖μ - ν₀‖ ≤ ρ := (pi_norm_le_iff_of_nonneg hρ.le).mpr hμ.2
    have hTμ := (hroot' μ hμρ).mp hμ.1
    have h := hcontr μ ν hμρ hνρ
    rw [hTμ, hfix'] at h
    have h0 : ‖μ - ν‖ = 0 := by nlinarith [norm_nonneg (μ - ν)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  exact ⟨ν, bbr_nk_contStep_eq huniq ⟨hrootν, hinρ⟩, hin⟩

/-- The Newton–Kantorovich step with an inverse cap, with radius `ρ ≤ (1000C₀V¹⁸)⁻¹` and state
step `≤ (1000C₀V¹⁸)⁻¹ρ`. -/
private theorem bbr_nk_step {H0 : Matrix (Site l) (Site l) ℂ} {C₀ E γ V ρ : ℝ}
    {p p' : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (hH : RealSym H0) (hC₀ : 1 ≤ C₀) (hγ : 0 < γ) (hV : (l : ℝ) ^ 2 ≤ V)
    (hβV : (remVar γ p.2)⁻¹ ≤ V)
    (hroot : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀)
    (hinv : InvBound ⟨1 / γ, remVar γ p.2,
      (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν₀)⁻¹, ν₀⟩ C₀)
    (hcap : FieldCap ⟨1 / γ, remVar γ p.2,
      (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν₀)⁻¹, ν₀⟩ V)
    (hρ : 0 < ρ) (hρV : ρ * (1000 * C₀ * V ^ 18) ≤ 1)
    (hδV : (‖p'.1 - p.1‖ + |p'.2 - p.2|) * (1000 * C₀ * V ^ 18) ≤ ρ) :
    ∃ ν, baseStep H0 E γ ρ p' ν₀ = some ν ∧ ∀ x, ‖ν x - ν₀ x‖ ≤ ρ / 2 := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := le_trans (by nlinarith) hV
  have hV0 : 0 < V := by linarith
  have hC0 : 0 < C₀ := by linarith
  have hcard : (Fintype.card (Site l) : ℝ) ≤ V := by
    rw [bbr_card]
    exact hV
  have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have hy : ∀ x, 0 < (ν₀ x).im := hroot.2.2
  have hcap' : ∀ x, ‖ν₀ x‖ + 1 / (ν₀ x).im ≤ V := fun x => hcap x
  have hyV : ∀ x, (ν₀ x).im⁻¹ ≤ V := fun x => by
    have := hcap' x
    rw [one_div] at this
    linarith [norm_nonneg (ν₀ x)]
  have hνV : ∀ x, ‖ν₀ x‖ ≤ V := fun x => by
    have := hcap' x
    have : 0 < 1 / (ν₀ x).im := one_div_pos.mpr (hy x)
    linarith
  have hVy : ∀ x, V⁻¹ ≤ (ν₀ x).im := fun x => by
    calc V⁻¹ ≤ ((ν₀ x).im⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr (hy x)) (hyV x)
      _ = _ := inv_inv _
  -- Ward bounds on the resolvent at `ν₀`
  have hGe : ∀ z x, ‖(fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν₀)⁻¹ z x‖ ≤ V ^ 2 := by
    intro z x
    have hw := bbr_nk_ward hH hβ hroot z x
    set g := ‖(fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν₀)⁻¹ z x‖
    have h1 : g ^ 2 ≤ V ^ 3 := by
      have e : g ^ 2 = (remVar γ p.2 * (ν₀ z).im * g ^ 2) * (remVar γ p.2)⁻¹ * (ν₀ z).im⁻¹ := by
        field_simp [hβ.ne', (hy z).ne']
      rw [e]
      have hb : 0 ≤ (remVar γ p.2)⁻¹ := inv_nonneg.mpr hβ.le
      have hc : 0 ≤ (ν₀ z).im⁻¹ := inv_nonneg.mpr (hy z).le
      calc _ ≤ (ν₀ x).im * (remVar γ p.2)⁻¹ * (ν₀ z).im⁻¹ := by gcongr
        _ ≤ V * V * V := by
          gcongr
          · exact (Complex.im_le_norm _).trans (hνV x)
          · exact hyV z
        _ = V ^ 3 := by ring
    have h2 : V ^ 3 ≤ (V ^ 2) ^ 2 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hV1 (by norm_num)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp (h1.trans h2)
  have hβV2 : remVar γ p.2 ≤ V ^ 2 := by
    obtain ⟨x⟩ : Nonempty (Site l) := inferInstance
    have hw := bbr_nk_ward hH hβ hroot x x
    rw [← hroot.2.1 x] at hw
    have h1 : remVar γ p.2 * ‖ν₀ x‖ ^ 2 ≤ 1 := by
      have h := hy x
      have : (remVar γ p.2 * ‖ν₀ x‖ ^ 2) * (ν₀ x).im ≤ 1 * (ν₀ x).im := by nlinarith
      exact le_of_mul_le_mul_right this h
    have h2 : 1 ≤ V * ‖ν₀ x‖ := by
      have h3 : V⁻¹ ≤ ‖ν₀ x‖ := (hVy x).trans (Complex.im_le_norm _)
      calc 1 = V * V⁻¹ := (mul_inv_cancel₀ hV0.ne').symm
        _ ≤ V * ‖ν₀ x‖ := by gcongr
    have h4 : 1 ≤ (V * ‖ν₀ x‖) ^ 2 := one_le_pow₀ h2
    nlinarith [mul_le_mul_of_nonneg_left h4 hβ.le, mul_le_mul_of_nonneg_left h1 (sq_nonneg V)]
  have hGK : ‖(fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν₀)⁻¹‖ ≤ V ^ 3 :=
    (bbr_nk_norm_le_of_entry (by positivity) hGe).trans
      (by calc (Fintype.card (Site l) : ℝ) * V ^ 2 ≤ V * V ^ 2 := by gcongr
            _ = V ^ 3 := by ring)
  -- the right inverse of `I − Q₀` from the inverse cap
  obtain ⟨M, hM, hMg⟩ := bbr_nk_inv_map (d := ⟨1 / γ, remVar γ p.2,
    (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν₀)⁻¹, ν₀⟩) (K := V)
    (show 0 < remVar γ p.2 / (1 / γ) by positivity) hy hinv hC0.le hcard hV1
  have hV3 : 1 ≤ V ^ 3 := one_le_pow₀ hV1
  have hVV3 : V ≤ V ^ 3 := le_self_pow₀ hV1 (by norm_num)
  have h18 : (V ^ 3) ^ 6 = V ^ 18 := by rw [← pow_mul]
  refine bbr_nk_core (K := V ^ 3) (δ := ‖p'.1 - p.1‖ + |p'.2 - p.2|) (M := M) hH hC₀ hV3 hγ hroot
    (hβV2.trans (pow_le_pow_right₀ hV1 (by norm_num))) (fun x => ?_) (fun x => ?_) hGK hM
    (fun g => (hMg g).trans (by gcongr)) hρ (by rw [h18]; exact hρV) (by rw [h18]; exact hδV)
    (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  · calc remVar γ p.2 * ‖ν₀ x‖ ≤ V ^ 2 * V :=
          mul_le_mul hβV2 (hνV x) (norm_nonneg _) (by positivity)
      _ = V ^ 3 := by ring
  · exact (inv_anti₀ hV0 hVV3).trans (hVy x)

end NewtonKantorovich

section L2

open scoped Matrix.Norms.L2Operator ContDiff

local notation "l2n " v:max => ‖(WithLp.toLp 2 v : EuclideanSpace ℂ _)‖

attribute [local instance 2000] rootBranch_matModule

private theorem bbr_l2_sq (v : Site l → ℂ) : (l2n v) ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]

private theorem bbr_mulVec_le (A : Matrix (Site l) (Site l) ℂ) (v : Site l → ℂ) :
    l2n (A *ᵥ v) ≤ ‖A‖ * l2n v := by
  simpa using Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)

private theorem bbr_opNormLe_of_norm {A : Matrix (Site l) (Site l) ℂ} {c : ℝ}
    (h : ‖A‖ ≤ c) : OpNormLe A c := by
  intro v
  have h1 : l2n (A *ᵥ v) ≤ c * l2n v :=
    (bbr_mulVec_le A v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [← bbr_l2_sq, ← bbr_l2_sq]
  calc (l2n (A *ᵥ v)) ^ 2 ≤ (c * l2n v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = c ^ 2 * (l2n v) ^ 2 := by ring

private theorem bbr_norm_of_opNormLe {A : Matrix (Site l) (Site l) ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : OpNormLe A c) : ‖A‖ ≤ c := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  have h1 := h x.ofLp
  have e1 : Matrix.toEuclideanCLM (n := Site l) (𝕜 := ℂ) A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := by
    rw [← Matrix.toEuclideanCLM_toLp]
  have e2 : (WithLp.toLp 2 x.ofLp : EuclideanSpace ℂ (Site l)) = x := rfl
  rw [← bbr_l2_sq, ← bbr_l2_sq, e2] at h1
  rw [e1]
  have h2 : (l2n (A *ᵥ x.ofLp)) ^ 2 ≤ (c * ‖x‖) ^ 2 := by rw [mul_pow]; exact h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)) two_ne_zero).mp h2

private theorem bbr_col_sq (A : Matrix (Site l) (Site l) ℂ) (x : Site l) :
    ∑ z, ‖A z x‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  have h := bbr_mulVec_le A (Pi.single x 1)
  have h1 : l2n (Pi.single x (1 : ℂ)) = 1 := by simp
  rw [h1, mul_one] at h
  have e : A *ᵥ Pi.single x 1 = fun z => A z x := by
    funext z
    simp [mulVec_single]
  rw [e] at h
  rw [← bbr_l2_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

private theorem bbr_row_sq (A : Matrix (Site l) (Site l) ℂ) (x : Site l) :
    ∑ z, ‖A x z‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  have h := bbr_col_sq Aᴴ x
  rw [Matrix.l2_opNorm_conjTranspose] at h
  simpa [conjTranspose_apply] using h

private theorem bbr_entry_le (A : Matrix (Site l) (Site l) ℂ) (x z : Site l) :
    ‖A x z‖ ≤ ‖A‖ := by
  have h1 : ‖A x z‖ ^ 2 ≤ ∑ z', ‖A x z'‖ ^ 2 :=
    Finset.single_le_sum (f := fun z' => ‖A x z'‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ z)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    (h1.trans (bbr_row_sq A x))

/-- If `K G = 1` and `a ‖v‖ ≤ ‖K v‖` for all `v`, then `‖G‖ ≤ 1/a`. -/
private theorem bbr_inv_norm {K G : Matrix (Site l) (Site l) ℂ} {a : ℝ} (ha : 0 < a)
    (hKG : K * G = 1) (hlow : ∀ v, a * l2n v ≤ l2n (K *ᵥ v)) : ‖G‖ ≤ 1 / a := by
  refine bbr_norm_of_opNormLe (by positivity) fun v => ?_
  have h1 := hlow (G *ᵥ v)
  rw [mulVec_mulVec, hKG, one_mulVec] at h1
  have h2 : l2n (G *ᵥ v) ≤ 1 / a * l2n v := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ ha]
    linarith
  rw [← bbr_l2_sq, ← bbr_l2_sq]
  calc (l2n (G *ᵥ v)) ^ 2 ≤ (1 / a * l2n v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ = (1 / a) ^ 2 * (l2n v) ^ 2 := by ring

/-- A lower bound `a ‖v‖ ≤ ‖M v‖` with `a > 0` makes `M` invertible. -/
private theorem bbr_det_of_low {M : Matrix (Site l) (Site l) ℂ} {a : ℝ} (ha : 0 < a)
    (hlow : ∀ v, a * l2n v ≤ l2n (M *ᵥ v)) : IsUnit M.det := by
  refine isUnit_iff_ne_zero.mpr fun h0 => ?_
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h1 := hlow v
  rw [hv] at h1
  have h2 : l2n v = 0 := by
    have : a * l2n v ≤ 0 := by simpa using h1
    have hn := norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))
    nlinarith
  apply hv0
  have := (norm_eq_zero.mp h2)
  simpa using congrArg WithLp.ofLp this

/-- Schur test: row and column sums of absolute values at most `a` give `‖M‖ ≤ a`. -/
private theorem bbr_schur (M : Matrix (Site l) (Site l) ℂ) {a : ℝ}
    (hr : ∀ x, ∑ z, ‖M x z‖ ≤ a) (hc : ∀ z, ∑ x, ‖M x z‖ ≤ a) : ‖M‖ ≤ a := by
  have ha : 0 ≤ a := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hr 0)
  refine bbr_norm_of_opNormLe ha fun v => ?_
  have hx : ∀ x, ‖(M *ᵥ v) x‖ ^ 2 ≤ a * ∑ z, ‖M x z‖ * ‖v z‖ ^ 2 := fun x => by
    have h1 : ‖(M *ᵥ v) x‖ ≤ ∑ z, ‖M x z‖ * ‖v z‖ := by
      simp only [mulVec, dotProduct]
      refine (norm_sum_le _ _).trans_eq ?_
      exact Finset.sum_congr rfl fun z _ => norm_mul _ _
    have h2 : (∑ z, ‖M x z‖ * ‖v z‖) ^ 2 ≤
        (∑ z, ‖M x z‖) * ∑ z, ‖M x z‖ * ‖v z‖ ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z => Real.sqrt ‖M x z‖)
        (fun z => Real.sqrt ‖M x z‖ * ‖v z‖)
      have e1 : ∀ z, Real.sqrt ‖M x z‖ * (Real.sqrt ‖M x z‖ * ‖v z‖) = ‖M x z‖ * ‖v z‖ :=
        fun z => by rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
      have e2 : ∀ z, Real.sqrt ‖M x z‖ ^ 2 = ‖M x z‖ := fun z => Real.sq_sqrt (norm_nonneg _)
      have e3 : ∀ z, (Real.sqrt ‖M x z‖ * ‖v z‖) ^ 2 = ‖M x z‖ * ‖v z‖ ^ 2 := fun z => by
        rw [mul_pow, e2]
      simp only [e1, e2, e3] at this
      exact this
    have h3 : 0 ≤ ∑ z, ‖M x z‖ * ‖v z‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)
    calc ‖(M *ᵥ v) x‖ ^ 2 ≤ (∑ z, ‖M x z‖ * ‖v z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ z, ‖M x z‖) * ∑ z, ‖M x z‖ * ‖v z‖ ^ 2 := h2
      _ ≤ a * ∑ z, ‖M x z‖ * ‖v z‖ ^ 2 := mul_le_mul_of_nonneg_right (hr x) h3
  calc ∑ x, ‖(M *ᵥ v) x‖ ^ 2 ≤ ∑ x, a * ∑ z, ‖M x z‖ * ‖v z‖ ^ 2 :=
        Finset.sum_le_sum fun x _ => hx x
    _ = a * ∑ z, (∑ x, ‖M x z‖) * ‖v z‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ a * ∑ z, a * ‖v z‖ ^ 2 := by
        gcongr with z
        exact hc z
    _ = a ^ 2 * ∑ x, ‖v x‖ ^ 2 := by rw [← Finset.mul_sum]; ring

/-- The entrywise product obeys `‖A ∘ B‖ ≤ ‖A‖ ‖B‖`. -/
private theorem bbr_hadamard (A B : Matrix (Site l) (Site l) ℂ) :
    ‖Matrix.of fun x z => A x z * B x z‖ ≤ ‖A‖ * ‖B‖ := by
  have key : ∀ (f g : Site l → ℂ), ∑ z, ‖f z‖ ^ 2 ≤ ‖A‖ ^ 2 → ∑ z, ‖g z‖ ^ 2 ≤ ‖B‖ ^ 2 →
      ∑ z, ‖f z * g z‖ ≤ ‖A‖ * ‖B‖ := fun f g hf hg => by
    have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun z => ‖f z‖) (fun z => ‖g z‖)
    simp only [← norm_mul] at this
    refine this.trans ?_
    gcongr
    · exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hf⟩
    · exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hg⟩
  refine bbr_schur _ (fun x => ?_) (fun z => ?_)
  · simpa using key (fun z => A x z) (fun z => B x z) (bbr_row_sq A x)
      (bbr_row_sq B x)
  · simpa using key (fun x => A x z) (fun x => B x z) (bbr_col_sq A z)
      (bbr_col_sq B z)

/-- `‖Q(G', b') − Q(G, b)‖ ≤ |b'| ‖G' − G‖ (‖G'‖ + ‖G‖) + |b' − b| ‖G‖²`. -/
private theorem bbr_Q_sub (G G' : Matrix (Site l) (Site l) ℂ) (b b' : ℝ) :
    ‖analyticQ G' b' - analyticQ G b‖ ≤
      |b'| * (‖G' - G‖ * (‖G'‖ + ‖G‖)) + |b' - b| * (‖G‖ * ‖G‖) := by
  have e : analyticQ G' b' - analyticQ G b =
      (b' : ℂ) • (Matrix.of fun x z => (G' - G) x z * (G' + G) x z) +
        ((b' - b : ℝ) : ℂ) • (Matrix.of fun x z => G x z * G x z) := by
    ext x z
    simp only [analyticQ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul]
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact (bbr_hadamard _ _).trans (by gcongr; exact norm_add_le _ _)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact bbr_hadamard _ _

/-- `η ‖v‖ ≤ ‖(H − E − b[w]) v‖` when `η ≤ b Im w` coordinatewise and `H` is Hermitian. -/
private theorem bbr_pencil_low {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    {E b η : ℝ} {w : Site l → ℂ} (hη : ∀ z, η ≤ b * (w z).im) (v : Site l → ℂ) :
    η * l2n v ≤ l2n (fieldPencil H E b w *ᵥ v) := by
  set K := fieldPencil H E b w with hK
  have hHv : (star v ⬝ᵥ H *ᵥ v).im = 0 := Matrix.IsHermitian.im_star_dotProduct_mulVec_self hH v
  have hdv : (star v ⬝ᵥ (diagonal (fun z => (E : ℂ) + (b : ℂ) * w z) *ᵥ v)).im =
      ∑ i, b * (w i).im * ‖v i‖ ^ 2 := by
    simp only [dotProduct, mulVec_diagonal, Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.mul_im, Complex.mul_re, Complex.normSq_apply]
    ring
  have him : (star v ⬝ᵥ K *ᵥ v).im = -∑ i, b * (w i).im * ‖v i‖ ^ 2 := by
    rw [hK, root_pencil_eq, sub_mulVec, dotProduct_sub, Complex.sub_im, hHv, hdv, zero_sub]
  have hinner : ‖star v ⬝ᵥ K *ᵥ v‖ ≤ l2n v * l2n (K *ᵥ v) := by
    have := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))
      (WithLp.toLp 2 (K *ᵥ v))
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
    exact this
  have hsum : η * (l2n v) ^ 2 ≤ ∑ i, b * (w i).im * ‖v i‖ ^ 2 := by
    rw [bbr_l2_sq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hη i) (sq_nonneg _)
  have h2 : η * (l2n v) ^ 2 ≤ l2n v * l2n (K *ᵥ v) := by
    refine hsum.trans ?_
    have := Complex.abs_im_le_norm (star v ⬝ᵥ K *ᵥ v)
    rw [him, abs_neg] at this
    exact (le_abs_self _).trans (this.trans hinner)
  rcases (norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  · have : l2n v * (η * l2n v) ≤ l2n v * l2n (K *ᵥ v) := by nlinarith
    exact le_of_mul_le_mul_left this h0

/-- The resolvent bound `‖(H − E − b[w])⁻¹‖ ≤ 1/η` when `0 < η ≤ b Im w`. -/
private theorem bbr_resolvent_le {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    {E b η : ℝ} {w : Site l → ℂ} (hη0 : 0 < η) (hη : ∀ z, η ≤ b * (w z).im)
    (hdet : IsUnit (fieldPencil H E b w).det) : ‖(fieldPencil H E b w)⁻¹‖ ≤ 1 / η :=
  bbr_inv_norm hη0 (mul_nonsing_inv _ hdet) (bbr_pencil_low hH hη)

omit [NeZero l] in
private theorem bbr_pencil_sub {H0 : Matrix (Site l) (Site l) ℂ} (Y Y' : Site l → ℝ)
    (E b b' : ℝ) (w w' : Site l → ℂ) :
    fieldPencil (respHam' H0 Y) E b w - fieldPencil (respHam' H0 Y') E b' w' =
      diagonal (fun z => ((Y z - Y' z : ℝ) : ℂ) - ((b : ℂ) * w z - (b' : ℂ) * w' z)) := by
  ext x z
  by_cases h : x = z
  · subst h
    simp [fieldPencil, respHam']
    ring
  · simp [fieldPencil, respHam', diagonal_apply_ne _ h, one_apply_ne h]

private theorem bbr_pencil_sub_norm {H0 : Matrix (Site l) (Site l) ℂ} (Y Y' : Site l → ℝ)
    (E b b' : ℝ) (w w' : Site l → ℂ)
    {c : ℝ} (h : ∀ z, |Y z - Y' z| + ‖(b : ℂ) * w z - (b' : ℂ) * w' z‖ ≤ c) :
    ‖fieldPencil (respHam' H0 Y) E b w - fieldPencil (respHam' H0 Y') E b' w'‖ ≤ c := by
  have hc : 0 ≤ c := (add_nonneg (abs_nonneg _) (norm_nonneg _)).trans (h 0)
  rw [bbr_pencil_sub, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hc).mpr fun z => ?_
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact h z

omit [NeZero l] in
private theorem bbr_smul_sub (b b' : ℝ) (a a' : ℂ) :
    ‖(b : ℂ) * a - (b' : ℂ) * a'‖ ≤ |b| * ‖a - a'‖ + |b - b'| * ‖a'‖ := by
  have e : (b : ℂ) * a - (b' : ℂ) * a' = (b : ℂ) * (a - a') + ((b - b' : ℝ) : ℂ) * a' := by
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]

/-- The diagonal of a matrix has sup norm at most its operator norm. -/
private theorem bbr_diag_le (M : Matrix (Site l) (Site l) ℂ) :
    ‖fun x => M x x‖ ≤ ‖M‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun x => bbr_entry_le M x x

/-- For symmetric `G`, `(β G∘G) v = diag (β G diag(v) G)`. -/
private theorem bbr_Q_mulVec {G : Matrix (Site l) (Site l) ℂ}
    (hsym : ∀ x z, G z x = G x z) (b : ℝ) (v : Site l → ℂ) :
    analyticQ G b *ᵥ v = fun x => ((b : ℂ) • (G * diagonal v * G)) x x := by
  funext x
  rw [Matrix.smul_apply, Matrix.mul_apply]
  simp only [mulVec, dotProduct, analyticQ, Matrix.of_apply, smul_eq_mul, Matrix.mul_diagonal,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hsym z x]
  ring

/-- The sup norm is at most the Euclidean norm, which is at most `√(number of sites)` times the
sup norm. -/
private theorem bbr_sup_l2 (v : Site l → ℂ) : ‖v‖ ≤ l2n v := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun x => ?_
  have h1 : ‖v x‖ ^ 2 ≤ (l2n v) ^ 2 := by
    rw [bbr_l2_sq]
    exact Finset.single_le_sum (f := fun z => ‖v z‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ x)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1

private theorem bbr_l2_sup {V : ℝ} (hV : (Fintype.card (Site l) : ℝ) ≤ V) (hV1 : 1 ≤ V)
    (v : Site l → ℂ) : l2n v ≤ V * ‖v‖ := by
  have h1 : (l2n v) ^ 2 ≤ (V * ‖v‖) ^ 2 := by
    rw [bbr_l2_sq]
    calc ∑ x, ‖v x‖ ^ 2 ≤ ∑ _x : Site l, ‖v‖ ^ 2 :=
          Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v x) 2
      _ = (Fintype.card (Site l) : ℝ) * ‖v‖ ^ 2 := by simp
      _ ≤ V * ‖v‖ ^ 2 := by gcongr
      _ ≤ V ^ 2 * ‖v‖ ^ 2 := by gcongr; nlinarith
      _ = (V * ‖v‖) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h1

/-! ### Operators along a branch -/

omit [NeZero l] in
private theorem bbr_incl_apply (k : Site l → ℝ) (z : Site l) :
    rootBranch_incl k z = (k z : ℂ) := rfl

private theorem bbr_incl_le (k : Site l → ℝ) : ‖rootBranch_incl k‖ ≤ ‖k‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun z => ?_
  rw [bbr_incl_apply, Complex.norm_real]
  exact norm_le_pi_norm k z

private theorem bbr_diag_norm : ‖(rootBranch_diag : Matrix (Site l) (Site l) ℂ →L[ℝ]
    (Site l → ℂ))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M => by
    rw [one_mul]; exact bbr_diag_le M

private theorem bbr_entry_norm (a b : Site l) : ‖rootBranch_entry a b‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M => by
    rw [one_mul]; exact bbr_entry_le M a b

private theorem bbr_dg_apply (v : Site l → ℂ) : rootBranch_dg v = diagonal v := rfl

private theorem bbr_dg_le (v : Site l → ℂ) : ‖rootBranch_dg v‖ ≤ ‖v‖ := by
  rw [bbr_dg_apply, Matrix.l2_opNorm_diagonal]

private theorem bbr_sandL_apply (A B : Matrix (Site l) (Site l) ℂ) (v : Site l → ℂ) :
    rootBranch_sandL A B v = fun x => (A * diagonal v * B) x x := rfl

private theorem bbr_sandL_le (A B : Matrix (Site l) (Site l) ℂ) :
    ‖rootBranch_sandL A B‖ ≤ ‖A‖ * ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [bbr_sandL_apply]
  refine (bbr_diag_le _).trans (((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans (le_of_eq ?_))
  rw [Matrix.l2_opNorm_diagonal]
  ring

private theorem bbr_S_apply {G : Matrix (Site l) (Site l) ℂ}
    (hsym : ∀ x z, G z x = G x z) (b : ℝ) (v : Site l → ℂ) :
    (1 - b • rootBranch_sandL G G) v = (1 - analyticQ G b) *ᵥ v := by
  rw [sub_mulVec, one_mulVec, bbr_Q_mulVec hsym]
  funext x
  simp [bbr_sandL_apply, Complex.real_smul]

private theorem bbr_unit {G : Matrix (Site l) (Site l) ℂ} (hsym : ∀ x z, G z x = G x z)
    (b : ℝ) (hdet : IsUnit (1 - analyticQ G b).det) :
    IsUnit (1 - b • rootBranch_sandL G G) ∧
      ∀ v, Ring.inverse (1 - b • rootBranch_sandL G G) v = (1 - analyticQ G b)⁻¹ *ᵥ v := by
  set T : (Site l → ℂ) →L[ℝ] (Site l → ℂ) := LinearMap.toContinuousLinearMap
    ((Matrix.mulVecLin (1 - analyticQ G b)⁻¹).restrictScalars ℝ)
  have hT : ∀ v, T v = (1 - analyticQ G b)⁻¹ *ᵥ v := fun v => rfl
  have h1 : (1 - b • rootBranch_sandL G G) * T = 1 := by
    ext1 v
    rw [mul_apply_eq_comp, bbr_S_apply hsym, hT, mulVec_mulVec,
      mul_nonsing_inv _ hdet, one_mulVec, one_apply_eq_self]
  have h2 : T * (1 - b • rootBranch_sandL G G) = 1 := by
    ext1 v
    rw [mul_apply_eq_comp, bbr_S_apply hsym, hT, mulVec_mulVec,
      nonsing_inv_mul _ hdet, one_mulVec, one_apply_eq_self]
  set u : ((Site l → ℂ) →L[ℝ] (Site l → ℂ))ˣ := ⟨_, T, h1, h2⟩
  refine ⟨⟨u, rfl⟩, fun v => ?_⟩
  have : Ring.inverse (1 - b • rootBranch_sandL G G) = T := by
    rw [show (1 - b • rootBranch_sandL G G) = (u : (Site l → ℂ) →L[ℝ] (Site l → ℂ)) from rfl,
      Ring.inverse_unit]
    rfl
  rw [this, hT]

private theorem bbr_l2_sub (a b : Site l → ℂ) : l2n a - l2n b ≤ l2n (a - b) := by
  rw [WithLp.toLp_sub]
  exact norm_sub_norm_le _ _

/-! ### The data along the continued root -/

/-- The resolvent `G = (H₀ + diag Z − E − β[ν])⁻¹` along a field `ν` at the state `q = (Z, s)`,
`β = γe^{−s}`. -/
def baseBranch_G (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (q : (Site l → ℝ) × ℝ) : Matrix (Site l) (Site l) ℂ :=
  (fieldPencil (respHam' H0 q.1) E (remVar γ q.2) (ν q))⁻¹

/-- The operator `S = diag (G diag(·) G)` along `ν`. -/
def baseBranch_S (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (q : (Site l → ℝ) × ℝ) :
    (Site l → ℂ) →L[ℝ] (Site l → ℂ) :=
  rootBranch_sandL (baseBranch_G H0 E γ ν q) (baseBranch_G H0 E γ ν q)

/-- The operator `R = (I − βS)⁻¹` along `ν`. -/
def baseBranch_R (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (q : (Site l → ℝ) × ℝ) :
    (Site l → ℂ) →L[ℝ] (Site l → ℂ) :=
  Ring.inverse (1 - remVar γ q.2 • baseBranch_S H0 E γ ν q)

/-- The source `u(k, σ) = k + σβν` of a state direction `(k, σ)`. -/
def baseBranch_u (γ : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (q : (Site l → ℝ) × ℝ) :
    (Site l → ℝ) × ℝ →L[ℝ] (Site l → ℂ) :=
  rootBranch_incl.comp (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ) +
    (ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ).smulRight (remVar γ q.2 • ν q)

/-- `X = R u`. -/
def baseBranch_X (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (q : (Site l → ℝ) × ℝ) :
    (Site l → ℝ) × ℝ →L[ℝ] (Site l → ℂ) :=
  (baseBranch_R H0 E γ ν q).comp (baseBranch_u γ ν q)

/-- The first derivative `−S X` of the root along the branch. -/
def baseBranch_L1 (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (q : (Site l → ℝ) × ℝ) :
    (Site l → ℝ) × ℝ →L[ℝ] (Site l → ℂ) :=
  -((baseBranch_S H0 E γ ν q).comp (baseBranch_X H0 E γ ν q))

/-- The first derivative `−G diag(X ·) G` of the resolvent along the branch. -/
def baseBranch_DG (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (q : (Site l → ℝ) × ℝ) :
    (Site l → ℝ) × ℝ →L[ℝ] Matrix (Site l) (Site l) ℂ :=
  -((ContinuousLinearMap.mulLeftRight ℝ (Matrix (Site l) (Site l) ℂ) (baseBranch_G H0 E γ ν q)
    (baseBranch_G H0 E γ ν q)).comp (rootBranch_dg.comp (baseBranch_X H0 E γ ν q)))

/-- The hypotheses of the base continuation branch at the state `p` and the root `ν₀`, with
`ρ ≤ (1000 C₀ V¹⁸)⁻¹`. -/
def baseBranch_Hyp (H0 : Matrix (Site l) (Site l) ℂ) (C₀ E γ V ρ : ℝ) (p : (Site l → ℝ) × ℝ)
    (ν₀ : Site l → ℂ) : Prop :=
  1 ≤ C₀ ∧ 0 < γ ∧ (l : ℝ) ^ 2 ≤ V ∧ (remVar γ p.2)⁻¹ ≤ V ∧
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀ ∧
    InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) C₀ ∧
    FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) V ∧ 0 < ρ ∧
    ρ * (1000 * C₀ * V ^ 18) ≤ 1 ∧ RealSym H0

/-- The open step ball `{q | (‖Z_q − Z_p‖ + |s_q − s_p|) · 1000C₀V¹⁸ < ρ}`. -/
def baseBranch_U (C₀ V ρ : ℝ) (p : (Site l → ℝ) × ℝ) : Set ((Site l → ℝ) × ℝ) :=
  {q | (‖q.1 - p.1‖ + |q.2 - p.2|) * (1000 * C₀ * V ^ 18) < ρ}

/-- The continued root of one base step from `ν₀`, `0` where the step fails. -/
def baseBranch_ν (H0 : Matrix (Site l) (Site l) ℂ) (E γ ρ : ℝ) (ν₀ : Site l → ℂ) :
    (Site l → ℝ) × ℝ → Site l → ℂ :=
  fun q => (baseStep H0 E γ ρ q ν₀).getD 0

private theorem bbr_hyp_real {H0 : Matrix (Site l) (Site l) ℂ} {C₀ E γ V ρ : ℝ}
    {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ} (h : baseBranch_Hyp H0 C₀ E γ V ρ p ν₀) :
    RealSym H0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hH⟩ := h
  exact hH

/-- Normalized facts at the centre of the step ball. -/
private theorem bbr_base {H0 : Matrix (Site l) (Site l) ℂ}
    {C₀ E γ V ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (h : baseBranch_Hyp H0 C₀ E γ V ρ p ν₀) :
    1 ≤ V ∧ (Fintype.card (Site l) : ℝ) ≤ V ∧ 0 < remVar γ p.2 ∧ remVar γ p.2 ≤ V ^ 2 ∧
      V⁻¹ ≤ remVar γ p.2 ∧ (∀ x, V⁻¹ ≤ (ν₀ x).im) ∧ ‖ν₀‖ ≤ V ∧
      ‖(fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν₀)⁻¹‖ ≤ V ^ 2 ∧
      IsUnit (1 - analyticQ (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν₀)⁻¹
        (remVar γ p.2)).det ∧
      ‖(1 - analyticQ (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν₀)⁻¹
        (remVar γ p.2))⁻¹‖ ≤ C₀ := by
  obtain ⟨hC₀, hγ, hV, hβV, hroot, hinv, hcap, hρ, hρN, hRS⟩ := h
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := le_trans (by nlinarith) hV
  have hV0 : 0 < V := by linarith
  have hcard : (Fintype.card (Site l) : ℝ) ≤ V := by
    rw [bbr_card]; exact hV
  set b := remVar γ p.2 with hb
  have hb0 : 0 < b := mul_pos hγ (Real.exp_pos _)
  have hy : ∀ x, 0 < (ν₀ x).im := hroot.2.2
  have hcap' : ∀ x, ‖ν₀ x‖ + 1 / (ν₀ x).im ≤ V := fun x => hcap x
  have hyV : ∀ x, V⁻¹ ≤ (ν₀ x).im := fun x => by
    have h1 := hcap' x
    have h2 : 1 / (ν₀ x).im ≤ V := by linarith [norm_nonneg (ν₀ x)]
    rw [one_div] at h2
    calc V⁻¹ ≤ ((ν₀ x).im⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr (hy x)) h2
      _ = _ := inv_inv _
  have hνV : ‖ν₀‖ ≤ V := (pi_norm_le_iff_of_nonneg hV0.le).mpr fun x => by
    have := hcap' x
    have : 0 < 1 / (ν₀ x).im := one_div_pos.mpr (hy x)
    linarith
  have hbV : V⁻¹ ≤ b := by
    calc V⁻¹ ≤ (b⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hb0) hβV
      _ = b := inv_inv b
  have hG : ‖(fieldPencil (respHam' H0 p.1) E b ν₀)⁻¹‖ ≤ V / b := by
    have := bbr_resolvent_le (bbr_herm hRS p.1) (E := E) (b := b) (η := b / V)
      (w := ν₀) (by positivity) (fun z => by
        calc b / V = b * V⁻¹ := div_eq_mul_inv b V
          _ ≤ b * (ν₀ z).im := by gcongr; exact hyV z) hroot.1
    rwa [one_div_div] at this
  have hbV2 : b ≤ V ^ 2 := by
    obtain ⟨x⟩ : Nonempty (Site l) := inferInstance
    have h1 : ‖ν₀ x‖ ≤ V / b := by
      rw [hroot.2.1 x]
      exact (bbr_entry_le _ x x).trans hG
    have h2 : V⁻¹ ≤ ‖ν₀ x‖ := (hyV x).trans (Complex.im_le_norm _)
    have h3 : V⁻¹ * b ≤ V := by
      have := h2.trans h1
      rwa [le_div_iff₀ hb0] at this
    have h4 : b ≤ V * V := by
      have := mul_le_mul_of_nonneg_left h3 hV0.le
      rwa [← mul_assoc, mul_inv_cancel₀ hV0.ne', one_mul] at this
    nlinarith
  have hG2 : ‖(fieldPencil (respHam' H0 p.1) E b ν₀)⁻¹‖ ≤ V ^ 2 := by
    refine hG.trans ?_
    rw [div_le_iff₀ hb0]
    calc V = V ^ 2 * V⁻¹ := by field_simp
      _ ≤ V ^ 2 * b := by gcongr
  have hh : 0 < (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p).h := by
    simp only [RespData.h, branchData']
    positivity
  have hyd : ∀ x, 0 < (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p).y x := fun x => hy x
  obtain ⟨hdet, hop⟩ := (invBound_iff_opNormLe _ C₀ hh hyd).mp hinv
  exact ⟨hV1, hcard, hb0, hbV2, hbV, hyV, hνV, hG2, hdet,
    bbr_norm_of_opNormLe (by linarith) hop⟩

/-- A successful step returns the unique positive root of the `ρ`-ball. -/
private theorem bbr_spec {E γ ρ : ℝ} {q : (Site l → ℝ) × ℝ} {ν₀ ν' : Site l → ℂ}
    (h : baseStep H0 E γ ρ q ν₀ = some ν') :
    (IsPositiveRoot (respHam' H0 q.1) E (remVar γ q.2) ν' ∧ ∀ x, ‖ν' x - ν₀ x‖ ≤ ρ) ∧
      ∀ μ, IsPositiveRoot (respHam' H0 q.1) E (remVar γ q.2) μ → (∀ x, ‖μ x - ν₀ x‖ ≤ ρ) →
        μ = ν' := by
  classical
  unfold baseStep at h
  split_ifs at h with hex
  cases h
  exact ⟨hex.exists.choose_spec, fun μ hμ hμ' => hex.unique ⟨hμ, hμ'⟩ hex.exists.choose_spec⟩

/-- Facts at a state of the step ball: the continued root, its uniqueness, the bounds on `β`,
`Im ν`, `ν`, `G`, and the inverse cap `‖(I − Q)⁻¹‖ ≤ 2C₀`. -/
private theorem bbr_pt {H0 : Matrix (Site l) (Site l) ℂ}
    {C₀ E γ V ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (h : baseBranch_Hyp H0 C₀ E γ V ρ p ν₀) {q : (Site l → ℝ) × ℝ}
    (hq : q ∈ baseBranch_U C₀ V ρ p) :
    baseStep H0 E γ ρ q ν₀ = some (baseBranch_ν H0 E γ ρ ν₀ q) ∧
      IsPositiveRoot (respHam' H0 q.1) E (remVar γ q.2) (baseBranch_ν H0 E γ ρ ν₀ q) ∧
      (∀ x, ‖baseBranch_ν H0 E γ ρ ν₀ q x - ν₀ x‖ ≤ ρ / 2) ∧
      (∀ μ, IsPositiveRoot (respHam' H0 q.1) E (remVar γ q.2) μ → (∀ x, ‖μ x - ν₀ x‖ ≤ ρ) →
        μ = baseBranch_ν H0 E γ ρ ν₀ q) ∧
      (0 < remVar γ q.2 ∧ remVar γ q.2 ≤ 2 * V ^ 2) ∧
      (∀ x, (2 * V)⁻¹ ≤ (baseBranch_ν H0 E γ ρ ν₀ q x).im) ∧
      ‖baseBranch_ν H0 E γ ρ ν₀ q‖ ≤ 2 * V ∧
      ‖baseBranch_G H0 E γ (baseBranch_ν H0 E γ ρ ν₀) q‖ ≤ 4 * V ^ 2 ∧
      (∀ x z, baseBranch_G H0 E γ (baseBranch_ν H0 E γ ρ ν₀) q z x =
        baseBranch_G H0 E γ (baseBranch_ν H0 E γ ρ ν₀) q x z) ∧
      IsUnit (1 - analyticQ (baseBranch_G H0 E γ (baseBranch_ν H0 E γ ρ ν₀) q) (remVar γ q.2)).det ∧
      ‖(1 - analyticQ (baseBranch_G H0 E γ (baseBranch_ν H0 E γ ρ ν₀) q) (remVar γ q.2))⁻¹‖ ≤
        2 * C₀ := by
  obtain ⟨hV1, hcard, hb0, hbV2, hbV, hyV, hνV, hG0, hdet0, hR0⟩ := bbr_base h
  obtain ⟨hC₀, hγ, hV, hβV, hroot, hinv, hcap, hρ, hρN, hRS⟩ := h
  set ν := baseBranch_ν H0 E γ ρ ν₀ with hνdef
  set N := 1000 * C₀ * V ^ 18 with hNdef
  set δ := ‖q.1 - p.1‖ + |q.2 - p.2| with hδ
  have hqU : δ * N < ρ := hq
  obtain ⟨ν', hν'1, hν'2⟩ := bbr_nk_step hRS hC₀ hγ hV hβV hroot hinv hcap hρ hρN hqU.le
  have hνq : ν q = ν' := by simp [hνdef, baseBranch_ν, hν'1]
  obtain ⟨⟨hr, -⟩, huniq⟩ := bbr_spec hν'1
  rw [← hνq] at hν'1 hν'2 hr huniq
  -- scalar facts
  have hV0 : 0 < V := by linarith
  have hδ0 : 0 ≤ δ := by positivity
  have hV18 : 1 ≤ V ^ 18 := one_le_pow₀ hV1
  have hV3 : V ^ 3 ≤ V ^ 18 := pow_le_pow_right₀ hV1 (by norm_num)
  have hV10 : V ^ 10 ≤ V ^ 18 := pow_le_pow_right₀ hV1 (by norm_num)
  have hV1' : V ≤ V ^ 18 := le_self_pow₀ hV1 (by norm_num)
  have hN1 : 1000 * V ^ 18 ≤ N := by rw [hNdef]; nlinarith
  have hδρ : δ * (1000 * V ^ 18) ≤ ρ := by nlinarith
  have hρV18 : ρ * (1000 * V ^ 18) ≤ 1 := by nlinarith
  have hδ1 : δ * 1000 ≤ ρ := by nlinarith
  have hρ1 : ρ * 1000 ≤ 1 := by nlinarith
  have hρV : ρ * V * 1000 ≤ 1 := by nlinarith
  have hδV3 : δ * V ^ 3 * 1000 ≤ ρ := by nlinarith
  have hρC : ρ * C₀ * V ^ 10 * 1000 ≤ 1 := by
    have : ρ * C₀ * V ^ 10 * 1000 ≤ ρ * C₀ * V ^ 18 * 1000 := by
      have : 0 ≤ ρ * C₀ := by positivity
      nlinarith
    nlinarith
  have hZ : ‖q.1 - p.1‖ ≤ δ := le_add_of_nonneg_right (abs_nonneg _)
  have hs : |q.2 - p.2| ≤ δ := le_add_of_nonneg_left (norm_nonneg _)
  set b := remVar γ p.2 with hb
  set b' := remVar γ q.2 with hb'
  have hbb : |b' - b| ≤ 2 * b * δ :=
    (bbr_remVar_sub hγ (hs.trans (by linarith))).trans (by gcongr)
  have hb'0 : 0 < b' := mul_pos hγ (Real.exp_pos _)
  have hb'lo : b / 2 ≤ b' := by
    have := (abs_le.mp hbb).1
    nlinarith
  have hb'hi : b' ≤ 2 * V ^ 2 := by
    have := (abs_le.mp hbb).2
    nlinarith
  -- the root at `q`
  have hdiff : ∀ x, ‖ν q x - ν₀ x‖ ≤ ρ / 2 := hν'2
  have hyq : ∀ x, (2 * V)⁻¹ ≤ (ν q x).im := fun x => by
    have h1 : |(ν q x).im - (ν₀ x).im| ≤ ρ / 2 := by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (hdiff x)
    have h2 : ρ / 2 ≤ V⁻¹ / 2 := by
      rw [div_le_div_iff_of_pos_right (by norm_num), le_inv_comm₀ hρ hV0]
      · calc V ≤ V * 1000 := by linarith
          _ ≤ ρ⁻¹ := by rw [le_inv_comm₀ (by positivity) hρ]; field_simp; linarith
    have h3 : (2 * V)⁻¹ = V⁻¹ / 2 := by rw [mul_inv, mul_comm]; ring
    linarith [(abs_le.mp h1).1, hyV x]
  have hνqV : ‖ν q‖ ≤ 2 * V := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x => by
    have h1 : ‖ν q x‖ ≤ ‖ν₀ x‖ + ‖ν q x - ν₀ x‖ := by
      calc ‖ν q x‖ = ‖ν₀ x + (ν q x - ν₀ x)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    have h2 := norm_le_pi_norm ν₀ x
    linarith [hdiff x]
  -- the resolvent at `q`
  have hη : ∀ z, (4 * V ^ 2)⁻¹ ≤ b' * (ν q z).im := fun z => by
    have h1 : (2 * V)⁻¹ ≤ b' := by
      calc (2 * V)⁻¹ = V⁻¹ / 2 := by rw [mul_inv, mul_comm]; ring
        _ ≤ b / 2 := by gcongr
        _ ≤ b' := hb'lo
    calc (4 * V ^ 2)⁻¹ = (2 * V)⁻¹ * (2 * V)⁻¹ := by rw [← mul_inv]; ring
      _ ≤ b' * (ν q z).im := mul_le_mul h1 (hyq z) (by positivity) hb'0.le
  have hGq : ‖baseBranch_G H0 E γ ν q‖ ≤ 4 * V ^ 2 := by
    have := bbr_resolvent_le (bbr_herm hRS q.1) (by positivity) hη hr.1
    rwa [one_div, inv_inv] at this
  have hsym : ∀ x z, baseBranch_G H0 E γ ν q z x = baseBranch_G H0 E γ ν q x z :=
    root_resolvent_symm (bbr_herm hRS q.1) (bbr_real hRS q.1) hr.1
  -- the pencil and resolvent differences
  set G₀ := (fieldPencil (respHam' H0 p.1) E b ν₀)⁻¹ with hG₀
  have hP : ‖fieldPencil (respHam' H0 p.1) E b ν₀ - fieldPencil (respHam' H0 q.1) E b' (ν q)‖ ≤
      V ^ 2 * ρ := by
    refine bbr_pencil_sub_norm _ _ _ _ _ _ _ fun z => ?_
    have h1 : |p.1 z - q.1 z| ≤ δ := by
      rw [abs_sub_comm]
      exact (norm_le_pi_norm (q.1 - p.1) z).trans hZ
    have h2 := bbr_smul_sub b b' (ν₀ z) (ν q z)
    have h3 : ‖ν₀ z - ν q z‖ ≤ ρ / 2 := by rw [norm_sub_rev]; exact hdiff z
    have h4 : |b| * ‖ν₀ z - ν q z‖ ≤ V ^ 2 * (ρ / 2) := by
      rw [abs_of_pos hb0]
      exact mul_le_mul hbV2 h3 (norm_nonneg _) (by positivity)
    have h5 : |b - b'| * ‖ν q z‖ ≤ 2 * V ^ 2 * δ * (2 * V) := by
      rw [abs_sub_comm]
      refine mul_le_mul (hbb.trans ?_) ((norm_le_pi_norm (ν q) z).trans hνqV) (norm_nonneg _)
        (by positivity)
      gcongr
    have h6 : 2 * V ^ 2 * δ * (2 * V) = 4 * (δ * V ^ 3) := by ring
    have h7 : ρ ≤ V ^ 2 * ρ := le_mul_of_one_le_left hρ.le (one_le_pow₀ hV1)
    have h8 : δ ≤ δ * V ^ 3 := le_mul_of_one_le_right hδ0 (one_le_pow₀ hV1)
    linarith
  have hGd : ‖baseBranch_G H0 E γ ν q - G₀‖ ≤ 4 * V ^ 6 * ρ := by
    have eG : baseBranch_G H0 E γ ν q = (fieldPencil (respHam' H0 q.1) E b' (ν q))⁻¹ := rfl
    have e := bbr_inv_sub hr.1 hroot.1
    rw [← eG, ← hG₀] at e
    rw [e]
    calc _ ≤ ‖baseBranch_G H0 E γ ν q‖ *
          ‖fieldPencil (respHam' H0 p.1) E b ν₀ -
            fieldPencil (respHam' H0 q.1) E b' (ν q)‖ * ‖G₀‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 4 * V ^ 2 * (V ^ 2 * ρ) * V ^ 2 := by gcongr
      _ = 4 * V ^ 6 * ρ := by ring
  have hQd : ‖analyticQ (baseBranch_G H0 E γ ν q) b' - analyticQ G₀ b‖ ≤ (10 * C₀)⁻¹ := by
    refine (bbr_Q_sub G₀ _ b b').trans ?_
    rw [abs_of_pos hb'0]
    have h1 : b' * (‖baseBranch_G H0 E γ ν q - G₀‖ * (‖baseBranch_G H0 E γ ν q‖ + ‖G₀‖)) ≤
        2 * V ^ 2 * (4 * V ^ 6 * ρ * (4 * V ^ 2 + V ^ 2)) := by gcongr
    have h2 : |b' - b| * (‖G₀‖ * ‖G₀‖) ≤ 2 * V ^ 2 * δ * (V ^ 2 * V ^ 2) := by
      refine mul_le_mul (hbb.trans ?_) (mul_le_mul hG0 hG0 (norm_nonneg _) (by positivity))
        (by positivity) (by positivity)
      gcongr
    have h3 : 2 * V ^ 2 * δ * (V ^ 2 * V ^ 2) ≤ 2 * V ^ 10 * ρ := by
      have : δ ≤ ρ := by linarith
      have : V ^ 6 ≤ V ^ 10 := pow_le_pow_right₀ hV1 (by norm_num)
      calc 2 * V ^ 2 * δ * (V ^ 2 * V ^ 2) = 2 * V ^ 6 * δ := by ring
        _ ≤ 2 * V ^ 10 * ρ := by gcongr
    have h4 : 2 * V ^ 2 * (4 * V ^ 6 * ρ * (4 * V ^ 2 + V ^ 2)) = 40 * V ^ 10 * ρ := by ring
    have h5 : 42 * V ^ 10 * ρ ≤ (10 * C₀)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
      have e : 42 * V ^ 10 * ρ * (10 * C₀) = 420 * (ρ * C₀ * V ^ 10) := by ring
      have : 0 ≤ ρ * C₀ * V ^ 10 := by positivity
      linarith
    linarith
  -- the inverse cap at `q` by a Neumann bound
  set Q₀ := analyticQ G₀ b with hQ₀
  set Qq := analyticQ (baseBranch_G H0 E γ ν q) b' with hQq
  have hC0 : 0 < C₀ := by linarith
  have hlow : ∀ v, (2 * C₀)⁻¹ * l2n v ≤ l2n ((1 - Qq) *ᵥ v) := by
    intro v
    have h1 : l2n v ≤ C₀ * l2n ((1 - Q₀) *ᵥ v) := by
      have e : (1 - Q₀)⁻¹ *ᵥ ((1 - Q₀) *ᵥ v) = v := by
        rw [mulVec_mulVec, nonsing_inv_mul _ hdet0, one_mulVec]
      calc l2n v = l2n ((1 - Q₀)⁻¹ *ᵥ ((1 - Q₀) *ᵥ v)) := by rw [e]
        _ ≤ ‖(1 - Q₀)⁻¹‖ * l2n ((1 - Q₀) *ᵥ v) := bbr_mulVec_le _ _
        _ ≤ C₀ * l2n ((1 - Q₀) *ᵥ v) := by gcongr
    have h2 : l2n ((Qq - Q₀) *ᵥ v) ≤ (10 * C₀)⁻¹ * l2n v :=
      (bbr_mulVec_le _ _).trans (by gcongr)
    have e2 : (1 - Qq) *ᵥ v = (1 - Q₀) *ᵥ v - (Qq - Q₀) *ᵥ v := by
      rw [← sub_mulVec]
      congr 1
      abel
    have h3 := bbr_l2_sub ((1 - Q₀) *ᵥ v) ((Qq - Q₀) *ᵥ v)
    rw [← e2] at h3
    have hCd : C₀ * l2n ((Qq - Q₀) *ᵥ v) ≤ l2n v / 10 := by
      calc C₀ * l2n ((Qq - Q₀) *ᵥ v) ≤ C₀ * ((10 * C₀)⁻¹ * l2n v) := by gcongr
        _ = l2n v / 10 := by field_simp
    have h4 := mul_le_mul_of_nonneg_left h3 hC0.le
    rw [mul_sub] at h4
    have ha : 0 ≤ l2n v := norm_nonneg _
    rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have hdetq : IsUnit (1 - Qq).det := bbr_det_of_low (by positivity) hlow
  have hnq : ‖(1 - Qq)⁻¹‖ ≤ 2 * C₀ := by
    have := bbr_inv_norm (by positivity) (mul_nonsing_inv _ hdetq) hlow
    rwa [one_div, inv_inv] at this
  exact ⟨hν'1, hr, hdiff, huniq, ⟨hb'0, hb'hi⟩, hyq, hνqV, hGq, hsym, hdetq, hnq⟩

/-- At a state of the step ball, `I − βS` is invertible, `R v = (I − Q)⁻¹ v`, and
`‖R‖_{∞→∞} ≤ 2C₀V`. -/
private theorem bbr_R_facts {H0 : Matrix (Site l) (Site l) ℂ}
    {C₀ E γ V ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (h : baseBranch_Hyp H0 C₀ E γ V ρ p ν₀) {q : (Site l → ℝ) × ℝ}
    (hq : q ∈ baseBranch_U C₀ V ρ p) :
    IsUnit (1 - remVar γ q.2 • baseBranch_S H0 E γ (baseBranch_ν H0 E γ ρ ν₀) q) ∧
      (∀ v, baseBranch_R H0 E γ (baseBranch_ν H0 E γ ρ ν₀) q v =
        (1 - analyticQ (baseBranch_G H0 E γ (baseBranch_ν H0 E γ ρ ν₀) q) (remVar γ q.2))⁻¹ *ᵥ v) ∧
      ‖baseBranch_R H0 E γ (baseBranch_ν H0 E γ ρ ν₀) q‖ ≤ 2 * C₀ * V := by
  obtain ⟨hV1, hcard, -⟩ := bbr_base h
  obtain ⟨-, -, -, -, -, -, -, -, hsym, hdet, hn⟩ := bbr_pt h hq
  obtain ⟨hu, hinv⟩ := bbr_unit hsym (remVar γ q.2) hdet
  refine ⟨hu, hinv, ?_⟩
  have hC0 : 0 ≤ 2 * C₀ := (norm_nonneg _).trans hn
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have e : baseBranch_R H0 E γ (baseBranch_ν H0 E γ ρ ν₀) q v =
      (1 - analyticQ (baseBranch_G H0 E γ (baseBranch_ν H0 E γ ρ ν₀) q) (remVar γ q.2))⁻¹ *ᵥ v :=
    hinv v
  rw [e]
  calc _ ≤ l2n ((1 - analyticQ (baseBranch_G H0 E γ (baseBranch_ν H0 E γ ρ ν₀) q)
        (remVar γ q.2))⁻¹ *ᵥ v) := bbr_sup_l2 _
    _ ≤ ‖(1 - analyticQ (baseBranch_G H0 E γ (baseBranch_ν H0 E γ ρ ν₀) q) (remVar γ q.2))⁻¹‖ *
        l2n v := bbr_mulVec_le _ _
    _ ≤ 2 * C₀ * (V * ‖v‖) := by
        gcongr
        exact bbr_l2_sup hcard hV1 v
    _ = 2 * C₀ * V * ‖v‖ := by ring

/-- The step ball is open and convex. -/
private theorem bbr_U_open_convex (C₀ V ρ : ℝ) (p : (Site l → ℝ) × ℝ)
    (hN : 0 ≤ 1000 * C₀ * V ^ 18) :
    IsOpen (baseBranch_U C₀ V ρ p) ∧ Convex ℝ (baseBranch_U C₀ V ρ p) := by
  refine ⟨isOpen_lt (by fun_prop) continuous_const, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [baseBranch_U, Set.mem_ofPred_eq] at hx hy ⊢
  have e1 : (a • x + b • y).1 - p.1 = a • (x.1 - p.1) + b • (y.1 - p.1) := by
    rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst]
    nth_rewrite 1 [show p.1 = (a + b) • p.1 by rw [hab, one_smul]]
    rw [add_smul, smul_sub, smul_sub]
    abel
  have e2 : (a • x + b • y).2 - p.2 = a * (x.2 - p.2) + b * (y.2 - p.2) := by
    rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, smul_eq_mul]
    nth_rewrite 1 [show p.2 = (a + b) * p.2 by rw [hab, one_mul]]
    ring
  have h1 : ‖(a • x + b • y).1 - p.1‖ ≤ a * ‖x.1 - p.1‖ + b * ‖y.1 - p.1‖ := by
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
      abs_of_nonneg hb]
  have h2 : |(a • x + b • y).2 - p.2| ≤ a * |x.2 - p.2| + b * |y.2 - p.2| := by
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h3 : (‖(a • x + b • y).1 - p.1‖ + |(a • x + b • y).2 - p.2|) * (1000 * C₀ * V ^ 18) ≤
      a * ((‖x.1 - p.1‖ + |x.2 - p.2|) * (1000 * C₀ * V ^ 18)) +
        b * ((‖y.1 - p.1‖ + |y.2 - p.2|) * (1000 * C₀ * V ^ 18)) := by
    have := add_le_add h1 h2
    nlinarith
  rcases ha.eq_or_lt with ha0 | ha0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    linarith
  · have h4 : a * ((‖x.1 - p.1‖ + |x.2 - p.2|) * (1000 * C₀ * V ^ 18)) < a * ρ :=
      mul_lt_mul_of_pos_left hx ha0
    have h5 : b * ((‖y.1 - p.1‖ + |y.2 - p.2|) * (1000 * C₀ * V ^ 18)) ≤ b * ρ :=
      mul_le_mul_of_nonneg_left hy.le hb
    have h6 : a * ρ + b * ρ = ρ := by rw [← add_mul, hab, one_mul]
    linarith

/-- The smooth local branch through a positive root at which `I − Q` is invertible, in a real
diagonal shift of `H` and the width `β` (the implicit function theorem with Jacobian `I − Q`). -/
private theorem bbr_localBranch {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E β : ℝ} (hβ : 0 < β) {ν : Site l → ℂ}
    (hν : IsPositiveRoot H E β ν)
    (hdetQ : IsUnit (1 - analyticQ (fieldPencil H E β ν)⁻¹ β).det) :
    ∃ U ∈ nhds ((0 : Site l → ℝ), β), ∃ f : (Site l → ℝ) × ℝ → (Site l → ℂ),
      ContDiffOn ℝ (⊤ : ℕ∞) f U ∧ f (0, β) = ν ∧
      ∀ p ∈ U, IsPositiveRoot (H + diagonal fun x => ((p.1 x : ℝ) : ℂ)) E p.2 (f p) := by
  classical
  set R : ((Site l → ℝ) × ℝ) × (Site l → ℂ) → (Site l → ℂ) := fun pw =>
    pw.2 - root_field (H + diagonal fun x => ((pw.1.1 x : ℝ) : ℂ)) E pw.1.2 pw.2 with hR_def
  set u₀ : ((Site l → ℝ) × ℝ) × (Site l → ℂ) := (((0 : Site l → ℝ), β), ν) with hu₀
  have hH0 : (H + diagonal fun x => (((0 : Site l → ℝ) x : ℝ) : ℂ)) = H := by simp
  have hfix : root_field H E β ν = ν := funext fun x => (hν.2.1 x).symm
  have hRu : R u₀ = 0 := by
    simp only [hR_def, hu₀, hH0, hfix, sub_self]
  have hdet0 : (fieldPencil (H + diagonal fun x => (((u₀.1.1 x : ℝ)) : ℂ)) E u₀.1.2 u₀.2).det
      ≠ 0 := by
    simp only [hu₀, hH0]
    exact isUnit_iff_ne_zero.mp hν.1
  have hRc : ContDiffAt ℝ ω R u₀ := contDiffAt_snd.sub (root_field_contDiffAt hdet0)
  obtain ⟨L, hL, hLQ⟩ := root_field_hasFDerivAt hH hHr hν.1
  have hRw : HasFDerivAt (fun w => R (u₀.1, w))
      (ContinuousLinearMap.id ℝ (Site l → ℂ) - L.restrictScalars ℝ) ν := by
    have hfun : (fun w => R (u₀.1, w)) = fun w => w - root_field H E β w := by
      funext w
      simp only [hR_def, hu₀, hH0]
    rw [hfun]
    exact (hasFDerivAt_id ν).sub (hL.restrictScalars ℝ)
  have hRw' : HasFDerivAt (fun w => R (u₀.1, w))
      ((fderiv ℝ R u₀).comp (ContinuousLinearMap.inr ℝ _ _)) ν :=
    (hRc.differentiableAt (by simp)).hasFDerivAt.comp ν (hasFDerivAt_prodMk_right u₀.1 ν)
  have hEq := hRw'.unique hRw
  set M := ContinuousLinearMap.id ℝ (Site l → ℂ) - L.restrictScalars ℝ with hM
  have hinj : Function.Injective M := by
    intro v₁ v₂ hv
    set v := v₁ - v₂
    have hv0 : M v = 0 := by rw [map_sub, hv, sub_self]
    have hvQ : analyticQ (fieldPencil H E β ν)⁻¹ β *ᵥ v = v := by
      rw [← hLQ]
      have : v - L v = 0 := hv0
      exact (sub_eq_zero.mp this).symm
    have h1 : (1 - analyticQ (fieldPencil H E β ν)⁻¹ β) *ᵥ v = 0 := by
      rw [sub_mulVec, one_mulVec, hvQ, sub_self]
    exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero (isUnit_iff_ne_zero.mp hdetQ) h1)
  have hinv : ((fderiv ℝ R u₀).comp (ContinuousLinearMap.inr ℝ _ _)).IsInvertible := by
    rw [hEq]
    refine ⟨(LinearEquiv.ofInjectiveEndo (M : (Site l → ℂ) →ₗ[ℝ] (Site l → ℂ))
      hinj).toContinuousLinearEquiv, ?_⟩
    ext v
    simp
  have pn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set f := hRc.implicitFunction pn hinv with hf_def
  have hf0 : f u₀.1 = u₀.2 := hRc.implicitFunction_apply_self pn hinv
  have hfc : ContDiffAt ℝ ω f u₀.1 := hRc.contDiffAt_implicitFunction pn hinv
  have h1 := hRc.eventually_apply_implicitFunction pn hinv
  have h2 : ∀ᶠ p in nhds u₀.1, ContDiffAt ℝ ω f p := hfc.eventually (by simp)
  have h3 : ∀ᶠ p in nhds u₀.1, 0 < p.2 :=
    (continuous_snd.tendsto u₀.1).eventually (lt_mem_nhds hβ)
  have h4 : ∀ᶠ p in nhds u₀.1, ∀ x, 0 < (f p x).im := by
    rw [Filter.eventually_all]
    intro x
    have ht : Filter.Tendsto (fun p => (f p x).im) (nhds u₀.1) (nhds (ν x).im) := by
      have := (Complex.continuous_im.tendsto _).comp
        (((continuous_apply x).tendsto _).comp hfc.continuousAt.tendsto)
      rwa [Function.comp_def, Function.comp_def, hf0] at this
    exact ht.eventually (lt_mem_nhds (hν.2.2 x))
  refine ⟨{p | R (p, f p) = R u₀ ∧ ContDiffAt ℝ ω f p ∧ 0 < p.2 ∧ ∀ x, 0 < (f p x).im},
    h1.and (h2.and (h3.and h4)), f, ?_, hf0, ?_⟩
  · intro p hp
    exact (hp.2.1.of_le le_top).contDiffWithinAt
  · rintro p ⟨hp1, -, hp3, hp4⟩
    have hHp : (H + diagonal fun x => ((p.1 x : ℝ) : ℂ)).IsHermitian :=
      hH.add (isHermitian_diagonal_of_self_adjoint _
        (funext fun x => Complex.conj_ofReal (p.1 x)))
    refine ⟨isUnit_iff_ne_zero.mpr (root_det_ne_zero hHp hp3 hp4), fun x => ?_, hp4⟩
    rw [hRu] at hp1
    exact congrFun (sub_eq_zero.mp hp1) x

/-- On the step ball the continued root is smooth: near each state it is the implicit
function of (4.2). -/
private theorem bbr_contDiffAt {H0 : Matrix (Site l) (Site l) ℂ}
    {C₀ E γ V ρ : ℝ} {p : (Site l → ℝ) × ℝ}
    {ν₀ : Site l → ℂ} (h : baseBranch_Hyp H0 C₀ E γ V ρ p ν₀) {q : (Site l → ℝ) × ℝ}
    (hq : q ∈ baseBranch_U C₀ V ρ p) :
    ContDiffAt ℝ (⊤ : ℕ∞) (baseBranch_ν H0 E γ ρ ν₀) q := by
  have hRS := bbr_hyp_real h
  have hρ : 0 < ρ := h.2.2.2.2.2.2.2.1
  have hγ : 0 < γ := h.2.1
  have hN : 0 ≤ 1000 * C₀ * V ^ 18 := by
    have hC := h.1
    obtain ⟨hV1, -⟩ := bbr_base h
    positivity
  obtain ⟨-, hr, hdiff, -, ⟨hb0, -⟩, -, -, -, -, hdet, -⟩ := bbr_pt h hq
  set ν := baseBranch_ν H0 E γ ρ ν₀ with hνdef
  obtain ⟨U', hU', f, hf, hf0, hfr⟩ :=
    bbr_localBranch (bbr_herm hRS q.1) (bbr_real hRS q.1) hb0 hr hdet
  set Ψ : (Site l → ℝ) × ℝ → (Site l → ℝ) × ℝ := fun q' => (q'.1 - q.1, remVar γ q'.2)
    with hΨdef
  have hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ :=
    (contDiff_fst.sub contDiff_const).prodMk
      (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))
  have hΨ0 : Ψ q = (0, remVar γ q.2) := by simp [hΨdef]
  have hU'' : U' ∈ nhds (Ψ q) := by rwa [hΨ0]
  have hUΨ : ∀ᶠ q' in nhds q, Ψ q' ∈ U' := hΨ.continuous.continuousAt.preimage_mem_nhds hU''
  have hgc : ContDiffAt ℝ (⊤ : ℕ∞) (fun q' => f (Ψ q')) q :=
    (hf.contDiffAt hU'').comp q hΨ.contDiffAt
  have hg0 : f (Ψ q) = ν q := by rw [hΨ0, hf0]
  have hH : ∀ q' : (Site l → ℝ) × ℝ,
      respHam' H0 q.1 + diagonal (fun x => (((Ψ q').1 x : ℝ) : ℂ)) = respHam' H0 q'.1 :=
    fun q' => by
    ext x z
    by_cases hxz : x = z
    · subst hxz
      simp [respHam', hΨdef]
    · simp [respHam', hΨdef, diagonal_apply_ne _ hxz]
  have hroot' : ∀ᶠ q' in nhds q,
      IsPositiveRoot (respHam' H0 q'.1) E (remVar γ q'.2) (f (Ψ q')) :=
    hUΨ.mono fun q' hq' => by
      have := hfr _ hq'
      rwa [hH] at this
  have hball : ∀ᶠ q' in nhds q, dist (f (Ψ q')) (ν q) < ρ / 2 := by
    have := hgc.continuousAt.tendsto
    rw [hg0] at this
    exact this.eventually (Metric.ball_mem_nhds _ (half_pos hρ))
  have hUo : ∀ᶠ q' in nhds q, q' ∈ baseBranch_U C₀ V ρ p :=
    (bbr_U_open_convex C₀ V ρ p hN).1.mem_nhds hq
  have heq : (fun q' => f (Ψ q')) =ᶠ[nhds q] ν := by
    filter_upwards [hroot', hball, hUo] with q' h1 h2 h3
    obtain ⟨-, -, -, huniq, -⟩ := bbr_pt h h3
    refine huniq _ h1 fun x => ?_
    rw [dist_eq_norm] at h2
    calc ‖f (Ψ q') x - ν₀ x‖ = ‖(f (Ψ q') - ν q) x + (ν q x - ν₀ x)‖ := by
          rw [Pi.sub_apply]; ring_nf
      _ ≤ ‖f (Ψ q') - ν q‖ + ρ / 2 :=
          (norm_add_le _ _).trans (add_le_add (norm_le_pi_norm _ x) (hdiff x))
      _ ≤ ρ := by linarith
  exact hgc.congr_of_eventuallyEq heq.symm

private theorem bbr_pencil_eq {H0 : Matrix (Site l) (Site l) ℂ} (Y : Site l → ℝ) (E b : ℝ)
    (w : Site l → ℂ) :
    fieldPencil (respHam' H0 Y) E b w = (H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      rootBranch_dg (rootBranch_incl Y - b • w) := by
  ext i j
  simp only [fieldPencil, respHam', bbr_dg_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, diagonal_apply]
  split_ifs with hij
  · subst hij
    simp [bbr_incl_apply, Complex.real_smul]
    ring
  · simp

private theorem bbr_hasFDeriv_b (γ : ℝ) (q : (Site l → ℝ) × ℝ) :
    HasFDerivAt (fun q' : (Site l → ℝ) × ℝ => remVar γ q'.2)
      (-(remVar γ q.2) • ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ) q := by
  have h1 : HasDerivAt (fun s : ℝ => γ * Real.exp (-s)) (γ * (Real.exp (-q.2) * -1)) q.2 :=
    ((Real.hasDerivAt_exp (-q.2)).comp q.2 (hasDerivAt_neg q.2)).const_mul γ
  have hs : HasFDerivAt (Prod.snd : (Site l → ℝ) × ℝ → ℝ)
      (ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ) q := hasFDerivAt_snd
  have h2 := h1.comp_hasFDerivAt q hs
  have e1 : (fun q' : (Site l → ℝ) × ℝ => remVar γ q'.2) =
      (fun s : ℝ => γ * Real.exp (-s)) ∘ Prod.snd := rfl
  have e2 : -(remVar γ q.2) = γ * (Real.exp (-q.2) * -1) := by simp only [remVar]; ring
  rw [e1, e2]
  exact h2

private theorem bbr_N_nonneg {H0 : Matrix (Site l) (Site l) ℂ}
    {C₀ E γ V ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (h : baseBranch_Hyp H0 C₀ E γ V ρ p ν₀) : 0 ≤ 1000 * C₀ * V ^ 18 := by
  have hC := h.1
  obtain ⟨hV1, -⟩ := bbr_base h
  have : 0 ≤ C₀ := by linarith
  have : 0 ≤ V := by linarith
  positivity

/-- First derivatives on the step ball: `Dν = −S X` and `DG = −G diag(X ·) G`. -/
private theorem bbr_hasFDeriv_νG {H0 : Matrix (Site l) (Site l) ℂ}
    {C₀ E γ V ρ : ℝ} {p : (Site l → ℝ) × ℝ}
    {ν₀ : Site l → ℂ} (h : baseBranch_Hyp H0 C₀ E γ V ρ p ν₀) {q : (Site l → ℝ) × ℝ}
    (hq : q ∈ baseBranch_U C₀ V ρ p) :
    HasFDerivAt (baseBranch_ν H0 E γ ρ ν₀) (baseBranch_L1 H0 E γ (baseBranch_ν H0 E γ ρ ν₀) q) q ∧
      HasFDerivAt (baseBranch_G H0 E γ (baseBranch_ν H0 E γ ρ ν₀))
        (baseBranch_DG H0 E γ (baseBranch_ν H0 E γ ρ ν₀) q) q := by
  have hN := bbr_N_nonneg h
  obtain ⟨-, hr, -⟩ := bbr_pt h hq
  obtain ⟨hu, -, -⟩ := bbr_R_facts h hq
  set ν := baseBranch_ν H0 E γ ρ ν₀ with hνdef
  have hd : DifferentiableAt ℝ ν q := (bbr_contDiffAt h hq).differentiableAt (by simp)
  have hf := hd.hasFDerivAt
  generalize fderiv ℝ ν q = D at hf
  set b := remVar γ q.2 with hb
  set fs := ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ
  set sn := ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ
  have hbd := bbr_hasFDeriv_b (l := l) γ q
  set P' := rootBranch_incl.comp fs - (b • D + (-b • sn).smulRight (ν q)) with hP'def
  have hP : HasFDerivAt (fun q' => fieldPencil (respHam' H0 q'.1) E (remVar γ q'.2) (ν q'))
      (rootBranch_dg.comp P') q := by
    have e : (fun q' => fieldPencil (respHam' H0 q'.1) E (remVar γ q'.2) (ν q')) = fun q' =>
        (H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
          rootBranch_dg ((rootBranch_incl.comp fs) q' - remVar γ q'.2 • ν q') := by
      funext q'
      exact bbr_pencil_eq q'.1 E _ _
    rw [e]
    exact ((rootBranch_dg.hasFDerivAt).comp q
      (((rootBranch_incl.comp fs).hasFDerivAt).sub (hbd.smul hf))).const_add _
  have hU : IsUnit (fieldPencil (respHam' H0 q.1) E (remVar γ q.2) (ν q)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hr.1
  have hG1 := (hasFDerivAt_ringInverse (𝕜 := ℝ) hU.unit).comp q hP
  have e1 : ((hU.unit⁻¹ : (Matrix (Site l) (Site l) ℂ)ˣ) : Matrix (Site l) (Site l) ℂ) =
      baseBranch_G H0 E γ ν q := by
    rw [Matrix.coe_units_inv, IsUnit.unit_spec]
    rfl
  have e2 : (Ring.inverse ∘ fun q' => fieldPencil (respHam' H0 q'.1) E (remVar γ q'.2) (ν q')) =
      baseBranch_G H0 E γ ν := by
    funext q'
    exact (Matrix.nonsing_inv_eq_ringInverse _).symm
  rw [e1, e2] at hG1
  set G := baseBranch_G H0 E γ ν q with hGdef
  have heq : ν =ᶠ[nhds q] fun q' => rootBranch_diag (baseBranch_G H0 E γ ν q') := by
    filter_upwards [(bbr_U_open_convex C₀ V ρ p hN).1.mem_nhds hq] with q' hq'
    obtain ⟨-, hr', -⟩ := bbr_pt h hq'
    funext x
    exact hr'.2.1 x
  have h2 := ((rootBranch_diag.hasFDerivAt).comp q hG1).congr_of_eventuallyEq heq
  have hDeq := hf.unique h2
  have hP'h : ∀ k, P' k = baseBranch_u γ ν q k - b • D k := by
    intro k
    funext x
    simp [hP'def, baseBranch_u, fs, sn, bbr_incl_apply, Complex.real_smul]
    ring
  have key : ∀ k, D k = -(baseBranch_S H0 E γ ν q (P' k)) := by
    intro k
    conv_lhs => rw [hDeq]
    funext x
    simp [baseBranch_S, bbr_sandL_apply, bbr_dg_apply,
      ContinuousLinearMap.mulLeftRight_apply, hGdef]
    rfl
  have hR1 : baseBranch_R H0 E γ ν q * (1 - b • baseBranch_S H0 E γ ν q) = 1 :=
    Ring.inverse_mul_cancel _ hu
  have hY : ∀ k, P' k = baseBranch_X H0 E γ ν q k := by
    intro k
    set Y := P' k with hYdef
    have hSY : baseBranch_S H0 E γ ν q Y = -(D k) := by rw [key k, neg_neg]
    have h3 : (1 - b • baseBranch_S H0 E γ ν q) Y = baseBranch_u γ ν q k := by
      change Y - b • baseBranch_S H0 E γ ν q Y = _
      rw [hSY, hYdef, hP'h k, smul_neg, sub_neg_eq_add, sub_add_cancel]
    calc Y = (baseBranch_R H0 E γ ν q * (1 - b • baseBranch_S H0 E γ ν q)) Y := by
          rw [hR1, one_apply_eq_self]
      _ = baseBranch_R H0 E γ ν q ((1 - b • baseBranch_S H0 E γ ν q) Y) := rfl
      _ = baseBranch_R H0 E γ ν q (baseBranch_u γ ν q k) := by rw [h3]
  have hDL : D = baseBranch_L1 H0 E γ ν q := by
    refine ContinuousLinearMap.ext fun k => ?_
    rw [key k, hY k]
    rfl
  refine ⟨hDL ▸ hf, ?_⟩
  convert hG1 using 1
  refine ContinuousLinearMap.ext fun k => ?_
  change _ = -(ContinuousLinearMap.mulLeftRight ℝ (Matrix (Site l) (Site l) ℂ) G G
    (rootBranch_dg (P' k)))
  rw [hY k]
  rfl

section TP

variable {E F₁ F₂ F₃ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] {U : Set E}

omit [NormedSpace ℝ E] [NormedSpace ℝ F₁] in
private theorem bbr_tp_mono {f : E → F₁} {a b : ℝ} (hab : a ≤ b)
    (hf : rootBranch_TP U f a) : rootBranch_TP U f b :=
  ⟨fun q hq => (hf.1 q hq).trans hab, fun q hq q' hq' =>
    (hf.2 q hq q' hq').trans (mul_le_mul_of_nonneg_right hab (norm_nonneg _))⟩

omit [NormedSpace ℝ E] in
private theorem bbr_tp_bil (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hB' : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) {f : E → F₁}
    {g : E → F₂} {a b : ℝ} (hf : rootBranch_TP U f a) (hg : rootBranch_TP U g b) :
    rootBranch_TP U (fun q => B (f q) (g q)) (2 * a * b) := by
  refine ⟨fun q hq => ?_, fun q hq q' hq' => ?_⟩
  · have ha := (norm_nonneg _).trans (hf.1 q hq)
    have hb := (norm_nonneg _).trans (hg.1 q hq)
    calc ‖B (f q) (g q)‖ ≤ ‖f q‖ * ‖g q‖ := hB' _ _
      _ ≤ a * b := mul_le_mul (hf.1 q hq) (hg.1 q hq) (norm_nonneg _) ha
      _ ≤ 2 * a * b := by nlinarith [mul_nonneg ha hb]
  · have ha := (norm_nonneg _).trans (hf.1 q hq)
    have hb := (norm_nonneg _).trans (hg.1 q hq)
    have hd := norm_nonneg (q - q')
    have e : B (f q) (g q) - B (f q') (g q') =
        B (f q - f q') (g q) + B (f q') (g q - g q') := by
      rw [map_sub, map_sub, sub_apply]
      abel
    rw [e]
    calc _ ≤ ‖f q - f q'‖ * ‖g q‖ + ‖f q'‖ * ‖g q - g q'‖ :=
          (norm_add_le _ _).trans (add_le_add (hB' _ _) (hB' _ _))
      _ ≤ (a * ‖q - q'‖) * b + a * (b * ‖q - q'‖) := add_le_add
          (mul_le_mul (hf.2 q hq q' hq') (hg.1 q hq) (norm_nonneg _) (by positivity))
          (mul_le_mul (hf.1 q' hq') (hg.2 q hq q' hq') (norm_nonneg _) ha)
      _ = 2 * a * b * ‖q - q'‖ := by ring

omit [NormedSpace ℝ E] in
private theorem bbr_tp_clm (L : F₁ →L[ℝ] F₂) (hL' : ∀ x, ‖L x‖ ≤ ‖x‖) {f : E → F₁}
    {a : ℝ} (hf : rootBranch_TP U f a) : rootBranch_TP U (fun q => L (f q)) a := by
  refine ⟨fun q hq => (hL' _).trans (hf.1 q hq), fun q hq q' hq' => ?_⟩
  rw [← map_sub]
  exact (hL' _).trans (hf.2 q hq q' hq')

omit [NormedSpace ℝ E] [NormedSpace ℝ F₁] in
private theorem bbr_tp_add {f g : E → F₁} {a b : ℝ} (hf : rootBranch_TP U f a)
    (hg : rootBranch_TP U g b) : rootBranch_TP U (fun q => f q + g q) (a + b) :=
  ⟨fun q hq => (norm_add_le _ _).trans (add_le_add (hf.1 q hq) (hg.1 q hq)),
    fun q hq q' hq' => by
      rw [add_sub_add_comm, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hf.2 q hq q' hq') (hg.2 q hq q' hq'))⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F₁] in
private theorem bbr_tp_sub {f g : E → F₁} {a b : ℝ} (hf : rootBranch_TP U f a)
    (hg : rootBranch_TP U g b) : rootBranch_TP U (fun q => f q - g q) (a + b) :=
  ⟨fun q hq => (norm_sub_le _ _).trans (add_le_add (hf.1 q hq) (hg.1 q hq)),
    fun q hq q' hq' => by
      rw [sub_sub_sub_comm, add_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hf.2 q hq q' hq') (hg.2 q hq q' hq'))⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F₁] in
private theorem bbr_tp_neg {f : E → F₁} {a : ℝ} (hf : rootBranch_TP U f a) :
    rootBranch_TP U (fun q => -f q) a :=
  ⟨fun q hq => by rw [norm_neg]; exact hf.1 q hq, fun q hq q' hq' => by
    rw [neg_sub_neg, norm_sub_rev]; exact hf.2 q hq q' hq'⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F₁] in
private theorem bbr_tp_const (c : F₁) {a : ℝ} (hc : ‖c‖ ≤ a) :
    rootBranch_TP U (fun _ => c) a :=
  ⟨fun _ _ => hc, fun _ _ _ _ => by
    rw [sub_self, norm_zero]; exact mul_nonneg ((norm_nonneg _).trans hc) (norm_nonneg _)⟩

private theorem bbr_tp_of_deriv (hU : Convex ℝ U) {f : E → F₁} {f' : E → E →L[ℝ] F₁}
    {a : ℝ} (hd : ∀ q ∈ U, HasFDerivAt f (f' q) q) (hb : ∀ q ∈ U, ‖f q‖ ≤ a)
    (hb' : ∀ q ∈ U, ‖f' q‖ ≤ a) : rootBranch_TP U f a :=
  ⟨hb, fun _ hq _ hq' => hU.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x hx => (hd x hx).hasFDerivWithinAt) hb' hq' hq⟩

private theorem bbr_pow_le {T : ℝ} (hT : 2 ≤ T) {i k : ℕ} (h : i ≤ k) :
    T ^ i ≤ T ^ k :=
  pow_le_pow_right₀ (by linarith) h

omit [NormedSpace ℝ E] [NormedSpace ℝ F₁] in
private theorem bbr_tpT_mono {T : ℝ} (hT : 2 ≤ T) {i k : ℕ} (h : i ≤ k) {f : E → F₁}
    (hf : rootBranch_TP U f (T ^ i)) : rootBranch_TP U f (T ^ k) :=
  bbr_tp_mono (bbr_pow_le hT h) hf

omit [NormedSpace ℝ E] in
private theorem bbr_tpT_bil (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) {T : ℝ}
    (hT : 2 ≤ T) {i j k : ℕ} (hk : i + j + 1 ≤ k) {f : E → F₁} {g : E → F₂}
    (hf : rootBranch_TP U f (T ^ i)) (hg : rootBranch_TP U g (T ^ j)) :
    rootBranch_TP U (fun q => B (f q) (g q)) (T ^ k) := by
  refine bbr_tp_mono ?_ (bbr_tp_bil B hB hf hg)
  have hT0 : 0 ≤ T := by linarith
  calc 2 * T ^ i * T ^ j ≤ T * T ^ i * T ^ j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT (pow_nonneg hT0 i))
          (pow_nonneg hT0 j)
    _ = T ^ (i + j + 1) := by ring
    _ ≤ T ^ k := bbr_pow_le hT hk

private theorem bbr_powT_add {T : ℝ} (hT : 2 ≤ T) {i j k : ℕ} (hi : i < k) (hj : j < k) :
    T ^ i + T ^ j ≤ T ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hT0 : 0 ≤ T := by linarith
  have h1 := bbr_pow_le hT (show i ≤ m by omega)
  have h2 := bbr_pow_le hT (show j ≤ m by omega)
  have h3 : 2 * T ^ m ≤ T * T ^ m := mul_le_mul_of_nonneg_right hT (pow_nonneg hT0 m)
  rw [pow_succ]
  linarith

omit [NormedSpace ℝ E] [NormedSpace ℝ F₁] in
private theorem bbr_tpT_add {T : ℝ} (hT : 2 ≤ T) {i j k : ℕ} (hi : i < k) (hj : j < k)
    {f g : E → F₁} (hf : rootBranch_TP U f (T ^ i)) (hg : rootBranch_TP U g (T ^ j)) :
    rootBranch_TP U (fun q => f q + g q) (T ^ k) :=
  bbr_tp_mono (bbr_powT_add hT hi hj) (bbr_tp_add hf hg)

omit [NormedSpace ℝ E] [NormedSpace ℝ F₁] in
private theorem bbr_tpT_sub {T : ℝ} (hT : 2 ≤ T) {i j k : ℕ} (hi : i < k) (hj : j < k)
    {f g : E → F₁} (hf : rootBranch_TP U f (T ^ i)) (hg : rootBranch_TP U g (T ^ j)) :
    rootBranch_TP U (fun q => f q - g q) (T ^ k) :=
  bbr_tp_mono (bbr_powT_add hT hi hj) (bbr_tp_sub hf hg)

private theorem bbr_compL_le (L : F₁ →L[ℝ] F₂) (hL : ∀ x, ‖L x‖ ≤ ‖x‖)
    (M : E →L[ℝ] F₁) : ‖ContinuousLinearMap.compL ℝ E F₁ F₂ L M‖ ≤ ‖M‖ := by
  rw [ContinuousLinearMap.compL_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g => ?_
  exact (hL _).trans (M.le_opNorm g)

private theorem bbr_bil_R (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) (x : F₁) (y : E →L[ℝ] F₂) :
    ‖B.precompR E x y‖ ≤ ‖x‖ * ‖y‖ := by
  have hx : ‖B x‖ ≤ ‖x‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (hB x)
  calc ‖B.precompR E x y‖ = ‖(B x).comp y‖ := rfl
    _ ≤ ‖B x‖ * ‖y‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖x‖ * ‖y‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private theorem bbr_bil_L (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) (u : E →L[ℝ] F₁) (y : F₂) :
    ‖B.precompL E u y‖ ≤ ‖u‖ * ‖y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
  rw [ContinuousLinearMap.precompL_apply]
  calc ‖B (u g) y‖ ≤ ‖u g‖ * ‖y‖ := hB _ _
    _ ≤ ‖u‖ * ‖g‖ * ‖y‖ := mul_le_mul_of_nonneg_right (u.le_opNorm g) (norm_nonneg _)
    _ = ‖u‖ * ‖y‖ * ‖g‖ := by ring

private theorem bbr_good_bil (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) {T : ℝ}
    (hT : 2 ≤ T) {i j k : ℕ} (hk : i + j + 2 ≤ k) {f : E → F₁} {g : E → F₂}
    {f' : E → E →L[ℝ] F₁} {g' : E → E →L[ℝ] F₂}
    (hf : rootBranch_Good U T i f f') (hg : rootBranch_Good U T j g g') :
    rootBranch_Good U T k (fun q => B (f q) (g q))
      (fun q => B.precompR E (f q) (g' q) + B.precompL E (f' q) (g q)) :=
  ⟨fun q hq => B.hasFDerivAt_of_bilinear (hf.1 q hq) (hg.1 q hq),
    bbr_tpT_bil B hB hT (by omega) hf.2.1 hg.2.1,
    bbr_tpT_add hT (i := i + j + 1) (j := i + j + 1) (by omega) (by omega)
      (bbr_tpT_bil _ (bbr_bil_R B hB) hT le_rfl hf.2.1 hg.2.2)
      (bbr_tpT_bil _ (bbr_bil_L B hB) hT le_rfl hf.2.2 hg.2.1)⟩

private theorem bbr_good_clm (L : F₁ →L[ℝ] F₂) (hL : ∀ x, ‖L x‖ ≤ ‖x‖) {T : ℝ} {k : ℕ}
    {f : E → F₁} {f' : E → E →L[ℝ] F₁} (hf : rootBranch_Good U T k f f') :
    rootBranch_Good U T k (fun q => L (f q)) (fun q => L.comp (f' q)) :=
  ⟨fun q hq => L.hasFDerivAt.comp q (hf.1 q hq), bbr_tp_clm L hL hf.2.1,
    bbr_tp_clm _ (bbr_compL_le L hL) hf.2.2⟩

private theorem bbr_good_add {T : ℝ} (hT : 2 ≤ T) {i j k : ℕ} (hi : i < k) (hj : j < k)
    {f g : E → F₁} {f' g' : E → E →L[ℝ] F₁} (hf : rootBranch_Good U T i f f')
    (hg : rootBranch_Good U T j g g') :
    rootBranch_Good U T k (fun q => f q + g q) (fun q => f' q + g' q) :=
  ⟨fun q hq => (hf.1 q hq).add (hg.1 q hq), bbr_tpT_add hT hi hj hf.2.1 hg.2.1,
    bbr_tpT_add hT hi hj hf.2.2 hg.2.2⟩

private theorem bbr_good_sub {T : ℝ} (hT : 2 ≤ T) {i j k : ℕ} (hi : i < k) (hj : j < k)
    {f g : E → F₁} {f' g' : E → E →L[ℝ] F₁} (hf : rootBranch_Good U T i f f')
    (hg : rootBranch_Good U T j g g') :
    rootBranch_Good U T k (fun q => f q - g q) (fun q => f' q - g' q) :=
  ⟨fun q hq => (hf.1 q hq).sub (hg.1 q hq), bbr_tpT_sub hT hi hj hf.2.1 hg.2.1,
    bbr_tpT_sub hT hi hj hf.2.2 hg.2.2⟩

private theorem bbr_good_neg {T : ℝ} {k : ℕ} {f : E → F₁} {f' : E → E →L[ℝ] F₁}
    (hf : rootBranch_Good U T k f f') :
    rootBranch_Good U T k (fun q => -f q) (fun q => -f' q) :=
  ⟨fun q hq => (hf.1 q hq).neg, bbr_tp_neg hf.2.1, bbr_tp_neg hf.2.2⟩

private theorem bbr_good_const (c : F₁) {T : ℝ} {k : ℕ} (hc : ‖c‖ ≤ T ^ k) :
    rootBranch_Good U T k (fun _ => c) (fun _ => 0) :=
  ⟨fun q _ => hasFDerivAt_const c q, bbr_tp_const c hc,
    bbr_tp_const 0 (by rw [norm_zero]; exact (norm_nonneg _).trans hc)⟩

private theorem bbr_good_inv {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [HasSummableGeomSeries R] {T : ℝ} (hT : 2 ≤ T) {i j k : ℕ} (hk : 2 * j + i + 2 ≤ k)
    {A : E → R} {A' : E → E →L[ℝ] R} (hA : rootBranch_Good U T i A A')
    (hu : ∀ q ∈ U, IsUnit (A q)) (hR : rootBranch_TP U (fun q => Ring.inverse (A q)) (T ^ j)) :
    rootBranch_Good U T k (fun q => Ring.inverse (A q))
      (fun q => -(ContinuousLinearMap.compL ℝ E R R (ContinuousLinearMap.mulLeftRight ℝ R
        (Ring.inverse (A q)) (Ring.inverse (A q))) (A' q))) := by
  refine ⟨fun q hq => ?_, bbr_tpT_mono (k := k) hT (by omega) hR, ?_⟩
  · have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) (hu q hq).unit
    rw [← Ring.inverse_unit, IsUnit.unit_spec] at h1
    have h2 := h1.comp q (hA.1 q hq)
    rw [ContinuousLinearMap.neg_comp] at h2
    exact h2
  · have h3 : rootBranch_TP U (fun q => ContinuousLinearMap.mulLeftRight ℝ R
        (Ring.inverse (A q)) (Ring.inverse (A q))) (T ^ (2 * j + 1)) :=
      bbr_tpT_bil _ (ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ℝ R) hT
        (by omega) hR hR
    have h4 := bbr_tpT_bil (ContinuousLinearMap.compL ℝ E R R)
      (fun x y => ContinuousLinearMap.opNorm_comp_le x y) hT (k := k) (by omega) h3 hA.2.2
    exact bbr_tp_neg h4

end TP

/-! ### Bounds along the continued root -/


private theorem bbr_fst_norm :
    ‖ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact norm_fst_le x

private theorem bbr_snd_norm :
    ‖ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact norm_snd_le x

private theorem bbr_incl_norm :
    ‖(rootBranch_incl : (Site l → ℝ) →L[ℝ] (Site l → ℂ))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun k => by
    rw [one_mul]; exact bbr_incl_le k

private theorem bbr_dg_norm :
    ‖(rootBranch_dg : (Site l → ℂ) →L[ℝ] Matrix (Site l) (Site l) ℂ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]; exact bbr_dg_le v

/-- The map `w ↦ ((k, σ) ↦ σw)` does not increase norms. -/
private theorem bbr_Lu_norm (w : Site l → ℂ) :
    ‖ContinuousLinearMap.smulRightL ℝ ℝ ℝ ((Site l → ℝ) × ℝ) (Site l → ℂ)
      (ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ) w‖ ≤ ‖w‖ := by
    change ‖(ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ).smulRight w‖ ≤ ‖w‖
    rw [ContinuousLinearMap.norm_smulRight_apply]
    calc _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right bbr_snd_norm (norm_nonneg _)
      _ = ‖w‖ := one_mul _

omit [NeZero l] in
private theorem bbr_u_eq' (γ : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
    (q : (Site l → ℝ) × ℝ) :
    baseBranch_u γ ν q = rootBranch_incl.comp (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ) +
      ContinuousLinearMap.smulRightL ℝ ℝ ℝ ((Site l → ℝ) × ℝ) (Site l → ℂ)
        (ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ) (remVar γ q.2 • ν q) := rfl

private theorem bbr_T_ge {H0 : Matrix (Site l) (Site l) ℂ}
    {C₀ E γ V ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (h : baseBranch_Hyp H0 C₀ E γ V ρ p ν₀) : 2 ≤ 200 * C₀ * V ^ 8 := by
  have hC := h.1
  obtain ⟨hV1, -⟩ := bbr_base h
  have : 1 ≤ V ^ 8 := one_le_pow₀ hV1
  nlinarith

/-- Pointwise bounds on the step ball by `T = 200C₀V⁸`. -/
private theorem bbr_ptb {H0 : Matrix (Site l) (Site l) ℂ}
    {C₀ E γ V ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (h : baseBranch_Hyp H0 C₀ E γ V ρ p ν₀) {q : (Site l → ℝ) × ℝ}
    (hq : q ∈ baseBranch_U C₀ V ρ p) :
    ‖baseBranch_G H0 E γ (baseBranch_ν H0 E γ ρ ν₀) q‖ ≤ 200 * C₀ * V ^ 8 ∧
      ‖baseBranch_ν H0 E γ ρ ν₀ q‖ ≤ 200 * C₀ * V ^ 8 ∧
      ‖remVar γ q.2‖ ≤ 200 * C₀ * V ^ 8 ∧
      ‖baseBranch_R H0 E γ (baseBranch_ν H0 E γ ρ ν₀) q‖ ≤ 200 * C₀ * V ^ 8 ∧
      ‖baseBranch_L1 H0 E γ (baseBranch_ν H0 E γ ρ ν₀) q‖ ≤ 200 * C₀ * V ^ 8 ∧
      ‖baseBranch_DG H0 E γ (baseBranch_ν H0 E γ ρ ν₀) q‖ ≤ 200 * C₀ * V ^ 8 ∧
      ‖-(remVar γ q.2) • ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ‖ ≤ 200 * C₀ * V ^ 8 := by
  obtain ⟨hV1, -⟩ := bbr_base h
  have hC := h.1
  obtain ⟨-, -, -, -, ⟨hb0, hb⟩, -, hν, hG, -⟩ := bbr_pt h hq
  obtain ⟨-, -, hR⟩ := bbr_R_facts h hq
  set ν := baseBranch_ν H0 E γ ρ ν₀ with hνdef
  set b := remVar γ q.2 with hbdef
  set G := baseBranch_G H0 E γ ν q with hGdef
  have hV0 : 0 ≤ V := by linarith
  have hC0 : 0 ≤ C₀ := by linarith
  have p2 : V ^ 2 ≤ V ^ 8 := pow_le_pow_right₀ hV1 (by norm_num)
  have p1 : V ≤ V ^ 8 := le_self_pow₀ hV1 (by norm_num)
  have p3 : 1 ≤ V ^ 3 := one_le_pow₀ hV1
  have hCV : 1 ≤ C₀ * V ^ 8 := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hV1)
  have hb' : ‖b‖ ≤ 2 * V ^ 2 := by rw [Real.norm_eq_abs, abs_of_pos hb0]; exact hb
  have hu : ‖baseBranch_u γ ν q‖ ≤ 5 * V ^ 3 := by
    have h1 : ‖rootBranch_incl.comp (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ)‖ ≤ 1 :=
      calc _ ≤ ‖(rootBranch_incl : (Site l → ℝ) →L[ℝ] (Site l → ℂ))‖ *
            ‖ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * 1 := mul_le_mul bbr_incl_norm bbr_fst_norm (norm_nonneg _)
            zero_le_one
        _ = 1 := one_mul 1
    have h2 : ‖(ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ).smulRight (b • ν q)‖ ≤ 4 * V ^ 3 := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul]
      calc _ ≤ 1 * (2 * V ^ 2 * (2 * V)) := mul_le_mul bbr_snd_norm
            (mul_le_mul hb' hν (norm_nonneg _) (by positivity)) (by positivity) zero_le_one
        _ = 4 * V ^ 3 := by ring
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ 1 + 4 * V ^ 3 := add_le_add h1 h2
      _ ≤ 5 * V ^ 3 := by linarith
  have hX : ‖baseBranch_X H0 E γ ν q‖ ≤ 10 * C₀ * V ^ 4 :=
    calc _ ≤ ‖baseBranch_R H0 E γ ν q‖ * ‖baseBranch_u γ ν q‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 2 * C₀ * V * (5 * V ^ 3) := mul_le_mul hR hu (norm_nonneg _) (by positivity)
      _ = 10 * C₀ * V ^ 4 := by ring
  have hGG : ‖G‖ * ‖G‖ ≤ 16 * V ^ 4 :=
    calc _ ≤ 4 * V ^ 2 * (4 * V ^ 2) := mul_le_mul hG hG (norm_nonneg _) (by positivity)
      _ = 16 * V ^ 4 := by ring
  have hS : ‖baseBranch_S H0 E γ ν q‖ ≤ 16 * V ^ 4 := (bbr_sandL_le G G).trans hGG
  have hL1 : ‖baseBranch_L1 H0 E γ ν q‖ ≤ 160 * C₀ * V ^ 8 := by
    rw [baseBranch_L1, norm_neg]
    calc _ ≤ ‖baseBranch_S H0 E γ ν q‖ * ‖baseBranch_X H0 E γ ν q‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 16 * V ^ 4 * (10 * C₀ * V ^ 4) := mul_le_mul hS hX (norm_nonneg _) (by positivity)
      _ = 160 * C₀ * V ^ 8 := by ring
  have hDG : ‖baseBranch_DG H0 E γ ν q‖ ≤ 160 * C₀ * V ^ 8 := by
    rw [baseBranch_DG, norm_neg]
    calc _ ≤ ‖ContinuousLinearMap.mulLeftRight ℝ (Matrix (Site l) (Site l) ℂ) G G‖ *
          ‖rootBranch_dg.comp (baseBranch_X H0 E γ ν q)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖G‖ * ‖G‖) * (1 * ‖baseBranch_X H0 E γ ν q‖) := mul_le_mul
          (ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ℝ _ G G)
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right bbr_dg_norm (norm_nonneg _)))
          (norm_nonneg _) (by positivity)
      _ ≤ 16 * V ^ 4 * (1 * (10 * C₀ * V ^ 4)) := mul_le_mul hGG
          (mul_le_mul_of_nonneg_left hX zero_le_one) (by positivity) (by positivity)
      _ = 160 * C₀ * V ^ 8 := by ring
  have hsn : ‖-b • ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ‖ ≤ 2 * V ^ 2 := by
    rw [norm_smul, norm_neg]
    calc _ ≤ 2 * V ^ 2 * 1 := mul_le_mul hb' bbr_snd_norm (norm_nonneg _) (by positivity)
      _ = 2 * V ^ 2 := mul_one _
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by nlinarith⟩

/-- On the step ball `G`, `ν`, `β` are bounded by `T` and `T`-Lipschitz, `T = 200C₀V⁸`. -/
private theorem bbr_tp_base {H0 : Matrix (Site l) (Site l) ℂ}
    {C₀ E γ V ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (h : baseBranch_Hyp H0 C₀ E γ V ρ p ν₀) :
    rootBranch_TP (baseBranch_U C₀ V ρ p) (baseBranch_G H0 E γ (baseBranch_ν H0 E γ ρ ν₀))
        ((200 * C₀ * V ^ 8) ^ 1) ∧
      rootBranch_TP (baseBranch_U C₀ V ρ p) (baseBranch_ν H0 E γ ρ ν₀) ((200 * C₀ * V ^ 8) ^ 1) ∧
      rootBranch_TP (baseBranch_U C₀ V ρ p) (fun q : (Site l → ℝ) × ℝ => remVar γ q.2)
        ((200 * C₀ * V ^ 8) ^ 1) := by
  have hcv := (bbr_U_open_convex C₀ V ρ p (bbr_N_nonneg h)).2
  rw [pow_one]
  refine ⟨bbr_tp_of_deriv hcv (fun q hq => (bbr_hasFDeriv_νG h hq).2)
      (fun q hq => (bbr_ptb h hq).1) (fun q hq => (bbr_ptb h hq).2.2.2.2.2.1),
    bbr_tp_of_deriv hcv (fun q hq => (bbr_hasFDeriv_νG h hq).1)
      (fun q hq => (bbr_ptb h hq).2.1) (fun q hq => (bbr_ptb h hq).2.2.2.2.1),
    bbr_tp_of_deriv hcv (fun q _ => bbr_hasFDeriv_b γ q)
      (fun q hq => (bbr_ptb h hq).2.2.1) (fun q hq => (bbr_ptb h hq).2.2.2.2.2.2)⟩

private theorem bbr_ring_inv_sub {R : Type*} [Ring R] {a b : R} (ha : IsUnit a)
    (hb : IsUnit b) :
    Ring.inverse a - Ring.inverse b = Ring.inverse a * (b - a) * Ring.inverse b := by
  rw [mul_sub, sub_mul, mul_assoc, Ring.mul_inverse_cancel b hb, mul_one,
    Ring.inverse_mul_cancel a ha, one_mul]

/-- On the step ball `S` and `βS` are bounded by `T³`, `T⁵` and Lipschitz. -/
private theorem bbr_tp_S {H0 : Matrix (Site l) (Site l) ℂ}
    {C₀ E γ V ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (h : baseBranch_Hyp H0 C₀ E γ V ρ p ν₀) :
    rootBranch_TP (baseBranch_U C₀ V ρ p) (baseBranch_S H0 E γ (baseBranch_ν H0 E γ ρ ν₀))
        ((200 * C₀ * V ^ 8) ^ 3) ∧
      rootBranch_TP (baseBranch_U C₀ V ρ p)
        (fun q => remVar γ q.2 • baseBranch_S H0 E γ (baseBranch_ν H0 E γ ρ ν₀) q)
        ((200 * C₀ * V ^ 8) ^ 5) := by
  have hT := bbr_T_ge h
  obtain ⟨hG, -, hb⟩ := bbr_tp_base h
  have hS := bbr_tpT_bil rootBranch_sandL bbr_sandL_le hT (k := 3) (by norm_num)
    hG hG
  refine ⟨hS, ?_⟩
  have := bbr_tpT_bil (ContinuousLinearMap.lsmul ℝ ℝ) (fun c x => (norm_smul c x).le) hT
    (k := 5) (by norm_num) hb hS
  simp only [ContinuousLinearMap.lsmul_apply] at this
  exact this

/-- On the step ball `R = (I − βS)⁻¹` is bounded by `T⁷` and `T⁷`-Lipschitz. -/
private theorem bbr_tp_R {H0 : Matrix (Site l) (Site l) ℂ}
    {C₀ E γ V ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (h : baseBranch_Hyp H0 C₀ E γ V ρ p ν₀) :
    rootBranch_TP (baseBranch_U C₀ V ρ p) (baseBranch_R H0 E γ (baseBranch_ν H0 E γ ρ ν₀))
      ((200 * C₀ * V ^ 8) ^ 7) := by
  have hT := bbr_T_ge h
  have hT0 : 0 ≤ 200 * C₀ * V ^ 8 := by linarith
  have hbS := (bbr_tp_S h).2
  refine ⟨fun q hq => ((bbr_ptb h hq).2.2.2.1).trans
    (le_self_pow₀ (by linarith) (by norm_num)), fun q hq q' hq' => ?_⟩
  obtain ⟨hu, -, -⟩ := bbr_R_facts h hq
  obtain ⟨hu', -, -⟩ := bbr_R_facts h hq'
  have e := bbr_ring_inv_sub hu hu'
  have e2 : (1 - remVar γ q'.2 • baseBranch_S H0 E γ (baseBranch_ν H0 E γ ρ ν₀) q') -
      (1 - remVar γ q.2 • baseBranch_S H0 E γ (baseBranch_ν H0 E γ ρ ν₀) q) =
      remVar γ q.2 • baseBranch_S H0 E γ (baseBranch_ν H0 E γ ρ ν₀) q -
        remVar γ q'.2 • baseBranch_S H0 E γ (baseBranch_ν H0 E γ ρ ν₀) q' := by abel
  rw [e2] at e
  have hd := hbS.2 q hq q' hq'
  have hRq := (bbr_ptb h hq).2.2.2.1
  have hRq' := (bbr_ptb h hq').2.2.2.1
  simp only [baseBranch_R] at hRq hRq' ⊢
  rw [e]
  calc _ ≤ _ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
        (norm_nonneg _))
    _ ≤ (200 * C₀ * V ^ 8) * ((200 * C₀ * V ^ 8) ^ 5 * ‖q - q'‖) * (200 * C₀ * V ^ 8) :=
        mul_le_mul (mul_le_mul hRq hd (norm_nonneg _) hT0) hRq' (norm_nonneg _)
          (mul_nonneg hT0 (mul_nonneg (pow_nonneg hT0 5) (norm_nonneg _)))
    _ = (200 * C₀ * V ^ 8) ^ 7 * ‖q - q'‖ := by ring

private theorem bbr_c0_norm :
    ‖rootBranch_incl.comp (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ)‖ ≤ 1 :=
  calc _ ≤ ‖(rootBranch_incl : (Site l → ℝ) →L[ℝ] (Site l → ℂ))‖ *
        ‖ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul bbr_incl_norm bbr_fst_norm (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- On the step ball `X`, `Dν`, `DG` are bounded and Lipschitz. -/
private theorem bbr_tp_X {H0 : Matrix (Site l) (Site l) ℂ}
    {C₀ E γ V ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (h : baseBranch_Hyp H0 C₀ E γ V ρ p ν₀) :
    rootBranch_TP (baseBranch_U C₀ V ρ p) (baseBranch_X H0 E γ (baseBranch_ν H0 E γ ρ ν₀))
        ((200 * C₀ * V ^ 8) ^ 12) ∧
      rootBranch_TP (baseBranch_U C₀ V ρ p) (baseBranch_L1 H0 E γ (baseBranch_ν H0 E γ ρ ν₀))
        ((200 * C₀ * V ^ 8) ^ 16) ∧
      rootBranch_TP (baseBranch_U C₀ V ρ p) (baseBranch_DG H0 E γ (baseBranch_ν H0 E γ ρ ν₀))
        ((200 * C₀ * V ^ 8) ^ 16) := by
  have hT := bbr_T_ge h
  obtain ⟨hG, hν, hb⟩ := bbr_tp_base h
  have hS := (bbr_tp_S h).1
  have hR := bbr_tp_R h
  have hbν := bbr_tpT_bil (ContinuousLinearMap.lsmul ℝ ℝ)
    (fun c x => (norm_smul c x).le) hT (k := 3) (by norm_num) hb hν
  have hLu := bbr_tp_clm (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ((Site l → ℝ) × ℝ)
    (Site l → ℂ) (ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ)) bbr_Lu_norm hbν
  have hc := bbr_tp_const (U := baseBranch_U C₀ V ρ p)
    (rootBranch_incl.comp (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ))
    (a := (200 * C₀ * V ^ 8) ^ 0) (by rw [pow_zero]; exact bbr_c0_norm)
  have hu := bbr_tpT_add hT (k := 4) (by norm_num) (by norm_num) hc hLu
  have := bbr_tpT_bil (ContinuousLinearMap.compL ℝ ((Site l → ℝ) × ℝ) (Site l → ℂ)
      (Site l → ℂ)) (fun x y => ContinuousLinearMap.opNorm_comp_le x y) hT (k := 12)
      (by norm_num) hR hu
  simp only [ContinuousLinearMap.compL_apply, ContinuousLinearMap.lsmul_apply,
      ← bbr_u_eq'] at this
  have hX : rootBranch_TP (baseBranch_U C₀ V ρ p) (baseBranch_X H0 E γ (baseBranch_ν H0 E γ ρ ν₀))
      ((200 * C₀ * V ^ 8) ^ 12) := by
    exact this
  have hL := bbr_tp_neg (bbr_tpT_bil (ContinuousLinearMap.compL ℝ
    ((Site l → ℝ) × ℝ) (Site l → ℂ) (Site l → ℂ))
    (fun x y => ContinuousLinearMap.opNorm_comp_le x y) hT (k := 16) (by norm_num) hS hX)
  have hM := bbr_tpT_bil (ContinuousLinearMap.mulLeftRight ℝ (Matrix (Site l) (Site l) ℂ))
    (ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ℝ _) hT (k := 3) (by norm_num) hG hG
  have hcl : ∀ x : (Site l → ℝ) × ℝ →L[ℝ] (Site l → ℂ),
      ‖ContinuousLinearMap.compL ℝ ((Site l → ℝ) × ℝ) (Site l → ℂ)
        (Matrix (Site l) (Site l) ℂ) rootBranch_dg x‖ ≤ ‖x‖ := fun x => by
    rw [ContinuousLinearMap.compL_apply]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g => ?_
    exact (bbr_dg_le _).trans (x.le_opNorm g)
  have hdX := bbr_tp_clm (ContinuousLinearMap.compL ℝ ((Site l → ℝ) × ℝ) (Site l → ℂ)
        (Matrix (Site l) (Site l) ℂ) rootBranch_dg) hcl hX
  have hD := bbr_tp_neg (bbr_tpT_bil (ContinuousLinearMap.compL ℝ
    ((Site l → ℝ) × ℝ) (Matrix (Site l) (Site l) ℂ) (Matrix (Site l) (Site l) ℂ))
    (fun x y => ContinuousLinearMap.opNorm_comp_le x y) hT (k := 16) (by norm_num) hM hdX)
  simp only [ContinuousLinearMap.compL_apply] at hL hD
  exact ⟨hX, hL, hD⟩

/-- On the step ball, `G` has the derivative `DG`, and `DG` is differentiable with a bounded
Lipschitz derivative; all bounds are powers of `T = 200C₀V⁸`. -/
private theorem bbr_good {H0 : Matrix (Site l) (Site l) ℂ}
    {C₀ E γ V ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (h : baseBranch_Hyp H0 C₀ E γ V ρ p ν₀) :
    rootBranch_Good (baseBranch_U C₀ V ρ p) (200 * C₀ * V ^ 8) 16
        (baseBranch_G H0 E γ (baseBranch_ν H0 E γ ρ ν₀))
        (baseBranch_DG H0 E γ (baseBranch_ν H0 E γ ρ ν₀)) ∧
      ∃ DG2, rootBranch_Good (baseBranch_U C₀ V ρ p) (200 * C₀ * V ^ 8) 114
        (baseBranch_DG H0 E γ (baseBranch_ν H0 E γ ρ ν₀)) DG2 := by
  have hT := bbr_T_ge h
  obtain ⟨hG, hν, hb⟩ := bbr_tp_base h
  obtain ⟨-, hL1, hDG⟩ := bbr_tp_X h
  have hR := bbr_tp_R h
  have gG : rootBranch_Good (baseBranch_U C₀ V ρ p) (200 * C₀ * V ^ 8) 16
      (baseBranch_G H0 E γ (baseBranch_ν H0 E γ ρ ν₀))
      (baseBranch_DG H0 E γ (baseBranch_ν H0 E γ ρ ν₀)) :=
    ⟨fun q hq => (bbr_hasFDeriv_νG h hq).2, bbr_tpT_mono hT (by norm_num) hG, hDG⟩
  have gν : rootBranch_Good (baseBranch_U C₀ V ρ p) (200 * C₀ * V ^ 8) 16
      (baseBranch_ν H0 E γ ρ ν₀) (baseBranch_L1 H0 E γ (baseBranch_ν H0 E γ ρ ν₀)) :=
    ⟨fun q hq => (bbr_hasFDeriv_νG h hq).1, bbr_tpT_mono hT (by norm_num) hν, hL1⟩
  have gb : rootBranch_Good (baseBranch_U C₀ V ρ p) (200 * C₀ * V ^ 8) 2
      (fun q : (Site l → ℝ) × ℝ => remVar γ q.2)
      (fun q => -(remVar γ q.2) • ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ) := by
    refine ⟨fun q _ => bbr_hasFDeriv_b γ q, bbr_tpT_mono hT (by norm_num) hb, ?_⟩
    have h1 := bbr_tpT_bil (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun c x => (norm_smul c x).le) hT (k := 2) (by norm_num) (bbr_tp_neg hb)
      (bbr_tp_const (U := baseBranch_U C₀ V ρ p)
        (ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ) (a := (200 * C₀ * V ^ 8) ^ 0)
        (by rw [pow_zero]; exact bbr_snd_norm))
    simp only [ContinuousLinearMap.lsmul_apply] at h1
    exact h1
  refine ⟨gG, ?_⟩
  have gS := bbr_good_bil rootBranch_sandL bbr_sandL_le hT (k := 34) (by norm_num)
    gG gG
  have gbS := bbr_good_bil (ContinuousLinearMap.lsmul ℝ ℝ)
    (fun c x => (norm_smul c x).le) hT (k := 38) (by norm_num) gb gS
  simp only [ContinuousLinearMap.lsmul_apply] at gbS
  have g1 := bbr_good_const (U := baseBranch_U C₀ V ρ p) (T := 200 * C₀ * V ^ 8) (k := 0)
    (1 : (Site l → ℂ) →L[ℝ] (Site l → ℂ))
    (by rw [pow_zero]; exact ContinuousLinearMap.norm_id_le)
  have gA := bbr_good_sub hT (k := 39) (by norm_num) (by norm_num) g1 gbS
  have gR := bbr_good_inv hT (j := 7) (k := 55) (by norm_num) gA
    (fun q hq => (bbr_R_facts h hq).1) hR
  have gbν := bbr_good_bil (ContinuousLinearMap.lsmul ℝ ℝ)
    (fun c x => (norm_smul c x).le) hT (k := 20) (by norm_num) gb gν
  simp only [ContinuousLinearMap.lsmul_apply] at gbν
  have gLu := bbr_good_clm (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ((Site l → ℝ) × ℝ)
    (Site l → ℂ) (ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ)) bbr_Lu_norm gbν
  have gc := bbr_good_const (U := baseBranch_U C₀ V ρ p) (T := 200 * C₀ * V ^ 8) (k := 0)
    (rootBranch_incl.comp (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ))
    (by rw [pow_zero]; exact bbr_c0_norm)
  have gu := bbr_good_add hT (k := 21) (by norm_num) (by norm_num) gc gLu
  have gX := bbr_good_bil (ContinuousLinearMap.compL ℝ ((Site l → ℝ) × ℝ) (Site l → ℂ)
    (Site l → ℂ)) (fun x y => ContinuousLinearMap.opNorm_comp_le x y) hT (k := 78) (by norm_num)
    gR gu
  have gM := bbr_good_bil (ContinuousLinearMap.mulLeftRight ℝ (Matrix (Site l) (Site l) ℂ))
    (ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ℝ _) hT (k := 34) (by norm_num) gG gG
  have gdX := bbr_good_clm (ContinuousLinearMap.compL ℝ ((Site l → ℝ) × ℝ) (Site l → ℂ)
    (Matrix (Site l) (Site l) ℂ) rootBranch_dg) (bbr_compL_le _ bbr_dg_le) gX
  have gD := bbr_good_neg (bbr_good_bil (ContinuousLinearMap.compL ℝ
    ((Site l → ℝ) × ℝ) (Matrix (Site l) (Site l) ℂ) (Matrix (Site l) (Site l) ℂ))
    (fun x y => ContinuousLinearMap.opNorm_comp_le x y) hT (k := 114) (by norm_num) gM gdX)
  simp only [ContinuousLinearMap.compL_apply, ← bbr_u_eq'] at gD
  exact ⟨_, gD⟩

/-- On the step ball the resolvent `G` along the continued root is smooth. -/
private theorem bbr_G_contDiffAt {H0 : Matrix (Site l) (Site l) ℂ}
    {C₀ E γ V ρ : ℝ} {p : (Site l → ℝ) × ℝ}
    {ν₀ : Site l → ℂ} (h : baseBranch_Hyp H0 C₀ E γ V ρ p ν₀) {q : (Site l → ℝ) × ℝ}
    (hq : q ∈ baseBranch_U C₀ V ρ p) :
    ContDiffAt ℝ (⊤ : ℕ∞) (baseBranch_G H0 E γ (baseBranch_ν H0 E γ ρ ν₀)) q := by
  obtain ⟨-, hr, -⟩ := bbr_pt h hq
  have hν := bbr_contDiffAt h hq
  have hU : IsUnit (fieldPencil (respHam' H0 q.1) E (remVar γ q.2) (baseBranch_ν H0 E γ ρ ν₀ q)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hr.1
  have hb : ContDiff ℝ (⊤ : ℕ∞) (fun q' : (Site l → ℝ) × ℝ => remVar γ q'.2) :=
    contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg)
  have hP : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q' => fieldPencil (respHam' H0 q'.1) E (remVar γ q'.2)
        (baseBranch_ν H0 E γ ρ ν₀ q')) q := by
    have e : (fun q' => fieldPencil (respHam' H0 q'.1) E (remVar γ q'.2)
        (baseBranch_ν H0 E γ ρ ν₀ q')) = fun q' =>
        (H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
          rootBranch_dg ((rootBranch_incl.comp (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ)) q' -
            remVar γ q'.2 • baseBranch_ν H0 E γ ρ ν₀ q') := by
      funext q'
      exact bbr_pencil_eq q'.1 E _ _
    rw [e]
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q' : (Site l → ℝ) × ℝ =>
        (rootBranch_incl.comp (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ)) q') q :=
      (ContinuousLinearMap.contDiff _).contDiffAt
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q' : (Site l → ℝ) × ℝ =>
        remVar γ q'.2 • baseBranch_ν H0 E γ ρ ν₀ q') q := hb.contDiffAt.smul hν
    have h3 := (rootBranch_dg.contDiff (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).contDiffAt.comp q
      (h1.sub h2)
    exact contDiffAt_const.add h3
  have hinv : ContDiffAt ℝ (⊤ : ℕ∞) (fun q' => Ring.inverse
      (fieldPencil (respHam' H0 q'.1) E (remVar γ q'.2) (baseBranch_ν H0 E γ ρ ν₀ q'))) q := by
    have h4 := contDiffAt_ringInverse ℝ (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) hU.unit
    rw [IsUnit.unit_spec] at h4
    exact h4.comp q hP
  refine hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q' => ?_)
  exact Matrix.nonsing_inv_eq_ringInverse _

/-- On the step ball the derivatives of order `1` to `3` of `G` are at most `T^114`. -/
private theorem bbr_iFD_G {H0 : Matrix (Site l) (Site l) ℂ}
    {C₀ E γ V ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (h : baseBranch_Hyp H0 C₀ E γ V ρ p ν₀) {q : (Site l → ℝ) × ℝ}
    (hq : q ∈ baseBranch_U C₀ V ρ p) {j : ℕ} (hj : j ∈ Finset.Icc 1 3) :
    ‖iteratedFDeriv ℝ j (baseBranch_G H0 E γ (baseBranch_ν H0 E γ ρ ν₀)) q‖ ≤
      (200 * C₀ * V ^ 8) ^ 114 := by
  have hT := bbr_T_ge h
  have hT0 : 0 ≤ (200 * C₀ * V ^ 8) ^ 114 := pow_nonneg (by linarith) _
  obtain ⟨gG, DG2, g2⟩ := bbr_good h
  have hUo := (bbr_U_open_convex C₀ V ρ p (bbr_N_nonneg h)).1
  set G := baseBranch_G H0 E γ (baseBranch_ν H0 E γ ρ ν₀) with hGdef
  set DG := baseBranch_DG H0 E γ (baseBranch_ν H0 E γ ρ ν₀) with hDGdef
  have e1 : ∀ x ∈ baseBranch_U C₀ V ρ p, fderiv ℝ G =ᶠ[nhds x] DG := fun x hx => by
    filter_upwards [hUo.mem_nhds hx] with y hy
    exact (gG.1 y hy).fderiv
  have e2 : fderiv ℝ (fderiv ℝ G) =ᶠ[nhds q] DG2 := by
    filter_upwards [hUo.mem_nhds hq] with y hy
    rw [(e1 y hy).fderiv_eq]
    exact (g2.1 y hy).fderiv
  rw [Finset.mem_Icc] at hj
  obtain ⟨hj1, hj3⟩ := hj
  interval_cases j
  · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, (gG.1 q hq).fderiv]
    exact (gG.2.2.1 q hq).trans (bbr_pow_le hT (by norm_num))
  · rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero,
      (e1 q hq).fderiv_eq, (g2.1 q hq).fderiv]
    exact g2.2.2.1 q hq
  · rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv,
      ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, e2.fderiv_eq]
    refine norm_fderiv_le_of_lip' ℝ hT0 ?_
    filter_upwards [hUo.mem_nhds hq] with y hy
    exact g2.2.2.2 y hy q hq


/-- Proposition 7 [cl:out] for `H₀ + diag Z`, `H₀` real symmetric: the base step is a `C³` branch
of positive roots on the step ball, with the caps of `contStep_branch` and no bound on `‖H₀‖`. -/
theorem baseStep_branch (C₀ : ℝ) (hC₀ : 1 ≤ C₀) : ∃ Cd A : ℝ, 0 < Cd ∧ 0 ≤ A ∧
    ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ V ρ : ℝ)
      (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ),
    RealSym H0 → 0 < γ → (l : ℝ) ^ 2 ≤ V → (remVar γ p.2)⁻¹ ≤ V →
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀ →
    InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) C₀ →
    FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) V →
    0 < ρ → ρ ≤ 1 / (1000 * C₀) * V ^ (-18 : ℝ) →
    let U : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| <
      1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ}
    let ν : (Site l → ℝ) × ℝ → Site l → ℂ := fun q => (baseStep H0 E γ ρ q ν₀).getD 0
    IsBranch' H0 E γ ν U ∧ p ∈ U ∧ ν p = ν₀ ∧
      (∀ q ∈ U, baseStep H0 E γ ρ q ν₀ = some (ν q) ∧ ∀ x, ‖ν q x - ν₀ x‖ ≤ ρ / 2) ∧
      (∀ q ∈ U, InvBound (branchData' H0 (1 / γ) E γ ν q) (2 * C₀)) ∧
      ∀ q ∈ U, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j ν q‖ ≤ Cd * V ^ A ∧
        ∀ a b : Site l,
          ‖iteratedFDeriv ℝ j (fun q' => (branchData' H0 (1 / γ) E γ ν q').G a b) q‖ ≤
            Cd * V ^ A := by
  refine ⟨(200 * C₀) ^ 114, 912, by positivity, by norm_num, ?_⟩
  intro l _ H0 E γ V ρ p ν₀ hH hγ hV hβV hroot hinv hcap hρ hρle U ν
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV0 : 0 < V := by nlinarith
  have hA : 0 < 1000 * C₀ * V ^ 18 := by positivity
  have hpow : 1 / (1000 * C₀) * V ^ (-18 : ℝ) = (1000 * C₀ * V ^ 18)⁻¹ := by
    rw [Real.rpow_neg hV0.le, show (18 : ℝ) = ((18 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have hρN : ρ * (1000 * C₀ * V ^ 18) ≤ 1 := by
    rw [hpow] at hρle
    calc ρ * (1000 * C₀ * V ^ 18) ≤ (1000 * C₀ * V ^ 18)⁻¹ * (1000 * C₀ * V ^ 18) := by gcongr
      _ = 1 := inv_mul_cancel₀ hA.ne'
  have h : baseBranch_Hyp H0 C₀ E γ V ρ p ν₀ :=
    ⟨hC₀, hγ, hV, hβV, hroot, hinv, hcap, hρ, hρN, hH⟩
  have hUeq : U = baseBranch_U C₀ V ρ p := by
    ext q
    change _ < _ ↔ _ < _
    rw [hpow, lt_inv_mul_iff₀ hA, mul_comm]
  have hνeq : ν = baseBranch_ν H0 E γ ρ ν₀ := rfl
  rw [hUeq, hνeq]
  have hUo := (bbr_U_open_convex C₀ V ρ p (bbr_N_nonneg h)).1
  have hp : p ∈ baseBranch_U C₀ V ρ p := by
    change _ < _
    simp only [sub_self, norm_zero, abs_zero, add_zero, zero_mul]
    exact hρ
  have hVA : (200 * C₀ * V ^ 8) ^ 114 = (200 * C₀) ^ 114 * V ^ (912 : ℝ) := by
    rw [show (912 : ℝ) = ((912 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  refine ⟨⟨hUo, fun q hq => ?_, fun q hq => (bbr_pt h hq).2.1⟩, hp, ?_,
    fun q hq => ⟨(bbr_pt h hq).1, (bbr_pt h hq).2.2.1⟩, fun q hq => ?_,
    fun q hq j hj => ?_⟩
  · exact (contDiffAt_infty.mp (bbr_contDiffAt h hq) 3).contDiffWithinAt
  · refine ((bbr_pt h hp).2.2.2.1 ν₀ hroot fun x => ?_).symm
    rw [sub_self, norm_zero]
    exact hρ.le
  · obtain ⟨-, hr, -, -, ⟨hb0, -⟩, -, -, -, -, hdet, hn⟩ := bbr_pt h hq
    have hh : 0 < (branchData' H0 (1 / γ) E γ (baseBranch_ν H0 E γ ρ ν₀) q).h := by
      simp only [RespData.h, branchData']
      positivity
    refine (invBound_iff_opNormLe _ (2 * C₀) hh fun x => hr.2.2 x).mpr
      ⟨hdet, bbr_opNormLe_of_norm hn⟩
  · have hG := bbr_iFD_G h hq hj
    have hGc := contDiffAt_infty.mp (bbr_G_contDiffAt h hq) j
    have hjle : ((j : ℕ) : WithTop ℕ∞) ≤ ((j : ℕ) : WithTop ℕ∞) := le_rfl
    rw [← hVA]
    constructor
    · have heq : baseBranch_ν H0 E γ ρ ν₀ =ᶠ[nhds q]
          (rootBranch_diag ∘ baseBranch_G H0 E γ (baseBranch_ν H0 E γ ρ ν₀)) := by
        filter_upwards [hUo.mem_nhds hq] with y hy
        funext x
        exact ((bbr_pt h hy).2.1).2.1 x
      rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
      refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _ hGc hjle).trans ?_
      calc _ ≤ 1 * ‖iteratedFDeriv ℝ j (baseBranch_G H0 E γ (baseBranch_ν H0 E γ ρ ν₀)) q‖ :=
            mul_le_mul_of_nonneg_right bbr_diag_norm (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hG
    · intro a b
      have e : (fun q' => (branchData' H0 (1 / γ) E γ (baseBranch_ν H0 E γ ρ ν₀) q').G a b) =
          rootBranch_entry a b ∘ baseBranch_G H0 E γ (baseBranch_ν H0 E γ ρ ν₀) := rfl
      rw [e]
      refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _ hGc hjle).trans ?_
      calc _ ≤ 1 * ‖iteratedFDeriv ℝ j (baseBranch_G H0 E γ (baseBranch_ν H0 E γ ρ ν₀)) q‖ :=
            mul_le_mul_of_nonneg_right (bbr_entry_norm a b) (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hG

end L2


end Anderson2D.Stage
