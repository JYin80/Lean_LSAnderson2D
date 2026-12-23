module

public import Anderson2D.Return.JumpDefs
public import Anderson2D.Evol.Response
public import Anderson2D.Evol.LateSmoothSteps
public import Anderson2D.Stage.Defs

/-!
# The jump of the counting matrix at a join

The counting matrix `𝒫^♮ = β|G|^{∘2}` changes at a join by at most `3ξ + 4T` in the
operator norm of counting space, when the kernel moves by `ξ` as in (15.3) [co:active] and
`y` moves by the relative amount `T`.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Evol

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- The squared field norm of a real field at `p = 2` for a nonnegative weight. -/
private theorem sj_fieldNorm_sq {c : Site l → ℝ} (hc : ∀ x, 0 ≤ c x) (f : Site l → ℝ) :
    fieldNorm 2 c f ^ 2 = ∑ x, c x * f x ^ 2 := by
  have e : ∑ x, c x * |f x| ^ (2 : ℝ) = ∑ x, c x * f x ^ 2 :=
    Finset.sum_congr rfl fun x _ => by rw [Real.rpow_two, sq_abs]
  have hS : 0 ≤ ∑ x, c x * f x ^ 2 := Finset.sum_nonneg fun x _ => mul_nonneg (hc x) (sq_nonneg _)
  unfold fieldNorm
  rw [e, ← Real.sqrt_eq_rpow, Real.sq_sqrt hS]

/-- A field norm at `p = 2` is nonnegative. -/
private theorem sj_fieldNorm_nonneg {c : Site l → ℝ} (hc : ∀ x, 0 ≤ c x) (f : Site l → ℝ) :
    0 ≤ fieldNorm 2 c f :=
  Real.rpow_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hc x) (Real.rpow_nonneg
    (abs_nonneg _) _)) _

/-- The quadratic form of `FieldOpLe 2`. -/
private theorem sj_fieldOp_sq {c : Site l → ℝ} (hc : ∀ x, 0 ≤ c x)
    {A : Matrix (Site l) (Site l) ℝ} {t : ℝ} (h : FieldOpLe 2 c A t) (u : Site l → ℝ) :
    ∑ x, c x * (A *ᵥ u) x ^ 2 ≤ t ^ 2 * ∑ x, c x * u x ^ 2 := by
  rw [← sj_fieldNorm_sq hc, ← sj_fieldNorm_sq hc, ← mul_pow]
  exact pow_le_pow_left₀ (sj_fieldNorm_nonneg hc _) (h u) 2

/-- The weights `y²` in place of `mass = h y²`. -/
private theorem sj_fieldOp_y {d : RespData l} (hm : 0 < d.m) (hβ : 0 < d.β)
    {A : Matrix (Site l) (Site l) ℝ} {t : ℝ} (h : FieldOpLe 2 d.mass A t) (u : Site l → ℝ) :
    ∑ x, d.y x ^ 2 * (A *ᵥ u) x ^ 2 ≤ t ^ 2 * ∑ x, d.y x ^ 2 * u x ^ 2 := by
  have hh : 0 < d.h := div_pos hβ hm
  have hc : ∀ x, 0 ≤ d.mass x := fun x => mul_nonneg hh.le (sq_nonneg _)
  have h1 := sj_fieldOp_sq hc h u
  simp only [RespData.mass, mul_assoc, ← Finset.mul_sum] at h1
  rw [mul_left_comm] at h1
  exact le_of_mul_le_mul_left h1 hh

/-- The kernel `Y'AY'⁻¹` for `Y' = diag(y')`, as a complex matrix. -/
def smoothJump_ker (y' : Site l → ℝ) (A : Matrix (Site l) (Site l) ℝ) :
    Matrix (Site l) (Site l) ℂ :=
  of fun a b => ((y' a * A a b / y' b : ℝ) : ℂ)

/-- `‖Y'AY'⁻¹‖_{2→2} ≤ 3 t` when `A` has norm `t` on `L²(y²)` and `y'/y ∈ [1 − T, 1 + T]`. -/
private theorem sj_ker_le (d : RespData l) (y' : Site l → ℝ) (A : Matrix (Site l) (Site l) ℝ)
    (t T : ℝ) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a) (hT1 : T ≤ 1 / 2)
    (hyT : ∀ a, |y' a - d.y a| ≤ T * d.y a) (hA : FieldOpLe 2 d.mass A t) :
    OpNormLe (smoothJump_ker y' A) (3 * t) := by
  have hy1 : ∀ a, (1 / 2) * d.y a ≤ y' a := fun a => by
    have := (abs_le.mp (hyT a)).1
    nlinarith [hy a]
  have hy2 : ∀ a, y' a ≤ (3 / 2) * d.y a := fun a => by
    have := (abs_le.mp (hyT a)).2
    nlinarith [hy a]
  have hy' : ∀ a, 0 < y' a := fun a => lt_of_lt_of_le (by have := hy a; positivity) (hy1 a)
  intro g
  set gr : Site l → ℝ := fun b => (g b).re / y' b with hgr
  set gi : Site l → ℝ := fun b => (g b).im / y' b with hgi
  have hre : ∀ a, ((smoothJump_ker y' A *ᵥ g) a).re = y' a * (A *ᵥ gr) a := fun a => by
    simp only [mulVec, dotProduct, smoothJump_ker, of_apply, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hgr,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := (hy' b).ne'
    field_simp
  have him : ∀ a, ((smoothJump_ker y' A *ᵥ g) a).im = y' a * (A *ᵥ gi) a := fun a => by
    simp only [mulVec, dotProduct, smoothJump_ker, of_apply, Complex.im_sum, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hgi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := (hy' b).ne'
    field_simp
  have hnorm : ∀ a, ‖(smoothJump_ker y' A *ᵥ g) a‖ ^ 2 =
      y' a ^ 2 * (A *ᵥ gr) a ^ 2 + y' a ^ 2 * (A *ᵥ gi) a ^ 2 := fun a => by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
  have hstep : ∀ (v : Site l → ℝ), ∑ a, y' a ^ 2 * (A *ᵥ v) a ^ 2 ≤
      9 * t ^ 2 * ∑ a, y' a ^ 2 * v a ^ 2 := fun v => by
    have h1 : ∑ a, y' a ^ 2 * (A *ᵥ v) a ^ 2 ≤ (9 / 4) * ∑ a, d.y a ^ 2 * (A *ᵥ v) a ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have := pow_le_pow_left₀ (hy' a).le (hy2 a) 2
      nlinarith [sq_nonneg ((A *ᵥ v) a)]
    have h2 := sj_fieldOp_y hm hβ hA v
    have h3 : ∑ a, d.y a ^ 2 * v a ^ 2 ≤ 4 * ∑ a, y' a ^ 2 * v a ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => by
        have := pow_le_pow_left₀ (by have := hy a; positivity) (hy1 a) 2
        nlinarith [sq_nonneg (v a)]
    calc _ ≤ _ := h1
      _ ≤ (9 / 4) * (t ^ 2 * ∑ a, d.y a ^ 2 * v a ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ (9 / 4) * (t ^ 2 * (4 * ∑ a, y' a ^ 2 * v a ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (sq_nonneg t)) (by norm_num)
      _ = _ := by ring
  have hsq : ∀ (w : Site l → ℝ) (b : Site l), y' b ^ 2 * (w b / y' b) ^ 2 = w b ^ 2 := fun w b => by
    have := (hy' b).ne'
    field_simp
  calc ∑ a, ‖(smoothJump_ker y' A *ᵥ g) a‖ ^ 2
      = (∑ a, y' a ^ 2 * (A *ᵥ gr) a ^ 2) + ∑ a, y' a ^ 2 * (A *ᵥ gi) a ^ 2 := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => hnorm a
    _ ≤ 9 * t ^ 2 * (∑ a, y' a ^ 2 * gr a ^ 2) + 9 * t ^ 2 * ∑ a, y' a ^ 2 * gi a ^ 2 :=
        add_le_add (hstep gr) (hstep gi)
    _ = (3 * t) ^ 2 * ∑ a, ‖g a‖ ^ 2 := by
        have hs : (∑ a, y' a ^ 2 * gr a ^ 2) + ∑ a, y' a ^ 2 * gi a ^ 2 = ∑ a, ‖g a‖ ^ 2 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [hgr, hgi, hsq (fun b => (g b).re), hsq (fun b => (g b).im), Complex.sq_norm,
            Complex.normSq_apply]
          ring
        rw [← hs]
        ring

/-- The weight of `FieldOpLe 2` and `CFieldOpLe 2` is positive on a nonempty site set, so the
constants are nonnegative. -/
private theorem sj_mass_pos (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (x : Site l) : 0 < d.mass x :=
  mul_pos (div_pos hβ hm) (pow_pos (hy x) 2)

/-- A constant of `FieldOpLe 2 c M t` is nonnegative for a positive weight. -/
private theorem sj_field_nonneg {c : Site l → ℝ} (hc : ∀ x, 0 < c x)
    {M : Matrix (Site l) (Site l) ℝ} {t : ℝ} (h : FieldOpLe 2 c M t) : 0 ≤ t := by
  have h1 := h (fun _ => 1)
  have hS : 0 < ∑ x, c x * (fun _ : Site l => (1 : ℝ)) x ^ 2 :=
    Finset.sum_pos (fun x _ => by simpa using hc x) Finset.univ_nonempty
  have hf : 0 < fieldNorm 2 c (fun _ => 1) := by
    refine lt_of_le_of_ne (sj_fieldNorm_nonneg (fun x => (hc x).le) _) fun h0 => ?_
    have := sj_fieldNorm_sq (fun x => (hc x).le) (fun _ : Site l => (1 : ℝ))
    rw [← h0] at this
    have hS' : 0 < ∑ x, c x := by simpa using hS
    simp at this
    linarith
  by_contra hneg
  have := mul_neg_of_neg_of_pos (not_le.mp hneg) hf
  linarith [sj_fieldNorm_nonneg (fun x => (hc x).le) (M *ᵥ fun _ : Site l => (1 : ℝ))]

/-- A constant of `CFieldOpLe 2 c M t` is nonnegative for a positive weight. -/
private theorem sj_cfield_nonneg {c : Site l → ℝ} (hc : ∀ x, 0 < c x)
    {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (h : CFieldOpLe 2 c M t) : 0 ≤ t := by
  have h1 := h (fun _ => 1)
  have hS : 0 < ∑ x, c x * ‖(fun _ : Site l => (1 : ℂ)) x‖ ^ (2 : ℝ) :=
    Finset.sum_pos (fun x _ => by simpa using hc x) Finset.univ_nonempty
  have hf : 0 < cFieldNorm 2 c (fun _ => 1) := Real.rpow_pos_of_pos hS _
  have h0 : 0 ≤ cFieldNorm 2 c (M *ᵥ fun _ : Site l => (1 : ℂ)) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hc x).le
      (Real.rpow_nonneg (norm_nonneg _) _)) _
  by_contra hneg
  have := mul_neg_of_neg_of_pos (not_le.mp hneg) hf
  linarith

section Norm

open scoped Matrix.Norms.L2Operator

/-- The change of `y` in the counting matrix: with `E₁ = diag(y'/y − 1)`, `E₂ = diag(y/y')`,
`E₃ = diag(y/y' − 1)`, `‖E₁ 𝒫^♮ E₂ + 𝒫^♮ E₃‖ ≤ 4T`. -/
private theorem sj_conj_le (d : RespData l) (y' : Site l → ℝ) (T : ℝ) (hm : 0 < d.m)
    (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a) (hT0 : 0 ≤ T) (hT1 : T ≤ 1 / 2)
    (hyT : ∀ a, |y' a - d.y a| ≤ T * d.y a)
    (hrev : ∀ a b, d.mass a * d.P a b = d.mass b * d.P b a) (hrow : ∀ a, ∑ b, d.P a b = 1) :
    ‖(diagonal fun a => ((y' a / d.y a - 1 : ℝ) : ℂ)) * pNat d *
        (diagonal fun a => ((d.y a / y' a : ℝ) : ℂ)) +
      pNat d * (diagonal fun a => ((d.y a / y' a - 1 : ℝ) : ℂ))‖ ≤ 4 * T := by
  have hy1 : ∀ a, (1 / 2) * d.y a ≤ y' a := fun a => by
    have := (abs_le.mp (hyT a)).1
    nlinarith [hy a]
  have hy' : ∀ a, 0 < y' a := fun a => lt_of_lt_of_le (by have := hy a; positivity) (hy1 a)
  have hN := lateSmoothSteps_pnat_le d hm hβ hy hrev hrow
  have h1 : ‖(diagonal fun a => ((y' a / d.y a - 1 : ℝ) : ℂ))‖ ≤ T := by
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg hT0).mpr fun a => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, show y' a / d.y a - 1 = (y' a - d.y a) / d.y a by
      field_simp [(hy a).ne'], abs_div, abs_of_pos (hy a), div_le_iff₀ (hy a)]
    exact hyT a
  have h2 : ‖(diagonal fun a => ((d.y a / y' a : ℝ) : ℂ))‖ ≤ 2 := by
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun a => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (hy a) (hy' a)),
      div_le_iff₀ (hy' a)]
    linarith [hy1 a, hy a]
  have h3 : ‖(diagonal fun a => ((d.y a / y' a - 1 : ℝ) : ℂ))‖ ≤ 2 * T := by
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, show d.y a / y' a - 1 = (d.y a - y' a) / y' a by
      field_simp [(hy' a).ne'], abs_div, abs_of_pos (hy' a), div_le_iff₀ (hy' a),
      abs_sub_comm]
    have := hyT a
    nlinarith [hy1 a, hy a]
  calc _ ≤ ‖(diagonal fun a => ((y' a / d.y a - 1 : ℝ) : ℂ)) * pNat d *
        (diagonal fun a => ((d.y a / y' a : ℝ) : ℂ))‖ +
      ‖pNat d * (diagonal fun a => ((d.y a / y' a - 1 : ℝ) : ℂ))‖ := norm_add_le _ _
    _ ≤ T * 1 * 2 + 1 * (2 * T) := by
        refine add_le_add ((norm_mul_le _ _).trans ?_) (norm_mul_le _ _ |>.trans ?_)
        · exact mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul h1 hN (norm_nonneg _) hT0)) h2
            (norm_nonneg _) (by positivity)
        · exact mul_le_mul hN h3 (norm_nonneg _) zero_le_one
    _ = 4 * T := by ring

end Norm

/-- The jump of `𝒫^♮` at a join: from the kernel line of (15.3) [co:active] and the change
of `y`, `‖𝒫^♮(d') − 𝒫^♮(d)‖_{2→2} ≤ 3ξ + 4T` when `|y'_a − y_a| ≤ T y_a`, `T ≤ 1/2`, and
`d` is a reversible Markov state. -/
theorem pNat_jump_le (d d' : RespData l) (ξ T : ℝ) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hm' : 0 < d'.m) (hβ' : 0 < d'.β) (hy : ∀ a, 0 < d.y a) (hT0 : 0 ≤ T) (hT1 : T ≤ 1 / 2)
    (hyT : ∀ a, |d'.y a - d.y a| ≤ T * d.y a)
    (hrev : ∀ a b, d.mass a * d.P a b = d.mass b * d.P b a) (hrow : ∀ a, ∑ b, d.P a b = 1)
    (hJ : JumpActive d d' ξ) :
    OpNormLe (pNat d' - pNat d) (3 * ξ + 4 * T) := by
  open scoped Matrix.Norms.L2Operator in
  have hy1 : ∀ a, (1 / 2) * d.y a ≤ d'.y a := fun a => by
    have := (abs_le.mp (hyT a)).1
    nlinarith [hy a]
  have hy' : ∀ a, 0 < d'.y a := fun a => lt_of_lt_of_le (by have := hy a; positivity) (hy1 a)
  obtain ⟨-, ⟨t₁, t₂, ht12, hQ, hP⟩, -⟩ := hJ
  have hc : ∀ x, 0 < d.mass x := sj_mass_pos d hm hβ hy
  have ht₁ := sj_cfield_nonneg hc hQ
  have ht₂ := sj_field_nonneg hc hP
  have hξ : 0 ≤ 3 * ξ + 4 * T := by linarith
  have hK := sj_ker_le d d'.y (pKer d' - pKer d) t₂ T hm hβ hy hT1 hyT hP
  have hM := sj_conj_le d d'.y T hm hβ hy hT0 hT1 hyT hrev hrow
  have hsplit : pNat d' - pNat d = smoothJump_ker d'.y (pKer d' - pKer d) +
      ((diagonal fun a => ((d'.y a / d.y a - 1 : ℝ) : ℂ)) * pNat d *
        (diagonal fun a => ((d.y a / d'.y a : ℝ) : ℂ)) +
      pNat d * (diagonal fun a => ((d.y a / d'.y a - 1 : ℝ) : ℂ))) := by
    ext a b
    have e1 := lateSmoothSteps_P_eq d hm hβ hy a b
    have e2 := lateSmoothSteps_P_eq d' hm' hβ' hy' a b
    have hya := (hy a).ne'
    have hyb := (hy b).ne'
    have hya' := (hy' a).ne'
    have hyb' := (hy' b).ne'
    have hr : (d'.β * ‖d'.G a b‖ ^ 2 - d.β * ‖d.G a b‖ ^ 2 : ℝ) =
        d'.y a * (d'.P a b - d.P a b) / d'.y b +
        ((d'.y a / d.y a - 1) * (d.β * ‖d.G a b‖ ^ 2) * (d.y b / d'.y b) +
          d.β * ‖d.G a b‖ ^ 2 * (d.y b / d'.y b - 1)) := by
      have f1 : d.β * ‖d.G a b‖ ^ 2 = d.P a b * d.y a / d.y b := by
        rw [e1]; field_simp
      have f2 : d'.β * ‖d'.G a b‖ ^ 2 = d'.P a b * d'.y a / d'.y b := by
        rw [e2]; field_simp
      rw [f1, f2]
      field_simp
      ring
    have hc' := congrArg (fun r : ℝ => (r : ℂ)) hr
    simp only [pNat, smoothJump_ker, pKer, Matrix.sub_apply, Matrix.add_apply, diagonal_mul,
      mul_diagonal, of_apply]
    push_cast at hc' ⊢
    rw [hc']
  open scoped Matrix.Norms.L2Operator in
  have hK' := lateSmoothSteps_norm_le (by linarith) hK
  open scoped Matrix.Norms.L2Operator in
  refine (lateSmoothSteps_opNormLe_iff hξ).mpr ?_
  rw [hsplit]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ 3 * t₂ + 4 * T := add_le_add hK' hM
    _ ≤ _ := by linarith

end Anderson2D.Stage
