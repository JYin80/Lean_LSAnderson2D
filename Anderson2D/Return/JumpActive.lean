module

public import Anderson2D.Return.JumpLegs
public import Anderson2D.Return.JumpDefsSigned
public import Anderson2D.Evol.PassiveTools
public import Anderson2D.Evol.Reference
public import Anderson2D.Stage.Interp

/-!
# The new root and the active lines of a jump

The new state of a jump at a join is again a positive solution, and the lines 2–3 of
(15.3) [co:active] hold with error `C_aK_Qρ¹³(δ + t)`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- The continued state at a fixed point in the ball is the explicit state. -/
private theorem jumpActive_state (d : RespData l) (ℰ : Matrix (Site l) (Site l) ℝ) (t : ℝ)
    (hok : JumpOk d ℰ t) (u : Site l → ℂ) (hu : ∀ x, ‖u x‖ ≤ t)
    (hfix : fieldMap (realL d) 1 (jumpPhi d ℰ) (jumpW d) u = u) :
    jumpState d ℰ t =
      ⟨d.m, d.β, (diagonal (jumpRinv d)).map Complex.ofReal *
        (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u)⁻¹ *
        (diagonal (jumpRinv d)).map Complex.ofReal,
      fun x => d.ν x + (d.y x : ℂ) * u x⟩ := by
  classical
  have hch : hok.exists.choose = u := hok.unique hok.exists.choose_spec ⟨hu, hfix⟩
  rw [jumpState, dite_eq_left_of_eq_true (eq_true hok)]
  simp only [hch]

/-- `G = R⁻¹CR⁻¹` entrywise, for `R = diag √(βy)`. -/
private theorem jumpActive_G_eq (d : RespData l) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (a b : Site l) :
    d.G a b = (jumpRinv d a : ℂ) * d.C a b * (jumpRinv d b : ℂ) := by
  have hβs := Real.sqrt_pos.2 hβ
  have ha := Real.sqrt_pos.2 (hy a)
  have hb := Real.sqrt_pos.2 (hy b)
  have hβ' : ((d.β : ℝ) : ℂ) = ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  simp only [RespData.C, Matrix.of_apply, jumpRinv, Real.sqrt_mul hβ.le, hβ']
  have h1 : ((Real.sqrt d.β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβs.ne'
  have h2 : ((Real.sqrt (d.y a) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have h3 : ((Real.sqrt (d.y b) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  push_cast
  field_simp

/-- The new resolvent entries: `C⁺ = rP⁻¹r` with `r = diag √(1 + Im u)`, for any matrix `P`
in place of the pencil. -/
private theorem jumpActive_C_new (d : RespData l) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (P : Matrix (Site l) (Site l) ℂ) (u : Site l → ℂ) :
    (⟨d.m, d.β, (diagonal (jumpRinv d)).map Complex.ofReal * P *
        (diagonal (jumpRinv d)).map Complex.ofReal,
      fun x => d.ν x + (d.y x : ℂ) * u x⟩ : RespData l).C =
      diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)) * P *
        diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)) := by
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

/-- `C` is invertible when `C⁻¹ = L − i`. -/
private theorem jumpActive_isUnit (d : RespData l)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ)) :
    IsUnit d.C.det := by
  by_contra hn
  rw [Matrix.nonsing_inv_apply_not_isUnit d.C hn] at hroot
  obtain ⟨x⟩ := (inferInstance : Nonempty (Site l))
  have := congrArg (fun M => (M x x).im) hroot
  simp at this

/-- The normalized resolvent of `L` is `C` when `C⁻¹ = L − i`. -/
private theorem jumpActive_res (d : RespData l)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ)) :
    CommonJump.resolvent (realL d) = d.C := by
  rw [CommonJump.resolvent, ← hroot]
  exact Matrix.nonsing_inv_nonsing_inv _ (jumpActive_isUnit d hroot)

/-- The diagonal of the resolvent `C` is `βy_xν_x` at a state with `ν = diag G`. -/
private theorem jumpActive_Cdiag (d : RespData l) (hy : ∀ x, 0 < d.y x)
    (hdiag : ∀ x, d.ν x = d.G x x) (x : Site l) :
    d.C x x = (d.β : ℂ) * d.y x * d.ν x := by
  rw [hdiag x]
  simp only [RespData.C, Matrix.of_apply]
  have h : ((Real.sqrt (d.y x) : ℝ) : ℂ) * ((Real.sqrt (d.y x) : ℝ) : ℂ) = (d.y x : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
  linear_combination (d.β : ℂ) * d.G x x * h

/-- The fixed point `u = Ψ(u)` in terms of the diagonal of the inverse pencil. -/
private theorem jumpActive_fix (d : RespData l) (hy : ∀ x, 0 < d.y x) (hβ : 0 < d.β)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hdiag : ∀ x, d.ν x = d.G x x) (ℰ : Matrix (Site l) (Site l) ℝ) (u : Site l → ℂ)
    (hfix : fieldMap (realL d) 1 (jumpPhi d ℰ) (jumpW d) u = u) (x : Site l) :
    (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u)⁻¹ x x =
      (d.β : ℂ) * d.y x * (d.ν x + (d.y x : ℂ) * u x) := by
  have hres := jumpActive_res d hroot
  have h := congrFun hfix x
  have hw : (jumpW d x : ℂ) ≠ 0 := by
    have : 0 < jumpW d x := by
      simp only [jumpW]
      have := hy x
      positivity
    exact_mod_cast this.ne'
  rw [fieldMap, hres, div_eq_iff hw, Matrix.sub_apply, jumpActive_Cdiag d hy hdiag x] at h
  simp only [jumpW] at h
  push_cast at h
  linear_combination h

/-- For `t < 1` the pencil at the fixed point is invertible. -/
private theorem jumpActive_unit (d : RespData l) (hy : ∀ x, 0 < d.y x) (hβ : 0 < d.β)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hdiag : ∀ x, d.ν x = d.G x x) (ℰ : Matrix (Site l) (Site l) ℝ) (t : ℝ) (ht1 : t < 1)
    (u : Site l → ℂ) (hu : ∀ x, ‖u x‖ ≤ t)
    (hfix : fieldMap (realL d) 1 (jumpPhi d ℰ) (jumpW d) u = u) :
    IsUnit (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u).det := by
  by_contra hn
  obtain ⟨x⟩ := (inferInstance : Nonempty (Site l))
  have h := jumpActive_fix d hy hβ hroot hdiag ℰ u hfix x
  rw [Matrix.nonsing_inv_apply_not_isUnit _ hn, Matrix.zero_apply] at h
  have hb : (d.β : ℂ) * d.y x ≠ 0 := by
    have := mul_pos hβ (hy x)
    exact_mod_cast this.ne'
  have h0 : d.ν x + (d.y x : ℂ) * u x = 0 := by
    rcases mul_eq_zero.1 h.symm with h1 | h1
    · exact absurd h1 hb
    · exact h1
  have him := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.zero_im] at him
  have hyx : (d.ν x).im = d.y x := rfl
  rw [hyx] at him
  have him' : (u x).im = -1 := by
    have : d.y x * (1 + (u x).im) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 (hy x).ne'
    · linarith
  have h2 := Complex.abs_im_le_norm (u x)
  rw [him'] at h2
  have := hu x
  norm_num at h2
  linarith

/-- The inverse of the new resolvent `sP⁻¹s` is `s⁻¹Ps⁻¹` for a positive diagonal `s`. -/
private theorem jumpActive_inv_sandwich (P : Matrix (Site l) (Site l) ℂ) (hP : IsUnit P.det)
    (s : Site l → ℝ) (hs : ∀ x, 0 < s x) :
    (diagonal (fun x => ((s x : ℝ) : ℂ)) * P⁻¹ * diagonal (fun x => ((s x : ℝ) : ℂ)))⁻¹ =
      diagonal (fun x => (((s x)⁻¹ : ℝ) : ℂ)) * P * diagonal (fun x => (((s x)⁻¹ : ℝ) : ℂ)) := by
  refine Matrix.inv_eq_right_inv ?_
  have hS : diagonal (fun x => ((s x : ℝ) : ℂ)) * diagonal (fun x => (((s x)⁻¹ : ℝ) : ℂ)) =
      1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    rw [← Complex.ofReal_mul]
    exact_mod_cast mul_inv_cancel₀ (hs x).ne'
  have h : diagonal (fun x => ((s x : ℝ) : ℂ)) * P⁻¹ * diagonal (fun x => ((s x : ℝ) : ℂ)) *
      (diagonal (fun x => (((s x)⁻¹ : ℝ) : ℂ)) * P * diagonal (fun x => (((s x)⁻¹ : ℝ) : ℂ))) =
      diagonal (fun x => ((s x : ℝ) : ℂ)) * (P⁻¹ * ((diagonal (fun x => ((s x : ℝ) : ℂ)) *
        diagonal (fun x => (((s x)⁻¹ : ℝ) : ℂ))) * P)) *
        diagonal (fun x => (((s x)⁻¹ : ℝ) : ℂ)) := by
    simp only [Matrix.mul_assoc]
  rw [h, hS, Matrix.one_mul, Matrix.nonsing_inv_mul P hP, Matrix.mul_one, hS]

/-- The symmetry of the scaled correction `R⁻¹ℰR⁻¹` for a symmetric `ℰ`. -/
private theorem jumpActive_phi_symm (d : RespData l) (ℰ : Matrix (Site l) (Site l) ℝ)
    (hℰ : ℰ.IsSymm) : (jumpPhi d ℰ).IsSymm := by
  unfold jumpPhi Matrix.IsSymm
  rw [Matrix.transpose_mul, Matrix.transpose_mul, diagonal_transpose, hℰ, Matrix.mul_assoc]

/-- The imaginary part of a small field value keeps `1 + Im u` positive. -/
private theorem jumpActive_pos {t : ℝ} (ht1 : t < 1) (z : ℂ) (hz : ‖z‖ ≤ t) : 0 < 1 + z.im := by
  have h := Complex.abs_im_le_norm z
  have := neg_abs_le z.im
  linarith

/-- (15.10) [co:wood] at the new state: the explicit inverse of `C⁺` entrywise. -/
private theorem jumpActive_Cinv_entry (P : Matrix (Site l) (Site l) ℂ)
    (Φ' L : Matrix (Site l) (Site l) ℝ)
    (u : Site l → ℂ)
    (hP : P = L.map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) +
      Φ'.map Complex.ofReal - diagonal u)
    (s : Site l → ℝ) (hs : ∀ x, 0 < s x) (hss : ∀ x, s x * s x = 1 + (u x).im) (a b : Site l) :
    (diagonal (fun x => (((s x)⁻¹ : ℝ) : ℂ)) * P * diagonal (fun x => (((s x)⁻¹ : ℝ) : ℂ))) a b =
      (((L a b + Φ' a b - (if a = b then (u a).re else 0)) / (s a * s b) : ℝ) : ℂ) -
        Complex.I * (1 : Matrix (Site l) (Site l) ℂ) a b := by
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hP]
  have ha : ((s a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hs a).ne'
  have hb : ((s b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hs b).ne'
  by_cases h : a = b
  · subst h
    have hss' : ((s a : ℝ) : ℂ) * ((s a : ℝ) : ℂ) = 1 + ((u a).im : ℂ) := by
      exact_mod_cast hss a
    have hu : u a = ((u a).re : ℂ) + ((u a).im : ℂ) * Complex.I := (Complex.re_add_im (u a)).symm
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, diagonal_apply_eq, ite_true, smul_eq_mul, mul_one]
    push_cast
    field_simp
    linear_combination (-1 : ℂ) * hu + Complex.I * hss'
  · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
      Matrix.one_apply_ne h, diagonal_apply_ne _ h, h, ite_false, smul_eq_mul, mul_zero, sub_zero]
    push_cast
    field_simp


/-- The new state is again a positive solution: on `JumpOk` in a ball of radius `t < 1`, for
symmetric `ℰ`, the diagonal equation `ν⁺ = diag G⁺` (the fixed point `u = Ψ(u)` of (15.10)
[co:wood]), the root identity `C⁺⁻¹ = L⁺ − i` with `L⁺` symmetric, `β⁺ = β` and `y⁺ > 0`. -/
theorem jumpState_diagEq (d : RespData l) (ℰ : Matrix (Site l) (Site l) ℝ) (t : ℝ)
    (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hroot : d.C⁻¹ =
      (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (hdiag : ∀ x, d.ν x = d.G x x) (hℰ : ℰ.IsSymm) (ht : 0 ≤ t)
    (ht1 : t < 1) (hok : JumpOk d ℰ t) :
    let d' := jumpState d ℰ t
    (∀ x, d'.ν x = d'.G x x) ∧ d'.β = d.β ∧ (∀ x, 0 < d'.y x) ∧
      d'.C⁻¹ = (realL d').map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) ∧
      (realL d').IsSymm := by
  intro d'
  classical
  have ⟨u, ⟨hu, hfix⟩, _⟩ := hok
  have hjs := jumpActive_state d ℰ t hok u hu hfix
  have hPu := jumpActive_unit d hy hβ hroot hdiag ℰ t ht1 u hu hfix
  have hpos : ∀ x, 0 < 1 + (u x).im := fun x => jumpActive_pos ht1 (u x) (hu x)
  set P := CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u with hP
  have hd' : d' = ⟨d.m, d.β, (diagonal (jumpRinv d)).map Complex.ofReal * P⁻¹ *
      (diagonal (jumpRinv d)).map Complex.ofReal,
      fun x => d.ν x + (d.y x : ℂ) * u x⟩ := hjs
  have hy' : ∀ x, d'.y x = d.y x * (1 + (u x).im) := fun x => by
    rw [hd']
    change (d.ν x + (d.y x : ℂ) * u x).im = _
    simp [RespData.y]
    ring
  -- the new resolvent and the entries of its inverse
  have hs0 : ∀ x, 0 < Real.sqrt (1 + (u x).im) := fun x => Real.sqrt_pos.2 (hpos x)
  have hss : ∀ x, Real.sqrt (1 + (u x).im) * Real.sqrt (1 + (u x).im) = 1 + (u x).im :=
    fun x => Real.mul_self_sqrt (hpos x).le
  have hC' : d'.C = diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)) * P⁻¹ *
      diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)) := by
    rw [hd']
    exact jumpActive_C_new d hβ hy P⁻¹ u
  have hCi := jumpActive_inv_sandwich P hPu _ hs0
  have hentry := jumpActive_Cinv_entry P (jumpPhi d ℰ) (realL d) u (by
    rw [hP]
    simp [CommonJump.pencil]) _ hs0 hss
  set Lnew : Matrix (Site l) (Site l) ℝ := of fun a b => ((realL d) a b + jumpPhi d ℰ a b -
    (if a = b then (u a).re else 0)) / (Real.sqrt (1 + (u a).im) * Real.sqrt (1 + (u b).im))
    with hLnew
  have hCinv_entry : ∀ a b, d'.C⁻¹ a b =
      ((Lnew a b : ℝ) : ℂ) - Complex.I * (1 : Matrix (Site l) (Site l) ℂ) a b := by
    intro a b
    rw [hC', hCi]
    exact hentry a b
  have hrealL : realL d' = Lnew := by
    ext a b
    simp only [realL, of_apply]
    rw [hCinv_entry]
    by_cases h : a = b
    · subst h
      simp
    · simp [Matrix.one_apply_ne h]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hd']
    simp only [Matrix.diagonal_map (by simp : Complex.ofReal 0 = 0), Matrix.mul_diagonal,
      Matrix.diagonal_mul]
    rw [jumpActive_fix d hy hβ hroot hdiag ℰ u hfix x]
    have h1 : (jumpRinv d x : ℂ) * ((d.β : ℂ) * d.y x) * (jumpRinv d x : ℂ) = 1 := by
      have : jumpRinv d x * (d.β * d.y x) * jumpRinv d x = 1 := by
        simp only [jumpRinv]
        have hpos' : 0 < d.β * d.y x := mul_pos hβ (hy x)
        field_simp
        exact (Real.sq_sqrt hpos'.le).symm
      exact_mod_cast this
    linear_combination (-(d.ν x + (d.y x : ℂ) * u x)) * h1
  · rw [hd']
  · intro x
    rw [hy']
    exact mul_pos (hy x) (hpos x)
  · rw [hrealL]
    ext a b
    rw [hCinv_entry]
    simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  · rw [hrealL]
    have hΦs := (jumpActive_phi_symm d ℰ hℰ).apply
    ext a b
    simp only [hLnew, transpose_apply, of_apply]
    rw [hL.apply a b, hΦs a b, mul_comm (Real.sqrt (1 + (u b).im))]
    by_cases h : a = b
    · subst h
      rfl
    · simp [h, Ne.symm h]

/-- A function of a real symmetric matrix is symmetric. -/
private theorem jumpActive_cfc_symm {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ)
    (A : Matrix ι ι ℝ) : (cfc f A).IsSymm := by
  have h : IsSelfAdjoint (cfc f A) := cfc_predicate f A
  unfold Matrix.IsSymm
  rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
  exact h.star_eq

/-- `|C|^p` is symmetric. -/
private theorem jumpActive_dpow_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (p : ℝ) : (dpow p L).IsSymm :=
  jumpActive_cfc_symm _ L

/-- `|C|^{.51}|C|^{.51} = |C|^{1.02}`. -/
private theorem jumpActive_dpow_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) : dpow 0.51 L * dpow 0.51 L = dpow 1.02 L := by
  unfold dpow
  rw [← cfc_mul _ _ L (L.finite_real_spectrum.continuousOn _)
    (L.finite_real_spectrum.continuousOn _)]
  congr 1
  funext t
  have h : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [← Real.rpow_add h]
  norm_num

open scoped MatrixOrder in
/-- `|C|^{.51}` is a contraction of `ℓ²`. -/
private theorem jumpActive_dpow_contract {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (v : ι → ℝ) :
    ∑ x, (dpow 0.51 L *ᵥ v) x ^ 2 ≤ ∑ x, v x ^ 2 := by
  have hH := (jumpActive_dpow_symm L 0.51)
  have h1 : ∑ x, (dpow 0.51 L *ᵥ v) x ^ 2 =
      v ⬝ᵥ (((dpow 0.51 L)ᵀ * dpow 0.51 L) *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp [dotProduct, sq]
  rw [hH.eq, jumpActive_dpow_mul] at h1
  have hle : dpow 1.02 L ≤ 1 := cfc_le_one _ L (fun t _ => by
    have h : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
    exact Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num))
  have hpsd : (1 - dpow 1.02 L).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (sub_nonneg.2 hle)
  have h2 := hpsd.dotProduct_mulVec_nonneg v
  rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub] at h2
  rw [h1]
  simpa [dotProduct, sq] using h2

/-! ### Schur tests -/

/-- Schur test: a nonnegative kernel with row and column sums at most `a` is bounded by `a` on
`ℓ²`, for the sums `∑_z K_xz w_z`. -/
private theorem jumpActive_schur {ι : Type*} [Fintype ι] (K : ι → ι → ℝ)
    (hK : ∀ x z, 0 ≤ K x z) (a : ℝ) (ha : 0 ≤ a) (hr : ∀ x, ∑ z, K x z ≤ a)
    (hc : ∀ z, ∑ x, K x z ≤ a) (w : ι → ℝ) :
    ∑ x, (∑ z, K x z * w z) ^ 2 ≤ a ^ 2 * ∑ x, w x ^ 2 := by
  have h1 : ∀ x, (∑ z, K x z * w z) ^ 2 ≤ a * ∑ z, K x z * w z ^ 2 := fun x => by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z => Real.sqrt (K x z))
      (fun z => Real.sqrt (K x z) * w z)
    simp only [← mul_assoc, Real.mul_self_sqrt (hK x _), mul_pow, Real.sq_sqrt (hK x _)] at h
    calc (∑ z, K x z * w z) ^ 2 ≤ (∑ z, K x z) * ∑ z, K x z * w z ^ 2 := h
      _ ≤ a * ∑ z, K x z * w z ^ 2 :=
          mul_le_mul_of_nonneg_right (hr x)
            (Finset.sum_nonneg fun z _ => mul_nonneg (hK x z) (sq_nonneg _))
  calc ∑ x, (∑ z, K x z * w z) ^ 2 ≤ ∑ x, a * ∑ z, K x z * w z ^ 2 :=
        Finset.sum_le_sum fun x _ => h1 x
    _ = a * ∑ z, w z ^ 2 * ∑ x, K x z := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
    _ ≤ a * ∑ z, w z ^ 2 * a := by
        gcongr with z
        exact hc z
    _ = a ^ 2 * ∑ x, w x ^ 2 := by
        rw [← Finset.sum_mul]
        ring

/-- The weighted Schur test: if `0 ≤ g_x ≤ ∑_z (y_z/y_x)K_xz w_z` then
`∑ (y_xg_x)² ≤ a² ∑ (y_xw_x)²`. -/
private theorem jumpActive_wschur {ι : Type*} [Fintype ι] (y : ι → ℝ) (hy : ∀ x, 0 < y x)
    (K : ι → ι → ℝ) (hK : ∀ x z, 0 ≤ K x z) (a : ℝ) (ha : 0 ≤ a) (hr : ∀ x, ∑ z, K x z ≤ a)
    (hc : ∀ z, ∑ x, K x z ≤ a) (g w : ι → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hgw : ∀ x, g x ≤ ∑ z, y z / y x * K x z * w z) :
    ∑ x, (y x * g x) ^ 2 ≤ a ^ 2 * ∑ x, (y x * w x) ^ 2 := by
  have h1 : ∀ x, y x * g x ≤ ∑ z, K x z * (y z * w z) := fun x => by
    calc y x * g x ≤ y x * ∑ z, y z / y x * K x z * w z :=
          mul_le_mul_of_nonneg_left (hgw x) (hy x).le
      _ = ∑ z, K x z * (y z * w z) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          field_simp [(hy x).ne']
  calc ∑ x, (y x * g x) ^ 2 ≤ ∑ x, (∑ z, K x z * (y z * w z)) ^ 2 :=
        Finset.sum_le_sum fun x _ =>
          pow_le_pow_left₀ (mul_nonneg (hy x).le (hg x)) (h1 x) 2
    _ ≤ a ^ 2 * ∑ x, (y x * w x) ^ 2 := jumpActive_schur K hK a ha hr hc _

/-- A kernel dominated by a kernel of bounded row sums is bounded at the supremum norm. -/
private theorem jumpActive_sup {ι : Type*} [Fintype ι] (T : Matrix ι ι ℂ) (b : ℝ)
    (hT : ∀ x, ∑ z, ‖T x z‖ ≤ b) (f : ι → ℂ) (x : ι) :
    ‖(T *ᵥ f) x‖ ≤ b * ⨆ z, ‖f z‖ := by
  have hS : ∀ z, ‖f z‖ ≤ ⨆ z, ‖f z‖ := fun z => le_ciSup (Finite.bddAbove_range (fun z => ‖f z‖)) z
  have hS0 : 0 ≤ ⨆ z, ‖f z‖ := Real.iSup_nonneg fun z => norm_nonneg _
  calc ‖(T *ᵥ f) x‖ = ‖∑ z, T x z * f z‖ := rfl
    _ ≤ ∑ z, ‖T x z * f z‖ := norm_sum_le _ _
    _ ≤ ∑ z, ‖T x z‖ * ⨆ z, ‖f z‖ := Finset.sum_le_sum fun z _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hS z) (norm_nonneg _)
    _ = (∑ z, ‖T x z‖) * ⨆ z, ‖f z‖ := by rw [Finset.sum_mul]
    _ ≤ b * ⨆ z, ‖f z‖ := mul_le_mul_of_nonneg_right (hT x) hS0

/-- The real version of `jumpActive_sup`. -/
private theorem jumpActive_sup_real {ι : Type*} [Fintype ι] (T : Matrix ι ι ℝ) (b : ℝ)
    (hT : ∀ x, ∑ z, |T x z| ≤ b) (f : ι → ℝ) (x : ι) :
    |(T *ᵥ f) x| ≤ b * ⨆ z, |f z| := by
  have hS : ∀ z, |f z| ≤ ⨆ z, |f z| := fun z => le_ciSup (Finite.bddAbove_range (fun z => |f z|)) z
  have hS0 : 0 ≤ ⨆ z, |f z| := Real.iSup_nonneg fun z => abs_nonneg _
  calc |(T *ᵥ f) x| = |∑ z, T x z * f z| := rfl
    _ ≤ ∑ z, |T x z * f z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z, |T x z| * ⨆ z, |f z| := Finset.sum_le_sum fun z _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hS z) (abs_nonneg _)
    _ = (∑ z, |T x z|) * ⨆ z, |f z| := by rw [Finset.sum_mul]
    _ ≤ b * ⨆ z, |f z| := mul_le_mul_of_nonneg_right (hT x) hS0

/-- `‖f‖_{L²(c)} = √(∑ c|f|²)`. -/
private theorem jumpActive_cNorm_two (c : Site l → ℝ) (f : Site l → ℂ) :
    cFieldNorm 2 c f = Real.sqrt (∑ x, c x * ‖f x‖ ^ 2) := by
  unfold cFieldNorm
  rw [Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]

/-- `‖f‖_{L²(c)} = √(∑ c|f|²)`, for real fields. -/
private theorem jumpActive_fNorm_two (c : Site l → ℝ) (f : Site l → ℝ) :
    fieldNorm 2 c f = Real.sqrt (∑ x, c x * |f x| ^ 2) := by
  unfold fieldNorm
  rw [Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]

/-! ### The sandwich `𝔥^{1/2}F𝔥^{1/2}` -/

/-- A real symmetric contraction acts as a contraction on complex vectors. -/
private theorem jumpActive_contract_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (v : ι → ℂ) :
    ∑ x, ‖((dpow 0.51 L).map Complex.ofReal *ᵥ v) x‖ ^ 2 ≤ ∑ x, ‖v x‖ ^ 2 := by
  have hre : ∀ x, (((dpow 0.51 L).map Complex.ofReal *ᵥ v) x).re =
      (dpow 0.51 L *ᵥ fun b => (v b).re) x := fun x => by
    simp [mulVec, dotProduct, Complex.re_sum]
  have him : ∀ x, (((dpow 0.51 L).map Complex.ofReal *ᵥ v) x).im =
      (dpow 0.51 L *ᵥ fun b => (v b).im) x := fun x => by
    simp [mulVec, dotProduct, Complex.im_sum]
  have h1 := jumpActive_dpow_contract L fun b => (v b).re
  have h2 := jumpActive_dpow_contract L fun b => (v b).im
  have hn : ∀ w : ι → ℂ, ∑ x, ‖w x‖ ^ 2 = (∑ x, (w x).re ^ 2) + ∑ x, (w x).im ^ 2 := fun w => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hn, hn v]
  simp only [hre, him]
  linarith

/-- The diagonal entry `(𝔥^{1/2}𝔥^{1/2})_xx = ∑_b (𝔥^{1/2})_xb²`. -/
private theorem jumpActive_dpow_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (x : ι) : ∑ b, dpow 0.51 L x b ^ 2 = dpow 1.02 L x x := by
  rw [← jumpActive_dpow_mul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sq, ← (jumpActive_dpow_symm L 0.51).apply b x]

/-- The column of the sandwich `𝔥^{1/2}F𝔥^{1/2}`: the squared column norm and the squared entries
are bounded by the diagonal entries of `𝔥`. -/
private theorem jumpActive_sandwich {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (F : Matrix ι ι ℂ) (φ : ℝ)
    (hF : ∀ f : ι → ℂ, ∑ x, ‖(F *ᵥ f) x‖ ^ 2 ≤ φ ^ 2 * ∑ x, ‖f x‖ ^ 2) (x : ι) :
    (∑ z, ‖((dpow 0.51 L).map Complex.ofReal * F * (dpow 0.51 L).map Complex.ofReal) z x‖ ^ 2 ≤
      φ ^ 2 * dpow 1.02 L x x) ∧
    ∀ z, ‖((dpow 0.51 L).map Complex.ofReal * F * (dpow 0.51 L).map Complex.ofReal) z x‖ ^ 2 ≤
      φ ^ 2 * dpow 1.02 L x x * dpow 1.02 L z z := by
  set q : ι → ℂ := fun b => ((dpow 0.51 L b x : ℝ) : ℂ) with hq
  have hqn : ∑ b, ‖q b‖ ^ 2 = dpow 1.02 L x x := by
    rw [← jumpActive_dpow_diag L x]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hq, Complex.norm_real, Real.norm_eq_abs, sq_abs, (jumpActive_dpow_symm L 0.51).apply b x]
  have hcol : ∀ z, ((dpow 0.51 L).map Complex.ofReal * F * (dpow 0.51 L).map Complex.ofReal) z x =
      ((dpow 0.51 L).map Complex.ofReal *ᵥ (F *ᵥ q)) z := fun z => by
    rw [mulVec_mulVec, Matrix.mul_apply, mulVec, dotProduct]
    rfl
  have hFq : ∑ a, ‖(F *ᵥ q) a‖ ^ 2 ≤ φ ^ 2 * dpow 1.02 L x x := by
    calc ∑ a, ‖(F *ᵥ q) a‖ ^ 2 ≤ φ ^ 2 * ∑ b, ‖q b‖ ^ 2 := hF q
      _ = φ ^ 2 * dpow 1.02 L x x := by rw [hqn]
  refine ⟨?_, fun z => ?_⟩
  · simp only [hcol]
    exact (jumpActive_contract_complex L (F *ᵥ q)).trans hFq
  · rw [hcol]
    have hCS : ‖((dpow 0.51 L).map Complex.ofReal *ᵥ (F *ᵥ q)) z‖ ^ 2 ≤
        (∑ b, dpow 0.51 L z b ^ 2) * ∑ b, ‖(F *ᵥ q) b‖ ^ 2 := by
      calc ‖((dpow 0.51 L).map Complex.ofReal *ᵥ (F *ᵥ q)) z‖ ^ 2
          ≤ (∑ b, |dpow 0.51 L z b| * ‖(F *ᵥ q) b‖) ^ 2 := by
            refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            calc ‖((dpow 0.51 L).map Complex.ofReal *ᵥ (F *ᵥ q)) z‖
                = ‖∑ b, ((dpow 0.51 L z b : ℝ) : ℂ) * (F *ᵥ q) b‖ := rfl
              _ ≤ ∑ b, ‖((dpow 0.51 L z b : ℝ) : ℂ) * (F *ᵥ q) b‖ := norm_sum_le _ _
              _ = ∑ b, |dpow 0.51 L z b| * ‖(F *ᵥ q) b‖ := by
                  refine Finset.sum_congr rfl fun b _ => ?_
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (∑ b, |dpow 0.51 L z b| ^ 2) * ∑ b, ‖(F *ᵥ q) b‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = (∑ b, dpow 0.51 L z b ^ 2) * ∑ b, ‖(F *ᵥ q) b‖ ^ 2 := by
            simp only [sq_abs]
    rw [jumpActive_dpow_diag L z] at hCS
    calc _ ≤ dpow 1.02 L z z * ∑ b, ‖(F *ᵥ q) b‖ ^ 2 := hCS
      _ ≤ dpow 1.02 L z z * (φ ^ 2 * dpow 1.02 L x x) :=
          mul_le_mul_of_nonneg_left hFq (by
            rw [← jumpActive_dpow_diag L z]
            exact Finset.sum_nonneg fun b _ => sq_nonneg _)
      _ = φ ^ 2 * dpow 1.02 L x x * dpow 1.02 L z z := by ring

/-! ### Stochasticity of the incoming state -/

/-- `C` is symmetric when `C⁻¹ = L − i` with `L` symmetric. -/
private theorem jumpActive_C_symm (d : RespData l)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (a b : Site l) : d.C a b = d.C b a := by
  have hA : ((realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))ᵀ =
      (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) := by
    rw [transpose_sub, transpose_smul, transpose_one, ← Matrix.transpose_map, hL.eq]
  have h : d.Cᵀ = d.C := by
    rw [← jumpActive_res d hroot, CommonJump.resolvent, transpose_nonsing_inv, hA]
  exact (congrFun (congrFun h a) b).symm

/-- `∑_z |C_xz|² = Im C_xx` for `C⁻¹ = L − i` with `L` symmetric (the identity
`C − C* = 2iCC*`). -/
private theorem jumpActive_stoch_C (d : RespData l)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (x : Site l) : ∑ z, ‖d.C x z‖ ^ 2 = (d.C x x).im := by
  have hdet := jumpActive_isUnit d hroot
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Site l) (Site l) ℂ, A =
    (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) := ⟨_, rfl⟩
  rw [← hA] at hroot
  have hCA : d.C * A = 1 := by
    rw [← hroot]
    exact Matrix.mul_nonsing_inv _ hdet
  have hAH : Aᴴ = (realL d).map Complex.ofReal + Complex.I • (1 : Matrix (Site l) (Site l) ℂ) := by
    ext a b
    simp only [hA, conjTranspose_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, star_sub, star_mul', Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I]
    rw [hL.apply a b]
    by_cases h : a = b
    · subst h
      simp
    · simp [h, Ne.symm h]
  have hAC : Aᴴ * d.Cᴴ = 1 := by rw [← conjTranspose_mul, hCA, conjTranspose_one]
  have hdiff : A - Aᴴ = (-2 * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ) := by
    rw [hAH, hA]
    ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have key : d.Cᴴ - d.C = (-2 * Complex.I) • (d.C * d.Cᴴ) := by
    calc d.Cᴴ - d.C = d.C * A * d.Cᴴ - d.C * (Aᴴ * d.Cᴴ) := by
          rw [hCA, hAC, Matrix.one_mul, Matrix.mul_one]
      _ = d.C * (A - Aᴴ) * d.Cᴴ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc d.C Aᴴ d.Cᴴ]
      _ = (-2 * Complex.I) • (d.C * d.Cᴴ) := by
          rw [hdiff, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hx := congrFun (congrFun key x) x
  have hdx : (d.C * d.Cᴴ) x x = ((∑ z, ‖d.C x z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply]
    push_cast
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  rw [Matrix.sub_apply, conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, hdx,
    Complex.star_def] at hx
  have him := congrArg Complex.im hx
  simp only [Complex.sub_im, Complex.conj_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im] at him
  norm_num at him
  linarith

/-- `‖C_xz‖² = β²y_xy_z‖G_xz‖²`. -/
private theorem jumpActive_norm_C (d : RespData l) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (x z : Site l) : ‖d.C x z‖ ^ 2 = d.β ^ 2 * d.y x * d.y z * ‖d.G x z‖ ^ 2 := by
  simp only [RespData.C, Matrix.of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hβ, abs_of_pos (Real.sqrt_pos.2 (hy x)), abs_of_pos (Real.sqrt_pos.2 (hy z))]
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hy x).le, Real.sq_sqrt (hy z).le]
  ring

/-- Stochasticity: `β ∑_z |G_xz|²y_z = y_x` at a positive solution with `ν = diag G`. -/
private theorem jumpActive_stoch_G (d : RespData l) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (hdiag : ∀ x, d.ν x = d.G x x) (x : Site l) :
    d.β * ∑ z, ‖d.G x z‖ ^ 2 * d.y z = d.y x := by
  have h1 := jumpActive_stoch_C d hroot hL x
  have h2 : (d.C x x).im = d.β * d.y x ^ 2 := by
    rw [jumpActive_Cdiag d hy hdiag x]
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    have : (d.ν x).im = d.y x := rfl
    simp [this]
    ring
  rw [h2] at h1
  simp only [jumpActive_norm_C d hβ hy x] at h1
  have hx := hy x
  have hsum : ∑ z, d.β ^ 2 * d.y x * d.y z * ‖d.G x z‖ ^ 2 =
      d.β ^ 2 * d.y x * ∑ z, ‖d.G x z‖ ^ 2 * d.y z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  rw [hsum] at h1
  have hβx : 0 < d.β * d.y x := mul_pos hβ hx
  have : d.β * d.y x * (d.β * ∑ z, ‖d.G x z‖ ^ 2 * d.y z) = d.β * d.y x * d.y x := by
    linear_combination h1
  exact mul_left_cancel₀ hβx.ne' this

/-! ### Row sums of the change of `Q` -/

/-- `β ∑_z |G_xz|² ≤ C²` from stochasticity and `C⁻¹ ≤ y ≤ C`. -/
private theorem jumpActive_gamma {ι : Type*} [Fintype ι] (β C : ℝ) (hβ : 0 < β) (hC : 0 < C)
    (G : ι → ℂ) (y : ι → ℝ) (hy : ∀ z, C⁻¹ ≤ y z) (Y : ℝ) (hY : Y ≤ C)
    (hst : β * ∑ z, ‖G z‖ ^ 2 * y z = Y) : β * ∑ z, ‖G z‖ ^ 2 ≤ C ^ 2 := by
  have h1 : C⁻¹ * (β * ∑ z, ‖G z‖ ^ 2) ≤ Y := by
    rw [← hst, ← mul_assoc, mul_comm C⁻¹ β, mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) hβ.le
    calc C⁻¹ * ‖G z‖ ^ 2 = ‖G z‖ ^ 2 * C⁻¹ := mul_comm _ _
      _ ≤ ‖G z‖ ^ 2 * y z := mul_le_mul_of_nonneg_left (hy z) (sq_nonneg _)
  have h2 : β * ∑ z, ‖G z‖ ^ 2 ≤ C * Y := by
    have := mul_le_mul_of_nonneg_left h1 hC.le
    rwa [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at this
  calc β * ∑ z, ‖G z‖ ^ 2 ≤ C * Y := h2
    _ ≤ C * C := mul_le_mul_of_nonneg_left hY hC.le
    _ = C ^ 2 := by ring

/-- The row sum of `|βG'² − βG²|`: Cauchy–Schwarz against the stochastic row. -/
private theorem jumpActive_dQ_row {ι : Type*} [Fintype ι] (β C φ K₂ : ℝ) (hβ : 0 < β)
    (hK₂ : 0 ≤ K₂) (hφ : 0 ≤ φ) (hφ2 : φ ≤ 2) (G G' : ι → ℂ)
    (hΓ : β * ∑ z, ‖G z‖ ^ 2 ≤ C ^ 2) (hrow : β * ∑ z, ‖G' z - G z‖ ^ 2 ≤ K₂ * φ ^ 2) :
    ∑ z, ‖β * G' z ^ 2 - β * G z ^ 2‖ ≤ 3 * (C ^ 2 + K₂) * φ := by
  have h0 : ∀ z, ‖β * G' z ^ 2 - β * G z ^ 2‖ ≤
      β * (2 * (‖G' z - G z‖ * ‖G z‖) + ‖G' z - G z‖ ^ 2) := by
    intro z
    have e : β * G' z ^ 2 - β * G z ^ 2 =
        (β : ℂ) * ((G' z - G z) * (2 * G z + (G' z - G z))) := by ring
    rw [e, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ]
    refine mul_le_mul_of_nonneg_left ?_ hβ.le
    have h2 : ‖2 * G z + (G' z - G z)‖ ≤ 2 * ‖G z‖ + ‖G' z - G z‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      simp
    calc ‖G' z - G z‖ * ‖2 * G z + (G' z - G z)‖
        ≤ ‖G' z - G z‖ * (2 * ‖G z‖ + ‖G' z - G z‖) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = 2 * (‖G' z - G z‖ * ‖G z‖) + ‖G' z - G z‖ ^ 2 := by ring
  set S₁ : ℝ := β * ∑ z, ‖G' z - G z‖ * ‖G z‖ with hS₁
  set D2 : ℝ := β * ∑ z, ‖G' z - G z‖ ^ 2 with hD2
  have hS₁0 : 0 ≤ S₁ := mul_nonneg hβ.le (Finset.sum_nonneg fun z _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hCS : S₁ ^ 2 ≤ D2 * (β * ∑ z, ‖G z‖ ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z => ‖G' z - G z‖) (fun z => ‖G z‖)
    calc S₁ ^ 2 = β ^ 2 * (∑ z, ‖G' z - G z‖ * ‖G z‖) ^ 2 := by rw [hS₁]; ring
      _ ≤ β ^ 2 * ((∑ z, ‖G' z - G z‖ ^ 2) * ∑ z, ‖G z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = D2 * (β * ∑ z, ‖G z‖ ^ 2) := by rw [hD2]; ring
  have hD2n : 0 ≤ D2 := mul_nonneg hβ.le (Finset.sum_nonneg fun z _ => sq_nonneg _)
  have hΓ0 : 0 ≤ β * ∑ z, ‖G z‖ ^ 2 := mul_nonneg hβ.le (Finset.sum_nonneg fun z _ => sq_nonneg _)
  have hS₁2 : S₁ ^ 2 ≤ (φ * (C ^ 2 + K₂) / 2) ^ 2 := by
    calc S₁ ^ 2 ≤ D2 * (β * ∑ z, ‖G z‖ ^ 2) := hCS
      _ ≤ (K₂ * φ ^ 2) * C ^ 2 := mul_le_mul hrow hΓ hΓ0 (by positivity)
      _ ≤ (φ * (C ^ 2 + K₂) / 2) ^ 2 := by nlinarith [sq_nonneg (φ * (C ^ 2 - K₂))]
  have hS₁le : S₁ ≤ φ * (C ^ 2 + K₂) / 2 :=
    le_of_sq_le_sq hS₁2 (by positivity)
  calc ∑ z, ‖β * G' z ^ 2 - β * G z ^ 2‖
      ≤ ∑ z, β * (2 * (‖G' z - G z‖ * ‖G z‖) + ‖G' z - G z‖ ^ 2) :=
        Finset.sum_le_sum fun z _ => h0 z
    _ = 2 * S₁ + D2 := by
        rw [hS₁, hD2]
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
    _ ≤ φ * (C ^ 2 + K₂) + K₂ * φ ^ 2 := by linarith
    _ ≤ 3 * (C ^ 2 + K₂) * φ := by nlinarith [sq_nonneg C, mul_nonneg hK₂ hφ]

/-- Pointwise domination of the change of `𝒬`: the ratio `ρ = s_z/s_x` of the new
normalizations enters as `Q'ρ − Q = (Q' − Q)ρ + Q(ρ − 1)`. -/
private theorem jumpActive_Qd_dom (β r ρ t : ℝ) (G' G : ℂ) (hr : 0 < r) (hρ : |ρ| ≤ 3)
    (hρ1 : |ρ - 1| ≤ 4 * t) (hβ : 0 < β) :
    ‖(β : ℂ) * G' ^ 2 * ((r * ρ : ℝ) : ℂ) - (β : ℂ) * G ^ 2 * (r : ℂ)‖ ≤
      r * (3 * ‖(β : ℂ) * G' ^ 2 - (β : ℂ) * G ^ 2‖ + 4 * t * (β * ‖G‖ ^ 2)) := by
  have e : (β : ℂ) * G' ^ 2 * ((r * ρ : ℝ) : ℂ) - (β : ℂ) * G ^ 2 * (r : ℂ) =
      (r : ℂ) * (((β : ℂ) * G' ^ 2 - (β : ℂ) * G ^ 2) * (ρ : ℂ) +
        (β : ℂ) * G ^ 2 * ((ρ : ℂ) - 1)) := by
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  refine mul_le_mul_of_nonneg_left ?_ hr.le
  have hB : ‖(β : ℂ) * G ^ 2‖ = β * ‖G‖ ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ]
  have hA0 := norm_nonneg ((β : ℂ) * G' ^ 2 - (β : ℂ) * G ^ 2)
  have hB0 : 0 ≤ β * ‖G‖ ^ 2 := by positivity
  calc ‖((β : ℂ) * G' ^ 2 - (β : ℂ) * G ^ 2) * (ρ : ℂ) + (β : ℂ) * G ^ 2 * ((ρ : ℂ) - 1)‖
      ≤ ‖((β : ℂ) * G' ^ 2 - (β : ℂ) * G ^ 2) * (ρ : ℂ)‖ +
        ‖(β : ℂ) * G ^ 2 * ((ρ : ℂ) - 1)‖ := norm_add_le _ _
    _ = ‖(β : ℂ) * G' ^ 2 - (β : ℂ) * G ^ 2‖ * |ρ| + β * ‖G‖ ^ 2 * |ρ - 1| := by
        rw [norm_mul, norm_mul, hB, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_one,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖(β : ℂ) * G' ^ 2 - (β : ℂ) * G ^ 2‖ * 3 + β * ‖G‖ ^ 2 * (4 * t) :=
        add_le_add (mul_le_mul_of_nonneg_left hρ hA0) (mul_le_mul_of_nonneg_left hρ1 hB0)
    _ = 3 * ‖(β : ℂ) * G' ^ 2 - (β : ℂ) * G ^ 2‖ + 4 * t * (β * ‖G‖ ^ 2) := by ring

/-- The weighted `L²` bound from a dominated kernel: with `c = hy²`,
`‖Tf‖_{L²(c)} ≤ a‖f‖_{L²(c)}` when `|(Tf)_x| ≤ ∑_z (y_z/y_x)K_xz|f_z|`. -/
private theorem jumpActive_l2 {ι : Type*} [Fintype ι] (c y : ι → ℝ) (h : ℝ) (hh : 0 ≤ h)
    (hc : ∀ x, c x = h * y x ^ 2) (hy : ∀ x, 0 < y x) (K : ι → ι → ℝ)
    (hK : ∀ x z, 0 ≤ K x z) (a : ℝ) (ha : 0 ≤ a) (hr : ∀ x, ∑ z, K x z ≤ a)
    (hcol : ∀ z, ∑ x, K x z ≤ a) (g w : ι → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hgw : ∀ x, g x ≤ ∑ z, y z / y x * K x z * w z) :
    Real.sqrt (∑ x, c x * g x ^ 2) ≤ a * Real.sqrt (∑ x, c x * w x ^ 2) := by
  have h1 := jumpActive_wschur y hy K hK a ha hr hcol g w hg hgw
  have e : ∀ v : ι → ℝ, ∑ x, c x * v x ^ 2 = h * ∑ x, (y x * v x) ^ 2 := fun v => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hc x]
    ring
  rw [e g, e w]
  calc Real.sqrt (h * ∑ x, (y x * g x) ^ 2)
      ≤ Real.sqrt (a ^ 2 * (h * ∑ x, (y x * w x) ^ 2)) := by
        refine Real.sqrt_le_sqrt ?_
        calc h * ∑ x, (y x * g x) ^ 2 ≤ h * (a ^ 2 * ∑ x, (y x * w x) ^ 2) :=
              mul_le_mul_of_nonneg_left h1 hh
          _ = a ^ 2 * (h * ∑ x, (y x * w x) ^ 2) := by ring
    _ = a * Real.sqrt (h * ∑ x, (y x * w x) ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

/-- `𝒫 = |𝒬|`: the field kernel `|C_xz|²/(Kc_x)` is the entrywise modulus of `𝒬_xz = βG_xz²y_z/y_x`
at a state with `𝔪, β, y > 0`. -/
private theorem jumpActive_pKer_eq (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ x, 0 < d.y x) (x z : Site l) : pKer d x z = ‖d.Qd x z‖ := by
  have hyx := hy x
  have hyz := hy z
  have hh : d.h = d.β / d.m := rfl
  have hn : ‖d.Qd x z‖ = d.β * ‖d.G x z‖ ^ 2 * (d.y z / d.y x) := by
    simp only [RespData.Qd, Matrix.of_apply, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hβ, abs_of_pos (div_pos hyz hyx)]
  rw [hn]
  simp only [pKer, Matrix.of_apply, RespData.P, RespData.D, RespData.mass,
    jumpActive_norm_C d hβ hy x z, hh]
  have hG : 0 ≤ ‖d.G x z‖ ^ 2 := sq_nonneg _
  field_simp

/-- The sum of the row of a kernel dominated by `(y_z/y_x)K_xz`. -/
private theorem jumpActive_ratio_le (C : ℝ) (hC : 0 < C) (yx yz : ℝ) (hx : C⁻¹ ≤ yx) (hz : yz ≤ C) :
    yz / yx ≤ C ^ 2 := by
  have hCi : 0 < C⁻¹ := inv_pos.2 hC
  have hyx : 0 < yx := lt_of_lt_of_le hCi hx
  rw [div_le_iff₀ hyx]
  calc yz ≤ C := hz
    _ = C ^ 2 * C⁻¹ := by field_simp
    _ ≤ C ^ 2 * yx := mul_le_mul_of_nonneg_left hx (sq_nonneg C)

/-- The analytic core of lines 2–3 of (15.3) [co:active]: from the entry bound and the row bound of
`G⁺ − G`, the stochasticity of `G`, symmetry and the change `y⁺ = ys` of the normalization with
`|s − 1| ≤ t ≤ 1/2`. -/
private theorem jumpActive_core (d d' : RespData l) (C φ t k₁ K₂ a ξ : ℝ) (s : Site l → ℝ)
    (hC : 0 < C) (hm : 0 < d.m) (hm' : d'.m = d.m) (hβ : 0 < d.β) (hβ' : d'.β = d.β)
    (hy : ∀ x, C⁻¹ ≤ d.y x ∧ d.y x ≤ C) (hy' : ∀ x, d'.y x = d.y x * s x)
    (hs : ∀ x, |s x - 1| ≤ t) (ht : 0 ≤ t) (ht2 : t ≤ 1 / 2)
    (hφ : 0 ≤ φ) (hφ2 : φ ≤ 2) (hK₂ : 0 ≤ K₂)
    (hGs : ∀ x z, d.G x z = d.G z x) (hGs' : ∀ x z, d'.G x z = d'.G z x)
    (hst : ∀ x, d.β * ∑ z, ‖d.G x z‖ ^ 2 * d.y z = d.y x)
    (hent : ∀ x z, ‖d'.G x z - d.G x z‖ ≤ k₁ * φ)
    (hrow : ∀ x, d.β * ∑ z, ‖d'.G x z - d.G x z‖ ^ 2 ≤ K₂ * φ ^ 2)
    (ha : 3 * (3 * (C ^ 2 + K₂) * φ) + 4 * C ^ 2 * t ≤ a)
    (hξ1 : k₁ * φ + 3 * (C ^ 2 + K₂) * φ ≤ ξ) (hξ2 : a + a ≤ ξ)
    (hξ3 : C ^ 2 * a + C ^ 2 * a ≤ ξ) :
    JumpActiveKer' d d' ξ := by
  classical
  have hCi : 0 < C⁻¹ := inv_pos.2 hC
  have hy0 : ∀ x, 0 < d.y x := fun x => lt_of_lt_of_le hCi (hy x).1
  have hs2 : ∀ x, |s x - 1| ≤ 1 / 2 := fun x => (hs x).trans ht2
  have hs_lo : ∀ x, 1 / 2 ≤ s x := fun x => by
    have := (abs_le.1 (hs2 x)).1
    linarith
  have hs_hi : ∀ x, s x ≤ 3 / 2 := fun x => by
    have := (abs_le.1 (hs2 x)).2
    linarith
  have hs0 : ∀ x, 0 < s x := fun x => lt_of_lt_of_le (by norm_num) (hs_lo x)
  have hy'0 : ∀ x, 0 < d'.y x := fun x => by rw [hy' x]; exact mul_pos (hy0 x) (hs0 x)
  have hρ : ∀ x z, |s z / s x| ≤ 3 := fun x z => by
    rw [abs_of_pos (div_pos (hs0 z) (hs0 x)), div_le_iff₀ (hs0 x)]
    linarith [hs_hi z, hs_lo x]
  have hρ1 : ∀ x z, |s z / s x - 1| ≤ 4 * t := fun x z => by
    have e : s z / s x - 1 = (s z - s x) / s x := by field_simp [(hs0 x).ne']
    rw [e, abs_div, abs_of_pos (hs0 x), div_le_iff₀ (hs0 x)]
    have h1 := abs_le.1 (hs x)
    have h2 := abs_le.1 (hs z)
    rw [abs_le]
    constructor <;> nlinarith [hs_lo x]
  have hh : 0 ≤ d.h := div_nonneg hβ.le hm.le
  have hΓ : ∀ x, d.β * ∑ z, ‖d.G x z‖ ^ 2 ≤ C ^ 2 := fun x =>
    jumpActive_gamma d.β C hβ hC (fun z => d.G x z) (fun z => d.y z) (fun z => (hy z).1)
      (d.y x) (hy x).2 (hst x)
  -- the kernels
  set Dq : Site l → Site l → ℝ := fun x z =>
    ‖(d.β : ℂ) * d'.G x z ^ 2 - (d.β : ℂ) * d.G x z ^ 2‖ with hDq
  have hDq0 : ∀ x z, 0 ≤ Dq x z := fun x z => norm_nonneg _
  have hDq_symm : ∀ x z, Dq x z = Dq z x := fun x z => by
    simp only [hDq, hGs x z, hGs' x z]
  have hDq_row : ∀ x, ∑ z, Dq x z ≤ 3 * (C ^ 2 + K₂) * φ := fun x =>
    jumpActive_dQ_row d.β C φ K₂ hβ hK₂ hφ hφ2 (fun z => d.G x z) (fun z => d'.G x z) (hΓ x)
      (hrow x)
  have hDq_col : ∀ z, ∑ x, Dq x z ≤ 3 * (C ^ 2 + K₂) * φ := fun z => by
    simp only [hDq_symm _ z]
    exact hDq_row z
  set Kk : Site l → Site l → ℝ := fun x z =>
    3 * Dq x z + 4 * t * (d.β * ‖d.G x z‖ ^ 2) with hKk
  have hKk0 : ∀ x z, 0 ≤ Kk x z := fun x z => by
    have := hDq0 x z
    simp only [hKk]
    positivity
  have hKk_symm : ∀ x z, Kk x z = Kk z x := fun x z => by
    simp only [hKk, hDq_symm x z, hGs x z]
  have hKk_row : ∀ x, ∑ z, Kk x z ≤ a := fun x => by
    calc ∑ z, Kk x z = 3 * (∑ z, Dq x z) + 4 * t * (d.β * ∑ z, ‖d.G x z‖ ^ 2) := by
          simp only [hKk, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 3 * (3 * (C ^ 2 + K₂) * φ) + 4 * t * C ^ 2 := by
          gcongr
          · exact hDq_row x
          · exact hΓ x
      _ ≤ a := by linarith
  have hKk_col : ∀ z, ∑ x, Kk x z ≤ a := fun z => by
    simp only [hKk_symm _ z]
    exact hKk_row z
  have ha0 : 0 ≤ a := by
    calc (0 : ℝ) ≤ 3 * (3 * (C ^ 2 + K₂) * φ) + 4 * C ^ 2 * t := by positivity
      _ ≤ a := ha
  -- the domination of the change of `𝒬`
  have hdom : ∀ x z, ‖(d'.Qd - d.Qd) x z‖ ≤ d.y z / d.y x * Kk x z := fun x z => by
    have e : (d'.Qd - d.Qd) x z = (d.β : ℂ) * d'.G x z ^ 2 *
        (((d.y z / d.y x) * (s z / s x) : ℝ) : ℂ) -
        (d.β : ℂ) * d.G x z ^ 2 * ((d.y z / d.y x : ℝ) : ℂ) := by
      simp only [Matrix.sub_apply, RespData.Qd, Matrix.of_apply, hβ', hy']
      congr 3
      field_simp [(hy0 x).ne', (hy0 z).ne', (hs0 x).ne', (hs0 z).ne']
    rw [e]
    exact jumpActive_Qd_dom d.β (d.y z / d.y x) (s z / s x) t (d'.G x z) (d.G x z)
      (div_pos (hy0 z) (hy0 x)) (hρ x z) (hρ1 x z) hβ
  have hdomP : ∀ x z, |(pKer d' - pKer d) x z| ≤ d.y z / d.y x * Kk x z := fun x z => by
    have h1 := jumpActive_pKer_eq d' (hm'.symm ▸ hm) (hβ'.symm ▸ hβ) hy'0 x z
    have h2 := jumpActive_pKer_eq d hm hβ hy0 x z
    have h3 := hdom x z
    rw [Matrix.sub_apply] at h3
    rw [Matrix.sub_apply, h1, h2]
    exact (abs_norm_sub_norm_le _ _).trans h3
  -- row sums of the dominated kernels
  have hrat : ∀ x z, d.y z / d.y x ≤ C ^ 2 := fun x z =>
    jumpActive_ratio_le C hC _ _ (hy x).1 (hy z).2
  have hrowQ : ∀ x, ∑ z, ‖(d'.Qd - d.Qd) x z‖ ≤ C ^ 2 * a := fun x => by
    calc ∑ z, ‖(d'.Qd - d.Qd) x z‖ ≤ ∑ z, C ^ 2 * Kk x z :=
          Finset.sum_le_sum fun z _ =>
            (hdom x z).trans (mul_le_mul_of_nonneg_right (hrat x z) (hKk0 x z))
      _ = C ^ 2 * ∑ z, Kk x z := by rw [Finset.mul_sum]
      _ ≤ C ^ 2 * a := mul_le_mul_of_nonneg_left (hKk_row x) (sq_nonneg C)
  have hrowP : ∀ x, ∑ z, |(pKer d' - pKer d) x z| ≤ C ^ 2 * a := fun x => by
    calc ∑ z, |(pKer d' - pKer d) x z| ≤ ∑ z, C ^ 2 * Kk x z :=
          Finset.sum_le_sum fun z _ =>
            (hdomP x z).trans (mul_le_mul_of_nonneg_right (hrat x z) (hKk0 x z))
      _ = C ^ 2 * ∑ z, Kk x z := by rw [Finset.mul_sum]
      _ ≤ C ^ 2 * a := mul_le_mul_of_nonneg_left (hKk_row x) (sq_nonneg C)
  refine ⟨⟨k₁ * φ, 3 * (C ^ 2 + K₂) * φ, hξ1, by positivity, hent, ?_⟩,
    ⟨a, a, hξ2, ?_, ?_⟩, ⟨C ^ 2 * a, C ^ 2 * a, hξ3, ?_, ?_⟩⟩
  · -- the operator norm of `Q⁺ − Q`
    intro v
    have hΛ : 0 ≤ 3 * (C ^ 2 + K₂) * φ := by positivity
    have h1 := jumpActive_schur Dq hDq0 _ hΛ hDq_row hDq_col (fun z => ‖v z‖)
    calc ∑ x, ‖((analyticQ d'.G d'.β - analyticQ d.G d.β) *ᵥ v) x‖ ^ 2
        ≤ ∑ x, (∑ z, Dq x z * ‖v z‖) ^ 2 := by
          refine Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          calc ‖((analyticQ d'.G d'.β - analyticQ d.G d.β) *ᵥ v) x‖
              ≤ ∑ z, ‖(analyticQ d'.G d'.β - analyticQ d.G d.β) x z * v z‖ := norm_sum_le _ _
            _ = ∑ z, Dq x z * ‖v z‖ := by
                refine Finset.sum_congr rfl fun z _ => ?_
                rw [norm_mul]
                simp only [Matrix.sub_apply, analyticQ, Matrix.of_apply, hβ', hDq]
      _ ≤ (3 * (C ^ 2 + K₂) * φ) ^ 2 * ∑ x, ‖v x‖ ^ 2 := h1
  · -- `L²(c)` of `𝒬⁺ − 𝒬`
    intro f
    rw [jumpActive_cNorm_two, jumpActive_cNorm_two]
    refine jumpActive_l2 d.mass d.y d.h hh (fun x => rfl) hy0 Kk hKk0 a ha0 hKk_row hKk_col _
      (fun z => ‖f z‖) (fun x => norm_nonneg _) (fun x => ?_)
    calc ‖((d'.Qd - d.Qd) *ᵥ f) x‖ ≤ ∑ z, ‖(d'.Qd - d.Qd) x z * f z‖ := norm_sum_le _ _
      _ ≤ ∑ z, d.y z / d.y x * Kk x z * ‖f z‖ := Finset.sum_le_sum fun z _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hdom x z) (norm_nonneg _)
  · -- `L²(c)` of `𝒫⁺ − 𝒫`
    intro f
    rw [jumpActive_fNorm_two, jumpActive_fNorm_two]
    refine jumpActive_l2 d.mass d.y d.h hh (fun x => rfl) hy0 Kk hKk0 a ha0 hKk_row hKk_col _
      (fun z => |f z|) (fun x => abs_nonneg _) (fun x => ?_)
    calc |((pKer d' - pKer d) *ᵥ f) x| ≤ ∑ z, |(pKer d' - pKer d) x z * f z| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z, d.y z / d.y x * Kk x z * |f z| := Finset.sum_le_sum fun z _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hdomP x z) (abs_nonneg _)
  · exact jumpActive_sup _ _ hrowQ
  · exact jumpActive_sup_real _ _ hrowP

/-- The pencil depends on `(J, Φ)` only through `JΦJᵀ`. -/
private theorem jumpActive_pencil_eq (L J Φ M : Matrix (Site l) (Site l) ℝ) (hM : M = J * Φ * Jᵀ)
    (v : Site l → ℂ) : CommonJump.pencil L J Φ v = CommonJump.pencil L 1 M v := by
  subst hM
  simp [CommonJump.pencil]

/-- The diagonal map depends on `(J, Φ)` only through `JΦJᵀ`. -/
private theorem jumpActive_fieldMap_eq (L J Φ M : Matrix (Site l) (Site l) ℝ)
    (hM : M = J * Φ * Jᵀ) (w : Site l → ℝ) (v : Site l → ℂ) :
    fieldMap L J Φ w v = fieldMap L 1 M w v := by
  unfold CommonJump.fieldMap
  rw [jumpActive_pencil_eq L J Φ M hM v]

/-- The pencil of a symmetric `L` and symmetric correction is symmetric. -/
private theorem jumpActive_pencil_symm (L Φ' : Matrix (Site l) (Site l) ℝ) (hL : L.IsSymm)
    (hΦ : Φ'.IsSymm) (u : Site l → ℂ) :
    (CommonJump.pencil L 1 Φ' u)ᵀ = CommonJump.pencil L 1 Φ' u := by
  unfold CommonJump.pencil
  simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, transpose_sub, transpose_add,
    transpose_smul, ← Matrix.transpose_map, hL.eq, hΦ.eq, diagonal_transpose]

/-- `JΦJᵀ` is symmetric for a symmetric `Φ`. -/
private theorem jumpActive_JΦJ_symm (J Φ : Matrix (Site l) (Site l) ℝ) (hΦ : Φ.IsSymm) :
    (J * Φ * Jᵀ).IsSymm := by
  unfold Matrix.IsSymm
  rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, hΦ.eq, Matrix.mul_assoc]

/-- The diagonal entries of the legs identity: `r_x² βy_x = 1`. -/
private theorem jumpActive_rinv_sq (d : RespData l) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (x : Site l) : jumpRinv d x ^ 2 * (d.β * d.y x) = 1 := by
  simp only [jumpRinv]
  rw [inv_pow, Real.sq_sqrt (mul_pos hβ (hy x)).le]
  exact inv_mul_cancel₀ (mul_pos hβ (hy x)).ne'

/-- The scalar form of the entry bound: `r_xr_z N ≤ c₇Cφ` from `N² ≤ φ²H_zzH_xx` with
`H_xx ≤ c₇βy_x²` and `r²βy = 1`. -/
private theorem jumpActive_entry_real (β C c7 φ yx yz rx rz N Hxx Hzz : ℝ)
    (hrx : rx ^ 2 * (β * yx) = 1)
    (hrz : rz ^ 2 * (β * yz) = 1) (hyx : yx ≤ C) (hyz : yz ≤ C) (hyz0 : 0 < yz)
    (hHx0 : 0 ≤ Hxx) (hHx : Hxx ≤ c7 * (β * yx ^ 2))
    (hHz : Hzz ≤ c7 * (β * yz ^ 2)) (hN : N ^ 2 ≤ φ ^ 2 * Hzz * Hxx) (hc7 : 0 ≤ c7) (hβ : 0 < β)
    (hφ : 0 ≤ φ) (hC : 0 ≤ C) :
    rx * N * rz ≤ c7 * C * φ := by
  have h1 : (rx * N * rz) ^ 2 ≤ (c7 * C * φ) ^ 2 := by
    calc (rx * N * rz) ^ 2 = rx ^ 2 * rz ^ 2 * N ^ 2 := by ring
      _ ≤ rx ^ 2 * rz ^ 2 * (φ ^ 2 * Hzz * Hxx) := by gcongr
      _ ≤ rx ^ 2 * rz ^ 2 * (φ ^ 2 * (c7 * (β * yz ^ 2)) * (c7 * (β * yx ^ 2))) := by gcongr
      _ = φ ^ 2 * c7 ^ 2 * ((rx ^ 2 * (β * yx)) * (rz ^ 2 * (β * yz))) * (yx * yz) := by ring
      _ = φ ^ 2 * c7 ^ 2 * (yx * yz) := by rw [hrx, hrz]; ring
      _ ≤ φ ^ 2 * c7 ^ 2 * (C * C) := by gcongr
      _ = (c7 * C * φ) ^ 2 := by ring
  exact le_of_sq_le_sq h1 (by positivity)

/-- The scalar form of the row bound: `β∑_z(r_zN_zr_x)² ≤ C²c₇φ²`. -/
private theorem jumpActive_row_real {ι : Type*} [Fintype ι] (β C c7 φ yx rx Hxx : ℝ)
    (rz yz Nz : ι → ℝ) (hC : 0 < C) (hc7 : 0 ≤ c7) (hrx : rx ^ 2 * (β * yx) = 1)
    (hrz : ∀ z, rz z ^ 2 * (β * yz z) = 1) (hyz : ∀ z, C⁻¹ ≤ yz z) (hyx : yx ≤ C)
    (hH : Hxx ≤ c7 * (β * yx ^ 2)) (hN : ∑ z, Nz z ^ 2 ≤ φ ^ 2 * Hxx) :
    β * ∑ z, (rz z * Nz z * rx) ^ 2 ≤ C ^ 2 * c7 * φ ^ 2 := by
  have hCi : 0 < C⁻¹ := inv_pos.2 hC
  have hrzC : ∀ z, β * rz z ^ 2 ≤ C := fun z => by
    have hyz0 : 0 < yz z := lt_of_lt_of_le hCi (hyz z)
    have h1 : β * rz z ^ 2 * yz z = 1 := by linarith [hrz z]
    have h2 : β * rz z ^ 2 = (yz z)⁻¹ := by
      field_simp
      linarith
    rw [h2]
    calc (yz z)⁻¹ ≤ (C⁻¹)⁻¹ := inv_anti₀ hCi (hyz z)
      _ = C := inv_inv C
  calc β * ∑ z, (rz z * Nz z * rx) ^ 2
      = rx ^ 2 * ∑ z, (β * rz z ^ 2) * Nz z ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        ring
    _ ≤ rx ^ 2 * ∑ z, C * Nz z ^ 2 := by
        gcongr with z
        exact hrzC z
    _ = rx ^ 2 * C * ∑ z, Nz z ^ 2 := by rw [← Finset.mul_sum]; ring
    _ ≤ rx ^ 2 * C * (φ ^ 2 * Hxx) := by gcongr
    _ ≤ rx ^ 2 * C * (φ ^ 2 * (c7 * (β * yx ^ 2))) := by gcongr
    _ = C * c7 * φ ^ 2 * ((rx ^ 2 * (β * yx)) * yx) := by ring
    _ = C * c7 * φ ^ 2 * yx := by rw [hrx]; ring
    _ ≤ C * c7 * φ ^ 2 * C := by gcongr
    _ = C ^ 2 * c7 * φ ^ 2 := by ring

/-- (15.3) [co:active], lines 2–3, with error `C_aK_Qρ¹³(δ + t)` (the paper's `δM^{65κ_w}` at
`ρ = M^{5κ_w}`), through (15.12) [co:der] and the entry bound of the sandwich (15.11) [co:sand]. -/
theorem jump_active23 (C₇ C : ℝ) (hC : 0 < C) :
    ∃ Ca : ℝ, 0 < Ca ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l) (ℰ J Φ : Matrix (Site l) (Site l) ℝ)
      (ρ δ t KQ : ℝ), ContHyp C₇ Ca d ℰ J Φ ρ δ t KQ → (∀ x, d.ν x = d.G x x) →
      (∀ x, C⁻¹ ≤ d.y x ∧ d.y x ≤ C) → 0 < d.m →
      JumpActiveKer' d (jumpState d ℰ t) (Ca * KQ * ρ ^ 13 * (δ + t)) := by
  classical
  obtain ⟨C₀, hC₀, hcont⟩ := CommonJump.continuation C₇
  obtain ⟨c7, hc7⟩ : ∃ c7 : ℝ, c7 = max C₇ 0 := ⟨_, rfl⟩
  have hc70 : 0 ≤ c7 := hc7 ▸ le_max_right _ _
  have hc7C : C₇ ≤ c7 := hc7 ▸ le_max_left _ _
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = C ^ 2 * c7 := ⟨_, rfl⟩
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℝ, k₁ = c7 * C := ⟨_, rfl⟩
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  have hk₁0 : 0 ≤ k₁ := by rw [hk₁]; positivity
  obtain ⟨Aa, hAa⟩ : ∃ Aa : ℝ, Aa = 36 * (C ^ 2 + K₂) + 4 * C ^ 2 := ⟨_, rfl⟩
  have hAa0 : 0 ≤ Aa := by rw [hAa]; positivity
  obtain ⟨Ca, hCa⟩ : ∃ Ca : ℝ,
      Ca = C₀ + 2 + (4 * k₁ + 12 * (C ^ 2 + K₂)) + 2 * Aa + 2 * C ^ 2 * Aa := ⟨_, rfl⟩
  have hCa0 : 0 < Ca := by rw [hCa]; positivity
  refine ⟨Ca, hCa0, ?_⟩
  intro l _ d ℰ J Φ ρ δ t KQ hyp hdiag hyb hm
  obtain ⟨hβ, hy, hdet, hroot, hL, hΦs, hΦJ, hρ, hδ, ht, hKQ, hJ, hΦ, h𝔥, hQ, hc1, hc2⟩ := hyp
  -- the constant `C_a` dominates every constant that is needed
  have hn1 : 0 ≤ 4 * k₁ + 12 * (C ^ 2 + K₂) := by positivity
  have hn2 : 0 ≤ 2 * C ^ 2 * Aa := by positivity
  have hCaC₀ : C₀ ≤ Ca := by rw [hCa]; linarith
  have hCa2 : 2 ≤ Ca := by rw [hCa]; linarith
  have hCa1 : 4 * k₁ + 12 * (C ^ 2 + K₂) ≤ Ca := by rw [hCa]; linarith
  have hCa2' : 2 * Aa ≤ Ca := by rw [hCa]; linarith
  have hCa3 : 2 * C ^ 2 * Aa ≤ Ca := by rw [hCa]; linarith
  have hρ0 : 0 < ρ := lt_of_lt_of_le one_pos hρ
  have hKQ0 : 0 ≤ KQ := by linarith
  have hδt : 0 ≤ δ + t := by linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = ρ * (δ + t) := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have hCaε : Ca * ε ≤ 1 := by
    calc Ca * ε = Ca * (1 * ε) := by ring
      _ ≤ Ca * (KQ * ε) := by gcongr
      _ = Ca * KQ * ρ * (δ + t) := by rw [hε]; ring
      _ ≤ 1 := hc1
  have hε2 : ε ≤ 1 / 2 := by nlinarith
  have htε : t ≤ ε := by rw [hε]; nlinarith
  have hCa0' : 0 ≤ Ca := hCa0.le
  have hC₀0 : 0 ≤ C₀ := hC₀.le
  have hc1' : C₀ * KQ * ρ * (δ + t) ≤ 1 := by
    calc C₀ * KQ * ρ * (δ + t) ≤ Ca * KQ * ρ * (δ + t) := by gcongr
      _ ≤ 1 := hc1
  have hc2' : C₀ * KQ * ρ * δ ≤ t := by
    calc C₀ * KQ * ρ * δ ≤ Ca * KQ * ρ * δ := by gcongr
      _ ≤ t := hc2
  have hy0 : ∀ x, 0 < d.y x := fun x =>
    lt_of_lt_of_le (inv_pos.2 hC) (hyb x).1
  have hw : ∀ x, 0 < jumpW d x := fun x => by
    simp only [jumpW]
    have := hy0 x
    positivity
  obtain ⟨u, hu, hpos, hfix, huniq, -, F, hF, hFn⟩ :=
    hcont (realL d) J Φ (jumpW d) ρ δ t KQ hL hΦs hw hρ hδ ht hKQ hJ hΦ h𝔥 hQ hc1' hc2'
  have hfix' : fieldMap (realL d) 1 (jumpPhi d ℰ) (jumpW d) u = u := by
    rw [← jumpActive_fieldMap_eq _ J Φ _ hΦJ]
    exact hfix
  have hok : JumpOk d ℰ t :=
    ⟨u, ⟨hu, hfix'⟩, fun v hv =>
      huniq v hv.1 (by rw [jumpActive_fieldMap_eq _ J Φ _ hΦJ]; exact hv.2)⟩
  have hjs := jumpActive_state d ℰ t hok u hu hfix'
  have hres := jumpActive_res d hroot
  have hFd : (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u)⁻¹ - d.C =
      (dpow 0.51 (realL d)).map Complex.ofReal * F * (dpow 0.51 (realL d)).map Complex.ofReal := by
    rw [← hres, ← jumpActive_pencil_eq _ J Φ _ hΦJ]
    exact hF
  have hΦ'symm : (jumpPhi d ℰ).IsSymm := by
    rw [hΦJ]
    exact jumpActive_JΦJ_symm J Φ hΦs
  have hPs := jumpActive_pencil_symm (realL d) (jumpPhi d ℰ) hL hΦ'symm u
  have hPinv : ∀ x z, (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u)⁻¹ x z =
      (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u)⁻¹ z x := by
    intro x z
    have h : ((CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u)⁻¹)ᵀ =
        (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u)⁻¹ := by
      rw [transpose_nonsing_inv, hPs]
    exact (congrFun (congrFun h x) z).symm
  have hG'e : ∀ x z, (jumpState d ℰ t).G x z = (jumpRinv d x : ℂ) *
      (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u)⁻¹ x z * (jumpRinv d z : ℂ) := by
    intro x z
    rw [hjs]
    simp only [Matrix.diagonal_map (by simp : Complex.ofReal 0 = 0), Matrix.mul_diagonal,
      Matrix.diagonal_mul]
  have hGe := jumpActive_G_eq d hβ hy0
  have hdiff : ∀ x z, (jumpState d ℰ t).G x z - d.G x z = (jumpRinv d x : ℂ) *
      (((dpow 0.51 (realL d)).map Complex.ofReal * F *
        (dpow 0.51 (realL d)).map Complex.ofReal) x z) * (jumpRinv d z : ℂ) := by
    intro x z
    have h := congrFun (congrFun hFd x) z
    rw [Matrix.sub_apply] at h
    rw [hG'e, hGe x z, ← h]
    ring
  have hGs : ∀ x z, d.G x z = d.G z x := fun x z => by
    rw [hGe x z, hGe z x, jumpActive_C_symm d hroot hL x z]
    ring
  have hGs' : ∀ x z, (jumpState d ℰ t).G x z = (jumpState d ℰ t).G z x := fun x z => by
    rw [hG'e x z, hG'e z x, hPinv x z]
    ring
  have hm' : (jumpState d ℰ t).m = d.m := by rw [hjs]
  have hβ' : (jumpState d ℰ t).β = d.β := by rw [hjs]
  have hy' : ∀ x, (jumpState d ℰ t).y x = d.y x * (1 + (u x).im) := fun x => by
    rw [hjs]
    change (d.ν x + (d.y x : ℂ) * u x).im = _
    simp [RespData.y]
    ring
  have hs : ∀ x, |(1 + (u x).im) - 1| ≤ t := fun x => by
    have := (Complex.abs_im_le_norm (u x)).trans (hu x)
    simpa using this
  have hst := jumpActive_stoch_G d hβ hy0 hroot hL hdiag
  -- the entry bound and the row bound of the sandwich
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = 4 * ρ * (δ + t) := ⟨_, rfl⟩
  rw [← hφ] at hFn
  have hφε : φ = 4 * ε := by rw [hφ, hε]; ring
  have hφ0 : 0 ≤ φ := by rw [hφε]; positivity
  have hφ2 : φ ≤ 2 := by rw [hφε]; linarith
  have hHd : ∀ x, dpow 1.02 (realL d) x x ≤ c7 * (d.β * d.y x ^ 2) := fun x =>
    (h𝔥 x).trans (mul_le_mul_of_nonneg_right hc7C (hw x).le)
  have hHd0 : ∀ x, 0 ≤ dpow 1.02 (realL d) x x := fun x => by
    rw [← jumpActive_dpow_diag]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr0 : ∀ x, 0 < jumpRinv d x := fun x =>
    inv_pos.2 (Real.sqrt_pos.2 (mul_pos hβ (hy0 x)))
  have hr2 := jumpActive_rinv_sq d hβ hy0
  have hnorm : ∀ x z, ‖(jumpState d ℰ t).G x z - d.G x z‖ = jumpRinv d x *
      ‖((dpow 0.51 (realL d)).map Complex.ofReal * F *
        (dpow 0.51 (realL d)).map Complex.ofReal) x z‖ * jumpRinv d z := fun x z => by
    rw [hdiff, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (hr0 x), abs_of_pos (hr0 z)]
  have hent : ∀ x z, ‖(jumpState d ℰ t).G x z - d.G x z‖ ≤ k₁ * φ := fun x z => by
    rw [hnorm, hk₁]
    exact jumpActive_entry_real d.β C c7 φ (d.y x) (d.y z) (jumpRinv d x) (jumpRinv d z) _
      (dpow 1.02 (realL d) x x) (dpow 1.02 (realL d) z z) (hr2 x) (hr2 z) (hyb x).2 (hyb z).2
      (hy0 z) (hHd0 x) (hHd x) (hHd z)
      ((jumpActive_sandwich (realL d) F φ hFn z).2 x) hc70 hβ hφ0 hC.le
  have hrow : ∀ x, d.β * ∑ z, ‖(jumpState d ℰ t).G x z - d.G x z‖ ^ 2 ≤ K₂ * φ ^ 2 := fun x => by
    have e : ∀ z, ‖(jumpState d ℰ t).G x z - d.G x z‖ = jumpRinv d z *
        ‖((dpow 0.51 (realL d)).map Complex.ofReal * F *
          (dpow 0.51 (realL d)).map Complex.ofReal) z x‖ * jumpRinv d x := fun z => by
      rw [hGs x z, hGs' x z, hnorm z x]
    simp only [e]
    rw [hK₂]
    exact jumpActive_row_real d.β C c7 φ (d.y x) (jumpRinv d x) (dpow 1.02 (realL d) x x)
      (fun z => jumpRinv d z) (fun z => d.y z) _ hC hc70 (hr2 x) hr2 (fun z => (hyb z).1)
      (hyb x).2 (hHd x) (jumpActive_sandwich (realL d) F φ hFn x).1
  -- the conclusion
  have hξ0 : Ca * ε ≤ Ca * KQ * ρ ^ 13 * (δ + t) := by
    have h12 : 1 ≤ ρ ^ 12 := one_le_pow₀ hρ
    have h1 : 1 ≤ KQ * ρ ^ 12 := by nlinarith
    calc Ca * ε = Ca * ε * 1 := by ring
      _ ≤ Ca * ε * (KQ * ρ ^ 12) := by gcongr
      _ = Ca * KQ * ρ ^ 13 * (δ + t) := by rw [hε]; ring
  refine jumpActive_core d (jumpState d ℰ t) C φ t k₁ K₂ (Aa * ε) _ (fun x => 1 + (u x).im) hC hm
    hm' hβ hβ' hyb hy' hs ht (by linarith) hφ0 hφ2 hK₂0 hGs hGs' hst hent hrow ?_ ?_ ?_ ?_
  · rw [hφε, hAa]
    have : 4 * C ^ 2 * t ≤ 4 * C ^ 2 * ε := mul_le_mul_of_nonneg_left htε (by positivity)
    nlinarith
  · rw [hφε]
    calc k₁ * (4 * ε) + 3 * (C ^ 2 + K₂) * (4 * ε) = (4 * k₁ + 12 * (C ^ 2 + K₂)) * ε := by ring
      _ ≤ Ca * ε := by gcongr
      _ ≤ _ := hξ0
  · calc Aa * ε + Aa * ε = (2 * Aa) * ε := by ring
      _ ≤ Ca * ε := by gcongr
      _ ≤ _ := hξ0
  · calc C ^ 2 * (Aa * ε) + C ^ 2 * (Aa * ε) = (2 * C ^ 2 * Aa) * ε := by ring
      _ ≤ Ca * ε := by gcongr
      _ ≤ _ := hξ0

end Anderson2D.Stage
