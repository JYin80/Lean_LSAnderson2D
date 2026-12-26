module

public import AndersonEdge.Stage.EdgeFrame
public import Anderson2D.Return.JumpRest
public import Anderson2D.PathWarm.TwWarmPath
public import Anderson2D.Stage.ConjPassiveCol
public import Anderson2D.Assign.RunTools
public import Anderson2D.HostWarm.ResidTools
public import Anderson2D.Return.TransferSquares
public import AndersonEdge.Warm.FreeFourth

/-!
# The correction of a join after a rest at the edge (§18.2, §18.3)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-! ### The scales -/

/-- The scales of a join at the size `l^{1/30}` (§18.2 [inw:12.2]): with `h^{−1/2} ≤ l`,
`β^{−1} ≤ l²`, `βK ≤ C⁴A⁴` and `K ≥ C⁴` the crude powers of the weighted estimate are
`h^{−1/2} ≤ (l^{1/30})^{31+dExp}`, `β^{−1} ≤ (l^{1/30})^{61+dExp}`, `A ≥ (l^{1/30})^{−16}`; and for
`l ≤ 𝔟^{30A_b}` the loss at the fraction `θ = κ_w/(100A_b)` is at most `𝔟^{κ_w}`. -/
theorem joinRest_scale (d : RespData l) {C A 𝔟 Ab : ℝ} (hC : 1 ≤ C) (hA : 0 < A) (h𝔟 : 1 ≤ 𝔟)
    (hAb : 1 ≤ Ab) (hβ : 0 < d.β) (hm : C ^ 4 ≤ d.m) (hh : 1 / Real.sqrt d.h ≤ (l : ℝ))
    (hβl : 1 / d.β ≤ (l : ℝ) ^ 2) (hβm : d.β * d.m ≤ C ^ 4 * A ^ 4)
    (hl : (l : ℝ) ≤ 𝔟 ^ (30 * Ab)) :
    let w := (l : ℝ) ^ (1 / 30 : ℝ)
    1 ≤ w ∧ 1 / Real.sqrt d.h ≤ w ^ (31 + dExp) ∧ 1 / d.β ≤ w ^ (61 + dExp) ∧
      w ^ (-16 : ℝ) ≤ A ∧ w ^ (80 * (kwExp / (100 * Ab))) ≤ 𝔟 ^ kwExp := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hl0 : (0 : ℝ) < l := by linarith
  have hb0 : 0 < 𝔟 := by linarith
  have hC4 : 1 ≤ C ^ 4 := one_le_pow₀ hC
  have hd : (0 : ℝ) < dExp := by norm_num [dExp]
  have hk : (0 : ℝ) < kwExp := by norm_num [kwExp]
  have hpow : ∀ a : ℝ, ((l : ℝ) ^ (1 / 30 : ℝ)) ^ a = (l : ℝ) ^ (1 / 30 * a) := fun a =>
    (Real.rpow_mul hl0.le _ _).symm
  dsimp only
  simp only [hpow]
  refine ⟨Real.one_le_rpow hl1 (by norm_num), ?_, ?_, ?_, ?_⟩
  · refine hh.trans ?_
    conv_lhs => rw [← Real.rpow_one (l : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
  · refine hβl.trans ?_
    rw [← Real.rpow_natCast (l : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hl1 (by push_cast; linarith)
  · have h1 : (l : ℝ) ^ (1 / 30 * (-16) : ℝ) ≤ (l : ℝ) ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hl1 (by norm_num)
    refine h1.trans (le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hA.le ?_)
    have h2 : ((l : ℝ) ^ (-(1 / 2) : ℝ)) ^ 4 = ((l : ℝ) ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le, ← Real.rpow_natCast (l : ℝ) 2,
        ← Real.rpow_neg hl0.le]
      norm_num
    have h3 : ((l : ℝ) ^ 2)⁻¹ ≤ d.β := by
      have := inv_anti₀ (one_div_pos.2 hβ) hβl
      rwa [one_div, inv_inv] at this
    have h4 : C ^ 4 * d.β ≤ C ^ 4 * A ^ 4 := by
      refine le_trans ?_ hβm
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hm hβ.le
    rw [h2]
    exact h3.trans (le_of_mul_le_mul_left h4 (by linarith))
  · have hAb0 : 0 < Ab := by linarith
    refine (Real.rpow_le_rpow hl0.le hl (by positivity)).trans ?_
    rw [← Real.rpow_mul hb0.le]
    refine Real.rpow_le_rpow_of_exponent_le h𝔟 ?_
    have e : 30 * Ab * (1 / 30 * (80 * (kwExp / (100 * Ab)))) = kwExp * (4 / 5) := by
      field_simp
      norm_num
    rw [e]
    linarith

/-! ### Functions of a real symmetric matrix -/

section JrSpec

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "sp" => jumpPassive_spec
local notation "imx" => jumpPassive_im

private theorem jrs_pa_map_mul {m n o : Type*} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n o ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- The adjoint of a real matrix is its transpose. -/
private theorem jrs_pa_conjTranspose_map {m n : Type*} (A : Matrix m n ℝ) :
    (A.map Complex.ofReal)ᴴ = Aᵀ.map Complex.ofReal := by
  ext i j
  simp [conjTranspose_apply]

private theorem jrs_pa_unit {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) :
    Uᵀ.map Complex.ofReal * U.map Complex.ofReal = 1 := by
  rw [← jrs_pa_map_mul, hU, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]

private theorem jrs_pa_unit2 {U : Matrix ι ι ℝ} (hU : U * Uᵀ = 1) :
    U.map Complex.ofReal * Uᵀ.map Complex.ofReal = 1 := by
  rw [← jrs_pa_map_mul, hU, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]

/-- Products of functions of `L`. -/
private theorem jrs_sp_mul {U : Matrix ι ι ℝ} (lam : ι → ℝ) (hU : Uᵀ * U = 1) (f g : ℝ → ℂ) :
    sp U lam f * sp U lam g = sp U lam (fun x => f x * g x) := by
  unfold jumpPassive_spec
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Uᵀ.map Complex.ofReal), jrs_pa_unit hU, Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]

/-- The constant function `1` of `L` is the identity. -/
private theorem jrs_sp_one {U : Matrix ι ι ℝ} (lam : ι → ℝ) (hU : U * Uᵀ = 1) :
    sp U lam (fun _ => 1) = 1 := by
  unfold jumpPassive_spec
  have h1 : (diagonal fun i => (fun _ : ℝ => (1 : ℂ)) (lam i)) = (1 : Matrix ι ι ℂ) :=
    diagonal_one
  rw [h1, Matrix.mul_one, jrs_pa_unit2 hU]

/-- Two functions that agree on the spectrum give the same matrix. -/
private theorem jrs_sp_congr (U : Matrix ι ι ℝ) (lam : ι → ℝ) {f g : ℝ → ℂ}
    (h : ∀ i, f (lam i) = g (lam i)) : sp U lam f = sp U lam g := by
  unfold jumpPassive_spec
  congr 3
  funext i
  exact h i

private theorem jrs_sp_sub (U : Matrix ι ι ℝ) (lam : ι → ℝ) (f g : ℝ → ℂ) :
    sp U lam f - sp U lam g = sp U lam (fun x => f x - g x) := by
  unfold jumpPassive_spec
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]

private theorem jrs_sp_smul (U : Matrix ι ι ℝ) (lam : ι → ℝ) (c : ℂ) (f : ℝ → ℂ) :
    c • sp U lam f = sp U lam (fun x => c * f x) := by
  unfold jumpPassive_spec
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
  rfl

/-- The adjoint of a function of `L`. -/
private theorem jrs_sp_conjT (U : Matrix ι ι ℝ) (lam : ι → ℝ) (f : ℝ → ℂ) :
    (sp U lam f)ᴴ = sp U lam (fun x => star (f x)) := by
  unfold jumpPassive_spec
  rw [conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose, jrs_pa_conjTranspose_map,
    jrs_pa_conjTranspose_map, transpose_transpose, Matrix.mul_assoc]
  rfl

/-- The inverse of a nonvanishing function of `L`. -/
private theorem jrs_sp_inv {U : Matrix ι ι ℝ} (lam : ι → ℝ) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
    (f : ℝ → ℂ) (hf : ∀ i, f (lam i) ≠ 0) :
    (sp U lam f)⁻¹ = sp U lam (fun x => (f x)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [jrs_sp_mul lam hU, ← jrs_sp_one lam hU']
  exact jrs_sp_congr U lam (f := fun x => f x * (f x)⁻¹) (g := fun _ => 1)
    fun i => mul_inv_cancel₀ (hf i)

/-- An orthonormal eigenbasis of a real symmetric `L`, with `L` and every `|C|^p` in it. -/
private theorem jrs_sp_pkg {L : Matrix ι ι ℝ} (hL : L.IsSymm) :
    ∃ (U : Matrix ι ι ℝ) (lam : ι → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      L.map Complex.ofReal = sp U lam (fun x => (x : ℂ)) ∧
      ∀ g : ℝ → ℝ, (cfc g L).map Complex.ofReal = sp U lam (fun x => ((g x : ℝ) : ℂ)) ∧
        cfc g L = U * diagonal (fun i => g (lam i)) * Uᵀ := by
  have hA : L.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hL
  have hU := (hA.eigenvectorUnitary).property
  have hcfc : ∀ g : ℝ → ℝ, cfc g L = (hA.eigenvectorUnitary : Matrix ι ι ℝ) *
      diagonal (fun i => g (hA.eigenvalues i)) * (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
    intro g
    rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    rfl
  refine ⟨hA.eigenvectorUnitary, hA.eigenvalues, ?_, ?_, ?_, fun g => ⟨?_, hcfc g⟩⟩
  · have h := Unitary.star_mul_self_of_mem hU
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  · have h := Unitary.mul_star_self_of_mem hU
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  · have h := hcfc (fun t => t)
    rw [cfc_id' ℝ L (show IsSelfAdjoint L from hA)] at h
    conv_lhs => rw [h]
    unfold jumpPassive_spec
    rw [jrs_pa_map_mul, jrs_pa_map_mul, diagonal_map Complex.ofReal_zero]
  · rw [hcfc g]
    unfold jumpPassive_spec
    rw [jrs_pa_map_mul, jrs_pa_map_mul, diagonal_map Complex.ofReal_zero]

private theorem jrs_sp_const {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℝ}
    (lam : ι → ℝ) (hU : U * Uᵀ = 1) (z : ℂ) : sp U lam (fun _ => z) = z • 1 := by
  have h := jrs_sp_smul U lam z (fun _ => 1)
  rw [jrs_sp_one lam hU] at h
  simpa using h.symm

/-- `C_ω = (L − iω)⁻¹` and `N_ω = ω(L² + ω²)⁻¹` in the eigenbasis of `L`. -/
private theorem jrs_pa_passive_spec (d : RespData l) {U : Matrix (Site l) (Site l) ℝ}
    {lam : Site l → ℝ} (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1)
    (hLc : (realL d).map Complex.ofReal = sp U lam (fun x => (x : ℂ)))
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    {w : ℝ} (hw : 0 < w) :
    passiveC d.C w = sp U lam (fun x => ((x : ℂ) - Complex.I * w)⁻¹) ∧
    (passiveC d.C w)⁻¹ = (realL d).map Complex.ofReal - (Complex.I * (w : ℂ)) • 1 ∧
    IsUnit (passiveC d.C w).det ∧
    passiveN d.C w = sp U lam (fun x => ((w / (x ^ 2 + w ^ 2) : ℝ) : ℂ)) := by
  have hf : ∀ x : ℝ, ((x : ℂ) - Complex.I * w) ≠ 0 := fun x h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  have hB0 : d.C⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) =
      sp U lam (fun x => (x : ℂ) - Complex.I * w) := by
    have e1 : d.C⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) =
        (realL d).map Complex.ofReal - (Complex.I * (w : ℂ)) • 1 := by
      rw [hroot, sub_sub, ← add_smul]
      congr 2
      push_cast
      ring
    rw [e1, hLc, ← jrs_sp_const lam hU2 (Complex.I * w), jrs_sp_sub]
  have hC : passiveC d.C w = sp U lam (fun x => ((x : ℂ) - Complex.I * w)⁻¹) := by
    rw [passiveC, hB0, jrs_sp_inv lam hU1 hU2 _ (fun i => hf _)]
  have hinv : (passiveC d.C w)⁻¹ = sp U lam (fun x => (x : ℂ) - Complex.I * w) := by
    rw [hC, jrs_sp_inv lam hU1 hU2 _ (fun i => inv_ne_zero (hf _))]
    exact jrs_sp_congr U lam fun i => inv_inv _
  refine ⟨hC, ?_, ?_, ?_⟩
  · rw [hinv, hLc, ← jrs_sp_const lam hU2 (Complex.I * w), jrs_sp_sub]
  · refine Matrix.isUnit_det_of_right_inverse (B := sp U lam (fun x => (x : ℂ) - Complex.I * w)) ?_
    rw [hC, jrs_sp_mul lam hU1, ← jrs_sp_one lam hU2]
    exact jrs_sp_congr U lam fun i => inv_mul_cancel₀ (hf _)
  · change imx (passiveC d.C w) = _
    rw [hC]
    unfold jumpPassive_im
    rw [jrs_sp_conjT, jrs_sp_sub, jrs_sp_smul]
    refine jrs_sp_congr U lam fun i => ?_
    set x := lam i with hx
    have hD : (x : ℝ) ^ 2 + w ^ 2 ≠ 0 := by positivity
    have h2 : ((x : ℂ) + Complex.I * w) ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp at this
      linarith
    have h3 : star ((x : ℂ) - Complex.I * w)⁻¹ = ((x : ℂ) + Complex.I * w)⁻¹ := by
      rw [star_inv₀, Complex.star_def]
      simp
    rw [h3]
    have hD' : ((x : ℂ) ^ 2 + (w : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hD
    have h1 := hf x
    push_cast
    field_simp
    ring_nf
    simp

end JrSpec

/-- For a positive solution (`C⁻¹ = L − i`, `L` symmetric) and `ω > 0`, the diagonal of
`N_ω = Im C_ω` is that of `ω(L² + ω²)⁻¹`. -/
private theorem jrs_passiveN_diag (d : RespData l)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) {w : ℝ} (hw : 0 < w) (x : Site l) :
    (passiveN d.C w x x).re = passive w (realL d) x x := by
  obtain ⟨U, lam, hU1, hU2, hLc, hcfc⟩ := jrs_sp_pkg hL
  have hN := (jrs_pa_passive_spec d hU1 hU2 hLc hroot hw).2.2.2
  have hP : (passive w (realL d)).map Complex.ofReal =
      jumpPassive_spec U lam (fun x => ((w / (x ^ 2 + w ^ 2) : ℝ) : ℂ)) := by
    unfold passive
    exact (hcfc _).1
  have h := congrArg (fun M : Matrix (Site l) (Site l) ℂ => (M x x).re) (hN.trans hP.symm)
  simpa using h

/-! ### A positive solution -/

/-- The root identity `C⁻¹ = L − i` forces `C` to be invertible. -/
private theorem jrs_unit (e : RespData l)
    (hroot : e.C⁻¹ = (realL e).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ)) :
    IsUnit e.C.det := by
  by_contra hn
  rw [Matrix.nonsing_inv_apply_not_isUnit e.C hn] at hroot
  obtain ⟨x⟩ := (inferInstance : Nonempty (Site l))
  have := congrArg (fun M => (M x x).im) hroot
  simp at this

/-- Under the root identity, `C = (L − i)⁻¹` is the resolvent of `L`. -/
private theorem jrs_resolvent (e : RespData l)
    (hroot : e.C⁻¹ = (realL e).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ)) :
    CommonJump.resolvent (realL e) = e.C := by
  rw [CommonJump.resolvent, ← hroot]
  exact Matrix.nonsing_inv_nonsing_inv _ (jrs_unit e hroot)

/-- With `L` symmetric, the root identity makes `C` symmetric. -/
private theorem jrs_C_symm (e : RespData l)
    (hroot : e.C⁻¹ = (realL e).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL e).IsSymm) (x z : Site l) : e.C x z = e.C z x := by
  have hu := jrs_unit e hroot
  have hT : (e.C⁻¹)ᵀ = e.C⁻¹ := by
    rw [hroot, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      ← Matrix.transpose_map, hL.eq]
  have h : e.Cᵀ = e.C := by
    have h1 : e.Cᵀ = ((e.C⁻¹)⁻¹)ᵀ := by rw [Matrix.nonsing_inv_nonsing_inv _ hu]
    rw [h1, Matrix.transpose_nonsing_inv, hT, Matrix.nonsing_inv_nonsing_inv _ hu]
  have := congrFun (congrFun h z) x
  simpa using this

/-- For a positive solution (`C⁻¹ = L − i` with `L` symmetric, `ν = diag G`, `y > 0`),
`Σ_z |C_xz|² = Im C_xx = βy_x²` (from `C − C* = 2iCC*`). -/
private theorem jrs_row (e : RespData l) (hy : ∀ x, 0 < e.y x)
    (hroot : e.C⁻¹ = (realL e).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL e).IsSymm) (hdiag : ∀ x, e.ν x = e.G x x) (x : Site l) :
    ∑ z, ‖e.C x z‖ ^ 2 = e.β * e.y x ^ 2 := by
  set M := e.C with hM
  set A : Matrix (Site l) (Site l) ℂ := (realL e).map Complex.ofReal with hA
  have hu : IsUnit M.det := jrs_unit e hroot
  have huH : IsUnit Mᴴ.det := by
    rw [det_conjTranspose]
    exact isUnit_star.2 hu
  have hAH : Aᴴ = A := by
    rw [hA, jrs_pa_conjTranspose_map, hL.eq]
  have hMH : (Mᴴ)⁻¹ = A + Complex.I • (1 : Matrix (Site l) (Site l) ℂ) := by
    rw [← conjTranspose_nonsing_inv, hroot, conjTranspose_sub, hAH, conjTranspose_smul,
      conjTranspose_one]
    simp [sub_eq_add_neg]
  have key : M - Mᴴ = (2 * Complex.I) • (M * Mᴴ) := by
    have h1 : M - Mᴴ = M * ((Mᴴ)⁻¹ - M⁻¹) * Mᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc M (Mᴴ)⁻¹, nonsing_inv_mul _ huH,
        Matrix.mul_one, mul_nonsing_inv _ hu, Matrix.one_mul]
    have h2 : (Mᴴ)⁻¹ - M⁻¹ = (2 * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ) := by
      rw [hMH, hroot]
      rw [add_sub_sub_cancel, ← add_smul]
      congr 1
      ring
    rw [h1, h2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hxx := congrArg (fun N : Matrix (Site l) (Site l) ℂ => (N x x).im) key
  simp only [Matrix.sub_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.mul_apply,
    smul_eq_mul, Complex.sub_im, Complex.star_def, Complex.conj_im] at hxx
  have hs : ∀ z, M x z * star (M x z) = ((‖M x z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [Complex.star_def] at hs
  simp only [hs] at hxx
  rw [← Complex.ofReal_sum] at hxx
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
    Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, mul_one] at hxx
  have hCxx : M x x = ((e.β * e.y x : ℝ) : ℂ) * e.G x x := by
    rw [hM, RespData.C, Matrix.of_apply]
    have h := Real.mul_self_sqrt (hy x).le
    have h' : ((Real.sqrt (e.y x) : ℝ) : ℂ) * ((Real.sqrt (e.y x) : ℝ) : ℂ) =
        ((e.y x : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, h]
    push_cast
    linear_combination ((e.β : ℂ) * e.G x x) * h'
  have hIm : (M x x).im = e.β * e.y x ^ 2 := by
    rw [hCxx, Complex.im_ofReal_mul, ← hdiag x]
    change e.β * e.y x * e.y x = _
    ring
  linarith

/-- `Kc_x = uc_x = βy_x²` for `u ≠ 0`. -/
private theorem jrs_mW (e : RespData l) (hm : e.m ≠ 0) (x : Site l) :
    e.m * e.mass x = jumpW e x := by
  simp only [RespData.mass, RespData.h, jumpW]
  field_simp

/-- The bound `‖(Id − 𝒬)⁻¹‖_∞ ≤ K_Q` at a positive solution with `C⁻¹ ≤ y ≤ C` and
`‖Q‖ ≤ 1/2`, with `K_Q = log₂(l²C⁴)/2 + 3` (`inverse_sup_le` with `c = y²`). -/
private theorem jrs_KQ (e : RespData l) (C : ℝ) (hC : 0 < C) (hβ : 0 < e.β)
    (hyb : ∀ x, C⁻¹ ≤ e.y x ∧ e.y x ≤ C)
    (hroot : e.C⁻¹ = (realL e).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL e).IsSymm) (hdiag : ∀ x, e.ν x = e.G x x)
    (hQ : OpNormLe (analyticQ e.G e.β) (1 / 2)) (f : Site l → ℂ) (B : ℝ)
    (hB : ∀ x, ‖((1 - transfer (realL e) (jumpW e)) *ᵥ f) x‖ ≤ B) (x : Site l) :
    ‖f x‖ ≤ (Real.logb 2 ((Fintype.card (Site l) : ℝ) * C ^ 4) / 2 + 3) * B := by
  have hy : ∀ x, 0 < e.y x := fun x => (inv_pos.2 hC).trans_le (hyb x).1
  have hw : ∀ x, 0 < jumpW e x := fun x => by
    have := hy x
    simp only [jumpW]
    positivity
  have hC1 : 1 ≤ C := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty (Site l))
    have h := (hyb x₀).1.trans (hyb x₀).2
    by_contra hn
    push Not at hn
    have : 1 < C⁻¹ := one_lt_inv₀ hC |>.2 hn
    linarith
  have hres := jrs_resolvent e hroot
  have hcard : (1 : ℝ) ≤ (Fintype.card (Site l) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  refine inverse_sup_le (c := fun x => e.y x ^ 2) (P := fun x z => ‖e.C x z‖ ^ 2 / jumpW e x)
    (fun x => pow_pos (hy x) 2) ?_ ?_ ?_ ?_ ?_ f hB x
  · intro x z
    rw [transfer, Matrix.of_apply, hres, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (hw x).le]
  · intro x
    rw [← Finset.sum_div, jrs_row e hy hroot hL hdiag x, div_eq_one_iff_eq (hw x).ne']
    rfl
  · intro g
    have hkey : ∀ x, ((e.y x : ℝ) : ℂ) * (transfer (realL e) (jumpW e) *ᵥ g) x =
        (analyticQ e.G e.β *ᵥ fun z => ((e.y z : ℝ) : ℂ) * g z) x := by
      intro x
      simp only [mulVec, dotProduct, transfer, Matrix.of_apply, hres, analyticQ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hsx0 : Real.sqrt (e.y x) ≠ 0 := (Real.sqrt_pos.2 (hy x)).ne'
      have hβ0 : e.β ≠ 0 := hβ.ne'
      simp only [RespData.C, Matrix.of_apply, jumpW]
      set sx := Real.sqrt (e.y x) with hsxdef
      set sz := Real.sqrt (e.y z) with hszdef
      have hsx : sx * sx = e.y x := Real.mul_self_sqrt (hy x).le
      have hsz : sz * sz = e.y z := Real.mul_self_sqrt (hy z).le
      have hsxc : (sx : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hsx0
      have hβc : (e.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ0
      rw [← hsx, ← hsz]
      push_cast
      field_simp
    have h2 := hQ (fun z => ((e.y z : ℝ) : ℂ) * g z)
    have hl : ∑ x, e.y x ^ 2 * ‖(transfer (realL e) (jumpW e) *ᵥ g) x‖ ^ 2 =
        ∑ x, ‖(analyticQ e.G e.β *ᵥ fun z => ((e.y z : ℝ) : ℂ) * g z) x‖ ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← hkey x, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hy x).le, mul_pow]
    have hr : ∑ z, ‖((e.y z : ℝ) : ℂ) * g z‖ ^ 2 = ∑ z, e.y z ^ 2 * ‖g z‖ ^ 2 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hy z).le, mul_pow]
    rw [hl]
    rw [hr] at h2
    calc _ ≤ (1 / 2) ^ 2 * ∑ z, e.y z ^ 2 * ‖g z‖ ^ 2 := h2
      _ = _ := by norm_num
  · calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (Fintype.card (Site l) : ℝ) * C ^ 4 :=
          mul_le_mul hcard (one_le_pow₀ hC1) zero_le_one (by linarith)
  · intro x
    have hle : ∀ z, e.y z ^ 2 ≤ C ^ 2 := fun z =>
      pow_le_pow_left₀ (hy z).le (hyb z).2 2
    have hsum : ∑ z, e.y z ^ 2 ≤ (Fintype.card (Site l) : ℝ) * C ^ 2 := by
      calc ∑ z, e.y z ^ 2 ≤ ∑ _z : Site l, C ^ 2 := Finset.sum_le_sum fun z _ => hle z
        _ = _ := by simp
    have hlow : C⁻¹ ^ 2 ≤ e.y x ^ 2 := pow_le_pow_left₀ (by positivity) (hyb x).1 2
    have hCC : C ^ 2 = C ^ 4 * C⁻¹ ^ 2 := by field_simp
    calc ∑ z, e.y z ^ 2 ≤ (Fintype.card (Site l) : ℝ) * C ^ 2 := hsum
      _ = (Fintype.card (Site l) : ℝ) * C ^ 4 * C⁻¹ ^ 2 := by rw [hCC]; ring
      _ ≤ (Fintype.card (Site l) : ℝ) * C ^ 4 * e.y x ^ 2 := by gcongr

/-- `𝔥_xx = (|C|^{1.02})_xx ≤ C₇Kc_x` with `C₇ = 2^{2.02}(1 − 2^{−.02})⁻¹C` from
`p_{ω,x} ≤ C` (`diag_le` at `p = 1.02`, dyadic `ω = 2^k`). -/
private theorem jrs_h (e : RespData l) (C : ℝ) (hm : 0 < e.m)
    (hroot : e.C⁻¹ = (realL e).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL e).IsSymm)
    (hp : ∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN e.C w x x).re / (e.m * e.mass x) ≤ C)
    (hw : ∀ x, 0 < jumpW e x) (x : Site l) :
    dpow 1.02 (realL e) x x ≤ (2 : ℝ) ^ ((1.02 : ℝ) + 1) / (1 - 2 ^ (1 - (1.02 : ℝ))) * C *
      jumpW e x := by
  refine diag_le (by norm_num) (by norm_num) hL (fun k z => ?_) x
  have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h := hp (2 ^ k) h2 z
  rw [jrs_mW e hm.ne' z, div_le_iff₀ (hw z), jrs_passiveN_diag e hroot hL (by positivity) z] at h
  exact h

/-! ### The fixed point with a constant uniform in the torus -/

/-- The pencil `L(v)` of the proposed field depends on `(J, Φ)` only through `JΦJᵀ`. -/
private theorem jrs_pencil_eq (L J Φ M : Matrix (Site l) (Site l) ℝ) (hM : M = J * Φ * Jᵀ)
    (v : Site l → ℂ) : CommonJump.pencil L J Φ v = CommonJump.pencil L 1 M v := by
  subst hM
  simp [CommonJump.pencil]

/-- The map of the diagonal equation depends on `(J, Φ)` only through `JΦJᵀ`. -/
private theorem jrs_fieldMap_eq (L J Φ M : Matrix (Site l) (Site l) ℝ) (hM : M = J * Φ * Jᵀ)
    (w : Site l → ℝ) (v : Site l → ℂ) : fieldMap L J Φ w v = fieldMap L 1 M w v := by
  unfold CommonJump.fieldMap
  rw [jrs_pencil_eq L J Φ M hM v]

/-- The continued state under `ContHyp`, with the constant of `continuation` (uniform in
the torus): the unique fixed point `u` in the `t`-ball, `1 + Im u > 0`, the field `ν + yu`,
`C⁺ = rL₁(u)r` with `r = [√(1 + Im u)]`, and `L₁(u) − C = 𝔥^{1/2}F𝔥^{1/2}` with
`‖F‖ ≤ 4ρ(δ + t)` ((20.1) [eq:W23] at width one). -/
private theorem jrs_state (C₇ : ℝ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l)
      (ℰ J Φ : Matrix (Site l) (Site l) ℝ) (ρ δ t KQ : ℝ), ContHyp C₇ C₀ d ℰ J Φ ρ δ t KQ →
      JumpOk d ℰ t ∧
      ∃ u : Site l → ℂ, (∀ x, ‖u x‖ ≤ t) ∧ (∀ x, 0 < 1 + (u x).im) ∧
        fieldMap (realL d) 1 (jumpPhi d ℰ) (jumpW d) u = u ∧
        (jumpState d ℰ t).ν = (fun x => d.ν x + (d.y x : ℂ) * u x) ∧
        (jumpState d ℰ t).C =
          diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)) *
            (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u)⁻¹ *
            diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)) ∧
        ∃ F : Matrix (Site l) (Site l) ℂ,
          (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u)⁻¹ - d.C =
            (dpow 0.51 (realL d)).map Complex.ofReal * F *
              (dpow 0.51 (realL d)).map Complex.ofReal ∧
          ∀ f : Site l → ℂ, ∑ x, ‖(F *ᵥ f) x‖ ^ 2 ≤ (4 * ρ * (δ + t)) ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  classical
  obtain ⟨C₀, hC₀, hcont⟩ := CommonJump.continuation C₇
  refine ⟨C₀, hC₀, ?_⟩
  intro l _ d ℰ J Φ ρ δ t KQ hH
  obtain ⟨hβ, hy, hdet, hroot, hL, hΦs, hΦJ, hρ, hδ, ht, hKQ, hJ, hΦ, h𝔥, hQ, hc1, hc2⟩ := hH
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
      fieldMap (realL d) 1 (jumpPhi d ℰ) (jumpW d) v := fun v =>
    jrs_fieldMap_eq _ J Φ _ hΦJ _ v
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
  refine ⟨hok, u, hu, hpos, hfix', by rw [hjs], ?_, F, ?_, hFn⟩
  · rw [hjs]
    have hy' : ∀ (G' : Matrix (Site l) (Site l) ℂ) (a : Site l),
        ({ m := d.m, β := d.β, G := G', ν := fun x => d.ν x + (d.y x : ℂ) * u x } :
          RespData l).y a = d.y a * (1 + (u a).im) := fun G' a => by
      simp only [RespData.y, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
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
  · rw [← jrs_pencil_eq _ J Φ _ hΦJ, ← hres]
    exact hF

/-- The mass scale and the width are kept by `jumpState`. -/
private theorem jrs_state_mβ (d : RespData l) (ℰ : Matrix (Site l) (Site l) ℝ) (t : ℝ) :
    (jumpState d ℰ t).m = d.m ∧ (jumpState d ℰ t).β = d.β := by
  classical
  unfold jumpState
  split_ifs <;> exact ⟨rfl, rfl⟩

/-! ### Monotonicity of the bundles -/

/-- `ContHyp` is monotone in its smallness constant. -/
private theorem jrs_contHyp_mono {C₇ C₀ C₀' : ℝ} (h : C₀' ≤ C₀) {d : RespData l}
    {ℰ J Φ : Matrix (Site l) (Site l) ℝ} {ρ δ t KQ : ℝ} (hH : ContHyp C₇ C₀ d ℰ J Φ ρ δ t KQ) :
    ContHyp C₇ C₀' d ℰ J Φ ρ δ t KQ := by
  obtain ⟨hβ, hy, hdet, hroot, hL, hΦs, hΦJ, hρ, hδ, ht, hKQ, hJ, hΦ, h𝔥, hQ, hc1, hc2⟩ := hH
  have hX : 0 ≤ KQ * ρ * (δ + t) := by positivity
  have hY : 0 ≤ KQ * ρ * δ := by positivity
  refine ⟨hβ, hy, hdet, hroot, hL, hΦs, hΦJ, hρ, hδ, ht, hKQ, hJ, hΦ, h𝔥, hQ, ?_, ?_⟩
  · calc C₀' * KQ * ρ * (δ + t) = C₀' * (KQ * ρ * (δ + t)) := by ring
      _ ≤ C₀ * (KQ * ρ * (δ + t)) := mul_le_mul_of_nonneg_right h hX
      _ = C₀ * KQ * ρ * (δ + t) := by ring
      _ ≤ 1 := hc1
  · calc C₀' * KQ * ρ * δ = C₀' * (KQ * ρ * δ) := by ring
      _ ≤ C₀ * (KQ * ρ * δ) := mul_le_mul_of_nonneg_right h hY
      _ = C₀ * KQ * ρ * δ := by ring
      _ ≤ t := hc2

/-- `JumpActiveKer'` is monotone in `ξ`. -/
private theorem jrs_active_mono {d d' : RespData l} {ξ ξ' : ℝ} (h : JumpActiveKer' d d' ξ)
    (hξ : ξ ≤ ξ') : JumpActiveKer' d d' ξ' := by
  obtain ⟨⟨a₁, a₂, ha, ha₂, hG, hQ⟩, ⟨b₁, b₂, hb, hb₁, hb₂⟩, ⟨c₁, c₂, hc, hc₁, hc₂⟩⟩ := h
  exact ⟨⟨a₁, a₂, ha.trans hξ, ha₂, hG, hQ⟩, ⟨b₁, b₂, hb.trans hξ, hb₁, hb₂⟩,
    ⟨c₁, c₂, hc.trans hξ, hc₁, hc₂⟩⟩

/-- `JumpWeighted'` is monotone in `ξ` for `A ≥ 0`. -/
private theorem jrs_weighted_mono {c : Site l → ℝ} {d d' : RespData l} {ξ ξ' A q bS R : ℝ}
    (h : JumpWeighted' c d d' ξ A q bS R) (hξ : ξ ≤ ξ') (hA : 0 ≤ A) :
    JumpWeighted' c d d' ξ' A q bS R := by
  obtain ⟨⟨t₁, t₂, h12, ht₁, hW, hY⟩, h4, s₁, s₂, hs, hM, hI⟩ := h
  refine ⟨⟨t₁, t₂, h12.trans hξ, ht₁, hW, hY⟩, fun x => (h4 x).trans ?_, s₁, s₂, hs.trans ?_,
    hM, hI⟩
  · exact mul_le_mul_of_nonneg_right hξ hA
  · exact mul_le_mul_of_nonneg_right hξ (sq_nonneg A)

/-- The weighted norm `‖x‖_{p,c}` is nonnegative for positive weights. -/
private theorem jrs_wNorm_nonneg {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (p : ℝ) (x : Site l → ℂ) :
    0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- `MixLe` is monotone in its bound for positive weights. -/
private theorem jrs_mixLe_mono {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    {M : Matrix (Site l) (Site l) ℂ} {t t' : ℝ} (h : MixLe c M t) (ht : t ≤ t') : MixLe c M t' :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right ht (jrs_wNorm_nonneg hc _ x))

/-- A bound `t` with `MixLe c M t` is nonnegative for positive weights. -/
private theorem jrs_mixLe_nonneg {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (h : MixLe c M t) : 0 ≤ t := by
  classical
  obtain ⟨a⟩ := (inferInstance : Nonempty (Site l))
  set v : Site l → ℂ := fun b => if b = a then 1 else 0 with hv
  have hpos : 0 < wNorm (4 / 3) c v := by
    have hs : ∑ b, c b ^ (1 - 4 / 3 / 2 : ℝ) * ‖v b‖ ^ (4 / 3 : ℝ) = c a ^ (1 - 4 / 3 / 2 : ℝ) := by
      rw [Finset.sum_eq_single a]
      · simp [hv]
      · intro b _ hb
        simp [hv, hb, Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]
      · simp
    unfold wNorm
    rw [hs]
    exact Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (hc a) _) _
  have h1 := h v
  have h0 := jrs_wNorm_nonneg hc 4 (M *ᵥ v)
  by_contra hn
  push Not at hn
  have : t * wNorm (4 / 3) c v < 0 := mul_neg_of_neg_of_pos hn hpos
  linarith

/-- `JumpPassive` is monotone in `ξ` from a positive error, for positive weights. -/
private theorem jrs_passive_mono {d d' : RespData l} {ξ ξ' A : ℝ} (h : JumpPassive d d' ξ A)
    (hξ0 : 0 < ξ) (hξ : ξ ≤ ξ') (hc : ∀ a, 0 < d.mass a) (hc' : ∀ a, 0 < d'.mass a) :
    JumpPassive d d' ξ' A := by
  intro w hw
  obtain ⟨h1, h2, h3⟩ := h w hw
  have hW : 0 ≤ w ^ (-(0.02 : ℝ)) := Real.rpow_nonneg (by linarith) _
  refine ⟨fun x => ?_, fun t ht => ?_, ?_⟩
  · have hx := h1 x
    have hX : 0 ≤ (passiveN d.C w x x).re / (d.m * d.mass x) + w ^ (-(0.015 : ℝ)) :=
      nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hx) hξ0
    exact hx.trans (mul_le_mul_of_nonneg_right hξ hX)
  · have ht0 := jrs_mixLe_nonneg hc ht
    refine jrs_mixLe_mono hc' (h2 t ht) ?_
    have : 0 ≤ A ^ 2 * w ^ (-(0.02 : ℝ)) := by positivity
    nlinarith
  · exact jrs_mixLe_mono hc h3 (mul_le_mul_of_nonneg_right hξ (sq_nonneg A))

/-- `SpatialFirst` is monotone in its constant. -/
private theorem jrs_spatial_mono {d : RespData l} {Fam : Set (Site l → ℝ)} {aS bS R C C' : ℝ}
    (h : SpatialFirst d Fam aS bS R C) (hC : 0 ≤ C) (hCC : C ≤ C') :
    SpatialFirst d Fam aS bS R C' := by
  refine ⟨fun x => (h.1 x).trans hCC, fun w hw F hF σ hσ v => ?_⟩
  refine (h.2 w hw F hF σ hσ v).trans ?_
  have : C ^ 2 ≤ C' ^ 2 := pow_le_pow_left₀ hC hCC 2
  exact mul_le_mul_of_nonneg_right this (Finset.sum_nonneg fun _ _ => by positivity)

/-- The installed correction `ℰ = Σ_i V_i^{−1/2}Φ_iV_i^{−1/2}` is symmetric for symmetric `Φ_i`. -/
private theorem jrs_etot_symm {κ : Type*} (cell : Site l → κ)
    (V Φ : κ → Matrix (Site l) (Site l) ℝ) (hΦ : ∀ i, (Φ i).IsSymm) :
    (cellEtot cell V Φ).IsSymm := by
  classical
  have hS : ∀ A : Matrix (Site l) (Site l) ℝ,
      (cfc (fun t : ℝ => (Real.sqrt t)⁻¹) A)ᵀ = cfc (fun t : ℝ => (Real.sqrt t)⁻¹) A := by
    intro A
    have h : IsSelfAdjoint (cfc (fun t : ℝ => (Real.sqrt t)⁻¹) A) := cfc_predicate _ A
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
    exact h
  unfold cellEtot
  rw [Matrix.IsSymm, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [install, Matrix.transpose_mul, Matrix.transpose_mul, hS, (hΦ i).eq, Matrix.mul_assoc]

/-! ### Scalar consequences of `JumpHyp` -/

/-- `‖Q‖ ≤ 1/2` tested on a unit vector, with `|G_xx| = |ν_x| ≥ y_x ≥ C⁻¹`, gives `β ≤ C²/2`. -/
private theorem jrs_beta_le (e : RespData l) (C : ℝ) (hC : 0 < C) (hβ : 0 < e.β)
    (hyb : ∀ x, C⁻¹ ≤ e.y x ∧ e.y x ≤ C) (hdiag : ∀ x, e.ν x = e.G x x)
    (hQ : OpNormLe (analyticQ e.G e.β) (1 / 2)) : e.β ≤ C ^ 2 / 2 := by
  classical
  obtain ⟨x⟩ := (inferInstance : Nonempty (Site l))
  set v : Site l → ℂ := fun b => if b = x then 1 else 0 with hv
  have h := hQ v
  have hv1 : ∑ a, ‖v a‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single x]
    · simp [hv]
    · intro b _ hb
      simp [hv, hb]
    · simp
  have hQv : (analyticQ e.G e.β *ᵥ v) x = (e.β : ℂ) * e.G x x ^ 2 := by
    simp [mulVec, dotProduct, hv, analyticQ]
  have hterm : ‖(analyticQ e.G e.β *ᵥ v) x‖ ^ 2 ≤ ∑ a, ‖(analyticQ e.G e.β *ᵥ v) a‖ ^ 2 :=
    Finset.single_le_sum (f := fun a => ‖(analyticQ e.G e.β *ᵥ v) a‖ ^ 2)
      (fun a _ => by positivity) (Finset.mem_univ x)
  rw [hv1] at h
  rw [hQv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le, norm_pow] at hterm
  have hG : C⁻¹ ≤ ‖e.G x x‖ := by
    rw [← hdiag x]
    exact (hyb x).1.trans (Complex.abs_im_le_norm (e.ν x) |>.trans' (le_abs_self _))
  have h1 : (e.β * ‖e.G x x‖ ^ 2) ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith
  have h2 : e.β * ‖e.G x x‖ ^ 2 ≤ 1 / 2 :=
    (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).1 h1
  have h3 : C⁻¹ ^ 2 ≤ ‖e.G x x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hG 2
  have h4 : e.β * C⁻¹ ^ 2 ≤ 1 / 2 := (mul_le_mul_of_nonneg_left h3 hβ.le).trans h2
  have h5 : e.β = e.β * C⁻¹ ^ 2 * C ^ 2 := by field_simp
  rw [h5]
  nlinarith [sq_nonneg C]

/-- `J₀ ≤ C²A⁴` tested at the diagonal entry: `βmy_x² ≤ J₀` since `|C_xx| ≥ βy_x²`. -/
private theorem jrs_J_lower (e : RespData l) (C A : ℝ) (hm : 0 < e.m) (hβ : 0 < e.β)
    (hy : ∀ x, 0 < e.y x) (hdiag : ∀ x, e.ν x = e.G x x) (hJ : e.J 0 ≤ C ^ 2 * A ^ 4)
    (x : Site l) : e.β * e.m * e.y x ^ 2 ≤ C ^ 2 * A ^ 4 := by
  refine le_trans ?_ hJ
  have hmass : ∀ b, 0 < e.mass b := fun b => by
    simp only [RespData.mass, RespData.h]
    exact mul_pos (div_pos hβ hm) (pow_pos (hy b) 2)
  have hD : ∀ a b, 0 ≤ e.D a b := fun a b => by
    simp only [RespData.D]
    have := hmass a
    have := hmass b
    positivity
  have h1 : ∑ b, e.mass b * e.rho x b ^ (2 * 0) * e.D x b ^ 2 ≤ e.J 0 := by
    unfold RespData.J
    exact le_ciSup (f := fun a => ∑ b, e.mass b * e.rho a b ^ (2 * 0) * e.D a b ^ 2)
      (Set.finite_range _).bddAbove x
  refine le_trans ?_ h1
  refine le_trans ?_ (Finset.single_le_sum (f := fun b => e.mass b * e.rho x b ^ (2 * 0) *
    e.D x b ^ 2) (fun b _ => mul_nonneg (mul_nonneg (hmass b).le (by simp)) (sq_nonneg _))
    (Finset.mem_univ x))
  simp only [mul_zero, pow_zero, mul_one]
  have hCxx : ‖e.C x x‖ = e.β * e.y x * ‖e.G x x‖ := by
    rw [RespData.C, Matrix.of_apply]
    have h := Real.mul_self_sqrt (hy x).le
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ,
      abs_of_nonneg (Real.sqrt_nonneg (e.y x))]
    rw [show e.β * Real.sqrt (e.y x) * ‖e.G x x‖ * Real.sqrt (e.y x) =
      e.β * (Real.sqrt (e.y x) * Real.sqrt (e.y x)) * ‖e.G x x‖ by ring, h]
  have hG : e.y x ≤ ‖e.G x x‖ := by
    rw [← hdiag x]
    exact le_abs_self _ |>.trans (Complex.abs_im_le_norm (e.ν x))
  have hK : e.β * e.y x ^ 2 ≤ ‖e.C x x‖ := by
    rw [hCxx]
    have := hy x
    nlinarith [mul_le_mul_of_nonneg_left hG (mul_nonneg hβ.le (hy x).le)]
  have hc : e.mass x = e.β * e.y x ^ 2 / e.m := by
    simp only [RespData.mass, RespData.h]
    ring
  set K := ‖e.C x x‖ with hKdef
  set y := e.y x with hydef
  have hy0 := hy x
  have hc0 := hmass x
  have hDxx : e.D x x = K ^ 2 / (e.m * e.mass x * e.mass x) := rfl
  rw [hDxx]
  have hK4 : (e.β * y ^ 2) ^ 4 ≤ K ^ 4 := pow_le_pow_left₀ (by positivity) hK 4
  have hR : e.mass x * (K ^ 2 / (e.m * e.mass x * e.mass x)) ^ 2 =
      K ^ 4 / (e.m ^ 2 * e.mass x ^ 3) := by
    field_simp
  rw [hR, le_div_iff₀ (by positivity), hc]
  have heq : e.β * e.m * y ^ 2 * (e.m ^ 2 * (e.β * y ^ 2 / e.m) ^ 3) = (e.β * y ^ 2) ^ 4 := by
    field_simp
  rw [heq]
  exact hK4

/-- `u/m ≤ C log u` and `C⁵ log u ≤ u` give `m ≥ C⁴`. -/
private theorem jrs_m_ge (C u m : ℝ) (hC1 : 1 ≤ C) (hm : 0 < m) (hu : 1 ≤ u)
    (hlog : u / m ≤ C * Real.log u) (hrow : C ^ 5 * Real.log u ≤ u) : C ^ 4 ≤ m := by
  have hC0 : 0 < C := by linarith
  have hlm : u ≤ C * Real.log u * m := by
    rw [div_le_iff₀ hm] at hlog
    linarith
  have hp : 0 < C * Real.log u := by
    by_contra hn
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) hm.le
    linarith
  have h1 : C ^ 4 * (C * Real.log u) ≤ m * (C * Real.log u) := by
    calc C ^ 4 * (C * Real.log u) = C ^ 5 * Real.log u := by ring
      _ ≤ u := hrow
      _ ≤ C * Real.log u * m := hlm
      _ = m * (C * Real.log u) := by ring
  exact le_of_mul_le_mul_right h1 hp

/-- The form order (§20.1 [sub:closure-3]) from a relative form bound and `ℒ ⪰ 0`
(the local Poincaré inequality with `C_g > 0`). -/
private theorem jrs_loewner (d d' : RespData l) (Cg ξ η : ℝ) (hCg : 0 < Cg)
    (hLP : LocalPoinc d Cg)
    (hrel : ∀ f : Site l → ℝ, |f ⬝ᵥ ((d'.Lap - d.Lap) *ᵥ f)| ≤ η * (f ⬝ᵥ (d.Lap *ᵥ f)))
    (hη : η ≤ ξ) :
    LoewnerLe ((1 - ξ) • d.Lap) d'.Lap ∧ LoewnerLe d'.Lap ((1 + ξ) • d.Lap) := by
  have hpos : ∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (d.Lap *ᵥ f) := by
    intro f
    have h := hLP f
    have h0 : 0 ≤ d.h ^ 2 * ∑ x, ∑ z,
        (if (torusDist x z : ℝ) ≤ 4 / Real.sqrt d.h then (f x - f z) ^ 2 else 0) :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ => by
        split_ifs <;> positivity)
    have := h0.trans h
    exact nonneg_of_mul_nonneg_right this hCg
  have hsplit : ∀ f : Site l → ℝ, f ⬝ᵥ (d'.Lap *ᵥ f) =
      f ⬝ᵥ (d.Lap *ᵥ f) + f ⬝ᵥ ((d'.Lap - d.Lap) *ᵥ f) := by
    intro f
    rw [sub_mulVec, dotProduct_sub]
    ring
  refine ⟨fun f => ?_, fun f => ?_⟩
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul, hsplit]
    have h1 := hrel f
    have h2 := hpos f
    have h3 : η * (f ⬝ᵥ (d.Lap *ᵥ f)) ≤ ξ * (f ⬝ᵥ (d.Lap *ᵥ f)) :=
      mul_le_mul_of_nonneg_right hη h2
    have h4 := neg_abs_le (f ⬝ᵥ ((d'.Lap - d.Lap) *ᵥ f))
    nlinarith
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul, hsplit]
    have h1 := hrel f
    have h2 := hpos f
    have h3 : η * (f ⬝ᵥ (d.Lap *ᵥ f)) ≤ ξ * (f ⬝ᵥ (d.Lap *ᵥ f)) :=
      mul_le_mul_of_nonneg_right hη h2
    have h4 := le_abs_self (f ⬝ᵥ ((d'.Lap - d.Lap) *ᵥ f))
    nlinarith

/-! ### The change of the kernel of the form -/

omit [NeZero l] in
/-- The torus distance is symmetric. -/
private theorem jrs_torusDist_comm (x z : Site l) : torusDist x z = torusDist z x := by
  simp only [torusDist, cyclicDist, min_comm]

/-- The exponential weight of the column at `x` is `e^{q r_xz^b}`. -/
private theorem jrs_setWeight_single (d : RespData l) (q bS R : ℝ) (x z : Site l) :
    Real.exp (q * (rhoSet d z {x} / R) ^ bS) = Real.exp (q * rDist d R x z ^ bS) := by
  have h : rhoSet d z {x} = d.rho x z := by
    rw [rhoSet, Finset.coe_singleton, Set.image_singleton, csInf_singleton, RespData.rho,
      RespData.rho, jrs_torusDist_comm]
  rw [h, rDist]

set_option maxHeartbeats 400000 in
-- the proof elaborates three column sums and their weighted norms in one context
/-- The kernel change `B' = |T⁰⁺ − T⁰|` from the weighted bound of
the columns at rate `q` with `2q ≤ a_*`: if the weighted columns
`‖w_x(Y⁺_x − Y_x)‖₂ ≤ ξ_w`, `|y⁺ − y| ≤ Ty`, and `Σ_z e^{a_*r_xz^b}𝒫_xz ≤ C`, then
`Σ_z e^{q r_xz^b}B'_xz ≤ 9(ξ_w + T(1 + C))c_x` (Cauchy–Schwarz on the columns of `C⁺ − C`). -/
private theorem jrs_kernel (d d' : RespData l) (R q bS aS C T ξw : ℝ)
    (hm : 0 < d.m) (hβ : 0 < d.β) (hm' : d'.m = d.m) (hβ' : d'.β = d.β)
    (hy : ∀ x, 0 < d.y x) (hy' : ∀ x, 0 < d'.y x) (hT : 0 < T) (hT1 : T ≤ 1)
    (hyT : ∀ x, |d'.y x - d.y x| ≤ T * d.y x)
    (hs : ∀ x z, d.C x z = d.C z x) (hs' : ∀ x z, d'.C x z = d'.C z x)
    (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.β * d.y x ^ 2)
    (hrow' : ∀ x, ∑ z, ‖d'.C x z‖ ^ 2 = d'.β * d'.y x ^ 2)
    (hR : 0 < R) (h2q : 2 * q ≤ aS) (hC : 0 ≤ C)
    (hSF : ∀ x, ∑ z, Real.exp (aS * rDist d R x z ^ bS) * d.P x z ≤ C)
    (hcol : ∀ x, wNorm 2 d.mass (setWeight d q bS R {x} *ᵥ (colY d' x - colY d x)) ≤ ξw)
    (x : Site l) :
    ∑ z, Real.exp (q * rDist d R x z ^ bS) * |d'.T0 x z - d.T0 x z| ≤
      9 * (ξw + T * (1 + C)) * d.mass x := by
  -- notation
  set ω : Site l → ℝ := fun z => Real.exp (q * rDist d R x z ^ bS) with hω
  set yx := d.y x with hyx
  set yx' := d'.y x with hyx'
  have hy0 := hy x
  have hy0' := hy' x
  have hmass : ∀ b, 0 < d.mass b := fun b => by
    simp only [RespData.mass, RespData.h]
    exact mul_pos (div_pos hβ hm) (pow_pos (hy b) 2)
  have hmW : d.m * d.mass x = d.β * yx ^ 2 := by
    rw [jrs_mW d hm.ne' x]
    rfl
  have hmW' : d'.m * d'.mass x = d.β * yx' ^ 2 := by
    rw [jrs_mW d' (by rw [hm']; exact hm.ne') x, ← hβ']
    rfl
  set σ := Real.sqrt (d.m * d.mass x) with hσ
  set σ' := Real.sqrt (d'.m * d'.mass x) with hσ'
  have hσe : σ = Real.sqrt d.β * yx := by
    rw [hσ, hmW, Real.sqrt_mul hβ.le, Real.sqrt_sq hy0.le]
  have hσe' : σ' = Real.sqrt d.β * yx' := by
    rw [hσ', hmW', Real.sqrt_mul hβ.le, Real.sqrt_sq hy0'.le]
  have hsβ : 0 < Real.sqrt d.β := Real.sqrt_pos.2 hβ
  have hsβ2 : Real.sqrt d.β ^ 2 = d.β := Real.sq_sqrt hβ.le
  have hσ0 : 0 < σ := by rw [hσe]; positivity
  have hσ0' : 0 < σ' := by rw [hσe']; positivity
  have hσ2 : σ ^ 2 = d.m * d.mass x := Real.sq_sqrt (by rw [hmW]; positivity)
  have hσ2' : σ' ^ 2 = d.β * yx' ^ 2 := by rw [hσe', mul_pow, hsβ2]
  have hdσ : (σ' - σ) ^ 2 ≤ T ^ 2 * σ ^ 2 := by
    rw [hσe, hσe']
    have h1 := hyT x
    have h2 : (yx' - yx) ^ 2 ≤ (T * yx) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc (Real.sqrt d.β * yx' - Real.sqrt d.β * yx) ^ 2 = Real.sqrt d.β ^ 2 * (yx' - yx) ^ 2 := by
          ring
      _ ≤ Real.sqrt d.β ^ 2 * (T * yx) ^ 2 := by gcongr
      _ = T ^ 2 * (Real.sqrt d.β * yx) ^ 2 := by ring
  have hσ4 : σ' ^ 2 ≤ 4 * σ ^ 2 := by
    rw [hσe, hσe']
    have h1 := hyT x
    have h2 : yx' ≤ 2 * yx := by
      have := (abs_le.1 h1).2
      nlinarith
    have h3 : yx' ^ 2 ≤ (2 * yx) ^ 2 := pow_le_pow_left₀ hy0'.le h2 2
    calc (Real.sqrt d.β * yx') ^ 2 = Real.sqrt d.β ^ 2 * yx' ^ 2 := by ring
      _ ≤ Real.sqrt d.β ^ 2 * (2 * yx) ^ 2 := by gcongr
      _ = 4 * (Real.sqrt d.β * yx) ^ 2 := by ring
  -- the columns
  set a : Site l → ℂ := fun z => d.C z x with ha
  set a' : Site l → ℂ := fun z => d'.C z x with ha'
  set Y : Site l → ℂ := colY d x with hY
  set Y' : Site l → ℂ := colY d' x with hY'
  have haY : ∀ z, a z = (σ : ℂ) * Y z := fun z => by
    simp only [ha, hY, colY]
    rw [← hσ]
    have : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hσ0.ne'
    field_simp
  have haY' : ∀ z, a' z = (σ' : ℂ) * Y' z := fun z => by
    simp only [ha', hY', colY]
    rw [← hσ']
    have : (σ' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hσ0'.ne'
    field_simp
  have hω0 : ∀ z, 0 ≤ ω z := fun z => (Real.exp_pos _).le
  -- (i) the weighted column of `Y⁺ − Y`
  have hξw0 : 0 ≤ ξw := (jrs_wNorm_nonneg hmass 2 _).trans (hcol x)
  have hi : ∑ z, ω z ^ 2 * ‖Y' z - Y z‖ ^ 2 ≤ ξw ^ 2 := by
    have h := hcol x
    have hv : ∀ z, (setWeight d q bS R {x} *ᵥ (colY d' x - colY d x)) z =
        ((ω z : ℝ) : ℂ) * (Y' z - Y z) := fun z => by
      simp only [setWeight, mulVec_diagonal, jrs_setWeight_single, hω, hY, hY', Pi.sub_apply]
    set S := ∑ z, ω z ^ 2 * ‖Y' z - Y z‖ ^ 2 with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun z _ => by positivity
    have hW : wNorm 2 d.mass (setWeight d q bS R {x} *ᵥ (colY d' x - colY d x)) =
        S ^ (1 / 2 : ℝ) := by
      unfold wNorm
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hv z, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hω0 z)]
      norm_num
      ring
    rw [hW] at h
    have h2 : (S ^ (1 / 2 : ℝ)) ^ 2 ≤ ξw ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_nonneg hS0 _) h 2
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hS0, show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by
      norm_num, Real.rpow_one] at h2
  -- (ii) the weighted column before the join
  have hii : ∑ z, ω z ^ 2 * ‖Y z‖ ^ 2 ≤ C := by
    refine le_trans (Finset.sum_le_sum fun z _ => ?_) (hSF x)
    have hP : ‖Y z‖ ^ 2 = d.P x z := by
      simp only [hY, colY, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        div_pow, Real.sq_sqrt (by rw [hmW]; positivity : (0 : ℝ) ≤ d.m * d.mass x)]
      simp only [RespData.P, RespData.D, hs x z]
      have := hmass z
      field_simp
    rw [hP]
    have hP0 : 0 ≤ d.P x z := by
      rw [← hP]
      positivity
    refine mul_le_mul_of_nonneg_right ?_ hP0
    have hr : 0 ≤ rDist d R x z ^ bS := by
      refine Real.rpow_nonneg ?_ _
      simp only [rDist, RespData.rho]
      positivity
    rw [hω, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    nlinarith
  -- (iii) the columns of `C` and `C⁺`
  have hiii : ∑ z, ‖a z‖ ^ 2 = σ ^ 2 := by
    rw [hσ2, hmW, ← hrow x]
    exact Finset.sum_congr rfl fun z _ => by
      change ‖d.C z x‖ ^ 2 = ‖d.C x z‖ ^ 2
      rw [hs z x]
  have hiii' : ∑ z, ‖a' z‖ ^ 2 = σ' ^ 2 := by
    rw [hσ2', ← hβ', ← hrow' x]
    exact Finset.sum_congr rfl fun z _ => by
      change ‖d'.C z x‖ ^ 2 = ‖d'.C x z‖ ^ 2
      rw [hs' z x]
  -- pointwise bounds
  set ε := ξw + T * (1 + C) with hε
  have hε0 : 0 < ε := by positivity
  have hpt : ∀ z, ω z * |d'.T0 x z - d.T0 x z| ≤
      (1 / d.m) * ((1 / (2 * ε)) * (ω z ^ 2 * ‖a' z - a z‖ ^ 2) +
        (ε / 2) * (‖a' z‖ + ‖a z‖) ^ 2) := by
    intro z
    have hT0 : d'.T0 x z - d.T0 x z = (‖a' z‖ ^ 2 - ‖a z‖ ^ 2) / d.m := by
      simp only [RespData.T0, hm', ha, ha', hs x z, hs' x z]
      ring
    rw [hT0, abs_div, abs_of_pos hm]
    have h1 : |‖a' z‖ ^ 2 - ‖a z‖ ^ 2| ≤ ‖a' z - a z‖ * (‖a' z‖ + ‖a z‖) := by
      rw [show ‖a' z‖ ^ 2 - ‖a z‖ ^ 2 = (‖a' z‖ - ‖a z‖) * (‖a' z‖ + ‖a z‖) by ring, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖a' z‖ + ‖a z‖)]
      exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)
    have h2 : ω z * (‖a' z - a z‖ * (‖a' z‖ + ‖a z‖)) ≤
        (1 / (2 * ε)) * (ω z ^ 2 * ‖a' z - a z‖ ^ 2) + (ε / 2) * (‖a' z‖ + ‖a z‖) ^ 2 := by
      set u := ω z * ‖a' z - a z‖
      set v := ‖a' z‖ + ‖a z‖
      have hsq : 0 ≤ (u - ε * v) ^ 2 := sq_nonneg _
      have : ω z * (‖a' z - a z‖ * v) = u * v := by ring
      rw [this, show ω z ^ 2 * ‖a' z - a z‖ ^ 2 = u ^ 2 by ring]
      rw [div_mul_eq_mul_div, one_mul, div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
      nlinarith
    calc ω z * (|‖a' z‖ ^ 2 - ‖a z‖ ^ 2| / d.m)
        = (1 / d.m) * (ω z * |‖a' z‖ ^ 2 - ‖a z‖ ^ 2|) := by ring
      _ ≤ (1 / d.m) * (ω z * (‖a' z - a z‖ * (‖a' z‖ + ‖a z‖))) := by
          gcongr
      _ ≤ _ := by gcongr
  have hdiff : ∀ z, ‖a' z - a z‖ ^ 2 ≤ 2 * σ' ^ 2 * ‖Y' z - Y z‖ ^ 2 +
      2 * (σ' - σ) ^ 2 * ‖Y z‖ ^ 2 := by
    intro z
    have he : a' z - a z = (σ' : ℂ) * (Y' z - Y z) + ((σ' - σ : ℝ) : ℂ) * Y z := by
      rw [haY, haY']
      push_cast
      ring
    rw [he]
    have h1 := norm_add_le ((σ' : ℂ) * (Y' z - Y z)) (((σ' - σ : ℝ) : ℂ) * Y z)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hσ0'.le,
      Real.norm_eq_abs] at h1
    have h2 : (‖(σ' : ℂ) * (Y' z - Y z) + ((σ' - σ : ℝ) : ℂ) * Y z‖) ^ 2 ≤
        (σ' * ‖Y' z - Y z‖ + |σ' - σ| * ‖Y z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine h2.trans ?_
    have h3 : |σ' - σ| ^ 2 = (σ' - σ) ^ 2 := sq_abs _
    nlinarith [sq_nonneg (σ' * ‖Y' z - Y z‖ - |σ' - σ| * ‖Y z‖)]
  -- sums
  change ∑ z, ω z * |d'.T0 x z - d.T0 x z| ≤ 9 * ε * d.mass x
  have hmx : σ ^ 2 / d.m = d.mass x := by
    rw [hσ2]
    field_simp
  clear_value ω σ σ' a a' Y Y' yx yx'
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = ε := ⟨_, rfl⟩
  rw [← hε'] at hpt ⊢
  clear_value ε
  have hε'0 : 0 < ε' := hε' ▸ hε0
  have hsum1 : ∑ z, ω z ^ 2 * ‖a' z - a z‖ ^ 2 ≤ 8 * σ ^ 2 * ε' ^ 2 := by
    calc ∑ z, ω z ^ 2 * ‖a' z - a z‖ ^ 2
        ≤ ∑ z, (2 * σ' ^ 2 * (ω z ^ 2 * ‖Y' z - Y z‖ ^ 2) +
            2 * (σ' - σ) ^ 2 * (ω z ^ 2 * ‖Y z‖ ^ 2)) := Finset.sum_le_sum fun z _ => by
          have h := mul_le_mul_of_nonneg_left (hdiff z) (sq_nonneg (ω z))
          refine h.trans (le_of_eq ?_)
          ring
      _ = 2 * σ' ^ 2 * (∑ z, ω z ^ 2 * ‖Y' z - Y z‖ ^ 2) +
            2 * (σ' - σ) ^ 2 * ∑ z, ω z ^ 2 * ‖Y z‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 2 * (4 * σ ^ 2) * ξw ^ 2 + 2 * (T ^ 2 * σ ^ 2) * C := by
          gcongr
      _ ≤ 8 * σ ^ 2 * ε' ^ 2 := by
          have hC1 : C ≤ (1 + C) ^ 2 := by
            have h := sq_nonneg C
            have h2 : (1 + C) ^ 2 = 1 + 2 * C + C ^ 2 := by ring
            rw [h2]
            linarith
          have h8 : 8 * ξw ^ 2 + 2 * T ^ 2 * C ≤ 8 * ε' ^ 2 := by
            have h0 : 0 ≤ ξw * (T * (1 + C)) := by positivity
            have e1 : 8 * ε' ^ 2 =
                8 * ξw ^ 2 + 16 * (ξw * (T * (1 + C))) + 8 * (T ^ 2 * (1 + C) ^ 2) := by
              rw [hε', hε]
              ring
            have e2 : T ^ 2 * C ≤ T ^ 2 * (1 + C) ^ 2 := mul_le_mul_of_nonneg_left hC1 (sq_nonneg T)
            have e3 : 0 ≤ T ^ 2 * (1 + C) ^ 2 := by positivity
            rw [e1]
            linarith
          calc 2 * (4 * σ ^ 2) * ξw ^ 2 + 2 * (T ^ 2 * σ ^ 2) * C =
              σ ^ 2 * (8 * ξw ^ 2 + 2 * T ^ 2 * C) := by ring
            _ ≤ σ ^ 2 * (8 * ε' ^ 2) := by gcongr
            _ = 8 * σ ^ 2 * ε' ^ 2 := by ring
  have hsum2 : ∑ z, (‖a' z‖ + ‖a z‖) ^ 2 ≤ 10 * σ ^ 2 := by
    calc ∑ z, (‖a' z‖ + ‖a z‖) ^ 2 ≤ ∑ z, (2 * ‖a' z‖ ^ 2 + 2 * ‖a z‖ ^ 2) :=
          Finset.sum_le_sum fun z _ => by
            have e : 2 * ‖a' z‖ ^ 2 + 2 * ‖a z‖ ^ 2 - (‖a' z‖ + ‖a z‖) ^ 2 =
                (‖a' z‖ - ‖a z‖) ^ 2 := by ring
            linarith [sq_nonneg (‖a' z‖ - ‖a z‖)]
      _ = 2 * σ' ^ 2 + 2 * σ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hiii, hiii']
      _ ≤ 10 * σ ^ 2 := by linarith
  calc ∑ z, ω z * |d'.T0 x z - d.T0 x z|
      ≤ ∑ z, (1 / d.m) * ((1 / (2 * ε')) * (ω z ^ 2 * ‖a' z - a z‖ ^ 2) +
          (ε' / 2) * (‖a' z‖ + ‖a z‖) ^ 2) := Finset.sum_le_sum fun z _ => hpt z
    _ = (1 / d.m) * ((1 / (2 * ε')) * (∑ z, ω z ^ 2 * ‖a' z - a z‖ ^ 2) +
          (ε' / 2) * ∑ z, (‖a' z‖ + ‖a z‖) ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (1 / d.m) * ((1 / (2 * ε')) * (8 * σ ^ 2 * ε' ^ 2) + (ε' / 2) * (10 * σ ^ 2)) := by
        have h1 : (0 : ℝ) ≤ 1 / d.m := (one_div_pos.2 hm).le
        have h2 : (0 : ℝ) ≤ 1 / (2 * ε') := (one_div_pos.2 (by linarith)).le
        have h3 : (0 : ℝ) ≤ ε' / 2 := by linarith
        exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsum1 h2)
          (mul_le_mul_of_nonneg_left hsum2 h3)) h1
    _ = 9 * ε' * (σ ^ 2 / d.m) := by
        field_simp
        ring
    _ = 9 * ε' * d.mass x := by rw [hmx]

/-! ### The exponent rows -/

/-- The exponent rows of a join in base `𝔟`: for every `K, K'` and all large
`𝔟`, `K(1 + log 𝔟)𝔟^{40d}𝔟^{2κ_w}t_* ≤ 𝔟^{−b_j}` (slack `b_c − 52κ_w − 40d − b_j > 0`) and
`K'(1 + log 𝔟)𝔟^{2d}δ ≤ t_*` (slack `50κ_w − 2d > 0`), `δ = 𝔟^{−b_c}`. -/
private theorem jrs_rows (K K' : ℝ) : ∃ b₀ : ℝ, 2 ≤ b₀ ∧ ∀ 𝔟 : ℝ, b₀ ≤ 𝔟 →
    K * (1 + Real.log 𝔟) * ((𝔟 ^ dExp) ^ 40 * (𝔟 ^ kwExp) ^ 2 * tStar 𝔟) ≤ 𝔟 ^ (-bjExp) ∧
    K' * (1 + Real.log 𝔟) * ((𝔟 ^ dExp) ^ 2 * 𝔟 ^ (-bcExp)) ≤ tStar 𝔟 := by
  have he1 : (0 : ℝ) < bcExp - 52 * kwExp - 40 * dExp - bjExp := by
    norm_num [bcExp, kwExp, dExp, bjExp]
  have he2 : (0 : ℝ) < 50 * kwExp - 2 * dExp := by norm_num [kwExp, dExp]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((CommonJump.ev_small he1 K).and
    ((CommonJump.ev_small he2 K').and (Filter.eventually_ge_atTop (2 : ℝ))))
  refine ⟨max N 2, le_max_right _ _, fun 𝔟 h𝔟 => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN 𝔟 ((le_max_left _ _).trans h𝔟)
  have h0 : 0 < 𝔟 := by linarith
  have hpow : ∀ (a : ℝ) (n : ℕ), (𝔟 ^ a) ^ n = 𝔟 ^ (a * n) := fun a n => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
  have hb0 : 0 < 𝔟 ^ (-bjExp) := Real.rpow_pos_of_pos h0 _
  constructor
  · have e : (𝔟 ^ dExp) ^ 40 * (𝔟 ^ kwExp) ^ 2 * tStar 𝔟 =
        𝔟 ^ (-(bcExp - 52 * kwExp - 40 * dExp - bjExp)) * 𝔟 ^ (-bjExp) := by
      rw [hpow, hpow, tStar, ← Real.rpow_add h0, ← Real.rpow_add h0, ← Real.rpow_add h0]
      congr 1
      push_cast
      ring
    rw [e, ← mul_assoc]
    calc K * (1 + Real.log 𝔟) * 𝔟 ^ (-(bcExp - 52 * kwExp - 40 * dExp - bjExp)) *
          𝔟 ^ (-bjExp) ≤ 1 * 𝔟 ^ (-bjExp) := mul_le_mul_of_nonneg_right h1 hb0.le
      _ = 𝔟 ^ (-bjExp) := one_mul _
  · have e : (𝔟 ^ dExp) ^ 2 * 𝔟 ^ (-bcExp) = 𝔟 ^ (-(50 * kwExp - 2 * dExp)) * tStar 𝔟 := by
      rw [hpow, tStar, ← Real.rpow_add h0, ← Real.rpow_add h0]
      congr 1
      push_cast
      ring
    rw [e, ← mul_assoc]
    calc K' * (1 + Real.log 𝔟) * 𝔟 ^ (-(50 * kwExp - 2 * dExp)) * tStar 𝔟 ≤ 1 * tStar 𝔟 :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos h0 _).le
      _ = tStar 𝔟 := one_mul _

/-- The row in base `u`: for all large `u`, `C⁵ log u ≤ u`. -/
private theorem jrs_row_m (C : ℝ) (hC : 0 < C) : ∃ m₁ : ℝ, 1 ≤ m₁ ∧ ∀ u : ℝ, m₁ ≤ u →
    C ^ 5 * Real.log u ≤ u := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((CommonJump.ev_small (e := 1) one_pos (C ^ 5)).and
    (Filter.eventually_ge_atTop (1 : ℝ)))
  refine ⟨max N 1, le_max_right _ _, fun u hu => ?_⟩
  obtain ⟨h1, h2⟩ := hN u ((le_max_left _ _).trans hu)
  have h0 : 0 < u := by linarith
  rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one h0] at h1
  have : 0 ≤ C ^ 5 := by positivity
  nlinarith

omit [NeZero l] in
/-- The parameter bounds of a join in the units
`Z = X s^{40}k²t_*` (`X = 1 + log 𝔟`, `s = 𝔟^d`, `k = 𝔟^{κ_w}`), for `ρ = C_dR²`, `δ ≤ t_*`,
`R ≤ s`, `K_Q ≤ K₁X`, `M₁ ≤ Ck` and `P ≤ k`. -/
private theorem jrs_bounds {Cs Ca Cp Ce Cd K₁ C X s k T δ R KQ M₁ P : ℝ}
    (hCs : 0 ≤ Cs) (hCa : 0 ≤ Ca) (hCp : 0 ≤ Cp) (hCe : 0 ≤ Ce) (hCd : 1 ≤ Cd)
    (hC : 0 ≤ C) (hK₁ : 0 ≤ K₁) (hX : 1 ≤ X) (hs : 1 ≤ s) (hk : 1 ≤ k) (hT : 0 ≤ T)
    (hδ : 0 ≤ δ) (hδT : δ ≤ T) (hR : 1 ≤ R) (hRs : R ≤ s) (hKQ : KQ ≤ K₁ * X)
    (hM0 : 0 ≤ M₁) (hM : M₁ ≤ C * k) (hP0 : 0 ≤ P) (hP : P ≤ k) :
    Cs * KQ * (Cd * R ^ 2) * (δ + T) ≤ (2 * Cs * K₁ * Cd) * (X * (s ^ 40 * k ^ 2 * T)) ∧
    Ce * (Cd * R ^ 2) * R ^ 2 * (δ + T) ≤ (2 * Ce * Cd) * (X * (s ^ 40 * k ^ 2 * T)) ∧
    2 * T + 4 * (Cd * R ^ 2) * (δ + T) ≤ (10 * Cd) * (X * (s ^ 40 * k ^ 2 * T)) ∧
    Ca * KQ * (Cd * R ^ 2) ^ 13 * (δ + T) ≤
      (2 * Ca * K₁ * Cd ^ 13) * (X * (s ^ 40 * k ^ 2 * T)) ∧
    Cp * KQ * (Cd * R ^ 2) ^ 13 * M₁ * (δ + T) ≤
      (2 * Cp * K₁ * Cd ^ 13 * C) * (X * (s ^ 40 * k ^ 2 * T)) ∧
    Ce * KQ * (Cd * R ^ 2) ^ 16 * R ^ 4 * M₁ * (δ + T) * P * R ^ 4 ≤
      (2 * Ce * K₁ * Cd ^ 16 * C) * (X * (s ^ 40 * k ^ 2 * T)) ∧
    T * R ^ 4 ≤ X * (s ^ 40 * k ^ 2 * T) := by
  have hR0 : 0 ≤ R := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hk0 : 0 ≤ k := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hδT2 : δ + T ≤ 2 * T := by linarith
  have hdt0 : 0 ≤ δ + T := by linarith
  have hρ : Cd * R ^ 2 ≤ Cd * s ^ 2 := by gcongr
  have hρ0 : 0 ≤ Cd * R ^ 2 := by positivity
  have hsp : ∀ n : ℕ, n ≤ 40 → s ^ n ≤ s ^ 40 := fun n hn => pow_le_pow_right₀ hs hn
  have hk2 : 1 ≤ k ^ 2 := one_le_pow₀ hk
  have hZ : ∀ n : ℕ, n ≤ 40 → X * (s ^ n * T) ≤ X * (s ^ 40 * k ^ 2 * T) := fun n hn => by
    have h1 : s ^ n * T ≤ s ^ 40 * T := mul_le_mul_of_nonneg_right (hsp n hn) hT
    have h2 : s ^ 40 * T ≤ s ^ 40 * k ^ 2 * T := by
      have : 0 ≤ s ^ 40 * T := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith)
  have hZk : ∀ n : ℕ, n ≤ 40 → X * (s ^ n * k ^ 2 * T) ≤ X * (s ^ 40 * k ^ 2 * T) := fun n hn => by
    have h1 : s ^ n * k ^ 2 * T ≤ s ^ 40 * k ^ 2 * T := by
      have : 0 ≤ k ^ 2 * T := by positivity
      have := mul_le_mul_of_nonneg_right (hsp n hn) this
      linarith [this]
    exact mul_le_mul_of_nonneg_left h1 (by linarith)
  have hZk1 : ∀ n : ℕ, n ≤ 40 → X * (s ^ n * k * T) ≤ X * (s ^ 40 * k ^ 2 * T) := fun n hn => by
    refine le_trans ?_ (hZk n hn)
    refine mul_le_mul_of_nonneg_left ?_ hX0
    have h0 : 0 ≤ s ^ n * T := by positivity
    have h1 : k ≤ k ^ 2 := by nlinarith
    calc s ^ n * k * T = (s ^ n * T) * k := by ring
      _ ≤ (s ^ n * T) * k ^ 2 := mul_le_mul_of_nonneg_left h1 h0
      _ = s ^ n * k ^ 2 * T := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc Cs * KQ * (Cd * R ^ 2) * (δ + T) ≤ Cs * (K₁ * X) * (Cd * s ^ 2) * (2 * T) := by
          gcongr
      _ = (2 * Cs * K₁ * Cd) * (X * (s ^ 2 * T)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hZ 2 (by norm_num)) (by positivity)
  · calc Ce * (Cd * R ^ 2) * R ^ 2 * (δ + T) ≤ Ce * (Cd * s ^ 2) * s ^ 2 * (2 * T) := by
          gcongr
      _ = (2 * Ce * Cd) * (1 * (s ^ 4 * T)) := by ring
      _ ≤ (2 * Ce * Cd) * (X * (s ^ 4 * T)) := by
          gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left (hZ 4 (by norm_num)) (by positivity)
  · have h1 : 2 * T ≤ 2 * Cd * (s ^ 2 * T) := by
      have : 1 ≤ Cd * s ^ 2 := one_le_mul_of_one_le_of_one_le hCd (one_le_pow₀ hs)
      nlinarith
    calc 2 * T + 4 * (Cd * R ^ 2) * (δ + T) ≤ 2 * T + 4 * (Cd * s ^ 2) * (2 * T) := by
          gcongr
      _ ≤ 2 * Cd * (s ^ 2 * T) + 8 * Cd * (s ^ 2 * T) := by nlinarith
      _ = (10 * Cd) * (1 * (s ^ 2 * T)) := by ring
      _ ≤ (10 * Cd) * (X * (s ^ 2 * T)) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left (hZ 2 (by norm_num)) (by positivity)
  · calc Ca * KQ * (Cd * R ^ 2) ^ 13 * (δ + T) ≤ Ca * (K₁ * X) * (Cd * s ^ 2) ^ 13 * (2 * T) := by
          gcongr
      _ = (2 * Ca * K₁ * Cd ^ 13) * (X * (s ^ 26 * T)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hZ 26 (by norm_num)) (by positivity)
  · calc Cp * KQ * (Cd * R ^ 2) ^ 13 * M₁ * (δ + T) ≤
          Cp * (K₁ * X) * (Cd * s ^ 2) ^ 13 * (C * k) * (2 * T) := by
          gcongr
      _ = (2 * Cp * K₁ * Cd ^ 13 * C) * (X * (s ^ 26 * k * T)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hZk1 26 (by norm_num)) (by positivity)
  · calc Ce * KQ * (Cd * R ^ 2) ^ 16 * R ^ 4 * M₁ * (δ + T) * P * R ^ 4 ≤
          Ce * (K₁ * X) * (Cd * s ^ 2) ^ 16 * s ^ 4 * (C * k) * (2 * T) * k * s ^ 4 := by
          gcongr
      _ = (2 * Ce * K₁ * Cd ^ 16 * C) * (X * (s ^ 40 * k ^ 2 * T)) := by ring
      _ ≤ _ := le_rfl
  · calc T * R ^ 4 ≤ T * s ^ 4 := by gcongr
      _ = 1 * (s ^ 4 * T) := by ring
      _ ≤ X * (s ^ 4 * T) := by gcongr
      _ ≤ _ := hZ 4 (by norm_num)

/-- `K_Q = log₂(l²C⁴)/2 + 3 ≤ K₁(1 + log 𝔟)` with `K₁ = (|C_L|A_b + 2|log C|)/log 2 + 3`, for
`l ≤ u^{C_L}`, `1 ≤ u ≤ 𝔟^{A_b}`. -/
private theorem jrs_KQ_le (C CL Ab u 𝔟 : ℝ) (l : ℕ) [NeZero l] (hC1 : 1 ≤ C) (hAb0 : 0 < Ab)
    (hu1 : 1 ≤ u) (h𝔟1 : 1 ≤ 𝔟) (hu𝔟 : u ≤ 𝔟 ^ Ab) (hl : (l : ℝ) ≤ u ^ CL) :
    Real.logb 2 ((Fintype.card (Site l) : ℝ) * C ^ 4) / 2 + 3 ≤
      ((|CL| * Ab + 2 * |Real.log C|) / Real.log 2 + 3) * (1 + Real.log 𝔟) := by
  have hu0 : 0 < u := by linarith
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog𝔟 : 0 ≤ Real.log 𝔟 := Real.log_nonneg h𝔟1
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) * l := by
    rw [Fintype.card_prod, ZMod.card]
    push_cast
    ring
  have hl1 : (1 : ℝ) ≤ l := by
    have : (0 : ℕ) < l := Nat.pos_of_ne_zero (NeZero.ne l)
    exact_mod_cast this
  have hlogl : Real.log l ≤ |CL| * Ab * Real.log 𝔟 := by
    have h1 : Real.log l ≤ CL * Real.log u := by
      rw [← Real.log_rpow hu0]
      exact Real.log_le_log (by linarith) hl
    have h2 : Real.log u ≤ Ab * Real.log 𝔟 := by
      rw [← Real.log_rpow h𝔟0]
      exact Real.log_le_log hu0 hu𝔟
    have h3 : 0 ≤ Real.log u := Real.log_nonneg hu1
    calc Real.log l ≤ CL * Real.log u := h1
      _ ≤ |CL| * Real.log u := mul_le_mul_of_nonneg_right (le_abs_self _) h3
      _ ≤ |CL| * (Ab * Real.log 𝔟) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = |CL| * Ab * Real.log 𝔟 := by ring
  have hlogR : Real.log ((Fintype.card (Site l) : ℝ) * C ^ 4) =
      2 * Real.log l + 4 * Real.log C := by
    have hC0 : (0 : ℝ) < C := by linarith
    have hl0 : (0 : ℝ) < l := by linarith
    rw [hcard, Real.log_mul (by positivity) (by positivity), Real.log_mul hl0.ne' hl0.ne',
      Real.log_pow]
    push_cast
    ring
  rw [Real.logb, hlogR]
  have hlC : Real.log C ≤ |Real.log C| := le_abs_self _
  have hA0 : 0 ≤ |CL| * Ab := by positivity
  have hb0 : 0 ≤ 2 * |Real.log C| := by positivity
  have e1 : (2 * Real.log l + 4 * Real.log C) / Real.log 2 / 2 + 3 =
      (Real.log l + 2 * Real.log C) / Real.log 2 + 3 := by
    field_simp
    ring
  have e2 : ((|CL| * Ab + 2 * |Real.log C|) / Real.log 2 + 3) * (1 + Real.log 𝔟) =
      ((|CL| * Ab + 2 * |Real.log C|) * (1 + Real.log 𝔟)) / Real.log 2 +
        3 * (1 + Real.log 𝔟) := by
    field_simp
  rw [e1, e2]
  have h3 : 3 ≤ 3 * (1 + Real.log 𝔟) := by linarith
  have h4 : (Real.log l + 2 * Real.log C) / Real.log 2 ≤
      ((|CL| * Ab + 2 * |Real.log C|) * (1 + Real.log 𝔟)) / Real.log 2 := by
    apply div_le_div_of_nonneg_right _ hlog2.le
    have h5 : |CL| * Ab * Real.log 𝔟 ≤ |CL| * Ab * (1 + Real.log 𝔟) :=
      mul_le_mul_of_nonneg_left (by linarith) hA0
    have h6 : 2 * |Real.log C| ≤ 2 * |Real.log C| * (1 + Real.log 𝔟) := by
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + Real.log 𝔟 by linarith) hb0
      linarith
    have e3 : (|CL| * Ab + 2 * |Real.log C|) * (1 + Real.log 𝔟) =
        |CL| * Ab * (1 + Real.log 𝔟) + 2 * |Real.log C| * (1 + Real.log 𝔟) := by ring
    rw [e3]
    linarith
  linarith

/-- The row sums of the kernel `T⁰ = |C|²/u` are the masses when `Σ_z|C_xz|² = βy_x²`. -/
private theorem jrs_T0_row (e : RespData l) (hm : e.m ≠ 0)
    (hrow : ∀ x, ∑ z, ‖e.C x z‖ ^ 2 = e.β * e.y x ^ 2) (x : Site l) :
    ∑ z, e.T0 x z = e.mass x := by
  simp only [RespData.T0]
  rw [← Finset.sum_div, hrow x]
  simp only [RespData.mass, RespData.h]
  field_simp

/-- `|√(1 + a) − 1| ≤ |a|` for `1 + a > 0`. -/
private theorem jrs_sqrt (a T : ℝ) (ha : |a| ≤ T) (h : 0 < 1 + a) :
    |Real.sqrt (1 + a) - 1| ≤ T := by
  set r := Real.sqrt (1 + a) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 + a := Real.sq_sqrt h.le
  have h1 : |r - 1| * (r + 1) = |a| := by
    have e : (r - 1) * (r + 1) = a := by nlinarith
    rw [← e, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ r + 1)]
  have h2 : |r - 1| ≤ |r - 1| * (r + 1) := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  linarith

/-- The form order at one join (§20.1 [sub:closure-3]): the kernel bound from the weighted columns,
then the relative form bound and `ℒ ⪰ 0`. -/
private theorem jrs_form (d d' : RespData l) (R qs bS aS C Cg Cf T ξw ξ : ℝ)
    (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (hdiag : ∀ x, d.ν x = d.G x x)
    (hm' : d'.m = d.m) (hβ' : d'.β = d.β) (hy' : ∀ x, 0 < d'.y x)
    (hroot' : d'.C⁻¹ =
      (realL d').map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL' : (realL d').IsSymm) (hdiag' : ∀ x, d'.ν x = d'.G x x)
    (hyC : ∀ x, C⁻¹ ≤ d.y x ∧ d.y x ≤ C) (hT0 : 0 < T) (hT1 : T ≤ 1)
    (hyT : ∀ x, |d'.y x - d.y x| ≤ T * d.y x) (hR1 : 1 ≤ R) (h2q : 2 * qs ≤ aS) (hC : 0 < C)
    (hCg : 0 < Cg) (hSF : ∀ x, ∑ z, Real.exp (aS * rDist d R x z ^ bS) * d.P x z ≤ C)
    (hcol : ∀ x, wNorm 2 d.mass (setWeight d qs bS R {x} *ᵥ (colY d' x - colY d x)) ≤ ξw)
    (hh1 : d.h ≤ 1) (hlℓ : 1 / Real.sqrt d.h ≤ (l : ℝ)) (hLP : LocalPoinc d Cg)
    (HF : ∀ (l : ℕ) [NeZero l] (d d' : RespData l) (R η : ℝ), 1 ≤ R → 0 ≤ η →
      0 < d.h → d.h ≤ 1 → 1 / Real.sqrt d.h ≤ (l : ℝ) → (∀ x, C⁻¹ ≤ d.y x ∧ d.y x ≤ C) →
      (∀ x z, d.T0 x z = d.T0 z x) → (∀ x z, d'.T0 x z = d'.T0 z x) →
      (∀ x, ∑ z, d.T0 x z = d.mass x) → (∀ x, ∑ z, d'.T0 x z = d'.mass x) →
      LocalPoinc d Cg →
      (∀ x, ∑ z, Real.exp (qs * rDist d R x z ^ bS) * |d'.T0 x z - d.T0 x z| ≤ η * d.mass x) →
      ∀ f : Site l → ℝ,
        |f ⬝ᵥ ((d'.Lap - d.Lap) *ᵥ f)| ≤ Cf * η * R ^ 4 * (f ⬝ᵥ (d.Lap *ᵥ f)))
    (hξ : Cf * (9 * (ξw + T * (1 + C))) * R ^ 4 ≤ ξ) :
    LoewnerLe ((1 - ξ) • d.Lap) d'.Lap ∧ LoewnerLe d'.Lap ((1 + ξ) • d.Lap) := by
  have hs := jrs_C_symm d hroot hL
  have hs' := jrs_C_symm d' hroot' hL'
  have hrow := jrs_row d hy hroot hL hdiag
  have hrow' := jrs_row d' hy' hroot' hL' hdiag'
  have hmass : ∀ b, 0 < d.mass b := fun b => by
    simp only [RespData.mass, RespData.h]
    exact mul_pos (div_pos hβ hm) (pow_pos (hy b) 2)
  have hξw0 : 0 ≤ ξw := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty (Site l))
    exact (jrs_wNorm_nonneg hmass 2 _).trans (hcol x₀)
  have hkern := jrs_kernel d d' R qs bS aS C T ξw hm hβ hm' hβ' hy hy' hT0 hT1 hyT hs hs' hrow
    hrow' (by linarith) h2q hC.le hSF hcol
  have hT0s : ∀ (e : RespData l), (∀ x z, e.C x z = e.C z x) → ∀ x z, e.T0 x z = e.T0 z x :=
    fun e he x z => by simp only [RespData.T0, he x z]
  have hrel := HF l d d' R (9 * (ξw + T * (1 + C))) hR1 (by positivity) (div_pos hβ hm) hh1 hlℓ
    hyC (hT0s d hs) (hT0s d' hs') (jrs_T0_row d hm.ne' hrow)
    (jrs_T0_row d' (by rw [hm']; exact hm.ne') hrow') hLP hkern
  exact jrs_loewner d d' Cg ξ (Cf * (9 * (ξw + T * (1 + C))) * R ^ 4) hCg hLP hrel hξ

/-- The conclusion at one join (§20.1 [sub:closure-3]) from its lines at their errors: the fixed
point with the factorization (20.1) [eq:W23], the new positive solution, the active, passive and
weighted bounds and the form order, all at the error `ξ`. -/
private theorem jrs_tail (d : RespData l) (E : Matrix (Site l) (Site l) ℝ) (hE : E.IsSymm)
    (R A C Cg Cf aS bS θ qs ρ δ T ξ ξw Q : ℝ) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (hdiag : ∀ x, d.ν x = d.G x x) (hm : 0 < d.m)
    (hyC : ∀ x, C⁻¹ ≤ d.y x ∧ d.y x ≤ C) (hC : 0 < C) (hCg : 0 < Cg) (hR1 : 1 ≤ R)
    (hδ0 : 0 ≤ δ) (hT0 : 0 < T) (hT1 : T < 1)
    (hst : JumpOk d E T ∧
      ∃ u : Site l → ℂ, (∀ x, ‖u x‖ ≤ T) ∧ (∀ x, 0 < 1 + (u x).im) ∧
        fieldMap (realL d) 1 (jumpPhi d E) (jumpW d) u = u ∧
        (jumpState d E T).ν = (fun x => d.ν x + (d.y x : ℂ) * u x) ∧
        (jumpState d E T).C =
          diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)) *
            (CommonJump.pencil (realL d) 1 (jumpPhi d E) u)⁻¹ *
            diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)) ∧
        ∃ F : Matrix (Site l) (Site l) ℂ,
          (CommonJump.pencil (realL d) 1 (jumpPhi d E) u)⁻¹ - d.C =
            (dpow 0.51 (realL d)).map Complex.ofReal * F *
              (dpow 0.51 (realL d)).map Complex.ofReal ∧
          ∀ f : Site l → ℂ, ∑ x, ‖(F *ᵥ f) x‖ ^ 2 ≤ (4 * ρ * (δ + T)) ^ 2 * ∑ x, ‖f x‖ ^ 2)
    {εa εp : ℝ} (hact : JumpActiveKer' d (jumpState d E T) εa) (hεa : εa ≤ ξ)
    (hpas : JumpPassive d (jumpState d E T) εp A) (hεp0 : 0 < εp) (hεp : εp ≤ ξ)
    (hwt : ∀ q : ℝ, 0 ≤ q → q ≤ θ * aS / 16 →
      JumpWeighted' d.mass d (jumpState d E T) ξw A q bS R ∧
      JumpWeighted' (jumpState d E T).mass d (jumpState d E T) ξw A q bS R)
    (hξw : ξw ≤ ξ) (hA : 0 < A) (hρ0 : 0 ≤ ρ) (hqs0 : 0 ≤ qs)
    (hQ : Q = qs) (hqθ : qs = θ * aS / 16) (h2q : 2 * qs ≤ aS)
    (hline : T + T + 4 * ρ * (δ + T) ≤ ξ)
    (hSF : ∀ x, ∑ z, Real.exp (aS * rDist d R x z ^ bS) * d.P x z ≤ C)
    (hh1 : d.h ≤ 1) (hlℓ : 1 / Real.sqrt d.h ≤ (l : ℝ)) (hLP : LocalPoinc d Cg)
    (HF : ∀ (l : ℕ) [NeZero l] (d d' : RespData l) (R η : ℝ), 1 ≤ R → 0 ≤ η →
      0 < d.h → d.h ≤ 1 → 1 / Real.sqrt d.h ≤ (l : ℝ) → (∀ x, C⁻¹ ≤ d.y x ∧ d.y x ≤ C) →
      (∀ x z, d.T0 x z = d.T0 z x) → (∀ x z, d'.T0 x z = d'.T0 z x) →
      (∀ x, ∑ z, d.T0 x z = d.mass x) → (∀ x, ∑ z, d'.T0 x z = d'.mass x) →
      LocalPoinc d Cg →
      (∀ x, ∑ z, Real.exp (qs * rDist d R x z ^ bS) * |d'.T0 x z - d.T0 x z| ≤ η * d.mass x) →
      ∀ f : Site l → ℝ,
        |f ⬝ᵥ ((d'.Lap - d.Lap) *ᵥ f)| ≤ Cf * η * R ^ 4 * (f ⬝ᵥ (d.Lap *ᵥ f)))
    (hform : Cf * (9 * (ξw + T * (1 + C))) * R ^ 4 ≤ ξ) :
    JumpOk d E T ∧
    (∃ (u : Site l → ℂ) (F : Matrix (Site l) (Site l) ℂ) (t₁ t₂ t₃ : ℝ),
      t₁ + t₂ + t₃ ≤ ξ ∧ 0 ≤ t₃ ∧ (∀ x, ‖u x‖ ≤ t₁) ∧
      (∀ x, |Real.sqrt (1 + (u x).im) - 1| ≤ t₂) ∧
      (∀ f : Site l → ℂ, ∑ x, ‖(F *ᵥ f) x‖ ^ 2 ≤ t₃ ^ 2 * ∑ x, ‖f x‖ ^ 2) ∧
      (jumpState d E T).ν = (fun x => d.ν x + (d.y x : ℂ) * u x) ∧
      (jumpState d E T).C = diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)) *
        (CommonJump.pencil (realL d) 1 (jumpPhi d E) u)⁻¹ *
        diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)) ∧
      (CommonJump.pencil (realL d) 1 (jumpPhi d E) u)⁻¹ - d.C =
        (dpow 0.51 (realL d)).map Complex.ofReal * F *
          (dpow 0.51 (realL d)).map Complex.ofReal) ∧
    (∀ x, (jumpState d E T).ν x = (jumpState d E T).G x x) ∧ 0 < (jumpState d E T).β ∧
    (jumpState d E T).C⁻¹ =
      (realL (jumpState d E T)).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) ∧
    (realL (jumpState d E T)).IsSymm ∧
    JumpActive' d (jumpState d E T) ξ ∧ JumpPassive d (jumpState d E T) ξ A ∧
    ∀ q, 0 ≤ q → q ≤ Q →
      JumpWeighted' d.mass d (jumpState d E T) ξ A q bS R ∧
      JumpWeighted' (jumpState d E T).mass d (jumpState d E T) ξ A q bS R := by
  obtain ⟨hok, u, hu, hupos, -, hν', hC', F, hF, hFn⟩ := hst
  obtain ⟨hdiag', hβ', hy', hroot', hL'⟩ :=
    jumpState_diagEq d E T hβ hy hroot hL hdiag hE hT0.le hT1 hok
  obtain ⟨hm', -⟩ := jrs_state_mβ d E T
  have hmass : ∀ x, 0 < d.mass x := fun x => by
    simp only [RespData.mass, RespData.h]
    exact mul_pos (div_pos hβ hm) (pow_pos (hy x) 2)
  have hmass' : ∀ x, 0 < (jumpState d E T).mass x := fun x => by
    simp only [RespData.mass, RespData.h]
    rw [hm', hβ']
    exact mul_pos (div_pos hβ hm) (pow_pos (hy' x) 2)
  have hyT : ∀ x, |(jumpState d E T).y x - d.y x| ≤ T * d.y x := by
    intro x
    have h1 : (jumpState d E T).y x = (d.ν x + (d.y x : ℂ) * u x).im := by
      rw [RespData.y, hν']
    have e : (jumpState d E T).y x - d.y x = d.y x * (u x).im := by
      rw [h1, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero]
      simp only [RespData.y]
      ring
    rw [e, abs_mul, abs_of_pos (hy x), mul_comm]
    exact mul_le_mul_of_nonneg_right ((Complex.abs_im_le_norm _).trans (hu x)) (hy x).le
  have hcol : ∀ x, wNorm 2 d.mass (setWeight d qs bS R {x} *ᵥ
      (colY (jumpState d E T) x - colY d x)) ≤ ξw := by
    obtain ⟨⟨t₁, t₂, h12, ht₁, -, hY⟩, -⟩ := (hwt qs hqs0 hqθ.le).1
    exact fun x => (hY x).trans (by linarith)
  have hLo := jrs_form d (jumpState d E T) R qs bS aS C Cg Cf T ξw ξ hm hβ hy hroot hL hdiag hm'
    hβ' hy' hroot' hL' hdiag' hyC hT0 hT1.le hyT hR1 h2q hC hCg hSF hcol hh1 hlℓ hLP HF hform
  refine ⟨hok, ⟨u, F, T, T, 4 * ρ * (δ + T), hline, ?_, hu,
    fun x => jrs_sqrt _ _ ((Complex.abs_im_le_norm _).trans (hu x)) (hupos x),
    hFn, hν', hC', hF⟩, hdiag', hβ' ▸ hβ, hroot', hL',
    ⟨jrs_active_mono hact hεa, hLo⟩, jrs_passive_mono hpas hεp0 hεp hmass hmass',
    fun q hq0 hq => ?_⟩
  · positivity
  · have hq' : q ≤ θ * aS / 16 := by rw [← hqθ, ← hQ]; exact hq
    exact ⟨jrs_weighted_mono (hwt q hq0 hq').1 hξw hA.le,
      jrs_weighted_mono (hwt q hq0 hq').2 hξw hA.le⟩

/-! ### The correction at one join -/

/-- The correction of a join after a rest at the edge (§18.2 [inw:12.2]), under the record `JumpHyp`
with the scales `h^{−1/2} ≤ l`, `β^{−1} ≤ l²` and for `l ≤ 𝔟^{30A_b}`: the solved diagonal equation
has a unique solution in the ball `t_*`, the new state is a positive solution, and the active, the
passive and the weighted bounds hold with the error `𝔟^{−b_j}`, the weighted ones at every rate
`0 ≤ q ≤ a_*κ_w/(1600A_b)` in the weights `c` and `c⁺`. -/
theorem joinRest_state (C aS bS CL Ab Cc Cg : ℝ) (hC : 0 < C) (haS : 0 < aS) (hbS : 0 < bS)
    (hb1 : bS < 1) (hAb : 1 ≤ Ab) (hCc : 0 < Cc) (hCg : 0 < Cg) :
    ∃ u₀ : ℝ, ∀ u 𝔟 : ℝ, u₀ ≤ u → 0 < 𝔟 → 𝔟 ≤ 2 * u → u ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], Even l → (l : ℝ) ≤ u ^ CL → (l : ℝ) ≤ 𝔟 ^ (30 * Ab) →
    ∀ R : ℝ, 1 ≤ R → R ≤ 𝔟 ^ dExp →
    ∀ (d d₀ : RespData l) (c₀ s A B : ℝ), JumpHyp d d₀ c₀ s u 𝔟 A B C aS bS R →
    0 < A → 0 < d.β →
    d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) →
    (realL d).IsSymm → (∀ x, d.ν x = d.G x x) → LocalPoinc d Cg →
    ∀ (κ : Type) (cell : Site l → κ) (V Φ : κ → Matrix (Site l) (Site l) ℝ),
    CellGeom d cell Cc →
    (∀ i, SymOpLe (Φ i) (𝔟 ^ (-bcExp)) ∧ cellBlock cell i (Φ i) = Φ i ∧
      OwnCopyLe (cellBlock cell i (V i)) (cellZ d cell i) (fun x => Real.sqrt (d.β * d.y x))) →
    let Etot := cellEtot cell V Φ
    let d' := jumpState d Etot (tStar 𝔟)
    JumpOk d Etot (tStar 𝔟) ∧
    (∃ (v : Site l → ℂ) (F : Matrix (Site l) (Site l) ℂ) (t₁ t₂ t₃ : ℝ),
      t₁ + t₂ + t₃ ≤ 𝔟 ^ (-bjExp) ∧ 0 ≤ t₃ ∧ (∀ x, ‖v x‖ ≤ t₁) ∧
      (∀ x, |Real.sqrt (1 + (v x).im) - 1| ≤ t₂) ∧
      (∀ f : Site l → ℂ, ∑ x, ‖(F *ᵥ f) x‖ ^ 2 ≤ t₃ ^ 2 * ∑ x, ‖f x‖ ^ 2) ∧
      d'.ν = (fun x => d.ν x + (d.y x : ℂ) * v x) ∧
      d'.C = diagonal (fun x => ((Real.sqrt (1 + (v x).im) : ℝ) : ℂ)) *
        (CommonJump.pencil (realL d) 1 (jumpPhi d Etot) v)⁻¹ *
        diagonal (fun x => ((Real.sqrt (1 + (v x).im) : ℝ) : ℂ)) ∧
      (CommonJump.pencil (realL d) 1 (jumpPhi d Etot) v)⁻¹ - d.C =
        (dpow 0.51 (realL d)).map Complex.ofReal * F *
          (dpow 0.51 (realL d)).map Complex.ofReal) ∧
    (∀ x, d'.ν x = d'.G x x) ∧ 0 < d'.β ∧
    d'.C⁻¹ = (realL d').map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) ∧
    (realL d').IsSymm ∧
    JumpActive' d d' (𝔟 ^ (-bjExp)) ∧ JumpPassive d d' (𝔟 ^ (-bjExp)) A ∧
    ∀ q, 0 ≤ q → q ≤ aS * kwExp / (1600 * Ab) →
      JumpWeighted' d.mass d d' (𝔟 ^ (-bjExp)) A q bS R ∧
      JumpWeighted' d'.mass d d' (𝔟 ^ (-bjExp)) A q bS R := by
  classical
  -- the fixed constants
  have hkw : (0 : ℝ) < kwExp := by norm_num [kwExp]
  obtain ⟨Cd, hCd1, HD⟩ := jump_dom C aS bS Cc hC haS hbS hb1 hCc
  obtain ⟨C₇, hC₇⟩ : ∃ C₇ : ℝ, C₇ = (2 : ℝ) ^ ((1.02 : ℝ) + 1) / (1 - 2 ^ (1 - (1.02 : ℝ))) * C :=
    ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ C2 : ℝ, C2 = 1 + C + C ^ 2 := ⟨_, rfl⟩
  have hC2pos : 0 < C2 := by rw [hC2]; positivity
  have hCC2 : C ≤ C2 := by rw [hC2]; linarith only [sq_nonneg C]
  have hCC2' : C ^ 2 ≤ C2 := by rw [hC2]; linarith only [hC]
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = kwExp / (100 * Ab) := ⟨_, rfl⟩
  have hAb0 : 0 < Ab := by linarith only [hAb]
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by positivity)]
    have : kwExp ≤ 100 := by norm_num [kwExp]
    linarith only [this, hAb]
  obtain ⟨qs, hqs⟩ : ∃ qs : ℝ, qs = aS * kwExp / (1600 * Ab) := ⟨_, rfl⟩
  have hqs0 : 0 < qs := by rw [hqs]; positivity
  have hqθ : qs = θ * aS / 16 := by
    rw [hqs, hθ]
    field_simp
    ring
  have h2q : 2 * qs ≤ aS := by
    rw [hqθ]
    have := mul_le_mul_of_nonneg_right hθ1 haS.le
    linarith only [this, haS]
  obtain ⟨C₀, hC₀, HS⟩ := jrs_state C₇
  obtain ⟨Ca, hCa, HA⟩ := jump_active23 C₇ C hC
  obtain ⟨Cp, hCp, HP⟩ := jump_passive C₇ C hC
  obtain ⟨Ce, hCe, HW⟩ := jump_weighted C₇ C2 aS bS Cc hC2pos haS hbS hb1 hCc
  obtain ⟨Cf, hCf, HF⟩ := form_rel qs bS Cg C hqs0 hbS hb1 hCg hC
  obtain ⟨Cs, hCs⟩ : ∃ Cs : ℝ, Cs = C₀ + Ca + Cp + Ce := ⟨_, rfl⟩
  have hCs0 : 0 ≤ Cs := by rw [hCs]; positivity
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = (|CL| * Ab + 2 * |Real.log C|) / Real.log 2 + 3 := ⟨_, rfl⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  obtain ⟨Ktot, hKtot⟩ : ∃ Ktot : ℝ, Ktot = 2 * Cs * K₁ * Cd + 2 * Ce * Cd + 10 * Cd +
      2 * Ca * K₁ * Cd ^ 13 + 2 * Cp * K₁ * Cd ^ 13 * C + 2 * Ce * K₁ * Cd ^ 16 * C +
      9 * Cf * (2 * Ce * K₁ * Cd ^ 16 * C + (1 + C)) := ⟨_, rfl⟩
  obtain ⟨b₀, hb₀2, Hrows⟩ := jrs_rows Ktot (Cs * K₁ * Cd)
  obtain ⟨m₁, hm₁, Hm⟩ := jrs_row_m C hC
  refine ⟨max m₁ (b₀ ^ Ab), ?_⟩
  intro u 𝔟 hu h𝔟0 _ hu𝔟 l _ _ hl hl30 R hR1 hRb d d₀ c₀ s A B hJH hA hβ hroot hL hdiag hLP κ cell
    V Φ hG hcell Etot d'
  -- the eventual ranges
  have hu1 : 1 ≤ u := hm₁.trans ((le_max_left _ _).trans hu)
  have hu0 : 0 < u := by linarith only [hu1]
  have h𝔟b₀ : b₀ ≤ 𝔟 := by
    by_contra hn
    push Not at hn
    have h1 : 𝔟 ^ Ab < b₀ ^ Ab := Real.rpow_lt_rpow h𝔟0.le hn hAb0
    have h2 : b₀ ^ Ab ≤ u := (le_max_right _ _).trans hu
    linarith only [h1, h2, hu𝔟]
  have h𝔟1 : 1 ≤ 𝔟 := by linarith only [h𝔟b₀, hb₀2]
  -- `JumpHyp`
  obtain ⟨hyb, hQ, -, hJB, hBA, hmix, hp, hmixN, hSF, -, -, hmC1, hmlog, hsc1, hsc2, -⟩ := hJH
  have hyC : ∀ x, C⁻¹ ≤ d.y x ∧ d.y x ≤ C := fun x => ⟨(hyb x).2.1, (hyb x).2.2⟩
  have hy : ∀ x, 0 < d.y x := fun x => (inv_pos.2 hC).trans_le (hyC x).1
  have hC1 : 1 ≤ C := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty (Site l))
    have h := (hyC x₀).1.trans (hyC x₀).2
    by_contra hn
    push Not at hn
    have : 1 < C⁻¹ := (one_lt_inv₀ hC).2 hn
    linarith only [h, this, hn]
  have hm : 0 < d.m := by
    by_contra hn
    push Not at hn
    have h1 : u / d.m ≤ 0 := div_nonpos_of_nonneg_of_nonpos hu0.le hn
    have h2 : 0 < C⁻¹ := inv_pos.2 hC
    linarith only [h1, h2, hmC1]
  have hmass : ∀ x, 0 < d.mass x := fun x => by
    simp only [RespData.mass, RespData.h]
    exact mul_pos (div_pos hβ hm) (pow_pos (hy x) 2)
  have hW : ∀ x, 0 < jumpW d x := fun x => by
    simp only [jumpW]
    exact mul_pos hβ (pow_pos (hy x) 2)
  have hdet := jrs_unit d hroot
  -- the scale rows
  have hJ2 : d.J 0 ≤ C ^ 2 * A ^ 4 := by
    calc d.J 0 ≤ C * B := hJB
      _ ≤ C * (C * A ^ 4) := mul_le_mul_of_nonneg_left hBA hC.le
      _ = C ^ 2 * A ^ 4 := by ring
  have hβm : d.β * d.m ≤ C ^ 4 * A ^ 4 := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty (Site l))
    have h1 := jrs_J_lower d C A hm hβ hy hdiag hJ2 x₀
    have h2 : C⁻¹ ^ 2 ≤ d.y x₀ ^ 2 := pow_le_pow_left₀ (by positivity) (hyC x₀).1 2
    have h3 : d.β * d.m * C⁻¹ ^ 2 ≤ C ^ 2 * A ^ 4 :=
      (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1
    have h4 : d.β * d.m = d.β * d.m * C⁻¹ ^ 2 * C ^ 2 := by field_simp
    rw [h4]
    calc d.β * d.m * C⁻¹ ^ 2 * C ^ 2 ≤ C ^ 2 * A ^ 4 * C ^ 2 :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = C ^ 4 * A ^ 4 := by ring
  have hβC := jrs_beta_le d C hC hβ hyC hdiag hQ
  have hmC4 : C ^ 4 ≤ d.m :=
    jrs_m_ge C u d.m hC1 hm hu1 hmlog (Hm u ((le_max_left _ _).trans hu))
  have hh1 : d.h ≤ 1 := by
    rw [RespData.h, div_le_one hm]
    have hC2 : C ^ 2 / 2 ≤ C ^ 4 := by nlinarith only [sq_nonneg C, one_le_pow₀ (n := 2) hC1]
    linarith only [hC2, hβC, hmC4]
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = (l : ℝ) ^ (1 / 30 : ℝ) := ⟨_, rfl⟩
  have hscale := joinRest_scale d hC1 hA h𝔟1 hAb hβ hmC4 hsc1 hsc2 hβm hl30
  simp only [← hwdef, ← hθ] at hscale
  obtain ⟨hw1, hwh, hwβ, hA16, hPk⟩ := hscale
  have hw0 : 0 < w := by linarith only [hw1]
  have hh : 0 < d.h := div_pos hβ hm
  -- the quantities in base `𝔟`
  have hlog𝔟 : 0 ≤ Real.log 𝔟 := Real.log_nonneg h𝔟1
  have hX : 1 ≤ 1 + Real.log 𝔟 := by linarith only [hlog𝔟]
  have hs1 : 1 ≤ 𝔟 ^ dExp := Real.one_le_rpow h𝔟1 (by norm_num [dExp])
  have hk1 : 1 ≤ 𝔟 ^ kwExp := Real.one_le_rpow h𝔟1 hkw.le
  have hT0 : 0 < tStar 𝔟 := Real.rpow_pos_of_pos h𝔟0 _
  have hδ0 : 0 ≤ 𝔟 ^ (-bcExp) := (Real.rpow_pos_of_pos h𝔟0 _).le
  have hδT : 𝔟 ^ (-bcExp) ≤ tStar 𝔟 :=
    Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num [bcExp, kwExp])
  have hξ1 : 𝔟 ^ (-bjExp) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h𝔟1 (by norm_num [bjExp])
  have hP0 : 0 ≤ w ^ (80 * θ) := (Real.rpow_pos_of_pos hw0 _).le
  -- `K_Q`
  obtain ⟨KQ, hKQdef⟩ : ∃ KQ : ℝ,
      KQ = Real.logb 2 ((Fintype.card (Site l) : ℝ) * C ^ 4) / 2 + 3 := ⟨_, rfl⟩
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) * l := by
    rw [Fintype.card_prod, ZMod.card]
    push_cast
    ring
  have hl1 : (1 : ℝ) ≤ l := by
    have : (0 : ℕ) < l := Nat.pos_of_ne_zero (NeZero.ne l)
    exact_mod_cast this
  have hRc1 : 1 ≤ (Fintype.card (Site l) : ℝ) * C ^ 4 := by
    rw [hcard]
    have : (1 : ℝ) ≤ l * l := one_le_mul_of_one_le_of_one_le hl1 hl1
    exact one_le_mul_of_one_le_of_one_le this (one_le_pow₀ hC1)
  have hKQ1 : 1 ≤ KQ := by
    rw [hKQdef]
    have : 0 ≤ Real.logb 2 ((Fintype.card (Site l) : ℝ) * C ^ 4) :=
      Real.logb_nonneg (by norm_num) hRc1
    linarith only [this]
  have hKQ : KQ ≤ K₁ * (1 + Real.log 𝔟) := by
    rw [hKQdef, hK₁]
    exact jrs_KQ_le C CL Ab u 𝔟 l hC1 hAb0 hu1 h𝔟1 hu𝔟 hl
  -- the block sum over the cells and the legs of the correction
  have hdom := HD l d R κ cell hR1 hm hβ hy hroot hL hSF hG
  have hρ1 : 1 ≤ Cd * R ^ 2 := one_le_mul_of_one_le_of_one_le hCd1 (one_le_pow₀ hR1)
  obtain ⟨hΦJ, hΦs, hΦn, hJn, -⟩ :=
    jump_legs d κ cell V Φ (Cd * R ^ 2) (𝔟 ^ (-bcExp)) hβ hy hroot hL hρ1 hδ0 hdom hcell
  -- the parameter bounds
  have hRs : R ≤ 𝔟 ^ dExp := hRb
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := jrs_bounds (Cs := Cs) (Ca := Ca) (Cp := Cp) (Ce := Ce)
    (K₁ := K₁) (C := C) (KQ := KQ) (M₁ := C * 𝔟 ^ kwExp) (P := w ^ (80 * θ)) hCs0 hCa.le hCp.le
    hCe.le hCd1 hC.le hK₁0 hX hs1 hk1 hT0.le hδ0 hδT hR1 hRs hKQ (by positivity) le_rfl hP0 hPk
  obtain ⟨hrow1, hrow2⟩ := Hrows 𝔟 h𝔟b₀
  set Z := (1 + Real.log 𝔟) * ((𝔟 ^ dExp) ^ 40 * (𝔟 ^ kwExp) ^ 2 * tStar 𝔟) with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hKZ : Ktot * Z ≤ 𝔟 ^ (-bjExp) := by
    rw [hZ, ← mul_assoc]
    exact hrow1
  have hco : ∀ a : ℝ, a ≤ Ktot → a * Z ≤ 𝔟 ^ (-bjExp) := fun a ha =>
    (mul_le_mul_of_nonneg_right ha hZ0).trans hKZ
  have hn1 : 0 ≤ 2 * Cs * K₁ * Cd := by positivity
  have hn2 : 0 ≤ 2 * Ce * Cd := by positivity
  have hn3 : 0 ≤ 10 * Cd := by positivity
  have hn4 : 0 ≤ 2 * Ca * K₁ * Cd ^ 13 := by positivity
  have hn5 : 0 ≤ 2 * Cp * K₁ * Cd ^ 13 * C := by positivity
  have hn6 : 0 ≤ 9 * Cf * (2 * Ce * K₁ * Cd ^ 16 * C + (1 + C)) := by positivity
  have hn7 : 0 ≤ 2 * Ce * K₁ * Cd ^ 16 * C := by positivity
  have hKt1 : 2 * Cs * K₁ * Cd ≤ Ktot := by
    rw [hKtot]; linarith only [hn1, hn2, hn3, hn4, hn5, hn6, hn7]
  have hKt2 : 2 * Ce * Cd ≤ Ktot := by rw [hKtot]; linarith only [hn1, hn2, hn3, hn4, hn5, hn6, hn7]
  have hKt3 : 10 * Cd ≤ Ktot := by rw [hKtot]; linarith only [hn1, hn2, hn3, hn4, hn5, hn6, hn7]
  have hKt4 : 2 * Ca * K₁ * Cd ^ 13 ≤ Ktot := by
    rw [hKtot]; linarith only [hn1, hn2, hn3, hn4, hn5, hn6, hn7]
  have hKt5 : 2 * Cp * K₁ * Cd ^ 13 * C ≤ Ktot := by
    rw [hKtot]; linarith only [hn1, hn2, hn3, hn4, hn5, hn6, hn7]
  have hKt6 : 2 * Ce * K₁ * Cd ^ 16 * C ≤ Ktot := by
    rw [hKtot]; linarith only [hn1, hn2, hn3, hn4, hn5, hn6, hn7]
  have hKt7 : 9 * Cf * (2 * Ce * K₁ * Cd ^ 16 * C + (1 + C)) ≤ Ktot := by
    rw [hKtot]; linarith only [hn1, hn2, hn3, hn4, hn5, hn6, hn7]
  have hC₀s : C₀ ≤ Cs := by rw [hCs]; linarith only [hCa, hCp, hCe]
  have hCas : Ca ≤ Cs := by rw [hCs]; linarith only [hC₀, hCp, hCe]
  have hCps : Cp ≤ Cs := by rw [hCs]; linarith only [hC₀, hCa, hCe]
  have hCes : Ce ≤ Cs := by rw [hCs]; linarith only [hC₀, hCa, hCp]
  have hδT0 : 0 < 𝔟 ^ (-bcExp) + tStar 𝔟 := by linarith only [hδ0, hT0]
  have hc1 : Cs * KQ * (Cd * R ^ 2) * (𝔟 ^ (-bcExp) + tStar 𝔟) ≤ 1 :=
    b1.trans ((hco _ hKt1).trans hξ1)
  have hc2 : Cs * KQ * (Cd * R ^ 2) * 𝔟 ^ (-bcExp) ≤ tStar 𝔟 := by
    refine le_trans ?_ hrow2
    calc Cs * KQ * (Cd * R ^ 2) * 𝔟 ^ (-bcExp) ≤
        Cs * (K₁ * (1 + Real.log 𝔟)) * (Cd * (𝔟 ^ dExp) ^ 2) * 𝔟 ^ (-bcExp) := by gcongr
      _ = Cs * K₁ * Cd * (1 + Real.log 𝔟) * ((𝔟 ^ dExp) ^ 2 * 𝔟 ^ (-bcExp)) := by ring
  -- `ContHyp`
  have hKQprop := jrs_KQ d C hC hβ hyC hroot hL hdiag hQ
  have h𝔥 := jrs_h d C hm hroot hL hp hW
  rw [← hC₇] at h𝔥
  have hKQprop' : ∀ (f : Site l → ℂ) (B : ℝ),
      (∀ x, ‖((1 - transfer (realL d) (jumpW d)) *ᵥ f) x‖ ≤ B) → ∀ x, ‖f x‖ ≤ KQ * B := by
    intro f B' hB x
    rw [hKQdef]
    exact hKQprop f B' hB x
  have hH : ContHyp C₇ Cs d (cellEtot cell V Φ) (cellLegs d cell V)
      (∑ i ∈ Finset.univ.image cell, Φ i) (Cd * R ^ 2) (𝔟 ^ (-bcExp)) (tStar 𝔟) KQ :=
    ⟨hβ, hy, hdet, hroot, hL, hΦs, hΦJ, hρ1, hδ0, hT0.le, hKQ1, hJn, hΦn, h𝔥, hKQprop', hc1, hc2⟩
  -- the fixed point, the active, passive and weighted bounds
  have hst := HS l d _ _ _ _ _ _ _ (jrs_contHyp_mono hC₀s hH)
  have hact := HA l d _ _ _ _ _ _ _ (jrs_contHyp_mono hCas hH) hdiag hyC hm
  have hM1 : 1 ≤ C * 𝔟 ^ kwExp := one_le_mul_of_one_le_of_one_le hC1 hk1
  have hpas := HP l d _ _ _ _ _ _ _ A (C * 𝔟 ^ kwExp)
    (jrs_contHyp_mono hCps hH) hdiag hyC hm hA hM1 hp hmixN
  have hyC2 : ∀ x, C2⁻¹ ≤ d.y x ∧ d.y x ≤ C2 := fun x =>
    ⟨(inv_anti₀ hC hCC2).trans (hyC x).1, (hyC x).2.trans hCC2⟩
  have hJ0C2 : d.J 0 ≤ C2 * A ^ 4 := hJ2.trans (mul_le_mul_of_nonneg_right hCC2' (by positivity))
  have hmixC2 : MixLe d.mass d.C (C2 * A ^ 2) :=
    jrs_mixLe_mono hmass hmix (mul_le_mul_of_nonneg_right hCC2 (sq_nonneg A))
  have hP3 : Ce * (Cd * R ^ 2) * R ^ 2 * (𝔟 ^ (-bcExp) + tStar 𝔟) ≤ 1 :=
    b2.trans ((hco _ hKt2).trans hξ1)
  have hwt := HW w θ hw1 hθ0 hθ1 l d R κ cell V Φ (Cd * R ^ 2) (𝔟 ^ (-bcExp)) (tStar 𝔟) KQ A
    (C * 𝔟 ^ kwExp) hR1 (jrs_contHyp_mono hCes hH) hdiag hyC2 hm
    (jrs_spatial_mono hSF hC.le hCC2) hG hP3 hcell hA hA16 hM1 hJ0C2 hmixC2 hmixN hwh hwβ
  obtain ⟨ξw, hξwdef⟩ : ∃ ξw : ℝ, ξw = Ce * KQ * (Cd * R ^ 2) ^ 16 * R ^ 4 * (C * 𝔟 ^ kwExp) *
      (𝔟 ^ (-bcExp) + tStar 𝔟) * w ^ (80 * θ) := ⟨_, rfl⟩
  rw [← hξwdef] at hwt b6
  have hξw0 : 0 ≤ ξw := by
    rw [hξwdef]
    positivity
  have hξwξ : ξw ≤ 𝔟 ^ (-bjExp) := by
    have h1 : ξw ≤ ξw * R ^ 4 := le_mul_of_one_le_right hξw0 (one_le_pow₀ hR1)
    exact h1.trans (b6.trans (hco _ hKt6))
  have hform : Cf * (9 * (ξw + tStar 𝔟 * (1 + C))) * R ^ 4 ≤ 𝔟 ^ (-bjExp) := by
    refine le_trans ?_ (hco (9 * Cf * (2 * Ce * K₁ * Cd ^ 16 * C + (1 + C))) hKt7)
    have e : Cf * (9 * (ξw + tStar 𝔟 * (1 + C))) * R ^ 4 =
        9 * Cf * (ξw * R ^ 4 + (1 + C) * (tStar 𝔟 * R ^ 4)) := by ring
    rw [e]
    have h7 := mul_le_mul_of_nonneg_left b7 (by positivity : (0 : ℝ) ≤ 1 + C)
    have h1 : ξw * R ^ 4 + (1 + C) * (tStar 𝔟 * R ^ 4) ≤
        (2 * Ce * K₁ * Cd ^ 16 * C + (1 + C)) * Z := by
      have e2 : (2 * Ce * K₁ * Cd ^ 16 * C + (1 + C)) * Z =
          2 * Ce * K₁ * Cd ^ 16 * C * Z + (1 + C) * Z := by ring
      rw [e2]
      linarith only [b6, h7]
    have h9 : 0 ≤ 9 * Cf := by positivity
    calc 9 * Cf * (ξw * R ^ 4 + (1 + C) * (tStar 𝔟 * R ^ 4)) ≤
        9 * Cf * ((2 * Ce * K₁ * Cd ^ 16 * C + (1 + C)) * Z) := mul_le_mul_of_nonneg_left h1 h9
      _ = _ := by ring
  have hT1 : tStar 𝔟 < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by linarith only [h𝔟b₀, hb₀2])
      (by norm_num [bcExp, kwExp])
  have hεp0 : 0 < Cp * KQ * (Cd * R ^ 2) ^ 13 * (C * 𝔟 ^ kwExp) * (𝔟 ^ (-bcExp) + tStar 𝔟) := by
    positivity
  have hline : tStar 𝔟 + tStar 𝔟 + 4 * (Cd * R ^ 2) * (𝔟 ^ (-bcExp) + tStar 𝔟) ≤
      𝔟 ^ (-bjExp) := by
    have := b3.trans (hco _ hKt3)
    linarith only [this]
  exact jrs_tail d (cellEtot cell V Φ) (jrs_etot_symm cell V Φ fun i => (hcell i).1.1) R A C Cg Cf
    aS bS θ qs (Cd * R ^ 2) (𝔟 ^ (-bcExp)) (tStar 𝔟) (𝔟 ^ (-bjExp)) ξw
    (aS * kwExp / (1600 * Ab)) hβ hy hroot hL hdiag hm hyC hC hCg hR1 hδ0 hT0 hT1 hst hact
    (b4.trans (hco _ hKt4)) hpas hεp0
    (b5.trans (hco _ hKt5)) hwt hξwξ hA (by positivity) hqs0.le hqs.symm
    hqθ h2q hline hSF.1 hh1 hsc1 hLP HF hform

/-! ### The process at a join -/

/-- The state of the stage process at the node of a join, with a root before the join and a unique
fixed point in the ball `t_*`, is the continued state (§20.1 [sub:closure-3]). -/
private theorem joinRest_data {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (hs : ∀ j ω, (ℰ j ω).IsSymm) {k : ℕ → ℕ} (hk : StrictMono k) (hγ : 0 < γ) (hu : 0 < u)
    (hY : 0 < m.im) {ω : GridSpace (Site l) n Ωs} {j : ℕ}
    (hpre : (stagePreRootE E u γ 𝔟 ρ m g ℰ k ω j).isSome)
    (hok : JumpOk (stagePreE E u γ 𝔟 ρ m g ℰ k ω j) (ℰ j ω) (tStar 𝔟)) :
    stageDataE E u γ 𝔟 ρ m g ℰ k ω (k j) =
      jumpState (stagePreE E u γ 𝔟 ρ m g ℰ k ω j) (ℰ j ω) (tStar 𝔟) := by
  have hE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hP := stagePreE_oneCell E u γ 𝔟 ρ m g ℰ k hs ω j
  have h := stageData_join E u γ 𝔟 ρ m g (oneCell ℰ) k hk hγ hu hY ω j
    (by rw [stagePreRoot_eq_E, hE]; exact hpre) (by rw [← hP, hE]; exact hok)
  rwa [← stageDataE_oneCell E u γ 𝔟 ρ m g ℰ k hs ω, ← hP, hE] at h

/-- The join premise of the lines of §18 at every join of the warm stage: at an incoming state with
a root, `JumpHyp` and the local Poincaré inequality, an allowed correction with cells of the
geometry `C_c` gives `JoinOK` and the bound `𝔟^{−b_j}A(s)` of the change of every column in both
masses. -/
theorem joinRest_ok (c C Ab B₀ aρ C' aS bS Cc Cg : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (haρ : 19 ≤ aρ) (hC' : 0 < C') (haS : 0 < aS) (hbS : 0 < bS) (hb1 : bS < 1) (hCc : 0 < Cc)
    (hCg : 0 < Cg) :
    ∃ u₀ : ℝ, ∀ u γ 𝔟 : ℝ, u₀ ≤ u → ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 l E m → (l : ℝ) ≤ 𝔟 ^ (30 * Ab) →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
      (k : ℕ → ℕ), StrictMono k → ∀ (κc : Type) (a : StageCorr' l (GridSpace (Site l) n Ωs) κc)
      (ω : GridSpace (Site l) n Ωs) (j : ℕ) (d₀ : RespData l) (c₀ s₀ s B : ℝ) (A : ℝ → ℝ),
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let d := stagePreE E u γ 𝔟 ρ m g (stageCorrE' a) k ω j
    (stagePreRootE E u γ 𝔟 ρ m g (stageCorrE' a) k ω j).isSome → s₀ ≤ s → 0 < A s →
    JumpHyp d d₀ c₀ s u 𝔟 (A s) B C' aS bS (capLen 𝔟 s₀ s) → LocalPoinc d Cg →
    CellGeom d (a.cell j) Cc → a.AllowedAt' (𝔟 ^ (-bcExp)) j ω d →
    TwJoin 𝔟 Ab aS bS A s₀ d (stageDataE E u γ 𝔟 ρ m g (stageCorrE' a) k ω (k j))
      (stageCorrE' a j ω) s := by
  have _ := hC
  have _ := haρ
  obtain ⟨u₀, h⟩ := joinRest_state C' aS bS (B₀ + 1) Ab Cc Cg hC' haS hbS hb1 hAb hCc hCg
  refine ⟨max 2 u₀, fun u γ 𝔟 hu l _ E m hE hl30 n Ωs _ g k hk κc a ω j d₀ c₀ s₀ s B A => ?_⟩
  intro ρ d hroot hs hA hJ hP hcell hall
  obtain ⟨hγ, -, h𝔟, h𝔟2, hub, heven, -, hlB, -⟩ := hE.base
  have hY : 0 < m.im := hc.trans_le hE.free.im_ge
  have hu2 : 2 ≤ u := (le_max_left _ _).trans hu
  have hu0 : 0 < u := by linarith
  have h𝔟1 : 1 < 𝔟 := by
    by_contra h1
    have := Real.rpow_le_one h𝔟.le (not_lt.1 h1) (by linarith : 0 ≤ Ab)
    linarith
  have hsym : ∀ j ω, (stageCorrE' a j ω).IsSymm := stageCorrE'_isSymm a
  have hd : RootState d := rowBarrier_preRS hsym hk hγ hu0 hY h𝔟1 j hroot
  obtain ⟨hL, hinv⟩ := conjPassiveCol_lap d hd
  have hdiag : ∀ x, d.ν x = d.G x x := by
    obtain ⟨-, -, H, E', -, hν, hG⟩ := hd
    intro x
    rw [hG]
    exact hν.2.1 x
  have hR : capLen 𝔟 s₀ s ≤ 𝔟 ^ dExp := by
    have h1 : 1 ≤ 𝔟 ^ dExp := Real.one_le_rpow h𝔟1.le (by norm_num [dExp])
    exact max_le h1 (mul_le_of_le_one_right (by linarith) (Real.exp_le_one_iff.2 (by linarith)))
  obtain ⟨r1, -, -, -, -, -, r2, r3, r4⟩ := h u 𝔟 ((le_max_right _ _).trans hu) h𝔟 h𝔟2 hub l heven
    hlB hl30 (capLen 𝔟 s₀ s) (le_max_left _ _) hR d d₀ c₀ s (A s) B hJ hA hd.1
    (by simpa using hinv) hL hdiag hP κc (a.cell j) (a.V j ω) (a.Φ j ω) hcell hall
  rw [← stageCorrE'_eq_cellEtot a j ω fun i => (hall i).1.1] at r1 r2 r3 r4
  have hJn : JoinOK 𝔟 Ab aS bS A s₀ d (stageDataE E u γ 𝔟 ρ m g (stageCorrE' a) k ω (k j))
      (stageCorrE' a j ω) s := by
    rw [joinRest_data E u γ 𝔟 ρ m g hsym hk hγ hu0 hY hroot r1]
    exact ⟨r1, r2, r3, r4⟩
  exact twWarmPath_join (by have : (0 : ℝ) < kwExp := by norm_num [kwExp]
                            positivity) hJn

end AndersonEdge
