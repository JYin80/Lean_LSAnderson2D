module

public import Anderson2D.Flow.Response
public import Anderson2D.Flow.RootField

/-!
# The initial condition and the reset arithmetic of the path estimate

The initial condition (10.1) in the matrix form and in the subspace form, with their
equivalence; the drift of `U = F/R²` in (10.6) from an input of the shape (9.15); the reset
arithmetic of §10.1.1; the floor and the tolerance choices of §10.1.1.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow

noncomputable section

namespace Anderson2D.Return

section Objects

variable {l : ℕ} [NeZero l]

/-- `‖v‖₂² = ∑ |v_a|²` on counting vectors. -/
def l2sq (v : Site l → ℂ) : ℝ := ∑ a, ‖v a‖ ^ 2

/-- `‖v‖⁴_{4,c} = ∑ |v_a|⁴/c_a` on counting vectors. -/
def fourthC (c : Site l → ℝ) (v : Site l → ℂ) : ℝ := ∑ a, ‖v a‖ ^ 4 / c a

/-- The exterior multiplier `R₀ = diag √(βy)` of §10.1.1. -/
def Rmat (d : RespData l) : Matrix (Site l) (Site l) ℂ :=
  diagonal fun a => ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ)

/-- `R(v) = ‖X₀v‖₂² = vᵀY₀v`, `X₀ = R₀G`. -/
def Rq (d : RespData l) (v : Site l → ℂ) : ℝ := l2sq ((Rmat d * d.G) *ᵥ v)

/-- `F(v) = ‖X₀v‖⁴_{4,c}`. -/
def Fq (d : RespData l) (v : Site l → ℂ) : ℝ := fourthC d.mass ((Rmat d * d.G) *ᵥ v)

/-- `v = Pθ` as a counting vector. -/
def colVec {md : ℕ} (Pm : Matrix (Site l) (Fin md) ℝ) (θ : Fin md → ℝ) : Site l → ℂ :=
  fun a => (((Pm *ᵥ θ) a : ℝ) : ℂ)

/-- A real vector as a counting vector. -/
def realVec (θ : Site l → ℝ) : Site l → ℂ := fun a => ((θ a : ℝ) : ℂ)

/-- The Gram matrix `Y₀ = Re(X₀ᴴX₀)` on real inputs. -/
def gramRe (d : RespData l) : Matrix (Site l) (Site l) ℝ :=
  ((Rmat d * d.G)ᴴ * (Rmat d * d.G)).map Complex.re

/-- The kept-space bounds `R(v) ≥ lo‖v‖²`, `F(v) ≤ H R(v)²` on `ran P`. -/
def KeptBound {md : ℕ} (d : RespData l) (Pm : Matrix (Site l) (Fin md) ℝ) (lo H : ℝ) : Prop :=
  ∀ θ, lo * l2sq (colVec Pm θ) ≤ Rq d (colVec Pm θ) ∧
    Fq d (colVec Pm θ) ≤ H * Rq d (colVec Pm θ) ^ 2

/-- The initial condition (10.1): `PᵀY₀P = I`, `‖P‖² ≤ 1/b`, `‖X₀P‖_{2→4,c} ≤ D` on real
inputs. -/
def InitP {md : ℕ} (d : RespData l) (Pm : Matrix (Site l) (Fin md) ℝ) (b D : ℝ) : Prop :=
  ∀ θ : Fin md → ℝ, Rq d (colVec Pm θ) = ∑ i, θ i ^ 2 ∧
    l2sq (colVec Pm θ) ≤ (∑ i, θ i ^ 2) / b ∧ Fq d (colVec Pm θ) ≤ D ^ 4 * (∑ i, θ i ^ 2) ^ 2

/-- The subspace form of (10.1) on a real subspace `W`: `θᵀY₀θ ≥ b‖θ‖²` and
`‖X₀θ‖⁴_{4,c} ≤ D⁴(θᵀY₀θ)²`. -/
def InitW (d : RespData l) (W : Submodule ℝ (Site l → ℝ)) (b D : ℝ) : Prop :=
  ∀ θ ∈ W, b * l2sq (realVec θ) ≤ Rq d (realVec θ) ∧
    Fq d (realVec θ) ≤ D ^ 4 * Rq d (realVec θ) ^ 2

end Objects

section Quadratic

variable {l : ℕ} [NeZero l]

/-- `‖Mu‖₂² = uᵀRe(MᴴM)u` for a real vector `u`. -/
private theorem l2sq_mulVec_realVec (M : Matrix (Site l) (Site l) ℂ) (u : Site l → ℝ) :
    l2sq (M *ᵥ realVec u) = u ⬝ᵥ ((Mᴴ * M).map Complex.re *ᵥ u) := by
  have h1 : l2sq (M *ᵥ realVec u) = (star (M *ᵥ realVec u) ⬝ᵥ (M *ᵥ realVec u)).re := by
    simp only [l2sq, dotProduct, Complex.re_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  have hs : star (realVec u) = realVec u := by
    funext a
    simp [realVec]
  rw [h1, star_mulVec, hs, ← dotProduct_mulVec, mulVec_mulVec]
  simp only [dotProduct, mulVec, realVec, map_apply, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.re_ofReal_mul, Complex.re_mul_ofReal]

/-- `R(u) = uᵀY₀u` for a real vector `u`. -/
private theorem rq_realVec (d : RespData l) (u : Site l → ℝ) :
    Rq d (realVec u) = u ⬝ᵥ (gramRe d *ᵥ u) :=
  l2sq_mulVec_realVec _ _

/-- `‖u‖₂² = u ⬝ᵥ u` for a real vector `u`. -/
private theorem l2sq_realVec (u : Site l → ℝ) : l2sq (realVec u) = u ⬝ᵥ u := by
  simp only [l2sq, realVec, Complex.norm_real, Real.norm_eq_abs, dotProduct, sq,
    abs_mul_abs_self]

/-- `Y₀` is symmetric. -/
private theorem gramRe_symm (d : RespData l) (a b : Site l) : gramRe d a b = gramRe d b a := by
  have h : ((Rmat d * d.G)ᴴ * (Rmat d * d.G))ᴴ = (Rmat d * d.G)ᴴ * (Rmat d * d.G) := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [gramRe, map_apply]
  conv_lhs => rw [← h]
  rw [conjTranspose_apply, Complex.star_def, Complex.conj_re]

/-- `Y₀ᵀ = Y₀`. -/
private theorem gramRe_transpose (d : RespData l) : (gramRe d)ᵀ = gramRe d := by
  ext a b
  exact gramRe_symm d b a

/-- `R(Pθ) = θᵀ(PᵀY₀P)θ`. -/
private theorem rq_colVec (d : RespData l) {md : ℕ} (Pm : Matrix (Site l) (Fin md) ℝ)
    (θ : Fin md → ℝ) : Rq d (colVec Pm θ) = θ ⬝ᵥ ((Pmᵀ * gramRe d * Pm) *ᵥ θ) := by
  change Rq d (realVec (Pm *ᵥ θ)) = _
  rw [rq_realVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec θ Pmᵀ, vecMul_transpose]

private theorem sum_sq_eq {md : ℕ} (θ : Fin md → ℝ) : ∑ i, θ i ^ 2 = θ ⬝ᵥ θ := by
  simp only [dotProduct, sq]

/-- A symmetric matrix whose quadratic form is `‖θ‖²` is the identity. -/
private theorem eq_one_of_quad {md : ℕ} (S : Matrix (Fin md) (Fin md) ℝ)
    (hS : ∀ i j, S i j = S j i) (h : ∀ θ, θ ⬝ᵥ (S *ᵥ θ) = θ ⬝ᵥ θ) : S = 1 := by
  have key : ∀ θ : Fin md → ℝ, θ ⬝ᵥ (S *ᵥ θ) = ∑ a, ∑ b, θ a * S a b * θ b := fun θ => by
    simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  have hd : ∀ i, S i i = 1 := fun i => by
    have := h (Pi.single i 1)
    rw [key] at this
    simpa [Pi.single_apply, dotProduct] using this
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [hd]
  · have := h (Pi.single i 1 + Pi.single j 1)
    rw [key] at this
    simp [Pi.single_apply, dotProduct, add_mul, mul_add, Finset.sum_add_distrib, ite_mul,
      mul_ite, hij, Ne.symm hij, hd] at this
    rw [hS j i] at this
    rw [one_apply_ne hij]
    linarith

end Quadratic

section Pins

variable {l : ℕ} [NeZero l]

/-- (10.1), matrix form: `InitP` holds iff `PᵀY₀P = I` with `Y₀ = Re(X₀ᴴX₀)`, together with the
two norm clauses. -/
theorem initP_iff_mat (d : RespData l) {md : ℕ} (Pm : Matrix (Site l) (Fin md) ℝ) (b D : ℝ) :
    InitP d Pm b D ↔ Pmᵀ * gramRe d * Pm = 1 ∧
      (∀ θ : Fin md → ℝ, l2sq (colVec Pm θ) ≤ (∑ i, θ i ^ 2) / b) ∧
      ∀ θ : Fin md → ℝ, Fq d (colVec Pm θ) ≤ D ^ 4 * (∑ i, θ i ^ 2) ^ 2 := by
  constructor
  · intro h
    refine ⟨eq_one_of_quad _ (fun i j => ?_) (fun θ => ?_), fun θ => (h θ).2.1,
      fun θ => (h θ).2.2⟩
    · have := congrFun (congrFun (show (Pmᵀ * gramRe d * Pm)ᵀ = Pmᵀ * gramRe d * Pm by
        rw [transpose_mul, transpose_mul, transpose_transpose, gramRe_transpose,
          Matrix.mul_assoc]) j) i
      simpa using this
    · rw [← rq_colVec, ← sum_sq_eq]
      exact (h θ).1
  · rintro ⟨h1, h2, h3⟩ θ
    refine ⟨?_, h2 θ, h3 θ⟩
    rw [rq_colVec, h1, one_mulVec, sum_sq_eq]

/-- (10.1), the matrix form gives the subspace form on `W = ran P`. -/
theorem initP_initW (d : RespData l) {md : ℕ} (Pm : Matrix (Site l) (Fin md) ℝ) (b D : ℝ)
    (hb : 0 < b) (h : InitP d Pm b D) : InitW d (LinearMap.range Pm.mulVecLin) b D := by
  intro θ hθ
  obtain ⟨φ, rfl⟩ := LinearMap.mem_range.1 hθ
  obtain ⟨h1, h2, h3⟩ := h φ
  change b * l2sq (colVec Pm φ) ≤ Rq d (colVec Pm φ) ∧
    Fq d (colVec Pm φ) ≤ D ^ 4 * Rq d (colVec Pm φ) ^ 2
  rw [h1]
  refine ⟨?_, h3⟩
  rw [le_div_iff₀ hb] at h2
  linarith

/-- (10.1), the subspace form gives the matrix form for some `P` with `ran P = W`. -/
theorem initW_initP (d : RespData l) (W : Submodule ℝ (Site l → ℝ)) (b D : ℝ) (hb : 0 < b)
    (h : InitW d W b D) : ∃ (md : ℕ) (Pm : Matrix (Site l) (Fin md) ℝ),
      InitP d Pm b D ∧ LinearMap.range Pm.mulVecLin = W := by
  classical
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  let B : LinearMap.BilinForm ℝ W :=
    (Matrix.toLinearMap₂' ℝ (gramRe d)).compl₁₂ W.subtype W.subtype
  have hB : ∀ x y : W, B x y = (x : Site l → ℝ) ⬝ᵥ (gramRe d *ᵥ (y : Site l → ℝ)) :=
    fun x y => by simp [B, Matrix.toLinearMap₂'_apply']
  have hsymm : B.IsSymm := ⟨fun x y => by
    rw [hB, hB, dotProduct_mulVec, ← mulVec_transpose, gramRe_transpose, dotProduct_comm]⟩
  have hsymm' := LinearMap.BilinForm.isSymm_iff.1 hsymm
  have hpos : ∀ x : W, x ≠ 0 → 0 < B x x := fun x hx => by
    have hx' : (x : Site l → ℝ) ≠ 0 := by simpa using hx
    have h0 : 0 < (x : Site l → ℝ) ⬝ᵥ (x : Site l → ℝ) := by
      refine lt_of_le_of_ne ?_ (Ne.symm (mt dotProduct_self_eq_zero.1 hx'))
      exact Finset.sum_nonneg fun a _ => mul_self_nonneg _
    have := (h x x.property).1
    rw [l2sq_realVec, rq_realVec, ← hB] at this
    nlinarith
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hsymm'
  have hvpos : ∀ i, 0 < B (v i) (v i) := fun i => hpos _ (v.ne_zero i)
  let w : Module.Basis (Fin (Module.finrank ℝ W)) ℝ W := v.unitsSMul fun i =>
    Units.mk0 (Real.sqrt (B (v i) (v i)))⁻¹ (inv_ne_zero (Real.sqrt_pos.2 (hvpos i)).ne')
  have hw : ∀ i j, B (w i) (w j) = if i = j then 1 else 0 := fun i j => by
    simp only [w, Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0,
      map_smul, LinearMap.smul_apply, smul_eq_mul]
    split_ifs with hij
    · subst hij
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hvpos i).le,
        inv_mul_cancel₀ (hvpos i).ne']
    · rw [hv hij]
      ring
  let Pm : Matrix (Site l) (Fin (Module.finrank ℝ W)) ℝ := Matrix.of fun a i => (w i : Site l → ℝ) a
  have hPv : ∀ θ, Pm *ᵥ θ = ((w.equivFun.symm θ : W) : Site l → ℝ) := fun θ => by
    funext a
    simp [Pm, mulVec, dotProduct, Module.Basis.equivFun_symm_apply, Finset.sum_apply, mul_comm]
  have hrange : LinearMap.range Pm.mulVecLin = W := by
    have hlin : Pm.mulVecLin =
        W.subtype ∘ₗ (w.equivFun.symm : (Fin (Module.finrank ℝ W) → ℝ) →ₗ[ℝ] W) :=
      LinearMap.ext fun θ => by simp [hPv]
    rw [hlin, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
      Submodule.range_subtype]
  have hmat : Pmᵀ * gramRe d * Pm = 1 := by
    ext i j
    have e : (Pmᵀ * gramRe d * Pm) i j = B (w i) (w j) := by
      rw [hB, Matrix.mul_apply]
      simp only [Pm, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
        mulVec, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [e, hw, Matrix.one_apply]
  have hmem : ∀ θ, Pm *ᵥ θ ∈ W := fun θ => by
    rw [hPv]
    exact (w.equivFun.symm θ).property
  refine ⟨_, Pm, (initP_iff_mat d Pm b D).2 ⟨hmat, fun θ => ?_, fun θ => ?_⟩, hrange⟩
  · have hR : Rq d (colVec Pm θ) = ∑ i, θ i ^ 2 := by
      rw [rq_colVec, hmat, one_mulVec, sum_sq_eq]
    have := (h _ (hmem θ)).1
    change b * l2sq (colVec Pm θ) ≤ Rq d (colVec Pm θ) at this
    rw [hR] at this
    rw [le_div_iff₀ hb]
    linarith
  · have hR : Rq d (colVec Pm θ) = ∑ i, θ i ^ 2 := by
      rw [rq_colVec, hmat, one_mulVec, sum_sq_eq]
    have := (h _ (hmem θ)).2
    change Fq d (colVec Pm θ) ≤ D ^ 4 * Rq d (colVec Pm θ) ^ 2 at this
    rwa [hR] at this

end Pins

/-- The input of (10.6) at one state, shaped as (9.15) at order zero (`N₀ = B = R`): drift of
`F` at most `−F + C√F R + C₂R²/√𝔪`, drift and bracket of `R` at most `C₂R/√𝔪`, `C₂R²/𝔪`,
bracket of `F` at most `K_F R⁴/𝔪`, the cross bracket by Kunita–Watanabe, and the stop `U ≤ H`. -/
def DriftInput (C C₂ KF H 𝔪 R F dF dR bR bF bFR : ℝ) : Prop :=
  0 < R ∧ 0 ≤ F ∧ dF ≤ -F + C * Real.sqrt F * R + C₂ * R ^ 2 / Real.sqrt 𝔪 ∧
    |dR| ≤ C₂ * R / Real.sqrt 𝔪 ∧ 0 ≤ bR ∧ bR ≤ C₂ * R ^ 2 / 𝔪 ∧ 0 ≤ bF ∧
    bF ≤ KF * R ^ 4 / 𝔪 ∧ bFR ^ 2 ≤ bF * bR ∧ F ≤ H * R ^ 2

/-- The drift of `U = F/R²` by the product rule (§9.1.10). -/
def driftU (R F dF dR bR bFR : ℝ) : ℝ :=
  dF / R ^ 2 - 2 * F * dR / R ^ 3 + 3 * F * bR / R ^ 4 - 2 * bFR / R ^ 3

/-- The bracket rate of `U = F/R²`. -/
def bracketU (R F bR bF bFR : ℝ) : ℝ :=
  bF / R ^ 4 - 4 * F * bFR / R ^ 5 + 4 * F ^ 2 * bR / R ^ 6

/-- (10.6): for `H ≥ 16C² + 1` and then large `𝔪`,
`drift U ≤ −U/2 + H/32` and `d⟨U⟩/dt ≤ C_H/𝔪`. -/
theorem U_drift (C H C₂ KF : ℝ) (hH : 16 * C ^ 2 + 1 ≤ H) :
    ∃ 𝔪₀ : ℝ, 1 ≤ 𝔪₀ ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → ∀ R F dF dR bR bF bFR : ℝ,
      DriftInput C C₂ KF H 𝔪 R F dF dR bR bF bFR →
      driftU R F dF dR bR bFR ≤ -(F / R ^ 2) / 2 + H / 32 ∧
        bracketU R F bR bF bFR ≤ (Real.sqrt KF + 2 * H * Real.sqrt C₂) ^ 2 / 𝔪 := by
  have hH1 : 1 ≤ H := by nlinarith [sq_nonneg C]
  set K : ℝ := |C₂| * (5 * H + 2) + |KF| with hK
  refine ⟨max 1 (4096 * K ^ 2), le_max_left _ _, fun 𝔪 h𝔪 R F dF dR bR bF bFR h => ?_⟩
  obtain ⟨hR, hF, hdF, hdR, hbR0, hbR, hbF0, hbF, hKW, hFH⟩ := h
  have h𝔪1 : 1 ≤ 𝔪 := le_trans (le_max_left _ _) h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hK0 : 0 ≤ K := by positivity
  have hs1 : 1 ≤ Real.sqrt 𝔪 := Real.one_le_sqrt.2 h𝔪1
  have hs0 : 0 < Real.sqrt 𝔪 := by linarith
  have hss : Real.sqrt 𝔪 ^ 2 = 𝔪 := Real.sq_sqrt h𝔪0.le
  have hsK : 64 * K ≤ Real.sqrt 𝔪 :=
    (Real.le_sqrt (by positivity) h𝔪0.le).2 (by nlinarith [le_trans (le_max_right _ _) h𝔪])
  set e : ℝ := (Real.sqrt 𝔪)⁻¹ with he
  have he0 : 0 < e := inv_pos.2 hs0
  have he1 : e ≤ 1 := inv_le_one_of_one_le₀ hs1
  have hes : e * Real.sqrt 𝔪 = 1 := inv_mul_cancel₀ hs0.ne'
  have he2 : 𝔪⁻¹ = e ^ 2 := by rw [he, inv_pow, hss]
  have hKe : K * e ≤ 1 / 64 := by
    rw [he, ← div_eq_mul_inv, div_le_iff₀ hs0]
    linarith
  -- signs of `C₂`, `K_F`
  have hC₂ : 0 ≤ C₂ := by
    have h1 : 0 ≤ C₂ * R / Real.sqrt 𝔪 := (abs_nonneg _).trans hdR
    have h2 : 0 ≤ C₂ * R := by
      have := mul_nonneg h1 hs0.le
      rwa [div_mul_cancel₀ _ hs0.ne'] at this
    exact (mul_nonneg_iff_of_pos_right hR).1 h2
  have hKF : 0 ≤ KF := by
    have h1 : 0 ≤ KF * R ^ 4 / 𝔪 := hbF0.trans hbF
    have h2 : 0 ≤ KF * R ^ 4 := by
      have := mul_nonneg h1 h𝔪0.le
      rwa [div_mul_cancel₀ _ h𝔪0.ne'] at this
    exact (mul_nonneg_iff_of_pos_right (by positivity)).1 h2
  rw [abs_of_nonneg hC₂, abs_of_nonneg hKF] at hK
  -- normalized quantities
  set U : ℝ := F / R ^ 2 with hU
  have hR2 : 0 < R ^ 2 := by positivity
  have hU0 : 0 ≤ U := div_nonneg hF hR2.le
  have hUH : U ≤ H := by rw [hU, div_le_iff₀ hR2]; exact hFH
  have hsqU : Real.sqrt U = Real.sqrt F / R := by
    rw [hU, Real.sqrt_div hF, Real.sqrt_sq hR.le]
  set a : ℝ := dF / R ^ 2 with ha
  set r : ℝ := dR / R with hr
  set p : ℝ := bR / R ^ 2 with hp
  set q : ℝ := bF / R ^ 4 with hq
  set x : ℝ := bFR / R ^ 3 with hx
  have hdrift : driftU R F dF dR bR bFR = a - 2 * U * r + 3 * U * p - 2 * x := by
    simp only [driftU, ha, hU, hr, hp, hx]
    field_simp
  have hbr : bracketU R F bR bF bFR = q - 4 * U * x + 4 * U ^ 2 * p := by
    simp only [bracketU, hU, hq, hx, hp]
    field_simp
  have ha' : a ≤ -U + C * Real.sqrt U + C₂ * e := by
    rw [ha, div_le_iff₀ hR2, hsqU]
    have : -U * R ^ 2 = -F := by rw [hU]; field_simp
    calc dF ≤ -F + C * Real.sqrt F * R + C₂ * R ^ 2 / Real.sqrt 𝔪 := hdF
      _ = (-U + C * (Real.sqrt F / R) + C₂ * e) * R ^ 2 := by
        rw [he]; field_simp; rw [hU]; field_simp
  have hr' : |r| ≤ C₂ * e := by
    rw [hr, abs_div, abs_of_pos hR, div_le_iff₀ hR]
    calc |dR| ≤ C₂ * R / Real.sqrt 𝔪 := hdR
      _ = C₂ * e * R := by rw [he]; field_simp
  have hp0 : 0 ≤ p := div_nonneg hbR0 hR2.le
  have hp' : p ≤ C₂ * e ^ 2 := by
    rw [hp, div_le_iff₀ hR2, ← he2]
    calc bR ≤ C₂ * R ^ 2 / 𝔪 := hbR
      _ = C₂ * 𝔪⁻¹ * R ^ 2 := by field_simp
  have hR4 : 0 < R ^ 4 := by positivity
  have hq0 : 0 ≤ q := div_nonneg hbF0 hR4.le
  have hq' : q ≤ KF * e ^ 2 := by
    rw [hq, div_le_iff₀ hR4, ← he2]
    calc bF ≤ KF * R ^ 4 / 𝔪 := hbF
      _ = KF * 𝔪⁻¹ * R ^ 4 := by field_simp
  have hx' : x ^ 2 ≤ q * p := by
    rw [hx, hq, hp, div_pow, ← pow_mul, div_mul_div_comm, ← pow_add]
    exact div_le_div_of_nonneg_right hKW (by positivity)
  -- the drift
  have hUr : -2 * U * r ≤ 2 * H * C₂ * e := by
    have : |U * r| ≤ H * (C₂ * e) := by
      rw [abs_mul, abs_of_nonneg hU0]
      exact mul_le_mul hUH hr' (abs_nonneg _) (by linarith)
    have := neg_le_abs (U * r)
    linarith
  have hee : e ^ 2 ≤ e := by rw [sq]; exact mul_le_of_le_one_left he0.le he1
  have hUp : 3 * U * p ≤ 3 * H * C₂ * e := by
    have h1 : U * p ≤ H * (C₂ * e ^ 2) := mul_le_mul hUH hp' hp0 (by linarith)
    have h2 : C₂ * e ^ 2 ≤ C₂ * e := mul_le_mul_of_nonneg_left hee hC₂
    have h3 : H * (C₂ * e ^ 2) ≤ H * (C₂ * e) := mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  have hsq := Real.sqrt_nonneg q
  have hsp := Real.sqrt_nonneg p
  have e1 := Real.sq_sqrt hq0
  have e2 := Real.sq_sqrt hp0
  have hxq : -x ≤ Real.sqrt q * Real.sqrt p := by
    rw [← Real.sqrt_mul hq0]
    exact (neg_le_abs x).trans (Real.abs_le_sqrt hx')
  have hxx : -2 * x ≤ (KF + C₂) * e := by
    have h1 : Real.sqrt q * Real.sqrt p ≤ (q + p) / 2 := by
      have h0 := sq_nonneg (Real.sqrt q - Real.sqrt p)
      have ex : (Real.sqrt q - Real.sqrt p) ^ 2 = q - 2 * (Real.sqrt q * Real.sqrt p) + p := by
        linear_combination e1 + e2
      linarith
    have h2 : q + p ≤ (KF + C₂) * e := by
      have h3 : KF * e ^ 2 ≤ KF * e := mul_le_mul_of_nonneg_left hee hKF
      have h4 : C₂ * e ^ 2 ≤ C₂ * e := mul_le_mul_of_nonneg_left hee hC₂
      linarith
    linarith
  have hyoung : C * Real.sqrt U ≤ U / 2 + C ^ 2 / 2 := by
    have e3 := Real.sq_sqrt hU0
    have h0 := sq_nonneg (Real.sqrt U - C)
    have ex : (Real.sqrt U - C) ^ 2 = U - 2 * (C * Real.sqrt U) + C ^ 2 := by
      linear_combination e3
    linarith
  have hKe' : (C₂ * (5 * H + 2) + KF) * e ≤ 1 / 64 := by rw [← hK]; exact hKe
  refine ⟨?_, ?_⟩
  · rw [hdrift]
    linarith
  · rw [hbr]
    have hq2 : Real.sqrt q ≤ Real.sqrt KF * e := by
      calc Real.sqrt q ≤ Real.sqrt (KF * e ^ 2) := Real.sqrt_le_sqrt hq'
        _ = Real.sqrt KF * e := by rw [Real.sqrt_mul hKF, Real.sqrt_sq he0.le]
    have hp2 : Real.sqrt p ≤ Real.sqrt C₂ * e := by
      calc Real.sqrt p ≤ Real.sqrt (C₂ * e ^ 2) := Real.sqrt_le_sqrt hp'
        _ = Real.sqrt C₂ * e := by rw [Real.sqrt_mul hC₂, Real.sqrt_sq he0.le]
    have h1 : q - 4 * U * x + 4 * U ^ 2 * p ≤ (Real.sqrt q + 2 * U * Real.sqrt p) ^ 2 := by
      have ex : (Real.sqrt q + 2 * U * Real.sqrt p) ^ 2 =
          q + 4 * U * (Real.sqrt q * Real.sqrt p) + 4 * U ^ 2 * p := by
        linear_combination e1 + 4 * U ^ 2 * e2
      have := mul_le_mul_of_nonneg_left hxq hU0
      rw [ex]
      linarith
    have h2 : Real.sqrt q + 2 * U * Real.sqrt p ≤
        (Real.sqrt KF + 2 * H * Real.sqrt C₂) * e := by
      have : U * Real.sqrt p ≤ H * (Real.sqrt C₂ * e) :=
        mul_le_mul hUH hp2 hsp (by linarith)
      linarith
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    rw [mul_pow] at h3
    rw [div_eq_mul_inv, he2]
    linarith

end Anderson2D.Return
