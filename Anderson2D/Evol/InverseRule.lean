module

public import Anderson2D.Evol.Inverse
public import Anderson2D.Evol.RootBranch
public import Anderson2D.Evol.RootShift
public import Anderson2D.Grid.Tools
public import Anderson2D.Grid.Dilation
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The inverse rule and the reference operators on the range of `Π₀`

The generator and noise of `𝒦 = F⁻¹` on the range of `Π₀`, entrywise caps of `𝒦`, the
Loewner order facts used in §13.2, and the reference operators `U_s` of (13.1): their basic
properties and the comparability `U_s ≼ U_r ≼ C'U_s`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-! ### Algebra of the projections `Π` and `Π₀` -/

private theorem ir_card_ne : (Fintype.card (Site l) : ℝ) ≠ 0 := by
  simp [Fintype.card_prod, ZMod.card, NeZero.ne l]

private theorem ir_PP : (constProj : Matrix (Site l) (Site l) ℝ) * constProj = constProj := by
  have hN := ir_card_ne (l := l)
  ext a b
  simp only [constProj, Matrix.mul_apply, of_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp

private theorem ir_PT : (constProj : Matrix (Site l) (Site l) ℝ)ᵀ = constProj := by
  ext a b; rfl

private theorem ir_offT : (offConst : Matrix (Site l) (Site l) ℝ)ᵀ = offConst := by
  rw [offConst, transpose_sub, transpose_one, ir_PT]

private theorem ir_PX {X : Matrix (Site l) (Site l) ℝ} (hX : Xᵀ = X) (hXP : X * constProj = 0) :
    constProj * X = 0 := by
  have h := congrArg transpose hXP
  rwa [transpose_mul, ir_PT, hX, transpose_zero] at h

private theorem ir_K {X : Matrix (Site l) (Site l) ℝ} (hX : Xᵀ = X) (hXP : X * constProj = 0)
    (hdet : IsUnit (X + constProj).det) :
    (X + constProj)⁻¹ * constProj = constProj ∧ constProj * (X + constProj)⁻¹ = constProj ∧
      offConstInv X * constProj = 0 ∧ constProj * offConstInv X = 0 ∧
      X * offConstInv X = offConst ∧ offConstInv X * X = offConst ∧
      (offConstInv X)ᵀ = offConstInv X := by
  have hPX := ir_PX hX hXP
  set Y := (X + constProj)⁻¹ with hY
  have h1 : Y * (X + constProj) = 1 := nonsing_inv_mul _ hdet
  have h2 : (X + constProj) * Y = 1 := mul_nonsing_inv _ hdet
  have hYP : Y * constProj = constProj := by
    have e : (X + constProj) * constProj = constProj := by
      rw [Matrix.add_mul, hXP, zero_add, ir_PP]
    calc Y * constProj = Y * ((X + constProj) * constProj) := by rw [e]
      _ = constProj := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hPY : constProj * Y = constProj := by
    have e : constProj * (X + constProj) = constProj := by
      rw [Matrix.mul_add, hPX, zero_add, ir_PP]
    calc constProj * Y = (constProj * (X + constProj)) * Y := by rw [e]
      _ = constProj := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]
  have hXY : X * Y = 1 - constProj := by
    rw [Matrix.add_mul, hPY] at h2; rw [← h2]; abel
  have hYX : Y * X = 1 - constProj := by
    rw [Matrix.mul_add, hYP] at h1; rw [← h1]; abel
  refine ⟨hYP, hPY, ?_, ?_, ?_, ?_, ?_⟩
  · rw [offConstInv, ← hY, Matrix.sub_mul, hYP, ir_PP, sub_self]
  · rw [offConstInv, ← hY, Matrix.mul_sub, hPY, ir_PP, sub_self]
  · rw [offConstInv, ← hY, Matrix.mul_sub, hXY, hXP, sub_zero, offConst]
  · rw [offConstInv, ← hY, Matrix.sub_mul, hYX, hPX, sub_zero, offConst]
  · unfold offConstInv
    rw [transpose_sub, transpose_nonsing_inv, transpose_add, hX, ir_PT]

open Filter Topology

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The determinant of a matrix function with `Cᵏ` entries on `W` is `Cᵏ` on `W`. -/
private theorem ir_det_contDiffOn {M : E → Matrix n n ℝ} {W : Set E} {k : WithTop ℕ∞}
    (hM : ∀ a b, ContDiffOn ℝ k (fun q => M q a b) W) :
    ContDiffOn ℝ k (fun q => (M q).det) W := by
  simp only [Matrix.det_apply']
  refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul ?_
  exact contDiffOn_prod fun i _ => hM _ _

/-- The entries of the inverse of a matrix function with `Cᵏ` entries are `Cᵏ` where the
determinant does not vanish. -/
private theorem ir_inv_contDiffOn {M : E → Matrix n n ℝ} {W : Set E} {k : WithTop ℕ∞}
    (hM : ∀ a b, ContDiffOn ℝ k (fun q => M q a b) W) (hdet : ∀ q ∈ W, (M q).det ≠ 0)
    (a b : n) : ContDiffOn ℝ k (fun q => (M q)⁻¹ a b) W := by
  have hadj : ∀ i j, ContDiffOn ℝ k (fun q => (M q).adjugate i j) W := by
    intro i j
    simp only [Matrix.adjugate_apply]
    refine ir_det_contDiffOn fun c d => ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact contDiffOn_const
    · exact hM c d
  have e : ∀ q ∈ W, ((M q).det)⁻¹ * (M q).adjugate a b = (M q)⁻¹ a b := fun q _ => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact (((ir_det_contDiffOn hM).inv hdet).mul (hadj a b)).congr fun q hq => (e q hq).symm

omit [DecidableEq n] in
/-- Product rule for the entrywise directional derivative of a product of matrix functions. -/
private theorem ir_dir_mul {X Y : E → Matrix n n ℝ} {q : E}
    (hX : ∀ a b, DifferentiableAt ℝ (fun y => X y a b) q)
    (hY : ∀ a b, DifferentiableAt ℝ (fun y => Y y a b) q) (v : E) (a b : n) :
    DifferentiableAt ℝ (fun y => (X y * Y y) a b) q ∧
      fderiv ℝ (fun y => (X y * Y y) a b) q v =
        ((of fun c d => fderiv ℝ (fun y => X y c d) q v) * Y q +
          X q * (of fun c d => fderiv ℝ (fun y => Y y c d) q v)) a b := by
  have h : HasFDerivAt (fun y => (X y * Y y) a b)
      (∑ c ∈ Finset.univ, (X q a c • fderiv ℝ (fun y => Y y c b) q +
        Y q c b • fderiv ℝ (fun y => X y a c) q)) q := by
    simp only [Matrix.mul_apply]
    exact HasFDerivAt.fun_sum fun c _ => (hX a c).hasFDerivAt.mul (hY c b).hasFDerivAt
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  simp only [Matrix.add_apply, Matrix.mul_apply, of_apply, ← Finset.sum_add_distrib]
  simp [mul_comm, add_comm]

/-- A `C²` function: the second derivative along `v` twice is the derivative along `v` of the
derivative along `v`. -/
private theorem ir_iter2 {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {f : E → F'}
    {x : E} (hf : ContDiffAt ℝ 2 f x) (v : E) :
    iteratedFDeriv ℝ 2 f x (fun _ => v) = fderiv ℝ (fun y => fderiv ℝ f y v) x v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const v)]
  simp

/-- The directional derivative of the inverse: `∂_v(M⁻¹) = −M⁻¹(∂_vM)M⁻¹`. -/
private theorem ir_inv_dir {M : E → Matrix n n ℝ} {W : Set E} (hW : IsOpen W)
    (hM : ∀ a b, ContDiffOn ℝ 1 (fun y => M y a b) W) (hdet : ∀ y ∈ W, (M y).det ≠ 0)
    {q : E} (hq : q ∈ W) (v : E) :
    (of fun a b => fderiv ℝ (fun y => (M y)⁻¹ a b) q v) =
      -((M q)⁻¹ * (of fun c d => fderiv ℝ (fun y => M y c d) q v) * (M q)⁻¹) := by
  have hMd : ∀ a b, DifferentiableAt ℝ (fun y => M y a b) q := fun a b =>
    ((hM a b).contDiffAt (hW.mem_nhds hq)).differentiableAt (by norm_num)
  have hGd : ∀ a b, DifferentiableAt ℝ (fun y => (M y)⁻¹ a b) q := fun a b =>
    ((ir_inv_contDiffOn hM hdet a b).contDiffAt (hW.mem_nhds hq)).differentiableAt
      (by norm_num)
  have hprod : (of fun c d => fderiv ℝ (fun y => M y c d) q v) * (M q)⁻¹ +
      M q * (of fun a b => fderiv ℝ (fun y => (M y)⁻¹ a b) q v) = 0 := by
    ext a b
    rw [← (ir_dir_mul hMd hGd v a b).2]
    have hconst : (fun y => (M y * (M y)⁻¹) a b) =ᶠ[𝓝 q]
        fun _ => (1 : Matrix n n ℝ) a b := by
      filter_upwards [hW.mem_nhds hq] with y hy
      rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet y hy))]
    rw [hconst.fderiv_eq]
    simp
  have hunit : IsUnit (M q).det := isUnit_iff_ne_zero.mpr (hdet q hq)
  calc (of fun a b => fderiv ℝ (fun y => (M y)⁻¹ a b) q v) =
      (M q)⁻¹ * (M q * (of fun a b => fderiv ℝ (fun y => (M y)⁻¹ a b) q v)) := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ hunit, Matrix.one_mul]
    _ = _ := by
        rw [eq_neg_of_add_eq_zero_right hprod, Matrix.mul_neg, ← Matrix.mul_assoc]

/-- The second directional derivative of the inverse:
`∂²_v(M⁻¹) = 2M⁻¹(∂_vM)M⁻¹(∂_vM)M⁻¹ − M⁻¹(∂²_vM)M⁻¹`. -/
private theorem ir_inv_iter2 {M : E → Matrix n n ℝ} {W : Set E} (hW : IsOpen W)
    (hM : ∀ a b, ContDiffOn ℝ 2 (fun y => M y a b) W) (hdet : ∀ y ∈ W, (M y).det ≠ 0)
    {q : E} (hq : q ∈ W) (v : E) :
    (of fun a b => iteratedFDeriv ℝ 2 (fun y => (M y)⁻¹ a b) q (fun _ => v)) =
      2 • ((M q)⁻¹ * (of fun c d => fderiv ℝ (fun y => M y c d) q v) * (M q)⁻¹ *
        (of fun c d => fderiv ℝ (fun y => M y c d) q v) * (M q)⁻¹) -
      (M q)⁻¹ * (of fun c d => iteratedFDeriv ℝ 2 (fun y => M y c d) q (fun _ => v)) *
        (M q)⁻¹ := by
  have hM1 : ∀ a b, ContDiffOn ℝ 1 (fun y => M y a b) W := fun a b =>
    (hM a b).of_le (by norm_num)
  have hnhds := hW.mem_nhds hq
  have hGc : ∀ a b, ContDiffAt ℝ 2 (fun y => (M y)⁻¹ a b) q := fun a b =>
    (ir_inv_contDiffOn hM hdet a b).contDiffAt hnhds
  have hMc : ∀ a b, ContDiffAt ℝ 2 (fun y => M y a b) q := fun a b =>
    (hM a b).contDiffAt hnhds
  have hGd : ∀ a b, DifferentiableAt ℝ (fun y => (M y)⁻¹ a b) q := fun a b =>
    (hGc a b).differentiableAt (by norm_num)
  have hDd : ∀ c d, DifferentiableAt ℝ
      (fun y => (of fun c d => fderiv ℝ (fun y' => M y' c d) y v :
        Matrix n n ℝ) c d) q := fun c d =>
    (((hMc c d).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const v)
  have hGDd : ∀ a b, DifferentiableAt ℝ (fun y => ((M y)⁻¹ *
      (of fun c d => fderiv ℝ (fun y' => M y' c d) y v)) a b) q := fun a b =>
    (ir_dir_mul hGd hDd v a b).1
  have hdirG := ir_inv_dir hW hM1 hdet hq v
  have hdirD : (of fun c d => fderiv ℝ (fun y => (of fun c d =>
      fderiv ℝ (fun y' => M y' c d) y v : Matrix n n ℝ) c d) q v) =
      of fun c d => iteratedFDeriv ℝ 2 (fun y => M y c d) q (fun _ => v) := by
    ext c d
    simp only [of_apply]
    rw [ir_iter2 (hMc c d)]
  have hdirGD : (of fun a b => fderiv ℝ (fun y => ((M y)⁻¹ *
      (of fun c d => fderiv ℝ (fun y' => M y' c d) y v)) a b) q v) =
      (of fun a b => fderiv ℝ (fun y => (M y)⁻¹ a b) q v) *
        (of fun c d => fderiv ℝ (fun y => M y c d) q v) +
      (M q)⁻¹ * (of fun c d => iteratedFDeriv ℝ 2 (fun y => M y c d) q (fun _ => v)) := by
    ext a b
    rw [of_apply, (ir_dir_mul hGd hDd v a b).2, hdirD]
  ext a b
  simp only [of_apply]
  rw [ir_iter2 (hGc a b)]
  have hev : (fun y => fderiv ℝ (fun y' => (M y')⁻¹ a b) y v) =ᶠ[𝓝 q]
      fun y => -(((M y)⁻¹ * (of fun c d => fderiv ℝ (fun y' => M y' c d) y v) *
        (M y)⁻¹) a b) := by
    filter_upwards [hnhds] with y hy
    have h := congrFun (congrFun (ir_inv_dir hW hM1 hdet hy v) a) b
    simpa only [of_apply, Matrix.neg_apply] using h
  have key : ∀ G D D2 : Matrix n n ℝ,
      -((-(G * D * G) * D + G * D2) * G + G * D * -(G * D * G)) =
        2 • (G * D * G * D * G) - G * D2 * G := fun G D D2 => by noncomm_ring
  rw [hev.fderiv_eq, fderiv_fun_neg,
    show ∀ (L : E →L[ℝ] ℝ) (x : E), (-L) x = -(L x) from fun _ _ => rfl,
    (ir_dir_mul hGDd hGd v a b).2, hdirGD, hdirG, ← Matrix.neg_apply, key]

omit [DecidableEq n] in
/-- If `MP = P = PM` on an open set, the first and second directional derivatives of `M`
vanish against `P` on both sides. -/
private theorem ir_dir_P {M : E → Matrix n n ℝ} {W : Set E} (hW : IsOpen W)
    (hM : ∀ a b, ContDiffOn ℝ 2 (fun y => M y a b) W) {P : Matrix n n ℝ}
    (hMP : ∀ y ∈ W, M y * P = P) (hPM : ∀ y ∈ W, P * M y = P) {q : E} (hq : q ∈ W) (v : E) :
    (of fun c d => fderiv ℝ (fun y => M y c d) q v) * P = 0 ∧
      P * (of fun c d => fderiv ℝ (fun y => M y c d) q v) = 0 ∧
      (of fun c d => iteratedFDeriv ℝ 2 (fun y => M y c d) q (fun _ => v)) * P = 0 ∧
      P * (of fun c d => iteratedFDeriv ℝ 2 (fun y => M y c d) q (fun _ => v)) = 0 := by
  have hPd : ∀ (y : E) (a b : n), DifferentiableAt ℝ (fun _ : E => P a b) y :=
    fun _ _ _ => differentiableAt_const _
  have hdirP : ∀ y : E, (of fun c d => fderiv ℝ (fun _ : E => P c d) y v) = 0 := fun y => by
    ext c d; simp
  have hMc : ∀ y ∈ W, ∀ a b, ContDiffAt ℝ 2 (fun y => M y a b) y := fun y hy a b =>
    (hM a b).contDiffAt (hW.mem_nhds hy)
  have hMd : ∀ y ∈ W, ∀ a b, DifferentiableAt ℝ (fun y => M y a b) y := fun y hy a b =>
    (hMc y hy a b).differentiableAt (by norm_num)
  have first : ∀ y ∈ W, (of fun c d => fderiv ℝ (fun y' => M y' c d) y v) * P = 0 ∧
      P * (of fun c d => fderiv ℝ (fun y' => M y' c d) y v) = 0 := by
    intro y hy
    constructor
    · ext a b
      have h := (ir_dir_mul (Y := fun _ => P) (hMd y hy) (hPd y) v a b).2
      rw [hdirP, Matrix.mul_zero, add_zero] at h
      rw [← h]
      have hc : (fun y' => (M y' * P) a b) =ᶠ[𝓝 y] fun _ => P a b := by
        filter_upwards [hW.mem_nhds hy] with z hz
        rw [hMP z hz]
      rw [hc.fderiv_eq]
      simp
    · ext a b
      have h := (ir_dir_mul (X := fun _ => P) (hPd y) (hMd y hy) v a b).2
      rw [hdirP, Matrix.zero_mul, zero_add] at h
      rw [← h]
      have hc : (fun y' => (P * M y') a b) =ᶠ[𝓝 y] fun _ => P a b := by
        filter_upwards [hW.mem_nhds hy] with z hz
        rw [hPM z hz]
      rw [hc.fderiv_eq]
      simp
  have hDd : ∀ c d, DifferentiableAt ℝ
      (fun y => (of fun c d => fderiv ℝ (fun y' => M y' c d) y v :
        Matrix n n ℝ) c d) q := fun c d =>
    (((hMc q hq c d).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).clm_apply (differentiableAt_const v)
  have hdirD : (of fun c d => fderiv ℝ (fun y => (of fun c d =>
      fderiv ℝ (fun y' => M y' c d) y v : Matrix n n ℝ) c d) q v) =
      of fun c d => iteratedFDeriv ℝ 2 (fun y => M y c d) q (fun _ => v) := by
    ext c d
    simp only [of_apply]
    rw [ir_iter2 (hMc q hq c d)]
  refine ⟨(first q hq).1, (first q hq).2, ?_, ?_⟩
  · ext a b
    have h := (ir_dir_mul (Y := fun _ => P) hDd (hPd q) v a b).2
    rw [hdirP, Matrix.mul_zero, add_zero, hdirD] at h
    rw [← h]
    have hc : (fun y => ((of fun c d => fderiv ℝ (fun y' => M y' c d) y v :
        Matrix n n ℝ) * P) a b) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
      filter_upwards [hW.mem_nhds hq] with z hz
      rw [(first z hz).1]
      rfl
    rw [hc.fderiv_eq]
    simp
  · ext a b
    have h := (ir_dir_mul (X := fun _ => P) (hPd q) hDd v a b).2
    rw [hdirP, Matrix.zero_mul, zero_add, hdirD] at h
    rw [← h]
    have hc : (fun y => (P * (of fun c d => fderiv ℝ (fun y' => M y' c d) y v :
        Matrix n n ℝ)) a b) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
      filter_upwards [hW.mem_nhds hq] with z hz
      rw [(first z hz).2]
      rfl
    rw [hc.fderiv_eq]
    simp

/-- The inverse rule along a direction: if `MP = P = PM` on an open set where `M` is `C²` and
invertible, then with `K = M⁻¹ − P` the first and second directional derivatives of `M⁻¹` are
`−K(∂_vM)K` and `2K(∂_vM)K(∂_vM)K − K(∂²_vM)K`. -/
private theorem ir_K_rule {M : E → Matrix n n ℝ} {W : Set E} (hW : IsOpen W)
    (hM : ∀ a b, ContDiffOn ℝ 2 (fun y => M y a b) W) (hdet : ∀ y ∈ W, (M y).det ≠ 0)
    {P : Matrix n n ℝ} (hMP : ∀ y ∈ W, M y * P = P) (hPM : ∀ y ∈ W, P * M y = P)
    {q : E} (hq : q ∈ W) (v : E) :
    (of fun a b => fderiv ℝ (fun y => (M y)⁻¹ a b) q v) =
        -(((M q)⁻¹ - P) * (of fun c d => fderiv ℝ (fun y => M y c d) q v) * ((M q)⁻¹ - P)) ∧
      (of fun a b => iteratedFDeriv ℝ 2 (fun y => (M y)⁻¹ a b) q (fun _ => v)) =
        2 • (((M q)⁻¹ - P) * (of fun c d => fderiv ℝ (fun y => M y c d) q v) * ((M q)⁻¹ - P) *
          (of fun c d => fderiv ℝ (fun y => M y c d) q v) * ((M q)⁻¹ - P)) -
        ((M q)⁻¹ - P) *
          (of fun c d => iteratedFDeriv ℝ 2 (fun y => M y c d) q (fun _ => v)) *
          ((M q)⁻¹ - P) := by
  obtain ⟨h1, h2, h3, h4⟩ := ir_dir_P hW hM hMP hPM hq v
  have hM1 : ∀ a b, ContDiffOn ℝ 1 (fun y => M y a b) W := fun a b =>
    (hM a b).of_le (by norm_num)
  have hsand : ∀ K D : Matrix n n ℝ, D * P = 0 → P * D = 0 →
      (K + P) * D * (K + P) = K * D * K := fun K D hDP hPD => by
    rw [Matrix.add_mul, hPD, add_zero, Matrix.mul_add, Matrix.mul_assoc K D P, hDP,
      Matrix.mul_zero, add_zero]
  have hG : (M q)⁻¹ = ((M q)⁻¹ - P) + P := (sub_add_cancel _ _).symm
  refine ⟨?_, ?_⟩
  · rw [ir_inv_dir hW hM1 hdet hq v]
    conv_lhs => rw [hG]
    rw [hsand _ _ h1 h2]
  · rw [ir_inv_iter2 hW hM hdet hq v]
    conv_lhs => rw [hG]
    rw [hsand _ _ h1 h2, hsand _ _ h3 h4, Matrix.mul_add (_ * _), Matrix.mul_assoc _ _ P, h1,
      Matrix.mul_zero, add_zero]

/-- The real cast commutes with the directional derivative. -/
private theorem ir_cast_dir {h : E → ℝ} {x : E} (hh : DifferentiableAt ℝ h x) (c : ℝ)
    (v : E) : fderiv ℝ (fun y => ((h y - c : ℝ) : ℂ)) x v = ((fderiv ℝ h x v : ℝ) : ℂ) := by
  have h1 := Complex.ofRealCLM.hasFDerivAt.comp x (hh.hasFDerivAt.sub_const c)
  rw [show (fun y => ((h y - c : ℝ) : ℂ)) = Complex.ofRealCLM ∘ fun y => h y - c from rfl,
    h1.fderiv]
  simp

/-- The real cast commutes with the second directional derivative. -/
private theorem ir_cast_iter2 {h : E → ℝ} {x : E} (hh : ContDiffAt ℝ 2 h x) (c : ℝ) (v : E) :
    iteratedFDeriv ℝ 2 (fun y => ((h y - c : ℝ) : ℂ)) x (fun _ => v) =
      ((iteratedFDeriv ℝ 2 h x (fun _ => v) : ℝ) : ℂ) := by
  have hc : ContDiffAt ℝ 2 (fun y => ((h y - c : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (hh.sub contDiffAt_const)
  have hd : DifferentiableAt ℝ (fun y => fderiv ℝ h y v) x :=
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const v)
  rw [ir_iter2 hc, ir_iter2 hh]
  have hev : (fun y => fderiv ℝ (fun y => ((h y - c : ℝ) : ℂ)) y v) =ᶠ[𝓝 x]
      fun y => ((fderiv ℝ h y v - 0 : ℝ) : ℂ) := by
    filter_upwards [hh.eventually (by simp)] with y hy
    rw [ir_cast_dir (hy.differentiableAt (by norm_num)) c v, sub_zero]
  rw [hev.fderiv_eq, ir_cast_dir hd 0 v]

/-- A constant shift does not change iterated derivatives of positive order. -/
private theorem ir_iter_add_const {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {f : E → F'} {W : Set E} (hW : IsOpen W) {k : ℕ} (hf : ContDiffOn ℝ k f W) {q : E}
    (hq : q ∈ W) (c : F') {j : ℕ} (hj : j ≠ 0) (hjk : j ≤ k) :
    iteratedFDeriv ℝ j (fun y => f y + c) q = iteratedFDeriv ℝ j f q := by
  rw [← iteratedFDerivWithin_of_isOpen (f := fun y => f y + c) j hW hq,
    ← iteratedFDerivWithin_of_isOpen (f := f) j hW hq]
  change iteratedFDerivWithin ℝ j (f + fun _ => c) W q = _
  rw [iteratedFDerivWithin_add_apply ((hf.contDiffWithinAt hq).of_le (by exact_mod_cast hjk))
      contDiffWithinAt_const hW.uniqueDiffOn hq,
    iteratedFDerivWithin_const_of_ne hj, Pi.zero_apply, add_zero]

/-- Entrywise caps of the derivatives of an inverse: if the entries of `M` are `C³` on an open
set where `M` is invertible, with derivatives of order `1` to `3` at most `K₁ ≥ 1` and entries
of `M⁻¹` at most `K₂ ≥ 1`, then the derivatives of order `1` to `3` of the entries of `M⁻¹`
are at most `13N⁶K₁³K₂⁴`, `N` the size of the matrix. -/
private theorem ir_caps {M : E → Matrix n n ℝ} {W : Set E} (hW : IsOpen W)
    (hM : ∀ a b, ContDiffOn ℝ 3 (fun q => M q a b) W) (hdet : ∀ q ∈ W, (M q).det ≠ 0)
    {K₁ K₂ : ℝ} (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂)
    (hD : ∀ q ∈ W, ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ a b,
      ‖iteratedFDeriv ℝ j (fun q' => M q' a b) q‖ ≤ K₁)
    (hG : ∀ q ∈ W, ∀ a b, |(M q)⁻¹ a b| ≤ K₂) :
    ∀ q ∈ W, ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ a b,
      ‖iteratedFDeriv ℝ j (fun q' => (M q')⁻¹ a b) q‖ ≤
        13 * (Fintype.card n : ℝ) ^ 6 * K₁ ^ 3 * K₂ ^ 4 := by
  set N : ℝ := (Fintype.card n : ℝ) with hN
  have hU : UniqueDiffOn ℝ W := hW.uniqueDiffOn
  have hg : ∀ a b, ContDiffOn ℝ 3 (fun q => (M q)⁻¹ a b) W := ir_inv_contDiffOn hM hdet
  have hφ : ∀ c d, ContDiffOn ℝ 2 (fun q => fderiv ℝ (fun y => M y c d) q) W := fun c d =>
    (hM c d).fderiv_of_isOpen hW (by norm_num)
  -- derivatives of `φ` are derivatives of `M`
  have hφb : ∀ q ∈ W, ∀ i : ℕ, i ≤ 2 → ∀ c d,
      ‖iteratedFDerivWithin ℝ i (fun q => fderiv ℝ (fun y => M y c d) q) W q‖ ≤ K₁ := by
    intro q hq i hi c d
    have e : iteratedFDerivWithin ℝ i (fun q => fderiv ℝ (fun y => M y c d) q) W q =
        iteratedFDerivWithin ℝ i (fderivWithin ℝ (fun y => M y c d) W) W q :=
      iteratedFDerivWithin_congr (fun y hy => (fderivWithin_of_isOpen hW hy).symm) hq i
    rw [e, norm_iteratedFDerivWithin_fderivWithin hU hq,
      iteratedFDerivWithin_of_isOpen (i + 1) hW hq]
    exact hD q hq (i + 1) (by omega) (by omega) c d
  -- the derivative of an entry of the inverse
  have hfd : ∀ a b, Set.EqOn (fderivWithin ℝ (fun q => (M q)⁻¹ a b) W)
      (-(∑ c, ∑ d, (fun y => ((M y)⁻¹ a c * (M y)⁻¹ d b) •
        fderiv ℝ (fun y' => M y' c d) y))) W := by
    intro a b y hy
    rw [fderivWithin_of_isOpen hW hy]
    ext v
    have h := congrFun (congrFun (ir_inv_dir hW (fun a b => (hM a b).of_le (by norm_num))
      hdet hy v) a) b
    simp only [of_apply] at h
    rw [h]
    simp only [Matrix.neg_apply, Matrix.mul_apply, of_apply, Finset.sum_mul, Pi.neg_apply,
      Finset.sum_apply]
    change _ = -((∑ x, ∑ c, ((M y)⁻¹ a x * (M y)⁻¹ c b) • fderiv ℝ (fun y' => M y' x c) y) v)
    rw [neg_inj, Finset.sum_comm]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  -- one step of the bootstrap
  have step : ∀ m : ℕ, m ≤ 2 → ∀ B : ℕ → ℝ,
      (∀ q ∈ W, ∀ k, k ≤ m → ∀ a b,
        ‖iteratedFDerivWithin ℝ k (fun q => (M q)⁻¹ a b) W q‖ ≤ B k) →
      ∀ q ∈ W, ∀ a b, ‖iteratedFDerivWithin ℝ (m + 1) (fun q => (M q)⁻¹ a b) W q‖ ≤
        N ^ 2 * (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * B k * B (i - k)) * K₁) := by
    intro m hm B hB q hq a b
    rw [← norm_iteratedFDerivWithin_fderivWithin hU hq,
      iteratedFDerivWithin_congr (hfd a b) hq m, iteratedFDerivWithin_neg_apply hU hq,
      norm_neg]
    have hT : ∀ c d, ContDiffOn ℝ 2 (fun y => ((M y)⁻¹ a c * (M y)⁻¹ d b) •
        fderiv ℝ (fun y' => M y' c d) y) W := fun c d =>
      (((hg a c).mul (hg d b)).of_le (by norm_num)).smul (hφ c d)
    have hTb : ∀ c d, ‖iteratedFDerivWithin ℝ m (fun y => ((M y)⁻¹ a c * (M y)⁻¹ d b) •
        fderiv ℝ (fun y' => M y' c d) y) W q‖ ≤
        ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * B k * B (i - k)) * K₁ := by
      intro c d
      refine (norm_iteratedFDerivWithin_smul_le (((hg a c).mul (hg d b)).of_le
        (by norm_num : (2 : WithTop ℕ∞) ≤ 3)) (hφ c d) hU hq (by exact_mod_cast hm)).trans ?_
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hprod : ‖iteratedFDerivWithin ℝ i (fun y => (M y)⁻¹ a c * (M y)⁻¹ d b) W q‖ ≤
          ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * B k * B (i - k) := by
        refine (norm_iteratedFDerivWithin_mul_le (hg a c) (hg d b) hU hq
          (by exact_mod_cast (hi'.trans hm).trans (by norm_num : 2 ≤ 3))).trans ?_
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have h1 := hB q hq k (hk'.trans hi') a c
        have h2 := hB q hq (i - k) ((Nat.sub_le i k).trans hi') d b
        have hc : (0 : ℝ) ≤ (i.choose k : ℝ) := Nat.cast_nonneg _
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hc) h2 (norm_nonneg _)
          (mul_nonneg hc ((norm_nonneg _).trans h1))
      have h3 := hφb q hq (m - i) (by omega) c d
      have hc : (0 : ℝ) ≤ (m.choose i : ℝ) := Nat.cast_nonneg _
      exact mul_le_mul (mul_le_mul_of_nonneg_left hprod hc) h3 (norm_nonneg _)
        (mul_nonneg hc ((norm_nonneg _).trans hprod))
    have hsum : ∀ c, ContDiffWithinAt ℝ m (∑ d, (fun y => ((M y)⁻¹ a c * (M y)⁻¹ d b) •
        fderiv ℝ (fun y' => M y' c d) y)) W q := by
      intro c
      have h : ContDiffOn ℝ 2 (fun y => ∑ d, ((M y)⁻¹ a c * (M y)⁻¹ d b) •
          fderiv ℝ (fun y' => M y' c d) y) W := ContDiffOn.sum (fun d _ => hT c d)
      have e : (∑ d, (fun y => ((M y)⁻¹ a c * (M y)⁻¹ d b) • fderiv ℝ (fun y' => M y' c d) y)) =
          fun y => ∑ d, ((M y)⁻¹ a c * (M y)⁻¹ d b) • fderiv ℝ (fun y' => M y' c d) y := by
        funext y; simp [Finset.sum_apply]
      rw [e]
      exact (h.contDiffWithinAt hq).of_le (by exact_mod_cast hm)
    rw [iteratedFDerivWithin_sum_apply hU hq (fun c _ => hsum c)]
    refine (norm_sum_le _ _).trans ?_
    have hN2 : N ^ 2 * (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * B k * B (i - k)) * K₁) =
        ∑ _c : n, ∑ _d : n, (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * B k * B (i - k)) * K₁) := by
      simp [Finset.sum_const, Finset.card_univ, hN]; ring
    rw [hN2]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [iteratedFDerivWithin_sum_apply hU hq (fun d _ =>
      ((hT c d).contDiffWithinAt hq).of_le (by exact_mod_cast hm))]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => hTb c d)
  intro q hq j hj1 hj3 a b
  have hN1 : 1 ≤ N := by
    have : 0 < Fintype.card n := Fintype.card_pos_iff.mpr ⟨a⟩
    rw [hN]; exact_mod_cast this
  set X := N ^ 2 * K₁ * K₂ with hXdef
  have hX1 : 1 ≤ X := by
    have : 1 ≤ N ^ 2 := one_le_pow₀ hN1
    have : 1 ≤ N ^ 2 * K₁ := one_le_mul_of_one_le_of_one_le this hK₁
    exact one_le_mul_of_one_le_of_one_le this hK₂
  have hK₂0 : 0 ≤ K₂ := by linarith
  have hb0 : ∀ q ∈ W, ∀ a b,
      ‖iteratedFDerivWithin ℝ 0 (fun q => (M q)⁻¹ a b) W q‖ ≤ K₂ := fun q hq a b => by
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs]; exact hG q hq a b
  have hb1 : ∀ q ∈ W, ∀ a b,
      ‖iteratedFDerivWithin ℝ 1 (fun q => (M q)⁻¹ a b) W q‖ ≤ X * K₂ := fun q hq a b => by
    refine (step 0 (by norm_num) (fun _ => K₂) (fun q hq k hk a b => by
      rw [Nat.le_zero.mp hk]; exact hb0 q hq a b) q hq a b).trans (le_of_eq ?_)
    simp [Finset.sum_range_succ, hXdef]; ring
  have hb2 : ∀ q ∈ W, ∀ a b,
      ‖iteratedFDerivWithin ℝ 2 (fun q => (M q)⁻¹ a b) W q‖ ≤ 3 * X ^ 2 * K₂ :=
    fun q hq a b => by
    refine (step 1 (by norm_num) (fun k => if k = 0 then K₂ else X * K₂)
      (fun q hq k hk a b => ?_) q hq a b).trans ?_
    · interval_cases k
      · simpa using hb0 q hq a b
      · simpa using hb1 q hq a b
    · have e : N ^ 2 * (∑ i ∈ Finset.range (1 + 1), ((1 : ℕ).choose i : ℝ) *
          (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) *
            (if k = 0 then K₂ else X * K₂) * (if i - k = 0 then K₂ else X * K₂)) * K₁) =
          X * K₂ + 2 * X ^ 2 * K₂ := by
        simp [Finset.sum_range_succ, hXdef]; ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_right (show X ≤ X ^ 2 by nlinarith) hK₂0]
  have hb3 : ‖iteratedFDerivWithin ℝ 3 (fun q => (M q)⁻¹ a b) W q‖ ≤
      X * K₂ + 4 * X ^ 2 * K₂ + 8 * X ^ 3 * K₂ := by
    refine (step 2 (by norm_num)
      (fun k => if k = 0 then K₂ else if k = 1 then X * K₂ else 3 * X ^ 2 * K₂)
      (fun q hq k hk a b => ?_) q hq a b).trans (le_of_eq ?_)
    · interval_cases k
      · simpa using hb0 q hq a b
      · simpa using hb1 q hq a b
      · simpa using hb2 q hq a b
    · simp [Finset.sum_range_succ, Nat.choose, hXdef]; ring
  have hgoal : 13 * N ^ 6 * K₁ ^ 3 * K₂ ^ 4 = 13 * X ^ 3 * K₂ := by rw [hXdef]; ring
  have hXX : X ≤ X ^ 2 := by nlinarith
  have hXX3 : X ^ 2 ≤ X ^ 3 := by nlinarith
  rw [← iteratedFDerivWithin_of_isOpen j hW hq, hgoal]
  interval_cases j
  · nlinarith [hb1 q hq a b, mul_le_mul_of_nonneg_right hXX hK₂0,
      mul_le_mul_of_nonneg_right hXX3 hK₂0]
  · nlinarith [hb2 q hq a b, mul_le_mul_of_nonneg_right hXX3 hK₂0]
  · nlinarith [mul_le_mul_of_nonneg_right hXX hK₂0, mul_le_mul_of_nonneg_right hXX3 hK₂0]

end Calculus

/-! ### The inverse rule of §13.2 on the range of `Π₀` -/

omit [NeZero l] in
/-- A real matrix scaled by a real number, cast to complex entries. -/
private theorem ir_map_smul (c : ℝ) (X : Matrix (Site l) (Site l) ℝ) :
    ((c : ℂ)) • X.map Complex.ofRealHom = (c • X).map Complex.ofRealHom := by
  ext a b; simp

/-- The real slice data of `offConstInv_rule` along a direction: with `M = F + Π` on the open
set where it is invertible, the inverse rule holds for the directional derivatives. -/
private theorem ir_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Matrix (Site l) (Site l) ℝ} {W : Set E} (hW : IsOpen W)
    (hF : ∀ a b, ContDiffOn ℝ 2 (fun q => F q a b) W) (hsym : ∀ q ∈ W, (F q)ᵀ = F q)
    {P : Matrix (Site l) (Site l) ℝ} (hP : P = constProj)
    (hPi : ∀ q ∈ W, F q * P = 0) (hdet : ∀ q ∈ W, (F q + P).det ≠ 0)
    {x : E} (hx : x ∈ W) (v : E) :
    (of fun a b => fderiv ℝ (fun y => (F y + P)⁻¹ a b) x v) =
        -(((F x + P)⁻¹ - P) * (of fun c d => fderiv ℝ (fun y => (F y + P) c d) x v) *
          ((F x + P)⁻¹ - P)) ∧
      (of fun a b => iteratedFDeriv ℝ 2 (fun y => (F y + P)⁻¹ a b) x (fun _ => v)) =
        2 • (((F x + P)⁻¹ - P) * (of fun c d => fderiv ℝ (fun y => (F y + P) c d) x v) *
          ((F x + P)⁻¹ - P) * (of fun c d => fderiv ℝ (fun y => (F y + P) c d) x v) *
          ((F x + P)⁻¹ - P)) -
        ((F x + P)⁻¹ - P) *
          (of fun c d => iteratedFDeriv ℝ 2 (fun y => (F y + P) c d) x (fun _ => v)) *
          ((F x + P)⁻¹ - P) := by
  have hM : ∀ a b, ContDiffOn ℝ 2 (fun y => (F y + P) a b) W :=
    fun a b => (hF a b).add contDiffOn_const
  have hMP : ∀ y ∈ W, (F y + P) * P = P :=
    fun y hy => by rw [Matrix.add_mul, hPi y hy, zero_add, hP, ir_PP]
  have hPM : ∀ y ∈ W, P * (F y + P) = P := fun y hy => by
    rw [hP] at hPi ⊢
    rw [Matrix.mul_add, ir_PX (hsym y hy) (hPi y hy), zero_add, ir_PP]
  exact ir_K_rule hW hM hdet hMP hPM hx v

/-- The inverse rule of §13.2: for a symmetric `C²` family `F` that kills constants near `p`,
with `F(p) + Π` invertible, `𝒦 = F⁻¹` on the range of `Π₀` has noise `−𝒦 d𝒩 𝒦` and
generator `−𝒦(𝓛F)𝒦 + ∑_y 𝒦 N_y 𝒦 N_y 𝒦`, `N_y` the noise of `F`. -/
theorem offConstInv_rule {γ : ℝ} (hγ : 0 ≤ γ)
    {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℝ}
    {W : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ} (hW : IsOpen W) (hp : p ∈ W)
    (hF : ∀ a b, ContDiffOn ℝ 2 (fun q => F q a b) W) (hsym : ∀ q ∈ W, (F q)ᵀ = F q)
    (hPi : ∀ q ∈ W, F q * constProj = 0) (hdet : IsUnit (F p + constProj).det) :
    let Fc : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ := fun q =>
      (F q).map fun r => (r : ℂ)
    let Kc : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ := fun q =>
      (offConstInv (F q)).map fun r => (r : ℂ)
    (∀ y, noiseM γ Kc p y = -(Kc p * noiseM γ Fc p y * Kc p)) ∧
      genM γ Kc p = -(Kc p * genM γ Fc p * Kc p) +
        ∑ y, Kc p * noiseM γ Fc p y * Kc p * noiseM γ Fc p y * Kc p := by
  intro Fc Kc
  have hM : ∀ a b, ContDiffOn ℝ 2
      (fun q => (F q + (constProj : Matrix (Site l) (Site l) ℝ)) a b) W :=
    fun a b => (hF a b).add contDiffOn_const
  set W' := W ∩ (fun q => (F q + (constProj : Matrix (Site l) (Site l) ℝ)).det) ⁻¹' {x | x ≠ 0}
    with hW'def
  have hW' : IsOpen W' :=
    (ir_det_contDiffOn hM).continuousOn.isOpen_inter_preimage hW isOpen_ne
  have hpW' : p ∈ W' := ⟨hp, hdet.ne_zero⟩
  have hW'W : W' ⊆ W := Set.inter_subset_left
  have hdet' : ∀ q ∈ W', (F q + (constProj : Matrix (Site l) (Site l) ℝ)).det ≠ 0 :=
    fun q hq => hq.2
  set ι₁ : (Site l → ℝ) → (Site l → ℝ) × ℝ := fun Z => (Z, p.2) with hι₁
  set ι₂ : ℝ → (Site l → ℝ) × ℝ := fun s => (p.1, s) with hι₂
  have hι₁c : ContDiff ℝ 2 ι₁ := contDiff_id.prodMk contDiff_const
  have hι₂c : ContDiff ℝ 2 ι₂ := contDiff_const.prodMk contDiff_id
  set W₁ := ι₁ ⁻¹' W'
  set W₂ := ι₂ ⁻¹' W'
  have hW₁ : IsOpen W₁ := hW'.preimage hι₁c.continuous
  have hW₂ : IsOpen W₂ := hW'.preimage hι₂c.continuous
  have hp₁ : p.1 ∈ W₁ := hpW'
  have hp₂ : p.2 ∈ W₂ := hpW'
  have hF₁ : ∀ a b, ContDiffOn ℝ 2 (fun Z => F (ι₁ Z) a b) W₁ := fun a b =>
    (hF a b).comp hι₁c.contDiffOn fun Z hZ => hW'W hZ
  have hF₂ : ∀ a b, ContDiffOn ℝ 2 (fun s => F (ι₂ s) a b) W₂ := fun a b =>
    (hF a b).comp hι₂c.contDiffOn fun s hs => hW'W hs
  have hsl₁ := ir_slice hW₁ hF₁ (fun Z hZ => hsym _ (hW'W hZ)) rfl
    (fun Z hZ => hPi _ (hW'W hZ)) (fun Z hZ => hdet' _ hZ) hp₁
  have hsl₂ := ir_slice hW₂ hF₂ (fun s hs => hsym _ (hW'W hs)) rfl
    (fun s hs => hPi _ (hW'W hs)) (fun s hs => hdet' _ hs) hp₂
  have hM₁ : ∀ a b, ContDiffOn ℝ 2
      (fun Z => (F (ι₁ Z) + (constProj : Matrix (Site l) (Site l) ℝ)) a b) W₁ := fun a b =>
    (hF₁ a b).add contDiffOn_const
  have hM₂ : ∀ a b, ContDiffOn ℝ 2
      (fun s => (F (ι₂ s) + (constProj : Matrix (Site l) (Site l) ℝ)) a b) W₂ := fun a b =>
    (hF₂ a b).add contDiffOn_const
  have hG₁ : ∀ a b, ContDiffAt ℝ 2
      (fun Z => (F (ι₁ Z) + (constProj : Matrix (Site l) (Site l) ℝ))⁻¹ a b) p.1 := fun a b =>
    (ir_inv_contDiffOn hM₁ (fun Z hZ => hdet' _ hZ) a b).contDiffAt (hW₁.mem_nhds hp₁)
  have hG₂ : ∀ a b, ContDiffAt ℝ 2
      (fun s => (F (ι₂ s) + (constProj : Matrix (Site l) (Site l) ℝ))⁻¹ a b) p.2 := fun a b =>
    (ir_inv_contDiffOn hM₂ (fun s hs => hdet' _ hs) a b).contDiffAt (hW₂.mem_nhds hp₂)
  have hm₁ : ∀ a b, ContDiffAt ℝ 2
      (fun Z => (F (ι₁ Z) + (constProj : Matrix (Site l) (Site l) ℝ)) a b) p.1 := fun a b =>
    (hM₁ a b).contDiffAt (hW₁.mem_nhds hp₁)
  have hm₂ : ∀ a b, ContDiffAt ℝ 2
      (fun s => (F (ι₂ s) + (constProj : Matrix (Site l) (Site l) ℝ)) a b) p.2 := fun a b =>
    (hM₂ a b).contDiffAt (hW₂.mem_nhds hp₂)
  set K := offConstInv (F p) with hK
  set φ : Matrix (Site l) (Site l) ℝ →+* Matrix (Site l) (Site l) ℂ :=
    (Complex.ofRealHom : ℝ →+* ℂ).mapMatrix with hφ
  have hφs : ∀ (c : ℝ) (X : Matrix (Site l) (Site l) ℝ), (c : ℂ) • φ X = φ (c • X) :=
    fun c X => ir_map_smul c X
  set β := remVar γ p.2 with hβ
  have hβ0 : 0 ≤ β := mul_nonneg hγ (Real.exp_pos _).le
  set D : Site l → Matrix (Site l) (Site l) ℝ := fun y => of fun c d =>
    fderiv ℝ (fun Z => (F (ι₁ Z) + (constProj : Matrix (Site l) (Site l) ℝ)) c d) p.1
      (Pi.single y 1) with hD
  set D2 : Site l → Matrix (Site l) (Site l) ℝ := fun y => of fun c d =>
    iteratedFDeriv ℝ 2 (fun Z => (F (ι₁ Z) + (constProj : Matrix (Site l) (Site l) ℝ)) c d) p.1
      (fun _ => Pi.single y 1) with hD2
  set Ds : Matrix (Site l) (Site l) ℝ := of fun c d =>
    fderiv ℝ (fun s => (F (ι₂ s) + (constProj : Matrix (Site l) (Site l) ℝ)) c d) p.2 1
    with hDs
  have hKp : Kc p = φ K := rfl
  have hNK : ∀ y, noiseM γ Kc p y = (Real.sqrt β : ℂ) • φ (-(K * D y * K)) := fun y => by
    ext a b
    have h := congrFun (congrFun (hsl₁ (Pi.single y 1)).1 a) b
    simp only [of_apply] at h
    simp only [noiseM, noiseCoef, of_apply, Matrix.smul_apply, smul_eq_mul, hφ,
      RingHom.mapMatrix_apply, Matrix.map_apply]
    congr 1
    rw [show (fun Z => Kc (Z, p.2) a b) = fun Z => (((F (ι₁ Z) +
        (constProj : Matrix (Site l) (Site l) ℝ))⁻¹ a b - constProj a b : ℝ) : ℂ) from rfl,
      ir_cast_dir ((hG₁ a b).differentiableAt (by norm_num)), h]
    rfl
  have hNF : ∀ y, noiseM γ Fc p y = (Real.sqrt β : ℂ) • φ (D y) := fun y => by
    ext a b
    simp only [noiseM, noiseCoef, of_apply, Matrix.smul_apply, smul_eq_mul, hφ,
      RingHom.mapMatrix_apply, Matrix.map_apply]
    congr 1
    rw [show (fun Z => Fc (Z, p.2) a b) = fun Z => (((F (ι₁ Z) +
        (constProj : Matrix (Site l) (Site l) ℝ)) a b - constProj a b : ℝ) : ℂ) from by
          funext Z; simp [Fc, ι₁],
      ir_cast_dir ((hm₁ a b).differentiableAt (by norm_num))]
    rfl
  refine ⟨fun y => ?_, ?_⟩
  · rw [hNK, hNF, hKp, Matrix.mul_smul, Matrix.smul_mul, ← map_mul, ← map_mul, hφs, hφs,
      ← map_neg, smul_neg]
  · have hGK : genM γ Kc p = φ (-(K * Ds * K) +
        (β / 2) • ∑ y, (2 • (K * D y * K * D y * K) - K * D2 y * K)) := by
      ext a b
      have h := congrFun (congrFun (hsl₂ 1).1 a) b
      simp only [of_apply] at h
      have h2 : ∀ y, iteratedFDeriv ℝ 2 (fun Z => Kc (Z, p.2) a b) p.1
          (fun _ => Pi.single y 1) =
          (((2 • (K * D y * K * D y * K) - K * D2 y * K) a b : ℝ) : ℂ) := fun y => by
        have h' := congrFun (congrFun (hsl₁ (Pi.single y 1)).2 a) b
        simp only [of_apply] at h'
        rw [show (fun Z => Kc (Z, p.2) a b) = fun Z => (((F (ι₁ Z) +
            (constProj : Matrix (Site l) (Site l) ℝ))⁻¹ a b - constProj a b : ℝ) : ℂ) from rfl,
          ir_cast_iter2 (hG₁ a b), h']
        rfl
      simp only [genM, gen, of_apply, h2]
      rw [← fderiv_apply_one_eq_deriv, show (fun s => Kc (p.1, s) a b) = fun s => (((F (ι₂ s) +
          (constProj : Matrix (Site l) (Site l) ℝ))⁻¹ a b - constProj a b : ℝ) : ℂ) from rfl,
        ir_cast_dir ((hG₂ a b).differentiableAt (by norm_num)), h]
      simp only [hφ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Complex.ofRealHom_eq_coe]
      push_cast
      rfl
    have hGF : genM γ Fc p = φ (Ds + (β / 2) • ∑ y, D2 y) := by
      ext a b
      have h2 : ∀ y, iteratedFDeriv ℝ 2 (fun Z => Fc (Z, p.2) a b) p.1
          (fun _ => Pi.single y 1) = ((D2 y a b : ℝ) : ℂ) := fun y => by
        rw [show (fun Z => Fc (Z, p.2) a b) = fun Z => (((F (ι₁ Z) +
            (constProj : Matrix (Site l) (Site l) ℝ)) a b - constProj a b : ℝ) : ℂ) from by
              funext Z; simp [Fc, ι₁],
          ir_cast_iter2 (hm₁ a b)]
        rfl
      simp only [genM, gen, of_apply, h2]
      rw [← fderiv_apply_one_eq_deriv, show (fun s => Fc (p.1, s) a b) = fun s => (((F (ι₂ s) +
          (constProj : Matrix (Site l) (Site l) ℝ)) a b - constProj a b : ℝ) : ℂ) from by
            funext s; simp [Fc, ι₂],
        ir_cast_dir ((hm₂ a b).differentiableAt (by norm_num))]
      simp only [hφ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Complex.ofRealHom_eq_coe]
      push_cast
      rfl
    have hsq : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ0
    have hreal : -(K * Ds * K) + (β / 2) • ∑ y, (2 • (K * D y * K * D y * K) - K * D2 y * K) =
        -(K * (Ds + (β / 2) • ∑ y, D2 y) * K) +
          ∑ y, K * (Real.sqrt β • D y) * K * (Real.sqrt β • D y) * K := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_sum, Matrix.sum_mul, smul_smul, hsq, Finset.sum_sub_distrib, smul_sub,
        Finset.smul_sum, neg_add]
      have h2 : ∀ X : Matrix (Site l) (Site l) ℝ, (β / 2) • 2 • X = β • X := fun X => by
        rw [two_smul, smul_add, ← add_smul, add_halves]
      simp only [h2]
      abel
    rw [hGK, hGF, hKp, hreal]
    simp only [hNF, hφs, map_add, map_neg, map_sum, map_mul]

/-- Entrywise perturbation of an inverse: if `|A⁻¹_ab| ≤ K`, `|E_ab| ≤ δ` and
`|ι|²Kδ ≤ 1/2`, then `A + E` is invertible with `|(A + E)⁻¹_ab| ≤ 2|ι|K`. -/
theorem matrix_inv_perturb {ι : Type*} [Fintype ι] [DecidableEq ι] {A E : Matrix ι ι ℝ}
    {K δ : ℝ} (hA : IsUnit A.det) (hK : ∀ a b, |A⁻¹ a b| ≤ K) (hE : ∀ a b, |E a b| ≤ δ)
    (hsmall : (Fintype.card ι : ℝ) ^ 2 * K * δ ≤ 1 / 2) :
    IsUnit (A + E).det ∧ ∀ a b, |(A + E)⁻¹ a b| ≤ 2 * Fintype.card ι * K := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨a0⟩⟩
  · exact ⟨by rw [Matrix.det_isEmpty]; exact isUnit_one, fun a => isEmptyElim a⟩
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK a0 a0)
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hE a0 a0)
  have hn1 : 1 ≤ n := by
    rw [hn]; exact_mod_cast Fintype.card_pos_iff.mpr ⟨a0⟩
  have key : ∀ (y c : ι → ℝ) (R : ℝ), (∀ a, |c a| ≤ R) →
      y = c - A⁻¹ *ᵥ (E *ᵥ y) → ∀ a, |y a| ≤ 2 * R := by
    intro y c R hc hy
    obtain ⟨a1, -, ha1⟩ :=
      Finset.exists_max_image Finset.univ (fun a => |y a|) ⟨a0, Finset.mem_univ _⟩
    set m := |y a1|
    have hm0 : 0 ≤ m := abs_nonneg _
    have hEy : ∀ c, |(E *ᵥ y) c| ≤ n * δ * m := by
      intro c
      calc |(E *ᵥ y) c| = |∑ d, E c d * y d| := rfl
        _ ≤ ∑ d, |E c d * y d| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d : ι, δ * m := Finset.sum_le_sum fun d _ => by
            rw [abs_mul]; exact mul_le_mul (hE c d) (ha1 d (Finset.mem_univ _)) (abs_nonneg _) hδ0
        _ = n * δ * m := by simp [Finset.sum_const, Finset.card_univ, hn]; ring
    have hbound : ∀ a, |(A⁻¹ *ᵥ (E *ᵥ y)) a| ≤ n ^ 2 * K * δ * m := by
      intro a
      calc |(A⁻¹ *ᵥ (E *ᵥ y)) a| = |∑ c, A⁻¹ a c * (E *ᵥ y) c| := rfl
        _ ≤ ∑ c, |A⁻¹ a c * (E *ᵥ y) c| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _c : ι, K * (n * δ * m) := Finset.sum_le_sum fun c _ => by
            rw [abs_mul]; exact mul_le_mul (hK a c) (hEy c) (abs_nonneg _) hK0
        _ = n ^ 2 * K * δ * m := by simp [Finset.sum_const, Finset.card_univ, hn]; ring
    have h1 : y a1 = c a1 - (A⁻¹ *ᵥ (E *ᵥ y)) a1 := by
      have := congrFun hy a1
      simpa using this
    have hm : m ≤ R + m / 2 := by
      calc m = |c a1 - (A⁻¹ *ᵥ (E *ᵥ y)) a1| := by rw [← h1]
        _ ≤ |c a1| + |(A⁻¹ *ᵥ (E *ᵥ y)) a1| := abs_sub _ _
        _ ≤ R + n ^ 2 * K * δ * m := add_le_add (hc a1) (hbound a1)
        _ ≤ R + m / 2 := by nlinarith
    intro a
    have := ha1 a (Finset.mem_univ _)
    linarith
  have hAinv : A⁻¹ * A = 1 := nonsing_inv_mul A hA
  have hdet : IsUnit (A + E).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hxe : x = 0 - A⁻¹ *ᵥ (E *ᵥ x) := by
      have h : (A⁻¹ * (A + E)) *ᵥ x = 0 := by rw [← mulVec_mulVec, hx, mulVec_zero]
      rw [Matrix.mul_add, hAinv, add_mulVec, one_mulVec] at h
      rw [zero_sub, mulVec_mulVec]
      exact eq_neg_of_add_eq_zero_left h
    apply hx0
    funext a
    have := key x 0 0 (fun _ => by simp) hxe a
    simpa using this
  refine ⟨hdet, fun a b => ?_⟩
  set M := (A + E)⁻¹ with hM
  have hM1 : (A + E) * M = 1 := mul_nonsing_inv _ hdet
  have hMeq : M = A⁻¹ - A⁻¹ * E * M := by
    have h : A⁻¹ * ((A + E) * M) = A⁻¹ := by rw [hM1, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Matrix.mul_add, hAinv, Matrix.add_mul, Matrix.one_mul] at h
    exact eq_sub_of_add_eq h
  have hcol : (fun x => M x b) = (fun x => A⁻¹ x b) - A⁻¹ *ᵥ (E *ᵥ fun x => M x b) := by
    funext x
    have := congrFun (congrFun hMeq x) b
    rw [this, Pi.sub_apply, mulVec_mulVec]
    rfl
  have h := key (fun x => M x b) (fun x => A⁻¹ x b) K (fun x => hK x b) hcol a
  calc |M a b| ≤ 2 * K := h
    _ ≤ 2 * n * K := by nlinarith

/-- Entrywise caps of `𝒦 = F⁻¹` on the range of `Π₀`: for a `C³` family `F` with
`F + Π` invertible on an open set, derivatives of the entries of `F` of order `1` to `3`
at most `K₁ ≥ 1` and entries of `(F + Π)⁻¹` at most `K₂ ≥ 1`, the entries of `𝒦` are `C³`
with derivatives of order `1` to `3` at most `CN⁶K₁³K₂⁴`, `N` the number of sites. -/
theorem offConstInv_caps : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l]
    (F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℝ) (W : Set ((Site l → ℝ) × ℝ))
    (K₁ K₂ : ℝ), IsOpen W → (∀ a b, ContDiffOn ℝ 3 (fun q => F q a b) W) →
    (∀ q ∈ W, IsUnit (F q + constProj).det) → 1 ≤ K₁ → 1 ≤ K₂ →
    (∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3, ∀ a b,
      ‖iteratedFDeriv ℝ j (fun q' => F q' a b) q‖ ≤ K₁) →
    (∀ q ∈ W, ∀ a b, |(F q + constProj : Matrix (Site l) (Site l) ℝ)⁻¹ a b| ≤ K₂) →
    ∀ a b, ContDiffOn ℝ 3 (fun q => offConstInv (F q) a b) W ∧
      ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3,
        ‖iteratedFDeriv ℝ j (fun q' => offConstInv (F q') a b) q‖ ≤
          C * (Fintype.card (Site l) : ℝ) ^ 6 * K₁ ^ 3 * K₂ ^ 4 := by
  refine ⟨13, by norm_num, ?_⟩
  intro l _ F W K₁ K₂ hW hF hdet hK₁ hK₂ hD hG a b
  have hM : ∀ a b, ContDiffOn ℝ 3
      (fun q => (F q + (constProj : Matrix (Site l) (Site l) ℝ)) a b) W := fun a b =>
    (hF a b).add contDiffOn_const
  have hdet' : ∀ q ∈ W, (F q + (constProj : Matrix (Site l) (Site l) ℝ)).det ≠ 0 :=
    fun q hq => (hdet q hq).ne_zero
  have hD' : ∀ q ∈ W, ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ a b,
      ‖iteratedFDeriv ℝ j
        (fun q' => (F q' + (constProj : Matrix (Site l) (Site l) ℝ)) a b) q‖ ≤ K₁ := by
    intro q hq j hj1 hj3 a b
    rw [show (fun q' => (F q' + (constProj : Matrix (Site l) (Site l) ℝ)) a b) =
        fun q' => F q' a b + constProj a b from rfl,
      ir_iter_add_const (k := 3) hW (hF a b) hq _ (by omega) hj3]
    exact hD q hq j (Finset.mem_Icc.mpr ⟨hj1, hj3⟩) a b
  have hent : (fun q' => offConstInv (F q') a b) = fun q' =>
      (F q' + (constProj : Matrix (Site l) (Site l) ℝ))⁻¹ a b + -(constProj a b) := by
    funext q'
    simp [offConstInv, sub_eq_add_neg]
  refine ⟨?_, fun q hq j hj => ?_⟩
  · rw [hent]
    exact (ir_inv_contDiffOn hM hdet' a b).add contDiffOn_const
  · obtain ⟨hj1, hj3⟩ := Finset.mem_Icc.mp hj
    rw [hent, ir_iter_add_const (k := 3) hW (ir_inv_contDiffOn hM hdet' a b) hq _ (by omega) hj3]
    exact ir_caps hW hM hdet' hK₁ hK₂ hD' hG q hq j hj1 hj3 a b

/-! ### Loewner order on the range of `Π₀` -/

/-- `u·(Mv) = v·(Mu)` for symmetric `M`. -/
private theorem ir_dot_symm {M : Matrix (Site l) (Site l) ℝ} (hM : Mᵀ = M) (u v : Site l → ℝ) :
    v ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ (M *ᵥ v) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]

/-- Cauchy–Schwarz for a symmetric positive semidefinite form. -/
private theorem ir_cs {A : Matrix (Site l) (Site l) ℝ} (hA : Aᵀ = A) (hA0 : LoewnerLe 0 A)
    (u v : Site l → ℝ) :
    (u ⬝ᵥ (A *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ (A *ᵥ u)) * (v ⬝ᵥ (A *ᵥ v)) := by
  set a := u ⬝ᵥ (A *ᵥ u)
  set b := u ⬝ᵥ (A *ᵥ v)
  set c := v ⬝ᵥ (A *ᵥ v)
  have hvu : v ⬝ᵥ (A *ᵥ u) = b := ir_dot_symm hA u v
  have key : ∀ s t : ℝ, 0 ≤ s ^ 2 * a + 2 * s * t * b + t ^ 2 * c := fun s t => by
    have h := hA0 (s • u + t • v)
    simp only [Matrix.zero_mulVec, dotProduct_zero, mulVec_add, mulVec_smul, dotProduct_add,
      add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, hvu] at h
    nlinarith [h]
  have ha : 0 ≤ a := by nlinarith [key 1 0]
  have hc : 0 ≤ c := by nlinarith [key 0 1]
  rcases ha.lt_or_eq with ha | ha
  · nlinarith [key b (-a)]
  rcases hc.lt_or_eq with hc | hc
  · nlinarith [key c (-b)]
  · nlinarith [key 1 (-b)]

/-- A null vector of a symmetric positive semidefinite form is in its kernel. -/
private theorem ir_null {A : Matrix (Site l) (Site l) ℝ} (hA : Aᵀ = A) (hA0 : LoewnerLe 0 A)
    (u : Site l → ℝ) (hu : u ⬝ᵥ (A *ᵥ u) = 0) : A *ᵥ u = 0 := by
  have h := ir_cs hA hA0 (A *ᵥ u) u
  rw [ir_dot_symm hA, hu, mul_zero] at h
  have h0 : (A *ᵥ u) ⬝ᵥ (A *ᵥ u) = 0 := by
    have : u ⬝ᵥ (A *ᵥ (A *ᵥ u)) = (A *ᵥ u) ⬝ᵥ (A *ᵥ u) := by
      rw [ir_dot_symm hA]
    nlinarith [sq_nonneg (u ⬝ᵥ (A *ᵥ (A *ᵥ u)))]
  exact dotProduct_self_eq_zero.mp h0

/-- Conjugation preserves the quadratic form order: `A ≼ B` gives `SᵀAS ≼ SᵀBS`. -/
theorem loewner_conj {A B : Matrix (Site l) (Site l) ℝ} (S : Matrix (Site l) (Site l) ℝ)
    (h : LoewnerLe A B) : LoewnerLe (Sᵀ * A * S) (Sᵀ * B * S) := by
  intro f
  have e : ∀ X : Matrix (Site l) (Site l) ℝ,
      f ⬝ᵥ ((Sᵀ * X * S) *ᵥ f) = (S *ᵥ f) ⬝ᵥ (X *ᵥ (S *ᵥ f)) := fun X => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [e, e]
  exact h _

/-- For symmetric `A ≽ 0` and `B` killing constants, `B` invertible on the range of `Π₀` and
`A ≼ tB` with `t ≥ 0`: `AB⁻¹A ≼ tA`. -/
theorem loewner_sandwich {A B : Matrix (Site l) (Site l) ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hA : Aᵀ = A) (hB : Bᵀ = B) (hA0 : LoewnerLe 0 A) (hAPi : A * constProj = 0)
    (hBPi : B * constProj = 0) (hBdet : IsUnit (B + constProj).det)
    (hAB : LoewnerLe A (t • B)) : LoewnerLe (A * offConstInv B * A) (t • A) := by
  intro f
  obtain ⟨-, -, -, -, hBK, -, -⟩ := ir_K hB hBPi hBdet
  have hPA := ir_PX hA hAPi
  set g := offConstInv B *ᵥ (A *ᵥ f) with hg
  have hBg : B *ᵥ g = A *ᵥ f := by
    rw [hg, mulVec_mulVec, mulVec_mulVec, hBK, offConst, Matrix.sub_mul,
      Matrix.one_mul, hPA, sub_zero]
  have hx : f ⬝ᵥ ((A * offConstInv B * A) *ᵥ f) = g ⬝ᵥ (B *ᵥ g) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hg, hBg, ir_dot_symm hA]
  have hx' : f ⬝ᵥ (A *ᵥ g) = g ⬝ᵥ (B *ᵥ g) := by
    rw [hBg, ir_dot_symm hA]
  have hcs := ir_cs hA hA0 f g
  have hAg := hAB g
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hAg
  rw [hx, smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hx'] at hcs
  have hf0 : 0 ≤ f ⬝ᵥ (A *ᵥ f) := by simpa using hA0 f
  set x := g ⬝ᵥ (B *ᵥ g)
  set a := f ⬝ᵥ (A *ᵥ f)
  have h2 : x ^ 2 ≤ a * (t * x) := hcs.trans (mul_le_mul_of_nonneg_left hAg hf0)
  rcases le_or_gt x 0 with h | h
  · nlinarith
  · nlinarith

/-- Loewner inversion on the range of `Π₀`: for symmetric `A ≼ B` killing constants, with
`A ≽ 0` invertible on the range of `Π₀`, `B⁻¹ ≼ A⁻¹` there. -/
theorem loewner_offConstInv_anti {A B : Matrix (Site l) (Site l) ℝ} (hA : Aᵀ = A)
    (hB : Bᵀ = B) (hA0 : LoewnerLe 0 A) (hAPi : A * constProj = 0)
    (hBPi : B * constProj = 0) (hAdet : IsUnit (A + constProj).det) (hAB : LoewnerLe A B) :
    LoewnerLe (offConstInv B) (offConstInv A) := by
  have hPB := ir_PX hB hBPi
  have hBdet : IsUnit (B + constProj).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hPx : constProj *ᵥ x = 0 := by
      have h := congrArg (constProj *ᵥ ·) hx
      simp only [mulVec_mulVec, Matrix.mul_add, hPB, ir_PP, zero_add, mulVec_zero] at h
      exact h
    have hBx : B *ᵥ x = 0 := by
      rw [add_mulVec, hPx, add_zero] at hx; exact hx
    have hAx0 : x ⬝ᵥ (A *ᵥ x) = 0 :=
      le_antisymm (by simpa [hBx] using hAB x) (by simpa using hA0 x)
    have hAx : A *ᵥ x = 0 := ir_null hA hA0 x hAx0
    have hAPx : (A + constProj) *ᵥ x = 0 := by rw [add_mulVec, hAx, hPx, add_zero]
    exact hAdet.ne_zero (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hx0, hAPx⟩)
  obtain ⟨-, -, -, hPKB, hBK, -, -⟩ := ir_K hB hBPi hBdet
  obtain ⟨-, -, -, hPKA, hAK, -, -⟩ := ir_K hA hAPi hAdet
  intro f
  set u := offConstInv B *ᵥ f with hu
  set v := offConstInv A *ᵥ f with hv
  have hBu : B *ᵥ u = offConst *ᵥ f := by rw [hu, mulVec_mulVec, hBK]
  have hAv : A *ᵥ v = offConst *ᵥ f := by rw [hv, mulVec_mulVec, hAK]
  have hoff : ∀ w : Site l → ℝ, w ⬝ᵥ (offConst *ᵥ f) = (offConst *ᵥ w) ⬝ᵥ f := fun w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, ir_offT]
  have hPu : offConst *ᵥ u = u := by
    rw [hu, mulVec_mulVec, offConst, Matrix.sub_mul, Matrix.one_mul, hPKB, sub_zero]
  have hPv : offConst *ᵥ v = v := by
    rw [hv, mulVec_mulVec, offConst, Matrix.sub_mul, Matrix.one_mul, hPKA, sub_zero]
  have hX1 : u ⬝ᵥ (B *ᵥ u) = f ⬝ᵥ u := by rw [hBu, hoff, hPu, dotProduct_comm]
  have hX2 : u ⬝ᵥ (A *ᵥ v) = f ⬝ᵥ u := by rw [hAv, hoff, hPu, dotProduct_comm]
  have hY : v ⬝ᵥ (A *ᵥ v) = f ⬝ᵥ v := by rw [hAv, hoff, hPv, dotProduct_comm]
  have hcs := ir_cs hA hA0 u v
  rw [hX2, hY] at hcs
  have hAuB : u ⬝ᵥ (A *ᵥ u) ≤ u ⬝ᵥ (B *ᵥ u) := hAB u
  rw [hX1] at hAuB
  have hAu0 : 0 ≤ u ⬝ᵥ (A *ᵥ u) := by simpa using hA0 u
  have hY0 : 0 ≤ f ⬝ᵥ v := by rw [← hY]; simpa using hA0 v
  change f ⬝ᵥ u ≤ f ⬝ᵥ v
  set X := f ⬝ᵥ u
  set Yv := f ⬝ᵥ v
  have h2 : X ^ 2 ≤ X * Yv := hcs.trans (mul_le_mul_of_nonneg_right hAuB hY0)
  rcases (hAu0.trans hAuB).lt_or_eq with h | h
  · nlinarith
  · rw [← h]; exact hY0

/-- `(UDU*)(UEU*) = U(DE)U*` for `U*U = 1` and diagonal `D`, `E`. -/
private theorem ir_conj_mul {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℝ)
    (hU : star U * U = 1) (d e : n → ℝ) :
    U * diagonal d * star U * (U * diagonal e * star U) =
      U * diagonal (fun i => d i * e i) * star U := by
  calc _ = U * diagonal d * (star U * U) * diagonal e * star U := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hU, Matrix.mul_one, Matrix.mul_assoc U (diagonal d), diagonal_mul_diagonal]

/-- `UDU*` is symmetric for real `U` and diagonal `D`. -/
private theorem ir_conj_T {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℝ)
    (d : n → ℝ) : (U * diagonal d * star U)ᵀ = U * diagonal d * star U := by
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
    transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

/-- A symmetric `A ≽ 0` that kills constants and is invertible on the range of `Π₀` has a
square root `S` and an inverse square root `W` on that range: `S² = A`, `W² = A⁻¹`,
`SW = Π₀`, both symmetric and killing constants. -/
theorem offConst_sqrt {A : Matrix (Site l) (Site l) ℝ} (hA : Aᵀ = A) (hA0 : LoewnerLe 0 A)
    (hAPi : A * constProj = 0) (hdet : IsUnit (A + constProj).det) :
    ∃ S W : Matrix (Site l) (Site l) ℝ, Sᵀ = S ∧ Wᵀ = W ∧ S * S = A ∧
      W * W = offConstInv A ∧ S * W = offConst ∧ S * constProj = 0 ∧ W * constProj = 0 := by
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hA
  set U : Matrix (Site l) (Site l) ℝ := (hH.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ)
    with hUdef
  set ev := hH.eigenvalues with hevdef
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hspec : A = U * diagonal ev * star U := by
    conv_lhs => rw [hH.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, hUdef, hevdef]
  have hev : ∀ i, 0 ≤ ev i := by
    intro i
    rw [hevdef, hH.eigenvalues_eq i]
    have := hA0 (⇑(hH.eigenvectorBasis i))
    simpa using this
  obtain ⟨fc, hfc⟩ : ∃ fc : (ℝ → ℝ) → Matrix (Site l) (Site l) ℝ,
      fc = fun φ => U * diagonal (fun i => φ (ev i)) * star U := ⟨_, rfl⟩
  have fc_mul : ∀ φ ψ : ℝ → ℝ, fc φ * fc ψ = fc (fun x => φ x * ψ x) := fun φ ψ => by
    rw [hfc]; exact ir_conj_mul U hU1 _ _
  have fc_congr : ∀ φ ψ : ℝ → ℝ, (∀ x, 0 ≤ x → φ x = ψ x) → fc φ = fc ψ := by
    intro φ ψ h
    have e : (fun i => φ (ev i)) = (fun i => ψ (ev i)) := funext fun i => h _ (hev i)
    rw [hfc]
    dsimp only
    rw [e]
  have fc_id : fc (fun x => x) = A := by rw [hfc, hspec]
  have fc_T : ∀ φ : ℝ → ℝ, (fc φ)ᵀ = fc φ := fun φ => by rw [hfc]; exact ir_conj_T U _
  have hPA := ir_PX hA hAPi
  have fc_P : ∀ φ : ℝ → ℝ, φ 0 = 0 → fc φ * constProj = 0 := by
    intro φ h0
    have e : fc φ = fc (fun x => φ x / x) * fc (fun x => x) := by
      rw [fc_mul]
      apply fc_congr
      intro x _
      rcases eq_or_ne x 0 with hx | hx
      · simp [hx, h0]
      · rw [div_mul_cancel₀ _ hx]
    rw [e, fc_id, Matrix.mul_assoc, hAPi, Matrix.mul_zero]
  have hcancel : ∀ X Y : Matrix (Site l) (Site l) ℝ,
      X * (A + constProj) = Y * (A + constProj) → X = Y := by
    intro X Y h
    have := congrArg (· * (A + constProj)⁻¹) h
    simpa only [Matrix.mul_nonsing_inv_cancel_right _ _ hdet] using this
  have hP0 : fc (fun x => if x = 0 then 0 else 1) = offConst := by
    apply hcancel
    rw [Matrix.mul_add, fc_P _ (by simp), add_zero, offConst, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_add, hPA, ir_PP, zero_add, add_sub_cancel_right]
    have e : fc (fun x => if x = 0 then 0 else 1) * fc (fun x => x) = fc (fun x => x) := by
      rw [fc_mul]
      apply fc_congr
      intro x _
      split_ifs with h <;> simp [h]
    rw [fc_id] at e
    exact e
  have hKA : fc (fun x => x⁻¹) = offConstInv A := by
    apply hcancel
    rw [Matrix.mul_add, fc_P _ (by simp), add_zero, offConstInv, Matrix.sub_mul,
      nonsing_inv_mul _ hdet, Matrix.mul_add, hPA, ir_PP, zero_add]
    conv_lhs => rw [← fc_id]
    rw [fc_mul, ← offConst, ← hP0]
    apply fc_congr
    intro x _
    rcases eq_or_ne x 0 with hx | hx
    · simp [hx]
    · simp [hx]
  refine ⟨fc Real.sqrt, fc (fun x => (Real.sqrt x)⁻¹), fc_T _, fc_T _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fc_mul, ← fc_id]
    exact fc_congr _ _ fun x hx => Real.mul_self_sqrt hx
  · rw [fc_mul, ← hKA]
    refine fc_congr _ _ fun x hx => ?_
    rw [← mul_inv, Real.mul_self_sqrt hx]
  · rw [fc_mul, ← hP0]
    refine fc_congr _ _ fun x hx => ?_
    rcases eq_or_ne x 0 with h | h
    · simp [h]
    · simp only [h, ↓reduceIte]
      rw [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne hx (Ne.symm h)))]
  · exact fc_P _ Real.sqrt_zero
  · exact fc_P _ (by simp)

/-! ### The reference operators `U_s` of (13.1) -/

private theorem ir_phase_add (k x y : Site l) :
    phase l k (x + y) = phase l k x * phase l k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

private theorem ir_phase_neg (k x : Site l) :
    phase l k (-x) = starRingEnd ℂ (phase l k x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, AddChar.map_neg_eq_conj, map_mul]

private theorem ir_phase_negk (k x : Site l) : phase l (-k) x = phase l k (-x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, neg_mul]

private theorem ir_phase_comm (k x : Site l) : phase l k x = phase l x k := by
  simp only [phase, mul_comm]

private theorem ir_phase_zero (x : Site l) : phase l 0 x = 1 := by
  simp [phase]

private theorem ir_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

/-- Orthogonality of the characters in the form used below. -/
private theorem ir_orth (k k' : Site l) :
    ∑ x : Site l, phase l k x * starRingEnd ℂ (phase l k' x) =
      if k = k' then (l : ℂ) ^ 2 else 0 := by
  have h : ∀ x, phase l k x * starRingEnd ℂ (phase l k' x) = phase l (k - k') x := by
    intro x
    calc phase l k x * starRingEnd ℂ (phase l k' x) = phase l k x * phase l (-k') x := by
          rw [ir_phase_negk, ir_phase_neg]
      _ = phase l x (k + -k') := by
          rw [ir_phase_comm k, ir_phase_comm (-k'), ir_phase_add]
      _ = phase l (k - k') x := by rw [← sub_eq_add_neg, ir_phase_comm]
  simp only [h, phase_sum, sub_eq_zero]

private theorem ir_WWh :
    inverse_W l * (inverse_W l)ᴴ = ((l : ℂ) ^ 2) • (1 : Matrix (Site l) (Site l) ℂ) := by
  ext k k'
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [conjTranspose_apply, inverse_W, of_apply, Complex.star_def, Complex.conj_conj]
  rw [show (∑ x, starRingEnd ℂ (phase l k x) * phase l k' x) =
      ∑ x, phase l k' x * starRingEnd ℂ (phase l k x) from
    Finset.sum_congr rfl fun x _ => mul_comm _ _, ir_orth k' k]
  by_cases h : k = k' <;> simp [h, eq_comm]

private theorem ir_ker_sub (σ : Site l → ℝ) (a b : Site l) :
    inverse_ker σ (a - b) =
      ((l : ℂ) ^ 2)⁻¹ * ∑ k, (σ k : ℂ) * (phase l k a * starRingEnd ℂ (phase l k b)) := by
  simp only [inverse_ker, sub_eq_add_neg, ir_phase_add, ir_phase_neg]

private theorem ir_ker_neg (σ : Site l → ℝ) (x : Site l) :
    inverse_ker σ (-x) = starRingEnd ℂ (inverse_ker σ x) := by
  simp only [inverse_ker, map_mul, map_sum, map_inv₀, map_pow, map_natCast, Complex.conj_ofReal,
    ir_phase_neg]

private theorem ir_ker_real (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (x : Site l) :
    ((inverse_ker σ x).re : ℂ) = inverse_ker σ x := by
  have h : starRingEnd ℂ (inverse_ker σ x) = inverse_ker σ x := by
    rw [← ir_ker_neg]
    simp only [inverse_ker]
    congr 1
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by simp [hσ, ir_phase_negk]
  exact Complex.conj_eq_iff_re.mp h

private theorem ir_circ_map (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) :
    (inverse_circ σ).map Complex.ofRealHom =
      ((l : ℂ) ^ 2)⁻¹ • ((inverse_W l)ᴴ * diagonal (fun k => (σ k : ℂ)) * inverse_W l) := by
  ext a b
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  simp only [mul_diagonal, conjTranspose_apply, inverse_W, of_apply, Complex.star_def,
    Complex.conj_conj, Complex.ofRealHom_eq_coe, inverse_circ]
  rw [ir_ker_real σ hσ, ir_ker_sub]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

omit [NeZero l] in
private theorem ir_even_mul {σ τ : Site l → ℝ} (hσ : ∀ k, σ (-k) = σ k)
    (hτ : ∀ k, τ (-k) = τ k) : ∀ k, (σ * τ) (-k) = (σ * τ) k := fun k => by
  simp [hσ, hτ]

private theorem ir_circ_mul (σ τ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k)
    (hτ : ∀ k, τ (-k) = τ k) : inverse_circ σ * inverse_circ τ = inverse_circ (σ * τ) := by
  apply Matrix.map_injective Complex.ofReal_injective
  change (inverse_circ σ * inverse_circ τ).map Complex.ofRealHom =
    (inverse_circ (σ * τ)).map Complex.ofRealHom
  rw [Matrix.map_mul, ir_circ_map σ hσ, ir_circ_map τ hτ, ir_circ_map _ (ir_even_mul hσ hτ)]
  have hL : ((l : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  rw [smul_mul_smul_comm]
  have e : (inverse_W l)ᴴ * diagonal (fun k => (σ k : ℂ)) * inverse_W l *
      ((inverse_W l)ᴴ * diagonal (fun k => (τ k : ℂ)) * inverse_W l) =
      ((l : ℂ) ^ 2) • ((inverse_W l)ᴴ * diagonal (fun k => ((σ * τ) k : ℂ)) * inverse_W l) := by
    have hd : diagonal (fun k => (σ k : ℂ)) * diagonal (fun k => (τ k : ℂ)) =
        diagonal (fun k => ((σ * τ) k : ℂ)) := by
      rw [diagonal_mul_diagonal]
      simp
    calc _ = (inverse_W l)ᴴ * diagonal (fun k => (σ k : ℂ)) * (inverse_W l * (inverse_W l)ᴴ) *
          diagonal (fun k => (τ k : ℂ)) * inverse_W l := by simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [ir_WWh, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.mul_assoc ((inverse_W l)ᴴ), hd]
  rw [e, smul_smul]
  congr 1
  field_simp

private theorem ir_circ_one : inverse_circ (fun _ : Site l => (1 : ℝ)) = 1 := by
  ext a b
  have hL : ((l : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  simp only [inverse_circ, inverse_ker, of_apply, Complex.ofReal_one, one_mul]
  rw [show (∑ k : Site l, phase l k (a - b)) = ∑ k, phase l (a - b) k from
    Finset.sum_congr rfl fun k _ => ir_phase_comm _ _, phase_sum]
  by_cases h : a = b
  · subst h
    simp [hL]
  · rw [ite_eq_right (sub_ne_zero.mpr h), one_apply_ne h]
    simp

omit [NeZero l] in
private theorem ir_Nc : ((l : ℂ) ^ 2)⁻¹ = ((((l : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
  push_cast
  rfl

private theorem ir_constProj :
    (constProj : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 1 else 0) := by
  ext a b
  simp only [constProj, inverse_circ, inverse_ker, of_apply]
  rw [Finset.sum_eq_single (0 : Site l) (fun k _ hk => by simp [hk]) (by simp), ir_card,
    ir_Nc]
  simp only [↓reduceIte, ir_phase_zero, Complex.ofReal_one, mul_one,
    Complex.ofReal_re]

private theorem ir_circ_add (σ τ : Site l → ℝ) :
    inverse_circ (σ + τ) = inverse_circ σ + inverse_circ τ := by
  ext a b
  rw [Matrix.add_apply]
  simp only [inverse_circ, inverse_ker, of_apply, Pi.add_apply, Complex.ofReal_add,
    add_mul, Finset.sum_add_distrib, mul_add, Complex.add_re]

private theorem ir_circ_smul (c : ℝ) (σ : Site l → ℝ) :
    inverse_circ (c • σ) = c • inverse_circ σ := by
  ext a b
  rw [Matrix.smul_apply, smul_eq_mul]
  simp only [inverse_circ, inverse_ker, of_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_mul]
  rw [show (∑ k, (c : ℂ) * (σ k : ℂ) * phase l k (a - b)) =
      (c : ℂ) * ∑ k, (σ k : ℂ) * phase l k (a - b) by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring]
  rw [mul_left_comm, Complex.re_ofReal_mul]

private theorem ir_circ_sub (σ τ : Site l → ℝ) :
    inverse_circ (σ - τ) = inverse_circ σ - inverse_circ τ := by
  have h := ir_circ_add (σ - τ) τ
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

private theorem ir_circ_transpose (σ : Site l → ℝ) : (inverse_circ σ)ᵀ = inverse_circ σ := by
  ext a b
  simp only [transpose_apply, inverse_circ, of_apply]
  rw [← neg_sub, ir_ker_neg, Complex.conj_re]

private theorem ir_circ_inv (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (h0 : ∀ k, σ k ≠ 0) :
    (inverse_circ σ)⁻¹ = inverse_circ (fun k => (σ k)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [ir_circ_mul σ _ hσ (fun k => by simp [hσ])]
  convert (ir_circ_one (l := l)) using 2
  funext k
  simp [h0 k]

private theorem ir_offConstInv (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (h0 : σ 0 = 0)
    (hne : ∀ k, k ≠ 0 → σ k ≠ 0) :
    offConstInv (inverse_circ σ) = inverse_circ (fun k => if k = 0 then 0 else (σ k)⁻¹) := by
  set δ : Site l → ℝ := fun k => if k = 0 then (1 : ℝ) else 0 with hδ
  have hs : ∀ k, (σ + δ) k ≠ 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [hδ, h0]
    · simp [hδ, hk, hne k hk]
  have hse : ∀ k, (σ + δ) (-k) = (σ + δ) k := fun k => by simp [hδ, hσ]
  rw [offConstInv, ir_constProj, ← hδ, ← ir_circ_add, ir_circ_inv _ hse hs, ← ir_circ_sub]
  congr 1
  funext k
  by_cases hk : k = 0
  · subst hk; simp [hδ, h0]
  · simp [hδ, hk]

private theorem ir_offConst :
    (offConst : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 0 else 1) := by
  rw [offConst, ir_constProj, ← ir_circ_one, ← ir_circ_sub]
  congr 1
  funext k
  by_cases hk : k = 0 <;> simp [hk]

private theorem ir_sum3 (F : Site l → Site l → Site l → ℂ) :
    ∑ k, ∑ a, ∑ b, F k a b = ∑ a, ∑ b, ∑ k, F k a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- The quadratic form of a circulant: `f·(Cf) = (l²)⁻¹ Σ_k σ_k |f̂_k|²`. -/
private theorem ir_quad (σ f : Site l → ℝ) :
    f ⬝ᵥ (inverse_circ σ *ᵥ f) =
      ((l : ℝ) ^ 2)⁻¹ * ∑ k, σ k * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have hS : ∑ k, (σ k : ℂ) * ((∑ a, (f a : ℂ) * phase l k a) *
      starRingEnd ℂ (∑ b, (f b : ℂ) * phase l k b)) =
      (l : ℂ) ^ 2 * ∑ a, ∑ b, (f a : ℂ) * inverse_ker σ (a - b) * f b := by
    simp only [map_sum, map_mul, Complex.conj_ofReal]
    simp only [Finset.sum_mul_sum]
    simp only [Finset.mul_sum, ir_ker_sub, Finset.sum_mul]
    rw [ir_sum3]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun k _ => ?_
    field_simp
  have hre := congrArg Complex.re hS
  simp only [Complex.mul_conj', Complex.re_sum] at hre
  have e1 : ∀ k, ((σ k : ℂ) * ((‖∑ x, (f x : ℂ) * phase l k x‖ : ℂ) ^ 2)).re =
      σ k * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := fun k => by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [e1] at hre
  have e2 : ((l : ℂ) ^ 2 * ∑ a, ∑ b, (f a : ℂ) * inverse_ker σ (a - b) * f b).re =
      (l : ℝ) ^ 2 * (f ⬝ᵥ (inverse_circ σ *ᵥ f)) := by
    rw [show ((l : ℂ) ^ 2) = (((l : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    congr 1
    simp only [Complex.re_sum, dotProduct, mulVec, inverse_circ, of_apply, Finset.mul_sum,
      Complex.re_mul_ofReal, Complex.re_ofReal_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [e2] at hre
  rw [hre]
  have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

private theorem ir_F_neg (z : ℂ) (x : Site l) : freeKernel l z 0 (-x) = freeKernel l z 0 x := by
  simp only [freeKernel, of_apply, zero_sub, neg_neg]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by simp [ir_phase_negk, dispersion_neg]

private theorem ir_F_apply (z : ℂ) (a b : Site l) :
    freeKernel l z a b = freeKernel l z 0 (a - b) := by
  rw [← ir_F_neg z (a - b)]
  simp [freeKernel]

private theorem ir_Phat_real (γ : ℝ) (z : ℂ) (k : Site l) :
    (((freePhat l γ z k).re : ℝ) : ℂ) = freePhat l γ z k := by
  apply Complex.conj_eq_iff_re.mp
  simp only [freePhat, map_sum, map_mul, Complex.conj_ofReal, ← ir_phase_neg]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun x => by simp [ir_F_neg]

private theorem ir_Phat_even (γ : ℝ) (z : ℂ) (k : Site l) :
    (freePhat l γ z (-k)).re = (freePhat l γ z k).re := by
  have h1 := ir_Phat_real γ z k
  have h2 : freePhat l γ z (-k) = starRingEnd ℂ (freePhat l γ z k) := by
    simp only [freePhat, map_sum, map_mul, Complex.conj_ofReal, ir_phase_negk, ir_phase_neg]
  rw [h2, Complex.conj_re]

private theorem ir_Phat_inv (γ : ℝ) (z : ℂ) (y : Site l) :
    ((l : ℂ) ^ 2)⁻¹ * ∑ k, freePhat l γ z k * phase l k y =
      ((γ * ‖freeKernel l z 0 y‖ ^ 2 : ℝ) : ℂ) := by
  have hL : ((l : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  simp only [freePhat, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e : ∀ x : Site l, ∑ k, ((γ * ‖freeKernel l z 0 x‖ ^ 2 : ℝ) : ℂ) * phase l k x *
      phase l k y = ((γ * ‖freeKernel l z 0 x‖ ^ 2 : ℝ) : ℂ) *
        (if x + y = 0 then (l : ℂ) ^ 2 else 0) := by
    intro x
    rw [← phase_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, ← ir_phase_add, ir_phase_comm]
  simp only [e]
  rw [Finset.sum_eq_single (-y) (fun x _ hx => by
    rw [ite_eq_right (fun h => hx (eq_neg_of_add_eq_zero_left h)), mul_zero]) (by simp)]
  rw [ite_eq_left (neg_add_cancel y), ir_F_neg]
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

private theorem ir_circ_Phat (γ : ℝ) (z : ℂ) (a b : Site l) :
    inverse_circ (fun k => (freePhat l γ z k).re) a b = γ * ‖freeKernel l z a b‖ ^ 2 := by
  simp only [inverse_circ, inverse_ker, of_apply, ir_Phat_real, ir_Phat_inv, Complex.ofReal_re]
  rw [ir_F_apply z a b]

/-- The free data: `y ≡ 1`, `c = c₀`, `K = 1/(γY)`, and `𝓛₀` is the circulant of `c₀a₀`. -/
private theorem ir_free (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
    let d0 := clData E γ m.im (0, 0) (fun _ => m)
    0 < m.im ∧ d0.β / d0.m = γ ^ 2 * m.im ^ 3 ∧ d0.m = 1 / (γ * m.im) ∧
      d0.Lap = inverse_circ (fun k => d0.β / d0.m * (1 - (freePhat l γ (E + γ * m) k).re)) := by
  intro d0
  have hY : 0 < m.im := by
    have h := hm.1
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul] at h
    exact pos_of_mul_pos_right h hγ.le
  set Y := m.im with hYdef
  set z : ℂ := E + γ * m with hz
  have hzim : z.im = γ * Y := by simp [hz, hYdef]
  have hpen : fieldPencil (respHam ((0, 0) : (Site l → ℝ) × ℝ).1) E (remVar γ (0, 0).2)
      (fun _ => m) = hopping l - z • (1 : Matrix (Site l) (Site l) ℂ) := by
    simp only [fieldPencil, respHam, remVar, Real.exp_neg, Real.exp_zero, inv_one, mul_one]
    ext a b
    by_cases h : a = b
    · subst h; simp [hz]; ring
    · simp [h, hz]
  have hinv : (fieldPencil (respHam ((0, 0) : (Site l → ℝ) × ℝ).1) E (remVar γ (0, 0).2)
      (fun _ => m))⁻¹ = freeKernel l z := by
    rw [hpen]
    exact Matrix.inv_eq_right_inv (hopping_sub_smul_mul_freeKernel z (by rw [hzim]; positivity))
  have hβ : d0.β = Y ^ 2 * γ := by
    simp only [d0, clData, remVar, Real.exp_zero, neg_zero, mul_one]
    rfl
  have hdm : d0.m = 1 / (γ * Y) := rfl
  have hcm : d0.β / d0.m = γ ^ 2 * Y ^ 3 := by
    rw [hβ, hdm]; field_simp
  have hy : ∀ x, d0.y x = 1 := fun x => by
    simp only [d0, clData, RespData.y]
    rw [Complex.div_ofReal_im, ← hYdef, div_self hY.ne']
  have hG : ∀ a b, d0.G a b = ((Y⁻¹ : ℝ) : ℂ) * freeKernel l z a b := fun a b => by
    simp only [d0, clData]
    rw [hinv]
    rfl
  refine ⟨hY, hcm, hdm, ?_⟩
  have hsplit : (fun k => d0.β / d0.m * (1 - (freePhat l γ z k).re)) =
      (d0.β / d0.m) • ((fun _ => (1 : ℝ)) - fun k => (freePhat l γ z k).re) := by
    funext k; simp
  rw [hsplit, ir_circ_smul, ir_circ_sub, ir_circ_one]
  ext a b
  rw [Matrix.smul_apply, Matrix.sub_apply, ir_circ_Phat, RespData.Lap, Matrix.sub_apply,
    of_apply, smul_eq_mul]
  have hT : d0.T0 a b = γ ^ 2 * Y ^ 3 * (γ * ‖freeKernel l z a b‖ ^ 2) := by
    simp only [RespData.T0, RespData.C, of_apply, hy, Real.sqrt_one, Complex.ofReal_one,
      mul_one, hG, hβ, hdm]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    field_simp
  have hmass : ∀ x, d0.mass x = γ ^ 2 * Y ^ 3 := fun x => by
    simp only [RespData.mass, RespData.h, hy, one_pow, mul_one]
    exact hcm
  rw [hT, hcm]
  by_cases h : a = b
  · subst h; simp [hmass]; ring
  · simp [h]

/-- `U_s` and `𝓛̄_s` of (13.1) when `𝓛₀` is the circulant of `c₀A`, `A₀ = 0`, `A > 0` off zero. -/
private theorem ir_ref (A : Site l → ℝ) (hA : ∀ k, A (-k) = A k) (hA0 : A 0 = 0)
    (hpos : ∀ k, k ≠ 0 → 0 < A k) (c₀ : ℝ) (hc₀ : 0 < c₀) (s : ℝ) (hs : 0 ≤ s) :
    refU (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1)) ∧
    refL (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else ((c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1))⁻¹) := by
  have hes : 0 ≤ Real.exp s - 1 := by linarith [Real.one_le_exp hs]
  have hU : refU (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1)) := by
    rw [refU, ir_offConstInv _ (fun k => by simp [hA]) (by simp [hA0])
      (fun k hk => (mul_pos hc₀ (hpos k hk)).ne'), ir_offConst, ← ir_circ_smul,
      ← ir_circ_add]
    congr 1
    funext k
    by_cases hk : k = 0 <;> simp [hk]
  refine ⟨hU, ?_⟩
  rw [refL, hU, ir_offConstInv _ (fun k => by simp [hA]) (by simp)]
  · congr 1
    funext k
    by_cases hk : k = 0 <;> simp [hk]
  · intro k hk
    simp only [hk, ↓reduceIte]
    have := mul_pos hc₀ (hpos k hk)
    positivity

private theorem ir_cd_eq (j : ZMod l) :
    j = ((cyclicDist j 0 : ℕ) : ZMod l) ∨ j = -((cyclicDist j 0 : ℕ) : ZMod l) := by
  unfold cyclicDist
  rcases le_total (j - 0).val (0 - j).val with h | h
  · left
    rw [min_eq_left h, sub_zero, ZMod.natCast_zmod_val]
  · right
    rw [min_eq_right h, zero_sub, ZMod.natCast_zmod_val, neg_neg]

private theorem ir_cd_zero (j : ZMod l) (h : cyclicDist j 0 = 0) : j = 0 := by
  rcases ir_cd_eq j with e | e <;> rw [e, h] <;> simp

private theorem ir_freqNorm_pos (k : Site l) (hk : k ≠ 0) : 0 < freqNorm l k := by
  unfold freqNorm
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  set a : ℝ := (cyclicDist k.1 0 : ℝ) with ha
  set b : ℝ := (cyclicDist k.2 0 : ℝ) with hb
  have hq : 0 < a ^ 2 + b ^ 2 := by
    by_contra hc
    push Not at hc
    have h1 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have h2 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact hk (Prod.ext (ir_cd_zero _ (Nat.cast_eq_zero.mp h1))
      (ir_cd_zero _ (Nat.cast_eq_zero.mp h2)))
  have := Real.pi_pos
  have := Real.sqrt_pos.mpr hq
  positivity

/-- The Ward identity at the root: `P̂₀(0) = γΣ_x|F_0x|² = 1`. -/
private theorem ir_Phat_zero (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
    (freePhat l γ (E + γ * m) 0).re = 1 := by
  have hz : 0 < ((E : ℂ) + γ * m).im := hm.1
  have hW := freeKernel_ward (L := l) ((E : ℂ) + γ * m) 0
  rw [freeKernel_diag, ← hm.2] at hW
  have hzim : ((E : ℂ) + γ * m).im = γ * m.im := by simp
  have hsym : ∀ x : Site l, freeKernel l ((E : ℂ) + γ * m) x 0 =
      freeKernel l ((E : ℂ) + γ * m) 0 x := fun x => by
    rw [ir_F_apply, sub_zero]
  simp only [hsym] at hW
  simp only [freePhat, ir_phase_zero, mul_one, Complex.re_sum, Complex.ofReal_re]
  rw [← Finset.mul_sum]
  rw [hzim] at hW hz
  have hY : 0 < m.im := pos_of_mul_pos_right hz hγ.le
  field_simp
  nlinarith [hW]

/-- Circulant forms are monotone in the symbol. -/
private theorem ir_quad_mono (σ τ : Site l → ℝ) (h : ∀ k, σ k ≤ τ k) (f : Site l → ℝ) :
    f ⬝ᵥ (inverse_circ σ *ᵥ f) ≤ f ⬝ᵥ (inverse_circ τ *ᵥ f) := by
  rw [ir_quad, ir_quad]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
  exact mul_le_mul_of_nonneg_right (h k) (sq_nonneg _)

/-- A circulant with nonnegative symbol is positive semidefinite. -/
private theorem ir_quad_nonneg (σ : Site l → ℝ) (h : ∀ k, 0 ≤ σ k) (f : Site l → ℝ) :
    0 ≤ f ⬝ᵥ (inverse_circ σ *ᵥ f) := by
  rw [ir_quad]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => mul_nonneg (h k) (sq_nonneg _))

/-- The symbol `a₀ = 1 − Re P̂₀` of the free data under the free gap data: even, zero at `0`,
positive off `0` and at most `2`. -/
private theorem ir_symbol (𝔪 : ℝ) (h𝔪 : 0 < 𝔪) (E : ℝ) (m : ℂ) (cg Cg : ℝ)
    (hcg : 0 < cg) (hm : FreeRoot l E (1 / 𝔪) m) (hgap : FreeGapHyp l 𝔪 E m cg Cg) :
    let A : Site l → ℝ := fun k => 1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re
    (∀ k, A (-k) = A k) ∧ A 0 = 0 ∧ (∀ k, k ≠ 0 → 0 < A k) ∧ (∀ k, A k ≤ 2) := by
  intro A
  have hγ : (0 : ℝ) < 1 / 𝔪 := one_div_pos.mpr h𝔪
  have hY : 0 < m.im := (ir_free E (1 / 𝔪) hγ m hm).1
  refine ⟨fun k => by simp only [A, ir_Phat_even], by simp only [A, ir_Phat_zero E _ hγ m hm,
    sub_self], fun k hk => ?_, fun k => ?_⟩
  · obtain ⟨-, -, -, h4, h5⟩ := hgap k
    have hzim : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im = 1 / 𝔪 * m.im := by simp
    have hv : 0 < freqNorm l k / ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im := by
      rw [hzim]; exact div_pos (ir_freqNorm_pos k hk) (mul_pos hγ hY)
    by_cases hle : freqNorm l k / ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im ≤ 𝔪 ^ (0.0001 : ℝ)
    · have h := h4 hle
      have hlog : 0 < Real.log (1 + (freqNorm l k / ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im) ^ 2) :=
        Real.log_pos (by nlinarith [sq_pos_of_pos hv])
      exact lt_of_lt_of_le (div_pos (mul_pos hcg hlog) hY) h
    · exact lt_of_lt_of_le hcg (h5 (lt_of_not_ge hle))
  · obtain ⟨-, h2, -, -, -⟩ := hgap k
    simp only [A]
    linarith

/-- At the free root with the free gap data, `U_r` of (13.1) is the circulant with symbol
`0` at `0` and `(c₀a₀)⁻¹ + c₀⁻¹(e^r − 1)` elsewhere, `c₀ > 0`. -/
private theorem ir_refU_circ (𝔪 : ℝ) (h𝔪 : 0 < 𝔪) (E : ℝ) (m : ℂ) (cg Cg : ℝ)
    (hcg : 0 < cg) (hm : FreeRoot l E (1 / 𝔪) m) (hgap : FreeGapHyp l 𝔪 E m cg Cg) :
    let d0 := clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)
    let A : Site l → ℝ := fun k => 1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re
    0 < d0.β / d0.m ∧ ∀ r : ℝ, 0 ≤ r → refU d0.Lap (d0.β / d0.m) r =
      inverse_circ (fun k => if k = 0 then 0 else
        (d0.β / d0.m * A k)⁻¹ + (d0.β / d0.m)⁻¹ * (Real.exp r - 1)) := by
  intro d0 A
  have hγ : (0 : ℝ) < 1 / 𝔪 := one_div_pos.mpr h𝔪
  obtain ⟨hY, hc, -, hLap⟩ := ir_free E (1 / 𝔪) hγ m hm
  obtain ⟨hAe, hA0, hApos, -⟩ := ir_symbol 𝔪 h𝔪 E m cg Cg hcg hm hgap
  have hc0 : 0 < d0.β / d0.m := by
    change 0 < (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β /
      (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)).m
    rw [hc]; positivity
  refine ⟨hc0, fun r hr => ?_⟩
  have hL : d0.Lap = inverse_circ (fun k => d0.β / d0.m * A k) := hLap
  rw [hL]
  exact (ir_ref A hAe hA0 hApos _ hc0 r hr).1

/-- At the free root with the free gap data, `U_r` of (13.1) is symmetric,
`U_r ≽ 0`, kills constants and is invertible on the range of `Π₀`, for `r ≥ 0`. -/
theorem refU_facts (𝔪 : ℝ) (h𝔪 : 0 < 𝔪) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (cg Cg : ℝ)
    (hcg : 0 < cg) (hm : FreeRoot l E (1 / 𝔪) m) (hgap : FreeGapHyp l 𝔪 E m cg Cg) (r : ℝ)
    (hr : 0 ≤ r) :
    let d0 := clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)
    let U := refU d0.Lap (d0.β / d0.m) r
    Uᵀ = U ∧ LoewnerLe 0 U ∧ U * constProj = 0 ∧ IsUnit (U + constProj).det := by
  intro d0 U
  obtain ⟨hAe, -, hApos, -⟩ := ir_symbol 𝔪 h𝔪 E m cg Cg hcg hm hgap
  obtain ⟨hc0, hU⟩ := ir_refU_circ 𝔪 h𝔪 E m cg Cg hcg hm hgap
  set c₀ := d0.β / d0.m
  set A : Site l → ℝ := fun k => 1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re
  set u : Site l → ℝ := fun k => if k = 0 then 0 else (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp r - 1)
    with hu
  have hUu : U = inverse_circ u := hU r hr
  have hes : 0 ≤ Real.exp r - 1 := by linarith [Real.one_le_exp hr]
  have hue : ∀ k, u (-k) = u k := fun k => by
    simp only [hu, neg_eq_zero, hAe]
  have hu0 : ∀ k, 0 ≤ u k := fun k => by
    simp only [hu]
    split_ifs with hk
    · exact le_refl _
    · have := hApos k hk
      positivity
  set δ : Site l → ℝ := fun k => if k = 0 then 1 else 0 with hδ
  have hδe : ∀ k, δ (-k) = δ k := fun k => by simp only [hδ, neg_eq_zero]
  have hP : (constProj : Matrix (Site l) (Site l) ℝ) = inverse_circ δ := ir_constProj
  have hzero : inverse_circ (0 : Site l → ℝ) = 0 := by
    have h := ir_circ_smul (l := l) 0 (fun _ => (1 : ℝ))
    simpa using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hUu]; exact ir_circ_transpose u
  · intro f
    rw [hUu, Matrix.zero_mulVec, dotProduct_zero]
    exact ir_quad_nonneg u hu0 f
  · rw [hUu, hP, ir_circ_mul u δ hue hδe]
    convert hzero using 2
    funext k
    simp only [hu, hδ, Pi.mul_apply]
    split_ifs <;> simp
  · have hne : ∀ k, (u + δ) k ≠ 0 := fun k => by
      simp only [hu, hδ, Pi.add_apply]
      split_ifs with hk
      · norm_num
      · have := hApos k hk
        positivity
    have hsym : ∀ k, (u + δ) (-k) = (u + δ) k := fun k => by simp [hue, hδe]
    rw [hUu, hP, ← ir_circ_add]
    refine Matrix.isUnit_det_of_right_inverse (B := inverse_circ (fun k => ((u + δ) k)⁻¹)) ?_
    rw [ir_circ_mul _ _ hsym (fun k => by simp [hsym]), ← ir_circ_one (l := l)]
    congr 1
    funext k
    simp only [Pi.mul_apply]
    exact mul_inv_cancel₀ (hne k)

/-- `U_s ≼ U_r ≼ C'U_s` for `0 ≤ s ≤ r ≤ s + 1`, with `C' = 1 + 4(e − 1)` (§13.2, from
(13.1) and `a₀ ≤ 2`). -/
theorem refU_comparable (𝔪 : ℝ) (h𝔪 : 0 < 𝔪) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ)
    (cg Cg : ℝ) (hcg : 0 < cg) (hm : FreeRoot l E (1 / 𝔪) m)
    (hgap : FreeGapHyp l 𝔪 E m cg Cg) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hr : r ≤ s + 1) :
    let d0 := clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    LoewnerLe (refU d0.Lap c₀ s) (refU d0.Lap c₀ r) ∧
      LoewnerLe (refU d0.Lap c₀ r) ((1 + 4 * (Real.exp 1 - 1)) • refU d0.Lap c₀ s) := by
  intro d0 c₀
  obtain ⟨-, -, hApos, hA2⟩ := ir_symbol 𝔪 h𝔪 E m cg Cg hcg hm hgap
  obtain ⟨hc0, hU⟩ := ir_refU_circ 𝔪 h𝔪 E m cg Cg hcg hm hgap
  have hr0 : 0 ≤ r := hs.trans hsr
  rw [hU s hs, hU r hr0]
  set A : Site l → ℝ := fun k => 1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re
  have hx1 : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hxy : Real.exp s ≤ Real.exp r := Real.exp_le_exp.mpr hsr
  have hye : Real.exp r ≤ Real.exp 1 * Real.exp s := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  refine ⟨fun f => ir_quad_mono _ _ (fun k => ?_) f, fun f => ?_⟩
  · split_ifs
    · exact le_refl _
    · have := inv_nonneg.mpr hc0.le
      nlinarith
  · rw [← ir_circ_smul]
    refine ir_quad_mono _ _ (fun k => ?_) f
    simp only [Pi.smul_apply, smul_eq_mul]
    split_ifs with hk
    · simp
    · set a := A k
      have ha : 0 < a := hApos k hk
      have ha2 : a ≤ 2 := hA2 k
      set x := Real.exp s
      set y := Real.exp r
      set e := Real.exp 1
      have key : 1 + a * (y - 1) ≤ (1 + 4 * (e - 1)) * (1 + a * (x - 1)) := by
        have h1 : a * (y - x) ≤ a * ((e - 1) * x) :=
          mul_le_mul_of_nonneg_left (by nlinarith) ha.le
        have h2 : 0 ≤ (e - 1) * (4 - 4 * a + 3 * a * x) :=
          mul_nonneg (by linarith) (by nlinarith)
        nlinarith
      have e1 : (c₀ * a)⁻¹ + c₀⁻¹ * (y - 1) = (1 + a * (y - 1)) / (c₀ * a) := by
        field_simp
      have e2 : (1 + 4 * (e - 1)) * ((c₀ * a)⁻¹ + c₀⁻¹ * (x - 1)) =
          (1 + 4 * (e - 1)) * (1 + a * (x - 1)) / (c₀ * a) := by
        field_simp
      rw [e1, e2]
      exact div_le_div_of_nonneg_right key (by positivity)

end Anderson2D.Evol
