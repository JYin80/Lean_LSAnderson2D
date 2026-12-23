module

public import Anderson2D.PathWarm.TrSets
public import Anderson2D.PathWarm.TwCaps
public import Anderson2D.PathWarm.Free
public import Anderson2D.PathWarm.TsNode
public import Anderson2D.PathWarm.TsCells
public import Anderson2D.Stage.Tests
public import Anderson2D.Stage.Scalar
public import Anderson2D.Stage.ScalarNode
public import Anderson2D.Stage.StepBundle
public import Anderson2D.Stage.CellsJoin
public import Anderson2D.Return.JumpRest
public import Anderson2D.Return.CommonJumpRank
public import Anderson2D.Evol.ComparisonStep
public import Anderson2D.Evol.Passive

/-!
# The generator of the set kernel

(21.7) [tr:insert], (21.8) [tr:drift] and the noise brackets of §21.2 at one state of the base flow.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-! ### Linear rules for the noise and the generator -/

section Calculus

open Filter Topology

/-- A `C²` function of the state is `C²` in `Z` at fixed `s`. -/
private theorem tg_sZ {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- A `C²` function of the state is differentiable in `s` at fixed `Z`. -/
private theorem tg_sS {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : DifferentiableAt ℝ (fun s => F (p.1, s)) p.2 :=
  (hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)

omit [NeZero l] in
/-- The noise of a constant vanishes. -/
private theorem tg_nz_const (γ : ℝ) (c : ℂ) (p : (Site l → ℝ) × ℝ) (j : Site l) :
    noiseCoef γ (fun _ => c) p j = 0 := by
  simp [noiseCoef]

/-- The generator of a constant vanishes. -/
private theorem tg_gen_const (γ : ℝ) (c : ℂ) (p : (Site l → ℝ) × ℝ) :
    gen γ (fun _ => c) p = 0 := by
  simp [gen, iteratedFDeriv_const_of_ne two_ne_zero]

/-- The noise is additive. -/
private theorem tg_nz_add (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) (j : Site l) :
    noiseCoef γ (fun p' => F p' + G p') p j = noiseCoef γ F p j + noiseCoef γ G p j := by
  simp only [noiseCoef]
  rw [fderiv_fun_add ((tg_sZ hF).differentiableAt (by norm_num))
    ((tg_sZ hG).differentiableAt (by norm_num))]
  simp [mul_add]

/-- The generator is additive. -/
private theorem tg_gen_add (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) :
    gen γ (fun p' => F p' + G p') p = gen γ F p + gen γ G p := by
  simp only [gen]
  rw [deriv_fun_add (tg_sS hF) (tg_sS hG),
    show (fun Z => F (Z, p.2) + G (Z, p.2)) = (fun Z => F (Z, p.2)) + (fun Z => G (Z, p.2))
      from rfl, iteratedFDeriv_add_apply (tg_sZ hF) (tg_sZ hG)]
  simp only [add_apply, Finset.sum_add_distrib]
  ring

/-- The noise of a finite sum. -/
private theorem tg_nz_sum (γ : ℝ) {ι : Type*} (s : Finset ι) {F : ι → (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ∀ i, ContDiffAt ℝ 2 (F i) p) (j : Site l) :
    noiseCoef γ (fun p' => ∑ i ∈ s, F i p') p j = ∑ i ∈ s, noiseCoef γ (F i) p j := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tg_nz_const γ 0 p j
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [tg_nz_add γ (hF i) (ContDiffAt.sum fun k _ => hF k) j, ih]

/-- The generator of a finite sum. -/
private theorem tg_gen_sum (γ : ℝ) {ι : Type*} (s : Finset ι) {F : ι → (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ∀ i, ContDiffAt ℝ 2 (F i) p) :
    gen γ (fun p' => ∑ i ∈ s, F i p') p = ∑ i ∈ s, gen γ (F i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tg_gen_const γ 0 p
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [tg_gen_add γ (hF i) (ContDiffAt.sum fun k _ => hF k), ih]

/-- The noise of a constant multiple. -/
private theorem tg_nz_cmul {γ : ℝ} (hγ : 0 < γ) (c : ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) (j : Site l) :
    noiseCoef γ (fun p' => c * F p') p j = c * noiseCoef γ F p j := by
  rw [(gen_prod_rule hγ (contDiffAt_const (c := c)) hF).1 j, tg_nz_const]
  ring

/-- The generator of a constant multiple. -/
private theorem tg_gen_cmul {γ : ℝ} (hγ : 0 < γ) (c : ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    gen γ (fun p' => c * F p') p = c * gen γ F p := by
  rw [(gen_prod_rule hγ (contDiffAt_const (c := c)) hF).2, tg_gen_const]
  simp [tg_nz_const]

/-- A coordinate of the potential is smooth. -/
private theorem tg_coord_smooth (x : Site l) (p : (Site l → ℝ) × ℝ) :
    ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((p'.1 x : ℝ) : ℂ)) p := by
  have h0 : ContDiff ℝ 2 (fun p' : (Site l → ℝ) × ℝ => p'.1 x) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp h0).contDiffAt

/-- The noise and generator of a coordinate of the potential. -/
private theorem tg_coord (γ : ℝ) (x : Site l) (p : (Site l → ℝ) × ℝ) :
    (∀ j, noiseCoef γ (fun p' => ((p'.1 x : ℝ) : ℂ)) p j =
      if x = j then (Real.sqrt (remVar γ p.2) : ℂ) else 0) ∧
    gen γ (fun p' => ((p'.1 x : ℝ) : ℂ)) p = 0 := by
  set L : (Site l → ℝ) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site l => ℝ) x) with hL
  have hLf : (fun Z : Site l → ℝ => ((Z x : ℝ) : ℂ)) = L := by
    funext Z
    simp [hL]
  have hd : fderiv ℝ (fun Z : Site l → ℝ => ((Z x : ℝ) : ℂ)) = fun _ => L := by
    funext Z
    rw [hLf]
    exact L.fderiv
  refine ⟨fun j => ?_, ?_⟩
  · simp only [noiseCoef, hd]
    by_cases h : x = j
    · subst h
      simp [hL]
    · simp [hL, h]
  · simp only [gen, deriv_const, iteratedFDeriv_two_apply, hd]
    simp

/-- The inverse rule: the noise and generator of `F = (A + diag D)⁻¹` for a diagonal function `D`
of the state. -/
private theorem tg_inv {γ : ℝ} (hγ : 0 < γ) (A : Matrix (Site l) (Site l) ℂ)
    {D : (Site l → ℝ) × ℝ → Site l → ℂ} {p : (Site l → ℝ) × ℝ}
    (hD : ∀ x, ContDiffAt ℝ 2 (fun p' => D p' x) p) (hdet : IsUnit (A + diagonal (D p)).det) :
    (∀ a b, ContDiffAt ℝ 2 (fun p' => (A + diagonal (D p'))⁻¹ a b) p) ∧
    (∀ j, noiseM γ (fun p' => (A + diagonal (D p'))⁻¹) p j =
      -((A + diagonal (D p))⁻¹ * diagonal (fun x => noiseCoef γ (fun p' => D p' x) p j) *
        (A + diagonal (D p))⁻¹)) ∧
    genM γ (fun p' => (A + diagonal (D p'))⁻¹) p =
      (A + diagonal (D p))⁻¹ * (-diagonal (fun x => gen γ (fun p' => D p' x) p) +
        ∑ j, diagonal (fun x => noiseCoef γ (fun p' => D p' x) p j) * (A + diagonal (D p))⁻¹ *
          diagonal (fun x => noiseCoef γ (fun p' => D p' x) p j)) * (A + diagonal (D p))⁻¹ := by
  have hs : ∀ a b, ContDiffAt ℝ 2 (fun p' => (A + diagonal (D p'))⁻¹ a b) p := fun a b => by
    let _ : NormedRing (Matrix (Site l) (Site l) ℂ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℝ (Matrix (Site l) (Site l) ℂ) := Matrix.linftyOpNormedAlgebra
    set T : (Site l → ℂ) →L[ℝ] Matrix (Site l) (Site l) ℂ :=
      LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Site l) ℝ ℂ)
    have hK : ContDiffAt ℝ 2 (fun p' => A + T (D p')) p :=
      contDiffAt_const.add (T.contDiff.contDiffAt.comp p (contDiffAt_pi' hD))
    have hU : IsUnit (A + T (D p)) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
    have hinv : ContDiffAt ℝ 2 Ring.inverse (A + T (D p)) := by
      have := contDiffAt_ringInverse ℝ (n := 2) hU.unit
      rwa [hU.unit_spec] at this
    have hc :=
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)).contDiff.contDiffAt.comp
        p (hinv.comp p hK)
    have hfun : (fun p' => (A + diagonal (D p'))⁻¹ a b) =
        (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)) ∘
          (Ring.inverse ∘ fun p' => A + T (D p')) := by
      funext p'
      simp [T, nonsing_inv_eq_ringInverse]
    rw [hfun]
    exact hc
  set F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ := fun p' => (A + diagonal (D p'))⁻¹ with hF
  set M := A + diagonal (D p) with hM
  -- `(A + diag D)F = 1` near `p`
  have hev : ∀ᶠ p' in 𝓝 p, IsUnit (A + diagonal (D p')).det := by
    have hc : ContinuousAt (fun p' => (A + diagonal (D p')).det) p := by
      have h1 : ContinuousAt (fun p' => A + diagonal (D p')) p := by
        have h2 : ContinuousAt D p := continuousAt_pi.2 fun x => (hD x).continuousAt
        exact continuousAt_const.add
          ((Continuous.matrix_diagonal continuous_id).continuousAt.comp h2)
      exact (Continuous.matrix_det continuous_id).continuousAt.comp h1
    exact (hc.eventually_ne hdet.ne_zero).mono fun p' h => Ne.isUnit h
  have hone : ∀ a b, (fun p' => (∑ k, A a k * F p' k b) + D p' a * F p' a b) =ᶠ[𝓝 p]
      fun _ => (1 : Matrix (Site l) (Site l) ℂ) a b := fun a b => hev.mono fun p' h => by
    have h1 := congrFun (congrFun (mul_nonsing_inv _ h) a) b
    rw [Matrix.add_mul, Matrix.add_apply, diagonal_mul, Matrix.mul_apply] at h1
    exact h1
  have hsum : ∀ a b, ContDiffAt ℝ 2 (fun p' => ∑ k, A a k * F p' k b) p := fun a b =>
    ContDiffAt.sum fun k _ => contDiffAt_const.mul (hs k b)
  have hMl : F p * M = 1 := nonsing_inv_mul _ hdet
  have hn : ∀ j, noiseM γ F p j =
      -(F p * diagonal (fun x => noiseCoef γ (fun p' => D p' x) p j) * F p) := fun j => by
    have h1 : M * noiseM γ F p j =
        -(diagonal (fun x => noiseCoef γ (fun p' => D p' x) p j) * F p) := by
      ext a b
      have h2 := loc_nz_congr γ (hone a b) j
      rw [tg_nz_const, tg_nz_add γ (hsum a b) ((hD a).mul (hs a b)),
        tg_nz_sum γ _ (fun k => contDiffAt_const.mul (hs k b)),
        (gen_prod_rule hγ (hD a) (hs a b)).1 j] at h2
      simp only [fun k => tg_nz_cmul hγ (A a k) (hs k b) j] at h2
      rw [hM, Matrix.add_mul, Matrix.add_apply, diagonal_mul, Matrix.mul_apply, Matrix.neg_apply,
        diagonal_mul]
      simp only [noiseM, of_apply]
      linear_combination h2
    calc noiseM γ F p j = F p * M * noiseM γ F p j := by rw [hMl, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, h1, Matrix.mul_neg, Matrix.mul_assoc]
  refine ⟨hs, hn, ?_⟩
  have h1 : M * genM γ F p = -(diagonal (fun x => gen γ (fun p' => D p' x) p) * F p) -
      ∑ j, diagonal (fun x => noiseCoef γ (fun p' => D p' x) p j) * noiseM γ F p j := by
    ext a b
    have h2 := loc_gen_congr γ (hone a b)
    rw [tg_gen_const, tg_gen_add γ (hsum a b) ((hD a).mul (hs a b)),
      tg_gen_sum γ _ (fun k => contDiffAt_const.mul (hs k b)),
      (gen_prod_rule hγ (hD a) (hs a b)).2] at h2
    simp only [fun k => tg_gen_cmul hγ (A a k) (hs k b)] at h2
    rw [hM, Matrix.add_mul, Matrix.add_apply, diagonal_mul, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.neg_apply, diagonal_mul, Matrix.sum_apply]
    simp only [diagonal_mul]
    simp only [noiseM, genM, of_apply]
    linear_combination h2
  calc genM γ F p = F p * M * genM γ F p := by rw [hMl, Matrix.one_mul]
    _ = _ := by
      rw [Matrix.mul_assoc, h1]
      simp only [hn, Matrix.mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add, Matrix.mul_add,
        Matrix.add_mul, Matrix.neg_mul, Finset.sum_mul, Finset.mul_sum, Matrix.mul_assoc]
      rfl

end Calculus

/-! ### The noise and drift of `𝒦_ω` at a state -/

section State

open Filter Topology

/-- `U = u + i(ω − 1) Im u` of §21.2, in the noise direction `j`. -/
def trGen_U (d : RespData l) (w : ℝ) (j x : Site l) : ℂ :=
  d.u j x + Complex.I * ((w - 1 : ℝ) : ℂ) * (((d.u j x).im : ℝ) : ℂ)

/-- `V_ω` of (21.7) [tr:insert]: `[v + i(ω − 1) Im v − ν/y] + E_s[Z − U]C_ω[Z − U]`. -/
def trGen_V (d : RespData l) (w : ℝ) : Matrix (Site l) (Site l) ℂ :=
  diagonal (fun x => d.v x + Complex.I * ((w - 1 : ℝ) : ℂ) * (((d.v x).im : ℝ) : ℂ) -
      d.ν x / ((d.y x : ℝ) : ℂ)) +
    ∑ j, diagonal (fun x => d.Zdir j x - trGen_U d w j x) * passiveC d.C w *
      diagonal (fun x => d.Zdir j x - trGen_U d w j x)

/-- The noise `−A_Z + A_U = −C_ω[Z − U]C_ω` of the passive resolvent of §21.2. -/
def trGen_N (d : RespData l) (w : ℝ) (j : Site l) : Matrix (Site l) (Site l) ℂ :=
  -(passiveC d.C w * diagonal (fun x => d.Zdir j x - trGen_U d w j x) * passiveC d.C w)

/-- `R G R` with `R = diag √(βy)` is `C`. -/
private theorem tg_RGR (d : RespData l) (hβ : 0 < d.β) (x z : Site l) :
    d.C x z = ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) * d.G x z *
      ((Real.sqrt (d.β * d.y z) : ℝ) : ℂ) := by
  have hs : ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) = ((d.β : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  rw [Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
  simp only [RespData.C, of_apply]
  push_cast
  rw [← hs]
  ring

/-- `C_ω = R(G⁻¹ − iv[y])⁻¹R` for `ω = 1 + v/β` and `R = diag √(βy)`. -/
private theorem tg_passive (d : RespData l) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (v : ℝ) (x z : Site l) :
    passiveC d.C (passiveWidth d.β v) x z = ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) *
      (d.G⁻¹ - diagonal (fun x => Complex.I * ((v * d.y x : ℝ) : ℂ)))⁻¹ x z *
        ((Real.sqrt (d.β * d.y z) : ℝ) : ℂ) := by
  set r : Site l → ℂ := fun x => ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) with hr
  have hr0 : ∀ x, r x ≠ 0 := fun x =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hβ (hy x))).ne'
  have hr2 : ∀ x, r x * r x = ((d.β * d.y x : ℝ) : ℂ) := fun x => by
    rw [hr, ← Complex.ofReal_mul, Real.mul_self_sqrt (mul_pos hβ (hy x)).le]
  have hC : d.C = diagonal r * d.G * diagonal r := by
    ext a b
    rw [mul_diagonal, diagonal_mul, tg_RGR d hβ]
  have hR : IsUnit (diagonal r).det := by
    rw [det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun a _ => hr0 a)
  have hRi : (diagonal r)⁻¹ = diagonal (fun x => (r x)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    exact mul_inv_cancel₀ (hr0 a)
  have h1 : d.C⁻¹ - (Complex.I * ((passiveWidth d.β v - 1 : ℝ) : ℂ)) •
      (1 : Matrix (Site l) (Site l) ℂ) = (diagonal r)⁻¹ *
        (d.G⁻¹ - diagonal (fun x => Complex.I * ((v * d.y x : ℝ) : ℂ))) * (diagonal r)⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · rw [hC, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
    · rw [hRi, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one, ← diagonal_smul]
      congr 1
      funext a
      have ha := hr0 a
      have h2 : ((passiveWidth d.β v - 1 : ℝ) : ℂ) * (r a * r a) = ((v * d.y a : ℝ) : ℂ) := by
        rw [hr2, ← Complex.ofReal_mul]
        congr 1
        rw [passiveWidth]
        field_simp
        ring
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      rw [← h2]
      field_simp
  rw [passiveC, h1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hR,
    ← Matrix.mul_assoc, mul_diagonal, diagonal_mul]

/-- `K√(c_xc_z) = βy_xy_z`. -/
private theorem tg_P (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (x z : Site l) : d.m * Real.sqrt (d.mass x * d.mass z) = d.β * d.y x * d.y z := by
  have h1 : d.mass x * d.mass z = (d.β / d.m * (d.y x * d.y z)) ^ 2 := by
    simp only [RespData.mass, RespData.h]
    ring
  rw [h1, Real.sqrt_sq (mul_nonneg (div_pos hβ hm).le (mul_pos (hy x) (hy z)).le)]
  field_simp

/-- `β a b̄ = (r_xar_z)(r_xbr_z)‾/(K√(c_xc_z))` for `r = √(βy)`. -/
private theorem tg_scale (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (x z : Site l) (a b : ℂ) :
    ((d.β : ℝ) : ℂ) * (a * starRingEnd ℂ b) =
      (((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) * a * ((Real.sqrt (d.β * d.y z) : ℝ) : ℂ)) *
        starRingEnd ℂ (((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) * b *
          ((Real.sqrt (d.β * d.y z) : ℝ) : ℂ)) /
        ((d.m * Real.sqrt (d.mass x * d.mass z) : ℝ) : ℂ) := by
  have hr2 : ∀ x, ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) * ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) =
      ((d.β * d.y x : ℝ) : ℂ) := fun x => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_pos hβ (hy x)).le]
  have hP : ((d.β * d.y x * d.y z : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (mul_pos (mul_pos hβ (hy x)) (hy z)).ne'
  rw [tg_P d hm hβ hy, eq_div_iff hP]
  simp only [map_mul, Complex.conj_ofReal]
  have h1 := hr2 x
  have h2 := hr2 z
  push_cast at h1 h2 ⊢
  linear_combination (-(a * starRingEnd ℂ b)) *
    (((Real.sqrt (d.β * d.y z) : ℝ) : ℂ) * ((Real.sqrt (d.β * d.y z) : ℝ) : ℂ) * h1 +
      (d.β : ℂ) * (d.y x : ℂ) * h2)

/-- A sandwich `F[n]F` in the normalization `W = RFR`. -/
private theorem tg_sand1 (r : Site l → ℂ) (hr : ∀ x, r x ≠ 0) (F W : Matrix (Site l) (Site l) ℂ)
    (hW : ∀ x z, W x z = r x * F x z * r z) (n : Site l → ℂ) (x z : Site l) :
    r x * (F * diagonal n * F) x z * r z =
      (W * diagonal (fun k => n k / (r k * r k)) * W) x z := by
  rw [loc_mdm, loc_mdm, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := hr k
  rw [hW, hW]
  field_simp

/-- A double sandwich `F[n]F[n]F` in the normalization `W = RFR`. -/
private theorem tg_sand2 (r : Site l → ℂ) (hr : ∀ x, r x ≠ 0) (F W : Matrix (Site l) (Site l) ℂ)
    (hW : ∀ x z, W x z = r x * F x z * r z) (n : Site l → ℂ) (x z : Site l) :
    r x * (F * (diagonal n * F * diagonal n) * F) x z * r z =
      (W * (diagonal (fun k => n k / (r k * r k)) * W * diagonal (fun k => n k / (r k * r k))) *
        W) x z := by
  have h1 : ∀ (F : Matrix (Site l) (Site l) ℂ) (n : Site l → ℂ),
      (F * (diagonal n * F * diagonal n) * F) x z =
        ∑ k, ∑ j, F x j * (n j * F j k * n k) * F k z := fun F n => by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_diagonal, diagonal_mul]
  rw [h1, h1, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := hr k
  have := hr j
  rw [hW, hW, hW]
  field_simp

variable {H0 : Matrix (Site l) (Site l) ℂ}

/-- The inverse of the resolvent of a base branch. -/
private theorem tg_Ginv {E γ Y : ℝ} (hY : 0 < Y) {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch' H0 E γ ν U) {p' : (Site l → ℝ) × ℝ}
    (hp' : p' ∈ U) :
    IsUnit (baseBranch H0 E γ Y ν p').G.det ∧ (baseBranch H0 E γ Y ν p').G⁻¹ =
      (Y : ℂ) • (H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
        diagonal (fun x => (Y : ℂ) * ((p'.1 x : ℝ) : ℂ) -
          (Y : ℂ) * (((remVar γ p'.2 : ℝ) : ℂ) * ν p' x)) := by
  have hdet := (hν.2.2 p' hp').1
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  set P := fieldPencil (respHam' H0 p'.1) E (remVar γ p'.2) (ν p') with hP
  have hG : (baseBranch H0 E γ Y ν p').G = ((Y⁻¹ : ℝ) : ℂ) • P⁻¹ := rfl
  have h1 : (baseBranch H0 E γ Y ν p').G * ((Y : ℂ) • P) = 1 := by
    rw [hG, Matrix.smul_mul, Matrix.mul_smul, smul_smul, nonsing_inv_mul _ hdet]
    push_cast
    rw [inv_mul_cancel₀ hY', one_smul]
  refine ⟨IsUnit.of_mul_eq_one _ (by rw [← det_mul, h1, det_one]), ?_⟩
  rw [Matrix.inv_eq_right_inv h1, hP]
  ext x z
  by_cases h : x = z
  · subst h
    simp [fieldPencil, respHam']
    ring
  · simp [fieldPencil, respHam', h, one_apply_ne h]

/-- (21.8) [tr:drift] before the estimates: at a state of a base branch with `L − iω` invertible,
`d𝒦_ω(j) = 2 Re(N(j)C̄_ω)/(K√(cc))` and
`𝓛𝒦_ω = −𝒦_ω + (2 Re(C_ωV_ωC_ω·C̄_ω) + E_s|N|²)/(K√(cc))`, entrywise. -/
theorem trGen_state {E γ Y a C₀ 𝔟 v : ℝ}
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState' H0 E γ Y a C₀ 𝔟 ν U p)
    (hu : IsUnit ((baseBranch H0 E γ Y ν p).G⁻¹ - diagonal (fun x => Complex.I *
      ((v * (baseBranch H0 E γ Y ν p).y x : ℝ) : ℂ))).det) (x z : Site l) :
    let d := baseBranch H0 E γ Y ν p
    let w := passiveWidth d.β v
    let W := passiveC d.C w
    let X : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ := fun p' =>
      let d' := baseBranch H0 E γ Y ν p'
      gammaC d' (passiveC d'.C (passiveWidth d'.β v))
    (∀ j, noiseM γ X p j x z = (trGen_N d w j x z * starRingEnd ℂ (W x z) +
      W x z * starRingEnd ℂ (trGen_N d w j x z)) /
        ((d.m * Real.sqrt (d.mass x * d.mass z) : ℝ) : ℂ)) ∧
    genM γ X p x z = -X p x z + ((W * trGen_V d w * W) x z * starRingEnd ℂ (W x z) +
      W x z * starRingEnd ℂ ((W * trGen_V d w * W) x z) +
        ∑ j, trGen_N d w j x z * starRingEnd ℂ (trGen_N d w j x z)) /
        ((d.m * Real.sqrt (d.mass x * d.mass z) : ℝ) : ℂ) := by
  have ⟨hRS, hγ, hY, _, hν, hp, _⟩ := hst
  intro d w W X
  have hmp : ∀ p', 0 < (baseBranch H0 E γ Y ν p').m := fun p' => by
    change 0 < 1 / (γ * Y)
    positivity
  have hβp : ∀ p', 0 < (baseBranch H0 E γ Y ν p').β := fun p' => by
    change 0 < Y ^ 2 * remVar γ p'.2
    exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
  have hyp : ∀ p' ∈ U, ∀ x, 0 < (baseBranch H0 E γ Y ν p').y x := fun p' hp' =>
    (loc_wardU hRS hγ hY hν hp').2.2
  set A := (Y : ℂ) • (H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) with hA
  set D : (Site l → ℝ) × ℝ → Site l → ℂ := fun p' x => (Y : ℂ) * ((p'.1 x : ℝ) : ℂ) +
    ((-(Y : ℂ)) * (((remVar γ p'.2 : ℝ) : ℂ) * ν p' x) +
      (-(Complex.I * (v : ℂ))) * (((baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ)) with hD
  have hGD : ∀ p' ∈ U, (baseBranch H0 E γ Y ν p').G⁻¹ - diagonal (fun x => Complex.I *
      ((v * (baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ)) = A + diagonal (D p') := fun p' hp' => by
    rw [(tg_Ginv hY hν hp').2, add_sub_assoc, diagonal_sub]
    congr 2
    funext k
    simp only [hD]
    push_cast
    ring
  have hdet : IsUnit (A + diagonal (D p)).det := by rw [← hGD p hp]; exact hu
  -- the diagonal function of the state
  have S := loc_smooth hγ hY hν hp
  have hνs : ∀ k, ContDiffAt ℝ 2 (fun p' => ν p' k) p := fun k =>
    (contDiffAt_pi.1 (hν.2.1.contDiffAt (hν.1.mem_nhds hp)) k).of_le (by norm_num)
  have hrvY : (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) = fun p' =>
      (((Y ^ 2)⁻¹ : ℝ) : ℂ) * (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) := by
    funext p'
    rw [← Complex.ofReal_mul]
    congr 1
    change remVar γ p'.2 = (Y ^ 2)⁻¹ * (Y ^ 2 * remVar γ p'.2)
    field_simp
  have hrs : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p := by
    rw [hrvY]
    exact contDiffAt_const.mul S.2.2.2
  have hrn : ∀ j, noiseCoef γ (fun p' => ((remVar γ p'.2 : ℝ) : ℂ)) p j = 0 := fun j => by
    rw [hrvY, tg_nz_cmul hγ _ S.2.2.2, (loc_resp hst j x x).2.2.1, mul_zero]
  have hrg : gen γ (fun p' => ((remVar γ p'.2 : ℝ) : ℂ)) p = -((remVar γ p.2 : ℝ) : ℂ) := by
    rw [hrvY, tg_gen_cmul hγ _ S.2.2.2, (loc_resp hst x x x).2.2.2.1, congrFun hrvY p]
    ring
  have hs1 : ∀ k, ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => (Y : ℂ) * ((p'.1 k : ℝ) : ℂ)) p :=
    fun k => contDiffAt_const.mul (tg_coord_smooth k p)
  have hs2 : ∀ k, ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ =>
      (-(Y : ℂ)) * (((remVar γ p'.2 : ℝ) : ℂ) * ν p' k)) p := fun k =>
    contDiffAt_const.mul (hrs.mul (hνs k))
  have hs3 : ∀ k, ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ =>
      (-(Complex.I * (v : ℂ))) * (((baseBranch H0 E γ Y ν p').y k : ℝ) : ℂ)) p := fun k =>
    contDiffAt_const.mul (S.2.2.1 k)
  have hDs : ∀ k, ContDiffAt ℝ 2 (fun p' => D p' k) p := fun k =>
    (hs1 k).add ((hs2 k).add (hs3 k))
  have hDn : ∀ j k, noiseCoef γ (fun p' => D p' k) p j =
      (Y : ℂ) * (if k = j then (Real.sqrt (remVar γ p.2) : ℂ) else 0) +
        ((-(Y : ℂ)) * (((remVar γ p.2 : ℝ) : ℂ) * ((((ν p k).im : ℝ) : ℂ) * d.u j k)) +
          (-(Complex.I * (v : ℂ))) * ((d.y k * (d.u j k).im : ℝ) : ℂ)) := fun j k => by
    simp only [hD]
    rw [tg_nz_add γ (hs1 k) ((hs2 k).add (hs3 k)), tg_nz_add γ (hs2 k) (hs3 k),
      tg_nz_cmul hγ _ (tg_coord_smooth k p), tg_nz_cmul hγ _ (hrs.mul (hνs k)),
      tg_nz_cmul hγ _ (S.2.2.1 k), (tg_coord γ k p).1 j,
      (gen_prod_rule hγ hrs (hνs k)).1 j, hrn, (baseBranch_coeff hst j k).1,
      (loc_resp hst j k k).1]
    ring
  have hDg : ∀ k, gen γ (fun p' => D p' k) p =
      (-(Y : ℂ)) * (((remVar γ p.2 : ℝ) : ℂ) * ((((ν p k).im : ℝ) : ℂ) * d.v k) -
        ((remVar γ p.2 : ℝ) : ℂ) * ν p k) +
          (-(Complex.I * (v : ℂ))) * ((d.y k * (d.v k).im : ℝ) : ℂ) := fun k => by
    simp only [hD]
    rw [tg_gen_add γ (hs1 k) ((hs2 k).add (hs3 k)), tg_gen_add γ (hs2 k) (hs3 k),
      tg_gen_cmul hγ _ (tg_coord_smooth k p), tg_gen_cmul hγ _ (hrs.mul (hνs k)),
      tg_gen_cmul hγ _ (S.2.2.1 k), (tg_coord γ k p).2,
      (gen_prod_rule hγ hrs (hνs k)).2, hrg, (baseBranch_coeff hst k k).2,
      (loc_resp hst k k k).2.1]
    simp only [hrn, zero_mul, Finset.sum_const_zero]
    ring
  obtain ⟨hFs, hFn, hFg⟩ := tg_inv hγ A hDs hdet
  set F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ := fun p' => (A + diagonal (D p'))⁻¹ with hF
  -- the scaling at `p`
  have hm : 0 < d.m := hmp p
  have hβ : 0 < d.β := hβp p
  have hy : ∀ x, 0 < d.y x := hyp p hp
  set r : Site l → ℂ := fun x => ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) with hr
  have hr0 : ∀ x, r x ≠ 0 := fun x =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hβ (hy x))).ne'
  have hr2 : ∀ x, r x * r x = ((d.β * d.y x : ℝ) : ℂ) := fun x => by
    rw [hr, ← Complex.ofReal_mul, Real.mul_self_sqrt (mul_pos hβ (hy x)).le]
  have hWp : ∀ p' ∈ U, ∀ x z, passiveC (baseBranch H0 E γ Y ν p').C
      (passiveWidth (baseBranch H0 E γ Y ν p').β v) x z =
      ((Real.sqrt ((baseBranch H0 E γ Y ν p').β * (baseBranch H0 E γ Y ν p').y x) : ℝ) : ℂ) *
        F p' x z *
        ((Real.sqrt ((baseBranch H0 E γ Y ν p').β * (baseBranch H0 E γ Y ν p').y z) : ℝ) : ℂ) :=
    fun p' hp' x z => by
      rw [tg_passive _ (hβp p') (hyp p' hp'), hGD p' hp']
  have hW : ∀ x z, W x z = r x * F p x z * r z := hWp p hp
  -- `ν = Y(ν/Y)` and the scaled coefficients
  have hνd : ∀ k, ν p k = (Y : ℂ) * d.ν k := fun k => by
    have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
    change ν p k = (Y : ℂ) * (ν p k / (Y : ℂ))
    field_simp
  have hνi : ∀ k, (ν p k).im = Y * d.y k := fun k => by
    rw [hνd, Complex.im_ofReal_mul]
    rfl
  have hβd : d.β = Y ^ 2 * remVar γ p.2 := rfl
  have hwv : ((w - 1 : ℝ) : ℂ) * (d.β : ℂ) = (v : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    simp only [w, passiveWidth]
    field_simp
    ring
  have hrv0 : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have hβC : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
  have hyC : ∀ k, (d.y k : ℂ) ≠ 0 := fun k => Complex.ofReal_ne_zero.2 (hy k).ne'
  have hζ : ∀ j, (fun k => noiseCoef γ (fun p' => D p' k) p j / (r k * r k)) =
      fun k => d.Zdir j k - trGen_U d w j k := fun j => by
    funext k
    have h1 : (Y : ℂ) * (Real.sqrt (remVar γ p.2) : ℂ) = ((Real.sqrt d.β : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hβd, Real.sqrt_mul (sq_nonneg Y), Real.sqrt_sq hY.le]
    have h2 : Real.sqrt (d.m * d.mass k) = Real.sqrt d.β * d.y k := by
      have : d.m * d.mass k = d.β * d.y k ^ 2 := by
        simp only [RespData.mass, RespData.h]; field_simp
      rw [this, Real.sqrt_mul hβ.le, Real.sqrt_sq (hy k).le]
    have hsβ : ((Real.sqrt d.β : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hβ).ne'
    have hsβ2 : ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    have h3 : d.Zdir j k * ((d.β * d.y k : ℝ) : ℂ) =
        (Y : ℂ) * (if k = j then (Real.sqrt (remVar γ p.2) : ℂ) else 0) := by
      simp only [RespData.Zdir]
      by_cases hkj : k = j
      · subst hkj
        rw [ite_eq_left rfl, ite_eq_left rfl, h1, h2]
        have := hyC k
        push_cast
        rw [← hsβ2]
        field_simp
      · simp [hkj]
    have h4 : (Y : ℂ) * (((remVar γ p.2 : ℝ) : ℂ) * ((((ν p k).im : ℝ) : ℂ))) =
        ((d.β * d.y k : ℝ) : ℂ) := by
      rw [hνi, hβd]
      push_cast
      ring
    rw [hr2, div_eq_iff (Complex.ofReal_ne_zero.2 (mul_pos hβ (hy k)).ne'), hDn, trGen_U]
    push_cast at h3 h4 ⊢
    push_cast at hwv
    linear_combination (-1 : ℂ) * h3 - d.u j k * h4 +
      Complex.I * (d.y k : ℂ) * ((d.u j k).im : ℂ) * hwv
  have hg : (fun k => -gen γ (fun p' => D p' k) p / (r k * r k)) =
      fun k => d.v k + Complex.I * ((w - 1 : ℝ) : ℂ) * (((d.v k).im : ℝ) : ℂ) -
        d.ν k / ((d.y k : ℝ) : ℂ) := by
    funext k
    have h4 : (Y : ℂ) * (((remVar γ p.2 : ℝ) : ℂ) * ((((ν p k).im : ℝ) : ℂ))) =
        ((d.β * d.y k : ℝ) : ℂ) := by
      rw [hνi, hβd]
      push_cast
      ring
    have h5 : (Y : ℂ) * (((remVar γ p.2 : ℝ) : ℂ) * ν p k) = (d.β : ℂ) * d.ν k := by
      rw [hνd, hβd]
      push_cast
      ring
    have h6 : d.ν k / ((d.y k : ℝ) : ℂ) * ((d.y k : ℝ) : ℂ) = d.ν k := div_mul_cancel₀ _ (hyC k)
    rw [hr2, div_eq_iff (Complex.ofReal_ne_zero.2 (mul_pos hβ (hy k)).ne'), hDg]
    push_cast at h4 ⊢
    push_cast at hwv
    linear_combination d.v k * h4 - h5 - Complex.I * (d.y k : ℂ) * ((d.v k).im : ℂ) * hwv +
      (d.β : ℂ) * h6
  have hN : ∀ j x z, r x * noiseM γ F p j x z * r z = trGen_N d w j x z := fun j x z => by
    rw [hFn j, Matrix.neg_apply, mul_neg, neg_mul, tg_sand1 r hr0 (F p) W hW, hζ j]
    rfl
  have hV : ∀ x z, r x * genM γ F p x z * r z = (W * trGen_V d w * W) x z := fun x z => by
    rw [hFg, trGen_V, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.add_apply, Matrix.add_apply, mul_add, add_mul]
    congr 1
    · rw [diagonal_neg, tg_sand1 r hr0 (F p) W hW, ← hg]
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Matrix.sum_apply,
        Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [tg_sand2 r hr0 (F p) W hW, hζ j]
  -- `𝒦 = β|G_v|²`
  set σ : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap with hσ
  have hσa : ∀ c, σ c = starRingEnd ℂ c := fun c => rfl
  have hX : ∀ p' ∈ U, X p' x z = (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) *
      (F p' x z * σ (F p' x z)) := fun p' hp' => by
    rw [hσa, tg_scale _ (hmp p') (hβp p') (hyp p' hp') x z, ← hWp p' hp' x z, Complex.mul_conj',
      ← Complex.ofReal_pow, ← Complex.ofReal_div]
    rfl
  have hev : (fun p' => X p' x z) =ᶠ[𝓝 p] fun p' => (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) *
      (F p' x z * σ (F p' x z)) :=
    (show ∀ᶠ p' in 𝓝 p, p' ∈ U from hν.1.mem_nhds hp).mono hX
  have PW := loc_prod_clm hγ σ (hFs x z)
  have hFσ : ContDiffAt ℝ 2 (fun p' => F p' x z * σ (F p' x z)) p :=
    (hFs x z).mul (σ.contDiff.contDiffAt.comp p (hFs x z))
  have PX := gen_prod_rule hγ S.2.2.2 hFσ
  have hXp := hX p hp
  have hsc := tg_scale d hm hβ hy x z
  have hsum : (d.β : ℂ) * ∑ j, noiseM γ F p j x z * starRingEnd ℂ (noiseM γ F p j x z) =
      (∑ j, trGen_N d w j x z * starRingEnd ℂ (trGen_N d w j x z)) /
        ((d.m * Real.sqrt (d.mass x * d.mass z) : ℝ) : ℂ) := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsc, hN]
  refine ⟨fun j => ?_, ?_⟩
  · have h1 : noiseM γ X p j x z = (d.β : ℂ) * (noiseM γ F p j x z * starRingEnd ℂ (F p x z)) +
        (d.β : ℂ) * (F p x z * starRingEnd ℂ (noiseM γ F p j x z)) := by
      change noiseCoef γ (fun p' => X p' x z) p j = _
      rw [loc_nz_congr γ hev, PX.1 j, PW.1 j, (loc_resp hst j x x).2.2.1, zero_mul, zero_add,
        mul_add]
      rfl
    rw [h1, hsc, hsc, hN, hW, add_div]
  · have h1 : genM γ X p x z = -X p x z + ((d.β : ℂ) * (genM γ F p x z * starRingEnd ℂ (F p x z)) +
        (d.β : ℂ) * (F p x z * starRingEnd ℂ (genM γ F p x z)) +
        (d.β : ℂ) * ∑ j, noiseM γ F p j x z * starRingEnd ℂ (noiseM γ F p j x z)) := by
      change gen γ (fun p' => X p' x z) p = _
      rw [loc_gen_congr γ hev, PX.2, PW.2, (loc_resp hst x x x).2.2.2.1, hXp]
      simp only [fun j => (loc_resp hst j x x).2.2.1, zero_mul, Finset.sum_const_zero, hσa]
      change _ = -((d.β : ℂ) * (F p x z * starRingEnd ℂ (F p x z))) + _
      simp only [genM, noiseM, of_apply]
      ring
    rw [h1, hsum, hsc, hsc, hV, hW, add_div, add_div]

end State

/-! ### The passive resolvent -/

section Passive

open scoped Matrix.Norms.L2Operator

/-- The triangle inequality for the counting operator norm. -/
private theorem tg_op_add {A B : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hA : OpNormLe A s) (hB : OpNormLe B t) : OpNormLe (A + B) (s + t) :=
  (lateSmoothSteps_opNormLe_iff (add_nonneg hs ht)).2 ((norm_add_le _ _).trans
    (add_le_add ((lateSmoothSteps_opNormLe_iff hs).1 hA) ((lateSmoothSteps_opNormLe_iff ht).1 hB)))

/-- `R − iω` is invertible for `R` Hermitian and `ω ≠ 0`. -/
private theorem tg_herm_unit {R : Matrix (Site l) (Site l) ℂ} (hR : R.IsHermitian) {w : ℝ}
    (hw : w ≠ 0) : IsUnit (R - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ)).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h1 : (star v ⬝ᵥ (R *ᵥ v)).im = 0 := hR.im_star_dotProduct_mulVec_self v
  have h2 : R *ᵥ v = (Complex.I * (w : ℂ)) • v := by
    have := hMv
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at this
    exact sub_eq_zero.mp this
  have h3 : star v ⬝ᵥ v = ((∑ z, ‖v z‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_sum,
      Complex.ofReal_pow]
  rw [h2, dotProduct_smul, smul_eq_mul, h3, show Complex.I * (w : ℂ) *
    ((∑ z, ‖v z‖ ^ 2 : ℝ) : ℂ) = ((w * ∑ z, ‖v z‖ ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.im_ofReal_mul, Complex.I_im, mul_one] at h1
  rcases mul_eq_zero.mp h1 with h | h
  · exact hw h
  · apply hv
    funext z
    have := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => sq_nonneg ‖v z‖).mp h z
      (Finset.mem_univ z)
    simpa using this

/-- A matrix with `MᴴM = r²I` has norm at most `r`. -/
private theorem tg_op_isom {M : Matrix (Site l) (Site l) ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : Mᴴ * M = ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) : ‖M‖ ≤ r := by
  have h1 := l2_opNorm_conjTranspose_mul_self M
  rw [h, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg r), CStarRing.norm_one,
    mul_one, ← sq] at h1
  exact le_of_eq ((pow_left_inj₀ (norm_nonneg _) hr two_ne_zero).1 h1.symm)

/-- The passive resolvent of a state with `C⁻¹ = L − i`, `L` real symmetric, and `ω > 0`:
`C_ω = (L − iω)⁻¹` is symmetric and normal, `N_ω = ωC_ωC_ω*`, and `C_ω − C = i(ω − 1)C_ωC`. -/
private theorem tg_pass {C : Matrix (Site l) (Site l) ℂ} {L : Matrix (Site l) (Site l) ℝ}
    (hC : C⁻¹ = L.map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : L.IsSymm) {w : ℝ} (hw : 0 < w) :
    IsUnit (passiveC C w).det ∧ IsUnit (C⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) •
      (1 : Matrix (Site l) (Site l) ℂ)).det ∧
    (∀ x z, passiveC C w z x = passiveC C w x z) ∧
    passiveN C w = (w : ℂ) • (passiveC C w * (passiveC C w)ᴴ) ∧
    passiveN C w = (w : ℂ) • ((passiveC C w)ᴴ * passiveC C w) ∧
    passiveC C w - C = (Complex.I * ((w - 1 : ℝ) : ℂ)) • (passiveC C w * C) := by
  have hR : (L.map Complex.ofReal).IsHermitian := by
    ext a b
    have : L b a = L a b := congrFun (congrFun hL a) b
    simp [conjTranspose_apply, this]
  have e : C⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) =
      L.map Complex.ofReal - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) := by
    rw [hC, sub_sub, ← add_smul]
    congr 2
    push_cast
    ring
  have hu : IsUnit (C⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) •
      (1 : Matrix (Site l) (Site l) ℂ)).det := by
    rw [e]
    exact tg_herm_unit hR hw.ne'
  have huC : IsUnit C.det := by
    have h1 := tg_herm_unit hR (w := 1) one_ne_zero
    rw [Complex.ofReal_one, mul_one, ← hC] at h1
    exact isUnit_nonsing_inv_det_iff.1 h1
  set W := passiveC C w with hW
  have hWM : W * (C⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ)) = 1 :=
    nonsing_inv_mul _ hu
  have hMW : (C⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ)) * W = 1 :=
    mul_nonsing_inv _ hu
  have hWT : Wᵀ = W := by
    rw [hW, passiveC, transpose_nonsing_inv, e, transpose_sub, transpose_smul, transpose_one,
      ← transpose_map, hL]
  rw [e] at hWM hMW
  -- the adjoint relations
  have hst : star (Complex.I * (w : ℂ)) = -(Complex.I * (w : ℂ)) := by simp
  have hWM' : (L.map Complex.ofReal + (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ)) *
      Wᴴ = 1 := by
    have h := congrArg conjTranspose hWM
    rw [conjTranspose_mul, conjTranspose_one, conjTranspose_sub, hR.eq, conjTranspose_smul,
      conjTranspose_one, hst, neg_smul, sub_neg_eq_add] at h
    exact h
  have hMW' : Wᴴ * (L.map Complex.ofReal + (Complex.I * (w : ℂ)) •
      (1 : Matrix (Site l) (Site l) ℂ)) = 1 := by
    have h := congrArg conjTranspose hMW
    rw [conjTranspose_mul, conjTranspose_one, conjTranspose_sub, hR.eq, conjTranspose_smul,
      conjTranspose_one, hst, neg_smul, sub_neg_eq_add] at h
    exact h
  have h1 : W - Wᴴ = (2 * Complex.I * (w : ℂ)) • (W * Wᴴ) := by
    have h2 : W * ((L.map Complex.ofReal + (Complex.I * (w : ℂ)) •
        (1 : Matrix (Site l) (Site l) ℂ)) - (L.map Complex.ofReal - (Complex.I * (w : ℂ)) •
        (1 : Matrix (Site l) (Site l) ℂ))) * Wᴴ = W - Wᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hWM', hWM, Matrix.mul_one,
        Matrix.one_mul]
    rw [← h2, add_sub_sub_cancel, ← add_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    congr 1
    ring
  have h1' : W - Wᴴ = (2 * Complex.I * (w : ℂ)) • (Wᴴ * W) := by
    have h2 : Wᴴ * ((L.map Complex.ofReal + (Complex.I * (w : ℂ)) •
        (1 : Matrix (Site l) (Site l) ℂ)) - (L.map Complex.ofReal - (Complex.I * (w : ℂ)) •
        (1 : Matrix (Site l) (Site l) ℂ))) * W = W - Wᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hMW', Matrix.mul_assoc Wᴴ (_ - _), hMW, Matrix.mul_one,
        Matrix.one_mul]
    rw [← h2, add_sub_sub_cancel, ← add_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    congr 1
    ring
  have hI : (2 * Complex.I)⁻¹ * (2 * Complex.I * (w : ℂ)) = (w : ℂ) := by
    have : (2 * Complex.I) ≠ 0 := by simp
    field_simp
  refine ⟨?_, hu, fun x z => congrFun (congrFun hWT x) z, ?_, ?_, ?_⟩
  · rw [hW, passiveC]
    exact isUnit_nonsing_inv_det _ hu
  · rw [passiveN, ← hW, h1, smul_smul, hI]
  · rw [passiveN, ← hW, h1', smul_smul, hI]
  · have h2 : W * (C⁻¹ - (C⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) •
        (1 : Matrix (Site l) (Site l) ℂ))) * C = W - C := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, nonsing_inv_mul _ huC, Matrix.mul_one,
        e, hWM, Matrix.one_mul]
    rw [← h2, sub_sub_cancel, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- `‖C_ω‖ ≤ 1/ω`. -/
private theorem tg_pass_op {W N : Matrix (Site l) (Site l) ℂ} {w : ℝ} (hw : 0 < w)
    (hN : N = (2 * Complex.I)⁻¹ • (W - Wᴴ)) (hNW : N = (w : ℂ) • (W * Wᴴ)) :
    OpNormLe W w⁻¹ := by
  refine (lateSmoothSteps_opNormLe_iff (inv_nonneg.2 hw.le)).2 ?_
  have h1 : ‖N‖ = w * (‖W‖ * ‖W‖) := by
    have h2 := l2_opNorm_conjTranspose_mul_self Wᴴ
    rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] at h2
    rw [hNW, norm_smul, Complex.norm_real, Real.norm_of_nonneg hw.le, h2]
  have h3 : ‖N‖ ≤ ‖W‖ := by
    rw [hN, norm_smul, norm_inv, norm_mul, Complex.norm_I, mul_one]
    have h4 := norm_sub_le W Wᴴ
    rw [l2_opNorm_conjTranspose] at h4
    have h5 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h5]
    linarith
  rw [h1] at h3
  rcases (norm_nonneg W).eq_or_lt with h0 | h0
  · rw [← h0]
    exact inv_nonneg.2 hw.le
  · rw [← one_div, le_div_iff₀ hw]
    have h6 : (w * ‖W‖) * ‖W‖ ≤ 1 * ‖W‖ := by linarith
    linarith [le_of_mul_le_mul_right h6 h0]

open scoped MatrixOrder ComplexOrder in
/-- `C_ωVC_ω = N_ω^{1/2}TN_ω^{1/2}` with `‖T‖ ≤ ‖V‖/ω`: the polar factor of `C_ω` commutes with
`|C_ω| = ω^{−1/2}N_ω^{1/2}` (§21.2, the proof of (21.8) [tr:drift]). -/
private theorem tg_polar {W N V : Matrix (Site l) (Site l) ℂ} {w t : ℝ} (hw : 0 < w) (ht : 0 ≤ t)
    (hu : IsUnit W.det) (h1 : N = (w : ℂ) • (W * Wᴴ)) (h2 : N = (w : ℂ) • (Wᴴ * W))
    (hV : OpNormLe V t) :
    ∃ X T : Matrix (Site l) (Site l) ℂ, X.IsHermitian ∧ X * X = N ∧ W * V * W = X * T * X ∧
      OpNormLe T (t / w) := by
  have hN : N.PosSemidef := by
    rw [h1]
    exact (posSemidef_self_mul_conjTranspose W).smul (by exact_mod_cast hw.le)
  set X := CFC.sqrt N with hX
  have hXX : X * X = N := CFC.sqrt_mul_sqrt_self N hN.nonneg
  have hXh : X.IsHermitian := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg N)).isHermitian
  have hw0 : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw.ne'
  have huH : IsUnit (Wᴴ).det := by
    rw [det_conjTranspose]
    exact hu.star
  have huN : IsUnit N.det := by
    rw [h1, det_smul, det_mul]
    exact ((Ne.isUnit hw0).pow _).mul (hu.mul huH)
  have huX : IsUnit X.det := by
    have h3 := huN
    rw [← hXX, det_mul] at h3
    exact isUnit_of_mul_isUnit_left h3
  have hXi : (X⁻¹)ᴴ = X⁻¹ := by rw [conjTranspose_nonsing_inv, hXh.eq]
  have hXX' : X⁻¹ * X⁻¹ = N⁻¹ := by rw [← Matrix.mul_inv_rev, hXX]
  have hr : ((((Real.sqrt w)⁻¹) ^ 2 : ℝ) : ℂ) = (w : ℂ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hw.le, Complex.ofReal_inv]
  have hs : 0 ≤ (Real.sqrt w)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hQ1 : ‖X⁻¹ * W‖ ≤ (Real.sqrt w)⁻¹ := by
    refine tg_op_isom hs ?_
    have h3 : N⁻¹ = (w : ℂ)⁻¹ • ((Wᴴ)⁻¹ * W⁻¹) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [h1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hw0, one_smul,
        Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, mul_nonsing_inv _ huH, Matrix.one_mul,
        mul_nonsing_inv _ hu]
    rw [conjTranspose_mul, hXi, Matrix.mul_assoc, ← Matrix.mul_assoc X⁻¹, hXX', h3, hr,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one,
      mul_nonsing_inv _ huH]
  have hQ2 : ‖W * X⁻¹‖ ≤ (Real.sqrt w)⁻¹ := by
    rw [← l2_opNorm_conjTranspose]
    refine tg_op_isom hs ?_
    have h3 : N⁻¹ = (w : ℂ)⁻¹ • (W⁻¹ * (Wᴴ)⁻¹) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [h2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hw0, one_smul,
        Matrix.mul_assoc, ← Matrix.mul_assoc W, mul_nonsing_inv _ hu, Matrix.one_mul,
        mul_nonsing_inv _ huH]
    rw [conjTranspose_conjTranspose, conjTranspose_mul, hXi, Matrix.mul_assoc,
      ← Matrix.mul_assoc X⁻¹, hXX', h3, hr, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
      nonsing_inv_mul _ huH, Matrix.mul_one, mul_nonsing_inv _ hu]
  refine ⟨X, X⁻¹ * W * V * (W * X⁻¹), hXh, hXX, ?_, ?_⟩
  · simp only [Matrix.mul_assoc]
    rw [nonsing_inv_mul _ huX, Matrix.mul_one, ← Matrix.mul_assoc X, mul_nonsing_inv _ huX,
      Matrix.one_mul]
  · refine (lateSmoothSteps_opNormLe_iff (div_nonneg ht hw.le)).2 ?_
    have hV' := (lateSmoothSteps_opNormLe_iff ht).1 hV
    calc ‖X⁻¹ * W * V * (W * X⁻¹)‖ ≤ ‖X⁻¹ * W‖ * ‖V‖ * ‖W * X⁻¹‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (Real.sqrt w)⁻¹ * t * (Real.sqrt w)⁻¹ := by gcongr
      _ = t / w := by
          have := Real.mul_self_sqrt hw.le
          have h0 := (Real.sqrt_pos.2 hw).ne'
          rw [div_eq_mul_inv]
          nth_rewrite 3 [← this]
          rw [mul_inv]
          ring

/-- Rows of `C_ω`: `Σ_z|(C_ω)_xz|² = (N_ω)_xx/ω`. -/
private theorem tg_pass_row {W N : Matrix (Site l) (Site l) ℂ} {w : ℝ} (hw : 0 < w)
    (hNW : N = (w : ℂ) • (W * Wᴴ)) (x : Site l) : ∑ z, ‖W x z‖ ^ 2 = (N x x).re / w := by
  have e : (W * Wᴴ) x x = ((∑ z, ‖W x z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply]
    push_cast
    exact Finset.sum_congr rfl fun b _ => by
      rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj']
  rw [hNW, Matrix.smul_apply, e, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  field_simp

omit [NeZero l] in
/-- `|N_ω| ≤ |C_ω|` entrywise. -/
private theorem tg_pass_entry {W N : Matrix (Site l) (Site l) ℂ}
    (hN : N = (2 * Complex.I)⁻¹ • (W - Wᴴ)) (hs : ∀ x z, W z x = W x z) (x z : Site l) :
    ‖N x z‖ ≤ ‖W x z‖ := by
  rw [hN, Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, hs x z, smul_eq_mul, norm_mul,
    norm_inv, norm_mul, Complex.norm_I, mul_one]
  have h1 := norm_sub_le (W x z) (star (W x z))
  rw [norm_star] at h1
  have h5 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h5]
  linarith

end Passive

/-! ### Tools for kernels -/

section Tools

open scoped Matrix.Norms.L2Operator

/-- An operator bound can be raised. -/
private theorem tg_op_mono {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (h : OpNormLe M s) : OpNormLe M t := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- `opNorm M ≤ t` exactly when `‖M‖_{2→2} ≤ t`, for `t ≥ 0`. -/
private theorem tg_opNorm_iff {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t) :
    opNorm M ≤ t ↔ OpNormLe M t := by
  rw [lateSmoothSteps_opNorm_eq, lateSmoothSteps_opNormLe_iff ht]

/-- The counting operator norm is nonnegative. -/
private theorem tg_opNorm_nonneg (M : Matrix (Site l) (Site l) ℂ) : 0 ≤ opNorm M :=
  Real.sInf_nonneg fun _ h => h.1

/-- The triangle inequality for `opNorm`. -/
private theorem tg_opNorm_add (A B : Matrix (Site l) (Site l) ℂ) :
    opNorm (A + B) ≤ opNorm A + opNorm B := by
  simp only [lateSmoothSteps_opNorm_eq]
  exact norm_add_le _ _

/-- Restriction to a set on both sides does not increase the norm. -/
private theorem tg_opNorm_restr (S : Finset (Site l)) (M : Matrix (Site l) (Site l) ℂ) :
    opNorm (restr S * M * restr S) ≤ opNorm M := by
  have h1 : ‖restr S‖ ≤ 1 := by
    refine (lateSmoothSteps_opNormLe_iff zero_le_one).1 fun x => ?_
    rw [one_pow, one_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [restr, mulVec_diagonal]
    split_ifs
    · rw [one_mul]
    · rw [zero_mul, norm_zero, zero_pow two_ne_zero]
      exact sq_nonneg _
  simp only [lateSmoothSteps_opNorm_eq]
  calc ‖restr S * M * restr S‖ ≤ ‖restr S‖ * ‖M‖ * ‖restr S‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖M‖ * 1 := by gcongr
    _ = ‖M‖ := by ring

/-- A matrix whose entries are dominated by a real kernel has at most the norm of the kernel. -/
private theorem tg_opNorm_dom {M N : Matrix (Site l) (Site l) ℂ}
    (h : ∀ x z, ‖M x z‖ ≤ (N x z).re) (h0 : ∀ x z, (N x z).im = 0) : opNorm M ≤ opNorm N := by
  refine (tg_opNorm_iff (tg_opNorm_nonneg N)).2 fun v => ?_
  have h1 := opNormLe_opNorm N fun z => ((‖v z‖ : ℝ) : ℂ)
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
  refine le_trans (Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2) h1
  have h2 : (N *ᵥ fun z => ((‖v z‖ : ℝ) : ℂ)) x = ((∑ z, (N x z).re * ‖v z‖ : ℝ) : ℂ) := by
    rw [mulVec, dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Complex.ofReal_mul]
    congr 1
    exact Complex.ext (by simp) (by simp [h0])
  rw [h2, Complex.norm_real, Real.norm_eq_abs]
  refine le_trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)) (le_abs_self _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (h x z) (norm_nonneg _)

/-- Weighted Cauchy–Schwarz: `(∑ p r)² ≤ (∑ p q)(∑ p r²/q)` for `p ≥ 0`, `q > 0`. -/
private theorem tg_wcs {ι : Type*} (s : Finset ι) (p q r : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 < q i) :
    (∑ i ∈ s, p i * r i) ^ 2 ≤ (∑ i ∈ s, p i * q i) * ∑ i ∈ s, p i * r i ^ 2 / q i := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (p i * q i))
    (fun i => Real.sqrt (p i / q i) * r i)
  have e1 : ∀ i, Real.sqrt (p i * q i) * (Real.sqrt (p i / q i) * r i) = p i * r i := fun i => by
    rw [← mul_assoc, ← Real.sqrt_mul (mul_nonneg (hp i) (hq i).le)]
    have : p i * q i * (p i / q i) = p i ^ 2 := by
      have := (hq i).ne'
      field_simp
    rw [this, Real.sqrt_sq (hp i)]
  have e2 : ∀ i, Real.sqrt (p i * q i) ^ 2 = p i * q i := fun i =>
    Real.sq_sqrt (mul_nonneg (hp i) (hq i).le)
  have e3 : ∀ i, (Real.sqrt (p i / q i) * r i) ^ 2 = p i * r i ^ 2 / q i := fun i => by
    rw [mul_pow, Real.sq_sqrt (div_nonneg (hp i) (hq i).le)]
    ring
  simp only [e1, e2, e3] at h
  exact h

/-- The Schur test with weights `w`. -/
private theorem tg_schur {T : Matrix (Site l) (Site l) ℂ} (S : Site l → Site l → ℝ)
    (w : Site l → ℝ) (t : ℝ) (ht : 0 ≤ t) (hw : ∀ a, 0 < w a) (hT : ∀ a b, ‖T a b‖ ≤ S a b)
    (hrow : ∀ a, ∑ b, S a b * w b ≤ t * w a) (hcol : ∀ b, ∑ a, S a b * w a ≤ t * w b) :
    OpNormLe T t := by
  intro x
  have hS0 : ∀ a b, 0 ≤ S a b := fun a b => (norm_nonneg _).trans (hT a b)
  have h1 : ∀ a, ‖(T *ᵥ x) a‖ ^ 2 ≤ t * w a * ∑ b, S a b * ‖x b‖ ^ 2 / w b := fun a => by
    have e : ‖(T *ᵥ x) a‖ ≤ ∑ b, S a b * ‖x b‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hT a b) (norm_nonneg _))
    calc _ ≤ (∑ b, S a b * ‖x b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e 2
      _ ≤ (∑ b, S a b * w b) * ∑ b, S a b * ‖x b‖ ^ 2 / w b :=
        tg_wcs _ _ _ _ (hS0 a) hw
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrow a)
        (Finset.sum_nonneg fun b _ => div_nonneg (mul_nonneg (hS0 a b) (sq_nonneg _)) (hw b).le)
  calc ∑ a, ‖(T *ᵥ x) a‖ ^ 2 ≤ ∑ a, t * w a * ∑ b, S a b * ‖x b‖ ^ 2 / w b :=
        Finset.sum_le_sum fun a _ => h1 a
    _ = t * ∑ b, (‖x b‖ ^ 2 / w b) * ∑ a, S a b * w a := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    _ ≤ t * ∑ b, (‖x b‖ ^ 2 / w b) * (t * w b) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
          (hcol b) (div_nonneg (sq_nonneg _) (hw b).le)) ht
    _ = t ^ 2 * ∑ b, ‖x b‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have := (hw b).ne'
        field_simp

/-- Cauchy–Schwarz for real sums. -/
private theorem tg_cs {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {A B : ℝ}
    (hf : ∑ i ∈ s, f i ^ 2 ≤ A) (hg : ∑ i ∈ s, g i ^ 2 ≤ B) :
    ∑ i ∈ s, f i * g i ≤ Real.sqrt (A * B) := by
  refine Real.le_sqrt_of_sq_le ((Finset.sum_mul_sq_le_sq_mul_sq s f g).trans ?_)
  exact mul_le_mul hf hg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hf)

/-- `Σ_j[a_j]W[a_j]` has norm at most `‖W‖ sup_xΣ_j|a_j(x)|²`. -/
private theorem tg_sum_sand {W : Matrix (Site l) (Site l) ℂ} {t σ : ℝ} (hW : OpNormLe W t)
    (a : Site l → Site l → ℂ) (hσ : 0 ≤ σ) (ha : ∀ x, ∑ j, ‖a j x‖ ^ 2 ≤ σ) :
    OpNormLe (∑ j, diagonal (a j) * W * diagonal (a j)) (t * σ) := by
  intro y
  have h1 : ∀ x, ((∑ j, diagonal (a j) * W * diagonal (a j)) *ᵥ y) x =
      ∑ j, a j x * (W *ᵥ fun k => a j k * y k) x := fun x => by
    rw [sum_mulVec, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal]
    congr 3
    funext k
    rw [mulVec_diagonal]
  have h2 : ∀ x, ‖((∑ j, diagonal (a j) * W * diagonal (a j)) *ᵥ y) x‖ ^ 2 ≤
      σ * ∑ j, ‖(W *ᵥ fun k => a j k * y k) x‖ ^ 2 := fun x => by
    rw [h1]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simp only [norm_mul]
    exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_right (ha x) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  calc _ ≤ ∑ x, σ * ∑ j, ‖(W *ᵥ fun k => a j k * y k) x‖ ^ 2 := Finset.sum_le_sum fun x _ => h2 x
    _ = σ * ∑ j, ∑ x, ‖(W *ᵥ fun k => a j k * y k) x‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ σ * ∑ j, t ^ 2 * ∑ k, ‖a j k * y k‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hW _) hσ
    _ = σ * (t ^ 2 * ∑ k, (∑ j, ‖a j k‖ ^ 2) * ‖y k‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [norm_mul, mul_pow, Finset.sum_mul]
    _ ≤ σ * (t ^ 2 * ∑ k, σ * ‖y k‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (ha k) (sq_nonneg _)) (sq_nonneg t)) hσ
    _ = (t * σ) ^ 2 * ∑ k, ‖y k‖ ^ 2 := by
        rw [← Finset.mul_sum]
        ring

end Tools

/-! ### The four contractions of (21.7) [tr:insert] -/

section Contractions

omit [NeZero l] in
/-- `|U| ≤ ω|u|`. -/
private theorem tg_U_le {w : ℝ} (hw : 1 ≤ w) (z : ℂ) :
    ‖z + Complex.I * ((w - 1 : ℝ) : ℂ) * ((z.im : ℝ) : ℂ)‖ ≤ w * ‖z‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ w - 1)]
  have h1 := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z)
    (by linarith : (0 : ℝ) ≤ w - 1)
  linarith

/-- `𝒬_xz·Kc_x = C_xz²`. -/
private theorem tg_QK (d : RespData l) (hm : d.m ≠ 0) (hy : ∀ w, 0 < d.y w) (x z : Site l) :
    d.Qd x z * ((d.m * d.mass x : ℝ) : ℂ) = d.C x z ^ 2 := by
  have sx : ((Real.sqrt (d.y x) : ℝ) : ℂ) ^ 2 = ((d.y x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (hy x).le]
  have sz : ((Real.sqrt (d.y z) : ℝ) : ℂ) ^ 2 = ((d.y z : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (hy z).le]
  have hyx : ((d.y x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy x).ne'
  have hm' : ((d.m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm
  simp only [RespData.Qd, RespData.C, RespData.mass, RespData.h, of_apply]
  push_cast
  field_simp
  rw [sx, sz]
  ring

/-- The density of `𝒬𝒮` in `c` is symmetric: `√c_z|u(x)_z| = √c_x|u(z)_x|`. -/
private theorem tg_u_symm (d : RespData l) (hm : 0 < d.m) (hy : ∀ x, 0 < d.y x)
    (hc : ∀ x, 0 < d.mass x) (hsym : ∀ x z, d.C z x = d.C x z) (hdet : IsUnit (1 - d.Qd).det)
    (x z : Site l) : Real.sqrt (d.mass z) * ‖d.u x z‖ = Real.sqrt (d.mass x) * ‖d.u z x‖ := by
  set Dc : Matrix (Site l) (Site l) ℂ := diagonal fun a => ((d.mass a : ℝ) : ℂ) with hDc
  have hmC : ((d.m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
  have h1 : Dc * d.Qd = d.Qdᵀ * Dc := by
    ext a b
    rw [diagonal_mul, mul_diagonal, transpose_apply]
    have e1 := tg_QK d hm.ne' hy a b
    have e2 := tg_QK d hm.ne' hy b a
    rw [hsym a b, ← e1] at e2
    push_cast at e2
    refine mul_left_cancel₀ hmC ?_
    linear_combination -e2
  have h2 : Dc * (1 - d.Qd) = (1 - d.Qd)ᵀ * Dc := by
    rw [Matrix.mul_sub, transpose_sub, transpose_one, Matrix.sub_mul, h1, Matrix.mul_one,
      Matrix.one_mul]
  have hdet' : IsUnit ((1 - d.Qd)ᵀ).det := by rwa [det_transpose]
  have h3 : d.Sᵀ * Dc = Dc * d.S := by
    calc d.Sᵀ * Dc = d.Sᵀ * (Dc * (1 - d.Qd)) * d.S := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, RespData.S, mul_nonsing_inv _ hdet,
            Matrix.mul_one]
      _ = Dc * d.S := by
          rw [h2, ← Matrix.mul_assoc, RespData.S, transpose_nonsing_inv, nonsing_inv_mul _ hdet',
            Matrix.one_mul]
  have hcomm : d.S * d.Qd = d.Qd * d.S := by
    have e1 : d.S * (1 - d.Qd) = 1 := nonsing_inv_mul _ hdet
    have e2 : (1 - d.Qd) * d.S = 1 := mul_nonsing_inv _ hdet
    rw [Matrix.mul_sub, Matrix.mul_one] at e1
    rw [Matrix.sub_mul, Matrix.one_mul] at e2
    exact sub_right_injective (e1.trans e2.symm)
  have h4 : Dc * (d.S * d.Qd) = (d.S * d.Qd)ᵀ * Dc := by
    rw [← Matrix.mul_assoc, ← h3, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ← transpose_mul,
      ← hcomm]
  have h5 : d.mass x * ‖(d.S * d.Qd) x z‖ = d.mass z * ‖(d.S * d.Qd) z x‖ := by
    have e := congrArg norm (congrFun (congrFun h4 x) z)
    rw [diagonal_mul, mul_diagonal, transpose_apply, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (hc x).le, Real.norm_of_nonneg (hc z).le] at e
    linarith
  have h6 : ∀ a b, ‖d.u a b‖ = ‖(d.S * d.Qd) b a‖ / (Real.sqrt d.m * Real.sqrt (d.mass a)) :=
    fun a b => by
      simp only [RespData.u, Pi.neg_apply, mulVec, dotProduct, RespData.Zdir, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Real.sqrt_mul hm.le, mul_one_div]
  have hsx := Real.sqrt_pos.2 (hc x)
  have hsz := Real.sqrt_pos.2 (hc z)
  have hsm := Real.sqrt_pos.2 hm
  have ex := Real.mul_self_sqrt (hc x).le
  have ez := Real.mul_self_sqrt (hc z).le
  rw [h6, h6, mul_div_assoc', mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
  rw [← ex, ← ez] at h5
  linear_combination (-Real.sqrt d.m) * h5

/-- (21.7) [tr:insert] at a state: `‖V_ω‖ ≤ ω(b + δ√r + 2√(rσ) + σ)` for the row bound
`Σ_z|(C_ω)_xz|² ≤ rKc_x`, `|v| ≤ b`, `Σ_j|u(j)_x|² ≤ σ` and `ω − 1 ≤ ωδ`. The four summands are the
field, the bare contraction minus `diag(ν/y)`, the two crossed contractions and the `U, U` term. -/
private theorem tg_insert (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hc : ∀ x, 0 < d.mass x) (hν : ∀ x, d.ν x = d.G x x)
    (hsym : ∀ x z, d.C z x = d.C x z) (hdet : IsUnit (1 - d.Qd).det)
    (hCrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x) {w r b σ δ : ℝ} (hw : 1 ≤ w) (hr : 0 ≤ r)
    (hb : 0 ≤ b) (hσ : 0 ≤ σ) (hδ : 0 ≤ δ) (hwδ : w - 1 ≤ w * δ)
    (hsymW : ∀ x z, passiveC d.C w z x = passiveC d.C w x z)
    (hop : OpNormLe (passiveC d.C w) w⁻¹)
    (hWC : passiveC d.C w - d.C = (Complex.I * ((w - 1 : ℝ) : ℂ)) • (passiveC d.C w * d.C))
    (hrow : ∀ x, ∑ z, ‖passiveC d.C w x z‖ ^ 2 ≤ r * (d.m * d.mass x))
    (hv : ∀ x, ‖d.v x‖ ≤ b) (hu : ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ σ) :
    OpNormLe (trGen_V d w) (w * (b + δ * Real.sqrt r + 2 * Real.sqrt (r * σ) + σ)) := by
  have hw0 : 0 < w := by linarith
  set W := passiveC d.C w with hW
  have hKc : ∀ x, 0 < d.m * d.mass x := fun x => mul_pos hm (hc x)
  have hUσ : ∀ x, ∑ j, ‖trGen_U d w j x‖ ^ 2 ≤ w ^ 2 * σ := fun x => by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_)
      ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left (hu x) (sq_nonneg w)))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (tg_U_le hw _) 2
  -- the crossed kernel
  set Ex : Matrix (Site l) (Site l) ℂ := of fun x z => W x z * trGen_U d w x z *
    ((1 / Real.sqrt (d.m * d.mass x) : ℝ) : ℂ) with hEx
  set f1 : Site l → ℂ := fun x => d.v x + Complex.I * ((w - 1 : ℝ) : ℂ) * (((d.v x).im : ℝ) : ℂ)
    with hf1
  set f2 : Site l → ℂ := fun x => (W x x - d.C x x) / ((d.m * d.mass x : ℝ) : ℂ) with hf2
  have hsplit : trGen_V d w = diagonal f1 + diagonal f2 + (-Ex + -Exᵀ) +
      ∑ j, diagonal (trGen_U d w j) * W * diagonal (trGen_U d w j) := by
    ext x z
    have hsq : ((1 / Real.sqrt (d.m * d.mass x) : ℝ) : ℂ) *
        ((1 / Real.sqrt (d.m * d.mass x) : ℝ) : ℂ) = ((d.m * d.mass x : ℝ) : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (hKc x).le, one_div,
        Complex.ofReal_inv]
    have hνy : d.ν x / ((d.y x : ℝ) : ℂ) = d.C x x / ((d.m * d.mass x : ℝ) : ℂ) := by
      have hyx : ((d.y x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy x).ne'
      have hβ' : ((d.β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
      have hs : ((Real.sqrt (d.y x) : ℝ) : ℂ) * ((Real.sqrt (d.y x) : ℝ) : ℂ) =
          ((d.y x : ℝ) : ℂ) := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
      have e : d.m * d.mass x = d.β * d.y x ^ 2 := by
        simp only [RespData.mass, RespData.h]; field_simp
      rw [e, hν]
      simp only [RespData.C, of_apply]
      push_cast
      rw [div_eq_div_iff hyx (mul_ne_zero hβ' (pow_ne_zero 2 hyx))]
      linear_combination (-(d.β : ℂ) * d.G x x * (d.y x : ℂ)) * hs
    have hsum : ∀ x z, (∑ j, diagonal (fun x => d.Zdir j x - trGen_U d w j x) * W *
        diagonal (fun x => d.Zdir j x - trGen_U d w j x)) x z =
        (∑ j, d.Zdir j x * W x z * d.Zdir j z) - (∑ j, d.Zdir j x * W x z * trGen_U d w j z) -
          (∑ j, trGen_U d w j x * W x z * d.Zdir j z) +
          ∑ j, trGen_U d w j x * W x z * trGen_U d w j z := fun x z => by
      rw [Matrix.sum_apply, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_diagonal, diagonal_mul]
      ring
    have hZ1 : ∑ j, d.Zdir j x * W x z * trGen_U d w j z = Ex x z := by
      simp only [RespData.Zdir, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        hEx, of_apply]
      ring
    have hZ2 : ∑ j, trGen_U d w j x * W x z * d.Zdir j z = Ex z x := by
      simp only [RespData.Zdir, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        hEx, of_apply]
      rw [hsymW x z]
      ring
    have hUU : (∑ j, diagonal (trGen_U d w j) * W * diagonal (trGen_U d w j)) x z =
        ∑ j, trGen_U d w j x * W x z * trGen_U d w j z := by
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_diagonal, diagonal_mul]
    simp only [trGen_V, Matrix.add_apply, Matrix.neg_apply, transpose_apply]
    rw [← hW, hsum, hZ1, hZ2, hUU]
    by_cases hxz : x = z
    · subst hxz
      have hZZ : ∑ j, d.Zdir j x * W x x * d.Zdir j x = W x x / ((d.m * d.mass x : ℝ) : ℂ) := by
        simp only [RespData.Zdir, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
        rw [div_eq_mul_inv (W x x), ← hsq]
        ring
      rw [hZZ, diagonal_apply_eq, diagonal_apply_eq, diagonal_apply_eq, hνy, hf1, hf2]
      ring
    · have hZZ : ∑ j, d.Zdir j x * W x z * d.Zdir j z = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        simp only [RespData.Zdir]
        by_cases h1 : x = j
        · have h2 : z ≠ j := fun h => hxz (h1.trans h.symm)
          simp [h2]
        · simp [h1]
      rw [hZZ, diagonal_apply_ne _ hxz, diagonal_apply_ne _ hxz, diagonal_apply_ne _ hxz]
      ring
  have hdiag : ∀ (f : Site l → ℂ) {t : ℝ}, 0 ≤ t → (∀ x, ‖f x‖ ≤ t) → OpNormLe (diagonal f) t :=
    fun f t ht hf y => by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [mulVec_diagonal, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf a) 2) (sq_nonneg _)
  -- the field
  have hF : OpNormLe (diagonal f1) (w * b) := hdiag _ (by positivity) fun x =>
    (tg_U_le hw _).trans (mul_le_mul_of_nonneg_left (hv x) hw0.le)
  -- the bare contraction minus `diag(ν/y)`
  have hB : OpNormLe (diagonal f2) (w * (δ * Real.sqrt r)) := hdiag _ (by positivity) fun x => by
    have e1 : W x x - d.C x x = Complex.I * ((w - 1 : ℝ) : ℂ) * ∑ k, W x k * d.C k x := by
      have := congrFun (congrFun hWC x) x
      rwa [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul] at this
    have e2 : ‖∑ k, W x k * d.C k x‖ ≤ Real.sqrt r * (d.m * d.mass x) := by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul]
      refine (tg_cs (B := d.m * d.mass x) _ _ _ (hrow x) (le_of_eq ?_)).trans (le_of_eq ?_)
      · rw [← hCrow x]
        exact Finset.sum_congr rfl fun k _ => by rw [hsym]
      · rw [mul_assoc, Real.sqrt_mul hr, Real.sqrt_mul_self (hKc x).le]
    rw [hf2, norm_div, Complex.norm_real, Real.norm_of_nonneg (hKc x).le, div_le_iff₀ (hKc x), e1,
      norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    calc (w - 1) * ‖∑ k, W x k * d.C k x‖ ≤ w * δ * (Real.sqrt r * (d.m * d.mass x)) :=
          mul_le_mul hwδ e2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  -- the crossed contractions
  have hsc : ∀ x, 0 < Real.sqrt (d.mass x) := fun x => Real.sqrt_pos.2 (hc x)
  have hsm : 0 < Real.sqrt d.m := Real.sqrt_pos.2 hm
  have hkey : ∀ x, ∑ z, ‖W x z‖ * ‖d.u z x‖ ≤
      Real.sqrt (r * σ) * (Real.sqrt d.m * Real.sqrt (d.mass x)) := fun x => by
    refine (tg_cs _ _ _ (hrow x) (hu x)).trans (le_of_eq ?_)
    rw [← Real.sqrt_mul hm.le, ← Real.sqrt_mul (mul_nonneg hr hσ)]
    congr 1
    ring
  have hE1 : ∀ x z, ‖Ex x z‖ ≤ w / Real.sqrt d.m * (‖W x z‖ * ‖d.u x z‖ / Real.sqrt (d.mass x)) :=
    fun x z => by
      have := hsc x
      rw [hEx, of_apply, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Real.sqrt_mul hm.le]
      have h1 := mul_le_mul_of_nonneg_left (tg_U_le hw (d.u x z)) (norm_nonneg (W x z))
      calc _ ≤ ‖W x z‖ * (w * ‖d.u x z‖) * (1 / (Real.sqrt d.m * Real.sqrt (d.mass x))) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = _ := by field_simp
  have hE : OpNormLe Ex (w * Real.sqrt (r * σ)) := by
    refine tg_schur _ (fun x => Real.sqrt (d.mass x)) _ (by positivity) hsc hE1 (fun x => ?_)
      fun z => ?_
    · have e : ∑ z, w / Real.sqrt d.m * (‖W x z‖ * ‖d.u x z‖ / Real.sqrt (d.mass x)) *
          Real.sqrt (d.mass z) = w / Real.sqrt d.m * ∑ z, ‖W x z‖ * ‖d.u z x‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        have h1 := tg_u_symm d hm hy hc hsym hdet x z
        have := hsc x
        field_simp
        linear_combination ‖W x z‖ * h1
      rw [e]
      refine (mul_le_mul_of_nonneg_left (hkey x) (by positivity)).trans (le_of_eq ?_)
      field_simp
    · have e : ∑ x, w / Real.sqrt d.m * (‖W x z‖ * ‖d.u x z‖ / Real.sqrt (d.mass x)) *
          Real.sqrt (d.mass x) = w / Real.sqrt d.m * ∑ x, ‖W z x‖ * ‖d.u x z‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have := hsc x
        rw [hsymW x z]
        field_simp
      rw [e]
      refine (mul_le_mul_of_nonneg_left (hkey z) (by positivity)).trans (le_of_eq ?_)
      field_simp
  have hneg : ∀ {M : Matrix (Site l) (Site l) ℂ} {t : ℝ}, OpNormLe M t → OpNormLe (-M) t :=
    fun {M t} h y => by simpa [neg_mulVec] using h y
  have hET : OpNormLe Exᵀ (w * Real.sqrt (r * σ)) := loc_op_T hE
  have hUU := tg_sum_sand hop (trGen_U d w) (by positivity) hUσ
  rw [hsplit]
  have hfin := tg_op_add (by positivity) (by positivity) (tg_op_add (by positivity) (by positivity)
    (tg_op_add (by positivity) (by positivity) hF hB)
    (tg_op_add (by positivity) (by positivity) (hneg hE) (hneg hET))) hUU
  refine tg_op_mono (by positivity) (le_of_eq ?_) hfin
  field_simp
  ring

end Contractions

/-! ### The drift on sets and in norm -/

section Drift

/-- `A_Z = C_ω[Z(j)]C_ω`, `A_U = C_ω[U(j)]C_ω` and `N(j) = −A_Z + A_U`. -/
private theorem tg_N_split (d : RespData l) (w : ℝ) (j x z : Site l) :
    trGen_N d w j x z = (passiveC d.C w * diagonal (trGen_U d w j) * passiveC d.C w) x z -
      (passiveC d.C w * diagonal (d.Zdir j) * passiveC d.C w) x z := by
  rw [trGen_N, Matrix.neg_apply, loc_mdm, loc_mdm, loc_mdm, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- `|(A_Z(j))_xz|² = |W_xj|²|W_jz|²/(Kc_j)`. -/
private theorem tg_AZ (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (W : Matrix (Site l) (Site l) ℂ) (j x z : Site l) :
    (W * diagonal (d.Zdir j) * W) x z =
      W x j * W j z * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) ∧
    ‖(W * diagonal (d.Zdir j) * W) x z‖ ^ 2 =
      ‖W x j‖ ^ 2 * ‖W j z‖ ^ 2 / (d.m * d.mass j) := by
  have e : (W * diagonal (d.Zdir j) * W) x z =
      W x j * W j z * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) := by
    rw [loc_mdm]
    simp only [RespData.Zdir, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  refine ⟨e, ?_⟩
  rw [e, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
    mul_pow, div_pow, Real.sq_sqrt (mul_pos hm (hc j)).le]
  ring

/-- `Σ_{j,z}|A_Z|² ≤ r²Kc_x` and `Σ_{j,z}|A_U|² ≤ σrKc_x`. -/
private theorem tg_rows (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x) {w r σ : ℝ}
    (hw : 1 ≤ w) (hr : 0 ≤ r) (hsymW : ∀ x z, passiveC d.C w z x = passiveC d.C w x z)
    (hop : OpNormLe (passiveC d.C w) w⁻¹)
    (hrow : ∀ x, ∑ z, ‖passiveC d.C w x z‖ ^ 2 ≤ r * (d.m * d.mass x))
    (hσ : 0 ≤ σ) (hu : ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ σ) (x : Site l) :
    ∑ z, ∑ j, ‖(passiveC d.C w * diagonal (d.Zdir j) * passiveC d.C w) x z‖ ^ 2 ≤
      r ^ 2 * (d.m * d.mass x) ∧
    ∑ z, ∑ j, ‖(passiveC d.C w * diagonal (trGen_U d w j) * passiveC d.C w) x z‖ ^ 2 ≤
      σ * r * (d.m * d.mass x) := by
  have hw0 : 0 < w := by linarith
  set W := passiveC d.C w with hW
  have hKc : ∀ x, 0 < d.m * d.mass x := fun x => mul_pos hm (hc x)
  constructor
  · calc _ = ∑ j, ‖W x j‖ ^ 2 * ((∑ z, ‖W j z‖ ^ 2) / (d.m * d.mass j)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [(tg_AZ d hm hc W j x z).2]
          ring
      _ ≤ ∑ j, ‖W x j‖ ^ 2 * r := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          ((div_le_iff₀ (hKc j)).2 (hrow j)) (sq_nonneg _)
      _ ≤ r * (d.m * d.mass x) * r := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hrow x) hr
      _ = _ := by ring
  · have h1 : ∀ j, ∑ z, ‖(W * diagonal (trGen_U d w j) * W) x z‖ ^ 2 ≤
        w⁻¹ ^ 2 * ∑ k, ‖W x k‖ ^ 2 * (w ^ 2 * ‖d.u j k‖ ^ 2) := fun j => by
      have h := hop (fun k => W x k * trGen_U d w j k)
      refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun k _ => ?_) (sq_nonneg _)))
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [loc_mdm]
        simp only [mulVec, dotProduct]
        congr 2
        exact Finset.sum_congr rfl fun k _ => by rw [hsymW k b]; ring
      · rw [norm_mul, mul_pow, ← mul_pow w]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (tg_U_le hw _) 2)
          (sq_nonneg _)
    calc _ ≤ ∑ j, w⁻¹ ^ 2 * ∑ k, ‖W x k‖ ^ 2 * (w ^ 2 * ‖d.u j k‖ ^ 2) := by
          rw [Finset.sum_comm]
          exact Finset.sum_le_sum fun j _ => h1 j
      _ = ∑ k, ‖W x k‖ ^ 2 * ∑ j, ‖d.u j k‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          field_simp
      _ ≤ ∑ k, ‖W x k‖ ^ 2 * σ :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hu k) (sq_nonneg _)
      _ ≤ r * (d.m * d.mass x) * σ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hrow x) hσ
      _ = _ := by ring

/-- `‖𝒦_ω‖ ≤ r`, by the Schur test with weights `√c`. -/
private theorem tg_K_op (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    {W : Matrix (Site l) (Site l) ℂ} {r : ℝ} (hr : 0 ≤ r) (hsymW : ∀ x z, W z x = W x z)
    (hrow : ∀ x, ∑ z, ‖W x z‖ ^ 2 ≤ r * (d.m * d.mass x)) : opNorm (gammaC d W) ≤ r := by
  refine (tg_opNorm_iff hr).2 ?_
  have hsc : ∀ x, 0 < Real.sqrt (d.mass x) := fun x => Real.sqrt_pos.2 (hc x)
  have hR : ∀ x, ∑ z, ‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z)) *
      Real.sqrt (d.mass z) ≤ r * Real.sqrt (d.mass x) := fun x => by
    have e : ∑ z, ‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z)) * Real.sqrt (d.mass z) =
        (∑ z, ‖W x z‖ ^ 2) / (d.m * Real.sqrt (d.mass x)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      have := hsc x
      have := hsc z
      rw [Real.sqrt_mul (hc x).le]
      field_simp
    have hx := hsc x
    rw [e, div_le_iff₀ (by positivity)]
    refine (hrow x).trans (le_of_eq ?_)
    have := Real.mul_self_sqrt (hc x).le
    linear_combination (-(r * d.m)) * this
  refine tg_schur (fun x z => ‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z)))
    (fun x => Real.sqrt (d.mass x)) r hr hsc (fun x z => ?_) hR fun z => ?_
  · rw [gammaC, of_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (hR z)
    rw [hsymW z x, mul_comm (d.mass x)]

/-- The remaining pairings of (21.8) [tr:drift]: `‖E_sΓ_c(−A_Z + A_U) − 𝒦_ω²‖ ≤ 2√σ r^{3/2} + σr`,
by the Schur test with weights `√c`. -/
private theorem tg_rest (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x) {w r σ : ℝ}
    (hw : 1 ≤ w) (hr : 0 ≤ r) (hsymW : ∀ x z, passiveC d.C w z x = passiveC d.C w x z)
    (hop : OpNormLe (passiveC d.C w) w⁻¹)
    (hrow : ∀ x, ∑ z, ‖passiveC d.C w x z‖ ^ 2 ≤ r * (d.m * d.mass x))
    (hσ : 0 ≤ σ) (hu : ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ σ) :
    opNorm (of fun x z => (∑ j, trGen_N d w j x z * starRingEnd ℂ (trGen_N d w j x z)) /
        ((d.m * Real.sqrt (d.mass x * d.mass z) : ℝ) : ℂ) -
      (gammaC d (passiveC d.C w) * gammaC d (passiveC d.C w)) x z) ≤
      2 * (r * Real.sqrt (σ * r)) + σ * r := by
  set W := passiveC d.C w with hW
  have hKc : ∀ x, 0 < d.m * d.mass x := fun x => mul_pos hm (hc x)
  have hsc : ∀ x, 0 < Real.sqrt (d.mass x) := fun x => Real.sqrt_pos.2 (hc x)
  set AZ : Site l → Matrix (Site l) (Site l) ℂ := fun j => W * diagonal (d.Zdir j) * W with hAZ
  set AU : Site l → Matrix (Site l) (Site l) ℂ := fun j => W * diagonal (trGen_U d w j) * W with hAU
  have hsq : ∀ (z : ℂ), z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.mul_conj', Complex.ofReal_pow]
  -- `𝒦² = E_sΓ_c(A_Z)`
  have hKK : ∀ x z, (gammaC d W * gammaC d W) x z =
      ((∑ j, ‖AZ j x z‖ ^ 2 : ℝ) : ℂ) / ((d.m * Real.sqrt (d.mass x * d.mass z) : ℝ) : ℂ) :=
    fun x z => by
      rw [Matrix.mul_apply, ← Complex.ofReal_div, Finset.sum_div, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [gammaC, of_apply, of_apply, ← Complex.ofReal_mul, (tg_AZ d hm hc W j x z).2]
      congr 1
      have h1 := hsc x
      have h2 := hsc z
      have h3 := hsc j
      have h4 := Real.mul_self_sqrt (hc j).le
      rw [Real.sqrt_mul (hc x).le, Real.sqrt_mul (hc x).le, Real.sqrt_mul (hc j).le]
      rw [show d.m * d.mass j = d.m * (Real.sqrt (d.mass j) * Real.sqrt (d.mass j)) by rw [h4]]
      field_simp
  set S : Site l → Site l → ℝ := fun x z =>
    (∑ j, (2 * (‖AZ j x z‖ * ‖AU j x z‖) + ‖AU j x z‖ ^ 2)) /
      (d.m * Real.sqrt (d.mass x * d.mass z)) with hS
  have hdom : ∀ x z, ‖(∑ j, trGen_N d w j x z * starRingEnd ℂ (trGen_N d w j x z)) /
        ((d.m * Real.sqrt (d.mass x * d.mass z) : ℝ) : ℂ) - (gammaC d W * gammaC d W) x z‖ ≤
      S x z := fun x z => by
    rw [hKK, ← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    simp only [hsq]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [tg_N_split]
    change |‖AU j x z - AZ j x z‖ ^ 2 - ‖AZ j x z‖ ^ 2| ≤ _
    have h1 := norm_sub_le (AU j x z) (AZ j x z)
    have h2 := norm_sub_norm_le (AZ j x z) (AU j x z)
    rw [norm_sub_rev] at h2
    have h3 := norm_nonneg (AU j x z - AZ j x z)
    have h4 := norm_nonneg (AU j x z)
    have h5 := norm_nonneg (AZ j x z)
    rw [abs_le]
    constructor <;> nlinarith
  have hsymA : ∀ (η : Site l → ℂ) x z, (W * diagonal η * W) z x = (W * diagonal η * W) x z :=
    fun η x z => by
      rw [loc_mdm, loc_mdm]
      exact Finset.sum_congr rfl fun k _ => by rw [hsymW k z, hsymW x k]; ring
  have ht : 0 ≤ 2 * (r * Real.sqrt (σ * r)) + σ * r := by positivity
  have hR : ∀ x, ∑ z, S x z * Real.sqrt (d.mass z) ≤
      (2 * (r * Real.sqrt (σ * r)) + σ * r) * Real.sqrt (d.mass x) := fun x => by
    have e : ∑ z, S x z * Real.sqrt (d.mass z) =
        (2 * (∑ z, ∑ j, ‖AZ j x z‖ * ‖AU j x z‖) + ∑ z, ∑ j, ‖AU j x z‖ ^ 2) /
          (d.m * Real.sqrt (d.mass x)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      have := hsc x
      have := hsc z
      rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
      simp only
      rw [Real.sqrt_mul (hc x).le]
      field_simp
    obtain ⟨hZ, hU⟩ := tg_rows d hm hc hw hr hsymW hop hrow hσ hu x
    have hcr : ∑ z, ∑ j, ‖AZ j x z‖ * ‖AU j x z‖ ≤ r * Real.sqrt (σ * r) * (d.m * d.mass x) := by
      have h1 := tg_cs (Finset.univ : Finset (Site l × Site l))
        (fun q => ‖AZ q.2 x q.1‖) (fun q => ‖AU q.2 x q.1‖)
        (A := r ^ 2 * (d.m * d.mass x)) (B := σ * r * (d.m * d.mass x))
        (by rw [Fintype.sum_prod_type]; exact hZ) (by rw [Fintype.sum_prod_type]; exact hU)
      rw [Fintype.sum_prod_type] at h1
      refine h1.trans (le_of_eq ?_)
      rw [show r ^ 2 * (d.m * d.mass x) * (σ * r * (d.m * d.mass x)) =
        (r * (d.m * d.mass x)) ^ 2 * (σ * r) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (mul_nonneg hr (hKc x).le)]
      ring
    have hx := hsc x
    rw [e, div_le_iff₀ (by positivity)]
    calc _ ≤ 2 * (r * Real.sqrt (σ * r) * (d.m * d.mass x)) + σ * r * (d.m * d.mass x) := by
          gcongr
      _ = _ := by
          have := Real.mul_self_sqrt (hc x).le
          linear_combination (-(2 * (r * Real.sqrt (σ * r)) + σ * r) * d.m) * this
  refine (tg_opNorm_iff ht).2 (tg_schur S (fun x => Real.sqrt (d.mass x)) _ ht hsc
    (fun x z => ?_) hR fun z => ?_)
  · rw [of_apply]
    exact hdom x z
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (hR z)
    simp only [hS]
    rw [mul_comm (d.mass x)]
    congr 2
    exact Finset.sum_congr rfl fun j _ => by
      rw [show AZ j x z = AZ j z x from hsymA _ z x, show AU j x z = AU j z x from hsymA _ z x]

/-- Pairing the drift with `C_ω` on `S`: `‖1_S[2 Re(AC̄_ω)/(K√(cc))]1_S‖ ≤ 2τ𝒩_S(C_ω)²` when
`𝒩_S(A)² ≤ τ²𝒩_S(C_ω)²` (Cauchy–Schwarz, §21.2). -/
private theorem tg_pair (d : RespData l) (hm : 0 < d.m) (A W : Matrix (Site l) (Site l) ℂ)
    (S : Finset (Site l)) {τ : ℝ} (hτ : 0 ≤ τ)
    (hA : setSemiSq d S S A ≤ τ ^ 2 * setSemiSq d S S W) :
    opNorm (restr S * (of fun x z => (A x z * starRingEnd ℂ (W x z) +
      W x z * starRingEnd ℂ (A x z)) / ((d.m * Real.sqrt (d.mass x * d.mass z) : ℝ) : ℂ)) *
        restr S) ≤ 2 * τ * setSemiSq d S S W := by
  set T : Matrix (Site l) (Site l) ℂ := of fun x z => (A x z * starRingEnd ℂ (W x z) +
      W x z * starRingEnd ℂ (A x z)) / ((d.m * Real.sqrt (d.mass x * d.mass z) : ℝ) : ℂ) with hT
  have hn := tg_opNorm_nonneg (restr S * gammaC d W * restr S)
  -- a positive parameter
  have key : ∀ a : ℝ, 0 < a → τ ≤ a →
      opNorm (restr S * T * restr S) ≤ 2 * a * setSemiSq d S S W := fun a ha hτa => by
    have hent : ∀ (M : Matrix (Site l) (Site l) ℂ) x z, (restr S * M * restr S) x z =
        (if x ∈ S then 1 else 0) * M x z * (if z ∈ S then 1 else 0) := fun M x z => by
      rw [restr, mul_diagonal, diagonal_mul]
    have h1 : opNorm (restr S * T * restr S) ≤
        opNorm (((a⁻¹ : ℝ) : ℂ) • (restr S * gammaC d A * restr S) +
          ((a : ℝ) : ℂ) • (restr S * gammaC d W * restr S)) := by
      have hP : ∀ x z, 0 ≤ d.m * Real.sqrt (d.mass x * d.mass z) := fun x z => by positivity
      refine tg_opNorm_dom (fun x z => ?_) fun x z => ?_
      · rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, hent, hent, hent]
        by_cases hx : x ∈ S <;> by_cases hz : z ∈ S <;> simp only [hx, hz, ite_true, ite_false,
          one_mul, mul_one, zero_mul, mul_zero, norm_zero, smul_zero, add_zero, Complex.zero_re,
          le_refl]
        rw [hT, of_apply, gammaC, gammaC, of_apply, of_apply, smul_eq_mul, smul_eq_mul,
          ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re,
          norm_div, Complex.norm_real, Real.norm_of_nonneg (hP x z), mul_div_assoc', mul_div_assoc',
          ← add_div]
        refine div_le_div_of_nonneg_right ?_ (hP x z)
        have h2 : ‖A x z * starRingEnd ℂ (W x z) + W x z * starRingEnd ℂ (A x z)‖ ≤
            2 * (‖A x z‖ * ‖W x z‖) := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
          ring
        refine h2.trans ?_
        have h3 : a⁻¹ * ‖A x z‖ ^ 2 + a * ‖W x z‖ ^ 2 - 2 * (‖A x z‖ * ‖W x z‖) =
            a⁻¹ * (‖A x z‖ - a * ‖W x z‖) ^ 2 := by
          field_simp
          ring
        have h4 : 0 ≤ a⁻¹ * (‖A x z‖ - a * ‖W x z‖) ^ 2 := by positivity
        linarith
      · rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, hent, hent, gammaC, gammaC,
          of_apply, of_apply]
        by_cases hx : x ∈ S <;> by_cases hz : z ∈ S <;> simp only [hx, hz, ite_true, ite_false,
          one_mul, mul_one, zero_mul, mul_zero, smul_zero, add_zero, Complex.zero_im]
        rw [smul_eq_mul, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          ← Complex.ofReal_add, Complex.ofReal_im]
    have hsm : ∀ (b : ℝ) (M : Matrix (Site l) (Site l) ℂ), 0 ≤ b →
        opNorm (((b : ℝ) : ℂ) • M) = b * opNorm M := fun b M hb => by
      open scoped Matrix.Norms.L2Operator in
      rw [lateSmoothSteps_opNorm_eq, lateSmoothSteps_opNorm_eq, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hb]
    refine h1.trans ((tg_opNorm_add _ _).trans ?_)
    rw [hsm _ _ (inv_nonneg.2 ha.le), hsm _ _ ha.le]
    change a⁻¹ * setSemiSq d S S A + a * setSemiSq d S S W ≤ _
    have hn' : 0 ≤ setSemiSq d S S W := hn
    have h5 : a⁻¹ * setSemiSq d S S A ≤ a * setSemiSq d S S W := by
      rw [inv_mul_le_iff₀ ha]
      refine hA.trans ?_
      rw [← mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hτ hτa 2) hn'
    linarith
  have hn' : 0 ≤ setSemiSq d S S W := hn
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h6 : 0 < ε / (2 * (setSemiSq d S S W + 1)) := by positivity
  refine (key (τ + ε / (2 * (setSemiSq d S S W + 1))) (by linarith) (by linarith)).trans ?_
  have h7 : 2 * (ε / (2 * (setSemiSq d S S W + 1))) * setSemiSq d S S W ≤ ε := by
    rw [show 2 * (ε / (2 * (setSemiSq d S S W + 1))) * setSemiSq d S S W =
      ε * (setSemiSq d S S W / (setSemiSq d S S W + 1)) by field_simp]
    refine mul_le_of_le_one_right hε.le ((div_le_one (by linarith)).2 (by linarith))
  linarith

end Drift

/-! ### The bracket -/

section Bracket

/-- Hölder's inequality for the pairing of `‖·‖_{4/3,c}` and `‖·‖_{4,c}`. -/
private theorem tg_holder {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (u v : Site l → ℂ) :
    ∑ a, ‖u a‖ * ‖v a‖ ≤ wNorm (4 / 3) c u * wNorm 4 c v := by
  have hpq : (4 / 3 : ℝ).HolderConjugate 4 := ⟨by norm_num, by norm_num, by norm_num⟩
  have hp : (0 : ℝ) < 4 / 3 := by norm_num
  have hq : (0 : ℝ) < 4 := by norm_num
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (f := fun a => c a ^ ((1 : ℝ) / (4 / 3) - 1 / 2) * ‖u a‖)
    (g := fun a => c a ^ ((1 : ℝ) / 4 - 1 / 2) * ‖v a‖)
    (fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _))
    (fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _))
  have e : ∀ a, (c a ^ ((1 : ℝ) / (4 / 3) - 1 / 2) * ‖u a‖) *
      (c a ^ ((1 : ℝ) / 4 - 1 / 2) * ‖v a‖) = ‖u a‖ * ‖v a‖ := fun a => by
    have : c a ^ ((1 : ℝ) / (4 / 3) - 1 / 2) * c a ^ ((1 : ℝ) / 4 - 1 / 2) = 1 := by
      rw [← Real.rpow_add (hc a)]
      have : (1 : ℝ) / (4 / 3) - 1 / 2 + ((1 : ℝ) / 4 - 1 / 2) = 0 := by norm_num
      rw [this, Real.rpow_zero]
    calc _ = (c a ^ ((1 : ℝ) / (4 / 3) - 1 / 2) * c a ^ ((1 : ℝ) / 4 - 1 / 2)) *
          (‖u a‖ * ‖v a‖) := by ring
      _ = _ := by rw [this, one_mul]
  have ep : ∀ (r : ℝ) (y : Site l → ℂ) (a : Site l), 0 < r →
      (c a ^ ((1 : ℝ) / r - 1 / 2) * ‖y a‖) ^ r = c a ^ (1 - r / 2) * ‖y a‖ ^ r :=
    fun r y a hr => by
      rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _),
        ← Real.rpow_mul (hc a).le]
      congr 2
      field_simp
  simp only [e, ep (4 / 3) u _ hp, ep 4 v _ hq] at h
  exact h

/-- `‖C_ω‖²_{2→4,c} ≤ ‖N_ω‖_mix/ω`, by duality from `C_ωC_ω* = N_ω/ω` (§21.2). -/
private theorem tg_mix {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {W N : Matrix (Site l) (Site l) ℂ}
    {w M : ℝ} (hw : 0 < w) (hM : 0 ≤ M) (hNW : N = (w : ℂ) • (W * Wᴴ)) (hN : MixLe c N M)
    (y : Site l → ℂ) :
    ∑ a, ‖(W *ᵥ y) a‖ ^ 4 / c a ≤ (M / w * ∑ a, ‖y a‖ ^ 2) ^ 2 := by
  set z := W *ᵥ y with hz
  set T : ℝ := ∑ a, ‖z a‖ ^ 4 / c a with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a).le
  have hY0 : 0 ≤ ∑ a, ‖y a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  set h : Site l → ℂ := fun a => ((‖z a‖ ^ 2 / c a : ℝ) : ℂ) * z a with hh
  have hh43 : wNorm (4 / 3) c h = T ^ ((3 : ℝ) / 4) := by
    unfold wNorm
    rw [show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have hca := hc a
    have hn : ‖h a‖ = ‖z a‖ ^ 3 / c a := by
      simp only [hh, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (sq_nonneg ‖z a‖) hca.le)]
      ring
    rw [hn, Real.div_rpow (by positivity) hca.le]
    have e1 : (‖z a‖ ^ 3) ^ ((4 : ℝ) / 3) = ‖z a‖ ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    have e2 : c a ^ ((4 : ℝ) / 3) = c a ^ ((1 : ℝ) / 3) * c a := by
      rw [← Real.rpow_add_one hca.ne']
      norm_num
    rw [e1, e2, show (1 : ℝ) - 4 / 3 / 2 = 1 / 3 by norm_num]
    have : 0 < c a ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hca _
    field_simp
  -- `T = ⟨W*h, y⟩`
  have h1 : (T : ℂ) = star (Wᴴ *ᵥ h) ⬝ᵥ y := by
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, ← hz, hT]
    simp only [dotProduct, Pi.star_apply, hh]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    have : star (((‖z a‖ : ℂ) ^ 2 / (c a : ℂ)) * z a) * z a =
        (‖z a‖ : ℂ) ^ 2 / (c a : ℂ) * ((starRingEnd ℂ) (z a) * z a) := by
      rw [Complex.star_def, map_mul, map_div₀, map_pow, Complex.conj_ofReal, Complex.conj_ofReal]
      ring
    rw [this, Complex.conj_mul']
    ring
  -- `‖W*h‖² = ⟨h, N h⟩/ω`
  have h2 : ((∑ a, ‖(Wᴴ *ᵥ h) a‖ ^ 2 : ℝ) : ℂ) = (w : ℂ)⁻¹ * (star h ⬝ᵥ (N *ᵥ h)) := by
    have e : ((∑ a, ‖(Wᴴ *ᵥ h) a‖ ^ 2 : ℝ) : ℂ) = star (Wᴴ *ᵥ h) ⬝ᵥ (Wᴴ *ᵥ h) := by
      push_cast
      exact Finset.sum_congr rfl fun a _ => by
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
    have hw0 : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw.ne'
    rw [e, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, hNW,
      smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]
  have h3 : ∑ a, ‖(Wᴴ *ᵥ h) a‖ ^ 2 ≤ M / w * (T ^ ((3 : ℝ) / 4)) ^ 2 := by
    have h30 : 0 ≤ ∑ a, ‖(Wᴴ *ᵥ h) a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    have e := congrArg norm h2
    rw [Complex.norm_real, Real.norm_of_nonneg h30, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hw.le] at e
    rw [e]
    have h31 : ‖star h ⬝ᵥ (N *ᵥ h)‖ ≤ T ^ ((3 : ℝ) / 4) * (M * T ^ ((3 : ℝ) / 4)) := by
      calc ‖star h ⬝ᵥ (N *ᵥ h)‖ ≤ ∑ a, ‖h a‖ * ‖(N *ᵥ h) a‖ := by
            refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
            rw [norm_mul, Pi.star_apply, norm_star]
        _ ≤ _ := tg_holder hc _ _
        _ ≤ _ := by
            have := hN h
            rw [hh43] at this ⊢
            exact mul_le_mul_of_nonneg_left this (Real.rpow_nonneg hT0 _)
    calc _ ≤ w⁻¹ * (T ^ ((3 : ℝ) / 4) * (M * T ^ ((3 : ℝ) / 4))) :=
          mul_le_mul_of_nonneg_left h31 (inv_nonneg.2 hw.le)
      _ = _ := by ring
  have h4 : T ≤ Real.sqrt (M / w * (T ^ ((3 : ℝ) / 4)) ^ 2 * ∑ a, ‖y a‖ ^ 2) := by
    have e := congrArg norm h1
    rw [Complex.norm_real, Real.norm_of_nonneg hT0] at e
    calc T = _ := e
      _ ≤ ∑ a, ‖(Wᴴ *ᵥ h) a‖ * ‖y a‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
          rw [norm_mul, Pi.star_apply, norm_star]
      _ ≤ _ := tg_cs _ _ _ h3 le_rfl
  have hMw : 0 ≤ M / w := div_nonneg hM hw.le
  have h5 : T ^ 2 ≤ M / w * (T ^ ((3 : ℝ) / 4)) ^ 2 * ∑ a, ‖y a‖ ^ 2 := by
    have := pow_le_pow_left₀ hT0 h4 2
    rwa [Real.sq_sqrt (by positivity)] at this
  rcases hT0.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · have e1 : (T ^ ((3 : ℝ) / 4)) ^ 2 * T ^ ((1 : ℝ) / 2) = T ^ 2 := by
      rw [← Real.rpow_natCast (T ^ ((3 : ℝ) / 4)) 2, ← Real.rpow_mul h0.le, ← Real.rpow_add h0,
        ← Real.rpow_natCast T 2]
      norm_num
    have h34 : 0 < (T ^ ((3 : ℝ) / 4)) ^ 2 := by positivity
    have h6 : T ^ ((1 : ℝ) / 2) ≤ M / w * ∑ a, ‖y a‖ ^ 2 := by
      refine le_of_mul_le_mul_left ?_ h34
      rw [e1]
      refine h5.trans (le_of_eq (by ring))
    have h7 := pow_le_pow_left₀ (Real.rpow_nonneg h0.le _) h6 2
    rw [← Real.rpow_natCast (T ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul h0.le] at h7
    norm_num at h7
    exact h7

/-- The rows of `J₀`: `Σ_b|C_ab|⁴/c_b ≤ K²c_a²J₀`. -/
private theorem tg_Jrow (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a)
    (a : Site l) : ∑ b, ‖d.C a b‖ ^ 4 / d.mass b ≤ d.m ^ 2 * d.mass a ^ 2 * d.J 0 := by
  have hterm : ∀ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2 =
      ‖d.C a b‖ ^ 4 / d.mass b / (d.m ^ 2 * d.mass a ^ 2) := fun b => by
    have := (hc a).ne'
    have := (hc b).ne'
    have := hm.ne'
    rw [RespData.D, mul_zero, pow_zero, mul_one]
    field_simp
  have hJ : ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2 ≤ d.J 0 :=
    le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove a
  rw [Finset.sum_congr rfl fun b _ => hterm b, ← Finset.sum_div] at hJ
  have hpos : 0 < d.m ^ 2 * d.mass a ^ 2 := by
    have := hc a
    positivity
  rw [div_le_iff₀ hpos] at hJ
  linarith

omit [NeZero l] in
/-- `‖a + b‖⁴ ≤ 8‖a‖⁴ + 8‖b‖⁴`. -/
private theorem tg_pow4 (a b : ℂ) : ‖a + b‖ ^ 4 ≤ 8 * ‖a‖ ^ 4 + 8 * ‖b‖ ^ 4 := by
  have h1 := loc_sq_add a b
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ ^ 2 - ‖b‖ ^ 2)]

/-- The normalized rows of `C_ω`: `Σ_x|(C_ω)_jx|⁴/c_x ≤ (3(√J₀ + ωM)Kc_j)²` for
`M = ‖N_ω‖_mix`, from `C_ω = C + i(ω − 1)C_ωC` (§21.2). -/
private theorem tg_col (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hsym : ∀ x z, d.C z x = d.C x z) (hCrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x)
    {w M : ℝ} (hw : 1 ≤ w) (hM : 0 ≤ M)
    (hsymW : ∀ x z, passiveC d.C w z x = passiveC d.C w x z)
    (hWC : passiveC d.C w - d.C = (Complex.I * ((w - 1 : ℝ) : ℂ)) • (passiveC d.C w * d.C))
    (hmix : ∀ y : Site l → ℂ, ∑ a, ‖(passiveC d.C w *ᵥ y) a‖ ^ 4 / d.mass a ≤
      (M / w * ∑ a, ‖y a‖ ^ 2) ^ 2) (j : Site l) :
    ∑ x, ‖passiveC d.C w j x‖ ^ 4 / d.mass x ≤
      (3 * (Real.sqrt (d.J 0) + w * M) * (d.m * d.mass j)) ^ 2 := by
  have hw0 : 0 < w := by linarith
  set W := passiveC d.C w with hW
  have hKc : 0 < d.m * d.mass j := mul_pos hm (hc j)
  have hJ := tg_Jrow d hm hc j
  have hJ0 : 0 ≤ d.J 0 := by
    have h1 : 0 ≤ ∑ b, ‖d.C j b‖ ^ 4 / d.mass b :=
      Finset.sum_nonneg fun b _ => div_nonneg (by positivity) (hc b).le
    have h2 : 0 < d.m ^ 2 * d.mass j ^ 2 := by
      have := hc j
      positivity
    exact (mul_nonneg_iff_of_pos_left h2).1 (h1.trans hJ)
  have hmx := hmix fun k => d.C k j
  have hcol : ∑ k, ‖d.C k j‖ ^ 2 = d.m * d.mass j := by
    rw [← hCrow j]
    exact Finset.sum_congr rfl fun k _ => by rw [hsym]
  rw [hcol] at hmx
  have hent : ∀ x, W j x = d.C j x +
      Complex.I * ((w - 1 : ℝ) : ℂ) * (W *ᵥ fun k => d.C k j) x := fun x => by
    have := congrFun (congrFun hWC x) j
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
      sub_eq_iff_eq_add] at this
    rw [hsymW x j, this, hsym j x, add_comm]
    rfl
  have h1 : ∀ x, ‖W j x‖ ^ 4 / d.mass x ≤ 8 * (‖d.C j x‖ ^ 4 / d.mass x) +
      8 * (w ^ 4 * (‖(W *ᵥ fun k => d.C k j) x‖ ^ 4 / d.mass x)) := fun x => by
    have h2 : ‖W j x‖ ^ 4 ≤ 8 * ‖d.C j x‖ ^ 4 + 8 * (w ^ 4 * ‖(W *ᵥ fun k => d.C k j) x‖ ^ 4) := by
      rw [hent x]
      refine (tg_pow4 _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), mul_pow]
      have h3 : (w - 1) ^ 4 ≤ w ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
      gcongr
    calc _ ≤ (8 * ‖d.C j x‖ ^ 4 + 8 * (w ^ 4 * ‖(W *ᵥ fun k => d.C k j) x‖ ^ 4)) / d.mass x :=
          div_le_div_of_nonneg_right h2 (hc x).le
      _ = _ := by ring
  calc _ ≤ ∑ x, (8 * (‖d.C j x‖ ^ 4 / d.mass x) +
        8 * (w ^ 4 * (‖(W *ᵥ fun k => d.C k j) x‖ ^ 4 / d.mass x))) :=
        Finset.sum_le_sum fun x _ => h1 x
    _ = 8 * (∑ x, ‖d.C j x‖ ^ 4 / d.mass x) +
        8 * (w ^ 4 * ∑ x, ‖(W *ᵥ fun k => d.C k j) x‖ ^ 4 / d.mass x) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 8 * (d.m ^ 2 * d.mass j ^ 2 * d.J 0) + 8 * (w ^ 4 * (M / w * (d.m * d.mass j)) ^ 2) := by
        gcongr
    _ = 8 * (Real.sqrt (d.J 0) ^ 2 + (w * M) ^ 2) * (d.m * d.mass j) ^ 2 := by
        rw [Real.sq_sqrt hJ0]
        field_simp
    _ ≤ _ := by
        have h2 : 0 ≤ Real.sqrt (d.J 0) * (w * M) := by positivity
        rw [mul_pow (3 * (Real.sqrt (d.J 0) + w * M)) (d.m * d.mass j)]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg (d.m * d.mass j))
        nlinarith [sq_nonneg (Real.sqrt (d.J 0)), sq_nonneg (w * M)]

/-- Half of the bracket of §21.2 on a vector: the feedback part costs `σr²` and the bare part
`BMr/(ωK)`, `B = 3(√J₀ + ωM)`. -/
private theorem tg_half (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x) {w r σ M B : ℝ}
    (hw : 1 ≤ w) (hr : 0 ≤ r) (hsymW : ∀ x z, passiveC d.C w z x = passiveC d.C w x z)
    (hop : OpNormLe (passiveC d.C w) w⁻¹)
    (hrow : ∀ x, ∑ z, ‖passiveC d.C w x z‖ ^ 2 ≤ r * (d.m * d.mass x))
    (hσ : 0 ≤ σ) (hu : ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ σ) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hmix : ∀ y : Site l → ℂ, ∑ a, ‖(passiveC d.C w *ᵥ y) a‖ ^ 4 / d.mass a ≤
      (M * ∑ a, ‖y a‖ ^ 2) ^ 2)
    (hcol : ∀ j, ∑ x, ‖passiveC d.C w j x‖ ^ 4 / d.mass x ≤ (B * (d.m * d.mass j)) ^ 2)
    (f : Site l → ℂ) :
    ∑ j, ∑ x, ‖∑ z, trGen_N d w j x z * starRingEnd ℂ (passiveC d.C w x z) /
        ((d.m * Real.sqrt (d.mass x * d.mass z) : ℝ) : ℂ) * f z‖ ^ 2 ≤
      2 * (σ * r ^ 2 + B * M * r / d.m) * ∑ z, ‖f z‖ ^ 2 := by
  set W := passiveC d.C w with hW
  have hKc : ∀ x, 0 < d.m * d.mass x := fun x => mul_pos hm (hc x)
  have hsc : ∀ x, 0 < Real.sqrt (d.mass x) := fun x => Real.sqrt_pos.2 (hc x)
  have hss : ∀ x, Real.sqrt (d.mass x) ^ 2 = d.mass x := fun x => Real.sq_sqrt (hc x).le
  set AZ : Site l → Matrix (Site l) (Site l) ℂ := fun j => W * diagonal (d.Zdir j) * W with hAZ
  set AU : Site l → Matrix (Site l) (Site l) ℂ := fun j => W * diagonal (trGen_U d w j) * W with hAU
  -- the weight `W̄_xz f_z/(K√(c_xc_z))`
  set q : Site l → Site l → ℂ := fun x z => starRingEnd ℂ (W x z) /
        ((d.m * Real.sqrt (d.mass x * d.mass z) : ℝ) : ℂ) * f z with hq
  have hsum0 : ∑ x, ∑ z, ‖W x z‖ ^ 2 * ‖f z‖ ^ 2 / d.mass z ≤ r * d.m * ∑ z, ‖f z‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have e : ∑ x, ‖W x z‖ ^ 2 * ‖f z‖ ^ 2 / d.mass z =
        (∑ x, ‖W z x‖ ^ 2) * (‖f z‖ ^ 2 / d.mass z) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by rw [hsymW z x]; ring
    rw [e]
    have hz := hc z
    refine (mul_le_mul_of_nonneg_right (hrow z) (by positivity)).trans (le_of_eq ?_)
    field_simp
  -- the feedback part
  have hFB : ∑ j, ∑ x, ‖∑ z, AU j x z * q x z‖ ^ 2 ≤ σ * r ^ 2 * ∑ z, ‖f z‖ ^ 2 := by
    have h1 : ∀ x, ∑ j, ‖∑ z, AU j x z * q x z‖ ^ 2 ≤
        σ * r / d.m * ∑ z, ‖W x z‖ ^ 2 * ‖f z‖ ^ 2 / d.mass z := fun x => by
      have h2 : ∀ j, ‖∑ z, AU j x z * q x z‖ ^ 2 ≤ (∑ z, ‖AU j x z‖ ^ 2) * ∑ z, ‖q x z‖ ^ 2 :=
        fun j => by
          refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
          simp only [norm_mul]
          exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      have h3 : ∑ z, ‖q x z‖ ^ 2 =
          (∑ z, ‖W x z‖ ^ 2 * ‖f z‖ ^ 2 / d.mass z) / (d.m ^ 2 * d.mass x) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun z _ => ?_
        have := hc x
        have := hc z
        rw [hq, norm_mul, norm_div, Complex.norm_conj, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), mul_pow, div_pow, mul_pow d.m,
          Real.sq_sqrt (by positivity)]
        field_simp
      have h4 := (tg_rows d hm hc hw hr hsymW hop hrow hσ hu x).2
      rw [Finset.sum_comm] at h4
      have hx := hc x
      have h5 : 0 ≤ ∑ z, ‖W x z‖ ^ 2 * ‖f z‖ ^ 2 / d.mass z :=
        Finset.sum_nonneg fun z _ => div_nonneg (by positivity) (hc z).le
      calc _ ≤ ∑ j, (∑ z, ‖AU j x z‖ ^ 2) * ∑ z, ‖q x z‖ ^ 2 := Finset.sum_le_sum fun j _ => h2 j
        _ = (∑ j, ∑ z, ‖AU j x z‖ ^ 2) * ∑ z, ‖q x z‖ ^ 2 := by rw [Finset.sum_mul]
        _ ≤ σ * r * (d.m * d.mass x) * ∑ z, ‖q x z‖ ^ 2 := mul_le_mul_of_nonneg_right h4
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = _ := by
            rw [h3]
            field_simp
    rw [Finset.sum_comm]
    calc _ ≤ ∑ x, σ * r / d.m * ∑ z, ‖W x z‖ ^ 2 * ‖f z‖ ^ 2 / d.mass z :=
          Finset.sum_le_sum fun x _ => h1 x
      _ = σ * r / d.m * ∑ x, ∑ z, ‖W x z‖ ^ 2 * ‖f z‖ ^ 2 / d.mass z := by rw [Finset.mul_sum]
      _ ≤ σ * r / d.m * (r * d.m * ∑ z, ‖f z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum0 (by positivity)
      _ = _ := by field_simp
  -- the bare part
  have hBR : ∑ j, ∑ x, ‖∑ z, AZ j x z * q x z‖ ^ 2 ≤ B * M * r / d.m * ∑ z, ‖f z‖ ^ 2 := by
    have h1 : ∀ j, ∑ x, ‖∑ z, AZ j x z * q x z‖ ^ 2 ≤
        B * M / d.m ^ 2 * ∑ z, ‖W j z‖ ^ 2 * ‖f z‖ ^ 2 / d.mass z := fun j => by
      set y : Site l → ℂ := fun z => starRingEnd ℂ (W j z * f z *
        (((Real.sqrt (d.mass z))⁻¹ : ℝ) : ℂ)) with hy
      have hyn : ∑ z, ‖y z‖ ^ 2 = ∑ z, ‖W j z‖ ^ 2 * ‖f z‖ ^ 2 / d.mass z := by
        refine Finset.sum_congr rfl fun z _ => ?_
        have := hsc z
        rw [hy, Complex.norm_conj, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, inv_pow, hss, div_eq_mul_inv]
      have h2 : ∀ x, ‖∑ z, AZ j x z * q x z‖ ^ 2 =
          (d.m ^ 3 * d.mass j)⁻¹ * (‖W j x‖ ^ 2 * ‖(W *ᵥ y) x‖ ^ 2 / d.mass x) := fun x => by
        have e : ∑ z, AZ j x z * q x z = W j x *
            (((d.m * Real.sqrt (d.mass x) * Real.sqrt (d.m * d.mass j))⁻¹ : ℝ) : ℂ) *
              starRingEnd ℂ ((W *ᵥ y) x) := by
          rw [mulVec, dotProduct, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          have h3 : ((Real.sqrt (d.mass x) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hsc x).ne'
          have h4 : ((Real.sqrt (d.mass z) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hsc z).ne'
          have h5 : ((d.m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
          have h6 : ((Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hKc j)).ne'
          simp only [hAZ, hq, hy]
          rw [(tg_AZ d hm hc W j x z).1, map_mul, Complex.conj_conj, Real.sqrt_mul (hc x).le,
            hsymW j x]
          push_cast
          field_simp
        have hx := hsc x
        have hj := hKc j
        rw [e, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, inv_pow, mul_pow, mul_pow, hss,
          Real.sq_sqrt hj.le]
        have := hc x
        have := hc j
        field_simp
      have h7 : ∑ x, ‖W j x‖ ^ 2 * ‖(W *ᵥ y) x‖ ^ 2 / d.mass x ≤
          B * (d.m * d.mass j) * (M * ∑ z, ‖y z‖ ^ 2) := by
        have h8 := tg_cs Finset.univ (fun x => ‖W j x‖ ^ 2 / Real.sqrt (d.mass x))
          (fun x => ‖(W *ᵥ y) x‖ ^ 2 / Real.sqrt (d.mass x)) (A := (B * (d.m * d.mass j)) ^ 2)
          (B := (M * ∑ a, ‖y a‖ ^ 2) ^ 2)
          (by
            refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (hcol j)
            rw [div_pow, hss, ← pow_mul])
          (by
            refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (hmix y)
            rw [div_pow, hss, ← pow_mul])
        have hY0 : 0 ≤ ∑ z, ‖y z‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hj := (hKc j).le
        rw [← mul_pow, Real.sqrt_sq (by positivity)] at h8
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) h8
        rw [div_mul_div_comm, ← sq, hss]
      simp only [h2]
      rw [← Finset.mul_sum, ← hyn]
      have hj := hc j
      refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans (le_of_eq ?_)
      field_simp
    calc _ ≤ ∑ j, B * M / d.m ^ 2 * ∑ z, ‖W j z‖ ^ 2 * ‖f z‖ ^ 2 / d.mass z :=
          Finset.sum_le_sum fun j _ => h1 j
      _ = B * M / d.m ^ 2 * ∑ j, ∑ z, ‖W j z‖ ^ 2 * ‖f z‖ ^ 2 / d.mass z := by
          rw [Finset.mul_sum]
      _ ≤ B * M / d.m ^ 2 * (r * d.m * ∑ z, ‖f z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum0 (by positivity)
      _ = _ := by field_simp
  have hsp : ∀ j x, ‖∑ z, trGen_N d w j x z * starRingEnd ℂ (W x z) /
        ((d.m * Real.sqrt (d.mass x * d.mass z) : ℝ) : ℂ) * f z‖ ^ 2 ≤
      2 * ‖∑ z, AU j x z * q x z‖ ^ 2 + 2 * ‖∑ z, AZ j x z * q x z‖ ^ 2 := fun j x => by
    have e : ∑ z, trGen_N d w j x z * starRingEnd ℂ (W x z) /
        ((d.m * Real.sqrt (d.mass x * d.mass z) : ℝ) : ℂ) * f z =
        (∑ z, AU j x z * q x z) + -(∑ z, AZ j x z * q x z) := by
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [tg_N_split]
      simp only [hAU, hAZ, hq, ← hW]
      ring
    rw [e]
    refine (loc_sq_add _ _).trans (le_of_eq ?_)
    rw [norm_neg]
  calc _ ≤ ∑ j, ∑ x, (2 * ‖∑ z, AU j x z * q x z‖ ^ 2 + 2 * ‖∑ z, AZ j x z * q x z‖ ^ 2) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun x _ => hsp j x
    _ = 2 * (∑ j, ∑ x, ‖∑ z, AU j x z * q x z‖ ^ 2) +
        2 * ∑ j, ∑ x, ‖∑ z, AZ j x z * q x z‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by linarith

/-- Cauchy–Schwarz for double sums. -/
private theorem tg_cs_dbl {ι κ : Type*} [Fintype ι] [Fintype κ] (f g : ι → κ → ℝ) :
    (∑ i, ∑ k, f i k * g i k) ^ 2 ≤ (∑ i, ∑ k, f i k ^ 2) * ∑ i, ∑ k, g i k ^ 2 := by
  simp only [← Fintype.sum_prod_type']
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- A bracket `∑ⱼ Aⱼᴴ Aⱼ` is bounded by its quadratic form. -/
private theorem tg_bracket {ι : Type*} [Fintype ι] (A : ι → Matrix (Site l) (Site l) ℂ)
    (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ x : Site l → ℂ, ∑ j, ∑ a, ‖(A j *ᵥ x) a‖ ^ 2 ≤ t * ∑ a, ‖x a‖ ^ 2) :
    OpNormLe (∑ j, (A j)ᴴ * A j) t := by
  intro x
  set y := (∑ j, (A j)ᴴ * A j) *ᵥ x with hy
  set S := ∑ a, ‖y a‖ ^ 2 with hS
  set X := ∑ a, ‖x a‖ ^ 2 with hX
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun a _ => sq_nonneg _
  have e : (S : ℂ) = ∑ j, ∑ a, star ((A j *ᵥ y) a) * (A j *ᵥ x) a := by
    have e1 : (S : ℂ) = star y ⬝ᵥ y := by
      rw [hS]
      push_cast
      exact Finset.sum_congr rfl fun a _ => by
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
    rw [e1]
    conv_lhs => arg 2; rw [hy, sum_mulVec]
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    rfl
  have h1 : S ≤ ∑ j, ∑ a, ‖(A j *ᵥ y) a‖ * ‖(A j *ᵥ x) a‖ := by
    have := congrArg norm e
    rw [Complex.norm_real, Real.norm_of_nonneg hS0] at this
    rw [this]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun a _ => ?_)
    rw [norm_mul, norm_star]
  have h2 : S ^ 2 ≤ (t * S) * (t * X) := by
    calc S ^ 2 ≤ (∑ j, ∑ a, ‖(A j *ᵥ y) a‖ * ‖(A j *ᵥ x) a‖) ^ 2 := pow_le_pow_left₀ hS0 h1 2
      _ ≤ (∑ j, ∑ a, ‖(A j *ᵥ y) a‖ ^ 2) * ∑ j, ∑ a, ‖(A j *ᵥ x) a‖ ^ 2 := tg_cs_dbl _ _
      _ ≤ (t * S) * (t * X) := mul_le_mul (h y) (h x)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (mul_nonneg ht hS0)
  have h3 : S ^ 2 ≤ (t ^ 2 * X) * S := by nlinarith
  exact loc_sq_le hS0 (mul_nonneg (sq_nonneg t) hX0) h3

/-- For symmetric `Aⱼ`, the bracket `∑ⱼ Aⱼ Aⱼᴴ` has the same quadratic bound. -/
private theorem tg_bracket' {ι : Type*} [Fintype ι] (A : ι → Matrix (Site l) (Site l) ℂ)
    (t : ℝ) (ht : 0 ≤ t) (hsym : ∀ j a b, A j b a = A j a b)
    (h : ∀ x : Site l → ℂ, ∑ j, ∑ a, ‖(A j *ᵥ x) a‖ ^ 2 ≤ t * ∑ a, ‖x a‖ ^ 2) :
    OpNormLe (∑ j, A j * (A j)ᴴ) t := by
  have e : ∑ j, A j * (A j)ᴴ = ∑ j, ((A j)ᴴ)ᴴ * (A j)ᴴ := by simp only [conjTranspose_conjTranspose]
  rw [e]
  refine tg_bracket _ t ht fun x => ?_
  have hx : ∀ j a, ‖((A j)ᴴ *ᵥ x) a‖ = ‖(A j *ᵥ star x) a‖ := fun j a => by
    have : ((A j)ᴴ *ᵥ x) a = star ((A j *ᵥ star x) a) := by
      simp only [mulVec, dotProduct, conjTranspose_apply, star_sum, star_mul', Pi.star_apply,
        star_star, hsym j]
    rw [this, norm_star]
  simp only [hx]
  have := h (star x)
  simpa only [Pi.star_apply, norm_star] using this

/-- The quadratic form of the noise `2 Re(NC̄_ω)/(K√(cc))` from half of it. -/
private theorem tg_full (d : RespData l) {W : Matrix (Site l) (Site l) ℂ}
    (N : Site l → Matrix (Site l) (Site l) ℂ) {t : ℝ}
    (h : ∀ f : Site l → ℂ, ∑ j, ∑ x, ‖∑ z, N j x z * starRingEnd ℂ (W x z) /
        ((d.m * Real.sqrt (d.mass x * d.mass z) : ℝ) : ℂ) * f z‖ ^ 2 ≤ t * ∑ z, ‖f z‖ ^ 2)
    (f : Site l → ℂ) :
    ∑ j, ∑ x, ‖((of fun x z => (N j x z * starRingEnd ℂ (W x z) +
      W x z * starRingEnd ℂ (N j x z)) /
        ((d.m * Real.sqrt (d.mass x * d.mass z) : ℝ) : ℂ) : Matrix (Site l) (Site l) ℂ) *ᵥ f) x‖ ^ 2
      ≤ 4 * t * ∑ z, ‖f z‖ ^ 2 := by
  have h1 := h f
  have h2 := h fun z => starRingEnd ℂ (f z)
  simp only [Complex.norm_conj] at h2
  have h3 : ∀ j x, ‖((of fun x z => (N j x z * starRingEnd ℂ (W x z) +
      W x z * starRingEnd ℂ (N j x z)) /
        ((d.m * Real.sqrt (d.mass x * d.mass z) : ℝ) : ℂ) : Matrix (Site l) (Site l) ℂ) *ᵥ f) x‖ ^ 2
      ≤ 2 * ‖∑ z, N j x z * starRingEnd ℂ (W x z) /
        ((d.m * Real.sqrt (d.mass x * d.mass z) : ℝ) : ℂ) * f z‖ ^ 2 +
        2 * ‖∑ z, N j x z * starRingEnd ℂ (W x z) /
        ((d.m * Real.sqrt (d.mass x * d.mass z) : ℝ) : ℂ) * starRingEnd ℂ (f z)‖ ^ 2 :=
    fun j x => by
      have e : ((of fun x z => (N j x z * starRingEnd ℂ (W x z) +
          W x z * starRingEnd ℂ (N j x z)) / ((d.m * Real.sqrt (d.mass x * d.mass z) : ℝ) : ℂ) :
            Matrix (Site l) (Site l) ℂ) *ᵥ f) x =
          (∑ z, N j x z * starRingEnd ℂ (W x z) /
            ((d.m * Real.sqrt (d.mass x * d.mass z) : ℝ) : ℂ) * f z) +
          starRingEnd ℂ (∑ z, N j x z * starRingEnd ℂ (W x z) /
            ((d.m * Real.sqrt (d.mass x * d.mass z) : ℝ) : ℂ) * starRingEnd ℂ (f z)) := by
        rw [map_sum, ← Finset.sum_add_distrib, mulVec, dotProduct]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [of_apply, map_mul, map_div₀, map_mul, Complex.conj_conj, Complex.conj_conj,
          Complex.conj_ofReal]
        ring
      rw [e]
      refine (loc_sq_add _ _).trans (le_of_eq ?_)
      rw [Complex.norm_conj]
  refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun x _ => h3 j x).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

end Bracket

/-! ### The state bounds -/

section Assembly

/-- `𝒬` and `Q` are conjugate by `diag y`, so `I − 𝒬` is invertible with `I − Q`. -/
private theorem tg_Qd_det (d : RespData l) (hy : ∀ x, 0 < d.y x)
    (h : IsUnit (1 - analyticQ d.G d.β).det) : IsUnit (1 - d.Qd).det := by
  have hy0 : ∀ x, ((d.y x : ℝ) : ℂ) ≠ 0 := fun x => Complex.ofReal_ne_zero.2 (hy x).ne'
  have e : diagonal (fun x => ((d.y x : ℝ) : ℂ)) * (1 - d.Qd) =
      (1 - analyticQ d.G d.β) * diagonal (fun x => ((d.y x : ℝ) : ℂ)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
    congr 1
    ext a b
    have := hy0 a
    simp only [diagonal_mul, mul_diagonal, RespData.Qd, analyticQ, of_apply]
    push_cast
    field_simp
  have h1 := congrArg det e
  rw [det_mul, det_mul, mul_comm, det_diagonal] at h1
  have hP : ∏ x, ((d.y x : ℝ) : ℂ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => hy0 x
  rw [mul_right_cancel₀ hP h1]
  exact h

/-- The exponent row of the brackets: `𝔪^{−.069}` against `𝔪^{−.067}`, with
`J₀ = εK`, `K ≥ 𝔪/(C_K log 𝔪)` and the mixed norm `𝔪^{.461}`. -/
private theorem tg_num (CP CK Cb : ℝ) (hCP : 0 < CP) (hCK : 0 < CK) :
    ∃ 𝔪₀ : ℝ, 1 ≤ 𝔪₀ ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → ∀ ε m : ℝ, 0 ≤ ε → 0 < m → ε ≤ 𝔪 ^ (-(0.069 : ℝ)) →
      𝔪 / m ≤ CK * Real.log 𝔪 →
      8 * (Cb * ε * CP ^ 2) + 24 * CP * ((Real.sqrt (ε * m) + 𝔪 ^ (0.461 : ℝ)) *
        𝔪 ^ (0.461 : ℝ)) / m ≤ 𝔪 ^ (-(0.067 : ℝ)) := by
  have h1 : ∀ᶠ 𝔪 : ℝ in Filter.atTop, 24 * (Cb * CP ^ 2) ≤ 𝔪 ^ (0.002 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have h2 : ∀ᶠ 𝔪 : ℝ in Filter.atTop, 72 * CP ≤ 𝔪 ^ (0.0065 : ℝ) / 2 :=
    ((tendsto_rpow_atTop (by norm_num)).atTop_div_const two_pos).eventually_ge_atTop _
  have h3 : ∀ᶠ 𝔪 : ℝ in Filter.atTop, 72 * CP * CK * Real.log 𝔪 ≤ 𝔪 ^ (0.0065 : ℝ) / 2 := by
    have hpos : 0 < (2 * (72 * CP * CK))⁻¹ := by positivity
    filter_upwards [(isLittleO_log_rpow_atTop (show (0 : ℝ) < 0.0065 by norm_num)).bound hpos,
      Filter.eventually_ge_atTop 1] with 𝔪 h h𝔪
    rw [Real.norm_of_nonneg (Real.log_nonneg h𝔪),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h
    calc _ ≤ 72 * CP * CK * ((2 * (72 * CP * CK))⁻¹ * 𝔪 ^ (0.0065 : ℝ)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by field_simp
  obtain ⟨𝔪₁, h𝔪₁⟩ := Filter.eventually_atTop.1 (h1.and (h2.and h3))
  refine ⟨max 1 𝔪₁, le_max_left _ _, fun 𝔪 h𝔪 ε m hε hm hε' hK => ?_⟩
  obtain ⟨g1, g2, g3⟩ := h𝔪₁ 𝔪 ((le_max_right _ _).trans h𝔪)
  have h1𝔪 : 1 ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have h0 : 0 < 𝔪 := by linarith
  have hlog := Real.log_nonneg h1𝔪
  set L := 1 + CK * Real.log 𝔪 with hL
  have hL1 : 1 ≤ L := by
    have := mul_nonneg hCK.le hlog
    linarith
  have hLb : 72 * CP * L ≤ 𝔪 ^ (0.0065 : ℝ) := by rw [hL]; linarith
  have hm1 : 1 / m ≤ L * 𝔪 ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ h0, one_div, inv_mul_eq_div]
    linarith
  set P := 𝔪 ^ (-(0.067 : ℝ)) with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos h0 _
  -- the feedback part
  have k1 : 8 * (Cb * ε * CP ^ 2) ≤ P / 3 := by
    have e : 𝔪 ^ (0.002 : ℝ) * 𝔪 ^ (-(0.069 : ℝ)) = P := by
      rw [← Real.rpow_add h0]; norm_num [hP]
    have : 24 * (Cb * CP ^ 2) * ε ≤ P := by
      rw [← e]
      exact mul_le_mul g1 hε' hε (Real.rpow_nonneg h0.le _)
    linarith
  -- the bare part, through `J₀`
  have k2 : 24 * CP * (Real.sqrt (ε * m) * 𝔪 ^ (0.461 : ℝ) / m) ≤ P / 3 := by
    have e1 : Real.sqrt (ε * m) / m ≤ L * 𝔪 ^ (-(0.5345 : ℝ)) := by
      have hr : 0 ≤ L * 𝔪 ^ (-(0.5345 : ℝ)) := by positivity
      rw [div_le_iff₀ hm]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have e2 : (𝔪 ^ (-(0.5345 : ℝ))) ^ 2 = 𝔪 ^ (-(0.069 : ℝ)) * 𝔪 ^ (-1 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_add h0]; norm_num
      have e3 : 1 ≤ L * 𝔪 ^ (-1 : ℝ) * m := by
        have := mul_le_mul_of_nonneg_right hm1 hm.le
        rwa [one_div, inv_mul_cancel₀ hm.ne'] at this
      have h69 : 0 ≤ 𝔪 ^ (-(0.069 : ℝ)) := Real.rpow_nonneg h0.le _
      calc ε * m ≤ 𝔪 ^ (-(0.069 : ℝ)) * m * 1 := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right hε' hm.le
        _ ≤ 𝔪 ^ (-(0.069 : ℝ)) * m * (L * 𝔪 ^ (-1 : ℝ) * m) :=
            mul_le_mul_of_nonneg_left e3 (by positivity)
        _ = 1 * (L * (𝔪 ^ (-(0.069 : ℝ)) * 𝔪 ^ (-1 : ℝ)) * m ^ 2) := by ring
        _ ≤ L * (L * (𝔪 ^ (-(0.069 : ℝ)) * 𝔪 ^ (-1 : ℝ)) * m ^ 2) :=
            mul_le_mul_of_nonneg_right hL1 (by positivity)
        _ = _ := by rw [mul_pow, mul_pow, e2]; ring
    have e4 : 𝔪 ^ (0.0065 : ℝ) * (𝔪 ^ (-(0.5345 : ℝ)) * 𝔪 ^ (0.461 : ℝ)) = P := by
      rw [← Real.rpow_add h0, ← Real.rpow_add h0]; norm_num [hP]
    have h461 : 0 ≤ 𝔪 ^ (0.461 : ℝ) := Real.rpow_nonneg h0.le _
    calc _ = 24 * CP * (Real.sqrt (ε * m) / m * 𝔪 ^ (0.461 : ℝ)) := by ring
      _ ≤ 24 * CP * (L * 𝔪 ^ (-(0.5345 : ℝ)) * 𝔪 ^ (0.461 : ℝ)) := by gcongr
      _ = 72 * CP * L * (𝔪 ^ (-(0.5345 : ℝ)) * 𝔪 ^ (0.461 : ℝ)) / 3 := by ring
      _ ≤ P / 3 := by
          rw [← e4]
          gcongr
  -- the bare part, through the mixed norm
  have k3 : 24 * CP * (𝔪 ^ (0.461 : ℝ) * 𝔪 ^ (0.461 : ℝ) / m) ≤ P / 3 := by
    have e1 : 𝔪 ^ (0.461 : ℝ) * 𝔪 ^ (0.461 : ℝ) * 𝔪 ^ (-1 : ℝ) = 𝔪 ^ (-(0.078 : ℝ)) := by
      rw [← Real.rpow_add h0, ← Real.rpow_add h0]; norm_num
    have e2 : 𝔪 ^ (0.0065 : ℝ) * 𝔪 ^ (-(0.078 : ℝ)) ≤ P := by
      rw [← Real.rpow_add h0]
      exact Real.rpow_le_rpow_of_exponent_le h1𝔪 (by norm_num)
    have h461 : 0 ≤ 𝔪 ^ (0.461 : ℝ) := Real.rpow_nonneg h0.le _
    have h78 : 0 ≤ 𝔪 ^ (-(0.078 : ℝ)) := Real.rpow_nonneg h0.le _
    calc _ = 24 * CP * (𝔪 ^ (0.461 : ℝ) * 𝔪 ^ (0.461 : ℝ) * (1 / m)) := by ring
      _ ≤ 24 * CP * (𝔪 ^ (0.461 : ℝ) * 𝔪 ^ (0.461 : ℝ) * (L * 𝔪 ^ (-1 : ℝ))) := by gcongr
      _ = 72 * CP * L * 𝔪 ^ (-(0.078 : ℝ)) / 3 := by rw [← e1]; ring
      _ ≤ 𝔪 ^ (0.0065 : ℝ) * 𝔪 ^ (-(0.078 : ℝ)) / 3 := by gcongr
      _ ≤ P / 3 := by linarith
  calc _ = 8 * (Cb * ε * CP ^ 2) + 24 * CP * (Real.sqrt (ε * m) * 𝔪 ^ (0.461 : ℝ) / m) +
        24 * CP * (𝔪 ^ (0.461 : ℝ) * 𝔪 ^ (0.461 : ℝ) / m) := by ring
    _ ≤ _ := by linarith

end Assembly

/-- (21.7) [tr:insert] and (21.8) [tr:drift] at one state of the base flow, with the bracket of
§21.2: along a branch of positive roots of `H₀ + diag Z`, for `𝒦_ω = Γ_c(C_ω)` at fixed `v' = v`,
`ω = 1 + v/β ≤ 𝔪^{.002}`, the generator differs from `−𝒦_ω + 𝒦_ω²` by an error bounded on every
set and in norm, and both noise brackets are at most `𝔪^{−.067}`. The constant `C_E` depends on
the constants of (21.4) [tr:inputs] and on `C_K` only. -/
theorem tr_gen (CP CI Cb ϑ CK : ℝ) (hCP : 0 < CP) (hCI : 0 < CI) (hCb : 0 < Cb) (hϑ : 0 < ϑ)
    (hCK : 0 < CK) : ∃ CE : ℝ, 0 < CE ∧
    ∀ Ab C₀ a : ℝ, 1 ≤ Ab → 1 ≤ C₀ → 0 < a → ∃ 𝔪₀ : ℝ,
    ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E Y : ℝ)
      (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ),
    BranchState' H0 E (1 / 𝔪) Y a C₀ 𝔟 ν U p →
    let d := baseBranch H0 E (1 / 𝔪) Y ν p
    let ε := d.J 0 / d.m
    𝔪 / d.m ≤ CK * Real.log 𝔪 → TrInputs d 𝔪 𝔟 CP CI Cb ϑ →
    ∀ v : ℝ, 0 ≤ v → passiveWidth d.β v ≤ 𝔪 ^ (0.002 : ℝ) →
    let X : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ := fun p' =>
      let d' := baseBranch H0 E (1 / 𝔪) Y ν p'
      gammaC d' (passiveC d'.C (passiveWidth d'.β v))
    let Er := genM (1 / 𝔪) X p - (-X p + X p * X p)
    let V := CE * ((1 + Real.log 𝔪) * Real.sqrt ε +
      if 0 < v then passiveWidth d.β v ^ (-(1 / 2 : ℝ)) else 0)
    (∀ S : Finset (Site l), opNorm (restr S * Er * restr S) ≤
      V * opNorm (restr S * X p * restr S) + CE * Real.sqrt ε) ∧
    OpNormLe Er V ∧
    OpNormLe (∑ j, (noiseM (1 / 𝔪) X p j)ᴴ * noiseM (1 / 𝔪) X p j) (𝔪 ^ (-(0.067 : ℝ))) ∧
    OpNormLe (∑ j, noiseM (1 / 𝔪) X p j * (noiseM (1 / 𝔪) X p j)ᴴ) (𝔪 ^ (-(0.067 : ℝ))) := by
  have _ := And.intro hCI hϑ
  obtain ⟨𝔪₁, h𝔪₁, hnum⟩ := tg_num CP CK Cb hCP hCK
  set A := 2 * Cb + 2 * Real.sqrt (CP * Cb) + Real.sqrt CP with hA
  set R := 2 * (CP * Real.sqrt (Cb * CP)) + Cb * CP with hR
  have hA0 : 0 < A := by positivity
  have hR0 : 0 < R := by positivity
  refine ⟨2 * A * (1 + CP) + R, by positivity, fun Ab C₀ a _ _ _ => ⟨𝔪₁, ?_⟩⟩
  intro 𝔪 𝔟 h𝔪 _ _ _ l _ H0 E Y ν U p hst d ε hK hin v hv hwle X Er V
  have h1𝔪 : 1 ≤ 𝔪 := h𝔪₁.trans h𝔪
  have h0𝔪 : 0 < 𝔪 := by linarith
  obtain ⟨hm, hβ, hCinv, hLs, hνG, -, hε, hP, hMx, -, hdetQ, -, hu, -, -, hvb⟩ := hin
  have ⟨hRS, hγ, hY, _, hbr, hp, _⟩ := hst
  obtain ⟨hsym, hCrow, hy⟩ := loc_wardU hRS hγ hY hbr hp
  change ∀ x z, d.C z x = d.C x z at hsym
  change ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x at hCrow
  change ∀ x, 0 < d.y x at hy
  have hc : ∀ x, 0 < d.mass x := fun x => by
    have := hy x
    unfold RespData.mass RespData.h
    positivity
  have hdet := tg_Qd_det d hy hdetQ
  set w := passiveWidth d.β v with hw
  have hw1 : 1 ≤ w := by
    have := div_nonneg hv hβ.le
    rw [hw, passiveWidth]
    linarith
  have hw0 : 0 < w := by linarith
  obtain ⟨huW, -, hsymW, hN1, hN2, hWC⟩ := tg_pass hCinv hLs hw0
  set W := passiveC d.C w with hW
  have hop : OpNormLe W w⁻¹ := tg_pass_op hw0 rfl hN1
  have hKc : ∀ x, 0 < d.m * d.mass x := fun x => mul_pos hm (hc x)
  have hr0 : 0 ≤ CP / w := by positivity
  have hrC : CP / w ≤ CP := div_le_self hCP.le hw1
  have hrow : ∀ x, ∑ z, ‖W x z‖ ^ 2 ≤ CP / w * (d.m * d.mass x) := fun x => by
    rw [tg_pass_row hw0 hN1 x]
    have := (div_le_iff₀ (hKc x)).1 (hP w hw1 x)
    calc _ ≤ CP * (d.m * d.mass x) / w := div_le_div_of_nonneg_right this hw0.le
      _ = _ := by ring
  have hrow' : ∀ x, ∑ z, ‖W x z‖ ^ 2 ≤ CP * (d.m * d.mass x) := fun x =>
    (hrow x).trans (mul_le_mul_of_nonneg_right hrC (hKc x).le)
  -- the invertibility read by the state formula
  have huG : IsUnit (d.G⁻¹ - diagonal (fun x => Complex.I * ((v * d.y x : ℝ) : ℂ))).det := by
    by_contra h
    have h0 : W = 0 := by
      ext x z
      rw [hW, hw, tg_passive d hβ hy v x z, nonsing_inv_apply_not_isUnit _ h]
      simp
    rw [h0, det_zero] at huW
    exact not_isUnit_zero huW
  have hform := fun x z => trGen_state hst huG x z
  have hJ0 : 0 ≤ d.J 0 := by
    have h1 := tg_Jrow d hm hc ((0, 0) : Site l)
    have h2 : 0 ≤ ∑ b, ‖d.C (0, 0) b‖ ^ 4 / d.mass b :=
      Finset.sum_nonneg fun b _ => div_nonneg (by positivity) (hc b).le
    have h3 : 0 < d.m ^ 2 * d.mass (0, 0) ^ 2 := by
      have := hc (0, 0)
      positivity
    exact (mul_nonneg_iff_of_pos_left h3).1 (h2.trans h1)
  have hε0 : 0 ≤ ε := div_nonneg hJ0 hm.le
  have hε1 : ε ≤ 1 := hε.trans (Real.rpow_le_one_of_one_le_of_nonpos h1𝔪 (by norm_num))
  have hlog : 0 ≤ Real.log 𝔪 := Real.log_nonneg h1𝔪
  set e := Real.sqrt ε with he
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have hee : ε ≤ e := by
    rw [he]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hσ : 0 ≤ Cb * ε := by positivity
  -- the error `V`
  set δ : ℝ := if 0 < v then 1 else 0 with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ]; split_ifs <;> norm_num
  have hwδ : w - 1 ≤ w * δ := by
    rw [hδ]
    split_ifs with h
    · linarith
    · have : v = 0 := le_antisymm (not_lt.1 h) hv
      rw [hw, passiveWidth, this]
      simp
  set V0 := (1 + Real.log 𝔪) * e + δ * w ^ (-(1 / 2 : ℝ)) with hV0
  have hV0e : e ≤ V0 := by
    have h1 : 0 ≤ Real.log 𝔪 * e := by positivity
    have h2 : 0 ≤ δ * w ^ (-(1 / 2 : ℝ)) := by positivity
    rw [hV0]
    linarith
  have hV00 : 0 ≤ V0 := he0.trans hV0e
  have hVV : V = (2 * A * (1 + CP) + R) * V0 := by
    change (2 * A * (1 + CP) + R) * ((1 + Real.log 𝔪) * Real.sqrt ε +
      if 0 < v then w ^ (-(1 / 2 : ℝ)) else 0) = _
    rw [hV0, hδ]
    congr 2
    split_ifs <;> simp
  set τ := Cb * (1 + Real.log 𝔪) * e + δ * Real.sqrt (CP / w) +
    2 * Real.sqrt (CP / w * (Cb * ε)) + Cb * ε with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hins : OpNormLe (trGen_V d w) (w * τ) :=
    tg_insert d hm hβ hy hc hνG hsym hdet hCrow hw1 hr0 (by positivity) hσ hδ0 hwδ hsymW hop hWC
      hrow hvb hu
  have hsw : Real.sqrt (CP / w) = Real.sqrt CP * w ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_div hCP.le, Real.rpow_neg hw0.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have hτA : τ ≤ A * V0 := by
    have h1 : Real.sqrt (CP / w * (Cb * ε)) ≤ Real.sqrt (CP * Cb) * e := by
      rw [he, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hrC hσ
    have h2 : Cb * ε ≤ Cb * e := mul_le_mul_of_nonneg_left hee hCb.le
    have h3 : 0 ≤ Real.log 𝔪 * e := by positivity
    have h4 : 0 ≤ δ * w ^ (-(1 / 2 : ℝ)) := by positivity
    have h5 : 0 ≤ Real.sqrt (CP * Cb) := Real.sqrt_nonneg _
    have h6 : 0 ≤ Real.sqrt CP := Real.sqrt_nonneg _
    have e1 : A * V0 = τ + (2 * Real.sqrt (CP * Cb) * e - 2 * Real.sqrt (CP / w * (Cb * ε))) +
        (Cb * e - Cb * ε) + Cb * (Real.log 𝔪 * e) + 2 * Real.sqrt (CP * Cb) * (Real.log 𝔪 * e) +
        Real.sqrt CP * (1 + Real.log 𝔪) * e +
        (2 * Cb + 2 * Real.sqrt (CP * Cb)) * (δ * w ^ (-(1 / 2 : ℝ))) := by
      rw [hτ, hsw, hA, hV0]
      ring
    have p1 : 0 ≤ Cb * (Real.log 𝔪 * e) := by positivity
    have p2 : 0 ≤ 2 * Real.sqrt (CP * Cb) * (Real.log 𝔪 * e) := by positivity
    have p3 : 0 ≤ Real.sqrt CP * (1 + Real.log 𝔪) * e := by positivity
    have p4 : 0 ≤ (2 * Cb + 2 * Real.sqrt (CP * Cb)) * (δ * w ^ (-(1 / 2 : ℝ))) := by positivity
    rw [e1]
    linarith
  -- the drift part of the error, on sets
  obtain ⟨X', T, hXh, hXX, hWVW, hT⟩ := tg_polar hw0 (mul_nonneg hw0.le hτ0) huW hN1 hN2 hins
  rw [mul_div_cancel_left₀ _ hw0.ne'] at hT
  have hset : ∀ S : Finset (Site l), setSemiSq d S S (W * trGen_V d w * W) ≤
      τ ^ 2 * setSemiSq d S S W := fun S => by
    have h1 := tr_sand d hm hβ hy S S X' T hXh τ hτ0 hT
    have h2 : 0 ≤ setSemiSq d S S (X' * X') := tg_opNorm_nonneg _
    rw [← hWVW, Real.mul_self_sqrt h2, hXX] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (setSemiSq_mono_entry d hm hβ hy S S (tg_pass_entry rfl hsymW)) (sq_nonneg τ))
  set T1 : Matrix (Site l) (Site l) ℂ := of fun x z =>
    ((W * trGen_V d w * W) x z * starRingEnd ℂ (W x z) +
      W x z * starRingEnd ℂ ((W * trGen_V d w * W) x z)) /
        ((d.m * Real.sqrt (d.mass x * d.mass z) : ℝ) : ℂ) with hT1
  set T2 : Matrix (Site l) (Site l) ℂ := of fun x z =>
    (∑ j, trGen_N d w j x z * starRingEnd ℂ (trGen_N d w j x z)) /
        ((d.m * Real.sqrt (d.mass x * d.mass z) : ℝ) : ℂ) -
      (gammaC d W * gammaC d W) x z with hT2
  have hXp : X p = gammaC d W := rfl
  have hErT : Er = T1 + T2 := by
    ext x z
    change genM (1 / 𝔪) X p x z - (-X p x z + (X p * X p) x z) = T1 x z + T2 x z
    rw [(hform x z).2, hXp, hT1, hT2, of_apply, of_apply]
    ring
  have hT1S : ∀ S : Finset (Site l), opNorm (restr S * T1 * restr S) ≤
      2 * τ * opNorm (restr S * X p * restr S) := fun S => tg_pair d hm _ W S hτ0 (hset S)
  have hT2n : opNorm T2 ≤ R * e := by
    refine (tg_rest d hm hc hw1 hCP.le hsymW hop hrow' hσ hu).trans ?_
    have h1 : Real.sqrt (Cb * ε * CP) = Real.sqrt (Cb * CP) * e := by
      rw [he, ← Real.sqrt_mul (by positivity)]
      congr 1
      ring
    have h2 : Cb * ε * CP ≤ Cb * CP * e := by
      have := mul_le_mul_of_nonneg_left hee (mul_nonneg hCb.le hCP.le)
      linarith
    rw [h1, hR]
    linarith
  have hsetE : ∀ S : Finset (Site l), opNorm (restr S * Er * restr S) ≤
      2 * τ * opNorm (restr S * X p * restr S) + R * e := fun S => by
    have h1 : restr S * Er * restr S = restr S * T1 * restr S + restr S * T2 * restr S := by
      rw [hErT, Matrix.mul_add, Matrix.add_mul]
    rw [h1]
    exact (tg_opNorm_add _ _).trans (add_le_add (hT1S S) ((tg_opNorm_restr S T2).trans hT2n))
  have hRe : R * e ≤ (2 * A * (1 + CP) + R) * e :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) he0
  have h2τ : 2 * τ ≤ 2 * A * V0 := by linarith
  -- the noise brackets
  set μ := 𝔪 ^ (0.461 : ℝ) with hμ
  have hμ0 : 0 ≤ μ := Real.rpow_nonneg h0𝔪.le _
  have hmix : ∀ y : Site l → ℂ, ∑ a, ‖(W *ᵥ y) a‖ ^ 4 / d.mass a ≤
      (μ / w * ∑ a, ‖y a‖ ^ 2) ^ 2 := tg_mix hc hw0 hμ0 hN1 (hMx w hw1)
  have hcol := tg_col d hm hc hsym hCrow hw1 hμ0 hsymW hWC hmix
  set B := 3 * (Real.sqrt (d.J 0) + w * μ) with hB
  have hB0 : 0 ≤ B := by positivity
  have hhalf := tg_half d hm hc hw1 hCP.le hsymW hop hrow' hσ hu (div_nonneg hμ0 hw0.le) hB0 hmix
    hcol
  have hNX : ∀ j, noiseM (1 / 𝔪) X p j = of fun x z =>
      (trGen_N d w j x z * starRingEnd ℂ (W x z) + W x z * starRingEnd ℂ (trGen_N d w j x z)) /
        ((d.m * Real.sqrt (d.mass x * d.mass z) : ℝ) : ℂ) := fun j => by
    ext x z
    exact (hform x z).1 j
  have hquad := tg_full d (W := W) (trGen_N d w) hhalf
  simp only [← hNX] at hquad
  have hbd : 4 * (2 * (Cb * ε * CP ^ 2 + B * (μ / w) * CP / d.m)) ≤ 𝔪 ^ (-(0.067 : ℝ)) := by
    refine le_trans ?_ (hnum 𝔪 h𝔪 ε d.m hε0 hm hε hK)
    have hJε : ε * d.m = d.J 0 := div_mul_cancel₀ _ hm.ne'
    rw [hJε]
    have h1 : B * (μ / w) ≤ 3 * ((Real.sqrt (d.J 0) + μ) * μ) := by
      have h2 : Real.sqrt (d.J 0) * (μ / w) ≤ Real.sqrt (d.J 0) * μ :=
        mul_le_mul_of_nonneg_left (div_le_self hμ0 hw1) (Real.sqrt_nonneg _)
      have h3 : w * μ * (μ / w) = μ * μ := by field_simp
      rw [hB]
      linarith
    have h4 : B * (μ / w) * CP / d.m ≤ 3 * ((Real.sqrt (d.J 0) + μ) * μ) * CP / d.m := by gcongr
    calc _ ≤ 4 * (2 * (Cb * ε * CP ^ 2 + 3 * ((Real.sqrt (d.J 0) + μ) * μ) * CP / d.m)) := by
          linarith
      _ = _ := by ring
  have hP0 : 0 ≤ 𝔪 ^ (-(0.067 : ℝ)) := Real.rpow_nonneg h0𝔪.le _
  have hquad' : ∀ f : Site l → ℂ, ∑ j, ∑ x, ‖(noiseM (1 / 𝔪) X p j *ᵥ f) x‖ ^ 2 ≤
      𝔪 ^ (-(0.067 : ℝ)) * ∑ z, ‖f z‖ ^ 2 := fun f =>
    (hquad f).trans (mul_le_mul_of_nonneg_right hbd (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hNsym : ∀ j x z, noiseM (1 / 𝔪) X p j z x = noiseM (1 / 𝔪) X p j x z := fun j x z => by
    have h1 : trGen_N d w j z x = trGen_N d w j x z := by
      rw [trGen_N, Matrix.neg_apply, Matrix.neg_apply, loc_mdm, loc_mdm]
      congr 1
      have hs : ∀ x z, passiveC d.C w z x = passiveC d.C w x z := hsymW
      exact Finset.sum_congr rfl fun k _ => by rw [hs k z, hs x k]; ring
    rw [hNX, of_apply, of_apply, h1, hsymW x z, mul_comm (d.mass z)]
  refine ⟨fun S => ?_, ?_, tg_bracket _ _ hP0 hquad', tg_bracket' _ _ hP0 hNsym hquad'⟩
  · refine (hsetE S).trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (tg_opNorm_nonneg _)) hRe)
    rw [hVV]
    refine h2τ.trans (mul_le_mul_of_nonneg_right ?_ hV00)
    have : 0 ≤ 2 * A * CP := by positivity
    linarith
  · have hV : 0 ≤ V := by rw [hVV]; positivity
    refine (tg_opNorm_iff hV).1 ?_
    have hone : restr (Finset.univ : Finset (Site l)) = 1 := by
      simp [restr]
    have h1 := hsetE Finset.univ
    rw [hone, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, hXp] at h1
    refine h1.trans ?_
    have h2 := mul_le_mul h2τ (tg_K_op d hm hc hCP.le hsymW hrow') (tg_opNorm_nonneg _)
      (by positivity : 0 ≤ 2 * A * V0)
    have h3 := mul_le_mul_of_nonneg_left hV0e hR0.le
    have h4 : 0 ≤ 2 * A * V0 := by positivity
    rw [hVV]
    linarith

end Anderson2D.PathWarm
