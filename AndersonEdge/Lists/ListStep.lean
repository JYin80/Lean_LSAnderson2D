module

public import AndersonEdge.Lists.ListDrift
public import AndersonEdge.Stage.ProcessRoot
public import Anderson2D.Source.Step

/-!
# One grid step of the two charges (§20.2 [sub:closure-4])
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.CommonJump

noncomputable section

namespace AndersonEdge

open Anderson2D.Stage hiding baseData

/-- The states of the stage `j` of the warm stage: the node `k_j + i` before the end and the
incoming state of the next join at the end. -/
def edgeDs {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j i : ℕ) : RespData l :=
  if i < k (j + 1) - k j then stageDataE E u γ 𝔟 ρ m g ℰ k ω (k j + i)
  else stagePreE E u γ 𝔟 ρ m g ℰ k ω (j + 1)

section Chain

open Anderson2D.Warm Anderson2D.Lists
open Anderson2D.Stage renaming baseData → libData, baseBranch → libBranch
open Anderson2D.Fourier (freeKernel)

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-! ### Rules for the noise and the generator -/

/-! ### Rules for the noise and the generator -/

section Calculus

open Filter Topology

/-- A `C²` function of the state is `C²` in the potential at a fixed time. -/
private theorem listStep_sZ {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- A `C²` function of the state is differentiable in time at a fixed potential. -/
private theorem listStep_sS {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : DifferentiableAt ℝ (fun s => F (p.1, s)) p.2 :=
  (hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)

omit [NeZero l] in
/-- The noise of a constant vanishes. -/
private theorem listStep_nz_const (γ : ℝ) (c : ℂ) (p : (Site l → ℝ) × ℝ) (j : Site l) :
    noiseCoef γ (fun _ => c) p j = 0 := by
  simp [noiseCoef]

/-- The generator of a constant vanishes. -/
private theorem listStep_gen_const (γ : ℝ) (c : ℂ) (p : (Site l → ℝ) × ℝ) :
    gen γ (fun _ => c) p = 0 := by
  simp [gen, iteratedFDeriv_const_of_ne two_ne_zero]

/-- The noise is additive. -/
private theorem listStep_nz_add (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) (j : Site l) :
    noiseCoef γ (fun p' => F p' + G p') p j = noiseCoef γ F p j + noiseCoef γ G p j := by
  simp only [noiseCoef]
  rw [fderiv_fun_add ((listStep_sZ hF).differentiableAt (by norm_num))
    ((listStep_sZ hG).differentiableAt (by norm_num))]
  simp [mul_add]

/-- The generator is additive. -/
private theorem listStep_gen_add (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) :
    gen γ (fun p' => F p' + G p') p = gen γ F p + gen γ G p := by
  simp only [gen]
  rw [deriv_fun_add (listStep_sS hF) (listStep_sS hG),
    show (fun Z => F (Z, p.2) + G (Z, p.2)) = (fun Z => F (Z, p.2)) + (fun Z => G (Z, p.2))
      from rfl, iteratedFDeriv_add_apply (listStep_sZ hF) (listStep_sZ hG)]
  simp only [add_apply, Finset.sum_add_distrib]
  ring

/-- The noise of a finite sum. -/
private theorem listStep_nz_sum (γ : ℝ) {ι : Type*} (s : Finset ι) {F : ι → (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ∀ i, ContDiffAt ℝ 2 (F i) p) (j : Site l) :
    noiseCoef γ (fun p' => ∑ i ∈ s, F i p') p j = ∑ i ∈ s, noiseCoef γ (F i) p j := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using listStep_nz_const γ 0 p j
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [listStep_nz_add γ (hF i) (ContDiffAt.sum fun k _ => hF k) j, ih]

/-- The generator of a finite sum. -/
private theorem listStep_gen_sum (γ : ℝ) {ι : Type*} (s : Finset ι) {F : ι → (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ∀ i, ContDiffAt ℝ 2 (F i) p) :
    gen γ (fun p' => ∑ i ∈ s, F i p') p = ∑ i ∈ s, gen γ (F i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using listStep_gen_const γ 0 p
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [listStep_gen_add γ (hF i) (ContDiffAt.sum fun k _ => hF k), ih]

/-- The noise of a constant multiple. -/
private theorem listStep_nz_cmul {γ : ℝ} (hγ : 0 < γ) (c : ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) (j : Site l) :
    noiseCoef γ (fun p' => c * F p') p j = c * noiseCoef γ F p j := by
  rw [(gen_prod_rule hγ (contDiffAt_const (c := c)) hF).1 j, listStep_nz_const]
  ring

/-- The generator of a constant multiple. -/
private theorem listStep_gen_cmul {γ : ℝ} (hγ : 0 < γ) (c : ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    gen γ (fun p' => c * F p') p = c * gen γ F p := by
  rw [(gen_prod_rule hγ (contDiffAt_const (c := c)) hF).2, listStep_gen_const]
  simp [listStep_nz_const]

/-- A coordinate of the potential is smooth. -/
private theorem listStep_coord_smooth (x : Site l) (p : (Site l → ℝ) × ℝ) :
    ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((p'.1 x : ℝ) : ℂ)) p := by
  have h0 : ContDiff ℝ 2 (fun p' : (Site l → ℝ) × ℝ => p'.1 x) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp h0).contDiffAt

/-- The noise and generator of a coordinate of the potential. -/
private theorem listStep_coord (γ : ℝ) (x : Site l) (p : (Site l → ℝ) × ℝ) :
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

/-- The inverse rule: the noise and generator of `(A + diag D)⁻¹` for a diagonal function `D` of
the state. -/
private theorem listStep_inv {γ : ℝ} (hγ : 0 < γ) (A : Matrix (Site l) (Site l) ℂ)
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
      rw [listStep_nz_const, listStep_nz_add γ (hsum a b) ((hD a).mul (hs a b)),
        listStep_nz_sum γ _ (fun k => contDiffAt_const.mul (hs k b)),
        (gen_prod_rule hγ (hD a) (hs a b)).1 j] at h2
      simp only [fun k => listStep_nz_cmul hγ (A a k) (hs k b) j] at h2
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
    rw [listStep_gen_const, listStep_gen_add γ (hsum a b) ((hD a).mul (hs a b)),
      listStep_gen_sum γ _ (fun k => contDiffAt_const.mul (hs k b)),
      (gen_prod_rule hγ (hD a) (hs a b)).2] at h2
    simp only [fun k => listStep_gen_cmul hγ (A a k) (hs k b)] at h2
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
/-! ### The response of the resolvent and of the source observables -/

section Resp

open Filter Topology

variable {H0 : Matrix (Site l) (Site l) ℂ}

/-- `U = RGS` with `R` as a matrix. -/
private theorem listStep_srcU (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ) :
    srcU d S = step_R d * d.G * S.map Complex.ofReal := rfl

/-- `R G R = C`. -/
private theorem listStep_RGR (d : RespData l) (hβ : 0 < d.β) : step_R d * d.G * step_R d = d.C := by
  ext x z
  have hs : ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) = ((d.β : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  rw [step_R, mul_diagonal, diagonal_mul, Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
  simp only [RespData.C, of_apply]
  push_cast
  rw [← hs]
  ring

/-- The second-order term of the response: `∑_j diag ξ(j) C diag ξ(j) = B + diag(ν/y)`. -/
private theorem listStep_Vc (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hdet : IsUnit (1 - d.Qd).det) (hG : ∀ x, d.ν x = d.G x x) :
    d.Vc = diagonal (fun k => d.v k - d.ν k / ((d.y k : ℝ) : ℂ)) +
      ∑ j, diagonal (d.ξ j) * d.C * diagonal (d.ξ j) := by
  have h1 : ∑ j, diagonal (d.ξ j) * d.C * diagonal (d.ξ j) =
      d.B + diagonal (fun k => d.ν k / ((d.y k : ℝ) : ℂ)) := by
    have h2 : diagonal (fun k => d.ν k / ((d.y k : ℝ) : ℂ)) =
        ∑ j, diagonal (d.Zdir j) * d.C * diagonal (d.Zdir j) := by
      ext a b
      rw [Matrix.sum_apply]
      simp only [mul_diagonal, diagonal_mul]
      rw [Finset.sum_eq_single a (fun j _ hj => by simp [RespData.Zdir, Ne.symm hj]) (by simp)]
      by_cases hab : a = b
      · subst hab
        have hy' : ((d.y a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy a).ne'
        have hβ' : ((d.β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
        have hw : d.m * d.mass a = d.β * d.y a ^ 2 := by
          simp only [RespData.mass, RespData.h]
          field_simp
        have hw0 : 0 < d.β * d.y a ^ 2 := mul_pos hβ (pow_pos (hy a) 2)
        have e1 : ((1 / Real.sqrt (d.β * d.y a ^ 2) : ℝ) : ℂ) *
            ((1 / Real.sqrt (d.β * d.y a ^ 2) : ℝ) : ℂ) = ((1 / (d.β * d.y a ^ 2) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt hw0.le, one_mul]
        have e2 : d.C a a = ((d.β * d.y a : ℝ) : ℂ) * d.ν a := by
          simp only [RespData.C, of_apply, hG a]
          have : ((Real.sqrt (d.y a) : ℝ) : ℂ) * ((Real.sqrt (d.y a) : ℝ) : ℂ) =
              ((d.y a : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy a).le]
          push_cast
          rw [← this]
          ring
        simp only [diagonal_apply_eq, RespData.Zdir, ite_true, hw]
        rw [mul_comm (((1 / Real.sqrt (d.β * d.y a ^ 2) : ℝ) : ℂ)), mul_assoc, e1, e2]
        push_cast
        field_simp
      · simp [diagonal_apply_ne _ hab, RespData.Zdir, Ne.symm hab]
    rw [h2, RespData.B, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hξ : d.ξ j = fun x => d.Zdir j x - d.u j x := by
      funext x
      rw [loc_u_eq d hdet]
      ring
    ext a b
    simp only [hξ, Matrix.add_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul]
    ring
  rw [h1, RespData.Vc]
  ext a b
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.add_apply, diagonal_apply_eq]
    ring
  · simp [diagonal_apply_ne _ hab]

/-- The resolvent of a base branch as the inverse of a fixed matrix plus a diagonal function of the
state. -/
private theorem listStep_Ginv {E γ Y : ℝ} (hY : 0 < Y) {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch' H0 E γ ν U) {p' : (Site l → ℝ) × ℝ}
    (hp' : p' ∈ U) :
    IsUnit ((Y : ℂ) • (H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
        diagonal (fun x => (Y : ℂ) * ((p'.1 x : ℝ) : ℂ) +
          (-(Y : ℂ)) * (((remVar γ p'.2 : ℝ) : ℂ) * ν p' x))).det ∧
    (libBranch H0 E γ Y ν p').G =
      ((Y : ℂ) • (H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
        diagonal (fun x => (Y : ℂ) * ((p'.1 x : ℝ) : ℂ) +
          (-(Y : ℂ)) * (((remVar γ p'.2 : ℝ) : ℂ) * ν p' x)))⁻¹ := by
  have hdet := (hν.2.2 p' hp').1
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  set P := fieldPencil (respHam' H0 p'.1) E (remVar γ p'.2) (ν p') with hP
  have hG : (libBranch H0 E γ Y ν p').G = ((Y⁻¹ : ℝ) : ℂ) • P⁻¹ := rfl
  have h1 : ((Y : ℂ) • P) * (libBranch H0 E γ Y ν p').G = 1 := by
    rw [hG, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_nonsing_inv _ hdet]
    push_cast
    rw [mul_inv_cancel₀ hY', one_smul]
  have h2 : (Y : ℂ) • P = (Y : ℂ) • (H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
        diagonal (fun x => (Y : ℂ) * ((p'.1 x : ℝ) : ℂ) +
          (-(Y : ℂ)) * (((remVar γ p'.2 : ℝ) : ℂ) * ν p' x)) := by
    rw [hP]
    ext x z
    by_cases h : x = z
    · subst h
      simp [fieldPencil, respHam']
      ring
    · simp [fieldPencil, respHam', h, one_apply_ne h]
  rw [← h2]
  exact ⟨IsUnit.of_mul_eq_one _ (by rw [← det_mul, h1, det_one]),
    (Matrix.inv_eq_right_inv h1).symm⟩

/-- The noise and the generator of the resolvent along a base branch. -/
private theorem listStep_resp {E γ Y a C₀ 𝔟 : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState' H0 E γ Y a C₀ 𝔟 ν U p) :
    let d := libBranch H0 E γ Y ν p
    let X : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ := fun p' => (libBranch H0 E γ Y ν p').G
    (∀ a b, ContDiffAt ℝ 2 (fun p' => X p' a b) p) ∧
    (∀ j, noiseM γ X p j = -(d.G * step_R d * diagonal (d.ξ j) * (step_R d * d.G))) ∧
    genM γ X p = d.G * step_R d * d.Vc * (step_R d * d.G) := by
  have ⟨hRS, hγ, hY, _, hν, hp, hinv, _⟩ := hst
  intro d X
  have hm : 0 < d.m := by
    change 0 < 1 / (γ * Y)
    positivity
  have hrv0 : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have hβ : 0 < d.β := by
    change 0 < Y ^ 2 * remVar γ p.2
    positivity
  have hy : ∀ x, 0 < d.y x := (loc_wardU hRS hγ hY hν hp).2.2
  have S := loc_smooth hγ hY hν hp
  have hβd : d.β = Y ^ 2 * remVar γ p.2 := rfl
  have hνd : ∀ k, ν p k = (Y : ℂ) * d.ν k := fun k => by
    have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
    change ν p k = (Y : ℂ) * (ν p k / (Y : ℂ))
    field_simp
  have hνi : ∀ k, (ν p k).im = Y * d.y k := fun k => by
    rw [hνd, Complex.im_ofReal_mul]
    rfl
  have hGν : ∀ x, d.ν x = d.G x x := fun x => by
    change ν p x / (Y : ℂ) = ((Y⁻¹ : ℝ) : ℂ) * _
    rw [(hν.2.2 p hp).2.1 x]
    push_cast
    rw [div_eq_inv_mul]
  refine ⟨S.2.1, ?_⟩
  set A := (Y : ℂ) • (H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) with hA
  set D : (Site l → ℝ) × ℝ → Site l → ℂ := fun p' x => (Y : ℂ) * ((p'.1 x : ℝ) : ℂ) +
    (-(Y : ℂ)) * (((remVar γ p'.2 : ℝ) : ℂ) * ν p' x) with hD
  have hGD : ∀ p' ∈ U, X p' = (A + diagonal (D p'))⁻¹ := fun p' hp' => (listStep_Ginv hY hν hp').2
  have hdet : IsUnit (A + diagonal (D p)).det := (listStep_Ginv hY hν hp).1
  have hνs : ∀ k, ContDiffAt ℝ 2 (fun p' => ν p' k) p := fun k =>
    (contDiffAt_pi.1 (hν.2.1.contDiffAt (hν.1.mem_nhds hp)) k).of_le (by norm_num)
  have hrvY : (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) = fun p' =>
      (((Y ^ 2)⁻¹ : ℝ) : ℂ) * (((libBranch H0 E γ Y ν p').β : ℝ) : ℂ) := by
    funext p'
    rw [← Complex.ofReal_mul]
    congr 1
    change remVar γ p'.2 = (Y ^ 2)⁻¹ * (Y ^ 2 * remVar γ p'.2)
    field_simp
  have hrs : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p := by
    rw [hrvY]
    exact contDiffAt_const.mul S.2.2.2
  have hrn : ∀ j, noiseCoef γ (fun p' => ((remVar γ p'.2 : ℝ) : ℂ)) p j = 0 := fun j => by
    rw [hrvY, listStep_nz_cmul hγ _ S.2.2.2, (loc_resp hst j j j).2.2.1, mul_zero]
  have hrg : gen γ (fun p' => ((remVar γ p'.2 : ℝ) : ℂ)) p = -((remVar γ p.2 : ℝ) : ℂ) := by
    rw [hrvY, listStep_gen_cmul hγ _ S.2.2.2, (loc_resp hst 0 0 0).2.2.2.1, congrFun hrvY p]
    ring
  have hs1 : ∀ k, ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => (Y : ℂ) * ((p'.1 k : ℝ) : ℂ)) p :=
    fun k => contDiffAt_const.mul (listStep_coord_smooth k p)
  have hs2 : ∀ k, ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ =>
      (-(Y : ℂ)) * (((remVar γ p'.2 : ℝ) : ℂ) * ν p' k)) p := fun k =>
    contDiffAt_const.mul (hrs.mul (hνs k))
  have hDs : ∀ k, ContDiffAt ℝ 2 (fun p' => D p' k) p := fun k => (hs1 k).add (hs2 k)
  have h4 : ∀ k, (Y : ℂ) * (((remVar γ p.2 : ℝ) : ℂ) * ((((ν p k).im : ℝ) : ℂ))) =
      ((d.β * d.y k : ℝ) : ℂ) := fun k => by
    rw [hνi, hβd]
    push_cast
    ring
  have hdetQ : IsUnit (1 - d.Qd).det := hinv.1
  have hDn : ∀ j k, noiseCoef γ (fun p' => D p' k) p j =
      ((d.β * d.y k : ℝ) : ℂ) * d.ξ j k := fun j k => by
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
        have : (d.y k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy k).ne'
        push_cast
        rw [← hsβ2]
        field_simp
      · simp [hkj]
    have h5 := loc_u_eq d hdetQ j k
    simp only [hD]
    rw [listStep_nz_add γ (hs1 k) (hs2 k),
      listStep_nz_cmul hγ _ (listStep_coord_smooth k p), listStep_nz_cmul hγ _ (hrs.mul (hνs k)),
      (listStep_coord γ k p).1 j,
      (gen_prod_rule hγ hrs (hνs k)).1 j, hrn, (baseBranch_coeff hst j k).1]
    change _ + _ * (0 * _ + _ * (_ * d.u j k)) = _
    linear_combination (-1 : ℂ) * h3 - d.u j k * h4 k - ((d.β * d.y k : ℝ) : ℂ) * h5
  have hDg : ∀ k, -gen γ (fun p' => D p' k) p =
      ((d.β * d.y k : ℝ) : ℂ) * (d.v k - d.ν k / ((d.y k : ℝ) : ℂ)) := fun k => by
    have h5 : (Y : ℂ) * (((remVar γ p.2 : ℝ) : ℂ) * ν p k) = (d.β : ℂ) * d.ν k := by
      rw [hνd, hβd]
      push_cast
      ring
    have h6 : d.ν k / ((d.y k : ℝ) : ℂ) * ((d.y k : ℝ) : ℂ) = d.ν k :=
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (hy k).ne')
    simp only [hD]
    rw [listStep_gen_add γ (hs1 k) (hs2 k),
      listStep_gen_cmul hγ _ (listStep_coord_smooth k p), listStep_gen_cmul hγ _ (hrs.mul (hνs k)),
      (listStep_coord γ k p).2,
      (gen_prod_rule hγ hrs (hνs k)).2, hrg, (baseBranch_coeff hst k k).2]
    simp only [hrn, zero_mul, Finset.sum_const_zero]
    change -(_ + _ * (_ + _ * (_ * d.v k) + 0)) = _
    have h4' := h4 k
    push_cast at h4' ⊢
    linear_combination d.v k * h4' - h5 + (d.β : ℂ) * h6
  obtain ⟨-, hFn, hFg⟩ := listStep_inv hγ A hDs hdet
  have hev : ∀ᶠ p' in 𝓝 p, p' ∈ U := hν.1.mem_nhds hp
  have hev' : ∀ a b, (fun p' => X p' a b) =ᶠ[𝓝 p] fun p' => (A + diagonal (D p'))⁻¹ a b :=
    fun a b => hev.mono fun p' hp' => by beta_reduce; rw [hGD p' hp']
  have hn1 : ∀ j, noiseM γ X p j = noiseM γ (fun p' => (A + diagonal (D p'))⁻¹) p j := fun j => by
    ext a b
    exact loc_nz_congr γ (hev' a b) j
  have hg1 : genM γ X p = genM γ (fun p' => (A + diagonal (D p'))⁻¹) p := by
    ext a b
    exact loc_gen_congr γ (hev' a b)
  have hG0 : (A + diagonal (D p))⁻¹ = d.G := (hGD p hp).symm
  have hrr : ∀ w : Site l → ℂ, diagonal (fun k => ((d.β * d.y k : ℝ) : ℂ) * w k) =
      step_R d * diagonal w * step_R d := fun w => by
    rw [step_R, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext k
    have : ((d.β * d.y k : ℝ) : ℂ) = ((Real.sqrt (d.β * d.y k) : ℝ) : ℂ) *
        ((Real.sqrt (d.β * d.y k) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_pos hβ (hy k)).le]
    rw [this]
    ring
  refine ⟨fun j => ?_, ?_⟩
  · rw [hn1, hFn, hG0]
    simp only [hDn]
    rw [hrr]
    simp only [Matrix.mul_assoc]
  · rw [hg1, hFg, hG0, listStep_Vc d hm hβ hy hdetQ hGν, diagonal_neg]
    simp only [hDn, hDg]
    rw [hrr]
    simp only [hrr]
    rw [← listStep_RGR d hβ]
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_mul, Finset.mul_sum, Matrix.mul_assoc]

/-- The noise and the generator of `L X R` for fixed matrices `L, R`. -/
private theorem listStep_bil {κ κ' : Type*} {γ : ℝ} (hγ : 0 < γ) (L : Matrix κ (Site l) ℂ)
    (R : Matrix (Site l) κ' ℂ) {X : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ}
    {p : (Site l → ℝ) × ℝ} (hX : ∀ a b, ContDiffAt ℝ 2 (fun p' => X p' a b) p) (i : κ) (j : κ') :
    ContDiffAt ℝ 2 (fun p' => (L * X p' * R) i j) p ∧
    (∀ k, noiseCoef γ (fun p' => (L * X p' * R) i j) p k = (L * noiseM γ X p k * R) i j) ∧
    gen γ (fun p' => (L * X p' * R) i j) p = (L * genM γ X p * R) i j := by
  have e : ∀ M : Matrix (Site l) (Site l) ℂ, (L * M * R) i j =
      ∑ b, ∑ a, (L i a * R b j) * M a b := fun M => by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hs : ∀ a b, ContDiffAt ℝ 2 (fun p' => (L i a * R b j) * X p' a b) p := fun a b =>
    contDiffAt_const.mul (hX a b)
  have hs' : ∀ b, ContDiffAt ℝ 2 (fun p' => ∑ a, (L i a * R b j) * X p' a b) p := fun b =>
    ContDiffAt.sum fun a _ => hs a b
  simp only [e]
  refine ⟨ContDiffAt.sum fun b _ => hs' b, fun k => ?_, ?_⟩
  · rw [listStep_nz_sum γ _ hs']
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [listStep_nz_sum γ _ fun a => hs a b]
    exact Finset.sum_congr rfl fun a _ => by rw [listStep_nz_cmul hγ _ (hX a b)]; rfl
  · rw [listStep_gen_sum γ _ hs']
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [listStep_gen_sum γ _ fun a => hs a b]
    exact Finset.sum_congr rfl fun a _ => by rw [listStep_gen_cmul hγ _ (hX a b)]; rfl

/-- The noise and generator of the square of a function with real data. -/
private theorem listStep_sq {γ : ℝ} (hγ : 0 < γ) {f : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hf : ContDiffAt ℝ 2 f p) {f₀ g : ℝ} {n : Site l → ℝ} (h0 : f p = (f₀ : ℂ))
    (hg : gen γ f p = (g : ℂ)) (hn : ∀ j, noiseCoef γ f p j = (n j : ℂ)) :
    ContDiffAt ℝ 2 (fun q => f q * f q) p ∧
    gen γ (fun q => f q * f q) p = ((2 * f₀ * g + ∑ j, n j ^ 2 : ℝ) : ℂ) := by
  refine ⟨hf.mul hf, ?_⟩
  rw [(gen_prod_rule hγ hf hf).2, h0, hg]
  simp only [hn]
  push_cast
  rw [show (∑ j, (n j : ℂ) * (n j : ℂ)) = ∑ j, (n j : ℂ) ^ 2 from
    Finset.sum_congr rfl fun j _ => by ring]
  ring

/-- The squared modulus: value, noise and generator in terms of those of the function. -/
private theorem listStep_absSq {γ : ℝ} (hγ : 0 < γ) {f : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ}
    (hf : ContDiffAt ℝ 2 f p) {u g : ℂ} {n : Site l → ℂ} (h0 : f p = u)
    (hn : ∀ j, noiseCoef γ f p j = n j) (hg : gen γ f p = g) :
    ContDiffAt ℝ 2 (fun q => f q * starRingEnd ℂ (f q)) p ∧
    f p * starRingEnd ℂ (f p) = ((‖u‖ ^ 2 : ℝ) : ℂ) ∧
    (∀ j, noiseCoef γ (fun q => f q * starRingEnd ℂ (f q)) p j =
      ((2 * (star u * n j).re : ℝ) : ℂ)) ∧
    gen γ (fun q => f q * starRingEnd ℂ (f q)) p =
      ((2 * (star u * g).re + ∑ j, (star (n j) * n j).re : ℝ) : ℂ) := by
  set σ : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap with hσ
  have hσa : ∀ c, σ c = starRingEnd ℂ c := fun c => rfl
  have P := loc_prod_clm hγ σ hf
  have hre : ∀ z w : ℂ, z * starRingEnd ℂ w + w * starRingEnd ℂ z =
      ((2 * (star w * z).re : ℝ) : ℂ) := fun z w => by
    apply Complex.ext
    · simp [Complex.mul_re]
      ring
    · simp [Complex.mul_im]
      ring
  refine ⟨hf.mul (σ.contDiff.contDiffAt.comp p hf), ?_, fun j => ?_, ?_⟩
  · rw [h0, Complex.mul_conj', ← Complex.ofReal_pow]
  · refine (P.1 j).trans ?_
    rw [h0, hn, hσa, hσa, hre]
  · refine P.2.trans ?_
    rw [h0, hg, hσa, hσa, hre, Complex.ofReal_add, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hn, hσa]
    apply Complex.ext
    · simp [Complex.mul_re]
    · simp [Complex.mul_im]
      ring

/-- The noise of a real-linear function. -/
private theorem listStep_nz_clm (γ : ℝ) (L : ℂ →L[ℝ] ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) (j : Site l) :
    noiseCoef γ (fun p' => L (F p')) p j = L (noiseCoef γ F p j) := by
  simp only [noiseCoef]
  have h := L.fderiv_comp_left ((listStep_sZ hF).differentiableAt (by norm_num))
  simp only [Function.comp_def] at h
  rw [h, ContinuousLinearMap.comp_apply, ← Complex.real_smul, ← Complex.real_smul, L.map_smul]

/-- The generator of a real-linear function. -/
private theorem listStep_gen_clm (γ : ℝ) (L : ℂ →L[ℝ] ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    gen γ (fun p' => L (F p')) p = L (gen γ F p) := by
  simp only [gen]
  have h1' : deriv (fun s => L (F (p.1, s))) p.2 = L (deriv (fun s => F (p.1, s)) p.2) :=
    (L.hasFDerivAt.comp_hasDerivAt p.2 (listStep_sS hF).hasDerivAt).deriv
  have h2 := L.iteratedFDeriv_comp_left (listStep_sZ hF) (i := 2) le_rfl
  simp only [Function.comp_def] at h2
  rw [h1', h2]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
  rw [map_add, ← Complex.real_smul, ← Complex.real_smul, L.map_smul, map_sum]

/-- With `R` frozen at `p`, the function `R G S` equals `U` at `p`, with the stated noise and
drift. -/
private theorem listStep_U {E γ Y a C₀ 𝔟 : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState' H0 E γ Y a C₀ 𝔟 ν U p) (S : Matrix (Site l) (Fin kk) ℝ) (x : Site l)
    (j : Fin kk) :
    let d := libBranch H0 E γ Y ν p
    let Ψ : (Site l → ℝ) × ℝ → ℂ := fun q =>
      (step_R d * (libBranch H0 E γ Y ν q).G * S.map Complex.ofReal) x j
    ContDiffAt ℝ 2 Ψ p ∧ Ψ p = srcU d S x j ∧ (∀ i, noiseCoef γ Ψ p i = srcN d S i x j) ∧
      gen γ Ψ p = (d.C * d.Vc * srcU d S) x j := by
  have hγ := hst.2.1
  have hY := hst.2.2.1
  intro d Ψ
  have hd : d = libBranch H0 E γ Y ν p := rfl
  have hβ : 0 < d.β := by
    change 0 < Y ^ 2 * (γ * Real.exp (-p.2))
    positivity
  obtain ⟨hs, hn, hg⟩ := listStep_resp hst
  obtain ⟨h1, h2, h3⟩ := listStep_bil hγ (step_R d) (S.map Complex.ofReal) hs x j
  refine ⟨h1, rfl, fun i => ?_, ?_⟩
  · rw [h2 i, hn i, srcN, ← listStep_RGR d hβ]
    simp only [listStep_srcU, ← hd, Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
  · rw [h3, hg, ← listStep_RGR d hβ]
    simp only [listStep_srcU, ← hd, Matrix.mul_assoc]

/-- The squared row of `R G S`: value, noise and generator at `p`. -/
private theorem listStep_row {E γ Y a C₀ 𝔟 : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState' H0 E γ Y a C₀ 𝔟 ν U p) (S : Matrix (Site l) (Fin kk) ℝ) (x : Site l) :
    let d := libBranch H0 E γ Y ν p
    let A : (Site l → ℝ) × ℝ → ℂ := fun q => ∑ j,
      (step_R d * (libBranch H0 E γ Y ν q).G * S.map Complex.ofReal) x j *
        starRingEnd ℂ ((step_R d * (libBranch H0 E γ Y ν q).G * S.map Complex.ofReal) x j)
    ContDiffAt ℝ 2 A p ∧ A p = ((∑ j, ‖srcU d S x j‖ ^ 2 : ℝ) : ℂ) ∧
      (∀ i, noiseCoef γ A p i = ((2 * (∑ j, star (srcU d S x j) * srcN d S i x j).re : ℝ) : ℂ)) ∧
      gen γ A p = ((2 * (∑ j, star (srcU d S x j) * (d.C * d.Vc * srcU d S) x j).re +
        ∑ i, (∑ j, star (srcN d S i x j) * srcN d S i x j).re : ℝ) : ℂ) := by
  have hγ := hst.2.1
  intro d A
  have hU := fun j => listStep_U hst S x j
  have h := fun j => listStep_absSq hγ (hU j).1 (hU j).2.1 (hU j).2.2.1 (hU j).2.2.2
  refine ⟨ContDiffAt.sum fun j _ => (h j).1, ?_, fun i => ?_, ?_⟩
  · rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ => (h j).2.1
  · refine (listStep_nz_sum γ Finset.univ (fun j => (h j).1) i).trans ?_
    rw [Complex.re_sum, Finset.mul_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ => (h j).2.2.1 i
  · refine (listStep_gen_sum γ Finset.univ fun j => (h j).1).trans ?_
    rw [Finset.sum_congr rfl fun j _ => (h j).2.2.2, ← Complex.ofReal_sum, Finset.sum_add_distrib]
    congr 2
    · rw [Complex.re_sum, Finset.mul_sum]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [Complex.re_sum]

/-- `F` of a state with positive data in terms of the rows of `G S`. -/
private theorem listStep_srcF (d : RespData l) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (S : Matrix (Site l) (Fin kk) ℝ) :
    srcF d S = ∑ x, d.β / kk * (∑ j, ‖(d.G * S.map Complex.ofReal) x j‖ ^ 2) ^ 2 := by
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : ∀ j, ‖srcU d S x j‖ ^ 2 =
      d.β * d.y x * ‖(d.G * S.map Complex.ofReal) x j‖ ^ 2 := fun j => by
    rw [srcU, Matrix.mul_assoc, diagonal_mul, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt (mul_pos hβ (hy x)).le]
  simp only [h1, ← Finset.mul_sum, jumpW]
  rcases eq_or_ne (kk : ℝ) 0 with h | h
  · simp [h]
  · have := hy x
    field_simp

/-- The generator of `F` along a base branch is the drift of `I` over `k/K`, and its noise is the
first-order expansion of the squared rows. -/
private theorem listStep_gen_F {E γ Y a C₀ 𝔟 : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState' H0 E γ Y a C₀ 𝔟 ν U p) (S : Matrix (Site l) (Fin kk) ℝ) (hk : 1 ≤ kk) :
    gen γ (fun q => ((srcF (libBranch H0 E γ Y ν q) S : ℝ) : ℂ)) p =
      ((driftI (libBranch H0 E γ Y ν p) S / (kk / (libBranch H0 E γ Y ν p).m) : ℝ) : ℂ) ∧
    ∀ j, noiseCoef γ (fun q => ((srcF (libBranch H0 E γ Y ν q) S : ℝ) : ℂ)) p j =
      (((∑ x, (libBranch H0 E γ Y ν p).mass x * (2 * srcPhi (libBranch H0 E γ Y ν p) S x *
        (2 * srcRowRe (libBranch H0 E γ Y ν p) (srcU (libBranch H0 E γ Y ν p) S)
          (srcN (libBranch H0 E γ Y ν p) S j) x))) /
        (kk / (libBranch H0 E γ Y ν p).m) : ℝ) : ℂ) := by
  have ⟨hRS, hγ, hY, _, hν, hp, hinv, _⟩ := hst
  have hβp : ∀ p', 0 < (libBranch H0 E γ Y ν p').β := fun p' => by
    change 0 < Y ^ 2 * (γ * Real.exp (-p'.2))
    positivity
  have hyp : ∀ p' ∈ U, ∀ x, 0 < (libBranch H0 E γ Y ν p').y x := fun p' hp' =>
    (loc_wardU hRS hγ hY hν hp').2.2
  set d := libBranch H0 E γ Y ν p with hd
  have hm : 0 < d.m := by
    change 0 < 1 / (γ * Y)
    positivity
  have hβ : 0 < d.β := hβp p
  have hy : ∀ x, 0 < d.y x := hyp p hp
  have hkk : (0 : ℝ) < kk := by exact_mod_cast hk
  have hA := fun x => listStep_row hst S x
  set A : Site l → (Site l → ℝ) × ℝ → ℂ := fun x q => ∑ j,
      (step_R d * (libBranch H0 E γ Y ν q).G * S.map Complex.ofReal) x j *
        starRingEnd ℂ ((step_R d * (libBranch H0 E γ Y ν q).G * S.map Complex.ofReal) x j)
    with hAdef
  set c : Site l → ℂ := fun x => (((kk * d.β ^ 2 * d.y x ^ 2)⁻¹ : ℝ) : ℂ) with hc
  have hA2 := fun x => listStep_sq hγ (hA x).1 (hA x).2.1 (hA x).2.2.2 (hA x).2.2.1
  have hAv : ∀ x, A x p = ((∑ j, ‖srcU d S x j‖ ^ 2 : ℝ) : ℂ) := fun x => (hA x).2.1
  have hF : ∀ q ∈ U, ((srcF (libBranch H0 E γ Y ν q) S : ℝ) : ℂ) =
      ∑ x, (((libBranch H0 E γ Y ν q).β : ℝ) : ℂ) * (c x * (A x q * A x q)) := fun q hq => by
    rw [listStep_srcF _ (hβp q) (hyp q hq), Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : A x q = ((d.β * d.y x *
        ∑ j, ‖((libBranch H0 E γ Y ν q).G * S.map Complex.ofReal) x j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [hAdef]
      rw [Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.mul_conj', ← Complex.ofReal_pow, step_R, Matrix.mul_assoc, diagonal_mul,
        norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (mul_pos hβ (hy x)).le]
    rw [h1, hc]
    simp only [← Complex.ofReal_mul]
    congr 1
    have := hy x
    field_simp
  have hev : (fun q => ((srcF (libBranch H0 E γ Y ν q) S : ℝ) : ℂ)) =ᶠ[𝓝 p] fun q =>
      ∑ x, (((libBranch H0 E γ Y ν q).β : ℝ) : ℂ) * (c x * (A x q * A x q)) :=
    (show ∀ᶠ q in 𝓝 p, q ∈ U from hν.1.mem_nhds hp).mono hF
  have hβs := (loc_smooth hγ hY hν hp).2.2.2
  have hcs : ∀ x, ContDiffAt ℝ 2 (fun q => c x * (A x q * A x q)) p := fun x =>
    contDiffAt_const.mul (hA2 x).1
  refine ⟨?_, fun j => ?_⟩
  swap
  · rw [loc_nz_congr γ hev j, listStep_nz_sum γ _ (fun x => hβs.mul (hcs x)) j]
    have e : ∀ x, noiseCoef γ (fun q => (((libBranch H0 E γ Y ν q).β : ℝ) : ℂ) *
        (c x * (A x q * A x q))) p j =
        ((d.mass x * (2 * srcPhi d S x * (2 * srcRowRe d (srcU d S) (srcN d S j) x)) /
          (kk / d.m) : ℝ) : ℂ) := fun x => by
      have e1 : noiseCoef γ (fun q => A x q * A x q) p j =
          noiseCoef γ (A x) p j * A x p + A x p * noiseCoef γ (A x) p j :=
        (gen_prod_rule hγ (hA x).1 (hA x).1).1 j
      rw [(gen_prod_rule hγ hβs (hcs x)).1 j, (loc_resp hst j x x).2.2.1, zero_mul, zero_add,
        listStep_nz_cmul hγ _ (hA2 x).1, e1, hAv, (hA x).2.2.1 j, hc]
      simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, ← hd]
      refine congrArg Complex.ofReal ?_
      have hyx := hy x
      have hms : d.mass x = d.β * d.y x ^ 2 / d.m := by
        simp only [RespData.mass, RespData.h]
        ring
      simp only [srcPhi, srcRowRe, jumpW, hms]
      field_simp
      ring
    rw [Finset.sum_congr rfl fun x _ => e x, ← Complex.ofReal_sum, ← Finset.sum_div]
  rw [loc_gen_congr γ hev, listStep_gen_sum γ _ fun x => hβs.mul (hcs x)]
  have e : ∀ x, gen γ (fun q => (((libBranch H0 E γ Y ν q).β : ℝ) : ℂ) *
      (c x * (A x q * A x q))) p =
      ((-(d.mass x * srcPhi d S x ^ 2) + d.mass x * (2 * srcPhi d S x *
      (2 * srcRowRe d (srcU d S) (d.C * d.Vc * srcU d S) x +
        ∑ j, srcRowRe d (srcN d S j) (srcN d S j) x) +
    ∑ j, (2 * srcRowRe d (srcU d S) (srcN d S j) x) ^ 2)) / (kk / d.m) : ℝ) := fun x => by
    rw [(gen_prod_rule hγ hβs (hcs x)).2, (loc_resp hst x x x).2.2.2.1]
    simp only [fun j => (loc_resp hst j x x).2.2.1, zero_mul, Finset.sum_const_zero, add_zero]
    rw [listStep_gen_cmul hγ _ (hA2 x).1, (hA2 x).2, hAv, hc]
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_add, ← hd]
    congr 1
    have hyx := hy x
    have hms : d.mass x = d.β * d.y x ^ 2 / d.m := by
      simp only [RespData.mass, RespData.h]
      ring
    simp only [srcPhi, srcRowRe, jumpW, hms, ← Finset.sum_div, mul_div_assoc', div_pow]
    field_simp
  rw [Finset.sum_congr rfl fun x _ => e x, ← Complex.ofReal_sum]
  congr 1
  rw [driftI, srcI, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_neg_distrib]

/-- The generator of `H` along a base branch is its drift, and its noise is that of the Gram. -/
private theorem listStep_gen_H {E γ Y a C₀ 𝔟 : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState' H0 E γ Y a C₀ 𝔟 ν U p) (q : Src l kk) :
    gen γ (fun p' => ((srcH (libBranch H0 E γ Y ν p') q : ℝ) : ℂ)) p =
      ((driftH (libBranch H0 E γ Y ν p) q : ℝ) : ℂ) ∧
    ∀ j, noiseCoef γ (fun p' => ((srcH (libBranch H0 E γ Y ν p') q : ℝ) : ℂ)) p j =
      ((∑ i, ∑ i', 2 * (srcGram (libBranch H0 E γ Y ν p) q.1 - q.2) i i' *
        (-(((srcU (libBranch H0 E γ Y ν p) q.1)ᵀ *
          diagonal ((libBranch H0 E γ Y ν p).ξ j) *
          srcU (libBranch H0 E γ Y ν p) q.1) i i').im) : ℝ) : ℂ) := by
  have ⟨hRS, hγ, hY, _, hν, hp, hinv, _⟩ := hst
  set d := libBranch H0 E γ Y ν p with hd
  obtain ⟨hs, hn, hg⟩ := listStep_resp hst
  set S' : Matrix (Site l) (Fin kk) ℂ := q.1.map Complex.ofReal with hS'
  have hB := fun i i' => listStep_bil hγ S'ᵀ S' hs i i'
  have hβ : 0 < d.β := by
    change 0 < Y ^ 2 * (γ * Real.exp (-p.2))
    positivity
  have hy : ∀ x, 0 < d.y x := (loc_wardU hRS hγ hY hν hp).2.2
  have hGs : d.Gᵀ = d.G := by
    ext x z
    have h1 := (loc_wardU hRS hγ hY hν hp).1 x z
    have hr0 : ∀ x, ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) ≠ 0 := fun x =>
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hβ (hy x))).ne'
    rw [← hd, ← listStep_RGR d hβ, step_R, mul_diagonal, diagonal_mul, mul_diagonal,
      diagonal_mul] at h1
    rw [transpose_apply]
    apply mul_left_cancel₀ (mul_ne_zero (hr0 x) (hr0 z))
    linear_combination h1
  have hUt : S'ᵀ * d.G * step_R d = (srcU d q.1)ᵀ := by
    rw [listStep_srcU, transpose_mul, transpose_mul, hGs, step_R, diagonal_transpose,
      Matrix.mul_assoc]
  have hU : step_R d * d.G * S' = srcU d q.1 := rfl
  set L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.imCLM with hL
  have hLa : ∀ z, L z = ((z.im : ℝ) : ℂ) := fun z => rfl
  set f : Fin kk → Fin kk → (Site l → ℝ) × ℝ → ℂ := fun i i' p' =>
    L ((S'ᵀ * (libBranch H0 E γ Y ν p').G * S') i i') + ((-(q.2 i i') : ℝ) : ℂ) with hf
  have hgram : ∀ d' : RespData l, ∀ i i', ((S'ᵀ * d'.G * S') i i').im = srcGram d' q.1 i i' := by
    intro d' i i'
    rw [srcGram, Matrix.mul_apply, Matrix.mul_apply, Complex.im_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hS', map_apply, Complex.im_mul_ofReal, Matrix.mul_apply, Matrix.mul_apply, Complex.im_sum]
    congr 1
    exact Finset.sum_congr rfl fun z _ => by
      rw [transpose_apply, map_apply, Complex.im_ofReal_mul, transpose_apply, map_apply]
  have hfv : ∀ i i' p', f i i' p' =
      (((srcGram (libBranch H0 E γ Y ν p') q.1 - q.2) i i' : ℝ) : ℂ) := fun i i' p' => by
    simp only [hf]
    rw [hLa, hgram, ← Complex.ofReal_add, Matrix.sub_apply, sub_eq_add_neg]
  have hLs : ∀ i i', ContDiffAt ℝ 2 (fun p' => L ((S'ᵀ * (libBranch H0 E γ Y ν p').G * S') i i'))
      p := fun i i' => L.contDiff.contDiffAt.comp p (hB i i').1
  have hfs : ∀ i i', ContDiffAt ℝ 2 (f i i') p := fun i i' => (hLs i i').add contDiffAt_const
  have hfn : ∀ i i' j, noiseCoef γ (f i i') p j =
      ((-(((srcU d q.1)ᵀ * diagonal (d.ξ j) * srcU d q.1) i i').im : ℝ) : ℂ) := fun i i' j => by
    simp only [hf]
    rw [listStep_nz_add γ (hLs i i') contDiffAt_const, listStep_nz_const, add_zero,
      listStep_nz_clm γ L (hB i i').1, (hB i i').2.1 j, hn j, hLa]
    congr 1
    rw [← Complex.neg_im]
    congr 1
    rw [← Matrix.neg_apply]
    rw [← hUt, ← hU]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, ← hd]
  have hfg : ∀ i i', gen γ (f i i') p =
      (((((srcU d q.1)ᵀ * d.Vc * srcU d q.1) i i').im : ℝ) : ℂ) := fun i i' => by
    simp only [hf]
    rw [listStep_gen_add γ (hLs i i') contDiffAt_const, listStep_gen_const, add_zero,
      listStep_gen_clm γ L (hB i i').1, (hB i i').2.2, hg, hLa]
    congr 3
    rw [← hUt, ← hU]
    simp only [Matrix.mul_assoc, ← hd]
  have h2 := fun i i' => listStep_sq hγ (hfs i i') (hfv i i' p) (hfg i i') (hfn i i')
  have e : (fun p' => ((srcH (libBranch H0 E γ Y ν p') q : ℝ) : ℂ)) = fun p' =>
      ∑ i, ∑ i', f i i' p' * f i i' p' := by
    funext p'
    rw [srcH, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [hfv, ← Complex.ofReal_mul, sq]
  refine ⟨?_, fun j => ?_⟩
  swap
  · rw [e, listStep_nz_sum γ _ (fun i => ContDiffAt.sum fun i' _ => (h2 i i').1) j,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [listStep_nz_sum γ _ (fun i' => (h2 i i').1) j, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [(gen_prod_rule hγ (hfs i i') (hfs i i')).1 j, hfn, hfv]
    push_cast
    ring
  rw [e, listStep_gen_sum γ _ fun i => ContDiffAt.sum fun i' _ => (h2 i i').1, driftH,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [listStep_gen_sum γ _ fun i' => (h2 i i').1, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [(h2 i i').2]
  congr 1
  simp only [neg_sq]
  ring

end Resp

/-! ### Derivative caps of the source observables -/

section Caps

variable {E' F' G' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- Functions equal on the open set have the same caps. -/
private theorem listStep_cap_congr {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T : ℝ}
    (hf : branchStep_cap U f T) (hfg : ∀ q ∈ U, f q = g q) : branchStep_cap U g T := by
  refine ⟨hf.1, hf.2.1.congr fun q hq => (hfg q hq).symm, fun q hq j hj => ?_⟩
  have heq : f =ᶠ[nhds q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  rw [← (heq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hf.2.2 q hq j hj

/-- A continuous linear map of norm at most `1` keeps the cap. -/
private theorem listStep_cap_clm {U : Set E'} (hU : IsOpen U) {f : E' → F'} {T : ℝ}
    (hf : branchStep_cap U f T) (L : F' →L[ℝ] G') (hL : ∀ v, ‖L v‖ ≤ ‖v‖) :
    branchStep_cap U (fun q => L (f q)) T := by
  obtain ⟨hT, hfc, hfb⟩ := hf
  have hL1 : ‖L‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact hL v
  refine ⟨hT, L.contDiff.comp_contDiffOn hfc, fun q hq j hj => ?_⟩
  have hca : ContDiffAt ℝ 3 f q := hfc.contDiffAt (hU.mem_nhds hq)
  refine (L.norm_iteratedFDeriv_comp_left hca (by exact_mod_cast hj)).trans ?_
  have h := mul_le_mul hL1 (hfb q hq j hj) (norm_nonneg _) zero_le_one
  rwa [one_mul] at h

/-- The cap of a sum. -/
private theorem listStep_cap_add {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T₁ T₂ : ℝ}
    (hf : branchStep_cap U f T₁) (hg : branchStep_cap U g T₂) :
    branchStep_cap U (fun q => f q + g q) (T₁ + T₂) := by
  refine ⟨add_nonneg hf.1 hg.1, hf.2.1.add hg.2.1, fun q hq j hj => ?_⟩
  have h1 : ContDiffAt ℝ j f q :=
    (hf.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  have h2 : ContDiffAt ℝ j g q :=
    (hg.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  rw [show (fun q => f q + g q) = f + g from rfl, iteratedFDeriv_add_apply h1 h2]
  exact (norm_add_le _ _).trans (add_le_add (hf.2.2 q hq j hj) (hg.2.2 q hq j hj))

/-- The cap of a finite sum. -/
private theorem listStep_cap_sum {ι : Type*} {U : Set E'} (hU : IsOpen U) (s : Finset ι)
    {f : ι → E' → F'} {T : ℝ} (hf : ∀ i ∈ s, branchStep_cap U (f i) T) :
    branchStep_cap U (fun q => ∑ i ∈ s, f i q) (s.card * T) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using be_cap_const (U := U) (c := (0 : F')) (T := 0) (by simp)
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have h3 := listStep_cap_add hU h1 h2
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine be_cap_mono h3 (le_of_eq ?_)
    push_cast
    ring

/-- The cap of a finite sum with bounded coefficients. -/
private theorem listStep_cap_lin {ι : Type*} [Fintype ι] {U : Set E'} (hU : IsOpen U) {a : ι → ℝ}
    {V T N : ℝ} (ha : ∀ i, |a i| ≤ V) (hN : (Fintype.card ι : ℝ) ≤ N) {f : ι → E' → ℝ}
    (hV : 0 ≤ V) (hT : 0 ≤ T) (hf : ∀ i, branchStep_cap U (f i) T) :
    branchStep_cap U (fun q => ∑ i, a i * f i q) (N * (8 * V * T)) := by
  have h := listStep_cap_sum hU Finset.univ (f := fun i q => a i * f i q) (T := 8 * V * T)
    fun i _ => be_cap_mul hU (be_cap_const (by rw [Real.norm_eq_abs]; exact ha i)) (hf i)
  refine be_cap_mono h (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rwa [Finset.card_univ]

end Caps

section SrcCaps

variable {H0 : Matrix (Site l) (Site l) ℂ} {E γ V T : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
  {U : Set ((Site l → ℝ) × ℝ)}

/-- The caps of the real and imaginary parts of the resolvent. -/
private theorem listStep_cap_reim (h : BaseExpand_Prim H0 E γ ν U V T) (a b : Site l) :
    branchStep_cap U (fun q => (baseBranch_G H0 E γ ν q a b).re) T ∧
      branchStep_cap U (fun q => (baseBranch_G H0 E γ ν q a b).im) T :=
  ⟨listStep_cap_clm h.isOpen (h.cap_G a b) Complex.reCLM fun z => by
      rw [Complex.reCLM_apply, Real.norm_eq_abs]
      exact Complex.abs_re_le_norm z,
    listStep_cap_clm h.isOpen (h.cap_G a b) Complex.imCLM fun z => by
      rw [Complex.imCLM_apply, Real.norm_eq_abs]
      exact Complex.abs_im_le_norm z⟩

/-- `F` along a base branch is `C³` with derivatives up to order `3` at most `2²⁹T¹⁷`. -/
private theorem listStep_cap_F (h : BaseExpand_Prim H0 E γ ν U V T) {Y : ℝ} (hγ : 0 < γ)
    (hY : 0 < Y)
    (hYV : Y⁻¹ ≤ V) (hN : (Fintype.card (Site l) : ℝ) ≤ V) (hk : 1 ≤ kk) (hkV : (kk : ℝ) ≤ V)
    (S : Matrix (Site l) (Fin kk) ℝ) (hS : ∀ x j, |S x j| ≤ V) :
    branchStep_cap U (fun q => srcF (libData H0 E γ Y q (ν q)) S) (2 ^ 29 * T ^ 17) := by
  have hV1 := h.one_le
  have hT1 := h.one_le_T
  have hV0 : 0 ≤ V := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hVT : V ≤ T := le_trans (le_self_pow₀ hV1 two_ne_zero) h.sq_le
  have hkk : (1 : ℝ) ≤ kk := by exact_mod_cast hk
  have hl : ∀ x j, branchStep_cap U (fun q => ∑ z, S z j * (baseBranch_G H0 E γ ν q x z).re)
      (8 * T ^ 3) ∧ branchStep_cap U (fun q => ∑ z, S z j * (baseBranch_G H0 E γ ν q x z).im)
      (8 * T ^ 3) := fun x j => by
    have e : V * (8 * V * T) ≤ 8 * T ^ 3 := by
      have : V * V ≤ T * T := mul_le_mul hVT hVT hV0 hT0
      nlinarith
    exact ⟨be_cap_mono (listStep_cap_lin h.isOpen (fun z => hS z j) hN hV0 hT0
        fun z => (listStep_cap_reim h x z).1) e,
      be_cap_mono (listStep_cap_lin h.isOpen (fun z => hS z j) hN hV0 hT0
        fun z => (listStep_cap_reim h x z).2) e⟩
  have h1 : ∀ x, branchStep_cap U (fun q => ∑ j,
      ((∑ z, S z j * (baseBranch_G H0 E γ ν q x z).re) *
        (∑ z, S z j * (baseBranch_G H0 E γ ν q x z).re) +
        (∑ z, S z j * (baseBranch_G H0 E γ ν q x z).im) *
        (∑ z, S z j * (baseBranch_G H0 E γ ν q x z).im))) (2 ^ 10 * T ^ 7) := fun x => by
    have h2 := listStep_cap_sum h.isOpen (Finset.univ : Finset (Fin kk)) fun j _ =>
      listStep_cap_add h.isOpen (be_cap_mul h.isOpen (hl x j).1 (hl x j).1)
        (be_cap_mul h.isOpen (hl x j).2 (hl x j).2)
    refine be_cap_mono h2 ?_
    rw [Finset.card_univ, Fintype.card_fin]
    have : (kk : ℝ) * T ^ 6 ≤ T * T ^ 6 :=
      mul_le_mul_of_nonneg_right (hkV.trans hVT) (by positivity)
    nlinarith
  have hc : ‖(Y ^ 2)⁻¹ * (kk : ℝ)⁻¹‖ ≤ T := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← inv_pow]
    have h3 : Y⁻¹ ^ 2 ≤ T := (pow_le_pow_left₀ (by positivity) hYV 2).trans h.sq_le
    calc Y⁻¹ ^ 2 * (kk : ℝ)⁻¹ ≤ T * 1 :=
          mul_le_mul h3 (inv_le_one_of_one_le₀ hkk) (by positivity) hT0
      _ = T := mul_one T
  have h4 := listStep_cap_sum h.isOpen (Finset.univ : Finset (Site l)) fun x _ =>
    be_cap_mul h.isOpen (be_cap_const (U := U) hc)
      (be_cap_mul h.isOpen h.cap_beta (be_cap_mul h.isOpen (h1 x) (h1 x)))
  refine listStep_cap_congr h.isOpen (be_cap_mono h4 ?_) fun q hq => ?_
  · rw [Finset.card_univ]
    have : (Fintype.card (Site l) : ℝ) * T ^ 16 ≤ T * T ^ 16 :=
      mul_le_mul_of_nonneg_right (hN.trans hVT) (by positivity)
    nlinarith
  · have hr := h.root q hq
    have hrv : 0 < remVar γ q.2 := mul_pos hγ (Real.exp_pos _)
    have hβ : 0 < (libData H0 E γ Y q (ν q)).β := mul_pos (pow_pos hY 2) hrv
    have hy : ∀ x, 0 < (libData H0 E γ Y q (ν q)).y x := fun x => by
      change 0 < (ν q x / (Y : ℂ)).im
      rw [Complex.div_ofReal_im]
      exact div_pos (hr.2.2 x) hY
    rw [listStep_srcF _ hβ hy]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h5 : ∀ j, ‖((libData H0 E γ Y q (ν q)).G * S.map Complex.ofReal) x j‖ ^ 2 =
        (Y ^ 2)⁻¹ * ((∑ z, S z j * (baseBranch_G H0 E γ ν q x z).re) *
        (∑ z, S z j * (baseBranch_G H0 E γ ν q x z).re) +
        (∑ z, S z j * (baseBranch_G H0 E γ ν q x z).im) *
        (∑ z, S z j * (baseBranch_G H0 E γ ν q x z).im)) := fun j => by
      have e : ((libData H0 E γ Y q (ν q)).G * S.map Complex.ofReal) x j = ((Y⁻¹ : ℝ) : ℂ) *
          ∑ z, ((S z j : ℝ) : ℂ) * baseBranch_G H0 E γ ν q x z := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        change ((Y⁻¹ : ℝ) : ℂ) * baseBranch_G H0 E γ ν q x z * ((S z j : ℝ) : ℂ) = _
        ring
      rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.sq_norm,
        Complex.normSq_apply, Complex.re_sum, Complex.im_sum, inv_pow]
      simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    simp only [h5, ← Finset.mul_sum]
    change _ = Y ^ 2 * remVar γ q.2 / kk * _
    field_simp

/-- `H` along a base branch is `C³` with derivatives up to order `3` at most `2²⁹T¹⁷`. -/
private theorem listStep_cap_H (h : BaseExpand_Prim H0 E γ ν U V T) {Y : ℝ} (hY : 0 < Y)
    (hYV : Y⁻¹ ≤ V) (hN : (Fintype.card (Site l) : ℝ) ≤ V) (hkV : (kk : ℝ) ≤ V)
    (S : Src l kk) (hS : ∀ x j, |S.1 x j| ≤ V) (hP : ∀ i j, |S.2 i j| ≤ 1) :
    branchStep_cap U (fun q => srcH (libData H0 E γ Y q (ν q)) S) (2 ^ 29 * T ^ 17) := by
  have hV1 := h.one_le
  have hT1 := h.one_le_T
  have hV0 : 0 ≤ V := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hVT : V ≤ T := le_trans (le_self_pow₀ hV1 two_ne_zero) h.sq_le
  have hVV : V * V ≤ T * T := mul_le_mul hVT hVT hV0 hT0
  have hl : ∀ x j, branchStep_cap U (fun q => ∑ z, S.1 z j * (baseBranch_G H0 E γ ν q x z).im)
      (8 * T ^ 3) := fun x j => by
    refine be_cap_mono (listStep_cap_lin h.isOpen (fun z => hS z j) hN hV0 hT0
        fun z => (listStep_cap_reim h x z).2) ?_
    nlinarith
  have h1 : ∀ i j, branchStep_cap U (fun q => Y⁻¹ * (∑ x, S.1 x i *
      ∑ z, S.1 z j * (baseBranch_G H0 E γ ν q x z).im) + -(S.2 i j)) (2 ^ 10 * T ^ 6) :=
    fun i j => by
    have h2 := listStep_cap_lin h.isOpen (fun x => hS x i) hN hV0 (by positivity) fun x => hl x j
    have h3 := listStep_cap_add h.isOpen (be_cap_mul h.isOpen (be_cap_const (U := U)
      (show ‖Y⁻¹‖ ≤ V by rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hY)]; exact hYV)) h2)
      (be_cap_const (U := U) (show ‖-(S.2 i j)‖ ≤ 1 by rw [norm_neg]; exact hP i j))
    refine be_cap_mono h3 ?_
    have h4 : V * V * V * T ^ 3 ≤ T * T * T * T ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hVV hVT hV0 (by positivity)) (by positivity)
    have h5 : (1 : ℝ) ≤ T ^ 6 := one_le_pow₀ hT1
    nlinarith
  have h4 := listStep_cap_sum h.isOpen (Finset.univ : Finset (Fin kk)) fun i _ =>
    listStep_cap_sum h.isOpen (Finset.univ : Finset (Fin kk)) fun j _ =>
      be_cap_mul h.isOpen (h1 i j) (h1 i j)
  refine listStep_cap_congr h.isOpen (be_cap_mono h4 ?_) fun q hq => ?_
  · rw [Finset.card_univ, Fintype.card_fin]
    have h5 : (kk : ℝ) * kk ≤ T * T :=
      mul_le_mul (hkV.trans hVT) (hkV.trans hVT) (Nat.cast_nonneg _) hT0
    have h6 : (kk : ℝ) * kk * T ^ 12 ≤ T * T * T ^ 12 :=
      mul_le_mul_of_nonneg_right h5 (by positivity)
    have h7 : T ^ 14 ≤ T ^ 17 := pow_le_pow_right₀ hT1 (by norm_num)
    have h8 : 0 ≤ T ^ 17 := by positivity
    calc _ = 2 ^ 23 * ((kk : ℝ) * kk * T ^ 12) := by ring
      _ ≤ 2 ^ 23 * T ^ 14 := by
          rw [show T ^ 14 = T * T * T ^ 12 by ring]
          exact mul_le_mul_of_nonneg_left h6 (by norm_num)
      _ ≤ 2 ^ 29 * T ^ 17 := by linarith
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have e : srcGram (libData H0 E γ Y q (ν q)) S.1 i j = Y⁻¹ * ∑ x, S.1 x i *
        ∑ z, S.1 z j * (baseBranch_G H0 E γ ν q x z).im := by
      rw [srcGram, Matrix.mul_assoc, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [transpose_apply, Matrix.mul_apply, mul_left_comm, Finset.mul_sum (a := Y⁻¹)]
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      change (((Y⁻¹ : ℝ) : ℂ) * baseBranch_G H0 E γ ν q x z).im * S.1 z j = _
      rw [Complex.im_ofReal_mul]
      ring
    rw [Matrix.sub_apply, e]
    ring

end SrcCaps

/-! ### One truncated Gaussian step of a real function of the state -/

section OneStep

/-- `e^(-x) ≤ 1 - x + x²/2` for `x ≥ 0`. -/
private theorem listStep_exp_neg_le {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 := Real.exp_pos (-x)
  have h4 : 0 < 1 + x + x ^ 2 / 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h3.le, sq_nonneg (x ^ 2)]

/-- The step variance against its first-order term. -/
private theorem listStep_var (γ : ℝ) {s s' : ℝ} (hs : s ≤ s') (hγ : 0 ≤ γ) :
    |(remVar γ s - remVar γ s') - remVar γ s * (s' - s)| ≤ remVar γ s * (s' - s) ^ 2 / 2 := by
  have hΔ0 : 0 ≤ s' - s := sub_nonneg.mpr hs
  have hβ : 0 ≤ remVar γ s := mul_nonneg hγ (Real.exp_pos _).le
  have hv : remVar γ s - remVar γ s' = remVar γ s * (1 - Real.exp (-(s' - s))) := by
    simp only [remVar]
    rw [show -s' = -s + -(s' - s) by ring, Real.exp_add]
    ring
  have h1 : -(s' - s) + 1 ≤ Real.exp (-(s' - s)) := Real.add_one_le_exp _
  have h2 := listStep_exp_neg_le hΔ0
  rw [hv, abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h2 hβ]
  · nlinarith [mul_le_mul_of_nonneg_left h1 hβ, mul_nonneg hβ (sq_nonneg (s' - s))]

/-- The step variance is positive and at most the step length when the variance is at most `1`. -/
private theorem listStep_vle {γ s s' : ℝ} (hγ : 0 < γ) (hβ1 : remVar γ s ≤ 1) (hs : s < s') :
    0 < remVar γ s - remVar γ s' ∧ remVar γ s - remVar γ s' ≤ s' - s := by
  have hb0 : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
  have h1 : -(s' - s) + 1 ≤ Real.exp (-(s' - s)) := Real.add_one_le_exp _
  have h2 : remVar γ s - remVar γ s' = remVar γ s * (1 - Real.exp (-(s' - s))) := by
    simp only [remVar]
    rw [show -s' = -s + -(s' - s) by ring, Real.exp_add]
    ring
  have h3 : 0 < 1 - Real.exp (-(s' - s)) := by
    have := Real.exp_lt_one_iff.2 (by linarith : -(s' - s) < 0)
    linarith
  rw [h2]
  exact ⟨mul_pos hb0 h3, by nlinarith⟩

section Affine

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The iterated derivative of a function composed with an affine map. -/
private theorem listStep_iFD_affine (L : F →L[ℝ] G) (c : G) {X : G → H} {W : Set G}
    (hW : IsOpen W) {n : WithTop ℕ∞} (hX : ContDiffOn ℝ n X W) {x : F} (hx : L x + c ∈ W)
    {i : ℕ} (hi : (i : WithTop ℕ∞) ≤ n) :
    iteratedFDeriv ℝ i (fun y => X (L y + c)) x =
      (iteratedFDeriv ℝ i X (L x + c)).compContinuousLinearMap (fun _ => L) := by
  have hW' : IsOpen ((· + c) ⁻¹' W) := hW.preimage (continuous_id.add continuous_const)
  have hX' : ContDiffOn ℝ n (fun z => X (z + c)) ((· + c) ⁻¹' W) :=
    hX.comp (contDiff_id.add contDiff_const).contDiffOn (fun z hz => hz)
  have hpre : IsOpen (L ⁻¹' ((· + c) ⁻¹' W)) := hW'.preimage L.continuous
  have hx' : x ∈ L ⁻¹' ((· + c) ⁻¹' W) := hx
  have hx'' : L x ∈ (· + c) ⁻¹' W := hx
  have e : (fun y => X (L y + c)) = (fun z => X (z + c)) ∘ L := rfl
  rw [e, ← iteratedFDerivWithin_of_isOpen i hpre hx',
    L.iteratedFDerivWithin_comp_right hX' hW'.uniqueDiffOn hpre.uniqueDiffOn hx'' hi,
    iteratedFDerivWithin_of_isOpen i hW' hx'', iteratedFDeriv_comp_add_right]

end Affine

/-- Slices of a real function of the state at a fixed time: smoothness and derivatives. -/
private theorem listStep_slice {f : (Site l → ℝ) × ℝ → ℝ} {U : Set ((Site l → ℝ) × ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U) (s : ℝ) :
    ContDiffOn ℝ 3 (fun Z => f (Z, s)) {Z | (Z, s) ∈ U} ∧
    ∀ Z, (Z, s) ∈ U → ∀ i : ℕ, i ≤ 3 →
      iteratedFDeriv ℝ i (fun Z => f (Z, s)) Z =
        (iteratedFDeriv ℝ i f (Z, s)).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ) := by
  refine ⟨hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun Z hZ => hZ,
    fun Z hZ i hi => ?_⟩
  have e : ∀ Z' : Site l → ℝ, ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ Z' + (0, s) = (Z', s) :=
    fun Z' => by simp
  have h := listStep_iFD_affine (ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ) (0, s) hU hf (x := Z)
    (by rw [e]; exact hZ) (i := i) (by exact_mod_cast hi)
  simp only [e] at h
  exact h

/-- The mass of the complement of the freeze set. -/
private theorem listStep_tail {ι : Type*} [Fintype ι] {x : ℝ} (hx : 0 < x) :
    (stdGauss ι).real (gaussFreezeSet (ι := ι) x)ᶜ ≤ Fintype.card ι / x ^ 2 := by
  have hprob : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have hsq : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2).integrable_sq
    simpa using h
  have hval : ∫ t, t ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hv := variance_of_integral_eq_zero (X := id) (μ := gaussianReal 0 1) aemeasurable_id
      integral_id_gaussianReal
    rw [variance_id_gaussianReal] at hv
    simpa using hv.symm
  have hm : ∀ z : ι, MeasurePreserving (fun w : ι → ℝ => w z) (stdGauss ι) (gaussianReal 0 1) :=
    fun z => measurePreserving_eval (fun _ : ι => gaussianReal 0 1) z
  have hi : ∀ z : ι, Integrable (fun w : ι → ℝ => w z ^ 2) (stdGauss ι) := fun z =>
    ((hm z).integrable_comp hsq.aestronglyMeasurable).2 hsq
  have hI : ∀ z : ι, ∫ w, w z ^ 2 ∂stdGauss ι = 1 := fun z => by
    have h1 := integral_map (μ := stdGauss ι) (hm z).measurable.aemeasurable
      ((hm z).map_eq ▸ hsq.aestronglyMeasurable)
    rw [(hm z).map_eq, hval] at h1
    exact h1.symm
  have hA : MeasurableSet (gaussFreezeSet (ι := ι) x) := by
    have e : gaussFreezeSet (ι := ι) x = ⋂ y, {w | |w y| ≤ x} := by
      ext w
      simp [gaussFreezeSet]
    rw [e]
    exact MeasurableSet.iInter fun y => measurableSet_le (by fun_prop) measurable_const
  calc (stdGauss ι).real (gaussFreezeSet (ι := ι) x)ᶜ =
        ∫ w, (gaussFreezeSet (ι := ι) x)ᶜ.indicator (fun _ => (1 : ℝ)) w ∂stdGauss ι := by
        rw [integral_indicator hA.compl]
        simp
    _ ≤ ∫ w, (∑ z, w z ^ 2) / x ^ 2 ∂stdGauss ι := by
        refine integral_mono ((integrable_const _).indicator hA.compl)
          ((integrable_finsetSum _ fun z _ => hi z).div_const _) fun w => ?_
        by_cases hw : w ∈ (gaussFreezeSet (ι := ι) x)ᶜ
        · rw [Set.indicator_of_mem hw]
          simp only [gaussFreezeSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hw
          obtain ⟨y, hy⟩ := hw
          change (1 : ℝ) ≤ (∑ z, w z ^ 2) / x ^ 2
          rw [one_le_div (by positivity)]
          have h1 : x ^ 2 ≤ w y ^ 2 := by
            rw [← sq_abs (w y)]
            exact pow_le_pow_left₀ hx.le hy.le 2
          exact h1.trans (Finset.single_le_sum (f := fun z => w z ^ 2) (fun z _ => sq_nonneg _)
            (Finset.mem_univ y))
        · rw [Set.indicator_of_notMem hw]
          positivity
    _ = Fintype.card ι / x ^ 2 := by
        rw [integral_div, integral_finsetSum _ fun z _ => hi z]
        simp [hI]

/-- The one-step Taylor error at the truncation `v^(-1/12)`. -/
private theorem listStep_err {d t : ℝ} (hd : 1 ≤ d) (ht : 0 < t) (ht1 : t ≤ 1) :
    taylorErr d (t ^ 12) t⁻¹ ≤ 17281 * d ^ 2 * (t ^ 12 * t ^ 2) := by
  have hx1 : 1 ≤ t⁻¹ := (one_le_inv₀ ht).2 ht1
  have hs : Real.sqrt (t ^ 12) = t ^ 6 := by
    rw [show t ^ 12 = (t ^ 6) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hv : (t ^ 12) ^ (3 / 2 : ℝ) = t ^ 18 := by
    rw [← Real.rpow_natCast t 12, ← Real.rpow_mul ht.le, ← Real.rpow_natCast t 18]
    norm_num
  have hd32 : d ^ (3 / 2 : ℝ) ≤ d ^ 2 := by
    rw [← Real.rpow_natCast d 2]
    exact Real.rpow_le_rpow_of_exponent_le hd (by norm_num)
  have hd0 : 0 ≤ d ^ (3 / 2 : ℝ) := by positivity
  have hexp : Real.exp (-t⁻¹ ^ 2 / 2) ≤ 3840 * t ^ 10 := by
    have h1 := Real.pow_div_factorial_le_exp (t⁻¹ ^ 2 / 2) (by positivity) 5
    have h2 : (t⁻¹ ^ 2 / 2) ^ 5 / (Nat.factorial 5 : ℝ) = (3840 * t ^ 10)⁻¹ := by
      have : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
      rw [this]
      field_simp
      norm_num
    rw [h2] at h1
    rw [show -t⁻¹ ^ 2 / 2 = -(t⁻¹ ^ 2 / 2) by ring, Real.exp_neg]
    exact (inv_anti₀ (by positivity) h1).trans (by rw [inv_inv])
  have h18 : t ^ 18 ≤ t ^ 14 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
  have h16 : t ^ 16 ≤ t ^ 14 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
  have h12 : t ^ 12 ≤ t ^ 7 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
  unfold taylorErr gaussTail
  rw [hs, hv]
  have e1 : d ^ (3 / 2 : ℝ) * t ^ 18 / 2 ≤ d ^ 2 * t ^ 14 / 2 := by
    have := mul_le_mul hd32 h18 (by positivity) (by positivity)
    linarith
  have e2 : t ^ 6 / t⁻¹ + t ^ 12 / 2 ≤ 3 / 2 * t ^ 7 := by
    rw [div_inv_eq_mul, show t ^ 6 * t = t ^ 7 by ring]
    linarith
  have e3 : d * (t⁻¹ + 1 + d) ≤ 3 * d ^ 2 * t⁻¹ := by
    have h0 : (0 : ℝ) ≤ d := by linarith
    have h1 : t⁻¹ + 1 + d ≤ 3 * (d * t⁻¹) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hd) (sub_nonneg.2 hx1)]
    calc d * (t⁻¹ + 1 + d) ≤ d * (3 * (d * t⁻¹)) := mul_le_mul_of_nonneg_left h1 h0
      _ = 3 * d ^ 2 * t⁻¹ := by ring
  have e4 : (t ^ 6 / t⁻¹ + t ^ 12 / 2) * (d * (t⁻¹ + 1 + d) * Real.exp (-t⁻¹ ^ 2 / 2)) ≤
      (3 / 2 * t ^ 7) * ((3 * d ^ 2 * t⁻¹) * (3840 * t ^ 10)) :=
    mul_le_mul e2 (mul_le_mul e3 hexp (Real.exp_pos _).le (by positivity)) (by positivity)
      (by positivity)
  have e5 : (3 / 2 * t ^ 7) * ((3 * d ^ 2 * t⁻¹) * (3840 * t ^ 10)) = 17280 * d ^ 2 * t ^ 16 := by
    field_simp
    ring
  have e6 : 17280 * d ^ 2 * t ^ 16 ≤ 17280 * d ^ 2 * t ^ 14 :=
    mul_le_mul_of_nonneg_left h16 (by positivity)
  have e7 : 0 ≤ d ^ 2 * t ^ 14 := by positivity
  rw [show t ^ 12 * t ^ 2 = t ^ 14 by ring]
  linarith

/-- The Laplacians of the slices at two times differ by at most `N K δ`. -/
private theorem listStep_lap {f : (Site l → ℝ) × ℝ → ℝ} {U : Set ((Site l → ℝ) × ℝ)}
    (hU : IsOpen U) (hUc : Convex ℝ U) {K δ : ℝ} (hK0 : 0 ≤ K) (hfd : ContDiffOn ℝ 3 f U)
    (hfb : ∀ q ∈ U, ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j f q‖ ≤ K) {Z : Site l → ℝ} {s s' : ℝ}
    (hpU : (Z, s) ∈ U) (hqU : (Z, s') ∈ U)
    (hdiff : ‖((Z, s') : (Site l → ℝ) × ℝ) - (Z, s)‖ ≤ δ) :
    |laplacianAt (fun Z => f (Z, s')) Z - laplacianAt (fun Z => f (Z, s)) Z| ≤
      Fintype.card (Site l) * (K * δ) := by
  have hinl : ‖ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ‖ ≤ 1 :=
    ContinuousLinearMap.norm_inl_le_one ℝ (Site l → ℝ) ℝ
  have hD2 : ‖iteratedFDeriv ℝ 2 f (Z, s') - iteratedFDeriv ℝ 2 f (Z, s)‖ ≤ K * δ := by
    have hd : ∀ r ∈ U, DifferentiableAt ℝ (iteratedFDeriv ℝ 2 f) r := fun r hr =>
      (hfd.contDiffAt (hU.mem_nhds hr)).differentiableAt_iteratedFDeriv (by norm_cast)
    refine (hUc.norm_image_sub_le_of_norm_fderiv_le hd (C := K) (fun r hr => ?_) hpU hqU).trans
      (mul_le_mul_of_nonneg_left hdiff hK0)
    rw [norm_fderiv_iteratedFDeriv]
    exact hfb r hr 3 le_rfl
  have h1 : ∀ z : Site l → ℝ, ‖z‖ ≤ 1 →
      |iteratedFDeriv ℝ 2 (fun Z => f (Z, s')) Z (fun _ => z) -
        iteratedFDeriv ℝ 2 (fun Z => f (Z, s)) Z (fun _ => z)| ≤ K * δ := fun z hz => by
    rw [(listStep_slice hU hfd s').2 Z hqU 2 (by norm_num),
      (listStep_slice hU hfd s).2 Z hpU 2 (by norm_num)]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    rw [← _root_.sub_apply, ← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => ?_)).trans hD2
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul hinl hz (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  rw [laplacianAt, laplacianAt, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (K * δ) fun y _ => h1 _ ?_).trans (le_of_eq ?_)
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    simp only [Pi.single, Function.update]
    split_ifs with h
    · subst h
      simp
    · simp
  · rw [nsmul_eq_mul, Finset.card_univ]

set_option maxHeartbeats 400000 in
-- one long estimate with many real-number inequalities
/-- One grid step of a real function of the state with derivatives up to order `3` at most `K`: the
mean change under the truncated draw is the step length times the generator, up to
`2·10⁴N²Kδ^(7/6)`. -/
private theorem listStep_mean {f : (Site l → ℝ) × ℝ → ℝ} {U : Set ((Site l → ℝ) × ℝ)}
    (hU : IsOpen U) (hUc : Convex ℝ U) {K : ℝ} (hf : branchStep_cap U f K)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) {γ s' : ℝ} (hγ : 0 < γ) (hβ1 : remVar γ p.2 ≤ 1)
    (hs : p.2 < s') (hs1 : s' - p.2 ≤ 1)
    (hball : ∀ Z, ‖Z - p.1‖ ≤ Real.sqrt (remVar γ p.2 - remVar γ s') *
      (remVar γ p.2 - remVar γ s') ^ (-(1 / 12) : ℝ) → (Z, s') ∈ U)
    {g₀ : ℝ} (hg : gen γ (fun q => ((f q : ℝ) : ℂ)) p = ((g₀ : ℝ) : ℂ)) :
    |∫ w, (gaussFreezeSet ((remVar γ p.2 - remVar γ s') ^ (-(1 / 12) : ℝ))).indicator
        (fun w => f (p.1 + Real.sqrt (remVar γ p.2 - remVar γ s') • w, s') - f p) w
          ∂stdGauss (Site l) - (s' - p.2) * g₀| ≤
      20000 * (Fintype.card (Site l) : ℝ) ^ 2 * K * ((s' - p.2) * (s' - p.2) ^ (1 / 6 : ℝ)) := by
  obtain ⟨hK0, hfd, hfb⟩ := hf
  have hprob : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  set δ := s' - p.2 with hδ
  have hδ0 : 0 < δ := sub_pos.2 hs
  set N : ℝ := (Fintype.card (Site l) : ℝ) with hN
  have hN1 : 1 ≤ N := by
    rw [hN]
    exact_mod_cast Fintype.card_pos
  have hβ0 : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  set v := remVar γ p.2 - remVar γ s' with hv
  have hvar : |v - remVar γ p.2 * δ| ≤ remVar γ p.2 * δ ^ 2 / 2 := listStep_var γ hs.le hγ.le
  obtain ⟨hv0, hvδ⟩ : 0 < v ∧ v ≤ δ := listStep_vle hγ hβ1 hs
  -- the scale `t = v^{1/12}`
  set t := v ^ (1 / 12 : ℝ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hv0 _
  have ht1 : t ≤ 1 := Real.rpow_le_one hv0.le (hvδ.trans hs1) (by norm_num)
  have htv : t ^ 12 = v := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hv0.le]
    norm_num
  have hxt : v ^ (-(1 / 12) : ℝ) = t⁻¹ := by rw [ht, Real.rpow_neg hv0.le]
  have ht2 : t ^ 2 ≤ δ ^ (1 / 6 : ℝ) := by
    have : t ^ 2 = v ^ (1 / 6 : ℝ) := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hv0.le]
      norm_num
    rw [this]
    exact Real.rpow_le_rpow hv0.le hvδ (by norm_num)
  rw [hxt] at hball ⊢
  set x := t⁻¹ with hx
  have hx1 : 1 ≤ x := (one_le_inv₀ ht0).2 ht1
  have hx0 : 0 < x := by linarith
  set e6 := δ ^ (1 / 6 : ℝ) with he6
  have he60 : 0 < e6 := Real.rpow_pos_of_pos hδ0 _
  set A : Set (Site l → ℝ) := gaussFreezeSet x with hA
  -- membership
  have hqU : (p.1, s') ∈ U := hball p.1 (by rw [sub_self, norm_zero]; positivity)
  have hpU : (p.1, p.2) ∈ U := hp
  have hsegU : ∀ r ∈ segment ℝ (p.1, p.2) (p.1, s'), r ∈ U := hUc.segment_subset hpU hqU
  -- the two slices
  obtain ⟨hF1, hF2⟩ := listStep_slice hU hfd s'
  have hinl : ‖ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ‖ ≤ 1 :=
    ContinuousLinearMap.norm_inl_le_one ℝ (Site l → ℝ) ℝ
  set F : (Site l → ℝ) → ℝ := fun Z => f (Z, s') with hFdef
  have hU'o : IsOpen {Z : Site l → ℝ | (Z, s') ∈ U} :=
    hU.preimage (continuous_id.prodMk continuous_const)
  have hballF : Metric.closedBall p.1 (Real.sqrt v * x) ⊆ {Z : Site l → ℝ | (Z, s') ∈ U} :=
    fun Z hZ => hball Z (by rwa [Metric.mem_closedBall, dist_eq_norm] at hZ)
  have hT := gaussStep_taylor hU'o hF1 p.1 hv0.le hx1 hballF (K := K) fun Z hZ j hj => by
    have hj3 := (Finset.mem_Icc.1 hj).2
    rw [hF2 Z (hballF hZ) j hj3]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hinl)).trans ?_
    exact hfb _ (hballF hZ) j hj3
  -- the time step at a fixed potential
  have hlapC : ∑ y : Site l, iteratedFDeriv ℝ 2 (fun Z => ((f (Z, p.2) : ℝ) : ℂ)) p.1
      (fun _ => Pi.single y 1) = ((laplacianAt (fun Z => f (Z, p.2)) p.1 : ℝ) : ℂ) := by
    rw [laplacianAt, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 : ContDiffAt ℝ 2 (fun Z => f (Z, p.2)) p.1 :=
      ((hfd.contDiffAt (hU.mem_nhds hp)).comp p.1 (contDiffAt_id.prodMk contDiffAt_const)).of_le
        (by norm_num)
    have h2 := Complex.ofRealCLM.iteratedFDeriv_comp_left h1 (i := 2) le_rfl
    simp only [Function.comp_def, Complex.ofRealCLM_apply] at h2
    rw [h2]
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      Complex.ofRealCLM_apply]
    congr!
  have hcapC : ∀ r ∈ U, ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j (fun q => ((f q : ℝ) : ℂ)) r‖ ≤ K :=
    fun r hr j hj => by
    have h2 := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (f := f) (x := r) (n := 3)
      (hfd.contDiffAt (hU.mem_nhds hr)) (i := j) (by exact_mod_cast hj)
    simp only [Function.comp_def, Complex.ofRealLI_apply] at h2
    rw [h2]
    exact hfb r hr j hj
  have hB := branch_step_taylor (X := fun q => ((f q : ℝ) : ℂ)) (W := U) (p := p) (q := (p.1, s'))
    (γ := γ) (K := K) (v := v) hU hUc (Complex.ofRealCLM.contDiff.comp_contDiffOn hfd) hp hqU
    (fun r hr => ⟨hcapC r hr 2 (by norm_num), hcapC r hr 3 le_rfl⟩) hγ.le hδ0.le hs1 hvar
  have hB' : |f (p.1, s') - f p - δ * g₀ + v / 2 * laplacianAt (fun Z => f (Z, p.2)) p.1| ≤
      3 * N * K * (δ * e6) := by
    have h1 : (((f (p.1, s') - f p - δ * g₀ +
        v / 2 * laplacianAt (fun Z => f (Z, p.2)) p.1 : ℝ)) : ℂ) =
        ((f (p.1, s') : ℝ) : ℂ) - ((f p : ℝ) : ℂ) - ((δ : ℝ) : ℂ) *
          gen γ (fun q => ((f q : ℝ) : ℂ)) p -
          fderiv ℝ (fun Z => ((f (Z, p.2) : ℝ) : ℂ)) p.1 (p.1 - p.1) -
          (1 / 2 : ℂ) * (iteratedFDeriv ℝ 2 (fun Z => ((f (Z, p.2) : ℝ) : ℂ)) p.1
            (fun _ => p.1 - p.1) - (v : ℂ) * ∑ y : Site l, iteratedFDeriv ℝ 2
              (fun Z => ((f (Z, p.2) : ℝ) : ℂ)) p.1 (fun _ => Pi.single y 1)) := by
      have h2 : iteratedFDeriv ℝ 2 (fun Z => ((f (Z, p.2) : ℝ) : ℂ)) p.1
            (fun _ => p.1 - p.1) = 0 := by
        rw [sub_self]
        exact ContinuousMultilinearMap.map_zero _
      rw [hg, hlapC, h2, sub_self, map_zero]
      push_cast
      ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real, h1]
    refine hB.trans ?_
    have h3 : δ ^ (3 / 2 : ℝ) ≤ δ * e6 := by
      rw [he6]
      nth_rewrite 2 [← Real.rpow_one δ]
      rw [← Real.rpow_add hδ0]
      exact Real.rpow_le_rpow_of_exponent_ge hδ0 hs1 (by norm_num)
    have h4 : 2 + N * remVar γ p.2 ≤ 3 * N := by nlinarith
    have h5 : ‖(p.1, s').1 - p.1‖ ^ 3 + δ ^ (3 / 2 : ℝ) = δ ^ (3 / 2 : ℝ) := by
      simp
    calc _ = (2 + N * remVar γ p.2) * K * (‖(p.1, s').1 - p.1‖ ^ 3 + δ ^ (3 / 2 : ℝ)) := rfl
      _ = (2 + N * remVar γ p.2) * K * δ ^ (3 / 2 : ℝ) := by rw [h5]
      _ ≤ 3 * N * K * (δ * e6) := by gcongr
  have hdiff : ‖((p.1, s') : (Site l → ℝ) × ℝ) - (p.1, p.2)‖ ≤ δ := by
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, Real.norm_eq_abs, abs_of_pos hδ0]
    exact max_le hδ0.le le_rfl
  have hlap : |laplacianAt F p.1 - laplacianAt (fun Z => f (Z, p.2)) p.1| ≤ N * (K * δ) :=
    listStep_lap hU hUc hK0 hfd hfb hpU hqU hdiff
  have hD0 : |f (p.1, s') - f p| ≤ K * δ := by
    have h1 := hUc.norm_image_sub_le_of_norm_fderiv_le (f := f) (C := K)
      (fun r hr => (hfd.contDiffAt (hU.mem_nhds hr)).differentiableAt (by norm_num))
      (fun r hr => by
        rw [← norm_iteratedFDeriv_one]
        exact hfb r hr 1 (by norm_num)) hpU hqU
    rw [← Real.norm_eq_abs]
    exact h1.trans (mul_le_mul_of_nonneg_left hdiff hK0)
  -- the truncated integral
  classical
  have hBpi : A = Set.univ.pi fun _ => Set.Icc (-x) x := by
    ext w
    simp only [hA, gaussFreezeSet, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Icc, abs_le]
  have hAc : IsCompact A := hBpi ▸ isCompact_univ_pi fun _ => isCompact_Icc
  have hAm : MeasurableSet A := hAc.isClosed.measurableSet
  have hcont : ContinuousOn (fun w : Site l → ℝ => F (p.1 + Real.sqrt v • w) - F p.1) A := by
    refine (hF1.continuousOn.comp (by fun_prop) fun w hw => hballF ?_).sub continuousOn_const
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg v)]
    exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hx0.le).2 fun y => by
      rw [Real.norm_eq_abs]; exact hw y) (Real.sqrt_nonneg v)
  have hint : Integrable (A.indicator fun w : Site l → ℝ => F (p.1 + Real.sqrt v • w) - F p.1)
      (stdGauss (Site l)) :=
    (integrable_indicator_iff hAm).2 (ContinuousOn.integrableOn_compact hAc hcont)
  have hI1 : ∫ w, (if w ∈ A then F (p.1 + Real.sqrt v • w) else F p.1) ∂stdGauss (Site l) =
      ∫ w, A.indicator (fun w : Site l → ℝ => F (p.1 + Real.sqrt v • w) - F p.1) w
        ∂stdGauss (Site l) + F p.1 := by
    have e : (fun w => if w ∈ A then F (p.1 + Real.sqrt v • w) else F p.1) = fun w =>
        A.indicator (fun w : Site l → ℝ => F (p.1 + Real.sqrt v • w) - F p.1) w + F p.1 := by
      funext w
      by_cases hw : w ∈ A <;> simp [hw]
    rw [e, integral_add hint (integrable_const _), integral_const]
    simp
  have hI2 : ∫ w, A.indicator (fun w => f (p.1 + Real.sqrt v • w, s') - f p) w
        ∂stdGauss (Site l) =
      ∫ w, A.indicator (fun w : Site l → ℝ => F (p.1 + Real.sqrt v • w) - F p.1) w
        ∂stdGauss (Site l) + (1 - (stdGauss (Site l)).real Aᶜ) * (F p.1 - f p) := by
    have e : A.indicator (fun w => f (p.1 + Real.sqrt v • w, s') - f p) = fun w =>
        A.indicator (fun w : Site l → ℝ => F (p.1 + Real.sqrt v • w) - F p.1) w +
          A.indicator (fun _ => F p.1 - f p) w := by
      funext w
      by_cases hw : w ∈ A <;> simp [hw, hFdef]
    rw [e, integral_add hint ((integrable_const _).indicator hAm)]
    congr 1
    rw [integral_indicator hAm, setIntegral_const, smul_eq_mul, probReal_compl_eq_one_sub hAm]
    ring
  rw [hI1, add_sub_cancel_right] at hT
  rw [hI2]
  set J := ∫ w, A.indicator (fun w : Site l → ℝ => F (p.1 + Real.sqrt v • w) - F p.1) w
        ∂stdGauss (Site l) with hJ
  have hP0 : 0 ≤ (stdGauss (Site l)).real Aᶜ := measureReal_nonneg
  have hP : (stdGauss (Site l)).real Aᶜ ≤ N * e6 := by
    refine (listStep_tail hx0).trans ?_
    rw [hx, inv_pow, div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_left ht2 (by linarith)
  have hT' : |J - v / 2 * laplacianAt F p.1| ≤ K * (17281 * N ^ 2 * (δ * e6)) := by
    refine hT.trans (mul_le_mul_of_nonneg_left ?_ hK0)
    have h1 := listStep_err hN1 ht0 ht1
    rw [htv] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_mul hvδ ht2 (by positivity) hδ0.le
  have hL' : |v / 2 * (laplacianAt F p.1 - laplacianAt (fun Z => f (Z, p.2)) p.1)| ≤
      N ^ 2 * K * (δ * e6) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < v / 2)]
    have h1 : v / 2 ≤ e6 := by
      have h2 : δ ≤ e6 := by
        rw [he6]
        nth_rewrite 1 [← Real.rpow_one δ]
        exact Real.rpow_le_rpow_of_exponent_ge hδ0 hs1 (by norm_num)
      linarith
    calc _ ≤ e6 * (N * (K * δ)) := mul_le_mul h1 hlap (abs_nonneg _) he60.le
      _ = N * (K * (δ * e6)) := by ring
      _ ≤ N ^ 2 * (K * (δ * e6)) :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hN1 two_ne_zero) (by positivity)
      _ = _ := by ring
  have hP' : |(stdGauss (Site l)).real Aᶜ * (F p.1 - f p)| ≤ N ^ 2 * K * (δ * e6) := by
    rw [abs_mul, abs_of_nonneg hP0]
    calc _ ≤ (N * e6) * (K * δ) := mul_le_mul hP hD0 (abs_nonneg _) (by positivity)
      _ = N * (K * (δ * e6)) := by ring
      _ ≤ N ^ 2 * (K * (δ * e6)) :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hN1 two_ne_zero) (by positivity)
      _ = _ := by ring
  have hB'' : |f (p.1, s') - f p - δ * g₀ + v / 2 * laplacianAt (fun Z => f (Z, p.2)) p.1| ≤
      3 * (N ^ 2 * K * (δ * e6)) := by
    refine hB'.trans ?_
    have : N * (K * (δ * e6)) ≤ N ^ 2 * (K * (δ * e6)) :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hN1 two_ne_zero) (by positivity)
    nlinarith
  have key : J + (1 - (stdGauss (Site l)).real Aᶜ) * (F p.1 - f p) - δ * g₀ =
      (J - v / 2 * laplacianAt F p.1) +
        v / 2 * (laplacianAt F p.1 - laplacianAt (fun Z => f (Z, p.2)) p.1) +
        (f (p.1, s') - f p - δ * g₀ + v / 2 * laplacianAt (fun Z => f (Z, p.2)) p.1) -
        (stdGauss (Site l)).real Aᶜ * (F p.1 - f p) := by
    simp only [hFdef]
    ring
  rw [key]
  have hpos : 0 ≤ N ^ 2 * K * (δ * e6) := by positivity
  refine (abs_sub _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add hT' hL')) hB'')) hP').trans ?_
  nlinarith

end OneStep

/-! ### The step at a node -/

section Node

/-- The Ward identity bound `βy_b|G_ab|² ≤ y_a` at a positive root. -/
private theorem listStep_ward {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {Z : Site l → ℝ}
    {E β : ℝ} {ν : Site l → ℂ} (hβ : 0 < β)
    (hr : IsPositiveRoot (respHam' H0 Z) E β ν) (a b : Site l) :
    β * (ν b).im * ‖(fieldPencil (respHam' H0 Z) E β ν)⁻¹ a b‖ ^ 2 ≤ (ν a).im := by
  set P := fieldPencil (respHam' H0 Z) E β ν with hPdef
  have hP : P = respHam' H0 Z - diagonal (fun x => (E : ℂ) + (β : ℂ) * ν x) := by
    ext i k
    simp only [hPdef, fieldPencil, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  have hPG : (respHam' H0 Z - diagonal (fun x => (E : ℂ) + (β : ℂ) * ν x)) * P⁻¹ = 1 := by
    rw [← hP]
    exact Matrix.mul_nonsing_inv P hr.1
  have hw := Anderson2D.Ward.weighted_row (hH.1.add
    (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))) hPG a
  rw [← hr.2.1 a] at hw
  rw [hw]
  have hterm : ∀ z ∈ (Finset.univ : Finset (Site l)), 0 ≤
      ((E : ℂ) + (β : ℂ) * ν z).im * ‖P⁻¹ a z‖ ^ 2 := fun z _ => by
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero]
    exact mul_nonneg (mul_nonneg hβ.le (hr.2.2 z).le) (sq_nonneg _)
  have h1 := Finset.single_le_sum hterm (Finset.mem_univ b)
  simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
    zero_mul, add_zero] at h1 ⊢
  exact h1

/-- The polynomial size bounds hold with some exponent: finitely many positive numbers. -/
private theorem listStep_poly {d : RespData l} (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x) :
    ∃ a, PolySize d 2 a := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have key : ∀ {t a : ℝ}, 0 < t → |Real.logb 2 t| ≤ a → (2 : ℝ) ^ (-a) ≤ t ∧ t ≤ 2 ^ a :=
    fun ht h => ⟨(Real.le_logb_iff_rpow_le h2 ht).1 (abs_le.1 h).1,
      (Real.logb_le_iff_le_rpow h2 ht).1 (abs_le.1 h).2⟩
  have hN : (0 : ℝ) < Fintype.card (Site l) := by exact_mod_cast Fintype.card_pos
  have hs : 0 ≤ ∑ x, |Real.logb 2 (d.mass x)| := Finset.sum_nonneg fun x _ => abs_nonneg _
  refine ⟨|Real.logb 2 (Fintype.card (Site l))| + |Real.logb 2 d.m| +
    ∑ x, |Real.logb 2 (d.mass x)|, (key hN ?_).2, fun x => key (hc x) ?_, key hm ?_⟩
  · linarith [abs_nonneg (Real.logb 2 d.m)]
  · have := Finset.single_le_sum (f := fun x => |Real.logb 2 (d.mass x)|)
      (fun x _ => abs_nonneg _) (Finset.mem_univ x)
    linarith [abs_nonneg (Real.logb 2 d.m), abs_nonneg (Real.logb 2 (Fintype.card (Site l)))]
  · linarith [abs_nonneg (Real.logb 2 (Fintype.card (Site l)))]

/-- The entries of an orthogonal projection are at most `1` in absolute value. -/
private theorem listStep_proj {P : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P) (i j : Fin kk) :
    |P i j| ≤ 1 := by
  have h1 : P i i = ∑ k, P i k ^ 2 := by
    conv_lhs => rw [← hP.2]
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [hP.1.apply i k, sq]
  have h2 : ∀ k, P i k ^ 2 ≤ P i i := fun k => by
    rw [h1]
    exact Finset.single_le_sum (f := fun k => P i k ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ k)
  have h3 := h2 i
  have h4 := h2 j
  rw [← sq_le_one_iff_abs_le_one]
  nlinarith [sq_nonneg (P i i - 1)]

/-- The entries of `S` with `‖S‖² ≤ B ≤ M`, `M ≥ 1`, are at most `M`. -/
private theorem listStep_srcEntry {S : Matrix (Site l) (Fin kk) ℝ} {B M : ℝ} (hBM : B ≤ M)
    (hM : 1 ≤ M)
    (hS : ∀ v : Fin kk → ℝ, ∑ x, (S *ᵥ v) x ^ 2 ≤ B * ∑ j, v j ^ 2) (x : Site l) (j : Fin kk) :
    |S x j| ≤ M := by
  have h1 := hS (Pi.single j 1)
  have h2 : ∑ k, (Pi.single j (1 : ℝ) : Fin kk → ℝ) k ^ 2 = 1 := by
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
    simp
  have h3 : ∀ z, (S *ᵥ Pi.single j 1) z = S z j := fun z => by simp
  rw [h2, mul_one] at h1
  simp only [h3] at h1
  have h4 := (Finset.single_le_sum (f := fun z => S z j ^ 2) (fun z _ => sq_nonneg _)
    (Finset.mem_univ x)).trans h1
  refine abs_le_of_sq_le_sq (h4.trans (hBM.trans ?_)) (by linarith)
  nlinarith

/-- The field cap at a positive root with `Im ν ≥ (2C₁)⁻¹` and `β⁻¹ ≤ W`, `W ≥ 1`. -/
private theorem listStep_field {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {Z : Site l → ℝ}
    {E b C₁ W : ℝ} {ν : Site l → ℂ} (hb : 0 < b) (hbW : b⁻¹ ≤ W) (hW : 1 ≤ W) (hC₁ : 1 ≤ C₁)
    (hr : IsPositiveRoot (respHam' H0 Z) E b ν) (hy : ∀ x, 1 / (2 * C₁) ≤ (ν x).im) (x : Site l) :
    ‖ν x‖ + 1 / (ν x).im ≤ W + 2 * C₁ := by
  have h1 := listStep_ward hH hb hr x x
  rw [← hr.2.1 x] at h1
  have hi := hr.2.2 x
  have h2 : b * ‖ν x‖ ^ 2 ≤ 1 := by
    by_contra h
    push Not at h
    nlinarith
  have h3 : ‖ν x‖ ^ 2 ≤ b⁻¹ := by
    rw [← one_div, le_div_iff₀ hb]
    linarith
  have h4 : ‖ν x‖ ≤ W := by
    refine le_of_sq_le_sq ?_ (by linarith)
    nlinarith
  have h5 : 1 / (ν x).im ≤ 2 * C₁ := by
    rw [div_le_iff₀ hi]
    have := hy x
    rw [div_le_iff₀ (by linarith)] at this
    linarith
  linarith
/-- A cap bounds the change of a function over a convex open set. -/
private theorem listStep_lip {f : (Site l → ℝ) × ℝ → ℝ} {U : Set ((Site l → ℝ) × ℝ)}
    (hU : IsOpen U) (hUc : Convex ℝ U) {K : ℝ} (hf : branchStep_cap U f K)
    {p q : (Site l → ℝ) × ℝ} (hp : p ∈ U) (hq : q ∈ U) : |f q - f p| ≤ K * ‖q - p‖ := by
  obtain ⟨-, hfd, hfb⟩ := hf
  have h1 := hUc.norm_image_sub_le_of_norm_fderiv_le (f := f) (C := K)
    (fun r hr => (hfd.contDiffAt (hU.mem_nhds hr)).differentiableAt (by norm_num))
    (fun r hr => by
      rw [← norm_iteratedFDeriv_one]
      exact hfb r hr 1 (by norm_num)) hp hq
  rwa [← Real.norm_eq_abs]

/-- The mean of the squared change of a real function of the state over one truncated step is the
step length times the squared noise, up to the error of the square of the cap. -/
private theorem listStep_mean_sq {f : (Site l → ℝ) × ℝ → ℝ} {U : Set ((Site l → ℝ) × ℝ)}
    (hU : IsOpen U) (hUc : Convex ℝ U) {K : ℝ} (hf : branchStep_cap U f K)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) {γ s' : ℝ} (hγ : 0 < γ) (hβ1 : remVar γ p.2 ≤ 1)
    (hs : p.2 < s') (hs1 : s' - p.2 ≤ 1)
    (hball : ∀ Z, ‖Z - p.1‖ ≤ Real.sqrt (remVar γ p.2 - remVar γ s') *
      (remVar γ p.2 - remVar γ s') ^ (-(1 / 12) : ℝ) → (Z, s') ∈ U)
    {g₀ : ℝ} {nz : Site l → ℝ} (hg : gen γ (fun q => ((f q : ℝ) : ℂ)) p = ((g₀ : ℝ) : ℂ))
    (hn : ∀ j, noiseCoef γ (fun q => ((f q : ℝ) : ℂ)) p j = ((nz j : ℝ) : ℂ)) :
    |∫ w, (gaussFreezeSet ((remVar γ p.2 - remVar γ s') ^ (-(1 / 12) : ℝ))).indicator
        (fun w => (f (p.1 + Real.sqrt (remVar γ p.2 - remVar γ s') • w, s') - f p) ^ 2) w
          ∂stdGauss (Site l) - (s' - p.2) * ∑ j, nz j ^ 2| ≤
      20000 * (Fintype.card (Site l) : ℝ) ^ 2 * (32 * K ^ 2) *
        ((s' - p.2) * (s' - p.2) ^ (1 / 6 : ℝ)) := by
  have hf' := hf
  obtain ⟨-, hfd, hfb⟩ := hf'
  have hfp : ‖-(f p)‖ ≤ K := by
    have h := hfb p hp 0 (by norm_num)
    rwa [norm_iteratedFDeriv_zero, ← norm_neg] at h
  have hcap1 := listStep_cap_add hU hf (be_cap_const (U := U) hfp)
  have hcap := be_cap_mul hU hcap1 hcap1
  have hfc : ContDiffAt ℝ 2 (fun q => ((f q : ℝ) : ℂ)) p :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp p (hfd.contDiffAt (hU.mem_nhds hp))).of_le
      (by norm_num)
  have hg1 : ContDiffAt ℝ 2 (fun q => ((f q : ℝ) : ℂ) + ((-(f p) : ℝ) : ℂ)) p :=
    hfc.add contDiffAt_const
  have hv0 : ((f p : ℝ) : ℂ) + ((-(f p) : ℝ) : ℂ) = ((0 : ℝ) : ℂ) := by
    push_cast
    ring
  have hgen : gen γ (fun q => ((f q : ℝ) : ℂ) + ((-(f p) : ℝ) : ℂ)) p = ((g₀ : ℝ) : ℂ) := by
    rw [listStep_gen_add γ hfc contDiffAt_const, listStep_gen_const, add_zero, hg]
  have hnz : ∀ j, noiseCoef γ (fun q => ((f q : ℝ) : ℂ) + ((-(f p) : ℝ) : ℂ)) p j =
      ((nz j : ℝ) : ℂ) := fun j => by
    rw [listStep_nz_add γ hfc contDiffAt_const, listStep_nz_const, add_zero, hn]
  have hsq := listStep_sq hγ (f := fun q => ((f q : ℝ) : ℂ) + ((-(f p) : ℝ) : ℂ)) hg1 hv0 hgen hnz
  have hgen2 : gen γ (fun q => (((f q + -(f p)) * (f q + -(f p)) : ℝ) : ℂ)) p =
      ((∑ j, nz j ^ 2 : ℝ) : ℂ) := by
    have e : (fun q => (((f q + -(f p)) * (f q + -(f p)) : ℝ) : ℂ)) = fun q =>
        (((f q : ℝ) : ℂ) + ((-(f p) : ℝ) : ℂ)) * (((f q : ℝ) : ℂ) + ((-(f p) : ℝ) : ℂ)) := by
      funext q
      rw [Complex.ofReal_mul, Complex.ofReal_add]
    rw [e, hsq.2]
    refine congrArg Complex.ofReal ?_
    ring
  have h := listStep_mean hU hUc hcap hp hγ hβ1 hs hs1 hball hgen2
  have e1 : (fun w : Site l → ℝ =>
      (f (p.1 + Real.sqrt (remVar γ p.2 - remVar γ s') • w, s') - f p) ^ 2) = fun w =>
      (f (p.1 + Real.sqrt (remVar γ p.2 - remVar γ s') • w, s') + -(f p)) *
        (f (p.1 + Real.sqrt (remVar γ p.2 - remVar γ s') • w, s') + -(f p)) -
      (f p + -(f p)) * (f p + -(f p)) := by
    funext w
    ring
  have e2 : (32 : ℝ) * K ^ 2 = 8 * (K + K) * (K + K) := by ring
  rw [e1, e2]
  exact h

/-- One node under a cap `V`, for the library state of a base matrix with a positive root: the root
continues over the freeze set, the changes of `F` and of `H` are bounded by the cap times the step
radius, and their means and second moments are the step length times the drifts and the squared
noises. -/
private theorem listStep_node (C₁ : ℝ) (hC₁ : 1 ≤ C₁) : ∃ Cd A : ℝ, 0 < Cd ∧ 0 ≤ A ∧
    ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y V ρ : ℝ) (Z : Site l → ℝ)
      (s s' : ℝ) (ν₀ : Site l → ℂ) (kk : ℕ) (q : Src l kk),
    RealSym H0 → 0 < γ → 0 < Y → Y⁻¹ ≤ V → (l : ℝ) ^ 2 ≤ V → (remVar γ s)⁻¹ ≤ V →
    remVar γ s ≤ 1 → IsPositiveRoot (respHam' H0 Z) E (remVar γ s) ν₀ →
    IsUnit (1 - analyticQ (Anderson2D.Stage.baseData H0 E γ Y (Z, s) ν₀).G
      (Anderson2D.Stage.baseData H0 E γ Y (Z, s) ν₀).β).det →
    OpNormLe (1 - analyticQ (Anderson2D.Stage.baseData H0 E γ Y (Z, s) ν₀).G
      (Anderson2D.Stage.baseData H0 E γ Y (Z, s) ν₀).β)⁻¹ C₁ →
    (∀ x, ‖ν₀ x‖ + 1 / (ν₀ x).im ≤ V) →
    0 < ρ → ρ ≤ 1 / (1000 * C₁) * V ^ (-18 : ℝ) → s < s' → s' - s ≤ 1 →
    Real.sqrt (remVar γ s - remVar γ s') * (remVar γ s - remVar γ s') ^ (-(1 / 12) : ℝ) +
      (s' - s) < 1 / (1000 * C₁) * V ^ (-18 : ℝ) * ρ →
    1 ≤ kk → (kk : ℝ) ≤ V → (∀ x j, |q.1 x j| ≤ V) → (∀ i j, |q.2 i j| ≤ 1) →
    let d := Anderson2D.Stage.baseData H0 E γ Y (Z, s) ν₀
    let v := remVar γ s - remVar γ s'
    let ν' : (Site l → ℝ) → Option (Site l → ℂ) := fun w =>
      baseStep H0 E γ ρ (Z + Real.sqrt v • w, s') ν₀
    let X : (Site l → ℝ) → RespData l := fun w =>
      Anderson2D.Stage.baseData H0 E γ Y (Z + Real.sqrt v • w, s') ((ν' w).getD 0)
    let K := 2 ^ 29 * ((Cd + 16) * V ^ (A + 2)) ^ 17
    let err := 20000 * V ^ 2 * ((s' - s) * (s' - s) ^ (1 / 6 : ℝ))
    let w₀ := Real.sqrt v * v ^ (-(1 / 12) : ℝ) + (s' - s)
    let Cut := gaussFreezeSet (ι := Site l) (v ^ (-(1 / 12) : ℝ))
    let I : ((Site l → ℝ) → ℝ) → ℝ := fun f => ∫ w, Cut.indicator f w ∂stdGauss (Site l)
    (∀ w ∈ Cut, (ν' w).isSome ∧ |srcF (X w) q.1 - srcF d q.1| ≤ K * w₀ ∧
      |srcH (X w) q - srcH d q| ≤ K * w₀) ∧
    |I (fun w => srcF (X w) q.1 - srcF d q.1) - (s' - s) * (driftI d q.1 / (kk / d.m))| ≤
      err * K ∧
    |I (fun w => (srcF (X w) q.1 - srcF d q.1) ^ 2) - (s' - s) * ∑ j,
      ((∑ x, d.mass x * (2 * srcPhi d q.1 x * (2 * srcRowRe d (srcU d q.1) (srcN d q.1 j) x))) /
        (kk / d.m)) ^ 2| ≤ err * (32 * K ^ 2) ∧
    |I (fun w => srcH (X w) q - srcH d q) - (s' - s) * driftH d q| ≤ err * K ∧
    |I (fun w => (srcH (X w) q - srcH d q) ^ 2) - (s' - s) * ∑ j, (∑ i, ∑ i',
      2 * (srcGram d q.1 - q.2) i i' *
        (-(((srcU d q.1)ᵀ * diagonal (d.ξ j) * srcU d q.1) i i').im)) ^ 2| ≤
      err * (32 * K ^ 2) := by
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := baseStep_branch C₁ hC₁
  refine ⟨Cd, A, hCd, hA, ?_⟩
  intro l _ H0 E γ Y V ρ Z s s' ν₀ kk q hH hγ hY hYV hlV hβV hβ1 hroot hu hC hcap hρ hρle hs hs1
    hball hk hkV hS hP d v ν' X K err w₀ Cut I
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := (one_le_pow₀ hl1).trans hlV
  have hV0 : 0 < V := by linarith
  have hN : (Fintype.card (Site l) : ℝ) ≤ V := by
    refine le_trans (le_of_eq ?_) hlV
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, sq]
  have hb0 : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
  -- the unscaled data have the same analytic matrix
  have hinv' : InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν₀) (Z, s)) C₁ := by
    have hh : 0 < (branchData' H0 (1 / γ) E γ (fun _ => ν₀) (Z, s)).h := by
      have e1 : (branchData' H0 (1 / γ) E γ (fun _ => ν₀) (Z, s)).β = remVar γ s := by
        simp only [branchData']
      have e2 : (branchData' H0 (1 / γ) E γ (fun _ => ν₀) (Z, s)).m = 1 / γ := by
        simp only [branchData']
      rw [RespData.h, e1, e2]
      exact div_pos hb0 (one_div_pos.2 hγ)
    refine (invBound_iff_opNormLe _ C₁ hh hroot.2.2).2 ?_
    have e : analyticQ (branchData' H0 (1 / γ) E γ (fun _ => ν₀) (Z, s)).G
        (branchData' H0 (1 / γ) E γ (fun _ => ν₀) (Z, s)).β = analyticQ d.G d.β := by
      have h1 : (branchData' H0 (1 / γ) E γ (fun _ => ν₀) (Z, s)).G =
          (fieldPencil (respHam' H0 Z) E (remVar γ s) ν₀)⁻¹ := by simp only [branchData']
      have h2 : (branchData' H0 (1 / γ) E γ (fun _ => ν₀) (Z, s)).β = remVar γ s := by
        simp only [branchData']
      have h3 : d.G = ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam' H0 Z) E (remVar γ s) ν₀)⁻¹ := by
        simp only [d, Anderson2D.Stage.baseData]
      have h4 : d.β = Y ^ 2 * remVar γ s := by simp only [d, Anderson2D.Stage.baseData]
      have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
      rw [h1, h2, h3, h4]
      ext x z
      simp only [analyticQ, of_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      field_simp
    rw [e]
    exact ⟨hu, hC⟩
  have hcap' : FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν₀) (Z, s)) V := hcap
  -- the branch
  obtain ⟨hbranch, hpU, hν0, hstepU, -, hderU⟩ :=
    hbr l H0 E γ V ρ (Z, s) ν₀ hH hγ hlV hβV hroot hinv' hcap' hρ hρle
  set U : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - Z‖ + |q.2 - s| <
    1 / (1000 * C₁) * V ^ (-18 : ℝ) * ρ} with hU
  set ν : (Site l → ℝ) × ℝ → Site l → ℂ := fun q => (baseStep H0 E γ ρ q ν₀).getD 0 with hν
  have hr1 : 1 / (1000 * C₁) * V ^ (-18 : ℝ) ≤ V⁻¹ / 1000 := by
    have h1 : 1 / (1000 * C₁) ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : V ^ (-18 : ℝ) ≤ V⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
    calc _ ≤ 1 / 1000 * V⁻¹ := mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = V⁻¹ / 1000 := by ring
  have hVi : V⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hV1
  have hVi0 : 0 < V⁻¹ := inv_pos.2 hV0
  have hρV : ρ ≤ V⁻¹ := by linarith
  have hds : ∀ q ∈ U, |q.2 - s| < 1 / 2 := fun q hq => by
    have h1 : ‖q.1 - Z‖ + |q.2 - s| < 1 / (1000 * C₁) * V ^ (-18 : ℝ) * ρ := hq
    have h2 : 1 / (1000 * C₁) * V ^ (-18 : ℝ) * ρ ≤ V⁻¹ / 1000 * 1 :=
      mul_le_mul hr1 (hρV.trans hVi) hρ.le (by positivity)
    linarith [norm_nonneg (q.1 - Z)]
  obtain ⟨hPr, -⟩ := be_prim (p := (Z, s)) (ν := ν) (U := U) hH hγ hlV hβV hroot hcap' hρV
    hCd hA hbranch hds
    (fun q hq => (hstepU q hq).2) (fun q hq j hj => hderU q hq j hj)
  have hUc : Convex ℝ U := (be_W (Z, s) (1 / (1000 * C₁) * V ^ (-18 : ℝ) * ρ)).2.1
  have hd : Anderson2D.Stage.baseBranch H0 E γ Y ν (Z, s) = d := by
    have h0 : ν (Z, s) = ν₀ := hν0
    simp only [Anderson2D.Stage.baseBranch, h0, d]
  -- the state
  have hdm : 0 < d.m := by
    have e : d.m = 1 / (γ * Y) := by simp only [d, Anderson2D.Stage.baseData]
    rw [e]
    positivity
  have hdβ : 0 < d.β := by
    have e : d.β = Y ^ 2 * remVar γ s := by simp only [d, Anderson2D.Stage.baseData]
    rw [e]
    exact mul_pos (pow_pos hY 2) hb0
  have hdy : ∀ x, 0 < d.y x := fun x => by
    have e : d.ν x = ν₀ x / (Y : ℂ) := by simp only [d, Anderson2D.Stage.baseData]
    rw [RespData.y, e, Complex.div_ofReal_im]
    exact div_pos (hroot.2.2 x) hY
  have hmass : ∀ x, 0 < d.mass x := fun x =>
    mul_pos (div_pos hdβ hdm) (pow_pos (hdy x) 2)
  obtain ⟨a, ha⟩ := listStep_poly hdm hmass
  have hinv : InvBound d C₁ :=
    (invBound_iff_opNormLe d C₁ (div_pos hdβ hdm) hdy).2 ⟨hu, hC⟩
  have hst : BranchState' H0 E γ Y a C₁ 2 ν U (Z, s) :=
    ⟨hH, hγ, hY, by norm_num, hbranch, hpU, by rw [hd]; exact hinv, by rw [hd]; exact ha⟩
  have hballU : ∀ Z', ‖Z' - Z‖ ≤ Real.sqrt v * v ^ (-(1 / 12) : ℝ) → (Z', s') ∈ U :=
    fun Z' hZ' => by
    change ‖Z' - Z‖ + |s' - s| < _
    rw [abs_of_pos (sub_pos.2 hs)]
    exact (add_le_add_left hZ' _).trans_lt hball
  have hfrzn : ∀ w ∈ Cut, ‖Real.sqrt v • w‖ ≤ Real.sqrt v * v ^ (-(1 / 12) : ℝ) := by
    intro w hw
    have hx0 : 0 ≤ v ^ (-(1 / 12) : ℝ) := by
      obtain ⟨a0⟩ : Nonempty (Site l) := inferInstance
      exact (abs_nonneg _).trans (hw a0)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg v)]
    exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hx0).2 fun y => by
      rw [Real.norm_eq_abs]; exact hw y) (Real.sqrt_nonneg v)
  have hfrz : ∀ w ∈ Cut, (Z + Real.sqrt v • w, s') ∈ U := fun w hw => by
    refine hballU _ ?_
    rw [add_sub_cancel_left]
    exact hfrzn w hw
  have hN2 : (Fintype.card (Site l) : ℝ) ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2
  have hδ0 : 0 < s' - s := sub_pos.2 hs
  have hde : 0 ≤ (s' - s) * (s' - s) ^ (1 / 6 : ℝ) := by positivity
  -- the two functions of the state
  set fF : (Site l → ℝ) × ℝ → ℝ := fun q' => srcF (Anderson2D.Stage.baseBranch H0 E γ Y ν q') q.1
    with hfF
  set fH : (Site l → ℝ) × ℝ → ℝ := fun q' => srcH (Anderson2D.Stage.baseBranch H0 E γ Y ν q') q
    with hfH
  have capF : branchStep_cap U fF K := by
    have e : (fun q' => srcF (Anderson2D.Stage.baseData H0 E γ Y q' (ν q')) q.1) = fF := by
      funext q'
      simp only [fF, Anderson2D.Stage.baseBranch]
    exact e ▸ listStep_cap_F hPr hγ hY hYV hN hk hkV q.1 hS
  have capH : branchStep_cap U fH K := by
    have e : (fun q' => srcH (Anderson2D.Stage.baseData H0 E γ Y q' (ν q')) q) = fH := by
      funext q'
      simp only [fH, Anderson2D.Stage.baseBranch]
    exact e ▸ listStep_cap_H hPr hY hYV hN hkV q hS hP
  have hK0 : 0 ≤ K := capF.1
  have hFp : fF (Z, s) = srcF d q.1 := by simp only [fF, hd]
  have hHp : fH (Z, s) = srcH d q := by simp only [fH, hd]
  have hFq : ∀ w, fF (Z + Real.sqrt v • w, s') = srcF (X w) q.1 := fun w => by
    simp only [fF, X, ν', ν, Anderson2D.Stage.baseBranch]
  have hHq : ∀ w, fH (Z + Real.sqrt v • w, s') = srcH (X w) q := fun w => by
    simp only [fH, X, ν', ν, Anderson2D.Stage.baseBranch]
  have hgF := listStep_gen_F hst q.1 hk
  have hgH := listStep_gen_H hst q
  rw [hd] at hgF hgH
  have herr : 20000 * (Fintype.card (Site l) : ℝ) ^ 2 * ((s' - s) * (s' - s) ^ (1 / 6 : ℝ)) ≤
      err := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN2 (by norm_num)) hde
  have hweak : ∀ K' : ℝ, 0 ≤ K' → 20000 * (Fintype.card (Site l) : ℝ) ^ 2 * K' *
      ((s' - s) * (s' - s) ^ (1 / 6 : ℝ)) ≤ err * K' := fun K' hK' => by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right herr hK')
    ring
  have hstep : ∀ w ∈ Cut, ‖((Z + Real.sqrt v • w, s') : (Site l → ℝ) × ℝ) - (Z, s)‖ ≤ w₀ := by
    intro w hw
    have hw0 : 0 ≤ Real.sqrt v * v ^ (-(1 / 12) : ℝ) := (norm_nonneg _).trans (hfrzn w hw)
    rw [Prod.mk_sub_mk, add_sub_cancel_left, Prod.norm_mk, Real.norm_eq_abs, abs_of_pos hδ0]
    exact max_le ((hfrzn w hw).trans (le_add_of_nonneg_right hδ0.le))
      (le_add_of_nonneg_left hw0)
  refine ⟨fun w hw => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have h1 := (hstepU _ (hfrz w hw)).1
    simp only [ν', h1, Option.isSome_some]
  · rw [← hFq, ← hFp]
    exact (listStep_lip hbranch.1 hUc capF hpU (hfrz w hw)).trans
      (mul_le_mul_of_nonneg_left (hstep w hw) hK0)
  · rw [← hHq, ← hHp]
    exact (listStep_lip hbranch.1 hUc capH hpU (hfrz w hw)).trans
      (mul_le_mul_of_nonneg_left (hstep w hw) hK0)
  · have h := listStep_mean hbranch.1 hUc capF hpU (s' := s') hγ hβ1 hs hs1 hballU hgF.1
    have e : (fun w => srcF (X w) q.1 - srcF d q.1) = fun w =>
        fF (Z + Real.sqrt v • w, s') - fF (Z, s) := by
      funext w
      rw [hFq, hFp]
    simp only [I]
    rw [e]
    exact h.trans (hweak K hK0)
  · have h := listStep_mean_sq hbranch.1 hUc capF hpU (s' := s') hγ hβ1 hs hs1 hballU hgF.1 hgF.2
    have e : (fun w => (srcF (X w) q.1 - srcF d q.1) ^ 2) = fun w =>
        (fF (Z + Real.sqrt v • w, s') - fF (Z, s)) ^ 2 := by
      funext w
      rw [hFq, hFp]
    simp only [I]
    rw [e]
    exact h.trans (hweak (32 * K ^ 2) (by positivity))
  · have h := listStep_mean hbranch.1 hUc capH hpU (s' := s') hγ hβ1 hs hs1 hballU hgH.1
    have e : (fun w => srcH (X w) q - srcH d q) = fun w =>
        fH (Z + Real.sqrt v • w, s') - fH (Z, s) := by
      funext w
      rw [hHq, hHp]
    simp only [I]
    rw [e]
    exact h.trans (hweak K hK0)
  · have h := listStep_mean_sq hbranch.1 hUc capH hpU (s' := s') hγ hβ1 hs hs1 hballU hgH.1 hgH.2
    have e : (fun w => (srcH (X w) q - srcH d q) ^ 2) = fun w =>
        (fH (Z + Real.sqrt v • w, s') - fH (Z, s)) ^ 2 := by
      funext w
      rw [hHq, hHp]
    simp only [I]
    rw [e]
    exact h.trans (hweak (32 * K ^ 2) (by positivity))

end Node

end Chain

/-! ### The quantities of the charges do not see the mass of the state -/

section Free

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-- Two states with the same width, resolvent and field and positive masses have the same
response data, and the same product of the mass with the site masses. -/
private theorem listStep_free {d₁ d₂ : RespData l} (hβ : d₁.β = d₂.β) (hG : d₁.G = d₂.G)
    (hν : d₁.ν = d₂.ν) (h₁ : 0 < d₁.m) (h₂ : 0 < d₂.m) :
    d₁.y = d₂.y ∧ d₁.C = d₂.C ∧ d₁.ξ = d₂.ξ ∧ d₁.Vc = d₂.Vc ∧
      ∀ x, d₁.m * d₁.mass x = d₂.m * d₂.mass x := by
  obtain ⟨m₁, β, G, ν⟩ := d₁
  obtain ⟨m₂, β', G', ν'⟩ := d₂
  dsimp only at hβ hG hν h₁ h₂
  subst hβ hG hν
  set d₁ : RespData l := ⟨m₁, β, G, ν⟩ with e₁
  set d₂ : RespData l := ⟨m₂, β, G, ν⟩ with e₂
  have hy : d₁.y = d₂.y := by
    funext x
    simp only [e₁, e₂, RespData.y]
  have hmm : ∀ x, d₁.m * d₁.mass x = d₂.m * d₂.mass x := fun x => by
    have key : ∀ m t : ℝ, m ≠ 0 → m * (β / m * t) = β * t := fun m t hm => by field_simp
    simp only [e₁, e₂, RespData.mass, RespData.h, RespData.y]
    rw [key _ _ h₁.ne', key _ _ h₂.ne']
  have hC : d₁.C = d₂.C := by
    ext a b
    simp only [e₁, e₂, RespData.C, RespData.y]
  have hQ : d₁.Qd = d₂.Qd := by
    ext a b
    simp only [e₁, e₂, RespData.Qd, RespData.y]
  have hSs : d₁.S = d₂.S := by
    simp only [RespData.S, hQ]
  have hZ : ∀ j, d₁.Zdir j = d₂.Zdir j := fun j => by
    funext a
    simp only [RespData.Zdir, hmm j]
  have hu : ∀ j, d₁.u j = d₂.u j := fun j => by
    simp only [RespData.u, hSs, hQ, hZ]
  have hξ : d₁.ξ = d₂.ξ := by
    funext j
    simp only [RespData.ξ, hSs, hZ]
  have hB : d₁.B = d₂.B := by
    simp only [RespData.B, hu, hC, hZ]
  have hgd : d₁.gd = d₂.gd := by
    funext a
    simp only [RespData.gd, hC, hB, hmm a]
  have hv : d₁.v = d₂.v := by
    simp only [RespData.v, hSs, hgd]
  have hVc : d₁.Vc = d₂.Vc := by
    simp only [RespData.Vc, hv, hB]
  exact ⟨hy, hC, hξ, hVc, hmm⟩

/-- The source quantities of two states with the same width, resolvent and field and positive
masses agree. -/
private theorem listStep_src_free {d₁ d₂ : RespData l} (hβ : d₁.β = d₂.β) (hG : d₁.G = d₂.G)
    (hν : d₁.ν = d₂.ν) (h₁ : 0 < d₁.m) (h₂ : 0 < d₂.m) (S : Matrix (Site l) (Fin kk) ℝ) :
    srcU d₁ S = srcU d₂ S ∧ jumpW d₁ = jumpW d₂ ∧ srcPhi d₁ S = srcPhi d₂ S ∧
      (∀ A B : Matrix (Site l) (Fin kk) ℂ, srcRowRe d₁ A B = srcRowRe d₂ A B) ∧
      (∀ j, srcN d₁ S j = srcN d₂ S j) ∧ srcGram d₁ S = srcGram d₂ S := by
  obtain ⟨hy, hC, hξ, -, -⟩ := listStep_free hβ hG hν h₁ h₂
  have hU : srcU d₁ S = srcU d₂ S := by
    simp only [srcU, hβ, hG, hy]
  have hw : jumpW d₁ = jumpW d₂ := by
    funext x
    simp only [jumpW, hβ, hy]
  refine ⟨hU, hw, ?_, fun A B => ?_, fun j => ?_, ?_⟩
  · funext x
    simp only [srcPhi, hU, hw]
  · funext x
    simp only [srcRowRe, hw]
  · simp only [srcN, hU, hC, hξ]
  · simp only [srcGram, hG]

/-- `F = k` times the library source charge, for two states with the same width, resolvent and
field and positive masses. -/
private theorem listStep_F_free {d₁ d₂ : RespData l} (hβ : d₁.β = d₂.β) (hG : d₁.G = d₂.G)
    (hν : d₁.ν = d₂.ν) (h₁ : 0 < d₁.m) (h₂ : 0 < d₂.m) (S : Matrix (Site l) (Fin kk) ℝ)
    (hk : 1 ≤ kk) : listF d₁ S = kk * srcF d₂ S := by
  obtain ⟨-, -, -, -, hmm⟩ := listStep_free hβ hG hν h₁ h₂
  obtain ⟨hU, hw, hphi, -, -, -⟩ := listStep_src_free hβ hG hν h₁ h₂ S
  have hkk : (kk : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h3 : ∀ x, d₂.m * d₂.mass x = jumpW d₂ x := fun x => by
    have hm := h₂.ne'
    simp only [RespData.mass, RespData.h, jumpW]
    field_simp
  rw [listF, srcI, srcF, fourth, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, hmm x, h3 x, hphi, srcPhi]
  rcases eq_or_ne (jumpW d₂ x) 0 with h | h
  · simp [h]
  · field_simp

/-- `K` times the drift of `I` is the same for two states with the same width, resolvent and field
and positive masses. -/
private theorem listStep_drift_free {d₁ d₂ : RespData l} (hβ : d₁.β = d₂.β) (hG : d₁.G = d₂.G)
    (hν : d₁.ν = d₂.ν) (h₁ : 0 < d₁.m) (h₂ : 0 < d₂.m) (S : Matrix (Site l) (Fin kk) ℝ) :
    d₁.m * driftI d₁ S = d₂.m * driftI d₂ S := by
  obtain ⟨-, hC, -, hVc, hmm⟩ := listStep_free hβ hG hν h₁ h₂
  obtain ⟨hU, -, hphi, hrow, hN, -⟩ := listStep_src_free hβ hG hν h₁ h₂ S
  rw [driftI, driftI, srcI, srcI, mul_add, mul_add, mul_neg, mul_neg, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (fun a b : ℝ => -a + b) (Finset.sum_congr rfl fun x _ => ?_)
    (Finset.sum_congr rfl fun x _ => ?_)
  · rw [← mul_assoc, ← mul_assoc, hmm x, hphi]
  · rw [← mul_assoc, ← mul_assoc, hmm x]
    simp only [hU, hC, hVc, hphi, hrow, hN]

/-- The squared noise of `F` in terms of the noise of the library source charge. -/
private theorem listStep_brF_free {d₁ d₂ : RespData l} (hβ : d₁.β = d₂.β) (hG : d₁.G = d₂.G)
    (hν : d₁.ν = d₂.ν) (h₁ : 0 < d₁.m) (h₂ : 0 < d₂.m) (S : Matrix (Site l) (Fin kk) ℝ)
    (hk : 1 ≤ kk) : listBrF d₁ S = (kk : ℝ) ^ 2 * ∑ j,
      ((∑ x, d₂.mass x * (2 * srcPhi d₂ S x * (2 * srcRowRe d₂ (srcU d₂ S) (srcN d₂ S j) x))) /
        (kk / d₂.m)) ^ 2 := by
  obtain ⟨-, -, -, -, hmm⟩ := listStep_free hβ hG hν h₁ h₂
  obtain ⟨hU, -, hphi, hrow, hN, -⟩ := listStep_src_free hβ hG hν h₁ h₂ S
  have hkk : (kk : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hm := h₂.ne'
  rw [listBrF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : d₁.m * ∑ x, d₁.mass x *
        (2 * srcPhi d₁ S x * (2 * srcRowRe d₁ (srcU d₁ S) (srcN d₁ S j) x)) =
      d₂.m * ∑ x, d₂.mass x *
        (2 * srcPhi d₂ S x * (2 * srcRowRe d₂ (srcU d₂ S) (srcN d₂ S j) x)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hU, hphi, hrow, hN]
    rw [← mul_assoc, ← mul_assoc d₂.m, hmm x]
  rw [e]
  generalize ∑ x, d₂.mass x *
    (2 * srcPhi d₂ S x * (2 * srcRowRe d₂ (srcU d₂ S) (srcN d₂ S j) x)) = a
  field_simp

/-- The Gram deviation, its drift and its squared noise do not see the mass of the state. -/
private theorem listStep_H_free {d₁ d₂ : RespData l} (hβ : d₁.β = d₂.β) (hG : d₁.G = d₂.G)
    (hν : d₁.ν = d₂.ν) (h₁ : 0 < d₁.m) (h₂ : 0 < d₂.m) (q : Src l kk) :
    srcH d₁ q = srcH d₂ q ∧ driftH d₁ q = driftH d₂ q ∧
      listBrH d₁ q = ∑ j, (∑ i, ∑ i', 2 * (srcGram d₂ q.1 - q.2) i i' *
        (-(((srcU d₂ q.1)ᵀ * diagonal (d₂.ξ j) * srcU d₂ q.1) i i').im)) ^ 2 := by
  obtain ⟨-, -, hξ, hVc, -⟩ := listStep_free hβ hG hν h₁ h₂
  obtain ⟨hU, -, -, -, -, hgram⟩ := listStep_src_free hβ hG hν h₁ h₂ q.1
  refine ⟨?_, ?_, ?_⟩
  · simp only [srcH, hgram]
  · simp only [driftH, hU, hgram, hξ, hVc]
  · simp only [listBrH, hU, hgram, hξ]

end Free

/-- A constant leaves the truncated Gaussian mean. -/
private theorem listStep_int_const {ι : Type*} [Fintype ι] (c : ℝ) (A : Set (ι → ℝ))
    (f : (ι → ℝ) → ℝ) :
    ∫ w, A.indicator (fun w => c * f w) w ∂stdGauss ι =
      c * ∫ w, A.indicator f w ∂stdGauss ι := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ A <;> simp [hw]

/-- One grid step of the charges with the source fixed (§20.2 [sub:closure-4]), the draw cut at
`v^{−1/12}`: the root continues; the mean and the second moment of the change of `F` and of `H` are
the step length times the drift and the bracket of (20.2) [eq:W24], up to `V^{−1}` times the step
length, `V = l²`; and the change of each charge is at most `V^{−1}`. -/
theorem listStep_moments (C₁ B₀ aρ : ℝ) (hC₁ : 1 ≤ C₁) (hB₀ : 31 ≤ B₀) (haρ : 19 ≤ aρ) :
    ∃ Ag u₀ : ℝ, ∀ u γ : ℝ, u₀ ≤ u → 0 < γ → γ * u ≤ 1 → ∀ (l : ℕ) [NeZero l],
    u ^ 63 ≤ γ * (l : ℝ) ^ 2 → (l : ℝ) ≤ u ^ (B₀ + 1) →
    ∀ (H0 : Matrix (Site l) (Site l) ℂ) (E Y : ℝ), RealSym H0 → |E| ≤ 4 → 1 / C₁ ≤ Y → Y ≤ C₁ →
    ∀ (Z : Site l → ℝ) (s s' : ℝ) (ν : Site l → ℂ), 0 ≤ s → s < s' → s' ≤ 60 * Real.log u →
    s' - s ≤ ((l : ℝ) ^ 2) ^ (-Ag) → IsPositiveRoot (respHam' H0 Z) E (remVar γ s) ν →
    ∀ (kk : ℕ) (q : Src l kk), 1 ≤ kk → (kk : ℝ) ≤ u → IsOrthProj q.2 → q.1 * q.2 = q.1 →
    (∀ v : Fin kk → ℝ, ∑ x, (q.1 *ᵥ v) x ^ 2 ≤ u ^ 2 * ∑ j, v j ^ 2) →
    let d := baseData H0 E u γ Y (Z, s) ν
    let v := remVar γ s - remVar γ s'
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let ν' : (Site l → ℝ) → Option (Site l → ℂ) := fun w =>
      baseStep H0 E γ ρ (Z + Real.sqrt v • w, s') ν
    let X : (Site l → ℝ) → RespData l := fun w =>
      baseData H0 E u γ Y (Z + Real.sqrt v • w, s') ((ν' w).getD 0)
    let Cut := gaussFreezeSet (ι := Site l) (v ^ (-(1 / 12) : ℝ))
    let I : ((Site l → ℝ) → ℝ) → ℝ := fun f => ∫ w, Cut.indicator f w ∂stdGauss (Site l)
    let e := (s' - s) * ((l : ℝ) ^ 2) ^ (-(1 : ℝ))
    SrcRoot d → (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) → IsUnit (1 - analyticQ d.G d.β).det →
    OpNormLe (1 - analyticQ d.G d.β)⁻¹ C₁ → d.J 0 / d.m + opNorm d.Vc ^ 2 ≤ 1 →
    (∀ w ∈ Cut, (ν' w).isSome ∧
      |listF (X w) q.1 - listF d q.1| ≤ ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) ∧
      |srcH (X w) q - srcH d q| ≤ ((l : ℝ) ^ 2) ^ (-(1 : ℝ))) ∧
    |I (fun w => listF (X w) q.1 - listF d q.1) - (s' - s) * (d.m * driftI d q.1)| ≤ e ∧
    |I (fun w => (listF (X w) q.1 - listF d q.1) ^ 2) - (s' - s) * listBrF d q.1| ≤ e ∧
    |I (fun w => srcH (X w) q - srcH d q) - (s' - s) * driftH d q| ≤ e ∧
    |I (fun w => (srcH (X w) q - srcH d q) ^ 2) - (s' - s) * listBrH d q| ≤ e := by
  obtain ⟨Cd, A, hCd, hA, hnode⟩ := listStep_node C₁ hC₁
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 640000 * 2 ^ 58 * (Cd + 16) ^ 34 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨Ag, hAg⟩ : ∃ Ag : ℝ, Ag = 6 * (8 + 34 * (A + 2)) + 3 * (20 + aρ) := ⟨_, rfl⟩
  refine ⟨Ag, 2 + 2001 * C₁ + D, ?_⟩
  intro u γ hu hγ hγu l _ hul _ H0 E Y hH _ hY _ Z s s' ν hs0 hs hs' hδ hroot kk q hk hku hP _
    hS d v ρ ν' X Cut I e _ hy hunit hop _
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (l : ℝ) ^ 2 := ⟨_, rfl⟩
  rw [← hV] at hδ hul
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hu2 : 2 ≤ u := by linarith
  have hγ1 : γ ≤ 1 := by
    have h1 : γ * 1 ≤ γ * u := mul_le_mul_of_nonneg_left hu1 hγ.le
    linarith
  have hV0' : 0 ≤ V := by rw [hV]; positivity
  have hγV : u ^ 63 ≤ γ * V := hul
  have hV64 : u ^ 64 ≤ V := by
    have h1 : γ * V * u ≤ V := by
      have h2 := mul_le_mul_of_nonneg_right hγu hV0'
      linarith
    calc u ^ 64 = u ^ 63 * u := by ring
      _ ≤ γ * V * u := mul_le_mul_of_nonneg_right hγV hu0.le
      _ ≤ V := h1
  have huV : u ≤ V := (le_self_pow₀ hu1 (by norm_num)).trans hV64
  have hV1 : 1 ≤ V := hu1.trans huV
  have hV0 : 0 < V := by linarith
  have hC₁0 : 0 < C₁ := by linarith
  have hVC : 2001 * C₁ ≤ V := by linarith
  have hVD : D ≤ V := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY
  have hYV : Y⁻¹ ≤ V := by
    have h1 : Y⁻¹ ≤ C₁ := by
      rw [inv_le_comm₀ hY0 hC₁0, ← one_div]
      exact hY
    linarith
  have hb0 : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
  have hb1 : remVar γ s ≤ 1 :=
    (mul_le_mul hγ1 (Real.exp_le_one_iff.2 (by linarith)) (Real.exp_pos _).le
      zero_le_one).trans_eq (one_mul 1)
  have hbi : (remVar γ s)⁻¹ ≤ V / u ^ 3 := by
    have h1 : (remVar γ s)⁻¹ = γ⁻¹ * Real.exp s := by
      rw [remVar, mul_inv, Real.exp_neg, inv_inv]
    have h2 : Real.exp s ≤ u ^ 60 := by
      calc Real.exp s ≤ Real.exp ((60 : ℕ) * Real.log u) := Real.exp_le_exp.2 (by
            push_cast
            linarith)
        _ = u ^ 60 := by rw [Real.exp_natCast_mul, Real.exp_log hu0]
    rw [h1, le_div_iff₀ (by positivity)]
    calc γ⁻¹ * Real.exp s * u ^ 3 ≤ γ⁻¹ * u ^ 60 * u ^ 3 := by gcongr
      _ = γ⁻¹ * u ^ 63 := by ring
      _ ≤ γ⁻¹ * (γ * V) := mul_le_mul_of_nonneg_left hγV (inv_nonneg.2 hγ.le)
      _ = V := by rw [← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul]
  have hbV : (remVar γ s)⁻¹ ≤ V := by
    refine hbi.trans (div_le_self hV0' ?_)
    exact one_le_pow₀ hu1
  have hW : V / u ^ 3 + 2 * C₁ ≤ V := by
    have h1 : V / u ^ 3 ≤ V / 8 := by
      refine div_le_div_of_nonneg_left hV0' (by norm_num) ?_
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu2 3
    linarith
  have hW1 : 1 ≤ V / u ^ 3 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact (pow_le_pow_right₀ hu1 (by norm_num : 3 ≤ 64)).trans hV64
  -- the library state with the same width, resolvent and field
  set d' : RespData l := Anderson2D.Stage.baseData H0 E γ Y (Z, s) ν with hd'
  set X' : (Site l → ℝ) → RespData l := fun w =>
    Anderson2D.Stage.baseData H0 E γ Y (Z + Real.sqrt v • w, s') ((ν' w).getD 0) with hX'
  have hdβ : d.β = d'.β := by
    simp only [d, d', AndersonEdge.baseData, Anderson2D.Stage.baseData]
  have hdG : d.G = d'.G := by
    simp only [d, d', AndersonEdge.baseData, Anderson2D.Stage.baseData]
  have hdν : d.ν = d'.ν := by
    simp only [d, d', AndersonEdge.baseData, Anderson2D.Stage.baseData]
  have hXβ : ∀ w, (X w).β = (X' w).β := fun w => by
    simp only [X, X', AndersonEdge.baseData, Anderson2D.Stage.baseData]
  have hXG : ∀ w, (X w).G = (X' w).G := fun w => by
    simp only [X, X', AndersonEdge.baseData, Anderson2D.Stage.baseData]
  have hXν : ∀ w, (X w).ν = (X' w).ν := fun w => by
    simp only [X, X', AndersonEdge.baseData, Anderson2D.Stage.baseData]
  have hdm : 0 < d.m := by
    have e1 : d.m = u / Y := by simp only [d, AndersonEdge.baseData]
    rw [e1]
    positivity
  have hXm : ∀ w, 0 < (X w).m := fun w => by
    have e1 : (X w).m = u / Y := by simp only [X, AndersonEdge.baseData]
    rw [e1]
    positivity
  have hd'm : 0 < d'.m := by
    have e1 : d'.m = 1 / (γ * Y) := by simp only [d', Anderson2D.Stage.baseData]
    rw [e1]
    positivity
  have hX'm : ∀ w, 0 < (X' w).m := fun w => by
    have e1 : (X' w).m = 1 / (γ * Y) := by simp only [X', Anderson2D.Stage.baseData]
    rw [e1]
    positivity
  have hdy : d.y = d'.y := (listStep_free hdβ hdG hdν hdm hd'm).1
  -- the field cap
  have hcap : ∀ x, ‖ν x‖ + 1 / (ν x).im ≤ V := fun x => by
    refine (listStep_field hH hb0 hbi hW1 hC₁ hroot (fun x => ?_) x).trans hW
    have h1 : 1 / 2 ≤ (ν x / (Y : ℂ)).im := by
      have e1 : d.ν x = ν x / (Y : ℂ) := by simp only [d, AndersonEdge.baseData]
      have h2 := (hy x).1
      rwa [RespData.y, e1] at h2
    rw [Complex.div_ofReal_im, le_div_iff₀ hY0] at h1
    refine le_trans ?_ h1
    calc 1 / (2 * C₁) = 1 / 2 * (1 / C₁) := by field_simp
      _ ≤ 1 / 2 * Y := by linarith
  -- powers of `V`
  have hVi : V ^ (-1 : ℝ) ≤ 1 / (2001 * C₁) := by
    rw [Real.rpow_neg_one, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hVC
  have hV19 : V ^ (-19 : ℝ) = V ^ (-1 : ℝ) * V ^ (-18 : ℝ) := by
    rw [← Real.rpow_add hV0]
    norm_num
  have hV18 : 0 < V ^ (-18 : ℝ) := Real.rpow_pos_of_pos hV0 _
  have hρV : ρ = V ^ (-aρ) := by simp only [ρ, hV]
  have hρ0 : 0 < ρ := by rw [hρV]; exact Real.rpow_pos_of_pos hV0 _
  have hC2 : 1 / (2001 * C₁) ≤ 1 / (1000 * C₁) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hρ : ρ ≤ 1 / (1000 * C₁) * V ^ (-18 : ℝ) := by
    rw [hρV]
    refine (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith : -aρ ≤ -19)).trans ?_
    rw [hV19]
    exact mul_le_mul_of_nonneg_right (hVi.trans hC2) hV18.le
  have hAg0 : 0 ≤ Ag := by rw [hAg]; linarith
  have hAg5 : 19 + aρ ≤ Ag * (5 / 12) := by rw [hAg]; linarith
  have hAg5' : 3 + 17 * (A + 2) ≤ Ag * (5 / 12) := by rw [hAg]; linarith
  have hAg6 : 6 + 34 * (A + 2) ≤ Ag * (1 / 6) := by rw [hAg]; linarith
  have hδ0 : 0 < s' - s := sub_pos.2 hs
  have hδV : s' - s ≤ V ^ (-(19 + aρ)) :=
    hδ.trans (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith))
  have hδ1 : s' - s ≤ 1 := hδV.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith))
  obtain ⟨hv0, hvδ⟩ := listStep_vle hγ hb1 hs
  have hsq : Real.sqrt v * v ^ (-(1 / 12) : ℝ) ≤ V ^ (-(Ag * (5 / 12))) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hv0]
    calc _ ≤ (s' - s) ^ (1 / 2 + -(1 / 12) : ℝ) := Real.rpow_le_rpow hv0.le hvδ (by norm_num)
      _ ≤ (V ^ (-Ag)) ^ (1 / 2 + -(1 / 12) : ℝ) := Real.rpow_le_rpow hδ0.le hδ (by norm_num)
      _ = V ^ (-(Ag * (5 / 12))) := by
          rw [← Real.rpow_mul hV0.le]
          congr 1
          ring
  have hball : Real.sqrt v * v ^ (-(1 / 12) : ℝ) + (s' - s) <
      1 / (1000 * C₁) * V ^ (-18 : ℝ) * ρ := by
    have h1 : Real.sqrt v * v ^ (-(1 / 12) : ℝ) ≤ V ^ (-(19 + aρ)) :=
      hsq.trans (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith))
    have h2 : V ^ (-(19 + aρ)) = V ^ (-1 : ℝ) * (V ^ (-18 : ℝ) * ρ) := by
      rw [hρV, ← Real.rpow_add hV0, ← Real.rpow_add hV0]
      congr 1
      ring
    have h3 : 0 < V ^ (-18 : ℝ) * ρ := mul_pos hV18 hρ0
    have h4 : 2 * V ^ (-1 : ℝ) < 1 / (1000 * C₁) := by
      refine (mul_le_mul_of_nonneg_left hVi zero_le_two).trans_lt ?_
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h5 := mul_lt_mul_of_pos_right h4 h3
    rw [h2] at h1 hδV
    linarith
  have hkV : (kk : ℝ) ≤ V := hku.trans huV
  have hS' : ∀ x j, |q.1 x j| ≤ V := fun x j =>
    listStep_srcEntry (B := u ^ 2) ((pow_le_pow_right₀ hu1 (by norm_num : 2 ≤ 64)).trans hV64)
      hV1 hS x j
  have hunit' : IsUnit (1 - analyticQ d'.G d'.β).det := by rwa [← hdG, ← hdβ]
  have hop' : OpNormLe (1 - analyticQ d'.G d'.β)⁻¹ C₁ := by rwa [← hdG, ← hdβ]
  obtain ⟨n1, n2, n3, n4, n5⟩ := hnode l H0 E γ Y V ρ Z s s' ν kk q hH hγ hY0 hYV hV.ge hbV hb1
    hroot hunit' hop' hcap hρ0 hρ hs hδ1 hball hk hkV hS' (listStep_proj hP)
  -- the sizes of the error terms
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 ^ 29 * ((Cd + 16) * V ^ (A + 2)) ^ 17 := ⟨_, rfl⟩
  rw [← hK] at n1 n2 n3 n4 n5
  have hKval : K = 2 ^ 29 * (Cd + 16) ^ 17 * V ^ ((A + 2) * 17) := by
    have h2 : (V ^ (A + 2)) ^ 17 = V ^ ((A + 2) * 17) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hV0.le]
      norm_num
    rw [hK, mul_pow, h2, mul_assoc]
  have hK1 : 1 ≤ K := by
    rw [hKval]
    have h1 : (1 : ℝ) ≤ (Cd + 16) ^ 17 := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ V ^ ((A + 2) * 17) :=
      Real.one_le_rpow hV1 (mul_nonneg (by linarith) (by norm_num))
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) h1) h2
  have hK0 : 0 ≤ K := by linarith
  have hchange : (kk : ℝ) * K * (Real.sqrt v * v ^ (-(1 / 12) : ℝ) + (s' - s)) ≤ V⁻¹ := by
    have h1 : Real.sqrt v * v ^ (-(1 / 12) : ℝ) + (s' - s) ≤ 2 * V ^ (-(Ag * (5 / 12))) := by
      have h2 : s' - s ≤ V ^ (-(Ag * (5 / 12))) := by
        refine hδ.trans (Real.rpow_le_rpow_of_exponent_le hV1 ?_)
        linarith
      linarith
    have h3 : 2 * (2 ^ 29 * (Cd + 16) ^ 17) ≤ D := by
      have h4 : (Cd + 16) ^ 17 ≤ (Cd + 16) ^ 34 :=
        pow_le_pow_right₀ (by linarith only [hCd]) (by norm_num)
      rw [hD, ← mul_assoc]
      exact mul_le_mul (by norm_num) h4 (pow_nonneg (by linarith only [hCd]) _) (by norm_num)
    have h6 : V * (V * V ^ ((A + 2) * 17)) * V ^ (-(Ag * (5 / 12))) ≤ V⁻¹ := by
      have h7 : V * (V * V ^ ((A + 2) * 17)) * V ^ (-(Ag * (5 / 12))) =
          V ^ (1 + (1 + (A + 2) * 17) + -(Ag * (5 / 12))) := by
        rw [Real.rpow_add hV0, Real.rpow_add hV0, Real.rpow_add hV0, Real.rpow_one]
      rw [h7, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    have h8 : 0 ≤ V ^ ((A + 2) * 17) := (Real.rpow_pos_of_pos hV0 _).le
    have h9 : 0 ≤ V ^ (-(Ag * (5 / 12))) := (Real.rpow_pos_of_pos hV0 _).le
    calc (kk : ℝ) * K * (Real.sqrt v * v ^ (-(1 / 12) : ℝ) + (s' - s))
        ≤ V * K * (2 * V ^ (-(Ag * (5 / 12)))) := by gcongr
      _ = V * ((2 * (2 ^ 29 * (Cd + 16) ^ 17)) * V ^ ((A + 2) * 17)) *
          V ^ (-(Ag * (5 / 12))) := by rw [hKval]; ring
      _ ≤ V * (V * V ^ ((A + 2) * 17)) * V ^ (-(Ag * (5 / 12))) := by
          gcongr
          exact h3.trans hVD
      _ ≤ V⁻¹ := h6
  have hkey : 640000 * K ^ 2 * V ^ 4 * (s' - s) ^ (1 / 6 : ℝ) ≤ V⁻¹ := by
    have h1 : (s' - s) ^ (1 / 6 : ℝ) ≤ V ^ (-(Ag * (1 / 6))) := by
      calc _ ≤ (V ^ (-Ag)) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow hδ0.le hδ (by norm_num)
        _ = V ^ (-(Ag * (1 / 6))) := by rw [← Real.rpow_mul hV0.le, neg_mul]
    have h2 : 640000 * K ^ 2 = D * V ^ ((A + 2) * 34) := by
      have h3 : (V ^ ((A + 2) * 17)) ^ 2 = V ^ ((A + 2) * 34) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hV0.le]
        congr 1
        push_cast
        ring
      rw [hKval, hD, mul_pow, h3]
      ring
    have h4 : V * V ^ ((A + 2) * 34) * V ^ 4 * V ^ (-(Ag * (1 / 6))) ≤ V⁻¹ := by
      have h5 : V * V ^ ((A + 2) * 34) * V ^ 4 * V ^ (-(Ag * (1 / 6))) =
          V ^ (1 + (A + 2) * 34 + 4 + -(Ag * (1 / 6))) := by
        have h6 : V ^ (4 : ℝ) = V ^ 4 := by
          rw [← Real.rpow_natCast]
          norm_num
        rw [Real.rpow_add hV0, Real.rpow_add hV0, Real.rpow_add hV0, Real.rpow_one, h6]
      rw [h5, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    have h7 : 0 ≤ V ^ ((A + 2) * 34) := (Real.rpow_pos_of_pos hV0 _).le
    rw [h2]
    calc D * V ^ ((A + 2) * 34) * V ^ 4 * (s' - s) ^ (1 / 6 : ℝ)
        ≤ V * V ^ ((A + 2) * 34) * V ^ 4 * V ^ (-(Ag * (1 / 6))) := by gcongr
      _ ≤ V⁻¹ := h4
  have heV : e = (s' - s) * V⁻¹ := by simp only [e, hV, Real.rpow_neg_one]
  have hVr : ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) = V⁻¹ := by rw [← hV, Real.rpow_neg_one]
  -- every error term is below the key term
  have hkk1 : (1 : ℝ) ≤ kk := by exact_mod_cast hk
  have hkk0 : (0 : ℝ) ≤ kk := by positivity
  have hmain : ∀ c : ℝ, 0 ≤ c → c ≤ 32 * K ^ 2 * V ^ 2 →
      c * (20000 * V ^ 2 * ((s' - s) * (s' - s) ^ (1 / 6 : ℝ))) ≤ e := by
    intro c _ hc
    have h1 : 0 ≤ 20000 * V ^ 2 * ((s' - s) * (s' - s) ^ (1 / 6 : ℝ)) := by positivity
    refine (mul_le_mul_of_nonneg_right hc h1).trans ?_
    rw [heV]
    calc 32 * K ^ 2 * V ^ 2 * (20000 * V ^ 2 * ((s' - s) * (s' - s) ^ (1 / 6 : ℝ)))
        = (s' - s) * (640000 * K ^ 2 * V ^ 4 * (s' - s) ^ (1 / 6 : ℝ)) := by ring
      _ ≤ (s' - s) * V⁻¹ := mul_le_mul_of_nonneg_left hkey hδ0.le
  have hKK : K ≤ K ^ 2 := le_self_pow₀ hK1 two_ne_zero
  have hVV : 1 ≤ V ^ 2 := one_le_pow₀ hV1
  have hVle : V ≤ V ^ 2 := le_self_pow₀ hV1 two_ne_zero
  have hkk2 : (kk : ℝ) ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ hkk0 hkV 2
  have hc1 : (kk : ℝ) * K ≤ 32 * K ^ 2 * V ^ 2 := by
    have h1 : (kk : ℝ) * K ≤ V ^ 2 * K ^ 2 := mul_le_mul (hkV.trans hVle) hKK hK0 (by positivity)
    have h2 : 0 ≤ V ^ 2 * K ^ 2 := by positivity
    linarith only [h1, h2]
  have hc2 : (kk : ℝ) ^ 2 * (32 * K ^ 2) ≤ 32 * K ^ 2 * V ^ 2 := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hkk2 (by positivity)
  have hc3 : K ≤ 32 * K ^ 2 * V ^ 2 := by
    have h1 : K * 1 ≤ K ^ 2 * V ^ 2 := mul_le_mul hKK hVV zero_le_one (by positivity)
    have h2 : 0 ≤ V ^ 2 * K ^ 2 := by positivity
    linarith only [h1, h2]
  have hc4 : 32 * K ^ 2 ≤ 32 * K ^ 2 * V ^ 2 := le_mul_of_one_le_right (by positivity) hVV
  -- the identities between the project states and the library states
  have hF0 : listF d q.1 = kk * srcF d' q.1 := listStep_F_free hdβ hdG hdν hdm hd'm q.1 hk
  have hF1 : ∀ w, listF (X w) q.1 = kk * srcF (X' w) q.1 := fun w =>
    listStep_F_free (hXβ w) (hXG w) (hXν w) (hXm w) (hX'm w) q.1 hk
  have hH0 := listStep_H_free hdβ hdG hdν hdm hd'm q
  have hH1 : ∀ w, srcH (X w) q = srcH (X' w) q := fun w =>
    (listStep_H_free (hXβ w) (hXG w) (hXν w) (hXm w) (hX'm w) q).1
  have hBF := listStep_brF_free hdβ hdG hdν hdm hd'm q.1 hk
  have hDI : d.m * driftI d q.1 = kk * (driftI d' q.1 / (kk / d'.m)) := by
    rw [listStep_drift_free hdβ hdG hdν hdm hd'm q.1]
    have h1 : (kk : ℝ) ≠ 0 := by linarith
    have h2 := hd'm.ne'
    field_simp
  refine ⟨fun w hw => ⟨(n1 w hw).1, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hVr, hF1, hF0, ← mul_sub, abs_mul, abs_of_nonneg hkk0]
    refine (mul_le_mul_of_nonneg_left (n1 w hw).2.1 hkk0).trans ?_
    rw [← mul_assoc]
    exact hchange
  · rw [hVr, hH1, hH0.1]
    refine (n1 w hw).2.2.trans (le_trans ?_ hchange)
    refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hK0 hkk1) ?_
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hv0.le _)) hδ0.le
  · have e1 : (fun w => listF (X w) q.1 - listF d q.1) = fun w =>
        (kk : ℝ) * (srcF (X' w) q.1 - srcF d' q.1) := by
      funext w
      rw [hF1, hF0, mul_sub]
    have e2 : I (fun w => listF (X w) q.1 - listF d q.1) =
        kk * ∫ w, Cut.indicator (fun w => srcF (X' w) q.1 - srcF d' q.1) w ∂stdGauss (Site l) := by
      simp only [I]
      rw [e1, listStep_int_const]
    rw [e2, hDI, mul_left_comm, ← mul_sub, abs_mul, abs_of_nonneg hkk0]
    refine (mul_le_mul_of_nonneg_left n2 hkk0).trans (le_trans (le_of_eq ?_)
      (hmain _ (mul_nonneg hkk0 hK0) hc1))
    ring
  · have e1 : (fun w => (listF (X w) q.1 - listF d q.1) ^ 2) = fun w =>
        (kk : ℝ) ^ 2 * (srcF (X' w) q.1 - srcF d' q.1) ^ 2 := by
      funext w
      rw [hF1, hF0, ← mul_sub, mul_pow]
    have e2 : I (fun w => (listF (X w) q.1 - listF d q.1) ^ 2) = (kk : ℝ) ^ 2 *
        ∫ w, Cut.indicator (fun w => (srcF (X' w) q.1 - srcF d' q.1) ^ 2) w
          ∂stdGauss (Site l) := by
      simp only [I]
      rw [e1, listStep_int_const]
    rw [e2, hBF, mul_left_comm, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (kk : ℝ))]
    refine (mul_le_mul_of_nonneg_left n3 (sq_nonneg _)).trans (le_trans (le_of_eq ?_)
      (hmain _ (by positivity) hc2))
    ring
  · have e1 : (fun w => srcH (X w) q - srcH d q) = fun w => srcH (X' w) q - srcH d' q := by
      funext w
      rw [hH1, hH0.1]
    simp only [I]
    rw [e1, hH0.2.1]
    refine n4.trans (le_trans (le_of_eq ?_) (hmain _ hK0 hc3))
    ring
  · have e1 : (fun w => (srcH (X w) q - srcH d q) ^ 2) = fun w =>
        (srcH (X' w) q - srcH d' q) ^ 2 := by
      funext w
      rw [hH1, hH0.1]
    simp only [I]
    rw [e1, hH0.2.2]
    refine n5.trans (le_trans (le_of_eq ?_) (hmain _ (by positivity) hc4))
    ring

/-! ### The cuts are Borel -/

section Meas

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-- The functional calculus of a Hermitian matrix through its eigenvalues. -/
private theorem listStep_cfc_eq {B : Matrix (Fin kk) (Fin kk) ℝ} (hB : B.IsHermitian)
    (g : ℝ → ℝ) : cfc g B = (hB.eigenvectorUnitary : Matrix (Fin kk) (Fin kk) ℝ) *
      diagonal (fun i => g (hB.eigenvalues i)) *
        star (hB.eigenvectorUnitary : Matrix (Fin kk) (Fin kk) ℝ) := by
  rw [hB.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

/-- The spectral projection of a real matrix on `(-∞, 1)` is Borel. -/
private theorem listStep_meas_below {f : ℝ → ℝ} (h1 : ∀ t < (1 : ℝ), f t = 1)
    (h0 : ∀ t : ℝ, ¬ t < 1 → f t = 0) :
    Measurable fun B : Matrix (Fin kk) (Fin kk) ℝ => cfc f B := by
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin kk) (Fin kk) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin kk → Fin kk → ℝ))
  refine measurable_of_tendsto_metrizable (f := fun n B => lowProj (1 - 1 / ((n : ℝ) + 1)) B)
    (fun n => (srcOps_measurable 0 0 (1 - 1 / ((n : ℝ) + 1))).2.2) (tendsto_pi_nhds.2 fun B => ?_)
  unfold lowProj
  by_cases hB : B.IsHermitian
  · simp only [listStep_cfc_eq hB]
    have hc : Continuous fun D : Fin kk → ℝ =>
        (hB.eigenvectorUnitary : Matrix (Fin kk) (Fin kk) ℝ) * diagonal D *
          star (hB.eigenvectorUnitary : Matrix (Fin kk) (Fin kk) ℝ) :=
      (continuous_const.matrix_mul (continuous_id.matrix_diagonal)).matrix_mul continuous_const
    refine (hc.tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
    by_cases h : hB.eigenvalues i < 1
    · rw [h1 _ h]
      refine tendsto_const_nhds.congr' ?_
      have h2 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [h2.eventually (gt_mem_nhds (sub_pos.2 h))] with n hn
      exact (ite_eq_left (by linarith)).symm
    · rw [h0 _ h]
      refine tendsto_const_nhds.congr fun n => ?_
      have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact (ite_eq_right (by linarith [not_lt.1 h])).symm
  · have h2 : ∀ g : ℝ → ℝ, cfc g B = 0 := fun g => cfc_apply_of_not_predicate B hB
    simp only [h2]
    exact tendsto_const_nhds

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A product of measurable real matrices is measurable. -/
private theorem listStep_meas_mul {α β γ : Type*} [Fintype β] {A : Ω → Matrix α β ℝ}
    {B : Ω → Matrix β γ ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable fun ω => A ω * B ω := by
  refine Measurable.of_eval_matrix _ fun x z => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun a _ => (hA.eval_matrix).mul hB.eval_matrix

/-- The source quantities of a state with measurable data and a measurable source are
measurable. -/
private theorem listStep_meas_src {D : Ω → RespData l} (hm : Measurable fun ω => (D ω).m)
    (hβ : Measurable fun ω => (D ω).β) (hG : Measurable fun ω => (D ω).G)
    (hν : Measurable fun ω => (D ω).ν) {S : Ω → Matrix (Site l) (Fin kk) ℝ} (hS : Measurable S) :
    (Measurable fun ω => listF (D ω) (S ω)) ∧ (Measurable fun ω => listPhi (D ω) (S ω)) ∧
      Measurable fun ω => srcGram (D ω) (S ω) := by
  have hy : ∀ x, Measurable fun ω => (D ω).y x := fun x =>
    Complex.measurable_im.comp ((measurable_pi_apply x).comp hν)
  have hU : ∀ x j, Measurable fun ω => srcU (D ω) (S ω) x j := fun x j => by
    have e : (fun ω => srcU (D ω) (S ω) x j) = fun ω =>
        ((Real.sqrt ((D ω).β * (D ω).y x) : ℝ) : ℂ) *
          ∑ z, (D ω).G x z * ((S ω z j : ℝ) : ℂ) := by
      funext ω
      rw [srcU, Matrix.mul_assoc, diagonal_mul, Matrix.mul_apply]
      simp only [map_apply]
    rw [e]
    refine (Complex.measurable_ofReal.comp
      (Real.continuous_sqrt.measurable.comp (hβ.mul (hy x)))).mul ?_
    exact Finset.measurable_sum _ fun z _ =>
      (hG.eval_matrix).mul (Complex.measurable_ofReal.comp hS.eval_matrix)
  have hw : ∀ x, Measurable fun ω => jumpW (D ω) x := fun x => by
    simp only [jumpW]
    exact hβ.mul ((hy x).pow_const 2)
  have hmass : ∀ x, Measurable fun ω => (D ω).mass x := fun x => by
    simp only [RespData.mass, RespData.h]
    exact (hβ.div hm).mul ((hy x).pow_const 2)
  have hphi : ∀ x, Measurable fun ω => srcPhi (D ω) (S ω) x := fun x => by
    simp only [srcPhi]
    exact (Finset.measurable_sum _ fun j _ => (hU x j).norm.pow_const 2).div (hw x)
  refine ⟨?_, ?_, ?_⟩
  · simp only [listF, srcI]
    exact hm.mul (Finset.measurable_sum _ fun x _ => (hmass x).mul ((hphi x).pow_const 2))
  · refine Measurable.of_eval_matrix _ fun i j => ?_
    simp only [listPhi, of_apply]
    exact Finset.measurable_sum _ fun x _ => (hphi x).mul
      (Complex.measurable_re.comp ((continuous_star.measurable.comp (hU x i)).mul (hU x j)))
  · have hT : Measurable fun ω => (S ω)ᵀ :=
      Measurable.of_eval_matrix _ fun x z => hS.eval_matrix
    have hI : Measurable fun ω => (D ω).G.map Complex.im :=
      Measurable.of_eval_matrix _ fun x z => Complex.measurable_im.comp hG.eval_matrix
    exact listStep_meas_mul (listStep_meas_mul hT hI) hS

/-- The two cuts at a state with measurable data are measurable. -/
private theorem listStep_meas_del {D : Ω → RespData l} (hm : Measurable fun ω => (D ω).m)
    (hβ : Measurable fun ω => (D ω).β) (hG : Measurable fun ω => (D ω).G)
    (hν : Measurable fun ω => (D ω).ν) {S : Ω → Matrix (Site l) (Fin kk) ℝ} (hS : Measurable S)
    (δ : ℝ) {P : Ω → Matrix (Fin kk) (Fin kk) ℝ} (hP : Measurable P) :
    Measurable fun ω => listDel δ (D ω) (S ω) (P ω) := by
  have hP1 : Measurable fun ω =>
      srcDel (1 - δ) (1 + δ) (srcGram (D ω) (S ω * P ω)) (P ω) :=
    (srcOps_measurable (1 - δ) (1 + δ) 0).1.comp
      ((listStep_meas_src hm hβ hG hν (listStep_meas_mul hS hP)).2.2.prodMk hP)
  unfold listDel
  exact listStep_meas_mul hP1
    ((listStep_meas_below (fun _ ht => ite_eq_left ht) (fun _ ht => ite_eq_right ht)).comp
      (listStep_meas_src hm hβ hG hν (listStep_meas_mul hS hP1)).2.1)

end Meas

section Run

variable {l : ℕ} [NeZero l] {kk n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The state `i` of a stage, up to the incoming state of the next join, is the state of the run
of the stage at the node `k_j + i`. -/
private theorem listStep_edge_run (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {k : ℕ → ℕ}
    (hk : StrictMono k) (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (ω : GridSpace (Site l) n Ωs) (j i : ℕ) (hi : i ≤ k (j + 1) - k j) :
    edgeDs E u γ 𝔟 ρ m g ℰ k ω j i = stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j (k j + i) := by
  have h1 : k j ≤ k (j + 1) := (hk (Nat.lt_succ_self j)).le
  rw [edgeDs]
  split_ifs with h
  · rw [stageRunDataE_eq_data E u γ 𝔟 ρ m g ℰ k hk ω j (k j + i) (Nat.le_add_right _ _)
      (by omega)]
  · have e : k j + i = k (j + 1) := by omega
    rw [e, stageRunDataE_eq_pre]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The run of a stage depends on the join nodes only up to its own join. -/
private theorem listStep_run_nodes (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {k k' : ℕ → ℕ}
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (hkk : ∀ j' ≤ j, k' j' = k j') (i : ℕ) :
    stageRunDataE E u γ 𝔟 ρ m g ℰ k' ω j i = stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j i := by
  have hof : ∀ j' ≤ j, ∀ ν, stagePreOfE E u γ m g ℰ k' ω j' ν =
      stagePreOfE E u γ m g ℰ k ω j' ν := fun j' h ν => by
    simp only [stagePreOfE]
    rw [hkk j' h]
  have hpost : ∀ j' ≤ j, ∀ ν, stagePostE E u γ 𝔟 m g ℰ k' ω j' ν =
      stagePostE E u γ 𝔟 m g ℰ k ω j' ν := fun j' h ν => by
    unfold stagePostE
    rw [hof j' h ν]
  have hpre : ∀ j' ≤ j, stagePreRootE E u γ 𝔟 ρ m g ℰ k' ω j' =
      stagePreRootE E u γ 𝔟 ρ m g ℰ k ω j' := by
    intro j'
    induction j' with
    | zero =>
      intro h
      simp only [stagePreRootE]
      rw [hkk 0 h]
    | succ j' ih =>
      intro h
      have h' : j' ≤ j := by omega
      simp only [stagePreRootE]
      rw [hpost j' h', ih h', hkk j' h', hkk (j' + 1) h]
  simp only [stageRunDataE, stageRunE]
  rw [hpost j le_rfl, hpre j le_rfl, hkk j le_rfl]

/-- The rules of the cuts are Borel (§19.2 [inw:13.2], end): the projections of a stage are
measurable for the past at their node, for a source known at the stage start. -/
theorem listStep_measurable (E u γ 𝔟 ρ δ : ℝ) (m : ℂ) (g : GridNodes n) {k : ℕ → ℕ}
    (hk : StrictMono k) {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (hℰ : CorrAdapted k ℰ) (j : ℕ) {q : GridSpace (Site l) n Ωs → Src l kk}
    (hq : Measurable[gridPast (k j)] q) (i : ℕ) (hi : i ≤ k (j + 1) - k j) :
    (Measurable[gridPast (k j + i)] fun ω =>
        listRun δ (edgeDs E u γ 𝔟 ρ m g ℰ k ω j) (q ω).1 (q ω).2 i) ∧
      ∀ i' ≤ i, (Measurable[gridPast (k j + i)] fun ω =>
        listF (edgeDs E u γ 𝔟 ρ m g ℰ k ω j i)
          ((q ω).1 * listRun δ (edgeDs E u γ 𝔟 ρ m g ℰ k ω j) (q ω).1 (q ω).2 i')) ∧
      Measurable[gridPast (k j + i)] fun ω =>
        let P := listRun δ (edgeDs E u γ 𝔟 ρ m g ℰ k ω j) (q ω).1 (q ω).2 i'
        srcH (edgeDs E u γ 𝔟 ρ m g ℰ k ω j i) ((q ω).1 * P, P) := by
  -- join nodes that agree up to `j` and keep `k_(j+1)` as an ordinary node
  obtain ⟨k', hk'def⟩ : ∃ k' : ℕ → ℕ, k' = fun j' => if j' ≤ j then k j' else k j' + 1 :=
    ⟨_, rfl⟩
  have hkk : ∀ j' ≤ j, k' j' = k j' := fun j' h => by simp only [hk'def, ite_eq_left h]
  have hge : ∀ j', k j' ≤ k' j' := fun j' => by
    simp only [hk'def]
    split_ifs <;> omega
  have hk' : StrictMono k' := fun a b hab => by
    have h := hk hab
    simp only [hk'def]
    split_ifs <;> omega
  have hnext : k' (j + 1) = k (j + 1) + 1 := by
    simp only [hk'def, ite_eq_right (Nat.not_succ_le_self j)]
  have hjk : k j ≤ k (j + 1) := (hk (Nat.lt_succ_self j)).le
  have hΦ : ∀ j' i', Measurable[gridPast (k' j')] fun ω : GridSpace (Site l) n Ωs =>
      (oneCell ℰ).Φ j' ω i' := fun j' _ =>
    (hℰ.2 j').mono (gridPast_mono (hge j')) le_rfl
  have hV : ∀ j' i', Measurable[gridPast (k' j')] fun ω : GridSpace (Site l) n Ωs =>
      (oneCell ℰ).V j' ω i' := fun _ _ => measurable_const
  have hstate : ∀ i'' ≤ i, ∀ ω, edgeDs E u γ 𝔟 ρ m g ℰ k ω j i'' =
      stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j (k j + i'') := fun i'' h ω =>
    listStep_edge_run E u γ 𝔟 ρ m g hk ℰ ω j i'' (h.trans hi)
  have hdata : ∀ i'' ≤ i, ∀ ω, edgeDs E u γ 𝔟 ρ m g ℰ k ω j i'' =
      stageData E u γ 𝔟 ρ m g (oneCell ℰ) k' ω (k j + i'') := fun i'' h ω => by
    have h2 : i'' ≤ k (j + 1) - k j := h.trans hi
    rw [hstate i'' h ω, ← listStep_run_nodes E u γ 𝔟 ρ m g ℰ ω j hkk,
      stageRunDataE_eq_data E u γ 𝔟 ρ m g ℰ k' hk' ω j (k j + i'')
        (by rw [hkk j le_rfl]; exact Nat.le_add_right _ _) (by rw [hnext]; omega),
      stageDataE_oneCell E u γ 𝔟 ρ m g ℰ k' hℰ.1]
  -- measurability for the past at the node `k_j + i`
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k j + i)
  have hmG : ∀ i'' ≤ i, (Measurable fun ω => (edgeDs E u γ 𝔟 ρ m g ℰ k ω j i'').G) ∧
      Measurable fun ω => (edgeDs E u γ 𝔟 ρ m g ℰ k ω j i'').ν := fun i'' h => by
    have h1 := stageData_measurable E u γ 𝔟 ρ m g (oneCell ℰ) k' hk'.monotone hΦ hV (k j + i'')
    have hle : gridPast (ι := Site l) (n := n) (Ωs := Ωs) (k j + i'') ≤ gridPast (k j + i) :=
      gridPast_mono (by omega)
    have eG : (fun ω => (edgeDs E u γ 𝔟 ρ m g ℰ k ω j i'').G) = fun ω =>
        (stageData E u γ 𝔟 ρ m g (oneCell ℰ) k' ω (k j + i'')).G := by
      funext ω
      rw [hdata i'' h ω]
    have eν : (fun ω => (edgeDs E u γ 𝔟 ρ m g ℰ k ω j i'').ν) = fun ω =>
        (stageData E u γ 𝔟 ρ m g (oneCell ℰ) k' ω (k j + i'')).ν := by
      funext ω
      rw [hdata i'' h ω]
    exact ⟨eG ▸ h1.2.1.mono hle le_rfl, eν ▸ h1.2.2.mono hle le_rfl⟩
  have hmm : ∀ i'' ≤ i, Measurable fun ω => (edgeDs E u γ 𝔟 ρ m g ℰ k ω j i'').m := fun i'' h => by
    have e : (fun ω => (edgeDs E u γ 𝔟 ρ m g ℰ k ω j i'').m) = fun _ => u / m.im := by
      funext ω
      rw [hstate i'' h ω]
      simp only [stageRunDataE, baseData]
    rw [e]
    exact measurable_const
  have hmβ : ∀ i'' ≤ i, Measurable fun ω => (edgeDs E u γ 𝔟 ρ m g ℰ k ω j i'').β := fun i'' h => by
    have e : (fun ω => (edgeDs E u γ 𝔟 ρ m g ℰ k ω j i'').β) = fun _ =>
        m.im ^ 2 * remVar γ (gridTime g (k j + i'')) := by
      funext ω
      rw [hstate i'' h ω]
      simp only [stageRunDataE, baseData]
    rw [e]
    exact measurable_const
  have hqm : Measurable q := hq.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl
  have hS : Measurable fun ω => (q ω).1 := measurable_fst.comp hqm
  have hP : Measurable fun ω => (q ω).2 := measurable_snd.comp hqm
  have hrun : ∀ i' ≤ i, Measurable fun ω =>
      listRun δ (edgeDs E u γ 𝔟 ρ m g ℰ k ω j) (q ω).1 (q ω).2 i' := by
    intro i'
    induction i' with
    | zero =>
      intro h
      simp only [listRun]
      exact listStep_meas_del (hmm 0 h) (hmβ 0 h) (hmG 0 h).1 (hmG 0 h).2 hS δ hP
    | succ i' ih =>
      intro h
      simp only [listRun]
      exact listStep_meas_del (hmm _ h) (hmβ _ h) (hmG _ h).1 (hmG _ h).2 hS δ
        (ih (by omega))
  refine ⟨hrun i le_rfl, fun i' hi' => ⟨?_, ?_⟩⟩
  · exact (listStep_meas_src (hmm i le_rfl) (hmβ i le_rfl) (hmG i le_rfl).1 (hmG i le_rfl).2
      (listStep_meas_mul hS (hrun i' hi'))).1
  · have h1 := (listStep_meas_src (hmm i le_rfl) (hmβ i le_rfl) (hmG i le_rfl).1
      (hmG i le_rfl).2 (listStep_meas_mul hS (hrun i' hi'))).2.2
    simp only [srcH]
    refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
    exact (h1.eval_matrix.sub (hrun i' hi').eval_matrix).pow_const 2

end Run

end AndersonEdge
