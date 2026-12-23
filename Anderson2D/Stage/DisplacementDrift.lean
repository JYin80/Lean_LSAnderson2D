module

public import Anderson2D.Stage.RowCoeff
public import Anderson2D.Warm.Displace
public import Anderson2D.Stage.BaseExpand
public import Anderson2D.Stage.BaseLocal
public import Anderson2D.Stage.RowTestsE
public import Anderson2D.Stage.DisplacementStep

/-!
# The drift, the noise and the grid step of the displacement moments

(14.10) [wa:displacement] of §14.4 of Proposition 8 [wa:prop] along a base branch, for a frozen
length factor `R`, and the expansion of the moments over one grid step.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm

noncomputable section

namespace Anderson2D.Stage

/-! ### Rules for the noise coefficient and the generator -/

section Calculus

variable {l : ℕ} [NeZero l]

open Filter Topology ComplexConjugate

/-- A `C²` function of the state is `C²` in `Z` at fixed `s`. -/
private theorem dd_sZ {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- A `C²` function of the state is differentiable in `s` at fixed `Z`. -/
private theorem dd_sS {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : DifferentiableAt ℝ (fun s => F (p.1, s)) p.2 :=
  (hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)

/-- The derivative in `s` of a smooth function of the state. -/
private theorem dd_hasDeriv_s {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) :
    HasDerivAt (fun s => F (p.1, s)) (deriv (fun s => F (p.1, s)) p.2) p.2 :=
  (dd_sS hF).hasDerivAt

/-- The noise and generator of a constant vanish. -/
private theorem dd_const_rule (γ : ℝ) (c : ℂ) (p : (Site l → ℝ) × ℝ) :
    (∀ j, noiseCoef γ (fun _ => c) p j = 0) ∧ gen γ (fun _ => c) p = 0 := by
  refine ⟨fun j => by simp [noiseCoef], ?_⟩
  simp [gen, iteratedFDeriv_const_of_ne two_ne_zero]

/-- The noise and the generator are additive. -/
private theorem dd_add_rule (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) :
    (∀ j, noiseCoef γ (fun p' => F p' + G p') p j = noiseCoef γ F p j + noiseCoef γ G p j) ∧
    gen γ (fun p' => F p' + G p') p = gen γ F p + gen γ G p := by
  refine ⟨fun j => ?_, ?_⟩
  · simp only [noiseCoef]
    rw [fderiv_fun_add ((dd_sZ hF).differentiableAt (by norm_num))
      ((dd_sZ hG).differentiableAt (by norm_num))]
    simp [mul_add]
  · simp only [gen]
    rw [deriv_fun_add (dd_sS hF) (dd_sS hG),
      show (fun Z => F (Z, p.2) + G (Z, p.2)) = (fun Z => F (Z, p.2)) + (fun Z => G (Z, p.2))
        from rfl, iteratedFDeriv_add_apply (dd_sZ hF) (dd_sZ hG)]
    simp only [add_apply, Finset.sum_add_distrib]
    ring

/-- The sum rule for the noise coefficient and the generator. -/
private theorem dd_sum_rule {γ : ℝ} {ι : Type*} (s : Finset ι)
    {F : ι → (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ} (hF : ∀ i, ContDiffAt ℝ 2 (F i) p) :
    (∀ j, noiseCoef γ (fun p' => ∑ i ∈ s, F i p') p j = ∑ i ∈ s, noiseCoef γ (F i) p j) ∧
    gen γ (fun p' => ∑ i ∈ s, F i p') p = ∑ i ∈ s, gen γ (F i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using dd_const_rule γ 0 p
  | insert i s hi ih =>
    have h := dd_add_rule γ (hF i) (ContDiffAt.sum (s := s) fun k _ => hF k)
    simp only [Finset.sum_insert hi]
    refine ⟨fun j => ?_, ?_⟩
    · rw [h.1 j, ih.1 j]
    · rw [h.2, ih.2]

/-- The rule for a constant multiple. -/
private theorem dd_smul_rule {γ : ℝ} (hγ : 0 < γ) (c : ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    (∀ j, noiseCoef γ (fun p' => c * F p') p j = c * noiseCoef γ F p j) ∧
    gen γ (fun p' => c * F p') p = c * gen γ F p := by
  have h := gen_prod_rule hγ (contDiffAt_const (c := c)) hF
  have h0 := dd_const_rule γ c p
  refine ⟨fun j => ?_, ?_⟩
  · rw [h.1 j, h0.1 j]
    ring
  · rw [h.2, h0.2]
    simp [h0.1]

/-- The noise coefficient and the generator commute with complex conjugation. -/
private theorem dd_conj_rule (γ : ℝ) {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) :
    (∀ j, noiseCoef γ (fun p' => conj (F p')) p j = conj (noiseCoef γ F p j)) ∧
    gen γ (fun p' => conj (F p')) p = conj (gen γ F p) := by
  set L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap with hL
  have hLa : ∀ w, L w = conj w := fun _ => rfl
  have hZ := dd_sZ hF
  have h1 : fderiv ℝ (fun Z => conj (F (Z, p.2))) p.1 =
      L.comp (fderiv ℝ (fun Z => F (Z, p.2)) p.1) :=
    (L.hasFDerivAt.comp p.1 (hZ.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have h2 : iteratedFDeriv ℝ 2 (fun Z => conj (F (Z, p.2))) p.1 =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1) :=
    L.iteratedFDeriv_comp_left hZ le_rfl
  have hs : HasDerivAt (fun s => conj (F (p.1, s)))
      (conj (deriv (fun s => F (p.1, s)) p.2)) p.2 :=
    L.hasFDerivAt.comp_hasDerivAt p.2 (dd_hasDeriv_s hF)
  refine ⟨fun j => ?_, ?_⟩
  · simp only [noiseCoef, h1, ContinuousLinearMap.comp_apply, hLa, map_mul, Complex.conj_ofReal]
  · simp only [gen, hs.deriv, h2, ContinuousLinearMap.compContinuousMultilinearMap_coe,
      Function.comp_apply, hLa, map_add, map_mul, map_sum, Complex.conj_ofReal]

end Calculus

/-! ### The state of a base branch -/

section Root

variable {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal is Hermitian. -/
private theorem dd_herm (hH : RealSym H0) (Z : Site l → ℝ) : (respHam' H0 Z).IsHermitian :=
  hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal has real entries. -/
private theorem dd_real (hH : RealSym H0) (Z : Site l → ℝ) :
    ∀ x z, (respHam' H0 Z x z).im = 0 := by
  intro x z
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [hH.2 x z, h2, add_zero]

omit [NeZero l] in
/-- The scaled pencil: `fieldPencil (YH) (YE) (Y²β) (ν/Y) = Y·fieldPencil H E β ν`. -/
private theorem dd_pencil (Y E β : ℝ) (hY : Y ≠ 0) (R : Matrix (Site l) (Site l) ℂ)
    (ν : Site l → ℂ) :
    fieldPencil ((Y : ℂ) • R) (Y * E) (Y ^ 2 * β) (fun x => ν x / (Y : ℂ)) =
      (Y : ℂ) • fieldPencil R E β ν := by
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  ext x z
  by_cases h : x = z
  · subst h
    simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, diagonal_apply_eq,
      smul_eq_mul]
    push_cast
    field_simp
  · simp [fieldPencil, h]

/-- At a state of a base branch, the scaled data are those of a positive root of
`Y(H₀ + diag Z)` at `YE`. -/
private theorem dd_root {E γ Y : ℝ} (hRS : RealSym H0) (hY : 0 < Y)
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {p' : (Site l → ℝ) × ℝ}
    (hroot : IsPositiveRoot (respHam' H0 p'.1) E (remVar γ p'.2) (ν p')) :
    ((Y : ℂ) • respHam' H0 p'.1).IsHermitian ∧ (∀ x z, (((Y : ℂ) • respHam' H0 p'.1) x z).im = 0) ∧
      IsPositiveRoot ((Y : ℂ) • respHam' H0 p'.1) (Y * E) (baseBranch H0 E γ Y ν p').β
        (baseBranch H0 E γ Y ν p').ν ∧
      (baseBranch H0 E γ Y ν p').G = (fieldPencil ((Y : ℂ) • respHam' H0 p'.1) (Y * E)
        (baseBranch H0 E γ Y ν p').β (baseBranch H0 E γ Y ν p').ν)⁻¹ := by
  obtain ⟨hdet, hdiag, him⟩ := hroot
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hP : fieldPencil ((Y : ℂ) • respHam' H0 p'.1) (Y * E) (baseBranch H0 E γ Y ν p').β
      (baseBranch H0 E γ Y ν p').ν =
        (Y : ℂ) • fieldPencil (respHam' H0 p'.1) E (remVar γ p'.2) (ν p') :=
    dd_pencil Y E _ hY.ne' _ _
  have hinv : (fieldPencil ((Y : ℂ) • respHam' H0 p'.1) (Y * E) (baseBranch H0 E γ Y ν p').β
      (baseBranch H0 E γ Y ν p').ν)⁻¹ = (baseBranch H0 E γ Y ν p').G := by
    rw [hP]
    apply Matrix.inv_eq_right_inv
    change _ * (((Y⁻¹ : ℝ) : ℂ) • _) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_nonsing_inv _ hdet]
    push_cast
    rw [mul_inv_cancel₀ hY', one_smul]
  refine ⟨(dd_herm hRS _).smul (Complex.conj_ofReal Y), fun x z => ?_,
    ⟨?_, fun x => ?_, fun x => ?_⟩, hinv.symm⟩
  · simp [Complex.mul_im, dd_real hRS p'.1 x z]
  · rw [hP, det_smul]
    exact (IsUnit.pow _ (Ne.isUnit hY')).mul hdet
  · rw [hinv]
    change ν p' x / (Y : ℂ) = (((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam' H0 p'.1) E (remVar γ p'.2)
      (ν p'))⁻¹) x x
    rw [Matrix.smul_apply, ← hdiag x, smul_eq_mul]
    push_cast
    field_simp
  · change 0 < (ν p' x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (him x) hY

end Root

section Torus

variable {L : ℕ} [NeZero L]

private theorem dd_min_sub (u w : ZMod L) : min (u - w).val (w - u).val ≤ u.val + w.val := by
  rcases le_total w.val u.val with h | h
  · rw [ZMod.val_sub h]
    exact (min_le_left _ _).trans (by omega)
  · rw [ZMod.val_sub h]
    exact (min_le_right _ _).trans (by omega)

private theorem dd_cyc_triangle (x y z : ZMod L) :
    cyclicDist x z ≤ cyclicDist x y + cyclicDist y z := by
  unfold cyclicDist
  have e1 : x - z = (x - y) + (y - z) := by ring
  have e2 : z - x = (y - x) + (z - y) := by ring
  have e3 : x - z = (x - y) - (z - y) := by ring
  have e4 : z - x = (z - y) - (x - y) := by ring
  have e5 : x - z = (y - z) - (y - x) := by ring
  have e6 : z - x = (y - x) - (y - z) := by ring
  rcases min_cases (x - y).val (y - x).val with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
  rcases min_cases (y - z).val (z - y).val with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2]
  · exact (min_le_left _ _).trans (e1 ▸ ZMod.val_add_le _ _)
  · have := dd_min_sub (x - y) (z - y)
    rwa [← e3, ← e4] at this
  · have := dd_min_sub (y - x) (y - z)
    rwa [← e6, ← e5, min_comm] at this
  · exact (min_le_right _ _).trans (e2 ▸ ZMod.val_add_le _ _)

private theorem dd_dist_triangle (x y z : Site L) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h1 := dd_cyc_triangle x.1 y.1 z.1
  have h2 := dd_cyc_triangle x.2 y.2 z.2
  simp only [torusDist]
  omega

omit [NeZero L] in
private theorem dd_dist_self (x : Site L) : torusDist x x = 0 := by
  simp [torusDist, cyclicDist]

/-- Submultiplicativity of the weights `(1 + r)^k`. -/
private theorem dd_weight_sub {ar : ℝ} (har : 0 < ar) (k : ℕ) (x y z : Site L) :
    (1 + (torusDist x z : ℝ) / ar) ^ k ≤
      (1 + (torusDist x y : ℝ) / ar) ^ k * (1 + (torusDist y z : ℝ) / ar) ^ k := by
  rw [← mul_pow]
  have h0 : 0 ≤ (torusDist x y : ℝ) / ar := by positivity
  have h1 : 0 ≤ (torusDist y z : ℝ) / ar := by positivity
  have ht : (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by
    exact_mod_cast dd_dist_triangle x y z
  have h2 : (torusDist x z : ℝ) / ar ≤ (torusDist x y : ℝ) / ar + (torusDist y z : ℝ) / ar := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right ht har.le
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [mul_nonneg h0 h1]

end Torus

section Ineq

variable {ι κ : Type*} [Fintype ι]

/-- Minkowski's inequality for the `ℓ²` norm of a finite sum of vectors. -/
private theorem dd_mink (s : Finset κ) (h : κ → ι → ℂ) :
    Real.sqrt (∑ j, ‖∑ z ∈ s, h z j‖ ^ 2) ≤ ∑ z ∈ s, Real.sqrt (∑ j, ‖h z j‖ ^ 2) := by
  classical
  have key : ∀ (a : ι → ℂ), ‖(WithLp.toLp 2 a : EuclideanSpace ℂ ι)‖ =
      Real.sqrt (∑ j, ‖a j‖ ^ 2) := fun a => by
    rw [EuclideanSpace.norm_eq]
  have hs : (WithLp.toLp 2 (fun j => ∑ z ∈ s, h z j) : EuclideanSpace ℂ ι) =
      ∑ z ∈ s, (WithLp.toLp 2 (h z) : EuclideanSpace ℂ ι) := by
    induction s using Finset.induction_on with
    | empty => simp; rfl
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [← ih, ← WithLp.toLp_add]
      rfl
  rw [← key, hs]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun z _ => key (h z)

/-- A vector whose pairings with real unit vectors are at most `M` has `ℓ²` norm at most
`√2 M`. -/
private theorem dd_dual (L : ι → ℂ) {M : ℝ} (_hM : 0 ≤ M)
    (h : ∀ θ : ι → ℝ, ∑ j, θ j ^ 2 = 1 → ‖∑ j, (θ j : ℂ) * L j‖ ≤ M) :
    ∑ j, ‖L j‖ ^ 2 ≤ 2 * M ^ 2 := by
  have part : ∀ R : ι → ℝ, (∀ θ : ι → ℝ, ∑ j, θ j ^ 2 = 1 → |∑ j, θ j * R j| ≤ M) →
      ∑ j, R j ^ 2 ≤ M ^ 2 := fun R hR => by
    set s := ∑ j, R j ^ 2 with hs
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ => sq_nonneg _
    rcases hs0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have hq := Real.sqrt_pos.2 h0
      have hθ : ∑ j, (R j / Real.sqrt s) ^ 2 = 1 := by
        simp only [div_pow]
        rw [← Finset.sum_div, Real.sq_sqrt hs0, ← hs]
        exact div_self h0.ne'
      have h1 := hR _ hθ
      have e : ∑ j, R j / Real.sqrt s * R j = Real.sqrt s := by
        have : ∑ j, R j / Real.sqrt s * R j = s / Real.sqrt s := by
          rw [hs, Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [this, Real.div_sqrt]
      rw [e, abs_of_pos hq] at h1
      have := pow_le_pow_left₀ hq.le h1 2
      rwa [Real.sq_sqrt hs0] at this
  have hre := part (fun j => (L j).re) fun θ hθ => by
    have h1 := h θ hθ
    have e : ∑ j, θ j * (L j).re = (∑ j, (θ j : ℂ) * L j).re := by
      simp [Complex.re_sum, Complex.mul_re]
    rw [e]
    exact (Complex.abs_re_le_norm _).trans h1
  have him := part (fun j => (L j).im) fun θ hθ => by
    have h1 := h θ hθ
    have e : ∑ j, θ j * (L j).im = (∑ j, (θ j : ℂ) * L j).im := by
      simp [Complex.im_sum, Complex.mul_im]
    rw [e]
    exact (Complex.abs_im_le_norm _).trans h1
  have e : ∀ j, ‖L j‖ ^ 2 = (L j).re ^ 2 + (L j).im ^ 2 := fun j => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  simp only [e, Finset.sum_add_distrib]
  linarith


/-- Minkowski's inequality for two vectors. -/
private theorem dd_mink2 {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    Real.sqrt (∑ j, ‖a j + b j‖ ^ 2) ≤
      Real.sqrt (∑ j, ‖a j‖ ^ 2) + Real.sqrt (∑ j, ‖b j‖ ^ 2) := by
  have h := dd_mink (Finset.univ : Finset (Fin 2)) (fun i j => if i = 0 then a j else b j)
  simpa [Fin.sum_univ_two] using h

end Ineq

section Bounds

variable {l : ℕ} [NeZero l] (d : RespData l)

open ComplexConjugate

/-- `ξ(j) = Z(j) − u(j)`. -/
private theorem dd_xi (d : RespData l) (hdet : IsUnit (1 - d.Qd).det) (j : Site l) :
    d.ξ j = d.Zdir j - d.u j := by
  have hSQ : d.S * (1 - d.Qd) = 1 := nonsing_inv_mul _ hdet
  have hZ : d.Zdir j = (1 - d.Qd) *ᵥ d.Zdir j + d.Qd *ᵥ d.Zdir j := by
    rw [sub_mulVec, one_mulVec, sub_add_cancel]
  simp only [RespData.ξ, RespData.u]
  conv_lhs => rw [hZ]
  rw [mulVec_add, mulVec_mulVec, hSQ, one_mulVec, mulVec_mulVec, sub_neg_eq_add]

private theorem dd_P_eq (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a) (x z : Site l) :
    d.P x z = ‖d.C x z‖ ^ 2 / (d.m * d.mass x) := by
  have h1 := (hmass x).ne'
  have h2 := (hmass z).ne'
  simp only [RespData.P, RespData.D]
  field_simp

private theorem dd_P_nonneg (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a) (x z : Site l) :
    0 ≤ d.P x z := by
  rw [dd_P_eq d hm hmass]
  have := hmass x
  positivity

private theorem dd_P_row (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    (hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a) (x : Site l) :
    ∑ z, d.P x z = 1 := by
  simp only [dd_P_eq d hm hmass, ← Finset.sum_div, hrow x]
  exact div_self (mul_pos hm (hmass x)).ne'

private theorem dd_C_sq (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a) (x z : Site l) :
    ‖d.C x z‖ ^ 2 = d.m * d.mass x * d.P x z := by
  rw [dd_P_eq d hm hmass]
  have := mul_pos hm (hmass x)
  have := (hmass x).ne'
  field_simp

private theorem dd_N0_sq (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a) (j x z : Site l) :
    ‖d.N0 j x z‖ ^ 2 = d.m * d.mass x * (d.P x j * d.P j z) := by
  have e : d.N0 j x z = -(d.C x j * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) * d.C j z) := by
    rw [RespData.N0, Matrix.neg_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
    rw [Finset.sum_eq_single j]
    · simp [RespData.Zdir]
    · intro b _ hb
      simp [RespData.Zdir, hb]
    · simp
  have hj := mul_pos hm (hmass j)
  have hj' := (hmass j).ne'
  rw [e, norm_neg, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, div_pow, Real.sq_sqrt hj.le, dd_C_sq d hm hmass, dd_C_sq d hm hmass]
  field_simp

/-- The pairing of the noise directions `ξ(j)` with a vector `φ`. -/
private theorem dd_xi_pair {C₀ : ℝ} (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    (hξ : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 →
      ∑ x, d.mass x * ‖∑ j, (θ j : ℂ) * d.ξ j x‖ ^ 2 ≤ C₀ ^ 2 / d.m)
    (φ : Site l → ℂ) :
    ∑ j, ‖∑ a, φ a * d.ξ j a‖ ^ 2 ≤ 2 * (C₀ ^ 2 / d.m * ∑ a, ‖φ a‖ ^ 2 / d.mass a) := by
  have hA : 0 ≤ ∑ a, ‖φ a‖ ^ 2 / d.mass a :=
    Finset.sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (hmass a).le
  have hB : 0 ≤ C₀ ^ 2 / d.m := div_nonneg (sq_nonneg _) hm.le
  have h := dd_dual (fun j => ∑ a, φ a * d.ξ j a)
    (M := Real.sqrt (C₀ ^ 2 / d.m * ∑ a, ‖φ a‖ ^ 2 / d.mass a)) (Real.sqrt_nonneg _)
    fun θ hθ => by
      have e : ∑ j, (θ j : ℂ) * ∑ a, φ a * d.ξ j a =
          ∑ a, φ a * ∑ j, (θ j : ℂ) * d.ξ j a := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
      rw [e]
      set X : Site l → ℂ := fun a => ∑ j, (θ j : ℂ) * d.ξ j a
      have h1 : ‖∑ a, φ a * X a‖ ≤ ∑ a, (‖φ a‖ / Real.sqrt (d.mass a)) *
          (Real.sqrt (d.mass a) * ‖X a‖) := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
        have := Real.sqrt_pos.2 (hmass a)
        rw [norm_mul]
        field_simp
      have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun a => ‖φ a‖ / Real.sqrt (d.mass a))
        (fun a => Real.sqrt (d.mass a) * ‖X a‖)
      have e1 : ∑ a, (‖φ a‖ / Real.sqrt (d.mass a)) ^ 2 = ∑ a, ‖φ a‖ ^ 2 / d.mass a :=
        Finset.sum_congr rfl fun a _ => by rw [div_pow, Real.sq_sqrt (hmass a).le]
      have e2 : ∑ a, (Real.sqrt (d.mass a) * ‖X a‖) ^ 2 = ∑ a, d.mass a * ‖X a‖ ^ 2 :=
        Finset.sum_congr rfl fun a _ => by rw [mul_pow, Real.sq_sqrt (hmass a).le]
      rw [e1, e2] at h2
      refine h1.trans (h2.trans ?_)
      calc Real.sqrt (∑ a, ‖φ a‖ ^ 2 / d.mass a) * Real.sqrt (∑ a, d.mass a * ‖X a‖ ^ 2) ≤
          Real.sqrt (∑ a, ‖φ a‖ ^ 2 / d.mass a) * Real.sqrt (C₀ ^ 2 / d.m) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hξ θ hθ)) (Real.sqrt_nonneg _)
        _ = _ := by rw [Real.sqrt_mul hB, mul_comm]
  rwa [Real.sq_sqrt (mul_nonneg hB hA)] at h

private theorem dd_Nxi_split (hdet : IsUnit (1 - d.Qd).det) (j a b : Site l) :
    d.Nxi j a b = d.N0 j a b + d.N1 j a b := by
  have e : d.Nxi j = d.N0 j + d.N1 j := by
    simp only [RespData.Nxi, RespData.N0, RespData.N1, dd_xi d hdet j]
    have hdg : diagonal (d.Zdir j - d.u j) = diagonal (d.Zdir j) - diagonal (d.u j) :=
      (diagonal_sub _ _).symm
    rw [hdg, Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [e, Matrix.add_apply]

private theorem dd_mdm (M M' : Matrix (Site l) (Site l) ℂ) (w : Site l → ℂ) (a b : Site l) :
    (M * diagonal w * M') a b = ∑ x, M a x * w x * M' x b := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

private theorem dd_Nxi_sq {C₀ : ℝ} (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    (hξ : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 →
      ∑ x, d.mass x * ‖∑ j, (θ j : ℂ) * d.ξ j x‖ ^ 2 ≤ C₀ ^ 2 / d.m) (x z : Site l) :
    ∑ j, ‖d.Nxi j x z‖ ^ 2 ≤ 2 * C₀ ^ 2 * (d.m * d.mass x * ∑ y, d.P x y * d.P y z) := by
  have e : ∀ j, ‖d.Nxi j x z‖ = ‖∑ a, (d.C x a * d.C a z) * d.ξ j a‖ := fun j => by
    rw [RespData.Nxi, Matrix.neg_apply, norm_neg, dd_mdm]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [e]
  refine (dd_xi_pair d hm hmass hξ _).trans (le_of_eq ?_)
  have e2 : ∀ a, ‖d.C x a * d.C a z‖ ^ 2 / d.mass a =
      d.m * d.m * d.mass x * (d.P x a * d.P a z) := fun a => by
    have := (hmass a).ne'
    rw [norm_mul, mul_pow, dd_C_sq d hm hmass, dd_C_sq d hm hmass]
    field_simp
  simp only [e2, ← Finset.mul_sum]
  field_simp

private theorem dd_N1_row {Cw ε : ℝ} (_hm : 0 < d.m) (_hmass : ∀ a, 0 < d.mass a)
    (hCs : ∀ a b, d.C b a = d.C a b) (hop : OpNormLe d.C 1)
    (hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a)
    (hu : ∀ y, ∑ j, ‖d.u j y‖ ^ 2 ≤ Cw * ε) (x : Site l) :
    ∑ z, ∑ j, ‖d.N1 j x z‖ ^ 2 ≤ Cw * ε * (d.m * d.mass x) := by
  rw [Finset.sum_comm]
  have h1 : ∀ j, ∑ z, ‖d.N1 j x z‖ ^ 2 ≤ ∑ a, ‖d.C x a‖ ^ 2 * ‖d.u j a‖ ^ 2 := fun j => by
    have e : ∀ z, d.N1 j x z = (d.C *ᵥ fun a => d.C x a * d.u j a) z := fun z => by
      rw [RespData.N1, dd_mdm, mulVec, dotProduct]
      exact Finset.sum_congr rfl fun a _ => by rw [hCs a z]; ring
    simp only [e]
    refine (hop _).trans (le_of_eq ?_)
    rw [one_pow, one_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [norm_mul, mul_pow]
  refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  calc ∑ a, ‖d.C x a‖ ^ 2 * ∑ j, ‖d.u j a‖ ^ 2 ≤ ∑ a, ‖d.C x a‖ ^ 2 * (Cw * ε) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hu a) (sq_nonneg _)
    _ = Cw * ε * (d.m * d.mass x) := by rw [← Finset.sum_mul, hrow x, mul_comm]

private theorem dd_B_symm (hCs : ∀ a b, d.C b a = d.C a b) (a b : Site l) : d.B b a = d.B a b := by
  simp only [RespData.B, Matrix.sum_apply, Matrix.sub_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [hCs]; ring

private theorem dd_K_row {V Bn : ℝ} (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    (hCs : ∀ a b, d.C b a = d.C a b) (hop : OpNormLe d.C 1)
    (hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a)
    (hv : ∀ y, ‖d.v y‖ ≤ V) (hB : OpNormLe d.B Bn) (hBn : 0 ≤ Bn) (x : Site l) :
    ∑ z, ‖(d.C * d.Vc * d.C) x z‖ ^ 2 ≤ (V + Bn) ^ 2 * (d.m * d.mass x) := by
  set g : Site l → ℂ := fun a => (d.C * d.Vc) x a with hg
  have e : ∀ z, (d.C * d.Vc * d.C) x z = (d.C *ᵥ g) z := fun z => by
    rw [Matrix.mul_apply, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun a _ => by rw [hCs]; ring
  simp only [e]
  refine (hop g).trans ?_
  rw [one_pow, one_mul]
  have eg : ∀ a, g a = d.v a * d.C x a + (d.B *ᵥ fun b => d.C x b) a := fun a => by
    simp only [hg, Matrix.mul_apply, RespData.Vc, Matrix.add_apply, diagonal_apply, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      mulVec, dotProduct]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun b _ => by rw [dd_B_symm d hCs]; ring
  have hV : 0 ≤ V := (norm_nonneg _).trans (hv x)
  have hc0 : 0 ≤ d.m * d.mass x := (mul_pos hm (hmass x)).le
  have h1 : Real.sqrt (∑ a, ‖d.v a * d.C x a‖ ^ 2) ≤ V * Real.sqrt (d.m * d.mass x) := by
    rw [← hrow x, ← Real.sqrt_sq hV, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hv a) 2) (sq_nonneg _)
  have h2 : Real.sqrt (∑ a, ‖(d.B *ᵥ fun b => d.C x b) a‖ ^ 2) ≤
      Bn * Real.sqrt (d.m * d.mass x) := by
    rw [← hrow x, ← Real.sqrt_sq hBn, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (hB _)
  have h3 := (dd_mink2 (fun a => d.v a * d.C x a) (d.B *ᵥ fun b => d.C x b)).trans
    (add_le_add h1 h2)
  simp only [← eg] at h3
  have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _), ← add_mul, mul_pow,
    Real.sq_sqrt hc0] at h4
  exact h4

private theorem dd_WP {W : Site l → Site l → ℝ} {KW : ℝ} (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    (hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a)
    (hKW : ∀ y, ∑ z, W y z ^ 2 * d.P y z ≤ KW) (_hW0 : ∀ x z, 0 ≤ W x z) (x : Site l) :
    ∑ z, W x z * d.P x z ≤ Real.sqrt KW := by
  have hP := dd_P_nonneg d hm hmass
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun z => W x z * Real.sqrt (d.P x z))
    (fun z => Real.sqrt (d.P x z))
  have e1 : ∀ z, W x z * Real.sqrt (d.P x z) * Real.sqrt (d.P x z) = W x z * d.P x z :=
    fun z => by rw [mul_assoc, Real.mul_self_sqrt (hP x z)]
  have e2 : ∀ z, (W x z * Real.sqrt (d.P x z)) ^ 2 = W x z ^ 2 * d.P x z := fun z => by
    rw [mul_pow, Real.sq_sqrt (hP x z)]
  have e3 : ∀ z, Real.sqrt (d.P x z) ^ 2 = d.P x z := fun z => Real.sq_sqrt (hP x z)
  simp only [e1, e2, e3, dd_P_row d hm hmass hrow x, Real.sqrt_one, mul_one] at h
  exact h.trans (Real.sqrt_le_sqrt (hKW x))

private theorem dd_WP2 {W : Site l → Site l → ℝ} {KW : ℝ} (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    (hKW : ∀ y, ∑ z, W y z ^ 2 * d.P y z ≤ KW) (hW0 : ∀ x z, 0 ≤ W x z)
    (hWs : ∀ x y z, W x z ≤ W x y * W y z) (x : Site l) :
    ∑ z, W x z ^ 2 * ∑ y, d.P x y * d.P y z ≤ KW ^ 2 := by
  have hP := dd_P_nonneg d hm hmass
  have hK0 : 0 ≤ KW := (Finset.sum_nonneg fun z _ =>
    mul_nonneg (sq_nonneg (W x z)) (hP x z)).trans (hKW x)
  calc ∑ z, W x z ^ 2 * ∑ y, d.P x y * d.P y z
      ≤ ∑ z, ∑ y, (W x y ^ 2 * d.P x y) * (W y z ^ 2 * d.P y z) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        have h1 : W x z ^ 2 ≤ W x y ^ 2 * W y z ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (hW0 x z) (hWs x y z) 2
        have := mul_nonneg (hP x y) (hP y z)
        nlinarith
    _ = ∑ y, (W x y ^ 2 * d.P x y) * ∑ z, W y z ^ 2 * d.P y z := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
    _ ≤ ∑ y, (W x y ^ 2 * d.P x y) * KW :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hKW y)
          (mul_nonneg (sq_nonneg _) (hP x y))
    _ ≤ KW ^ 2 := by rw [← Finset.sum_mul, sq]; exact mul_le_mul_of_nonneg_right (hKW x) hK0

private theorem dd_P2_row (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    (hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a) (x : Site l) :
    ∑ z, ∑ y, d.P x y * d.P y z = 1 := by
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, dd_P_row d hm hmass hrow, mul_one]

private theorem dd_mconj (X : ℂ) : X * conj X = ((‖X‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem dd_sqdiff (X Y : ℂ) : ‖X * conj X - Y * conj Y‖ ≤ ‖X - Y‖ * (‖X‖ + ‖Y‖) := by
  rw [dd_mconj, dd_mconj, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have e : ‖X‖ ^ 2 - ‖Y‖ ^ 2 = (‖X‖ - ‖Y‖) * (‖X‖ + ‖Y‖) := by ring
  rw [e, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg X) (norm_nonneg Y))]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le X Y)
    (add_nonneg (norm_nonneg X) (norm_nonneg Y))

/-- The pointwise form of the drift bound of `P`. -/
private theorem dd_line1_pt {V : ℝ} (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    (hdet : IsUnit (1 - d.Qd).det) (hv : ∀ y, ‖d.v y‖ ≤ V) (x z : Site l) (g : ℂ)
    (hg : (d.m : ℂ) * (d.mass x : ℂ) * (g + (d.P x z : ℂ)) =
      conj (d.C x z) * (d.C * d.Vc * d.C) x z + d.C x z * conj ((d.C * d.Vc * d.C) x z) +
        d.C x z * conj (d.C x z) * (((d.v z).im : ℂ) - ((d.v x).im : ℂ)) +
        ∑ j, (d.Nxi j x z * conj (d.Nxi j x z) +
          (((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) *
            (conj (d.C x z) * d.Nxi j x z + d.C x z * conj (d.Nxi j x z)) +
          d.C x z * conj (d.C x z) *
            (((d.u j x).im : ℂ) * (((d.u j x).im : ℂ) - ((d.u j z).im : ℂ))))) :
    d.m * d.mass x * |g.re + d.P x z - ∑ y, d.P x y * d.P y z| ≤
      2 * ‖d.C x z‖ * ‖(d.C * d.Vc * d.C) x z‖ + 2 * V * ‖d.C x z‖ ^ 2 +
        (∑ j, ‖d.N1 j x z‖ * (‖d.Nxi j x z‖ + ‖d.N0 j x z‖)) +
        (∑ j, |(d.u j z).im - (d.u j x).im| * (2 * ‖d.C x z‖ * ‖d.Nxi j x z‖)) +
        ‖d.C x z‖ ^ 2 * ∑ j, |(d.u j x).im| * |(d.u j x).im - (d.u j z).im| := by
  have hmc : 0 < d.m * d.mass x := mul_pos hm (hmass x)
  set w : ℂ := (d.m : ℂ) * (d.mass x : ℂ) * (g + (d.P x z : ℂ)) -
    ∑ j, d.N0 j x z * conj (d.N0 j x z) with hw
  have hN0 : ∑ j, ‖d.N0 j x z‖ ^ 2 = d.m * d.mass x * ∑ y, d.P x y * d.P y z := by
    simp only [dd_N0_sq d hm hmass, ← Finset.mul_sum]
  have hre : w.re = d.m * d.mass x * (g.re + d.P x z - ∑ y, d.P x y * d.P y z) := by
    rw [hw, Complex.sub_re, Complex.re_sum]
    simp only [dd_mconj, Complex.ofReal_re, hN0]
    rw [← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re]
    ring
  have hw2 : w = (conj (d.C x z) * (d.C * d.Vc * d.C) x z +
        d.C x z * conj ((d.C * d.Vc * d.C) x z)) +
      d.C x z * conj (d.C x z) * (((d.v z).im : ℂ) - ((d.v x).im : ℂ)) +
      ∑ j, ((d.Nxi j x z * conj (d.Nxi j x z) - d.N0 j x z * conj (d.N0 j x z)) +
        (((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) *
          (conj (d.C x z) * d.Nxi j x z + d.C x z * conj (d.Nxi j x z)) +
        d.C x z * conj (d.C x z) *
          (((d.u j x).im : ℂ) * (((d.u j x).im : ℂ) - ((d.u j z).im : ℂ)))) := by
    rw [hw, hg]
    have e : ∀ j, (d.Nxi j x z * conj (d.Nxi j x z) - d.N0 j x z * conj (d.N0 j x z)) +
        (((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) *
          (conj (d.C x z) * d.Nxi j x z + d.C x z * conj (d.Nxi j x z)) +
        d.C x z * conj (d.C x z) *
          (((d.u j x).im : ℂ) * (((d.u j x).im : ℂ) - ((d.u j z).im : ℂ))) =
        (d.Nxi j x z * conj (d.Nxi j x z) +
          (((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) *
            (conj (d.C x z) * d.Nxi j x z + d.C x z * conj (d.Nxi j x z)) +
          d.C x z * conj (d.C x z) *
            (((d.u j x).im : ℂ) * (((d.u j x).im : ℂ) - ((d.u j z).im : ℂ)))) -
          d.N0 j x z * conj (d.N0 j x z) := fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib]
    ring
  have b1 : ‖conj (d.C x z) * (d.C * d.Vc * d.C) x z + d.C x z * conj ((d.C * d.Vc * d.C) x z)‖ ≤
      2 * ‖d.C x z‖ * ‖(d.C * d.Vc * d.C) x z‖ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp only [norm_mul, Complex.norm_conj]
    ring
  have b2 : ‖d.C x z * conj (d.C x z) * (((d.v z).im : ℂ) - ((d.v x).im : ℂ))‖ ≤
      2 * V * ‖d.C x z‖ ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_conj, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    have h1 : |(d.v z).im - (d.v x).im| ≤ 2 * V := by
      have := Complex.abs_im_le_norm (d.v z)
      have := Complex.abs_im_le_norm (d.v x)
      have := hv z
      have := hv x
      rw [abs_le] at *
      constructor <;> linarith
    nlinarith [norm_nonneg (d.C x z), sq_nonneg ‖d.C x z‖]
  have b3 : ∀ j, ‖(d.Nxi j x z * conj (d.Nxi j x z) - d.N0 j x z * conj (d.N0 j x z)) +
        (((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) *
          (conj (d.C x z) * d.Nxi j x z + d.C x z * conj (d.Nxi j x z)) +
        d.C x z * conj (d.C x z) *
          (((d.u j x).im : ℂ) * (((d.u j x).im : ℂ) - ((d.u j z).im : ℂ)))‖ ≤
      ‖d.N1 j x z‖ * (‖d.Nxi j x z‖ + ‖d.N0 j x z‖) +
        |(d.u j z).im - (d.u j x).im| * (2 * ‖d.C x z‖ * ‖d.Nxi j x z‖) +
        ‖d.C x z‖ ^ 2 * (|(d.u j x).im| * |(d.u j x).im - (d.u j z).im|) := fun j => by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · have := dd_sqdiff (d.Nxi j x z) (d.N0 j x z)
      rwa [dd_Nxi_split d hdet j x z, add_sub_cancel_left, ← dd_Nxi_split d hdet j x z] at this
    · rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (le_of_eq ?_)) (abs_nonneg _)
      simp only [norm_mul, Complex.norm_conj]
      ring
    · rw [norm_mul, norm_mul, Complex.norm_conj, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_mul]
      ring_nf
      exact le_refl _
  have hmw : d.m * d.mass x * |g.re + d.P x z - ∑ y, d.P x y * d.P y z| = |w.re| := by
    rw [hre, abs_mul, abs_of_pos hmc]
  rw [hmw]
  refine (Complex.abs_re_le_norm w).trans ?_
  rw [hw2]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => b3 j))).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, Finset.mul_sum]
  ring

omit [NeZero l] in
private theorem dd_cs {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    ∑ j, f j * g j ≤ Real.sqrt (∑ j, f j ^ 2) * Real.sqrt (∑ j, g j ^ 2) :=
  Real.sum_mul_le_sqrt_mul_sqrt _ _ _

private theorem dd_im_sq {Cw ε : ℝ} (hu : ∀ y, ∑ j, ‖d.u j y‖ ^ 2 ≤ Cw * ε) (y : Site l) :
    ∑ j, (d.u j y).im ^ 2 ≤ Cw * ε := by
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (hu y)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2

/-- The drift error of `P` in the weighted row norm. -/
private theorem dd_line1 {C₀ Cw ε V Bn KW : ℝ} {W : Site l → Site l → ℝ}
    (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a) (hCs : ∀ a b, d.C b a = d.C a b)
    (hop : OpNormLe d.C 1) (hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a)
    (hdet : IsUnit (1 - d.Qd).det) (hC₀ : 0 ≤ C₀)
    (hξ : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 →
      ∑ x, d.mass x * ‖∑ j, (θ j : ℂ) * d.ξ j x‖ ^ 2 ≤ C₀ ^ 2 / d.m)
    (hCw : 0 ≤ Cw * ε) (hu : ∀ y, ∑ j, ‖d.u j y‖ ^ 2 ≤ Cw * ε)
    (hv : ∀ y, ‖d.v y‖ ≤ V) (hB : OpNormLe d.B Bn) (hBn : 0 ≤ Bn)
    (hW0 : ∀ x z, 0 ≤ W x z) (hWs : ∀ x y z, W x z ≤ W x y * W y z)
    (hKW : ∀ y, ∑ z, W y z ^ 2 * d.P y z ≤ KW) (x : Site l) (gP : Site l → ℂ)
    (hg : ∀ z, (d.m : ℂ) * (d.mass x : ℂ) * (gP z + (d.P x z : ℂ)) =
      conj (d.C x z) * (d.C * d.Vc * d.C) x z + d.C x z * conj ((d.C * d.Vc * d.C) x z) +
        d.C x z * conj (d.C x z) * (((d.v z).im : ℂ) - ((d.v x).im : ℂ)) +
        ∑ j, (d.Nxi j x z * conj (d.Nxi j x z) +
          (((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) *
            (conj (d.C x z) * d.Nxi j x z + d.C x z * conj (d.Nxi j x z)) +
          d.C x z * conj (d.C x z) *
            (((d.u j x).im : ℂ) * (((d.u j x).im : ℂ) - ((d.u j z).im : ℂ))))) :
    ∑ z, W x z * |(gP z).re + d.P x z - ∑ y, d.P x y * d.P y z| ≤
      2 * Real.sqrt KW * (V + Bn) + 2 * V * Real.sqrt KW +
        (2 * C₀ + 1) * KW * Real.sqrt (Cw * ε) +
        8 * C₀ * Real.sqrt KW * Real.sqrt (Cw * ε) + 2 * Real.sqrt KW * (Cw * ε) := by
  have hmc : 0 < d.m * d.mass x := mul_pos hm (hmass x)
  set mc := d.m * d.mass x with hmcdef
  have hP := dd_P_nonneg d hm hmass
  have hV : 0 ≤ V := (norm_nonneg _).trans (hv x)
  have hK0 : 0 ≤ KW := (Finset.sum_nonneg fun z _ =>
    mul_nonneg (sq_nonneg (W x z)) (hP x z)).trans (hKW x)
  set P2 : Site l → ℝ := fun z => ∑ y, d.P x y * d.P y z with hP2
  have hP20 : ∀ z, 0 ≤ P2 z := fun z => Finset.sum_nonneg fun y _ => mul_nonneg (hP x y) (hP y z)
  have hWP := dd_WP d hm hmass hrow hKW hW0 x
  have hWP2 : ∑ z, W x z ^ 2 * P2 z ≤ KW ^ 2 := dd_WP2 d hm hmass hKW hW0 hWs x
  have hP2r : ∑ z, P2 z = 1 := dd_P2_row d hm hmass hrow x
  have hWC : ∑ z, W x z ^ 2 * ‖d.C x z‖ ^ 2 ≤ mc * KW := by
    simp only [dd_C_sq d hm hmass]
    calc ∑ z, W x z ^ 2 * (mc * d.P x z) = mc * ∑ z, W x z ^ 2 * d.P x z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ mc * KW := mul_le_mul_of_nonneg_left (hKW x) hmc.le
  have hWC1 : ∑ z, W x z * ‖d.C x z‖ ^ 2 ≤ mc * Real.sqrt KW := by
    simp only [dd_C_sq d hm hmass]
    calc ∑ z, W x z * (mc * d.P x z) = mc * ∑ z, W x z * d.P x z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ mc * Real.sqrt KW := mul_le_mul_of_nonneg_left hWP hmc.le
  have hsN0 : ∀ z, Real.sqrt (∑ j, ‖d.N0 j x z‖ ^ 2) = Real.sqrt mc * Real.sqrt (P2 z) := by
    intro z
    simp only [dd_N0_sq d hm hmass, ← Finset.mul_sum]
    exact Real.sqrt_mul hmc.le _
  have hsNxi : ∀ z, Real.sqrt (∑ j, ‖d.Nxi j x z‖ ^ 2) ≤
      2 * C₀ * (Real.sqrt mc * Real.sqrt (P2 z)) := by
    intro z
    have h := dd_Nxi_sq d hm hmass hξ x z
    have h2 : ∑ j, ‖d.Nxi j x z‖ ^ 2 ≤ (2 * C₀ * (Real.sqrt mc * Real.sqrt (P2 z))) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hmc.le, Real.sq_sqrt (hP20 z)]
      have := mul_nonneg hmc.le (hP20 z)
      nlinarith [sq_nonneg C₀, mul_nonneg (sq_nonneg C₀) this]
    exact (Real.sqrt_le_sqrt h2).trans (le_of_eq (Real.sqrt_sq (by positivity)))
  have hab : ∀ z, ∑ j, ((d.u j z).im - (d.u j x).im) ^ 2 ≤ 4 * (Cw * ε) := by
    intro z
    have h1 := dd_im_sq d hu z
    have h2 := dd_im_sq d hu x
    calc ∑ j, ((d.u j z).im - (d.u j x).im) ^ 2 ≤
        ∑ j, (2 * (d.u j z).im ^ 2 + 2 * (d.u j x).im ^ 2) :=
          Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg ((d.u j z).im + (d.u j x).im)]
      _ ≤ 4 * (Cw * ε) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          linarith
  have haa : ∀ z, ∑ j, |(d.u j x).im| * |(d.u j x).im - (d.u j z).im| ≤ 2 * (Cw * ε) := by
    intro z
    have h1 := dd_im_sq d hu z
    have h2 := dd_im_sq d hu x
    calc ∑ j, |(d.u j x).im| * |(d.u j x).im - (d.u j z).im| ≤
        ∑ j, (3 / 2 * (d.u j x).im ^ 2 + 1 / 2 * (d.u j z).im ^ 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← abs_mul]
          refine (abs_le.2 ⟨?_, ?_⟩)
          · nlinarith [sq_nonneg ((d.u j x).im + (d.u j z).im),
              sq_nonneg ((d.u j x).im - (d.u j z).im)]
          · nlinarith [sq_nonneg ((d.u j x).im + (d.u j z).im),
              sq_nonneg ((d.u j x).im - (d.u j z).im)]
      _ ≤ 2 * (Cw * ε) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          linarith
  -- the five sums
  have A1 : ∑ z, W x z * (2 * ‖d.C x z‖ * ‖(d.C * d.Vc * d.C) x z‖) ≤
      mc * (2 * Real.sqrt KW * (V + Bn)) := by
    have h := dd_cs (fun z => W x z * ‖d.C x z‖) (fun z => ‖(d.C * d.Vc * d.C) x z‖)
    have hK := dd_K_row d hm hmass hCs hop hrow hv hB hBn x
    simp only [mul_pow] at h
    have e : ∑ z, W x z * (2 * ‖d.C x z‖ * ‖(d.C * d.Vc * d.C) x z‖) =
        2 * ∑ z, W x z * ‖d.C x z‖ * ‖(d.C * d.Vc * d.C) x z‖ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
    rw [e]
    have h3 : Real.sqrt (∑ z, W x z ^ 2 * ‖d.C x z‖ ^ 2) *
        Real.sqrt (∑ z, ‖(d.C * d.Vc * d.C) x z‖ ^ 2) ≤
        Real.sqrt (mc * KW) * Real.sqrt ((V + Bn) ^ 2 * mc) :=
      mul_le_mul (Real.sqrt_le_sqrt hWC) (Real.sqrt_le_sqrt hK) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)
    have e2 : Real.sqrt (mc * KW) * Real.sqrt ((V + Bn) ^ 2 * mc) =
        mc * (Real.sqrt KW * (V + Bn)) := by
      rw [Real.sqrt_mul hmc.le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
      have := Real.mul_self_sqrt hmc.le
      linear_combination (Real.sqrt KW * (V + Bn)) * this
    nlinarith
  have A2 : ∑ z, W x z * (2 * V * ‖d.C x z‖ ^ 2) ≤ mc * (2 * V * Real.sqrt KW) := by
    have e : ∑ z, W x z * (2 * V * ‖d.C x z‖ ^ 2) = 2 * V * ∑ z, W x z * ‖d.C x z‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hWC1 (by linarith : 0 ≤ 2 * V)]
  have A3 : ∑ z, W x z * ∑ j, ‖d.N1 j x z‖ * (‖d.Nxi j x z‖ + ‖d.N0 j x z‖) ≤
      mc * ((2 * C₀ + 1) * KW * Real.sqrt (Cw * ε)) := by
    have hpt : ∀ z, ∑ j, ‖d.N1 j x z‖ * (‖d.Nxi j x z‖ + ‖d.N0 j x z‖) ≤
        Real.sqrt (∑ j, ‖d.N1 j x z‖ ^ 2) * ((2 * C₀ + 1) * Real.sqrt mc * Real.sqrt (P2 z)) := by
      intro z
      have h1 := dd_cs (fun j => ‖d.N1 j x z‖) (fun j => ‖d.Nxi j x z‖)
      have h2 := dd_cs (fun j => ‖d.N1 j x z‖) (fun j => ‖d.N0 j x z‖)
      have e : ∑ j, ‖d.N1 j x z‖ * (‖d.Nxi j x z‖ + ‖d.N0 j x z‖) =
          (∑ j, ‖d.N1 j x z‖ * ‖d.Nxi j x z‖) + ∑ j, ‖d.N1 j x z‖ * ‖d.N0 j x z‖ := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [e]
      have h3 := hsNxi z
      have h4 := hsN0 z
      have h0 := Real.sqrt_nonneg (∑ j, ‖d.N1 j x z‖ ^ 2)
      nlinarith [mul_le_mul_of_nonneg_left h3 h0]
    have hsum : ∑ z, W x z * Real.sqrt (∑ j, ‖d.N1 j x z‖ ^ 2) * Real.sqrt (P2 z) ≤
        KW * Real.sqrt (Cw * ε * mc) := by
      have h := dd_cs (fun z => W x z * Real.sqrt (P2 z))
        (fun z => Real.sqrt (∑ j, ‖d.N1 j x z‖ ^ 2))
      have e1 : ∑ z, (W x z * Real.sqrt (P2 z)) ^ 2 = ∑ z, W x z ^ 2 * P2 z :=
        Finset.sum_congr rfl fun z _ => by rw [mul_pow, Real.sq_sqrt (hP20 z)]
      have e2 : ∑ z, Real.sqrt (∑ j, ‖d.N1 j x z‖ ^ 2) ^ 2 = ∑ z, ∑ j, ‖d.N1 j x z‖ ^ 2 :=
        Finset.sum_congr rfl fun z _ => Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
      rw [e1, e2] at h
      have hN1 := dd_N1_row d hm hmass hCs hop hrow hu x
      have h5 : Real.sqrt (∑ z, W x z ^ 2 * P2 z) ≤ KW := by
        rw [← Real.sqrt_sq hK0]; exact Real.sqrt_le_sqrt hWP2
      calc ∑ z, W x z * Real.sqrt (∑ j, ‖d.N1 j x z‖ ^ 2) * Real.sqrt (P2 z)
          = ∑ z, W x z * Real.sqrt (P2 z) * Real.sqrt (∑ j, ‖d.N1 j x z‖ ^ 2) :=
            Finset.sum_congr rfl fun z _ => by ring
        _ ≤ _ := h
        _ ≤ KW * Real.sqrt (Cw * ε * mc) :=
            mul_le_mul h5 (Real.sqrt_le_sqrt hN1) (Real.sqrt_nonneg _) hK0
    calc ∑ z, W x z * ∑ j, ‖d.N1 j x z‖ * (‖d.Nxi j x z‖ + ‖d.N0 j x z‖)
        ≤ ∑ z, W x z * (Real.sqrt (∑ j, ‖d.N1 j x z‖ ^ 2) *
            ((2 * C₀ + 1) * Real.sqrt mc * Real.sqrt (P2 z))) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (hW0 x z)
      _ = (2 * C₀ + 1) * Real.sqrt mc *
            ∑ z, W x z * Real.sqrt (∑ j, ‖d.N1 j x z‖ ^ 2) * Real.sqrt (P2 z) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ (2 * C₀ + 1) * Real.sqrt mc * (KW * Real.sqrt (Cw * ε * mc)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = mc * ((2 * C₀ + 1) * KW * Real.sqrt (Cw * ε)) := by
          rw [Real.sqrt_mul hCw]
          have := Real.mul_self_sqrt hmc.le
          linear_combination ((2 * C₀ + 1) * KW * Real.sqrt (Cw * ε)) * this
  have A4 : ∑ z, W x z * ∑ j, |(d.u j z).im - (d.u j x).im| *
      (2 * ‖d.C x z‖ * ‖d.Nxi j x z‖) ≤ mc * (8 * C₀ * Real.sqrt KW * Real.sqrt (Cw * ε)) := by
    have hpt : ∀ z, ∑ j, |(d.u j z).im - (d.u j x).im| * (2 * ‖d.C x z‖ * ‖d.Nxi j x z‖) ≤
        2 * ‖d.C x z‖ * (2 * Real.sqrt (Cw * ε) *
          (2 * C₀ * (Real.sqrt mc * Real.sqrt (P2 z)))) := by
      intro z
      have h := dd_cs (fun j => |(d.u j z).im - (d.u j x).im|) (fun j => ‖d.Nxi j x z‖)
      simp only [sq_abs] at h
      have hs : Real.sqrt (∑ j, ((d.u j z).im - (d.u j x).im) ^ 2) ≤ 2 * Real.sqrt (Cw * ε) := by
        have : Real.sqrt (4 * (Cw * ε)) = 2 * Real.sqrt (Cw * ε) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
        rw [← this]; exact Real.sqrt_le_sqrt (hab z)
      have e : ∑ j, |(d.u j z).im - (d.u j x).im| * (2 * ‖d.C x z‖ * ‖d.Nxi j x z‖) =
          2 * ‖d.C x z‖ * ∑ j, |(d.u j z).im - (d.u j x).im| * ‖d.Nxi j x z‖ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [e]
      refine mul_le_mul_of_nonneg_left (h.trans ?_) (by positivity)
      exact mul_le_mul hs (hsNxi z) (Real.sqrt_nonneg _) (by positivity)
    have hsum : ∑ z, W x z * ‖d.C x z‖ * Real.sqrt (P2 z) ≤ Real.sqrt (mc * KW) := by
      have h := dd_cs (fun z => W x z * ‖d.C x z‖) (fun z => Real.sqrt (P2 z))
      have e2 : ∑ z, Real.sqrt (P2 z) ^ 2 = 1 := by
        rw [← hP2r]; exact Finset.sum_congr rfl fun z _ => Real.sq_sqrt (hP20 z)
      simp only [mul_pow, e2, Real.sqrt_one, mul_one] at h
      exact h.trans (Real.sqrt_le_sqrt hWC)
    calc ∑ z, W x z * ∑ j, |(d.u j z).im - (d.u j x).im| * (2 * ‖d.C x z‖ * ‖d.Nxi j x z‖)
        ≤ ∑ z, W x z * (2 * ‖d.C x z‖ *
            (2 * Real.sqrt (Cw * ε) * (2 * C₀ * (Real.sqrt mc * Real.sqrt (P2 z))))) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (hW0 x z)
      _ = 8 * C₀ * Real.sqrt (Cw * ε) * Real.sqrt mc *
            ∑ z, W x z * ‖d.C x z‖ * Real.sqrt (P2 z) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ 8 * C₀ * Real.sqrt (Cw * ε) * Real.sqrt mc * Real.sqrt (mc * KW) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = mc * (8 * C₀ * Real.sqrt KW * Real.sqrt (Cw * ε)) := by
          rw [Real.sqrt_mul hmc.le]
          have := Real.mul_self_sqrt hmc.le
          linear_combination (8 * C₀ * Real.sqrt KW * Real.sqrt (Cw * ε)) * this
  have A5 : ∑ z, W x z * (‖d.C x z‖ ^ 2 *
      ∑ j, |(d.u j x).im| * |(d.u j x).im - (d.u j z).im|) ≤
      mc * (2 * Real.sqrt KW * (Cw * ε)) := by
    calc ∑ z, W x z * (‖d.C x z‖ ^ 2 * ∑ j, |(d.u j x).im| * |(d.u j x).im - (d.u j z).im|)
        ≤ ∑ z, W x z * (‖d.C x z‖ ^ 2 * (2 * (Cw * ε))) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (haa z) (sq_nonneg _)) (hW0 x z)
      _ = 2 * (Cw * ε) * ∑ z, W x z * ‖d.C x z‖ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ 2 * (Cw * ε) * (mc * Real.sqrt KW) := mul_le_mul_of_nonneg_left hWC1 (by positivity)
      _ = mc * (2 * Real.sqrt KW * (Cw * ε)) := by ring
  have htot : mc * ∑ z, W x z * |(gP z).re + d.P x z - ∑ y, d.P x y * d.P y z| ≤
      mc * (2 * Real.sqrt KW * (V + Bn) + 2 * V * Real.sqrt KW +
        (2 * C₀ + 1) * KW * Real.sqrt (Cw * ε) +
        8 * C₀ * Real.sqrt KW * Real.sqrt (Cw * ε) + 2 * Real.sqrt KW * (Cw * ε)) := by
    rw [Finset.mul_sum]
    calc ∑ z, mc * (W x z * |(gP z).re + d.P x z - ∑ y, d.P x y * d.P y z|)
        = ∑ z, W x z * (mc * |(gP z).re + d.P x z - ∑ y, d.P x y * d.P y z|) :=
          Finset.sum_congr rfl fun z _ => by ring
      _ ≤ ∑ z, W x z * (2 * ‖d.C x z‖ * ‖(d.C * d.Vc * d.C) x z‖ + 2 * V * ‖d.C x z‖ ^ 2 +
          (∑ j, ‖d.N1 j x z‖ * (‖d.Nxi j x z‖ + ‖d.N0 j x z‖)) +
          (∑ j, |(d.u j z).im - (d.u j x).im| * (2 * ‖d.C x z‖ * ‖d.Nxi j x z‖)) +
          ‖d.C x z‖ ^ 2 * ∑ j, |(d.u j x).im| * |(d.u j x).im - (d.u j z).im|) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
            (dd_line1_pt d hm hmass hdet hv x z (gP z) (hg z)) (hW0 x z)
      _ = (∑ z, W x z * (2 * ‖d.C x z‖ * ‖(d.C * d.Vc * d.C) x z‖)) +
          (∑ z, W x z * (2 * V * ‖d.C x z‖ ^ 2)) +
          (∑ z, W x z * (∑ j, ‖d.N1 j x z‖ * (‖d.Nxi j x z‖ + ‖d.N0 j x z‖))) +
          (∑ z, W x z * (∑ j, |(d.u j z).im - (d.u j x).im| * (2 * ‖d.C x z‖ * ‖d.Nxi j x z‖))) +
          ∑ z, W x z * (‖d.C x z‖ ^ 2 *
            ∑ j, |(d.u j x).im| * |(d.u j x).im - (d.u j z).im|) := by
          simp only [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ _ := by linarith
  exact le_of_mul_le_mul_left htot hmc

/-- The noise of `P` in the weighted row norm. -/
private theorem dd_line2 {C₀ Cw ε KW : ℝ} {W : Site l → Site l → ℝ}
    (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a) (hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a)
    (hC₀ : 0 ≤ C₀)
    (hξ : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 →
      ∑ x, d.mass x * ‖∑ j, (θ j : ℂ) * d.ξ j x‖ ^ 2 ≤ C₀ ^ 2 / d.m)
    (_hCw : 0 ≤ Cw * ε) (hu : ∀ y, ∑ j, ‖d.u j y‖ ^ 2 ≤ Cw * ε)
    (hW0 : ∀ x z, 0 ≤ W x z) (hKW : ∀ y, ∑ z, W y z ^ 2 * d.P y z ≤ KW) (x : Site l)
    (nP : Site l → Site l → ℂ)
    (hn : ∀ z j, (d.m : ℂ) * (d.mass x : ℂ) * nP z j =
      conj (d.C x z) * d.Nxi j x z + d.C x z * conj (d.Nxi j x z) +
        (((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) * (d.C x z * conj (d.C x z))) :
    ∑ z, W x z * Real.sqrt (∑ j, ‖nP z j‖ ^ 2) ≤
      4 * C₀ * Real.sqrt KW + 2 * Real.sqrt KW * Real.sqrt (Cw * ε) := by
  have hmc : 0 < d.m * d.mass x := mul_pos hm (hmass x)
  set mc := d.m * d.mass x with hmcdef
  have hP := dd_P_nonneg d hm hmass
  have hK0 : 0 ≤ KW := (Finset.sum_nonneg fun z _ =>
    mul_nonneg (sq_nonneg (W x z)) (hP x z)).trans (hKW x)
  set P2 : Site l → ℝ := fun z => ∑ y, d.P x y * d.P y z with hP2
  have hP20 : ∀ z, 0 ≤ P2 z := fun z => Finset.sum_nonneg fun y _ => mul_nonneg (hP x y) (hP y z)
  have hP2r : ∑ z, P2 z = 1 := dd_P2_row d hm hmass hrow x
  have hWP := dd_WP d hm hmass hrow hKW hW0 x
  have hWC : ∑ z, W x z ^ 2 * ‖d.C x z‖ ^ 2 ≤ mc * KW := by
    simp only [dd_C_sq d hm hmass]
    calc ∑ z, W x z ^ 2 * (mc * d.P x z) = mc * ∑ z, W x z ^ 2 * d.P x z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ mc * KW := mul_le_mul_of_nonneg_left (hKW x) hmc.le
  have hWC1 : ∑ z, W x z * ‖d.C x z‖ ^ 2 ≤ mc * Real.sqrt KW := by
    simp only [dd_C_sq d hm hmass]
    calc ∑ z, W x z * (mc * d.P x z) = mc * ∑ z, W x z * d.P x z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ mc * Real.sqrt KW := mul_le_mul_of_nonneg_left hWP hmc.le
  have hsNxi : ∀ z, Real.sqrt (∑ j, ‖d.Nxi j x z‖ ^ 2) ≤
      2 * C₀ * (Real.sqrt mc * Real.sqrt (P2 z)) := by
    intro z
    have h := dd_Nxi_sq d hm hmass hξ x z
    have h2 : ∑ j, ‖d.Nxi j x z‖ ^ 2 ≤ (2 * C₀ * (Real.sqrt mc * Real.sqrt (P2 z))) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hmc.le, Real.sq_sqrt (hP20 z)]
      have := mul_nonneg hmc.le (hP20 z)
      nlinarith [sq_nonneg C₀, mul_nonneg (sq_nonneg C₀) this]
    exact (Real.sqrt_le_sqrt h2).trans (le_of_eq (Real.sqrt_sq (by positivity)))
  have hsab : ∀ z, Real.sqrt (∑ j, ((d.u j z).im - (d.u j x).im) ^ 2) ≤
      2 * Real.sqrt (Cw * ε) := by
    intro z
    have h1 := dd_im_sq d hu z
    have h2 := dd_im_sq d hu x
    have hab : ∑ j, ((d.u j z).im - (d.u j x).im) ^ 2 ≤ 4 * (Cw * ε) := by
      calc ∑ j, ((d.u j z).im - (d.u j x).im) ^ 2 ≤
          ∑ j, (2 * (d.u j z).im ^ 2 + 2 * (d.u j x).im ^ 2) :=
            Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg ((d.u j z).im + (d.u j x).im)]
        _ ≤ 4 * (Cw * ε) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            linarith
    have : Real.sqrt (4 * (Cw * ε)) = 2 * Real.sqrt (Cw * ε) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [← this]; exact Real.sqrt_le_sqrt hab
  have hpt : ∀ z, mc * Real.sqrt (∑ j, ‖nP z j‖ ^ 2) ≤
      2 * ‖d.C x z‖ * (2 * C₀ * (Real.sqrt mc * Real.sqrt (P2 z))) +
        ‖d.C x z‖ ^ 2 * (2 * Real.sqrt (Cw * ε)) := by
    intro z
    have e : mc * Real.sqrt (∑ j, ‖nP z j‖ ^ 2) = Real.sqrt (∑ j, ‖(conj (d.C x z) *
        d.Nxi j x z + d.C x z * conj (d.Nxi j x z)) + (((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) *
          (d.C x z * conj (d.C x z))‖ ^ 2) := by
      simp only [← hn z]
      have e1 : ∀ j, ‖(d.m : ℂ) * (d.mass x : ℂ) * nP z j‖ ^ 2 = mc ^ 2 * ‖nP z j‖ ^ 2 :=
        fun j => by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos hm, abs_of_pos (hmass x)]
          ring
      simp only [e1, ← Finset.mul_sum]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hmc.le]
    rw [e]
    refine (dd_mink2 _ _).trans (add_le_add ?_ ?_)
    · have h1 : ∀ j, ‖conj (d.C x z) * d.Nxi j x z + d.C x z * conj (d.Nxi j x z)‖ ^ 2 ≤
          (2 * ‖d.C x z‖) ^ 2 * ‖d.Nxi j x z‖ ^ 2 := fun j => by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (le_of_eq ?_)) 2
        simp only [norm_mul, Complex.norm_conj]
        ring
      calc Real.sqrt (∑ j, ‖conj (d.C x z) * d.Nxi j x z + d.C x z * conj (d.Nxi j x z)‖ ^ 2)
          ≤ Real.sqrt (∑ j, (2 * ‖d.C x z‖) ^ 2 * ‖d.Nxi j x z‖ ^ 2) :=
            Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => h1 j)
        _ = 2 * ‖d.C x z‖ * Real.sqrt (∑ j, ‖d.Nxi j x z‖ ^ 2) := by
            rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hsNxi z) (by positivity)
    · have e2 : ∀ j, ‖(((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) *
          (d.C x z * conj (d.C x z))‖ ^ 2 =
          (‖d.C x z‖ ^ 2) ^ 2 * ((d.u j z).im - (d.u j x).im) ^ 2 := fun j => by
        rw [dd_mconj, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
        ring
      simp only [e2, ← Finset.mul_sum]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hsab z) (sq_nonneg _)
  have hsum : ∑ z, W x z * ‖d.C x z‖ * Real.sqrt (P2 z) ≤ Real.sqrt (mc * KW) := by
    have h := dd_cs (fun z => W x z * ‖d.C x z‖) (fun z => Real.sqrt (P2 z))
    have e2 : ∑ z, Real.sqrt (P2 z) ^ 2 = 1 := by
      rw [← hP2r]; exact Finset.sum_congr rfl fun z _ => Real.sq_sqrt (hP20 z)
    simp only [mul_pow, e2, Real.sqrt_one, mul_one] at h
    exact h.trans (Real.sqrt_le_sqrt hWC)
  have htot : mc * ∑ z, W x z * Real.sqrt (∑ j, ‖nP z j‖ ^ 2) ≤
      mc * (4 * C₀ * Real.sqrt KW + 2 * Real.sqrt KW * Real.sqrt (Cw * ε)) := by
    rw [Finset.mul_sum]
    calc ∑ z, mc * (W x z * Real.sqrt (∑ j, ‖nP z j‖ ^ 2))
        = ∑ z, W x z * (mc * Real.sqrt (∑ j, ‖nP z j‖ ^ 2)) :=
          Finset.sum_congr rfl fun z _ => by ring
      _ ≤ ∑ z, W x z * (2 * ‖d.C x z‖ * (2 * C₀ * (Real.sqrt mc * Real.sqrt (P2 z))) +
          ‖d.C x z‖ ^ 2 * (2 * Real.sqrt (Cw * ε))) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (hW0 x z)
      _ = 4 * C₀ * Real.sqrt mc * (∑ z, W x z * ‖d.C x z‖ * Real.sqrt (P2 z)) +
          2 * Real.sqrt (Cw * ε) * ∑ z, W x z * ‖d.C x z‖ ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ 4 * C₀ * Real.sqrt mc * Real.sqrt (mc * KW) +
          2 * Real.sqrt (Cw * ε) * (mc * Real.sqrt KW) :=
          add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity))
            (mul_le_mul_of_nonneg_left hWC1 (by positivity))
      _ = mc * (4 * C₀ * Real.sqrt KW + 2 * Real.sqrt KW * Real.sqrt (Cw * ε)) := by
          rw [Real.sqrt_mul hmc.le]
          have := Real.mul_self_sqrt hmc.le
          linear_combination (4 * C₀ * Real.sqrt KW) * this
  exact le_of_mul_le_mul_left htot hmc

private theorem dd_wNorm4 {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (F : Site l → ℂ) :
    wNorm 4 c F ^ 4 = ∑ a, ‖F a‖ ^ 4 / c a := by
  have e : ∑ a, c a ^ (1 - (4 : ℝ) / 2) * ‖F a‖ ^ (4 : ℝ) = ∑ a, ‖F a‖ ^ 4 / c a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have h0 : 0 ≤ ∑ a, ‖F a‖ ^ 4 / c a :=
    Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a).le
  rw [wNorm, e, show (1 / (4 : ℝ)) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.rpow_inv_natCast_pow h0 (by norm_num)]

/-- The noise of `P` tested against a weight-bounded function. -/
private theorem dd_line3 {C₀ Cw ε KW Ac J0 : ℝ} {W : Site l → Site l → ℝ}
    (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a) (hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a)
    (hC₀ : 0 ≤ C₀)
    (hξ : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 →
      ∑ x, d.mass x * ‖∑ j, (θ j : ℂ) * d.ξ j x‖ ^ 2 ≤ C₀ ^ 2 / d.m)
    (_hCw : 0 ≤ Cw * ε) (hu : ∀ y, ∑ j, ‖d.u j y‖ ^ 2 ≤ Cw * ε)
    (hW0 : ∀ x z, 0 ≤ W x z) (hKW : ∀ y, ∑ z, W y z ^ 2 * d.P y z ≤ KW)
    (hAc0 : 0 ≤ Ac)
    (hAc : ∀ y, wNorm 4 d.mass (d.C *ᵥ y) ≤ Ac * Real.sqrt (∑ x, ‖y x‖ ^ 2))
    (x : Site l) (hJ : ∑ b, d.mass b * d.D x b ^ 2 ≤ J0)
    (nP : Site l → Site l → ℂ)
    (hn : ∀ z j, (d.m : ℂ) * (d.mass x : ℂ) * nP z j =
      conj (d.C x z) * d.Nxi j x z + d.C x z * conj (d.Nxi j x z) +
        (((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) * (d.C x z * conj (d.C x z)))
    (g : Site l → ℝ) (hg : ∀ z, |g z| ≤ W x z) :
    Real.sqrt (∑ j, ‖∑ z, (g z : ℂ) * nP z j‖ ^ 2) ≤
      4 * C₀ * Ac * Real.sqrt KW * Real.sqrt (Real.sqrt J0) / Real.sqrt d.m +
        2 * Real.sqrt KW * Real.sqrt (Cw * ε) := by
  have hmc : 0 < d.m * d.mass x := mul_pos hm (hmass x)
  set mc := d.m * d.mass x with hmcdef
  have hP := dd_P_nonneg d hm hmass
  have hK0 : 0 ≤ KW := (Finset.sum_nonneg fun z _ =>
    mul_nonneg (sq_nonneg (W x z)) (hP x z)).trans (hKW x)
  have hJ0 : 0 ≤ J0 := (Finset.sum_nonneg fun b _ =>
    mul_nonneg (hmass b).le (sq_nonneg _)).trans hJ
  have hWP := dd_WP d hm hmass hrow hKW hW0 x
  have hWC : ∑ z, W x z ^ 2 * ‖d.C x z‖ ^ 2 ≤ mc * KW := by
    simp only [dd_C_sq d hm hmass]
    calc ∑ z, W x z ^ 2 * (mc * d.P x z) = mc * ∑ z, W x z ^ 2 * d.P x z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ mc * KW := mul_le_mul_of_nonneg_left (hKW x) hmc.le
  have hWC1 : ∑ z, W x z * ‖d.C x z‖ ^ 2 ≤ mc * Real.sqrt KW := by
    simp only [dd_C_sq d hm hmass]
    calc ∑ z, W x z * (mc * d.P x z) = mc * ∑ z, W x z * d.P x z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ mc * Real.sqrt KW := mul_le_mul_of_nonneg_left hWP hmc.le
  have hsab : ∀ z, Real.sqrt (∑ j, ((d.u j z).im - (d.u j x).im) ^ 2) ≤
      2 * Real.sqrt (Cw * ε) := by
    intro z
    have h1 := dd_im_sq d hu z
    have h2 := dd_im_sq d hu x
    have hab : ∑ j, ((d.u j z).im - (d.u j x).im) ^ 2 ≤ 4 * (Cw * ε) := by
      calc ∑ j, ((d.u j z).im - (d.u j x).im) ^ 2 ≤
          ∑ j, (2 * (d.u j z).im ^ 2 + 2 * (d.u j x).im ^ 2) :=
            Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg ((d.u j z).im + (d.u j x).im)]
        _ ≤ 4 * (Cw * ε) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            linarith
    have : Real.sqrt (4 * (Cw * ε)) = 2 * Real.sqrt (Cw * ε) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [← this]; exact Real.sqrt_le_sqrt hab
  -- the decomposition `𝔪c_x L_j = Q_j + Q̄_j + R_j`
  set f : Site l → ℂ := fun z => (g z : ℂ) * conj (d.C x z) with hf
  set F : Site l → ℂ := d.C *ᵥ f with hF
  set Q : Site l → ℂ := fun j => ∑ z, (g z : ℂ) * conj (d.C x z) * d.Nxi j x z with hQ
  set R : Site l → ℂ := fun j => ∑ z, (g z : ℂ) *
    ((((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) * (d.C x z * conj (d.C x z))) with hR
  have hsplit : ∀ j, (mc : ℂ) * ∑ z, (g z : ℂ) * nP z j = (Q j + conj (Q j)) + R j := by
    intro j
    have e1 : (mc : ℂ) = (d.m : ℂ) * (d.mass x : ℂ) := by rw [hmcdef]; push_cast; ring
    rw [e1, Finset.mul_sum]
    simp only [hQ, hR, map_sum, map_mul, Complex.conj_ofReal, Complex.conj_conj,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [show (d.m : ℂ) * (d.mass x : ℂ) * ((g z : ℂ) * nP z j) =
      (g z : ℂ) * ((d.m : ℂ) * (d.mass x : ℂ) * nP z j) by ring, hn z j]
    ring
  have hQform : ∀ j, Q j = -∑ a, (d.C x a * F a) * d.ξ j a := by
    intro j
    simp only [hQ, hF, hf, RespData.Nxi, Matrix.neg_apply, dd_mdm, mulVec, dotProduct,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, mul_neg]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => by ring
  -- the `Q` part
  have hFf : ∑ z, ‖f z‖ ^ 2 ≤ mc * KW := by
    refine le_trans (Finset.sum_le_sum fun z _ => ?_) hWC
    rw [hf, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hg z) 2) (sq_nonneg _)
  have hF4 : ∑ a, ‖F a‖ ^ 4 / d.mass a ≤ Ac ^ 4 * (mc * KW) ^ 2 := by
    rw [← dd_wNorm4 hmass F]
    have h1 := hAc f
    have h2 : Ac * Real.sqrt (∑ z, ‖f z‖ ^ 2) ≤ Ac * Real.sqrt (mc * KW) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hFf) hAc0
    have h3 := pow_le_pow_left₀ (by
      unfold wNorm
      exact Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg
        (Real.rpow_nonneg (hmass a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _)
      (h1.trans h2) 4
    rw [mul_pow, show Real.sqrt (mc * KW) ^ 4 = (Real.sqrt (mc * KW) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (mul_nonneg hmc.le hK0)] at h3
    exact h3
  have hC4 : ∑ a, ‖d.C x a‖ ^ 4 / d.mass a ≤ mc ^ 2 * J0 := by
    have e : ∀ a, ‖d.C x a‖ ^ 4 / d.mass a = mc ^ 2 * (d.mass a * d.D x a ^ 2) := fun a => by
      have ha := (hmass a).ne'
      have hx := (hmass x).ne'
      have hm' := hm.ne'
      rw [show ‖d.C x a‖ ^ 4 = (‖d.C x a‖ ^ 2) ^ 2 by ring, RespData.D]
      field_simp
      rw [hmcdef]
      ring
    simp only [e, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hJ (sq_nonneg _)
  have hphi : ∑ a, ‖d.C x a * F a‖ ^ 2 / d.mass a ≤ mc ^ 2 * Ac ^ 2 * KW * Real.sqrt J0 := by
    have h := dd_cs (fun a => ‖d.C x a‖ ^ 2 / Real.sqrt (d.mass a))
      (fun a => ‖F a‖ ^ 2 / Real.sqrt (d.mass a))
    have e1 : ∀ a, ‖d.C x a‖ ^ 2 / Real.sqrt (d.mass a) * (‖F a‖ ^ 2 / Real.sqrt (d.mass a)) =
        ‖d.C x a * F a‖ ^ 2 / d.mass a := fun a => by
      rw [norm_mul, mul_pow, div_mul_div_comm, Real.mul_self_sqrt (hmass a).le]
    have e2 : ∀ (t : ℝ) a, (t ^ 2 / Real.sqrt (d.mass a)) ^ 2 = t ^ 4 / d.mass a := fun t a => by
      rw [div_pow, Real.sq_sqrt (hmass a).le]; ring
    simp only [e1, e2] at h
    refine h.trans ?_
    have h1 := Real.sqrt_le_sqrt hC4
    have h2 := Real.sqrt_le_sqrt hF4
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hmc.le] at h1
    rw [Real.sqrt_mul (by positivity), show Ac ^ 4 = (Ac ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (mul_nonneg hmc.le hK0)] at h2
    calc Real.sqrt (∑ a, ‖d.C x a‖ ^ 4 / d.mass a) * Real.sqrt (∑ a, ‖F a‖ ^ 4 / d.mass a)
        ≤ (mc * Real.sqrt J0) * (Ac ^ 2 * (mc * KW)) :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
      _ = mc ^ 2 * Ac ^ 2 * KW * Real.sqrt J0 := by ring
  set T := C₀ * mc * Ac * Real.sqrt KW * Real.sqrt (Real.sqrt J0) / Real.sqrt d.m with hT
  have hT0 : 0 ≤ T := by positivity
  have hQ2 : ∑ j, ‖Q j‖ ^ 2 ≤ 2 * T ^ 2 := by
    have h := dd_xi_pair d hm hmass hξ (fun a => d.C x a * F a)
    simp only [hQform, norm_neg]
    refine h.trans ?_
    have hT2 : T ^ 2 = C₀ ^ 2 / d.m * (mc ^ 2 * Ac ^ 2 * KW * Real.sqrt J0) := by
      rw [hT, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hK0,
        Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hm.le]
      ring
    rw [hT2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hphi
      (div_nonneg (sq_nonneg _) hm.le)) (by norm_num)
  have hQs : Real.sqrt (∑ j, ‖Q j + conj (Q j)‖ ^ 2) ≤ 4 * T := by
    have h1 : ∑ j, ‖Q j + conj (Q j)‖ ^ 2 ≤ ∑ j, 4 * ‖Q j‖ ^ 2 :=
      Finset.sum_le_sum fun j _ => by
        have := (norm_add_le (Q j) (conj (Q j))).trans (le_of_eq (by rw [Complex.norm_conj]))
        have h0 := norm_nonneg (Q j + conj (Q j))
        nlinarith
    rw [← Finset.mul_sum] at h1
    have h2 : ∑ j, ‖Q j + conj (Q j)‖ ^ 2 ≤ (4 * T) ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt h2).trans (le_of_eq (Real.sqrt_sq (by positivity)))
  -- the `R` part
  have hRs : Real.sqrt (∑ j, ‖R j‖ ^ 2) ≤ 2 * Real.sqrt (Cw * ε) * (mc * Real.sqrt KW) := by
    have h := dd_mink (Finset.univ : Finset (Site l)) (fun z j => (g z : ℂ) *
      ((((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) * (d.C x z * conj (d.C x z))))
    refine h.trans ?_
    have e : ∀ z, Real.sqrt (∑ j, ‖(g z : ℂ) * ((((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) *
        (d.C x z * conj (d.C x z)))‖ ^ 2) =
        |g z| * ‖d.C x z‖ ^ 2 * Real.sqrt (∑ j, ((d.u j z).im - (d.u j x).im) ^ 2) := fun z => by
      have e2 : ∀ j, ‖(g z : ℂ) * ((((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) *
          (d.C x z * conj (d.C x z)))‖ ^ 2 =
          (|g z| * ‖d.C x z‖ ^ 2) ^ 2 * ((d.u j z).im - (d.u j x).im) ^ 2 := fun j => by
        rw [dd_mconj, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]
        rw [mul_pow (|g z|), sq_abs]
        ring
      simp only [e2, ← Finset.mul_sum]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    simp only [e]
    calc ∑ z, |g z| * ‖d.C x z‖ ^ 2 * Real.sqrt (∑ j, ((d.u j z).im - (d.u j x).im) ^ 2)
        ≤ ∑ z, W x z * ‖d.C x z‖ ^ 2 * (2 * Real.sqrt (Cw * ε)) :=
          Finset.sum_le_sum fun z _ => mul_le_mul (mul_le_mul_of_nonneg_right (hg z)
            (sq_nonneg _)) (hsab z) (Real.sqrt_nonneg _) (mul_nonneg (hW0 x z) (sq_nonneg _))
      _ = 2 * Real.sqrt (Cw * ε) * ∑ z, W x z * ‖d.C x z‖ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hWC1 (by positivity)
  -- assembly
  have htot : mc * Real.sqrt (∑ j, ‖∑ z, (g z : ℂ) * nP z j‖ ^ 2) ≤
      4 * T + 2 * Real.sqrt (Cw * ε) * (mc * Real.sqrt KW) := by
    have e : mc * Real.sqrt (∑ j, ‖∑ z, (g z : ℂ) * nP z j‖ ^ 2) =
        Real.sqrt (∑ j, ‖(Q j + conj (Q j)) + R j‖ ^ 2) := by
      simp only [← hsplit]
      have e1 : ∀ j, ‖(mc : ℂ) * ∑ z, (g z : ℂ) * nP z j‖ ^ 2 =
          mc ^ 2 * ‖∑ z, (g z : ℂ) * nP z j‖ ^ 2 := fun j => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmc]; ring
      simp only [e1, ← Finset.mul_sum]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hmc.le]
    rw [e]
    exact (dd_mink2 _ _).trans (add_le_add hQs hRs)
  have hfin : mc * Real.sqrt (∑ j, ‖∑ z, (g z : ℂ) * nP z j‖ ^ 2) ≤
      mc * (4 * C₀ * Ac * Real.sqrt KW * Real.sqrt (Real.sqrt J0) / Real.sqrt d.m +
        2 * Real.sqrt KW * Real.sqrt (Cw * ε)) := by
    refine htot.trans (le_of_eq ?_)
    rw [hT]
    ring
  exact le_of_mul_le_mul_left hfin hmc

end Bounds

section Aux

open ComplexConjugate

private theorem dd_rpow4 {J : ℝ} (hJ : 0 ≤ J) : Real.sqrt (Real.sqrt J) = J ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hJ]
  norm_num

private theorem dd_Ac_nonneg {l : ℕ} [NeZero l] {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    {S : Matrix (Site l) (Site l) ℂ} {Ac : ℝ}
    (h : ∀ y, wNorm 4 c (S *ᵥ y) ≤ Ac * Real.sqrt (∑ x, ‖y x‖ ^ 2)) : 0 ≤ Ac := by
  have h1 := h (fun _ => 1)
  have h0 : 0 ≤ wNorm 4 c (S *ᵥ fun _ => 1) := by
    unfold wNorm
    exact Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg
      (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _
  have hpos : 0 < Real.sqrt (∑ x : Site l, ‖(1 : ℂ)‖ ^ 2) := by
    apply Real.sqrt_pos.2
    simp only [norm_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast Fintype.card_pos
  by_contra hA
  push Not at hA
  nlinarith

private theorem dd_ar1 {Cw sK sC K C₀ Lg s ε : ℝ} (hCw : 0 ≤ Cw) (hsK : 0 ≤ sK) (hsC : 0 ≤ sC)
    (hK : 0 ≤ K) (hC₀ : 0 ≤ C₀) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hL : 1 ≤ Lg) (hε : ε = s * s) :
    2 * sK * (Cw * Lg * s + Cw * s) + 2 * (Cw * Lg * s) * sK +
        (2 * C₀ + 1) * K * (sC * s) + 8 * C₀ * sK * (sC * s) + 2 * sK * (Cw * ε) ≤
      (6 * Cw * sK + (2 * C₀ + 1) * K * sC + 8 * C₀ * sK * sC + 2 * sK * Cw) * (Lg * s) := by
  have ht : s ≤ Lg * s := by nlinarith
  have hε' : ε ≤ Lg * s := by rw [hε]; nlinarith
  have a1 := mul_le_mul_of_nonneg_left ht (mul_nonneg hCw hsK)
  have a2 := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (2 * C₀ + 1) * K * sC)
  have a3 := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 8 * C₀ * sK * sC)
  have a4 := mul_le_mul_of_nonneg_left hε' (mul_nonneg hsK hCw)
  linear_combination 2 * a1 + a2 + a3 + 2 * a4

private theorem dd_ar2 {sK sC s C₀ X : ℝ} (hsK : 0 ≤ sK) (hsC : 0 ≤ sC) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hC₀ : 0 ≤ C₀) (hX : 0 ≤ X) :
    4 * C₀ * sK * X + 2 * sK * (sC * s) ≤ (4 * C₀ * sK + 2 * sK * sC) * (s + X) ∧
    4 * C₀ * sK + 2 * sK * (sC * s) ≤ 4 * C₀ * sK + 2 * sK * sC := by
  have b1 := mul_nonneg (mul_nonneg (mul_nonneg hC₀ hsK) hs0) (by norm_num : (0:ℝ) ≤ 4)
  have b2 := mul_nonneg (mul_nonneg (mul_nonneg hsK hsC) hX) (by norm_num : (0:ℝ) ≤ 2)
  have b3 := mul_le_mul_of_nonneg_left hs1 (mul_nonneg hsK hsC)
  constructor
  · nlinarith
  · nlinarith

private theorem dd_P_alg {ι : Type*} [Fintype ι] (Nn c P C Cb K Kb gP gc gC gCb vx vz : ℂ)
    (a b X Xb nP nc nC nCb : ι → ℂ) (_hc : c ≠ 0) (hNn : Nn ≠ 0)
    (hPc : Nn * P * c = C * Cb)
    (hnc : ∀ j, nc j = c * (2 * a j))
    (hgc : gc = c * (-1 + 2 * vx + ∑ j, a j ^ 2))
    (hnC : ∀ j, nC j = X j + (a j + b j) / 2 * C)
    (hnCb : ∀ j, nCb j = Xb j + (a j + b j) / 2 * Cb)
    (hgC : gC = -C + K + ((vx + vz) / 2 - (∑ j, (a j - b j) ^ 2) / 8) * C +
      (∑ j, (a j + b j) * X j) / 2)
    (hgCb : gCb = -Cb + Kb + ((vx + vz) / 2 - (∑ j, (a j - b j) ^ 2) / 8) * Cb +
      (∑ j, (a j + b j) * Xb j) / 2)
    (key1 : ∀ j, nP j * c + P * nc j = Nn⁻¹ * (nC j * Cb + C * nCb j))
    (key2 : gP * c + P * gc + ∑ j, nP j * nc j =
      Nn⁻¹ * (gC * Cb + C * gCb + ∑ j, nC j * nCb j)) :
    (∀ j, Nn * c * nP j = Cb * X j + C * Xb j + (b j - a j) * (C * Cb)) ∧
    Nn * c * (gP + P) = Cb * K + C * Kb + C * Cb * (vz - vx) +
      ∑ j, (X j * Xb j + (b j - a j) * (Cb * X j + C * Xb j) + C * Cb * (a j * (a j - b j))) := by
  have h1 : ∀ j, Nn * c * nP j = Cb * X j + C * Xb j + (b j - a j) * (C * Cb) := fun j => by
    have k : Nn * (nP j * c + P * nc j) = nC j * Cb + C * nCb j := by
      rw [key1 j, ← mul_assoc, mul_inv_cancel₀ hNn, one_mul]
    rw [hnc, hnC, hnCb] at k
    linear_combination k - 2 * a j * hPc
  refine ⟨h1, ?_⟩
  have k2 : Nn * (gP * c + P * gc + ∑ j, nP j * nc j) =
      gC * Cb + C * gCb + ∑ j, nC j * nCb j := by
    rw [key2, ← mul_assoc, mul_inv_cancel₀ hNn, one_mul]
  have r6 : Nn * ∑ j, nP j * nc j = ∑ j, (Cb * X j + C * Xb j + (b j - a j) * (C * Cb)) *
      (2 * a j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← h1 j, hnc]
    ring
  have r5 : ∑ j, nC j * nCb j = ∑ j, (X j + (a j + b j) / 2 * C) * (Xb j + (a j + b j) / 2 * Cb) :=
    Finset.sum_congr rfl fun j _ => by rw [hnC, hnCb]
  have rT : ∑ j, (X j * Xb j + (b j - a j) * (Cb * X j + C * Xb j) +
      C * Cb * (a j * (a j - b j))) =
      (∑ j, (X j + (a j + b j) / 2 * C) * (Xb j + (a j + b j) / 2 * Cb)) -
        (∑ j, (Cb * X j + C * Xb j + (b j - a j) * (C * Cb)) * (2 * a j)) +
        (Cb * (∑ j, (a j + b j) * X j) + C * ∑ j, (a j + b j) * Xb j) / 2 -
        C * Cb * (∑ j, (a j - b j) ^ 2) / 4 - C * Cb * ∑ j, a j ^ 2 := by
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hgc, hgC, hgCb, r5] at k2
  rw [rT]
  linear_combination k2 - r6 + (2 - 2 * vx - ∑ j, a j ^ 2) * hPc

end Aux

section Pow

variable {l : ℕ} [NeZero l] (P : Site l → Site l → ℝ)

private theorem dd_pow_succ (k : ℕ) (x z : Site l) :
    ((of P) ^ (k + 1)) x z = ∑ y, ((of P) ^ k) x y * P y z := by
  rw [pow_succ, Matrix.mul_apply]; rfl

private theorem dd_pow_zero (x z : Site l) : ((of P) ^ 0) x z = if x = z then 1 else 0 := by
  rw [pow_zero, Matrix.one_apply]

private theorem dd_pow_nonneg (hP : ∀ x z, 0 ≤ P x z) (k : ℕ) (x z : Site l) :
    0 ≤ ((of P) ^ k) x z := by
  induction k generalizing z with
  | zero => rw [dd_pow_zero]; split_ifs <;> norm_num
  | succ k ih => rw [dd_pow_succ]; exact Finset.sum_nonneg fun y _ => mul_nonneg (ih y) (hP y z)

private theorem dd_pow_row (hrow : ∀ x, ∑ z, P x z = 1) (k : ℕ) (x : Site l) :
    ∑ z, ((of P) ^ k) x z = 1 := by
  induction k with
  | zero => simp only [dd_pow_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  | succ k ih =>
    simp only [dd_pow_succ]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hrow, mul_one, ih]

private theorem dd_pow_P2 (k : ℕ) (x z : Site l) :
    ∑ y, ((of P) ^ k) x y * ∑ w, P y w * P w z = ((of P) ^ (k + 2)) x z := by
  rw [dd_pow_succ]
  simp only [dd_pow_succ, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ => by ring

variable {P} {W : Site l → Site l → ℝ} {K : ℝ}

private theorem dd_pow_moment (hP : ∀ x z, 0 ≤ P x z) (hW0 : ∀ x z, 0 ≤ W x z)
    (hWs : ∀ x y z, W x z ≤ W x y * W y z) (hWd : ∀ x, W x x = 1)
    (hK : ∀ y, ∑ z, W y z ^ 2 * P y z ≤ K) (k : ℕ) (x : Site l) :
    ∑ z, W x z ^ 2 * ((of P) ^ k) x z ≤ K ^ k := by
  induction k with
  | zero =>
    simp only [dd_pow_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, hWd]
    norm_num
  | succ k ih =>
    have hK0 : 0 ≤ K :=
      (Finset.sum_nonneg fun z _ => mul_nonneg (sq_nonneg _) (hP x z)).trans (hK x)
    calc ∑ z, W x z ^ 2 * ((of P) ^ (k + 1)) x z
        ≤ ∑ z, ∑ y, (W x y ^ 2 * ((of P) ^ k) x y) * (W y z ^ 2 * P y z) := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [dd_pow_succ, Finset.mul_sum]
          refine Finset.sum_le_sum fun y _ => ?_
          have h1 : W x z ^ 2 ≤ W x y ^ 2 * W y z ^ 2 := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (hW0 x z) (hWs x y z) 2
          have h2 := mul_nonneg (dd_pow_nonneg P hP k x y) (hP y z)
          nlinarith
      _ = ∑ y, (W x y ^ 2 * ((of P) ^ k) x y) * ∑ z, W y z ^ 2 * P y z := by
          rw [Finset.sum_comm]; simp only [Finset.mul_sum]
      _ ≤ ∑ y, (W x y ^ 2 * ((of P) ^ k) x y) * K := Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hK y) (mul_nonneg (sq_nonneg _) (dd_pow_nonneg P hP k x y))
      _ ≤ K ^ k * K := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right ih hK0
      _ = K ^ (k + 1) := by ring

private theorem dd_pow_first (hP : ∀ x z, 0 ≤ P x z) (hrow : ∀ x, ∑ z, P x z = 1)
    (hW0 : ∀ x z, 0 ≤ W x z) (hWs : ∀ x y z, W x z ≤ W x y * W y z) (hWd : ∀ x, W x x = 1)
    (hK : ∀ y, ∑ z, W y z ^ 2 * P y z ≤ K) (k : ℕ) (x : Site l) :
    ∑ z, W x z * ((of P) ^ k) x z ≤ Real.sqrt K ^ k := by
  have hK0 : 0 ≤ K :=
    (Finset.sum_nonneg fun z _ => mul_nonneg (sq_nonneg _) (hP x z)).trans (hK x)
  set Q := fun z => ((of P) ^ k) x z
  have hQ : ∀ z, 0 ≤ Q z := fun z => dd_pow_nonneg P hP k x z
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun z => W x z * Real.sqrt (Q z))
    (fun z => Real.sqrt (Q z))
  have e1 : ∀ z, W x z * Real.sqrt (Q z) * Real.sqrt (Q z) = W x z * Q z :=
    fun z => by rw [mul_assoc, Real.mul_self_sqrt (hQ z)]
  have e2 : ∀ z, (W x z * Real.sqrt (Q z)) ^ 2 = W x z ^ 2 * Q z := fun z => by
    rw [mul_pow, Real.sq_sqrt (hQ z)]
  have e3 : ∀ z, Real.sqrt (Q z) ^ 2 = Q z := fun z => Real.sq_sqrt (hQ z)
  simp only [e1, e2, e3, Q, dd_pow_row P hrow k x, Real.sqrt_one, mul_one] at h
  refine h.trans ((Real.sqrt_le_sqrt (dd_pow_moment hP hW0 hWs hWd hK k x)).trans (le_of_eq ?_))
  rw [Real.sqrt_eq_iff_mul_self_eq (pow_nonneg hK0 _) (pow_nonneg (Real.sqrt_nonneg _) _),
    ← mul_pow, Real.mul_self_sqrt hK0]

private theorem dd_test_P (hP : ∀ x z, 0 ≤ P x z) (hrow : ∀ x, ∑ z, P x z = 1)
    (hW0 : ∀ x z, 0 ≤ W x z) (hWs : ∀ x y z, W x z ≤ W x y * W y z) (hWd : ∀ x, W x x = 1)
    (hK : ∀ y, ∑ z, W y z ^ 2 * P y z ≤ K) {x : Site l} {g : Site l → ℝ} {lam : ℝ}
    (hl : 0 ≤ lam) (hg : ∀ z, |g z| ≤ lam * W x z) (y : Site l) :
    |∑ z, g z * P y z| ≤ lam * Real.sqrt K * W x y := by
  have h1 := dd_pow_first hP hrow hW0 hWs hWd hK 1 y
  simp only [pow_one, Matrix.of_apply] at h1
  calc |∑ z, g z * P y z| ≤ ∑ z, |g z| * P y z := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun z _ => by rw [abs_mul, abs_of_nonneg (hP y z)]
    _ ≤ ∑ z, lam * W x y * (W y z * P y z) := Finset.sum_le_sum fun z _ => by
        have := mul_le_mul_of_nonneg_left (hWs x y z) hl
        have h2 := mul_le_mul_of_nonneg_right ((hg z).trans this) (hP y z)
        linarith
    _ = lam * W x y * ∑ z, W y z * P y z := by rw [Finset.mul_sum]
    _ ≤ lam * W x y * Real.sqrt K := mul_le_mul_of_nonneg_left h1 (mul_nonneg hl (hW0 x y))
    _ = lam * Real.sqrt K * W x y := by ring

end Pow

section Moments

open Filter Topology ComplexConjugate

private theorem dd_sd_smul {l : ℕ} [NeZero l] (c : ℝ) (v : Site l → ℂ) :
    Real.sqrt (∑ i, ‖(c : ℂ) * v i‖ ^ 2) = |c| * Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_abs]

private theorem dd_sd_two {l : ℕ} [NeZero l] (a b : Site l → ℂ) {c e : ℝ} (hc : 0 ≤ c)
    (he : 0 ≤ e) :
    Real.sqrt (∑ i, ‖a i * (c : ℂ) + (e : ℂ) * b i‖ ^ 2) ≤
      c * Real.sqrt (∑ i, ‖a i‖ ^ 2) + e * Real.sqrt (∑ i, ‖b i‖ ^ 2) := by
  refine (dd_mink2 _ _).trans (le_of_eq ?_)
  have e1 : ∀ i, a i * (c : ℂ) = (c : ℂ) * a i := fun i => mul_comm _ _
  simp only [e1]
  rw [dd_sd_smul, dd_sd_smul, abs_of_nonneg hc, abs_of_nonneg he]

private theorem dd_E_step {l : ℕ} [NeZero l] (P : Site l → Site l → ℝ) (k : ℕ) (x z : Site l)
    (Ga : Site l → ℝ) (Gb : Site l → Site l → ℝ) (cr : ℝ) :
    (∑ y, (Ga y * P y z + ((of P) ^ k) x y * Gb y z)) + cr -
        (k + 1) * (((of P) ^ (k + 1 + 1)) x z - ((of P) ^ (k + 1)) x z) =
      (∑ y, (Ga y - k * (((of P) ^ (k + 1)) x y - ((of P) ^ k) x y)) * P y z) +
        (∑ y, ((of P) ^ k) x y * (Gb y z + P y z - ∑ w, P y w * P w z)) + cr := by
  have a1 : ∑ y, (Ga y - k * (((of P) ^ (k + 1)) x y - ((of P) ^ k) x y)) * P y z =
      (∑ y, Ga y * P y z) - k * ((∑ y, ((of P) ^ (k + 1)) x y * P y z) -
        ∑ y, ((of P) ^ k) x y * P y z) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have a2 : ∑ y, ((of P) ^ k) x y * (Gb y z + P y z - ∑ w, P y w * P w z) =
      (∑ y, ((of P) ^ k) x y * Gb y z) + (∑ y, ((of P) ^ k) x y * P y z) -
        ∑ y, ((of P) ^ k) x y * ∑ w, P y w * P w z := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [a1, a2, Finset.sum_add_distrib, dd_pow_P2, ← dd_pow_succ, ← dd_pow_succ]
  ring

private theorem dd_cross {l : ℕ} [NeZero l] (g : Site l → ℝ) (a : Site l → Site l → ℂ)
    (b : Site l → Site l → Site l → ℂ) :
    ∑ z, (g z : ℂ) * ∑ y, ∑ i, a y i * b y z i = ∑ y, ∑ i, a y i * ∑ z, (g z : ℂ) * b y z i := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ => by ring

private theorem dd_cross_le {l : ℕ} [NeZero l] (a c : Site l → Site l → ℂ) :
    ‖∑ y, ∑ i, a y i * c y i‖ ≤
      ∑ y, Real.sqrt (∑ i, ‖a y i‖ ^ 2) * Real.sqrt (∑ i, ‖c y i‖ ^ 2) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- The inductive estimates for the drift and the noise of the entries of `P^k`. -/
private theorem dd_mom_est {l : ℕ} [NeZero l] {P W : Site l → Site l → ℝ} {K Q η η3 : ℝ}
    (hP : ∀ x z, 0 ≤ P x z) (hrow : ∀ x, ∑ z, P x z = 1)
    (hW0 : ∀ x z, 0 ≤ W x z) (hWs : ∀ x y z, W x z ≤ W x y * W y z) (hWd : ∀ x, W x x = 1)
    (hK : ∀ y, ∑ z, W y z ^ 2 * P y z ≤ K) (hQ1 : 1 ≤ Q) (hQK : Real.sqrt K ≤ Q)
    (hη3 : 0 ≤ η3) (hη : η3 ≤ η)
    (nB : Site l → Site l → Site l → ℂ) (gB : Site l → Site l → ℂ)
    (L1 : ∀ y (g : Site l → ℝ) lam, 0 ≤ lam → (∀ z, |g z| ≤ lam * W y z) →
      |∑ z, g z * ((gB y z).re + P y z - ∑ w, P y w * P w z)| ≤ lam * Q * η)
    (L2 : ∀ y, ∑ z, W y z * Real.sqrt (∑ i, ‖nB y z i‖ ^ 2) ≤ Q)
    (L3 : ∀ y (g : Site l → ℝ) lam, 0 ≤ lam → (∀ z, |g z| ≤ lam * W y z) →
      Real.sqrt (∑ i, ‖∑ z, (g z : ℂ) * nB y z i‖ ^ 2) ≤ lam * Q * η3)
    (nA : ℕ → Site l → Site l → Site l → ℂ) (gA : ℕ → Site l → Site l → ℂ)
    (h0n : ∀ x z i, nA 0 x z i = 0) (h0g : ∀ x z, gA 0 x z = 0)
    (hsn : ∀ k x z i, nA (k + 1) x z i =
      ∑ y, (nA k x y i * (P y z : ℂ) + (((of P) ^ k) x y : ℂ) * nB y z i))
    (hsg : ∀ k x z, gA (k + 1) x z =
      ∑ y, (gA k x y * (P y z : ℂ) + (((of P) ^ k) x y : ℂ) * gB y z +
        ∑ i, nA k x y i * nB y z i)) (k : ℕ) :
    (∀ x, ∑ y, W x y * Real.sqrt (∑ i, ‖nA k x y i‖ ^ 2) ≤ k * Q ^ k) ∧
    (∀ x (g : Site l → ℝ) lam, 0 ≤ lam → (∀ z, |g z| ≤ lam * W x z) →
      Real.sqrt (∑ i, ‖∑ z, (g z : ℂ) * nA k x z i‖ ^ 2) ≤ lam * (k * Q ^ k) * η3) ∧
    (∀ x (g : Site l → ℝ) lam, 0 ≤ lam → (∀ z, |g z| ≤ lam * W x z) →
      |∑ z, g z * ((gA k x z).re - k * (((of P) ^ (k + 1)) x z - ((of P) ^ k) x z))| ≤
        lam * (k ^ 2 * Q ^ k) * η) := by
  have hK0 : 0 ≤ K :=
    (Finset.sum_nonneg fun z _ => mul_nonneg (sq_nonneg _) (hP 0 z)).trans (hK 0)
  have hsK := Real.sqrt_nonneg K
  have hQ0 : 0 ≤ Q := by linarith
  have hfirst : ∀ k x, ∑ y, W x y * ((of P) ^ k) x y ≤ Q ^ k := fun k x =>
    (dd_pow_first hP hrow hW0 hWs hWd hK k x).trans (pow_le_pow_left₀ hsK hQK k)
  have hPk := dd_pow_nonneg P hP
  have hWW : ∀ x y z, W x z * P y z ≤ W x y * (W y z * P y z) := fun x y z => by
    have := mul_le_mul_of_nonneg_right (hWs x y z) (hP y z); linarith
  have hrowW : ∀ x y, ∑ z, W x z * P y z ≤ Real.sqrt K * W x y := fun x y => by
    have h := dd_test_P hP hrow hW0 hWs hWd hK (g := W x) (lam := 1) zero_le_one
      (fun z => by rw [abs_of_nonneg (hW0 x z), one_mul]) y
    rw [one_mul] at h
    exact (le_abs_self _).trans h
  have hgy : ∀ x (g : Site l → ℝ) lam, 0 ≤ lam → (∀ z, |g z| ≤ lam * W x z) →
      ∀ y z, |g z| ≤ (lam * W x y) * W y z := fun x g lam hl hg y z => by
    have := mul_le_mul_of_nonneg_left (hWs x y z) hl
    linarith [hg z]
  induction k with
  | zero =>
    refine ⟨fun x => ?_, fun x g lam hl hg => ?_, fun x g lam hl hg => ?_⟩
    · simp [h0n]
    · simp [h0n]
    · simp [h0g]
  | succ k ih =>
    obtain ⟨iD, iN, iG⟩ := ih
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    refine ⟨fun x => ?_, fun x g lam hl hg => ?_, fun x g lam hl hg => ?_⟩
    · -- the weighted noise of a row of `P^{k+1}`
      have hpt : ∀ z, Real.sqrt (∑ i, ‖nA (k + 1) x z i‖ ^ 2) ≤
          ∑ y, (P y z * Real.sqrt (∑ i, ‖nA k x y i‖ ^ 2) +
            ((of P) ^ k) x y * Real.sqrt (∑ i, ‖nB y z i‖ ^ 2)) := fun z => by
        simp only [hsn]
        refine (dd_mink Finset.univ _).trans (Finset.sum_le_sum fun y _ => ?_)
        exact dd_sd_two _ _ (hP y z) (hPk k x y)
      calc ∑ z, W x z * Real.sqrt (∑ i, ‖nA (k + 1) x z i‖ ^ 2)
          ≤ ∑ z, W x z * ∑ y, (P y z * Real.sqrt (∑ i, ‖nA k x y i‖ ^ 2) +
            ((of P) ^ k) x y * Real.sqrt (∑ i, ‖nB y z i‖ ^ 2)) :=
            Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (hW0 x z)
        _ = ∑ y, (Real.sqrt (∑ i, ‖nA k x y i‖ ^ 2) * (∑ z, W x z * P y z) +
            ((of P) ^ k) x y * ∑ z, W x z * Real.sqrt (∑ i, ‖nB y z i‖ ^ 2)) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
        _ ≤ ∑ y, (Real.sqrt (∑ i, ‖nA k x y i‖ ^ 2) * (Real.sqrt K * W x y) +
            ((of P) ^ k) x y * (W x y * Q)) := by
            refine Finset.sum_le_sum fun y _ => add_le_add
              (mul_le_mul_of_nonneg_left (hrowW x y) (Real.sqrt_nonneg _))
              (mul_le_mul_of_nonneg_left ?_ (hPk k x y))
            calc ∑ z, W x z * Real.sqrt (∑ i, ‖nB y z i‖ ^ 2)
                ≤ ∑ z, W x y * (W y z * Real.sqrt (∑ i, ‖nB y z i‖ ^ 2)) :=
                  Finset.sum_le_sum fun z _ => by
                    have := mul_le_mul_of_nonneg_right (hWs x y z) (Real.sqrt_nonneg
                      (∑ i, ‖nB y z i‖ ^ 2))
                    linarith
              _ = W x y * ∑ z, W y z * Real.sqrt (∑ i, ‖nB y z i‖ ^ 2) := by rw [Finset.mul_sum]
              _ ≤ W x y * Q := mul_le_mul_of_nonneg_left (L2 y) (hW0 x y)
        _ = Real.sqrt K * (∑ y, W x y * Real.sqrt (∑ i, ‖nA k x y i‖ ^ 2)) +
            Q * ∑ y, W x y * ((of P) ^ k) x y := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun y _ => by ring
        _ ≤ Q * (k * Q ^ k) + Q * Q ^ k := add_le_add
            (mul_le_mul hQK (iD x) (Finset.sum_nonneg fun y _ =>
              mul_nonneg (hW0 x y) (Real.sqrt_nonneg _)) hQ0)
            (mul_le_mul_of_nonneg_left (hfirst k x) hQ0)
        _ = ((k + 1 : ℕ) : ℝ) * Q ^ (k + 1) := by push_cast; ring
    · -- the tested noise of a row of `P^{k+1}`
      set h : Site l → ℝ := fun y => ∑ z, g z * P y z with hh
      have hhb : ∀ y, |h y| ≤ (lam * Real.sqrt K) * W x y := fun y =>
        dd_test_P hP hrow hW0 hWs hWd hK hl hg y
      have e : ∀ i, ∑ z, (g z : ℂ) * nA (k + 1) x z i =
          (∑ y, (h y : ℂ) * nA k x y i) +
            ∑ y, (((of P) ^ k) x y : ℂ) * ∑ z, (g z : ℂ) * nB y z i := fun i => by
        simp only [hsn, hh, Finset.mul_sum, ← Finset.sum_add_distrib]
        push_cast
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
      simp only [e]
      refine (dd_mink2 _ _).trans ?_
      have t1 := iN x h (lam * Real.sqrt K) (mul_nonneg hl hsK) hhb
      have t2 : Real.sqrt (∑ i, ‖∑ y, (((of P) ^ k) x y : ℂ) * ∑ z, (g z : ℂ) * nB y z i‖ ^ 2) ≤
          lam * Q * η3 * Q ^ k := by
        refine (dd_mink Finset.univ _).trans ?_
        simp only [dd_sd_smul, abs_of_nonneg (hPk k x _)]
        calc ∑ y, ((of P) ^ k) x y * Real.sqrt (∑ i, ‖∑ z, (g z : ℂ) * nB y z i‖ ^ 2)
            ≤ ∑ y, ((of P) ^ k) x y * ((lam * W x y) * Q * η3) :=
              Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
                (L3 y g _ (mul_nonneg hl (hW0 x y)) (hgy x g lam hl hg y)) (hPk k x y)
          _ = lam * Q * η3 * ∑ y, W x y * ((of P) ^ k) x y := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
          _ ≤ lam * Q * η3 * Q ^ k :=
              mul_le_mul_of_nonneg_left (hfirst k x) (by positivity)
      have t3 : lam * Real.sqrt K * (k * Q ^ k) * η3 ≤ lam * Q * (k * Q ^ k) * η3 := by
        have := mul_le_mul_of_nonneg_left hQK hl
        have h2 : 0 ≤ (k * Q ^ k) * η3 := by positivity
        nlinarith
      calc _ ≤ lam * Real.sqrt K * (k * Q ^ k) * η3 + lam * Q * η3 * Q ^ k := add_le_add t1 t2
        _ ≤ lam * Q * (k * Q ^ k) * η3 + lam * Q * η3 * Q ^ k := by linarith
        _ = lam * (((k + 1 : ℕ) : ℝ) * Q ^ (k + 1)) * η3 := by push_cast; ring
    · -- the tested drift of a row of `P^{k+1}`
      set h : Site l → ℝ := fun y => ∑ z, g z * P y z with hh
      have hhb : ∀ y, |h y| ≤ (lam * Real.sqrt K) * W x y := fun y =>
        dd_test_P hP hrow hW0 hWs hWd hK hl hg y
      set Ek : Site l → ℝ := fun y => (gA k x y).re - k * (((of P) ^ (k + 1)) x y -
        ((of P) ^ k) x y) with hEk
      set R : Site l → Site l → ℝ := fun y z => (gB y z).re + P y z - ∑ w, P y w * P w z with hR
      set cr : Site l → ℂ := fun z => ∑ y, ∑ i, nA k x y i * nB y z i with hcr
      have hpt : ∀ z, (gA (k + 1) x z).re - ((k + 1 : ℕ) : ℝ) *
          (((of P) ^ (k + 1 + 1)) x z - ((of P) ^ (k + 1)) x z) =
          (∑ y, Ek y * P y z) + (∑ y, ((of P) ^ k) x y * R y z) + (cr z).re := fun z => by
        have hre : (gA (k + 1) x z).re = (∑ y, ((gA k x y).re * P y z +
            ((of P) ^ k) x y * (gB y z).re)) + (cr z).re := by
          rw [hsg, Complex.re_sum, hcr, Complex.re_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun y _ => by
            simp only [Complex.add_re, Complex.re_mul_ofReal, Complex.re_ofReal_mul,
              Complex.re_sum]
        rw [hre]
        push_cast
        exact dd_E_step P k x z (fun y => (gA k x y).re) (fun y z => (gB y z).re) (cr z).re
      have e : ∑ z, g z * ((gA (k + 1) x z).re - ((k + 1 : ℕ) : ℝ) *
          (((of P) ^ (k + 1 + 1)) x z - ((of P) ^ (k + 1)) x z)) =
          (∑ y, h y * Ek y) + (∑ y, ((of P) ^ k) x y * (∑ z, g z * R y z)) +
            (∑ y, ∑ i, nA k x y i * ∑ z, (g z : ℂ) * nB y z i).re := by
        have hc : ∑ z, g z * (cr z).re =
            (∑ y, ∑ i, nA k x y i * ∑ z, (g z : ℂ) * nB y z i).re := by
          rw [← dd_cross, Complex.re_sum]
          exact Finset.sum_congr rfl fun z _ => by rw [Complex.re_ofReal_mul]
        simp only [hpt, mul_add, Finset.sum_add_distrib]
        rw [hc]
        simp only [hh, Finset.mul_sum, Finset.sum_mul]
        congr 1
        congr 1
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
      rw [e]
      have t1 := iG x h (lam * Real.sqrt K) (mul_nonneg hl hsK) hhb
      have t2 : |∑ y, ((of P) ^ k) x y * ∑ z, g z * R y z| ≤ lam * Q * η * Q ^ k := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ y, |((of P) ^ k) x y * ∑ z, g z * R y z|
            ≤ ∑ y, ((of P) ^ k) x y * ((lam * W x y) * Q * η) :=
              Finset.sum_le_sum fun y _ => by
                rw [abs_mul, abs_of_nonneg (hPk k x y)]
                exact mul_le_mul_of_nonneg_left
                  (L1 y g _ (mul_nonneg hl (hW0 x y)) (hgy x g lam hl hg y)) (hPk k x y)
          _ = lam * Q * η * ∑ y, W x y * ((of P) ^ k) x y := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
          _ ≤ lam * Q * η * Q ^ k :=
              mul_le_mul_of_nonneg_left (hfirst k x) (by have := hη3.trans hη; positivity)
      have t3 : |(∑ y, ∑ i, nA k x y i * ∑ z, (g z : ℂ) * nB y z i).re| ≤
          lam * Q * η * (k * Q ^ k) := by
        refine (Complex.abs_re_le_norm _).trans ((dd_cross_le _ _).trans ?_)
        calc ∑ y, Real.sqrt (∑ i, ‖nA k x y i‖ ^ 2) *
              Real.sqrt (∑ i, ‖∑ z, (g z : ℂ) * nB y z i‖ ^ 2)
            ≤ ∑ y, Real.sqrt (∑ i, ‖nA k x y i‖ ^ 2) * ((lam * W x y) * Q * η) :=
              Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
                ((L3 y g _ (mul_nonneg hl (hW0 x y)) (hgy x g lam hl hg y)).trans
                  (mul_le_mul_of_nonneg_left hη (by have := hW0 x y; positivity)))
                (Real.sqrt_nonneg _)
          _ = lam * Q * η * ∑ y, W x y * Real.sqrt (∑ i, ‖nA k x y i‖ ^ 2) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
          _ ≤ lam * Q * η * (k * Q ^ k) :=
              mul_le_mul_of_nonneg_left (iD x) (by have := hη3.trans hη; positivity)
      have hη0 : 0 ≤ η := hη3.trans hη
      have t4 : lam * Real.sqrt K * (k ^ 2 * Q ^ k) * η ≤ lam * Q * (k ^ 2 * Q ^ k) * η := by
        have := mul_le_mul_of_nonneg_left hQK hl
        have h2 : 0 ≤ (k ^ 2 * Q ^ k) * η := by positivity
        nlinarith
      have hfin : |∑ y, h y * Ek y| + |∑ y, ((of P) ^ k) x y * ∑ z, g z * R y z| +
          |(∑ y, ∑ i, nA k x y i * ∑ z, (g z : ℂ) * nB y z i).re| ≤
          lam * ((((k + 1 : ℕ) : ℝ)) ^ 2 * Q ^ (k + 1)) * η := by
        have h5 : lam * Q * (k ^ 2 * Q ^ k) * η + lam * Q * η * Q ^ k +
            lam * Q * η * (k * Q ^ k) ≤ lam * ((((k + 1 : ℕ) : ℝ)) ^ 2 * Q ^ (k + 1)) * η := by
          have h6 : 0 ≤ lam * Q * η * Q ^ k * k := by positivity
          have h7 : lam * ((((k + 1 : ℕ) : ℝ)) ^ 2 * Q ^ (k + 1)) * η -
              (lam * Q * (k ^ 2 * Q ^ k) * η + lam * Q * η * Q ^ k +
                lam * Q * η * (k * Q ^ k)) = lam * Q * η * Q ^ k * k := by
            push_cast; ring
          linarith
        linarith
      exact (abs_add_three _ _ _).trans hfin

/-- The noise coefficients and the generator of `∑_z F_z h_z(s)` with `h_z` depending only on the
time `s`. -/
private theorem dd_gen_frozen {l : ℕ} [NeZero l] {γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (F : Site l → (Site l → ℝ) × ℝ → ℂ) (hF : ∀ z, ContDiffAt ℝ 2 (F z) p)
    (h : Site l → ℝ → ℝ) (h' : Site l → ℝ) (hh : ∀ z, HasDerivAt (h z) (h' z) p.2) :
    (∀ i, noiseCoef γ (fun p' => ∑ z, F z p' * ((h z p'.2 : ℝ) : ℂ)) p i =
      ∑ z, noiseCoef γ (F z) p i * (h z p.2 : ℂ)) ∧
    gen γ (fun p' => ∑ z, F z p' * ((h z p'.2 : ℝ) : ℂ)) p =
      ∑ z, (gen γ (F z) p * (h z p.2 : ℂ) + F z p * (h' z : ℂ)) := by
  set Vf : (Site l → ℝ) × ℝ → ℂ := fun p' => ∑ z, F z p' * ((h z p'.2 : ℝ) : ℂ) with hVf
  set G : (Site l → ℝ) × ℝ → ℂ := fun p' => ∑ z, (h z p.2 : ℂ) * F z p' with hG
  have hGr := dd_sum_rule (γ := γ) Finset.univ (F := fun z p' => (h z p.2 : ℂ) * F z p')
    (p := p) (fun z => contDiffAt_const.mul (hF z))
  have hsm := fun z => dd_smul_rule hγ (h z p.2 : ℂ) (hF z)
  have hfun : (fun Z => Vf (Z, p.2)) = fun Z => G (Z, p.2) := funext fun Z => by
    simp only [hVf, hG]
    exact Finset.sum_congr rfl fun z _ => mul_comm _ _
  have hsG : HasDerivAt (fun s => G (p.1, s))
      (∑ z, (h z p.2 : ℂ) * deriv (fun s => F z (p.1, s)) p.2) p.2 :=
    HasDerivAt.fun_sum fun z _ => (dd_hasDeriv_s (hF z)).const_mul _
  have hsV : HasDerivAt (fun s => Vf (p.1, s))
      (∑ z, (deriv (fun s => F z (p.1, s)) p.2 * (h z p.2 : ℂ) + F z (p.1, p.2) * (h' z : ℂ)))
      p.2 :=
    HasDerivAt.fun_sum fun z _ => (dd_hasDeriv_s (hF z)).mul (hh z).ofReal_comp
  refine ⟨fun i => ?_, ?_⟩
  · have e : noiseCoef γ Vf p i = noiseCoef γ G p i := by rw [noiseCoef, noiseCoef, hfun]
    rw [e, hGr.1 i]
    exact Finset.sum_congr rfl fun z _ => by rw [(hsm z).1 i]; ring
  · have e : gen γ Vf p = gen γ G p - deriv (fun s => G (p.1, s)) p.2 +
        deriv (fun s => Vf (p.1, s)) p.2 := by
      rw [gen, gen, hfun]; ring
    rw [e, hGr.2, hsG.deriv, hsV.deriv, Prod.mk.eta]
    simp only [(hsm _).2]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring

/-- The noise coefficients and the generator of the entries of `P^k` for a matrix `P` whose
entries are `C²` at the state. -/
private theorem dd_Fk {l : ℕ} [NeZero l] {γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (Pr : (Site l → ℝ) × ℝ → Site l → Site l → ℝ)
    (hPs : ∀ y z, ContDiffAt ℝ 2 (fun p' => ((Pr p' y z : ℝ) : ℂ)) p) :
    (∀ k x z, ContDiffAt ℝ 2 (fun p' => ((((of (Pr p')) ^ k) x z : ℝ) : ℂ)) p) ∧
    (∀ x z i, noiseCoef γ (fun p' => ((((of (Pr p')) ^ 0) x z : ℝ) : ℂ)) p i = 0) ∧
    (∀ x z, gen γ (fun p' => ((((of (Pr p')) ^ 0) x z : ℝ) : ℂ)) p = 0) ∧
    ∀ k x z,
      (∀ i, noiseCoef γ (fun p' => ((((of (Pr p')) ^ (k + 1)) x z : ℝ) : ℂ)) p i =
        ∑ y, (noiseCoef γ (fun p' => ((((of (Pr p')) ^ k) x y : ℝ) : ℂ)) p i * (Pr p y z : ℂ) +
          ((((of (Pr p)) ^ k) x y : ℝ) : ℂ) * noiseCoef γ (fun p' => ((Pr p' y z : ℝ) : ℂ)) p i)) ∧
      gen γ (fun p' => ((((of (Pr p')) ^ (k + 1)) x z : ℝ) : ℂ)) p =
        ∑ y, (gen γ (fun p' => ((((of (Pr p')) ^ k) x y : ℝ) : ℂ)) p * (Pr p y z : ℂ) +
          ((((of (Pr p)) ^ k) x y : ℝ) : ℂ) * gen γ (fun p' => ((Pr p' y z : ℝ) : ℂ)) p +
          ∑ i, noiseCoef γ (fun p' => ((((of (Pr p')) ^ k) x y : ℝ) : ℂ)) p i *
            noiseCoef γ (fun p' => ((Pr p' y z : ℝ) : ℂ)) p i) := by
  have hfun0 : ∀ x z, (fun p' => ((((of (Pr p')) ^ 0) x z : ℝ) : ℂ)) =
      fun _ => (((if x = z then 1 else 0 : ℝ)) : ℂ) := fun x z => funext fun p' => by
    rw [dd_pow_zero]
  have hfun : ∀ k x z, (fun p' => ((((of (Pr p')) ^ (k + 1)) x z : ℝ) : ℂ)) =
      fun p' => ∑ y, ((((of (Pr p')) ^ k) x y : ℝ) : ℂ) * ((Pr p' y z : ℝ) : ℂ) :=
    fun k x z => funext fun p' => by rw [dd_pow_succ]; push_cast; rfl
  have hsm : ∀ k x z, ContDiffAt ℝ 2 (fun p' => ((((of (Pr p')) ^ k) x z : ℝ) : ℂ)) p := by
    intro k
    induction k with
    | zero => intro x z; rw [hfun0]; exact contDiffAt_const
    | succ k ih =>
      intro x z; rw [hfun]
      exact ContDiffAt.sum fun y _ => (ih x y).mul (hPs y z)
  refine ⟨hsm, fun x z i => ?_, fun x z => ?_, fun k x z => ?_⟩
  · rw [hfun0]; exact (dd_const_rule γ _ p).1 i
  · rw [hfun0]; exact (dd_const_rule γ _ p).2
  · rw [hfun]
    have hS := dd_sum_rule (γ := γ) Finset.univ
      (F := fun y p' => ((((of (Pr p')) ^ k) x y : ℝ) : ℂ) * ((Pr p' y z : ℝ) : ℂ)) (p := p)
      (fun y => (hsm k x y).mul (hPs y z))
    have hpr := fun y => gen_prod_rule hγ (hsm k x y) (hPs y z)
    refine ⟨fun i => ?_, ?_⟩
    · rw [hS.1 i]
      exact Finset.sum_congr rfl fun y _ => by rw [(hpr y).1 i]
    · rw [hS.2]
      exact Finset.sum_congr rfl fun y _ => by rw [(hpr y).2]

end Moments

/-! ### The noise and drift of `𝒫` along a base branch -/

section Jets

variable {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}

open Filter Topology ComplexConjugate

/-- The mass of the base data as a complex function of the state. -/
private theorem dd_mass_fun {E γ Y : ℝ} (hγ : γ ≠ 0) (hY : Y ≠ 0)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (a : Site l) :
    (fun p' => (((baseBranch H0 E γ Y ν p').mass a : ℝ) : ℂ)) = fun p' =>
      ((((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) * ((γ * Y : ℝ) : ℂ)) *
        ((((baseBranch H0 E γ Y ν p').y a : ℝ) : ℂ) *
          (((baseBranch H0 E γ Y ν p').y a : ℝ) : ℂ)) := by
  funext p'
  have hm : (baseBranch H0 E γ Y ν p').m = 1 / (γ * Y) := rfl
  have e : (baseBranch H0 E γ Y ν p').mass a = (baseBranch H0 E γ Y ν p').β * (γ * Y) *
      ((baseBranch H0 E γ Y ν p').y a * (baseBranch H0 E γ Y ν p').y a) := by
    rw [RespData.mass, RespData.h, hm]
    field_simp
  rw [e]
  push_cast
  ring

/-- The noise and drift of `𝒫_xz` on a base branch, multiplied by `𝔪 c_x`, and its
smoothness. -/
private theorem dd_P_jets {E γ Y a C₀ M : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState' H0 E γ Y a C₀ M ν U p) {d : RespData l}
    (hd : baseBranch H0 E γ Y ν p = d) (x z : Site l) :
    ContDiffAt ℝ 2 (fun p' => (((baseBranch H0 E γ Y ν p').P x z : ℝ) : ℂ)) p ∧
    (∀ j, (d.m : ℂ) * (d.mass x : ℂ) *
        noiseCoef γ (fun p' => (((baseBranch H0 E γ Y ν p').P x z : ℝ) : ℂ)) p j =
      conj (d.C x z) * d.Nxi j x z + d.C x z * conj (d.Nxi j x z) +
        (((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) * (d.C x z * conj (d.C x z))) ∧
    (d.m : ℂ) * (d.mass x : ℂ) *
        (gen γ (fun p' => (((baseBranch H0 E γ Y ν p').P x z : ℝ) : ℂ)) p + (d.P x z : ℂ)) =
      conj (d.C x z) * (d.C * d.Vc * d.C) x z + d.C x z * conj ((d.C * d.Vc * d.C) x z) +
        d.C x z * conj (d.C x z) * (((d.v z).im : ℂ) - ((d.v x).im : ℂ)) +
        ∑ j, (d.Nxi j x z * conj (d.Nxi j x z) +
          (((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) *
            (conj (d.C x z) * d.Nxi j x z + d.C x z * conj (d.Nxi j x z)) +
          d.C x z * conj (d.C x z) *
            (((d.u j x).im : ℂ) * (((d.u j x).im : ℂ) - ((d.u j z).im : ℂ)))) := by
  have hst' := hst
  obtain ⟨hRS, hγ, hY, -, hν, hp, -, -⟩ := hst'
  obtain ⟨hCs, -, hys, hβs⟩ := loc_smooth (E := E) hγ hY hν hp
  have hm : ∀ p', (baseBranch H0 E γ Y ν p').m = 1 / (γ * Y) := fun _ => rfl
  have hm0 : 0 < 1 / (γ * Y) := by positivity
  have hpos : ∀ p' ∈ U, ∀ b, 0 < (baseBranch H0 E γ Y ν p').mass b := by
    intro p' hp' b
    obtain ⟨-, -, hy⟩ := loc_wardU (E := E) hRS hγ hY hν hp'
    have hβ : 0 < (baseBranch H0 E γ Y ν p').β := by
      change 0 < Y ^ 2 * remVar γ p'.2
      exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
    rw [RespData.mass, RespData.h, hm]
    exact mul_pos (div_pos hβ hm0) (pow_pos (hy b) 2)
  have hmassS : ∀ b, ContDiffAt ℝ 2
      (fun p' => (((baseBranch H0 E γ Y ν p').mass b : ℝ) : ℂ)) p := fun b => by
    rw [dd_mass_fun hγ.ne' hY.ne']
    exact (hβs.mul contDiffAt_const).mul ((hys b).mul (hys b))
  have hmass0 : ∀ b, (((baseBranch H0 E γ Y ν p).mass b : ℝ) : ℂ) ≠ 0 := fun b =>
    Complex.ofReal_ne_zero.mpr (hpos p hp b).ne'
  have hC := hCs x z
  have hCc : ContDiffAt ℝ 2 (fun p' => conj ((baseBranch H0 E γ Y ν p').C x z)) p :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp p hC
  have hCC := hC.mul hCc
  -- `𝒫 c_x = γY·C·C̄` near `p`
  have hev : (fun p' => (((baseBranch H0 E γ Y ν p').P x z : ℝ) : ℂ) *
      (((baseBranch H0 E γ Y ν p').mass x : ℝ) : ℂ)) =ᶠ[𝓝 p]
      fun p' => ((γ * Y : ℝ) : ℂ) * ((baseBranch H0 E γ Y ν p').C x z *
        conj ((baseBranch H0 E γ Y ν p').C x z)) := by
    filter_upwards [hν.1.mem_nhds hp] with p' hp'
    have hx := hpos p' hp' x
    have hz := hpos p' hp' z
    rw [Complex.mul_conj', ← Complex.ofReal_pow]
    have e : (baseBranch H0 E γ Y ν p').P x z * (baseBranch H0 E γ Y ν p').mass x =
        γ * Y * ‖(baseBranch H0 E γ Y ν p').C x z‖ ^ 2 := by
      rw [RespData.P, RespData.D, hm]
      have := hx.ne'
      have := hz.ne'
      field_simp
    exact_mod_cast e
  have hPsm : ContDiffAt ℝ 2 (fun p' => (((baseBranch H0 E γ Y ν p').P x z : ℝ) : ℂ)) p := by
    have h1 : ContDiffAt ℝ 2 (fun p' => (((γ * Y : ℝ) : ℂ) * ((baseBranch H0 E γ Y ν p').C x z *
        conj ((baseBranch H0 E γ Y ν p').C x z))) *
        ((((baseBranch H0 E γ Y ν p').mass x : ℝ) : ℂ))⁻¹) p :=
      (contDiffAt_const.mul hCC).mul ((hmassS x).inv (hmass0 x))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hev, hν.1.mem_nhds hp] with p' h2 hp'
    rw [← h2, mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hpos p' hp' x).ne'),
      mul_one]
  refine ⟨hPsm, ?_⟩
  have hR := fun j => loc_resp hst j x z
  have hRx := fun j => loc_resp hst j x x
  have hRz := fun j => loc_resp hst j z z
  -- the jets of the mass
  have hF1 : ContDiffAt ℝ 2 (fun p' => (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) *
      ((γ * Y : ℝ) : ℂ)) p := hβs.mul contDiffAt_const
  have hF2 : ContDiffAt ℝ 2 (fun p' => (((baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ) *
      (((baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ)) p := (hys x).mul (hys x)
  have hb := gen_prod_rule hγ hβs (contDiffAt_const (c := ((γ * Y : ℝ) : ℂ)))
  have hyy := gen_prod_rule hγ (hys x) (hys x)
  have hmm := gen_prod_rule hγ hF1 hF2
  have hcst := dd_const_rule γ ((γ * Y : ℝ) : ℂ) p
  have hmf := dd_mass_fun (H0 := H0) (E := E) hγ.ne' hY.ne' ν x
  have hmv : (((baseBranch H0 E γ Y ν p).mass x : ℝ) : ℂ) =
      (((baseBranch H0 E γ Y ν p).β : ℝ) : ℂ) * ((γ * Y : ℝ) : ℂ) *
        ((((baseBranch H0 E γ Y ν p).y x : ℝ) : ℂ) *
          (((baseBranch H0 E γ Y ν p).y x : ℝ) : ℂ)) := congrFun hmf p
  have hnm : ∀ j, noiseCoef γ (fun p' => (((baseBranch H0 E γ Y ν p').mass x : ℝ) : ℂ)) p j =
      (((baseBranch H0 E γ Y ν p).mass x : ℝ) : ℂ) *
        (2 * ((((baseBranch H0 E γ Y ν p).u j x).im : ℝ) : ℂ)) := by
    intro j
    rw [hmv, hmf, hmm.1 j, hb.1 j, hyy.1 j, (hRx j).1, (hRx j).2.2.1, hcst.1 j]
    push_cast
    ring
  have hgm : gen γ (fun p' => (((baseBranch H0 E γ Y ν p').mass x : ℝ) : ℂ)) p =
      (((baseBranch H0 E γ Y ν p).mass x : ℝ) : ℂ) *
        (-1 + 2 * ((((baseBranch H0 E γ Y ν p).v x).im : ℝ) : ℂ) +
          ∑ j, ((((baseBranch H0 E γ Y ν p).u j x).im : ℝ) : ℂ) ^ 2) := by
    have hnb : ∀ j, noiseCoef γ (fun p' => (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) *
        ((γ * Y : ℝ) : ℂ)) p j = 0 := fun j => by
      rw [hb.1 j, (hRx j).2.2.1, hcst.1 j]
      ring
    have hsum : ∑ j, noiseCoef γ (fun p' => (((baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ)) p j *
        noiseCoef γ (fun p' => (((baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ)) p j =
        (((baseBranch H0 E γ Y ν p).y x : ℝ) : ℂ) ^ 2 *
          ∑ j, ((((baseBranch H0 E γ Y ν p).u j x).im : ℝ) : ℂ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(hRx j).1]
      push_cast
      ring
    rw [hmv, hmf, hmm.2, hb.2, hyy.2, hsum, (hRx 0).2.1, (hRx 0).2.2.2.1, hcst.2]
    simp only [hnb, hcst.1, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
    push_cast
    ring
  subst hd
  set d := baseBranch H0 E γ Y ν p with hd
  have hdm : (d.m : ℂ)⁻¹ = ((γ * Y : ℝ) : ℂ) := by
    have : d.m = 1 / (γ * Y) := rfl
    rw [this]
    push_cast
    field_simp
  have hdm0 : (d.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm0.ne'
  have hS1 := gen_prod_rule hγ hC hCc
  have hS2 := dd_conj_rule γ hC
  have hK := dd_smul_rule hγ ((γ * Y : ℝ) : ℂ) hCC
  have hPr := gen_prod_rule hγ hPsm (hmassS x)
  have hPc : (d.m : ℂ) * (d.P x z : ℂ) * (d.mass x : ℂ) = d.C x z * conj (d.C x z) := by
    have h1 := hev.eq_of_nhds
    simp only [← hd] at h1
    rw [mul_assoc, h1, ← hdm, ← mul_assoc, mul_inv_cancel₀ hdm0, one_mul]
  have alg := dd_P_alg (d.m : ℂ) (d.mass x : ℂ) (d.P x z : ℂ) (d.C x z) (conj (d.C x z))
    ((d.C * d.Vc * d.C) x z) (conj ((d.C * d.Vc * d.C) x z))
    (gen γ (fun p' => (((baseBranch H0 E γ Y ν p').P x z : ℝ) : ℂ)) p)
    (gen γ (fun p' => (((baseBranch H0 E γ Y ν p').mass x : ℝ) : ℂ)) p)
    (gen γ (fun p' => (baseBranch H0 E γ Y ν p').C x z) p)
    (conj (gen γ (fun p' => (baseBranch H0 E γ Y ν p').C x z) p))
    ((d.v x).im : ℂ) ((d.v z).im : ℂ) (fun j => ((d.u j x).im : ℂ)) (fun j => ((d.u j z).im : ℂ))
    (fun j => d.Nxi j x z) (fun j => conj (d.Nxi j x z))
    (fun j => noiseCoef γ (fun p' => (((baseBranch H0 E γ Y ν p').P x z : ℝ) : ℂ)) p j)
    (fun j => noiseCoef γ (fun p' => (((baseBranch H0 E γ Y ν p').mass x : ℝ) : ℂ)) p j)
    (fun j => noiseCoef γ (fun p' => (baseBranch H0 E γ Y ν p').C x z) p j)
    (fun j => conj (noiseCoef γ (fun p' => (baseBranch H0 E γ Y ν p').C x z) p j))
    (hmass0 x) hdm0 hPc
    (fun j => hnm j)
    hgm
    (fun j => by rw [(hR j).2.2.2.2.1]; push_cast; ring)
    (fun j => by
      rw [(hR j).2.2.2.2.1]
      simp only [map_add, map_mul, Complex.conj_ofReal]
      push_cast; ring)
    (by rw [(hR 0).2.2.2.2.2]; push_cast; ring)
    (by
      rw [(hR 0).2.2.2.2.2]
      simp only [map_add, map_mul, map_neg, map_div₀, map_sum, Complex.conj_ofReal,
        map_ofNat]
      push_cast; ring)
    (fun j => by
      rw [hdm, ← hPr.1 j, loc_nz_congr γ hev j, hK.1 j, hS1.1 j, hS2.1 j])
    (by
      rw [hdm, ← hPr.2, loc_gen_congr γ hev, hK.2, hS1.2, hS2.2]
      simp only [hS2.1]
      rfl)
  exact ⟨fun j => by simpa using alg.1 j, by simpa using alg.2⟩

end Jets

/-! ### The drift and the noise of the moments -/

section Coeff

open Filter Topology ComplexConjugate

variable {l : ℕ} [NeZero l]

/-- The three bounds of (8.5) for `𝒫` at a state, from the Ward identities, the bounds (8.1)–(8.2)
and the noise and drift `gP`, `nP` of `𝒫`: the drift error and the noise in the weighted row
norm, and the noise tested against functions bounded by the weight. -/
private theorem dd_Pbounds (d : RespData l) {C₀ Cw Ac KW Lg Q s T : ℝ}
    {W : Site l → Site l → ℝ} (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    (hsym : ∀ a b, d.C b a = d.C a b) (hop : OpNormLe d.C 1)
    (hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a) (hdet : IsUnit (1 - d.Qd).det)
    (hC0 : 0 ≤ C₀) (hCw : 0 ≤ Cw)
    (hξ : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 →
      ∑ x, d.mass x * ‖∑ j, (θ j : ℂ) * d.ξ j x‖ ^ 2 ≤ C₀ ^ 2 / d.m)
    (hε0 : 0 ≤ d.J 0 / d.m) (hJ0 : 0 ≤ d.J 0) (hs : s = Real.sqrt (d.J 0 / d.m)) (hs1 : s ≤ 1)
    (hu : ∀ y, ∑ j, ‖d.u j y‖ ^ 2 ≤ Cw * (d.J 0 / d.m)) (hv : ∀ y, ‖d.v y‖ ≤ Cw * Lg * s)
    (hB : OpNormLe d.B (Cw * s)) (hL1 : 1 ≤ Lg) (hW0 : ∀ x z, 0 ≤ W x z)
    (hKW : ∀ y, ∑ z, W y z ^ 2 * d.P y z ≤ |KW|) (hAc0 : 0 ≤ Ac)
    (hAc : ∀ y, wNorm 4 d.mass (d.C *ᵥ y) ≤ Ac * Real.sqrt (∑ x, ‖y x‖ ^ 2))
    (hJx : ∀ x, ∑ b, d.mass b * d.D x b ^ 2 ≤ d.J 0)
    (hT : T = Ac * d.J 0 ^ (1 / 4 : ℝ) / Real.sqrt d.m)
    (hWs : ∀ x y z, W x z ≤ W x y * W y z)
    (hQ1 : 6 * Cw * Real.sqrt |KW| + (2 * C₀ + 1) * |KW| * Real.sqrt Cw +
      8 * C₀ * Real.sqrt |KW| * Real.sqrt Cw + 2 * Real.sqrt |KW| * Cw ≤ Q)
    (hQ2 : 4 * C₀ * Real.sqrt |KW| + 2 * Real.sqrt |KW| * Real.sqrt Cw ≤ Q)
    (gP : Site l → Site l → ℂ) (nP : Site l → Site l → Site l → ℂ)
    (hn : ∀ x z j, (d.m : ℂ) * (d.mass x : ℂ) * nP x z j =
      conj (d.C x z) * d.Nxi j x z + d.C x z * conj (d.Nxi j x z) +
        (((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) * (d.C x z * conj (d.C x z)))
    (hg : ∀ x z, (d.m : ℂ) * (d.mass x : ℂ) * (gP x z + (d.P x z : ℂ)) =
      conj (d.C x z) * (d.C * d.Vc * d.C) x z + d.C x z * conj ((d.C * d.Vc * d.C) x z) +
        d.C x z * conj (d.C x z) * (((d.v z).im : ℂ) - ((d.v x).im : ℂ)) +
        ∑ j, (d.Nxi j x z * conj (d.Nxi j x z) +
          (((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) *
            (conj (d.C x z) * d.Nxi j x z + d.C x z * conj (d.Nxi j x z)) +
          d.C x z * conj (d.C x z) *
            (((d.u j x).im : ℂ) * (((d.u j x).im : ℂ) - ((d.u j z).im : ℂ))))) :
    (∀ y (g : Site l → ℝ) lam, 0 ≤ lam → (∀ z, |g z| ≤ lam * W y z) →
      |∑ z, g z * ((gP y z).re + d.P y z - ∑ w, d.P y w * d.P w z)| ≤
        lam * Q * (Lg * s + T)) ∧
    (∀ y, ∑ z, W y z * Real.sqrt (∑ i, ‖nP y z i‖ ^ 2) ≤ Q) ∧
    (∀ y (g : Site l → ℝ) lam, 0 ≤ lam → (∀ z, |g z| ≤ lam * W y z) →
      Real.sqrt (∑ i, ‖∑ z, (g z : ℂ) * nP y z i‖ ^ 2) ≤ lam * Q * (s + T)) := by
  have hsK : 0 ≤ Real.sqrt |KW| := Real.sqrt_nonneg _
  have hsC : 0 ≤ Real.sqrt Cw := Real.sqrt_nonneg _
  have hK0 : 0 ≤ |KW| := abs_nonneg _
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hT0 : 0 ≤ T := by
    have := Real.rpow_nonneg hJ0 (1 / 4 : ℝ)
    rw [hT]
    positivity
  have hss : d.J 0 / d.m = s * s := by
    rw [hs, Real.mul_self_sqrt hε0]
  have hCwe : 0 ≤ Cw * (d.J 0 / d.m) := mul_nonneg hCw hε0
  have hsCe : Real.sqrt (Cw * (d.J 0 / d.m)) = Real.sqrt Cw * s := by
    rw [hs, Real.sqrt_mul hCw]
  have hQ0 : 0 ≤ Q := le_trans (by positivity) hQ2
  have hLs0 : 0 ≤ Lg * s := mul_nonneg (by linarith) hs0
  have hLs : s ≤ Lg * s := le_mul_of_one_le_left hs0 hL1
  have hK2n : 0 ≤ 4 * C₀ * Real.sqrt |KW| + 2 * Real.sqrt |KW| * Real.sqrt Cw := by positivity
  refine ⟨fun y g lam hl hgz => ?_, fun y => ?_, fun y g lam hl hgz => ?_⟩
  · have hl1 : ∑ z, W y z * |(gP y z).re + d.P y z - ∑ w, d.P y w * d.P w z| ≤
        (6 * Cw * Real.sqrt |KW| + (2 * C₀ + 1) * |KW| * Real.sqrt Cw +
          8 * C₀ * Real.sqrt |KW| * Real.sqrt Cw + 2 * Real.sqrt |KW| * Cw) * (Lg * s) := by
      have h := dd_line1 d hm hmass hsym hop hrow hdet hC0 hξ hCwe hu hv hB
        (mul_nonneg hCw hs0) hW0 hWs hKW y _ fun z => hg y z
      rw [hsCe] at h
      exact h.trans (dd_ar1 hCw hsK hsC hK0 hC0 hs0 hs1 hL1 hss)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ z, |g z * ((gP y z).re + d.P y z - ∑ w, d.P y w * d.P w z)|
        ≤ ∑ z, lam * (W y z * |(gP y z).re + d.P y z - ∑ w, d.P y w * d.P w z|) :=
          Finset.sum_le_sum fun z _ => by
            rw [abs_mul, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hgz z) (abs_nonneg _)
      _ = lam * ∑ z, W y z * |(gP y z).re + d.P y z - ∑ w, d.P y w * d.P w z| := by
          rw [Finset.mul_sum]
      _ ≤ lam * (Q * (Lg * s + T)) :=
          mul_le_mul_of_nonneg_left (hl1.trans
            (mul_le_mul hQ1 (le_add_of_nonneg_right hT0) hLs0 hQ0)) hl
      _ = lam * Q * (Lg * s + T) := (mul_assoc _ _ _).symm
  · have h := dd_line2 d hm hmass hrow hC0 hξ hCwe hu hW0 hKW y _ fun z i => hn y z i
    rw [hsCe] at h
    exact h.trans (((dd_ar2 hsK hsC hs0 hs1 hC0 le_rfl).2).trans hQ2)
  · have hl3 : ∀ g : Site l → ℝ, (∀ z, |g z| ≤ W y z) →
        Real.sqrt (∑ i, ‖∑ z, (g z : ℂ) * nP y z i‖ ^ 2) ≤ Q * (s + T) := by
      intro g hgz
      have h := dd_line3 d hm hmass hrow hC0 hξ hCwe hu hW0 hKW hAc0 hAc y (hJx y) _
        (fun z i => hn y z i) g hgz
      rw [hsCe, dd_rpow4 hJ0] at h
      have e1 : 4 * C₀ * Ac * Real.sqrt |KW| * d.J 0 ^ (1 / 4 : ℝ) / Real.sqrt d.m =
          4 * C₀ * Real.sqrt |KW| * T := by
        rw [hT]
        ring
      rw [e1] at h
      exact h.trans (((dd_ar2 hsK hsC hs0 hs1 hC0 hT0).1).trans
        (mul_le_mul_of_nonneg_right hQ2 (add_nonneg hs0 hT0)))
    rcases hl.lt_or_eq with hl' | hl'
    · have h := hl3 (fun z => g z / lam) fun z => by
        rw [abs_div, abs_of_pos hl', div_le_iff₀ hl', mul_comm]
        exact hgz z
      have e : ∀ i, ∑ z, ((g z / lam : ℝ) : ℂ) * nP y z i =
          ((1 / lam : ℝ) : ℂ) * ∑ z, (g z : ℂ) * nP y z i := fun i => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by push_cast; ring
      simp only [e, dd_sd_smul, abs_of_pos (one_div_pos.2 hl')] at h
      rw [one_div, inv_mul_le_iff₀ hl', ← mul_assoc] at h
      exact h
    · subst hl'
      have hg0 : ∀ z, g z = 0 := fun z => abs_nonpos_iff.1 (by simpa using hgz z)
      simp [hg0]

/-- The drift and the noise of the moments `∑_z (𝒫^j)_xz h_z(s)` with `h_z' = −κh_z`, from the
bounds of `𝒫`: the drift is `−(j + κ)V_j + jV_{j+1}` up to `j²Q^jη` and the noise is at most
`jQ^jη₃`. -/
private theorem dd_moments {γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (Pr : (Site l → ℝ) × ℝ → Site l → Site l → ℝ)
    (hPs : ∀ y z, ContDiffAt ℝ 2 (fun p' => ((Pr p' y z : ℝ) : ℂ)) p)
    {W : Site l → Site l → ℝ} {K Q η η3 κ : ℝ} (hP : ∀ x z, 0 ≤ Pr p x z)
    (hrow : ∀ x, ∑ z, Pr p x z = 1) (hW0 : ∀ x z, 0 ≤ W x z)
    (hWs : ∀ x y z, W x z ≤ W x y * W y z) (hWd : ∀ x, W x x = 1)
    (hK : ∀ y, ∑ z, W y z ^ 2 * Pr p y z ≤ K) (hQ1 : 1 ≤ Q) (hQK : Real.sqrt K ≤ Q)
    (hη3 : 0 ≤ η3) (hη : η3 ≤ η)
    (L1 : ∀ y (g : Site l → ℝ) lam, 0 ≤ lam → (∀ z, |g z| ≤ lam * W y z) →
      |∑ z, g z * ((gen γ (fun p' => ((Pr p' y z : ℝ) : ℂ)) p).re + Pr p y z -
        ∑ w, Pr p y w * Pr p w z)| ≤ lam * Q * η)
    (L2 : ∀ y, ∑ z, W y z *
      Real.sqrt (∑ i, ‖noiseCoef γ (fun p' => ((Pr p' y z : ℝ) : ℂ)) p i‖ ^ 2) ≤ Q)
    (L3 : ∀ y (g : Site l → ℝ) lam, 0 ≤ lam → (∀ z, |g z| ≤ lam * W y z) →
      Real.sqrt (∑ i, ‖∑ z, (g z : ℂ) * noiseCoef γ (fun p' => ((Pr p' y z : ℝ) : ℂ)) p i‖ ^ 2) ≤
        lam * Q * η3)
    (j : ℕ) (x : Site l) (h : Site l → ℝ → ℝ)
    (hderiv : ∀ z, HasDerivAt (h z) (-κ * h z p.2) p.2) (hh0 : ∀ z, 0 ≤ h z p.2)
    (hhW : ∀ z, h z p.2 ≤ W x z) (V : ℕ → ℝ)
    (hV : ∀ k, V k = ∑ z, ((of (Pr p)) ^ k) x z * h z p.2) :
    ‖gen γ (fun p' => ∑ z, ((((of (Pr p')) ^ j) x z : ℝ) : ℂ) * ((h z p'.2 : ℝ) : ℂ)) p -
        ((-((j : ℝ) + κ) * V j + j * V (j + 1) : ℝ) : ℂ)‖ ≤ j ^ 2 * Q ^ j * η ∧
      Real.sqrt (∑ i, ‖noiseCoef γ
        (fun p' => ∑ z, ((((of (Pr p')) ^ j) x z : ℝ) : ℂ) * ((h z p'.2 : ℝ) : ℂ)) p i‖ ^ 2) ≤
        j * Q ^ j * η3 := by
  obtain ⟨hFs, h0n, h0g, hstep⟩ := dd_Fk hγ Pr hPs
  obtain ⟨F, hF⟩ : ∃ F : ℕ → Site l → Site l → (Site l → ℝ) × ℝ → ℂ,
      F = fun k a b p' => ((((of (Pr p')) ^ k) a b : ℝ) : ℂ) := ⟨_, rfl⟩
  have eF : ∀ k a b, (fun p' => ((((of (Pr p')) ^ k) a b : ℝ) : ℂ)) = F k a b := fun k a b => by
    rw [hF]
  simp only [eF] at hFs h0n h0g hstep ⊢
  obtain ⟨-, eN, eG⟩ := dd_mom_est (P := Pr p) hP hrow hW0 hWs hWd hK hQ1 hQK hη3 hη _ _ L1 L2 L3
    (fun k a b i => noiseCoef γ (F k a b) p i) (fun k a b => gen γ (F k a b) p)
    h0n h0g (fun k a b i => (hstep k a b).1 i) (fun k a b => (hstep k a b).2) j
  have hfr := dd_gen_frozen hγ (p := p) (F j x) (fun z => hFs j x z) h _ hderiv
  have hreal : ∀ z, gen γ (F j x z) p = (((gen γ (F j x z) p).re : ℝ) : ℂ) := fun z => by
    have e : (fun p' => conj (F j x z p')) = F j x z := by
      rw [hF]
      funext p'
      exact Complex.conj_ofReal _
    have h1 := (dd_conj_rule γ (hFs j x z)).2
    rw [e] at h1
    exact (Complex.conj_eq_iff_re.1 h1.symm).symm
  have hFp : ∀ z, F j x z p = ((((of (Pr p)) ^ j) x z : ℝ) : ℂ) := fun z => by rw [hF]
  have hg : ∀ z, |h z p.2| ≤ 1 * W x z := fun z => by
    rw [one_mul, abs_of_nonneg (hh0 z)]
    exact hhW z
  have eS : (fun p' => ∑ z, ((((of (Pr p')) ^ j) x z : ℝ) : ℂ) * ((h z p'.2 : ℝ) : ℂ)) =
      fun p' => ∑ z, F j x z p' * ((h z p'.2 : ℝ) : ℂ) := by
    funext p'
    rw [hF]
  rw [eS]
  refine ⟨?_, ?_⟩
  · have e1 := eG x (fun z => h z p.2) 1 zero_le_one hg
    have e2 : gen γ (fun p' => ∑ z, F j x z p' * ((h z p'.2 : ℝ) : ℂ)) p -
        ((-((j : ℝ) + κ) * V j + j * V (j + 1) : ℝ) : ℂ) =
        ((∑ z, h z p.2 * ((gen γ (F j x z) p).re -
          j * (((of (Pr p)) ^ (j + 1)) x z - ((of (Pr p)) ^ j) x z)) : ℝ) : ℂ) := by
      rw [hfr.2, hV, hV, Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hFp]
      conv_lhs => rw [hreal z]
      push_cast
      ring
    rw [e2, Complex.norm_real, Real.norm_eq_abs]
    refine e1.trans (le_of_eq ?_)
    ring
  · have e1 := eN x (fun z => h z p.2) 1 zero_le_one hg
    have e3 : ∀ i, noiseCoef γ (fun p' => ∑ z, F j x z p' * ((h z p'.2 : ℝ) : ℂ)) p i =
        ∑ z, (h z p.2 : ℂ) * noiseCoef γ (F j x z) p i := fun i => by
      rw [hfr.1 i]
      exact Finset.sum_congr rfl fun z _ => mul_comm _ _
    simp only [e3]
    refine e1.trans (le_of_eq ?_)
    ring

/-- (14.10) [wa:displacement] of §14.4 along a base branch at frozen `R`, for which
`∂_s log(ℓ_sR) = 1/2` and `m₀∂_s log(ℓ_sR) = 200`: the drift of `V_j` is
`−(j + 200)V_j + jV_{j+1}` up to `C_*((1 + log M)√ε + 𝒜J₀^{1/4}/√K)` and its noise has standard
deviation at most `C_*(√ε + 𝒜J₀^{1/4}/√K)`, `ε = J₀/K`, where `𝒜` bounds `‖C‖_{2→4,c}` and
`K_W` bounds `sup_x ∑_z (1 + r_xz)^{800}𝒫_xz`. The base form of the displacement moments
of §8.2. -/
theorem displacementDrift_coeff (C₀ a KW : ℝ) (j : ℕ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) (hj : 1 ≤ j) :
    ∃ Cst : ℝ, 0 < Cst ∧
    ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y M R Ac : ℝ)
      (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ),
    0 < R → BranchState' H0 E γ Y a C₀ M ν U p →
    let D : (Site l → ℝ) × ℝ → RespData l := baseBranch H0 E γ Y ν
    let e := Ac * (D p).J 0 ^ (1 / 4 : ℝ) / Real.sqrt (D p).m
    (D p).J 0 ≤ (D p).m →
    (∀ x, ∑ z, (1 + rDist (D p) R x z) ^ (800 : ℕ) * (D p).P x z ≤ KW) →
    (∀ v : Site l → ℂ, wNorm 4 (D p).mass ((D p).C *ᵥ v) ≤ Ac * Real.sqrt (∑ x, ‖v x‖ ^ 2)) →
    ∀ x,
      ‖genM γ (fun p' => displacementDrift_obs R j (D p')) p x x -
          ((-((j : ℝ) + 200) * displacementDrift_V R j (D p) x +
            j * displacementDrift_V R (j + 1) (D p) x : ℝ) : ℂ)‖ ≤
        Cst * ((1 + Real.log M) * Real.sqrt ((D p).J 0 / (D p).m) + e) ∧
      ∑ y, ‖noiseM γ (fun p' => displacementDrift_obs R j (D p')) p y x x‖ ^ 2 ≤
        (Cst * (Real.sqrt ((D p).J 0 / (D p).m) + e)) ^ 2 := by
  obtain ⟨CW, hCW, hF⟩ := loc_facts C₀ a hC₀ ha
  obtain ⟨Cv, hCv, hI⟩ := warm_inverse C₀ a hC₀ ha
  obtain ⟨Cw, hCwdef⟩ : ∃ Cw, Cw = CW + Cv := ⟨_, rfl⟩
  have hCw : 0 < Cw := by rw [hCwdef]; positivity
  have hsK : 0 ≤ Real.sqrt |KW| := Real.sqrt_nonneg _
  have hC0 : 0 ≤ C₀ := by linarith
  obtain ⟨K1, hK1⟩ : ∃ K1, K1 = 6 * Cw * Real.sqrt |KW| + (2 * C₀ + 1) * |KW| * Real.sqrt Cw +
    8 * C₀ * Real.sqrt |KW| * Real.sqrt Cw + 2 * Real.sqrt |KW| * Cw := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K2, K2 = 4 * C₀ * Real.sqrt |KW| + 2 * Real.sqrt |KW| * Real.sqrt Cw :=
    ⟨_, rfl⟩
  have hK1n : 0 ≤ K1 := by rw [hK1]; positivity
  have hK2n : 0 ≤ K2 := by rw [hK2]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Real.sqrt |KW| + (K1 + K2 + 1) + 1 := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by linarith
  have hQK : Real.sqrt |KW| ≤ Q := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  have hQ1' : K1 ≤ Q := by linarith
  have hQ2' : K2 ≤ Q := by linarith
  rw [hK1] at hQ1'
  rw [hK2] at hQ2'
  refine ⟨j ^ 2 * Q ^ j + j * Q ^ j + 1, by positivity, ?_⟩
  intro l _ H0 E γ Y M R Ac ν U p hR hst D e₀ hJm hKW hAc x
  obtain ⟨hRS, hγ, hY, hM, hν, hp, hinv, hsize⟩ := id hst
  obtain ⟨d, hd⟩ : ∃ d, baseBranch H0 E γ Y ν p = d := ⟨_, rfl⟩
  have hDp : D p = d := hd
  have he : e₀ = Ac * d.J 0 ^ (1 / 4 : ℝ) / Real.sqrt d.m := by rw [← hDp]
  rw [hDp] at hJm hKW hAc ⊢
  obtain ⟨hm, hmass, hsym, hop, -, hrow, hdet, -, hu, hB, -, -, hε0⟩ := hF l H0 E γ Y M ν U p hst
  rw [hd] at hm hmass hsym hop hrow hdet hu hB hε0
  obtain ⟨hH, hHr, hroot, hG⟩ := dd_root (γ := γ) (ν := ν) hRS hY (hν.2.2 p hp)
  rw [hd] at hroot hG
  have hβ : 0 < d.β := by
    rw [← hd]
    exact mul_pos (pow_pos hY 2) (mul_pos hγ (Real.exp_pos _))
  have hinv' : InvBound d C₀ := hd ▸ hinv
  have hsize' : PolySize d M a := hd ▸ hsize
  obtain ⟨-, hξ, -, -, -, hv, -⟩ := hI l _ _ M d hH hHr hβ hm hM hroot hG hinv' hsize'
  have hJx : ∀ x, ∑ b, d.mass b * d.D x b ^ 2 ≤ d.J 0 := fun x => by
    have h := le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove x
    simpa [RespData.J] using h
  have hJ0 : 0 ≤ d.J 0 :=
    (Finset.sum_nonneg fun b _ => mul_nonneg (hmass b).le (sq_nonneg _)).trans (hJx x)
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (d.J 0 / d.m) := ⟨_, rfl⟩
  obtain ⟨Lg, hLg⟩ : ∃ Lg, Lg = 1 + Real.log M := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = Ac * d.J 0 ^ (1 / 4 : ℝ) / Real.sqrt d.m := ⟨_, rfl⟩
  have hAc0 : 0 ≤ Ac := dd_Ac_nonneg hmass hAc
  have hT0 : 0 ≤ T := by
    have := Real.rpow_nonneg hJ0 (1 / 4 : ℝ)
    rw [hT]
    positivity
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := hs ▸ Real.sqrt_le_one.mpr ((div_le_one hm).2 hJm)
  have hL1 : 1 ≤ Lg := by
    have := Real.log_pos hM
    rw [hLg]
    linarith
  have hu' : ∀ y, ∑ i, ‖d.u i y‖ ^ 2 ≤ Cw * (d.J 0 / d.m) := fun y =>
    (hu y).trans (mul_le_mul_of_nonneg_right (by linarith) hε0)
  have hv' : ∀ y, ‖d.v y‖ ≤ Cw * Lg * s := fun y => by
    refine (hv y).trans ?_
    rw [← hLg, ← hs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hs0
  have hB' : OpNormLe d.B (Cw * s) := fun f => by
    refine (hB f).trans (mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun a _ => sq_nonneg _))
    rw [← hs]
    exact pow_le_pow_left₀ (mul_nonneg hCW.le hs0)
      (mul_le_mul_of_nonneg_right (by linarith) hs0) 2
  -- the frozen weight
  have hh0 : 0 < d.h := div_pos hβ hm
  have hsh : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh0
  obtain ⟨ar, harr⟩ : ∃ ar, ar = R / Real.sqrt d.h := ⟨_, rfl⟩
  have har : 0 < ar := harr ▸ div_pos hR hsh
  have hrd : ∀ x z : Site l, rDist d R x z = (torusDist x z : ℝ) / ar := fun x z => by
    rw [rDist, RespData.rho, harr]
    field_simp
  obtain ⟨W, hW⟩ : ∃ W : Site l → Site l → ℝ, W = fun x z =>
      (1 + (torusDist x z : ℝ) / ar) ^ 400 := ⟨_, rfl⟩
  have hW0 : ∀ x z, 0 ≤ W x z := fun x z => by rw [hW]; positivity
  have hWs : ∀ x y z, W x z ≤ W x y * W y z := fun x y z => by
    rw [hW]
    exact dd_weight_sub har 400 x y z
  have hWd : ∀ x, W x x = 1 := fun x => by simp [hW, dd_dist_self]
  have hP := dd_P_nonneg d hm hmass
  have hPr := dd_P_row d hm hmass hrow
  have hKW' : ∀ y, ∑ z, W y z ^ 2 * d.P y z ≤ |KW| := fun y => by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun z _ => ?_) ((hKW y).trans (le_abs_self _))
    rw [hW]
    simp only
    rw [hrd, ← pow_mul]
  have hjet := fun y z => dd_P_jets hst hd y z
  obtain ⟨Pr, hPrdef⟩ : ∃ Pr : (Site l → ℝ) × ℝ → Site l → Site l → ℝ,
      Pr = fun p' y z => (baseBranch H0 E γ Y ν p').P y z := ⟨_, rfl⟩
  have ePr : ∀ y z, (fun p' => (((baseBranch H0 E γ Y ν p').P y z : ℝ) : ℂ)) =
      fun p' => ((Pr p' y z : ℝ) : ℂ) := fun y z => by rw [hPrdef]
  have ePr0 : Pr p = d.P := by
    rw [hPrdef, ← hd]
  have hjs : ∀ y z, ContDiffAt ℝ 2 (fun p' => ((Pr p' y z : ℝ) : ℂ)) p := fun y z => by
    rw [← ePr]
    exact (hjet y z).1
  have B := dd_Pbounds d (C₀ := C₀) (Cw := Cw) (Ac := Ac) (KW := KW) (Lg := Lg) (Q := Q) (s := s)
    (T := T) (W := W) hm hmass hsym hop hrow hdet hC0 hCw.le hξ hε0 hJ0 hs hs1 hu' hv' hB' hL1
    hW0 hKW' hAc0 hAc hJx hT hWs hQ1' hQ2'
    (fun y z => gen γ (fun p' => ((Pr p' y z : ℝ) : ℂ)) p)
    (fun y z i => noiseCoef γ (fun p' => ((Pr p' y z : ℝ) : ℂ)) p i)
    (fun y z i => by
      rw [← ePr]
      exact (hjet y z).2.1 i)
    (fun y z => by
      rw [← ePr]
      exact (hjet y z).2.2)
  -- the moments at frozen `R`
  obtain ⟨h, hhdef⟩ : ∃ h : Site l → ℝ → ℝ, h = fun z t =>
      ((torusDist x z : ℝ) / R) ^ 400 * (Y ^ 3 * γ * (γ * Real.exp (-t))) ^ 200 := ⟨_, rfl⟩
  have hrh : ∀ (p' : (Site l → ℝ) × ℝ) z,
      rDist (baseBranch H0 E γ Y ν p') R x z ^ 400 = h z p'.2 := by
    intro p' z
    have e1 : (baseBranch H0 E γ Y ν p').h = Y ^ 3 * γ * (γ * Real.exp (-p'.2)) := by
      change Y ^ 2 * (γ * Real.exp (-p'.2)) / (1 / (γ * Y)) = _
      field_simp
    have e2 : 0 ≤ Y ^ 3 * γ * (γ * Real.exp (-p'.2)) := by
      have := Real.exp_pos (-p'.2)
      positivity
    have e3 : Real.sqrt (Y ^ 3 * γ * (γ * Real.exp (-p'.2))) ^ 400 =
        (Y ^ 3 * γ * (γ * Real.exp (-p'.2))) ^ 200 := by
      rw [show (400 : ℕ) = 2 * 200 from rfl, pow_mul, Real.sq_sqrt e2]
    rw [rDist, RespData.rho, e1, hhdef]
    simp only
    rw [mul_div_right_comm, mul_pow, e3]
  have hderiv : ∀ z, HasDerivAt (h z) (-200 * h z p.2) p.2 := fun z => by
    have h1 : HasDerivAt (fun t => Y ^ 3 * γ * (γ * Real.exp (-t)))
        (-(Y ^ 3 * γ * (γ * Real.exp (-p.2)))) p.2 := by
      have h0 := (((Real.hasDerivAt_exp (-p.2)).comp p.2 (hasDerivAt_neg p.2)).const_mul γ
        ).const_mul (Y ^ 3 * γ)
      refine h0.congr_deriv ?_
      ring
    have h2 := (h1.pow 200).const_mul (((torusDist x z : ℝ) / R) ^ 400)
    have e : h z = fun t =>
        ((torusDist x z : ℝ) / R) ^ 400 * (Y ^ 3 * γ * (γ * Real.exp (-t))) ^ 200 := by
      rw [hhdef]
    rw [e]
    refine h2.congr_deriv ?_
    simp only
    rw [show (200 : ℕ) - 1 = 199 from rfl, pow_succ _ 199]
    push_cast
    ring
  have hh0' : ∀ z, 0 ≤ h z p.2 := fun z => by
    rw [← hrh, hd, hrd]
    positivity
  have hhW : ∀ z, h z p.2 ≤ W x z := fun z => by
    have h0 : 0 ≤ (torusDist x z : ℝ) / ar := by positivity
    rw [← hrh, hd, hrd, hW]
    exact pow_le_pow_left₀ h0 (by linarith) 400
  have hVk : ∀ k, displacementDrift_V R k d x = ∑ z, ((of (Pr p)) ^ k) x z * h z p.2 := by
    intro k
    rw [displacementDrift_V, ePr0]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← hrh, hd]
    rfl
  have mom := dd_moments hγ (p := p) Pr hjs (W := W) (K := |KW|) (Q := Q) (η := Lg * s + T)
    (η3 := s + T) (κ := 200) (by rw [ePr0]; exact hP) (by rw [ePr0]; exact hPr) hW0 hWs hWd
    (by rw [ePr0]; exact hKW') hQ1 hQK (add_nonneg hs0 hT0)
    (by
      have : s ≤ Lg * s := le_mul_of_one_le_left hs0 hL1
      linarith : s + T ≤ Lg * s + T)
    (by rw [ePr0]; exact B.1) B.2.1 B.2.2 j x h hderiv hh0' hhW
    (fun k => displacementDrift_V R k d x) hVk
  have hVfun : (fun p' => displacementDrift_obs R j (D p') x x) = fun p' => ∑ z,
      ((((of (Pr p')) ^ j) x z : ℝ) : ℂ) * ((h z p'.2 : ℝ) : ℂ) := by
    funext p'
    change (diagonal fun x => ((displacementDrift_V R j (baseBranch H0 E γ Y ν p') x : ℝ) : ℂ))
      x x = _
    rw [diagonal_apply_eq, displacementDrift_V, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Complex.ofReal_mul, hrh, hPrdef]
    rfl
  have hCst1 : (j : ℝ) ^ 2 * Q ^ j ≤ j ^ 2 * Q ^ j + j * Q ^ j + 1 := by
    have : (0 : ℝ) ≤ j * Q ^ j := by positivity
    linarith
  have hCst2 : (j : ℝ) * Q ^ j ≤ j ^ 2 * Q ^ j + j * Q ^ j + 1 := by
    have : (0 : ℝ) ≤ j ^ 2 * Q ^ j := by positivity
    linarith
  have hη : 0 ≤ Lg * s + T := add_nonneg (mul_nonneg (by linarith) hs0) hT0
  refine ⟨?_, ?_⟩
  · have e0 : genM γ (fun p' => displacementDrift_obs R j (D p')) p x x =
        gen γ (fun p' => displacementDrift_obs R j (D p') x x) p := rfl
    rw [e0, hVfun, he, ← hT, ← hs, ← hLg]
    exact mom.1.trans (mul_le_mul_of_nonneg_right hCst1 hη)
  · have e0 : ∀ y, noiseM γ (fun p' => displacementDrift_obs R j (D p')) p y x x =
        noiseCoef γ (fun p' => displacementDrift_obs R j (D p') x x) p y := fun y => rfl
    simp only [e0]
    rw [hVfun, he, ← hT, ← hs]
    have h2 := mom.2.trans (mul_le_mul_of_nonneg_right hCst2 (add_nonneg hs0 hT0))
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h3

end Coeff

end Anderson2D.Stage
