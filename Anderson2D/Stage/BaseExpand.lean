module

public import Anderson2D.Stage.BaseBranch

/-!
# The base grid-step expansion

The tracked observables of a stage node and the second-order expansion of each of their
entries over one grid step of a real symmetric base `H₀ + diag Z`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- The tracked observables of a stage node: the field, `Q`, `𝒫^♮`, `𝒦`, `𝒬^j1` for `j ≤ J` and
`‖Y_x‖⁴_{4,c}`. -/
def baseObs (J : ℕ) : Set (RespData l → Matrix (Site l) (Site l) ℂ) :=
  {X | X = (fun d => diagonal d.ν) ∨ X = (fun d => analyticQ d.G d.β) ∨ X = pNat ∨
    X = (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) ∨
    (∃ j ≤ J, X = fun d => diagonal (d.Qd ^ j *ᵥ fun _ => 1)) ∨
    X = fun d => diagonal fun x => ((wNorm 4 d.mass (Stage.colY d x) ^ 4 : ℝ) : ℂ)}

/-- An observable along the base continuation step from `ν₀`, as a function of the state. -/
def baseObsFn (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y ρ : ℝ)
    (X : RespData l → Matrix (Site l) (Site l) ℂ) (ν₀ : Site l → ℂ) (q : (Site l → ℝ) × ℝ) :
    Matrix (Site l) (Site l) ℂ :=
  X (baseData H0 E γ Y q ((baseStep H0 E γ ρ q ν₀).getD 0))

/-! ### Caps of the derivatives of order `0` to `3` on an open set -/

section Caps

variable {E' F' G' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- A cap from the value bound and the bounds of the derivatives of order `1` to `3`. -/
private theorem be_cap_of {U : Set E'} {f : E' → F'} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContDiffOn ℝ 3 f U) (h0 : ∀ q ∈ U, ‖f q‖ ≤ T)
    (h1 : ∀ q ∈ U, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j f q‖ ≤ T) :
    branchStep_cap U f T := by
  refine ⟨hT, hf, fun q hq j hj => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [norm_iteratedFDeriv_zero]
    exact h0 q hq
  · exact h1 q hq j (Finset.mem_Icc.mpr ⟨hj0, hj⟩)

/-- A larger cap. -/
theorem be_cap_mono {U : Set E'} {f : E' → F'} {T T' : ℝ}
    (hf : branchStep_cap U f T) (hT : T ≤ T') : branchStep_cap U f T' :=
  ⟨hf.1.trans hT, hf.2.1, fun q hq j hj => (hf.2.2 q hq j hj).trans hT⟩

/-- Functions equal on the open set have the same caps. -/
private theorem be_cap_congr {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T : ℝ}
    (hf : branchStep_cap U f T) (hfg : ∀ q ∈ U, f q = g q) : branchStep_cap U g T := by
  refine ⟨hf.1, hf.2.1.congr fun q hq => (hfg q hq).symm, fun q hq j hj => ?_⟩
  have heq : f =ᶠ[nhds q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  rw [← (heq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hf.2.2 q hq j hj

/-- A continuous linear map of norm at most `c` multiplies the cap by `c`. -/
private theorem be_cap_clm {U : Set E'} (hU : IsOpen U) {f : E' → F'} {T c : ℝ}
    (hf : branchStep_cap U f T) (L : F' →L[ℝ] G') (hc : 0 ≤ c) (hL : ‖L‖ ≤ c) :
    branchStep_cap U (fun q => L (f q)) (c * T) := by
  obtain ⟨hT, hfc, hfb⟩ := hf
  refine ⟨mul_nonneg hc hT, L.contDiff.comp_contDiffOn hfc, fun q hq j hj => ?_⟩
  have hca : ContDiffAt ℝ 3 f q := hfc.contDiffAt (hU.mem_nhds hq)
  refine (L.norm_iteratedFDeriv_comp_left hca (by exact_mod_cast hj)).trans ?_
  exact mul_le_mul hL (hfb q hq j hj) (norm_nonneg _) hc

/-- The cap of a sum. -/
private theorem be_cap_add {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T₁ T₂ : ℝ}
    (hf : branchStep_cap U f T₁) (hg : branchStep_cap U g T₂) :
    branchStep_cap U (fun q => f q + g q) (T₁ + T₂) := by
  refine ⟨add_nonneg hf.1 hg.1, hf.2.1.add hg.2.1, fun q hq j hj => ?_⟩
  have h1 : ContDiffAt ℝ j f q :=
    (hf.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  have h2 : ContDiffAt ℝ j g q :=
    (hg.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  rw [show (fun q => f q + g q) = f + g from rfl, iteratedFDeriv_add_apply h1 h2]
  exact (norm_add_le _ _).trans (add_le_add (hf.2.2 q hq j hj) (hg.2.2 q hq j hj))

/-- The cap of a difference. -/
private theorem be_cap_sub {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T₁ T₂ : ℝ}
    (hf : branchStep_cap U f T₁) (hg : branchStep_cap U g T₂) :
    branchStep_cap U (fun q => f q - g q) (T₁ + T₂) := by
  refine ⟨add_nonneg hf.1 hg.1, hf.2.1.sub hg.2.1, fun q hq j hj => ?_⟩
  have h1 : ContDiffAt ℝ j f q :=
    (hf.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  have h2 : ContDiffAt ℝ j g q :=
    (hg.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  rw [show (fun q => f q - g q) = f - g from rfl, iteratedFDeriv_sub_apply h1 h2]
  exact (norm_sub_le _ _).trans (add_le_add (hf.2.2 q hq j hj) (hg.2.2 q hq j hj))

/-- The cap of a product (Leibniz rule: `∑_i C(j, i) = 2^j ≤ 8`). -/
theorem be_cap_mul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {U : Set E'} (hU : IsOpen U) {f g : E' → 𝔸} {T₁ T₂ : ℝ}
    (hf : branchStep_cap U f T₁) (hg : branchStep_cap U g T₂) :
    branchStep_cap U (fun q => f q * g q) (8 * T₁ * T₂) := by
  obtain ⟨h1, hfc, hfb⟩ := hf
  obtain ⟨h2, hgc, hgb⟩ := hg
  refine ⟨by positivity, hfc.mul hgc, fun q hq j hj => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen j hU hq]
  refine (norm_iteratedFDerivWithin_mul_le hfc hgc hU.uniqueDiffOn hq
    (by exact_mod_cast hj)).trans ?_
  have hsum : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
      ‖iteratedFDerivWithin ℝ i f U q‖ * ‖iteratedFDerivWithin ℝ (j - i) g U q‖ ≤
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (T₁ * T₂) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ 3 := by
      have := Finset.mem_range.mp hi
      omega
    rw [iteratedFDerivWithin_of_isOpen i hU hq, iteratedFDerivWithin_of_isOpen (j - i) hU hq,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hfb q hq i hi') (hgb q hq (j - i) (by omega))
      (norm_nonneg _) h1) (Nat.cast_nonneg _)
  refine hsum.trans ?_
  rw [← Finset.sum_mul, show (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = 2 ^ j by
    exact_mod_cast Nat.sum_range_choose j]
  have h8 : (2 : ℝ) ^ j ≤ 8 :=
    calc (2 : ℝ) ^ j ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hj
      _ = 8 := by norm_num
  have := mul_nonneg h1 h2
  nlinarith

/-- The cap of a real multiple of a real function. -/
private theorem be_cap_smul {U : Set E'} (hU : IsOpen U) {f : E' → ℝ} {T : ℝ}
    (hf : branchStep_cap U f T) (c : ℝ) : branchStep_cap U (fun q => c * f q) (|c| * T) := by
  have hL : ‖c • ContinuousLinearMap.id ℝ ℝ‖ ≤ |c| :=
    ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg c) fun x => by
      simp
  refine be_cap_congr hU (be_cap_clm hU hf _ (abs_nonneg c) hL) fun q _ => ?_
  simp

/-- A constant has a cap equal to its norm bound. -/
theorem be_cap_const {U : Set E'} {c : F'} {T : ℝ} (hc : ‖c‖ ≤ T) :
    branchStep_cap U (fun _ => c) T := by
  refine be_cap_of ((norm_nonneg _).trans hc) contDiffOn_const (fun _ _ => hc) ?_
  intro q _ j hj
  rw [iteratedFDeriv_const_of_ne (by have := (Finset.mem_Icc.mp hj).1; omega)]
  simpa using (norm_nonneg c).trans hc

/-- The cap of a finite sum. -/
private theorem be_cap_sum {ι : Type*} {U : Set E'} (hU : IsOpen U) (s : Finset ι)
    {f : ι → E' → F'} {T : ℝ} (hf : ∀ i ∈ s, branchStep_cap U (f i) T) :
    branchStep_cap U (fun q => ∑ i ∈ s, f i q) (s.card * T) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using be_cap_const (U := U) (c := (0 : F')) (T := 0) (by simp)
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have h3 := be_cap_add hU h1 h2
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine be_cap_mono h3 (le_of_eq ?_)
    push_cast
    ring

end Caps

section CapInv

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The derivatives of order `≤ 3` of `t ↦ t⁻¹` on `[δ, ∞)` are at most `6δ⁻⁴`. -/
private theorem be_inv_derivs {δ t : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : δ ≤ t) {i : ℕ}
    (hi : i ≤ 3) :
    ‖iteratedFDerivWithin ℝ i (fun t : ℝ => t⁻¹) (Set.Ici δ) t‖ ≤ 6 * δ⁻¹ ^ 4 := by
  have ht0 : 0 < t := lt_of_lt_of_le hδ ht
  have hca : ContDiffAt ℝ i (fun t : ℝ => t⁻¹) t := contDiffAt_inv ℝ ht0.ne'
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Ici δ) hca ht,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate]
  have h := iter_deriv_inv (𝕜 := ℝ) i t
  rw [show (fun t : ℝ => t⁻¹) = Inv.inv from rfl, h]
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_natCast,
    Real.norm_eq_abs, abs_of_pos (zpow_pos ht0 _)]
  have hf : (i.factorial : ℝ) ≤ 6 := by
    have : i.factorial ≤ (3 : ℕ).factorial := Nat.factorial_le hi
    exact_mod_cast this.trans (by decide)
  have hz : t ^ (-1 - i : ℤ) ≤ δ⁻¹ ^ 4 := by
    have e : t ^ (-1 - i : ℤ) = (t ^ (i + 1))⁻¹ := by
      rw [show (-1 - i : ℤ) = -((i + 1 : ℕ) : ℤ) by push_cast; ring, _root_.zpow_neg, zpow_natCast]
    rw [e]
    have h1 : δ ^ (i + 1) ≤ t ^ (i + 1) := pow_le_pow_left₀ hδ.le ht _
    have h2 : (t ^ (i + 1))⁻¹ ≤ (δ ^ (i + 1))⁻¹ := inv_anti₀ (by positivity) h1
    have h3 : (δ ^ (i + 1))⁻¹ = δ⁻¹ ^ (i + 1) := by rw [inv_pow]
    have h4 : δ⁻¹ ^ (i + 1) ≤ δ⁻¹ ^ 4 :=
      pow_le_pow_right₀ (one_le_inv_iff₀.mpr ⟨hδ, hδ1⟩) (by omega)
    linarith
  have hz0 : 0 ≤ t ^ (-1 - i : ℤ) := (zpow_pos ht0 _).le
  calc (i.factorial : ℝ) * t ^ (-1 - i : ℤ) ≤ 6 * δ⁻¹ ^ 4 :=
        mul_le_mul hf hz hz0 (by norm_num)

/-- The cap of the inverse of a real function bounded below by `δ ∈ (0, 1]`. -/
private theorem be_cap_inv {U : Set E'} (hU : IsOpen U) {f : E' → ℝ} {T δ : ℝ}
    (hf : branchStep_cap U f T) (hT : 1 ≤ T) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hlow : ∀ q ∈ U, δ ≤ f q) :
    branchStep_cap U (fun q => (f q)⁻¹) (36 * T ^ 3 * δ⁻¹ ^ 4) := by
  have hne : ∀ q ∈ U, f q ≠ 0 := fun q hq => (lt_of_lt_of_le hδ (hlow q hq)).ne'
  have hc : ContDiffOn ℝ 3 (fun q => (f q)⁻¹) U := hf.2.1.inv hne
  have hδi : 1 ≤ δ⁻¹ := one_le_inv_iff₀.mpr ⟨hδ, hδ1⟩
  have hK0 : 0 ≤ 36 * T ^ 3 * δ⁻¹ ^ 4 := by positivity
  refine ⟨hK0, hc, fun q hq j hj => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen j hU hq]
  have hg : ContDiffOn ℝ 3 (fun t : ℝ => t⁻¹) (Set.Ici δ) := fun t ht =>
    (contDiffAt_inv ℝ (lt_of_lt_of_le hδ ht).ne').contDiffWithinAt
  have hst : Set.MapsTo f U (Set.Ici δ) := fun q hq => hlow q hq
  have h := norm_iteratedFDerivWithin_comp_le (g := fun t : ℝ => t⁻¹) (f := f) (n := j) (s := U)
    (t := Set.Ici δ) (x := q) (N := 3) hg hf.2.1 (by exact_mod_cast hj) (uniqueDiffOn_Ici δ)
    hU.uniqueDiffOn hst hq (C := 6 * δ⁻¹ ^ 4) (D := T)
    (fun i hi => be_inv_derivs hδ hδ1 (hlow q hq) (hi.trans hj))
    (fun i hi1 hij => by
      rw [iteratedFDerivWithin_of_isOpen i hU hq]
      refine (hf.2.2 q hq i (hij.trans hj)).trans ?_
      exact le_self_pow₀ hT (by omega))
  refine h.trans ?_
  have hfac : (j.factorial : ℝ) ≤ 6 := by
    have : j.factorial ≤ (3 : ℕ).factorial := Nat.factorial_le hj
    exact_mod_cast this.trans (by decide)
  have hTj : T ^ j ≤ T ^ 3 := pow_le_pow_right₀ hT hj
  have hC0 : 0 ≤ 6 * δ⁻¹ ^ 4 := by positivity
  calc (j.factorial : ℝ) * (6 * δ⁻¹ ^ 4) * T ^ j ≤ 6 * (6 * δ⁻¹ ^ 4) * T ^ 3 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hfac hC0) hTj (by positivity) (by positivity)
    _ = 36 * T ^ 3 * δ⁻¹ ^ 4 := by ring

end CapInv

/-! ### Facts on the base shifted by a diagonal -/

section Base

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal is Hermitian. -/
private theorem be_herm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) (Z : Site l → ℝ) :
    (respHam' H0 Z).IsHermitian :=
  hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

/-- The Ward identity bound `βy_b|G_ab|² ≤ y_a` at a positive root of (4.2) for `H₀ + diag Z`. -/
private theorem be_ward {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {Z : Site l → ℝ}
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
  have hw := Anderson2D.Ward.weighted_row (be_herm hH Z) hPG a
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

/-- The pencil of `H₀ + diag Z` as a constant plus a linear function of `(Z, β, ν)`. -/
private theorem be_pencil_eq {H0 : Matrix (Site l) (Site l) ℂ} (Z : Site l → ℝ) (E b : ℝ)
    (w : Site l → ℂ) :
    fieldPencil (respHam' H0 Z) E b w = (H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      rootBranch_dg (rootBranch_incl Z - b • w) := by
  ext i j
  have hdg : ∀ v : Site l → ℂ, rootBranch_dg (l := l) v = diagonal v := fun _ => rfl
  have hincl : ∀ (k : Site l → ℝ) (z : Site l), rootBranch_incl (l := l) k z = (k z : ℂ) :=
    fun _ _ => rfl
  simp only [fieldPencil, respHam', hdg, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, diagonal_apply]
  split_ifs with hij
  · subst hij
    simp [hincl, Complex.real_smul]
    ring
  · simp

section Smooth

open scoped Matrix.Norms.L2Operator

attribute [local instance 2000] rootBranch_matModule

/-- The entries of `(H₀ + diag Z − E − β[ν])⁻¹` as functions of the state are `C³` at a state
where `ν` is `C³` and the pencil is invertible. -/
private theorem be_G_contDiffAt {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {q : (Site l → ℝ) × ℝ} (hν : ContDiffAt ℝ 3 ν q)
    (hr : IsUnit (fieldPencil (respHam' H0 q.1) E (remVar γ q.2) (ν q)).det) (a b : Site l) :
    ContDiffAt ℝ 3 (fun q' => (fieldPencil (respHam' H0 q'.1) E (remVar γ q'.2) (ν q'))⁻¹ a b)
      q := by
  have hU : IsUnit (fieldPencil (respHam' H0 q.1) E (remVar γ q.2) (ν q)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hr
  have hb : ContDiff ℝ 3 (fun q' : (Site l → ℝ) × ℝ => remVar γ q'.2) :=
    contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg)
  have e : (fun q' => fieldPencil (respHam' H0 q'.1) E (remVar γ q'.2) (ν q')) = fun q' =>
      (H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
        rootBranch_dg ((rootBranch_incl.comp (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ)) q' -
          remVar γ q'.2 • ν q') := by
    funext q'
    exact be_pencil_eq q'.1 E _ _
  have hP : ContDiffAt ℝ 3
      (fun q' => fieldPencil (respHam' H0 q'.1) E (remVar γ q'.2) (ν q')) q := by
    rw [e]
    have h1 : ContDiffAt ℝ 3 (fun q' : (Site l → ℝ) × ℝ =>
        (rootBranch_incl.comp (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ)) q') q :=
      (ContinuousLinearMap.contDiff _).contDiffAt
    have h2 : ContDiffAt ℝ 3 (fun q' : (Site l → ℝ) × ℝ => remVar γ q'.2 • ν q') q :=
      hb.contDiffAt.smul hν
    have h3 := ((rootBranch_dg (l := l)).contDiff (n := 3)).contDiffAt.comp q (h1.sub h2)
    exact contDiffAt_const.add h3
  have hinv : ContDiffAt ℝ 3 (fun q' => Ring.inverse
      (fieldPencil (respHam' H0 q'.1) E (remVar γ q'.2) (ν q'))) q := by
    have h4 := contDiffAt_ringInverse ℝ (n := 3) hU.unit
    rw [IsUnit.unit_spec] at h4
    exact h4.comp q hP
  refine ((rootBranch_entry a b).contDiff.contDiffAt.comp q hinv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q' => ?_)
  exact congrArg (fun M : Matrix (Site l) (Site l) ℂ => M a b)
    (Matrix.nonsing_inv_eq_ringInverse (fieldPencil (respHam' H0 q'.1) E (remVar γ q'.2) (ν q')))

end Smooth

/-- `𝓛_ab = γY(δ_ab βy_a² − β²y_ay_b|G_ab|²)` for the base data at a field with `y > 0` at `a`
and `b`, `y = Im ν`, `G = (H₀ + diag Z − E − β[ν])⁻¹`. -/
private theorem be_lap_eq {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y)
    (q : (Site l → ℝ) × ℝ) (w : Site l → ℂ) (a b : Site l) (ha : 0 < (w a).im)
    (hb : 0 < (w b).im) :
    (baseData H0 E γ Y q w).Lap a b = γ * Y * ((if a = b then 1 else 0) *
      (remVar γ q.2 * ((w a).im * (w a).im)) - (remVar γ q.2 * remVar γ q.2) *
        ((w a).im * (w b).im) *
        (((fieldPencil (respHam' H0 q.1) E (remVar γ q.2) w)⁻¹ a b).re *
            ((fieldPencil (respHam' H0 q.1) E (remVar γ q.2) w)⁻¹ a b).re +
          ((fieldPencil (respHam' H0 q.1) E (remVar γ q.2) w)⁻¹ a b).im *
            ((fieldPencil (respHam' H0 q.1) E (remVar γ q.2) w)⁻¹ a b).im)) := by
  set G := (fieldPencil (respHam' H0 q.1) E (remVar γ q.2) w)⁻¹ with hG
  set β := remVar γ q.2 with hβ
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have hya : (w a / (Y : ℂ)).im = (w a).im / Y := Complex.div_ofReal_im _ _
  have hyb : (w b / (Y : ℂ)).im = (w b).im / Y := Complex.div_ofReal_im _ _
  have ha' : 0 ≤ (w a).im / Y := (div_pos ha hY).le
  have hb' : 0 ≤ (w b).im / Y := (div_pos hb hY).le
  have hC : ‖(baseData H0 E γ Y q w).C a b‖ ^ 2 =
      (Y ^ 2 * β) ^ 2 * ((w a).im / Y) * ((w b).im / Y) * (Y⁻¹ ^ 2 * (G a b).re * (G a b).re +
        Y⁻¹ ^ 2 * (G a b).im * (G a b).im) := by
    have e1 : (baseData H0 E γ Y q w).C a b = ((Y ^ 2 * β : ℝ) : ℂ) *
        ((Real.sqrt ((w a / (Y : ℂ)).im) : ℝ) : ℂ) * (((Y⁻¹ : ℝ) : ℂ) * G a b) *
        ((Real.sqrt ((w b / (Y : ℂ)).im) : ℝ) : ℂ) := rfl
    rw [e1, hya, hyb, Complex.sq_norm]
    simp only [map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt ha', Real.mul_self_sqrt hb']
    rw [Complex.normSq_apply]
    ring
  simp only [RespData.Lap, RespData.T0, RespData.mass, RespData.h, RespData.y, Matrix.sub_apply,
    diagonal_apply, Matrix.of_apply, hC]
  simp only [baseData, hya, ← hβ]
  split_ifs with hab
  · subst hab
    field_simp
  · field_simp
    ring

end Base

/-! ### The caps of the primitive quantities along the base branch -/

section Prim

/-- The derivatives of `β = γe^{−s}` as a function of the state are at most `β`. -/
private theorem be_iFD_remVar {γ : ℝ} (hγ : 0 ≤ γ) (j : ℕ) (q : (Site l → ℝ) × ℝ) :
    ‖iteratedFDeriv ℝ j (fun q' : (Site l → ℝ) × ℝ => remVar γ q'.2) q‖ ≤ remVar γ q.2 := by
  set f : ℝ → ℝ := fun s => γ * Real.exp ((-1) * s) with hf
  have e : (fun q' : (Site l → ℝ) × ℝ => remVar γ q'.2) =
      f ∘ (ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ) := by
    funext q'
    simp [hf, remVar]
  have hfc : ContDiff ℝ j f := contDiff_const.mul (Real.contDiff_exp.comp
    (contDiff_const.mul contDiff_id))
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hfc q le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _i : Fin j, ‖ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun x => by rw [one_mul]; exact norm_snd_le x)
  have hD : ‖iteratedFDeriv ℝ j f q.2‖ = remVar γ q.2 := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hf, iteratedDeriv_const_mul_field,
      congrFun (iteratedDeriv_exp_const_mul j (-1)) q.2]
    simp [remVar, abs_of_nonneg hγ]
  rw [ContinuousLinearMap.coe_snd', hD]
  exact mul_le_of_le_one_right (mul_nonneg hγ (Real.exp_pos _).le) hprod

/-- `e^d ∈ [1/3, 3]` for `|d| < 1/2`. -/
private theorem be_exp_bounds {d : ℝ} (hd : |d| < 1 / 2) :
    1 / 3 ≤ Real.exp d ∧ Real.exp d ≤ 3 := by
  obtain ⟨hd1, hd2⟩ := abs_lt.mp hd
  have h1 := Real.add_one_le_exp d
  have h2 := Real.add_one_le_exp (-d)
  have h3 : Real.exp d * Real.exp (-d) = 1 := by
    rw [← Real.exp_add]
    simp
  have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos d).le
  constructor <;> nlinarith

/-- `g ≤ 4V²` from `g²/(6V²) ≤ 2V` and `V ≥ 1`. -/
private theorem be_G_arith {V g : ℝ} (hV1 : 1 ≤ V) (hg : 0 ≤ g)
    (h : (6 * V ^ 2)⁻¹ * g ^ 2 ≤ 2 * V) : g ≤ 4 * V ^ 2 := by
  have hV0 : 0 < V := by linarith
  have h6 : 0 < 6 * V ^ 2 := by positivity
  rw [inv_mul_le_iff₀ h6] at h
  have h3 : 0 < V ^ 3 := by positivity
  have h2 : g ^ 2 ≤ (4 * V ^ 2) ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ hg (by positivity) two_ne_zero).mp h2

/-- A continuous real-linear map with `‖Lv‖ ≤ ‖v‖` has operator norm at most `1`. -/
private theorem be_clm_le_one {F'' G'' : Type*} [NormedAddCommGroup F'']
    [NormedSpace ℝ F''] [NormedAddCommGroup G''] [NormedSpace ℝ G''] (L : F'' →L[ℝ] G'')
    (h : ∀ v, ‖L v‖ ≤ ‖v‖) : ‖L‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact h v

/-- The caps of `β`, of the field `ν` and of the resolvent `G` along a base branch on an open
set of states, all by `T`, together with the size of the field and of `β`. -/
structure BaseExpand_Prim (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ)) (V T : ℝ) : Prop where
  isOpen : IsOpen U
  one_le : 1 ≤ V
  one_le_T : 1 ≤ T
  sq_le : V ^ 2 ≤ T
  root : ∀ q ∈ U, IsPositiveRoot (respHam' H0 q.1) E (remVar γ q.2) (ν q)
  field : ∀ q ∈ U, ∀ x, ‖ν q x‖ ≤ 2 * V ∧ (2 * V)⁻¹ ≤ (ν q x).im
  beta_lo : ∀ q ∈ U, (3 * V)⁻¹ ≤ remVar γ q.2
  cap_beta : branchStep_cap U (fun q => remVar γ q.2) T
  cap_nu : ∀ x, branchStep_cap U (fun q => ν q x) T
  cap_G : ∀ a b, branchStep_cap U (fun q => baseBranch_G H0 E γ ν q a b) T

/-- The primitive caps on the ball of the continuation branch: `β`, `ν` and `G` are `C³` with
all derivatives of order `0` to `3` at most `T = (C_d + 16)V^{A+2}`, and `β ∈ [(3V)⁻¹, 3V²]`. -/
theorem be_prim {H0 : Matrix (Site l) (Site l) ℂ} {E γ V ρ Cd A : ℝ} {p : (Site l → ℝ) × ℝ}
    {ν₀ : Site l → ℂ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)}
    (hH : RealSym H0) (hγ : 0 < γ) (hV : (l : ℝ) ^ 2 ≤ V) (hβV : (remVar γ p.2)⁻¹ ≤ V)
    (hroot : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀)
    (hcap : FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) V) (hρV : ρ ≤ V⁻¹)
    (hCd : 0 < Cd) (hA : 0 ≤ A)
    (hbranch : IsBranch' H0 E γ ν U)
    (hds : ∀ q ∈ U, |q.2 - p.2| < 1 / 2)
    (hstep : ∀ q ∈ U, ∀ x, ‖ν q x - ν₀ x‖ ≤ ρ / 2)
    (hder : ∀ q ∈ U, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j ν q‖ ≤ Cd * V ^ A ∧
      ∀ a b : Site l, ‖iteratedFDeriv ℝ j
        (fun q' => (branchData' H0 (1 / γ) E γ ν q').G a b) q‖ ≤ Cd * V ^ A) :
    BaseExpand_Prim H0 E γ ν U V ((Cd + 16) * V ^ (A + 2)) ∧ remVar γ p.2 ≤ V ^ 2 := by
  obtain ⟨hUo, hνc, hνr⟩ := hbranch
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := (one_le_pow₀ hl1).trans hV
  have hV0 : 0 < V := by linarith
  have hVi : V⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hV1
  have hβp : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have hβp1 : V⁻¹ ≤ remVar γ p.2 := (inv_le_comm₀ hβp hV0).mp hβV
  have hν0 : ∀ x, ‖ν₀ x‖ ≤ V ∧ V⁻¹ ≤ (ν₀ x).im := by
    intro x
    have hc : ‖ν₀ x‖ + 1 / (ν₀ x).im ≤ V := hcap x
    have hy : 0 < (ν₀ x).im := hroot.2.2 x
    have h1 : 0 < 1 / (ν₀ x).im := by positivity
    have h0 := norm_nonneg (ν₀ x)
    refine ⟨by linarith, (inv_le_comm₀ hy hV0).mp ?_⟩
    rw [inv_eq_one_div]
    linarith
  -- `β ≤ V²` at the centre
  have hβV2 : remVar γ p.2 ≤ V ^ 2 := by
    obtain ⟨a0⟩ : Nonempty (Site l) := inferInstance
    have hw := be_ward hH hβp hroot a0 a0
    rw [← hroot.2.1 a0] at hw
    obtain ⟨h1, h2⟩ := hν0 a0
    have hy : 0 < (ν₀ a0).im := hroot.2.2 a0
    have hn : (ν₀ a0).im ≤ ‖ν₀ a0‖ := Complex.im_le_norm _
    have hn2 : V⁻¹ ≤ ‖ν₀ a0‖ := h2.trans hn
    have e : remVar γ p.2 * ‖ν₀ a0‖ ^ 2 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hw (by positivity : (0 : ℝ) ≤ 1)
      have h3 : remVar γ p.2 * (ν₀ a0).im * ‖ν₀ a0‖ ^ 2 ≤ (ν₀ a0).im := hw
      by_contra hc
      push Not at hc
      have := mul_lt_mul_of_pos_left hc hy
      nlinarith
    have hVn : (V⁻¹) ^ 2 ≤ ‖ν₀ a0‖ ^ 2 := pow_le_pow_left₀ (by positivity) hn2 2
    have h5 : remVar γ p.2 * (V⁻¹) ^ 2 ≤ 1 :=
      (mul_le_mul_of_nonneg_left hVn hβp.le).trans e
    have h6 : (V⁻¹) ^ 2 = (V ^ 2)⁻¹ := by rw [inv_pow]
    rw [h6, mul_inv_le_iff₀ (by positivity)] at h5
    linarith
  -- order-zero bounds on the ball
  have hβq : ∀ q ∈ U, (3 * V)⁻¹ ≤ remVar γ q.2 ∧ remVar γ q.2 ≤ 3 * V ^ 2 := by
    intro q hq
    have hd : |p.2 - q.2| < 1 / 2 := by
      rw [abs_sub_comm]
      exact hds q hq
    obtain ⟨he2, he1⟩ := be_exp_bounds hd
    have e : remVar γ q.2 = remVar γ p.2 * Real.exp (p.2 - q.2) := by
      simp only [remVar]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [e]
    constructor
    · rw [mul_inv]
      have := mul_le_mul hβp1 he2 (by norm_num) hβp.le
      linarith
    · have := mul_le_mul hβV2 he1 (Real.exp_pos _).le (by positivity)
      linarith
  have hνq : ∀ q ∈ U, ∀ x, ‖ν q x‖ ≤ 2 * V ∧ (2 * V)⁻¹ ≤ (ν q x).im := by
    intro q hq x
    have hd : ‖ν q x - ν₀ x‖ ≤ ρ / 2 := hstep q hq x
    obtain ⟨h1, h2⟩ := hν0 x
    refine ⟨?_, ?_⟩
    · calc ‖ν q x‖ = ‖ν₀ x + (ν q x - ν₀ x)‖ := by rw [add_sub_cancel]
        _ ≤ ‖ν₀ x‖ + ‖ν q x - ν₀ x‖ := norm_add_le _ _
        _ ≤ 2 * V := by linarith
    · have h3 := Complex.abs_im_le_norm (ν q x - ν₀ x)
      rw [Complex.sub_im] at h3
      have h4 := (abs_le.mp h3).1
      rw [mul_inv]
      linarith
  have hGq : ∀ q ∈ U, ∀ a b : Site l,
      ‖(fieldPencil (respHam' H0 q.1) E (remVar γ q.2) (ν q))⁻¹ a b‖ ≤ 4 * V ^ 2 := by
    intro q hq a b
    obtain ⟨hβ1, -⟩ := hβq q hq
    have hβ0 : 0 < remVar γ q.2 := mul_pos hγ (Real.exp_pos _)
    have hw := be_ward hH hβ0 (hνr q hq) a b
    obtain ⟨-, hb1⟩ := hνq q hq b
    obtain ⟨ha1, -⟩ := hνq q hq a
    have hia : (ν q a).im ≤ 2 * V := (Complex.im_le_norm _).trans ha1
    set g := ‖(fieldPencil (respHam' H0 q.1) E (remVar γ q.2) (ν q))⁻¹ a b‖ with hg
    have hprod : (3 * V)⁻¹ * (2 * V)⁻¹ ≤ remVar γ q.2 * (ν q b).im :=
      mul_le_mul hβ1 hb1 (by positivity) hβ0.le
    have e : (3 * V)⁻¹ * (2 * V)⁻¹ = (6 * V ^ 2)⁻¹ := by
      field_simp
      ring
    have h1 : (6 * V ^ 2)⁻¹ * g ^ 2 ≤ 2 * V := by
      rw [← e]
      have := mul_le_mul_of_nonneg_right hprod (sq_nonneg g)
      linarith
    exact be_G_arith hV1 (norm_nonneg _) h1
  -- the cap `T`
  set W := V ^ (A + 2) with hW
  have hVA1 : 1 ≤ V ^ A := Real.one_le_rpow hV1 hA
  have hV2 : 1 ≤ V ^ 2 := one_le_pow₀ hV1
  have hWeq : W = V ^ A * V ^ 2 := by rw [hW, Real.rpow_add hV0, Real.rpow_two]
  have hW1 : V ^ A ≤ W := by
    rw [hWeq]
    exact le_mul_of_one_le_right (by linarith) hV2
  have hW2 : V ^ 2 ≤ W := by
    rw [hWeq]
    exact le_mul_of_one_le_left (by linarith) hVA1
  set T := (Cd + 16) * W with hT
  have hT1 : 1 ≤ T := one_le_mul_of_one_le_of_one_le (by linarith) (hV2.trans hW2)
  have hTCd : Cd * V ^ A ≤ T := mul_le_mul (by linarith) hW1 (by linarith) (by linarith)
  have hT16 : 16 * V ^ 2 ≤ T := mul_le_mul (by linarith) hW2 (by positivity) (by linarith)
  have hT0 : 0 ≤ T := by linarith
  have hV2T : V ^ 2 ≤ T := by linarith
  have hVV : V ≤ V ^ 2 := le_self_pow₀ hV1 two_ne_zero
  have cβ : branchStep_cap U (fun q : (Site l → ℝ) × ℝ => remVar γ q.2) T := by
    refine ⟨hT0, (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg)).contDiffOn,
      fun q hq j _ => (be_iFD_remVar hγ.le j q).trans ?_⟩
    have := (hβq q hq).2
    linarith
  have cν : branchStep_cap U ν T := by
    refine be_cap_of hT0 hνc (fun q hq => ?_)
      (fun q hq j hj => ((hder q hq j hj).1).trans hTCd)
    refine (pi_norm_le_iff_of_nonneg hT0).mpr fun x => ?_
    have := (hνq q hq x).1
    linarith [hVV]
  have cνx : ∀ x, branchStep_cap U (fun q => ν q x) T := fun x => by
    have h := be_cap_clm hUo cν (ContinuousLinearMap.proj x : (Site l → ℂ) →L[ℝ] ℂ)
      zero_le_one (be_clm_le_one _ fun v => by
        rw [ContinuousLinearMap.proj_apply]
        exact norm_le_pi_norm v x)
    rw [one_mul] at h
    exact h
  have cG : ∀ a b, branchStep_cap U (fun q => baseBranch_G H0 E γ ν q a b) T := by
    intro a b
    refine be_cap_of hT0 (fun q hq => ?_) (fun q hq => ?_) (fun q hq j hj => ?_)
    · exact (be_G_contDiffAt (hνc.contDiffAt (hUo.mem_nhds hq)) (hνr q hq).1
        a b).contDiffWithinAt
    · exact (hGq q hq a b).trans (by linarith)
    · exact ((hder q hq j hj).2 a b).trans hTCd
  exact ⟨⟨hUo, hV1, hT1, hV2T, hνr, hνq, fun q hq => (hβq q hq).1, cβ, cνx, cG⟩, hβV2⟩

end Prim

/-! ### The caps of the tracked observables -/

section Obs

variable {H0 : Matrix (Site l) (Site l) ℂ} {E γ V T : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
  {U : Set ((Site l → ℝ) × ℝ)}

/-- The imaginary part of the field is capped by `T`. -/
private theorem be_cap_im (h : BaseExpand_Prim H0 E γ ν U V T) (x : Site l) :
    branchStep_cap U (fun q => (ν q x).im) T := by
  have := be_cap_clm h.isOpen (h.cap_nu x) Complex.imCLM zero_le_one
    (be_clm_le_one _ fun z => by
      rw [Complex.imCLM_apply, Real.norm_eq_abs]
      exact Complex.abs_im_le_norm z)
  rw [one_mul] at this
  exact this

/-- The real part of an entry of the resolvent is capped by `T`. -/
private theorem be_cap_Gre (h : BaseExpand_Prim H0 E γ ν U V T) (a b : Site l) :
    branchStep_cap U (fun q => (baseBranch_G H0 E γ ν q a b).re) T := by
  have := be_cap_clm h.isOpen (h.cap_G a b) Complex.reCLM zero_le_one
    (be_clm_le_one _ fun z => by
      rw [Complex.reCLM_apply, Real.norm_eq_abs]
      exact Complex.abs_re_le_norm z)
  rw [one_mul] at this
  exact this

/-- The imaginary part of an entry of the resolvent is capped by `T`. -/
private theorem be_cap_Gim (h : BaseExpand_Prim H0 E γ ν U V T) (a b : Site l) :
    branchStep_cap U (fun q => (baseBranch_G H0 E γ ν q a b).im) T := by
  have := be_cap_clm h.isOpen (h.cap_G a b) Complex.imCLM zero_le_one
    (be_clm_le_one _ fun z => by
      rw [Complex.imCLM_apply, Real.norm_eq_abs]
      exact Complex.abs_im_le_norm z)
  rw [one_mul] at this
  exact this

/-- `β` as a complex function of the state is capped by `T`. -/
private theorem be_cap_betaC (h : BaseExpand_Prim H0 E γ ν U V T) :
    branchStep_cap U (fun q => ((remVar γ q.2 : ℝ) : ℂ)) T := by
  have := be_cap_clm h.isOpen h.cap_beta Complex.ofRealCLM zero_le_one
    (be_clm_le_one _ fun z => by rw [Complex.ofRealCLM_apply, Complex.norm_real])
  rw [one_mul] at this
  exact this

/-- The reciprocal of `y_x = Im ν_x` is capped by `576T⁵`. -/
private theorem be_cap_rec (h : BaseExpand_Prim H0 E γ ν U V T) (x : Site l) :
    branchStep_cap U (fun q => ((ν q x).im)⁻¹) (576 * T ^ 5) := by
  have hV1 := h.one_le
  have hδ : 0 < (2 * V)⁻¹ := by positivity
  have hδ1 : (2 * V)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have := be_cap_inv h.isOpen (be_cap_im h x) h.one_le_T hδ hδ1
    (fun q hq => (h.field q hq x).2)
  refine be_cap_mono this ?_
  rw [inv_inv]
  have h4 : (2 * V) ^ 4 ≤ 16 * T ^ 2 := by
    have e : (2 * V) ^ 4 = 16 * (V ^ 2) ^ 2 := by ring
    have : (V ^ 2) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) h.sq_le 2
    rw [e]
    linarith
  calc 36 * T ^ 3 * (2 * V) ^ 4 ≤ 36 * T ^ 3 * (16 * T ^ 2) :=
        mul_le_mul_of_nonneg_left h4 (by have := h.one_le_T; positivity)
    _ = 576 * T ^ 5 := by ring

/-- The field `diag(ν/Y)` has caps `8VT` when `Y⁻¹ ≤ V`. -/
private theorem be_obs_field (h : BaseExpand_Prim H0 E γ ν U V T) {Y : ℝ} (hY : 0 < Y)
    (hYi : Y⁻¹ ≤ V) (a b : Site l) :
    branchStep_cap U (fun q => diagonal (baseData H0 E γ Y q (ν q)).ν a b) (8 * V * T) := by
  by_cases hab : a = b
  · subst hab
    have hc : ‖((Y⁻¹ : ℝ) : ℂ)‖ ≤ V := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hY)]
      exact hYi
    refine be_cap_congr h.isOpen (be_cap_mul h.isOpen (be_cap_const (U := U) hc) (h.cap_nu a))
      fun q _ => ?_
    simp only [diagonal_apply_eq, baseData]
    push_cast
    rw [div_eq_inv_mul]
  · have h0 : branchStep_cap U (fun _ : (Site l → ℝ) × ℝ => (0 : ℂ)) (8 * V * T) :=
      be_cap_const (by have := h.one_le; have := h.one_le_T; rw [norm_zero]; positivity)
    refine be_cap_congr h.isOpen h0 fun q _ => ?_
    simp [diagonal_apply_ne _ hab]

/-- `Q = βG∘G` of the base data has caps `64T³`. -/
theorem be_obs_Q (h : BaseExpand_Prim H0 E γ ν U V T) {Y : ℝ} (hY : 0 < Y) (a b : Site l) :
    branchStep_cap U (fun q => analyticQ (baseData H0 E γ Y q (ν q)).G
      (baseData H0 E γ Y q (ν q)).β a b) (64 * T ^ 3) := by
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have hc := be_cap_mul h.isOpen (be_cap_betaC h) (be_cap_mul h.isOpen (h.cap_G a b) (h.cap_G a b))
  refine be_cap_congr h.isOpen (be_cap_mono hc (le_of_eq (by ring))) fun q _ => ?_
  simp only [analyticQ, baseData, baseBranch_G, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp

/-- `𝒫^♮ = β|G|^{∘2}` of the base data has caps `128T³`. -/
theorem be_obs_pNat (h : BaseExpand_Prim H0 E γ ν U V T) {Y : ℝ} (hY : 0 < Y)
    (a b : Site l) :
    branchStep_cap U (fun q => pNat (baseData H0 E γ Y q (ν q)) a b) (128 * T ^ 3) := by
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have hr := be_cap_mul h.isOpen h.cap_beta (be_cap_add h.isOpen
    (be_cap_mul h.isOpen (be_cap_Gre h a b) (be_cap_Gre h a b))
    (be_cap_mul h.isOpen (be_cap_Gim h a b) (be_cap_Gim h a b)))
  have hc := be_cap_clm h.isOpen hr Complex.ofRealCLM zero_le_one
    (be_clm_le_one _ fun z => by rw [Complex.ofRealCLM_apply, Complex.norm_real])
  rw [one_mul] at hc
  refine be_cap_congr h.isOpen (be_cap_mono hc (le_of_eq (by ring))) fun q _ => ?_
  simp only [pNat, baseData, baseBranch_G, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofRealCLM_apply]
  congr 1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hY), mul_pow,
    Complex.sq_norm, Complex.normSq_apply]
  field_simp

/-- The matrix `𝒬 = (βG²y_b/y_a)` of the base data in terms of the primitive quantities. -/
def baseExpand_Q (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
    (q : (Site l → ℝ) × ℝ) : Matrix (Site l) (Site l) ℂ :=
  Matrix.of fun a b => ((remVar γ q.2 : ℝ) : ℂ) *
    (baseBranch_G H0 E γ ν q a b * baseBranch_G H0 E γ ν q a b) *
      (((ν q b).im * ((ν q a).im)⁻¹ : ℝ) : ℂ)

/-- `𝒬` of the base data is `baseExpand_Q`. -/
private theorem be_Qd_eq {Y : ℝ} (hY : 0 < Y) (q : (Site l → ℝ) × ℝ) :
    (baseData H0 E γ Y q (ν q)).Qd = baseExpand_Q H0 E γ ν q := by
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  ext a b
  simp only [RespData.Qd, RespData.y, baseData, baseExpand_Q, baseBranch_G, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul, Complex.div_ofReal_im]
  rw [div_div_div_cancel_right₀ hY.ne', div_eq_mul_inv]
  push_cast
  field_simp

/-- The entries of `𝒬` have caps `2359296T⁹`. -/
private theorem be_cap_Qd (h : BaseExpand_Prim H0 E γ ν U V T) (a b : Site l) :
    branchStep_cap U (fun q => baseExpand_Q H0 E γ ν q a b) (2359296 * T ^ 9) := by
  have hy := be_cap_mul h.isOpen (be_cap_im h b) (be_cap_rec h a)
  have hyc := be_cap_clm h.isOpen hy Complex.ofRealCLM zero_le_one
    (be_clm_le_one _ fun z => by rw [Complex.ofRealCLM_apply, Complex.norm_real])
  rw [one_mul] at hyc
  have hc := be_cap_mul h.isOpen
    (be_cap_mul h.isOpen (be_cap_betaC h) (be_cap_mul h.isOpen (h.cap_G a b) (h.cap_G a b))) hyc
  exact be_cap_mono hc (le_of_eq (by ring))

/-- The `j`-th power of `𝒬` applied to the constant vector: entries have caps `(8NK)^j`. -/
private theorem be_cap_Qpow (h : BaseExpand_Prim H0 E γ ν U V T) {K : ℝ}
    (hK : ∀ a b, branchStep_cap U (fun q => baseExpand_Q H0 E γ ν q a b) K) (j : ℕ) (x : Site l) :
    branchStep_cap U (fun q => ((baseExpand_Q H0 E γ ν q) ^ j *ᵥ (fun _ => (1 : ℂ))) x)
      ((8 * (Fintype.card (Site l) : ℝ) * K) ^ j) := by
  induction j generalizing x with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec]
    exact be_cap_const (by simp)
  | succ j ih =>
    have e : ∀ q, ((baseExpand_Q H0 E γ ν q) ^ (j + 1) *ᵥ (fun _ => (1 : ℂ))) x =
        ∑ b, baseExpand_Q H0 E γ ν q x b *
          ((baseExpand_Q H0 E γ ν q) ^ j *ᵥ (fun _ => (1 : ℂ))) b := by
      intro q
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      rfl
    have hs := be_cap_sum h.isOpen Finset.univ (f := fun b q =>
        baseExpand_Q H0 E γ ν q x b * ((baseExpand_Q H0 E γ ν q) ^ j *ᵥ (fun _ => (1 : ℂ))) b)
      (T := 8 * K * (8 * (Fintype.card (Site l) : ℝ) * K) ^ j)
      (fun b _ => be_cap_mul h.isOpen (hK x b) (ih b))
    refine be_cap_congr h.isOpen (be_cap_mono hs (le_of_eq ?_)) fun q _ => (e q).symm
    rw [Finset.card_univ, pow_succ]
    ring

end Obs

/-! ### The fourth-moment observable -/

section Fourth

variable {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}

/-- `‖w‖_{4,c}⁴ = ∑ |w|⁴/c` for `c ≥ 0`. -/
private theorem be_w4 {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) (w : Site l → ℂ) :
    wNorm 4 c w ^ 4 = ∑ a, ‖w a‖ ^ 4 / c a := by
  have e : wNorm 4 c w = (∑ a, ‖w a‖ ^ 4 / c a) ^ (1 / 4 : ℝ) := by
    rw [wNorm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (1 - 4 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_ofNat, inv_mul_eq_div]
  have hS : 0 ≤ ∑ a, ‖w a‖ ^ 4 / c a :=
    Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a)
  rw [e, ← Real.rpow_mul_natCast hS]
  norm_num

/-- `|C_ab|² = β²y_ay_b|G_ab|²` for the base data, with `G` the unscaled resolvent. -/
private theorem be_C_sq {Y : ℝ} (hY : 0 < Y) (q : (Site l → ℝ) × ℝ) (w : Site l → ℂ) (a b : Site l)
    (ha : 0 < (w a).im) (hb : 0 < (w b).im) :
    ‖(baseData H0 E γ Y q w).C a b‖ ^ 2 = remVar γ q.2 ^ 2 * (w a).im * (w b).im *
      (((fieldPencil (respHam' H0 q.1) E (remVar γ q.2) w)⁻¹ a b).re ^ 2 +
        ((fieldPencil (respHam' H0 q.1) E (remVar γ q.2) w)⁻¹ a b).im ^ 2) := by
  set G := (fieldPencil (respHam' H0 q.1) E (remVar γ q.2) w)⁻¹ with hG
  have hya : (w a / (Y : ℂ)).im = (w a).im / Y := Complex.div_ofReal_im _ _
  have hyb : (w b / (Y : ℂ)).im = (w b).im / Y := Complex.div_ofReal_im _ _
  have ha' : 0 ≤ (w a).im / Y := (div_pos ha hY).le
  have hb' : 0 ≤ (w b).im / Y := (div_pos hb hY).le
  have e1 : (baseData H0 E γ Y q w).C a b = ((Y ^ 2 * remVar γ q.2 : ℝ) : ℂ) *
      ((Real.sqrt ((w a / (Y : ℂ)).im) : ℝ) : ℂ) * (((Y⁻¹ : ℝ) : ℂ) * G a b) *
      ((Real.sqrt ((w b / (Y : ℂ)).im) : ℝ) : ℂ) := rfl
  rw [e1, hya, hyb, Complex.sq_norm]
  simp only [map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt ha', Real.mul_self_sqrt hb']
  rw [Complex.normSq_apply]
  field_simp

/-- `c_a = γYβy_a²` and `𝔪c_a = βy_a²` for the base data. -/
private theorem be_mass {Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) (q : (Site l → ℝ) × ℝ)
    (w : Site l → ℂ) (a : Site l) :
    (baseData H0 E γ Y q w).mass a = γ * Y * remVar γ q.2 * (w a).im ^ 2 ∧
      (baseData H0 E γ Y q w).m * (baseData H0 E γ Y q w).mass a =
        remVar γ q.2 * (w a).im ^ 2 := by
  have h1 : (baseData H0 E γ Y q w).mass a = γ * Y * remVar γ q.2 * (w a).im ^ 2 := by
    simp only [RespData.mass, RespData.h, RespData.y, baseData, Complex.div_ofReal_im]
    field_simp
  refine ⟨h1, ?_⟩
  rw [h1]
  change 1 / (γ * Y) * _ = _
  field_simp

/-- At a field with `y > 0` the fourth moment of the column of the base data is
`(γY)⁻¹β y_x⁻²∑_z|G_zx|⁴`. -/
private theorem be_w4_eq {Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) (q : (Site l → ℝ) × ℝ)
    (w : Site l → ℂ) (hw : ∀ x, 0 < (w x).im) (hβ : 0 < remVar γ q.2) (x : Site l) :
    wNorm 4 (baseData H0 E γ Y q w).mass (Stage.colY (baseData H0 E γ Y q w) x) ^ 4 =
      (γ * Y)⁻¹ * remVar γ q.2 * ((w x).im⁻¹) ^ 2 *
        ∑ z, (((fieldPencil (respHam' H0 q.1) E (remVar γ q.2) w)⁻¹ z x).re ^ 2 +
          ((fieldPencil (respHam' H0 q.1) E (remVar γ q.2) w)⁻¹ z x).im ^ 2) ^ 2 := by
  set d := baseData H0 E γ Y q w with hd
  have hmass : ∀ a, 0 < d.mass a := fun a => by
    rw [(be_mass hγ hY q w a).1]
    have := hw a
    positivity
  rw [be_w4 (fun a => (hmass a).le), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  obtain ⟨hmz, -⟩ := be_mass (H0 := H0) (E := E) hγ hY q w z
  obtain ⟨-, hmx⟩ := be_mass (H0 := H0) (E := E) hγ hY q w x
  have hC := be_C_sq (H0 := H0) (E := E) (γ := γ) hY q w z x (hw z) (hw x)
  have hmm : 0 < d.m * d.mass x := by
    rw [hmx]
    have := hw x
    positivity
  have hcol : ‖Stage.colY d x z‖ ^ 4 = (‖d.C z x‖ ^ 2) ^ 2 / (d.m * d.mass x) ^ 2 := by
    simp only [Stage.colY, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [div_pow, show ‖d.C z x‖ ^ 4 = (‖d.C z x‖ ^ 2) ^ 2 by ring,
      show Real.sqrt (d.m * d.mass x) ^ 4 = (d.m * d.mass x) ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hmm.le]]
  rw [hcol, hC, hmx, hmz]
  have h1 := hw z
  have h2 := hw x
  have h3 : remVar γ q.2 ≠ 0 := hβ.ne'
  field_simp

variable {V T : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)}

/-- The fourth-moment observable `‖Y_x‖⁴_{4,c}` of the base data has caps `3·10¹²T¹⁷`, given
`(γY)⁻¹ ≤ V²` and `l² ≤ V`. -/
private theorem be_obs_fourth (h : BaseExpand_Prim H0 E γ ν U V T) {Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y)
    (hγY : (γ * Y)⁻¹ ≤ V ^ 2) (hN : (Fintype.card (Site l) : ℝ) ≤ V) (a b : Site l) :
    branchStep_cap U (fun q => diagonal (fun x => ((wNorm 4 (baseData H0 E γ Y q (ν q)).mass
      (Stage.colY (baseData H0 E γ Y q (ν q)) x) ^ 4 : ℝ) : ℂ)) a b) (3 * 10 ^ 12 * T ^ 17) := by
  have hT1 := h.one_le_T
  have hV1 := h.one_le
  have hVT : V ≤ T := (le_self_pow₀ hV1 two_ne_zero).trans h.sq_le
  have hN0 : (0 : ℝ) ≤ (Fintype.card (Site l) : ℝ) := Nat.cast_nonneg _
  by_cases hab : a = b
  · subst hab
    -- the real cap
    have cc : branchStep_cap U (fun _ : (Site l → ℝ) × ℝ => (γ * Y)⁻¹) (V ^ 2) :=
      be_cap_const (by rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos hγ hY))]; exact hγY)
    have crr := be_cap_mul h.isOpen (be_cap_rec h a) (be_cap_rec h a)
    have cs : ∀ z, branchStep_cap U (fun q => (baseBranch_G H0 E γ ν q z a).re ^ 2 +
        (baseBranch_G H0 E γ ν q z a).im ^ 2) (8 * T * T + 8 * T * T) := fun z => by
      have := be_cap_add h.isOpen (be_cap_mul h.isOpen (be_cap_Gre h z a) (be_cap_Gre h z a))
        (be_cap_mul h.isOpen (be_cap_Gim h z a) (be_cap_Gim h z a))
      refine be_cap_congr h.isOpen this fun q _ => ?_
      ring
    have css : ∀ z, branchStep_cap U (fun q => ((baseBranch_G H0 E γ ν q z a).re ^ 2 +
        (baseBranch_G H0 E γ ν q z a).im ^ 2) ^ 2) (8 * (8 * T * T + 8 * T * T) *
          (8 * T * T + 8 * T * T)) := fun z => by
      refine be_cap_congr h.isOpen (be_cap_mul h.isOpen (cs z) (cs z)) fun q _ => ?_
      ring
    have cS := be_cap_sum h.isOpen Finset.univ (fun z _ => css z)
    have hc := be_cap_mul h.isOpen cc (be_cap_mul h.isOpen h.cap_beta (be_cap_mul h.isOpen crr cS))
    have hc' := be_cap_clm h.isOpen hc Complex.ofRealCLM zero_le_one
      (be_clm_le_one _ fun z => by rw [Complex.ofRealCLM_apply, Complex.norm_real])
    rw [one_mul] at hc'
    refine be_cap_congr h.isOpen (be_cap_mono hc' ?_) fun q hq => ?_
    · rw [Finset.card_univ]
      set N : ℝ := (Fintype.card (Site l) : ℝ) with hNdef
      have e : 8 * V ^ 2 * (8 * T * (8 * (8 * (576 * T ^ 5) * (576 * T ^ 5)) *
          (N * (8 * (8 * T * T + 8 * T * T) * (8 * T * T + 8 * T * T))))) =
          2783138807808 * (V ^ 2 * N * T ^ 15) := by ring
      have e2 : V ^ 2 * N * T ^ 15 ≤ T * T * T ^ 15 := by
        have : N ≤ T := hN.trans hVT
        have hV2 := h.sq_le
        gcongr
      have e3 : T * T * T ^ 15 = T ^ 17 := by ring
      rw [e]
      nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ T) 17]
    · have hβ : 0 < remVar γ q.2 := mul_pos hγ (Real.exp_pos _)
      have hw : ∀ x, 0 < (ν q x).im := fun x => (h.root q hq).2.2 x
      simp only [diagonal_apply_eq, Complex.ofRealCLM_apply]
      rw [be_w4_eq hγ hY q (ν q) hw hβ a]
      congr 1
      simp only [baseBranch_G]
      ring
  · have h0 : branchStep_cap U (fun _ : (Site l → ℝ) × ℝ => (0 : ℂ)) (3 * 10 ^ 12 * T ^ 17) :=
      be_cap_const (by rw [norm_zero]; positivity)
    refine be_cap_congr h.isOpen h0 fun q _ => ?_
    simp [diagonal_apply_ne _ hab]

end Fourth

/-! ### The inverse on the range of `Π₀` -/

section Inverse

/-- `f·Πf = N⁻¹(∑ f)² ≥ 0`. -/
private theorem be_form_proj (f : Site l → ℝ) :
    0 ≤ f ⬝ᵥ ((constProj : Matrix (Site l) (Site l) ℝ) *ᵥ f) := by
  have e : f ⬝ᵥ ((constProj : Matrix (Site l) (Site l) ℝ) *ᵥ f) =
      (Fintype.card (Site l) : ℝ)⁻¹ * (∑ a, f a) ^ 2 := by
    simp only [dotProduct, mulVec, constProj, of_apply, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [e]
  positivity

/-- The entries of a symmetric `0 ≼ M ≼ tI` are at most `t` in absolute value. -/
private theorem be_entry {M : Matrix (Site l) (Site l) ℝ} (hM : Mᵀ = M) (h0 : LoewnerLe 0 M)
    {t : ℝ} (h1 : LoewnerLe M (t • 1)) (a b : Site l) : |M a b| ≤ t := by
  have hf : ∀ i j : Site l, Pi.single i (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single j 1) = M i j := fun i j => by
    simp [mulVec, dotProduct, Pi.single_apply]
  have hsym : M b a = M a b := by
    have := congrFun (congrFun hM a) b
    rwa [transpose_apply] at this
  have q0 : ∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (M *ᵥ f) := fun f => by
    have := h0 f
    rwa [Matrix.zero_mulVec, dotProduct_zero] at this
  have q1 : ∀ f : Site l → ℝ, f ⬝ᵥ (M *ᵥ f) ≤ t * (f ⬝ᵥ f) := fun f => by
    have := h1 f
    rwa [smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.one_mulVec] at this
  have hs : ∀ i j : Site l, Pi.single i (1 : ℝ) ⬝ᵥ Pi.single j 1 = if i = j then 1 else 0 :=
    fun i j => by
      by_cases h : i = j
      · subst h; simp
      · simp [h]
  have haa := q0 (Pi.single a 1)
  have hbb := q0 (Pi.single b 1)
  have haa1 := q1 (Pi.single a 1)
  rw [hf] at haa hbb
  simp only [hf, hs, ite_true] at haa1
  by_cases hab : a = b
  · subst hab
    rw [abs_le]; constructor <;> linarith
  have e1 := q1 (Pi.single a 1 + Pi.single b 1)
  have e2 := q0 (Pi.single a 1 - Pi.single b 1)
  have e3 := q1 (Pi.single a 1 - Pi.single b 1)
  have e4 := q0 (Pi.single a 1 + Pi.single b 1)
  simp only [mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct,
    sub_dotProduct, hf, hs, ite_true, hab, Ne.symm hab, ite_false, hsym] at e1 e2 e3 e4
  have hbb1 := q1 (Pi.single b 1)
  simp only [hf, hs, ite_true] at hbb1
  rw [abs_le]; constructor <;> nlinarith

/-- A symmetric `L` with `L ≽ V⁻¹Π₀`, `V ≥ 1`, has `L + Π` invertible with inverse entries at
most `V`. -/
theorem be_gap_inv {L : Matrix (Site l) (Site l) ℝ} {V : ℝ} (hV : 1 ≤ V)
    (hLT : Lᵀ = L)
    (hgap : ∀ f : Site l → ℝ, V⁻¹ * (f ⬝ᵥ ((offConst : Matrix (Site l) (Site l) ℝ) *ᵥ f)) ≤
      f ⬝ᵥ (L *ᵥ f)) :
    IsUnit (L + constProj).det ∧
      ∀ a b, |(L + (constProj : Matrix (Site l) (Site l) ℝ))⁻¹ a b| ≤ V := by
  have hV0 : 0 < V := by linarith
  have hVi : V⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hV
  set M : Matrix (Site l) (Site l) ℝ := L + constProj with hM
  have hPT : (constProj : Matrix (Site l) (Site l) ℝ)ᵀ = constProj := by ext a b; rfl
  have hMT : Mᵀ = M := by rw [hM, transpose_add, hLT, hPT]
  have hoff : ∀ f : Site l → ℝ, f ⬝ᵥ ((offConst : Matrix (Site l) (Site l) ℝ) *ᵥ f) =
      f ⬝ᵥ f - f ⬝ᵥ ((constProj : Matrix (Site l) (Site l) ℝ) *ᵥ f) := fun f => by
    rw [offConst, sub_mulVec, dotProduct_sub, Matrix.one_mulVec]
  -- the lower bound `V⁻¹ f·f ≤ f·Mf`
  have hlow : ∀ f : Site l → ℝ, V⁻¹ * (f ⬝ᵥ f) ≤ f ⬝ᵥ (M *ᵥ f) := fun f => by
    have h1 := hgap f
    have h2 := be_form_proj f
    rw [hoff] at h1
    rw [hM, add_mulVec, dotProduct_add]
    nlinarith [mul_nonneg (sub_nonneg.mpr hVi) h2]
  -- invertibility
  have hdet : IsUnit M.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 := hlow x
    rw [hx, dotProduct_zero] at h1
    have h2 : x ⬝ᵥ x ≤ 0 := by
      by_contra hc
      push Not at hc
      have : 0 < V⁻¹ * (x ⬝ᵥ x) := by positivity
      linarith
    exact hx0 (dotProduct_self_eq_zero.mp (le_antisymm h2 (Finset.sum_nonneg fun _ _ =>
      mul_self_nonneg _)))
  refine ⟨hdet, ?_⟩
  have hMi : (M⁻¹)ᵀ = M⁻¹ := by rw [transpose_nonsing_inv, hMT]
  have hMM : M * M⁻¹ = 1 := mul_nonsing_inv _ hdet
  have key : ∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (M⁻¹ *ᵥ f) ∧ f ⬝ᵥ (M⁻¹ *ᵥ f) ≤ V * (f ⬝ᵥ f) := fun f => by
    set g := M⁻¹ *ᵥ f with hg
    have hfg : M *ᵥ g = f := by rw [hg, mulVec_mulVec, hMM, Matrix.one_mulVec]
    have hsym : f ⬝ᵥ g = g ⬝ᵥ (M *ᵥ g) := by
      calc f ⬝ᵥ g = (M *ᵥ g) ⬝ᵥ g := by rw [hfg]
        _ = g ⬝ᵥ (M *ᵥ g) := dotProduct_comm _ _
    have hl := hlow g
    have hgg : 0 ≤ g ⬝ᵥ g := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    rw [← hsym] at hl
    refine ⟨by nlinarith [mul_nonneg (inv_pos.mpr hV0).le hgg], ?_⟩
    have h2 : 0 ≤ (g - V • f) ⬝ᵥ (g - V • f) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h2' : (g - V • f) ⬝ᵥ (g - V • f) =
        g ⬝ᵥ g - 2 * V * (g ⬝ᵥ f) + V ^ 2 * (f ⬝ᵥ f) := by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm f g]
      ring
    have h3 : g ⬝ᵥ g ≤ V * (g ⬝ᵥ f) := by
      have := mul_le_mul_of_nonneg_left hl hV0.le
      rw [← mul_assoc, mul_inv_cancel₀ hV0.ne', one_mul] at this
      rw [dotProduct_comm g f]
      exact this
    have h4 : V * (g ⬝ᵥ f) ≤ V * (V * (f ⬝ᵥ f)) := by
      rw [h2'] at h2
      nlinarith [h2, h3]
    have h5 := le_of_mul_le_mul_left h4 hV0
    rw [dotProduct_comm g f] at h5
    exact h5
  refine be_entry hMi (fun f => ?_) (t := V) (fun f => ?_)
  · rw [Matrix.zero_mulVec, dotProduct_zero]
    exact (key f).1
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.one_mulVec]
    exact (key f).2

end Inverse

/-! ### The observable `𝒦` -/

section Kobs

variable {H0 : Matrix (Site l) (Site l) ℂ} {E γ V T : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
  {U : Set ((Site l → ℝ) × ℝ)}

/-- `𝓛_ab` of the base data has caps `65600V²T⁶`, given `γY ≤ V²`. -/
theorem be_cap_lap (h : BaseExpand_Prim H0 E γ ν U V T) {Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y)
    (hγY : γ * Y ≤ V ^ 2) (a b : Site l) :
    branchStep_cap U (fun q => (baseData H0 E γ Y q (ν q)).Lap a b) (65600 * V ^ 2 * T ^ 6) := by
  have hT1 := h.one_le_T
  have hV1 := h.one_le
  have cmass := be_cap_mul h.isOpen h.cap_beta
    (be_cap_mul h.isOpen (be_cap_im h a) (be_cap_im h a))
  have cδ := be_cap_smul h.isOpen cmass (if a = b then 1 else 0)
  have cT0 := be_cap_mul h.isOpen
    (be_cap_mul h.isOpen (be_cap_mul h.isOpen h.cap_beta h.cap_beta)
      (be_cap_mul h.isOpen (be_cap_im h a) (be_cap_im h b)))
    (be_cap_add h.isOpen (be_cap_mul h.isOpen (be_cap_Gre h a b) (be_cap_Gre h a b))
      (be_cap_mul h.isOpen (be_cap_Gim h a b) (be_cap_Gim h a b)))
  have cF := be_cap_smul h.isOpen (be_cap_sub h.isOpen cδ cT0) (γ * Y)
  refine be_cap_congr h.isOpen (be_cap_mono cF ?_) fun q hq => ?_
  · have hγY' : |γ * Y| ≤ V ^ 2 := by rw [abs_of_pos (mul_pos hγ hY)]; exact hγY
    have hδ : |(if a = b then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
    have hT3 : T ^ 3 ≤ T ^ 6 := pow_le_pow_right₀ hT1 (by norm_num)
    have hT0 : 0 ≤ T ^ 6 := by positivity
    have e1 : |(if a = b then (1 : ℝ) else 0)| * (8 * T * (8 * T * T)) ≤ 64 * T ^ 6 := by
      have : 8 * T * (8 * T * T) = 64 * T ^ 3 := by ring
      rw [this]
      have h64 : 0 ≤ 64 * T ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hδ h64]
    have e2 : 8 * (8 * (8 * T * T) * (8 * T * T)) * (8 * T * T + 8 * T * T) = 65536 * T ^ 6 := by
      ring
    have hin : |(if a = b then (1 : ℝ) else 0)| * (8 * T * (8 * T * T)) +
        8 * (8 * (8 * T * T) * (8 * T * T)) * (8 * T * T + 8 * T * T) ≤ 65600 * T ^ 6 := by
      rw [e2]
      linarith
    have hin0 : 0 ≤ |(if a = b then (1 : ℝ) else 0)| * (8 * T * (8 * T * T)) +
        8 * (8 * (8 * T * T) * (8 * T * T)) * (8 * T * T + 8 * T * T) := by positivity
    calc |γ * Y| * (|(if a = b then (1 : ℝ) else 0)| * (8 * T * (8 * T * T)) +
          8 * (8 * (8 * T * T) * (8 * T * T)) * (8 * T * T + 8 * T * T)) ≤
        V ^ 2 * (65600 * T ^ 6) := mul_le_mul hγY' hin hin0 (by positivity)
      _ = 65600 * V ^ 2 * T ^ 6 := by ring
  · exact (be_lap_eq hγ hY q (ν q) a b ((h.root q hq).2.2 a) ((h.root q hq).2.2 b)).symm

/-- The statement of `offConstInv_caps` at a fixed size, with the constant `Ck`. -/
def BaseExpand_Kcap (l : ℕ) [NeZero l] (Ck : ℝ) : Prop :=
  ∀ (F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℝ) (W : Set ((Site l → ℝ) × ℝ))
    (K₁ K₂ : ℝ), IsOpen W → (∀ a b, ContDiffOn ℝ 3 (fun q => F q a b) W) →
    (∀ q ∈ W, IsUnit (F q + constProj).det) → 1 ≤ K₁ → 1 ≤ K₂ →
    (∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3, ∀ a b,
      ‖iteratedFDeriv ℝ j (fun q' => F q' a b) q‖ ≤ K₁) →
    (∀ q ∈ W, ∀ a b, |(F q + constProj : Matrix (Site l) (Site l) ℝ)⁻¹ a b| ≤ K₂) →
    ∀ a b, ContDiffOn ℝ 3 (fun q => offConstInv (F q) a b) W ∧
      ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3,
        ‖iteratedFDeriv ℝ j (fun q' => offConstInv (F q') a b) q‖ ≤
          Ck * (Fintype.card (Site l) : ℝ) ^ 6 * K₁ ^ 3 * K₂ ^ 4

/-- The observable `𝒦 = 𝓛⁻¹` on the range of `Π₀` of the base data is `C³` with derivatives of
order `1` to `3` at most `C_k N⁶K₁³K₂⁴`, `K₁ = 65600V²T⁶`, `K₂ = 2V²`, given the inverse of
`𝓛 + Π` on the ball. -/
private theorem be_obs_K (h : BaseExpand_Prim H0 E γ ν U V T) {Y Ck : ℝ}
    (hk : BaseExpand_Kcap l Ck) (hγ : 0 < γ) (hY : 0 < Y) (hγY : γ * Y ≤ V ^ 2)
    (hunit : ∀ q ∈ U, IsUnit ((baseData H0 E γ Y q (ν q)).Lap + constProj).det)
    (hinv : ∀ q ∈ U, ∀ a b, |((baseData H0 E γ Y q (ν q)).Lap +
      (constProj : Matrix (Site l) (Site l) ℝ))⁻¹ a b| ≤ 2 * V ^ 2) (a b : Site l) :
    ContDiffOn ℝ 3 (fun q => ((offConstInv (baseData H0 E γ Y q (ν q)).Lap).map
        fun r => (r : ℂ)) a b) U ∧
      ∀ q ∈ U, ∀ j ∈ Finset.Icc 1 3,
        ‖iteratedFDeriv ℝ j (fun q' => ((offConstInv (baseData H0 E γ Y q' (ν q')).Lap).map
          fun r => (r : ℂ)) a b) q‖ ≤
          Ck * (Fintype.card (Site l) : ℝ) ^ 6 * (65600 * V ^ 2 * T ^ 6) ^ 3 * (2 * V ^ 2) ^ 4 := by
  have hT1 := h.one_le_T
  have hV1 := h.one_le
  have hK₁ : 1 ≤ 65600 * V ^ 2 * T ^ 6 := by
    have h1 : 1 ≤ V ^ 2 := one_le_pow₀ hV1
    have h2 : 1 ≤ T ^ 6 := one_le_pow₀ hT1
    nlinarith
  have hK₂ : 1 ≤ 2 * V ^ 2 := by nlinarith [one_le_pow₀ (n := 2) hV1]
  have hFc : ∀ a b, ContDiffOn ℝ 3 (fun q => (baseData H0 E γ Y q (ν q)).Lap a b) U :=
    fun a b => (be_cap_lap h hγ hY hγY a b).2.1
  have hD : ∀ q ∈ U, ∀ j ∈ Finset.Icc 1 3, ∀ a b,
      ‖iteratedFDeriv ℝ j (fun q' => (baseData H0 E γ Y q' (ν q')).Lap a b) q‖ ≤
        65600 * V ^ 2 * T ^ 6 := fun q hq j hj a b =>
    (be_cap_lap h hγ hY hγY a b).2.2 q hq j (Finset.mem_Icc.mp hj).2
  have key := hk (fun q => (baseData H0 E γ Y q (ν q)).Lap) U (65600 * V ^ 2 * T ^ 6) (2 * V ^ 2)
    h.isOpen hFc hunit hK₁ hK₂ hD hinv a b
  have e : (fun q => ((offConstInv (baseData H0 E γ Y q (ν q)).Lap).map
      fun r => (r : ℂ)) a b) = Complex.ofRealLI ∘ fun q => offConstInv
        (baseData H0 E γ Y q (ν q)).Lap a b := rfl
  rw [e]
  refine ⟨Complex.ofRealCLM.contDiff.comp_contDiffOn key.1, fun q hq j hj => ?_⟩
  rw [LinearIsometry.norm_iteratedFDeriv_comp_left Complex.ofRealLI
    (key.1.contDiffAt (h.isOpen.mem_nhds hq)) (by exact_mod_cast (Finset.mem_Icc.mp hj).2)]
  exact key.2 q hq j hj

end Kobs

/-! ### The step ball and the perturbation of an inverse -/

/-- The step ball `{‖Z' − Z‖_∞ + |s' − s| < r}` is open and convex, and contains the norm
ball of the same radius. -/
theorem be_W (p : (Site l → ℝ) × ℝ) (r : ℝ) :
    IsOpen {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < r} ∧
      Convex ℝ {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < r} ∧
      ∀ q : (Site l → ℝ) × ℝ, ‖q - p‖ ≤ ‖q.1 - p.1‖ + |q.2 - p.2| := by
  refine ⟨isOpen_lt (by fun_prop) continuous_const, ?_, fun q => ?_⟩
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    obtain rfl : b = 1 - a := by linarith
    have e1 : (a • x + (1 - a) • y).1 - p.1 = a • (x.1 - p.1) + (1 - a) • (y.1 - p.1) := by
      simp only [Prod.fst_add, Prod.smul_fst]; module
    have e2 : (a • x + (1 - a) • y).2 - p.2 = a * (x.2 - p.2) + (1 - a) * (y.2 - p.2) := by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
    have n1 : ‖(a • x + (1 - a) • y).1 - p.1‖ ≤ a * ‖x.1 - p.1‖ + (1 - a) * ‖y.1 - p.1‖ := by
      rw [e1]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have n2 : |(a • x + (1 - a) • y).2 - p.2| ≤ a * |x.2 - p.2| + (1 - a) * |y.2 - p.2| := by
      rw [e2]
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    rcases le_total (‖x.1 - p.1‖ + |x.2 - p.2|) (‖y.1 - p.1‖ + |y.2 - p.2|) with h | h
    · nlinarith
    · nlinarith
  · refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
    · rw [Prod.fst_sub]; linarith [abs_nonneg (q.2 - p.2)]
    · rw [Prod.snd_sub, Real.norm_eq_abs]; linarith [norm_nonneg (q.1 - p.1)]

/-- Entrywise perturbation of `(F + Π)⁻¹` along a convex open set by the mean value
inequality. -/
theorem be_Kpert {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℝ}
    {W : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ} (hWo : IsOpen W) (hWc : Convex ℝ W)
    (hp : p ∈ W) (hF : ∀ a b, ContDiffOn ℝ 3 (fun q => F q a b) W) {K₁ K r : ℝ}
    (hD : ∀ q ∈ W, ∀ a b, ‖iteratedFDeriv ℝ 1 (fun q' => F q' a b) q‖ ≤ K₁)
    (hr : ∀ q ∈ W, ‖q - p‖ ≤ r) (hpdet : IsUnit (F p + constProj).det)
    (hK : ∀ a b, |(F p + (constProj : Matrix (Site l) (Site l) ℝ))⁻¹ a b| ≤ K)
    (hsmall : (Fintype.card (Site l) : ℝ) ^ 2 * K * (K₁ * r) ≤ 1 / 2) :
    ∀ q ∈ W, IsUnit (F q + constProj).det ∧
      ∀ a b, |(F q + (constProj : Matrix (Site l) (Site l) ℝ))⁻¹ a b| ≤
        2 * Fintype.card (Site l) * K := by
  intro q hq
  obtain ⟨a0⟩ : Nonempty (Site l) := inferInstance
  have hK₁ : 0 ≤ K₁ := (norm_nonneg _).trans (hD p hp a0 a0)
  have hE : ∀ a b, |(F q - F p) a b| ≤ K₁ * r := fun a b => by
    have h := hWc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun q' => F q' a b)
      (fun x hx => ((hF a b).contDiffAt (hWo.mem_nhds hx)).differentiableAt (by norm_num))
      (fun x hx => by rw [← norm_iteratedFDeriv_one]; exact hD x hx a b) hp hq
    rw [Real.norm_eq_abs] at h
    rw [Matrix.sub_apply]
    exact h.trans (mul_le_mul_of_nonneg_left (hr q hq) hK₁)
  have e : F p + constProj + (F q - F p) = F q + constProj := by abel
  have h := matrix_inv_perturb hpdet hK hE hsmall
  rw [e] at h
  exact h

/-! ### All tracked observables -/

section AllObs

variable {H0 : Matrix (Site l) (Site l) ℂ} {E γ V T : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
  {U : Set ((Site l → ℝ) × ℝ)}

/-- A cap gives smoothness and the derivative bounds of order `1` to `3`. -/
private theorem be_cap_out {f : (Site l → ℝ) × ℝ → ℂ} {K K' : ℝ}
    (hc : branchStep_cap U f K) (hK : K ≤ K') :
    ContDiffOn ℝ 3 f U ∧ ∀ q ∈ U, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j f q‖ ≤ K' :=
  ⟨hc.2.1, fun q hq j hj => (hc.2.2 q hq j (Finset.mem_Icc.mp hj).2).trans hK⟩

/-- The common cap constant of the tracked observables. -/
def baseExpand_C0 (Ck : ℝ) (J : ℕ) : ℝ :=
  16 * 65600 ^ 3 * Ck + 3 * 10 ^ 12 + 18874368 ^ J + 200

/-- Restriction of the primitive caps to a smaller open set. -/
private theorem be_prim_mono {W : Set ((Site l → ℝ) × ℝ)} (h : BaseExpand_Prim H0 E γ ν U V T)
    (hW : IsOpen W) (hWU : W ⊆ U) : BaseExpand_Prim H0 E γ ν W V T := by
  have sub : ∀ {f : (Site l → ℝ) × ℝ → ℂ} {K : ℝ}, branchStep_cap U f K → branchStep_cap W f K :=
    fun hf => ⟨hf.1, hf.2.1.mono hWU, fun q hq j hj => hf.2.2 q (hWU hq) j hj⟩
  have subr : ∀ {f : (Site l → ℝ) × ℝ → ℝ} {K : ℝ}, branchStep_cap U f K → branchStep_cap W f K :=
    fun hf => ⟨hf.1, hf.2.1.mono hWU, fun q hq j hj => hf.2.2 q (hWU hq) j hj⟩
  exact ⟨hW, h.one_le, h.one_le_T, h.sq_le, fun q hq => h.root q (hWU hq),
    fun q hq => h.field q (hWU hq), fun q hq => h.beta_lo q (hWU hq), subr h.cap_beta,
    fun x => sub (h.cap_nu x), fun a b => sub (h.cap_G a b)⟩

/-- The tracked observables of a base node are `C³` on the ball with derivatives of order `1`
to `3` at most `c₀T^{31+10J}`, `T = (C_d + 16)V^{A+2}`. -/
private theorem be_obs_caps (h : BaseExpand_Prim H0 E γ ν U V T) {Y Ck : ℝ} (J : ℕ) (hCk : 0 < Ck)
    (hk : BaseExpand_Kcap l Ck) (hγ : 0 < γ) (hY : 0 < Y) (hγY : γ * Y ≤ V ^ 2) (hYi : Y⁻¹ ≤ V)
    (hγYi : (γ * Y)⁻¹ ≤ V ^ 2) (hN : (Fintype.card (Site l) : ℝ) ≤ V)
    (hunit : ∀ q ∈ U, IsUnit ((baseData H0 E γ Y q (ν q)).Lap + constProj).det)
    (hinv : ∀ q ∈ U, ∀ a b, |((baseData H0 E γ Y q (ν q)).Lap +
      (constProj : Matrix (Site l) (Site l) ℝ))⁻¹ a b| ≤ 2 * V ^ 2)
    {X : RespData l → Matrix (Site l) (Site l) ℂ} (hX : X ∈ baseObs (l := l) J) (a b : Site l) :
    ContDiffOn ℝ 3 (fun q => X (baseData H0 E γ Y q (ν q)) a b) U ∧
      ∀ q ∈ U, ∀ j ∈ Finset.Icc 1 3,
        ‖iteratedFDeriv ℝ j (fun q' => X (baseData H0 E γ Y q' (ν q')) a b) q‖ ≤
          baseExpand_C0 Ck J * T ^ (31 + 10 * J) := by
  have hT1 := h.one_le_T
  have hV1 := h.one_le
  have hV2T := h.sq_le
  have hVT : V ≤ T := (le_self_pow₀ hV1 two_ne_zero).trans hV2T
  have hNT : (Fintype.card (Site l) : ℝ) ≤ T := hN.trans hVT
  have hN0 : (0 : ℝ) ≤ Fintype.card (Site l) := Nat.cast_nonneg _
  have hc0 : 0 ≤ baseExpand_C0 Ck J := by unfold baseExpand_C0; positivity
  have hTp : ∀ k : ℕ, k ≤ 31 + 10 * J → T ^ k ≤ T ^ (31 + 10 * J) := fun k hk =>
    pow_le_pow_right₀ hT1 hk
  have hTpos : ∀ k : ℕ, 0 < T ^ k := fun k => pow_pos (by linarith) k
  have hc1 : 8 ≤ baseExpand_C0 Ck J := by
    unfold baseExpand_C0
    nlinarith [one_le_pow₀ (n := J) (by norm_num : (1 : ℝ) ≤ 18874368),
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 16 * 65600 ^ 3) hCk.le]
  have hc2 : 128 ≤ baseExpand_C0 Ck J := by
    unfold baseExpand_C0
    nlinarith [one_le_pow₀ (n := J) (by norm_num : (1 : ℝ) ≤ 18874368),
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 16 * 65600 ^ 3) hCk.le]
  have hc3 : 3 * 10 ^ 12 ≤ baseExpand_C0 Ck J := by
    unfold baseExpand_C0
    nlinarith [one_le_pow₀ (n := J) (by norm_num : (1 : ℝ) ≤ 18874368),
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 16 * 65600 ^ 3) hCk.le]
  have hc4 : 16 * 65600 ^ 3 * Ck ≤ baseExpand_C0 Ck J := by
    unfold baseExpand_C0
    nlinarith [one_le_pow₀ (n := J) (by norm_num : (1 : ℝ) ≤ 18874368)]
  have hc5 : (18874368 : ℝ) ^ J ≤ baseExpand_C0 Ck J := by
    unfold baseExpand_C0
    nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 16 * 65600 ^ 3) hCk.le]
  have hT2 : T ^ 2 ≤ T ^ (31 + 10 * J) := hTp 2 (by omega)
  have hT3 : T ^ 3 ≤ T ^ (31 + 10 * J) := hTp 3 (by omega)
  have hT17 : T ^ 17 ≤ T ^ (31 + 10 * J) := hTp 17 (by omega)
  simp only [baseObs, Set.mem_ofPred_eq] at hX
  rcases hX with rfl | rfl | rfl | rfl | ⟨j, hj, rfl⟩ | rfl
  · -- the field
    refine be_cap_out (be_obs_field h hY hYi a b) ?_
    have e1 : 8 * V * T ≤ 8 * T ^ 2 := by nlinarith
    calc 8 * V * T ≤ 8 * T ^ 2 := e1
      _ ≤ baseExpand_C0 Ck J * T ^ (31 + 10 * J) := by nlinarith [hTpos 2]
  · -- `Q`
    refine be_cap_out (be_obs_Q h hY a b) ?_
    nlinarith [hTpos 3]
  · -- `𝒫^♮`
    refine be_cap_out (be_obs_pNat h hY a b) ?_
    nlinarith [hTpos 3]
  · -- `𝒦`
    refine (fun k => ⟨k.1, fun q hq j hj => (k.2 q hq j hj).trans ?_⟩)
      (be_obs_K h hk hγ hY hγY hunit hinv a b)
    set N : ℝ := (Fintype.card (Site l) : ℝ) with hNdef
    have e : Ck * N ^ 6 * (65600 * V ^ 2 * T ^ 6) ^ 3 * (2 * V ^ 2) ^ 4 =
        (16 * 65600 ^ 3 * Ck) * (N ^ 6 * (V ^ 2) ^ 3 * (V ^ 2) ^ 4 * T ^ 18) := by ring
    have e2 : N ^ 6 * (V ^ 2) ^ 3 * (V ^ 2) ^ 4 * T ^ 18 ≤ T ^ 6 * T ^ 3 * T ^ 4 * T ^ 18 := by
      have h1 : N ^ 6 ≤ T ^ 6 := pow_le_pow_left₀ hN0 hNT 6
      have h2 : (V ^ 2) ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by positivity) hV2T 3
      have h3 : (V ^ 2) ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ (by positivity) hV2T 4
      gcongr
    have e3 : T ^ 6 * T ^ 3 * T ^ 4 * T ^ 18 = T ^ 31 := by ring
    have e4 : T ^ 31 ≤ T ^ (31 + 10 * J) := hTp 31 (by omega)
    rw [e]
    have hCk' : 0 ≤ 16 * 65600 ^ 3 * Ck := by positivity
    calc (16 * 65600 ^ 3 * Ck) * (N ^ 6 * (V ^ 2) ^ 3 * (V ^ 2) ^ 4 * T ^ 18) ≤
          (16 * 65600 ^ 3 * Ck) * T ^ 31 := by
          refine mul_le_mul_of_nonneg_left (e2.trans (le_of_eq e3)) hCk'
      _ ≤ baseExpand_C0 Ck J * T ^ (31 + 10 * J) :=
          mul_le_mul hc4 e4 (hTpos 31).le hc0
  · -- `𝒬^j 1`
    by_cases hab : a = b
    · subst hab
      have hQ := be_cap_Qpow h (fun a b => be_cap_Qd h a b) j a
      refine be_cap_out (be_cap_congr h.isOpen hQ fun q _ => ?_) ?_
      · change _ = diagonal (((baseData H0 E γ Y q (ν q)).Qd) ^ j *ᵥ fun _ => (1 : ℂ)) a a
        rw [be_Qd_eq hY q, diagonal_apply_eq]
      · have hb : 0 ≤ 8 * (Fintype.card (Site l) : ℝ) * (2359296 * T ^ 9) := by positivity
        have h1 : 8 * (Fintype.card (Site l) : ℝ) * (2359296 * T ^ 9) ≤ 18874368 * T ^ 10 := by
          have : 8 * (Fintype.card (Site l) : ℝ) * (2359296 * T ^ 9) =
              18874368 * ((Fintype.card (Site l) : ℝ) * T ^ 9) := by ring
          rw [this]
          have : (Fintype.card (Site l) : ℝ) * T ^ 9 ≤ T * T ^ 9 :=
            mul_le_mul_of_nonneg_right hNT (by positivity)
          nlinarith [pow_succ' T 9]
        calc (8 * (Fintype.card (Site l) : ℝ) * (2359296 * T ^ 9)) ^ j ≤
            (18874368 * T ^ 10) ^ j := pow_le_pow_left₀ hb h1 j
          _ = 18874368 ^ j * T ^ (10 * j) := by rw [mul_pow, ← pow_mul]
          _ ≤ 18874368 ^ J * T ^ (10 * J) := by
            refine mul_le_mul (pow_le_pow_right₀ (by norm_num) hj) (pow_le_pow_right₀ hT1
              (by omega)) (hTpos _).le (by positivity)
          _ ≤ baseExpand_C0 Ck J * T ^ (31 + 10 * J) :=
            mul_le_mul hc5 (pow_le_pow_right₀ hT1 (by omega)) (hTpos _).le hc0
    · have h0 : branchStep_cap U (fun _ : (Site l → ℝ) × ℝ => (0 : ℂ)) 0 :=
        be_cap_const (by simp)
      refine be_cap_out (be_cap_congr h.isOpen h0 fun q _ => ?_) (by positivity)
      simp [diagonal_apply_ne _ hab]
  · -- the fourth moment
    refine be_cap_out (be_obs_fourth h hγ hY hγYi hN a b) ?_
    calc 3 * 10 ^ 12 * T ^ 17 ≤ baseExpand_C0 Ck J * T ^ (31 + 10 * J) :=
          mul_le_mul hc3 hT17 (hTpos 17).le hc0

end AllObs

/-! ### The grid expansion of one entry -/

section Expand

/-- `e^{-x} ≤ 1 - x + x²/2` for `x ≥ 0`. -/
private theorem be_exp_neg_le {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 := Real.exp_pos (-x)
  have h4 : 0 < 1 + x + x ^ 2 / 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h3.le, sq_nonneg (x ^ 2)]

omit [NeZero l] in
/-- The step variance `β_s − β_{s'}` against `β_sΔs`, `β_s = γe^{−s}`. -/
private theorem be_var (γ : ℝ) {s s' : ℝ} (hs : s ≤ s') (hγ : 0 ≤ γ) :
    |(remVar γ s - remVar γ s') - remVar γ s * (s' - s)| ≤ remVar γ s * (s' - s) ^ 2 / 2 := by
  have hΔ0 : 0 ≤ s' - s := sub_nonneg.mpr hs
  have hβ : 0 ≤ remVar γ s := mul_nonneg hγ (Real.exp_pos _).le
  have hv : remVar γ s - remVar γ s' = remVar γ s * (1 - Real.exp (-(s' - s))) := by
    simp only [remVar]
    rw [show -s' = -s + -(s' - s) by ring, Real.exp_add]
    ring
  have h1 : -(s' - s) + 1 ≤ Real.exp (-(s' - s)) := Real.add_one_le_exp _
  have h2 := be_exp_neg_le hΔ0
  rw [hv, abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h2 hβ]
  · nlinarith [mul_le_mul_of_nonneg_left h1 hβ, mul_nonneg hβ (sq_nonneg (s' - s))]

/-- A bilinear form at `c` in coordinates: `D[c, c] = ∑_{y,y′} c_y c_{y′} D[e_y, e_{y′}]`. -/
private theorem be_bilin (D : (Site l → ℝ) →L[ℝ] (Site l → ℝ) →L[ℝ] ℂ) (c : Site l → ℝ) :
    D c c = ∑ y, ∑ y', (c y : ℂ) * (c y' : ℂ) * D (Pi.single y 1) (Pi.single y' 1) := by
  have hc : c = ∑ y, c y • (Pi.single y 1 : Site l → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single c]
    refine Finset.sum_congr rfl fun y _ => ?_
    ext x
    simp [Pi.single_apply]
  conv_lhs => rw [hc]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  ring

/-- Second-order expansion of one entry of `F` over a step `p → p'` inside a convex open set on
which the entry is `C³` with second and third derivatives at most `K`. -/
private theorem be_expand {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ}
    {W : Set ((Site l → ℝ) × ℝ)} {p p' : (Site l → ℝ) × ℝ} {γ K K' : ℝ} (hγ : 0 ≤ γ)
    (hWo : IsOpen W) (hWc : Convex ℝ W) (hpW : p ∈ W) (hp'W : p' ∈ W) (hs : p.2 ≤ p'.2)
    (hs1 : p'.2 - p.2 ≤ 1) (a b : Site l) (hFd : ContDiffOn ℝ 3 (fun q => F q a b) W)
    (hFb : ∀ r ∈ W, ‖iteratedFDeriv ℝ 2 (fun q => F q a b) r‖ ≤ K ∧
      ‖iteratedFDeriv ℝ 3 (fun q => F q a b) r‖ ≤ K)
    (hK : (2 + (Fintype.card (Site l) : ℝ) * remVar γ p.2) * K ≤ K') :
    ‖F p' a b - F p a b - ((p'.2 - p.2 : ℝ) : ℂ) * genM γ F p a b -
        (∑ y, ((p'.1 y - p.1 y : ℝ) : ℂ) * comparisonStep_lin F p y a b) -
        ((1 / 2 : ℂ) * ((fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) ⬝ᵥ
          (comparisonStep_quad F p a b *ᵥ fun y => ((p'.1 y - p.1 y : ℝ) : ℂ))) -
          (((remVar γ p.2 - remVar γ p'.2) / 2 : ℝ) : ℂ) * (comparisonStep_quad F p a b).trace)‖ ≤
      K' * (‖p'.1 - p.1‖ ^ 3 + (p'.2 - p.2) ^ (3 / 2 : ℝ)) := by
  have hv := be_var γ hs hγ
  have ht := branch_step_taylor (X := fun q => F q a b) (W := W) (p := p) (q := p') (γ := γ)
    (K := K) (v := remVar γ p.2 - remVar γ p'.2) hWo hWc hFd hpW hp'W hFb hγ
    (sub_nonneg.mpr hs) hs1 hv
  set dZ : Site l → ℂ := fun y => ((p'.1 y - p.1 y : ℝ) : ℂ) with hdZ
  have e4 : fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 (p'.1 - p.1) =
      ∑ y, dZ y * comparisonStep_lin F p y a b := by
    conv_lhs => rw [← Finset.univ_sum_single (p'.1 - p.1)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show Pi.single y ((p'.1 - p.1) y) = (p'.1 y - p.1 y) • (Pi.single y 1 : Site l → ℝ) by
      ext x; simp [Pi.single_apply], map_smul, Complex.real_smul]
    rfl
  have e5 : iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2) a b) p.1 (fun _ => p'.1 - p.1) =
      dZ ⬝ᵥ (comparisonStep_quad F p a b *ᵥ dZ) := by
    rw [iteratedFDeriv_two_apply, be_bilin]
    simp only [dotProduct, mulVec, Finset.mul_sum, comparisonStep_quad, of_apply,
      iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, dZ]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    simp only [Pi.sub_apply]
    push_cast
    ring
  have e6 : (comparisonStep_quad F p a b).trace = ∑ y, iteratedFDeriv ℝ 2
      (fun Z => F (Z, p.2) a b) p.1 (fun _ => Pi.single y 1) := by
    simp only [Matrix.trace, Matrix.diag, comparisonStep_quad, of_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    funext i
    fin_cases i <;> rfl
  have e3 : genM γ F p a b = gen γ (fun q => F q a b) p := rfl
  have hR : 0 ≤ ‖p'.1 - p.1‖ ^ 3 + (p'.2 - p.2) ^ (3 / 2 : ℝ) := by
    have := Real.rpow_nonneg (sub_nonneg.mpr hs) (3 / 2 : ℝ)
    positivity
  rw [e3, ← e4, e6]
  rw [e5] at ht
  have key : F p' a b - F p a b - ((p'.2 - p.2 : ℝ) : ℂ) * gen γ (fun q => F q a b) p -
      fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 (p'.1 - p.1) -
      ((1 / 2 : ℂ) * (dZ ⬝ᵥ (comparisonStep_quad F p a b *ᵥ dZ)) -
        (((remVar γ p.2 - remVar γ p'.2) / 2 : ℝ) : ℂ) * ∑ y, iteratedFDeriv ℝ 2
          (fun Z => F (Z, p.2) a b) p.1 (fun _ => Pi.single y 1)) =
      F p' a b - F p a b - ((p'.2 - p.2 : ℝ) : ℂ) * gen γ (fun q => F q a b) p -
        fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 (p'.1 - p.1) -
        (1 / 2 : ℂ) * (dZ ⬝ᵥ (comparisonStep_quad F p a b *ᵥ dZ) -
          ((remVar γ p.2 - remVar γ p'.2 : ℝ) : ℂ) * ∑ y, iteratedFDeriv ℝ 2
            (fun Z => F (Z, p.2) a b) p.1 (fun _ => Pi.single y 1)) := by
    push_cast
    ring
  rw [key]
  exact ht.trans (mul_le_mul_of_nonneg_right hK hR)

end Expand

/-! ### The symmetry of `𝓛` and the main theorem -/

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal has real entries. -/
private theorem be_real {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) (Z : Site l → ℝ) :
    ∀ x z, (respHam' H0 Z x z).im = 0 := by
  intro x z
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [hH.2 x z, h2, add_zero]

/-- `𝓛` of the base data at a positive root of a real symmetric base is symmetric. -/
private theorem be_lap_symm {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) (hY : 0 < Y) (q : (Site l → ℝ) × ℝ) (w : Site l → ℂ)
    (hr : IsPositiveRoot (respHam' H0 q.1) E (remVar γ q.2) w) :
    (baseData H0 E γ Y q w).Lapᵀ = (baseData H0 E γ Y q w).Lap := by
  ext a b
  rw [transpose_apply]
  have hsym := root_resolvent_symm (be_herm hH q.1) (be_real hH q.1) (E := E)
    (β := remVar γ q.2) (w := w) hr.1 a b
  rw [be_lap_eq hγ hY q w b a (hr.2.2 b) (hr.2.2 a),
    be_lap_eq hγ hY q w a b (hr.2.2 a) (hr.2.2 b), hsym]
  by_cases h : a = b
  · subst h
    rfl
  · simp only [h, Ne.symm h, ite_false]
    ring

/-- The number of sites is `l²`. -/
private theorem be_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

omit [NeZero l] in
/-- `V ≥ l² ≥ 1`. -/
private theorem be_V1 {V : ℝ} (hV : (l : ℝ) ^ 2 ≤ V) (hl : 1 ≤ l) : 1 ≤ V :=
  (one_le_pow₀ (by exact_mod_cast hl)).trans hV

/-- The base form of `comparisonStep_expand` at one node of a base `H₀`: each entry of a
tracked observable moves by `Δs·gen + ΔZ·∂ + ½ΔZᵀHΔZ − (v/2)tr H` up to
`C₁V^{A₁}(‖ΔZ‖³ + Δs^{3/2})`; `𝒦` needs the polynomial gap of `𝓛` at the node. -/
theorem baseStep_expand (C₀ : ℝ) (hC₀ : 1 ≤ C₀) (J : ℕ) : ∃ C₁ A₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧
    ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y V ρ : ℝ)
      (p p' : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ),
    RealSym H0 → 0 < γ → 0 < Y → V⁻¹ ≤ γ → γ ≤ V → V⁻¹ ≤ Y → Y ≤ V →
    (l : ℝ) ^ 2 ≤ V → (remVar γ p.2)⁻¹ ≤ V →
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀ →
    InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) C₀ →
    FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) V →
    (∀ f : Site l → ℝ, V⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) ≤
      f ⬝ᵥ ((baseData H0 E γ Y p ν₀).Lap *ᵥ f)) →
    0 < ρ → ρ ≤ 1 / (1000 * C₀) * V ^ (-18 : ℝ) → p.2 ≤ p'.2 →
    ‖p'.1 - p.1‖ + (p'.2 - p.2) < 1 / C₁ * V ^ (-A₁) * ρ →
    ∀ X ∈ baseObs (l := l) J, ∀ a b : Site l,
      let F := baseObsFn H0 E γ Y ρ X ν₀
      let H := comparisonStep_quad F p a b
      let dZ : Site l → ℂ := fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)
      ‖F p' a b - F p a b - ((p'.2 - p.2 : ℝ) : ℂ) * genM γ F p a b -
          (∑ y, dZ y * comparisonStep_lin F p y a b) -
          ((1 / 2 : ℂ) * (dZ ⬝ᵥ (H *ᵥ dZ)) -
            (((remVar γ p.2 - remVar γ p'.2) / 2 : ℝ) : ℂ) * H.trace)‖ ≤
        C₁ * V ^ A₁ * (‖p'.1 - p.1‖ ^ 3 + (p'.2 - p.2) ^ (3 / 2 : ℝ)) := by
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := baseStep_branch C₀ hC₀
  obtain ⟨Ck, hCk, hk⟩ := offConstInv_caps
  set M : ℕ := 31 + 10 * J with hM
  have hc0 : 0 ≤ baseExpand_C0 Ck J := by unfold baseExpand_C0; positivity
  set C₁ : ℝ := 3 * baseExpand_C0 Ck J * (Cd + 16) ^ M + 1000 * C₀ + 131200 * (Cd + 16) ^ 6 + 1
    with hC₁
  set A₁ : ℝ := 3 + (A + 2) * M + 18 + (6 * A + 17) with hA₁
  have hC₁a : 1000 * C₀ ≤ C₁ := by
    have : 0 ≤ 3 * baseExpand_C0 Ck J * (Cd + 16) ^ M := by positivity
    have : 0 ≤ 131200 * (Cd + 16) ^ 6 := by positivity
    linarith
  have hC₁b : 131200 * (Cd + 16) ^ 6 ≤ C₁ := by
    have : 0 ≤ 3 * baseExpand_C0 Ck J * (Cd + 16) ^ M := by positivity
    linarith
  have hC₁c : 3 * baseExpand_C0 Ck J * (Cd + 16) ^ M ≤ C₁ := by
    have : 0 ≤ 131200 * (Cd + 16) ^ 6 := by positivity
    linarith
  have hC₁1 : 1 ≤ C₁ := by linarith
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hAM : 0 ≤ (A + 2) * M := mul_nonneg (by linarith) hM0
  have hA₁a : 18 ≤ A₁ := by linarith
  have hA₁b : 6 * A + 17 ≤ A₁ := by linarith
  have hA₁c : 3 + (A + 2) * M ≤ A₁ := by linarith
  refine ⟨C₁, A₁, hC₁1, by linarith, ?_⟩
  intro l _ H0 E γ Y V ρ p p' ν₀ hH hγ hY hVγ hγV hVY hYV hlV hβV hroot hinv hcap hgap hρ hρle
    hs hball X hX a b F H dZ
  have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := be_V1 hlV hl1
  have hV0 : 0 < V := by linarith
  have hN : (Fintype.card (Site l) : ℝ) ≤ V := be_card (l := l) ▸ hlV
  have hN0 : (0 : ℝ) ≤ Fintype.card (Site l) := Nat.cast_nonneg _
  have hYi : Y⁻¹ ≤ V := (inv_le_comm₀ hY hV0).mpr hVY
  have hγY : γ * Y ≤ V ^ 2 := by
    calc γ * Y ≤ V * V := mul_le_mul hγV hYV hY.le hV0.le
      _ = V ^ 2 := (sq V).symm
  have hγYi : (γ * Y)⁻¹ ≤ V ^ 2 := by
    have h1 : γ⁻¹ ≤ V := (inv_le_comm₀ hγ hV0).mpr hVγ
    rw [mul_inv]
    calc γ⁻¹ * Y⁻¹ ≤ V * V := mul_le_mul h1 hYi (inv_nonneg.mpr hY.le) hV0.le
      _ = V ^ 2 := (sq V).symm
  -- radii
  have hr1 : 1 / (1000 * C₀) * V ^ (-18 : ℝ) ≤ 1 / 1000 := by
    have h1 : 1 / (1000 * C₀) ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h2 : V ^ (-18 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
    calc _ ≤ 1 / 1000 * 1 := mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = 1 / 1000 := mul_one _
  have hρ1 : ρ ≤ 1 / 1000 := hρle.trans hr1
  have hρV : ρ ≤ V⁻¹ := by
    refine hρle.trans ?_
    have h1 : 1 / (1000 * C₀) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h2 : V ^ (-18 : ℝ) ≤ V⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
    calc _ ≤ 1 * V⁻¹ := mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = V⁻¹ := one_mul _
  -- the continuation branch
  obtain ⟨hbranch, hpU, hνp, hstepU, hinvU, hderU⟩ :=
    hbr l H0 E γ V ρ p ν₀ hH hγ hlV hβV hroot hinv hcap hρ hρle
  set U : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| <
    1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ} with hU
  set ν : (Site l → ℝ) × ℝ → Site l → ℂ := fun q => (baseStep H0 E γ ρ q ν₀).getD 0 with hν
  have hds : ∀ q ∈ U, |q.2 - p.2| < 1 / 2 := fun q hq => by
    have h1 : ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ := hq
    have h2 : 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ ≤ 1 / 1000 * (1 / 1000) :=
      mul_le_mul hr1 hρ1 hρ.le (by norm_num)
    linarith [norm_nonneg (q.1 - p.1)]
  obtain ⟨hP, hβ2⟩ := be_prim hH hγ hlV hβV hroot hcap hρV hCd hA hbranch hds
    (fun q hq => (hstepU q hq).2) (fun q hq j hj => hderU q hq j hj)
  set T : ℝ := (Cd + 16) * V ^ (A + 2) with hT
  -- the step ball
  set r : ℝ := 1 / C₁ * V ^ (-A₁) * ρ with hr
  have hr0 : 0 < r := by positivity
  have hrU : r ≤ 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (by positivity) (by positivity)) hρ.le
    · exact one_div_le_one_div_of_le (by positivity) hC₁a
    · exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
  have hr1' : r ≤ 1 := by
    have h1 : 1 / C₁ ≤ 1 := by rw [div_le_one (by positivity)]; exact hC₁1
    have h2 : V ^ (-A₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith)
    have h3 : 1 / C₁ * V ^ (-A₁) ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
        _ = 1 := one_mul 1
    calc r ≤ 1 * (1 / 1000) := mul_le_mul h3 hρ1 hρ.le zero_le_one
      _ ≤ 1 := by norm_num
  obtain ⟨hWo, hWc, hWn⟩ := be_W p r
  set W : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < r} with hW
  have hWU : W ⊆ U := fun q hq => lt_of_lt_of_le hq hrU
  have hpW : p ∈ W := by
    simp only [hW, Set.mem_ofPred_eq, sub_self, norm_zero, abs_zero, add_zero]
    exact hr0
  have hp'W : p' ∈ W := by
    simp only [hW, Set.mem_ofPred_eq]
    rw [abs_of_nonneg (sub_nonneg.mpr hs)]
    exact hball
  have hs1 : p'.2 - p.2 ≤ 1 := by
    have := norm_nonneg (p'.1 - p.1)
    have h : ‖p'.1 - p.1‖ + (p'.2 - p.2) < r := hball
    linarith
  have hPW : BaseExpand_Prim H0 E γ ν W V T := be_prim_mono hP hWo hWU
  -- the gap at `p` and its perturbation on the ball
  have hLT : ((baseData H0 E γ Y p (ν p)).Lap)ᵀ = (baseData H0 E γ Y p (ν p)).Lap :=
    be_lap_symm hH hγ hY p (ν p) (hPW.root p hpW)
  have hgap' : ∀ f : Site l → ℝ, V⁻¹ * (f ⬝ᵥ ((offConst : Matrix (Site l) (Site l) ℝ) *ᵥ f)) ≤
      f ⬝ᵥ ((baseData H0 E γ Y p (ν p)).Lap *ᵥ f) := by
    rw [hνp]
    exact hgap
  obtain ⟨hunitp, hKp⟩ := be_gap_inv hV1 hLT hgap'
  have hlapcap := fun a b => be_cap_lap hPW hγ hY hγY a b
  have hpert := be_Kpert (F := fun q => (baseData H0 E γ Y q (ν q)).Lap) (W := W) (p := p)
    (K₁ := 65600 * V ^ 2 * T ^ 6) (K := V) (r := r) hWo hWc hpW (fun a b => (hlapcap a b).2.1)
    (fun q hq a b => (hlapcap a b).2.2 q hq 1 (by norm_num))
    (fun q hq => (hWn q).trans (le_of_lt hq)) hunitp hKp (by
      have hρ1' : ρ ≤ 1 := by linarith
      have hN2 : (Fintype.card (Site l) : ℝ) ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ hN0 hN 2
      have hP6 : V ^ 5 * (V ^ (A + 2)) ^ 6 * V ^ (-A₁) ≤ 1 := by
        have e : (V ^ (A + 2)) ^ 6 = V ^ ((A + 2) * 6) := by
          have := Real.rpow_mul_natCast hV0.le (A + 2) 6
          norm_num at this ⊢
          exact this.symm
        have e5 : V ^ 5 = V ^ (5 : ℝ) := (Real.rpow_natCast V 5).symm
        rw [e, e5, ← Real.rpow_add hV0, ← Real.rpow_add hV0]
        exact Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith)
      have hP0 : 0 ≤ V ^ 5 * (V ^ (A + 2)) ^ 6 * V ^ (-A₁) := by positivity
      have hX : ρ * (V ^ 5 * (V ^ (A + 2)) ^ 6 * V ^ (-A₁)) ≤ 1 := by
        calc _ ≤ 1 * 1 := mul_le_mul hρ1' hP6 hP0 zero_le_one
          _ = 1 := one_mul 1
      have hC₁pos : 0 < C₁ := by linarith
      have hfin : 65600 * (Cd + 16) ^ 6 * (1 / C₁) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ hC₁pos (by norm_num)]
        linarith
      have hT6 : 0 ≤ T ^ 6 := by positivity
      calc (Fintype.card (Site l) : ℝ) ^ 2 * V * (65600 * V ^ 2 * T ^ 6 * r) ≤
          V ^ 2 * V * (65600 * V ^ 2 * T ^ 6 * r) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN2 hV0.le)
              (mul_nonneg (mul_nonneg (by positivity) hT6) hr0.le)
        _ = 65600 * (Cd + 16) ^ 6 * (1 / C₁) *
              (ρ * (V ^ 5 * (V ^ (A + 2)) ^ 6 * V ^ (-A₁))) := by
            rw [hT, hr]
            ring
        _ ≤ 65600 * (Cd + 16) ^ 6 * (1 / C₁) * 1 :=
            mul_le_mul_of_nonneg_left hX (by positivity)
        _ ≤ 1 / 2 := by rw [mul_one]; exact hfin)
  have hunitW : ∀ q ∈ W, IsUnit ((baseData H0 E γ Y q (ν q)).Lap + constProj).det :=
    fun q hq => (hpert q hq).1
  have hinvW : ∀ q ∈ W, ∀ a b, |((baseData H0 E γ Y q (ν q)).Lap +
      (constProj : Matrix (Site l) (Site l) ℝ))⁻¹ a b| ≤ 2 * V ^ 2 := fun q hq a b => by
    refine ((hpert q hq).2 a b).trans ?_
    have h2 : (Fintype.card (Site l) : ℝ) * V ≤ V ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hN hV0.le
    linarith
  have hcaps := fun (X' : RespData l → Matrix (Site l) (Site l) ℂ) (hX' : X' ∈ baseObs (l := l) J)
    (a b : Site l) => be_obs_caps hPW J hCk (hk l) hγ hY hγY hYi hγYi hN hunitW hinvW hX' a b
  obtain ⟨hFd, hFb⟩ := hcaps X hX a b
  have hK : (2 + (Fintype.card (Site l) : ℝ) * remVar γ p.2) * (baseExpand_C0 Ck J * T ^ M) ≤
      C₁ * V ^ A₁ := by
    have hβ0 : 0 ≤ remVar γ p.2 := mul_nonneg hγ.le (Real.exp_pos _).le
    have h1 : 2 + (Fintype.card (Site l) : ℝ) * remVar γ p.2 ≤ 3 * V ^ 3 := by
      have : (Fintype.card (Site l) : ℝ) * remVar γ p.2 ≤ V * V ^ 2 :=
        mul_le_mul hN hβ2 hβ0 hV0.le
      have h3 : 1 ≤ V ^ 3 := one_le_pow₀ hV1
      have h4 : V * V ^ 2 = V ^ 3 := by ring
      linarith
    have hTM : T ^ M = (Cd + 16) ^ M * V ^ ((A + 2) * M) := by
      rw [hT, mul_pow, ← Real.rpow_mul_natCast hV0.le]
    have hVe : V ^ 3 * V ^ ((A + 2) * M) = V ^ (3 + (A + 2) * M) := by
      rw [show V ^ 3 = V ^ (3 : ℝ) from (Real.rpow_natCast V 3).symm, ← Real.rpow_add hV0]
    have hVA : V ^ (3 + (A + 2) * M) ≤ V ^ A₁ := Real.rpow_le_rpow_of_exponent_le hV1 hA₁c
    have hK0 : 0 ≤ baseExpand_C0 Ck J * T ^ M := by positivity
    calc (2 + (Fintype.card (Site l) : ℝ) * remVar γ p.2) * (baseExpand_C0 Ck J * T ^ M) ≤
        (3 * V ^ 3) * (baseExpand_C0 Ck J * T ^ M) := mul_le_mul_of_nonneg_right h1 hK0
      _ = (3 * baseExpand_C0 Ck J * (Cd + 16) ^ M) * (V ^ 3 * V ^ ((A + 2) * M)) := by
          rw [hTM]
          ring
      _ = (3 * baseExpand_C0 Ck J * (Cd + 16) ^ M) * V ^ (3 + (A + 2) * M) := by rw [hVe]
      _ ≤ C₁ * V ^ A₁ := mul_le_mul hC₁c hVA (by positivity) (by linarith)
  exact be_expand (F := baseObsFn H0 E γ Y ρ X ν₀) hγ.le hWo hWc hpW hp'W hs hs1 a b hFd
    (fun r hr => ⟨hFb r hr 2 (by simp), hFb r hr 3 (by simp)⟩) hK

/-- The `Z`-only Hessian of an entry at fixed time is the second-order coefficient of the
expansion at `(Z, s)`. -/
theorem stageHess_eq_quad (F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ)
    (p : (Site l → ℝ) × ℝ) (a b : Site l) :
    stageHess (fun Z => F (Z, p.2)) p.1 a b = comparisonStep_quad F p a b := by
  rfl

end Anderson2D.Stage
