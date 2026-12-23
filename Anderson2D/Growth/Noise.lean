module

public import Anderson2D.Unif.Legs
public import Anderson2D.Unif.Dynamics
public import Anderson2D.Return.PathDet
public import Anderson2D.Unif.Uniform

/-!
# The noise of a bilinear entry

One grid step of a bilinear form of the resolvent, (32.5) [growth:noise].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Probe

noncomputable section

namespace Anderson2D.Growth

/-! ### Pointwise caps of orders `0`–`3` -/

section PtCap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem noise_pc_nonneg {f : X → F} {p : X} {B : ℝ} (h : dynCaps_ptCap f p B) : 0 ≤ B :=
  (norm_nonneg _).trans (h.2 0 (by norm_num))

private theorem noise_pc_mono {f : X → F} {p : X} {B B' : ℝ} (h : dynCaps_ptCap f p B)
    (hB : B ≤ B') : dynCaps_ptCap f p B' :=
  ⟨h.1, fun i hi => (h.2 i hi).trans hB⟩

private theorem noise_pc_const (c : F) {p : X} {B : ℝ} (hc : ‖c‖ ≤ B) :
    dynCaps_ptCap (fun _ : X => c) p B := by
  refine ⟨contDiffAt_const, fun i _ => ?_⟩
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h
    rw [norm_iteratedFDeriv_zero]
    exact hc
  · rw [iteratedFDeriv_const_of_ne h.ne' c]
    simpa using (norm_nonneg c).trans hc

private theorem noise_pc_clm (L : F →L[ℝ] G) (hL : ‖L‖ ≤ 1) {f : X → F} {p : X} {B : ℝ}
    (h : dynCaps_ptCap f p B) : dynCaps_ptCap (fun x => L (f x)) p B := by
  refine ⟨L.contDiff.contDiffAt.comp p h.1, fun i hi => ?_⟩
  refine (L.norm_iteratedFDeriv_comp_left h.1 (by exact_mod_cast hi)).trans ?_
  calc ‖L‖ * ‖iteratedFDeriv ℝ i f p‖ ≤ 1 * B :=
        mul_le_mul hL (h.2 i hi) (norm_nonneg _) zero_le_one
    _ = B := one_mul B

private theorem noise_pc_add {f g : X → F} {p : X} {B₁ B₂ : ℝ} (hf : dynCaps_ptCap f p B₁)
    (hg : dynCaps_ptCap g p B₂) : dynCaps_ptCap (fun x => f x + g x) p (B₁ + B₂) := by
  refine ⟨hf.1.add hg.1, fun i hi => ?_⟩
  rw [fun_iteratedFDeriv_add_apply (hf.1.of_le (by exact_mod_cast hi))
    (hg.1.of_le (by exact_mod_cast hi))]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 i hi) (hg.2 i hi))

private theorem noise_pc_sub {f g : X → F} {p : X} {B₁ B₂ : ℝ} (hf : dynCaps_ptCap f p B₁)
    (hg : dynCaps_ptCap g p B₂) : dynCaps_ptCap (fun x => f x - g x) p (B₁ + B₂) := by
  have h := noise_pc_add hf (noise_pc_clm (-ContinuousLinearMap.id ℝ F)
    (by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le) hg)
  have e : (fun x => f x - g x) = fun x => f x + (-ContinuousLinearMap.id ℝ F) (g x) := by
    funext x
    simp [sub_eq_add_neg]
  rw [e]
  exact h

private theorem noise_pc_sum {ι : Type*} (s : Finset ι) {f : ι → X → F} {p : X} {B : ℝ}
    (h : ∀ j ∈ s, dynCaps_ptCap (f j) p B) :
    dynCaps_ptCap (fun x => ∑ j ∈ s, f j x) p (s.card * B) := by
  refine ⟨ContDiffAt.sum fun j hj => (h j hj).1, fun i hi => ?_⟩
  rw [iteratedFDeriv_fun_sum_apply fun j hj => (h j hj).1.of_le (by exact_mod_cast hi)]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ s, ‖iteratedFDeriv ℝ i (f j) p‖ ≤ ∑ _j ∈ s, B :=
        Finset.sum_le_sum fun j hj => (h j hj).2 i hi
    _ = s.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

private theorem noise_pc_mul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {f g : X → 𝔸}
    {p : X} {B₁ B₂ : ℝ} (hf : dynCaps_ptCap f p B₁) (hg : dynCaps_ptCap g p B₂) :
    dynCaps_ptCap (fun x => f x * g x) p (8 * (B₁ * B₂)) := by
  obtain ⟨t, ht, hto, hpt⟩ := eventually_nhds_iff.mp
    ((hf.1.eventually (by simp)).and (hg.1.eventually (by simp)))
  have hft : ContDiffOn ℝ 3 f t := fun y hy => (ht y hy).1.contDiffWithinAt
  have hgt : ContDiffOn ℝ 3 g t := fun y hy => (ht y hy).2.contDiffWithinAt
  have hB₁ := noise_pc_nonneg hf
  have hB₂ := noise_pc_nonneg hg
  refine ⟨hf.1.mul hg.1, fun i hi => ?_⟩
  have h := norm_iteratedFDerivWithin_mul_le hft hgt hto.uniqueDiffOn hpt (n := i)
    (by exact_mod_cast hi)
  simp only [iteratedFDerivWithin_of_isOpen _ hto hpt] at h
  refine h.trans ?_
  calc ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j f p‖ *
        ‖iteratedFDeriv ℝ (i - j) g p‖ ≤
        ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * B₁ * B₂ := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        gcongr
        · exact hf.2 j (hj'.trans hi)
        · exact hg.2 (i - j) ((Nat.sub_le i j).trans hi)
    _ = 2 ^ i * (B₁ * B₂) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, mul_assoc]
        congr 1
        exact_mod_cast Nat.sum_range_choose i
    _ ≤ 8 * (B₁ * B₂) := by
        gcongr
        calc (2 : ℝ) ^ i ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hi
          _ = 8 := by norm_num

/-- An affine map `x ↦ c + L x` with `‖L‖ ≤ 1`. -/
private theorem noise_pc_affine (c : F) (L : X →L[ℝ] F) (hL : ‖L‖ ≤ 1) {p : X} {B : ℝ}
    (hv : ‖c + L p‖ ≤ B) (hB : 1 ≤ B) : dynCaps_ptCap (fun x => c + L x) p B := by
  refine ⟨(contDiff_const.add L.contDiff).contDiffAt, fun i _ => ?_⟩
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h
    rw [norm_iteratedFDeriv_zero]
    exact hv
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [← norm_iteratedFDeriv_fderiv]
    have e : fderiv ℝ (fun x => c + L x) = fun _ => L := by
      funext x
      rw [fderiv_const_add, ContinuousLinearMap.fderiv]
    rw [e]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      rw [norm_iteratedFDeriv_zero]
      exact hL.trans hB
    · rw [iteratedFDeriv_const_of_ne hk.ne']
      simp only [Pi.zero_apply, norm_zero]
      linarith

/-- `e^{1/8} ≤ 2`. -/
private theorem noise_exp8 : Real.exp (1 / 8) ≤ 2 := by
  by_contra h'
  have h := not_le.mp h'
  have h1 : (2 : ℝ) ^ 8 < Real.exp (1 / 8) ^ 8 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  rw [← Real.exp_natCast_mul] at h1
  have := Real.exp_one_lt_d9
  norm_num at h1
  linarith

/-- `(Y, t) ↦ e^{−t}` at a point with `t ≥ −1/8`. -/
private theorem noise_pc_expNeg {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : Y × ℝ} (hp : -(1 / 8) ≤ p.2) :
    dynCaps_ptCap (fun x : Y × ℝ => Real.exp (-x.2)) p 2 := by
  set L := ContinuousLinearMap.snd ℝ Y ℝ with hLdef
  have hg : ContDiff ℝ 3 (fun t : ℝ => Real.exp ((-1) * t)) := by fun_prop
  have e : (fun x : Y × ℝ => Real.exp (-x.2)) = (fun t : ℝ => Real.exp ((-1) * t)) ∘ L := by
    funext x
    simp [hLdef]
  have hval : Real.exp (-p.2) ≤ 2 :=
    (Real.exp_le_exp.2 (by linarith)).trans noise_exp8
  rw [e]
  refine ⟨hg.contDiffAt.comp p L.contDiff.contDiffAt, fun i hi => ?_⟩
  rw [L.iteratedFDeriv_comp_right hg p (by exact_mod_cast hi)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _j : Fin i, ‖L‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_)
    intro x
    rw [one_mul, hLdef, ContinuousLinearMap.coe_snd']
    exact norm_snd_le x
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp_const_mul, Real.norm_eq_abs,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.exp_pos _)]
  have h2 : Real.exp (-1 * L p) ≤ 2 := by simpa [hLdef] using hval
  calc Real.exp (-1 * L p) * ∏ _j : Fin i, ‖L‖ ≤ 2 * 1 :=
        mul_le_mul h2 hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by norm_num)
    _ = 2 := mul_one 2

end PtCap

/-! ### The bilinear form near a capped gapped point -/

section State

variable {l : ℕ} [NeZero l]

/-- `‖M‖_{2→2} ≤ t` bounds every entry by `t`. -/
private theorem noise_entry_le {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (a b : Site l) : ‖M a b‖ ≤ t := by
  have h1 := h (Pi.single b 1)
  have e1 : ∑ x, ‖(Pi.single b (1 : ℂ) : Site l → ℂ) x‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (by simp)]
    simp
  have e2 : (M *ᵥ Pi.single b 1) a = M a b := by
    simp
  have h2 : ‖M a b‖ ^ 2 ≤ ∑ x, ‖(M *ᵥ Pi.single b 1) x‖ ^ 2 := by
    rw [← e2]
    exact Finset.single_le_sum (f := fun x => ‖(M *ᵥ Pi.single b 1) x‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  rw [e1, mul_one] at h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) ht two_ne_zero).mp (h2.trans h1)

private theorem noise_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

/-- A positive imaginary part of the root field puts the state in the root domain, where the
root field is a positive root. -/
private theorem noise_dom {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ : ℝ}
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} {x : Site l} (hy : 0 < (rootField' H0 E γ p x).im) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p) := by
  by_cases hm : p ∈ rootDomain' H0 E γ
  · obtain ⟨ν', q', hr⟩ := hm
    rw [(rootField_eq' hH hr hγ).2]
    exact hr.1
  · exfalso
    have h0 : rootField' H0 E γ p = 0 := by
      unfold rootField'
      simp [hm]
    rw [h0] at hy
    simp at hy

/-- The second-order resolvent expansion of a bilinear form around a symmetric inverse: with
`P₀ = P + diag δ`, `w = P₀⁻¹v` and `w' = P₀⁻¹v'`,
`vᵀP⁻¹v' = vᵀP₀⁻¹v' + wᵀ[δ]w' + wᵀ[δ]P⁻¹[δ]w'`. -/
private theorem noise_resolvent (P P₀ : Matrix (Site l) (Site l) ℂ) (δ : Site l → ℂ)
    (h : IsUnit P.det) (h₀ : IsUnit P₀.det) (hP : P₀ = P + diagonal δ)
    (hsym : (P₀⁻¹)ᵀ = P₀⁻¹) (v v' : Site l → ℂ) :
    v ⬝ᵥ (P⁻¹ *ᵥ v') = v ⬝ᵥ (P₀⁻¹ *ᵥ v') +
      ((∑ b, (P₀⁻¹ *ᵥ v) b * δ b * (P₀⁻¹ *ᵥ v') b) +
        ∑ a, ∑ b, ((P₀⁻¹ *ᵥ v) a * δ a) * P⁻¹ a b * (δ b * (P₀⁻¹ *ᵥ v') b)) := by
  have e : P₀ - P = diagonal δ := by rw [hP]; exact add_sub_cancel_left _ _
  have h1 : P⁻¹ = P₀⁻¹ + P₀⁻¹ * diagonal δ * P⁻¹ := by
    have : P₀⁻¹ * (P₀ - P) * P⁻¹ = P⁻¹ - P₀⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ h₀, Matrix.one_mul, Matrix.mul_assoc,
        mul_nonsing_inv _ h, Matrix.mul_one]
    rw [e] at this
    rw [this]
    abel
  have h2 : P⁻¹ = P₀⁻¹ + P⁻¹ * diagonal δ * P₀⁻¹ := by
    have : P⁻¹ * (P₀ - P) * P₀⁻¹ = P⁻¹ - P₀⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ h, Matrix.one_mul, Matrix.mul_assoc,
        mul_nonsing_inv _ h₀, Matrix.mul_one]
    rw [e] at this
    rw [this]
    abel
  have h3 : P⁻¹ = P₀⁻¹ + P₀⁻¹ * diagonal δ * P₀⁻¹ +
      P₀⁻¹ * diagonal δ * P⁻¹ * diagonal δ * P₀⁻¹ := by
    calc P⁻¹ = P₀⁻¹ + P₀⁻¹ * diagonal δ * P⁻¹ := h1
      _ = P₀⁻¹ + P₀⁻¹ * diagonal δ * (P₀⁻¹ + P⁻¹ * diagonal δ * P₀⁻¹) := by rw [← h2]
      _ = _ := by simp only [Matrix.mul_add, ← Matrix.mul_assoc]; abel
  set w := P₀⁻¹ *ᵥ v with hw
  set w' := P₀⁻¹ *ᵥ v' with hw'
  have hm : ∀ y : Site l → ℂ, v ⬝ᵥ (P₀⁻¹ *ᵥ y) = w ⬝ᵥ y := fun y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym]
  have e1 : v ⬝ᵥ ((P₀⁻¹ * diagonal δ * P₀⁻¹) *ᵥ v') = ∑ b, w b * δ b * w' b := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hw', hm]
    exact Finset.sum_congr rfl fun b _ => by rw [mulVec_diagonal]; ring
  have e2 : v ⬝ᵥ ((P₀⁻¹ * diagonal δ * P⁻¹ * diagonal δ * P₀⁻¹) *ᵥ v') =
      ∑ a, ∑ b, (w a * δ a) * P⁻¹ a b * (δ b * w' b) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← hw', hm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mulVec_diagonal]
    change w a * (δ a * ∑ b, P⁻¹ a b * (diagonal δ *ᵥ w') b) = _
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [mulVec_diagonal]; ring
  have h4 := congrArg (fun M : Matrix (Site l) (Site l) ℂ => v ⬝ᵥ (M *ᵥ v')) h3
  rw [h4, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, e1, e2, ← hw', add_assoc]

/-- Joint caps of a real-linear image of `vᵀG(p)v'` on the step ball of a capped gapped point,
relative to the bounds `W`, `W'` of `Gv`, `Gv'` at the centre. -/
private theorem noise_caps (q : ℝ) (hq : 0 ≤ q ∧ q < 1) (aH : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ a₀ a C : ℝ, ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
      (E γ V s : ℝ) (Z : Site l → ℝ) (v v' : Site l → ℂ) (W W' : ℝ), BaseMat H0 aH V →
      |E| ≤ 4 → 0 < γ → γ ≤ 1 → 1 ≤ V → 1 / γ ≤ V → (l : ℝ) ^ 2 ≤ V → 0 ≤ s →
      s ≤ 1 + Real.log V → CappedPt H0 E γ q V Z s → 0 ≤ W → 0 ≤ W' →
      (∀ b, ‖(stateG' H0 E γ (Z, s) *ᵥ v) b‖ ≤ W) →
      (∀ b, ‖(stateG' H0 E γ (Z, s) *ᵥ v') b‖ ≤ W') →
      ∀ L : ℂ →L[ℝ] ℝ, ‖L‖ ≤ 1 →
        JointCap (fun p => L (v ⬝ᵥ (stateG' H0 E γ p *ᵥ v'))) Z s (c * V ^ (-a₀))
          (C * V ^ a * (W * W')) := by
  obtain ⟨c₁, hc₁, a₀₁, a₂₁, C₁, H1⟩ := rootField_jointDeriv_le' q hq.2 aH
  obtain ⟨c₂, hc₂, a₀₂, a₂₂, C₂, H2⟩ := stateG_jointDeriv_le' q hq.2 aH
  set C' := max 1 (max C₁ C₂) with hC'
  set a' := max 1 (max a₂₁ a₂₂) with ha'
  set a₀ := max (max a₀₁ a₀₂) (a' + 1) with ha₀
  set c₀ := min (min c₁ c₂) (1 / (16 * C')) with hc₀
  have hC'1 : 1 ≤ C' := le_max_left _ _
  have ha'1 : 1 ≤ a' := le_max_left _ _
  have hc₀0 : 0 < c₀ := lt_min (lt_min hc₁ hc₂) (by positivity)
  refine ⟨c₀, hc₀0, a₀, 5 * a' + 2, 410240 * (16 * C') ^ 5, ?_⟩
  intro l _ H0 E γ V s Z v v' W W' hB hE hγ hγ1 hV hγV hl hs hsV hcap hW0 hW'0 hw hw' L hL
  have hV0 : 0 < V := by linarith
  have ha₀0 : 0 ≤ a₀ := le_trans (by linarith) (le_max_right _ _)
  have hVa : V ^ (-a₀) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV (by linarith)
  have hVp : 0 < V ^ (-a₀) := Real.rpow_pos_of_pos hV0 _
  have hc₀16 : c₀ ≤ 1 / 16 := by
    refine (min_le_right _ _).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set r := c₀ * V ^ (-a₀) with hr
  have hr0 : 0 < r := mul_pos hc₀0 hVp
  have hr16 : r ≤ 1 / 16 := by
    have : r ≤ 1 / 16 * 1 := mul_le_mul hc₀16 hVa hVp.le (by norm_num)
    linarith
  have hr1 : r ≤ c₁ * V ^ (-a₀₁) :=
    mul_le_mul ((min_le_left _ _).trans (min_le_left _ _))
      (Real.rpow_le_rpow_of_exponent_le hV (neg_le_neg ((le_max_left _ _).trans
        (le_max_left _ _)))) hVp.le hc₁.le
  have hr2 : r ≤ c₂ * V ^ (-a₀₂) :=
    mul_le_mul ((min_le_left _ _).trans (min_le_right _ _))
      (Real.rpow_le_rpow_of_exponent_le hV (neg_le_neg ((le_max_right _ _).trans
        (le_max_left _ _)))) hVp.le hc₂.le
  set t := V ^ a' with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow hV (by linarith)
  have hVt : V ≤ t := by
    have := Real.rpow_le_rpow_of_exponent_le hV ha'1
    rwa [Real.rpow_one] at this
  have hCV0 : 0 ≤ C' * t := by positivity
  have hr3 : C' * t * r ≤ 1 / (16 * V) := by
    have e1 : V ^ a' * V ^ (-a₀) = V ^ (a' - a₀) := by
      rw [← Real.rpow_add hV0]
      ring_nf
    have e2 : V ^ (a' - a₀) ≤ V ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hV (by linarith [le_max_right (max a₀₁ a₀₂) (a' + 1)])
    have e3 : C' * c₀ ≤ 1 / 16 := by
      have : c₀ ≤ 1 / (16 * C') := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    rw [Real.rpow_neg_one] at e2
    calc C' * t * r = (C' * c₀) * (V ^ a' * V ^ (-a₀)) := by rw [hr, ht]; ring
      _ ≤ (1 / 16) * V⁻¹ := by
          rw [e1]
          exact mul_le_mul e3 e2 (by positivity) (by norm_num)
      _ = 1 / (16 * V) := by field_simp
  set K := 16 * C' * t with hK
  have hK16 : 16 * V ≤ K := by
    rw [hK]
    have : V ≤ C' * t := le_trans hVt (le_mul_of_one_le_left (by linarith) hC'1)
    linarith
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hKC : C' * t ≤ K := by rw [hK]; linarith
  -- the centre
  obtain ⟨hdom0, hgap0, hfc0⟩ := hcap
  obtain ⟨hm0, hβ00, hν0, hG0eq, -⟩ := dynGenR_state H0 E γ Z s hB.1 hγ hdom0
  obtain ⟨hHh, hHr⟩ := dynGenR_ham H0 hB.1 Z
  have hsymd := dynGenR_G_symm hHh hHr (stateData' H0 E γ (Z, s)) hν0 hG0eq
  set ν₀ := rootField' H0 E γ (Z, s) with hν₀
  set G₀ := stateG' H0 E γ (Z, s) with hG₀
  set β₀ := remVar γ s with hβ₀
  have hsym : (G₀)ᵀ = G₀ := hsymd
  have hgr : IsGappedRoot (respHam' H0 Z) E β₀ q ν₀ := by
    obtain ⟨ν', q', hroot⟩ := hdom0
    have hfe := (rootField_eq' (p := (Z, s)) hB.1 hroot hγ).2
    refine ⟨?_, hq.1, hq.2, hgap0⟩
    rw [hν₀, hfe]
    exact hroot.1
  have hfc : ∀ a, ‖ν₀ a‖ + 1 / (ν₀ a).im ≤ V := hfc0
  have hdetP₀ : IsUnit (fieldPencil (respHam' H0 Z) E β₀ ν₀).det := hgr.1.1
  have hG₀inv : G₀ = (fieldPencil (respHam' H0 Z) E β₀ ν₀)⁻¹ := rfl
  have hy0 : ∀ x, 1 / V ≤ (ν₀ x).im ∧ ‖ν₀ x‖ ≤ V := by
    intro x
    have hpos : 0 < (ν₀ x).im := hgr.1.2.2 x
    have h := hfc x
    have h1 : 0 < 1 / (ν₀ x).im := by positivity
    refine ⟨?_, by linarith⟩
    have h2 : 1 / (ν₀ x).im ≤ V := by linarith [norm_nonneg (ν₀ x)]
    rw [div_le_iff₀ hpos] at h2
    rw [div_le_iff₀ hV0]
    linarith
  have hγV' : 1 / V ≤ γ := by
    rw [div_le_iff₀ hV0]
    rw [div_le_iff₀ hγ] at hγV
    linarith
  have hes : 1 / (Real.exp 1 * V) ≤ Real.exp (-s) := by
    rw [Real.exp_neg, ← one_div]
    have h1 : Real.exp s ≤ Real.exp 1 * V := by
      calc Real.exp s ≤ Real.exp (1 + Real.log V) := Real.exp_le_exp.2 hsV
        _ = Real.exp 1 * V := by rw [Real.exp_add, Real.exp_log hV0]
    exact one_div_le_one_div_of_le (Real.exp_pos _) h1
  have hβ₀l : 1 / (Real.exp 1 * V ^ 2) ≤ β₀ := by
    have e : 1 / (Real.exp 1 * V ^ 2) = (1 / V) * (1 / (Real.exp 1 * V)) := by field_simp
    rw [e]
    exact mul_le_mul hγV' hes (by positivity) hγ.le
  have hβ₀0 : 0 < β₀ := mul_pos hγ (Real.exp_pos _)
  have hβ₀1 : β₀ ≤ 1 := by
    have h1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc β₀ = γ * Real.exp (-s) := rfl
      _ ≤ 1 * 1 := mul_le_mul hγ1 h1 (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  have he3 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9).le.trans (by norm_num)
  have hG0 : ∀ x y, ‖G₀ x y‖ ≤ 2 * V := by
    intro x y
    have h3 : β₀ * ‖G₀ x y‖ ^ 2 ≤ 1 := by
      have h1 := noise_entry_le hq.1 hgap0 x y
      have h2 : ‖analyticQ G₀ β₀ x y‖ = β₀ * ‖G₀ x y‖ ^ 2 := by
        simp only [analyticQ, of_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hβ₀0]
      rw [h2] at h1
      exact h1.trans hq.2.le
    have h4 : ‖G₀ x y‖ ^ 2 ≤ 3 * V ^ 2 := by
      have h5 : (1 / (Real.exp 1 * V ^ 2)) * ‖G₀ x y‖ ^ 2 ≤ 1 :=
        (mul_le_mul_of_nonneg_right hβ₀l (sq_nonneg _)).trans h3
      rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)] at h5
      exact h5.trans (mul_le_mul_of_nonneg_right he3 (sq_nonneg _))
    have h6 : ‖G₀ x y‖ ^ 2 ≤ (2 * V) ^ 2 := by
      rw [mul_pow]
      exact h4.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h6
  -- the closed ball of radius `r`
  set B := Metric.closedBall ((Z, s) : (Site l → ℝ) × ℝ) r with hBdef
  have hmemB : ∀ p : (Site l → ℝ) × ℝ, p ∈ B ↔ ‖p.1 - Z‖ ≤ r ∧ |p.2 - s| ≤ r := by
    intro p
    rw [hBdef, Metric.mem_closedBall, Prod.dist_eq, max_le_iff, dist_eq_norm, Real.dist_eq]
  have hD1 : ∀ p ∈ B, ContDiffAt ℝ 3 (rootField' H0 E γ) p ∧
      ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (rootField' H0 E γ) p‖ ≤ C' * t := by
    intro p hp
    obtain ⟨h1, h2⟩ := (hmemB p).1 hp
    obtain ⟨hc, hb⟩ := H1 l H0 E γ V s Z _ hB hE hγ hγ1 hV hγV hl hs hsV hgr hfc p.1 p.2
      (h1.trans hr1) (h2.trans hr1)
    have hC1 : C₁ * V ^ a₂₁ ≤ C' * t := by
      calc C₁ * V ^ a₂₁ ≤ C' * V ^ a₂₁ :=
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
              (Real.rpow_nonneg hV0.le _)
        _ ≤ C' * t := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hV
            ((le_max_left _ _).trans (le_max_right _ _))) (by linarith)
    exact ⟨hc, fun i hi => (hb i hi).trans hC1⟩
  have hD2 : ∀ p ∈ B, ∀ a b, ContDiffAt ℝ 3 (fun p => stateG' H0 E γ p a b) p ∧
      ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (fun p => stateG' H0 E γ p a b) p‖ ≤
        C' * t := by
    intro p hp a b
    obtain ⟨h1, h2⟩ := (hmemB p).1 hp
    obtain ⟨hc, hb⟩ := H2 l H0 E γ V s Z _ hB hE hγ hγ1 hV hγV hl hs hsV hgr hfc p.1 p.2
      (h1.trans hr2) (h2.trans hr2) a b
    have hC2 : C₂ * V ^ a₂₂ ≤ C' * t := by
      calc C₂ * V ^ a₂₂ ≤ C' * V ^ a₂₂ :=
            mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
              (Real.rpow_nonneg hV0.le _)
        _ ≤ C' * t := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hV
            ((le_max_right _ _).trans (le_max_right _ _))) (by linarith)
    exact ⟨hc, fun i hi => (hb i hi).trans hC2⟩
  have hc0 : ((Z, s) : (Site l → ℝ) × ℝ) ∈ B := Metric.mem_closedBall_self hr0.le
  have hMVT : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : (Site l → ℝ) × ℝ → F), (∀ p ∈ B, ContDiffAt ℝ 3 f p ∧
        ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i f p‖ ≤ C' * t) →
      ∀ p ∈ B, ‖f p - f (Z, s)‖ ≤ 1 / (16 * V) := by
    intro F _ _ f hf p hp
    have h := (convex_closedBall ((Z, s) : (Site l → ℝ) × ℝ) r).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (hf x hx).1.differentiableAt (by norm_num))
      (fun x hx => by rw [← norm_iteratedFDeriv_one]; exact (hf x hx).2 1 (by simp)) hc0 hp
    have hd : ‖p - (Z, s)‖ ≤ r := by rw [← dist_eq_norm]; exact hp
    calc ‖f p - f (Z, s)‖ ≤ C' * t * ‖p - (Z, s)‖ := h
      _ ≤ C' * t * r := mul_le_mul_of_nonneg_left hd hCV0
      _ ≤ 1 / (16 * V) := hr3
  -- the point of the ball
  intro Z' s' hZ' hs'
  set p := ((Z', s') : (Site l → ℝ) × ℝ) with hpdef
  have hp : p ∈ B := (hmemB _).2 ⟨hZ', hs'⟩
  have hps : -(1 / 8) ≤ p.2 := by
    change -(1 / 8) ≤ s'
    linarith [(abs_le.mp hs').1]
  have hpZ : ‖p.1 - Z‖ ≤ 1 := by
    change ‖Z' - Z‖ ≤ 1
    linarith
  have hνx : ∀ x, ‖rootField' H0 E γ p x - ν₀ x‖ ≤ 1 / (16 * V) := fun x =>
    (norm_le_pi_norm (rootField' H0 E γ p - ν₀) x).trans (hMVT (rootField' H0 E γ) hD1 _ hp)
  have h16 : 1 / (16 * V) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hy : ∀ x, 0 < (rootField' H0 E γ p x).im := by
    intro x
    have h1 := (abs_le.mp ((Complex.abs_im_le_norm _).trans (hνx x))).1
    rw [Complex.sub_im] at h1
    have h2 := (hy0 x).1
    have h3 : 1 / (16 * V) < 1 / V := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  have hνv : ∀ x, ‖rootField' H0 E γ p x‖ ≤ V + 1 := by
    intro x
    have h1 := norm_sub_norm_le (rootField' H0 E γ p x) (ν₀ x)
    linarith [hνx x, (hy0 x).2]
  have hGv : ∀ a b, ‖stateG' H0 E γ p a b‖ ≤ 4 * V := by
    intro a b
    have hg := hMVT (fun p => stateG' H0 E γ p a b) (fun p hp => hD2 p hp a b) _ hp
    have h1 := norm_sub_norm_le (stateG' H0 E γ p a b) (G₀ a b)
    linarith [hG0 a b]
  have hcardV : (Fintype.card (Site l) : ℝ) ≤ V := by rw [noise_card]; exact hl
  have hcard : ((Finset.univ : Finset (Site l)).card : ℝ) ≤ V := by
    rw [Finset.card_univ]; exact hcardV
  have hG : ∀ a b, dynCaps_ptCap (fun x => stateG' H0 E γ x a b) p K := fun a b =>
    ⟨(hD2 _ hp a b).1, fun i hi => by
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h
        rw [norm_iteratedFDeriv_zero]
        linarith [hGv a b]
      · exact ((hD2 _ hp a b).2 i (Finset.mem_Icc.mpr ⟨h, hi⟩)).trans hKC⟩
  have hνvec : dynCaps_ptCap (rootField' H0 E γ) p K := by
    refine ⟨(hD1 _ hp).1, fun i hi => ?_⟩
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      rw [norm_iteratedFDeriv_zero]
      refine (pi_norm_le_iff_of_nonneg hK0).2 fun a => ?_
      linarith [hνv a]
    · exact ((hD1 _ hp).2 i (Finset.mem_Icc.mpr ⟨h, hi⟩)).trans hKC
  have hν : ∀ b, dynCaps_ptCap (fun x => rootField' H0 E γ x b) p K := by
    intro b
    have hLn : ‖(ContinuousLinearMap.proj b : (Site l → ℂ) →L[ℝ] ℂ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        rw [one_mul]
        exact norm_le_pi_norm v b
    exact noise_pc_clm _ hLn hνvec
  have hofN : ‖Complex.ofRealCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp
  have he := noise_pc_expNeg (Y := Site l → ℝ) hps
  have hβ : dynCaps_ptCap (fun x : (Site l → ℝ) × ℝ => γ * Real.exp (-x.2)) p K := by
    refine noise_pc_mono (noise_pc_mul (noise_pc_const γ (B := 1) ?_) he) ?_
    · rw [Real.norm_eq_abs, abs_of_pos hγ]; exact hγ1
    · linarith
  have hβc : dynCaps_ptCap (fun x : (Site l → ℝ) × ℝ => ((γ * Real.exp (-x.2) : ℝ) : ℂ)) p K :=
    noise_pc_clm _ hofN hβ
  -- the increment `δ_b` of the diagonal
  set Lb : Site l → ((Site l → ℝ) × ℝ) →L[ℝ] ℂ := fun b =>
    -(Complex.ofRealCLM.comp ((ContinuousLinearMap.proj b).comp
      (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ))) with hLbdef
  have hLb : ∀ b x, Lb b x = -((x.1 b : ℝ) : ℂ) := fun b x => rfl
  have hLbN : ∀ b, ‖Lb b‖ ≤ 1 := fun b =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [hLb, norm_neg, Complex.norm_real, Real.norm_eq_abs, one_mul]
      exact (norm_le_pi_norm x.1 b).trans (norm_fst_le x)
  set δ : Site l → (Site l → ℝ) × ℝ → ℂ := fun b x =>
    (((Z b : ℝ) : ℂ) + Lb b x) - (β₀ : ℂ) * ν₀ b +
      ((γ * Real.exp (-x.2) : ℝ) : ℂ) * rootField' H0 E γ x b with hδdef
  have hδ : ∀ b, dynCaps_ptCap (δ b) p (10 * K ^ 2) := by
    intro b
    have haff : dynCaps_ptCap (fun x => ((Z b : ℝ) : ℂ) + Lb b x) p 1 := by
      refine noise_pc_affine _ _ (hLbN b) ?_ le_rfl
      rw [hLb, ← sub_eq_add_neg, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_sub_comm]
      have := norm_le_pi_norm (p.1 - Z) b
      rw [Pi.sub_apply, Real.norm_eq_abs] at this
      linarith
    have hc : ‖(β₀ : ℂ) * ν₀ b‖ ≤ V := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ₀0]
      calc β₀ * ‖ν₀ b‖ ≤ 1 * V := mul_le_mul hβ₀1 (hy0 b).2 (norm_nonneg _) zero_le_one
        _ = V := one_mul V
    refine noise_pc_mono (noise_pc_add (noise_pc_sub haff (noise_pc_const _ hc))
      (noise_pc_mul hβc (hν b))) ?_
    have h1 : (1 : ℝ) ≤ K ^ 2 := one_le_pow₀ hK1
    have h2 : V ≤ K ^ 2 := by
      have h3 : K ≤ K ^ 2 := le_self_pow₀ hK1 two_ne_zero
      linarith only [h3, hK16, hV]
    have e : 8 * (K * K) = 8 * K ^ 2 := by ring
    linarith only [h1, h2, e]
  set w := G₀ *ᵥ v with hwdef
  set w' := G₀ *ᵥ v' with hw'def
  set h : (Site l → ℝ) × ℝ → ℂ := fun x =>
    (∑ b, w b * δ b x * w' b) +
      ∑ a, ∑ b, (w a * δ a x) * stateG' H0 E γ x a b * (δ b x * w' b) with hhdef
  have hcap1 : dynCaps_ptCap (fun x => ∑ b, w b * δ b x * w' b) p
      (V * (640 * K ^ 2 * (W * W'))) := by
    have hterm : ∀ b ∈ (Finset.univ : Finset (Site l)),
        dynCaps_ptCap (fun x => w b * δ b x * w' b) p (640 * K ^ 2 * (W * W')) := by
      intro b _
      refine noise_pc_mono (noise_pc_mul (noise_pc_mul (noise_pc_const (w b) (hw b)) (hδ b))
        (noise_pc_const (w' b) (hw' b))) (le_of_eq ?_)
      ring
    exact noise_pc_mono (noise_pc_sum _ hterm)
      (mul_le_mul_of_nonneg_right hcard (by positivity))
  have hcap2 : dynCaps_ptCap (fun x => ∑ a, ∑ b,
      (w a * δ a x) * stateG' H0 E γ x a b * (δ b x * w' b)) p
      (V * (V * (409600 * K ^ 5 * (W * W')))) := by
    have hterm : ∀ a b : Site l,
        dynCaps_ptCap (fun x => (w a * δ a x) * stateG' H0 E γ x a b * (δ b x * w' b)) p
          (409600 * K ^ 5 * (W * W')) := by
      intro a b
      refine noise_pc_mono (noise_pc_mul (noise_pc_mul (noise_pc_mul
        (noise_pc_const (w a) (hw a)) (hδ a)) (hG a b))
        (noise_pc_mul (hδ b) (noise_pc_const (w' b) (hw' b)))) (le_of_eq ?_)
      ring
    have hin : ∀ a ∈ (Finset.univ : Finset (Site l)),
        dynCaps_ptCap (fun x => ∑ b, (w a * δ a x) * stateG' H0 E γ x a b * (δ b x * w' b)) p
          (V * (409600 * K ^ 5 * (W * W'))) := fun a _ =>
      noise_pc_mono (noise_pc_sum _ fun b _ => hterm a b)
        (mul_le_mul_of_nonneg_right hcard (by positivity))
    exact noise_pc_mono (noise_pc_sum _ hin)
      (mul_le_mul_of_nonneg_right hcard (by positivity))
  have hcaph : dynCaps_ptCap h p (410240 * (16 * C') ^ 5 * V ^ (5 * a' + 2) * (W * W')) := by
    refine noise_pc_mono (noise_pc_add hcap1 hcap2) ?_
    have hVa5 : V ^ (5 * a' + 2) = t ^ 5 * V ^ 2 := by
      have e1 : V ^ (5 * a' + 2) = V ^ (a' * ((5 : ℕ) : ℝ)) * V ^ ((2 : ℕ) : ℝ) := by
        rw [← Real.rpow_add hV0]
        congr 1
        push_cast
        ring
      rw [e1, Real.rpow_mul hV0.le, Real.rpow_natCast, Real.rpow_natCast]
    rw [hVa5]
    have hWW : 0 ≤ W * W' := mul_nonneg hW0 hW'0
    have h1 : V * (640 * K ^ 2 * (W * W')) ≤ 640 * (K ^ 5 * V ^ 2 * (W * W')) := by
      have h2 : V ≤ V ^ 2 := le_self_pow₀ hV two_ne_zero
      have h3 : K ^ 2 ≤ K ^ 5 := pow_le_pow_right₀ hK1 (by norm_num)
      calc V * (640 * K ^ 2 * (W * W')) = 640 * (K ^ 2 * V * (W * W')) := by ring
        _ ≤ 640 * (K ^ 5 * V ^ 2 * (W * W')) := by gcongr
    have h4 : 410240 * (16 * C') ^ 5 * (t ^ 5 * V ^ 2) * (W * W') =
        410240 * (K ^ 5 * V ^ 2 * (W * W')) := by rw [hK]; ring
    rw [h4]
    have h5 : V * (V * (409600 * K ^ 5 * (W * W'))) = 409600 * (K ^ 5 * V ^ 2 * (W * W')) := by
      ring
    rw [h5]
    linarith
  -- near `p` the pencil is invertible and the form is its centre value plus `h`
  have hev : ∀ᶠ x in nhds p, ∀ a, 0 < (rootField' H0 E γ x a).im := by
    refine Filter.eventually_all.2 fun a => ?_
    have hc : ContinuousAt (fun x => (rootField' H0 E γ x a).im) p :=
      Complex.continuous_im.continuousAt.comp
        ((continuous_apply a).continuousAt.comp (hD1 _ hp).1.continuousAt)
    exact hc.eventually (lt_mem_nhds (hy a))
  have hid : ∀ᶠ x in nhds p, L (v ⬝ᵥ (stateG' H0 E γ x *ᵥ v')) =
      L (v ⬝ᵥ (G₀ *ᵥ v')) + L (h x) := by
    filter_upwards [hev] with x hx
    have hdom := noise_dom hB.1 hγ (hx 0)
    have hP : fieldPencil (respHam' H0 Z) E β₀ ν₀ =
        fieldPencil (respHam' H0 x.1) E (remVar γ x.2) (rootField' H0 E γ x) +
          diagonal (fun b => δ b x) := by
      ext i j
      simp only [hδdef, hLb, fieldPencil, respHam', Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, diagonal_apply, Matrix.one_apply, smul_eq_mul, remVar]
      split_ifs <;> ring
    have hres := noise_resolvent _ _ (fun b => δ b x) hdom.1 hdetP₀ hP
      (by rw [← hG₀inv]; exact hsym) v v'
    have hres' : v ⬝ᵥ (stateG' H0 E γ x *ᵥ v') = v ⬝ᵥ (G₀ *ᵥ v') + h x := hres
    rw [hres', map_add]
  have hLh := noise_pc_clm L hL hcaph
  refine ⟨?_, fun i hi => ?_⟩
  · exact (contDiffAt_const.add hLh.1).congr_of_eventuallyEq hid
  · have hi3 : i ≤ 3 := (Finset.mem_Icc.mp hi).2
    have hi0 : i ≠ 0 := by
      have := (Finset.mem_Icc.mp hi).1
      omega
    have e : iteratedFDeriv ℝ i (fun x => L (v ⬝ᵥ (stateG' H0 E γ x *ᵥ v'))) p =
        iteratedFDeriv ℝ i (fun x => L (h x)) p := by
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ (show (fun x => L (v ⬝ᵥ (stateG' H0 E γ x *ᵥ v')))
          =ᶠ[nhds p] fun x => L (v ⬝ᵥ (G₀ *ᵥ v')) + L (h x) from hid) i).eq_of_nhds,
        fun_iteratedFDeriv_add_apply contDiffAt_const (hLh.1.of_le (by exact_mod_cast hi3)),
        iteratedFDeriv_const_of_ne hi0]
      simp
    rw [e]
    exact hLh.2 i hi3

/-- `R(v) = ∑ β y_a |(Gv)_a|²` when `β y ≥ 0`. -/
private theorem noise_Rq_eq (d : RespData l) (hy : ∀ a, 0 ≤ d.β * d.y a) (ξ : Site l → ℂ) :
    Rq d ξ = ∑ a, d.β * d.y a * ‖(d.G *ᵥ ξ) a‖ ^ 2 := by
  simp only [Rq, l2sq, Rmat, ← mulVec_mulVec, mulVec_diagonal, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hy _)]

/-- `F(v) = ∑ 𝔪β |(Gv)_a|⁴` when `𝔪, β, y > 0`. -/
private theorem noise_Fq_eq (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (ξ : Site l → ℂ) : Fq d ξ = ∑ a, d.m * d.β * (‖(d.G *ᵥ ξ) a‖ ^ 2) ^ 2 := by
  simp only [Fq, fourthC, Rmat, ← mulVec_mulVec, mulVec_diagonal, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), RespData.mass, RespData.h]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hya := hy a
  have h4 : Real.sqrt (d.β * d.y a) ^ 4 = (d.β * d.y a) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
  rw [mul_pow, h4]
  field_simp

/-- On a gapped state with field cap `V ≥ |Site l|` and `‖ξ‖₂ ≤ 1`: `R(ξ) ≤ V³`. -/
private theorem noise_Rq_le (d : RespData l) {q V : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (hgap : OpNormLe (analyticQ d.G d.β) q) (hcap : FieldCap d V)
    (hl : (l : ℝ) ^ 2 ≤ V) (ξ : Site l → ℂ) (hξ : ∑ x, ‖ξ x‖ ^ 2 ≤ 1) : Rq d ξ ≤ V ^ 3 := by
  have hcardV : (Fintype.card (Site l) : ℝ) ≤ V := by rw [noise_card]; exact hl
  have hV0 : 0 ≤ V := (Nat.cast_nonneg _).trans hcardV
  have hyV : ∀ a, d.y a ≤ V := fun a => by
    have h1 : d.y a ≤ ‖d.ν a‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
    have h2 := hcap a
    have h3 : 0 ≤ 1 / d.y a := (one_div_pos.2 (hy a)).le
    linarith
  have hQ : ∀ a b, d.β * ‖d.G a b‖ ^ 2 ≤ 1 := by
    intro a b
    have h1 := noise_entry_le hq hgap a b
    have h2 : ‖analyticQ d.G d.β a b‖ = d.β * ‖d.G a b‖ ^ 2 := by
      simp only [analyticQ, of_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hβ]
    rw [h2] at h1
    exact h1.trans hq1
  have hterm : ∀ a, d.β * ‖(d.G *ᵥ ξ) a‖ ^ 2 ≤ V := by
    intro a
    have h1 : ‖(d.G *ᵥ ξ) a‖ ≤ ∑ b, ‖d.G a b‖ * ‖ξ b‖ := by
      simp only [mulVec, dotProduct]
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun b _ => norm_mul _ _)
    have h2 : (∑ b, ‖d.G a b‖ * ‖ξ b‖) ^ 2 ≤ ∑ b, ‖d.G a b‖ ^ 2 := by
      refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => ‖d.G a b‖)
        (fun b => ‖ξ b‖)).trans ?_
      exact mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ => sq_nonneg _) hξ
    have h3 : ‖(d.G *ᵥ ξ) a‖ ^ 2 ≤ ∑ b, ‖d.G a b‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    calc d.β * ‖(d.G *ᵥ ξ) a‖ ^ 2 ≤ d.β * ∑ b, ‖d.G a b‖ ^ 2 :=
          mul_le_mul_of_nonneg_left h3 hβ.le
      _ = ∑ b, d.β * ‖d.G a b‖ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ _b : Site l, (1 : ℝ) := Finset.sum_le_sum fun b _ => hQ a b
      _ = (Fintype.card (Site l) : ℝ) := by simp
      _ ≤ V := hcardV
  rw [noise_Rq_eq d (fun a => mul_nonneg hβ.le (hy a).le)]
  calc ∑ a, d.β * d.y a * ‖(d.G *ᵥ ξ) a‖ ^ 2
      = ∑ a, d.y a * (d.β * ‖(d.G *ᵥ ξ) a‖ ^ 2) := Finset.sum_congr rfl fun a _ => by ring
    _ ≤ ∑ _a : Site l, V * V := Finset.sum_le_sum fun a _ =>
        mul_le_mul (hyV a) (hterm a) (mul_nonneg hβ.le (sq_nonneg _)) hV0
    _ = (Fintype.card (Site l) : ℝ) * (V * V) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ V * (V * V) := mul_le_mul_of_nonneg_right hcardV (mul_nonneg hV0 hV0)
    _ = V ^ 3 := by ring

/-- The generator and the bracket rates of both components of `vᵀGv'` for real `v` at a state of
the root domain: the generator is `uᵀ𝒱u'` with `u = RGv`, and the brackets add to
`γ²∑_i |vᵀN_iv'|²`. -/
private theorem noise_gen (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (Z : Site l → ℝ) (s : ℝ)
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) (v v' : Site l → ℂ)
    (hv : ∀ x, (v x).im = 0) :
    ((genAt H0 E γ (fun d => (v ⬝ᵥ (d.G *ᵥ v')).re) Z s : ℂ) +
        Complex.I * (genAt H0 E γ (fun d => (v ⬝ᵥ (d.G *ᵥ v')).im) Z s : ℂ) =
      ((Rmat (stateData' H0 E γ (Z, s)) * (stateData' H0 E γ (Z, s)).G) *ᵥ v) ⬝ᵥ
        ((stateData' H0 E γ (Z, s)).Vc *ᵥ
          ((Rmat (stateData' H0 E γ (Z, s)) * (stateData' H0 E γ (Z, s)).G) *ᵥ v'))) ∧
    bracketAt H0 E γ (fun d => (v ⬝ᵥ (d.G *ᵥ v')).re) Z s +
        bracketAt H0 E γ (fun d => (v ⬝ᵥ (d.G *ᵥ v')).im) Z s =
      γ ^ 2 * ∑ i, ‖v ⬝ᵥ (noiseG (stateData' H0 E γ (Z, s)) i *ᵥ v')‖ ^ 2 := by
  set d := stateData' H0 E γ (Z, s) with hd
  set η : Site l → ℂ := fun x => (γ : ℂ) * v x with hη
  obtain ⟨hm, hβ, hν, hG, -⟩ := dynGenR_state H0 E γ Z s hH hγ hp
  obtain ⟨hHh, hHr⟩ := dynGenR_ham H0 hH Z
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hGs := dynGenR_G_symm hHh hHr d hν hG
  have hgs : (gPr d)ᵀ = gPr d := by rw [gPr, transpose_smul, hGs]
  have hγm : (γ : ℂ) * (d.m : ℂ) = 1 := by
    have : γ * d.m = 1 := by
      change γ * (1 / γ) = 1
      exact mul_one_div_cancel hγ.ne'
    exact_mod_cast this
  have hηv : ∀ x, star (η x) = (γ : ℂ) * v x := fun x => by
    have hvx : star (v x) = v x := by
      rw [Complex.star_def]
      exact Complex.conj_eq_iff_im.2 (hv x)
    rw [hη]
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.star_def, hvx]
  have hform : ∀ (t : ℝ) (Z' : Site l → ℝ),
      star η ⬝ᵥ (gj (stateData' H0 E γ (Z', t))
          (lipW (stateData' H0 E γ (Z', t)) 0) 0 false *ᵥ v') =
        v ⬝ᵥ ((stateData' H0 E γ (Z', t)).G *ᵥ v') := by
    intro t Z'
    set d' := stateData' H0 E γ (Z', t) with hd'
    have hm' : (γ : ℂ) * (d'.m : ℂ) = 1 := hγm
    have hg0 : gj d' (lipW d' 0) 0 false = (d'.m : ℂ) • d'.G := rfl
    rw [hg0, smul_mulVec, dotProduct_smul]
    have : star η = (γ : ℂ) • v := funext fun x => by
      rw [Pi.star_apply, hηv]
      rfl
    rw [this, smul_dotProduct]
    simp only [smul_eq_mul]
    rw [← mul_assoc, mul_comm (d'.m : ℂ), hm', one_mul]
  have hfre : fOf H0 E γ (fun d => (star η ⬝ᵥ (gj d (lipW d 0) 0 false *ᵥ v')).re) =
      fOf H0 E γ (fun d => (v ⬝ᵥ (d.G *ᵥ v')).re) := by
    funext t Z'
    exact congrArg Complex.re (hform t Z')
  have hfim : fOf H0 E γ (fun d => (star η ⬝ᵥ (gj d (lipW d 0) 0 false *ᵥ v')).im) =
      fOf H0 E γ (fun d => (v ⬝ᵥ (d.G *ᵥ v')).im) := by
    funext t Z'
    exact congrArg Complex.im (hform t Z')
  have hgre : genAt H0 E γ (fun d => (star η ⬝ᵥ (gj d (lipW d 0) 0 false *ᵥ v')).re) Z s =
      genAt H0 E γ (fun d => (v ⬝ᵥ (d.G *ᵥ v')).re) Z s := by
    unfold genAt; rw [hfre]
  have hgim : genAt H0 E γ (fun d => (star η ⬝ᵥ (gj d (lipW d 0) 0 false *ᵥ v')).im) Z s =
      genAt H0 E γ (fun d => (v ⬝ᵥ (d.G *ᵥ v')).im) Z s := by
    unfold genAt; rw [hfim]
  have hbre : bracketAt H0 E γ (fun d => (star η ⬝ᵥ (gj d (lipW d 0) 0 false *ᵥ v')).re) Z s =
      bracketAt H0 E γ (fun d => (v ⬝ᵥ (d.G *ᵥ v')).re) Z s := by
    unfold bracketAt; rw [hfre]
  have hbim : bracketAt H0 E γ (fun d => (star η ⬝ᵥ (gj d (lipW d 0) 0 false *ᵥ v')).im) Z s =
      bracketAt H0 E γ (fun d => (v ⬝ᵥ (d.G *ᵥ v')).im) Z s := by
    unfold bracketAt; rw [hfim]
  obtain ⟨hAre, hAim, hAbr⟩ := srcA_genAt H0 E γ Z s hH hγ hp 0 0 false η v'
  have hgen : ∀ x, gen γ (gEnt H0 E γ 0 0 false v' x) (Z, s) = (driftG d *ᵥ v') x := by
    intro x
    rw [gEnt_gen H0 E γ Z s hH hγ hp 0 0 false v' x]
    simp [hd]
  have hnoise : ∀ x i, noiseCoef γ (gEnt H0 E γ 0 0 false v' x) (Z, s) i =
      (noiseG d i *ᵥ v') x := by
    intro x i
    rw [gEnt_noise H0 E γ Z s hH hγ hp 0 0 false v' x i]
    simp [hd]
  have hsum : ∀ z : Site l → ℂ, ∑ x, star (η x) * z x = (γ : ℂ) * (v ⬝ᵥ z) := fun z => by
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [hηv, mul_assoc]
  have hdrift : (γ : ℂ) * (v ⬝ᵥ (driftG d *ᵥ v')) =
      ((Rmat d * d.G) *ᵥ v) ⬝ᵥ (d.Vc *ᵥ ((Rmat d * d.G) *ᵥ v')) := by
    have hrootsym : (rootR d)ᵀ = rootR d := by rw [rootR, diagonal_transpose]
    have hR : ∀ x : Site l → ℂ, rootR d *ᵥ (gPr d *ᵥ x) =
        ((Real.sqrt d.m : ℝ) : ℂ) • ((Rmat d * d.G) *ᵥ x) := by
      intro x
      funext a
      rw [Pi.smul_apply, ← mulVec_mulVec, rootR, Rmat, mulVec_diagonal, mulVec_diagonal, gPr,
        smul_mulVec, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      have hsq : Real.sqrt (d.h * d.y a) * d.m = Real.sqrt d.m * Real.sqrt (d.β * d.y a) := by
        have hm0 : (0 : ℝ) ≤ d.m := hm.le
        have h1 : d.h * d.y a = d.β * d.y a / d.m := by unfold RespData.h; ring
        rw [h1, Real.sqrt_div' _ hm0]
        have h2 : Real.sqrt d.m ≠ 0 := (Real.sqrt_pos.2 hm).ne'
        field_simp
        rw [Real.sq_sqrt hm0]
      have hsqC : ((Real.sqrt (d.h * d.y a) : ℝ) : ℂ) * (d.m : ℂ) =
          ((Real.sqrt d.m : ℝ) : ℂ) * ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ) := by
        exact_mod_cast hsq
      rw [← mul_assoc, hsqC]
      ring
    have hmv : ∀ (M : Matrix (Site l) (Site l) ℂ), Mᵀ = M → ∀ x y : Site l → ℂ,
        x ⬝ᵥ (M *ᵥ y) = (M *ᵥ x) ⬝ᵥ y := fun M hM x y => by
      rw [dotProduct_mulVec, ← mulVec_transpose, hM]
    have e : v ⬝ᵥ (driftG d *ᵥ v') =
        (rootR d *ᵥ (gPr d *ᵥ v)) ⬝ᵥ (d.Vc *ᵥ (rootR d *ᵥ (gPr d *ᵥ v'))) := by
      rw [driftG, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
        hmv _ hgs, hmv _ hrootsym]
    rw [e, hR, hR, mulVec_smul, smul_dotProduct, dotProduct_smul]
    have hsm : ((Real.sqrt d.m : ℝ) : ℂ) * ((Real.sqrt d.m : ℝ) : ℂ) = (d.m : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hm.le
    simp only [smul_eq_mul]
    rw [← mul_assoc ((Real.sqrt d.m : ℝ) : ℂ), hsm, ← mul_assoc, hγm, one_mul]
  refine ⟨?_, ?_⟩
  · rw [← hgre, ← hgim, hAre, hAim]
    simp only [hgen, hsum]
    rw [mul_comm Complex.I, Complex.re_add_im, hdrift]
  · rw [← hbre, ← hbim, hAbr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hnoise, hsum]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ.le, mul_pow]

/-- `|uᵀ𝒱u'| ≤ ‖𝒱‖ √R(v) √R(v')` with `u = RGv`, `u' = RGv'`. -/
private theorem noise_drift (d : RespData l) {t₂ : ℝ} (ht : 0 ≤ t₂) (hV : OpNormLe d.Vc t₂)
    (v v' : Site l → ℂ) :
    ‖((Rmat d * d.G) *ᵥ v) ⬝ᵥ (d.Vc *ᵥ ((Rmat d * d.G) *ᵥ v'))‖ ≤
      t₂ * (Real.sqrt (Rq d v) * Real.sqrt (Rq d v')) := by
  set u := (Rmat d * d.G) *ᵥ v with hu
  set u' := (Rmat d * d.G) *ᵥ v' with hu'
  have h1 : ‖u ⬝ᵥ (d.Vc *ᵥ u')‖ ≤ ∑ a, ‖u a‖ * ‖(d.Vc *ᵥ u') a‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun a _ => norm_mul _ _)
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun a => ‖u a‖)
    (fun a => ‖(d.Vc *ᵥ u') a‖)
  have h3 : Real.sqrt (∑ a, ‖(d.Vc *ᵥ u') a‖ ^ 2) ≤ t₂ * Real.sqrt (∑ a, ‖u' a‖ ^ 2) := by
    refine (Real.sqrt_le_sqrt (hV u')).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht]
  refine h1.trans (h2.trans ?_)
  have e : Rq d v = ∑ a, ‖u a‖ ^ 2 := rfl
  have e' : Rq d v' = ∑ a, ‖u' a‖ ^ 2 := rfl
  rw [e, e']
  calc Real.sqrt (∑ a, ‖u a‖ ^ 2) * Real.sqrt (∑ a, ‖(d.Vc *ᵥ u') a‖ ^ 2)
      ≤ Real.sqrt (∑ a, ‖u a‖ ^ 2) * (t₂ * Real.sqrt (∑ a, ‖u' a‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
    _ = t₂ * (Real.sqrt (∑ a, ‖u a‖ ^ 2) * Real.sqrt (∑ a, ‖u' a‖ ^ 2)) := by ring

/-- The white-noise bound of the noise of `vᵀG'v'`:
`∑_i |vᵀN_iv'|² ≤ 𝔪 √(F(v)F(v'))/(1−q)²`. -/
private theorem noise_bracket (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (Z : Site l → ℝ)
    (s : ℝ) (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) {q : ℝ}
    (hq : 0 ≤ q ∧ q < 1)
    (hgap : OpNormLe (analyticQ (stateData' H0 E γ (Z, s)).G (stateData' H0 E γ (Z, s)).β) q)
    (v v' : Site l → ℂ) :
    ∑ i, ‖v ⬝ᵥ (noiseG (stateData' H0 E γ (Z, s)) i *ᵥ v')‖ ^ 2 ≤
      (stateData' H0 E γ (Z, s)).m * Real.sqrt (Fq (stateData' H0 E γ (Z, s)) v *
        Fq (stateData' H0 E γ (Z, s)) v') / (1 - q) ^ 2 := by
  set d := stateData' H0 E γ (Z, s) with hd
  obtain ⟨hm, hβ, hν, hG, -⟩ := dynGenR_state H0 E γ Z s hH hγ hp
  obtain ⟨hHh, hHr⟩ := dynGenR_ham H0 hH Z
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hGs := dynGenR_G_symm hHh hHr d hν hG
  have hgs : (gPr d)ᵀ = gPr d := by rw [gPr, transpose_smul, hGs]
  have h1q : 0 < 1 - q := sub_pos.2 hq.2
  set f : Site l → ℂ := fun a => (gPr d *ᵥ v) a * (gPr d *ᵥ v') a / (d.y a : ℂ) with hf
  have hmass : ∀ a, d.mass a = d.h * d.y a ^ 2 := fun a => rfl
  have hh0 : 0 < d.h := div_pos hβ hm
  have hform : ∀ i, v ⬝ᵥ (noiseG d i *ᵥ v') = -∑ a, (d.mass a : ℂ) * f a * d.ξ i a := by
    intro i
    have hsw : ∀ y : Site l → ℂ, v ⬝ᵥ (gPr d *ᵥ y) = (gPr d *ᵥ v) ⬝ᵥ y := fun y => by
      rw [dotProduct_mulVec, ← mulVec_transpose, hgs]
    rw [noiseG, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, ← mulVec_mulVec, hsw]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => ?_)
    have hya : (d.y a : ℂ) ≠ 0 := by exact_mod_cast (hy a).ne'
    rw [mulVec_diagonal, hmass, hf]
    push_cast
    field_simp
  have hW := (resp_white hHh hHr d hm hβ hν hG hq hgap).1 f
  have hsum : ∑ i, ‖v ⬝ᵥ (noiseG d i *ᵥ v')‖ ^ 2 =
      ∑ j, ‖∑ a, (d.mass a : ℂ) * f a * d.ξ j a‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [hform, norm_neg]
  rw [hsum]
  refine hW.trans ?_
  set p : Site l → ℝ := fun a => ‖(d.G *ᵥ v) a‖ ^ 2 with hpdef
  set p' : Site l → ℝ := fun a => ‖(d.G *ᵥ v') a‖ ^ 2 with hp'def
  have hgPr : ∀ (x : Site l → ℂ) a, ‖(gPr d *ᵥ x) a‖ = d.m * ‖(d.G *ᵥ x) a‖ := fun x a => by
    rw [gPr, smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hm.le]
  have hmf : ∑ a, d.mass a * ‖f a‖ ^ 2 = d.β * d.m ^ 3 * ∑ a, p a * p' a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hya := (hy a).ne'
    have hm0 := hm.ne'
    rw [hmass, hf, hpdef, hp'def]
    simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hy a)]
    rw [hgPr, hgPr]
    unfold RespData.h
    field_simp
  have hFv : Fq d v = d.m * d.β * ∑ a, p a ^ 2 := by
    rw [noise_Fq_eq d hm hβ hy, Finset.mul_sum]
  have hFv' : Fq d v' = d.m * d.β * ∑ a, p' a ^ 2 := by
    rw [noise_Fq_eq d hm hβ hy, Finset.mul_sum]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ p p'
  have hmβ : 0 < d.m * d.β := mul_pos hm hβ
  have hsq : Real.sqrt (Fq d v * Fq d v') =
      d.m * d.β * (Real.sqrt (∑ a, p a ^ 2) * Real.sqrt (∑ a, p' a ^ 2)) := by
    have hS : 0 ≤ ∑ a, p a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hS' : 0 ≤ ∑ a, p' a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have e : Fq d v * Fq d v' =
        (d.m * d.β) ^ 2 * ((∑ a, p a ^ 2) * ∑ a, p' a ^ 2) := by rw [hFv, hFv']; ring
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hmβ.le, Real.sqrt_mul hS]
  have hfin : ∑ a, d.mass a * ‖f a‖ ^ 2 ≤ d.m ^ 2 * Real.sqrt (Fq d v * Fq d v') := by
    rw [hmf, hsq]
    have := mul_le_mul_of_nonneg_left hcs (mul_nonneg hβ.le (pow_pos hm 3).le)
    refine this.trans_eq ?_
    ring
  have hm0 := hm.ne'
  have h0 := h1q.ne'
  calc (∑ a, d.mass a * ‖f a‖ ^ 2) / (d.m * (1 - q) ^ 2)
      ≤ (d.m ^ 2 * Real.sqrt (Fq d v * Fq d v')) / (d.m * (1 - q) ^ 2) :=
        div_le_div_of_nonneg_right hfin (mul_nonneg hm.le (sq_nonneg _))
    _ = d.m * Real.sqrt (Fq d v * Fq d v') / (1 - q) ^ 2 := by
        field_simp

end State

/-! ### One step of the frozen run -/

section Step

/-- The mean value bound of a joint cap: on the product ball of radius `r`,
`|F(Z', s') − F(Z, s)| ≤ K max(‖Z' − Z‖, |s' − s|)`. -/
private theorem noise_jointCap_lip {l : ℕ} [NeZero l] (F : (Site l → ℝ) × ℝ → ℝ)
    (Z : Site l → ℝ) (s r K : ℝ) (hF : JointCap F Z s r K) (Z' : Site l → ℝ) (s' : ℝ)
    (h1 : ‖Z' - Z‖ ≤ r) (h2 : |s' - s| ≤ r) :
    |F (Z', s') - F (Z, s)| ≤ K * max ‖Z' - Z‖ |s' - s| := by
  have hr : 0 ≤ r := (norm_nonneg _).trans h1
  have hmem : ∀ p ∈ Metric.closedBall (Z, s) r, ‖p.1 - Z‖ ≤ r ∧ |p.2 - s| ≤ r := fun p hp => by
    rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def] at hp
    exact ⟨le_of_max_le_left hp, by simpa [Real.norm_eq_abs] using le_of_max_le_right hp⟩
  have hin : ∀ (Z'' : Site l → ℝ) (s'' : ℝ), ‖Z'' - Z‖ ≤ r → |s'' - s| ≤ r →
      (Z'', s'') ∈ Metric.closedBall (Z, s) r := fun Z'' s'' h1 h2 => by
    rw [Metric.mem_closedBall, dist_eq_norm, Prod.mk_sub_mk, Prod.norm_mk, Real.norm_eq_abs]
    exact max_le h1 h2
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := F)
    (s := Metric.closedBall (Z, s) r)
    (fun p hp => ((hF p.1 p.2 (hmem p hp).1 (hmem p hp).2).1).differentiableAt (by simp))
    (fun p hp => by
      rw [← norm_iteratedFDeriv_one]
      exact (hF p.1 p.2 (hmem p hp).1 (hmem p hp).2).2 1 (by simp))
    (convex_closedBall _ _) (hin Z s (by simp [hr]) (by simp [hr])) (hin Z' s' h1 h2)
  rw [Real.norm_eq_abs, Prod.mk_sub_mk, Prod.norm_mk, Real.norm_eq_abs] at h
  exact h

/-- Conditional variance at most the conditional second moment, for a bounded integrable `W`. -/
private theorem noise_condVar_le {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hm : m ≤ m0) {W : Ω → ℝ} {C : ℝ} (hW : Integrable W μ)
    (hWb : ∀ ω, |W ω| ≤ C) :
    μ[fun ω => (W ω - μ[W | m] ω) ^ 2 | m] ≤ᵐ[μ] μ[fun ω => W ω ^ 2 | m] := by
  set c := μ[W | m] with hcdef
  have hcb : ∀ᵐ ω ∂μ, |c ω| ≤ C := ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all _ hWb)
  have hcs : StronglyMeasurable[m] c := stronglyMeasurable_condExp
  have hcs0 : StronglyMeasurable c := hcs.mono hm
  have hci : Integrable c μ := integrable_condExp
  have hW2 : Integrable (fun ω => W ω ^ 2) μ :=
    Integrable.of_bound (hW.1.pow 2) (C ^ 2) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hWb ω) 2)
  have hcW : Integrable (c * W) μ :=
    Integrable.of_bound (hcs0.aestronglyMeasurable.mul hW.1) (C * C) (hcb.mono fun ω hω => by
      rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
      exact mul_le_mul hω (hWb ω) (abs_nonneg _) ((abs_nonneg _).trans hω))
  have hc2 : Integrable (fun ω => c ω ^ 2) μ :=
    Integrable.of_bound (hcs0.aestronglyMeasurable.pow 2) (C ^ 2) (hcb.mono fun ω hω => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
  have e : (fun ω => (W ω - c ω) ^ 2) =
      ((fun ω => W ω ^ 2) - (2 : ℝ) • (c * W)) + fun ω => c ω ^ 2 := by
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  rw [e]
  have h1 := condExp_add (hW2.sub (hcW.smul (2 : ℝ))) hc2 m
  have h2 := condExp_sub hW2 (hcW.smul (2 : ℝ)) m
  have h3 := condExp_smul (μ := μ) (2 : ℝ) (c * W) m
  have h4 := condExp_mul_of_stronglyMeasurable_left (μ := μ) hcs hcW hW
  have h5 : μ[fun ω => c ω ^ 2 | m] = fun ω => c ω ^ 2 :=
    condExp_of_stronglyMeasurable hm (hcs.pow 2) hc2
  filter_upwards [h1, h2, h3, h4] with ω h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, h5, Pi.mul_apply, smul_eq_mul]
  nlinarith [sq_nonneg (c ω)]

open scoped Classical

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The sum of squares of a linear form on the unit vectors does not depend on the decidable
equality instance of the index type. -/
private theorem noise_grad_inst {ι : Type*} [Fintype ι] (i1 i2 : DecidableEq ι)
    (L : (ι → ℝ) →L[ℝ] ℝ) :
    ∑ y, (L (@Pi.single ι (fun _ => ℝ) _ i1 y 1)) ^ 2 =
      ∑ y, (L (@Pi.single ι (fun _ => ℝ) _ i2 y 1)) ^ 2 := by
  rw [Subsingleton.elim i1 i2]

/-- One frozen grid step of a functional `Φ_θ(Z, s)` with a joint cap `K` at `(Z, s)` of
radius `r`: on a past event `A`, the increment and its centred square are integrable, the
conditional mean of the increment is `Δ∂_sΦ + (v/2)Δ_ZΦ` up to
`K(Δ² + vdΔ/2 + d^{3/2}v^{3/2}/2 + v·gaussTail(d, x))`, and the conditional second moment of the
centred increment on `A` is at most `2v|∇_ZΦ(Z, s + Δ)|² + 2K²v²d²`, `d = |Site l|`. -/
private theorem noise_core {Θ : Type*} [MeasurableSpace Θ]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (k : Fin n)
    (θ : GridSpace (Site l) n Ωs → Θ) (hθ : Measurable[gridPast k] θ)
    (Z : GridSpace (Site l) n Ωs → Site l → ℝ) (hZ : Measurable[gridPast k] Z)
    (A : Set (GridSpace (Site l) n Ωs)) (hA : MeasurableSet[gridPast k] A)
    (Φ : Θ → (Site l → ℝ) × ℝ → ℝ)
    (hΦ : Measurable fun p : Θ × ((Site l → ℝ) × ℝ) => Φ p.1 p.2)
    {s Δ v x r Kb : ℝ} (hΔ : 0 ≤ Δ) (hv : 0 ≤ v) (hx : 1 ≤ x) (hΔr : Δ ≤ r)
    (hvr : Real.sqrt v * x ≤ r) (K : GridSpace (Site l) n Ωs → ℝ)
    (hK : ∀ ω ∈ A, JointCap (Φ (θ ω)) (Z ω) s r (K ω)) (hKb : ∀ ω ∈ A, K ω ≤ Kb)
    (D : GridSpace (Site l) n Ωs → ℝ)
    (hD : ∀ ω ∈ A, D ω = Φ (θ ω) (Z ω + (if ω.2.1 k ∈ gaussFreezeSet x then
      Real.sqrt v • ω.2.1 k else 0), s + Δ) - Φ (θ ω) (Z ω, s)) :
    Integrable (A.indicator D) (gridMeasure P) ∧
    Integrable (A.indicator (fun ω => (D ω -
      (gridMeasure P)[A.indicator D | gridPast k] ω) ^ 2)) (gridMeasure P) ∧
    ∀ᵐ ω ∂gridMeasure P, ω ∈ A →
      |(gridMeasure P)[A.indicator D | gridPast k] ω -
          (Δ * deriv (fun t => Φ (θ ω) (Z ω, t)) s +
            v / 2 * laplacianAt (fun Z' => Φ (θ ω) (Z', s)) (Z ω))| ≤
        K ω * (Δ ^ 2 + v * (Fintype.card (Site l) : ℝ) * Δ / 2 +
          ((Fintype.card (Site l) : ℝ) ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 +
            v * gaussTail (Fintype.card (Site l)) x)) ∧
      (gridMeasure P)[A.indicator (fun ω => (D ω -
          (gridMeasure P)[A.indicator D | gridPast k] ω) ^ 2) | gridPast k] ω ≤
        2 * v * (∑ y, (fderiv ℝ (fun Z' => Φ (θ ω) (Z', s + Δ)) (Z ω) (Pi.single y 1)) ^ 2) +
          2 * K ω ^ 2 * v ^ 2 * (Fintype.card (Site l) : ℝ) ^ 2 := by
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hm := gridPast_le (ι := Site l) (n := n) (Ωs := Ωs) k
  have hr0 : 0 ≤ r := hΔ.trans hΔr
  have hx0 : 0 ≤ x := by linarith
  have hBm : MeasurableSet (gaussFreezeSet (ι := Site l) x) := by
    have e : gaussFreezeSet (ι := Site l) x = ⋂ y, {w : Site l → ℝ | |w y| ≤ x} := by
      ext w
      simp [gaussFreezeSet]
    rw [e]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
  have hKb0 : 0 ≤ max Kb 0 := le_max_right _ _
  -- the frozen increment as a function of the past and of the draw
  set f : ℝ × Θ × (Site l → ℝ) → (Site l → ℝ) → ℝ := fun p w => p.1 *
    ((if w ∈ gaussFreezeSet x then Φ p.2.1 (p.2.2 + Real.sqrt v • w, s + Δ)
      else Φ p.2.1 (p.2.2, s + Δ)) - Φ p.2.1 (p.2.2, s + Δ)) with hfdef
  set Y : GridSpace (Site l) n Ωs → ℝ × Θ × (Site l → ℝ) :=
    fun ω => (A.indicator (fun _ => (1 : ℝ)) ω, θ ω, Z ω) with hYdef
  have hY : Measurable[gridPast k] Y := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
    exact (measurable_const.indicator hA).prodMk (hθ.prodMk hZ)
  have hf : Measurable (Function.uncurry f) := by
    have h1 : Measurable fun q : (ℝ × Θ × (Site l → ℝ)) × (Site l → ℝ) =>
        Φ q.1.2.1 (q.1.2.2 + Real.sqrt v • q.2, s + Δ) :=
      hΦ.comp (f := fun q : (ℝ × Θ × (Site l → ℝ)) × (Site l → ℝ) =>
        (q.1.2.1, (q.1.2.2 + Real.sqrt v • q.2, s + Δ))) (by fun_prop)
    have h2 : Measurable fun q : (ℝ × Θ × (Site l → ℝ)) × (Site l → ℝ) =>
        Φ q.1.2.1 (q.1.2.2, s + Δ) :=
      hΦ.comp (f := fun q : (ℝ × Θ × (Site l → ℝ)) × (Site l → ℝ) =>
        (q.1.2.1, (q.1.2.2, s + Δ))) (by fun_prop)
    have h3 : Measurable fun q : (ℝ × Θ × (Site l → ℝ)) × (Site l → ℝ) =>
        if q.2 ∈ gaussFreezeSet x then Φ q.1.2.1 (q.1.2.2 + Real.sqrt v • q.2, s + Δ)
        else Φ q.1.2.1 (q.1.2.2, s + Δ) :=
      Measurable.ite (hBm.preimage measurable_snd) h1 h2
    exact (measurable_fst.comp measurable_fst).mul (h3.sub h2)
  have hG : Measurable fun ω : GridSpace (Site l) n Ωs => ω.2.1 k :=
    (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  set W : GridSpace (Site l) n Ωs → ℝ := fun ω => f (Y ω) (ω.2.1 k) with hWdef
  set Y0 : GridSpace (Site l) n Ωs → ℝ :=
    A.indicator (fun ω => Φ (θ ω) (Z ω, s + Δ) - Φ (θ ω) (Z ω, s)) with hY0def
  -- the Lipschitz bound of the caps on `A`
  have hlip : ∀ ω ∈ A, ∀ (Z' : Site l → ℝ) (t : ℝ), ‖Z' - Z ω‖ ≤ r → |t - s| ≤ r →
      |Φ (θ ω) (Z', t) - Φ (θ ω) (Z ω, s)| ≤ max Kb 0 * r := fun ω hω Z' t h1 h2 =>
    (noise_jointCap_lip _ _ _ _ _ (hK ω hω) Z' t h1 h2).trans
      (mul_le_mul ((hKb ω hω).trans (le_max_left _ _)) (max_le h1 h2)
        (le_max_of_le_left (norm_nonneg _)) hKb0)
  have hs'r : |s + Δ - s| ≤ r := by rw [add_sub_cancel_left, abs_of_nonneg hΔ]; exact hΔr
  have hmove : ∀ w : Site l → ℝ, w ∈ gaussFreezeSet x → ‖Real.sqrt v • w‖ ≤ r := fun w hw => by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine le_trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hx0).2 fun y => ?_)
      (Real.sqrt_nonneg _)) hvr
    rw [Real.norm_eq_abs]
    exact hw y
  have hstep : ∀ ω ∈ A, ∀ w : Site l → ℝ,
      |(if w ∈ gaussFreezeSet x then Φ (θ ω) (Z ω + Real.sqrt v • w, s + Δ)
        else Φ (θ ω) (Z ω, s + Δ)) - Φ (θ ω) (Z ω, s + Δ)| ≤ 2 * max Kb 0 * r := by
    intro ω hω w
    split_ifs with hw
    · have e1 := hlip ω hω (Z ω + Real.sqrt v • w) (s + Δ)
        (by rw [add_sub_cancel_left]; exact hmove w hw) hs'r
      have e2 := hlip ω hω (Z ω) (s + Δ) (by rw [sub_self, norm_zero]; exact hr0) hs'r
      have e3 : Φ (θ ω) (Z ω + Real.sqrt v • w, s + Δ) - Φ (θ ω) (Z ω, s + Δ) =
          (Φ (θ ω) (Z ω + Real.sqrt v • w, s + Δ) - Φ (θ ω) (Z ω, s)) -
            (Φ (θ ω) (Z ω, s + Δ) - Φ (θ ω) (Z ω, s)) := by ring
      rw [e3]
      exact (abs_sub _ _).trans (by linarith)
    · rw [sub_self, abs_zero]
      positivity
  have hWb : ∀ ω, |W ω| ≤ 2 * max Kb 0 * r := by
    intro ω
    by_cases hω : ω ∈ A
    · simp only [hWdef, hfdef, hYdef, Set.indicator_of_mem hω, one_mul]
      exact hstep ω hω _
    · simp only [hWdef, hfdef, hYdef, Set.indicator_of_notMem hω, zero_mul, abs_zero]
      positivity
  have hY0b : ∀ ω, |Y0 ω| ≤ max Kb 0 * r := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [hY0def, Set.indicator_of_mem hω]
      exact hlip ω hω (Z ω) (s + Δ) (by rw [sub_self, norm_zero]; exact hr0) hs'r
    · rw [hY0def, Set.indicator_of_notMem hω, abs_zero]
      exact mul_nonneg hKb0 hr0
  -- measurability and integrability
  have hWm : Measurable W := hf.comp ((hY.mono hm le_rfl).prodMk hG)
  have hWi : Integrable W (gridMeasure P) :=
    Integrable.of_bound hWm.aestronglyMeasurable (2 * max Kb 0 * r)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hWb ω)
  have hY0s : StronglyMeasurable[gridPast k] Y0 := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
    have h1 : Measurable fun ω => Φ (θ ω) (Z ω, s + Δ) :=
      hΦ.comp (hθ.prodMk (hZ.prodMk measurable_const))
    have h2 : Measurable fun ω => Φ (θ ω) (Z ω, s) :=
      hΦ.comp (hθ.prodMk (hZ.prodMk measurable_const))
    exact ((h1.sub h2).indicator hA).stronglyMeasurable
  have hY0i : Integrable Y0 (gridMeasure P) :=
    Integrable.of_bound (hY0s.mono hm).aestronglyMeasurable (max Kb 0 * r)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hY0b ω)
  -- the increment is the time part plus the frozen Gaussian step
  have hsplit : A.indicator D = Y0 + W := by
    funext ω
    by_cases hω : ω ∈ A
    · simp only [Pi.add_apply, hY0def, hWdef, hfdef, hYdef, Set.indicator_of_mem hω, one_mul,
        hD ω hω]
      split_ifs <;> simp
    · simp [hY0def, hWdef, hfdef, hYdef, Set.indicator_of_notMem hω]
  have hmean : (gridMeasure P)[A.indicator D | gridPast k] =ᵐ[gridMeasure P]
      Y0 + (gridMeasure P)[W | gridPast k] := by
    rw [hsplit]
    refine (condExp_add hY0i hWi _).trans ?_
    rw [condExp_of_stronglyMeasurable hm hY0s hY0i]
  have hfz : (gridMeasure P)[W | gridPast k] =ᵐ[gridMeasure P]
      fun ω => ∫ w, f (Y ω) w ∂stdGauss (Site l) := grid_freeze P k Y hY f hf hWi
  -- the second moment of the frozen step
  have hf2 : Measurable (Function.uncurry fun p w => f p w ^ 2) := hf.pow_const 2
  have hW2i : Integrable (fun ω => W ω ^ 2) (gridMeasure P) :=
    Integrable.of_bound (hWm.pow_const 2).aestronglyMeasurable ((2 * max Kb 0 * r) ^ 2)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hWb ω) 2)
  have hfz2 : (gridMeasure P)[fun ω => W ω ^ 2 | gridPast k] =ᵐ[gridMeasure P]
      fun ω => ∫ w, f (Y ω) w ^ 2 ∂stdGauss (Site l) :=
    grid_freeze P k Y hY (fun p w => f p w ^ 2) hf2 hW2i
  have hvar := noise_condVar_le hm hWi hWb
  -- the centred increment on `A`
  have hcb : ∀ᵐ ω ∂gridMeasure P, |(gridMeasure P)[W | gridPast k] ω| ≤ 2 * max Kb 0 * r :=
    ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all _ hWb)
  have hcm : StronglyMeasurable ((gridMeasure P)[W | gridPast k]) :=
    stronglyMeasurable_condExp.mono hm
  have hWWi : Integrable (fun ω => (W ω - (gridMeasure P)[W | gridPast k] ω) ^ 2)
      (gridMeasure P) :=
    Integrable.of_bound ((hWm.aestronglyMeasurable.sub hcm.aestronglyMeasurable).pow 2)
      ((4 * max Kb 0 * r) ^ 2) (hcb.mono fun ω hω => by
        rw [Real.norm_eq_abs, abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        exact (abs_sub _ _).trans (by linarith [hWb ω]))
  have hvi : A.indicator (fun ω => (D ω - (gridMeasure P)[A.indicator D | gridPast k] ω) ^ 2)
      =ᵐ[gridMeasure P]
      A.indicator (fun ω => (W ω - (gridMeasure P)[W | gridPast k] ω) ^ 2) := by
    filter_upwards [hmean] with ω hω
    by_cases hωA : ω ∈ A
    · rw [Set.indicator_of_mem hωA, Set.indicator_of_mem hωA, hω, Pi.add_apply]
      have h := congrFun hsplit ω
      rw [Set.indicator_of_mem hωA, Pi.add_apply] at h
      rw [h]
      ring
    · rw [Set.indicator_of_notMem hωA, Set.indicator_of_notMem hωA]
  have hind := condExp_indicator (m := gridPast k) hWWi hA
  have hAm : MeasurableSet A := hm _ hA
  refine ⟨by rw [hsplit]; exact hY0i.add hWi, (hWWi.indicator hAm).congr hvi.symm, ?_⟩
  filter_upwards [hmean, hfz, condExp_congr_ae (m := gridPast k) hvi, hind, hvar, hfz2]
    with ω h1 h2 h3 h4 h5 h6 hωA
  -- the caps at the state of `ω`
  obtain ⟨cap1, cap2, cap3, -, -⟩ := jointCap_step (Φ (θ ω)) (Z ω) s r (K ω) Δ
    (Real.sqrt v * x) (hK ω hωA) hΔ hΔr hvr
  set U : Set (Site l → ℝ) := {z | ContDiffAt ℝ 3 (fun Z' => Φ (θ ω) (Z', s + Δ)) z} with hUdef
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun z hz =>
    (show ContDiffAt ℝ 3 (fun Z' => Φ (θ ω) (Z', s + Δ)) z from hz).eventually (by decide)
  have hF3 : ContDiffOn ℝ 3 (fun Z' => Φ (θ ω) (Z', s + Δ)) U := fun z hz =>
    (show ContDiffAt ℝ 3 (fun Z' => Φ (θ ω) (Z', s + Δ)) z from hz).contDiffWithinAt
  have hball : Metric.closedBall (Z ω) (Real.sqrt v * x) ⊆ U := fun z hz => (cap1 z hz).1
  have hKz : ∀ z ∈ Metric.closedBall (Z ω) (Real.sqrt v * x), ∀ i ∈ Finset.Icc 1 3,
      ‖iteratedFDeriv ℝ i (fun Z' => Φ (θ ω) (Z', s + Δ)) z‖ ≤ K ω := fun z hz => (cap1 z hz).2
  have htay := gaussStep_taylor_sharp hU hF3 (Z ω) hv hx hball hKz
  have hsq := gaussStep_sq hU hF3 (Z ω) hv hx hball hKz
  have hYω : ∀ w, f (Y ω) w = (if w ∈ gaussFreezeSet x then Φ (θ ω) (Z ω + Real.sqrt v • w, s + Δ)
      else Φ (θ ω) (Z ω, s + Δ)) - Φ (θ ω) (Z ω, s + Δ) := fun w => by
    simp only [hfdef, hYdef, Set.indicator_of_mem hωA, one_mul]
  refine ⟨?_, ?_⟩
  · have hΦm : Measurable fun Z' : Site l → ℝ => Φ (θ ω) (Z', s + Δ) :=
      hΦ.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    have hint : Integrable (fun w => if w ∈ gaussFreezeSet x then
        Φ (θ ω) (Z ω + Real.sqrt v • w, s + Δ) else Φ (θ ω) (Z ω, s + Δ)) (stdGauss (Site l)) := by
      refine Integrable.of_bound (Measurable.ite hBm
        (hΦm.comp (f := fun w : Site l → ℝ => Z ω + Real.sqrt v • w) (by fun_prop))
        measurable_const).aestronglyMeasurable
        (2 * max Kb 0 * r + |Φ (θ ω) (Z ω, s + Δ)|) (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs]
      exact (sub_le_iff_le_add.1 (abs_sub_abs_le_abs_sub _ _)).trans
        (add_le_add (hstep ω hωA w) le_rfl)
    have hWmean : ∫ w, f (Y ω) w ∂stdGauss (Site l) =
        (∫ w, (if w ∈ gaussFreezeSet x then Φ (θ ω) (Z ω + Real.sqrt v • w, s + Δ)
          else Φ (θ ω) (Z ω, s + Δ)) ∂stdGauss (Site l)) - Φ (θ ω) (Z ω, s + Δ) := by
      rw [integral_congr_ae (ae_of_all _ hYω), integral_sub hint (integrable_const _),
        integral_const, probReal_univ, one_smul]
    rw [h1, Pi.add_apply, h2, hWmean, hY0def, Set.indicator_of_mem hωA]
    have hv2 : 0 ≤ v / 2 := by positivity
    have e : Φ (θ ω) (Z ω, s + Δ) - Φ (θ ω) (Z ω, s) +
        ((∫ w, (if w ∈ gaussFreezeSet x then Φ (θ ω) (Z ω + Real.sqrt v • w, s + Δ)
          else Φ (θ ω) (Z ω, s + Δ)) ∂stdGauss (Site l)) - Φ (θ ω) (Z ω, s + Δ)) -
        (Δ * deriv (fun t => Φ (θ ω) (Z ω, t)) s +
          v / 2 * laplacianAt (fun Z' => Φ (θ ω) (Z', s)) (Z ω)) =
        (Φ (θ ω) (Z ω, s + Δ) - Φ (θ ω) (Z ω, s) - Δ * deriv (fun t => Φ (θ ω) (Z ω, t)) s) +
        ((∫ w, (if w ∈ gaussFreezeSet x then Φ (θ ω) (Z ω + Real.sqrt v • w, s + Δ)
          else Φ (θ ω) (Z ω, s + Δ)) ∂stdGauss (Site l)) - Φ (θ ω) (Z ω, s + Δ) -
          v / 2 * laplacianAt (fun Z' => Φ (θ ω) (Z', s + Δ)) (Z ω)) +
        v / 2 * (laplacianAt (fun Z' => Φ (θ ω) (Z', s + Δ)) (Z ω) -
          laplacianAt (fun Z' => Φ (θ ω) (Z', s)) (Z ω)) := by ring
    rw [e]
    have h3' : |v / 2 * (laplacianAt (fun Z' => Φ (θ ω) (Z', s + Δ)) (Z ω) -
        laplacianAt (fun Z' => Φ (θ ω) (Z', s)) (Z ω))| ≤
        v / 2 * ((Fintype.card (Site l) : ℝ) * K ω * Δ) := by
      rw [abs_mul, abs_of_nonneg hv2]
      exact mul_le_mul_of_nonneg_left cap3 hv2
    calc _ ≤ |Φ (θ ω) (Z ω, s + Δ) - Φ (θ ω) (Z ω, s) - Δ * deriv (fun t => Φ (θ ω) (Z ω, t)) s|
          + |(∫ w, (if w ∈ gaussFreezeSet x then Φ (θ ω) (Z ω + Real.sqrt v • w, s + Δ)
            else Φ (θ ω) (Z ω, s + Δ)) ∂stdGauss (Site l)) - Φ (θ ω) (Z ω, s + Δ) -
            v / 2 * laplacianAt (fun Z' => Φ (θ ω) (Z', s + Δ)) (Z ω)| +
          |v / 2 * (laplacianAt (fun Z' => Φ (θ ω) (Z', s + Δ)) (Z ω) -
            laplacianAt (fun Z' => Φ (θ ω) (Z', s)) (Z ω))| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ K ω * Δ ^ 2 + K ω * ((Fintype.card (Site l) : ℝ) ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 +
            v * gaussTail (Fintype.card (Site l)) x) +
          v / 2 * ((Fintype.card (Site l) : ℝ) * K ω * Δ) := add_le_add (add_le_add cap2 htay) h3'
      _ = _ := by ring
  · rw [h3, h4, Set.indicator_of_mem hωA]
    refine h5.trans ?_
    have h6' : (gridMeasure P)[fun ω => W ω ^ 2 | gridPast k] ω =
        ∫ w, (if w ∈ gaussFreezeSet x then Φ (θ ω) (Z ω + Real.sqrt v • w, s + Δ) -
          Φ (θ ω) (Z ω, s + Δ) else 0) ^ 2 ∂stdGauss (Site l) := by
      rw [h6]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only
      rw [hYω]
      split_ifs <;> simp
    rw [h6']
    refine hsq.trans (le_of_eq ?_)
    congr 2
    exact noise_grad_inst _ _ _

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- One step of the frozen run while alive and inside the guard, before the last node:
`Z_{j+1} = Z_j + 1_B(w)√v w`. -/
private theorem noise_st_succ (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (hk : r.k₀ + j < n) (h1 : (r.st ω j).1 = true) (h2 : (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) :
    (r.st ω (j + 1)).2 = (r.st ω j).2 + (if ω.2.1 ⟨r.k₀ + j, hk⟩ ∈ gaussFreezeSet r.x then
      Real.sqrt (r.g.stepVarN r.γ (r.k₀ + j)) • ω.2.1 ⟨r.k₀ + j, hk⟩ else 0) := by
  have hd : drawAt ω (r.k₀ + j) = ω.2.1 ⟨r.k₀ + j, hk⟩ := dite_eq_left hk
  change (frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω (j + 1)).2 = _
  rw [frozenSeq]
  simp only
  rw [hd]
  split_ifs with hc hb hb
  · rfl
  · exact absurd hc.2.2 hb
  · exact absurd ⟨h1, h2, hb⟩ hc
  · rw [add_zero]
    rfl

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- After the last node the frozen run does not move. -/
private theorem noise_st_end (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (hk : ¬ r.k₀ + j < n) : (r.st ω (j + 1)).2 = (r.st ω j).2 := by
  have hd : drawAt ω (r.k₀ + j) = 0 := dite_eq_right hk
  change (frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω (j + 1)).2 = _
  rw [frozenSeq]
  simp only
  rw [hd]
  split_ifs <;> simp [Run.st]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- After the last node the clock does not move. -/
private theorem noise_t_end (r : Run l n Ωs) (j : ℕ) (hk : ¬ r.k₀ + j < n) :
    r.t (j + 1) = r.t j := by
  unfold Run.t gridTime
  congr 1
  ext
  simp only
  omega

end Step

/-! ### Size bookkeeping -/

section Sizes

/-- `x^{3/2} = x√x` for `x ≥ 0`. -/
private theorem noise_rpow32 {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
  rcases hx.eq_or_lt with h | h
  · subst h
    rw [Real.zero_rpow (by norm_num), zero_mul]
  · rw [Real.rpow_add h, Real.rpow_one]

/-- The step variance before the last node: `v_k = β_{s_k} − β_{s_{k+1}}`. -/
private theorem noise_stepVar {n : ℕ} (g : GridNodes n) (γ : ℝ) {k : ℕ} (hk : k < n) :
    g.stepVarN γ k = remVar γ (gridTime g k) - remVar γ (gridTime g (k + 1)) := by
  have e1 : gridTime g (k + 1) = g.time (⟨k, hk⟩ : Fin n).succ := by
    unfold gridTime
    congr 1
    ext
    simp only [Fin.val_succ]
    omega
  have e0 : gridTime g k = g.time (⟨k, hk⟩ : Fin n).castSucc := by
    unfold gridTime
    congr 1
    ext
    simp only [Fin.val_castSucc]
    omega
  rw [e0, e1]
  simp [GridNodes.stepVarN, hk, GridNodes.stepVar]

open scoped Classical in
/-- The Laplacian `∑_y D²F(b)[e_y, e_y]` is at most `|ι|‖D²F(b)‖`. -/
private theorem noise_lap_le {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ} {b : ι → ℝ} {K : ℝ}
    (h : ‖iteratedFDeriv ℝ 2 F b‖ ≤ K) : |laplacianAt F b| ≤ (Fintype.card ι : ℝ) * K := by
  unfold laplacianAt
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsingle : ∀ y : ι, ‖(Pi.single y (1 : ℝ) : ι → ℝ)‖ ≤ 1 := fun y => by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun z => ?_
    by_cases h : z = y
    · subst h
      simp
    · simp [h]
  have hterm : ∀ y : ι, |iteratedFDeriv ℝ 2 F b (fun _ => Pi.single y 1)| ≤ K := fun y => by
    rw [← Real.norm_eq_abs]
    refine ((iteratedFDeriv ℝ 2 F b).le_opNorm _).trans ?_
    have hp : ∏ _i : Fin 2, ‖(Pi.single y (1 : ℝ) : ι → ℝ)‖ ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) (hsingle y)
    calc ‖iteratedFDeriv ℝ 2 F b‖ * ∏ _i : Fin 2, ‖(Pi.single y (1 : ℝ) : ι → ℝ)‖
        ≤ ‖iteratedFDeriv ℝ 2 F b‖ * 1 := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ ≤ K := by rw [mul_one]; exact h
  calc ∑ y, |iteratedFDeriv ℝ 2 F b (fun _ => Pi.single y 1)| ≤ ∑ _y : ι, K :=
        Finset.sum_le_sum fun y _ => hterm y
    _ = (Fintype.card ι : ℝ) * K := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- On a squared sum: `∑ a_y² ≤ 2∑ b_y² + 2|ι|E²` when `|a_y − b_y| ≤ E`. -/
private theorem noise_grad_shift {ι : Type*} [Fintype ι] (a b : ι → ℝ) {E : ℝ}
    (h : ∀ y, |a y - b y| ≤ E) :
    ∑ y, a y ^ 2 ≤ 2 * (∑ y, b y ^ 2) + 2 * (Fintype.card ι : ℝ) * E ^ 2 := by
  have hy : ∀ y, a y ^ 2 ≤ 2 * b y ^ 2 + 2 * E ^ 2 := fun y => by
    have h1 : (a y - b y) ^ 2 ≤ E ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h y) 2
    nlinarith [sq_nonneg (a y - 2 * b y)]
  calc ∑ y, a y ^ 2 ≤ ∑ y, (2 * b y ^ 2 + 2 * E ^ 2) := Finset.sum_le_sum fun y _ => hy y
    _ = 2 * (∑ y, b y ^ 2) + 2 * (Fintype.card ι : ℝ) * E ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      ring

/-- The Gaussian tail at a truncation level above `truncCap`: at most `2N_g^{-(A_F+5)}`. -/
private theorem noise_gT {d n : ℕ} {Ng x AF D : ℝ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hdN : (d : ℝ) ≤ Ng)
    (hx : 1 ≤ x) (hxN : x ^ 2 ≤ Ng)
    (htr : truncCap d n Ng (max (D + 2) (AF + 4)) ≤ x) :
    gaussTail d x ≤ 2 * Ng ^ (-(AF + 5)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hNg : 1 ≤ Ng := hd1.trans hdN
  have hN0 : 0 < Ng := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2nd : (1 : ℝ) ≤ 2 * n * d := by nlinarith
  have hl1 : 0 ≤ Real.log (2 * n * d) := Real.log_nonneg h2nd
  have hlN : 0 ≤ Real.log Ng := Real.log_nonneg hNg
  have hmax : AF + 4 ≤ max (D + 2) (AF + 4) := le_max_right _ _
  unfold truncCap at htr
  have hLx := (Real.sqrt_le_left (by linarith)).1 htr
  have hL' : Real.log (2 * n * d) + (AF + 6) * Real.log Ng ≤ x ^ 2 / 2 := by nlinarith
  have hexp : Real.exp (-x ^ 2 / 2) ≤ (2 * (n : ℝ) * (d : ℝ))⁻¹ * Ng ^ (-(AF + 6)) := by
    rw [Real.rpow_def_of_pos hN0,
      ← Real.exp_log (show 0 < (2 * (n : ℝ) * (d : ℝ))⁻¹ by positivity), ← Real.exp_add,
      Real.log_inv]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hT : Ng * Ng ^ (-(AF + 6)) = Ng ^ (-(AF + 5)) := by
    rw [show -(AF + 5) = 1 + -(AF + 6) by ring, Real.rpow_add hN0, Real.rpow_one]
  have hTp : 0 ≤ Ng ^ (-(AF + 6)) := Real.rpow_nonneg hN0.le _
  have hxle : x ≤ Ng := by nlinarith
  unfold gaussTail
  calc (d : ℝ) * (x + 1 + d) * Real.exp (-x ^ 2 / 2)
      ≤ d * (x + 1 + d) * ((2 * (n : ℝ) * (d : ℝ))⁻¹ * Ng ^ (-(AF + 6))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (x + 1 + d) / (2 * n) * Ng ^ (-(AF + 6)) := by
        field_simp
    _ ≤ (3 * Ng / 2) * Ng ^ (-(AF + 6)) := by
        refine mul_le_mul_of_nonneg_right ?_ hTp
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
    _ = 3 / 2 * (Ng * Ng ^ (-(AF + 6))) := by ring
    _ ≤ 2 * Ng ^ (-(AF + 5)) := by
        rw [hT]
        nlinarith [Real.rpow_nonneg hN0.le (-(AF + 5))]

/-- The error of one step against `Δ·N_g^{-(A_F+5)}`: the time Taylor term, the Laplacian shift,
the clock defect, the cubic and the tail terms of the frozen Gaussian step. -/
private theorem noise_err {Ng AF Δ v β γ d gT K : ℝ} (hNg : 1 ≤ Ng) (hAF : 0 ≤ AF) (hΔ0 : 0 ≤ Δ)
    (hΔM : Δ ≤ Ng ^ (-(2 * AF + 36))) (hv0 : 0 ≤ v) (hvΔ : v ≤ Δ)
    (hβv : |v - β * Δ| ≤ γ * Δ ^ 2) (hγ1 : γ ≤ 1) (hd1 : 1 ≤ d) (hdN : d ≤ Ng)
    (hgT : gT ≤ 2 * Ng ^ (-(AF + 5))) (hK : 0 ≤ K) :
    K * (Δ ^ 2 + v * d * Δ / 2 + (d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 + v * gT)) +
      |v - β * Δ| / 2 * (d * K) ≤ 6 * K * Δ * Ng ^ (-(AF + 5)) := by
  have hN0 : 0 < Ng := by linarith
  have hd0 : 0 ≤ d := by linarith
  have hT0 : 0 ≤ Ng ^ (-(AF + 5)) := Real.rpow_nonneg hN0.le _
  have hM0 : 0 ≤ Ng ^ (-(2 * AF + 36)) := Real.rpow_nonneg hN0.le _
  have hNM : Ng * Ng ^ (-(2 * AF + 36)) ≤ Ng ^ (-(AF + 5)) := by
    calc Ng * Ng ^ (-(2 * AF + 36)) = Ng ^ (1 + -(2 * AF + 36)) := by
          rw [Real.rpow_add hN0, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hNg (by linarith)
  have hMT : Ng ^ (-(2 * AF + 36)) ≤ Ng ^ (-(AF + 5)) :=
    le_trans (le_mul_of_one_le_left hM0 hNg) hNM
  have hN3 : Ng ^ 2 * Ng * Ng ^ (-(2 * AF + 36)) ≤ (Ng ^ (-(AF + 5))) ^ 2 := by
    calc Ng ^ 2 * Ng * Ng ^ (-(2 * AF + 36)) =
          Ng ^ (1 + 1 + 1 + -(2 * AF + 36)) := by
          rw [Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_one]
          ring
      _ ≤ Ng ^ (-(AF + 5) + -(AF + 5)) := Real.rpow_le_rpow_of_exponent_le hNg (by linarith)
      _ = _ := by rw [Real.rpow_add hN0]; ring
  have h32 : d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) ≤ Δ * Ng ^ (-(AF + 5)) := by
    rw [noise_rpow32 hd0, noise_rpow32 hv0]
    have hsv : Real.sqrt v ≤ Real.sqrt Δ := Real.sqrt_le_sqrt hvΔ
    have hsq : d * Real.sqrt d * Real.sqrt Δ ≤ Ng ^ (-(AF + 5)) := by
      have hsq2 : (d * Real.sqrt d * Real.sqrt Δ) ^ 2 ≤ (Ng ^ (-(AF + 5))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hd0, Real.sq_sqrt hΔ0]
        refine le_trans ?_ hN3
        have h1 : d ^ 2 * d ≤ Ng ^ 2 * Ng :=
          mul_le_mul (pow_le_pow_left₀ hd0 hdN 2) hdN hd0 (by positivity)
        exact mul_le_mul h1 hΔM hΔ0 (by positivity)
      exact (pow_le_pow_iff_left₀ (by positivity) hT0 two_ne_zero).1 hsq2
    have hsv0 : 0 ≤ Real.sqrt v := Real.sqrt_nonneg _
    calc d * Real.sqrt d * (v * Real.sqrt v) ≤ d * Real.sqrt d * (Δ * Real.sqrt Δ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hvΔ hsv hsv0 hΔ0) (by positivity)
      _ = Δ * (d * Real.sqrt d * Real.sqrt Δ) := by ring
      _ ≤ Δ * Ng ^ (-(AF + 5)) := mul_le_mul_of_nonneg_left hsq hΔ0
  have hΔ2 : Δ ^ 2 ≤ Δ * Ng ^ (-(AF + 5)) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hΔM.trans hMT) hΔ0
  have hdΔ : d * Δ ≤ Ng ^ (-(AF + 5)) :=
    le_trans (mul_le_mul hdN hΔM hΔ0 (by linarith)) hNM
  have hvd : v * d * Δ / 2 ≤ Δ * Ng ^ (-(AF + 5)) := by
    have : v * (d * Δ) ≤ Δ * Ng ^ (-(AF + 5)) :=
      mul_le_mul hvΔ hdΔ (by positivity) hΔ0
    nlinarith
  have hvg : v * gT ≤ 2 * Δ * Ng ^ (-(AF + 5)) := by
    rcases le_or_gt 0 gT with hg | hg
    · calc v * gT ≤ Δ * (2 * Ng ^ (-(AF + 5))) := mul_le_mul hvΔ hgT hg hΔ0
        _ = _ := by ring
    · nlinarith
  have hβd : |v - β * Δ| / 2 * d ≤ Δ * Ng ^ (-(AF + 5)) := by
    have h1 : |v - β * Δ| ≤ Δ ^ 2 := hβv.trans (by nlinarith [sq_nonneg Δ])
    have h2 : |v - β * Δ| * d ≤ Δ * (d * Δ) := by
      calc |v - β * Δ| * d ≤ Δ ^ 2 * d := mul_le_mul_of_nonneg_right h1 hd0
        _ = Δ * (d * Δ) := by ring
    have h3 : Δ * (d * Δ) ≤ Δ * Ng ^ (-(AF + 5)) := mul_le_mul_of_nonneg_left hdΔ hΔ0
    nlinarith [abs_nonneg (v - β * Δ)]
  have hsum : Δ ^ 2 + v * d * Δ / 2 + (d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 + v * gT) +
      |v - β * Δ| / 2 * d ≤ 6 * Δ * Ng ^ (-(AF + 5)) := by
    have : 0 ≤ Δ * Ng ^ (-(AF + 5)) := mul_nonneg hΔ0 hT0
    linarith
  calc K * (Δ ^ 2 + v * d * Δ / 2 + (d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 + v * gT)) +
        |v - β * Δ| / 2 * (d * K) =
        K * (Δ ^ 2 + v * d * Δ / 2 + (d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 + v * gT) +
          |v - β * Δ| / 2 * d) := by ring
    _ ≤ K * (6 * Δ * Ng ^ (-(AF + 5))) := mul_le_mul_of_nonneg_left hsum hK
    _ = 6 * K * Δ * Ng ^ (-(AF + 5)) := by ring

/-- The two smallness conditions on `N_g`: `12C₁V^{a₁}√V N_g^{-(A_F+5)} ≤ 1` and
`12C₁²V^{2a₁}V³Δ ≤ 1`. -/
private theorem noise_small {Ng AF V C₁ a₁ Δ : ℝ} (hNg : 1 ≤ Ng) (hV : 1 ≤ V) (hVN : V ≤ Ng)
    (ha : 0 ≤ a₁) (hC : 1 ≤ C₁) (hAF : a₁ + 1 ≤ AF) (hΔ0 : 0 ≤ Δ)
    (hΔM : Δ ≤ Ng ^ (-(2 * AF + 36))) (hN : 12 * C₁ ^ 2 + 12 * C₁ ≤ Ng) :
    12 * C₁ * V ^ a₁ * Real.sqrt V * Ng ^ (-(AF + 5)) ≤ 1 ∧
      12 * C₁ ^ 2 * (V ^ a₁) ^ 2 * V ^ 3 * Δ ≤ 1 := by
  have hN0 : 0 < Ng := by linarith
  have hPa : V ^ a₁ ≤ Ng ^ a₁ := Real.rpow_le_rpow (by linarith) hVN ha
  have hP0 : 0 ≤ V ^ a₁ := Real.rpow_nonneg (by linarith) _
  have hsV : Real.sqrt V ≤ Ng := by
    refine le_trans ?_ hVN
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hinv : 0 < Ng⁻¹ := inv_pos.2 hN0
  have hNinv : Ng * Ng⁻¹ = 1 := mul_inv_cancel₀ hN0.ne'
  have hle : ∀ e : ℝ, e ≤ -1 → Ng ^ e ≤ Ng⁻¹ := fun e he => by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hNg he
  refine ⟨?_, ?_⟩
  · have h1 : V ^ a₁ * Real.sqrt V * Ng ^ (-(AF + 5)) ≤ Ng⁻¹ := by
      calc V ^ a₁ * Real.sqrt V * Ng ^ (-(AF + 5)) ≤ Ng ^ a₁ * Ng * Ng ^ (-(AF + 5)) := by
            gcongr
        _ = Ng ^ (a₁ + 1 + -(AF + 5)) := by
            rw [Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_one]
        _ ≤ Ng⁻¹ := hle _ (by linarith)
    have h2 : 12 * C₁ * Ng⁻¹ ≤ 1 := by
      have : 12 * C₁ ≤ Ng := by nlinarith
      calc 12 * C₁ * Ng⁻¹ ≤ Ng * Ng⁻¹ := mul_le_mul_of_nonneg_right this hinv.le
        _ = 1 := hNinv
    calc 12 * C₁ * V ^ a₁ * Real.sqrt V * Ng ^ (-(AF + 5)) =
          12 * C₁ * (V ^ a₁ * Real.sqrt V * Ng ^ (-(AF + 5))) := by ring
      _ ≤ 12 * C₁ * Ng⁻¹ := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ 1 := h2
  · have h1 : (V ^ a₁) ^ 2 * V ^ 3 * Δ ≤ Ng⁻¹ := by
      calc (V ^ a₁) ^ 2 * V ^ 3 * Δ ≤ (Ng ^ a₁) ^ 2 * Ng ^ 3 * Ng ^ (-(2 * AF + 36)) := by
            gcongr
        _ = Ng ^ (a₁ + a₁ + 3 + -(2 * AF + 36)) := by
            rw [Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_add hN0,
              show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            ring
        _ ≤ Ng⁻¹ := hle _ (by linarith)
    have h2 : 12 * C₁ ^ 2 * Ng⁻¹ ≤ 1 := by
      have : 12 * C₁ ^ 2 ≤ Ng := by nlinarith
      calc 12 * C₁ ^ 2 * Ng⁻¹ ≤ Ng * Ng⁻¹ := mul_le_mul_of_nonneg_right this hinv.le
        _ = 1 := hNinv
    calc 12 * C₁ ^ 2 * (V ^ a₁) ^ 2 * V ^ 3 * Δ = 12 * C₁ ^ 2 * ((V ^ a₁) ^ 2 * V ^ 3 * Δ) := by
          ring
      _ ≤ 12 * C₁ ^ 2 * Ng⁻¹ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 := h2

/-- The step stays in the cap ball: `Δ ≤ cV^{-a₀}` and `√v·x ≤ cV^{-a₀}`. -/
private theorem noise_ball {Ng AF V Δ v x c a₀ : ℝ} (hNg : 1 ≤ Ng) (hV : 1 ≤ V) (hVN : V ≤ Ng)
    (hc : 0 < c) (hcN : 1 / c ≤ Ng) (hAF : max a₀ 0 + 1 ≤ AF) (hΔ0 : 0 ≤ Δ)
    (hΔM : Δ ≤ Ng ^ (-(2 * AF + 36))) (hv0 : 0 ≤ v) (hvΔ : v ≤ Δ) (hx : 0 ≤ x)
    (hxN : x ^ 2 ≤ Ng) :
    Δ ≤ c * V ^ (-a₀) ∧ Real.sqrt v * x ≤ c * V ^ (-a₀) := by
  have hN0 : 0 < Ng := by linarith
  have hb0 : 0 ≤ max a₀ 0 := le_max_right _ _
  have hVb : Ng ^ (-max a₀ 0) ≤ V ^ (-a₀) :=
    (Real.rpow_le_rpow_of_nonpos (by linarith) hVN (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hV (neg_le_neg (le_max_left _ _)))
  have hcinv : Ng⁻¹ ≤ c := by
    rw [one_div] at hcN
    exact (inv_le_comm₀ hc hN0).1 hcN
  have hQ : Ng ^ (-1 + -max a₀ 0) ≤ c * V ^ (-a₀) := by
    rw [Real.rpow_add hN0, Real.rpow_neg_one]
    exact mul_le_mul hcinv hVb (Real.rpow_nonneg hN0.le _) hc.le
  have hQ0 : 0 ≤ Ng ^ (-1 + -max a₀ 0) := Real.rpow_nonneg hN0.le _
  have hMQ : Ng ^ (-(2 * AF + 36)) ≤ Ng ^ (-1 + -max a₀ 0) :=
    Real.rpow_le_rpow_of_exponent_le hNg (by linarith)
  refine ⟨hΔM.trans (hMQ.trans hQ), ?_⟩
  refine le_trans ?_ hQ
  have hsq : (Real.sqrt v * x) ^ 2 ≤ (Ng ^ (-1 + -max a₀ 0)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hv0]
    calc v * x ^ 2 ≤ Δ * Ng := mul_le_mul hvΔ hxN (sq_nonneg _) hΔ0
      _ ≤ Ng ^ (-(2 * AF + 36)) * Ng := mul_le_mul_of_nonneg_right hΔM hN0.le
      _ = Ng ^ (-(2 * AF + 36) + 1) := by rw [Real.rpow_add hN0, Real.rpow_one]
      _ ≤ Ng ^ ((-1 + -max a₀ 0) + (-1 + -max a₀ 0)) :=
          Real.rpow_le_rpow_of_exponent_le hNg (by linarith)
      _ = _ := by rw [Real.rpow_add hN0]; ring
  exact (pow_le_pow_iff_left₀ (by positivity) hQ0 two_ne_zero).1 hsq

/-- The two conditional variances of the components against the bracket: from the frozen second
moments, the shift of the gradients over the step and `v ≤ βΔ`. -/
private theorem noise_var_le {e₁ e₂ v Δ β S₁ S₂ S₁' S₂' d K B : ℝ}
    (h₁ : e₁ ≤ 2 * v * S₁' + 2 * K ^ 2 * v ^ 2 * d ^ 2)
    (h₂ : e₂ ≤ 2 * v * S₂' + 2 * K ^ 2 * v ^ 2 * d ^ 2)
    (hS₁ : S₁' ≤ 2 * S₁ + 2 * d * (K * Δ) ^ 2) (hS₂ : S₂' ≤ 2 * S₂ + 2 * d * (K * Δ) ^ 2)
    (hS : 0 ≤ S₁ + S₂) (hbr : β * (S₁ + S₂) ≤ B)
    (hv0 : 0 ≤ v) (hvβ : v ≤ β * Δ) (hvΔ : v ≤ Δ) (hΔ1 : Δ ≤ 1) (hd1 : 1 ≤ d) :
    e₁ + e₂ ≤ 4 * Δ * B + 12 * d ^ 2 * K ^ 2 * Δ ^ 2 := by
  have hΔ0 : 0 ≤ Δ := hv0.trans hvΔ
  have h3 : 2 * v * (S₁' + S₂') ≤ 2 * v * (2 * (S₁ + S₂) + 4 * d * (K * Δ) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : v * (S₁ + S₂) ≤ Δ * B := by
    calc v * (S₁ + S₂) ≤ β * Δ * (S₁ + S₂) := mul_le_mul_of_nonneg_right hvβ hS
      _ = Δ * (β * (S₁ + S₂)) := by ring
      _ ≤ Δ * B := mul_le_mul_of_nonneg_left hbr hΔ0
  have hKΔ : 0 ≤ (K * Δ) ^ 2 := sq_nonneg _
  have h5 : v * d * (K * Δ) ^ 2 ≤ d ^ 2 * K ^ 2 * Δ ^ 2 := by
    have hv1 : v ≤ 1 := hvΔ.trans hΔ1
    have : v * d ≤ d ^ 2 := by nlinarith
    calc v * d * (K * Δ) ^ 2 ≤ d ^ 2 * (K * Δ) ^ 2 := mul_le_mul_of_nonneg_right this hKΔ
      _ = d ^ 2 * K ^ 2 * Δ ^ 2 := by ring
  have h6 : K ^ 2 * v ^ 2 * d ^ 2 ≤ d ^ 2 * K ^ 2 * Δ ^ 2 := by
    have : v ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ hv0 hvΔ 2
    calc K ^ 2 * v ^ 2 * d ^ 2 = (K ^ 2 * d ^ 2) * v ^ 2 := by ring
      _ ≤ (K ^ 2 * d ^ 2) * Δ ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = d ^ 2 * K ^ 2 * Δ ^ 2 := by ring
  nlinarith

end Sizes

/-! ### The noise of a bilinear entry -/

/-- (32.5) [growth:noise] on the grid: one step of `v^T G v'` for real inputs of norm at most one
known at the start node. -/
theorem growth_noise (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (aH D : ℝ) :
    ∃ Cs C' : ℝ, 0 < Cs ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (v v' : GridSpace (Site l) n Ωs → Site l → ℂ) (j : ℕ),
      RunHyps r gp aH Ng N0 AF D → Measurable[gridPast r.k₀] v → Measurable[gridPast r.k₀] v' →
      (∀ ω x, (v ω x).im = 0 ∧ (v' ω x).im = 0) →
      (∀ ω, ∑ x, ‖v ω x‖ ^ 2 ≤ 1 ∧ ∑ x, ‖v' ω x‖ ^ 2 ≤ 1) →
      let μ := gridMeasure P
      let g : ℕ → GridSpace (Site l) n Ωs → ℂ := fun i ω => v ω ⬝ᵥ ((r.dat ω i).G *ᵥ v' ω)
      let dt := r.t (j + 1) - r.t j
      let rem := r.g.stepVarN r.γ (r.k₀ + j) ^ (3 / 2 : ℝ) * ((l : ℝ) ^ 2) ^ C'
      let RR : GridSpace (Site l) n Ωs → ℝ := fun ω =>
        Rq (r.dat ω j) (v ω) * Rq (r.dat ω j) (v' ω)
      let A := {ω : GridSpace (Site l) n Ωs | (r.st ω j).1 = true ∧
        (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)}
      let mg := μ[A.indicator (fun ω => g (j + 1) ω - g j ω) | gridPast (r.k₀ + j)]
      ∀ᵐ ω ∂μ, ω ∈ A →
        ‖mg ω‖ ≤ Cs * √r.γ * √(RR ω) * dt + rem * √(RR ω) ∧
        μ[A.indicator (fun ω => ‖g (j + 1) ω - g j ω - mg ω‖ ^ 2) | gridPast (r.k₀ + j)] ω ≤
          Cs * r.γ * √(Fq (r.dat ω j) (v ω) * Fq (r.dat ω j) (v' ω)) * dt + rem * RR ω := by
  classical
  obtain ⟨CV, hCV, hsup⟩ := resp_supNorm gp.q gp.KV gp.K40 ⟨hgp.1.le, hgp.2.1⟩
  obtain ⟨c, hc, a₀, a, C, hcap⟩ := noise_caps gp.q ⟨hgp.1.le, hgp.2.1⟩ aH
  obtain ⟨_cD, _hcD, _a₀D, _aD, _CD, hdc⟩ := dynamics_caps gp.q ⟨hgp.1.le, hgp.2.1⟩ aH
  have hq : 0 ≤ gp.q ∧ gp.q < 1 := ⟨hgp.1.le, hgp.2.1⟩
  set C₁ : ℝ := 3 * max C 1 with hC₁
  set a₁ : ℝ := max a 0 + 3 with ha₁
  have hC₁1 : 1 ≤ C₁ := by rw [hC₁]; linarith [le_max_right C 1]
  have ha₁0 : 0 ≤ a₁ := by rw [ha₁]; linarith [le_max_right a 0]
  set Cs : ℝ := max (CV * gp.J + 1) (4 / (1 - gp.q) ^ 2 + 1) with hCs
  have hCs0 : 0 < Cs := by
    have : 0 ≤ 4 / (1 - gp.q) ^ 2 := by positivity
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  refine ⟨Cs, 0, hCs0, max a₀ 0 + a₁ + 1, fun AF hAF => ?_⟩
  refine ⟨max (max 2 (1 / c)) (12 * C₁ ^ 2 + 12 * C₁), ?_⟩
  intro l _ n Ωs _ P _ r Ng v v' j hRH hv hv' hreal hnorm μ g dt rem RR A mg
  have hRH' := hRH
  obtain ⟨hgpr, hB, hz, hBase, hGS, hE, hgn⟩ := hRH'
  obtain ⟨hγ0, hγ1, hγV, hN0, hVNg, hmesh, hx1, htrunc, hxNg⟩ := hGS
  have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    nlinarith
  have hNg1 : 1 ≤ Ng := hl1.trans hVNg
  have hAF1 : 1 ≤ AF := by
    have := le_max_right a₀ 0
    linarith
  by_cases hk : r.k₀ + j < n
  swap
  · -- after the last node nothing moves
    have hst : ∀ ω, r.dat ω (j + 1) = r.dat ω j := fun ω => by
      unfold Run.dat
      rw [noise_st_end r ω j hk, noise_t_end r j hk]
    have hge : ∀ ω, g (j + 1) ω = g j ω := fun ω =>
      show v ω ⬝ᵥ ((r.dat ω (j + 1)).G *ᵥ v' ω) = v ω ⬝ᵥ ((r.dat ω j).G *ᵥ v' ω) by
        rw [hst ω]
    have hdt : dt = 0 := show r.t (j + 1) - r.t j = 0 by rw [noise_t_end r j hk, sub_self]
    have hrem : rem = 0 := by
      change r.g.stepVarN r.γ (r.k₀ + j) ^ (3 / 2 : ℝ) * ((l : ℝ) ^ 2) ^ (0 : ℝ) = 0
      rw [show r.g.stepVarN r.γ (r.k₀ + j) = 0 by simp [GridNodes.stepVarN, hk],
        Real.zero_rpow (by norm_num), zero_mul]
    have hmg : mg = 0 := by
      change μ[A.indicator (fun ω => g (j + 1) ω - g j ω) | gridPast (r.k₀ + j)] = 0
      have : A.indicator (fun ω => g (j + 1) ω - g j ω) = 0 := by
        funext ω
        simp [hge]
      rw [this, condExp_zero]
    have hvar : μ[A.indicator (fun ω => ‖g (j + 1) ω - g j ω - mg ω‖ ^ 2) |
        gridPast (r.k₀ + j)] = 0 := by
      have : A.indicator (fun ω => ‖g (j + 1) ω - g j ω - mg ω‖ ^ 2) = 0 := by
        funext ω
        simp [hge, hmg]
      rw [this, condExp_zero]
    refine ae_of_all _ fun ω _ => ?_
    rw [hvar, hmg, hdt, hrem]
    simp
  -- one genuine step: times, step variance and sizes
  have hn1 : 1 ≤ n := by omega
  have hs0 : 0 ≤ r.t j := chain_time_nonneg _ _
  have hsV : r.t j ≤ 1 + Real.log ((l : ℝ) ^ 2) := (i9_time_le_end r.g _).trans hgn
  obtain ⟨hlt, hstepM⟩ := i9_step r.g hk
  have hdt : dt = gridTime r.g (r.k₀ + j + 1) - gridTime r.g (r.k₀ + j) := rfl
  have hΔ0 : 0 ≤ dt := by rw [hdt]; linarith
  have hΔM : dt ≤ Ng ^ (-(2 * AF + 36)) := by rw [hdt]; exact hstepM.trans hmesh
  have hΔ1 : dt ≤ 1 := hΔM.trans (Real.rpow_le_one_of_one_le_of_nonpos hNg1 (by linarith))
  have hvstep : r.g.stepVarN r.γ (r.k₀ + j) = remVar r.γ (r.t j) * (1 - Real.exp (-dt)) := by
    rw [noise_stepVar r.g r.γ hk, hdt]
    unfold remVar Run.t
    rw [show -gridTime r.g (r.k₀ + j + 1) = -gridTime r.g (r.k₀ + j) +
      -(gridTime r.g (r.k₀ + j + 1) - gridTime r.g (r.k₀ + j)) by ring, Real.exp_add]
    ring
  have hβ0 : 0 < remVar r.γ (r.t j) := mul_pos hγ0 (Real.exp_pos _)
  have hβγ : remVar r.γ (r.t j) ≤ r.γ := by
    unfold remVar
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hs0)
    nlinarith
  have he1 : 0 ≤ 1 - Real.exp (-dt) := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hΔ0)
    linarith
  have he2 : 1 - Real.exp (-dt) ≤ dt := by linarith [Real.add_one_le_exp (-dt)]
  have hv0 : 0 ≤ r.g.stepVarN r.γ (r.k₀ + j) := by rw [hvstep]; exact mul_nonneg hβ0.le he1
  have hvβ : r.g.stepVarN r.γ (r.k₀ + j) ≤ remVar r.γ (r.t j) * dt := by
    rw [hvstep]
    exact mul_le_mul_of_nonneg_left he2 hβ0.le
  have hvΔ : r.g.stepVarN r.γ (r.k₀ + j) ≤ dt := hvβ.trans (by nlinarith)
  have hβv : |r.g.stepVarN r.γ (r.k₀ + j) - remVar r.γ (r.t j) * dt| ≤ r.γ * dt ^ 2 := by
    rw [hvstep]
    have h := Real.abs_exp_sub_one_sub_id_le (x := -dt)
      (by rw [abs_neg, abs_of_nonneg hΔ0]; exact hΔ1)
    have e : remVar r.γ (r.t j) * (1 - Real.exp (-dt)) - remVar r.γ (r.t j) * dt =
        -(remVar r.γ (r.t j) * (Real.exp (-dt) - 1 - -dt)) := by ring
    rw [e, abs_neg, abs_mul, abs_of_pos hβ0]
    calc remVar r.γ (r.t j) * |Real.exp (-dt) - 1 - -dt| ≤ remVar r.γ (r.t j) * (-dt) ^ 2 :=
          mul_le_mul_of_nonneg_left h hβ0.le
      _ ≤ r.γ * dt ^ 2 := by rw [neg_sq]; exact mul_le_mul_of_nonneg_right hβγ (sq_nonneg _)
  have hrem0 : 0 ≤ rem := by
    change 0 ≤ r.g.stepVarN r.γ (r.k₀ + j) ^ (3 / 2 : ℝ) * ((l : ℝ) ^ 2) ^ (0 : ℝ)
    exact mul_nonneg (Real.rpow_nonneg hv0 _) (Real.rpow_nonneg (by linarith) _)
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := noise_card
  have hcard1 : 1 ≤ Fintype.card (Site l) := Fintype.card_pos
  have hgT := noise_gT hn1 hcard1 (by rw [hcard]; exact hVNg) hx1 hxNg htrunc
  have hNC : 12 * C₁ ^ 2 + 12 * C₁ ≤ Ng := (le_max_right _ _).trans hN0
  have hcN : 1 / c ≤ Ng := ((le_max_right 2 _).trans (le_max_left _ _)).trans hN0
  obtain ⟨hsm1, hsm2⟩ := noise_small hNg1 hl1 hVNg ha₁0 hC₁1
    (by linarith [le_max_right a₀ 0]) hΔ0 hΔM hNC
  obtain ⟨hΔr, hvr⟩ := noise_ball (a₀ := a₀) hNg1 hl1 hVNg hc hcN (by linarith)
    hΔ0 hΔM hv0 hvΔ (by linarith) hxNg
  have hVa1 : ((l : ℝ) ^ 2) ^ a₁ = ((l : ℝ) ^ 2) ^ max a 0 * ((l : ℝ) ^ 2) ^ 3 := by
    rw [ha₁, Real.rpow_add (by linarith), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hP0 : 0 ≤ ((l : ℝ) ^ 2) ^ a₁ := Real.rpow_nonneg (by linarith) _
  -- the state, the inputs and the event `A`
  set θ : GridSpace (Site l) n Ωs →
      {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ((Site l → ℂ) × (Site l → ℂ)) :=
    fun ω => (⟨r.H0 ω, hB.2 ω⟩, (v ω, v' ω)) with hθdef
  have hθ : Measurable[gridPast (r.k₀ + j)] θ := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
    exact (hB.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl).subtype_mk.prodMk
      ((hv.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl).prodMk
        (hv'.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl))
  obtain ⟨hZm, hAm, -, -⟩ := run_adapted gp aH D l n Ωs r Ng _ AF v j hRH hv
  set Φ : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ((Site l → ℂ) × (Site l → ℂ)) →
      (Site l → ℝ) × ℝ → ℂ := fun th p =>
    th.2.1 ⬝ᵥ (stateG' th.1.val r.E r.γ p *ᵥ th.2.2) with hΦdef
  have hΦm : Measurable fun p :
      ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × ((Site l → ℂ) × (Site l → ℂ))) ×
        ((Site l → ℝ) × ℝ) => Φ p.1 p.2 := by
    have hGm := (rootField_smooth' (l := l) r.E r.γ hγ0).2.2
    have hpr : Measurable fun p :
        ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × ((Site l → ℂ) × (Site l → ℂ))) ×
          ((Site l → ℝ) × ℝ) => (p.1.1, p.2) := measurable_fst.fst.prodMk measurable_snd
    have h1 := hGm.comp hpr
    simp only [hΦdef, dotProduct, mulVec]
    refine Finset.measurable_sum _ fun a _ => ?_
    refine Measurable.mul ?_ (Finset.measurable_sum _ fun b _ => ?_)
    · exact (measurable_pi_apply a).comp measurable_fst.snd.fst
    · exact (h1.eval_matrix).mul ((measurable_pi_apply b).comp measurable_fst.snd.snd)
  set K : GridSpace (Site l) n Ωs → ℝ := fun ω =>
    C₁ * ((l : ℝ) ^ 2) ^ a₁ * Real.sqrt (RR ω) with hKdef
  have hfacts : ∀ ω ∈ A,
      (r.st ω j).2 ∈ respGuardSet' (r.H0 ω) r.E r.γ gp.q gp.J gp.Ac gp.KV gp.K40
        ((l : ℝ) ^ 2) 40 r.g (r.k₀ + j) ∧
      (∀ L : ℂ →L[ℝ] ℝ, ‖L‖ ≤ 1 →
        JointCap (fun p => L (Φ (θ ω) p)) ((r.st ω j).2) (r.t j)
          (c * ((l : ℝ) ^ 2) ^ (-a₀)) (K ω)) ∧
      RR ω ≤ (l : ℝ) ^ 2 * r.γ * Real.sqrt (Fq (r.dat ω j) (v ω) * Fq (r.dat ω j) (v' ω)) ∧
      Real.sqrt (RR ω) ≤ ((l : ℝ) ^ 2) ^ 3 := by
    intro ω hω
    have hω' : (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) := hω
    have hg : (r.st ω j).2 ∈ respGuardSet' (r.H0 ω) r.E r.γ gp.q gp.J gp.Ac gp.KV gp.K40
        ((l : ℝ) ^ 2) 40 r.g (r.k₀ + j) := by
      rw [← hgpr]
      exact hω'.2
    have hcp : CappedPt (r.H0 ω) r.E r.γ gp.q ((l : ℝ) ^ 2) ((r.st ω j).2) (r.t j) :=
      ⟨hg.1, hg.2.1.1, hg.2.2⟩
    obtain ⟨-, -, hM4a, hM4b⟩ := hdc l (r.H0 ω) r.E r.γ ((l : ℝ) ^ 2) (r.t j) ((r.st ω j).2)
      (v ω) (hBase ω) hE hγ0 hγ1 hl1 hγV le_rfl hs0 hsV hcp
    obtain ⟨-, -, hM4a', hM4b'⟩ := hdc l (r.H0 ω) r.E r.γ ((l : ℝ) ^ 2) (r.t j) ((r.st ω j).2)
      (v' ω) (hBase ω) hE hγ0 hγ1 hl1 hγV le_rfl hs0 hsV hcp
    have hM4a1 : ∀ x, ‖((r.dat ω j).G *ᵥ v ω) x‖ ^ 2 ≤
        Real.exp 1 * ((l : ℝ) ^ 2) ^ 3 * Rq (r.dat ω j) (v ω) := hM4a
    have hM4a2 : ∀ x, ‖((r.dat ω j).G *ᵥ v' ω) x‖ ^ 2 ≤
        Real.exp 1 * ((l : ℝ) ^ 2) ^ 3 * Rq (r.dat ω j) (v' ω) := hM4a'
    have hM4b1 : Rq (r.dat ω j) (v ω) ^ 2 ≤ (l : ℝ) ^ 2 * r.γ * Fq (r.dat ω j) (v ω) := hM4b
    have hM4b2 : Rq (r.dat ω j) (v' ω) ^ 2 ≤ (l : ℝ) ^ 2 * r.γ * Fq (r.dat ω j) (v' ω) :=
      hM4b'
    have hR0 : 0 ≤ Rq (r.dat ω j) (v ω) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hR0' : 0 ≤ Rq (r.dat ω j) (v' ω) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    obtain ⟨hm, hβ, hν, -, -⟩ := dynGenR_state (r.H0 ω) r.E r.γ ((r.st ω j).2) (r.t j)
      (hB.2 ω) hγ0 hg.1
    have hy : ∀ a, 0 < (r.dat ω j).y a := fun a => hν.2.2 a
    have hm' : 0 < (r.dat ω j).m := hm
    have hβ' : 0 < (r.dat ω j).β := hβ
    have hmass : ∀ a, 0 ≤ (r.dat ω j).mass a := fun a =>
      mul_nonneg (div_pos hβ' hm').le (sq_nonneg _)
    have hF0 : ∀ u : Site l → ℂ, 0 ≤ Fq (r.dat ω j) u := fun u =>
      Finset.sum_nonneg fun a _ => div_nonneg (pow_nonneg (norm_nonneg _) _) (hmass a)
    have hRle : Rq (r.dat ω j) (v ω) ≤ ((l : ℝ) ^ 2) ^ 3 :=
      noise_Rq_le (r.dat ω j) hgp.1.le hgp.2.1.le hβ' hy hg.2.1.1 hg.2.2 le_rfl (v ω) (hnorm ω).1
    have hRle' : Rq (r.dat ω j) (v' ω) ≤ ((l : ℝ) ^ 2) ^ 3 :=
      noise_Rq_le (r.dat ω j) hgp.1.le hgp.2.1.le hβ' hy hg.2.1.1 hg.2.2 le_rfl (v' ω)
        (hnorm ω).2
    have hRRdef : RR ω = Rq (r.dat ω j) (v ω) * Rq (r.dat ω j) (v' ω) := rfl
    have hRR0 : 0 ≤ RR ω := by rw [hRRdef]; exact mul_nonneg hR0 hR0'
    set W := Real.sqrt (Real.exp 1 * ((l : ℝ) ^ 2) ^ 3 * Rq (r.dat ω j) (v ω)) with hW
    set W' := Real.sqrt (Real.exp 1 * ((l : ℝ) ^ 2) ^ 3 * Rq (r.dat ω j) (v' ω)) with hW'
    have hXc : (0 : ℝ) ≤ Real.exp 1 * ((l : ℝ) ^ 2) ^ 3 := by positivity
    have hWW : W * W' = Real.exp 1 * ((l : ℝ) ^ 2) ^ 3 * Real.sqrt (RR ω) := by
      have h2 : Real.exp 1 * ((l : ℝ) ^ 2) ^ 3 * Rq (r.dat ω j) (v ω) *
          (Real.exp 1 * ((l : ℝ) ^ 2) ^ 3 * Rq (r.dat ω j) (v' ω)) =
          (Real.exp 1 * ((l : ℝ) ^ 2) ^ 3) ^ 2 * RR ω := by rw [hRRdef]; ring
      rw [hW, hW', ← Real.sqrt_mul (mul_nonneg hXc hR0), h2, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hXc]
    refine ⟨hg, fun L hL => ?_, ?_, ?_⟩
    · have hJ := hcap l (r.H0 ω) r.E r.γ ((l : ℝ) ^ 2) (r.t j) ((r.st ω j).2) (v ω) (v' ω) W W'
        (hBase ω) hE hγ0 hγ1 hl1 hγV le_rfl hs0 hsV hcp (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _) (fun b => Real.le_sqrt_of_sq_le (hM4a1 b))
        (fun b => Real.le_sqrt_of_sq_le (hM4a2 b)) L hL
      have hKle : C * ((l : ℝ) ^ 2) ^ a * (W * W') ≤ K ω := by
        have he3 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9).le.trans (by norm_num)
        have hPa : ((l : ℝ) ^ 2) ^ a ≤ ((l : ℝ) ^ 2) ^ max a 0 :=
          Real.rpow_le_rpow_of_exponent_le hl1 (le_max_left _ _)
        have hPa0 : 0 ≤ ((l : ℝ) ^ 2) ^ a := Real.rpow_nonneg (by linarith) _
        have hCP : C * ((l : ℝ) ^ 2) ^ a ≤ max C 1 * ((l : ℝ) ^ 2) ^ max a 0 :=
          mul_le_mul (le_max_left _ _) hPa hPa0 (zero_le_one.trans (le_max_right C 1))
        have hW0 : 0 ≤ W * W' := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have h1 : W * W' ≤ 3 * ((l : ℝ) ^ 2) ^ 3 * Real.sqrt (RR ω) := by
          rw [hWW]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he3 (by positivity))
            (Real.sqrt_nonneg _)
        have h2 : 0 ≤ max C 1 * ((l : ℝ) ^ 2) ^ max a 0 :=
          mul_nonneg (zero_le_one.trans (le_max_right C 1)) (Real.rpow_nonneg (by linarith) _)
        refine (mul_le_mul hCP h1 hW0 h2).trans (le_of_eq ?_)
        rw [hKdef]
        simp only
        rw [hVa1, hC₁]
        ring
      exact fun Z' s' h1 h2 => ⟨(hJ Z' s' h1 h2).1,
        fun i hi => ((hJ Z' s' h1 h2).2 i hi).trans hKle⟩
    · have hF := hF0 (v ω)
      have hF' := hF0 (v' ω)
      have hVγ : 0 ≤ (l : ℝ) ^ 2 * r.γ := mul_nonneg (by positivity) hγ0.le
      have h1 : RR ω ^ 2 ≤ ((l : ℝ) ^ 2 * r.γ) ^ 2 *
          (Fq (r.dat ω j) (v ω) * Fq (r.dat ω j) (v' ω)) := by
        rw [hRRdef, mul_pow]
        refine (mul_le_mul hM4b1 hM4b2 (sq_nonneg _) (mul_nonneg hVγ hF)).trans (le_of_eq ?_)
        ring
      have h2 := Real.le_sqrt_of_sq_le h1
      rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hVγ] at h2
    · have h1 : RR ω ≤ (((l : ℝ) ^ 2) ^ 3) ^ 2 := by
        rw [hRRdef, sq]
        exact mul_le_mul hRle hRle' hR0' (by positivity)
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity)] at h2
  have hreN : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      simpa using Complex.abs_re_le_norm z
  have himN : ‖Complex.imCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      simpa using Complex.abs_im_le_norm z
  have ht : r.t j + dt = r.t (j + 1) := show r.t j + (r.t (j + 1) - r.t j) = _ by ring
  have hDg : ∀ ω ∈ A, g (j + 1) ω - g j ω =
      Φ (θ ω) ((r.st ω j).2 + (if ω.2.1 ⟨r.k₀ + j, hk⟩ ∈ gaussFreezeSet r.x then
        Real.sqrt (r.g.stepVarN r.γ (r.k₀ + j)) • ω.2.1 ⟨r.k₀ + j, hk⟩ else 0), r.t j + dt) -
      Φ (θ ω) ((r.st ω j).2, r.t j) := by
    intro ω hω
    have hω' : (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) := hω
    change v ω ⬝ᵥ ((r.dat ω (j + 1)).G *ᵥ v' ω) - v ω ⬝ᵥ ((r.dat ω j).G *ᵥ v' ω) = _
    unfold Run.dat
    rw [noise_st_succ r ω j hk hω'.1 hω'.2, ht]
    rfl
  have hKb : ∀ ω ∈ A, K ω ≤ C₁ * ((l : ℝ) ^ 2) ^ a₁ * ((l : ℝ) ^ 2) ^ 3 := fun ω hω =>
    mul_le_mul_of_nonneg_left (hfacts ω hω).2.2.2
      (mul_nonneg (zero_le_one.trans hC₁1) hP0)
  -- the frozen step for both components
  have hcore : ∀ L : ℂ →L[ℝ] ℝ, ‖L‖ ≤ 1 →
      Integrable (A.indicator (fun ω => L (g (j + 1) ω - g j ω))) μ ∧
      Integrable (A.indicator (fun ω => (L (g (j + 1) ω - g j ω) -
        μ[A.indicator (fun ω => L (g (j + 1) ω - g j ω)) | gridPast (r.k₀ + j)] ω) ^ 2)) μ ∧
      ∀ᵐ ω ∂μ, ω ∈ A →
        |μ[A.indicator (fun ω => L (g (j + 1) ω - g j ω)) | gridPast (r.k₀ + j)] ω -
            (dt * deriv (fun t => L (Φ (θ ω) ((r.st ω j).2, t))) (r.t j) +
              r.g.stepVarN r.γ (r.k₀ + j) / 2 *
                laplacianAt (fun Z' => L (Φ (θ ω) (Z', r.t j))) ((r.st ω j).2))| ≤
          K ω * (dt ^ 2 + r.g.stepVarN r.γ (r.k₀ + j) * (Fintype.card (Site l) : ℝ) * dt / 2 +
            ((Fintype.card (Site l) : ℝ) ^ (3 / 2 : ℝ) *
              r.g.stepVarN r.γ (r.k₀ + j) ^ (3 / 2 : ℝ) / 2 +
              r.g.stepVarN r.γ (r.k₀ + j) * gaussTail (Fintype.card (Site l)) r.x)) ∧
        μ[A.indicator (fun ω => (L (g (j + 1) ω - g j ω) -
            μ[A.indicator (fun ω => L (g (j + 1) ω - g j ω)) | gridPast (r.k₀ + j)] ω) ^ 2) |
              gridPast (r.k₀ + j)] ω ≤
          2 * r.g.stepVarN r.γ (r.k₀ + j) *
              (∑ y, (fderiv ℝ (fun Z' => L (Φ (θ ω) (Z', r.t j + dt))) ((r.st ω j).2)
                (Pi.single y 1)) ^ 2) +
            2 * K ω ^ 2 * r.g.stepVarN r.γ (r.k₀ + j) ^ 2 * (Fintype.card (Site l) : ℝ) ^ 2 := by
    intro L hL
    exact noise_core P ⟨r.k₀ + j, hk⟩ θ hθ (fun ω => (r.st ω j).2) hZm A hAm
      (fun th p => L (Φ th p)) (L.measurable.comp hΦm) hΔ0 hv0 hx1 hΔr hvr K
      (fun ω hω => (hfacts ω hω).2.1 L hL) hKb (fun ω => L (g (j + 1) ω - g j ω))
      (fun ω hω => by rw [hDg ω hω, map_sub])
  obtain ⟨hIre, hI2re, hre⟩ := hcore Complex.reCLM hreN
  obtain ⟨hIim, hI2im, him⟩ := hcore Complex.imCLM himN
  -- the complex increment
  set f : GridSpace (Site l) n Ωs → ℂ := A.indicator (fun ω => g (j + 1) ω - g j ω) with hfdef
  have hLf : ∀ L : ℂ →L[ℝ] ℝ, ⇑L ∘ f = A.indicator (fun ω => L (g (j + 1) ω - g j ω)) := by
    intro L
    funext ω
    by_cases hω : ω ∈ A
    · simp [hfdef, Set.indicator_of_mem hω]
    · simp [hfdef, Set.indicator_of_notMem hω]
  have hfi : Integrable f μ := by
    have e : f = fun ω => ((A.indicator (fun ω => Complex.reCLM (g (j + 1) ω - g j ω)) ω : ℝ) : ℂ) +
        Complex.I * ((A.indicator (fun ω => Complex.imCLM (g (j + 1) ω - g j ω)) ω : ℝ) : ℂ) := by
      funext ω
      have h1 := congrFun (hLf Complex.reCLM) ω
      have h2 := congrFun (hLf Complex.imCLM) ω
      rw [← h1, ← h2, mul_comm]
      exact (Complex.re_add_im (f ω)).symm
    rw [e]
    exact hIre.ofReal.add (hIim.ofReal.const_mul _)
  have hmgL : ∀ L : ℂ →L[ℝ] ℝ, ∀ᵐ ω ∂μ, L (mg ω) =
      μ[A.indicator (fun ω => L (g (j + 1) ω - g j ω)) | gridPast (r.k₀ + j)] ω := by
    intro L
    have h := L.comp_condExp_comm (m := gridPast (r.k₀ + j)) hfi
    rw [hLf L] at h
    exact h
  have hsqsum : ∀ ω, ω ∈ A → ∀ z : ℂ, ‖g (j + 1) ω - g j ω - z‖ ^ 2 =
      (Complex.reCLM (g (j + 1) ω - g j ω) - Complex.reCLM z) ^ 2 +
        (Complex.imCLM (g (j + 1) ω - g j ω) - Complex.imCLM z) ^ 2 := by
    intro ω _ z
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.sub_re, Complex.sub_im]
    ring
  have hvarsplit : μ[A.indicator (fun ω => ‖g (j + 1) ω - g j ω - mg ω‖ ^ 2) |
      gridPast (r.k₀ + j)] =ᵐ[μ]
      μ[A.indicator (fun ω => (Complex.reCLM (g (j + 1) ω - g j ω) -
          μ[A.indicator (fun ω => Complex.reCLM (g (j + 1) ω - g j ω)) |
            gridPast (r.k₀ + j)] ω) ^ 2) | gridPast (r.k₀ + j)] +
      μ[A.indicator (fun ω => (Complex.imCLM (g (j + 1) ω - g j ω) -
          μ[A.indicator (fun ω => Complex.imCLM (g (j + 1) ω - g j ω)) |
            gridPast (r.k₀ + j)] ω) ^ 2) | gridPast (r.k₀ + j)] := by
    refine (condExp_congr_ae (m := gridPast (r.k₀ + j)) ?_).trans
      (condExp_add hI2re hI2im (gridPast (r.k₀ + j)))
    filter_upwards [hmgL Complex.reCLM, hmgL Complex.imCLM] with ω h1 h2
    by_cases hω : ω ∈ A
    · rw [Pi.add_apply, Set.indicator_of_mem hω, Set.indicator_of_mem hω,
        Set.indicator_of_mem hω, hsqsum ω hω, h1, h2]
    · simp [Set.indicator_of_notMem hω]
  filter_upwards [hre, him, hmgL Complex.reCLM, hmgL Complex.imCLM, hvarsplit] with
    ω h1 h2 h3 h4 h5 hωA
  obtain ⟨hRm, hRv⟩ := h1 hωA
  obtain ⟨hIm, hIv⟩ := h2 hωA
  obtain ⟨hg, hJ, hRRF, hsR⟩ := hfacts ω hωA
  have jre := hJ Complex.reCLM hreN
  have jim := hJ Complex.imCLM himN
  have hr00 : (0 : ℝ) ≤ c * ((l : ℝ) ^ 2) ^ (-a₀) := hΔ0.trans hΔr
  obtain ⟨-, -, -, cR4, cR5⟩ := jointCap_step _ _ _ _ _ dt 0 jre hΔ0 hΔr hr00
  obtain ⟨-, -, -, cI4, cI5⟩ := jointCap_step _ _ _ _ _ dt 0 jim hΔ0 hΔr hr00
  have hlR := noise_lap_le ((cR5 _ (Metric.mem_closedBall_self le_rfl)).2 2 (by simp))
  have hlI := noise_lap_le ((cI5 _ (Metric.mem_closedBall_self le_rfl)).2 2 (by simp))
  have hK0 : 0 ≤ K ω := mul_nonneg (mul_nonneg (zero_le_one.trans hC₁1) hP0) (Real.sqrt_nonneg _)
  obtain ⟨hgen, hbr⟩ := noise_gen (r.H0 ω) r.E r.γ ((r.st ω j).2) (r.t j) (hB.2 ω) hγ0 hg.1
    (v ω) (v' ω) (fun x => (hreal ω x).1)
  have hbrk := noise_bracket (r.H0 ω) r.E r.γ ((r.st ω j).2) (r.t j) (hB.2 ω) hγ0 hg.1
    hq hg.2.1.1 (v ω) (v' ω)
  have hg8 := i9_guard_order (r.H0 ω) r.E r.γ gp.q gp.J gp.Ac gp.KV gp.K40 ((l : ℝ) ^ 2) hγ0
    r.g (r.k₀ + j) hg
  obtain ⟨hm, hβ, hν, hGinv, -⟩ := dynGenR_state (r.H0 ω) r.E r.γ ((r.st ω j).2) (r.t j)
    (hB.2 ω) hγ0 hg.1
  obtain ⟨hHh, hHr⟩ := dynGenR_ham (r.H0 ω) (hB.2 ω) ((r.st ω j).2)
  obtain ⟨-, t₁, t₂, ht₂, htsum, htv, hVc⟩ := hsup l (respHam' (r.H0 ω) ((r.st ω j).2)) r.E gp.J
    gp.Ac (stateData' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)) hHh hHr hβ hm hgp.2.2.1 hν hGinv
    hg8.2.1
  have hdd : stateData' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j) = r.dat ω j := rfl
  rw [hdd] at hgen hbr hbrk htsum htv hVc
  set d := r.dat ω j with hd
  have hdm : d.m = 1 / r.γ := rfl
  have ht2le : t₂ ≤ CV * gp.J * Real.sqrt r.γ := by
    have ht10 : 0 ≤ t₁ := (norm_nonneg (d.v 0)).trans (htv 0)
    have e : CV * gp.J / Real.sqrt d.m = CV * gp.J * Real.sqrt r.γ := by
      rw [hdm, one_div, Real.sqrt_inv, div_inv_eq_mul]
    rw [e] at htsum
    linarith
  have hsγ : 0 ≤ Real.sqrt r.γ := Real.sqrt_nonneg _
  have hsR0 : 0 ≤ Real.sqrt (RR ω) := Real.sqrt_nonneg _
  have hRRm : RR ω = Rq d (v ω) * Rq d (v' ω) := rfl
  have hRq0 : ∀ u : Site l → ℂ, 0 ≤ Rq d u := fun u => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsRR : Real.sqrt (RR ω) = Real.sqrt (Rq d (v ω)) * Real.sqrt (Rq d (v' ω)) := by
    rw [hRRm, Real.sqrt_mul (hRq0 _)]
  -- the generator
  set G : ℂ := ((Rmat d * d.G) *ᵥ v ω) ⬝ᵥ (d.Vc *ᵥ ((Rmat d * d.G) *ᵥ v' ω)) with hGdef
  have hGle : ‖G‖ ≤ CV * gp.J * Real.sqrt r.γ * Real.sqrt (RR ω) := by
    refine (noise_drift d ht₂ hVc (v ω) (v' ω)).trans ?_
    rw [hsRR]
    exact mul_le_mul_of_nonneg_right ht2le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  set gR := genAt (r.H0 ω) r.E r.γ (fun d => (v ω ⬝ᵥ (d.G *ᵥ v' ω)).re) ((r.st ω j).2) (r.t j)
    with hgR
  set gI := genAt (r.H0 ω) r.E r.γ (fun d => (v ω ⬝ᵥ (d.G *ᵥ v' ω)).im) ((r.st ω j).2) (r.t j)
    with hgI
  have hGre : G.re = gR := by
    rw [← hgen]
    simp
  have hGim : G.im = gI := by
    rw [← hgen]
    simp
  have hmeanR : ∀ (m gval dv lap : ℝ),
      |m - (dt * dv + r.g.stepVarN r.γ (r.k₀ + j) / 2 * lap)| ≤
        K ω * (dt ^ 2 + r.g.stepVarN r.γ (r.k₀ + j) * (Fintype.card (Site l) : ℝ) * dt / 2 +
          ((Fintype.card (Site l) : ℝ) ^ (3 / 2 : ℝ) *
            r.g.stepVarN r.γ (r.k₀ + j) ^ (3 / 2 : ℝ) / 2 +
            r.g.stepVarN r.γ (r.k₀ + j) * gaussTail (Fintype.card (Site l)) r.x)) →
      gval = dv + remVar r.γ (r.t j) / 2 * lap →
      |lap| ≤ (Fintype.card (Site l) : ℝ) * K ω →
      |m - dt * gval| ≤ 6 * K ω * dt * Ng ^ (-(AF + 5)) := by
    intro m gval dv lap hm1 hgv hlap
    have e : m - dt * gval = (m - (dt * dv + r.g.stepVarN r.γ (r.k₀ + j) / 2 * lap)) +
        (r.g.stepVarN r.γ (r.k₀ + j) - remVar r.γ (r.t j) * dt) / 2 * lap := by
      rw [hgv]
      ring
    have h2 : |(r.g.stepVarN r.γ (r.k₀ + j) - remVar r.γ (r.t j) * dt) / 2 * lap| ≤
        |r.g.stepVarN r.γ (r.k₀ + j) - remVar r.γ (r.t j) * dt| / 2 *
          ((Fintype.card (Site l) : ℝ) * K ω) := by
      rw [abs_mul, abs_div, abs_two]
      exact mul_le_mul_of_nonneg_left hlap (by positivity)
    have h3 := noise_err (K := K ω) hNg1 (by linarith) hΔ0 hΔM hv0 hvΔ hβv hγ1
      (d := (Fintype.card (Site l) : ℝ)) (by exact_mod_cast hcard1) (by rw [hcard]; exact hVNg)
      hgT hK0
    rw [e]
    exact (abs_add_le _ _).trans ((add_le_add hm1 h2).trans h3)
  have hRm' := hmeanR _ gR _ _ hRm (show gR = _ from rfl) hlR
  have hIm' := hmeanR _ gI _ _ hIm (show gI = _ from rfl) hlI
  have hmeanC : ‖mg ω - (dt : ℂ) * G‖ ≤ 12 * K ω * dt * Ng ^ (-(AF + 5)) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have e1 : (mg ω - (dt : ℂ) * G).re = Complex.reCLM (mg ω) - dt * gR := by
      simp [hGre]
    have e2 : (mg ω - (dt : ℂ) * G).im = Complex.imCLM (mg ω) - dt * gI := by
      simp [hGim]
    rw [e1, e2, h3, h4]
    linarith
  refine ⟨?_, ?_⟩
  · -- the mean
    have herr : 12 * K ω * Ng ^ (-(AF + 5)) ≤ Real.sqrt r.γ * Real.sqrt (RR ω) := by
      have hsγV : 1 ≤ Real.sqrt r.γ * Real.sqrt ((l : ℝ) ^ 2) := by
        rw [← Real.sqrt_mul hγ0.le]
        refine Real.one_le_sqrt.2 ?_
        have := (div_le_iff₀ hγ0).1 hγV
        linarith
      have hsV0 : 0 < Real.sqrt ((l : ℝ) ^ 2) := Real.sqrt_pos.2 (by linarith)
      have hX : 12 * C₁ * ((l : ℝ) ^ 2) ^ a₁ * Ng ^ (-(AF + 5)) ≤ Real.sqrt r.γ := by
        refine le_of_mul_le_mul_right ?_ hsV0
        calc 12 * C₁ * ((l : ℝ) ^ 2) ^ a₁ * Ng ^ (-(AF + 5)) * Real.sqrt ((l : ℝ) ^ 2) =
              12 * C₁ * ((l : ℝ) ^ 2) ^ a₁ * Real.sqrt ((l : ℝ) ^ 2) * Ng ^ (-(AF + 5)) := by
              ring
          _ ≤ 1 := hsm1
          _ ≤ _ := hsγV
      calc 12 * K ω * Ng ^ (-(AF + 5)) =
            (12 * C₁ * ((l : ℝ) ^ 2) ^ a₁ * Ng ^ (-(AF + 5))) * Real.sqrt (RR ω) := by
            rw [hKdef]
            ring
        _ ≤ Real.sqrt r.γ * Real.sqrt (RR ω) := mul_le_mul_of_nonneg_right hX hsR0
    have h6 : ‖mg ω - (dt : ℂ) * G‖ ≤ dt * (Real.sqrt r.γ * Real.sqrt (RR ω)) := by
      refine hmeanC.trans ?_
      calc 12 * K ω * dt * Ng ^ (-(AF + 5)) = dt * (12 * K ω * Ng ^ (-(AF + 5))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left herr hΔ0
    have h7 : ‖(dt : ℂ) * G‖ ≤ dt * (CV * gp.J * Real.sqrt r.γ * Real.sqrt (RR ω)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔ0]
      exact mul_le_mul_of_nonneg_left hGle hΔ0
    have h8 : ‖mg ω‖ ≤ (CV * gp.J + 1) * Real.sqrt r.γ * Real.sqrt (RR ω) * dt := by
      have h9 := norm_add_le (mg ω - (dt : ℂ) * G) ((dt : ℂ) * G)
      rw [sub_add_cancel] at h9
      linear_combination h9 + h6 + h7
    have h10 : (CV * gp.J + 1) * Real.sqrt r.γ * Real.sqrt (RR ω) * dt ≤
        Cs * Real.sqrt r.γ * Real.sqrt (RR ω) * dt := by
      gcongr
      exact le_max_left _ _
    have h11 : 0 ≤ rem * Real.sqrt (RR ω) := mul_nonneg hrem0 hsR0
    linarith
  · -- the variance
    set e₁ := μ[A.indicator (fun ω => (Complex.reCLM (g (j + 1) ω - g j ω) -
        μ[A.indicator (fun ω => Complex.reCLM (g (j + 1) ω - g j ω)) |
          gridPast (r.k₀ + j)] ω) ^ 2) | gridPast (r.k₀ + j)] ω with he₁
    set FF := Real.sqrt (Fq d (v ω) * Fq d (v' ω)) with hFF
    have hFF0 : 0 ≤ FF := Real.sqrt_nonneg _
    have hbr1 : bracketAt (r.H0 ω) r.E r.γ (fun d => (v ω ⬝ᵥ (d.G *ᵥ v' ω)).re) ((r.st ω j).2)
          (r.t j) +
        bracketAt (r.H0 ω) r.E r.γ (fun d => (v ω ⬝ᵥ (d.G *ᵥ v' ω)).im) ((r.st ω j).2)
          (r.t j) ≤ r.γ * FF / (1 - gp.q) ^ 2 := by
      rw [hbr]
      refine (mul_le_mul_of_nonneg_left hbrk (sq_nonneg _)).trans (le_of_eq ?_)
      rw [hdm]
      have := hγ0.ne'
      field_simp
    have hSR := noise_grad_shift _ _ cR4
    have hSI := noise_grad_shift _ _ cI4
    have hvar := noise_var_le (β := remVar r.γ (r.t j)) (B := r.γ * FF / (1 - gp.q) ^ 2)
      (Δ := dt) (v := r.g.stepVarN r.γ (r.k₀ + j)) (d := (Fintype.card (Site l) : ℝ))
      (K := K ω) hRv hIv hSR hSI
      (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (by rw [mul_add]; exact hbr1) hv0 hvβ hvΔ hΔ1 (by exact_mod_cast hcard1)
    have hK2 : 12 * (Fintype.card (Site l) : ℝ) ^ 2 * K ω ^ 2 * dt ^ 2 ≤ r.γ * FF * dt := by
      rw [hcard]
      have hsq : K ω ^ 2 = C₁ ^ 2 * (((l : ℝ) ^ 2) ^ a₁) ^ 2 * RR ω := by
        have hRR0 : 0 ≤ RR ω := by rw [hRRm]; exact mul_nonneg (hRq0 _) (hRq0 _)
        rw [hKdef]
        simp only
        rw [mul_pow, mul_pow, Real.sq_sqrt hRR0]
      have hγF : 0 ≤ r.γ * FF * dt := mul_nonneg (mul_nonneg hγ0.le hFF0) hΔ0
      rw [hsq]
      calc 12 * ((l : ℝ) ^ 2) ^ 2 * (C₁ ^ 2 * (((l : ℝ) ^ 2) ^ a₁) ^ 2 * RR ω) * dt ^ 2
          ≤ 12 * ((l : ℝ) ^ 2) ^ 2 * (C₁ ^ 2 * (((l : ℝ) ^ 2) ^ a₁) ^ 2 *
              ((l : ℝ) ^ 2 * r.γ * FF)) * dt ^ 2 := by gcongr
        _ = (12 * C₁ ^ 2 * (((l : ℝ) ^ 2) ^ a₁) ^ 2 * ((l : ℝ) ^ 2) ^ 3 * dt) *
              (r.γ * FF * dt) := by ring
        _ ≤ 1 * (r.γ * FF * dt) := mul_le_mul_of_nonneg_right hsm2 hγF
        _ = _ := one_mul _
    have hfin : 4 * dt * (r.γ * FF / (1 - gp.q) ^ 2) + r.γ * FF * dt ≤ Cs * r.γ * FF * dt := by
      have h1 : 4 / (1 - gp.q) ^ 2 + 1 ≤ Cs := le_max_right _ _
      have h2 : 0 ≤ r.γ * FF * dt := mul_nonneg (mul_nonneg hγ0.le hFF0) hΔ0
      have h3 := mul_le_mul_of_nonneg_right h1 h2
      have e : (4 / (1 - gp.q) ^ 2 + 1) * (r.γ * FF * dt) =
          4 * dt * (r.γ * FF / (1 - gp.q) ^ 2) + r.γ * FF * dt := by ring
      rw [e] at h3
      linarith [show Cs * (r.γ * FF * dt) = Cs * r.γ * FF * dt by ring]
    have h12 : 0 ≤ rem * RR ω :=
      mul_nonneg hrem0 (by rw [hRRm]; exact mul_nonneg (hRq0 _) (hRq0 _))
    have hgoal : μ[A.indicator (fun ω => ‖g (j + 1) ω - g j ω - mg ω‖ ^ 2) |
        gridPast (r.k₀ + j)] ω ≤ Cs * r.γ * FF * dt + rem * RR ω := by
      rw [h5, Pi.add_apply]
      linarith
    exact hgoal

end Anderson2D.Growth
