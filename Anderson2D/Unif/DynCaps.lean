module

public import Anderson2D.Unif.Legs
public import Anderson2D.Flow.DerivCaps

/-!
# Joint derivative caps of the quadratic forms

Derivative caps of `R' = ‖RGξ‖₂²` and `F = ‖RGξ‖⁴_{4,c}` on a ball around a capped point,
relative to `R'` and `R'²`, and two elementary comparisons.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Lists

noncomputable section

namespace Anderson2D.Unif

/-! ### Pointwise caps of orders `0`–`3` -/

section PtCap

open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `f` is `C³` at `p`, with value and derivatives of orders `1`–`3` at `p` at most `B`. -/
def dynCaps_ptCap (f : X → F) (p : X) (B : ℝ) : Prop :=
  ContDiffAt ℝ 3 f p ∧ ∀ i : ℕ, i ≤ 3 → ‖iteratedFDeriv ℝ i f p‖ ≤ B

private theorem pc_nonneg {f : X → F} {p : X} {B : ℝ} (h : dynCaps_ptCap f p B) : 0 ≤ B :=
  (norm_nonneg _).trans (h.2 0 (by norm_num))

private theorem pc_mono {f : X → F} {p : X} {B B' : ℝ} (h : dynCaps_ptCap f p B) (hB : B ≤ B') :
    dynCaps_ptCap f p B' :=
  ⟨h.1, fun i hi => (h.2 i hi).trans hB⟩

private theorem pc_congr {f g : X → F} {p : X} {B : ℝ} (h : dynCaps_ptCap g p B)
    (he : f =ᶠ[nhds p] g) :
    dynCaps_ptCap f p B := by
  refine ⟨h.1.congr_of_eventuallyEq he, fun i hi => ?_⟩
  rw [(he.iteratedFDeriv ℝ i).eq_of_nhds]
  exact h.2 i hi

private theorem pc_const (c : F) {p : X} {B : ℝ} (hc : ‖c‖ ≤ B) :
    dynCaps_ptCap (fun _ : X => c) p B := by
  refine ⟨contDiffAt_const, fun i _ => ?_⟩
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h
    rw [norm_iteratedFDeriv_zero]
    exact hc
  · rw [iteratedFDeriv_const_of_ne h.ne' c]
    simpa using (norm_nonneg c).trans hc

private theorem pc_clm (L : F →L[ℝ] G) (hL : ‖L‖ ≤ 1) {f : X → F} {p : X} {B : ℝ}
    (h : dynCaps_ptCap f p B) : dynCaps_ptCap (fun x => L (f x)) p B := by
  refine ⟨L.contDiff.contDiffAt.comp p h.1, fun i hi => ?_⟩
  refine (L.norm_iteratedFDeriv_comp_left h.1 (by exact_mod_cast hi)).trans ?_
  calc ‖L‖ * ‖iteratedFDeriv ℝ i f p‖ ≤ 1 * B :=
        mul_le_mul hL (h.2 i hi) (norm_nonneg _) zero_le_one
    _ = B := one_mul B

private theorem pc_add {f g : X → F} {p : X} {B₁ B₂ : ℝ} (hf : dynCaps_ptCap f p B₁)
    (hg : dynCaps_ptCap g p B₂) : dynCaps_ptCap (fun x => f x + g x) p (B₁ + B₂) := by
  refine ⟨hf.1.add hg.1, fun i hi => ?_⟩
  change ‖iteratedFDeriv ℝ i (f + g) p‖ ≤ _
  rw [iteratedFDeriv_add_apply (hf.1.of_le (by exact_mod_cast hi))
    (hg.1.of_le (by exact_mod_cast hi))]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 i hi) (hg.2 i hi))

private theorem pc_sub {f g : X → F} {p : X} {B₁ B₂ : ℝ} (hf : dynCaps_ptCap f p B₁)
    (hg : dynCaps_ptCap g p B₂) : dynCaps_ptCap (fun x => f x - g x) p (B₁ + B₂) := by
  have h := pc_add hf (pc_clm (-ContinuousLinearMap.id ℝ F) (by
    rw [norm_neg]; exact ContinuousLinearMap.norm_id_le) hg)
  refine ⟨?_, fun i hi => ?_⟩
  · have e : (fun x => f x - g x) = fun x => f x + (-ContinuousLinearMap.id ℝ F) (g x) := by
      funext x
      simp [sub_eq_add_neg]
    rw [e]
    exact h.1
  · have e : (fun x => f x - g x) = fun x => f x + (-ContinuousLinearMap.id ℝ F) (g x) := by
      funext x
      simp [sub_eq_add_neg]
    rw [e]
    exact h.2 i hi

private theorem pc_sum {ι : Type*} (s : Finset ι) {f : ι → X → F} {p : X} {B : ℝ}
    (h : ∀ j ∈ s, dynCaps_ptCap (f j) p B) :
    dynCaps_ptCap (fun x => ∑ j ∈ s, f j x) p (s.card * B) := by
  refine ⟨ContDiffAt.sum fun j hj => (h j hj).1, fun i hi => ?_⟩
  rw [iteratedFDeriv_fun_sum_apply fun j hj => (h j hj).1.of_le (by exact_mod_cast hi)]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ s, ‖iteratedFDeriv ℝ i (f j) p‖ ≤ ∑ _j ∈ s, B :=
        Finset.sum_le_sum fun j hj => (h j hj).2 i hi
    _ = s.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

private theorem pc_mul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {f g : X → 𝔸} {p : X}
    {B₁ B₂ : ℝ} (hf : dynCaps_ptCap f p B₁) (hg : dynCaps_ptCap g p B₂) :
    dynCaps_ptCap (fun x => f x * g x) p (8 * (B₁ * B₂)) := by
  obtain ⟨t, ht, hto, hpt⟩ := eventually_nhds_iff.mp
    ((hf.1.eventually (by simp)).and (hg.1.eventually (by simp)))
  have hft : ContDiffOn ℝ 3 f t := fun y hy => (ht y hy).1.contDiffWithinAt
  have hgt : ContDiffOn ℝ 3 g t := fun y hy => (ht y hy).2.contDiffWithinAt
  have hB₁ := pc_nonneg hf
  have hB₂ := pc_nonneg hg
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
private theorem pc_affine (c : F) (L : X →L[ℝ] F) (hL : ‖L‖ ≤ 1) {p : X} {B : ℝ}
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
private theorem dyn_exp8 : Real.exp (1 / 8) ≤ 2 := by
  by_contra h'
  have h := not_le.mp h'
  have h1 : (2 : ℝ) ^ 8 < Real.exp (1 / 8) ^ 8 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  rw [← Real.exp_natCast_mul] at h1
  have := Real.exp_one_lt_d9
  norm_num at h1
  linarith

/-- `(Y, t) ↦ e^{−t}` at a point with `t ≥ −1/8`. -/
private theorem pc_expNeg {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {p : Y × ℝ}
    (hp : -(1 / 8) ≤ p.2) : dynCaps_ptCap (fun x : Y × ℝ => Real.exp (-x.2)) p 2 := by
  set L := ContinuousLinearMap.snd ℝ Y ℝ with hLdef
  have hg : ContDiff ℝ 3 (fun t : ℝ => Real.exp ((-1) * t)) := by fun_prop
  have e : (fun x : Y × ℝ => Real.exp (-x.2)) = (fun t : ℝ => Real.exp ((-1) * t)) ∘ L := by
    funext x
    simp [hLdef]
  have hval : Real.exp (-p.2) ≤ 2 :=
    (Real.exp_le_exp.2 (by linarith)).trans dyn_exp8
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

/-! ### The state near a capped gapped point -/

section Setup

variable {l : ℕ} [NeZero l]

/-- At a capped gapped point the root field is a gapped positive root with field cap `V`. -/
private theorem dyn_capped_root {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E γ q V : ℝ} (hγ : 0 < γ) (hq0 : 0 ≤ q) (hq : q < 1) {Z : Site l → ℝ} {s : ℝ}
    (h : CappedPt H0 E γ q V Z s) :
    IsGappedRoot (respHam' H0 Z) E (remVar γ s) q (rootField' H0 E γ (Z, s)) ∧
      ∀ a, ‖rootField' H0 E γ (Z, s) a‖ + 1 / (rootField' H0 E γ (Z, s) a).im ≤ V := by
  obtain ⟨hmem, hgap, hcap⟩ := h
  obtain ⟨ν', q', hroot⟩ := hmem
  have hfe := (rootField_eq' (p := (Z, s)) hH hroot hγ).2
  refine ⟨⟨?_, hq0, hq, hgap⟩, hcap⟩
  rw [hfe]
  exact hroot.1

/-- A positive imaginary part of the root field puts the state in the root domain, where the
root field is a positive root. -/
private theorem dyn_dom {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ : ℝ}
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

/-- `‖M‖_{2→2} ≤ t` bounds every entry by `t`. -/
private theorem dyn_entry_le {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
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

/-- The resolvent identity between two pencils of `H₀ + diag Z` and `H₀ + diag Z'`:
`G'ξ = Gξ + G'[δ](Gξ)` with `δ = (Z − Z') − βν + β'ν'`. -/
private theorem dyn_res (H0 : Matrix (Site l) (Site l) ℂ) (Z Z' : Site l → ℝ) (E β β' : ℝ)
    (ν ν' : Site l → ℂ) (h : IsUnit (fieldPencil (respHam' H0 Z) E β ν).det)
    (h' : IsUnit (fieldPencil (respHam' H0 Z') E β' ν').det) (ξ : Site l → ℂ) (a : Site l) :
    ((fieldPencil (respHam' H0 Z') E β' ν')⁻¹ *ᵥ ξ) a =
      ((fieldPencil (respHam' H0 Z) E β ν)⁻¹ *ᵥ ξ) a +
      ∑ b, (fieldPencil (respHam' H0 Z') E β' ν')⁻¹ a b *
        ((((Z b : ℂ) - (Z' b : ℂ)) - (β : ℂ) * ν b + (β' : ℂ) * ν' b) *
          ((fieldPencil (respHam' H0 Z) E β ν)⁻¹ *ᵥ ξ) b) := by
  set P := fieldPencil (respHam' H0 Z) E β ν with hP
  set P' := fieldPencil (respHam' H0 Z') E β' ν' with hP'
  set δ : Site l → ℂ := fun b => ((Z b : ℂ) - (Z' b : ℂ)) - (β : ℂ) * ν b + (β' : ℂ) * ν' b
    with hδ
  have hPe : P = P' + diagonal δ := by
    ext i j
    simp only [hP, hP', hδ, fieldPencil, respHam', Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, diagonal_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  set w := P⁻¹ *ᵥ ξ with hw
  have hξ : ξ = P *ᵥ w := by rw [hw, mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec]
  have hG : P'⁻¹ *ᵥ ξ = w + P'⁻¹ *ᵥ (fun b => δ b * w b) := by
    conv_lhs => rw [hξ, hPe, add_mulVec, mulVec_add, mulVec_mulVec, nonsing_inv_mul _ h',
      one_mulVec]
    congr 2
    funext b
    exact mulVec_diagonal δ w b
  rw [hG]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, hδ]

/-- `R(v) = ∑ β y_a |(Gv)_a|²` when `β y ≥ 0`. -/
private theorem dyn_Rq_eq (d : RespData l) (hy : ∀ a, 0 ≤ d.β * d.y a) (ξ : Site l → ℂ) :
    Rq d ξ = ∑ a, d.β * d.y a * ‖(d.G *ᵥ ξ) a‖ ^ 2 := by
  simp only [Rq, l2sq, Rmat, ← mulVec_mulVec, mulVec_diagonal, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hy _)]

/-- `F(v) = ∑ 𝔪β |(Gv)_a|⁴` when `𝔪, β, y > 0`. -/
private theorem dyn_Fq_eq (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (ξ : Site l → ℂ) : Fq d ξ = ∑ a, d.m * d.β * (‖(d.G *ᵥ ξ) a‖ ^ 2) ^ 2 := by
  simp only [Fq, fourthC, Rmat, ← mulVec_mulVec, mulVec_diagonal, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), RespData.mass, RespData.h]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hya := hy a
  have h4 : Real.sqrt (d.β * d.y a) ^ 4 = (d.β * d.y a) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
  rw [mul_pow, h4]
  field_simp

private theorem dyn_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

end Setup

/-! ### Caps of `R'` and `F` at one point of the ball -/

section Point

variable {l : ℕ} [NeZero l]

/-- At a point `p` near the centre `(Z, s)` where the root field has positive imaginary part, the
resolvent and the root field are `C³` with caps `K`, `|G| ≤ 4V`, `|ν| ≤ V + 1`: caps of
`R'` and `F` at `p` relative to a bound `W` of `|(Gξ)_b|` at the centre. -/
private theorem dyn_point {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ V K W : ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hV : 1 ≤ V) (hl : (l : ℝ) ^ 2 ≤ V) (hK : 16 * V ≤ K)
    (hW : 0 ≤ W) {Z : Site l → ℝ} {s : ℝ} (ξ : Site l → ℂ)
    (h0 : IsUnit (fieldPencil (respHam' H0 Z) E (remVar γ s) (rootField' H0 E γ (Z, s))).det)
    (hβ0 : remVar γ s ≤ 1) (hν0 : ∀ b, ‖rootField' H0 E γ (Z, s) b‖ ≤ V)
    (hw : ∀ b, ‖(stateG' H0 E γ (Z, s) *ᵥ ξ) b‖ ≤ W)
    {p : (Site l → ℝ) × ℝ} (hpZ : ‖p.1 - Z‖ ≤ 1) (hps : -(1 / 8) ≤ p.2)
    (hνd : ContDiffAt ℝ 3 (rootField' H0 E γ) p ∧
      ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (rootField' H0 E γ) p‖ ≤ K)
    (hGd : ∀ a b, ContDiffAt ℝ 3 (fun x => stateG' H0 E γ x a b) p ∧
      ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (fun x => stateG' H0 E γ x a b) p‖ ≤ K)
    (hy : ∀ a, 0 < (rootField' H0 E γ p a).im) (hνv : ∀ a, ‖rootField' H0 E γ p a‖ ≤ V + 1)
    (hGv : ∀ a b, ‖stateG' H0 E γ p a b‖ ≤ 4 * V) :
    dynCaps_ptCap (fun x => Rq (stateData' H0 E γ x) ξ) p
        (V * (1024 * K ^ 2 * (641 * V * K ^ 3 * W) ^ 2)) ∧
      dynCaps_ptCap (fun x => Fq (stateData' H0 E γ x) ξ) p
        (V * (32768 * (641 * V * K ^ 3 * W) ^ 4)) := by
  have hV0 : 0 < V := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 ≤ K := by linarith
  set ν₀ := rootField' H0 E γ (Z, s) with hν₀def
  set β₀ := remVar γ s with hβ₀def
  set w := stateG' H0 E γ (Z, s) *ᵥ ξ with hwdef
  have hcardV : (Fintype.card (Site l) : ℝ) ≤ V := by rw [dyn_card]; exact hl
  have hcard : ((Finset.univ : Finset (Site l)).card : ℝ) ≤ V := by
    rw [Finset.card_univ]; exact hcardV
  -- base caps
  have hG : ∀ a b, dynCaps_ptCap (fun x => stateG' H0 E γ x a b) p K := fun a b =>
    ⟨(hGd a b).1, fun i hi => by
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h
        rw [norm_iteratedFDeriv_zero]
        linarith [hGv a b]
      · exact (hGd a b).2 i (Finset.mem_Icc.mpr ⟨h, hi⟩)⟩
  have hνvec : dynCaps_ptCap (rootField' H0 E γ) p K := by
    refine ⟨hνd.1, fun i hi => ?_⟩
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      rw [norm_iteratedFDeriv_zero]
      refine (pi_norm_le_iff_of_nonneg hK0).2 fun a => ?_
      linarith [hνv a]
    · exact hνd.2 i (Finset.mem_Icc.mpr ⟨h, hi⟩)
  have hν : ∀ b, dynCaps_ptCap (fun x => rootField' H0 E γ x b) p K := by
    intro b
    have hLn : ‖(ContinuousLinearMap.proj b : (Site l → ℂ) →L[ℝ] ℂ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        rw [one_mul]
        exact norm_le_pi_norm v b
    exact pc_clm _ hLn hνvec
  have hreN : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      simpa using Complex.abs_re_le_norm z
  have himN : ‖Complex.imCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      simpa using Complex.abs_im_le_norm z
  have hofN : ‖Complex.ofRealCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp
  have hyc : ∀ a, dynCaps_ptCap (fun x => (rootField' H0 E γ x a).im) p K := fun a =>
    pc_clm _ himN (hν a)
  have he := pc_expNeg (Y := Site l → ℝ) hps
  have hβ : dynCaps_ptCap (fun x : (Site l → ℝ) × ℝ => γ * Real.exp (-x.2)) p K := by
    refine pc_mono (pc_mul (pc_const γ (B := 1) ?_) he) ?_
    · rw [Real.norm_eq_abs, abs_of_pos hγ]; exact hγ1
    · linarith
  have hβc : dynCaps_ptCap (fun x : (Site l → ℝ) × ℝ => ((γ * Real.exp (-x.2) : ℝ) : ℂ)) p K :=
    pc_clm _ hofN hβ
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
      refine pc_affine _ _ (hLbN b) ?_ le_rfl
      rw [hLb, ← sub_eq_add_neg, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_sub_comm]
      have := norm_le_pi_norm (p.1 - Z) b
      rw [Pi.sub_apply, Real.norm_eq_abs] at this
      linarith
    have hc : ‖(β₀ : ℂ) * ν₀ b‖ ≤ V := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (show 0 < β₀ from mul_pos hγ (Real.exp_pos _))]
      calc β₀ * ‖ν₀ b‖ ≤ 1 * V := mul_le_mul hβ0 (hν0 b) (norm_nonneg _) zero_le_one
        _ = V := one_mul V
    refine pc_mono (pc_add (pc_sub haff (pc_const _ hc)) (pc_mul hβc (hν b))) ?_
    nlinarith
  -- `u_a = (G(x)ξ)_a = w_a + ∑_b G_ab(x) δ_b(x) w_b`
  set U : Site l → (Site l → ℝ) × ℝ → ℂ := fun a x =>
    w a + ∑ b, stateG' H0 E γ x a b * (δ b x * w b) with hUdef
  set Bu := 641 * V * K ^ 3 * W with hBu
  have hVK : 1 ≤ V * K ^ 3 := one_le_mul_of_one_le_of_one_le hV (one_le_pow₀ hK1)
  have hU : ∀ a, dynCaps_ptCap (U a) p Bu := by
    intro a
    have hterm : ∀ b ∈ (Finset.univ : Finset (Site l)),
        dynCaps_ptCap (fun x => stateG' H0 E γ x a b * (δ b x * w b)) p (640 * K ^ 3 * W) := by
      intro b _
      refine pc_mono (pc_mul (hG a b) (pc_mul (hδ b) (pc_const (w b) (hw b)))) (le_of_eq ?_)
      ring
    refine pc_mono (pc_add (pc_const (w a) (hw a)) (pc_sum _ hterm)) ?_
    have h1 : ((Finset.univ : Finset (Site l)).card : ℝ) * (640 * K ^ 3 * W) ≤
        V * (640 * K ^ 3 * W) := mul_le_mul_of_nonneg_right hcard (by positivity)
    have h2 : W ≤ V * K ^ 3 * W := le_mul_of_one_le_left hW hVK
    rw [hBu]
    nlinarith
  have hBu0 : 0 ≤ Bu := by positivity
  have hN : ∀ a, dynCaps_ptCap (fun x => (U a x).re * (U a x).re + (U a x).im * (U a x).im) p
      (16 * Bu ^ 2) := by
    intro a
    have hre : dynCaps_ptCap (fun x => (U a x).re) p Bu := pc_clm _ hreN (hU a)
    have him : dynCaps_ptCap (fun x => (U a x).im) p Bu := pc_clm _ himN (hU a)
    refine pc_mono (pc_add (pc_mul hre hre) (pc_mul him him)) (le_of_eq ?_)
    ring
  -- near `p` the root field has positive imaginary part
  have hev : ∀ᶠ x in nhds p, ∀ a, 0 < (rootField' H0 E γ x a).im := by
    refine Filter.eventually_all.2 fun a => ?_
    have hc : ContinuousAt (fun x => (rootField' H0 E γ x a).im) p :=
      Complex.continuous_im.continuousAt.comp
        ((continuous_apply a).continuousAt.comp hνd.1.continuousAt)
    exact hc.eventually (lt_mem_nhds (hy a))
  have hres : ∀ x : (Site l → ℝ) × ℝ, (∀ a, 0 < (rootField' H0 E γ x a).im) →
      ∀ a, (stateG' H0 E γ x *ᵥ ξ) a = U a x := by
    intro x hx a
    have hdom := dyn_dom hH hγ (hx 0)
    have h := dyn_res H0 Z x.1 E (remVar γ s) (remVar γ x.2) ν₀ (rootField' H0 E γ x) h0
      hdom.1 ξ a
    change ((fieldPencil (respHam' H0 x.1) E (remVar γ x.2) (rootField' H0 E γ x))⁻¹ *ᵥ ξ) a = _
    rw [h]
    simp only [hUdef, hδdef, hLb, hwdef, stateG', remVar]
    congr 1
  constructor
  · have hterm : ∀ a ∈ (Finset.univ : Finset (Site l)),
        dynCaps_ptCap (fun x => (γ * Real.exp (-x.2)) * (rootField' H0 E γ x a).im *
          ((U a x).re * (U a x).re + (U a x).im * (U a x).im)) p (1024 * K ^ 2 * Bu ^ 2) := by
      intro a _
      refine pc_mono (pc_mul (pc_mul hβ (hyc a)) (hN a)) (le_of_eq ?_)
      ring
    refine pc_congr (pc_mono (pc_sum _ hterm) (mul_le_mul_of_nonneg_right hcard
      (by positivity))) ?_
    filter_upwards [hev] with x hx
    rw [dyn_Rq_eq (stateData' H0 E γ x) (fun a =>
      (mul_nonneg (mul_pos hγ (Real.exp_pos _)).le (hx a).le :
        0 ≤ remVar γ x.2 * (rootField' H0 E γ x a).im))]
    refine Finset.sum_congr rfl fun a _ => ?_
    change remVar γ x.2 * (rootField' H0 E γ x a).im * ‖(stateG' H0 E γ x *ᵥ ξ) a‖ ^ 2 = _
    rw [hres x hx a, Complex.sq_norm, Complex.normSq_apply]
    rfl
  · have hterm : ∀ a ∈ (Finset.univ : Finset (Site l)),
        dynCaps_ptCap (fun x => Real.exp (-x.2) *
          (((U a x).re * (U a x).re + (U a x).im * (U a x).im) *
            ((U a x).re * (U a x).re + (U a x).im * (U a x).im))) p (32768 * Bu ^ 4) := by
      intro a _
      refine pc_mono (pc_mul he (pc_mul (hN a) (hN a))) (le_of_eq ?_)
      ring
    refine pc_congr (pc_mono (pc_sum _ hterm) (mul_le_mul_of_nonneg_right hcard
      (by positivity))) ?_
    filter_upwards [hev] with x hx
    rw [dyn_Fq_eq (stateData' H0 E γ x) (one_div_pos.2 hγ : 0 < 1 / γ)
      (mul_pos hγ (Real.exp_pos _) : 0 < remVar γ x.2) hx]
    refine Finset.sum_congr rfl fun a _ => ?_
    change (1 / γ) * remVar γ x.2 * (‖(stateG' H0 E γ x *ᵥ ξ) a‖ ^ 2) ^ 2 = _
    rw [hres x hx a, Complex.sq_norm, Complex.normSq_apply, remVar]
    field_simp

end Point

/-- joint derivative caps of `Rq`, `Fq` on the step ball relative to `R'`, `R'²`,
and the two elementary bounds of M4. -/
theorem dynamics_caps (q : ℝ) (hq : 0 ≤ q ∧ q < 1) (aH : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ a₀ a C : ℝ, ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
      (E γ V s : ℝ) (Z : Site l → ℝ) (ξ : Site l → ℂ), BaseMat H0 aH V → |E| ≤ 4 → 0 < γ →
      γ ≤ 1 → 1 ≤ V → 1 / γ ≤ V → (l : ℝ) ^ 2 ≤ V → 0 ≤ s → s ≤ 1 + Real.log V →
      CappedPt H0 E γ q V Z s →
      let d := stateData' H0 E γ (Z, s)
      JointCap (fun p => Rq (stateData' H0 E γ p) ξ) Z s (c * V ^ (-a₀)) (C * V ^ a * Rq d ξ) ∧
      JointCap (fun p => Fq (stateData' H0 E γ p) ξ) Z s (c * V ^ (-a₀))
        (C * V ^ a * Rq d ξ ^ 2) ∧
      (∀ x, ‖(d.G *ᵥ ξ) x‖ ^ 2 ≤ Real.exp 1 * V ^ 3 * Rq d ξ) ∧
      Rq d ξ ^ 2 ≤ V * γ * Fq d ξ := by
  obtain ⟨c₁, hc₁, a₀₁, a₂₁, C₁, H1⟩ := rootField_jointDeriv_le' q hq.2 aH
  obtain ⟨c₂, hc₂, a₀₂, a₂₂, C₂, H2⟩ := stateG_jointDeriv_le' q hq.2 aH
  set C' := max 1 (max C₁ C₂) with hC'
  set a' := max 1 (max a₂₁ a₂₂) with ha'
  set a₀ := max (max a₀₁ a₀₂) (a' + 1) with ha₀
  set c₀ := min (min c₁ c₂) (1 / (16 * C')) with hc₀
  have hC'1 : 1 ≤ C' := le_max_left _ _
  have ha'1 : 1 ≤ a' := le_max_left _ _
  have hc₀0 : 0 < c₀ := lt_min (lt_min hc₁ hc₂) (by positivity)
  set M : ℝ := 9 * 32768 * 641 ^ 4 * (16 * C') ^ 12 with hM
  refine ⟨c₀, hc₀0, a₀, 12 * a' + 11, M, ?_⟩
  intro l _ H0 E γ V s Z ξ hB hE hγ hγ1 hV hγV hl hs hsV hcap d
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
  obtain ⟨hgr, hfc⟩ := dyn_capped_root hB.1 hγ hq.1 hq.2 hcap
  have hC1 : C₁ * V ^ a₂₁ ≤ C' * t := by
    calc C₁ * V ^ a₂₁ ≤ C' * V ^ a₂₁ :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
            (Real.rpow_nonneg hV0.le _)
      _ ≤ C' * t := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hV
          ((le_max_left _ _).trans (le_max_right _ _))) (by linarith)
  have hC2 : C₂ * V ^ a₂₂ ≤ C' * t := by
    calc C₂ * V ^ a₂₂ ≤ C' * V ^ a₂₂ :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
            (Real.rpow_nonneg hV0.le _)
      _ ≤ C' * t := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hV
          ((le_max_right _ _).trans (le_max_right _ _))) (by linarith)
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
    exact ⟨hc, fun i hi => (hb i hi).trans hC1⟩
  have hD2 : ∀ p ∈ B, ∀ a b, ContDiffAt ℝ 3 (fun p => stateG' H0 E γ p a b) p ∧
      ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (fun p => stateG' H0 E γ p a b) p‖ ≤
        C' * t := by
    intro p hp a b
    obtain ⟨h1, h2⟩ := (hmemB p).1 hp
    obtain ⟨hc, hb⟩ := H2 l H0 E γ V s Z _ hB hE hγ hγ1 hV hγV hl hs hsV hgr hfc p.1 p.2
      (h1.trans hr2) (h2.trans hr2) a b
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
  -- the centre
  set ν₀ := rootField' H0 E γ (Z, s) with hν₀
  set G₀ := stateG' H0 E γ (Z, s) with hG₀
  set β₀ := remVar γ s with hβ₀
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
  have hQ : ∀ x y, β₀ * ‖G₀ x y‖ ^ 2 ≤ 1 := by
    intro x y
    have h1 := dyn_entry_le hq.1 hcap.2.1 x y
    have h2 : ‖analyticQ G₀ β₀ x y‖ = β₀ * ‖G₀ x y‖ ^ 2 := by
      simp only [analyticQ, of_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hβ₀0]
    rw [h2] at h1
    exact h1.trans hq.2.le
  have hG0 : ∀ x y, ‖G₀ x y‖ ≤ 2 * V := by
    intro x y
    have h3 := hQ x y
    have h4 : ‖G₀ x y‖ ^ 2 ≤ 3 * V ^ 2 := by
      have h5 : (1 / (Real.exp 1 * V ^ 2)) * ‖G₀ x y‖ ^ 2 ≤ 1 :=
        (mul_le_mul_of_nonneg_right hβ₀l (sq_nonneg _)).trans h3
      rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)] at h5
      nlinarith
    have h6 : ‖G₀ x y‖ ^ 2 ≤ (2 * V) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h6
  -- `R'` at the centre
  have hdG : d.G = G₀ := rfl
  have hRq : Rq d ξ = ∑ a, β₀ * (ν₀ a).im * ‖(G₀ *ᵥ ξ) a‖ ^ 2 :=
    dyn_Rq_eq d (fun a => (mul_nonneg hβ₀0.le (hgr.1.2.2 a).le : 0 ≤ β₀ * (ν₀ a).im)) ξ
  have hFq : Fq d ξ = ∑ a, (1 / γ) * β₀ * (‖(G₀ *ᵥ ξ) a‖ ^ 2) ^ 2 :=
    dyn_Fq_eq d (one_div_pos.2 hγ : 0 < 1 / γ) (hβ₀0 : 0 < β₀) (fun a => hgr.1.2.2 a) ξ
  set R' := Rq d ξ with hR'
  have hR'0 : 0 ≤ R' := by
    rw [hRq]
    exact Finset.sum_nonneg fun a _ => by
      have := (hgr.1.2.2 a).le
      positivity
  -- M4, first bound
  have hM4a : ∀ x, ‖(G₀ *ᵥ ξ) x‖ ^ 2 ≤ Real.exp 1 * V ^ 3 * R' := by
    intro x
    have h1 : β₀ * (ν₀ x).im * ‖(G₀ *ᵥ ξ) x‖ ^ 2 ≤ R' := by
      rw [hRq]
      exact Finset.single_le_sum (f := fun a => β₀ * (ν₀ a).im * ‖(G₀ *ᵥ ξ) a‖ ^ 2)
        (fun a _ => by have := (hgr.1.2.2 a).le; positivity) (Finset.mem_univ x)
    have h2 : 1 ≤ Real.exp 1 * V ^ 3 * (β₀ * (ν₀ x).im) := by
      have h3 : 1 / (Real.exp 1 * V ^ 2) * (1 / V) ≤ β₀ * (ν₀ x).im :=
        mul_le_mul hβ₀l (hy0 x).1 (by positivity) hβ₀0.le
      have e : Real.exp 1 * V ^ 3 * (1 / (Real.exp 1 * V ^ 2) * (1 / V)) = 1 := by
        field_simp
      calc 1 = Real.exp 1 * V ^ 3 * (1 / (Real.exp 1 * V ^ 2) * (1 / V)) := e.symm
        _ ≤ Real.exp 1 * V ^ 3 * (β₀ * (ν₀ x).im) := by gcongr
    calc ‖(G₀ *ᵥ ξ) x‖ ^ 2 ≤ Real.exp 1 * V ^ 3 * (β₀ * (ν₀ x).im) * ‖(G₀ *ᵥ ξ) x‖ ^ 2 :=
          le_mul_of_one_le_left (sq_nonneg _) h2
      _ = Real.exp 1 * V ^ 3 * (β₀ * (ν₀ x).im * ‖(G₀ *ᵥ ξ) x‖ ^ 2) := by ring
      _ ≤ Real.exp 1 * V ^ 3 * R' := by gcongr
  -- M4, second bound
  have hM4b : R' ^ 2 ≤ V * γ * Fq d ξ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => (ν₀ a).im)
      (fun a => ‖(G₀ *ᵥ ξ) a‖ ^ 2)
    have hy2 : ∀ a, β₀ * (ν₀ a).im ^ 2 ≤ 1 := by
      intro a
      have h1 : (ν₀ a).im ≤ ‖G₀ a a‖ := by
        rw [show G₀ a a = ν₀ a from (hgr.1.2.1 a).symm]
        exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
      have h2 : (ν₀ a).im ^ 2 ≤ ‖G₀ a a‖ ^ 2 :=
        pow_le_pow_left₀ (hgr.1.2.2 a).le h1 2
      exact (mul_le_mul_of_nonneg_left h2 hβ₀0.le).trans (hQ a a)
    have hsy : β₀ * ∑ a, (ν₀ a).im ^ 2 ≤ V := by
      rw [Finset.mul_sum]
      calc ∑ a, β₀ * (ν₀ a).im ^ 2 ≤ ∑ _a : Site l, (1 : ℝ) := Finset.sum_le_sum fun a _ => hy2 a
        _ = (Fintype.card (Site l) : ℝ) := by simp
        _ ≤ V := by rw [dyn_card]; exact hl
    have e1 : R' = β₀ * ∑ a, (ν₀ a).im * ‖(G₀ *ᵥ ξ) a‖ ^ 2 := by
      rw [hRq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    have e2 : V * γ * Fq d ξ = V * (β₀ * ∑ a, (‖(G₀ *ᵥ ξ) a‖ ^ 2) ^ 2) := by
      rw [hFq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by field_simp
    rw [e1, e2, mul_pow]
    have h4 : 0 ≤ ∑ a, (‖(G₀ *ᵥ ξ) a‖ ^ 2) ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    calc β₀ ^ 2 * (∑ a, (ν₀ a).im * ‖(G₀ *ᵥ ξ) a‖ ^ 2) ^ 2 ≤
          β₀ ^ 2 * ((∑ a, (ν₀ a).im ^ 2) * ∑ a, (‖(G₀ *ᵥ ξ) a‖ ^ 2) ^ 2) := by gcongr
      _ = (β₀ * ∑ a, (ν₀ a).im ^ 2) * (β₀ * ∑ a, (‖(G₀ *ᵥ ξ) a‖ ^ 2) ^ 2) := by ring
      _ ≤ V * (β₀ * ∑ a, (‖(G₀ *ᵥ ξ) a‖ ^ 2) ^ 2) := by gcongr
  -- the caps
  set W := Real.sqrt (Real.exp 1 * V ^ 3 * R') with hW
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  have hW2 : W ^ 2 = Real.exp 1 * V ^ 3 * R' := Real.sq_sqrt (by positivity)
  have hw : ∀ b, ‖(G₀ *ᵥ ξ) b‖ ≤ W := fun b => Real.le_sqrt_of_sq_le (hM4a b)
  have hpt : ∀ (Z' : Site l → ℝ) (s' : ℝ), ‖Z' - Z‖ ≤ r → |s' - s| ≤ r →
      dynCaps_ptCap (fun x => Rq (stateData' H0 E γ x) ξ) (Z', s')
          (V * (1024 * K ^ 2 * (641 * V * K ^ 3 * W) ^ 2)) ∧
        dynCaps_ptCap (fun x => Fq (stateData' H0 E γ x) ξ) (Z', s')
          (V * (32768 * (641 * V * K ^ 3 * W) ^ 4)) := by
    intro Z' s' hZ' hs'
    have hp : ((Z', s') : (Site l → ℝ) × ℝ) ∈ B := (hmemB _).2 ⟨hZ', hs'⟩
    have hν := hMVT (rootField' H0 E γ) hD1 _ hp
    have hνx : ∀ x, ‖rootField' H0 E γ (Z', s') x - ν₀ x‖ ≤ 1 / (16 * V) := fun x =>
      (norm_le_pi_norm (rootField' H0 E γ (Z', s') - ν₀) x).trans hν
    have h16 : 1 / (16 * V) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hyp : ∀ x, 0 < (rootField' H0 E γ (Z', s') x).im := by
      intro x
      have h1 := (abs_le.mp ((Complex.abs_im_le_norm _).trans (hνx x))).1
      rw [Complex.sub_im] at h1
      have h2 := (hy0 x).1
      have h3 : 1 / (16 * V) < 1 / V := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith
      linarith
    have hνv : ∀ x, ‖rootField' H0 E γ (Z', s') x‖ ≤ V + 1 := by
      intro x
      have h1 := norm_sub_norm_le (rootField' H0 E γ (Z', s') x) (ν₀ x)
      linarith [hνx x, (hy0 x).2]
    have hGv : ∀ a b, ‖stateG' H0 E γ (Z', s') a b‖ ≤ 4 * V := by
      intro a b
      have hg := hMVT (fun p => stateG' H0 E γ p a b) (fun p hp => hD2 p hp a b) _ hp
      have h1 := norm_sub_norm_le (stateG' H0 E γ (Z', s') a b) (G₀ a b)
      linarith [hG0 a b]
    have hKC : C' * t ≤ K := by rw [hK]; linarith [hCV0]
    exact dyn_point hB.1 hγ hγ1 hV hl hK16 hW0 ξ hgr.1.1 hβ₀1 (fun b => (hy0 b).2) hw
      (show ‖(Z', s').1 - Z‖ ≤ 1 by simp only; linarith)
      (show -(1 / 8) ≤ (Z', s').2 by simp only; linarith [(abs_le.mp hs').1])
      ⟨(hD1 _ hp).1, fun i hi => ((hD1 _ hp).2 i hi).trans hKC⟩
      (fun a b => ⟨(hD2 _ hp a b).1, fun i hi => ((hD2 _ hp a b).2 i hi).trans hKC⟩)
      hyp hνv hGv
  -- the final constants
  have hA1 : 1 ≤ 16 * C' := by linarith
  have hVa' : V ^ (12 * a' + 11) = t ^ 12 * V ^ 11 := by
    have e1 : V ^ (12 * a' + 11) = V ^ (a' * ((12 : ℕ) : ℝ)) * V ^ ((11 : ℕ) : ℝ) := by
      rw [← Real.rpow_add hV0]
      congr 1
      push_cast
      ring
    rw [e1, Real.rpow_mul hV0.le, Real.rpow_natCast, Real.rpow_natCast]
  have hbR : V * (1024 * K ^ 2 * (641 * V * K ^ 3 * W) ^ 2) ≤ M * V ^ (12 * a' + 11) * R' := by
    have e : V * (1024 * K ^ 2 * (641 * V * K ^ 3 * W) ^ 2) =
        (1024 * 641 ^ 2 * Real.exp 1) * ((16 * C') ^ 8 * (t ^ 8 * (V ^ 6 * R'))) := by
      have : (641 * V * K ^ 3 * W) ^ 2 = 641 ^ 2 * V ^ 2 * K ^ 6 * W ^ 2 := by ring
      rw [this, hW2, hK]
      ring
    rw [e, hVa', hM]
    calc (1024 * 641 ^ 2 * Real.exp 1) * ((16 * C') ^ 8 * (t ^ 8 * (V ^ 6 * R'))) ≤
        (9 * 32768 * 641 ^ 4) * ((16 * C') ^ 12 * (t ^ 12 * (V ^ 11 * R'))) := by
          gcongr ?_ * (?_ * (?_ * (?_ * _)))
          · linarith [he3]
          · exact pow_le_pow_right₀ hA1 (by norm_num)
          · exact pow_le_pow_right₀ ht1 (by norm_num)
          · exact pow_le_pow_right₀ hV (by norm_num)
      _ = 9 * 32768 * 641 ^ 4 * (16 * C') ^ 12 * (t ^ 12 * V ^ 11) * R' := by ring
  have hbF : V * (32768 * (641 * V * K ^ 3 * W) ^ 4) ≤ M * V ^ (12 * a' + 11) * R' ^ 2 := by
    have e : V * (32768 * (641 * V * K ^ 3 * W) ^ 4) =
        (32768 * 641 ^ 4 * Real.exp 1 ^ 2) * ((16 * C') ^ 12 * (t ^ 12 * (V ^ 11 * R' ^ 2))) := by
      have : (641 * V * K ^ 3 * W) ^ 4 = 641 ^ 4 * V ^ 4 * K ^ 12 * (W ^ 2) ^ 2 := by ring
      rw [this, hW2, hK]
      ring
    have he9 : Real.exp 1 ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he3 2
    rw [e, hVa', hM]
    calc (32768 * 641 ^ 4 * Real.exp 1 ^ 2) * ((16 * C') ^ 12 * (t ^ 12 * (V ^ 11 * R' ^ 2))) ≤
        (9 * 32768 * 641 ^ 4) * ((16 * C') ^ 12 * (t ^ 12 * (V ^ 11 * R' ^ 2))) := by
          gcongr ?_ * _
          linarith [he9]
      _ = 9 * 32768 * 641 ^ 4 * (16 * C') ^ 12 * (t ^ 12 * V ^ 11) * R' ^ 2 := by ring
  refine ⟨fun Z' s' hZ' hs' => ?_, fun Z' s' hZ' hs' => ?_, hM4a, hM4b⟩
  · obtain ⟨hR, -⟩ := hpt Z' s' hZ' hs'
    exact ⟨hR.1, fun i hi => (hR.2 i (Finset.mem_Icc.mp hi).2).trans hbR⟩
  · obtain ⟨-, hF⟩ := hpt Z' s' hZ' hs'
    exact ⟨hF.1, fun i hi => (hF.2 i (Finset.mem_Icc.mp hi).2).trans hbF⟩

end Anderson2D.Unif
