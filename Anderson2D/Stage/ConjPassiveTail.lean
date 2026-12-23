module

public import Anderson2D.Stage.ConjPassiveProb
public import Anderson2D.Stage.ConjPassiveStart

/-!
# Passive conjugation: the largest widths

The widths of §14.6 of Proposition 8 [wa:prop] above every power of the volume. The passive caps
(14.16) [wa:tworates] at such a width pass from the start of a stage to every later node of the
stage by one comparison of resolvents, for any base matrix, once the potential moves by at most one
during the stage. The last fact is a test of the stage.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

/-! ### The comparison of two resolvents -/

section Compare

open scoped Matrix.Norms.L2Operator

variable {l : ℕ} [NeZero l]

/-- Two resolvents at the widths `w`, `w'` for `L' = DLD + diag(e)`: if the diagonal
`(e − iw')/D² + iw` is at most `εw` and `Qε ≤ 1/8`, the cap `Q` of `wT_w` for `L` gives the cap `3Q`
of `w'T'_{w'}` for `L'`, at every exponent and rate. -/
theorem conjPassiveTail_cmp {L L' : Matrix (Site l) (Site l) ℝ} (hsym : L.IsSymm)
    (hsym' : L'.IsSymm) {D e : Site l → ℝ} {w w' Q ε : ℝ} (hw : 0 < w) (hw' : 0 < w')
    (hD : ∀ x, 0 < D x)
    (h : ∀ x z, L' x z = D x * D z * L x z + if x = z then e x else 0)
    (hε : 0 ≤ ε) (hQ : 0 ≤ Q) (hQε : Q * ε ≤ 1 / 8)
    (hq : ∀ x, ‖((e x : ℂ) - Complex.I * w') / (D x : ℂ) ^ 2 + Complex.I * w‖ ≤ ε * w)
    (hDw : ∀ x, w' ≤ 2 * w * D x ^ 2) (φ : Site l → ℝ) (r : ℝ)
    (hcap : OpLe (w • conjPassiveCol_T L φ r w) Q) :
    OpLe (w' • conjPassiveCol_T L' φ r w') (3 * Q) := by
  have hDc : ∀ x, (D x : ℂ) ≠ 0 := fun x => by exact_mod_cast (hD x).ne'
  set q : Site l → ℂ := fun x =>
    ((e x : ℂ) - Complex.I * w') / (D x : ℂ) ^ 2 + Complex.I * w with hqdef
  set Dm : Matrix (Site l) (Site l) ℂ := diagonal fun x => (D x : ℂ) with hDm
  set Di : Matrix (Site l) (Site l) ℂ := diagonal fun x => (D x : ℂ)⁻¹ with hDi
  set S := Dm * conjPassiveCol_T L' φ r w' * Dm with hS
  set T := conjPassiveCol_T L φ r w with hT
  set R : Matrix (Site l) (Site l) ℂ :=
    L.map (fun r => (r : ℂ)) - (Complex.I * w) • (1 : Matrix (Site l) (Site l) ℂ) with hR
  set R' : Matrix (Site l) (Site l) ℂ :=
    L'.map (fun r => (r : ℂ)) - (Complex.I * w') • (1 : Matrix (Site l) (Site l) ℂ) with hR'
  have hDD : Di * Dm = 1 := by
    rw [hDi, hDm, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    exact inv_mul_cancel₀ (hDc x)
  have hDD' : Dm * Di = 1 := by
    rw [hDi, hDm, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    exact mul_inv_cancel₀ (hDc x)
  have h1 : Dm * (R + diagonal q) * Dm = R' := by
    ext x z
    rw [hDm, mul_diagonal, diagonal_mul, Matrix.add_apply, hR, hR', Matrix.sub_apply,
      Matrix.sub_apply, map_apply, map_apply, h x z]
    by_cases hxz : x = z
    · subst hxz
      simp only [ite_eq_left, Matrix.smul_apply, one_apply_eq, diagonal_apply_eq, hqdef,
        smul_eq_mul]
      have := hDc x
      push_cast
      field_simp
      ring
    · simp [hxz]
      ring
  have h2 : (R + diagonal q) * (Dm * Cw L' w' * Dm) = 1 := by
    have h3 : R' * Cw L' w' = 1 := conjPassiveCol_res_mul hsym' hw'.ne'
    calc (R + diagonal q) * (Dm * Cw L' w' * Dm)
        = Di * Dm * ((R + diagonal q) * (Dm * Cw L' w' * Dm)) := by rw [hDD, Matrix.one_mul]
      _ = Di * (Dm * (R + diagonal q) * Dm * Cw L' w') * Dm := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, h3, Matrix.mul_one, hDD]
  have h3 : Cw L w = Dm * Cw L' w' * Dm + Cw L w * diagonal q * (Dm * Cw L' w' * Dm) := by
    have h4 : Cw L w * R = 1 := conjPassiveCol_mul_res hsym hw.ne'
    calc Cw L w = Cw L w * ((R + diagonal q) * (Dm * Cw L' w' * Dm)) := by rw [h2, Matrix.mul_one]
      _ = Cw L w * R * (Dm * Cw L' w' * Dm) + Cw L w * diagonal q * (Dm * Cw L' w' * Dm) := by
          rw [Matrix.add_mul, Matrix.mul_add]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h4, Matrix.one_mul]
  have hcomm : ∀ (f : Site l → ℂ) (z : ℂ), Wz φ z * diagonal f = diagonal f * Wz φ z :=
    fun f z => by
      rw [Wz, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1
      funext x
      ring
  have hS' : Wz φ (r : ℂ) * (Dm * Cw L' w' * Dm) * Wz φ (-(r : ℂ)) = S := by
    change _ = Dm * (Wz φ (r : ℂ) * Cw L' w' * Wz φ (-(r : ℂ))) * Dm
    calc _ = Wz φ (r : ℂ) * Dm * Cw L' w' * (Dm * Wz φ (-(r : ℂ))) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hDm, hcomm, ← hcomm _ (-(r : ℂ))]
          simp only [Matrix.mul_assoc]
  have hTS : T = S + T * diagonal q * S := by
    calc conjPassiveCol_T L φ r w
        = Wz φ (r : ℂ) * (Dm * Cw L' w' * Dm + Cw L w * diagonal q * (Dm * Cw L' w' * Dm)) *
            Wz φ (-(r : ℂ)) := by rw [← h3]; rfl
      _ = S + Wz φ (r : ℂ) * Cw L w * (diagonal q * Wz φ (-(r : ℂ))) *
            (Wz φ (r : ℂ) * (Dm * Cw L' w' * Dm) * Wz φ (-(r : ℂ))) := by
          rw [Matrix.mul_add, Matrix.add_mul, hS']
          congr 1
          rw [conjPassiveCol_conj_mul, hS', ← hcomm]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (diagonal q), ← hcomm, Matrix.mul_assoc]
      _ = _ := by
          rw [hS', ← hcomm, hT]
          unfold conjPassiveCol_T
          simp only [Matrix.mul_assoc]
  -- the norms
  have hTn : ‖T‖ ≤ Q / w := by
    have h4 := conjPassiveCol_norm_of_opLe hQ hcap
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw] at h4
    rw [le_div_iff₀ hw]
    linarith
  have hqn : ‖(diagonal q : Matrix (Site l) (Site l) ℂ)‖ ≤ ε * w := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 hq
  have hSn : ‖S‖ ≤ 8 / 7 * (Q / w) := by
    have h4 : S = T - T * diagonal q * S := by
      nth_rewrite 1 [hTS]
      abel
    have h5 : ‖T * diagonal q * S‖ ≤ 1 / 8 * ‖S‖ := by
      refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hTn hqn (norm_nonneg _)
        (by positivity)).trans ?_)
      calc Q / w * (ε * w) = Q * ε := by field_simp
        _ ≤ _ := hQε
    have h6 : ‖S‖ ≤ ‖T‖ + ‖T * diagonal q * S‖ := by
      conv_lhs => rw [h4]
      exact norm_sub_le _ _
    linarith
  have hDin : ‖Di‖ ^ 2 ≤ 2 * w / w' := by
    have h4 : ‖Di‖ ≤ Real.sqrt (2 * w / w') := by
      rw [hDi, Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun x => ?_
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hD x)]
      refine Real.le_sqrt_of_sq_le ?_
      rw [inv_pow, inv_eq_one_div, div_le_div_iff₀ (pow_pos (hD x) 2) hw', one_mul]
      exact hDw x
    calc ‖Di‖ ^ 2 ≤ Real.sqrt (2 * w / w') ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      _ = _ := Real.sq_sqrt (by positivity)
  refine conjPassiveCol_opLe_of_norm ?_
  have h4 : conjPassiveCol_T L' φ r w' = Di * S * Di := by
    rw [hS]
    calc _ = (Di * Dm) * conjPassiveCol_T L' φ r w' * (Dm * Di) := by
          rw [hDD, hDD', Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw', h4]
  have h5 : ‖Di * S * Di‖ ≤ ‖Di‖ ^ 2 * ‖S‖ := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    calc _ ≤ ‖Di‖ * ‖S‖ * ‖Di‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = _ := by ring
  calc w' * ‖Di * S * Di‖ ≤ w' * (2 * w / w' * (8 / 7 * (Q / w))) :=
        mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul hDin hSn (norm_nonneg _) (by positivity)))
          hw'.le
    _ = 16 / 7 * Q := by field_simp; ring
    _ ≤ 3 * Q := by linarith

/-- The real matrix `C⁻¹ + i` of the base data (14.1) [wa:caps] in terms of the pencil of (4.2). -/
private theorem cpt_realL {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ Y : ℝ}
    (hγ : 0 < γ) (hY : 0 < Y) {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (hν : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν) (x z : Site l) :
    realL (baseData H0 E γ Y p ν) x z =
      (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν x z).re /
        (Real.sqrt (remVar γ p.2 * (ν x).im) * Real.sqrt (remVar γ p.2 * (ν z).im)) := by
  have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  obtain ⟨hd, hG⟩ := conjPassiveDil_root (Y := Y) (ν := fun _ => ν) (q := p) hH hγ hY hν
  change RootState (baseData H0 E γ Y p ν) at hd
  change (baseData H0 E γ Y p ν).G⁻¹ = _ at hG
  obtain ⟨h1, h2, H, E', h3, h4, h5⟩ := hd
  obtain ⟨-, -, h6⟩ := conjPassiveCol_Cinv _ h1 h4 h5
  have h7 : (baseData H0 E γ Y p ν).G⁻¹ = fieldPencil H E' (baseData H0 E γ Y p ν).β
      (baseData H0 E γ Y p ν).ν := by
    rw [h5, Matrix.nonsing_inv_nonsing_inv _ h4.1]
  rw [realL, of_apply, h6, ← h7, hG, Matrix.smul_apply, smul_eq_mul, ← Complex.ofReal_inv,
    ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  have hy : ∀ a, (baseData H0 E γ Y p ν).y a = (ν a).im / Y := fun a => by
    change (ν a / (Y : ℂ)).im = _
    rw [Complex.div_ofReal_im]
  have hsy : ∀ a, Real.sqrt ((ν a).im / Y) = Real.sqrt (ν a).im / Real.sqrt Y := fun a =>
    Real.sqrt_div (hν.2.2 a).le _
  have hb : (baseData H0 E γ Y p ν).β = Y ^ 2 * remVar γ p.2 := rfl
  rw [hy, hy, hsy, hsy, hb, Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
  have h8 := Real.sqrt_pos.2 (hν.2.2 x)
  have h9 := Real.sqrt_pos.2 (hν.2.2 z)
  have h10 := Real.sqrt_pos.2 hY
  have h11 := Real.sqrt_pos.2 hβ
  have h12 := Real.sq_sqrt hY.le
  have h13 := Real.sq_sqrt hβ.le
  have h14 : (Y ^ 2 * remVar γ p.2 * (Real.sqrt (ν x).im / Real.sqrt Y) *
      (Real.sqrt (ν z).im / Real.sqrt Y))⁻¹ * Y =
      (Real.sqrt (remVar γ p.2) * Real.sqrt (ν x).im *
        (Real.sqrt (remVar γ p.2) * Real.sqrt (ν z).im))⁻¹ := by
    have e1 : Y ^ 2 * remVar γ p.2 * (Real.sqrt (ν x).im / Real.sqrt Y) *
      (Real.sqrt (ν z).im / Real.sqrt Y) = Y * (Real.sqrt (remVar γ p.2) * Real.sqrt (ν x).im *
        (Real.sqrt (remVar γ p.2) * Real.sqrt (ν z).im)) := by
      field_simp
      rw [h12, h13]
    rw [e1, mul_inv, mul_comm Y⁻¹, mul_assoc, inv_mul_cancel₀ hY.ne', mul_one]
  rw [h14, div_eq_inv_mul]

/-- The largest widths of §14.6 along one base: between the states of the potentials `p₁`, `p'₁` at
the times `p₂ ≤ p'₂`, at the fixed shift `v`, the cap `Q` of `ωT_ω` at the first state gives the cap
`3Q` at the second one, at the same exponent and rate, when the diagonal terms `|p'₁ − p₁|`,
`β|ν|`, `β'|ν'|` are small against `v Im ν/Y²` and `Im ν' − Im ν` against `Im ν`. No bound of the
base matrix enters. -/
theorem conjPassiveTail_base {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) {p p' : (Site l → ℝ) × ℝ} {ν ν' : Site l → ℂ}
    (hν : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν)
    (hν' : IsPositiveRoot (respHam' H0 p'.1) E (remVar γ p'.2) ν') (hs : p.2 ≤ p'.2) {v Q ε : ℝ}
    (hv : 0 ≤ v) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hQ : 0 ≤ Q) (hQε : Q * ε ≤ 1 / 8)
    (hdiag : ∀ x, |p'.1 x - p.1 x| + remVar γ p.2 * ‖ν x‖ + remVar γ p'.2 * ‖ν' x‖ ≤
      ε / 2 * (v / Y ^ 2 * (ν x).im))
    (him : ∀ x, |(ν' x).im - (ν x).im| ≤ ε / 2 * (ν x).im) (φ : Site l → ℝ) (r : ℝ)
    (hcap : OpLe (passiveWidth (baseData H0 E γ Y p ν).β v • conjPassiveCol_T
      (realL (baseData H0 E γ Y p ν)) φ r (passiveWidth (baseData H0 E γ Y p ν).β v)) Q) :
    OpLe (passiveWidth (baseData H0 E γ Y p' ν').β v • conjPassiveCol_T
      (realL (baseData H0 E γ Y p' ν')) φ r (passiveWidth (baseData H0 E γ Y p' ν').β v))
        (3 * Q) := by
  have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have hβ' : 0 < remVar γ p'.2 := mul_pos hγ (Real.exp_pos _)
  have hββ : remVar γ p'.2 ≤ remVar γ p.2 := by
    unfold remVar
    gcongr
  have hd := (conjPassiveDil_root (Y := Y) (ν := fun _ => ν) (q := p) hH hγ hY hν).1
  have hd' := (conjPassiveDil_root (Y := Y) (ν := fun _ => ν') (q := p') hH hγ hY hν').1
  have hw : passiveWidth (baseData H0 E γ Y p ν).β v = 1 + v / Y ^ 2 / remVar γ p.2 := by
    change 1 + v / (Y ^ 2 * remVar γ p.2) = _
    rw [div_div]
  have hw' : passiveWidth (baseData H0 E γ Y p' ν').β v = 1 + v / Y ^ 2 / remVar γ p'.2 := by
    change 1 + v / (Y ^ 2 * remVar γ p'.2) = _
    rw [div_div]
  rw [hw] at hcap
  rw [hw']
  set u := v / Y ^ 2 with hu
  have hu0 : 0 ≤ u := by positivity
  set β := remVar γ p.2 with hβd
  set β' := remVar γ p'.2 with hβd'
  have hy : ∀ x, 0 < (ν x).im := hν.2.2
  have hy' : ∀ x, 0 < (ν' x).im := hν'.2.2
  have hD2 : ∀ x, (Real.sqrt (β * (ν x).im) / Real.sqrt (β' * (ν' x).im)) ^ 2 =
      β * (ν x).im / (β' * (ν' x).im) := fun x => by
    rw [div_pow, Real.sq_sqrt (mul_pos hβ (hy x)).le, Real.sq_sqrt (mul_pos hβ' (hy' x)).le]
  refine conjPassiveTail_cmp (conjPassiveCol_lap _ hd).1 (conjPassiveCol_lap _ hd').1
    (D := fun x => Real.sqrt (β * (ν x).im) / Real.sqrt (β' * (ν' x).im))
    (e := fun x => (p'.1 x - p.1 x - β' * (ν' x).re + β * (ν x).re) / (β' * (ν' x).im))
    (w := 1 + u / β) (w' := 1 + u / β') (by positivity) (by positivity)
    (fun x => div_pos (Real.sqrt_pos.2 (mul_pos hβ (hy x))) (Real.sqrt_pos.2 (mul_pos hβ' (hy' x))))
    (fun x z => ?_) hε hQ hQε (fun x => ?_) (fun x => ?_) φ r hcap
  · -- the entries
    change realL (baseData H0 E γ Y p' ν') x z = _ * realL (baseData H0 E γ Y p ν) x z + _
    rw [cpt_realL hH hγ hY hν', cpt_realL hH hγ hY hν, ← hβd, ← hβd']
    have h1 := (Real.sqrt_pos.2 (mul_pos hβ (hy x))).ne'
    have h2 := (Real.sqrt_pos.2 (mul_pos hβ (hy z))).ne'
    have h3 := (Real.sqrt_pos.2 (mul_pos hβ' (hy' x))).ne'
    have h4 := (Real.sqrt_pos.2 (mul_pos hβ' (hy' z))).ne'
    by_cases hxz : x = z
    · subst hxz
      have h5 : β' * (ν' x).im = Real.sqrt (β' * (ν' x).im) * Real.sqrt (β' * (ν' x).im) :=
        (Real.mul_self_sqrt (mul_pos hβ' (hν'.2.2 x)).le).symm
      rw [ite_eq_left rfl]
      have h6 : ∀ t : ℝ, t / (β' * (ν' x).im) =
          t / (Real.sqrt (β' * (ν' x).im) * Real.sqrt (β' * (ν' x).im)) := fun t => by rw [← h5]
      rw [h6]
      generalize Real.sqrt (β' * (ν' x).im) = a' at h3 ⊢
      generalize Real.sqrt (β * (ν x).im) = a at h1 ⊢
      field_simp
      simp only [fieldPencil, respHam', Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        one_apply_eq, diagonal_apply_eq, smul_eq_mul, Complex.sub_re, Complex.add_re,
        Complex.re_ofReal_mul, Complex.ofReal_re, Complex.one_re]
      ring
    · rw [ite_eq_right hxz, add_zero]
      field_simp
      simp [fieldPencil, respHam', hxz]
  · -- the diagonal
    have h1 : (((Real.sqrt (β * (ν x).im) / Real.sqrt (β' * (ν' x).im) : ℝ) : ℂ)) ^ 2 =
        ((β * (ν x).im / (β' * (ν' x).im) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, hD2]
    rw [h1]
    have hb1 : 0 < β * (ν x).im := mul_pos hβ (hy x)
    have hb2 : 0 < β' * (ν' x).im := mul_pos hβ' (hy' x)
    have e1 : (((p'.1 x - p.1 x - β' * (ν' x).re + β * (ν x).re) / (β' * (ν' x).im) : ℝ) : ℂ) -
        Complex.I * ((1 + u / β' : ℝ) : ℂ) =
        ((((p'.1 x - p.1 x : ℝ) : ℂ) - β' * ν' x + β * (ν x).re) -
          Complex.I * ((u * (ν' x).im : ℝ) : ℂ)) / ((β' * (ν' x).im : ℝ) : ℂ) := by
      have h2 : ((β' * (ν' x).im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hb2.ne'
      have h3 : (β' : ℂ) ≠ 0 := by exact_mod_cast hβ'.ne'
      have h4 : ν' x = ((ν' x).re : ℂ) + (ν' x).im * Complex.I := (Complex.re_add_im _).symm
      have h5 : ((ν' x).im : ℂ) ≠ 0 := by exact_mod_cast (hy' x).ne'
      conv_rhs => rw [h4]
      push_cast
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, mul_one, mul_zero, zero_add, add_zero]
      field_simp
      ring
    have e2 : ((((p'.1 x - p.1 x : ℝ) : ℂ) - β' * ν' x + β * (ν x).re) -
          Complex.I * ((u * (ν' x).im : ℝ) : ℂ)) / ((β' * (ν' x).im : ℝ) : ℂ) /
          ((β * (ν x).im / (β' * (ν' x).im) : ℝ) : ℂ) + Complex.I * ((1 + u / β : ℝ) : ℂ) =
        ((((p'.1 x - p.1 x : ℝ) : ℂ) - β' * ν' x + β * ν x) -
          Complex.I * ((u * ((ν' x).im - (ν x).im) : ℝ) : ℂ)) / ((β * (ν x).im : ℝ) : ℂ) := by
      have h2 : ((ν' x).im : ℂ) ≠ 0 := by exact_mod_cast (hy' x).ne'
      have h3 : (β' : ℂ) ≠ 0 := by exact_mod_cast hβ'.ne'
      have h5 : ((ν x).im : ℂ) ≠ 0 := by exact_mod_cast (hy x).ne'
      have h6 : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
      have h4 : (β : ℂ) * ν x = β * (ν x).re + β * (ν x).im * Complex.I := by
        conv_lhs => rw [← Complex.re_add_im (ν x)]
        ring
      rw [h4]
      push_cast
      field_simp
      ring
    rw [e1, e2, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb1, div_le_iff₀ hb1]
    have h7 : ‖(((p'.1 x - p.1 x : ℝ) : ℂ) - β' * ν' x + β * ν x) -
          Complex.I * ((u * ((ν' x).im - (ν x).im) : ℝ) : ℂ)‖ ≤
        |p'.1 x - p.1 x| + β * ‖ν x‖ + β' * ‖ν' x‖ + u * |(ν' x).im - (ν x).im| := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_add_le _ _).trans ?_
        have h8 := norm_sub_le ((p'.1 x - p.1 x : ℝ) : ℂ) (β' * ν' x)
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hβ'] at h8
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ]
        linarith
      · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg hu0]
    refine h7.trans ?_
    have h8 := hdiag x
    have h9 := mul_le_mul_of_nonneg_left (him x) hu0
    have h10 : ε * (1 + u / β) * (β * (ν x).im) = ε * (β * (ν x).im) + ε * (u * (ν x).im) := by
      field_simp
    rw [h10]
    have h11 : 0 ≤ ε * (β * (ν x).im) := by positivity
    linarith
  · -- the ratio of the widths
    rw [hD2, ← mul_div_assoc, le_div_iff₀ (mul_pos hβ' (hy' x))]
    have e1 : (1 + u / β') * (β' * (ν' x).im) = (β' + u) * (ν' x).im := by field_simp
    have e2 : 2 * (1 + u / β) * (β * (ν x).im) = 2 * ((β + u) * (ν x).im) := by field_simp
    rw [e1, e2]
    have h1 : (ν' x).im ≤ 2 * (ν x).im := by
      have h2 := (abs_le.1 (him x)).2
      have h3 := hy x
      nlinarith
    calc (β' + u) * (ν' x).im ≤ (β + u) * (2 * (ν x).im) :=
          mul_le_mul (by linarith) h1 (hy' x).le (by positivity)
      _ = _ := by ring

end Compare

/-! ### The increments of the potential -/

section Increments

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The increment test of a stage: the potential moves by at most one at every site between the
start `k_j` and every node of the stage. -/
def conjPassiveTail_incr (𝔪 : ℝ) (g : GridNodes n) (k : ℕ → ℕ) (j : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | ∀ t, k j ≤ t → t ≤ k (j + 1) → ∀ x,
    |gridX g (1 / 𝔪) t ω x - gridX g (1 / 𝔪) (k j) ω x| ≤ 1}

omit [NeZero l] in
private theorem cpt_X_meas (g : GridNodes n) (γ : ℝ) {k j : ℕ} (hk : k ≤ j) (x : Site l) :
    Measurable[gridPast j] fun ω : GridSpace (Site l) n Ωs => gridX g γ k ω x := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
  unfold gridX
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs with h
  · have hj : Measurable (fun ω : GridSpace (Site l) n Ωs => ω.2.1 i) :=
      Measurable.of_comap_le
        (le_sup_of_le_right (le_iSup₂_of_le i (lt_of_lt_of_le h hk) le_rfl))
    exact ((measurable_pi_apply x).comp hj).const_mul _
  · exact measurable_const

/-- The increment test belongs to the past at the end of its stage. -/
theorem conjPassiveTail_past (𝔪 : ℝ) (g : GridNodes n) {k : ℕ → ℕ} (hk : Monotone k) (j : ℕ) :
    MeasurableSet[gridPast (k (j + 1))]
      (conjPassiveTail_incr (l := l) (Ωs := Ωs) 𝔪 g k j) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k (j + 1))
  simp only [conjPassiveTail_incr, Set.ofPred_forall]
  refine MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun ht =>
    MeasurableSet.iInter fun x => ?_
  exact measurableSet_le (continuous_abs.measurable.comp
    ((cpt_X_meas g (1 / 𝔪) ht x).sub (cpt_X_meas g (1 / 𝔪) (hk (Nat.le_succ j)) x)))
    measurable_const

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The increment of the native path as a sum of scaled draws. -/
private theorem cpt_X_sum (g : GridNodes n) (γ : ℝ) (ω : GridSpace (Site l) n Ωs) (y : Site l)
    {a k : ℕ} (hak : a ≤ k) (hk : k ≤ n) : gridX g γ k ω y - gridX g γ a ω y =
      ∑ i ∈ Finset.Ico a k, Real.sqrt (g.stepVarN γ i) * drawAt ω i y := by
  induction k, hak using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ico_succ_top hak, ← ih (by omega)]
    have := congrFun (gridX_succ_sub g γ k (by omega) ω) y
    simp only [Pi.sub_apply] at this
    linarith

/-- The total variance of the steps between two nodes is at most `γ`. -/
private theorem cpt_var (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ n) : ∑ i ∈ Finset.Ico a b, g.stepVarN γ i ≤ γ := by
  have h1 : ∀ c, a ≤ c → c ≤ n → ∑ i ∈ Finset.Ico a c, g.stepVarN γ i =
      remVar γ (gridTime g a) - remVar γ (gridTime g c) := by
    intro c hac
    induction c, hac using Nat.le_induction with
    | base => simp
    | succ c hac ih =>
      intro hc
      rw [Finset.sum_Ico_succ_top hac, ih (by omega)]
      have h2 : g.stepVarN γ c = remVar γ (gridTime g c) - remVar γ (gridTime g (c + 1)) := by
        have h3 : c < n := hc
        have e1 : gridTime g c = g.time (Fin.castSucc ⟨c, h3⟩) := by
          unfold gridTime; congr 1; ext; simp; omega
        have e2 : gridTime g (c + 1) = g.time (Fin.succ ⟨c, h3⟩) := by
          unfold gridTime; congr 1; ext; simp; omega
        rw [GridNodes.stepVarN, dite_eq_left h3, GridNodes.stepVar, e1, e2]
      rw [h2]
      ring
  rw [h1 b hab hb]
  have h2 : remVar γ (gridTime g a) ≤ γ := by
    unfold remVar
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 (stb_time_nonneg g a))
    nlinarith
  have h3 : 0 < remVar γ (gridTime g b) := mul_pos hγ (Real.exp_pos _)
  linarith

/-- Given any past event at the start of a stage, some draw of the stage exceeds the bound of the
tests or the increment test holds, outside conditional probability `2l²e^{−𝔪/2}`. -/
theorem conjPassiveTail_jfb (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {𝔪 : ℝ} (h𝔪 : 0 < 𝔪) {k : ℕ → ℕ} (hk : StrictMono k) (j : ℕ)
    (hn : k (j + 1) ≤ n) :
    Return.JointFailureBound (gridMeasure P) (gridPast (k j))
      ({ω : GridSpace (Site l) n Ωs | ∀ i, k j ≤ i → i < k (j + 1) → i < n → ∀ y,
        |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))} ∩
        (conjPassiveTail_incr (l := l) (Ωs := Ωs) 𝔪 g k j)ᶜ)
      ((l : ℝ) ^ 2 * (2 * Real.exp (-𝔪 / 2))) := by
  classical
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hkj : k j < k (j + 1) := hk (Nat.lt_succ_self j)
  set X : ℝ := ∑ i ∈ Finset.range n, |g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))| with hX
  have hXi : ∀ i < n, g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ)) ≤ X := fun i hi =>
    (le_abs_self _).trans (Finset.single_le_sum
      (f := fun i => |g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 hi))
  set B : Site l → Set (GridSpace (Site l) n Ωs) := fun x =>
    {ω | ∃ i < (1 : ℕ), ∃ t, (fun i => k (j + i)) i ≤ t ∧ t ≤ (fun i => k (j + i)) (i + 1) ∧
      1 ≤ |∑ a ∈ Finset.Ico ((fun i => k (j + i)) i) t, boxInd X (drawAt ω a) *
        Real.sqrt (g.stepVarN (1 / 𝔪) a) *
        ∑ y, (if y = x then (1 : ℝ) else 0) * drawAt ω a y|} with hB
  have hsub : {ω : GridSpace (Site l) n Ωs | ∀ i, k j ≤ i → i < k (j + 1) → i < n → ∀ y,
        |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))} ∩
        (conjPassiveTail_incr (l := l) (Ωs := Ωs) 𝔪 g k j)ᶜ ⊆ ⋃ x, B x := by
    rintro ω ⟨h1, h2⟩
    simp only [conjPassiveTail_incr, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall,
      not_le] at h2
    obtain ⟨t, ht, ht', x, hx⟩ := h2
    refine Set.mem_iUnion.2 ⟨x, 0, one_pos, t, ht, ht', ?_⟩
    refine hx.le.trans (le_of_eq ?_)
    rw [cpt_X_sum g _ ω x ht (ht'.trans hn)]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨h3, h4⟩ := Finset.mem_Ico.1 ha
    have h5 : a < n := lt_of_lt_of_le h4 (ht'.trans hn)
    have h6 : boxInd X (drawAt ω a) = 1 := by
      unfold boxInd
      exact ite_eq_left fun y => (h1 a h3 (lt_of_lt_of_le h4 ht') h5 y).trans (hXi a h5)
    rw [h6, one_mul]
    simp
  have hone : ∀ x, Return.JointFailureBound (gridMeasure P) (gridPast (k j)) (B x)
      (2 * Real.exp (-𝔪 / 2)) := by
    intro x A hA
    have h1 := grid_condUnitMax (Site l) n Ωs P g (1 / 𝔪) X (Real.sqrt (1 / 𝔪)) 1 1
      (fun i => k (j + i)) (fun _ _ y => if y = x then (1 : ℝ) else 0) A hγ (Real.sqrt_pos.2 hγ)
      zero_le_one (fun a b hab => hk.monotone (Nat.add_le_add_left hab j))
      (fun _ _ => measurable_const) (fun i hi ω => ?_) (by simpa using hA)
    · have h2 : (gridMeasure P).real (A ∩ B x) ≤ 2 * Real.exp (-𝔪 / 2) *
          (gridMeasure P).real A := by
        refine h1.trans (le_of_eq ?_)
        rw [Real.sq_sqrt hγ.le]
        have : (-1 ^ 2 / (2 * (1 / 𝔪)) : ℝ) = -𝔪 / 2 := by field_simp
        rw [this]
        push_cast
        ring
      rw [measureReal_def, measureReal_def] at h2
      rw [← ENNReal.ofReal_toReal (measure_ne_top (gridMeasure P) (A ∩ B x)),
        ← ENNReal.ofReal_toReal (measure_ne_top (gridMeasure P) A),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal h2
    · obtain rfl : i = 0 := by omega
      rw [Real.sq_sqrt hγ.le]
      simp only [ite_pow, one_pow, zero_pow two_ne_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, mul_one, add_zero, zero_add]
      exact cpt_var g hγ hkj.le hn
  refine stb_jfb_le (le_of_eq ?_) (stb_jfb_mono hsub (stb_jfb_iUnion
    (r := fun _ : Site l => 2 * Real.exp (-𝔪 / 2)) (fun _ => by positivity) hone))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, stb_card]

/-- The test part of §14.6 with the increment test: for large `𝔪`, tests of the passive conjugation
at the exponent `D_* + 1`, which bound the draws of their stage, remain tests at the exponent `D_*`
when the increment test is added. -/
theorem conjPassiveTail_prob (B₀ DS : ℝ) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ (l : ℕ) [NeZero l], (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (N : ℕ)
      (k : ℕ → ℕ) (Hyp : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → Prop)
      (T : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → ℕ →
        Set (GridSpace (Site l) n Ωs)),
      StrictMono k → k N ≤ n →
      (∀ ℰ j, T ℰ j ⊆ {ω | ∀ i, k j ≤ i → i < k (j + 1) → i < n → ∀ y,
        |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))}) →
      StepTestsE (l := l) 𝔪 (DS + 1) P k N Hyp T →
      StepTestsE (l := l) 𝔪 DS P k N Hyp
        (fun ℰ j => T ℰ j ∩ conjPassiveTail_incr (l := l) (Ωs := Ωs) 𝔪 g k j) := by
  have hdecay := (isLittleO_exp_neg_mul_rpow_atTop (a := 1 / 2) (by norm_num)
    (-(2 * (B₀ + 1) + (DS + 1)))).bound (c := 1 / 128) (by norm_num)
  filter_upwards [hdecay, eventually_ge_atTop 2] with 𝔪 hdec h2
  intro l _ hl n Ωs _ P _ g N k Hyp T hk hkN hdraw hT
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  refine ⟨fun ℰ ℰ' j ω hj => ?_, fun ℰ hℰ => ⟨fun j hj => ?_, fun j hj => ?_⟩⟩
  · have := hT.1 ℰ ℰ' j ω hj
    simp only [Set.mem_inter_iff, this]
  · exact ((hT.2 ℰ hℰ).1 j hj).inter (conjPassiveTail_past 𝔪 g hk.monotone j)
  · have h1 := (hT.2 ℰ hℰ).2 j hj
    have h3 := conjPassiveTail_jfb (l := l) P g h𝔪0 hk j
      ((hk.monotone (Nat.succ_le_of_lt hj)).trans hkN)
    refine stb_jfb_le ?_ (stb_jfb_mono ?_ (stb_jfb_union (by positivity) (by positivity) h1 h3))
    · have h4 : 𝔪 ^ (-(DS + 1)) = 𝔪 ^ (-DS) / 𝔪 := by
        rw [neg_add, Real.rpow_add h𝔪0, Real.rpow_neg_one, div_eq_mul_inv]
      have h5 : 𝔪 ^ (-(DS + 1)) ≤ 𝔪 ^ (-DS) / 2 := by
        rw [h4]
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg h𝔪0.le _) (by norm_num) h2
      have h6 : (l : ℝ) ^ 2 * (2 * Real.exp (-𝔪 / 2)) ≤ 𝔪 ^ (-(DS + 1)) / 64 := by
        have h7 : (l : ℝ) ^ 2 ≤ 𝔪 ^ (2 * (B₀ + 1)) := by
          have e1 : 𝔪 ^ (2 * (B₀ + 1)) = (𝔪 ^ (B₀ + 1)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
            congr 1
            push_cast
            ring
          rw [e1]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2
        have h8 : Real.exp (-𝔪 / 2) ≤ 1 / 128 * 𝔪 ^ (-(2 * (B₀ + 1) + (DS + 1))) := by
          have h9 := hdec
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (Real.rpow_nonneg h𝔪0.le _)] at h9
          have e1 : -𝔪 / 2 = -(1 / 2) * 𝔪 := by ring
          rw [e1]
          exact h9
        calc (l : ℝ) ^ 2 * (2 * Real.exp (-𝔪 / 2)) ≤ 𝔪 ^ (2 * (B₀ + 1)) *
              (2 * (1 / 128 * 𝔪 ^ (-(2 * (B₀ + 1) + (DS + 1))))) := by gcongr
          _ = 𝔪 ^ (2 * (B₀ + 1)) * 𝔪 ^ (-(2 * (B₀ + 1) + (DS + 1))) / 64 := by ring
          _ = _ := by
            rw [← Real.rpow_add h𝔪0]
            congr 2
            ring
      linarith
    · intro ω hω
      by_contra hcon
      rw [Set.mem_union, not_or, Set.mem_compl_iff, not_not] at hcon
      refine hω ⟨hcon.1, ?_⟩
      by_contra h4
      exact hcon.2 ⟨hdraw ℰ j hcon.1, h4⟩

end Increments

end Anderson2D.Stage
