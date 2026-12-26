module

public import AndersonEdge.Stage.EdgeFrame
public import AndersonEdge.Warm.PotForm

/-!
# The conjugated passive bound at the start of the stages (§18.2)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm

noncomputable section

namespace AndersonEdge

/-! ### The passive matrix of one state -/

/-- `H = A + diag Z` is Hermitian. -/
private theorem startSlope_herm {l : ℕ} [NeZero l] (Z : Site l → ℝ) : (respHam Z).IsHermitian := by
  unfold respHam
  refine (hopping_isHermitian).add ?_
  rw [Matrix.IsHermitian, diagonal_conjTranspose]
  congr 1
  funext x
  simp

/-- The mesh `h = β/K` of the data of one state. -/
private theorem startSlope_h {l : ℕ} [NeZero l] (E u γ Y : ℝ) (p : (Site l → ℝ) × ℝ)
    (ν : Site l → ℂ) : (clData E u γ Y p ν).h = Y ^ 2 * remVar γ p.2 / (u / Y) := by
  simp only [clData, RespData.h]

/-- The entries of `C = β[√y]G[√y]` of the data of one state. -/
private theorem startSlope_C {l : ℕ} [NeZero l] (E u γ Y : ℝ) (p : (Site l → ℝ) × ℝ)
    (ν : Site l → ℂ) (x z : Site l) :
    (clData E u γ Y p ν).C x z = ((Y ^ 2 * remVar γ p.2 : ℝ) : ℂ) *
      (Real.sqrt ((ν x).im / Y) : ℂ) *
      (((Y⁻¹ : ℝ) : ℂ) * (fieldPencil (respHam p.1) E (remVar γ p.2) ν)⁻¹ x z) *
      (Real.sqrt ((ν z).im / Y) : ℂ) := by
  simp only [clData, RespData.C, RespData.y, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.div_ofReal_im]

/-- `C_ω = S P_ω⁻¹ S` with the pencil `P_ω` at the field of width `ω`. -/
private theorem startSlope_passiveC {l : ℕ} [NeZero l] (Z : Site l → ℝ) (E : ℝ) {β : ℝ}
    (hβ0 : 0 < β) (ν₀ νw : Site l → ℂ) (hroot : IsPositiveRoot (respHam Z) E β ν₀) {w : ℝ}
    (hw : 0 < w) (hνw : ∀ a, νw a = ν₀ a + Complex.I * ((w - 1 : ℝ) : ℂ) * ((ν₀ a).im : ℂ))
    (C S : Matrix (Site l) (Site l) ℂ)
    (hS : S = diagonal fun a => ((Real.sqrt (β * (ν₀ a).im) : ℝ) : ℂ))
    (hC : ∀ a b, C a b = (Real.sqrt (β * (ν₀ a).im) : ℂ) *
      (fieldPencil (respHam Z) E β ν₀)⁻¹ a b * (Real.sqrt (β * (ν₀ b).im) : ℂ)) :
    IsUnit (fieldPencil (respHam Z) E β νw).det ∧
      passiveC C w = S * (fieldPencil (respHam Z) E β νw)⁻¹ * S := by
  have hpos : ∀ a, 0 < (ν₀ a).im := hroot.2.2
  have hdetw : IsUnit (fieldPencil (respHam Z) E β νw).det :=
    isUnit_iff_ne_zero.mpr (root_det_ne_zero (startSlope_herm Z) hβ0 fun a => by
      have e : (νw a).im = w * (ν₀ a).im := by
        rw [hνw]
        simp [Complex.mul_im, Complex.mul_re]
        ring
      rw [e]
      exact mul_pos hw (hpos a))
  refine ⟨hdetw, ?_⟩
  have hsu : ∀ a, 0 < Real.sqrt (β * (ν₀ a).im) := fun a =>
    Real.sqrt_pos.mpr (mul_pos hβ0 (hpos a))
  have hSu : IsUnit S.det := by
    rw [hS, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun a _ => by exact_mod_cast (hsu a).ne'
  have hCm : C = S * (fieldPencil (respHam Z) E β ν₀)⁻¹ * S := by
    ext a b
    rw [hS, mul_diagonal, diagonal_mul, hC]
  have h1 : fieldPencil (respHam Z) E β νw =
      fieldPencil (respHam Z) E β ν₀ - (Complex.I * ((w - 1 : ℝ) : ℂ)) • (S * S) := by
    ext a b
    simp only [hS, diagonal_mul_diagonal, fieldPencil, Matrix.sub_apply, Matrix.smul_apply,
      diagonal_apply, smul_eq_mul]
    split_ifs with hab
    · subst hab
      have hs : (Real.sqrt (β * (ν₀ a).im) : ℂ) * (Real.sqrt (β * (ν₀ a).im) : ℂ) =
          (β : ℂ) * ((ν₀ a).im : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (mul_nonneg hβ0.le (hpos a).le)
      rw [hs, hνw]
      ring
    · simp
  have hCi : C⁻¹ = S⁻¹ * fieldPencil (respHam Z) E β ν₀ * S⁻¹ := by
    rw [hCm, Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hroot.1,
      Matrix.mul_assoc]
  have h2 : C⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) =
      S⁻¹ * fieldPencil (respHam Z) E β νw * S⁻¹ := by
    have h3 : S⁻¹ * (S * S) * S⁻¹ = 1 := by
      rw [← Matrix.mul_assoc S⁻¹, nonsing_inv_mul _ hSu, Matrix.one_mul, mul_nonsing_inv _ hSu]
    rw [hCi, h1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, h3]
  unfold passiveC
  rw [h2, Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hSu, Matrix.mul_assoc]

/-- The conditions on the size `u` in the slope bound. -/
private theorem startSlope_large {c₁ C Ab : ℝ} (hc₁ : 0 < c₁) (hC : 0 < C) (hAb : 1 ≤ Ab) :
    ∃ u₁ : ℝ, ∀ u : ℝ, u₁ ≤ u → 1 ≤ u ∧ C * (3 + Real.log u) ≤ u ∧
      128 * C ≤ 49 * c₁ ^ 2 * u ^ (dExp / Ab / 2) ∧ 16 * C ^ 2 ≤ 7 * c₁ ^ 2 * u ∧
      C ^ 3 ≤ u ^ 2 := by
  have hdE : 0 < dExp := by norm_num [dExp]
  have h1 : ∀ᶠ u : ℝ in atTop, C * (3 + Real.log u) ≤ u := by
    have h := (Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / (2 * C) by positivity))
    filter_upwards [h, eventually_ge_atTop (6 * C), eventually_ge_atTop 1] with u h1 h2 h3
    rw [Real.norm_of_nonneg (Real.log_nonneg h3), id, Real.norm_of_nonneg (by linarith)] at h1
    have h4 : C * Real.log u ≤ C * (1 / (2 * C) * u) := mul_le_mul_of_nonneg_left h1 hC.le
    have h5 : C * (1 / (2 * C) * u) = u / 2 := by field_simp
    linarith
  have h2 : ∀ᶠ u : ℝ in atTop, 128 * C / (49 * c₁ ^ 2) ≤ u ^ (dExp / Ab / 2) :=
    (tendsto_rpow_atTop (by have := one_pos.trans_le hAb; positivity)).eventually_ge_atTop _
  obtain ⟨u₁, h⟩ := eventually_atTop.1 ((eventually_ge_atTop (1 : ℝ)).and (h1.and (h2.and
    ((eventually_ge_atTop (16 * C ^ 2 / (7 * c₁ ^ 2))).and (eventually_ge_atTop (C ^ 3))))))
  refine ⟨u₁, fun u hu => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := h u hu
  refine ⟨g1, g2, ?_, ?_, g5.trans (le_self_pow₀ g1 (by norm_num))⟩
  · rwa [div_le_iff₀' (by positivity)] at g3
  · rwa [div_le_iff₀' (by positivity)] at g4

/-! ### The slope bound at the start -/

/-- The conjugated passive bound of §18.2 [inw:12.2] at one state of time `s₀ = dExp log 𝔟`: for a
potential that is small against `4 − A` at the scale `γu` and a positive root within `1/8` of the
free root, `‖e^φ ωC_ω e^{−φ}‖ ≤ C_sp` for every width `ω ≥ 1` and every `φ` of slope at most
`𝔟^{−3dExp/4}h^{1/2}` per bond, with an absolute constant `C_sp`. -/
theorem edgeSlope_state : ∃ Csp : ℝ, 0 < Csp ∧ ∀ c C Ab : ℝ, 0 < c → 0 < C → 1 ≤ Ab →
    ∃ u₁ : ℝ, ∀ B₀ u γ 𝔟 : ℝ, u₁ ≤ u → ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 l E m → ∀ (Z : Site l → ℝ) (s : ℝ) (ν : Site l → ℂ),
    s = dExp * Real.log 𝔟 → PotForm (γ * u) Z → IsPositiveRoot (respHam Z) E (remVar γ s) ν →
    (∀ x, ‖ν x / (m.im : ℂ) - m / (m.im : ℂ)‖ ≤ 1 / 8) →
    let d := clData E u γ m.im (Z, s) ν
    PassiveSlopeLine d (𝔟 ^ (-(3 / 4 * dExp)) * Real.sqrt d.h) Csp := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hinv⟩ := edgeConj_inverse
  refine ⟨9 / 7 * Real.sqrt C₁, by positivity, fun c C Ab hc hC hAb => ?_⟩
  have hdE : 0 < dExp := by norm_num [dExp]
  obtain ⟨u₁, hu₁⟩ := startSlope_large hc₁ hC hAb
  refine ⟨u₁, fun B₀ u γ 𝔟 hu l _ E m hEC Z s ν hs hZ hroot hν => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := hu₁ u hu
  obtain ⟨hγ, hγu, h𝔟, h𝔟2, hub, -, -, -, hfree⟩ := hEC.base
  have hu0 : 0 < u := by linarith
  have hY : 0 < m.im := hc.trans_le hEC.free.im_ge
  have hYC := hEC.free.im_le
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = m.im := ⟨_, rfl⟩
  rw [← hYd] at hY hYC hν ⊢
  -- the length factor `D = 𝔟^dExp`
  obtain ⟨D, hD⟩ : ∃ D, D = 𝔟 ^ dExp := ⟨_, rfl⟩
  have hD0 : 0 < D := hD ▸ Real.rpow_pos_of_pos h𝔟 _
  have hDu : u ^ (dExp / Ab) ≤ D := by
    have h1 := Real.rpow_le_rpow hu0.le hub
      (show 0 ≤ dExp / Ab by have := one_pos.trans_le hAb; positivity)
    rwa [← Real.rpow_mul h𝔟.le, mul_div_cancel₀ _ (by linarith : Ab ≠ 0), ← hD] at h1
  have hD1 : 1 ≤ D :=
    (Real.one_le_rpow g1 (by have := one_pos.trans_le hAb; positivity)).trans hDu
  have hDs : 128 * C ≤ 49 * c₁ ^ 2 * Real.sqrt D := by
    refine g3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) hDu)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    congr 1
    push_cast
    ring
  obtain ⟨β, hβ⟩ : ∃ β, β = remVar γ s := ⟨_, rfl⟩
  have hβD : β = γ / D := by
    rw [hβ, remVar, hs, Real.exp_neg, hD, Real.rpow_def_of_pos h𝔟, mul_comm dExp, div_eq_mul_inv]
  have hβ0 : 0 < β := by rw [hβD]; positivity
  rw [← hβ] at hroot
  -- the field
  have him : ∀ x, 7 / 8 * Y ≤ (ν x).im ∧ (ν x).im ≤ 9 / 8 * Y ∧
      |(ν x).re| ≤ C * (3 + Real.log u) := fun x => by
    have h1 := hν x
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le, div_le_iff₀ hY] at h1
    have h2 := (Complex.abs_im_le_norm _).trans h1
    have h3 := (Complex.abs_re_le_norm _).trans h1
    rw [Complex.sub_im, ← hYd, abs_le] at h2
    rw [Complex.sub_re] at h3
    have h4 := hEC.free.re_le
    have h5 : |(ν x).re| ≤ |(ν x).re - m.re| + |m.re| := by
      simpa using abs_add_le ((ν x).re - m.re) m.re
    have h6 : C * (3 + Real.log u) = C * (2 + Real.log u) + C := by ring
    exact ⟨by linarith, by linarith, by linarith⟩
  intro d w hw φ hφ
  have hdh : d.h = Y ^ 2 * remVar γ s / (u / Y) := startSlope_h E u γ Y (Z, s) ν
  have hhe : d.h = Y ^ 3 * γ / (u * D) := by
    rw [hdh, ← hβ, hβD]
    field_simp
  have hh0 : 0 < d.h := by rw [hhe]; positivity
  obtain ⟨q, hq⟩ : ∃ q, q = 𝔟 ^ (-(3 / 4 * dExp)) * Real.sqrt d.h := ⟨_, rfl⟩
  rw [← hq] at hφ
  have hqD : 𝔟 ^ (-(3 / 4 * dExp)) = D ^ (-(3 / 4 : ℝ)) := by
    rw [hD, ← Real.rpow_mul h𝔟.le]
    congr 1
    ring
  have hq0 : 0 ≤ q := by
    rw [hq]
    exact mul_nonneg (Real.rpow_nonneg h𝔟.le _) (Real.sqrt_nonneg _)
  have hq2 : q ^ 2 = d.h / (D * Real.sqrt D) := by
    have e1 : D * Real.sqrt D = D ^ (3 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hD0, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have e2 : (D ^ (-(3 / 4 : ℝ))) ^ 2 = (D ^ (3 / 2 : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le, ← Real.rpow_neg hD0.le]
      congr 1
      push_cast
      ring
    rw [hq, mul_pow, Real.sq_sqrt hh0.le, hqD, e1, e2]
    ring
  have hS1 : 1 ≤ Real.sqrt D := by rw [Real.one_le_sqrt]; exact hD1
  have hSS : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD0.le
  obtain ⟨T, hT⟩ : ∃ T, T = Real.sqrt D := ⟨_, rfl⟩
  rw [← hT] at hq2 hS1 hSS hDs
  -- the absorption
  obtain ⟨a, ha⟩ : ∃ a, a = w * (β * (7 / 8 * Y)) := ⟨_, rfl⟩
  have hw0 : 0 < w := by linarith
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha1 : γ * (7 / 8 * Y) / D ≤ a := by
    rw [ha, hβD]
    have : γ * (7 / 8 * Y) / D = 1 * (γ / D * (7 / 8 * Y)) := by ring
    rw [this]
    gcongr
  have hγ1 : γ ≤ 1 := (le_mul_of_one_le_right hγ.le g1).trans hγu
  have hq1 : q ≤ 1 := by
    have h1 : q ^ 2 ≤ 1 := by
      rw [hq2, hhe, div_div, div_le_one (by positivity)]
      have h2 : Y ^ 3 ≤ u ^ 2 := (pow_le_pow_left₀ hY.le hYC 3).trans g5
      calc Y ^ 3 * γ ≤ u ^ 2 * γ := by gcongr
        _ = u * (γ * u) := by ring
        _ ≤ u * 1 := by gcongr
        _ ≤ u * D * (D * T) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hD1
              (one_le_mul_of_one_le_of_one_le hD1 hS1)) hu0.le
    exact (sq_le_one_iff₀ hq0).1 h1
  have hqa : q ^ 2 ≤ c₁ ^ 2 * a / 2 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha1 (sq_nonneg c₁))
      zero_le_two)
    rw [hq2, hhe, div_div, div_le_iff₀ (by positivity)]
    have h1 : 16 * Y ^ 2 ≤ 7 * c₁ ^ 2 * u := (by gcongr : 16 * Y ^ 2 ≤ 16 * C ^ 2).trans g4
    have h2 : c₁ ^ 2 * (γ * (7 / 8 * Y) / D) / 2 * (u * D * (D * T)) =
        γ * Y * (7 * c₁ ^ 2 * u) / 16 * (D * T) := by field_simp; ring
    rw [h2]
    have h3 : 1 ≤ D * T := one_le_mul_of_one_le_of_one_le hD1 hS1
    calc Y ^ 3 * γ = γ * Y * (16 * Y ^ 2) / 16 * 1 := by ring
      _ ≤ γ * Y * (7 * c₁ ^ 2 * u) / 16 * (D * T) := by gcongr
  have hqγ : q ^ 2 * (γ * u) ≤ c₁ ^ 2 * a ^ 2 / 2 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ha1 2) (sq_nonneg c₁)) zero_le_two)
    have h1 : 128 * Y ≤ 49 * c₁ ^ 2 * T := by linarith
    have h2 : q ^ 2 * (γ * u) = γ ^ 2 * Y ^ 2 * (128 * Y) / (128 * D ^ 2 * T) := by
      rw [hq2, hhe]; field_simp
    have h3 : c₁ ^ 2 * (γ * (7 / 8 * Y) / D) ^ 2 / 2 =
        γ ^ 2 * Y ^ 2 * (49 * c₁ ^ 2 * T) / (128 * D ^ 2 * T) := by field_simp; ring
    rw [h2, h3]
    gcongr
  -- the pencil at the width `w`
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = max (γ * u) a := ⟨_, rfl⟩
  have hκγ : γ * u ≤ κ := hκ ▸ le_max_left _ _
  have hκ0 : 0 < κ := (mul_pos hγ hu0).trans_le hκγ
  have hκq : q * Real.sqrt κ ≤ c₁ * a := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt hκ0.le, mul_pow]
    have h1 : κ ≤ γ * u + a := by
      rw [hκ]; exact max_le (by linarith) (by linarith [mul_pos hγ hu0])
    calc q ^ 2 * κ ≤ q ^ 2 * (γ * u) + q ^ 2 * a := by
          rw [← mul_add]; gcongr
      _ ≤ c₁ ^ 2 * a ^ 2 / 2 + c₁ ^ 2 * a / 2 * a := by gcongr
      _ = _ := by ring
  have hZκ : PotForm κ Z := fun f => (hZ f).trans (by gcongr)
  obtain ⟨νw, hνw⟩ : ∃ νw : Site l → ℂ,
      νw = fun a => ν a + Complex.I * ((w - 1 : ℝ) : ℂ) * ((ν a).im : ℂ) := ⟨_, rfl⟩
  have hνim : ∀ x, (νw x).im = w * (ν x).im := fun x => by
    simp [hνw, Complex.mul_im, Complex.mul_re]
    ring
  have hνre : ∀ x, (νw x).re = (ν x).re := fun x => by
    simp [hνw, Complex.mul_im, Complex.mul_re]
  obtain ⟨S, hS⟩ : ∃ S : Matrix (Site l) (Site l) ℂ,
      S = diagonal fun a => ((Real.sqrt (β * (ν a).im) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hYc : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have hdC : ∀ x z, d.C x z = (Real.sqrt (β * (ν x).im) : ℂ) *
      (fieldPencil (respHam Z) E β ν)⁻¹ x z * (Real.sqrt (β * (ν z).im) : ℂ) := fun x z => by
    have e1 : d.C x z = ((Y ^ 2 * β : ℝ) : ℂ) * (Real.sqrt ((ν x).im / Y) : ℂ) *
        (((Y⁻¹ : ℝ) : ℂ) * (fieldPencil (respHam Z) E β ν)⁻¹ x z) *
        (Real.sqrt ((ν z).im / Y) : ℂ) := by
      rw [hβ]
      exact startSlope_C E u γ Y (Z, s) ν x z
    have e2 : ∀ x, Real.sqrt ((ν x).im / Y) =
        Real.sqrt (β * (ν x).im) / Real.sqrt (β * Y) := fun x => by
      rw [← Real.sqrt_div (mul_nonneg hβ0.le (hroot.2.2 x).le), mul_div_mul_left _ _ hβ0.ne']
    have e3 : (Real.sqrt (β * Y) : ℂ) * (Real.sqrt (β * Y) : ℂ) = (β : ℂ) * (Y : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (mul_nonneg hβ0.le hY.le)
    have e4 : (Real.sqrt (β * Y) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (mul_pos hβ0 hY)).ne'
    have e5 : ((Y ^ 2 * β : ℝ) : ℂ) * ((Y⁻¹ : ℝ) : ℂ) =
        (Real.sqrt (β * Y) : ℂ) * (Real.sqrt (β * Y) : ℂ) := by
      rw [e3]; push_cast; field_simp
    rw [e1, e2, e2]
    push_cast at e5 ⊢
    calc _ = ((Y : ℂ) ^ 2 * (β : ℂ) * (Y : ℂ)⁻¹) * ((Real.sqrt (β * (ν x).im) : ℂ) /
          (Real.sqrt (β * Y) : ℂ) * (fieldPencil (respHam Z) E β ν)⁻¹ x z *
          ((Real.sqrt (β * (ν z).im) : ℂ) / (Real.sqrt (β * Y) : ℂ))) := by ring
      _ = _ := by rw [e5]; field_simp
  obtain ⟨hdet, hCw⟩ :=
    startSlope_passiveC Z E hβ0 ν νw hroot hw0 (fun a => by rw [hνw]) d.C S hS hdC
  have hP1 : fieldPencil (respHam Z) E 1 (fun x => (β : ℂ) * νw x) =
      fieldPencil (respHam Z) E β νw := by
    ext x z
    by_cases hxz : x = z
    · subst hxz; simp [fieldPencil]
    · simp [fieldPencil, hxz]
  obtain ⟨Ep, hEp⟩ : ∃ Ep : Matrix (Site l) (Site l) ℂ,
      Ep = diagonal (fun x => ((Real.exp (φ x) : ℝ) : ℂ)) := ⟨_, rfl⟩
  obtain ⟨Em, hEm⟩ : ∃ Em : Matrix (Site l) (Site l) ℂ,
      Em = diagonal (fun x => ((Real.exp (-φ x) : ℝ) : ℂ)) := ⟨_, rfl⟩
  have hmp : Em * Ep = 1 := by
    rw [hEp, hEm, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    simp
  have hpm : Ep * Em = 1 := by
    rw [hEp, hEm, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    simp
  have hES : Ep * S = S * Ep := by
    rw [hEp, hS, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext x
    ring
  have hSE : S * Em = Em * S := by
    rw [hEm, hS, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext x
    ring
  rw [← hEp, ← hEm, hCw]
  intro v
  obtain ⟨P, hP⟩ : ∃ P, P = fieldPencil (respHam Z) E β νw := ⟨_, rfl⟩
  rw [← hP] at hdet hP1 ⊢
  obtain ⟨z, hz⟩ : ∃ z, z = (Ep * P⁻¹ * Em) *ᵥ (S *ᵥ v) := ⟨_, rfl⟩
  have hzg : (Ep * P * Em) *ᵥ z = S *ᵥ v := by
    rw [hz, mulVec_mulVec]
    have : Ep * P * Em * (Ep * P⁻¹ * Em) = 1 := by
      calc Ep * P * Em * (Ep * P⁻¹ * Em) = Ep * P * (Em * Ep) * P⁻¹ * Em := by
            simp only [Matrix.mul_assoc]
        _ = Ep * (P * P⁻¹) * Em := by rw [hmp, Matrix.mul_one, Matrix.mul_assoc Ep]
        _ = 1 := by rw [mul_nonsing_inv _ hdet, Matrix.mul_one, hpm]
    rw [this, one_mulVec]
  have hbound := hinv l κ a q E hκ0 ha0 (hκ ▸ le_max_right _ _) hq0 hq1 hκq
    (by linarith [hEC.energy_ge]) hEC.energy_le Z hZκ (fun x => (β : ℂ) * νw x)
    (fun x => by
      rw [Complex.re_ofReal_mul, hνre, abs_mul, abs_of_pos hβ0]
      calc β * |(ν x).re| ≤ γ * u := by
            refine mul_le_mul ?_ ((him x).2.2.trans g2) (abs_nonneg _) hγ.le
            rw [hβD]
            exact div_le_self hγ.le hD1
        _ ≤ κ := hκγ)
    (fun x => by
      rw [Complex.im_ofReal_mul, hνim, ha]
      have := (him x).1
      calc w * (β * (7 / 8 * Y)) ≤ w * (β * (ν x).im) := by gcongr
        _ = _ := by ring)
    φ hφ z (S *ᵥ v) (by rw [hP1, ← hEp, ← hEm]; exact hzg)
  have hSn : ∀ f : Site l → ℂ, ∑ x, ‖(S *ᵥ f) x‖ ^ 2 ≤ β * (9 / 8 * Y) * ∑ x, ‖f x‖ ^ 2 :=
    fun f => by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [hS, mulVec_diagonal, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (mul_nonneg hβ0.le (hroot.2.2 x).le)]
      have := (him x).2.1
      gcongr
  have hv : (Ep * ((w : ℂ) • (S * P⁻¹ * S)) * Em) *ᵥ v = (w : ℂ) • (S *ᵥ z) := by
    have hm : Ep * (S * P⁻¹ * S) * Em = S * (Ep * P⁻¹ * Em) * S := by
      calc Ep * (S * P⁻¹ * S) * Em = (Ep * S) * P⁻¹ * (S * Em) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hES, hSE]; simp only [Matrix.mul_assoc]
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_mulVec, hm, hz, mulVec_mulVec, mulVec_mulVec]
  rw [hv]
  have hvn : ∑ x, ‖((w : ℂ) • (S *ᵥ z)) x‖ ^ 2 = w ^ 2 * ∑ x, ‖(S *ᵥ z) x‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hvn, mul_pow, Real.sq_sqrt hC₁.le]
  have k1 := hSn z
  have k2 := hSn v
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ x, ‖v x‖ ^ 2 := ⟨_, rfl⟩
  rw [← hX] at k2 ⊢
  have k3 : a ^ 2 * ∑ x, ‖z x‖ ^ 2 ≤ C₁ * (β * (9 / 8 * Y) * X) :=
    hbound.trans (mul_le_mul_of_nonneg_left k2 hC₁.le)
  have k4 : 0 < β * (7 / 8 * Y) := by positivity
  have k5 : (β * (7 / 8 * Y)) ^ 2 * (w ^ 2 * ∑ x, ‖z x‖ ^ 2) ≤ C₁ * (β * (9 / 8 * Y) * X) := by
    refine le_trans (le_of_eq ?_) k3
    rw [ha]; ring
  refine le_of_mul_le_mul_left ?_ (pow_pos k4 2)
  calc (β * (7 / 8 * Y)) ^ 2 * (w ^ 2 * ∑ x, ‖(S *ᵥ z) x‖ ^ 2)
      ≤ (β * (7 / 8 * Y)) ^ 2 * (w ^ 2 * (β * (9 / 8 * Y) * ∑ x, ‖z x‖ ^ 2)) := by gcongr
    _ = β * (9 / 8 * Y) * ((β * (7 / 8 * Y)) ^ 2 * (w ^ 2 * ∑ x, ‖z x‖ ^ 2)) := by ring
    _ ≤ β * (9 / 8 * Y) * (C₁ * (β * (9 / 8 * Y) * X)) :=
        mul_le_mul_of_nonneg_left k5 (by positivity)
    _ = _ := by ring

/-- The condition R7 of the frame: on the start event, at the state before the first join, the
bound of `edgeSlope_state` for every correction, with one constant `C_sp` for all frames. -/
theorem edgeUnitFrame_slope : ∃ Csp : ℝ, 0 < Csp ∧ ∀ (c C ϑ₁ : ℝ)
    (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ), 0 < c → 0 < C →
    (edgeUnitFrame c C ϑ₁ CspF).SlopeOK Csp := by
  obtain ⟨Csp, hCsp, h⟩ := edgeSlope_state
  refine ⟨Csp, hCsp, fun c C ϑ₁ CspF hc hC Ab => ?_⟩
  by_cases hAb : 1 ≤ Ab
  swap
  · exact ⟨0, fun B₀ DS aρ CF t2 t6 t8 L₀ Ag u γ 𝔟 l _ E m n Ωs _ g N k Fam _ _ hU =>
      absurd hU.1 hAb⟩
  obtain ⟨u₁, h1⟩ := h c C Ab hc hC hAb
  obtain ⟨u₂, h2⟩ := eventually_atTop.1
    ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 0.45 by norm_num)).eventually
      (eventually_le_nhds (show (0 : ℝ) < 1 / 8 by norm_num)))
  refine ⟨max u₁ u₂, fun B₀ DS aρ CF t2 t6 t8 L₀ Ag u γ 𝔟 l _ E m n Ωs _ g N k Fam _ hu hU ω
    hω ℰ => ?_⟩
  have hF : EdgeFrame c C Ab B₀ L₀ Ag u γ 𝔟 l E m g N k := hU
  have hdiv := hF.2.2.2
  have hk : k 0 ≤ n := (hdiv.1.monotone (Nat.zero_le N)).trans hdiv.2.1
  have hs : gridTime g (k 0) = dExp * Real.log 𝔟 := hdiv.2.2.1
  have hclean := (edgeStart_node hk hω).1 (k 0) le_rfl
  obtain ⟨hsome, hflow, -, -, hpot⟩ := hclean
  obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 hsome
  have hroot := typicalImproveSteps_rootPath_root E γ _ m g ω (k 0) hν
  have hstate : stagePreE E u γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω 0 =
      clData E u γ m.im (gridX g γ (k 0) ω, gridTime g (k 0)) ν := by
    rw [(edgeStart_pre E u γ 𝔟 _ m g ℰ k ω).1, edgeDk, hν, Option.getD_some]
  have hfield : ∀ x, ‖ν x / (m.im : ℂ) - m / (m.im : ℂ)‖ ≤ 1 / 8 := by
    intro x
    obtain ⟨-, -, hsum, -⟩ := hflow
    have hbQ : ∀ d : RespData l, 0 ≤ bQty d := fun d =>
      add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sInf_nonneg fun _ h => h.1))
        (Real.iSup_nonneg fun _ => norm_nonneg _)
    have hbS : 0 ≤ bSum g (edgeDk E u γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω) (k 0) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.2 (g.strictMono.monotone
        (Fin.mk_le_mk.2 (min_le_min_right n (Nat.le_succ i))))) (hbQ _)
    have hsup : supNorm (fun y => (edgeDk E u γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω (k 0)).ν y -
        m / (m.im : ℂ)) ≤ u ^ (-(0.45 : ℝ)) := by
      linarith [hbQ (edgeDk E u γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω (k 0))]
    have hx : ‖(edgeDk E u γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω (k 0)).ν x - m / (m.im : ℂ)‖ ≤
        u ^ (-(0.45 : ℝ)) :=
      (le_ciSup (f := fun y => ‖(edgeDk E u γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω (k 0)).ν y -
        m / (m.im : ℂ)‖) (Finite.bddAbove_range _) x).trans hsup
    have hνx : (edgeDk E u γ (((l : ℝ) ^ 2) ^ (-aρ)) m g ω (k 0)).ν x = ν x / (m.im : ℂ) := by
      simp only [edgeDk, clData, hν, Option.getD_some]
    rw [hνx] at hx
    exact hx.trans (h2 u ((le_max_right _ _).trans hu))
  rw [hstate]
  exact h1 B₀ u γ 𝔟 ((le_max_left _ _).trans hu) l E m hF.2.1 (gridX g γ (k 0) ω)
    (gridTime g (k 0)) ν hs hpot hroot hfield

/-- The frame of the warm stage at the edge satisfies the record `UnitFrame.OK` of the step units,
with the constants `c, C` of the free data and an absolute constant `C_sp`. -/
theorem edgeUnitFrame_ok : ∃ Csp : ℝ, 0 < Csp ∧ ∀ (c C ϑ₁ : ℝ)
    (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ), 0 < c → 0 < C →
    (edgeUnitFrame c C ϑ₁ CspF).OK c C c C c Csp := by
  obtain ⟨Csp, hCsp, h⟩ := edgeUnitFrame_slope
  refine ⟨Csp, hCsp, fun c C ϑ₁ CspF hc hC => ?_⟩
  obtain ⟨hbase, hrootOK, hsym, hdelta⟩ := edgeUnitFrame_base c C ϑ₁ CspF hc hC
  obtain ⟨hstart, hpass⟩ := edgeUnitFrame_start c C ϑ₁ CspF
  exact ⟨hbase, hrootOK, hsym, hstart, hdelta, hpass, h c C ϑ₁ CspF hc hC⟩

end AndersonEdge
