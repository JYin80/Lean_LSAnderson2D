module

public import AndersonEdge.Warm.PotEvent
public import AndersonEdge.Warm.PotForm

/-!
# The spatial bounds on `[0, s₀]` (§18.2)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial Anderson2D.PathWarm
open Anderson2D.Warm
open scoped Real

noncomputable section

namespace AndersonEdge

/-! ### The data at a state with a positive root -/

/-- The data of §17.2 at a positive root form a root state. -/
private lemma cleanSpatial_rootState {l : ℕ} [NeZero l] {E u γ Y : ℝ} (hu : 0 < u) (hγ : 0 < γ)
    (hY : 0 < Y) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ)
    (h : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν) : RootState (clData E u γ Y p ν) := by
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hsc : fieldPencil ((Y : ℂ) • respHam p.1) (Y * E) (Y ^ 2 * remVar γ p.2)
      (fun x => ν x / (Y : ℂ)) = (Y : ℂ) • fieldPencil (respHam p.1) E (remVar γ p.2) ν := by
    ext x z
    by_cases hxz : x = z
    · subst hxz
      simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        diagonal_apply_eq, smul_eq_mul]
      push_cast
      field_simp
    · simp [fieldPencil, hxz]
  have hinv : ((Y : ℂ) • fieldPencil (respHam p.1) E (remVar γ p.2) ν)⁻¹ =
      ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam p.1) E (remVar γ p.2) ν)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_nonsing_inv _ h.1, Complex.ofReal_inv, mul_inv_cancel₀ hY0,
      one_smul]
  have hH : RealSym ((Y : ℂ) • respHam p.1) := by
    have h0 : RealSym (hopping l) := Probe.realSym_hopping
    have hd : (diagonal fun x => ((p.1 x : ℝ) : ℂ)).IsHermitian :=
      isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal _)
    refine ⟨(h0.1.add hd).smul (show IsSelfAdjoint (Y : ℂ) from Complex.conj_ofReal Y),
      fun x z => ?_⟩
    rw [Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, respHam, Matrix.add_apply,
      Complex.add_im, h0.2 x z]
    by_cases hxz : x = z
    · subst hxz
      simp
    · simp [hxz]
  refine ⟨show 0 < Y ^ 2 * remVar γ p.2 from mul_pos (pow_pos hY 2) (mul_pos hγ (Real.exp_pos _)),
    show 0 < u / Y from div_pos hu hY, (Y : ℂ) • respHam p.1, Y * E, hH,
    ⟨?_, fun x => ?_, fun x => ?_⟩, ?_⟩
  · change IsUnit (fieldPencil ((Y : ℂ) • respHam p.1) (Y * E) (Y ^ 2 * remVar γ p.2)
      (fun x => ν x / (Y : ℂ))).det
    rw [hsc, det_smul]
    exact IsUnit.mul (IsUnit.pow _ (isUnit_iff_ne_zero.2 hY0)) h.1
  · change ν x / (Y : ℂ) = (fieldPencil ((Y : ℂ) • respHam p.1) (Y * E) (Y ^ 2 * remVar γ p.2)
      (fun x => ν x / (Y : ℂ)))⁻¹ x x
    rw [hsc, hinv, Matrix.smul_apply, smul_eq_mul, ← h.2.1 x, Complex.ofReal_inv, div_eq_inv_mul]
  · change 0 < (ν x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (h.2.2 x) hY
  · change ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam p.1) E (remVar γ p.2) ν)⁻¹ =
      (fieldPencil ((Y : ℂ) • respHam p.1) (Y * E) (Y ^ 2 * remVar γ p.2)
        (fun x => ν x / (Y : ℂ)))⁻¹
    rw [hsc, hinv]

/-- `C = γe^{−s} D R D`, with `D = diag √y`, `y = Im ν`, and `R` the inverse of the pencil. -/
private lemma cleanSpatial_C {l : ℕ} [NeZero l] {E u γ Y : ℝ} (hY : 0 < Y)
    (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    (clData E u γ Y p ν).C = (remVar γ p.2 : ℂ) •
      (diagonal (fun x => (Real.sqrt (ν x).im : ℂ)) *
        (fieldPencil (respHam p.1) E (remVar γ p.2) ν)⁻¹ *
        diagonal (fun x => (Real.sqrt (ν x).im : ℂ))) := by
  ext a b
  have hs : ∀ x, Real.sqrt ((ν x / (Y : ℂ)).im) = Real.sqrt (ν x).im / Real.sqrt Y := fun x => by
    rw [Complex.div_ofReal_im, Real.sqrt_div' _ hY.le]
  have hsY : (Real.sqrt Y : ℂ) ^ 2 = Y := by rw [← Complex.ofReal_pow, Real.sq_sqrt hY.le]
  have hsY0 : (Real.sqrt Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hY).ne'
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  rw [Matrix.smul_apply, mul_diagonal, diagonal_mul]
  change ((Y ^ 2 * remVar γ p.2 : ℝ) : ℂ) * (Real.sqrt ((ν a / (Y : ℂ)).im) : ℂ) *
      (((Y⁻¹ : ℝ) : ℂ) * (fieldPencil (respHam p.1) E (remVar γ p.2) ν)⁻¹ a b) *
      (Real.sqrt ((ν b / (Y : ℂ)).im) : ℂ) = _
  rw [hs, hs, smul_eq_mul]
  push_cast
  field_simp
  rw [hsY]
  ring

/-- `ωC_ω` in terms of the pencil `M_ω = A + diag Z − E − diag ζ`, `ζ = γe^{−s}(ν + i(ω − 1)y)`:
`C_ω = γe^{−s} D M_ω^{−1} D` with `D = diag √y` (§18.2). -/
private lemma cleanSpatial_passive {l : ℕ} [NeZero l] {E u γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y)
    (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) (hy : ∀ x, 0 < (ν x).im)
    (hP : IsUnit (fieldPencil (respHam p.1) E (remVar γ p.2) ν).det) (w : ℝ)
    (hM : IsUnit (fieldPencil (respHam p.1) E 1 (fun x => (remVar γ p.2 : ℂ) *
      (ν x + Complex.I * ((w - 1 : ℝ) : ℂ) * ((ν x).im : ℂ)))).det) (x z : Site l) :
    passiveC (clData E u γ Y p ν).C w x z = (remVar γ p.2 : ℂ) * (Real.sqrt (ν x).im : ℂ) *
      (fieldPencil (respHam p.1) E 1 (fun x => (remVar γ p.2 : ℂ) *
        (ν x + Complex.I * ((w - 1 : ℝ) : ℂ) * ((ν x).im : ℂ))))⁻¹ x z *
      (Real.sqrt (ν z).im : ℂ) := by
  have hb : (remVar γ p.2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (mul_pos hγ (Real.exp_pos _)).ne'
  have hsq : ∀ x, (Real.sqrt (ν x).im : ℂ) ≠ 0 := fun x =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy x)).ne'
  have hsq2 : ∀ x, (Real.sqrt (ν x).im : ℂ) * (Real.sqrt (ν x).im : ℂ) = ((ν x).im : ℂ) :=
    fun x => by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
  obtain ⟨D, hD⟩ : ∃ D : Matrix (Site l) (Site l) ℂ,
      D = diagonal (fun x => (Real.sqrt (ν x).im : ℂ)) := ⟨_, rfl⟩
  obtain ⟨Di, hDi⟩ : ∃ Di : Matrix (Site l) (Site l) ℂ,
      Di = diagonal (fun x => (Real.sqrt (ν x).im : ℂ)⁻¹) := ⟨_, rfl⟩
  obtain ⟨P0, hP0⟩ : ∃ P0 : Matrix (Site l) (Site l) ℂ,
      P0 = fieldPencil (respHam p.1) E (remVar γ p.2) ν := ⟨_, rfl⟩
  obtain ⟨M, hM'⟩ : ∃ M : Matrix (Site l) (Site l) ℂ,
      M = fieldPencil (respHam p.1) E 1 (fun x => (remVar γ p.2 : ℂ) *
        (ν x + Complex.I * ((w - 1 : ℝ) : ℂ) * ((ν x).im : ℂ))) := ⟨_, rfl⟩
  have hDD : D * Di = 1 := by
    rw [hD, hDi, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun x => mul_inv_cancel₀ (hsq x))
  have hDD' : Di * D = 1 := by
    rw [hD, hDi, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun x => inv_mul_cancel₀ (hsq x))
  have hP' : IsUnit P0.det := hP0 ▸ hP
  have hM1 : IsUnit M.det := hM' ▸ hM
  have hC : (clData E u γ Y p ν).C = (remVar γ p.2 : ℂ) • (D * P0⁻¹ * D) := by
    rw [hD, hP0]
    exact cleanSpatial_C hY p ν
  have hCinv : ((clData E u γ Y p ν).C)⁻¹ = (remVar γ p.2 : ℂ)⁻¹ • (Di * P0 * Di) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hC, smul_mul_smul_comm, mul_inv_cancel₀ hb, one_smul]
    calc D * P0⁻¹ * D * (Di * P0 * Di) = D * P0⁻¹ * (D * Di) * P0 * Di := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hDD, Matrix.mul_one, Matrix.mul_assoc D, nonsing_inv_mul _ hP', Matrix.mul_one, hDD]
  have hMP : M = P0 - diagonal (fun x => (remVar γ p.2 : ℂ) *
      (Complex.I * ((w - 1 : ℝ) : ℂ) * ((ν x).im : ℂ))) := by
    rw [hM', hP0]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul,
        Complex.ofReal_one, one_mul]
      ring
    · simp [fieldPencil, hab]
  have hDM : Di * diagonal (fun x => (remVar γ p.2 : ℂ) *
      (Complex.I * ((w - 1 : ℝ) : ℂ) * ((ν x).im : ℂ))) * Di =
      ((remVar γ p.2 : ℂ) * (Complex.I * ((w - 1 : ℝ) : ℂ))) •
        (1 : Matrix (Site l) (Site l) ℂ) := by
    rw [hDi, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one, ← diagonal_smul]
    refine congrArg diagonal (funext fun x => ?_)
    rw [Pi.smul_apply, smul_eq_mul, mul_one, ← hsq2 x]
    have := hsq x
    field_simp
  have hsub : ((clData E u γ Y p ν).C)⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) •
      (1 : Matrix (Site l) (Site l) ℂ) = (remVar γ p.2 : ℂ)⁻¹ • (Di * M * Di) := by
    rw [hCinv, hMP, Matrix.mul_sub, Matrix.sub_mul, hDM, smul_sub, smul_smul,
      inv_mul_cancel_left₀ hb]
  have hres : passiveC (clData E u γ Y p ν).C w = (remVar γ p.2 : ℂ) • (D * M⁻¹ * D) := by
    rw [passiveC, hsub]
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hb, one_smul]
    calc Di * M * Di * (D * M⁻¹ * D) = Di * M * (Di * D) * M⁻¹ * D := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hDD', Matrix.mul_one, Matrix.mul_assoc Di, mul_nonsing_inv _ hM1, Matrix.mul_one,
            hDD']
  rw [hres, Matrix.smul_apply, hD, mul_diagonal, diagonal_mul, smul_eq_mul, hM']
  ring

/-! ### The node conditions and the hypotheses of the conjugated pencil -/

/-- At a node: `7Y/8 ≤ y ≤ 9Y/8` and `|Re ν| ≤ C(2 + log u) + C/8`. -/
private lemma cleanSpatial_node {Ab B₀ c C u γ 𝔟 E : ℝ} {L : ℕ} [NeZero L] {m : ℂ} (hc : 0 < c)
    (h : EdgeClean Ab B₀ c C u γ 𝔟 L E m) {p : (Site L → ℝ) × ℝ} {ν₀ : Site L → ℂ}
    (hmar : comparisonNode_margin E u γ c m p ν₀) (x : Site L) :
    7 / 8 * m.im ≤ (ν₀ x).im ∧ (ν₀ x).im ≤ 9 / 8 * m.im ∧
      |(ν₀ x).re| ≤ C * (2 + Real.log u) + C / 8 := by
  have hY : 0 < m.im := hc.trans_le h.free.im_ge
  have h1 : ‖ν₀ x / (m.im : ℂ) - m / (m.im : ℂ)‖ ≤ 1 / 8 :=
    (le_ciSup (f := fun x => ‖ν₀ x / (m.im : ℂ) - m / (m.im : ℂ)‖)
      (Set.finite_range _).bddAbove x).trans hmar.2.1
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY, div_le_iff₀ hY] at h1
  have him := (Complex.abs_im_le_norm (ν₀ x - m)).trans h1
  have hre := (Complex.abs_re_le_norm (ν₀ x - m)).trans h1
  rw [Complex.sub_im, abs_le] at him
  rw [Complex.sub_re] at hre
  have h2 := h.free.re_le
  have h3 := h.free.im_le
  refine ⟨by linarith, by linarith, ?_⟩
  have := abs_sub_abs_le_abs_sub (ν₀ x).re m.re
  linarith

/-- The slope `q = μ(Y³γe^{−s}/u)^{1/2}` and the shift `a = (7/8)ωγe^{−s}Y` satisfy `q ≤ 1` and
`q√κ ≤ c₀a` for `κ = max(γu, a)`. -/
private lemma cleanSpatial_slope {C u γ s Y w μ c₀ : ℝ} (hu : 0 < u) (hγ : 0 < γ)
    (hγu : γ * u ≤ 1) (hs : 0 ≤ s) (hY : 0 < Y) (hYC : Y ≤ C) (hw : 1 ≤ w) (hμ : 0 ≤ μ)
    (hc₀ : 0 < c₀) (hI : μ ^ 2 * C * Real.exp s ≤ 49 / 64 * c₀ ^ 2)
    (hII : μ ^ 2 * C ^ 2 ≤ 7 / 8 * c₀ ^ 2 * u) (hIII : μ ^ 2 * C ^ 3 ≤ u ^ 2) :
    μ * Real.sqrt (Y ^ 3 * remVar γ s / u) ≤ 1 ∧
      μ * Real.sqrt (Y ^ 3 * remVar γ s / u) *
        Real.sqrt (max (γ * u) (7 / 8 * w * remVar γ s * Y)) ≤
          c₀ * (7 / 8 * w * remVar γ s * Y) := by
  obtain ⟨β, hβ⟩ : ∃ β, β = remVar γ s := ⟨_, rfl⟩
  rw [← hβ]
  have hβ0 : 0 < β := hβ ▸ mul_pos hγ (Real.exp_pos _)
  have hγβ : γ = β * Real.exp s := by
    rw [hβ, remVar, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hβγ : β ≤ γ := by
    rw [hγβ]
    exact le_mul_of_one_le_right hβ0.le (Real.one_le_exp hs)
  have hC : 0 < C := hY.trans_le hYC
  have hh0 : 0 ≤ Y ^ 3 * β / u := by positivity
  have hq2 : (μ * Real.sqrt (Y ^ 3 * β / u)) ^ 2 = μ ^ 2 * (Y ^ 3 * β / u) := by
    rw [mul_pow, Real.sq_sqrt hh0]
  have hq0 : 0 ≤ μ * Real.sqrt (Y ^ 3 * β / u) := mul_nonneg hμ (Real.sqrt_nonneg _)
  have ha0 : 0 ≤ 7 / 8 * w * β * Y := by
    have : 0 ≤ w := zero_le_one.trans hw
    positivity
  have hY3 : Y ^ 3 ≤ C ^ 3 := pow_le_pow_left₀ hY.le hYC 3
  have hY2 : Y ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ hY.le hYC 2
  have hq1 : μ ^ 2 * (Y ^ 3 * β / u) ≤ 1 := by
    have h1 : β * u ≤ 1 := (mul_le_mul_of_nonneg_right hβγ hu.le).trans hγu
    have h2 : μ ^ 2 * Y ^ 3 ≤ u ^ 2 :=
      (mul_le_mul_of_nonneg_left hY3 (sq_nonneg μ)).trans hIII
    rw [mul_div_assoc', div_le_one hu]
    refine le_of_mul_le_mul_right ?_ hu
    calc μ ^ 2 * (Y ^ 3 * β) * u = (μ ^ 2 * Y ^ 3) * (β * u) := by ring
      _ ≤ u ^ 2 * 1 := mul_le_mul h2 h1 (mul_nonneg hβ0.le hu.le) (sq_nonneg _)
      _ = u * u := by ring
  refine ⟨?_, ?_⟩
  · rw [← hq2] at hq1
    exact (pow_le_one_iff_of_nonneg hq0 two_ne_zero).1 hq1
  refine (pow_le_pow_iff_left₀ (mul_nonneg hq0 (Real.sqrt_nonneg _))
    (mul_nonneg hc₀.le ha0) two_ne_zero).1 ?_
  have hκ0 : 0 ≤ max (γ * u) (7 / 8 * w * β * Y) := le_max_of_le_left (mul_nonneg hγ.le hu.le)
  rw [mul_pow, Real.sq_sqrt hκ0, hq2]
  have hw2 : 1 ≤ w ^ 2 := one_le_pow₀ hw
  rcases le_total (7 / 8 * w * β * Y) (γ * u) with hle | hle
  · rw [max_eq_left hle]
    have h1 : μ ^ 2 * Y * Real.exp s ≤ 49 / 64 * c₀ ^ 2 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYC (sq_nonneg μ))
        (Real.exp_pos s).le).trans hI
    calc μ ^ 2 * (Y ^ 3 * β / u) * (γ * u) = (β ^ 2 * Y ^ 2) * (μ ^ 2 * Y * Real.exp s) := by
          rw [hγβ]
          field_simp
      _ ≤ (β ^ 2 * Y ^ 2) * (49 / 64 * c₀ ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (β ^ 2 * Y ^ 2) * (49 / 64 * c₀ ^ 2) * w ^ 2 :=
          le_mul_of_one_le_right (by positivity) hw2
      _ = (c₀ * (7 / 8 * w * β * Y)) ^ 2 := by ring
  · rw [max_eq_right hle]
    have h1 : μ ^ 2 * Y ^ 2 ≤ 7 / 8 * c₀ ^ 2 * u * w :=
      ((mul_le_mul_of_nonneg_left hY2 (sq_nonneg μ)).trans hII).trans
        (le_mul_of_one_le_right (by positivity) hw)
    have h2 : μ ^ 2 * (Y ^ 3 * β / u) ≤ c₀ ^ 2 * (7 / 8 * w * β * Y) := by
      rw [mul_div_assoc', div_le_iff₀ hu]
      calc μ ^ 2 * (Y ^ 3 * β) = (μ ^ 2 * Y ^ 2) * (β * Y) := by ring
        _ ≤ (7 / 8 * c₀ ^ 2 * u * w) * (β * Y) :=
            mul_le_mul_of_nonneg_right h1 (mul_nonneg hβ0.le hY.le)
        _ = c₀ ^ 2 * (7 / 8 * w * β * Y) * u := by ring
    refine (mul_le_mul_of_nonneg_right h2 ha0).trans_eq ?_
    ring

/-- The hypotheses of the conjugated pencil at width `ω` at a node, with `a = (7/8)ωγe^{−s}Y`,
`κ = max(γu, a)` and `ζ = γe^{−s}(ν + i(ω − 1)y)`. -/
private lemma cleanSpatial_pencil {Ab B₀ c C u γ 𝔟 E : ℝ} {L : ℕ} [NeZero L] {m : ℂ} (hc : 0 < c)
    (h : EdgeClean Ab B₀ c C u γ 𝔟 L E m) (hlog : C * (2 + Real.log u) + C / 8 ≤ u)
    (hu : 0 < u) {p : (Site L → ℝ) × ℝ} {ν₀ : Site L → ℂ} (hs : 0 ≤ p.2)
    (hmar : comparisonNode_margin E u γ c m p ν₀) (hZ : PotForm (γ * u) p.1) {w : ℝ}
    (hw : 1 ≤ w) :
    0 < max (γ * u) (7 / 8 * w * remVar γ p.2 * m.im) ∧ 0 < 7 / 8 * w * remVar γ p.2 * m.im ∧
      4 - max (γ * u) (7 / 8 * w * remVar γ p.2 * m.im) ≤ E ∧
      PotForm (max (γ * u) (7 / 8 * w * remVar γ p.2 * m.im)) p.1 ∧
      (∀ x, |((remVar γ p.2 : ℂ) *
          (ν₀ x + Complex.I * ((w - 1 : ℝ) : ℂ) * ((ν₀ x).im : ℂ))).re| ≤
        max (γ * u) (7 / 8 * w * remVar γ p.2 * m.im)) ∧
      ∀ x, 7 / 8 * w * remVar γ p.2 * m.im ≤ ((remVar γ p.2 : ℂ) *
          (ν₀ x + Complex.I * ((w - 1 : ℝ) : ℂ) * ((ν₀ x).im : ℂ))).im := by
  obtain ⟨hγ, -⟩ := h.base
  have hY : 0 < m.im := hc.trans_le h.free.im_ge
  have hβ0 : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have hβγ : remVar γ p.2 ≤ γ :=
    mul_le_of_le_one_right hγ.le (Real.exp_le_one_iff.2 (neg_nonpos.2 hs))
  have hγu0 : 0 < γ * u := mul_pos hγ hu
  have hw0 : 0 < w := zero_lt_one.trans_le hw
  refine ⟨lt_max_of_lt_left hγu0, by positivity, ?_, ?_, fun x => ?_, fun x => ?_⟩
  · linarith [h.energy_ge, le_max_left (γ * u) (7 / 8 * w * remVar γ p.2 * m.im)]
  · intro f
    refine (hZ f).trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · have hre : ((remVar γ p.2 : ℂ) *
        (ν₀ x + Complex.I * ((w - 1 : ℝ) : ℂ) * ((ν₀ x).im : ℂ))).re =
        remVar γ p.2 * (ν₀ x).re := by
      simp
    rw [hre, abs_mul, abs_of_pos hβ0]
    refine le_trans ?_ (le_max_left _ _)
    exact mul_le_mul hβγ ((cleanSpatial_node hc h hmar x).2.2.trans hlog) (abs_nonneg _) hγ.le
  · have him : ((remVar γ p.2 : ℂ) *
        (ν₀ x + Complex.I * ((w - 1 : ℝ) : ℂ) * ((ν₀ x).im : ℂ))).im =
        remVar γ p.2 * w * (ν₀ x).im := by
      simp
      ring
    rw [him]
    have := mul_le_mul_of_nonneg_left (cleanSpatial_node hc h hmar x).1
      (mul_nonneg hβ0.le hw0.le)
    linarith

/-! ### Sizes for large `u` -/

private lemma cleanSpatial_large (C M c₀ K Ab : ℝ) (hC : 0 < C) (hc₀ : 0 < c₀) (hAb : 1 ≤ Ab) :
    ∃ u₁ : ℝ, ∀ u : ℝ, u₁ ≤ u → 0 < u ∧ 1 ≤ u ∧ C * (2 + Real.log u) + C / 8 ≤ u ∧
      M ^ 2 * C ^ 2 ≤ 7 / 8 * c₀ ^ 2 * u ∧ M ^ 2 * C ^ 3 ≤ u ^ 2 ∧
      K ≤ u ^ (dExp / (4 * Ab)) := by
  have hd : (0 : ℝ) < dExp := by unfold dExp; norm_num
  have hδ : 0 < dExp / (4 * Ab) := div_pos hd (by linarith)
  have h1 : ∀ᶠ u : ℝ in atTop, 1 ≤ u ∧ 25 * C ^ 2 ≤ u ∧ M ^ 2 * C ^ 2 / (7 / 8 * c₀ ^ 2) ≤ u ∧
      M ^ 2 * C ^ 3 ≤ u ∧ K ≤ u ^ (dExp / (4 * Ab)) :=
    (eventually_ge_atTop 1).and ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and ((tendsto_rpow_atTop hδ).eventually_ge_atTop K))))
  obtain ⟨u₁, h⟩ := eventually_atTop.1 h1
  refine ⟨u₁, fun u hu => ?_⟩
  obtain ⟨hu1, h25, hII, hIII, hK⟩ := h u hu
  have hu0 : 0 < u := by linarith
  refine ⟨hu0, hu1, ?_, ?_, ?_, hK⟩
  · have hlog : Real.log u ≤ 2 * Real.sqrt u := by
      have h2 := Real.log_le_rpow_div hu0.le (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [← Real.sqrt_eq_rpow] at h2
      linarith
    have hs1 : 1 ≤ Real.sqrt u := Real.one_le_sqrt.2 hu1
    have hs5 : 5 * C ≤ Real.sqrt u :=
      Real.le_sqrt_of_sq_le (by rw [mul_pow]; norm_num; linarith)
    have h3 := mul_le_mul_of_nonneg_right hs5 (Real.sqrt_nonneg u)
    rw [Real.mul_self_sqrt hu0.le] at h3
    have h4 := mul_le_mul_of_nonneg_left hlog hC.le
    have h5 := mul_le_mul_of_nonneg_left hs1 hC.le
    linarith
  · rw [div_le_iff₀ (by positivity)] at hII
    linarith
  · exact hIII.trans (le_self_pow₀ hu1 two_ne_zero)

/-- `𝔟^{dExp/4} ≥ u^{dExp/(4A_b)}` and `(𝔟^{dExp/4})⁴ = 𝔟^{dExp}` when `u ≤ 𝔟^{A_b}`. -/
private lemma cleanSpatial_scale {Ab u 𝔟 : ℝ} (hAb : 1 ≤ Ab) (hu : 0 ≤ u) (h𝔟 : 0 < 𝔟)
    (hub : u ≤ 𝔟 ^ Ab) :
    u ^ (dExp / (4 * Ab)) ≤ 𝔟 ^ (dExp / 4) ∧ 𝔟 ^ dExp = (𝔟 ^ (dExp / 4)) ^ 4 := by
  have hd : (0 : ℝ) < dExp := by unfold dExp; norm_num
  have hAb0 : 0 < Ab := by linarith
  constructor
  · have h := Real.rpow_le_rpow hu hub (show 0 ≤ dExp / (4 * Ab) by positivity)
    rwa [← Real.rpow_mul h𝔟.le, show Ab * (dExp / (4 * Ab)) = dExp / 4 by field_simp] at h
  · rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟.le]
    norm_num

/-- `e^s ≤ 𝔟^{dExp}` for `s ≤ dExp log 𝔟`. -/
private lemma cleanSpatial_exp {s 𝔟 : ℝ} (h𝔟 : 0 < 𝔟) (hs : s ≤ dExp * Real.log 𝔟) :
    Real.exp s ≤ 𝔟 ^ dExp := by
  rw [Real.rpow_def_of_pos h𝔟, mul_comm (Real.log 𝔟)]
  exact Real.exp_le_exp.2 hs

/-- A stretched exponential beats a fixed power. -/
private lemma cleanSpatial_small (K q δ : ℝ) (hδ : 0 < δ) :
    ∃ u₁ : ℝ, ∀ u : ℝ, u₁ ≤ u → K * u ^ q * Real.exp (-u ^ δ) ≤ 1 := by
  have h1 : Tendsto (fun u : ℝ => K * ((u ^ δ) ^ (q / δ) * Real.exp (-1 * u ^ δ))) atTop
      (nhds (K * 0)) :=
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (q / δ) 1 one_pos).comp
      (tendsto_rpow_atTop hδ)).const_mul K
  have h2 : ∀ᶠ u : ℝ in atTop, K * ((u ^ δ) ^ (q / δ) * Real.exp (-1 * u ^ δ)) ≤ 1 :=
    h1.eventually (eventually_le_nhds (by rw [mul_zero]; exact one_pos))
  obtain ⟨u₁, h⟩ := eventually_atTop.1 (h2.and (eventually_ge_atTop 0))
  refine ⟨u₁, fun u hu => ?_⟩
  obtain ⟨h3, hu0⟩ := h u hu
  have e : (u ^ δ) ^ (q / δ) = u ^ q := by
    rw [← Real.rpow_mul hu0, mul_div_cancel₀ q hδ.ne']
  rw [e, neg_one_mul, ← mul_assoc] at h3
  exact h3

/-! ### The weights -/

/-- `|(1 + a)^b − (1 + c)^b| ≤ |a − c|` for `a, c ≥ 0` and `0 < b ≤ 1`. -/
private lemma cleanSpatial_lip {a c b : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 < b) (hb1 : b ≤ 1) :
    |(1 + a) ^ b - (1 + c) ^ b| ≤ |a - c| := by
  have key : ∀ a c : ℝ, 0 ≤ c → c ≤ a → (1 + a) ^ b - (1 + c) ^ b ≤ a - c := by
    intro a c hc hca
    have hx : 0 < 1 + c := by linarith
    have hr : 1 ≤ (1 + a) / (1 + c) := by
      rw [le_div_iff₀ hx]
      linarith
    have h1 : (1 + a) ^ b = (1 + c) ^ b * ((1 + a) / (1 + c)) ^ b := by
      rw [← Real.mul_rpow hx.le (zero_le_one.trans hr), mul_div_cancel₀ _ hx.ne']
    have h2 : ((1 + a) / (1 + c)) ^ b ≤ (1 + a) / (1 + c) := by
      have := Real.rpow_le_rpow_of_exponent_le hr hb1
      rwa [Real.rpow_one] at this
    have h3 : (1 + c) ^ b ≤ 1 + c := by
      have := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + c by linarith) hb1
      rwa [Real.rpow_one] at this
    have h4 : (1 + c) ^ b * ((1 + a) / (1 + c) - 1) ≤ (1 + c) * ((1 + a) / (1 + c) - 1) :=
      mul_le_mul_of_nonneg_right h3 (by linarith)
    have h5 : (1 + c) * ((1 + a) / (1 + c) - 1) = a - c := by
      field_simp
      ring
    have h6 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hx.le b)
    rw [← h1] at h6
    linarith
  rcases le_total c a with h | h
  · have h1 : (1 + c) ^ b ≤ (1 + a) ^ b := Real.rpow_le_rpow (by linarith) (by linarith) hb.le
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact key a c hc h
  · have h1 : (1 + a) ^ b ≤ (1 + c) ^ b := Real.rpow_le_rpow (by linarith) (by linarith) hb.le
    rw [abs_sub_comm, abs_sub_comm a c, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact key c a ha h

/-! ### The bounds of §18.2 -/

/-- The event of the potential of §18.2: outside probability `u^{−D_*}`, at every node of `[0, s₀]`
the potential is small against `4 − A` at the scale `γu`. -/
theorem edgePot_event (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∀ Ab B₀ DS : ℝ, 1 ≤ Ab → 40 < B₀ → 0 < DS →
    ∃ Ag u₀ : ℝ, ∀ u γ 𝔟 : ℝ, u₀ ≤ u → ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 → g.MeshCond ((L : ℝ) ^ 2) Ag →
    (gridMeasure P).real {ω : GridSpace (Site L) n Ωs | ¬ ∀ k : ℕ, k ≤ n →
      PotForm (γ * u) (gridX g γ k ω)} ≤ u ^ (-DS) := by
  intro Ab B₀ DS hAb hB₀ hDS
  obtain ⟨Ag, u₀, h⟩ := edgePot_smoothed c C hc hC Ab B₀ DS hAb hB₀ hDS
  refine ⟨Ag, max u₀ 1024, fun u γ 𝔟 hu L _ E m hE n Ωs _ P _ g hlast hmesh => ?_⟩
  have hu0 : 0 < u := by linarith [(le_max_right u₀ 1024).trans hu]
  have hγ := hE.base.1
  have hκ : 0 < γ * u := mul_pos hγ hu0
  have hδ : u ^ (-(0.4 : ℝ)) ≤ 1 / 8 := by
    have h1 : (1024 : ℝ) ^ (0.4 : ℝ) = 16 := by
      rw [show (1024 : ℝ) = 2 ^ (10 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h2 : (16 : ℝ) ≤ u ^ (0.4 : ℝ) := h1 ▸
      Real.rpow_le_rpow (by norm_num) ((le_max_right _ _).trans hu) (by norm_num)
    rw [Real.rpow_neg hu0.le, one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  have : IsProbabilityMeasure (stdGauss (Site L)) := by
    unfold stdGauss
    infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := by
    unfold gridMeasure
    infer_instance
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (h u γ 𝔟 ((le_max_left _ _).trans hu) L E m hE n Ωs P g hlast hmesh)
  intro ω hω h1
  refine hω fun k hk => ?_
  obtain ⟨hX, hD⟩ := h1 k hk
  obtain ⟨hunit, hreal⟩ := edgeGreen_real L hκ
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Site L) (Site L) ℂ,
      N = ((4 + γ * u : ℝ) : ℂ) • (1 : Matrix (Site L) (Site L) ℂ) - hopping L := ⟨_, rfl⟩
  rw [← hN] at hunit hreal hX hD
  obtain ⟨X, hXdef⟩ : ∃ X : Site L → ℂ,
      X = N⁻¹ *ᵥ fun x => ((gridX g γ k ω x : ℝ) : ℂ) := ⟨_, rfl⟩
  rw [← hXdef] at hX hD
  have hXre : ∀ x, X x = ((X x).re : ℂ) := fun x => by
    refine Complex.ext rfl ?_
    rw [Complex.ofReal_im, hXdef, mulVec, dotProduct, Complex.im_sum]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [Complex.mul_im, hreal x z, Complex.ofReal_im, mul_zero, zero_mul, add_zero]
  refine potForm_of_smoothed (δ := u ^ (-(0.4 : ℝ))) hκ (Real.rpow_nonneg hu0.le _) hδ
    (fun x => (X x).re) _ ?_ (fun x => ?_) (fun x y hxy => ?_)
  · have e : (fun x => (((X x).re : ℝ) : ℂ)) = X := funext fun x => (hXre x).symm
    rw [e, hXdef, ← hN, mulVec_mulVec, mul_nonsing_inv _ hunit, one_mulVec]
  · exact (Complex.abs_re_le_norm _).trans (hX x)
  · rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hD x y hxy)

/-- The tail of §18.2 at a node of `[0, s₀]`: for every width `ω ≥ 1` the entries of `ωC_ω` decay at
the rate `𝔟^{dExp/4}` per length `ℓ_s𝔟^{dExp}`. -/
theorem edgeSpatial_tail (c C : ℝ) (hc : 0 < c) (hC : 0 < C) : ∃ C' : ℝ, 0 < C' ∧
    ∀ Ab B₀ : ℝ, 1 ≤ Ab → 40 < B₀ →
    ∃ u₁ : ℝ, ∀ u γ 𝔟 : ℝ, u₁ ≤ u → ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ), 0 ≤ p.2 → p.2 ≤ dExp * Real.log 𝔟 →
    comparisonNode_margin E u γ c m p ν₀ → PotForm (γ * u) p.1 →
    let d := clData E u γ m.im p ν₀
    ∀ w : ℝ, 1 ≤ w → ∀ x z : Site L, ‖((w : ℂ) • passiveC d.C w) x z‖ ≤
      C' * Real.exp (-(𝔟 ^ (dExp / 4) * rDist d (𝔟 ^ dExp) x z)) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hker⟩ := edgeConj_kernel
  refine ⟨9 / 7 * C₁, by positivity, fun Ab B₀ hAb _ => ?_⟩
  obtain ⟨u₁, hu₁⟩ := cleanSpatial_large C 1 c₁ (max 1 (64 * C / (49 * c₁ ^ 2))) Ab hC hc₁ hAb
  refine ⟨u₁, fun u γ 𝔟 hu L _ E m h p ν₀ hs0 hs1 hmar hZ => ?_⟩
  intro d w hw x z
  change ‖((w : ℂ) • passiveC (clData E u γ m.im p ν₀).C w) x z‖ ≤
    9 / 7 * C₁ * Real.exp (-(𝔟 ^ (dExp / 4) *
      rDist (clData E u γ m.im p ν₀) (𝔟 ^ dExp) x z))
  obtain ⟨hu0, hu1, hlog, hII, hIII, hK⟩ := hu₁ u hu
  obtain ⟨hγ, hγu, h𝔟0, -, hub, -⟩ := h.base
  have hY : 0 < m.im := hc.trans_le h.free.im_ge
  obtain ⟨hsc, hR⟩ := cleanSpatial_scale hAb hu0.le h𝔟0 hub
  have hes := cleanSpatial_exp h𝔟0 hs1
  obtain ⟨t, ht⟩ : ∃ t, t = 𝔟 ^ (dExp / 4) := ⟨_, rfl⟩
  rw [← ht] at hsc hR
  rw [← ht, hR]
  rw [hR] at hes
  have htK := hK.trans hsc
  have ht1 : 1 ≤ t := (le_max_left _ _).trans htK
  have ht0 : 0 < t := one_pos.trans_le ht1
  have hμ0 : 0 ≤ t / t ^ 4 := by positivity
  have hμ1 : (t / t ^ 4) ^ 2 ≤ 1 ^ 2 :=
    pow_le_pow_left₀ hμ0 ((div_le_one (pow_pos ht0 4)).2 (le_self_pow₀ ht1 (by norm_num))) 2
  have hI : (t / t ^ 4) ^ 2 * C * Real.exp p.2 ≤ 49 / 64 * c₁ ^ 2 := by
    have h1 : 64 * C / (49 * c₁ ^ 2) ≤ t ^ 2 :=
      ((le_max_right _ _).trans htK).trans (le_self_pow₀ ht1 two_ne_zero)
    rw [div_le_iff₀ (by positivity)] at h1
    calc (t / t ^ 4) ^ 2 * C * Real.exp p.2 ≤ (t / t ^ 4) ^ 2 * C * t ^ 4 :=
          mul_le_mul_of_nonneg_left hes (by positivity)
      _ = C / t ^ 2 := by field_simp
      _ ≤ 49 / 64 * c₁ ^ 2 := by
          rw [div_le_iff₀ (pow_pos ht0 2)]
          linarith
  obtain ⟨hq1, hqa⟩ := cleanSpatial_slope (C := C) (u := u) (γ := γ) (s := p.2) (Y := m.im)
    (w := w) (μ := t / t ^ 4) (c₀ := c₁) hu0 hγ hγu hs0 hY h.free.im_le hw hμ0 hc₁ hI
    ((mul_le_mul_of_nonneg_right hμ1 (sq_nonneg C)).trans hII)
    ((mul_le_mul_of_nonneg_right hμ1 (pow_nonneg hC.le 3)).trans hIII)
  obtain ⟨hκ, ha, hE, hZκ, hre, him⟩ := cleanSpatial_pencil hc h hlog hu0 hs0 hmar hZ hw
  obtain ⟨hunit, hbound⟩ := hker L _ _ _ E hκ ha (le_max_right _ _)
    (mul_nonneg hμ0 (Real.sqrt_nonneg _)) hq1 hqa hE h.energy_le p.1 hZκ _ hre him
  have hy : ∀ x, 0 < (ν₀ x).im := fun x =>
    lt_of_lt_of_le (by positivity) (cleanSpatial_node hc h hmar x).1
  have hsqle : ∀ x, Real.sqrt (ν₀ x).im ≤ Real.sqrt (9 / 8 * m.im) := fun x =>
    Real.sqrt_le_sqrt (cleanSpatial_node hc h hmar x).2.1
  have hβ0 : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have hw0 : 0 < w := zero_lt_one.trans_le hw
  rw [Matrix.smul_apply, cleanSpatial_passive hγ hY p ν₀ hy hmar.1.1 w hunit x z]
  have hexp : t / t ^ 4 * Real.sqrt (m.im ^ 3 * remVar γ p.2 / u) * (torusDist x z : ℝ) =
      t * rDist (clData E u γ m.im p ν₀) (t ^ 4) x z := by
    have hh : (clData E u γ m.im p ν₀).h = m.im ^ 3 * remVar γ p.2 / u := by
      change m.im ^ 2 * remVar γ p.2 / (u / m.im) = _
      field_simp
    rw [rDist, RespData.rho, hh]
    ring
  have hb := hbound x z
  rw [hexp] at hb
  rw [smul_eq_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hw0.le,
    Real.norm_of_nonneg hβ0.le, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h98 : 0 ≤ 9 / 8 * m.im := by positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hsqle x)
    hβ0.le) hb (norm_nonneg _) (by positivity)) (hsqle z) (Real.sqrt_nonneg _)
    (by positivity)) hw0.le).trans_eq ?_
  have hs98 := Real.mul_self_sqrt h98
  obtain ⟨Ex, hEx⟩ : ∃ Ex, Ex = Real.exp (-(t * rDist (clData E u γ m.im p ν₀) (t ^ 4) x z)) :=
    ⟨_, rfl⟩
  rw [← hEx]
  have hw' := hw0.ne'
  have hβ' := hβ0.ne'
  have hY' := hY.ne'
  generalize Real.sqrt (9 / 8 * m.im) = r at hs98 ⊢
  calc w * (remVar γ p.2 * r * (C₁ / (7 / 8 * w * remVar γ p.2 * m.im) * Ex) * r)
      = (r * r) * (w * remVar γ p.2 * C₁ / (7 / 8 * w * remVar γ p.2 * m.im)) * Ex := by ring
    _ = 9 / 7 * C₁ * Ex := by
        rw [hs98]
        field_simp

/-- The spatial bounds of §18.2 at a node of `[0, s₀]` with length factor `𝔟^{dExp}`: the
exponential moment of `𝒫` and the conjugated bounds of `ωC_ω`, `ω ≥ 1`, for every family of
nonnegative `1`-Lipschitz functions. -/
theorem edge_spatial (c C aS bS : ℝ) (hc : 0 < c) (hC : 0 < C) (haS : 0 < aS) (hbS : 0 < bS)
    (hbS' : bS ≤ 1) :
    ∃ Csp₀ : ℝ, 0 < Csp₀ ∧ ∀ Ab B₀ : ℝ, 1 ≤ Ab → 40 < B₀ →
    ∃ u₁ : ℝ, ∀ u γ 𝔟 : ℝ, u₁ ≤ u → ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ), 0 ≤ p.2 → p.2 ≤ dExp * Real.log 𝔟 →
    comparisonNode_margin E u γ c m p ν₀ → PotForm (γ * u) p.1 →
    ∀ Fam : Set (Site L → ℝ), (∀ F ∈ Fam, LipOne F) → ∀ Csp : ℝ, Csp₀ ≤ Csp →
      SpatialFirst (clData E u γ m.im p ν₀) Fam aS bS (𝔟 ^ dExp) Csp := by
  obtain ⟨C', hC', htail⟩ := edgeSpatial_tail c C hc hC
  obtain ⟨c₂, C₂, hc₂, hC₂, hinv⟩ := edgeConj_inverse
  obtain ⟨c₁, C₁, hc₁, -, hker⟩ := edgeConj_kernel
  refine ⟨max (Real.exp aS + 1) (9 / 7 * Real.sqrt C₂ * Real.exp aS),
    lt_max_of_lt_left (by positivity), fun Ab B₀ hAb hB₀ => ?_⟩
  obtain ⟨u₁, hu₁⟩ := htail Ab B₀ hAb hB₀
  obtain ⟨u₂, hu₂⟩ := cleanSpatial_large C aS c₂
    (max 1 (max aS (64 * aS ^ 2 * C / (49 * c₂ ^ 2)))) Ab hC hc₂ hAb
  have hδ : 0 < dExp / (4 * Ab) :=
    div_pos (by unfold dExp; norm_num) (by linarith)
  obtain ⟨u₃, hu₃⟩ := cleanSpatial_small (128 * C' ^ 2 / (49 * c ^ 2)) (4 * B₀ - 58) _ hδ
  refine ⟨max u₁ (max u₂ u₃),
    fun u γ 𝔟 hu L _ E m h p ν₀ hs0 hs1 hmar hZ Fam hFam Csp hCsp => ?_⟩
  have hu1' : u₁ ≤ u := (le_max_left _ _).trans hu
  have hu2' : u₂ ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu
  have hu3' : u₃ ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans hu
  obtain ⟨hu0, hu1, hlog, hII, hIII, hK⟩ := hu₂ u hu2'
  obtain ⟨hγ, hγu, h𝔟0, h𝔟2, hub, -, h63, hlB, -⟩ := h.base
  have hY : 0 < m.im := hc.trans_le h.free.im_ge
  have hy : ∀ x, 0 < (ν₀ x).im := fun x =>
    lt_of_lt_of_le (by positivity) (cleanSpatial_node hc h hmar x).1
  have hβ0 : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  obtain ⟨hsc, hR⟩ := cleanSpatial_scale hAb hu0.le h𝔟0 hub
  have hes := cleanSpatial_exp h𝔟0 hs1
  obtain ⟨t, ht⟩ : ∃ t, t = 𝔟 ^ (dExp / 4) := ⟨_, rfl⟩
  rw [← ht] at hsc hR
  have htK := hK.trans hsc
  have ht1 : 1 ≤ t := (le_max_left _ _).trans htK
  have ht0 : 0 < t := one_pos.trans_le ht1
  have htS : aS ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans htK
  have hrs := cleanSpatial_rootState (u := u) hu0 hγ hY p ν₀ hmar.1
  obtain ⟨hP0, hP1, -, -, hmass, -, -⟩ := field_markov _ hrs
  refine ⟨fun x => ?_, fun w hw F hF σ hσ => ?_⟩
  · -- the exponential moment of the rows of `𝒫`
    have htl := hu₁ u γ 𝔟 hu1' L E m h p ν₀ hs0 hs1 hmar hZ
    obtain ⟨T, hT⟩ : ∃ T, T = C' ^ 2 * Real.exp (-t) * (64 / (49 * c ^ 2 * remVar γ p.2)) :=
      ⟨_, rfl⟩
    have hT0 : 0 ≤ T := by rw [hT]; positivity
    -- `C_ω` at `ω = 1` is `C`
    have hC1 : passiveC (clData E u γ m.im p ν₀).C 1 = (clData E u γ m.im p ν₀).C := by
      have hdet : IsUnit (clData E u γ m.im p ν₀).C.det := by
        have hD : IsUnit (diagonal fun x => (Real.sqrt (ν₀ x).im : ℂ)).det := by
          rw [det_diagonal]
          exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun x _ =>
            Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy x)).ne')
        rw [cleanSpatial_C hY, det_smul, det_mul, det_mul]
        refine IsUnit.mul (IsUnit.pow _ (isUnit_iff_ne_zero.2
          (Complex.ofReal_ne_zero.2 hβ0.ne'))) ((hD.mul ?_).mul hD)
        exact isUnit_nonsing_inv_det _ hmar.1.1
      rw [passiveC, sub_self, Complex.ofReal_zero, mul_zero, zero_smul, sub_zero,
        nonsing_inv_nonsing_inv _ hdet]
    have hterm : ∀ z, Real.exp (aS * rDist (clData E u γ m.im p ν₀) (𝔟 ^ dExp) x z ^ bS) *
        (clData E u γ m.im p ν₀).P x z ≤
          Real.exp aS * (clData E u γ m.im p ν₀).P x z + T := by
      intro z
      obtain ⟨r, hr⟩ : ∃ r, r = rDist (clData E u γ m.im p ν₀) (𝔟 ^ dExp) x z := ⟨_, rfl⟩
      rw [← hr]
      have hr0 : 0 ≤ r := by
        rw [hr, rDist, RespData.rho]
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
          (Real.rpow_nonneg h𝔟0.le _)
      rcases le_or_gt r 1 with h1 | h1
      · have h2 : aS * r ^ bS ≤ aS :=
          mul_le_of_le_one_right haS.le (Real.rpow_le_one hr0 h1 hbS.le)
        have h3 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h2) (hP0 x z)
        linarith
      have hCx : ‖(clData E u γ m.im p ν₀).C x z‖ ≤ C' * Real.exp (-(t * r)) := by
        have h2 := htl 1 le_rfl x z
        rw [Complex.ofReal_one, one_smul, hC1, ← ht, ← hr] at h2
        exact h2
      have hPe : (clData E u γ m.im p ν₀).P x z = ‖(clData E u γ m.im p ν₀).C x z‖ ^ 2 /
          ((clData E u γ m.im p ν₀).β * (clData E u γ m.im p ν₀).y x ^ 2) := by
        have hm : (clData E u γ m.im p ν₀).m ≠ 0 := hrs.2.1.ne'
        have e : (clData E u γ m.im p ν₀).β * (clData E u γ m.im p ν₀).y x ^ 2 =
            (clData E u γ m.im p ν₀).m * (clData E u γ m.im p ν₀).mass x := by
          rw [RespData.mass, RespData.h, ← mul_assoc, mul_div_cancel₀ _ hm]
        rw [e, RespData.P, RespData.D]
        have := (hmass x).ne'
        have := (hmass z).ne'
        field_simp
      have hβc : c ^ 2 * remVar γ p.2 ≤ (clData E u γ m.im p ν₀).β :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le h.free.im_ge 2) hβ0.le
      have hy78 : 7 / 8 ≤ (clData E u γ m.im p ν₀).y x := by
        change 7 / 8 ≤ (ν₀ x / (m.im : ℂ)).im
        rw [Complex.div_ofReal_im, le_div_iff₀ hY]
        exact (cleanSpatial_node hc h hmar x).1
      have hPle : (clData E u γ m.im p ν₀).P x z ≤
          C' ^ 2 * Real.exp (-(2 * t * r)) * (64 / (49 * c ^ 2 * remVar γ p.2)) := by
        have h2 : ‖(clData E u γ m.im p ν₀).C x z‖ ^ 2 ≤ C' ^ 2 * Real.exp (-(2 * t * r)) := by
          refine (pow_le_pow_left₀ (norm_nonneg _) hCx 2).trans_eq ?_
          rw [mul_pow, ← Real.exp_natCast_mul]
          congr 2
          push_cast
          ring
        have h3 : 49 * c ^ 2 * remVar γ p.2 / 64 ≤
            (clData E u γ m.im p ν₀).β * (clData E u γ m.im p ν₀).y x ^ 2 := by
          have h4 := mul_le_mul hβc (pow_le_pow_left₀ (by norm_num) hy78 2) (by positivity)
            (le_trans (by positivity) hβc)
          linarith
        have h5 : 0 < 49 * c ^ 2 * remVar γ p.2 / 64 := by positivity
        rw [hPe]
        refine (div_le_div₀ (by positivity) h2 h5 h3).trans_eq ?_
        rw [div_div_eq_mul_div, mul_div_assoc]
      have hrb : r ^ bS ≤ r := by
        have := Real.rpow_le_rpow_of_exponent_le h1.le hbS'
        rwa [Real.rpow_one] at this
      have hexp : Real.exp (aS * r ^ bS) * Real.exp (-(2 * t * r)) ≤ Real.exp (-t) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h2 := mul_le_mul_of_nonneg_left hrb haS.le
        have h3 := mul_le_mul_of_nonneg_right htS hr0
        have h4 := le_mul_of_one_le_right ht0.le h1.le
        linarith
      have hfin : Real.exp (aS * r ^ bS) * (clData E u γ m.im p ν₀).P x z ≤ T := by
        refine (mul_le_mul_of_nonneg_left hPle (Real.exp_pos _).le).trans ?_
        rw [hT]
        calc Real.exp (aS * r ^ bS) *
              (C' ^ 2 * Real.exp (-(2 * t * r)) * (64 / (49 * c ^ 2 * remVar γ p.2)))
            = C' ^ 2 * (Real.exp (aS * r ^ bS) * Real.exp (-(2 * t * r))) *
              (64 / (49 * c ^ 2 * remVar γ p.2)) := by ring
          _ ≤ C' ^ 2 * Real.exp (-t) * (64 / (49 * c ^ 2 * remVar γ p.2)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (sq_nonneg _))
                (by positivity)
      have := mul_nonneg (Real.exp_pos aS).le (hP0 x z)
      linarith
    have hcard : Fintype.card (Site L) = L * L := by
      unfold Site
      rw [Fintype.card_prod, ZMod.card]
    have hsmall : (L : ℝ) ^ 2 * T ≤ 1 := by
      have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
      have hdR : 𝔟 ^ dExp ≤ 2 * u := by
        have h2 : (1 : ℝ) ≤ 2 * u := by linarith
        have hd0 : (0 : ℝ) ≤ dExp := by unfold dExp; norm_num
        have hd1 : (dExp : ℝ) ≤ 1 := by unfold dExp; norm_num
        refine (Real.rpow_le_rpow h𝔟0.le h𝔟2 hd0).trans ?_
        have := Real.rpow_le_rpow_of_exponent_le h2 hd1
        rwa [Real.rpow_one] at this
      have hβinv : u ^ 62 ≤ 2 * (L : ℝ) ^ 2 * remVar γ p.2 := by
        have h2 : γ ≤ remVar γ p.2 * (2 * u) := by
          have h3 : γ = remVar γ p.2 * Real.exp p.2 := by
            rw [remVar, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          exact h3.le.trans (mul_le_mul_of_nonneg_left (hes.trans hdR) hβ0.le)
        refine le_of_mul_le_mul_left ?_ hu0
        calc u * u ^ 62 = u ^ 63 := by ring
          _ ≤ γ * (L : ℝ) ^ 2 := h63
          _ ≤ remVar γ p.2 * (2 * u) * (L : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
          _ = u * (2 * (L : ℝ) ^ 2 * remVar γ p.2) := by ring
      have hL4 : (L : ℝ) ^ 4 ≤ u ^ (4 * B₀ + 4) := by
        refine (pow_le_pow_left₀ hL0.le hlB 4).trans_eq ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
        congr 1
        push_cast
        ring
      have hsplit : u ^ (4 * B₀ - 58) * u ^ 62 = u ^ (4 * B₀ + 4) := by
        rw [← Real.rpow_natCast u 62, ← Real.rpow_add hu0]
        congr 1
        push_cast
        ring
      have hexp : Real.exp (-t) ≤ Real.exp (-u ^ (dExp / (4 * Ab))) :=
        Real.exp_le_exp.2 (neg_le_neg hsc)
      have hfin : (L : ℝ) ^ 2 * T ≤
          128 * C' ^ 2 / (49 * c ^ 2) * u ^ (4 * B₀ - 58) * Real.exp (-t) := by
        have h2 : (L : ℝ) ^ 2 * (64 / (49 * c ^ 2 * remVar γ p.2)) ≤
            128 / (49 * c ^ 2) * u ^ (4 * B₀ - 58) := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div,
            le_div_iff₀ (by positivity)]
          have h3 : (L : ℝ) ^ 2 * u ^ 62 ≤
              2 * u ^ (4 * B₀ - 58) * u ^ 62 * remVar γ p.2 := by
            calc (L : ℝ) ^ 2 * u ^ 62 ≤ (L : ℝ) ^ 2 * (2 * (L : ℝ) ^ 2 * remVar γ p.2) :=
                  mul_le_mul_of_nonneg_left hβinv (sq_nonneg _)
              _ = 2 * (L : ℝ) ^ 4 * remVar γ p.2 := by ring
              _ ≤ 2 * u ^ (4 * B₀ + 4) * remVar γ p.2 :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL4 (by norm_num)) hβ0.le
              _ = _ := by rw [← hsplit]; ring
          have h4 : (L : ℝ) ^ 2 ≤ 2 * u ^ (4 * B₀ - 58) * remVar γ p.2 := by
            refine le_of_mul_le_mul_right (h3.trans_eq ?_) (pow_pos hu0 62)
            ring
          calc (L : ℝ) ^ 2 * 64 * (49 * c ^ 2)
              ≤ 2 * u ^ (4 * B₀ - 58) * remVar γ p.2 * 64 * (49 * c ^ 2) := by
                gcongr
            _ = 128 * u ^ (4 * B₀ - 58) * (49 * c ^ 2 * remVar γ p.2) := by ring
        calc (L : ℝ) ^ 2 * T = C' ^ 2 * Real.exp (-t) *
              ((L : ℝ) ^ 2 * (64 / (49 * c ^ 2 * remVar γ p.2))) := by rw [hT]; ring
          _ ≤ C' ^ 2 * Real.exp (-t) * (128 / (49 * c ^ 2) * u ^ (4 * B₀ - 58)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = _ := by ring
      refine hfin.trans ((mul_le_mul_of_nonneg_left hexp ?_).trans (hu₃ u hu3'))
      have := Real.rpow_nonneg hu0.le (4 * B₀ - 58)
      positivity
    refine (Finset.sum_le_sum fun z _ => hterm z).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hP1 x, mul_one, Finset.sum_const,
      Finset.card_univ, hcard, nsmul_eq_mul]
    push_cast
    rw [← sq]
    exact (add_le_add le_rfl hsmall).trans ((le_max_left _ _).trans hCsp)
  · -- the conjugated bound
    obtain ⟨hF0, hFlip⟩ := hFam F hF
    have hR0 : 0 < 𝔟 ^ dExp := Real.rpow_pos_of_pos h𝔟0 _
    obtain ⟨hh, hhdef⟩ : ∃ hh, hh = m.im ^ 3 * remVar γ p.2 / u := ⟨_, rfl⟩
    have hdh : (clData E u γ m.im p ν₀).h = hh := by
      rw [hhdef]
      change m.im ^ 2 * remVar γ p.2 / (u / m.im) = _
      field_simp
    have hμ0 : 0 ≤ aS / t ^ 4 := by positivity
    have hμ1 : (aS / t ^ 4) ^ 2 ≤ aS ^ 2 :=
      pow_le_pow_left₀ hμ0 (div_le_self haS.le (one_le_pow₀ ht1)) 2
    have hI : (aS / t ^ 4) ^ 2 * C * Real.exp p.2 ≤ 49 / 64 * c₂ ^ 2 := by
      have h1 : 64 * aS ^ 2 * C / (49 * c₂ ^ 2) ≤ t ^ 4 :=
        (((le_max_right _ _).trans (le_max_right _ _)).trans htK).trans
          (le_self_pow₀ ht1 (by norm_num))
      rw [div_le_iff₀ (by positivity)] at h1
      calc (aS / t ^ 4) ^ 2 * C * Real.exp p.2 ≤ (aS / t ^ 4) ^ 2 * C * t ^ 4 :=
            mul_le_mul_of_nonneg_left (hR ▸ hes) (by positivity)
        _ = aS ^ 2 * C / t ^ 4 := by field_simp
        _ ≤ 49 / 64 * c₂ ^ 2 := by
            rw [div_le_iff₀ (pow_pos ht0 4)]
            linarith
    obtain ⟨hq1, hqa⟩ := cleanSpatial_slope (C := C) (u := u) (γ := γ) (s := p.2) (Y := m.im)
      (w := w) (μ := aS / t ^ 4) (c₀ := c₂) hu0 hγ hγu hs0 hY h.free.im_le hw hμ0 hc₂ hI
      ((mul_le_mul_of_nonneg_right hμ1 (sq_nonneg C)).trans hII)
      ((mul_le_mul_of_nonneg_right hμ1 (pow_nonneg hC.le 3)).trans hIII)
    rw [← hhdef] at hq1 hqa
    obtain ⟨hκ, ha, hE, hZκ, hre, him⟩ := cleanSpatial_pencil hc h hlog hu0 hs0 hmar hZ hw
    have haκ := le_max_right (γ * u) (7 / 8 * w * remVar γ p.2 * m.im)
    have hunit := (hker L _ _ 0 E hκ ha haκ le_rfl zero_le_one
      (by rw [zero_mul]; positivity) hE h.energy_le p.1 hZκ _ hre him).1
    have hK' := fun x z => cleanSpatial_passive (u := u) hγ hY p ν₀ hy hmar.1.1 w hunit x z
    have hq0 : 0 ≤ aS / t ^ 4 * Real.sqrt hh := mul_nonneg hμ0 (Real.sqrt_nonneg _)
    obtain ⟨τ, hτ⟩ : ∃ τ : Site L → ℝ, τ = fun x => F x * Real.sqrt hh / 𝔟 ^ dExp := ⟨_, rfl⟩
    have hτ0 : ∀ x, 0 ≤ τ x := fun x => by
      rw [hτ]
      exact div_nonneg (mul_nonneg (hF0 x) (Real.sqrt_nonneg _)) hR0.le
    have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    obtain ⟨φ, hφ⟩ : ∃ φ : Site L → ℝ, φ = fun x => σ * aS * ((1 + τ x) ^ bS - 1) := ⟨_, rfl⟩
    have hφlip : ∀ x y, |φ x - φ y| ≤ aS / t ^ 4 * Real.sqrt hh * torusDist x y := by
      intro x y
      have h1 : φ x - φ y = σ * aS * ((1 + τ x) ^ bS - (1 + τ y) ^ bS) := by
        rw [hφ]
        ring
      have h2 : |τ x - τ y| ≤ torusDist x y * Real.sqrt hh / t ^ 4 := by
        have e : τ x - τ y = (F x - F y) * Real.sqrt hh / t ^ 4 := by
          rw [hτ, ← hR]
          ring
        rw [e, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_pos (pow_pos ht0 4)]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hFlip x y) (Real.sqrt_nonneg _)) (pow_pos ht0 4).le
      rw [h1, abs_mul, abs_mul, hσabs, one_mul, abs_of_pos haS]
      refine (mul_le_mul_of_nonneg_left
        ((cleanSpatial_lip (hτ0 x) (hτ0 y) hbS hbS').trans h2) haS.le).trans_eq ?_
      ring
    -- the two weights differ by a bounded diagonal factor
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Site L → ℝ, ψ = fun x => τ x ^ bS - (1 + τ x) ^ bS + 1 := ⟨_, rfl⟩
    have hψ01 : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1 := fun x => by
      have h1 := Real.rpow_add_le_add_rpow zero_le_one (hτ0 x) hbS.le hbS'
      have h2 : τ x ^ bS ≤ (1 + τ x) ^ bS :=
        Real.rpow_le_rpow (hτ0 x) (by linarith) hbS.le
      rw [Real.one_rpow] at h1
      rw [hψ]
      dsimp only
      constructor <;> linarith
    obtain ⟨Pσ, Qσ, hPσ0, hQσ0, hPσ, hQσ, hPQ⟩ : ∃ Pσ Qσ : ℝ, 0 ≤ Pσ ∧ 0 ≤ Qσ ∧
        (∀ x, Real.exp (σ * aS * ψ x) ≤ Pσ) ∧ (∀ x, Real.exp (-(σ * aS * ψ x)) ≤ Qσ) ∧
        Pσ * Qσ = Real.exp aS := by
      have hup : ∀ x, aS * ψ x ≤ aS := fun x => mul_le_of_le_one_right haS.le (hψ01 x).2
      have hlo : ∀ x, 0 ≤ aS * ψ x := fun x => mul_nonneg haS.le (hψ01 x).1
      rcases hσ with rfl | rfl
      · refine ⟨Real.exp aS, 1, (Real.exp_pos _).le, zero_le_one, fun x => ?_, fun x => ?_,
          mul_one _⟩
        · rw [one_mul]
          exact Real.exp_le_exp.2 (hup x)
        · rw [one_mul]
          exact Real.exp_le_one_iff.2 (neg_nonpos.2 (hlo x))
      · refine ⟨1, Real.exp aS, zero_le_one, (Real.exp_pos _).le, fun x => ?_, fun x => ?_,
          one_mul _⟩
        · rw [neg_one_mul, neg_mul]
          exact Real.exp_le_one_iff.2 (neg_nonpos.2 (hlo x))
        · rw [neg_one_mul, neg_mul, neg_neg]
          exact Real.exp_le_exp.2 (hup x)
    intro v
    obtain ⟨M, hM⟩ : ∃ M : Matrix (Site L) (Site L) ℂ,
        M = fieldPencil (respHam p.1) E 1 (fun x => (remVar γ p.2 : ℂ) *
          (ν₀ x + Complex.I * ((w - 1 : ℝ) : ℂ) * ((ν₀ x).im : ℂ))) := ⟨_, rfl⟩
    rw [← hM] at hunit hK'
    obtain ⟨D, hD⟩ : ∃ D : Site L → ℂ, D = fun x => (Real.sqrt (ν₀ x).im : ℂ) := ⟨_, rfl⟩
    obtain ⟨v', hv'⟩ : ∃ v' : Site L → ℂ,
        v' = fun y => (Real.exp (-σ * aS * τ y ^ bS) : ℂ) * v y := ⟨_, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k : Site L → ℂ, k = M⁻¹ *ᵥ fun y => D y * v' y := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z : Site L → ℂ, z = fun x => (Real.exp (φ x) : ℂ) * k x := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g : Site L → ℂ,
        g = fun y => (Real.exp (φ y) : ℂ) * (D y * v' y) := ⟨_, rfl⟩
    have heq : (diagonal (fun x => ((Real.exp (φ x) : ℝ) : ℂ)) * M *
        diagonal (fun x => ((Real.exp (-φ x) : ℝ) : ℂ))) *ᵥ z = g := by
      have h1 : diagonal (fun x => ((Real.exp (-φ x) : ℝ) : ℂ)) *ᵥ z = k := funext fun x => by
        rw [mulVec_diagonal, hz]
        dsimp only
        rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          Complex.ofReal_one, one_mul]
      have h2 : M *ᵥ k = fun y => D y * v' y := by
        rw [hk, mulVec_mulVec, mul_nonsing_inv _ hunit, one_mulVec]
      rw [← mulVec_mulVec, ← mulVec_mulVec, h1, h2, hg]
      funext x
      rw [mulVec_diagonal]
    have hmain := hinv L _ _ _ E hκ ha haκ hq0 hq1 hqa hE h.energy_le p.1 hZκ _ hre him φ
      hφlip z g (hM ▸ heq)
    have hout : ∀ x, ((expWeight (clData E u γ m.im p ν₀) aS bS (𝔟 ^ dExp) σ F *
        ((w : ℂ) • passiveC (clData E u γ m.im p ν₀).C w) *
        expWeight (clData E u γ m.im p ν₀) aS bS (𝔟 ^ dExp) (-σ) F) *ᵥ v) x =
          (w : ℂ) * (remVar γ p.2 : ℂ) * D x * (Real.exp (σ * aS * ψ x) : ℂ) * z x := by
      intro x
      have h1 : expWeight (clData E u γ m.im p ν₀) aS bS (𝔟 ^ dExp) (-σ) F *ᵥ v = v' :=
        funext fun y => by
          rw [expWeight, mulVec_diagonal, hv', hdh, hτ]
      have h2 : (((w : ℂ) • passiveC (clData E u γ m.im p ν₀).C w) *ᵥ v') x =
          (w : ℂ) * (remVar γ p.2 : ℂ) * D x * k x := by
        rw [hk]
        simp only [mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Matrix.smul_apply, hK', smul_eq_mul, hD]
        ring
      have h3 : Real.exp (σ * aS * (F x * Real.sqrt hh / 𝔟 ^ dExp) ^ bS) =
          Real.exp (σ * aS * ψ x) * Real.exp (φ x) := by
        rw [← Real.exp_add, hψ, hφ, hτ]
        congr 1
        ring
      rw [← mulVec_mulVec, ← mulVec_mulVec, h1, expWeight, mulVec_diagonal, h2, hdh, h3, hz]
      push_cast
      ring
    have hDn : ∀ x, ‖D x‖ ^ 2 ≤ 9 / 8 * m.im := fun x => by
      rw [hD]
      dsimp only
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hy x).le]
      exact (cleanSpatial_node hc h hmar x).2.1
    have hw0 : 0 < w := zero_lt_one.trans_le hw
    have hout2 : ∑ x, ‖((expWeight (clData E u γ m.im p ν₀) aS bS (𝔟 ^ dExp) σ F *
        ((w : ℂ) • passiveC (clData E u γ m.im p ν₀).C w) *
        expWeight (clData E u γ m.im p ν₀) aS bS (𝔟 ^ dExp) (-σ) F) *ᵥ v) x‖ ^ 2 ≤
          (w * remVar γ p.2) ^ 2 * (9 / 8 * m.im) * Pσ ^ 2 * ∑ x, ‖z x‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [hout, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hw0.le, Real.norm_of_nonneg hβ0.le,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have h1 : Real.exp (σ * aS * ψ x) ^ 2 ≤ Pσ ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le (hPσ x) 2
      calc (w * remVar γ p.2 * ‖D x‖ * Real.exp (σ * aS * ψ x) * ‖z x‖) ^ 2
          = (w * remVar γ p.2) ^ 2 * ‖D x‖ ^ 2 * Real.exp (σ * aS * ψ x) ^ 2 * ‖z x‖ ^ 2 := by
            ring
        _ ≤ (w * remVar γ p.2) ^ 2 * (9 / 8 * m.im) * Pσ ^ 2 * ‖z x‖ ^ 2 := by
            gcongr
            exact hDn x
    have hg2 : ∑ x, ‖g x‖ ^ 2 ≤ 9 / 8 * m.im * Qσ ^ 2 * ∑ x, ‖v x‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have h0 : g x = D x * (Real.exp (-(σ * aS * ψ x)) : ℂ) * v x := by
        have e : Real.exp (-(σ * aS * ψ x)) =
            Real.exp (φ x) * Real.exp (-σ * aS * τ x ^ bS) := by
          rw [← Real.exp_add, hψ, hφ]
          congr 1
          ring
        rw [hg, hv', e]
        push_cast
        ring
      rw [h0, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h1 : Real.exp (-(σ * aS * ψ x)) ^ 2 ≤ Qσ ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le (hQσ x) 2
      rw [mul_pow, mul_pow]
      gcongr
      exact hDn x
    have hCsp' : (9 / 7 * Real.sqrt C₂ * Real.exp aS) ^ 2 ≤ Csp ^ 2 :=
      pow_le_pow_left₀ (by positivity) ((le_max_right _ _).trans hCsp) 2
    have hV : 0 ≤ ∑ x, ‖v x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine hout2.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hCsp' hV))
    rw [mul_pow (9 / 7 * Real.sqrt C₂), mul_pow (9 / 7 : ℝ), Real.sq_sqrt hC₂.le, ← hPQ]
    obtain ⟨Z2, hZ2⟩ : ∃ Z2, Z2 = ∑ x, ‖z x‖ ^ 2 := ⟨_, rfl⟩
    obtain ⟨G2, hG2⟩ : ∃ G2, G2 = ∑ x, ‖g x‖ ^ 2 := ⟨_, rfl⟩
    obtain ⟨V2, hV2⟩ : ∃ V2, V2 = ∑ x, ‖v x‖ ^ 2 := ⟨_, rfl⟩
    rw [← hZ2, ← hG2] at hmain
    rw [← hG2, ← hV2] at hg2
    rw [← hZ2, ← hV2]
    have h4 := hmain.trans (mul_le_mul_of_nonneg_left hg2 hC₂.le)
    refine le_of_mul_le_mul_left ?_ (show 0 < (7 / 8 * m.im) ^ 2 by positivity)
    calc (7 / 8 * m.im) ^ 2 * ((w * remVar γ p.2) ^ 2 * (9 / 8 * m.im) * Pσ ^ 2 * Z2)
        = (9 / 8 * m.im * Pσ ^ 2) * ((7 / 8 * w * remVar γ p.2 * m.im) ^ 2 * Z2) := by ring
      _ ≤ (9 / 8 * m.im * Pσ ^ 2) * (C₂ * (9 / 8 * m.im * Qσ ^ 2 * V2)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (7 / 8 * m.im) ^ 2 * ((9 / 7) ^ 2 * C₂ * (Pσ * Qσ) ^ 2 * V2) := by ring

end AndersonEdge
