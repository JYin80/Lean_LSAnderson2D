module

public import Anderson2D.Stage.UnitFrame
public import Anderson2D.Stage.ConjActiveProb
public import Anderson2D.Stage.PassDiagPath
public import Anderson2D.Stage.PassDiagCompare

/-!
# Active conjugation along a stage

The step unit of the first part of §14.6 of Proposition 8 [wa:prop], (14.14) [wa:trace] and
(14.15) [wa:active].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

open Filter

/-! ### One step of the grid -/

variable {l : ℕ} [NeZero l]

/-- `𝔟^{−s} ≤ ε` for large `𝔪` when `𝔪 ≤ 𝔟^{A_b}`. -/
private theorem ca_small (Ab s ε : ℝ) (hAb : 0 < Ab) (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ 𝔟 : ℝ, 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → 𝔟 ^ (-s) ≤ ε := by
  filter_upwards [eventually_ge_atTop ((ε⁻¹ ^ (1 / s)) ^ Ab)] with 𝔪 h𝔪 𝔟 h𝔟 h𝔪𝔟
  have h0 : 0 ≤ ε⁻¹ ^ (1 / s) := Real.rpow_nonneg (inv_nonneg.2 hε.le) _
  have h1 : ε⁻¹ ^ (1 / s) ≤ 𝔟 := (Real.rpow_le_rpow_iff h0 h𝔟.le hAb).1 (h𝔪.trans h𝔪𝔟)
  have h2 := Real.rpow_le_rpow h0 h1 hs.le
  rw [← Real.rpow_mul (inv_nonneg.2 hε.le), one_div_mul_cancel hs.ne', Real.rpow_one] at h2
  rw [Real.rpow_neg h𝔟.le]
  exact (inv_anti₀ (inv_pos.2 hε) h2).trans_eq (inv_inv ε)

/-- Two consecutive states of one stage are close (§14.6): if the potential, the variance and the
field change by a small fraction `ε`, the states are `η`-close. -/
private theorem ca_near {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y ε η Nν : ℝ}
    {p q : (Site l → ℝ) × ℝ} {ν ν' : Site l → ℂ} (hγ : 0 < γ) (hY : 0 < Y)
    (hr : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν)
    (hr' : IsPositiveRoot (respHam' H0 q.1) E (remVar γ q.2) ν')
    (hε : 0 ≤ ε) (hη : η ≤ 1) (h1 : ε * (2 + Nν) ≤ η / 2) (h2 : 10 * ε ≤ η)
    (hy : ∀ x, 1 / 2 ≤ (baseData H0 E γ Y p ν).y x)
    (hβ : remVar γ q.2 ≤ remVar γ p.2) (hβ' : (1 - ε) * remVar γ p.2 ≤ remVar γ q.2)
    (hν : ∀ x, ‖ν' x - ν x‖ ≤ ε * Y) (hνN : ∀ x, ‖ν x‖ ≤ Nν * Y)
    (hZ : ∀ x, |q.1 x - p.1 x| ≤ ε * (Y * remVar γ p.2)) :
    ConjActiveCol_Near (baseData H0 E γ Y p ν) (baseData H0 E γ Y q ν') η := by
  set β := remVar γ p.2 with hβd
  set β' := remVar γ q.2 with hβd'
  have hβ0 : 0 < β := mul_pos hγ (Real.exp_pos _)
  have hβ0' : 0 < β' := mul_pos hγ (Real.exp_pos _)
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hinv : ∀ P : Matrix (Site l) (Site l) ℂ, IsUnit P.det →
      (((Y⁻¹ : ℝ) : ℂ) • P⁻¹)⁻¹ = (Y : ℂ) • P := fun P hP => by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.nonsing_inv_mul _ hP]
    push_cast
    rw [inv_mul_cancel₀ hYc, one_smul]
  refine ⟨rfl, fun x => (Y : ℂ) * (((q.1 x - p.1 x : ℝ) : ℂ) - ((β' : ℂ) * ν' x - (β : ℂ) * ν x)),
    ?_, fun x => ?_⟩
  · change (((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam' H0 q.1) E β' ν')⁻¹)⁻¹ =
      (((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam' H0 p.1) E β ν)⁻¹)⁻¹ + _
    rw [hinv _ hr.1, hinv _ hr'.1]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [fieldPencil, respHam', Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
        diagonal_apply_eq, smul_eq_mul]
      push_cast
      ring
    · simp [fieldPencil, respHam', diagonal_apply_ne _ hab]
  -- the field
  have hyx := hy x
  have ey : (baseData H0 E γ Y p ν).y x = (ν x).im / Y := Complex.div_ofReal_im _ _
  have ey' : (baseData H0 E γ Y q ν').y x = (ν' x).im / Y := Complex.div_ofReal_im _ _
  set y := (baseData H0 E γ Y p ν).y x with hyd
  set y' := (baseData H0 E γ Y q ν').y x with hyd'
  have hyy : |y' - y| ≤ ε := by
    rw [ey, ey', ← sub_div, abs_div, abs_of_pos hY, div_le_iff₀ hY, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (hν x)
  obtain ⟨hyy1, hyy2⟩ := abs_le.1 hyy
  have hε1 : ε ≤ 1 / 10 := by linarith
  have hy1 : (1 - 2 * ε) * y ≤ y' := by nlinarith
  have hy2 : y' ≤ (1 + 2 * ε) * y := by nlinarith
  have hy0 : 0 < y := by linarith
  have hy0' : 0 < y' := lt_of_lt_of_le (mul_pos (by linarith) hy0) hy1
  have eβ : (baseData H0 E γ Y p ν).β = Y ^ 2 * β := rfl
  have eβ' : (baseData H0 E γ Y q ν').β = Y ^ 2 * β' := rfl
  rw [eβ, eβ']
  have hY2 : 0 < Y ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h3 : ‖(β' : ℂ) * ν' x - (β : ℂ) * ν x‖ ≤ β * (ε * Y) + ε * β * (Nν * Y) := by
      have e : (β' : ℂ) * ν' x - (β : ℂ) * ν x =
          (β' : ℂ) * (ν' x - ν x) - ((β - β' : ℝ) : ℂ) * ν x := by
        push_cast
        ring
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ0'.le]
        exact mul_le_mul hβ (hν x) (norm_nonneg _) hβ0.le
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        exact mul_le_mul (by linarith) (hνN x) (norm_nonneg _) (by positivity)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hY.le]
    have h4 : ‖((q.1 x - p.1 x : ℝ) : ℂ) - ((β' : ℂ) * ν' x - (β : ℂ) * ν x)‖ ≤
        ε * (Y * β) + (β * (ε * Y) + ε * β * (Nν * Y)) :=
      (norm_sub_le _ _).trans (add_le_add (by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact hZ x) h3)
    refine (mul_le_mul_of_nonneg_left h4 hY.le).trans ?_
    have h5 : Y * (ε * (Y * β) + (β * (ε * Y) + ε * β * (Nν * Y))) =
        Y ^ 2 * β * (ε * (2 + Nν)) := by ring
    rw [h5]
    have h6 : η / 2 ≤ η * y := by nlinarith
    calc Y ^ 2 * β * (ε * (2 + Nν)) ≤ Y ^ 2 * β * (η * y) :=
          mul_le_mul_of_nonneg_left (h1.trans h6) (by positivity)
      _ = _ := by ring
  · rw [← Real.sqrt_div (by positivity)]
    set t := Y ^ 2 * β' * y' / (Y ^ 2 * β * y) with ht
    have hD : 0 < Y ^ 2 * β * y := by positivity
    have h3 : (1 - ε) * (1 - 2 * ε) ≤ t := by
      rw [ht, le_div_iff₀ hD]
      calc (1 - ε) * (1 - 2 * ε) * (Y ^ 2 * β * y)
          = Y ^ 2 * (((1 - ε) * β) * ((1 - 2 * ε) * y)) := by ring
        _ ≤ Y ^ 2 * (β' * y') := mul_le_mul_of_nonneg_left (mul_le_mul hβ' hy1
            (mul_nonneg (by linarith) hy0.le) hβ0'.le) hY2.le
        _ = _ := by ring
    have h4 : t ≤ 1 + 2 * ε := by
      rw [ht, div_le_iff₀ hD]
      calc Y ^ 2 * β' * y' = Y ^ 2 * (β' * y') := by ring
        _ ≤ Y ^ 2 * (β * ((1 + 2 * ε) * y)) := mul_le_mul_of_nonneg_left
            (mul_le_mul hβ hy2 hy0'.le hβ0.le) hY2.le
        _ = _ := by ring
    have ht0 : 0 ≤ t := by positivity
    have h5 : |Real.sqrt t - 1| ≤ |t - 1| := by
      have e : t - 1 = (Real.sqrt t - 1) * (Real.sqrt t + 1) := by
        linear_combination -(Real.mul_self_sqrt ht0)
      rw [e, abs_mul]
      refine le_mul_of_one_le_right (abs_nonneg _) ?_
      rw [abs_of_nonneg (by positivity)]
      linarith [Real.sqrt_nonneg t]
    refine h5.trans (abs_le.2 ⟨?_, by linarith⟩)
    nlinarith
  · change Y ^ 2 * β / (1 / (γ * Y)) * y ^ 2 ≤ (1 + η) * (Y ^ 2 * β' / (1 / (γ * Y)) * y' ^ 2)
    have h3 : ((1 - 2 * ε) * y) ^ 2 ≤ y' ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) hy0.le) hy1 2
    have h4 : (1 - ε) * β * ((1 - 2 * ε) * y) ^ 2 ≤ β' * y' ^ 2 :=
      mul_le_mul hβ' h3 (sq_nonneg _) hβ0'.le
    have h5 : 1 ≤ (1 + η) * ((1 - ε) * (1 - 2 * ε) ^ 2) := by
      have h6 : 1 - 5 * ε ≤ (1 - ε) * (1 - 2 * ε) ^ 2 := by
        have : (1 - ε) * (1 - 2 * ε) ^ 2 - (1 - 5 * ε) = 4 * ε ^ 2 * (2 - ε) := by ring
        have h7 : 0 ≤ 4 * ε ^ 2 * (2 - ε) := mul_nonneg (by positivity) (by linarith)
        linarith
      have hη0 : 0 ≤ η := by linarith
      calc (1 : ℝ) ≤ (1 + η) * (1 - η / 2) := by nlinarith
        _ ≤ (1 + η) * (1 - 5 * ε) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by linarith)
    have h7 : β * y ^ 2 ≤ (1 + η) * (β' * y' ^ 2) := by
      have hη0 : 0 ≤ η := by linarith
      calc β * y ^ 2 ≤ (1 + η) * ((1 - ε) * (1 - 2 * ε) ^ 2) * (β * y ^ 2) :=
            le_mul_of_one_le_left (by positivity) h5
        _ = (1 + η) * ((1 - ε) * β * ((1 - 2 * ε) * y) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by linarith)
    calc Y ^ 2 * β / (1 / (γ * Y)) * y ^ 2 = Y ^ 2 / (1 / (γ * Y)) * (β * y ^ 2) := by ring
      _ ≤ Y ^ 2 / (1 / (γ * Y)) * ((1 + η) * (β' * y' ^ 2)) :=
          mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = _ := by ring

/-- The conjugated matrix does not change when a constant is added to the exponent. -/
private theorem ca_T_shift (d : RespData l) (φ : Site l → ℝ) (c : ℝ) :
    conjActiveCol_T d (fun x => φ x - c) = conjActiveCol_T d φ := by
  ext a b
  simp only [conjActiveCol_T, mul_diagonal, diagonal_mul]
  have e : ∀ u : ℂ, ((Real.exp (φ a - c) : ℝ) : ℂ) * u * ((Real.exp (-(φ b - c)) : ℝ) : ℂ) =
      ((Real.exp (φ a - c) * Real.exp (-(φ b - c)) : ℝ) : ℂ) * u := fun u => by
    push_cast
    ring
  have e' : ∀ u : ℂ, ((Real.exp (φ a) : ℝ) : ℂ) * u * ((Real.exp (-φ b) : ℝ) : ℂ) =
      ((Real.exp (φ a) * Real.exp (-φ b) : ℝ) : ℂ) * u := fun u => by
    push_cast
    ring
  rw [e, e', ← Real.exp_add, ← Real.exp_add]
  congr 3
  ring

private theorem ca_cyc_le {L : ℕ} [NeZero L] (a b : ZMod L) : cyclicDist a b ≤ L := by
  unfold cyclicDist
  exact (min_le_left _ _).trans (ZMod.val_lt _).le

private theorem ca_dist_le (x z : Site l) : (torusDist x z : ℝ) ≤ l := by
  exact_mod_cast max_le (ca_cyc_le _ _) (ca_cyc_le _ _)

/-- The exponent moves little over a short step, up to a constant (§14.6): with
`h_s = h_ie^{−(s−i)}`, the exponents at `i` and at `s` differ by a constant and at most
`(s − i)e a(1 + l√h_i)`. -/
private theorem ca_phi (di ds : RespData l) {ζm 𝔟 s₀ s₁ i s a b σ : ℝ} {F : Site l → ℝ}
    (hF : LipOne F) (hhi : 0 < di.h) (hζm : 0 < ζm) (h𝔟 : 0 < 𝔟) (hb : 0 < b) (hb1 : b ≤ 1)
    (ha : 0 ≤ a) (hσ : σ = 1 ∨ σ = -1) (his : i ≤ s) (hh : ds.h = di.h * Real.exp (-(s - i))) :
    ∃ c : ℝ, ∀ x, |conjActiveCol_phi ds a (zetaRamp ζm s₁ s) b (capLen 𝔟 s₀ s) σ F x - c -
        conjActiveCol_phi di a (zetaRamp ζm s₁ i) b (capLen 𝔟 s₀ i) σ F x| ≤
      (s - i) * (Real.exp 1 * a * (1 + l * Real.sqrt di.h)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := conjActiveCol_ramp (s₀ := s₀) (s₁ := s₁) hζm h𝔟 his
  have hζ1 : zetaRamp ζm s₁ i ≤ 1 := min_le_left _ _
  set ζi := zetaRamp ζm s₁ i
  set ζs := zetaRamp ζm s₁ s
  set Ri := capLen 𝔟 s₀ i
  set Rs := capLen 𝔟 s₀ s
  have hζs : 0 < ζs := h1.trans_le h2
  have hRs : 0 < Rs := by linarith
  have hRi : 0 < Ri := by linarith
  have hq := Real.sqrt_pos.2 hhi
  have hqs : Real.sqrt ds.h = Real.sqrt di.h * Real.exp (-((s - i) / 2)) := by
    rw [hh, Real.sqrt_mul hhi.le, ← Real.exp_half]
    congr 2
    ring
  set u : ℝ := ζs / ζi * (Ri / Rs) * Real.exp (-((s - i) / 2)) with hu
  have hu0 : 0 < u := by positivity
  have hsi : 0 ≤ s - i := sub_nonneg.2 his
  have hu1 : u ≤ 1 := by
    have h8 : ζs / ζi ≤ Real.exp ((s - i) / 16) := (div_le_iff₀ h1).2 h3
    have h9 : Ri / Rs ≤ Real.exp ((s - i) / 4) := (div_le_iff₀ hRs).2 h6
    calc u ≤ Real.exp ((s - i) / 16) * Real.exp ((s - i) / 4) * Real.exp (-((s - i) / 2)) := by
          rw [hu]; gcongr
      _ = Real.exp (-(3 * (s - i) / 16)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hu2 : 1 - (s - i) ≤ u := by
    have h8 : 1 ≤ ζs / ζi := (one_le_div h1).2 h2
    have h9 : 1 ≤ Ri / Rs := (one_le_div hRs).2 h5
    have h10 := Real.add_one_le_exp (-((s - i) / 2))
    have h11 : Real.exp (-((s - i) / 2)) ≤ u :=
      le_mul_of_one_le_left (Real.exp_pos _).le (one_le_mul_of_one_le_of_one_le h8 h9)
    linarith
  have hub1 : u ^ b ≤ 1 := Real.rpow_le_one hu0.le hu1 hb.le
  have hub2 : 1 - (s - i) ≤ u ^ b := by
    have h7 := Real.rpow_le_rpow_of_exponent_ge hu0 hu1 hb1
    rw [Real.rpow_one] at h7
    linarith
  have hphi : ∀ x, conjActiveCol_phi ds a ζs b Rs σ F x =
      u ^ b * conjActiveCol_phi di a ζi b Ri σ F x := fun x => by
    have hFx := hF.1 x
    unfold conjActiveCol_phi
    have e1 : ∀ {ζ R q : ℝ}, 0 < ζ → 0 < R → 0 ≤ q →
        ζ ^ b * (F x * q / R) ^ b = (ζ * (F x * q / R)) ^ b := fun hζ hR hq =>
      (Real.mul_rpow hζ.le (by positivity)).symm
    calc σ * (a * ζs ^ b) * (F x * Real.sqrt ds.h / Rs) ^ b
        = σ * a * (ζs ^ b * (F x * Real.sqrt ds.h / Rs) ^ b) := by ring
      _ = σ * a * (u * (ζi * (F x * Real.sqrt di.h / Ri))) ^ b := by
          rw [e1 hζs hRs (Real.sqrt_nonneg _), hqs]
          congr 2
          rw [hu]
          field_simp
      _ = u ^ b * (σ * (a * ζi ^ b) * (F x * Real.sqrt di.h / Ri) ^ b) := by
          rw [Real.mul_rpow hu0.le (by positivity), ← e1 h1 hRi hq.le]
          ring
  refine ⟨(u ^ b - 1) * conjActiveCol_phi di a ζi b Ri σ F 0, fun x => ?_⟩
  rw [hphi x]
  have e : u ^ b * conjActiveCol_phi di a ζi b Ri σ F x -
      (u ^ b - 1) * conjActiveCol_phi di a ζi b Ri σ F 0 - conjActiveCol_phi di a ζi b Ri σ F x =
      -((1 - u ^ b) * (conjActiveCol_phi di a ζi b Ri σ F x -
        conjActiveCol_phi di a ζi b Ri σ F 0)) := by ring
  rw [e, abs_neg, abs_mul, abs_of_nonneg (by linarith)]
  have h7 := conjActiveCol_phi_lip di di hF ha le_rfl h1 h1 hRi hRi hb hb1 hσ
    (le_mul_of_one_le_left (by positivity) (Real.one_le_exp zero_le_one)) x 0
  have h8 : (ζi * rDist di Ri x 0) ^ b ≤ 1 + l * Real.sqrt di.h := by
    have h9 : rDist di Ri x 0 ≤ l * Real.sqrt di.h := by
      unfold rDist RespData.rho
      refine (div_le_self (by positivity) (h4.trans h5)).trans ?_
      exact mul_le_mul_of_nonneg_right (ca_dist_le x 0) hq.le
    have h10 : 0 ≤ rDist di Ri x 0 := by
      unfold rDist RespData.rho
      positivity
    have h11 : ζi * rDist di Ri x 0 ≤ l * Real.sqrt di.h :=
      (mul_le_of_le_one_left h10 hζ1).trans h9
    have h12 : 0 ≤ ζi * rDist di Ri x 0 := mul_nonneg h1.le h10
    calc (ζi * rDist di Ri x 0) ^ b ≤ (1 + l * Real.sqrt di.h) ^ b :=
          Real.rpow_le_rpow h12 (by linarith) hb.le
      _ ≤ (1 + l * Real.sqrt di.h) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hb1
      _ = _ := Real.rpow_one _
  exact mul_le_mul (by linarith) (h7.trans (mul_le_mul_of_nonneg_left h8 (by positivity)))
    (abs_nonneg _) hsi

/-- The unit line `ActiveConjLine` at the state after a short step (§14.6): from the state facts,
the row test (14.12) [wa:decline] and the Hilbert cap at the state `d` before the step, the
closeness of the two states and the Hilbert cap `L₁` after the step. -/
private theorem ca_nextLine (Ab B₀ τ b δ : ℝ) (hAb : 1 ≤ Ab) (hB₀ : 0 ≤ B₀) (hτ : 0 < τ)
    (hb : 0 < b) (hb1 : b ≤ 1) (hδ : 0 < δ) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ 𝔟 : ℝ, 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l] (d d' : RespData l) (ζm s₀ s₁ i s η Ccol L₁ : ℝ)
      (Fam : Set (Site l → ℝ)), ConjActiveCol_State d 𝔪 𝔟 B₀ → RootState d' → 0 < ζm →
    (∀ x, ∑ z, rowWt δ (zetaRamp ζm s₁ i) b τ (rDist d (capLen 𝔟 s₀ i) x z) ^ 2 * d.P x z ≤ 1) →
    (∀ F ∈ Fam, LipOne F) → i ≤ s → d'.h = d.h * Real.exp (-(s - i)) →
    0 ≤ η → η ≤ 1 / 100 → 1 ≤ L₁ → L₁ * η ≤ 1 / 10 → 2 ≤ Ccol → ConjActiveCol_Near d d' η →
    (s - i) * (Real.exp 1 * (1 / 2) * (1 + l * Real.sqrt d.h)) ≤ η →
    (∀ F ∈ Fam, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → OpNormLe (conjActiveCol_T d
      (conjActiveCol_phi d (conjActiveCol_aac Ab B₀ τ b δ) (zetaRamp ζm s₁ i) b (capLen 𝔟 s₀ i)
        σ F)) L₁) →
    (∀ F ∈ Fam, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → OpNormLe (conjActiveCol_T d'
      (conjActiveCol_phi d' (conjActiveCol_aac Ab B₀ τ b δ) (zetaRamp ζm s₁ s) b (capLen 𝔟 s₀ s)
        σ F)) L₁) →
    ActiveConjLine d' Fam 𝔟 (conjActiveCol_aac Ab B₀ τ b δ) (zetaRamp ζm s₁ s) b (capLen 𝔟 s₀ s)
      Ccol L₁ := by
  obtain ⟨𝔪₀, -, h⟩ := conjActiveCol_weight Ab B₀ τ b δ hAb hB₀ hτ hb hb1 hδ
  obtain ⟨ha0, ha2⟩ := conjActiveCol_aac_pos (b := b) hAb hB₀ hτ hδ
  filter_upwards [eventually_ge_atTop 𝔪₀, ca_small Ab (49 * dExp / 50000) (1 / 2) (by linarith)
    (by norm_num [dExp]) (by norm_num)] with 𝔪 h𝔪 hsm
  intro 𝔟 h𝔟 h𝔪𝔟 l _ d d' ζm s₀ s₁ i s η Ccol L₁ Fam hS hd' hζm hrow hFam his hh hη hη1 hL hLη hC
    hN hst hop hop'
  set a := conjActiveCol_aac Ab B₀ τ b δ with ha
  have hd := hS.1
  have hh0 : 0 < d.h := div_pos hd.1 hd.2.1
  obtain ⟨hζ, -, -, hR, -⟩ := conjActiveCol_ramp (s₀ := s₀) (s₁ := s₁) hζm h𝔟 (le_refl i)
  have h𝔟2 : 2 ≤ 𝔟 ^ (49 * dExp / 50000) := by
    have h1 := hsm 𝔟 h𝔟 h𝔪𝔟
    rw [Real.rpow_neg h𝔟.le, inv_le_comm₀ (Real.rpow_pos_of_pos h𝔟 _) (by norm_num)] at h1
    linarith
  refine conjActiveCol_line d' hd' Fam h𝔟 h𝔟2 ha0 hC hL (fun a' ha' haa F hF σ hσ => ?_) hop'
  have hr0 : 0 ≤ a' / a := div_nonneg ha' ha0.le
  have hr1 : a' / a ≤ 1 := (div_le_one ha0).2 haa
  have hopa : OpNormLe (conjActiveCol_T d
      (conjActiveCol_phi d a' (zetaRamp ζm s₁ i) b (capLen 𝔟 s₀ i) σ F)) L₁ := by
    have h5 := conjActiveStart_frac d hd hr0 hr1 (by linarith) (hop F hF σ hσ)
    rw [conjActiveCol_phi_rate d ha0]
    have h6 : L₁ ^ (a' / a) ≤ L₁ := by
      calc L₁ ^ (a' / a) ≤ L₁ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL hr1
        _ = L₁ := Real.rpow_one _
    intro v
    refine (h5 v).trans (mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact pow_le_pow_left₀ (by positivity) h6 2
  obtain ⟨c, hc⟩ := ca_phi d d' (s₀ := s₀) (s₁ := s₁) (hFam F hF) hh0 hζm h𝔟 hb hb1 ha' hσ his hh
  have hφ : ∀ x, |conjActiveCol_phi d' a' (zetaRamp ζm s₁ s) b (capLen 𝔟 s₀ s) σ F x - c -
      conjActiveCol_phi d a' (zetaRamp ζm s₁ i) b (capLen 𝔟 s₀ i) σ F x| ≤ η := fun x => by
    refine (hc x).trans (le_trans ?_ hst)
    have : a' ≤ 1 / 2 := haa.trans ha2
    have hsi : 0 ≤ s - i := sub_nonneg.2 his
    gcongr
  have hB := h 𝔪 𝔟 h𝔪 h𝔟 h𝔪𝔟 l d d _ _ _ _ hS hζ (by linarith) hζ (by linarith)
    (le_mul_of_one_le_left (by positivity) (Real.one_le_exp zero_le_one)) hrow
    a' ha' haa F (hFam F hF) σ hσ
  have hK : 0 ≤ d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 1000)) :=
    mul_nonneg (Real.rpow_nonneg hd.2.1.le _) (Real.rpow_nonneg h𝔟.le _)
  have hres := conjActiveCol_next d d' hd hd' hη hη1 (by linarith) hLη (by positivity) hN _ _
    hφ hopa hB
  rw [ca_T_shift] at hres
  rwa [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, ← hN.1] at hres

section Process

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit n Ωs in
/-- A positive root of the run found by a base step is within `ρ` of the root before the step. -/
private theorem ca_baseStep {H0 : Matrix (Site l) (Site l) ℂ} {E γ ρ : ℝ} {p : (Site l → ℝ) × ℝ}
    {ν₀ ν : Site l → ℂ} (h : baseStep H0 E γ ρ p ν₀ = some ν) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν ∧ ∀ x, ‖ν x - ν₀ x‖ ≤ ρ := by
  unfold baseStep at h
  split_ifs at h with hex
  exact (Option.some.inj h) ▸ hex.exists.choose_spec

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] n Ωs in
/-- The powers of `𝔪` in the size of one step. -/
private theorem ca_pow {𝔪 B₀ S L h : ℝ} (h𝔪 : 4 ≤ 𝔪) (hB₀ : 0 ≤ B₀)
    (hS : S ≤ (𝔪 ^ (2 * B₀ + 62)) ^ (-37 : ℝ)) (hL0 : 0 ≤ L) (hL : L ≤ 𝔪 ^ (B₀ + 1))
    (hh : h ≤ 𝔪 ^ 4) :
    S ≤ 1 / 𝔪 * 𝔪 ^ (-(61 : ℝ)) ∧ S ≤ 1 / 𝔪 ∧
      S * (Real.exp 1 * (1 / 2) * (1 + L * Real.sqrt h)) ≤ 1 / 𝔪 := by
  have h0 : 0 < 𝔪 := by linarith
  have h1 : 1 ≤ 𝔪 := by linarith
  have hinv : 1 / 𝔪 = 𝔪 ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
  have hS2 : S ≤ 𝔪 ^ (-(B₀ + 70)) := by
    refine hS.trans ?_
    rw [← Real.rpow_mul h0.le]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [hinv, ← Real.rpow_add h0]
    exact hS2.trans (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
  · rw [hinv]
    exact hS2.trans (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
  · have h2 : Real.sqrt h ≤ 𝔪 ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      refine hh.trans (le_of_eq ?_)
      ring
    have h3 : L * Real.sqrt h ≤ 𝔪 ^ (B₀ + 3) := by
      calc L * Real.sqrt h ≤ 𝔪 ^ (B₀ + 1) * 𝔪 ^ 2 :=
            mul_le_mul hL h2 (Real.sqrt_nonneg _) (by positivity)
        _ = 𝔪 ^ (B₀ + 3) := by
            rw [← Real.rpow_natCast 𝔪 2, ← Real.rpow_add h0]
            congr 1
            push_cast
            ring
    have h4 : 1 ≤ 𝔪 ^ (B₀ + 3) := Real.one_le_rpow h1 (by linarith)
    have h5 : Real.exp 1 ≤ 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have h6 : Real.exp 1 * (1 / 2) * (1 + L * Real.sqrt h) ≤ 4 * 𝔪 ^ (B₀ + 3) := by
      calc Real.exp 1 * (1 / 2) * (1 + L * Real.sqrt h) ≤ 4 * (1 / 2) * (2 * 𝔪 ^ (B₀ + 3)) := by
            gcongr
            linarith
        _ = _ := by ring
    calc S * (Real.exp 1 * (1 / 2) * (1 + L * Real.sqrt h))
        ≤ 𝔪 ^ (-(B₀ + 70)) * (4 * 𝔪 ^ (B₀ + 3)) := by gcongr
      _ ≤ 𝔪 ^ (-(B₀ + 70)) * (𝔪 ^ (1 : ℝ) * 𝔪 ^ (B₀ + 3)) := by
          rw [Real.rpow_one]
          gcongr
      _ = 𝔪 ^ (-(66 : ℝ)) := by
          rw [← Real.rpow_add h0, ← Real.rpow_add h0]
          congr 1
          ring
      _ ≤ 1 / 𝔪 := by
          rw [hinv]
          exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

omit [∀ k, MeasurableSpace (Ωs k)] n Ωs in
/-- One step of the grid from a node `i` of stage `J` under the stop, with bounded draws (§14.6):
the states at `i` and after the step are positive solutions, the field after the step is at most
`3/2`, the step is short, and the two states and the exponents are `η`-close. -/
private theorem ca_step (c₀ C₀ Ab B₀ Cp aρ η : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab)
    (hB₀ : 0 ≤ B₀) (hCp : 1 ≤ Cp) (haρ : 19 ≤ aρ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ Ag₀ : ℝ, ∀ᶠ 𝔪 : ℝ in atTop, ∀ (𝔟 : ℝ), 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
      (E CP C Δ Ag : ℝ) (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ),
      StrictMono k → (∀ j ω, (ℰ j ω).IsSymm) → Δ ≤ 1 / 4 → Ag₀ ≤ Ag →
      g.MeshCond ((l : ℝ) ^ 2) Ag →
    ∀ (ω : GridSpace (Site l) n Ωs) (J i : ℕ), k J ≤ i → i < k (J + 1) → i < n →
      gridTime g (i + 1) ≤ 60 * Real.log 𝔪 →
      passDiagTests_stop E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP C Δ Cp m g ℰ k ω i →
      (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
      let d : ℕ → RespData l := stageRunDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω J
      RootState (d i) ∧ RootState (d (i + 1)) ∧ (∀ x, (d (i + 1)).y x ≤ 3 / 2) ∧
        ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
          |gridTime g (i + 1) - gridTime g i| ≤ (𝔪 ^ (2 * B₀ + 62)) ^ (-37 : ℝ) ∧
        ConjActiveCol_Near (d i) (d (i + 1)) η ∧
        (gridTime g (i + 1) - gridTime g i) *
          (Real.exp 1 * (1 / 2) * (1 + l * Real.sqrt (d i).h)) ≤ η := by
  obtain ⟨_, _, _, Ag₁, -, -, -, -, hstepF⟩ :=
    passDiagPath_step c₀ C₀ Ab B₀ Cp aρ hc₀ hC₀ hAb hB₀ hCp haρ
  obtain ⟨Ag₂, -, hsize⟩ := conjActiveProb_step B₀ hB₀
  set Nν : ℝ := C₀ / c₀ + 2 with hNν
  have hN0 : 0 ≤ Nν := by positivity
  set ε : ℝ := min (η / 10) (η / (2 * (2 + Nν))) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : 10 * ε ≤ η := by
    have := min_le_left (η / 10) (η / (2 * (2 + Nν)))
    linarith
  have hε2 : ε * (2 + Nν) ≤ η / 2 := by
    have h1 : ε ≤ η / (2 * (2 + Nν)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  refine ⟨max Ag₁ Ag₂, ?_⟩
  have hlog : ∀ᶠ 𝔪 : ℝ in atTop, C₀ * (2 + Real.log 𝔪) ≤ 𝔪 := by
    have h1 := (Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / (2 * C₀) by positivity))
    filter_upwards [h1, eventually_ge_atTop (4 * C₀), eventually_ge_atTop 1] with 𝔪 h1 h2 h3
    rw [Real.norm_of_nonneg (Real.log_nonneg h3), id, Real.norm_of_nonneg (by linarith)] at h1
    have h4 := mul_le_mul_of_nonneg_left h1 hC₀.le
    have h5 : C₀ * (1 / (2 * C₀) * 𝔪) = 𝔪 / 2 := by field_simp
    linarith
  filter_upwards [hstepF, passDiagTests_stageNode c₀ C₀ Ab B₀ hc₀ hC₀ hAb hB₀, hlog,
    eventually_ge_atTop (4 : ℝ), eventually_ge_atTop (1 / (ε * c₀)),
    eventually_ge_atTop (1 / ε)] with 𝔪 hstep hnode hYm h𝔪4 h𝔪c h𝔪ε
  intro 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl32 hlB m hYlo hYhi hre n Ωs _ g E CP C Δ Ag ℰ k hk hs hΔ hAg hmesh
    ω J i    hJi hiJ hin ht2 hstop hdraw d
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hγ1 : 1 / 𝔪 ≤ 1 := (div_le_one h𝔪0).2 h𝔪1
  have ht0 := stb_time_nonneg g i
  have hmono := stb_time_mono g (Nat.le_succ i)
  have ht1 : gridTime g i ≤ 60 * Real.log 𝔪 := hmono.trans ht2
  have hme : 1 / 𝔪 ≤ ε := (one_div_le h𝔪0 hε0).2 h𝔪ε
  have hmc : 1 / 𝔪 ≤ ε * c₀ := (one_div_le h𝔪0 (by positivity)).2 h𝔪c
  have hl2 : 𝔪 ≤ (l : ℝ) ^ 2 := by
    have h1 : 𝔪 ≤ (l : ℝ) := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl32
    exact h1.trans (le_self_pow₀ (h𝔪1.trans h1) two_ne_zero)
  have hV1 : 1 ≤ (l : ℝ) ^ 2 := h𝔪1.trans hl2
  obtain ⟨ν, ν', hν, hstep', hRS', -, -⟩ := hstep 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre n Ωs g E
    CP C Δ Ag ℰ k hk hs hΔ ((le_max_left _ _).trans hAg) hmesh ω J i hJi hiJ hin ht0 ht1 ht2 hstop
    hdraw
  obtain ⟨ν₀, hν₀, hP, hD⟩ := hnode 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre n Ωs g E aρ CP C Δ Cp
    ℰ k hk hs haρ hΔ hCp ω J i hJi hiJ ht0 ht1 hstop
  obtain rfl : ν₀ = ν := Option.some.inj (hν₀.symm.trans hν)
  set ρ := ((l : ℝ) ^ 2) ^ (-aρ) with hρ
  obtain ⟨hroot', hclose⟩ := ca_baseStep hstep'
  have ed : d i = baseData (stageBaseE m.im ℰ ω (J + 1)) E (1 / 𝔪) m.im
      (gridX g (1 / 𝔪) i ω, gridTime g i) ν₀ :=
    (stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω J i hJi hiJ).trans hD
  have ed' : d (i + 1) = baseData (stageBaseE m.im ℰ ω (J + 1)) E (1 / 𝔪) m.im
      (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) ν' := by
    obtain ⟨h1, h2⟩ := passDiagPath_next E 𝔪 𝔟 ρ m g ℰ k hk ω hJi hiJ hν hstep'
    rcases Nat.lt_or_ge (i + 1) (k (J + 1)) with h | h
    · exact (stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω J (i + 1) (by omega) h).trans (h1 h)
    · have e : i + 1 = k (J + 1) := by omega
      rw [← h2 e, ← stageRunDataE_eq_pre, ← e]
  have hS := hsize 𝔪 (by linarith) l hl2 n Ωs g Ag ((le_max_right _ _).trans hAg) hmesh ω i hdraw
  have hΔt : 0 ≤ gridTime g (i + 1) - gridTime g i := sub_nonneg.2 hmono
  -- the field at the node
  have hνm : ∀ x, ‖ν₀ x - m‖ ≤ 1 / 4 * m.im := fun x => by
    obtain ⟨-, ⟨h1, -⟩, -⟩ := hstop
    have h2 := (h1 x).trans hΔ
    rw [hD] at h2
    have e3 : ν₀ x / (m.im : ℂ) - m / (m.im : ℂ) = (ν₀ x - m) / (m.im : ℂ) := (sub_div _ _ _).symm
    change ‖ν₀ x / (m.im : ℂ) - m / (m.im : ℂ)‖ ≤ 1 / 4 at h2
    rwa [e3, norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le, div_le_iff₀ hY] at h2
  have him : ∀ x, 3 / 4 * m.im ≤ (ν₀ x).im ∧ (ν₀ x).im ≤ 5 / 4 * m.im := fun x => by
    have h1 := (Complex.abs_im_le_norm _).trans (hνm x)
    rw [Complex.sub_im, abs_le] at h1
    constructor <;> linarith [h1.1, h1.2]
  have hρε : ρ ≤ ε * m.im := by
    have h1 : ρ ≤ ((l : ℝ) ^ 2)⁻¹ := by
      rw [hρ, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    have h2 : ((l : ℝ) ^ 2)⁻¹ ≤ 1 / 𝔪 := by
      rw [one_div]
      exact inv_anti₀ h𝔪0 hl2
    exact h1.trans (h2.trans (hmc.trans (mul_le_mul_of_nonneg_left hYlo hε0.le)))
  have hεs : ε ≤ 1 / 10 := by linarith
  have hh : (d i).h ≤ 𝔪 ^ 4 := by
    rw [ed]
    change m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i) / (1 / (1 / 𝔪 * m.im)) ≤ _
    have h1 : remVar (1 / 𝔪) (gridTime g i) ≤ 1 := by
      unfold remVar
      exact (mul_le_of_le_one_right hγ.le (Real.exp_le_one_iff.2 (neg_nonpos.2 ht0))).trans hγ1
    have h2 : 1 / 𝔪 * m.im ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ h𝔪0, mul_one]
      exact hYhi.trans hYm
    rw [div_div_eq_mul_div, div_one]
    calc m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i) * (1 / 𝔪 * m.im) ≤ 𝔪 ^ 2 * 1 * 1 := by
          gcongr
          · exact mul_nonneg hγ.le (Real.exp_pos _).le
          · exact hYhi.trans hYm
      _ ≤ 𝔪 ^ 4 := by
          rw [mul_one, mul_one]
          exact pow_le_pow_right₀ h𝔪1 (by norm_num)
  set S := ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
    |gridTime g (i + 1) - gridTime g i| with hSd
  have hS0 : 0 ≤ S := by positivity
  have hS1 : gridTime g (i + 1) - gridTime g i ≤ S :=
    (le_abs_self _).trans (le_add_of_nonneg_left (norm_nonneg _))
  obtain ⟨hp1, hp2, hp3⟩ := ca_pow h𝔪4 hB₀ hS (Nat.cast_nonneg l) hlB hh
  have hrem : 𝔪 ^ (-(61 : ℝ)) ≤ remVar (1 / 𝔪) (gridTime g i) := by
    have h6 : Real.exp (-(60 * Real.log 𝔪)) = 𝔪 ^ (-(60 : ℝ)) := by
      rw [Real.rpow_def_of_pos h𝔪0]
      congr 1
      ring
    have h7 : 𝔪 ^ (-(61 : ℝ)) = 1 / 𝔪 * 𝔪 ^ (-(60 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add h𝔪0]
      norm_num
    rw [h7, remVar, ← h6]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ht1)) (by positivity)
  have hrem0 : 0 < remVar (1 / 𝔪) (gridTime g i) := mul_pos hγ (Real.exp_pos _)
  refine ⟨?_, ?_, fun x => ?_, hS, ?_, ?_⟩
  · rw [ed]
    exact passDiagNode_baseRoot hP.realSym hγ hY _ _ hP.root
  · rw [ed']
    exact hRS'
  · have h1 := (Complex.abs_im_le_norm (ν' x - ν₀ x)).trans (hclose x)
    rw [Complex.sub_im, abs_le] at h1
    have e2 : (d (i + 1)).y x = (ν' x).im / m.im := by
      rw [ed']
      exact Complex.div_ofReal_im _ _
    rw [e2, div_le_iff₀ hY]
    have h2 : ε * m.im ≤ 1 / 10 * m.im := mul_le_mul_of_nonneg_right hεs hY.le
    linarith [h1.2, (him x).2]
  · rw [ed, ed']
    refine ca_near (ε := ε) (Nν := Nν) hγ hY hP.root hroot' hε0.le hη1 hε2 hε1 (fun x => ?_) ?_ ?_
      (fun x => (hclose x).trans hρε) (fun x => ?_) fun x => ?_
    · have e2 : (baseData (stageBaseE m.im ℰ ω (J + 1)) E (1 / 𝔪) m.im
          (gridX g (1 / 𝔪) i ω, gridTime g i) ν₀).y x = (ν₀ x).im / m.im :=
        Complex.div_ofReal_im _ _
      rw [e2, le_div_iff₀ hY]
      linarith [(him x).1]
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hmono)) hγ.le
    · have e1 : remVar (1 / 𝔪) (gridTime g (i + 1)) =
          Real.exp (-(gridTime g (i + 1) - gridTime g i)) * remVar (1 / 𝔪) (gridTime g i) := by
        rw [remVar, remVar, mul_left_comm, ← Real.exp_add]
        ring_nf
      change (1 - ε) * remVar (1 / 𝔪) (gridTime g i) ≤ remVar (1 / 𝔪) (gridTime g (i + 1))
      rw [e1]
      refine mul_le_mul_of_nonneg_right ?_ hrem0.le
      have h1 := Real.add_one_le_exp (-(gridTime g (i + 1) - gridTime g i))
      linarith [hS1.trans (hp2.trans hme)]
    · have h1 : ‖ν₀ x‖ ≤ ‖ν₀ x - m‖ + ‖m‖ := by simpa using norm_add_le (ν₀ x - m) m
      have h2 : ‖m‖ ≤ |m.re| + |m.im| := Complex.norm_le_abs_re_add_abs_im m
      rw [abs_of_pos hY] at h2
      have h3 : C₀ ≤ C₀ / c₀ * m.im := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
        exact mul_le_mul_of_nonneg_left hYlo hC₀.le
      have h4 := hνm x
      rw [hNν]
      linarith
    · have h1 : |gridX g (1 / 𝔪) (i + 1) ω x - gridX g (1 / 𝔪) i ω x| ≤ S := by
        have h2 := norm_le_pi_norm (gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω) x
        rw [Pi.sub_apply, Real.norm_eq_abs] at h2
        exact h2.trans (le_add_of_nonneg_right (abs_nonneg _))
      refine h1.trans (hp1.trans ?_)
      calc 1 / 𝔪 * 𝔪 ^ (-(61 : ℝ)) ≤ ε * c₀ * remVar (1 / 𝔪) (gridTime g i) := by gcongr
        _ ≤ ε * m.im * remVar (1 / 𝔪) (gridTime g i) := by gcongr
        _ = _ := by ring
  · refine (mul_le_mul_of_nonneg_right hS1 (by positivity)).trans (hp3.trans (hme.trans ?_))
    linarith

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The stopped bundle at a node `i ≥ k₀` gives the node condition of the tests with bounded
draws: a failed root search has `ν = 0`, against `‖ν − m/Y‖ ≤ Δ < 1` of (14.2) [wa:ordinary]. -/
private theorem ca_stop (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) {i : ℕ} (hi : k 0 ≤ i) (hY : 0 < m.im)
    {d₀ : RespData l} {cr Λ A B CP C Δ Cp : ℝ} (hΔ : Δ ≤ 1 / 4) (hd₀ : d₀ = clData E (1 / 𝔪) m.im
      (0, 0) (fun _ => m)) (hcr : cr = d₀.β / d₀.m) (hΛ : Λ = Real.log 𝔪)
    (hord : Ordinary (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) d₀ cr (gridTime g i) m 𝔟 Λ A B CP C Δ)
    (hP : PassiveDiagLine (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) Cp) :
    passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k ω i := by
  subst hd₀ hcr hΛ
  have hm : (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).m = 1 / (1 / 𝔪 * m.im) := by
    unfold stageDataE
    split_ifs <;> rfl
  rw [ordinary_split] at hord
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, -⟩ := hord
  refine ⟨?_, ⟨h1, h2, h3, h4, h5, h6.trans (h7.trans_eq (by rw [hm])), le_of_eq (by rw [hm]),
    h8, h9⟩, fun w hw x => hP w (by exact_mod_cast hw) x⟩
  cases hr : stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i with
  | some ν => rfl
  | none =>
    exfalso
    obtain ⟨x⟩ : Nonempty (Site l) := inferInstance
    have hν : (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).ν x = 0 := by
      unfold stageDataE
      rw [ite_eq_right (not_lt.2 hi), hr]
      simp [baseData]
    have h := (h1 x).trans hΔ
    rw [hν, zero_sub, norm_neg] at h
    have him : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
    have h' := (Complex.abs_im_le_norm _).trans h
    rw [him, abs_one] at h'
    norm_num at h'

/-- Two test families with failure exponent `D_* + 1` give their intersection with exponent
`D_*`. -/
private theorem ca_inter {𝔪 DS : ℝ} (h𝔪 : 2 ≤ 𝔪) (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] {k : ℕ → ℕ} {N : ℕ}
    {Hyp : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → Prop}
    {T T' : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → ℕ →
      Set (GridSpace (Site l) n Ωs)} (h : StepTestsE 𝔪 (DS + 1) P k N Hyp T)
    (h' : StepTestsE 𝔪 (DS + 1) P k N Hyp T') :
    StepTestsE 𝔪 DS P k N Hyp (fun ℰ j => T ℰ j ∩ T' ℰ j) := by
  refine ⟨fun ℰ ℰ' j ω hj => and_congr (h.1 ℰ ℰ' j ω hj) (h'.1 ℰ ℰ' j ω hj), fun ℰ hℰ => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 ℰ hℰ
  obtain ⟨h1', h2'⟩ := h'.2 ℰ hℰ
  refine ⟨fun j hj => (h1 j hj).inter (h1' j hj), fun j hj S hS => ?_⟩
  have h0 : 0 < 𝔪 := by linarith
  have hr : 𝔪 ^ (-(DS + 1)) / 64 + 𝔪 ^ (-(DS + 1)) / 64 ≤ 𝔪 ^ (-DS) / 64 := by
    have e : 𝔪 ^ (-DS) = 𝔪 ^ (-(DS + 1)) * 𝔪 := by
      rw [show -DS = -(DS + 1) + 1 by ring, Real.rpow_add h0, Real.rpow_one]
    have h3 : 0 < 𝔪 ^ (-(DS + 1)) := Real.rpow_pos_of_pos h0 _
    rw [e]
    nlinarith
  have hp : 0 ≤ 𝔪 ^ (-(DS + 1)) / 64 := by positivity
  rw [Set.compl_inter, Set.inter_union_distrib_left]
  calc _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add (h2 j hj S hS) (h2' j hj S hS)
    _ = ENNReal.ofReal (𝔪 ^ (-(DS + 1)) / 64 + 𝔪 ^ (-(DS + 1)) / 64) * gridMeasure P S := by
        rw [ENNReal.ofReal_add hp hp, add_mul]
    _ ≤ _ := by gcongr

omit n Ωs in
/-- A larger bound of the Hilbert norm. -/
private theorem ca_op_mono {M : Matrix (Site l) (Site l) ℂ} {a c : ℝ} (hac : a ≤ c) (ha : 0 ≤ a)
    (h : OpNormLe M a) : OpNormLe M c := fun v =>
  (h v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hac 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The active conjugation bounds along one stage `J` (§14.6): on the tests of the stage, with the
Hilbert cap `L_s` at its start, if (14.2) [wa:ordinary], the passive diagonals and the row test hold
at the nodes before `i`, then the state of the stage at `i` (the node state, or the state before the
next join) has the Hilbert cap `L₁`, the cap `L_s/2` from time `19/8` after the start on, and, for
`i` after the start, the bounds (14.15) [wa:active]. -/
private theorem ca_stage (c₀ C₀ Ab B₀ Cp aρ τ b δ L₀ Hs L₁ Ls : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hAb : 1 ≤ Ab) (hB₀ : 0 ≤ B₀) (hCp : 1 ≤ Cp) (haρ : 19 ≤ aρ) (hτ : 0 < τ) (hb : 0 < b)
    (hb1 : b ≤ 1) (hδ : 0 < δ) (hHs : 0 ≤ Hs) (hLs : 16 ≤ Ls) (hLL : Ls ≤ L₁)
    (hL : 16 * Ls * Real.exp (2 * Hs) = L₁) (hL2 : L₁ ^ Real.exp (-(3 * b / 16)) ≤ Ls / 2) :
    ∃ Ag₀ : ℝ, ∀ᶠ 𝔪 : ℝ in atTop, ∀ (𝔟 : ℝ), 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
      (E CP C Δ Ag ζm : ℝ) (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
      (k : ℕ → ℕ) (N Nw : ℕ) (Fam : Finset (Site l → ℝ))
      (obs : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ)) (tol tolχ : ℝ),
      IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k → (∀ j ω, (ℰ j ω).IsSymm) →
      Δ ≤ 1 / 4 → Ag₀ ≤ Ag → g.MeshCond ((l : ℝ) ^ 2) Ag → 2 ≤ C → 0 < ζm →
      (∀ F ∈ Fam, LipOne F) → 16 / 5 * L₀ < Nw →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let D : GridSpace (Site l) n Ωs → ℕ → RespData l := stageDataE E 𝔪 𝔟 ρ m g ℰ k
    let a := conjActiveCol_aac Ab B₀ τ b δ
    ∀ (ω : GridSpace (Site l) n Ωs) (J : ℕ), J < N →
      ω ∈ conjActiveProb_test E 𝔪 𝔟 B₀ ζm a b C (2 * Ls) Hs Nw m g k Fam ℰ J →
      StageTestOKE E 𝔪 𝔟 ρ m g ℰ k (passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k) obs obs tol tolχ
        ω J →
      ConjActiveProb_Cap (D ω (k J)) Fam 𝔟 ζm a b (gridTime g (k J)) (gridTime g (k J)) Ls →
    ∀ i, k J ≤ i → i ≤ k (J + 1) →
      (∀ i', k J ≤ i' → i' < i → passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k ω i' ∧
        (∃ (d₀ : RespData l) (cr A B : ℝ),
          Ordinary (D ω i') d₀ cr (gridTime g i') m 𝔟 (Real.log 𝔪) A B CP C Δ) ∧
        ∀ x, ∑ z, rowWt δ (zetaRamp ζm (gridTime g (k J)) (gridTime g i')) b τ
          (rDist (D ω i') (capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g i')) x z) ^ 2 *
            (D ω i').P x z ≤ 1) →
      ConjActiveProb_Cap (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω J i) Fam 𝔟 ζm a b (gridTime g (k J))
          (gridTime g i) L₁ ∧
        (gridTime g (k J) + 19 / 8 ≤ gridTime g i →
          ConjActiveProb_Cap (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω J i) Fam 𝔟 ζm a b
            (gridTime g (k J)) (gridTime g i) (Ls / 2)) ∧
        (k J < i → ActiveConjLine (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω J i) ↑Fam 𝔟 a
          (zetaRamp ζm (gridTime g (k J)) (gridTime g i)) b
          (capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g i)) C L₁) := by
  have hL16 : 16 ≤ L₁ := hLs.trans hLL
  have hL0 : 0 < L₁ := by linarith
  set η : ℝ := 1 / (100 * L₁) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hηL : L₁ * η ≤ 1 / 10 := by
    have : L₁ * η = 1 / 100 := by
      rw [hη]
      field_simp
    rw [this]
    norm_num
  obtain ⟨Ag₁, hstepF⟩ := ca_step c₀ C₀ Ab B₀ Cp aρ η hc₀ hC₀ hAb hB₀ hCp haρ hη0
    (hη1.trans (by norm_num))
  obtain ⟨𝔪p, -, hpathF⟩ := conjActiveProb_path c₀ C₀ Ab B₀ τ b δ hc₀ hC₀ hAb hB₀ hτ hb hb1 hδ
  obtain ⟨𝔪e, -, henvF⟩ := conjActiveCol_env c₀ C₀ hc₀ hC₀
  refine ⟨max 1 Ag₁, ?_⟩
  filter_upwards [hstepF, eventually_ge_atTop 𝔪p, eventually_ge_atTop 𝔪e,
    ca_nextLine Ab B₀ τ b δ hAb hB₀ hτ hb hb1 hδ, eventually_ge_atTop (8 : ℝ)]
    with 𝔪 hstep h𝔪p h𝔪e hline h𝔪8
  intro 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl32 hlB m hYlo hYhi hre n Ωs _ g E CP C Δ Ag ζm ℰ k N Nw Fam obs tol tolχ
    hdiv hs hΔ hAg hmesh hC hζm hFam hNw ρ D a ω J hJN htest hdr hcap i hJi hiJ hyp
  have hk : StrictMono k := hdiv.1
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hJ1 : k (J + 1) ≤ k N := hk.monotone hJN
  have hkN : k N ≤ n := hdiv.2.1
  have hJJ : k J ≤ k (J + 1) := (hk (Nat.lt_succ_self J)).le
  have htJ : gridTime g (k (J + 1)) ≤ 60 * Real.log 𝔪 := by
    rw [← hdiv.2.2.2.1]
    exact stb_time_mono g hJ1
  have hrun : ∀ q, k J ≤ q → q < k (J + 1) → stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω J q = D ω q :=
    fun q h1 h2 => stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω J q h1 h2
  rcases hJi.eq_or_lt with h0 | h0
  · subst h0
    rw [hrun _ le_rfl (hk (Nat.lt_succ_self J))]
    exact ⟨fun F hF σ hσ => ca_op_mono hLL (by linarith) (hcap F hF σ hσ),
      fun h => by linarith, fun h => absurd h (lt_irrefl _)⟩
  have hmesh8 : g.mesh ≤ 1 / 8 := by
    have h1 : 8 ≤ (l : ℝ) ^ 2 := by
      have h2 : 𝔪 ≤ (l : ℝ) := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl32
      exact (h𝔪8.trans h2).trans (le_self_pow₀ (h𝔪1.trans h2) two_ne_zero)
    calc g.mesh ≤ ((l : ℝ) ^ 2) ^ (-Ag) := hmesh
      _ ≤ ((l : ℝ) ^ 2) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith)
          (neg_le_neg ((le_max_left _ _).trans hAg))
      _ ≤ 1 / 8 := by
          rw [Real.rpow_neg_one, one_div]
          exact inv_anti₀ (by norm_num) h1
  have hsteps : ∀ q, k J ≤ q → q < i → _ := fun q h1 h2 =>
    hstep 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre n Ωs g E CP C Δ Ag ℰ k hk hs hΔ
      ((le_max_right _ _).trans hAg) hmesh ω J q h1 (by omega) (by omega)
      ((stb_time_mono g (by omega : q + 1 ≤ k (J + 1))).trans htJ) (hyp q h1 h2).1 (by
        have h3 := (stepTestProb_lt_stop_iff (passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k ω) k J
          (r := q - k J) (by omega)).2 fun r' hr' => (hyp (k J + r') (Nat.le_add_right _ _)
            (by omega)).1
        exact hdr.1 q h1 (by omega) (by omega))
  obtain ⟨-, hr', hy', -, -, -⟩ := hsteps (i - 1) (by omega) (by omega)
  obtain ⟨hr0, -, -, -, hnear, hshort⟩ := hsteps (i - 1) (by omega) (by omega)
  have hi1 : i - 1 + 1 = i := by omega
  rw [hi1] at hr' hy' hnear hshort
  have hpath := hpathF 𝔪 𝔟 h𝔪p h𝔟0 h𝔪𝔟 l hlB m hYlo hYhi hre (stageBaseE m.im ℰ ω (J + 1)) E C ζm
    L₀ Hs L₁ Ls n Nw g (fun q => gridX g (1 / 𝔪) q ω)
    (fun q => (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω J q).getD 0) (k J) (k (J + 1)) Fam
    (passDiagTests_base_realSym _ _ hs _ _) (by linarith) hζm hFam hHs hLs hL hL2 hJJ hmesh8 htJ
    (hdiv.2.2.2.2 J hJN).2 hNw (conjActiveProb_test_win htest) (by
      have h1 := hcap
      rw [← hrun _ le_rfl (hk (Nat.lt_succ_self J))] at h1
      exact h1)
  have hhyp : ∀ q, k J ≤ q → q < i → ConjActiveProb_Hyp (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω J q) 𝔪 𝔟 C
      ζm b δ τ (gridTime g (k J)) (gridTime g q) m := fun q h1 h2 => by
    obtain ⟨-, ⟨d₀, cr, A, B, hO⟩, hrow⟩ := hyp q h1 h2
    refine ⟨(hsteps q h1 h2).1, ⟨d₀, cr, gridTime g q, A, B, CP, Δ, by linarith, ?_⟩, ?_⟩
    · rw [hrun q h1 (by omega)]
      exact hO
    · rw [hrun q h1 (by omega)]
      exact hrow
  have hcapAt : ∀ q, k J < q → q ≤ i → _ := fun q h1 h2 =>
    hpath q h1.le (h2.trans hiJ) (fun q' h3 h4 => ⟨hhyp q' h3 (by omega),
      (hsteps q' h3 (by omega)).2.2.2.1⟩)
      (by
        have h3 := (hsteps (q - 1) (by omega) (by omega)).2.1
        rw [show q - 1 + 1 = q by omega] at h3
        exact h3)
      (by
        have h3 := (hsteps (q - 1) (by omega) (by omega)).2.2.1
        rw [show q - 1 + 1 = q by omega] at h3
        exact h3)
  refine ⟨(hcapAt i h0 le_rfl).1, (hcapAt i h0 le_rfl).2, fun _ => ?_⟩
  obtain ⟨-, ⟨d₀, cr, A, B, hO⟩, hrow⟩ := hyp (i - 1) (by omega) (by omega)
  have hprev : ConjActiveProb_Cap (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω J (i - 1)) Fam 𝔟 ζm a b
      (gridTime g (k J)) (gridTime g (i - 1)) L₁ := by
    rcases Nat.eq_or_lt_of_le (show k J ≤ i - 1 by omega) with h1 | h1
    · rw [← h1, hrun _ le_rfl (hk (Nat.lt_succ_self J))]
      exact fun F hF σ hσ => ca_op_mono hLL (by linarith) (hcap F hF σ hσ)
    · exact (hcapAt (i - 1) h1 (by omega)).1
  rw [← hrun (i - 1) (by omega) (by omega)] at hO hrow
  exact hline 𝔟 h𝔟0 h𝔪𝔟 l _ _ ζm (dExp * Real.log 𝔟) (gridTime g (k J)) (gridTime g (i - 1))
    (gridTime g i) η C L₁ ↑Fam
    (henvF 𝔪 𝔟 B₀ (gridTime g (i - 1)) m h𝔪e hYlo hYhi
      ((stb_time_mono g (by omega : i - 1 ≤ k (J + 1))).trans htJ) l _ d₀ cr _ _ A B CP C Δ hlB hr0
      rfl rfl hO (by linarith))
    hr' hζm hrow (fun F hF => hFam F hF) (stb_time_mono g (by omega))
    (conjActiveCol_h rfl rfl rfl rfl) hη0.le hη1 (by linarith) hηL hC hnear hshort hprev
    (hcapAt i h0 le_rfl).1

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] n Ωs in
/-- The last join of a node of stage `J` is `J`. -/
private theorem ca_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {J i : ℕ} (hi : k J ≤ i)
    (hi' : i < k (J + 1)) : lastJoin k i = J := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(hk.le_apply).trans hi, fun _ => hi, fun j' hj' _ h => ?_⟩
  exact absurd (hi'.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] n Ωs in
/-- Before the first join the last join is `0` by convention. -/
private theorem ca_lastJoin_zero {k : ℕ → ℕ} (hk : StrictMono k) : lastJoin k (k 0 - 1) = 0 := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_zero_iff]
  intro j hj hj' h
  have := hk hj
  omega

end Process

/-! ### The step unit -/

/-- L3-c1, §14.6 first part, (14.14) [wa:trace], (14.15) [wa:active], over a frame: `∃ a_ac`, `L₁
≥ 2` after the row parameters `τ, b, δ`; the active conjugation bounds at the rate `a_acζ^b`, for
a ramp start `ζ₋` small against the join rate `a_endκ_w/(1600A_b)`, §14.7. -/
def L3c1StmtF'' (U : UnitFrame) : Prop :=
  ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab → ∀ t4 : Tier4, t4.OK →
  ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc →
  ∀ τ b δ : ℝ, 0 < τ → 0 < b → b < 1 → 0 < δ →
  ∃ aac L₁ : ℝ, 0 < aac ∧ 2 ≤ L₁ ∧
  ∀ t6 : Tier6, t6.OK → t6.τ = τ → t6.bS = b → t6.δR = δ → t6.aac = aac → t6.L₁ = L₁ →
  t6.ζm ^ t6.bS < t6.τ / 2 →
    t6.ζm ^ t6.bS * max (t6.δR ^ t6.bS) (max t6.aac t6.ap) < t6.aEnd * kwExp / (6400 * Ab) →
  UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ _ t6 t8 c Fam _ _ sF d s => ActiveConjLine d Fam c.𝔟 t6.aac (zetaRamp t6.ζm sF s)
      t6.bS (capLen c.𝔟 c.s₀ s) t8.C t6.L₁)
    (fun _ _ _ _ _ t6 t8 c Fam _ _ sF d s => ActiveConjLine d Fam c.𝔟 t6.aac (zetaRamp t6.ζm sF s)
      t6.bS (capLen c.𝔟 c.s₀ s) t8.C t6.L₁)

/-- Proposition 8 [wa:prop], §14.6, first part: over every frame with the record `UnitFrame.OK`,
the active conjugation bounds hold along a stage. -/
theorem conjActive_holds : FrameGen L3c1StmtF'' := by
  intro U c₀ C₀ cf Cf cg hc₀ hC₀ _ _ _ hU
  obtain ⟨hBase, hRoot, -, -, hDelta, -⟩ := hU
  intro t2 ht2 Ab hAb t4 _ Mo B₀ DS aρ CF Cc h5 τ b δ hτ hb hb1 hδ
  obtain ⟨hB31, hDS, haρ, -, -⟩ := h5
  have hB₀ : 0 ≤ B₀ := by linarith
  obtain ⟨Hs, hHs, hprobF⟩ := conjActiveProb_prob
  obtain ⟨L₁, Ls, hLs, hLL, hL, hL2⟩ := conjActiveStart_L1 4 Hs b (by norm_num) hHs.le hb
  have hL' : 16 * Ls * Real.exp (2 * Hs) = L₁ := by
    rw [← hL]
    ring
  obtain ⟨ha0, ha2⟩ := conjActiveCol_aac_pos (b := b) hAb hB₀ hτ hδ
  refine ⟨conjActiveCol_aac Ab B₀ τ b δ, L₁, ha0, by linarith, ?_⟩
  rintro t6 ht6 rfl rfl rfl haac rfl - hP2
  set a := conjActiveCol_aac Ab B₀ t6.τ t6.bS t6.δR with ha
  rw [haac] at hP2
  refine ⟨0, fun L₀ hL₀ Cs jmax _ _ => ⟨2, 1, two_pos, one_pos, fun C ϑ h8 => ?_⟩⟩
  intro t8
  have hC : 2 ≤ C := h8.2.2.1
  have hC' : 0 < t8.C := show 0 < C by linarith
  have hϑ : 0 < t8.ϑ := h8.2.2.2.1
  have hζm : 0 < t6.ζm := ht6.2.2.2.2.2.2.2.1
  have hζm1 : t6.ζm ≤ 1 := ht6.2.2.2.2.2.2.2.2.1
  have hL₀pos : 0 < L₀ := ht6.2.2.2.2.1.trans_le hL₀
  have hL₀3 : 3 ≤ L₀ := by
    have h1 : 2000 * Real.log 16 ≤ t6.L₀s := ht6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 : (1 : ℝ) ≤ Real.log 16 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact Real.exp_one_lt_d9.le.trans (by norm_num)
    linarith
  set Cp : ℝ := max 1 t2.Cpass with hCpd
  have hCp1 : 1 ≤ Cp := le_max_left _ _
  set Nw : ℕ := ⌊16 / 5 * L₀⌋₊ + 1 with hNwd
  have hNw : 16 / 5 * L₀ < Nw := by
    rw [hNwd]
    push_cast
    exact Nat.lt_floor_add_one _
  obtain ⟨𝔪B, hB⟩ := hBase Ab
  obtain ⟨𝔪R, hR⟩ := hRoot Ab
  obtain ⟨𝔪D, hD⟩ := hDelta t8 hϑ hC' (1 / 4) (by norm_num) Ab
  obtain ⟨Ag₁, 𝔪T, -, hprob⟩ := hprobF c₀ Ab B₀ (DS + 1) CF L₀ C (2 * Ls) Nw hc₀ hAb hB₀
    (by linarith) (by linarith) (by linarith)
  obtain ⟨Ag₂, hprob'⟩ := passDiagProb_prob c₀ C₀ Ab B₀ (DS + 1) Cp L₀ hc₀ hC₀ hAb hB₀
    (by linarith) hCp1 hL₀pos
  obtain ⟨Ag₃, hstageF⟩ := ca_stage c₀ C₀ Ab B₀ Cp aρ t6.τ t6.bS t6.δR L₀ Hs t6.L₁ Ls hc₀ hC₀ hAb
    hB₀ hCp1 haρ hτ hb hb1.le hδ hHs.le hLs hLL hL' hL2
  obtain ⟨𝔪J, -, hjoinF⟩ := conjActiveStart_join Ab B₀ t6.τ t6.bS t6.δR hAb hB₀ hτ hb hb1.le hδ
  obtain ⟨𝔪E, -, henvF⟩ := conjActiveCol_env c₀ C₀ hc₀ hC₀
  obtain ⟨𝔪S, -, hpre0F⟩ := conjActiveStart_pre0_stage c₀ C₀ Ab hc₀ hC₀ hAb
  obtain ⟨𝔪₀, h𝔪₀⟩ := eventually_atTop.1 (hprob'.and (hstageF.and ((eventually_ge_atTop 𝔪B).and
    ((eventually_ge_atTop 𝔪R).and ((eventually_ge_atTop 𝔪D).and ((eventually_ge_atTop 𝔪T).and
      ((eventually_ge_atTop 𝔪J).and ((eventually_ge_atTop 𝔪E).and ((eventually_ge_atTop 𝔪S).and
        (eventually_ge_atTop (2 : ℝ)))))))))))
  refine ⟨max Ag₁ (max Ag₂ Ag₃), 𝔪₀, fun 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr Fam hFam => ?_⟩
  intro ρ s₀ Λ Start
  obtain ⟨hprob𝔪, hstage, h1, h2, h3, h4, h5, h6, h7, h𝔪2⟩ := h𝔪₀ 𝔪 h𝔪
  have hAg1 := le_max_left Ag₁ (max Ag₂ Ag₃)
  have hAg2 := (le_max_left Ag₂ Ag₃).trans (le_max_right Ag₁ (max Ag₂ Ag₃))
  have hAg3 := (le_max_right Ag₂ Ag₃).trans (le_max_right Ag₁ (max Ag₂ Ag₃))
  set Ag := max Ag₁ (max Ag₂ Ag₃) with hAgd
  obtain ⟨h𝔟0, h𝔟2, h𝔪𝔟, -, hl32, hlB, -, hmesh, hdiv⟩ := hB B₀ L₀ Ag 𝔪 𝔟 l E m n g N k h1 hfr
  obtain ⟨hYlo, hYhi, hre⟩ := hR B₀ L₀ Ag 𝔪 𝔟 l E m n g N k h2 hfr
  obtain ⟨-, hΔ⟩ := hD B₀ L₀ Ag 𝔪 𝔟 l E m n g N k h3 hfr
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔟1 : 1 < 𝔟 := by
    by_contra h
    have := Real.rpow_le_one h𝔟0.le (not_lt.1 h) (by linarith : 0 ≤ Ab)
    linarith
  have hk : StrictMono k := hdiv.1
  refine ⟨fun ℰ j => conjActiveProb_test E 𝔪 𝔟 B₀ t6.ζm a t6.bS C (2 * Ls) Hs Nw m g k Fam ℰ j ∩
    {ω | StageTestOKE E 𝔪 𝔟 ρ m g ℰ k
      (passDiagTests_stop E 𝔪 𝔟 ρ t2.CP t8.C (U.delta t8 𝔟 m.im) Cp m g ℰ k)
      (passDiagTests_list l (passDiagTests_low 𝔪)) (passDiagTests_list l (passDiagTests_low 𝔪))
      (𝔟 ^ (-(dExp / 1000))) (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j}, ?_, ?_⟩
  · exact ca_inter h𝔪2 P
      (hprob 𝔪 𝔟 h4 h𝔟0 h𝔪𝔟 l hl32 hlB m hYlo n Ωs P g E ρ Cc Ag t6.ζm a t6.bS N k Fam hAg1 hmesh
        hdiv hFam.2.2)
      (hprob𝔪 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre n Ωs P g E aρ t2.CP t8.C
        (U.delta t8 𝔟 m.im) Cc Ag N k hAg2 hmesh hdiv haρ hΔ)
  intro ℰ hℰ A B hAB c d₀ c₀' ω j hj _ hT hJn
  have hs : ∀ j ω, (ℰ j ω).IsSymm := hℰ.1.1
  set Δ : ℝ := U.delta t8 𝔟 m.im with hΔd
  have hrr : ∀ s, zetaRamp t6.ζm s s = t6.ζm := fun s => by
    rw [zetaRamp, sub_self, zero_div, Real.exp_zero, mul_one, min_eq_right hζm1]
  have hts : gridTime g (k 0) = s₀ := hdiv.2.2.1
  have hmono : ∀ {p q : ℕ}, p ≤ q → gridTime g p ≤ gridTime g q := fun h => stb_time_mono g h
  have htop : ∀ J ≤ j + 1, gridTime g (k J) ≤ 60 * Real.log 𝔪 := fun J hJ => by
    rw [← hdiv.2.2.2.1]
    exact hmono (hk.monotone (by omega))
  -- what the bundle gives at a node of a stage
  have hnode : ∀ J q, k J ≤ q → q < k (J + 1) →
      ProvBundleF t2 t4 t6 t8 c Δ (↑Fam) Mo d₀ c₀' m
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k (lastJoin k q))) (gridTime g (k (lastJoin k q)))
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω q) (gridTime g q) →
      passDiagTests_stop E 𝔪 𝔟 ρ t2.CP C Δ Cp m g ℰ k ω q ∧
        (∃ (d₀ : RespData l) (cr A B : ℝ), Ordinary (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω q) d₀ cr
          (gridTime g q) m 𝔟 (Real.log 𝔪) A B t2.CP C Δ) ∧
        ∀ x, ∑ z, rowWt t6.δR (zetaRamp t6.ζm (gridTime g (k J)) (gridTime g q)) t6.bS t6.τ
          (rDist (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω q) (capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g q))
            x z) ^ 2 * (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω q).P x z ≤ 1 := by
    intro J q h1 h2 hb
    rw [ca_lastJoin hk h1 h2] at hb
    obtain ⟨hord, -, -, hpass, -, -, hrow, -⟩ := hb
    refine ⟨ca_stop E 𝔪 𝔟 ρ m g ℰ k ω ((hk.monotone (Nat.zero_le J)).trans h1) hY hΔ rfl rfl rfl
      hord fun w hw x => (hpass w hw x).trans (le_max_right _ _), ⟨_, _, _, _, hord⟩, hrow.2.1⟩
  -- the passage through a join
  have hjoin : ∀ J ≤ j + 1, ∀ sF, sF ≤ gridTime g (k J) → ∀ dF,
      ProvBundleF t2 t4 t6 t8 c Δ (↑Fam) Mo d₀ c₀' m dF sF (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω J)
        (gridTime g (k J)) →
      ConjActiveProb_Cap (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω J) Fam 𝔟 t6.ζm a t6.bS sF
        (gridTime g (k J)) (Ls / 2) →
      ConjActiveProb_Cap (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k J)) Fam 𝔟 t6.ζm a t6.bS
        (gridTime g (k J)) (gridTime g (k J)) Ls ∧
      ActiveConjLine (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k J)) (↑Fam) 𝔟 a t6.ζm t6.bS
        (capLen 𝔟 s₀ (gridTime g (k J))) C t6.L₁ := by
    intro J hJ sF hsF dF hb hcap
    obtain ⟨hord, -, -, -, -, -, hrow, -⟩ := hb
    have hJ' := hJn J hJ
    obtain ⟨hroot, hy, hst⟩ := conjActiveStart_states E 𝔪 𝔟 ρ m g ℰ k ω hs hk h𝔪0 hY h𝔟1 J
      fun x => (hord.1 x).trans (hΔ.trans (by norm_num))
    obtain ⟨hroot', -, hm', hβ'⟩ := hst hJ'.1
    obtain ⟨hmP, hβP⟩ := conjActiveStart_pre_data E 𝔪 𝔟 ρ m g ℰ k ω J
    have hK : (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω J).m = 𝔪 / m.im := by
      rw [hmP]
      field_simp
    have hS := henvF 𝔪 𝔟 B₀ (gridTime g (k J)) m h6 hYlo hYhi (htop J hJ) l _ d₀ c₀' _ _ _ _ _ _ Δ
      hlB hroot hmP hβP hord (hΔ.trans (by norm_num))
    have hrate : a * t6.ζm ^ t6.bS ≤ t6.aEnd * kwExp / (6400 * Ab) := by
      have h9 : a ≤ max (t6.δR ^ t6.bS) (max a t6.ap) := (le_max_left _ _).trans (le_max_right _ _)
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left h9 (Real.rpow_nonneg hζm.le _)).trans hP2.le
    have hz : t6.ζm ≤ zetaRamp t6.ζm sF (gridTime g (k J)) := by
      have := (conjActiveCol_ramp (s₀ := s₀) (s₁ := sF) hζm h𝔟0 hsF).2.1
      rwa [hrr] at this
    have hres := hjoinF 𝔪 𝔟 h5 h𝔟0 h𝔪𝔟 l (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω J)
      (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k J)) (ℰ J ω) A B
      (zetaRamp t6.ζm sF (gridTime g (k J))) t6.ζm s₀ (gridTime g (k J)) Λ _ _ _ t6.aEnd C Ls
      (↑Fam) hS hroot' hm' hβ' hy hζm hz (by rw [hK]; exact hAB)
      (by rw [← hts]; exact hmono (hk.monotone (Nat.zero_le J))) hJ' hrate hrow.2.1
      (fun F hF => hFam.1 F hF) hC (by linarith) hcap
    refine ⟨fun F hF σ hσ => ?_, hres.2 t6.L₁ hLL⟩
    have h9 := hres.1 F hF σ hσ
    rw [hrr]
    exact h9
  have hlen : ∀ J ≤ j, gridTime g (k J) + 19 / 8 ≤ gridTime g (k (J + 1)) := fun J hJ => by
    have := (hdiv.2.2.2.2 J (by omega)).1
    linarith
  -- the caps at the stage starts
  have hstart : ∀ J ≤ j + 1,
      (∀ i', k 0 ≤ i' → i' < k J → ProvBundleF t2 t4 t6 t8 c Δ (↑Fam) Mo d₀ c₀' m
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k (lastJoin k i'))) (gridTime g (k (lastJoin k i')))
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i') (gridTime g i')) →
      (∀ j' ≤ J, ProvBundleF t2 t4 t6 t8 c Δ (↑Fam) Mo d₀ c₀' m
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k (lastJoin k (k j' - 1))))
        (gridTime g (k (lastJoin k (k j' - 1)))) (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j')
        (gridTime g (k j'))) →
      ConjActiveProb_Cap (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k J)) Fam 𝔟 t6.ζm a t6.bS
        (gridTime g (k J)) (gridTime g (k J)) Ls ∧
      ActiveConjLine (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k J)) (↑Fam) 𝔟 a t6.ζm t6.bS
        (capLen 𝔟 s₀ (gridTime g (k J))) C t6.L₁ := by
    intro J
    induction J with
    | zero =>
      intro hJ _ hpre
      have hbd := hpre 0 le_rfl
      rw [ca_lastJoin_zero hk] at hbd
      refine hjoin 0 hJ _ le_rfl _ hbd fun F hF σ hσ => ?_
      have h9 := hpre0F 𝔪 𝔟 h7 h𝔟1 h𝔟2 h𝔪𝔟 l n Ωs E ρ m g ℰ k ω hYlo hYhi hs hk hts
        (fun x => (hbd.1.1 x).trans (hΔ.trans (by norm_num))) a t6.ζm t6.bS F σ ha0.le ha2 hζm hζm1
        hb hb1.le (hFam.1 F hF) hσ
      rw [hrr]
      rw [hts] at h9 ⊢
      exact ca_op_mono (by linarith) (by norm_num) h9
    | succ J ih =>
      intro hJ hpr hpre
      have hJJ : k J < k (J + 1) := hk (Nat.lt_succ_self J)
      obtain ⟨hc, -⟩ := ih (by omega) (fun i' h9 h10 => hpr i' h9 (by omega))
        fun j' hj' => hpre j' (by omega)
      have hst := hstage 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre n Ωs g E t2.CP C Δ Ag t6.ζm ℰ k N
        Nw Fam _ _ _ hdiv hs hΔ hAg3 hmesh hC hζm hFam.1 hNw ω J (by omega) (hT J (by omega)).1
        (hT J (by omega)).2 hc (k (J + 1)) hJJ.le le_rfl fun i' h9 h10 =>
          hnode J i' h9 h10 (hpr i' ((hk.monotone (Nat.zero_le J)).trans h9) h10)
      have hb := hpre (J + 1) le_rfl
      rw [ca_lastJoin hk (show k J ≤ k (J + 1) - 1 by omega) (by omega)] at hb
      have h9 := hst.2.1 (hlen J (by omega))
      rw [stageRunDataE_eq_pre] at h9
      exact hjoin (J + 1) hJ _ (hmono hJJ.le) _ hb h9
  refine ⟨fun i hi0 hij hprov hpre => ?_, fun j' hj'1 hj'j hprov hpre => ?_⟩
  · change ActiveConjLine (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) (↑Fam) 𝔟 t6.aac
      (zetaRamp t6.ζm (gridTime g (k (lastJoin k i))) (gridTime g i)) t6.bS
      (capLen 𝔟 s₀ (gridTime g i)) C t6.L₁
    rw [haac]
    obtain ⟨J, hJi, hiJ⟩ := passDiagCompare_stageIdx k hk hi0
    have hJj : J ≤ j + 1 := hk.le_iff_le.1 (hJi.trans hij)
    rw [ca_lastJoin hk hJi hiJ]
    obtain ⟨hc, hl⟩ := hstart J hJj (fun i' h9 h10 => hprov i' h9 (by omega))
      fun j' hj' => hpre j' ((hk.monotone hj').trans hJi)
    rcases hJi.eq_or_lt with h9 | h9
    · subst h9
      rw [hrr]
      exact hl
    · have hJj' : J ≤ j := by
        by_contra h
        have : J = j + 1 := by omega
        subst this
        omega
      have hst := hstage 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre n Ωs g E t2.CP C Δ Ag t6.ζm ℰ k N
        Nw Fam _ _ _ hdiv hs hΔ hAg3 hmesh hC hζm hFam.1 hNw ω J (by omega) (hT J hJj').1
        (hT J hJj').2 hc i hJi hiJ.le fun i' h10 h11 =>
          hnode J i' h10 (by omega) (hprov i' ((hk.monotone (Nat.zero_le J)).trans h10) h11)
      have h10 := hst.2.2 h9
      rwa [stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω J i hJi hiJ] at h10
  · change ActiveConjLine (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j') (↑Fam) 𝔟 t6.aac
      (zetaRamp t6.ζm (gridTime g (k (lastJoin k (k j' - 1)))) (gridTime g (k j'))) t6.bS
      (capLen 𝔟 s₀ (gridTime g (k j'))) C t6.L₁
    rw [haac]
    obtain ⟨J, rfl⟩ : ∃ J, j' = J + 1 := ⟨j' - 1, by omega⟩
    have hJJ : k J < k (J + 1) := hk (Nat.lt_succ_self J)
    rw [ca_lastJoin hk (show k J ≤ k (J + 1) - 1 by omega) (by omega)]
    obtain ⟨hc, -⟩ := hstart J (by omega) (fun i' h9 h10 => hprov i' h9 (by omega))
      fun j'' hj'' => hpre j'' (by omega)
    have hst := hstage 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre n Ωs g E t2.CP C Δ Ag t6.ζm ℰ k N Nw
      Fam _ _ _ hdiv hs hΔ hAg3 hmesh hC hζm hFam.1 hNw ω J (by omega) (hT J (by omega)).1
      (hT J (by omega)).2 hc (k (J + 1)) hJJ.le le_rfl fun i' h9 h10 =>
        hnode J i' h9 h10 (hprov i' ((hk.monotone (Nat.zero_le J)).trans h9) h10)
    have h10 := hst.2.2 hJJ
    rwa [stageRunDataE_eq_pre] at h10

end Anderson2D.Stage
