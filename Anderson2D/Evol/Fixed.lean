module

public import Anderson2D.Evol.FixedTools
public import Anderson2D.Evol.PairShiftBound
public import Anderson2D.Evol.TypicalMixture
public import Anderson2D.Evol.TypicalPair

/-!
# The fixed bounds of the columns up to `T₀`, §13.7

The typical paths for a pair up to a node, and (13.33): in the window and the low ratio, with
`T₀ = Y^δ` for small `δ`, outside a small probability every node up to `k_{T₀}` is good and
the three column quantities of `G̃` stay bounded.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-! ### (13.33) -/

section Fixed

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- The typical paths for the pair `(o, x)` up to node `k₀` (§13.7): `k₀ ≤ τ₁`, every step
before `k₀` has `‖X_{j+1} − X_j‖_∞ + Δs_j < r`, the non-column tests improve at every node
`k ≤ k₀`, and (13.29) holds at every node `k ≤ k₀`. -/
def FixedTyp (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (T₀ r C₀ : ℝ) (k₀ : ℕ) (o x : Site l)
    (y : GridSpace (Site l) n Ωs) : Prop :=
  k₀ ≤ earlyStop E 𝔪 cg ρ m g T₀ y ∧
    (∀ j < k₀, ‖gridX g (1 / 𝔪) (j + 1) y - gridX g (1 / 𝔪) j y‖ +
      (gridTime g (j + 1) - gridTime g j) < r) ∧
    (∀ k ≤ k₀, typImproved E 𝔪 cg ρ m g y k) ∧
    ∀ k ≤ k₀, PairTyp E 𝔪 m (typData E 𝔪 ρ m g y k).G o x C₀

end Fixed

/-! ### Arithmetic of the bootstrap -/

/-- `X^{1/e} ≤ Y` gives `X ≤ Y^e`, for `X ≥ 0`, `e > 0`. -/
private theorem fx_le_rpow_of_inv {X Y e : ℝ} (hX : 0 ≤ X) (he : 0 < e) (h : X ^ e⁻¹ ≤ Y) :
    X ≤ Y ^ e := by
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hX _) h he.le
  rwa [Real.rpow_inv_rpow hX he.ne'] at h1

/-- `T₀^{C'} = Y^{δC'} ≤ Y^a` when `δ(C' + 1) ≤ a`, `Y ≥ 1`. -/
private theorem fx_T0_pow_le {Y δ C' a : ℝ} (hY : 1 ≤ Y) (hδ : 0 < δ) (hC' : 0 ≤ C')
    (hδa : δ ≤ a / (C' + 1)) : (Y ^ δ) ^ C' ≤ Y ^ a := by
  rw [← Real.rpow_mul (by linarith)]
  refine Real.rpow_le_rpow_of_exponent_le hY ?_
  rw [le_div_iff₀ (by linarith)] at hδa
  nlinarith

/-- Markov rows for (13.27): `C T₀^{C'}/Y` is at most `1/40` of both levels
`(Y^{−1/10}/3)⁴` and `(Y^{−1/10}/3)²`, when `δ(C' + 1) ≤ 3/10` and `3240C ≤ Y^{3/10}`. -/
private theorem fx_row27 {C C' δ Y : ℝ} (hC : 0 < C) (hC' : 0 ≤ C') (hδ : 0 < δ)
    (hδC : δ ≤ 3 / 10 / (C' + 1)) (hY : 1 ≤ Y) (hYC : 3240 * C ≤ Y ^ (3 / 10 : ℝ)) :
    C * (Y ^ δ) ^ C' / Y ≤ (Y ^ (-(1 / 10 : ℝ)) / 3) ^ 4 / 40 ∧
      C * (Y ^ δ) ^ C' / Y ≤ (Y ^ (-(1 / 10 : ℝ)) / 3) ^ 2 / 40 := by
  have hY0 : 0 < Y := by linarith
  have hT := fx_T0_pow_le hY hδ hC' hδC
  have hw0 : 0 < Y ^ (3 / 10 : ℝ) := Real.rpow_pos_of_pos hY0 _
  have hq0 : 0 ≤ Y ^ (-(1 / 10 : ℝ)) := (Real.rpow_pos_of_pos hY0 _).le
  have hq1 : Y ^ (-(1 / 10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY (by norm_num)
  have h4 : (Y ^ (-(1 / 10 : ℝ))) ^ 4 * Y = Y ^ (3 / 10 : ℝ) * Y ^ (3 / 10 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le, ← Real.rpow_add hY0]
    conv_lhs => rw [show Y ^ ((-(1 / 10 : ℝ)) * ((4 : ℕ) : ℝ)) * Y =
      Y ^ ((-(1 / 10 : ℝ)) * ((4 : ℕ) : ℝ)) * Y ^ (1 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hY0]
    norm_num
  have hA : C * (Y ^ δ) ^ C' / Y ≤ (Y ^ (-(1 / 10 : ℝ)) / 3) ^ 4 / 40 := by
    rw [div_le_iff₀ hY0]
    have e : (Y ^ (-(1 / 10 : ℝ)) / 3) ^ 4 / 40 * Y =
        Y ^ (3 / 10 : ℝ) * Y ^ (3 / 10 : ℝ) / 3240 := by
      rw [← h4]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hT hC.le
    nlinarith
  refine ⟨hA, hA.trans ?_⟩
  have h3 : 0 ≤ Y ^ (-(1 / 10 : ℝ)) / 3 := by positivity
  have h3' : Y ^ (-(1 / 10 : ℝ)) / 3 ≤ 1 := by linarith
  have : (Y ^ (-(1 / 10 : ℝ)) / 3) ^ 4 ≤ (Y ^ (-(1 / 10 : ℝ)) / 3) ^ 2 :=
    pow_le_pow_of_le_one h3 h3' (by norm_num)
  linarith

/-- Markov row for (13.28): `C(1 + T₀^{C'}Y^{−1/2}(1 + log T₀)²)` is at most `1/40` of the
level `(C₀/3)²`, `C₀ = (540C)^{1/2}`, when `δ ≤ 1`, `δ(C' + 1) ≤ 1/4` and `Y^{1/8} ≥ 578`. -/
private theorem fx_row28 {C C' δ Y : ℝ} (hC : 0 < C) (hC' : 0 ≤ C') (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hδC : δ ≤ 1 / 4 / (C' + 1)) (hY : 1 ≤ Y) (hY8 : 578 ≤ Y ^ (1 / 8 : ℝ)) :
    C * (1 + (Y ^ δ) ^ C' * Y ^ (-(1 / 2 : ℝ)) * (1 + Real.log (Y ^ δ)) ^ 2) ≤
      (Real.sqrt (540 * C) / 3) ^ 2 / 40 := by
  have hY0 : 0 < Y := by linarith
  have hT := fx_T0_pow_le hY hδ hC' hδC
  have hlog0 : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hlT : Real.log (Y ^ δ) = δ * Real.log Y := Real.log_rpow hY0 _
  have hlT0 : 0 ≤ Real.log (Y ^ δ) := by rw [hlT]; positivity
  have hlT1 : Real.log (Y ^ δ) ≤ Real.log Y := by rw [hlT]; nlinarith
  have hl16 : Real.log Y ≤ Y ^ (1 / 16 : ℝ) / (1 / 16) :=
    Real.log_le_rpow_div hY0.le (by norm_num)
  have hv1 : 1 ≤ Y ^ (1 / 16 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have hv2 : Y ^ (1 / 16 : ℝ) * Y ^ (1 / 16 : ℝ) = Y ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_add hY0]; norm_num
  have hb : (1 + Real.log (Y ^ δ)) ^ 2 ≤ 289 * Y ^ (1 / 8 : ℝ) := by
    have h1 : 1 + Real.log (Y ^ δ) ≤ 17 * Y ^ (1 / 16 : ℝ) := by
      have : Y ^ (1 / 16 : ℝ) / (1 / 16) = 16 * Y ^ (1 / 16 : ℝ) := by ring
      linarith
    have h2 : 0 ≤ 1 + Real.log (Y ^ δ) := by linarith
    rw [← hv2]
    nlinarith
  have hexp : Y ^ (1 / 4 : ℝ) * Y ^ (-(1 / 2 : ℝ)) * Y ^ (1 / 8 : ℝ) * Y ^ (1 / 8 : ℝ) = 1 := by
    rw [← Real.rpow_add hY0, ← Real.rpow_add hY0, ← Real.rpow_add hY0]
    norm_num
  have hp0 : 0 ≤ Y ^ (-(1 / 2 : ℝ)) := (Real.rpow_pos_of_pos hY0 _).le
  have hT0 : 0 ≤ (Y ^ δ) ^ C' := Real.rpow_nonneg (Real.rpow_nonneg hY0.le _) _
  have h8 : 0 < Y ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hY0 _
  have hmain : (Y ^ δ) ^ C' * Y ^ (-(1 / 2 : ℝ)) * (1 + Real.log (Y ^ δ)) ^ 2 ≤ 1 / 2 := by
    have s1 : (Y ^ δ) ^ C' * Y ^ (-(1 / 2 : ℝ)) * (1 + Real.log (Y ^ δ)) ^ 2 ≤
        Y ^ (1 / 4 : ℝ) * Y ^ (-(1 / 2 : ℝ)) * (289 * Y ^ (1 / 8 : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hT hp0
      exact mul_le_mul this hb (by positivity) (by positivity)
    have s2 : Y ^ (1 / 4 : ℝ) * Y ^ (-(1 / 2 : ℝ)) * (289 * Y ^ (1 / 8 : ℝ)) * Y ^ (1 / 8 : ℝ) =
        289 := by
      rw [show Y ^ (1 / 4 : ℝ) * Y ^ (-(1 / 2 : ℝ)) * (289 * Y ^ (1 / 8 : ℝ)) * Y ^ (1 / 8 : ℝ) =
        289 * (Y ^ (1 / 4 : ℝ) * Y ^ (-(1 / 2 : ℝ)) * Y ^ (1 / 8 : ℝ) * Y ^ (1 / 8 : ℝ)) by ring,
        hexp, mul_one]
    have s3 : Y ^ (1 / 4 : ℝ) * Y ^ (-(1 / 2 : ℝ)) * (289 * Y ^ (1 / 8 : ℝ)) ≤ 1 / 2 := by
      by_contra hc
      push Not at hc
      have := mul_lt_mul_of_pos_right hc h8
      nlinarith
    linarith
  have hs : (Real.sqrt (540 * C) / 3) ^ 2 / 40 = 3 / 2 * C := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [hs]
  nlinarith

/-- The step-ball row: `256|Λ|γ²δ_g/r⁴ ≤ 𝔪^{−D_*−2}` for `|Λ| = V = l²`, `γ = 1/𝔪`,
`δ_g ≤ V^{−A_g}`, `r = V^{−A_r}`, `A_g ≥ 4A_r + D_* + 11`, `V ≥ 𝔪 ≥ 12`. -/
private theorem fx_rowStep {𝔪 V DS Ag Ar S δg : ℝ} (h𝔪 : 12 ≤ 𝔪) (hV : 𝔪 ≤ V) (hDS : 0 < DS)
    (hAg : 4 * Ar + DS + 11 ≤ Ag) (hS : S ≤ (1 / 𝔪) ^ 2 * δg)
    (hδg : δg ≤ V ^ (-Ag)) :
    256 * V * S / (V ^ (-Ar)) ^ 4 ≤ 𝔪 ^ (-(DS + 2)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hV0 : 0 < V := by linarith
  have hV1 : 1 ≤ V := by linarith
  have hr4 : (V ^ (-Ar)) ^ 4 = V ^ (-(4 * Ar)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hV0.le]
    congr 1
    push_cast
    ring
  rw [hr4, div_le_iff₀ (Real.rpow_pos_of_pos hV0 _)]
  -- `V · V^{−A_g} ≤ V^{−D_*−10} · V^{−4A_r}`
  have e1 : V * V ^ (-Ag) ≤ V ^ (-DS) * V ^ (-(10 : ℝ)) * V ^ (-(4 * Ar)) := by
    have : V * V ^ (-Ag) = V ^ (1 - Ag) := by
      rw [Real.rpow_sub hV0, Real.rpow_one, Real.rpow_neg hV0.le]; field_simp
    rw [this, ← Real.rpow_add hV0, ← Real.rpow_add hV0]
    exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
  have e2 : V ^ (-DS) ≤ 𝔪 ^ (-DS) :=
    Real.rpow_le_rpow_of_nonpos h𝔪0 hV (by linarith)
  have e3 : 256 * V ^ (-(10 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg hV0.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have : (256 : ℝ) ≤ V ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num)
      (show (2 : ℝ) ≤ V by linarith) 10)
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact this
  have e4 : 𝔪 ^ (-(DS + 2)) = 𝔪 ^ (-DS) * (1 / 𝔪) ^ 2 := by
    rw [neg_add, Real.rpow_add h𝔪0, show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num,
      Real.rpow_intCast]
    simp [_root_.zpow_neg, one_div]
  have p0 : 0 ≤ V ^ (-(4 * Ar)) := (Real.rpow_pos_of_pos hV0 _).le
  have p1 : 0 ≤ V ^ (-(10 : ℝ)) := (Real.rpow_pos_of_pos hV0 _).le
  have p2 : 0 ≤ V ^ (-DS) := (Real.rpow_pos_of_pos hV0 _).le
  have p3 : 0 ≤ (1 / 𝔪) ^ 2 := by positivity
  rw [e4]
  calc 256 * V * S ≤ 256 * V * ((1 / 𝔪) ^ 2 * V ^ (-Ag)) := by
        have := mul_le_mul_of_nonneg_left hδg p3
        have := hS.trans this
        exact mul_le_mul_of_nonneg_left this (by positivity)
    _ = (1 / 𝔪) ^ 2 * 256 * (V * V ^ (-Ag)) := by ring
    _ ≤ (1 / 𝔪) ^ 2 * 256 * (V ^ (-DS) * V ^ (-(10 : ℝ)) * V ^ (-(4 * Ar))) :=
        mul_le_mul_of_nonneg_left e1 (by positivity)
    _ = (1 / 𝔪) ^ 2 * V ^ (-DS) * (256 * V ^ (-(10 : ℝ))) * V ^ (-(4 * Ar)) := by ring
    _ ≤ (1 / 𝔪) ^ 2 * 𝔪 ^ (-DS) * 1 * V ^ (-(4 * Ar)) := by
        gcongr
    _ = 𝔪 ^ (-DS) * (1 / 𝔪) ^ 2 * V ^ (-(4 * Ar)) := by ring

/-- The enlargement row: with `R₀² = 8C_Y(4C_L + D_* + 2)`, `log 𝔪 ≤ C_Y Y`, `Y ≥ 4` and
`u = R₀√Y − √(2 log 2)`, `L⁴e^{−u²/2} ≤ 𝔪^{−D_*−2}` for `L ≤ 𝔪^{C_L}`. -/
private theorem fx_rowEnl {CL DS CY Y 𝔪 L : ℝ} (hCL : 4 ≤ CL) (hDS : 0 < DS) (hCY : 1 ≤ CY)
    (h𝔪 : 1 < 𝔪) (hL0 : 0 ≤ L) (hL : L ≤ 𝔪 ^ CL) (hY : 4 ≤ Y) (hlog : Real.log 𝔪 ≤ CY * Y) :
    (L ^ 2) ^ 2 * Real.exp (-(Real.sqrt (8 * CY * (4 * CL + DS + 2)) * Real.sqrt Y -
      Real.sqrt (2 * Real.log 2)) ^ 2 / 2) ≤ 𝔪 ^ (-(DS + 2)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  set R₀ := Real.sqrt (8 * CY * (4 * CL + DS + 2)) with hR₀
  set u := R₀ * Real.sqrt Y - Real.sqrt (2 * Real.log 2) with hu
  have hR₀2 : 2 ≤ R₀ := by
    rw [hR₀, Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith
  have hR₀sq : R₀ ^ 2 = 8 * CY * (4 * CL + DS + 2) := Real.sq_sqrt (by positivity)
  have hs2 : Real.sqrt (2 * Real.log 2) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hsY : 2 ≤ Real.sqrt Y := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hsYsq : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt (by linarith)
  have hu2 : R₀ * Real.sqrt Y / 2 ≤ u := by
    rw [hu]
    nlinarith
  have hu0 : 0 ≤ R₀ * Real.sqrt Y / 2 := by positivity
  have husq : R₀ ^ 2 * Y / 4 ≤ u ^ 2 := by
    have := pow_le_pow_left₀ hu0 hu2 2
    rw [div_pow, mul_pow, hsYsq] at this
    linarith
  have hexp : Real.exp (-u ^ 2 / 2) ≤ 𝔪 ^ (-(4 * CL + DS + 2)) := by
    rw [Real.rpow_def_of_pos h𝔪0]
    refine Real.exp_le_exp.2 ?_
    rw [hR₀sq] at husq
    have hK : 0 ≤ 4 * CL + DS + 2 := by linarith
    have := mul_le_mul_of_nonneg_left hlog hK
    nlinarith
  have hL4 : (L ^ 2) ^ 2 ≤ 𝔪 ^ (4 * CL) := by
    have h1 : (L ^ 2) ^ 2 ≤ ((𝔪 ^ CL) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hL0 hL 2) 2
    have h2 : ((𝔪 ^ CL) ^ 2) ^ 2 = 𝔪 ^ (4 * CL) := by
      rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
      congr 1
      push_cast
      ring
    linarith
  calc (L ^ 2) ^ 2 * Real.exp (-u ^ 2 / 2) ≤ 𝔪 ^ (4 * CL) * 𝔪 ^ (-(4 * CL + DS + 2)) :=
        mul_le_mul hL4 hexp (Real.exp_pos _).le (Real.rpow_nonneg h𝔪0.le _)
    _ = 𝔪 ^ (-(DS + 2)) := by
        rw [← Real.rpow_add h𝔪0]
        congr 1
        ring

/-- In the window the free root has `Y > 0`, `η = Y/𝔪` and `log 𝔪 ≤ C_Y Y` with `C_Y ≥ 1`. -/
private theorem fx_Y_large (aE : ℝ) (haE : 0 < aE) : ∃ CY 𝔪₁ : ℝ, 1 ≤ CY ∧
    ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 → ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) →
    ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
    0 < m.im ∧ ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im = 1 / 𝔪 * m.im ∧
      Real.log 𝔪 ≤ CY * m.im := by
  obtain ⟨C, hC, hW⟩ := freeRoot_window aE haE
  obtain ⟨𝔪₀, h𝔪₀⟩ := hW 1 one_pos
  refine ⟨C + 1, max 𝔪₀ 1, by linarith, ?_⟩
  intro 𝔪 h𝔪 l _ hl E hE m hm
  have h𝔪1 : 1 ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hz, -, -, hlog⟩ := h𝔪₀ 𝔪 (le_trans (le_max_left _ _) h𝔪) l hl E hE m hm
  have hzim : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im = 1 / 𝔪 * m.im := by simp
  rw [hzim] at hz hlog
  have hY : 0 < m.im := pos_of_mul_pos_right hz (by positivity)
  refine ⟨hY, hzim, ?_⟩
  have hl1 : Real.log (1 / 𝔪 * m.im) = Real.log m.im - Real.log 𝔪 := by
    rw [Real.log_mul (by positivity) hY.ne', one_div, Real.log_inv]
    ring
  have habs : Real.log 𝔪 - Real.log m.im ≤ |Real.log (1 / 𝔪 * m.im)| := by
    rw [hl1, abs_sub_comm]
    exact le_abs_self _
  have hlY : Real.log m.im ≤ m.im - 1 := Real.log_le_sub_one_of_pos hY
  nlinarith

/-- `‖f‖_{p,μ} ≥ 0` for `η ≥ 0`. -/
private theorem fx_muNorm_nonneg {η : ℝ} (hη : 0 ≤ η) (p : ℝ) (f : Site l → ℂ) :
    0 ≤ muNorm l η p f := by
  unfold muNorm
  exact Real.rpow_nonneg (mul_nonneg hη (Finset.sum_nonneg fun x _ =>
    Real.rpow_nonneg (norm_nonneg _) _)) _

/-- The column tests (13.18) are monotone in the levels. -/
private theorem fx_colTests_mono {z : ℂ} {G : Matrix (Site l) (Site l) ℂ} {a b c a' b' c' : ℝ}
    (h : ColTests l z G a b c) (hz : 0 ≤ z.im) (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    ColTests l z G a' b' c' :=
  ⟨fun x => (h.1 x).trans ha, fun o x => (h.2.1 o x).trans hb, fun o x f =>
    (h.2.2 o x f).trans (mul_le_mul_of_nonneg_right hc (fx_muNorm_nonneg hz _ _))⟩

/-- `k_{T₀} ≤ n`. -/
private theorem fx_nodeT0_le {n : ℕ} (g : GridNodes n) (T₀ : ℝ) : nodeT0 g T₀ ≤ n := by
  classical
  unfold nodeT0
  refine Finset.sup_le fun k hk => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hk
  simp only [id]
  omega

/-- Node times are nonnegative. -/
private theorem fx_gridTime_nonneg {n : ℕ} (g : GridNodes n) (k : ℕ) : 0 ≤ gridTime g k := by
  unfold gridTime
  rw [← g.time_zero]
  exact g.strictMono.monotone (Fin.zero_le _)

/-- Node times are at most the last node time. -/
private theorem fx_gridTime_le {n : ℕ} (g : GridNodes n) (k : ℕ) :
    gridTime g k ≤ g.time (Fin.last n) := by
  unfold gridTime
  exact g.strictMono.monotone (Fin.le_last _)

/-- A maximum over reached nodes of a nonnegative quantity is nonnegative. -/
private theorem fx_sup_nonneg {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]
    (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (Lb Hb Ub r : ℝ)
    (τ : GridSpace (Site l) n Ωs → ℕ) (k₀ : ℕ) (Φ : GridSpace (Site l) n Ωs → ℕ → ℝ)
    (hΦ : ∀ ω k, 0 ≤ Φ ω k) (ω : GridSpace (Site l) n Ωs) :
    0 ≤ typSup E 𝔪 cg ρ m g Lb Hb Ub r τ k₀ Φ ω := by
  unfold typSup
  exact Real.iSup_nonneg fun k => by split_ifs <;> first | exact hΦ _ _ | exact le_rfl

/-- The value at a reached node `k ≤ k₀` is at most the maximum over reached nodes. -/
private theorem fx_le_sup {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]
    (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (Lb Hb Ub r : ℝ)
    (τ : GridSpace (Site l) n Ωs → ℕ) (k₀ : ℕ) (Φ : GridSpace (Site l) n Ωs → ℕ → ℝ)
    (ω : GridSpace (Site l) n Ωs) (k : ℕ) (hk : k ≤ k₀)
    (hr : typReach E 𝔪 cg ρ m g Lb Hb Ub r τ ω k) :
    Φ ω k ≤ typSup E 𝔪 cg ρ m g Lb Hb Ub r τ k₀ Φ ω := by
  classical
  unfold typSup
  refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (k₀ + 1)))
  simp [hr]

/-- The squared Hilbert–Schmidt norm is nonnegative. -/
private theorem fx_hs_nonneg {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]
    (E 𝔪 ρ : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) (k : ℕ)
    (o x : Site l) : 0 ≤ typHS E 𝔪 ρ m g ω k o x := by
  unfold typHS
  positivity

/-- `a^k < b^k` with `b ≥ 0` gives `a < b`. -/
private theorem fx_lt_of_pow_lt {a b : ℝ} {k : ℕ} (hb : 0 ≤ b) (h : a ^ k < b ^ k) : a < b :=
  lt_of_not_ge fun hba => absurd (pow_le_pow_left₀ hb hba k) (not_le.2 h)

/-- A mesh at most `V^{−A}` with `A ≥ A_r + 1` and `V ≥ 2` is at most half the radius
`V^{−A_r}`. -/
private theorem fx_mesh_half {δg V A Ar : ℝ} (hV : 2 ≤ V) (hA : Ar + 1 ≤ A)
    (h : δg ≤ V ^ (-A)) : δg ≤ V ^ (-Ar) / 2 := by
  have hV0 : 0 < V := by linarith
  have h1 : V ^ (-A) ≤ V ^ (-(Ar + 1)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h2 : V ^ (-(Ar + 1)) = V ^ (-Ar) * V⁻¹ := by
    rw [neg_add, Real.rpow_add hV0, Real.rpow_neg_one]
  have h3 : V⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hV
  have h4 : 0 ≤ V ^ (-Ar) := (Real.rpow_pos_of_pos hV0 _).le
  calc δg ≤ V ^ (-(Ar + 1)) := h.trans h1
    _ = V ^ (-Ar) * V⁻¹ := h2
    _ ≤ V ^ (-Ar) * (1 / 2) := mul_le_mul_of_nonneg_left h3 h4
    _ = V ^ (-Ar) / 2 := by ring

/-- Subadditivity over three sets. -/
private theorem fx_union3 {α : Type*} [MeasurableSpace α] (μ : Measure α) (A B C : Set α) :
    μ.real (A ∪ B ∪ C) ≤ μ.real A + μ.real B + μ.real C := by
  linarith [measureReal_union_le (μ := μ) (A ∪ B) C, measureReal_union_le (μ := μ) A B]

/-- Subadditivity over four sets. -/
private theorem fx_union4 {α : Type*} [MeasurableSpace α] (μ : Measure α) (A B C D : Set α) :
    μ.real (A ∪ B ∪ C ∪ D) ≤ μ.real A + μ.real B + μ.real C + μ.real D := by
  linarith [measureReal_union_le (μ := μ) (A ∪ B ∪ C) D, fx_union3 μ A B C]

/-- Subadditivity over seven sets. -/
private theorem fx_union7 {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A B C D E F G : Set α) :
    μ.real (A ∪ B ∪ C ∪ D ∪ E ∪ F ∪ G) ≤
      μ.real A + μ.real B + μ.real C + μ.real D + μ.real E + μ.real F + μ.real G := by
  linarith [measureReal_union_le (μ := μ) (A ∪ B ∪ C ∪ D ∪ E ∪ F) G,
    measureReal_union_le (μ := μ) (A ∪ B ∪ C ∪ D ∪ E) F,
    measureReal_union_le (μ := μ) (A ∪ B ∪ C ∪ D) E, fx_union4 μ A B C D]

/-- `μ(A) ≤ μ(A \ B) + μ(B)` for a finite measure, with no measurability. -/
private theorem fx_diff_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (A B : Set α) : μ.real A ≤ μ.real (A \ B) + μ.real B := by
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω h
  by_cases hb : ω ∈ B
  · exact Or.inr hb
  · exact Or.inl ⟨h, hb⟩


/-- Markov's inequality at a level `t > 0` with expectation at most `t/40`. -/
private theorem fx_markov {t p I c : ℝ} (ht : 0 < t) (h1 : t * p ≤ I) (h2 : I ≤ c)
    (h3 : c ≤ t / 40) : p ≤ 1 / 40 := by
  refine le_of_mul_le_mul_left ?_ ht
  linarith

/-- `𝔪^{−D_*−2} ≤ 1/144` and `6𝔪^{−D_*−2} ≤ 𝔪^{−D_*}` for `𝔪 ≥ 12`, `D_* > 0`. -/
private theorem fx_small {𝔪 DS : ℝ} (h𝔪 : 12 ≤ 𝔪) (hDS : 0 < DS) :
    0 ≤ 𝔪 ^ (-(DS + 2)) ∧ 𝔪 ^ (-(DS + 2)) ≤ 1 / 144 ∧ 6 * 𝔪 ^ (-(DS + 2)) ≤ 𝔪 ^ (-DS) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hx2 : 𝔪 ^ (-(DS + 2)) = 𝔪 ^ (-DS) * (𝔪 ^ 2)⁻¹ := by
    rw [neg_add, Real.rpow_add h𝔪0, show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num,
      Real.rpow_intCast, _root_.zpow_neg]
    norm_cast
  have hm2 : (𝔪 ^ 2)⁻¹ ≤ 1 / 144 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hxD : 0 ≤ 𝔪 ^ (-DS) := Real.rpow_nonneg h𝔪0.le _
  have hxD1 : 𝔪 ^ (-DS) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hm0 : 0 ≤ (𝔪 ^ 2)⁻¹ := by positivity
  refine ⟨Real.rpow_nonneg h𝔪0.le _, ?_, ?_⟩
  · rw [hx2]
    have := mul_le_mul hxD1 hm2 hm0 zero_le_one
    linarith
  · rw [hx2]
    have := mul_le_mul_of_nonneg_left hm2 hxD
    nlinarith

/-- The torus of side `l` has `l²` sites. -/
private theorem fx_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Site, ZMod.card]
  ring

omit [NeZero l] in
/-- `V = l² ≥ 𝔪` when `l ≥ 𝔪⁴` and `𝔪 ≥ 1`. -/
private theorem fx_V {𝔪 : ℝ} (h𝔪 : 1 ≤ 𝔪) (hl : 𝔪 ^ 4 ≤ (l : ℝ)) : 𝔪 ≤ (l : ℝ) ^ 2 := by
  have h1 : 𝔪 ≤ 𝔪 ^ 4 := by
    have : 1 ≤ 𝔪 ^ 3 := one_le_pow₀ h𝔪
    nlinarith
  have hl1 : 1 ≤ (l : ℝ) := by nlinarith
  have h2 : (l : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
  linarith

/-- The measure arithmetic of the bootstrap after (13.32), for a stopping index `τ` and nodes
up to `K`: if off the bad events of probability at most `1/4` the paths with `k₀ ≤ τ` lie in
the typical sets, the enlargements of sets of probability at least `1/2` have probability at
most `e` with `|ι|²e ≤ x`, a contact up to `k₀` before `K` lies in the improvement event, the
step event (each of probability at most `x ≤ 1/144`) or an enlargement, and the target event lies
in `{τ < K}` or those events at `K`, then the target has probability at most `6x`. -/
private theorem fx_closing {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (τ : Ω → ℕ) (K : ℕ) (x y e : ℝ) (hx : x ≤ 1 / 144)
    (hxy : 6 * x ≤ y) (Bimp Bstep : Set Ω) (himp : μ.real Bimp ≤ x) (hstep : μ.real Bstep ≤ x)
    (Ap Bad Benl : ℕ → ι → ι → Set Ω)
    (hBad : ∀ k₀, k₀ ≤ K → ∀ o a, μ.real (Bad k₀ o a) ≤ 1 / 4)
    (hincA : ∀ k₀ o a, {ω | k₀ ≤ τ ω} \ Bad k₀ o a ⊆ Ap k₀ o a)
    (henl : ∀ k₀ o a, 1 / 2 ≤ μ.real (Ap k₀ o a) → μ.real (Benl k₀ o a) ≤ e)
    (he : (Fintype.card ι : ℝ) ^ 2 * e ≤ x)
    (hincB : ∀ k₀, k₀ ≤ K → {ω | τ ω ≤ k₀ ∧ τ ω < K} ⊆ Bimp ∪ Bstep ∪ ⋃ o, ⋃ a, Benl k₀ o a)
    (S : Set Ω) (hincC : S ⊆ {ω | τ ω < K} ∪ Bimp ∪ Bstep ∪ ⋃ o, ⋃ a, Benl K o a) :
    μ.real S ≤ y := by
  have hx0 : 0 ≤ x := himp.trans' measureReal_nonneg
  -- (A)
  have hA : ∀ k₀, k₀ ≤ K → μ.real {ω | τ ω < k₀} ≤ 1 / 4 → ∀ o a, 1 / 2 ≤ μ.real (Ap k₀ o a) := by
    intro k₀ hk hP o a
    have hU : 1 ≤ μ.real {ω | k₀ ≤ τ ω} + μ.real {ω | τ ω < k₀} := by
      rw [← probReal_univ (μ := μ)]
      refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
      intro ω _
      by_cases h : k₀ ≤ τ ω
      · exact Or.inl h
      · exact Or.inr (not_le.1 h)
    have hD := fx_diff_le μ {ω | k₀ ≤ τ ω} (Bad k₀ o a)
    have hT := measureReal_mono (μ := μ) (hincA k₀ o a)
    linarith [hBad k₀ hk o a]
  -- the enlargements over the pairs
  have hE : ∀ k₀, (∀ o a, μ.real (Benl k₀ o a) ≤ e) → μ.real (⋃ o, ⋃ a, Benl k₀ o a) ≤ x := by
    intro k₀ h
    calc μ.real (⋃ o, ⋃ a, Benl k₀ o a) ≤ ∑ o, μ.real (⋃ a, Benl k₀ o a) :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ o : ι, ∑ a : ι, μ.real (Benl k₀ o a) :=
          Finset.sum_le_sum fun o _ => measureReal_iUnion_fintype_le _
      _ ≤ ∑ o : ι, ∑ a : ι, e := Finset.sum_le_sum fun o _ => Finset.sum_le_sum fun a _ => h o a
      _ = (Fintype.card ι : ℝ) ^ 2 * e := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ x := he
  -- (B) and the bootstrap over nodes
  have hI : ∀ k₀, k₀ ≤ K → μ.real {ω | τ ω < k₀} ≤ 1 / 4 →
      μ.real {ω | τ ω ≤ k₀ ∧ τ ω < K} ≤ min (1 / 4) (3 * x) := by
    intro k₀ hk hP
    have h1 := hE k₀ fun o a => henl k₀ o a (hA k₀ hk hP o a)
    have h2 := (measureReal_mono (μ := μ) (hincB k₀ hk)).trans
      (fx_union3 μ Bimp Bstep (⋃ o, ⋃ a, Benl k₀ o a))
    exact le_min (by linarith) (by linarith)
  have hK := fixed_induction μ τ K (min (1 / 4) (3 * x)) (min_le_left _ _) hI
  -- (C)
  have h1 := hE K fun o a => henl K o a (hA K le_rfl (hK.trans (min_le_left _ _)) o a)
  have h2 := (measureReal_mono (μ := μ) hincC).trans
    (fx_union4 μ {ω | τ ω < K} Bimp Bstep (⋃ o, ⋃ a, Benl K o a))
  have h3 := hK.trans (min_le_right _ _)
  linarith

set_option maxHeartbeats 1000000 in -- the whole bootstrap of §13.7 in one proof
/-- (13.33) in the low ratio: in the window, for grids of length at most
`C_T log 𝔪` with mesh at most `V^{−A_g}`, there are `C_*` and `δ₀` such that for every
`δ ≤ δ₀`, `T₀ = Y^δ`, outside probability `𝔪^{−D_*}` every node `k ≤ k_{T₀}` is good and has
`L', H', U' ≤ C_*` for `G̃`. -/
theorem cl_fixed (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∀ CL DS CT aρ : ℝ, 4 ≤ CL → 0 < DS → 0 < CT → CT ≤ 7 → 19 ≤ aρ →
    ∃ Cs δ₀ Ag : ℝ, 0 < Cs ∧ 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let T₀ := m.im ^ δ
    (gridMeasure P).real {ω : GridSpace (Site l) n Ωs | ¬ ∀ k ≤ nodeT0 g T₀,
      comparisonStep_good E 𝔪 cg ρ m g ω k ∧
        ColTests l z (typData E 𝔪 ρ m g ω k).G Cs Cs Cs} ≤ 𝔪 ^ (-DS) := by
  intro CL DS CT aρ hCL hDS hCT hCT7 haρ
  -- the results of §13.6 and of the fixed bounds for one pair, and the window
  obtain ⟨δA, AgA, hδA, hA⟩ :=
    typ_improve aE cg Cg haE hcg hCg CL (DS + 2) CT aρ hCL (by linarith) hCT hCT7 haρ
  obtain ⟨C₂₇, C'₂₇, δ₂₇, Ar₂₇, Ag₂₇, hC₂₇, hC'₂₇, hδ₂₇, hAr₂₇, h27'⟩ :=
    typ_mixture aE cg Cg haE hcg hCg CL CT aρ hCL hCT hCT7 haρ
  obtain ⟨C₂₈, C'₂₈, δ₂₈, Ar₂₈, Ag₂₈, hC₂₈, hC'₂₈, hδ₂₈, hAr₂₈, h28'⟩ :=
    typ_pair aE cg Cg haE hcg hCg CL CT aρ hCL hCT hCT7 haρ
  obtain ⟨𝔪s, hs⟩ := typStop_isStopIdx aE cg Cg CL CT aρ haE hcg hCL hCT7 haρ
  obtain ⟨CY, 𝔪Y, hCY, hYl⟩ := fx_Y_large aE haE
  obtain ⟨CU, 𝔪U, hCU, hU⟩ := fixed_node0 aE haE
  obtain ⟨Aov, 𝔪ov, hAov, hov⟩ := fixed_overshoot aE haE CT aρ hCT7 haρ
  -- `R₀² = 8C_Y(4C_L + D_* + 2)`, `C₀² = 540C₂₈`
  obtain ⟨R₀, hR₀def⟩ : ∃ R₀ : ℝ, R₀ = Real.sqrt (8 * CY * (4 * CL + DS + 2)) := ⟨_, rfl⟩
  have hR₀2 : 2 ≤ R₀ := by
    rw [hR₀def, Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith
  have hR₀ : 0 < R₀ := by linarith
  obtain ⟨C₀, hC₀def⟩ : ∃ C₀ : ℝ, C₀ = Real.sqrt (540 * C₂₈) := ⟨_, rfl⟩
  have hC₀ : 0 < C₀ := by rw [hC₀def]; exact Real.sqrt_pos.2 (by positivity)
  obtain ⟨C₁, δ₁, hC₁, hδ₁, hK⟩ := cl_pairShift aE cg Cg haE hcg hCg CL hCL R₀ C₀ hR₀ hC₀
  obtain ⟨Cs, hCsdef⟩ : ∃ Cs : ℝ, Cs = max C₁ CU := ⟨_, rfl⟩
  have hC₁s : C₁ ≤ Cs := hCsdef ▸ le_max_left _ _
  have hCUs : CU ≤ Cs := hCsdef ▸ le_max_right _ _
  have hCs : 0 < Cs := lt_of_lt_of_le hC₁ hC₁s
  obtain ⟨Ar, hArdef⟩ : ∃ Ar : ℝ, Ar = max (max Ar₂₇ Ar₂₈) Aov := ⟨_, rfl⟩
  have hAr27 : Ar₂₇ ≤ Ar := hArdef ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hAr28 : Ar₂₈ ≤ Ar := hArdef ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hArov : Aov ≤ Ar := hArdef ▸ le_max_right _ _
  obtain ⟨Ag, hAgdef⟩ : ∃ Ag : ℝ, Ag = max (max AgA (max Ag₂₇ Ag₂₈)) (4 * Ar + DS + 11) :=
    ⟨_, rfl⟩
  have hAgA : AgA ≤ Ag := hAgdef ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hAg27 : Ag₂₇ ≤ Ag :=
    hAgdef ▸ ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hAg28 : Ag₂₈ ≤ Ag :=
    hAgdef ▸ ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hAgr : 4 * Ar + DS + 11 ≤ Ag := hAgdef ▸ le_max_right _ _
  -- `δ₀` after the exponents of (13.27), (13.28): `δC'₂₇ ≤ .3`, `δC'₂₈ ≤ 1/4`
  obtain ⟨δ₀, hδ₀def⟩ : ∃ δ₀ : ℝ, δ₀ = min (min δA (min δ₂₇ δ₂₈))
      (min (min (3 / 10 / (C'₂₇ + 1)) (1 / 4 / (C'₂₈ + 1))) (min δ₁ 1)) := ⟨_, rfl⟩
  have hδ₀ : 0 < δ₀ := by
    rw [hδ₀def]
    exact lt_min (lt_min hδA (lt_min hδ₂₇ hδ₂₈)) (lt_min (lt_min (div_pos (by norm_num)
      (by linarith)) (div_pos (by norm_num) (by linarith))) (lt_min hδ₁ one_pos))
  refine ⟨Cs, δ₀, Ag, hCs, hδ₀, ?_⟩
  intro δ hδ hδδ₀
  rw [hδ₀def] at hδδ₀
  have hδA' : δ ≤ δA := hδδ₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ27 : δ ≤ δ₂₇ :=
    hδδ₀.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ28 : δ ≤ δ₂₈ :=
    hδδ₀.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδ1 : δ ≤ δ₁ :=
    hδδ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδc27 : δ ≤ 3 / 10 / (C'₂₇ + 1) :=
    hδδ₀.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hδc28 : δ ≤ 1 / 4 / (C'₂₈ + 1) :=
    hδδ₀.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hδle1 : δ ≤ 1 :=
    hδδ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨𝔪A, hA'⟩ := hA δ hδ hδA'
  obtain ⟨𝔪₂₇, h27''⟩ := h27' δ hδ hδ27
  obtain ⟨𝔪₂₈, h28''⟩ := h28' δ hδ hδ28
  obtain ⟨𝔪K, hK'⟩ := hK δ hδ hδ1
  -- the level `B ≤ Y` behind the arithmetic rows
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = max (max 4 ((2 * Cs + 1) ^ δ⁻¹))
      (max ((3240 * C₂₇) ^ (3 / 10 : ℝ)⁻¹) ((578 : ℝ) ^ (1 / 8 : ℝ)⁻¹)) := ⟨_, rfl⟩
  have hB4 : 4 ≤ B := hBdef ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hB1 : 1 ≤ B := by linarith
  have hBC : (2 * Cs + 1) ^ δ⁻¹ ≤ B :=
    hBdef ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hB27 : (3240 * C₂₇) ^ (3 / 10 : ℝ)⁻¹ ≤ B :=
    hBdef ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hB28 : (578 : ℝ) ^ (1 / 8 : ℝ)⁻¹ ≤ B :=
    hBdef ▸ (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨max (max (max 𝔪A 𝔪₂₇) (max 𝔪₂₈ 𝔪K))
    (max (max 𝔪s 𝔪Y) (max 𝔪U (max 𝔪ov (max 12 (Real.exp (CY * B)))))), ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap z hlow n Ωs _ P _ g hT hmesh ρ T₀
  have h𝔪A : 𝔪A ≤ 𝔪 := le_trans (by simp) h𝔪
  have h𝔪27 : 𝔪₂₇ ≤ 𝔪 := le_trans (by simp) h𝔪
  have h𝔪28 : 𝔪₂₈ ≤ 𝔪 := le_trans (by simp) h𝔪
  have h𝔪K : 𝔪K ≤ 𝔪 := le_trans (by simp) h𝔪
  have h𝔪s : 𝔪s ≤ 𝔪 := le_trans (by simp) h𝔪
  have h𝔪Y : 𝔪Y ≤ 𝔪 := le_trans (by simp) h𝔪
  have h𝔪U : 𝔪U ≤ 𝔪 := le_trans (by simp) h𝔪
  have h𝔪ov : 𝔪ov ≤ 𝔪 := le_trans (by simp) h𝔪
  have h𝔪12 : (12 : ℝ) ≤ 𝔪 := le_trans (by simp) h𝔪
  have h𝔪B : Real.exp (CY * B) ≤ 𝔪 :=
    le_trans (by simp) h𝔪
  -- window facts: `Y ≥ B ≥ 1`, `T₀ ≥ 2C_* + 1`, `V ≥ 2`
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  obtain ⟨hY, hzim, hlogY⟩ := hYl 𝔪 h𝔪Y l hl E hE m hm
  have hzim' : z.im = 1 / 𝔪 * m.im := hzim
  have hzpos : 0 < z.im := by rw [hzim']; positivity
  have hBY : B ≤ m.im := by
    have h1 : CY * B ≤ Real.log 𝔪 := (Real.le_log_iff_exp_le h𝔪0).2 h𝔪B
    exact le_of_mul_le_mul_left (h1.trans hlogY) (by linarith)
  have hY1 : 1 ≤ m.im := hB1.trans hBY
  have hT1 : 1 ≤ T₀ := Real.one_le_rpow hY1 hδ.le
  have hT0 : 0 ≤ T₀ := by linarith
  have hCsT : 2 * Cs + 1 ≤ T₀ := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) (hBC.trans hBY) hδ.le
    rwa [Real.rpow_inv_rpow (by linarith) hδ.ne'] at h1
  have hC₁T : C₁ ≤ T₀ := by linarith
  have hCUT : CU ≤ T₀ := by linarith
  have hl16 : (16 : ℝ) ≤ l :=
    le_trans (le_trans (by norm_num)
      (pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ 𝔪) 4)) hl
  have hV2 : (2 : ℝ) ≤ (l : ℝ) ^ 2 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hl16 2)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by linarith
  have hV4 : ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) ≤ T₀ :=
    (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)).trans hT1
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg (by positivity) _
  have hmono : ∀ A : ℝ, A ≤ Ag → g.MeshCond ((l : ℝ) ^ 2) A := fun A hA =>
    le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg hA))
  -- the common stop `τ₁` of (13.24) at `T₀`
  obtain ⟨τ₁, hτ₁def⟩ : ∃ τ₁ : GridSpace (Site l) n Ωs → ℕ,
      τ₁ = earlyStop (Ωs := Ωs) E 𝔪 cg ρ m g T₀ := ⟨_, rfl⟩
  have hstop : IsStopIdx 0 τ₁ := by
    rw [hτ₁def]
    exact (hs 𝔪 h𝔪s l hl hlC E hE m hm hgap n Ωs g hT T₀ T₀ T₀ T₀ (m.im ^ (0.7 : ℝ))
      (m.im ^ (-0.44 : ℝ)) (m.im ^ (-0.4 : ℝ)) (m.im ^ (-1.3 : ℝ))).2
  have hshift : ∀ a ω, τ₁ (siteShift a ω) = τ₁ ω := fun a ω => by
    rw [hτ₁def]
    exact typStop_shift E 𝔪 cg ρ m g T₀ T₀ T₀ T₀ (m.im ^ (0.7 : ℝ)) (m.im ^ (-0.44 : ℝ))
      (m.im ^ (-0.4 : ℝ)) (m.im ^ (-1.3 : ℝ)) a ω
  have hpre : ∀ ω, τ₁ ω ≤ nodeT0 g T₀ ∧ ∀ j < τ₁ ω, typTests E 𝔪 cg ρ m g T₀ T₀ T₀
      (m.im ^ (0.7 : ℝ)) (m.im ^ (-0.44 : ℝ)) ω j := fun ω => by
    rw [hτ₁def]
    exact ⟨(typStop_prefix E 𝔪 cg ρ m g T₀ T₀ T₀ T₀ (m.im ^ (0.7 : ℝ)) (m.im ^ (-0.44 : ℝ))
      (m.im ^ (-0.4 : ℝ)) (m.im ^ (-1.3 : ℝ)) ω).1, (typStop_prefix E 𝔪 cg ρ m g T₀ T₀ T₀ T₀
      (m.im ^ (0.7 : ℝ)) (m.im ^ (-0.44 : ℝ)) (m.im ^ (-0.4 : ℝ)) (m.im ^ (-1.3 : ℝ)) ω).2.1⟩
  have hcases : ∀ ω, τ₁ ω < nodeT0 g T₀ →
      ¬ typTests E 𝔪 cg ρ m g T₀ T₀ T₀ (m.im ^ (0.7 : ℝ)) (m.im ^ (-0.44 : ℝ)) ω (τ₁ ω) ∨
        ¬ ((comparisonInts E (1 / 𝔪) ρ m g ω (τ₁ ω + 1)).1 ≤ m.im ^ (-0.4 : ℝ) ∧
          (comparisonInts E (1 / 𝔪) ρ m g ω (τ₁ ω + 1)).2 ≤ m.im ^ (-1.3 : ℝ)) := fun ω => by
    rw [hτ₁def]
    exact typStop_cases E 𝔪 cg ρ m g T₀ T₀ T₀ T₀ (m.im ^ (0.7 : ℝ)) (m.im ^ (-0.44 : ℝ))
      (m.im ^ (-0.4 : ℝ)) (m.im ^ (-1.3 : ℝ)) (Real.rpow_nonneg hY.le _)
      (Real.rpow_nonneg hY.le _) ω
  have hτn : ∀ ω, τ₁ ω ≤ n := fun ω => (hpre ω).1.trans (fx_nodeT0_le g T₀)
  -- the bad events: non-column tests, a large step, far from the typical set of a pair
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = ((l : ℝ) ^ 2) ^ (-Ar) := ⟨_, rfl⟩
  obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = R₀ * Real.sqrt m.im - Real.sqrt (2 * Real.log 2) :=
    ⟨_, rfl⟩
  have hcu : Real.sqrt (2 * Real.log 2) + u = R₀ * Real.sqrt m.im := by rw [hudef]; ring
  have hu : 0 ≤ u := by
    have h1 : Real.sqrt (2 * Real.log 2) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h2 : 1 ≤ Real.sqrt m.im := by rw [Real.le_sqrt (by norm_num) hY.le]; linarith
    rw [hudef]
    nlinarith
  obtain ⟨Bimp, hBimp⟩ : ∃ S : Set (GridSpace (Site l) n Ωs),
      S = {ω | ∃ k ≤ min (min n (τ₁ ω)) n, ¬ typImproved E 𝔪 cg ρ m g ω k} := ⟨_, rfl⟩
  obtain ⟨Bstep, hBstep⟩ : ∃ S : Set (GridSpace (Site l) n Ωs),
      S = {ω | ∃ j < n, r ≤ ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ +
        (gridTime g (j + 1) - gridTime g j)} := ⟨_, rfl⟩
  obtain ⟨Aset, hAset⟩ : ∃ A : ℕ → Site l → Site l → Set (Fin n → Site l → ℝ),
      A = fun k₀ o x => {ξ | ∃ y : GridSpace (Site l) n Ωs, y.2.1 = ξ ∧
        FixedTyp E 𝔪 cg ρ m g T₀ r C₀ k₀ o x y} := ⟨_, rfl⟩
  obtain ⟨Benl, hBenl⟩ : ∃ S : ℕ → Site l → Site l → Set (GridSpace (Site l) n Ωs),
      S = fun k₀ o x => {ω | ∀ ξ ∈ Aset k₀ o x, Real.sqrt (2 * Real.log 2) + u <
        Real.sqrt (∑ j, ∑ i, (ω.2.1 j i - ξ j i) ^ 2)} := ⟨_, rfl⟩
  have hIof : ∀ ω, ω ∉ Bimp → ∀ k ≤ τ₁ ω, typImproved E 𝔪 cg ρ m g ω k := by
    intro ω hω k hk
    by_contra hc
    rw [hBimp] at hω
    exact hω ⟨k, le_min (le_min (hk.trans (hτn ω)) hk) (hk.trans (hτn ω)), hc⟩
  have hSof : ∀ ω, ω ∉ Bstep → ∀ j < τ₁ ω, ‖gridX g (1 / 𝔪) (j + 1) ω -
      gridX g (1 / 𝔪) j ω‖ + (gridTime g (j + 1) - gridTime g j) < r := by
    intro ω hω j hj
    rw [hBstep] at hω
    exact lt_of_not_ge fun hc => hω ⟨j, lt_of_lt_of_le hj (hτn ω), hc⟩
  have hfar : ∀ ω k₀ o x, ω ∉ Benl k₀ o x → ∃ y : GridSpace (Site l) n Ωs,
      FixedTyp E 𝔪 cg ρ m g T₀ r C₀ k₀ o x y ∧
        Real.sqrt (∑ j, ∑ i, (ω.2.1 j i - y.2.1 j i) ^ 2) ≤ R₀ * Real.sqrt m.im := by
    intro ω k₀ o x hω
    rw [hBenl] at hω
    simp only [Set.mem_ofPred_eq, not_forall, not_lt] at hω
    obtain ⟨ξ, hξ, hd⟩ := hω
    rw [hAset] at hξ
    obtain ⟨y, hyξ, hy⟩ := hξ
    refine ⟨y, hy, ?_⟩
    rw [hyξ, ← hcu]
    exact hd
  -- the fixed bounds for one pair at the nodes: the column tests at level `C₁` at node `j + 1`
  have hKw := hK' 𝔪 h𝔪K l hl hlC E hE m hm hgap hlow
  have hovT : ∀ (w : GridSpace (Site l) n Ωs) (j : ℕ), gridTime g (j + 1) ≤ CT * Real.log 𝔪 →
      typNode E 𝔪 cg ρ m g T₀ T₀ T₀ w j → comparisonStep_good E 𝔪 cg ρ m g w (j + 1) →
      ‖gridX g (1 / 𝔪) (j + 1) w - gridX g (1 / 𝔪) j w‖ + (gridTime g (j + 1) - gridTime g j) <
        r →
      ColTests l z (typData E 𝔪 ρ m g w (j + 1)).G (T₀ + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)))
        (T₀ + ((l : ℝ) ^ 2) ^ (-(4 : ℝ))) (T₀ + ((l : ℝ) ^ 2) ^ (-(4 : ℝ))) :=
    fun w j hs hn hg hst => hov 𝔪 h𝔪ov l hl E hE m hm n Ωs g w cg T₀ Ar j hArov hs hn hg
      (hrdef ▸ hst)
  have hPN : ∀ (w : GridSpace (Site l) n Ωs) (j : ℕ), j < τ₁ w →
      ‖gridX g (1 / 𝔪) (j + 1) w - gridX g (1 / 𝔪) j w‖ + (gridTime g (j + 1) - gridTime g j) <
        r →
      typImproved E 𝔪 cg ρ m g w (j + 1) →
      PairNode E 𝔪 cg m (gridX g (1 / 𝔪) (j + 1) w) (gridTime g (j + 1))
        ((rootPath E (1 / 𝔪) ρ m g w (j + 1)).getD 0) (2 * T₀) := by
    intro w j hj hst himp
    have hnode := ((hpre w).2 j hj).1
    have hsC : gridTime g (j + 1) ≤ CT * Real.log 𝔪 := (fx_gridTime_le g _).trans hT
    have hc := hovT w j hsC hnode himp.1 hst
    refine ⟨himp.1.2, himp.2.1.trans (half_le_self (Real.rpow_nonneg hY.le _)), ?_⟩
    exact fx_colTests_mono hc hzpos.le (by linarith) (by linarith) (by linarith)
  have hcol : ∀ (w : GridSpace (Site l) n Ωs) (k₀ j : ℕ), j + 1 ≤ τ₁ w → j + 1 ≤ k₀ →
      ‖gridX g (1 / 𝔪) (j + 1) w - gridX g (1 / 𝔪) j w‖ + (gridTime g (j + 1) - gridTime g j) <
        r →
      typImproved E 𝔪 cg ρ m g w (j + 1) →
      (∀ o x : Site l, ∃ y : GridSpace (Site l) n Ωs, FixedTyp E 𝔪 cg ρ m g T₀ r C₀ k₀ o x y ∧
        Real.sqrt (∑ i, ∑ a, (w.2.1 i a - y.2.1 i a) ^ 2) ≤ R₀ * Real.sqrt m.im) →
      ColTests l z (typData E 𝔪 ρ m g w (j + 1)).G C₁ C₁ C₁ := by
    intro w k₀ j hjw hjk hst himp hYw
    have hjK : j + 1 ≤ nodeT0 g T₀ := hjw.trans (hpre w).1
    have hsT : gridTime g (j + 1) ≤ Real.log T₀ := typicalImproveSteps_nodeT0 g hT1 hjK
    have hs0 := fx_gridTime_nonneg g (j + 1)
    have hPNw := hPN w j (by omega) hst himp
    have hpair : ∀ o x : Site l,
        muNorm l z.im 4 (wCol l z (typData E 𝔪 ρ m g w (j + 1)).G x) ≤ C₁ ∧
        muNorm l z.im 2 (fun i => (colProfile l z o i : ℂ) *
          wCol l z (typData E 𝔪 ρ m g w (j + 1)).G x i) ≤ C₁ ∧
        MuBounded l z.im 2 2 C₁ (weightedKernel l (colProfile l z o) (colProfile l z x)
          (typData E 𝔪 ρ m g w (j + 1)).G) := by
      intro o x
      obtain ⟨y, hy, hd⟩ := hYw o x
      have hy1 : k₀ ≤ τ₁ y := by rw [hτ₁def]; exact hy.1
      have hPNy := hPN y j (by omega) (hy.2.1 j (by omega)) (hy.2.2.1 (j + 1) hjk)
      have hnorm : muNorm l z.im 2 (fun i => (((gridX g (1 / 𝔪) (j + 1) w i -
          gridX g (1 / 𝔪) (j + 1) y i) / z.im : ℝ) : ℂ)) ≤ R₀ := by
        rw [hzim']
        exact grid_shiftNorm g hγ hY w y hd (j + 1)
      exact hKw (gridX g (1 / 𝔪) (j + 1) w) (gridX g (1 / 𝔪) (j + 1) y) (gridTime g (j + 1))
        (2 * T₀) ((rootPath E (1 / 𝔪) ρ m g w (j + 1)).getD 0)
        ((rootPath E (1 / 𝔪) ρ m g y (j + 1)).getD 0) o x hs0 hsT (by linarith) le_rfl hPNw hPNy
        hnorm (hy.2.2.2 (j + 1) hjk)
    exact ⟨fun x => (hpair x x).1, fun o x => (hpair o x).2.1, fun o x => (hpair o x).2.2⟩
  have hU0 : ∀ w : GridSpace (Site l) n Ωs, (rootPath E (1 / 𝔪) ρ m g w 0).isSome →
      ColTests l z (typData E 𝔪 ρ m g w 0).G 0 0 CU := fun w hw =>
    hU 𝔪 h𝔪U l hl E hE m hm ρ hρ0 g w hw
  -- pointwise: before `k_{T₀}` the stop is reached only on a bad event
  have hptw : ∀ (k₀ : ℕ) (ω : GridSpace (Site l) n Ωs), τ₁ ω ≤ k₀ → τ₁ ω < nodeT0 g T₀ →
      ω ∉ Bimp → ω ∉ Bstep → (∀ o x, ω ∉ Benl k₀ o x) → False := by
    intro k₀ ω hle hlt himp hst henl
    have hIk := hIof ω himp (τ₁ ω) le_rfl
    have hfail : ¬ ColTests l z (typData E 𝔪 ρ m g ω (τ₁ ω)).G T₀ T₀ T₀ := by
      intro hct
      rcases hcases ω hlt with h | h
      · exact h ⟨⟨hIk.1, hct⟩, hIk.2.1.trans (half_le_self (Real.rpow_nonneg hY.le _)),
          fun i => (hIk.2.2.1 i).trans (half_le_self (Real.rpow_nonneg hY.le _))⟩
      · exact h ⟨hIk.2.2.2.1.trans (half_le_self (Real.rpow_nonneg hY.le _)),
          hIk.2.2.2.2.trans (half_le_self (Real.rpow_nonneg hY.le _))⟩
    rcases Nat.eq_zero_or_pos (τ₁ ω) with h0 | hpos
    · apply hfail
      rw [h0]
      exact fx_colTests_mono (hU0 ω (hIof ω himp 0 (Nat.zero_le _)).1.1) hzpos.le hT0 hT0
        hCUT
    · obtain ⟨j, hj⟩ : ∃ j, τ₁ ω = j + 1 := ⟨τ₁ ω - 1, by omega⟩
      apply hfail
      rw [hj]
      exact fx_colTests_mono (hcol ω k₀ j hj.ge (by omega) (hSof ω hst j (by omega))
        (hIof ω himp (j + 1) hj.ge) fun o x => hfar ω k₀ o x (henl o x)) hzpos.le hC₁T hC₁T hC₁T
  -- pointwise: at `τ₁ = k_{T₀}` off the bad events every node `k ≤ k_{T₀}` has the conclusion
  have hfin : ∀ ω : GridSpace (Site l) n Ωs, ¬ τ₁ ω < nodeT0 g T₀ → ω ∉ Bimp → ω ∉ Bstep →
      (∀ o x, ω ∉ Benl (nodeT0 g T₀) o x) → ∀ k ≤ nodeT0 g T₀,
        comparisonStep_good E 𝔪 cg ρ m g ω k ∧
          ColTests l z (typData E 𝔪 ρ m g ω k).G Cs Cs Cs := by
    intro ω hnlt himp hst henl k hk
    have hτK : τ₁ ω = nodeT0 g T₀ := le_antisymm (hpre ω).1 (not_lt.1 hnlt)
    refine ⟨(hIof ω himp k (by omega)).1, ?_⟩
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      exact fx_colTests_mono (hU0 ω (hIof ω himp 0 (Nat.zero_le _)).1.1) hzpos.le hCs.le
        hCs.le hCUs
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact fx_colTests_mono (hcol ω (nodeT0 g T₀) j (by omega) hk (hSof ω hst j (by omega))
        (hIof ω himp (j + 1) (by omega)) fun o x => hfar ω _ o x (henl o x)) hzpos.le hC₁s hC₁s
        hC₁s
  -- the maxima of (13.27), (13.28) at `τ₁`, radius `r`, and Markov's inequality
  have hmesh27 := hmono Ag₂₇ hAg27
  have hmesh28 := hmono Ag₂₈ hAg28
  have h27x := fun k₀ (hk₀ : k₀ ≤ nodeT0 g T₀) x =>
    h27'' 𝔪 h𝔪27 l hl hlC E hE m hm hgap hlow n Ωs P g hT hmesh27 τ₁ hstop hshift Ar hAr27 k₀
      hk₀ x
  have h28x := fun k₀ (hk₀ : k₀ ≤ nodeT0 g T₀) o x =>
    h28'' 𝔪 h𝔪28 l hl hlC E hE m hm hgap hlow n Ωs P g hT hmesh28 τ₁ hstop hshift Ar hAr28 k₀
      hk₀ o x
  obtain ⟨t₁, ht₁⟩ : ∃ t : ℝ, t = (m.im ^ (-(1 / 10 : ℝ)) / 3) ^ 4 := ⟨_, rfl⟩
  obtain ⟨t₂, ht₂⟩ : ∃ t : ℝ, t = (m.im ^ (-(1 / 10 : ℝ)) / 3) ^ 2 := ⟨_, rfl⟩
  obtain ⟨t₃, ht₃⟩ : ∃ t : ℝ, t = (C₀ / 3) ^ 2 := ⟨_, rfl⟩
  have hM₁ := fun k₀ (hk₀ : k₀ ≤ nodeT0 g T₀) x =>
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => fx_sup_nonneg _ _ _ _ _ _ _ _ _ _
      τ₁ k₀ _ (fun _ _ => by positivity) ω) (h27x k₀ hk₀ x).1 t₁
  have hM₂ := fun k₀ (hk₀ : k₀ ≤ nodeT0 g T₀) x =>
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => fx_sup_nonneg _ _ _ _ _ _ _ _ _ _
      τ₁ k₀ _ (fun _ _ => by positivity) ω) (h27x k₀ hk₀ x).2.2.1 t₂
  have hM₃ := fun k₀ (hk₀ : k₀ ≤ nodeT0 g T₀) o x =>
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => add_nonneg
      (fx_sup_nonneg _ _ _ _ _ _ _ _ _ _ τ₁ k₀ _ (fun _ _ => by positivity) ω)
      (fx_sup_nonneg _ _ _ _ _ _ _ _ _ _ τ₁ k₀ _ (fun _ _ => fx_hs_nonneg _ _ _ _ _ _ _ _ _)
        ω)) (h28x k₀ hk₀ o x).1 t₃
  -- pointwise: off the bad events and below the Markov levels the path is typical
  have hTyp : ∀ (k₀ : ℕ) (o x : Site l) (ω : GridSpace (Site l) n Ωs), k₀ ≤ τ₁ ω →
      ω ∉ Bimp → ω ∉ Bstep →
      typSup E 𝔪 cg ρ m g T₀ T₀ T₀ r τ₁ k₀ (fun ω k =>
        muNorm l z.im 4 (wCol l z (typData E 𝔪 ρ m g ω k).G x) ^ 4) ω < t₁ →
      typSup E 𝔪 cg ρ m g T₀ T₀ T₀ r τ₁ k₀ (fun ω k =>
        muNorm l z.im 2 (typF1 E 𝔪 ρ m g ω k fun j => colProfile l z o j ^ 2) ^ 2) ω < t₂ →
      typSup E 𝔪 cg ρ m g T₀ T₀ T₀ r τ₁ k₀ (fun ω k =>
        muNorm l z.im 2 (typF1 E 𝔪 ρ m g ω k fun j => colProfile l z x j ^ 2) ^ 2) ω < t₂ →
      typSup E 𝔪 cg ρ m g T₀ T₀ T₀ r τ₁ k₀ (fun ω k => muNorm l z.im 2 (fun j =>
          (colProfile l z o j : ℂ) * wCol l z (typData E 𝔪 ρ m g ω k).G x j) ^ 2) ω +
        typSup E 𝔪 cg ρ m g T₀ T₀ T₀ r τ₁ k₀ (fun ω k => typHS E 𝔪 ρ m g ω k o x) ω < t₃ →
      typSup E 𝔪 cg ρ m g T₀ T₀ T₀ r τ₁ k₀ (fun ω k => muNorm l z.im 2 (fun j =>
          (colProfile l z o j : ℂ) * wCol l z (typData E 𝔪 ρ m g ω k).G o j) ^ 2) ω +
        typSup E 𝔪 cg ρ m g T₀ T₀ T₀ r τ₁ k₀ (fun ω k => typHS E 𝔪 ρ m g ω k o o) ω < t₃ →
      FixedTyp E 𝔪 cg ρ m g T₀ r C₀ k₀ o x ω := by
    intro k₀ o x ω hk₀ himp hst h1 h2o h2x h3 h3o
    have hreach : ∀ k ≤ k₀, typReach E 𝔪 cg ρ m g T₀ T₀ T₀ r τ₁ ω k := fun k hk =>
      ⟨hk.trans hk₀, fun j hj => ⟨((hpre ω).2 j (by omega)).1, hSof ω hst j (by omega)⟩⟩
    have hk₀' : k₀ ≤ earlyStop E 𝔪 cg ρ m g T₀ ω := by rw [← hτ₁def]; exact hk₀
    refine ⟨hk₀', fun j hj => hSof ω hst j (by omega), fun k hk => hIof ω himp k (hk.trans hk₀),
      fun k hk => ?_⟩
    have hq : 0 < m.im ^ (-(1 / 10 : ℝ)) / 3 := by positivity
    have hc3 : 0 < C₀ / 3 := by positivity
    have e1 := fx_le_sup E 𝔪 cg ρ m g T₀ T₀ T₀ r τ₁ k₀ (fun ω k =>
      muNorm l z.im 4 (wCol l z (typData E 𝔪 ρ m g ω k).G x) ^ 4) ω k hk (hreach k hk)
    have e2o := fx_le_sup E 𝔪 cg ρ m g T₀ T₀ T₀ r τ₁ k₀ (fun ω k =>
      muNorm l z.im 2 (typF1 E 𝔪 ρ m g ω k fun j => colProfile l z o j ^ 2) ^ 2) ω k hk
      (hreach k hk)
    have e2x := fx_le_sup E 𝔪 cg ρ m g T₀ T₀ T₀ r τ₁ k₀ (fun ω k =>
      muNorm l z.im 2 (typF1 E 𝔪 ρ m g ω k fun j => colProfile l z x j ^ 2) ^ 2) ω k hk
      (hreach k hk)
    have e3 := fx_le_sup E 𝔪 cg ρ m g T₀ T₀ T₀ r τ₁ k₀ (fun ω k => muNorm l z.im 2 (fun j =>
      (colProfile l z o j : ℂ) * wCol l z (typData E 𝔪 ρ m g ω k).G x j) ^ 2) ω k hk
      (hreach k hk)
    have e4 := fx_le_sup E 𝔪 cg ρ m g T₀ T₀ T₀ r τ₁ k₀
      (fun ω k => typHS E 𝔪 ρ m g ω k o x) ω k hk (hreach k hk)
    have e5 := fx_le_sup E 𝔪 cg ρ m g T₀ T₀ T₀ r τ₁ k₀
      (fun ω k => typHS E 𝔪 ρ m g ω k o o) ω k hk (hreach k hk)
    have n3 := fx_sup_nonneg E 𝔪 cg ρ m g T₀ T₀ T₀ r τ₁ k₀ (fun ω k => muNorm l z.im 2
      (fun j => (colProfile l z o j : ℂ) * wCol l z (typData E 𝔪 ρ m g ω k).G x j) ^ 2)
      (fun _ _ => by positivity) ω
    have n4 := fx_sup_nonneg E 𝔪 cg ρ m g T₀ T₀ T₀ r τ₁ k₀
      (fun ω k => typHS E 𝔪 ρ m g ω k o x) (fun _ _ => fx_hs_nonneg _ _ _ _ _ _ _ _ _) ω
    have n5 := fx_sup_nonneg E 𝔪 cg ρ m g T₀ T₀ T₀ r τ₁ k₀ (fun ω k => muNorm l z.im 2
      (fun j => (colProfile l z o j : ℂ) * wCol l z (typData E 𝔪 ρ m g ω k).G o j) ^ 2)
      (fun _ _ => by positivity) ω
    have a1 := fx_lt_of_pow_lt hq.le (lt_of_le_of_lt e1 (ht₁ ▸ h1))
    have a2 := fx_lt_of_pow_lt hq.le (lt_of_le_of_lt e2o (ht₂ ▸ h2o))
    have a3 := fx_lt_of_pow_lt hq.le (lt_of_le_of_lt e2x (ht₂ ▸ h2x))
    have b1 := fx_lt_of_pow_lt hc3.le
      (lt_of_le_of_lt e3 (lt_of_le_of_lt (le_add_of_nonneg_right n4) (ht₃ ▸ h3)))
    have b2 : Real.sqrt (typHS E 𝔪 ρ m g ω k o x) < C₀ / 3 := (Real.sqrt_lt' hc3).2
      (lt_of_le_of_lt e4 (lt_of_le_of_lt (le_add_of_nonneg_left n3) (ht₃ ▸ h3)))
    have b3 : Real.sqrt (typHS E 𝔪 ρ m g ω k o o) < C₀ / 3 := (Real.sqrt_lt' hc3).2
      (lt_of_le_of_lt e5 (lt_of_le_of_lt (le_add_of_nonneg_left n5) (ht₃ ▸ h3o)))
    change muNorm l z.im 4 (wCol l z (typData E 𝔪 ρ m g ω k).G x) +
        muNorm l z.im 2 (typF1 E 𝔪 ρ m g ω k fun j => colProfile l z o j ^ 2) +
        muNorm l z.im 2 (typF1 E 𝔪 ρ m g ω k fun j => colProfile l z x j ^ 2) ≤
        m.im ^ (-(1 / 10 : ℝ)) ∧
      muNorm l z.im 2 (fun j => (colProfile l z o j : ℂ) *
          wCol l z (typData E 𝔪 ρ m g ω k).G x j) +
        Real.sqrt (typHS E 𝔪 ρ m g ω k o x) + Real.sqrt (typHS E 𝔪 ρ m g ω k o o) ≤ C₀
    constructor <;> linarith
  -- a typical path lies in the set whose enlargement is taken
  have hTA : ∀ k₀ o x (ω : GridSpace (Site l) n Ωs), FixedTyp E 𝔪 cg ρ m g T₀ r C₀ k₀ o x ω →
      ω.2.1 ∈ Aset k₀ o x := fun k₀ o x ω h => by rw [hAset]; exact ⟨ω, rfl, h⟩
  -- the probabilities of the bad events
  have himp' : (gridMeasure P).real Bimp ≤ 𝔪 ^ (-(DS + 2)) := by
    rw [hBimp, hτ₁def]
    exact hA' 𝔪 h𝔪A l hl hlC E hE m hm hgap hlow n Ωs P g hT (hmono AgA hAgA) (fun _ => n)
      (fun _ => MeasurableSet.const _)
  have hr : 0 < r := hrdef ▸ Real.rpow_pos_of_pos (by linarith) _
  have hmeshr : g.mesh ≤ r / 2 := hrdef ▸ fx_mesh_half hV2 (by linarith) hmesh
  have hball := grid_stepBall (ι := Site l) P g (1 / 𝔪) hr hmeshr
  have hvar := (stepVar_sum_pow_le g hγ).1
  have hBsub : Bstep ⊆ {ω : GridSpace (Site l) n Ωs | ∃ k : Fin n, r ≤
      ‖gridX g (1 / 𝔪) ((k : ℕ) + 1) ω - gridX g (1 / 𝔪) k ω‖ +
        (g.time k.succ - g.time k.castSucc)} := by
    rw [hBstep]
    rintro ω ⟨j, hj, h⟩
    refine ⟨⟨j, hj⟩, ?_⟩
    rw [← gridTime_succ_sub g ⟨j, hj⟩]
    exact h
  have henl := fun k₀ o x (hA2 : 1 / 2 ≤ (gridMeasure P).real
      {ω : GridSpace (Site l) n Ωs | ω.2.1 ∈ Aset k₀ o x}) =>
    (hBenl ▸ grid_enlarge P (Aset k₀ o x) hA2 u hu :
      (gridMeasure P).real (Benl k₀ o x) ≤ Real.exp (-u ^ 2 / 2))
  -- the Markov events of (13.27), (13.28)
  obtain ⟨F1, hF1⟩ : ∃ F : ℕ → Site l → GridSpace (Site l) n Ωs → ℝ, F = fun k₀ x =>
      typSup E 𝔪 cg ρ m g T₀ T₀ T₀ r τ₁ k₀ fun ω k =>
        muNorm l z.im 4 (wCol l z (typData E 𝔪 ρ m g ω k).G x) ^ 4 := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F : ℕ → Site l → GridSpace (Site l) n Ωs → ℝ, F = fun k₀ x =>
      typSup E 𝔪 cg ρ m g T₀ T₀ T₀ r τ₁ k₀ fun ω k =>
        muNorm l z.im 2 (typF1 E 𝔪 ρ m g ω k fun j => colProfile l z x j ^ 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨F3, hF3⟩ : ∃ F : ℕ → Site l → Site l → GridSpace (Site l) n Ωs → ℝ,
      F = fun k₀ o x ω => typSup E 𝔪 cg ρ m g T₀ T₀ T₀ r τ₁ k₀ (fun ω k => muNorm l z.im 2
          (fun j => (colProfile l z o j : ℂ) * wCol l z (typData E 𝔪 ρ m g ω k).G x j) ^ 2) ω +
        typSup E 𝔪 cg ρ m g T₀ T₀ T₀ r τ₁ k₀ (fun ω k => typHS E 𝔪 ρ m g ω k o x) ω :=
    ⟨_, rfl⟩
  -- the three inclusions of events
  have hincA : ∀ (k₀ : ℕ) (o x : Site l), {ω : GridSpace (Site l) n Ωs | k₀ ≤ τ₁ ω} \
      (Bimp ∪ Bstep ∪ {ω | t₁ ≤ F1 k₀ x ω} ∪ {ω | t₂ ≤ F2 k₀ o ω} ∪ {ω | t₂ ≤ F2 k₀ x ω} ∪
        {ω | t₃ ≤ F3 k₀ o x ω} ∪ {ω | t₃ ≤ F3 k₀ o o ω}) ⊆
      {ω | ω.2.1 ∈ Aset k₀ o x} := by
    rintro k₀ o x ω ⟨hk, hn⟩
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hn
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hn
    rw [hF1] at h3
    rw [hF2] at h4 h5
    rw [hF3] at h6 h7
    exact hTA k₀ o x ω (hTyp k₀ o x ω hk h1 h2 h3 h4 h5 h6 h7)
  have hincB : ∀ k₀ : ℕ, k₀ ≤ nodeT0 g T₀ →
      {ω : GridSpace (Site l) n Ωs | τ₁ ω ≤ k₀ ∧ τ₁ ω < nodeT0 g T₀} ⊆
        Bimp ∪ Bstep ∪ ⋃ o, ⋃ x, Benl k₀ o x := by
    intro k₀ _ ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hc
    exact hptw k₀ ω hω.1 hω.2 hc.1.1 hc.1.2 hc.2
  have hincC : {ω : GridSpace (Site l) n Ωs | ¬ ∀ k ≤ nodeT0 g T₀,
      comparisonStep_good E 𝔪 cg ρ m g ω k ∧ ColTests l z (typData E 𝔪 ρ m g ω k).G Cs Cs Cs} ⊆
      {ω | τ₁ ω < nodeT0 g T₀} ∪ Bimp ∪ Bstep ∪ ⋃ o, ⋃ x, Benl (nodeT0 g T₀) o x := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at hc
    exact hω (hfin ω hc.1.1.1 hc.1.1.2 hc.1.2 hc.2)
  -- the closing: Markov's inequality at `t₁, t₂, t₃` against (13.27), (13.28), the step ball,
  -- the enlargement over the pairs, and the measure arithmetic of the bootstrap
  have hpG : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have hpM : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  obtain ⟨hx0, hx144, hx6⟩ := fx_small h𝔪12 hDS
  have hstep : (gridMeasure P).real Bstep ≤ 𝔪 ^ (-(DS + 2)) := by
    refine (measureReal_mono hBsub).trans (hball.trans ?_)
    rw [fx_card, hrdef]
    exact fx_rowStep h𝔪12 (fx_V (by linarith) hl) hDS hAgr hvar hmesh
  have he : (Fintype.card (Site l) : ℝ) ^ 2 * Real.exp (-u ^ 2 / 2) ≤ 𝔪 ^ (-(DS + 2)) := by
    rw [fx_card, hudef, hR₀def]
    exact fx_rowEnl hCL hDS hCY (by linarith) (Nat.cast_nonneg _) hlC (hB4.trans hBY) hlogY
  have hY27 : 3240 * C₂₇ ≤ m.im ^ (3 / 10 : ℝ) :=
    fx_le_rpow_of_inv (by positivity) (by norm_num) (hB27.trans hBY)
  have hY28 : (578 : ℝ) ≤ m.im ^ (1 / 8 : ℝ) :=
    fx_le_rpow_of_inv (by norm_num) (by norm_num) (hB28.trans hBY)
  have hr27 : C₂₇ * T₀ ^ C'₂₇ / m.im ≤ t₁ / 40 ∧ C₂₇ * T₀ ^ C'₂₇ / m.im ≤ t₂ / 40 := by
    rw [ht₁, ht₂]
    exact fx_row27 hC₂₇ hC'₂₇ hδ hδc27 hY1 hY27
  have hr28 : C₂₈ * (1 + T₀ ^ C'₂₈ * m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log T₀) ^ 2) ≤
      t₃ / 40 := by
    rw [ht₃, hC₀def]
    exact fx_row28 hC₂₈ hC'₂₈ hδ hδle1 hδc28 hY1 hY28
  have ht₁0 : 0 < t₁ := by rw [ht₁]; positivity
  have ht₂0 : 0 < t₂ := by rw [ht₂]; positivity
  have ht₃0 : 0 < t₃ := by rw [ht₃]; positivity
  have hP1 : ∀ k₀, k₀ ≤ nodeT0 g T₀ → ∀ x : Site l,
      (gridMeasure P).real {ω | t₁ ≤ F1 k₀ x ω} ≤ 1 / 40 := by
    intro k₀ hk₀ x
    have h1 : t₁ * (gridMeasure P).real {ω | t₁ ≤ F1 k₀ x ω} ≤
        ∫ ω, F1 k₀ x ω ∂(gridMeasure P) := by
      rw [hF1, hrdef]; exact hM₁ k₀ hk₀ x
    have h2 : ∫ ω, F1 k₀ x ω ∂(gridMeasure P) ≤ C₂₇ * T₀ ^ C'₂₇ / m.im := by
      rw [hF1, hrdef]; exact (h27x k₀ hk₀ x).2.1
    exact fx_markov ht₁0 h1 h2 hr27.1
  have hP2 : ∀ k₀, k₀ ≤ nodeT0 g T₀ → ∀ x : Site l,
      (gridMeasure P).real {ω | t₂ ≤ F2 k₀ x ω} ≤ 1 / 40 := by
    intro k₀ hk₀ x
    have h1 : t₂ * (gridMeasure P).real {ω | t₂ ≤ F2 k₀ x ω} ≤
        ∫ ω, F2 k₀ x ω ∂(gridMeasure P) := by
      rw [hF2, hrdef]; exact hM₂ k₀ hk₀ x
    have h2 : ∫ ω, F2 k₀ x ω ∂(gridMeasure P) ≤ C₂₇ * T₀ ^ C'₂₇ / m.im := by
      rw [hF2, hrdef]; exact (h27x k₀ hk₀ x).2.2.2
    exact fx_markov ht₂0 h1 h2 hr27.2
  have hP3 : ∀ k₀, k₀ ≤ nodeT0 g T₀ → ∀ o x : Site l,
      (gridMeasure P).real {ω | t₃ ≤ F3 k₀ o x ω} ≤ 1 / 40 := by
    intro k₀ hk₀ o x
    have h1 : t₃ * (gridMeasure P).real {ω | t₃ ≤ F3 k₀ o x ω} ≤
        ∫ ω, F3 k₀ o x ω ∂(gridMeasure P) := by
      rw [hF3, hrdef]; exact hM₃ k₀ hk₀ o x
    have h2 : ∫ ω, F3 k₀ o x ω ∂(gridMeasure P) ≤ 
        C₂₈ * (1 + T₀ ^ C'₂₈ * m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log T₀) ^ 2) := by
      rw [hF3, hrdef]; exact (h28x k₀ hk₀ o x).2
    exact fx_markov ht₃0 h1 h2 hr28
  have hBad : ∀ k₀, k₀ ≤ nodeT0 g T₀ → ∀ o x : Site l, (gridMeasure P).real
      (Bimp ∪ Bstep ∪ {ω | t₁ ≤ F1 k₀ x ω} ∪ {ω | t₂ ≤ F2 k₀ o ω} ∪ {ω | t₂ ≤ F2 k₀ x ω} ∪
        {ω | t₃ ≤ F3 k₀ o x ω} ∪ {ω | t₃ ≤ F3 k₀ o o ω}) ≤ 1 / 4 := by
    intro k₀ hk₀ o x
    have h := fx_union7 (gridMeasure P) Bimp Bstep {ω | t₁ ≤ F1 k₀ x ω}
      {ω | t₂ ≤ F2 k₀ o ω} {ω | t₂ ≤ F2 k₀ x ω} {ω | t₃ ≤ F3 k₀ o x ω} {ω | t₃ ≤ F3 k₀ o o ω}
    linarith only [h, himp', hstep, hx144, hP1 k₀ hk₀ x, hP2 k₀ hk₀ o, hP2 k₀ hk₀ x,
      hP3 k₀ hk₀ o x, hP3 k₀ hk₀ o o]
  exact fx_closing (gridMeasure P) τ₁ (nodeT0 g T₀) _ _ _ hx144 hx6 Bimp Bstep himp' hstep
    (fun k₀ o x => {ω : GridSpace (Site l) n Ωs | ω.2.1 ∈ Aset k₀ o x})
    (fun k₀ o x => Bimp ∪ Bstep ∪ {ω | t₁ ≤ F1 k₀ x ω} ∪ {ω | t₂ ≤ F2 k₀ o ω} ∪
      {ω | t₂ ≤ F2 k₀ x ω} ∪ {ω | t₃ ≤ F3 k₀ o x ω} ∪ {ω | t₃ ≤ F3 k₀ o o ω}) Benl hBad hincA
    henl he hincB _ hincC

end Anderson2D.Evol
