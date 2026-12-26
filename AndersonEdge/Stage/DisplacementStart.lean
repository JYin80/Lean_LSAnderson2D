module

public import AndersonEdge.Stage.UnitFrame
public import Anderson2D.Stage.Displacement
public import Anderson2D.Return.RootCorrect
public import Anderson2D.Return.TransferSquares
public import AndersonEdge.Stage.StartEvent
public import AndersonEdge.Stage.StartSlope

/-!
# The displacement moments before the first join, from the slope bound (§18.2 [inw:12.2])
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage
open scoped Topology

noncomputable section

namespace AndersonEdge

section

variable {l : ℕ} [NeZero l]

/-- The kernel at a state with the conjugated passive bound for weights of slope at most `q` per
bond: `𝒫_xz ≤ 4C²β^{−1}e^{−2q|x−z|}`, from the width `ω = 1` and `φ = ±q|x − ·|`
(§18.2 [inw:12.2]). -/
theorem displacementStart_kernel {d : RespData l} (hd : RootState d) {q C : ℝ} (hq : 0 ≤ q)
    (hC : 0 ≤ C) (hs : PassiveSlopeLine d q C) (hy : ∀ x, 1 / 2 ≤ d.y x) (x z : Site l) :
    d.P x z ≤ 4 * C ^ 2 / d.β * Real.exp (-(2 * q * torusDist x z)) := by
  obtain ⟨hβ, hm, H, E, -, hν, hG⟩ := hd
  have hy0 : ∀ a, 0 < d.y a := fun a => by linarith [hy a]
  have hh : 0 < d.h := div_pos hβ hm
  have hGu : IsUnit d.G.det := by
    rw [hG]; exact (Matrix.isUnit_nonsing_inv_det_iff).2 hν.1
  have hCu : IsUnit d.C.det := by
    have e : d.C = diagonal (fun a => ((d.β : ℂ) * (Real.sqrt (d.y a) : ℂ))) * d.G *
        diagonal (fun a => (Real.sqrt (d.y a) : ℂ)) := by
      ext a b
      simp only [RespData.C, mul_diagonal, diagonal_mul, of_apply]
    have r0 : ∀ a, (Real.sqrt (d.y a) : ℂ) ≠ 0 := fun a =>
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy0 a)).ne'
    rw [e, det_mul, det_mul, det_diagonal, det_diagonal]
    exact ((IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun a _ =>
      mul_ne_zero (Complex.ofReal_ne_zero.2 hβ.ne') (r0 a))).mul hGu).mul
      (IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun a _ => r0 a))
  have htri : ∀ a b c : Site l, (torusDist a c : ℝ) ≤ torusDist a b + torusDist b c := by
    intro a b c
    exact_mod_cast Return.transferSquares_torusDist_triangle a b c
  have hcomm : ∀ a b : Site l, (torusDist a b : ℝ) = torusDist b a := fun a b => by
    exact_mod_cast Return.transferSquares_torusDist_comm a b
  have h1 := hs 1 le_rfl (fun a => -(q * torusDist x a)) (fun a b => by
    have a1 := htri x a b
    have a2 := htri x b a
    rw [hcomm b a] at a2
    rw [abs_le]
    constructor <;> nlinarith)
  have hC1 : passiveC d.C 1 = d.C := by
    simp [passiveC, Matrix.nonsing_inv_nonsing_inv _ hCu]
  rw [hC1, Complex.ofReal_one, one_smul] at h1
  have h2 := Return.rootCorrect_entry h1 hC x z
  have h0 : (torusDist x x : ℝ) = 0 := by simp [torusDist_self]
  simp only [mul_diagonal, diagonal_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Real.abs_exp, h0, mul_zero, neg_zero, Real.exp_zero, abs_one, one_mul, neg_neg] at h2
  have h3 : ‖d.C x z‖ ≤ C * Real.exp (-(q * torusDist x z)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact h2
  have h4 : ‖d.C x z‖ ^ 2 ≤ C ^ 2 * Real.exp (-(2 * q * torusDist x z)) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans_eq ?_
    rw [mul_pow, ← Real.exp_natCast_mul]
    congr 2
    push_cast; ring
  have hP : d.P x z = ‖d.C x z‖ ^ 2 / (d.β * d.y x ^ 2) := by
    have e1 : d.m * d.h = d.β := by rw [RespData.h]; field_simp
    have := (hy0 x).ne'
    have := (hy0 z).ne'
    simp only [RespData.P, RespData.D, RespData.mass]
    rw [← e1]
    field_simp
  rw [hP, div_le_iff₀ (mul_pos hβ (pow_pos (hy0 x) 2))]
  refine h4.trans ?_
  have h5 : 1 ≤ 4 * d.y x ^ 2 := by nlinarith [hy x]
  have h6 : 4 * C ^ 2 / d.β * Real.exp (-(2 * q * torusDist x z)) * (d.β * d.y x ^ 2) =
      (C ^ 2 * Real.exp (-(2 * q * torusDist x z))) * (4 * d.y x ^ 2) := by
    field_simp
  rw [h6]
  exact le_mul_of_one_le_right (by positivity) h5

/-- The variance at `s₀ = d log 𝔟` is `γ/𝔟^d`. -/
private theorem displacementStart_remVar {𝔟 : ℝ} (h𝔟 : 0 < 𝔟) (γ : ℝ) :
    remVar γ (dExp * Real.log 𝔟) = γ / 𝔟 ^ dExp := by
  rw [remVar, Real.exp_neg, Real.rpow_def_of_pos h𝔟, mul_comm (Real.log 𝔟), div_eq_mul_inv]

/-- The two parts of the row at `s₀ = d log 𝔟`, with `D = 𝔟^d` (§18.2 [inw:12.2]): the part
`r ≤ D^{−1/8}` contributes at most `D^{−50}`, and outside it the exponential `e^{−2D^{1/8}}` beats
`l^{402}` and the prefactor `4C²β^{−1}`, `β = Y²γe^{−s₀}`, for all large `𝔪`. -/
theorem displacementStart_large (c₀ Ab B₀ Csp κ : ℝ) (hc₀ : 0 < c₀) (hAb : 1 ≤ Ab)
    (hCsp : 0 < Csp) (hκ : 0 < κ) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 γ 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < γ → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ l : ℕ, 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2 → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) → ∀ Y : ℝ, c₀ ≤ Y →
      1 ≤ 𝔟 ∧ (𝔟 ^ dExp) ^ (-(50 : ℝ)) ≤ κ / 2 ∧
      (l : ℝ) ^ 402 * (4 * Csp ^ 2 / (Y ^ 2 * remVar γ (dExp * Real.log 𝔟))) *
        Real.exp (-(2 * (𝔟 ^ dExp) ^ (1 / 8 : ℝ))) ≤ κ / 2 := by
  have hdE : 0 < dExp := by norm_num [dExp]
  have hAb0 : 0 < Ab := by linarith
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = dExp / (8 * Ab) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (B₀ + 1) * (404 : ℕ) := ⟨_, rfl⟩
  have hout := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (K / e) 2 two_pos).comp
    (tendsto_rpow_atTop he0)).eventually_le_const
      (show 0 < κ / 2 * (c₀ ^ 2 / (8 * Csp ^ 2)) by positivity)
  have hin := (tendsto_rpow_neg_atTop (show 0 < dExp / Ab * 50 by positivity)).eventually_le_const
    (show 0 < κ / 2 by positivity)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hout.and (hin.and (eventually_gt_atTop (1 : ℝ))))
  refine ⟨M, ?_⟩
  intro 𝔪 γ 𝔟 h𝔪 hγ h𝔟0 h𝔟2 h𝔪𝔟 l hlow hl Y hcY
  obtain ⟨hout, hin, h1𝔪⟩ := hM 𝔪 h𝔪
  have h0 : 0 < 𝔪 := by linarith
  have h1𝔟 : 1 ≤ 𝔟 := by
    by_contra hcon
    have h1 := Real.rpow_le_one h𝔟0.le (not_le.1 hcon).le hAb0.le
    linarith
  rw [Function.comp_apply, ← Real.rpow_mul h0.le, mul_div_cancel₀ _ he0.ne'] at hout
  rw [displacementStart_remVar h𝔟0]
  -- the lower bound of `D = 𝔟^d` by a power of `𝔪`
  have hDlow : 𝔪 ^ (dExp / Ab) ≤ 𝔟 ^ dExp := by
    have h1 := Real.rpow_le_rpow h0.le h𝔪𝔟 (show 0 ≤ dExp / Ab by positivity)
    rwa [← Real.rpow_mul h𝔟0.le, mul_div_cancel₀ _ hAb0.ne'] at h1
  have hDe : 𝔪 ^ e ≤ (𝔟 ^ dExp) ^ (1 / 8 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hDlow (show (0 : ℝ) ≤ 1 / 8 by norm_num)
    rwa [← Real.rpow_mul h0.le, show dExp / Ab * (1 / 8) = e by rw [he]; field_simp] at h1
  have hD2 : 𝔟 ^ dExp ≤ 2 * 𝔪 := by
    have h2 := Real.rpow_le_rpow_of_exponent_le h1𝔟 (show dExp ≤ 1 by norm_num [dExp])
    rw [Real.rpow_one] at h2
    exact h2.trans h𝔟2
  refine ⟨h1𝔟, ?_, ?_⟩
  · refine (Real.rpow_le_rpow_of_nonpos (by positivity) hDlow (by norm_num)).trans ?_
    rwa [← Real.rpow_mul h0.le, mul_neg]
  generalize 𝔟 ^ dExp = D at hDlow hDe hD2 ⊢
  have hD0 : 0 < D := (Real.rpow_pos_of_pos h0 _).trans_le hDlow
  have hY0 : 0 < Y := hc₀.trans_le hcY
  -- `β^{−1} ≤ 2l²/c₀²`
  have hpre : 4 * Csp ^ 2 / (Y ^ 2 * (γ / D)) ≤ 8 * Csp ^ 2 / c₀ ^ 2 * (l : ℝ) ^ 2 := by
    have h1 : D ≤ 2 * (γ * (l : ℝ) ^ 2) := by
      have := le_self_pow₀ h1𝔪.le (show 63 ≠ 0 by norm_num)
      linarith
    have h2 : c₀ ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hc₀.le hcY 2
    rw [div_le_iff₀ (by positivity)]
    have h3 : c₀ ^ 2 * D ≤ Y ^ 2 * (2 * (γ * (l : ℝ) ^ 2)) :=
      mul_le_mul h2 h1 hD0.le (by positivity)
    calc 4 * Csp ^ 2 = 4 * Csp ^ 2 / (c₀ ^ 2 * D) * (c₀ ^ 2 * D) := by field_simp
      _ ≤ 4 * Csp ^ 2 / (c₀ ^ 2 * D) * (Y ^ 2 * (2 * (γ * (l : ℝ) ^ 2))) := by gcongr
      _ = _ := by field_simp; ring
  have hl404 : (l : ℝ) ^ 404 ≤ 𝔪 ^ K := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 404).trans_eq ?_
    rw [hK, Real.rpow_mul h0.le, Real.rpow_natCast]
  calc (l : ℝ) ^ 402 * (4 * Csp ^ 2 / (Y ^ 2 * (γ / D))) * Real.exp (-(2 * D ^ (1 / 8 : ℝ)))
      ≤ (l : ℝ) ^ 402 * (8 * Csp ^ 2 / c₀ ^ 2 * (l : ℝ) ^ 2) * Real.exp (-2 * 𝔪 ^ e) := by
        gcongr
        linarith
    _ = 8 * Csp ^ 2 / c₀ ^ 2 * ((l : ℝ) ^ 404 * Real.exp (-2 * 𝔪 ^ e)) := by ring
    _ ≤ 8 * Csp ^ 2 / c₀ ^ 2 * (𝔪 ^ K * Real.exp (-2 * 𝔪 ^ e)) := by gcongr
    _ ≤ 8 * Csp ^ 2 / c₀ ^ 2 * (κ / 2 * (c₀ ^ 2 / (8 * Csp ^ 2))) := by gcongr
    _ = κ / 2 := by field_simp

/-- The moments before the first join (§18.2 [inw:12.2]): at `s₀ = d log 𝔟`, at a positive solution
with `1/2 ≤ y ≤ 3/2` and the conjugated passive bound for slopes at most `𝔟^{−3d/4}√h`, the moments
`V_j(x) = ∑_z (𝒫^j)_xz r_xz^{400}`, `1 ≤ j ≤ n₀`, are at most `κ` for `𝔪` large depending on
`κ, n₀, A_b, B₀, C_sp` and the bounds of `Y`. -/
theorem displacementStart_start (c₀ C₀ Ab B₀ Csp κ : ℝ) (n₀ : ℕ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hAb : 1 ≤ Ab) (hCsp : 0 < Csp) (hκ : 0 < κ) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 γ 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < γ → γ * 𝔪 ≤ 1 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2 → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ Y : ℝ, c₀ ≤ Y → Y ≤ C₀ * (2 + Real.log 𝔪) →
    let s₀ := dExp * Real.log 𝔟
    ∀ d : RespData l, RootState d → d.m = 𝔪 / Y → d.β = Y ^ 2 * remVar γ s₀ →
      (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 3 / 2) →
      PassiveSlopeLine d (𝔟 ^ (-(3 / 4 * dExp)) * Real.sqrt d.h) Csp →
    ∀ j : ℕ, 1 ≤ j → j ≤ n₀ → ∀ x,
      ∑ z, (pKer d ^ j) x z * rDist d (capLen 𝔟 s₀ s₀) x z ^ (400 : ℕ) ≤ κ := by
  have hdE : 0 < dExp := by norm_num [dExp]
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = max (n₀ : ℝ) 1 := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := hN ▸ le_max_right _ _
  have hN400 : 0 < N ^ 400 := pow_pos (by linarith) _
  obtain ⟨M, hlarge⟩ := displacementStart_large c₀ Ab B₀ Csp (κ / N ^ 400) hc₀ hAb hCsp
    (div_pos hκ hN400)
  -- `Y ≤ 𝔪^{1/2}` for large `𝔪`
  have hlog : ∀ᶠ u : ℝ in atTop, C₀ * (2 + Real.log u) ≤ Real.sqrt u := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ((16 * C₀ ^ 2) ^ 2),
      (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).bound one_pos] with u h1 h2 h3
    have hu0 : 0 < u := by linarith
    have hq1 : 1 ≤ u ^ (1 / 4 : ℝ) := Real.one_le_rpow h1 (by norm_num)
    have hqs : u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) = Real.sqrt u := by
      rw [← Real.rpow_add hu0, Real.sqrt_eq_rpow]; norm_num
    have hq : 4 * C₀ ≤ u ^ (1 / 4 : ℝ) := by
      have h4 : 16 * C₀ ^ 2 ≤ Real.sqrt u := Real.le_sqrt_of_sq_le h2
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [sq (u ^ (1 / 4 : ℝ)), hqs]
      linarith [show (4 * C₀) ^ 2 = 16 * C₀ ^ 2 by ring]
    rw [Real.norm_of_nonneg (Real.log_nonneg h1), Real.norm_of_nonneg (by positivity),
      one_mul] at h3
    calc C₀ * (2 + Real.log u) ≤ C₀ * (4 * u ^ (1 / 4 : ℝ)) := by gcongr; linarith
      _ = 4 * C₀ * u ^ (1 / 4 : ℝ) := by ring
      _ ≤ u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) := by gcongr
      _ = _ := hqs
  obtain ⟨M', hM'⟩ := eventually_atTop.1 (hlog.and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨max M M', ?_⟩
  intro 𝔪 γ 𝔟 h𝔪 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l _ hlow hl Y hcY hYC s₀ d hd hdm hdβ hy hs j hj1 hjn x
  obtain ⟨hC𝔪, h1𝔪⟩ := hM' 𝔪 ((le_max_right _ _).trans h𝔪)
  obtain ⟨h1𝔟, hin, hout⟩ :=
    hlarge 𝔪 γ 𝔟 ((le_max_left _ _).trans h𝔪) hγ h𝔟0 h𝔟2 h𝔪𝔟 l hlow hl Y hcY
  rw [← hdβ] at hout
  have h0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < Y := hc₀.trans_le hcY
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 𝔟 ^ dExp := ⟨_, rfl⟩
  have h1D : 1 ≤ D := hD ▸ Real.one_le_rpow h1𝔟 hdE.le
  have hD0 : 0 < D := by linarith
  have hR : capLen 𝔟 s₀ s₀ = D := by
    rw [capLen, sub_self, neg_zero, zero_div, Real.exp_zero, mul_one, ← hD, max_eq_right h1D]
  rw [← hD] at hin hout
  rw [hR]
  -- `h ≤ 1`
  have hh1 : d.h ≤ 1 := by
    have hYs : Y ≤ Real.sqrt 𝔪 := hYC.trans hC𝔪
    have hY2 : Y ^ 2 ≤ 𝔪 := (pow_le_pow_left₀ hY0.le hYs 2).trans_eq (Real.sq_sqrt h0.le)
    have hYm : Y ≤ 𝔪 := hYs.trans (Real.sqrt_le_iff.2 ⟨h0.le, by nlinarith⟩)
    have hβ1 : d.β ≤ 1 := by
      rw [hdβ, displacementStart_remVar h𝔟0, ← hD]
      calc Y ^ 2 * (γ / D) ≤ 𝔪 * γ := mul_le_mul hY2 (div_le_self hγ.le h1D) (by positivity) h0.le
        _ ≤ 1 := by linarith
    rw [RespData.h, div_le_one hd.2.1, hdm]
    exact hβ1.trans ((one_le_div hY0).2 hYm)
  have hq0 : 0 ≤ 𝔟 ^ (-(3 / 4 * dExp)) * Real.sqrt d.h := by positivity
  have hrate : ∀ x z, 𝔟 ^ (-(3 / 4 * dExp)) * Real.sqrt d.h * torusDist x z =
      D ^ (1 / 4 : ℝ) * rDist d D x z := fun x z => by
    have h1 : 𝔟 ^ (-(3 / 4 * dExp)) = D ^ (1 / 4 : ℝ) / D := by
      rw [hD, ← Real.rpow_mul h𝔟0.le, ← Real.rpow_sub h𝔟0]
      congr 1
      ring
    rw [h1, rDist, RespData.rho]
    ring
  obtain ⟨hP0, hP1, -⟩ := field_markov d hd
  have hβ := hd.1
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (l : ℝ) ^ 400 * (4 * Csp ^ 2 / d.β) *
      Real.exp (-(2 * D ^ (1 / 8 : ℝ))) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  -- each entry of the first moment
  have hterm : ∀ x z, d.P x z * rDist d D x z ^ 400 ≤ d.P x z * D ^ (-(50 : ℝ)) + W := by
    intro x z
    have hr0 : 0 ≤ rDist d D x z :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hD0.le
    have hrl : rDist d D x z ≤ l := by
      have h1 : Real.sqrt d.h ≤ 1 := Real.sqrt_le_one.2 hh1
      have h2 : (torusDist x z : ℝ) ≤ l := Return.rootCorrect_torus_le x z
      rw [rDist, RespData.rho]
      refine (div_le_self (by positivity) h1D).trans ?_
      exact (mul_le_mul h2 h1 (Real.sqrt_nonneg _) (Nat.cast_nonneg _)).trans_eq (mul_one _)
    have hentry := displacementStart_kernel hd hq0 hCsp.le hs (fun x => (hy x).1) x z
    rw [mul_assoc 2, hrate] at hentry
    generalize rDist d D x z = r at hr0 hrl hentry ⊢
    by_cases hcase : r ≤ D ^ (-(1 / 8) : ℝ)
    · have h1 : r ^ 400 ≤ D ^ (-(50 : ℝ)) := by
        refine (pow_le_pow_left₀ hr0 hcase 400).trans_eq ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le]
        norm_num
      exact (mul_le_mul_of_nonneg_left h1 (hP0 x z)).trans (le_add_of_nonneg_right hW0)
    · have h1 : D ^ (1 / 8 : ℝ) ≤ D ^ (1 / 4 : ℝ) * r := by
        have h2 := mul_le_mul_of_nonneg_left (not_le.1 hcase).le
          (Real.rpow_nonneg hD0.le (1 / 4 : ℝ))
        rwa [← Real.rpow_add hD0, show (1 / 4 + -(1 / 8) : ℝ) = 1 / 8 by norm_num] at h2
      have h3 : d.P x z ≤ 4 * Csp ^ 2 / d.β * Real.exp (-(2 * D ^ (1 / 8 : ℝ))) :=
        hentry.trans (by gcongr)
      have h4 : d.P x z * r ^ 400 ≤ W := by
        refine (mul_le_mul h3 (pow_le_pow_left₀ hr0 hrl 400) (by positivity)
          (by positivity)).trans_eq ?_
        rw [hW]
        ring
      exact h4.trans (le_add_of_nonneg_left (mul_nonneg (hP0 x z) (by positivity)))
  have hV1 : ∀ x, displacementDrift_V D 1 d x ≤ κ / N ^ 400 := by
    intro x
    have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
      rw [Fintype.card_prod, ZMod.card]
      push_cast
      ring
    have hsumW : (Fintype.card (Site l) : ℝ) * W ≤ κ / N ^ 400 / 2 := by
      refine le_of_eq_of_le ?_ hout
      rw [hcard, hW]
      ring
    have h := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hterm x z
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hP1 x, one_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at h
    rw [displacementDrift_V, pow_one]
    simp only [pKer, of_apply]
    linarith
  have hmom := displacement_pow d hd h1D hV1 j hj1 x
  rw [displacementDrift_V] at hmom
  have hjN : (j : ℝ) ≤ N := by
    rw [hN]
    exact le_max_of_le_left (by exact_mod_cast hjn)
  calc _ ≤ (j : ℝ) ^ 400 * (κ / N ^ 400) := hmom
    _ ≤ N ^ 400 * (κ / N ^ 400) := by gcongr
    _ = κ := mul_div_cancel₀ κ hN400.ne'

end

end AndersonEdge
