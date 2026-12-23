module

public import Anderson2D.Statement.Plane
public import Anderson2D.Statement.Fractional
public import Anderson2D.Spectral.Measurable
public import Anderson2D.Count.LargeState
public import Anderson2D.Count.Fraction
public import Anderson2D.Count.SmallState
public import Anderson2D.Native.Interval1
public import Anderson2D.PathWarm.Defs

/-!
# The spectral row of the sharp estimate

The spectral row of Proposition 19 [prop:sharp] as a named statement and its parameter rows, §48.2
[win:row].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal
open Anderson2D.Native Anderson2D.Sharp Anderson2D.Flow Anderson2D.Spatial Anderson2D.Boundary

noncomputable section

namespace Anderson2D

variable {l : ℕ} [NeZero l]

/-- Proposition 19 [prop:sharp] with the spectral choice of (23.1) [sharp:volumes]. The data
constants and the order `m'` come first, then the accuracy `ε`, then the coefficient `b`, then `R`
and the threshold in `M`; the window center `E` and the test energy `u` are separate. -/
def SharpSpectralHyp (κ a : ℝ) : Prop :=
  ∃ cκ Cκ : ℝ, 0 < cκ ∧ cκ ≤ Cκ ∧
  ∃ qg Cent Cm ρ₀ bm B κm κp : ℝ, 0 ≤ qg ∧ qg < 1 ∧ 0 ≤ Cent ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 / 16 ∧
    0 < bm ∧ bm ≤ B ∧ 0 < κm ∧ κm ≤ κp ∧
  ∃ m₀ : ℕ, ∀ m' : ℕ, m₀ ≤ m' → ∃ Cm' : ℝ, ∀ ε : ℝ, 0 < ε → ∃ b₁ : ℝ, 0 < b₁ ∧
  ∀ b : ℝ, 0 < b → b ≤ b₁ → ∀ R : ℝ, 0 < R → ∃ M₀ : ℝ,
  ∀ M : ℝ, M₀ ≤ M → ∀ E ∈ bulk κ, ∀ u : ℝ, |u| ≤ 4 - κ / 2 → |u - E| ≤ 2 * (a + 1) / scale M E →
  ∃ Y : ℝ, cκ ≤ Y ∧ cκ * height M u ≤ Y ∧ Y ≤ Cκ * height M u ∧
  ∃ j : ℝ, R * Real.log M ≤ j ∧ j ≤ Cκ * lastTime M ∧
  ∀ (L : ℕ) [NeZero L], L = hostSide (.spectral b E) M →
  ∃ (m : ℂ) (G : CellGrid L) (S : Set (Site L → ℝ)), MeasurableSet S ∧
    (∀ v ∈ S, SharpData (ctNative Y u v) (Y / trialMassOf (.spectral b E) M) j qg Cent Cm ρ₀ ε
      bm B κm κp m G m' Cm') ∧
    (Measure.pi fun _ : Site L => gaussianReal 0
        (Real.toNNReal ((1 - Real.exp (-j) / Y) / trialMassOf (.spectral b E) M))) Sᶜ ≤
      ENNReal.ofReal (((L : ℝ) ^ 2) ^ (-60 : ℝ))

/-- `lastTime M = M^{1 - 10^{-8}}`. -/
private theorem spectralEntry_lastTime {M : ℝ} (hM : 0 < M) :
    lastTime M = M ^ (1 - 1 / 10 ^ 8 : ℝ) := by
  unfold lastTime dPow Transmission.transD
  rw [← Real.rpow_mul hM.le,
    show (1 - 1 / 10 ^ 8 : ℝ) = 1 + 1 / 10000 * -(1 / 10000) by norm_num,
    Real.rpow_add hM, Real.rpow_one]

/-- `W (1 + log M) ≤ M^δ` for all large `M`. -/
private theorem spectralEntry_log_rpow (W : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ M in atTop, W * (1 + Real.log M) ≤ M ^ δ := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (half_pos hδ)).eventually_ge_atTop (max W 0 * (1 + 2 / δ))]
    with M hM1 hs
  have hM0 : 0 < M := by linarith
  have hr1 : 1 ≤ M ^ (δ / 2) := Real.one_le_rpow hM1 (by positivity)
  have hlog : Real.log M ≤ 2 / δ * M ^ (δ / 2) := by
    calc Real.log M ≤ M ^ (δ / 2) / (δ / 2) := Real.log_le_rpow_div hM0.le (half_pos hδ)
      _ = 2 / δ * M ^ (δ / 2) := by ring
  have h1 : 1 + Real.log M ≤ (1 + 2 / δ) * M ^ (δ / 2) := by
    rw [add_mul, one_mul]
    exact add_le_add hr1 hlog
  have hΛ : 0 ≤ Real.log M := Real.log_nonneg hM1
  calc W * (1 + Real.log M) ≤ max W 0 * (1 + Real.log M) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    _ ≤ max W 0 * ((1 + 2 / δ) * M ^ (δ / 2)) :=
        mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
    _ = max W 0 * (1 + 2 / δ) * M ^ (δ / 2) := by ring
    _ ≤ M ^ (δ / 2) * M ^ (δ / 2) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = M ^ δ := by rw [← Real.rpow_add hM0, add_halves]

/-- The side bounds `M^4 e^{64P} ≤ L_* ≤ M^5 e^{64P}` for `M ≥ 8` and `P ≥ 0`. -/
private theorem spectralEntry_side (o : Obs) {M : ℝ} (hM : 8 ≤ M) (hP : 0 ≤ volP o M) :
    M ^ 4 * Real.exp (64 * volP o M) ≤ (hostSide o M : ℝ) ∧
      (hostSide o M : ℝ) ≤ M ^ 5 * Real.exp (64 * volP o M) := by
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hc : 1 ≤ Transmission.cellSide M := Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos hM0 _)
  have hq0 : (0 : ℝ) < (Transmission.candPeriod M : ℝ) := by
    have : 0 < Transmission.candPeriod M := by
      unfold Transmission.candPeriod
      omega
    exact_mod_cast this
  have hqM : (Transmission.candPeriod M : ℝ) ≤ 200 * M := by
    have h0 : 0 ≤ M ^ (1 / 5 : ℝ) := Real.rpow_nonneg hM0.le _
    have h1 : M ^ (1 / 5 : ℝ) ≤ M := by
      calc M ^ (1 / 5 : ℝ) ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
        _ = M := Real.rpow_one M
    have h2 : ((⌈M ^ (1 / 5 : ℝ)⌉₊ : ℕ) : ℝ) < M ^ (1 / 5 : ℝ) + 1 := Nat.ceil_lt_add_one h0
    unfold Transmission.candPeriod Transmission.cellSide
    push_cast
    linarith
  have hL : (hostSide o M : ℝ) = (Transmission.candPeriod M : ℝ) *
      ((⌈M ^ 4 * Real.exp (64 * volP o M) / (Transmission.candPeriod M : ℝ)⌉₊ : ℕ) : ℝ) := by
    unfold hostSide
    push_cast
    rfl
  have hX0 : 0 < M ^ 4 * Real.exp (64 * volP o M) := by positivity
  have hXlow : M ^ 4 ≤ M ^ 4 * Real.exp (64 * volP o M) :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by linarith))
  rw [hL, show M ^ 5 * Real.exp (64 * volP o M) =
    M * (M ^ 4 * Real.exp (64 * volP o M)) by ring]
  generalize M ^ 4 * Real.exp (64 * volP o M) = X at hX0 hXlow ⊢
  generalize (Transmission.candPeriod M : ℝ) = q at hq0 hqM ⊢
  have h1 : X / q ≤ (⌈X / q⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈X / q⌉₊ : ℝ) < X / q + 1 := Nat.ceil_lt_add_one (div_nonneg hX0.le hq0.le)
  refine ⟨?_, ?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hq0).1 h1
  · have h3 : q * (⌈X / q⌉₊ : ℝ) ≤ q * (X / q + 1) := mul_le_mul_of_nonneg_left h2.le hq0.le
    have h4 : q * (X / q + 1) = X + q := by field_simp
    have hM3 : (512 : ℝ) ≤ M ^ 3 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hM 3)
    have h6 : 512 * M ≤ X := by
      refine le_trans ?_ hXlow
      calc 512 * M ≤ M ^ 3 * M := mul_le_mul_of_nonneg_right hM3 hM0.le
        _ = M ^ 4 := by ring
    have h5 : 200 * M ≤ (M - 1) * X :=
      calc 200 * M ≤ 7 * (512 * M) := by linarith
        _ ≤ (M - 1) * X := mul_le_mul (by linarith) h6 (by positivity) (by linarith)
    have h7 : M * X = (M - 1) * X + X := by ring
    linarith

/-- The rows of §48.2 [win:row] at the spectral side: energies, side, sizes, the window of the
continuation theorem, the volume row, the row length (48.4) [win:stop] and the field row. -/
theorem spectralEntry_rows {κ a cκ Cκ ηin cvol C εi Cs : ℝ} (hκ : 0 < κ) (ha : 0 < a)
    (hc : 0 < cκ ∧ cκ ≤ Cκ) (hη : 0 < ηin) (hv : 0 < cvol) (hC : 0 ≤ C) (hεi : 0 ≤ εi)
    (hCs : 0 ≤ Cs) :
    ∃ b₂ : ℝ, 0 < b₂ ∧ ∀ b : ℝ, 0 < b → b ≤ b₂ → ∃ M₀ : ℝ, 1 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
    ∀ E ∈ bulk κ, ∀ u ∈ energyWindow M a E,
    |u| ≤ 4 - κ / 2 ∧ |u - E| ≤ 2 * (a + 1) / scale M E ∧
    M ^ 4 * Real.exp (64 * b * scale M E) ≤ (hostSide (.spectral b E) M : ℝ) ∧
    (hostSide (.spectral b E) M : ℝ) ≤ M ^ (5 : ℝ) * Real.exp (64 * b * scale M E) ∧
    ∀ Y : ℝ, cκ ≤ Y → cκ * height M u ≤ Y → Y ≤ Cκ * height M u →
    ∀ (L : ℕ) [NeZero L], L = hostSide (.spectral b E) M →
    ∀ γ T : ℝ, γ = Y / trialMassOf (.spectral b E) M → T = obsTime (.spectral b E) M Y →
      0 < γ ∧ γ ≤ 1 ∧ 1 / γ ≤ (L : ℝ) ^ 2 ∧ pVol L ≤ cvol / γ ∧
      ellAt (1 / γ) T ≤ ((L : ℝ) ^ 2) ^ (3 / 8 + 1 / 100 : ℝ) ∧
      ∀ j : ℝ, 2 * Real.log M ≤ j → j ≤ Cκ * lastTime M → Window L 1 ηin (1 / γ) j T ∧
      max Y Y⁻¹ * fieldEnv C εi j Cs (pVol L) (1 / γ) (T - j) ≤
        ((L : ℝ) ^ 2) ^ (1 / 100 : ℝ) := by
  obtain ⟨A, Mw, hA, -, hw⟩ := scale_window_comparable ha
  obtain ⟨Mb, -, hsub⟩ := energyWindow_subset_bulk hκ ha
  obtain ⟨hcκ, hcC⟩ := hc
  have hCκ : 0 < Cκ := hcκ.trans_le hcC
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hCA : 0 < Cκ * A := mul_pos hCκ hA0
  refine ⟨cvol / (512 * (Cκ * A)), by positivity, fun b hb hbb => ?_⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 1 + 1 / ηin + 4 * (C * εi) := ⟨_, rfl⟩
  have hCε : 0 ≤ C * εi := mul_nonneg hC hεi
  have hηi : 0 < 1 / ηin := one_div_pos.2 hη
  have hD0 : 0 < D := by rw [hD]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (min (b / (4 * (C + 1))) (cvol / (40 * (Cκ * A))))
      (1 / (2 * (Cκ * A) * (1 + (1600 * Cs) ^ 2))) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    refine lt_min (lt_min ?_ ?_) ?_ <;> positivity
  obtain ⟨Ml, -, hlog⟩ := log_le_mul_scale hε0
  have hev : ∀ᶠ M in atTop, (Mw ≤ M ∧ Mb ≤ M ∧ Ml ≤ M) ∧ (8 ≤ M ∧ 2 / cκ ≤ M) ∧
      max 1 (max (2 * |Real.log cκ|) |Real.log Cκ|) ≤ Real.log M ∧
      (Cκ + Cκ / b * D) * (1 + Real.log M) ≤ M ^ (1 / 10 ^ 8 : ℝ) ∧
      (∀ o : Obs, 0 ≤ volP o M →
        128 * volP o M + 8 * Real.log M + 1 ≤ logVol o M ∧
          logVol o M ≤ 128 * volP o M + 8 * Real.log M + 2) ∧
      (∀ o : Obs, 0 ≤ volP o M → M / 2 ≤ trialMassOf o M ∧ trialMassOf o M ≤ M) ∧
      (∀ o : Obs, 0 ≤ volP o M → ∀ E Y : ℝ, cκ ≤ Y → Y ≤ Cκ * A * height M E →
        scale M E / (2 * (Cκ * A)) ≤ trialMassOf o M / Y ∧ trialMassOf o M / Y ≤ M / cκ) := by
    filter_upwards [eventually_ge_atTop Mw, eventually_ge_atTop Mb, eventually_ge_atTop Ml,
      eventually_ge_atTop (8 : ℝ), eventually_ge_atTop (2 / cκ),
      Real.tendsto_log_atTop.eventually_ge_atTop
        (max 1 (max (2 * |Real.log cκ|) |Real.log Cκ|)),
      spectralEntry_log_rpow (Cκ + Cκ / b * D) (by norm_num : (0 : ℝ) < 1 / 10 ^ 8),
      logVol_bounds, trialMassOf_bounds, scaleK_bounds hcκ hCA]
      with M h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, h7, h8, h9, h10⟩
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hev
  refine ⟨max M₀ 8, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun M hM E hE u hu => ?_⟩
  obtain ⟨⟨hMw, hMb, hMl⟩, ⟨hM8, hMc⟩, hΛ, hW, hvol, htm, hsK⟩ :=
    hM₀ M ((le_max_left _ _).trans hM)
  have hM0 : 0 < M := by linarith only [hM8]
  have hM1 : 1 ≤ M := by linarith only [hM8]
  have hΛ1 : 1 ≤ Real.log M := (le_max_left _ _).trans hΛ
  have hΛc : 2 * |Real.log cκ| ≤ Real.log M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hΛ)
  have hΛC : |Real.log Cκ| ≤ Real.log M := (le_max_right _ _).trans ((le_max_right _ _).trans hΛ)
  have hK0 : 0 < scale M E := (scale_bounds hM0 E).1
  have hE0 : 0 < height M E := lt_of_lt_of_le zero_lt_one (one_le_height M E)
  have hu0 : 0 < height M u := lt_of_lt_of_le zero_lt_one (one_le_height M u)
  have h1Λ : 0 < 1 + Real.log M := by linarith only [hΛ1]
  have hKlow : M / (1 + Real.log M) ≤ scale M E :=
    div_le_div_of_nonneg_left hM0.le hE0 (height_le_one_add_log hM1 E)
  have hεK : Real.log M ≤ ε * scale M E := hlog M hMl E
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = b * scale M E := ⟨_, rfl⟩
  have hvP : volP (.spectral b E) M = P := by
    rw [hPdef]
    rfl
  have hP0 : 0 ≤ P := by rw [hPdef]; exact mul_nonneg hb.le hK0.le
  have hP : 0 ≤ volP (.spectral b E) M := hvP ▸ hP0
  -- energies
  have hub : u ∈ bulk (κ / 2) := hsub M hMb E hE hu
  have huκ : |u| ≤ 4 - κ / 2 := abs_le.2 ⟨by linarith only [hub.1], hub.2⟩
  have huE : |u - E| ≤ a / scale M E :=
    abs_le.2 ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
  have huE' : |u - E| ≤ 2 * (a + 1) / scale M E :=
    huE.trans (div_le_div_of_nonneg_right (by linarith only [ha]) hK0.le)
  have hhu : height M u ≤ A * height M E := by
    have h := (hw M hMw E u huE').1
    unfold scale at h
    rw [div_div, div_le_div_iff_of_pos_left hM0 (mul_pos hE0 hA0) hu0] at h
    exact h.trans_eq (mul_comm _ _)
  -- side
  obtain ⟨hLlo, hLhi⟩ := spectralEntry_side (.spectral b E) hM8 hP
  have hexp : 64 * b * scale M E = 64 * volP (.spectral b E) M := by
    rw [hvP, hPdef]
    ring
  refine ⟨huκ, huE', by rw [hexp]; exact hLlo, ?_, fun Y hY1 hY2 hY3 L _ hL γ T hγ hT => ?_⟩
  · have h5 : M ^ (5 : ℝ) = M ^ 5 := by exact_mod_cast Real.rpow_natCast M 5
    rw [hexp, h5]
    exact hLhi
  subst hγ hT
  have hLlo' : M ^ 4 * Real.exp (64 * P) ≤ (L : ℝ) := by
    rw [hL, ← hvP]
    exact hLlo
  have hL0 : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (by positivity) hLlo'
  have hlogL : 4 * Real.log M + 64 * P ≤ Real.log L := by
    have h := Real.log_le_log (by positivity) hLlo'
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at h
    exact_mod_cast h
  have hlogL0 : 0 ≤ Real.log L := by linarith only [hlogL, hΛ1, hP0]
  have hpL : pVol L = logVol (.spectral b E) M := by
    unfold pVol logVol hostVol
    rw [← hL]
    push_cast
    rfl
  have hp2 : pVol L = 1 + 2 * Real.log L := by
    unfold pVol
    rw [Real.log_pow]
    push_cast
    rfl
  obtain ⟨hvlo, hvhi⟩ := hvol (.spectral b E) hP
  rw [hvP, ← hpL] at hvlo hvhi
  obtain ⟨htlo, hthi⟩ := htm (.spectral b E) hP
  -- the trial mass and the scale `K = 𝔪/Y`
  have hY0 : 0 < Y := hcκ.trans_le hY1
  have hYE : Y ≤ Cκ * A * height M E := by
    refine hY3.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hhu hCκ.le
  obtain ⟨hKlo, hKhi⟩ := hsK (.spectral b E) hP E Y hY1 hYE
  have hη0 : 0 < excessVar (.spectral b E) M := by
    change 0 < ((hostVol (.spectral b E) M : ℕ) : ℝ) ^ (-(3 / 4) : ℝ)
    refine Real.rpow_pos_of_pos ?_ _
    unfold hostVol
    rw [← hL]
    push_cast
    positivity
  have hlogη : -Real.log (excessVar (.spectral b E) M) = 3 / 2 * Real.log L := by
    rw [neg_log_excessVar_spectral b E hM0, ← hL]
  have htm0 : 0 < trialMassOf (.spectral b E) M := lt_of_lt_of_le (half_pos hM0) htlo
  have hT : obsTime (.spectral b E) M Y =
      3 / 2 * Real.log L - Real.log (trialMassOf (.spectral b E) M) - Real.log Y := by
    unfold obsTime
    rw [one_div, Real.log_inv, Real.log_mul (mul_pos htm0 hY0).ne' hη0.ne',
      Real.log_mul htm0.ne' hY0.ne', ← hlogη]
    ring
  generalize obsTime (.spectral b E) M Y = T at hT ⊢
  generalize trialMassOf (.spectral b E) M = tm at htlo hthi hKlo hKhi htm0 hT ⊢
  rw [one_div_div]
  -- the lower bound `K ≥ 1 + (1600 C_s)^2`
  have hKbig : 1 + (1600 * Cs) ^ 2 ≤ tm / Y := by
    refine le_trans ?_ hKlo
    rw [le_div_iff₀ (by positivity)]
    have h := hεK.trans (mul_le_mul_of_nonneg_right
      (show ε ≤ 1 / (2 * (Cκ * A) * (1 + (1600 * Cs) ^ 2)) by rw [hε]; exact min_le_right _ _)
      hK0.le)
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at h
    have h' := mul_le_mul_of_nonneg_right hΛ1
      (show 0 ≤ 2 * (Cκ * A) * (1 + (1600 * Cs) ^ 2) by positivity)
    linarith only [h, h']
  have hK1 : 1 ≤ tm / Y := le_trans (le_add_of_nonneg_right (sq_nonneg _)) hKbig
  have hK0' : 0 < tm / Y := zero_lt_one.trans_le hK1
  -- the coefficient `b` and the logarithm
  have hΛP : (C + 1) * Real.log M ≤ P / 4 := by
    have h := hεK.trans (mul_le_mul_of_nonneg_right
      (show ε ≤ b / (4 * (C + 1)) by
        rw [hε]; exact (min_le_left _ _).trans (min_le_left _ _)) hK0.le)
    calc (C + 1) * Real.log M ≤ (C + 1) * (b / (4 * (C + 1)) * scale M E) :=
          mul_le_mul_of_nonneg_left h (by linarith only [hC])
      _ = P / 4 := by
          rw [hPdef]
          field_simp
  have hCΛ : C ≤ C * Real.log M := le_mul_of_one_le_right hC hΛ1
  have hΛC1 : Real.log M + C ≤ P / 4 := by linarith only [hΛP, hCΛ]
  have hΛleP : Real.log M ≤ P := by linarith only [hΛC1, hC, hP0]
  -- the volume row
  have hvolrow : pVol L ≤ cvol * (tm / Y) := by
    have h1 : 128 * P ≤ cvol / (4 * (Cκ * A)) * scale M E := by
      calc 128 * P = 128 * (b * scale M E) := by rw [hPdef]
        _ ≤ 128 * (cvol / (512 * (Cκ * A)) * scale M E) := by gcongr
        _ = cvol / (4 * (Cκ * A)) * scale M E := by ring
    have h2 : 8 * Real.log M + 2 ≤ cvol / (4 * (Cκ * A)) * scale M E := by
      have h := hεK.trans (mul_le_mul_of_nonneg_right
        (show ε ≤ cvol / (40 * (Cκ * A)) by
          rw [hε]; exact (min_le_left _ _).trans (min_le_right _ _)) hK0.le)
      calc 8 * Real.log M + 2 ≤ 10 * Real.log M := by linarith only [hΛ1]
        _ ≤ 10 * (cvol / (40 * (Cκ * A)) * scale M E) := by gcongr
        _ = cvol / (4 * (Cκ * A)) * scale M E := by ring
    calc pVol L ≤ cvol / (4 * (Cκ * A)) * scale M E + cvol / (4 * (Cκ * A)) * scale M E := by
          linarith only [hvhi, h1, h2]
      _ = cvol * (scale M E / (2 * (Cκ * A))) := by ring
      _ ≤ cvol * (tm / Y) := mul_le_mul_of_nonneg_left hKlo hv.le
  -- logarithms of the height and of the trial mass
  have hlogtm : Real.log tm ≤ Real.log M := Real.log_le_log htm0 hthi
  have hlogcκ : -(Real.log M / 2) ≤ Real.log Y := by
    have h1 := Real.log_le_log hcκ hY1
    have h2 := neg_abs_le (Real.log cκ)
    linarith only [h1, h2, hΛc]
  have hYΛ : Y ≤ Cκ * (1 + Real.log M) :=
    hY3.trans (mul_le_mul_of_nonneg_left (height_le_one_add_log hM1 u) hCκ.le)
  have hlogY : Real.log Y ≤ Real.log Cκ + Real.log M := by
    have h1 := Real.log_le_log hY0 hYΛ
    rw [Real.log_mul hCκ.ne' h1Λ.ne'] at h1
    have h2 := Real.log_le_sub_one_of_pos h1Λ
    have h3 : Real.log (1 + Real.log M) ≤ Real.log M := by linarith only [h2]
    linarith only [h1, h3]
  -- the row length
  have hkey : 1 / 2 * Real.log tm - 3 / 2 * Real.log Y ≤ 1 / 50 * Real.log L := by
    linarith only [hlogtm, hlogcκ, hlogL, hΛleP, hΛ1]
  have hrow : tm / Y * Real.exp (T / 2) =
      Real.exp (1 / 2 * Real.log tm - 3 / 2 * Real.log Y + 3 / 4 * Real.log L) := by
    conv_lhs => rw [← Real.exp_log hK0', ← Real.exp_add]
    rw [Real.log_div htm0.ne' hY0.ne', hT]
    ring_nf
  have hsqrtM : M ≤ (L : ℝ) := by
    refine le_trans ?_ hLlo'
    calc M = M ^ 1 * 1 := by ring
      _ ≤ M ^ 4 * Real.exp (64 * P) := by
          refine mul_le_mul (pow_le_pow_right₀ hM1 (by norm_num))
            (Real.one_le_exp (by linarith only [hP0])) zero_le_one (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_, fun j hj1 hj2 => ?_⟩
  · exact div_pos hY0 htm0
  · exact (div_le_one htm0).2 (by simpa using (one_le_div hY0).1 hK1)
  · refine hKhi.trans ?_
    have h1 : M / cκ ≤ M * M := by
      rw [div_le_iff₀ hcκ]
      have h2 : 2 ≤ M * cκ := (div_le_iff₀ hcκ).1 hMc
      calc M = M * 1 := (mul_one M).symm
        _ ≤ M * (M * cκ) :=
            mul_le_mul_of_nonneg_left (le_trans one_le_two h2) hM0.le
        _ = M * M * cκ := by ring
    calc M / cκ ≤ M * M := h1
      _ ≤ (L : ℝ) * (L : ℝ) := mul_le_mul hsqrtM hsqrtM hM0.le hL0.le
      _ = (L : ℝ) ^ 2 := by ring
  · rw [div_div_eq_mul_div, mul_div_assoc]
    exact hvolrow
  · unfold ellAt
    rw [hrow, Real.rpow_def_of_pos (pow_pos hL0 2), Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    push_cast
    linarith only [hkey]
  -- the time window
  have hj0 : 0 ≤ j := by linarith only [hj1, hΛ1]
  rw [spectralEntry_lastTime hM0] at hj2
  have hjD : j * D ≤ P := by
    refine le_of_mul_le_mul_right ?_ h1Λ
    have hW' : Cκ / b * D * (1 + Real.log M) ≤ M ^ (1 / 10 ^ 8 : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCκ.le) h1Λ.le) hW
    have hsplit : M ^ (1 - 1 / 10 ^ 8 : ℝ) * M ^ (1 / 10 ^ 8 : ℝ) = M := by
      rw [← Real.rpow_add hM0, sub_add_cancel, Real.rpow_one]
    have hKM : M ≤ scale M E * (1 + Real.log M) := (div_le_iff₀ h1Λ).1 hKlow
    calc j * D * (1 + Real.log M)
        ≤ Cκ * M ^ (1 - 1 / 10 ^ 8 : ℝ) * D * (1 + Real.log M) := by gcongr
      _ = b * (M ^ (1 - 1 / 10 ^ 8 : ℝ) * (Cκ / b * D * (1 + Real.log M))) := by
          field_simp
      _ ≤ b * (M ^ (1 - 1 / 10 ^ 8 : ℝ) * M ^ (1 / 10 ^ 8 : ℝ)) := by gcongr
      _ = b * M := by rw [hsplit]
      _ ≤ b * (scale M E * (1 + Real.log M)) := by gcongr
      _ = P * (1 + Real.log M) := by rw [hPdef]; ring
  have hDj : j ≤ j * D := by
    refine le_mul_of_one_le_right hj0 ?_
    rw [hD]
    linarith only [hηi, hCε]
  have hjP : j ≤ P := hDj.trans hjD
  have hjη : j ≤ ηin * P := by
    have h1 : j * (1 / ηin) ≤ P := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hj0) hjD
      rw [hD]
      linarith only [hCε]
    calc j = ηin * (j * (1 / ηin)) := by field_simp
      _ ≤ ηin * P := mul_le_mul_of_nonneg_left h1 hη.le
  have hjC : C * εi * j ≤ P / 4 := by
    have h1 : j * (4 * (C * εi)) ≤ P := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hj0) hjD
      rw [hD]
      linarith only [hηi]
    linarith only [h1]
  have hPp : P ≤ pVol L := by linarith only [hvlo, hΛ1, hP0]
  have hTlo : 96 * P ≤ T := by
    have h1 := le_abs_self (Real.log Cκ)
    linarith only [h1, hT, hlogL, hlogtm, hlogY, hΛC, hΛ1]
  have hTlog : T ≤ 3 / 2 * Real.log L := by
    have h1 : 1 ≤ tm * Y := by
      have h2 : 2 ≤ M * cκ := (div_le_iff₀ hcκ).1 hMc
      have h3 := mul_le_mul htlo hY1 hcκ.le htm0.le
      linarith only [h2, h3]
    have h4 := Real.log_nonneg h1
    rw [Real.log_mul htm0.ne' hY0.ne'] at h4
    linarith only [h4, hT]
  have hjT : j ≤ T := by linarith only [hjP, hTlo, hP0]
  have hTp : T ≤ pVol L := by linarith only [hTlog, hp2, hlogL0]
  have hwin : tm / Y * Real.exp (T / 2) ≤ (L : ℝ) := by
    rw [hrow]
    conv_rhs => rw [← Real.exp_log hL0]
    exact Real.exp_le_exp.2 (by linarith only [hkey, hlogL0])
  refine ⟨⟨?_, hjT, hTp, hjη.trans (mul_le_mul_of_nonneg_left hPp hη.le), hwin⟩, ?_⟩
  · rw [one_mul, Real.log_div htm0.ne' hY0.ne']
    linarith only [hlogtm, hlogcκ, hj1, hΛ1]
  -- the field row
  have hsq : 1600 * Cs ≤ Real.sqrt (tm / Y) := Real.le_sqrt_of_sq_le (by linarith)
  have hsq0 : 0 < Real.sqrt (tm / Y) := Real.sqrt_pos.2 hK0'
  have hgap0 : 0 ≤ 1 + (T - j) := by linarith only [hjT]
  have hgap : 1 + (T - j) ≤ pVol L := by linarith only [hTlog, hp2, hj0, hlogL0]
  have hp0 : 0 ≤ pVol L := hP0.trans hPp
  have hb1 : Real.sqrt ((1 + (T - j)) * pVol L / (tm / Y)) ≤ pVol L / Real.sqrt (tm / Y) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [div_pow, Real.sq_sqrt hK0'.le, sq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hgap hp0) hK0'.le
  have hb2 : (1 + (T - j)) / Real.sqrt (tm / Y) ≤ pVol L / Real.sqrt (tm / Y) :=
    div_le_div_of_nonneg_right hgap hsq0.le
  have hbr : Cs * (Real.sqrt ((1 + (T - j)) * pVol L / (tm / Y)) +
      (1 + (T - j)) / Real.sqrt (tm / Y)) ≤ pVol L / 800 := by
    calc _ ≤ Cs * (2 * (pVol L / Real.sqrt (tm / Y))) :=
          mul_le_mul_of_nonneg_left (by linarith only [hb1, hb2]) hCs
      _ ≤ pVol L / 800 := by
          rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hsq0 (by norm_num)]
          have := mul_le_mul_of_nonneg_left hsq hp0
          linarith only [this]
  have hmax : max Y Y⁻¹ ≤ Real.exp (Real.log M) := by
    rw [Real.exp_log hM0]
    refine max_le ?_ ?_
    · have h1 : Cκ * (1 + Real.log M) ≤ M ^ (1 / 10 ^ 8 : ℝ) := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ h1Λ.le) hW
        exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hCκ.le hb.le) hD0.le)
      have h2 : M ^ (1 / 10 ^ 8 : ℝ) ≤ M := by
        calc M ^ (1 / 10 ^ 8 : ℝ) ≤ M ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
          _ = M := Real.rpow_one M
      exact hYΛ.trans (h1.trans h2)
    · have h1 : cκ⁻¹ ≤ M := by
        refine le_trans ?_ hMc
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right one_le_two hcκ.le
      exact (inv_anti₀ hcκ hY1).trans h1
  calc max Y Y⁻¹ * fieldEnv C εi j Cs (pVol L) (tm / Y) (T - j)
      ≤ Real.exp (Real.log M) * fieldEnv C εi j Cs (pVol L) (tm / Y) (T - j) :=
        mul_le_mul_of_nonneg_right hmax (Real.exp_pos _).le
    _ = Real.exp (Real.log M + (C * (1 + εi * j) +
          Cs * (Real.sqrt ((1 + (T - j)) * pVol L / (tm / Y)) +
            (1 + (T - j)) / Real.sqrt (tm / Y)))) := by
        unfold fieldEnv
        rw [← Real.exp_add]
    _ ≤ ((L : ℝ) ^ 2) ^ (1 / 100 : ℝ) := by
        rw [Real.rpow_def_of_pos (pow_pos hL0 2), Real.log_pow]
        refine Real.exp_le_exp.2 ?_
        push_cast
        linarith only [hΛC1, hjC, hbr, hp2, hlogL, hΛ1, hP0]

end Anderson2D
