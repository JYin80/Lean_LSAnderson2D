module

public import Anderson2D.Stage.FixedShiftLine
public import Anderson2D.Stage.UnitFrame

/-!
# Scales of the fixed-shift argument

§14.3 of Proposition 8 [wa:prop]: the powers of `𝔟` and the logarithms, and the numerical record of
the fixed-shift argument over a frame.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

section Scale

/-- The exponent `θ = 4·10⁻¹⁸` of the scale `Θ = 𝔟^θ`. -/
def fixed_θ : ℝ := 4e-18

/-- The powers of `𝔟` and logarithms used by the fixed-shift argument: `Θ` dominates every
constant and one logarithm, and high powers of `Θ` are below the powers of `𝔟` of §14.3. -/
structure fixed_Size (K 𝔪 𝔟 Θ : ℝ) : Prop where
  /-- The disorder parameter dominates the constants. -/
  h𝔪 : K ≤ 𝔪
  /-- The disorder parameter is at least two. -/
  h2 : 2 ≤ 𝔪
  /-- The base scale exceeds one. -/
  h𝔟 : 1 < 𝔟
  /-- `Θ` dominates the constants and one logarithm. -/
  log : K + K * Real.log 𝔪 ≤ Θ
  /-- `Θ` is at most the disorder parameter. -/
  le : Θ ≤ 𝔪
  /-- Every negative power `𝔟^{−e}`, `e ≥ 10⁻¹⁴`, is below `Θ^{−2000}`. -/
  neg : ∀ e : ℝ, 1e-14 ≤ e → 𝔟 ^ (-e) ≤ (Θ ^ 2000)⁻¹
  /-- `Θ^{4000}` is below the passive factor `𝔟^a`. -/
  pos : Θ ^ 4000 ≤ 𝔟 ^ aExp

/-- The scale `Θ = 𝔟^θ` has the properties `fixed_Size` for large `𝔪`. -/
theorem fixed_size (Ab K : ℝ) (hAb : 1 ≤ Ab) (hK : 0 ≤ K) : ∀ᶠ 𝔪 : ℝ in atTop, ∀ 𝔟 : ℝ,
    0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab → fixed_Size K 𝔪 𝔟 (𝔟 ^ fixed_θ) := by
  have hθ : (0 : ℝ) < fixed_θ := by norm_num [fixed_θ]
  have hAb0 : 0 < Ab := by linarith
  obtain ⟨M, hM1, hM⟩ := stb_log_large (K0 := K) (K1 := K * Ab) (K2 := 1) (e := fixed_θ) hK
    (by positivity) one_pos hθ
  filter_upwards [eventually_ge_atTop (M ^ Ab), eventually_ge_atTop K,
    eventually_ge_atTop (2 : ℝ)] with 𝔪 h1 h2 h3 𝔟 h𝔟0 h𝔟2 h𝔪𝔟
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hM𝔟 : M ≤ 𝔟 :=
    (Real.rpow_le_rpow_iff (by linarith) h𝔟0.le hAb0).1 (h1.trans h𝔪𝔟)
  have h𝔟1 : 1 < 𝔟 := by
    by_contra h0
    have := Real.rpow_le_one h𝔟0.le (not_lt.1 h0) hAb0.le
    linarith
  have hlog : Real.log 𝔪 ≤ Ab * Real.log 𝔟 := by
    have := Real.log_le_log h𝔪0 h𝔪𝔟
    rwa [Real.log_rpow h𝔟0] at this
  have hpow : ∀ q : ℕ, (𝔟 ^ fixed_θ) ^ q = 𝔟 ^ (fixed_θ * q) := fun q => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟0.le]
  refine ⟨h2, h3, h𝔟1, ?_, ?_, fun e he => ?_, ?_⟩
  · have h4 := hM 𝔟 hM𝔟
    rw [div_one] at h4
    refine le_trans ?_ h4
    rw [mul_assoc]
    gcongr
  · calc 𝔟 ^ fixed_θ ≤ (𝔪 ^ 2) ^ fixed_θ := by
          refine Real.rpow_le_rpow h𝔟0.le (h𝔟2.trans ?_) hθ.le
          nlinarith
      _ = 𝔪 ^ (2 * fixed_θ) := by
          rw [← Real.rpow_natCast 𝔪 2, ← Real.rpow_mul h𝔪0.le]; norm_num
      _ ≤ 𝔪 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [fixed_θ])
      _ = 𝔪 := Real.rpow_one 𝔪
  · rw [hpow, ← Real.rpow_neg h𝔟0.le]
    refine Real.rpow_le_rpow_of_exponent_le h𝔟1.le (neg_le_neg (le_trans ?_ he))
    norm_num [fixed_θ]
  · rw [hpow]
    refine Real.rpow_le_rpow_of_exponent_le h𝔟1.le ?_
    norm_num [fixed_θ, aExp]

/-- `n⁴ ≤ 2ⁿ` for `n ≥ 16`. -/
private theorem fs_pow4 (n : ℕ) (hn : 16 ≤ n) : n ^ 4 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : (n + 1) ^ 4 ≤ 2 * n ^ 4 := by
      have h2 : 16 * (n + 1) ≤ 17 * n := by omega
      have h3 := Nat.pow_le_pow_left h2 4
      rw [mul_pow, mul_pow] at h3
      have h4 : 17 ^ 4 ≤ 2 * 16 ^ 4 := by norm_num
      have h5 := Nat.mul_le_mul_right (n ^ 4) h4
      have h6 : 16 ^ 4 * (n + 1) ^ 4 ≤ 16 ^ 4 * (2 * n ^ 4) := by linarith
      exact Nat.le_of_mul_le_mul_left h6 (by norm_num)
    rw [pow_succ 2 n]
    omega

/-- A dyadic number at most `(l²)⁴` has exponent at most `l²`. -/
private theorem fs_zpow {l : ℕ} (hl : 16 ≤ l) {e : ℤ} (h : (2 : ℝ) ^ e ≤ ((l : ℝ) ^ 2) ^ 4) :
    e ≤ (l : ℤ) ^ 2 := by
  by_contra hc
  have h1 : ((l ^ 2 : ℕ) : ℤ) < e := by push_cast; omega
  have h2 : (2 : ℝ) ^ ((l ^ 2 : ℕ) : ℤ) < 2 ^ e := zpow_lt_zpow_right₀ one_lt_two h1
  rw [zpow_natCast] at h2
  have h3 : ((l ^ 2) ^ 4 : ℕ) ≤ 2 ^ (l ^ 2) := fs_pow4 _ (by nlinarith)
  have h4 : ((l : ℝ) ^ 2) ^ 4 ≤ 2 ^ (l ^ 2) := by exact_mod_cast h3
  linarith

/-- `2^{⌈cΛ⌉} ≥ 𝔪^{q}` when `q ≤ c/2`. -/
private theorem fs_two_pow {𝔪 c : ℝ} (h𝔪 : 1 ≤ 𝔪) {q : ℕ} (hq : (q : ℝ) ≤ c / 2) :
    𝔪 ^ q ≤ 2 ^ ⌈c * Real.log 𝔪⌉₊ := by
  have h0 : 0 < 𝔪 := by linarith
  have hl := Real.log_nonneg h𝔪
  have h1 := Nat.le_ceil (c * Real.log 𝔪)
  have h2 := Real.log_two_gt_d9
  have h3 : (q : ℝ) * Real.log 𝔪 ≤ c / 2 * Real.log 𝔪 := by gcongr
  have h4 : (0 : ℝ) ≤ ⌈c * Real.log 𝔪⌉₊ := Nat.cast_nonneg _
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  nlinarith

variable {l n : ℕ}

/-- The side bounds of the frame in the form used below: `𝔪^{64} ≤ l²`. -/
private theorem fs_side {𝔪 : ℝ} (h𝔪 : 2 ≤ 𝔪) (hl : 𝔪 ^ 32 ≤ (l : ℝ)) :
    𝔪 ^ 64 ≤ (l : ℝ) ^ 2 ∧ 16 ≤ l := by
  constructor
  · have := pow_le_pow_left₀ (by positivity) hl 2
    rwa [← pow_mul] at this
  · have h1 : (2 : ℝ) ^ 32 ≤ 𝔪 ^ 32 := pow_le_pow_left₀ (by norm_num) h𝔪 32
    have h2 : (16 : ℝ) ≤ l := le_trans (by norm_num) (h1.trans hl)
    exact_mod_cast h2

/-- The depth `R = ⌈200 log 𝔪⌉` of the dyadic atoms of the tests. -/
def fixed_R (𝔪 : ℝ) : ℕ := ⌈200 * Real.log 𝔪⌉₊

/-- The rate `(l²)^{−3}` of the remainders and of the second-order sums. -/
def fixed_ϖ (l : ℕ) : ℝ := ((l : ℝ) ^ 2) ^ (-(3 : ℝ))

/-- The least shift `β_{s_w}/2`. -/
def fixed_lo (m : ℂ) (𝔪 : ℝ) : ℝ := m.im ^ 2 * remVar (1 / 𝔪) (60 * Real.log 𝔪) / 2

/-- The remaining variance on `[0, 60 log 𝔪]`. -/
private theorem fs_rem {𝔪 s : ℝ} (h𝔪 : 1 ≤ 𝔪) (hs : s ≤ 60 * Real.log 𝔪) :
    (remVar (1 / 𝔪) s)⁻¹ ≤ 𝔪 ^ 61 := by
  have h0 : 0 < 𝔪 := by linarith
  have he : Real.exp s ≤ 𝔪 ^ 60 := by
    refine (Real.exp_le_exp.2 hs).trans_eq ?_
    rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log h0]
  have e : (remVar (1 / 𝔪) s)⁻¹ = 𝔪 * Real.exp s := by
    simp only [remVar, Real.exp_neg]; field_simp
  rw [e]
  calc 𝔪 * Real.exp s ≤ 𝔪 * 𝔪 ^ 60 := by gcongr
    _ = 𝔪 ^ 61 := by ring

/-- The numerical record of the fixed-shift argument over a frame, at `W = l²`,
`ϖ = tol = (l²)^{−3}` and `R = ⌈200 log 𝔪⌉`. -/
theorem fixed_env {c₀ C₀ L₀ aρ Cp CP K 𝔪 𝔟 Θ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hL₀ : 1 ≤ L₀)
    (haρ : 19 ≤ aρ) (hCp : 1 ≤ Cp) (hCP : 0 ≤ CP) (h : fixed_Size K 𝔪 𝔟 Θ)
    (hK1 : 10 ^ 6 * (Real.exp (2 * L₀) * (Cp * ((1 + CP) * (1 + fixed_CW)))) ≤ K)
    (hK2 : 2 * C₀ ≤ K) (hK3 : 1 / c₀ ≤ K) (hK4 : 10 ^ 6 ≤ K)
    (hl : 𝔪 ^ 32 ≤ (l : ℝ)) {m : ℂ} (hYlo : c₀ ≤ m.im) (hYhi : m.im ≤ C₀ * (2 + Real.log 𝔪))
    (hre : |m.re| ≤ C₀) {g : GridNodes n} {N : ℕ} {k : ℕ → ℕ} {s₀ : ℝ}
    (hdiv : IsStageDiv g L₀ s₀ (60 * Real.log 𝔪) N k) :
    fixed_Env 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g k N l L₀ Θ ((l : ℝ) ^ 2) (fixed_ϖ l) (fixed_ϖ l) Cp CP
      (fixed_lo m 𝔪) (𝔪 ^ (200 : ℝ)) (fixed_R 𝔪) := by
  obtain ⟨hL64, hl16⟩ := fs_side h.h2 hl
  set L : ℝ := (l : ℝ) ^ 2 with hLd
  have h𝔪2 := h.h2
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hΛ : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hK0 : 0 < K := by linarith
  have hKΘ : K ≤ Θ := (le_add_of_nonneg_right (by positivity)).trans h.log
  have hΘ0 : 0 < Θ := by linarith
  have hΘ1 : 1 ≤ Θ := by linarith
  have hΘ𝔪 := h.le
  have h𝔪L : 𝔪 ≤ L := (le_self_pow₀ h𝔪1 (by norm_num)).trans hL64
  have hp : ∀ q : ℕ, q ≤ 64 → 𝔪 ^ q ≤ L := fun q hq => (pow_le_pow_right₀ h𝔪1 hq).trans hL64
  have hL1 : 1 ≤ L := h𝔪1.trans h𝔪L
  have hL0 : 0 < L := by linarith
  have hYΘ : m.im ≤ Θ := by
    refine hYhi.trans (le_trans ?_ h.log)
    nlinarith
  have hYi : 1 / m.im ≤ K := (one_div_le_one_div_of_le hc₀ hYlo).trans hK3
  have hYi𝔪 : (m.im)⁻¹ ≤ 𝔪 := by rw [← one_div]; exact hYi.trans h.h𝔪
  have hϖ0 : 0 < fixed_ϖ l := Real.rpow_pos_of_pos hL0 _
  have hϖe : fixed_ϖ l = (L ^ 3)⁻¹ := by
    rw [fixed_ϖ, Real.rpow_neg hL0.le, ← Real.rpow_natCast]; norm_num
  have hrv : ∀ s, 0 < remVar (1 / 𝔪) s := fun s => mul_pos (one_div_pos.2 h𝔪0) (Real.exp_pos _)
  have hvlo : (𝔪 ^ 64)⁻¹ ≤ fixed_lo m 𝔪 := by
    have h1 := fs_rem h𝔪1 (le_refl (60 * Real.log 𝔪))
    have h2 := hrv (60 * Real.log 𝔪)
    rw [inv_le_comm₀ h2 (by positivity)] at h1
    have h3 : 𝔪⁻¹ ≤ m.im := by rw [inv_le_comm₀ h𝔪0 hY]; exact hYi𝔪
    have h4 : (𝔪⁻¹) ^ 2 ≤ m.im ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
    have h5 : 𝔪⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ h𝔪0 (by norm_num)]; linarith
    calc (𝔪 ^ 64)⁻¹ = (𝔪⁻¹) ^ 2 * (𝔪 ^ 61)⁻¹ * 𝔪⁻¹ := by
          rw [← inv_pow, ← inv_pow]; ring
      _ ≤ m.im ^ 2 * remVar (1 / 𝔪) (60 * Real.log 𝔪) * (1 / 2) := by gcongr
      _ = fixed_lo m 𝔪 := by unfold fixed_lo; ring
  have h200 : 𝔪 ^ (200 : ℝ) = 𝔪 ^ 200 := by
    rw [← Real.rpow_natCast]; norm_num
  have hlo0 : 0 < fixed_lo m 𝔪 := (by positivity : (0 : ℝ) < (𝔪 ^ 64)⁻¹).trans_le hvlo
  have hdyad : ∃ q : ℕ, 𝔪 ^ (200 : ℝ) < fixed_lo m 𝔪 * 2 ^ (q + 1) ∧ 1024 * (q : ℝ) ≤ Θ ∧
      2048 * Θ ≤ 𝔪 ^ (200 : ℝ) := by
    refine ⟨⌈800 * Real.log 𝔪⌉₊, ?_, ?_, ?_⟩
    · have h1 := fs_two_pow (𝔪 := 𝔪) (c := 800) h𝔪1 (q := 400) (by norm_num)
      rw [h200]
      calc 𝔪 ^ 200 < 𝔪 ^ 200 * 𝔪 ^ 136 * 2 := by
            have : 1 ≤ 𝔪 ^ 136 := one_le_pow₀ h𝔪1
            have h3 : 0 < 𝔪 ^ 200 := by positivity
            nlinarith
        _ = (𝔪 ^ 64)⁻¹ * (𝔪 ^ 400 * 2) := by
            rw [eq_inv_mul_iff_mul_eq₀ (by positivity)]
            ring
        _ ≤ _ := by rw [pow_succ (2 : ℝ)]; gcongr
    · have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 800 * Real.log 𝔪)).le
      have h2 := h.log
      nlinarith
    · rw [h200]
      calc 2048 * Θ ≤ 2 ^ 11 * 𝔪 := by linarith
        _ ≤ 𝔪 ^ 11 * 𝔪 := by gcongr
        _ = 𝔪 ^ 12 := by ring
        _ ≤ 𝔪 ^ 200 := pow_le_pow_right₀ h𝔪1 (by norm_num)
  have hgrid : ∀ v ∈ dyadGrid (fixed_lo m 𝔪) (𝔪 ^ (200 : ℝ)), v ∈ fixed_vs l := by
    rintro v ⟨e, rfl, h1, h2⟩
    refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨e, ?_, rfl⟩)
    rw [Finset.mem_toList, Finset.mem_Icc]
    constructor
    · have h3 : (2 : ℝ) ^ (-e) ≤ ((l : ℝ) ^ 2) ^ 4 := by
        rw [_root_.zpow_neg]
        have h4 : ((2 : ℝ) ^ e)⁻¹ ≤ 𝔪 ^ 64 := by
          rw [inv_le_comm₀ (by positivity) (by positivity)]
          exact hvlo.trans h1
        exact h4.trans (hL64.trans (le_self_pow₀ hL1 (by norm_num)))
      have := fs_zpow hl16 h3
      omega
    · refine fs_zpow hl16 (h2.trans ?_)
      rw [h200]
      calc 𝔪 ^ 200 ≤ 𝔪 ^ (64 * 4) := pow_le_pow_right₀ h𝔪1 (by norm_num)
        _ = (𝔪 ^ 64) ^ 4 := pow_mul _ _ _
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hL64 4
  have hNt : ∀ i ≤ k N, gridTime g i ≤ 60 * Real.log 𝔪 := fun i hi =>
    (stb_time_mono g hi).trans_eq hdiv.2.2.2.1
  have hβinv : ∀ i ≤ k N, (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i))⁻¹ ≤ 𝔪 ^ 63 := by
    intro i hi
    rw [mul_inv, ← inv_pow]
    calc (m.im)⁻¹ ^ 2 * (remVar (1 / 𝔪) (gridTime g i))⁻¹ ≤ 𝔪 ^ 2 * 𝔪 ^ 61 := by
          have := fs_rem h𝔪1 (hNt i hi)
          have := (hrv (gridTime g i)).le
          gcongr
      _ = 𝔪 ^ 63 := by ring
  refine ⟨hdiv.1, hdiv.2.1, h𝔪1, h.h𝔟, Real.rpow_pos_of_pos hL0 _, hL₀, hdiv.2.2.2.2, hCp, hCP,
    hK1.trans hKΘ, hYΘ, ?_, ?_, hYΘ.trans (hΘ𝔪.trans h𝔪L), le_rfl, ?_, ?_, ?_, ⟨hϖ0.le, hϖ0.le⟩,
    ⟨?_, ?_, ?_⟩, ⟨hlo0, by positivity⟩, hdyad, hgrid, ?_⟩
  · calc (1 : ℝ) = 1 / m.im * m.im := by field_simp
      _ ≤ Θ * m.im := by gcongr; exact hYi.trans hKΘ
  · rw [inv_le_comm₀ hL0 hY]; exact hYi𝔪.trans h𝔪L
  · exact fun i hi => (fs_rem h𝔪1 (hNt i hi)).trans (hp 61 (by norm_num))
  · have h1 := Complex.norm_le_abs_re_add_abs_im m
    rw [abs_of_pos hY] at h1
    have h2 : 2 / m.im ≤ 2 * 𝔪 := by
      rw [div_eq_mul_inv]; gcongr
    have h3 := h.h𝔪
    have h4 : 6 * 𝔪 ≤ 𝔪 ^ 4 := by
      have : (2 : ℝ) ^ 3 ≤ 𝔪 ^ 3 := pow_le_pow_left₀ (by norm_num) h𝔪2 3
      nlinarith
    refine le_trans ?_ (h4.trans (hp 4 (by norm_num)))
    linarith
  · have h1 : L ^ (-aρ) ≤ L ^ (-(19 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    refine h1.trans ?_
    have e : L ^ (-(19 : ℝ)) = L⁻¹ * L ^ (-18 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hL0]; norm_num
    rw [e]
    have h2 : L⁻¹ ≤ 1 / (1000 * (4 / 3)) := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [h.h𝔪])
    have := Real.rpow_nonneg hL0.le (-18 : ℝ)
    gcongr
  · have h1 : Θ ^ 3 * 2 ≤ L := by
      calc Θ ^ 3 * 2 ≤ 𝔪 ^ 3 * 𝔪 := by gcongr
        _ = 𝔪 ^ 4 := by ring
        _ ≤ L := hp 4 (by norm_num)
    rw [hϖe, ← one_div (Θ ^ 2), le_div_iff₀ (by positivity)]
    calc ((L ^ 3)⁻¹ + (L ^ 3)⁻¹ * Θ) * L * Θ ^ 2 ≤ ((L ^ 3)⁻¹ * Θ + (L ^ 3)⁻¹ * Θ) * L * Θ ^ 2 := by
          gcongr; exact le_mul_of_one_le_right (by positivity) hΘ1
      _ = Θ ^ 3 * 2 / L ^ 2 := by field_simp; ring
      _ ≤ L / L ^ 2 := by gcongr
      _ ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  · rw [h200, hϖe, ← one_div (Θ ^ 2), le_div_iff₀ (by positivity)]
    have h1 : Θ ^ 4 * (4 * (Θ ^ 2 + 𝔪 ^ 200)) ≤ L ^ 4 := by
      calc Θ ^ 4 * (4 * (Θ ^ 2 + 𝔪 ^ 200)) ≤ 𝔪 ^ 4 * (𝔪 ^ 2 * (𝔪 ^ 200 + 𝔪 ^ 200)) := by
            have h4 : 4 ≤ 𝔪 ^ 2 := by nlinarith
            have h5 : Θ ^ 2 ≤ 𝔪 ^ 200 := (pow_le_pow_left₀ hΘ0.le hΘ𝔪 2).trans
              (pow_le_pow_right₀ h𝔪1 (by norm_num))
            gcongr
        _ = 2 * 𝔪 ^ 206 := by ring
        _ ≤ 𝔪 * 𝔪 ^ 206 := by gcongr
        _ = 𝔪 ^ 207 := by ring
        _ ≤ 𝔪 ^ (64 * 4) := pow_le_pow_right₀ h𝔪1 (by norm_num)
        _ = (𝔪 ^ 64) ^ 4 := pow_mul _ _ _
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hL64 4
    calc (((L ^ 3)⁻¹ + (L ^ 3)⁻¹ * Θ) * L) ^ 2 * (Θ ^ 2 + 𝔪 ^ 200) * Θ ^ 2 ≤
          (((L ^ 3)⁻¹ * Θ + (L ^ 3)⁻¹ * Θ) * L) ^ 2 * (Θ ^ 2 + 𝔪 ^ 200) * Θ ^ 2 := by
          gcongr; exact le_mul_of_one_le_right (by positivity) hΘ1
      _ = Θ ^ 4 * (4 * (Θ ^ 2 + 𝔪 ^ 200)) / L ^ 4 := by field_simp; ring
      _ ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
  · rw [← one_div (Θ ^ 2), le_div_iff₀ (by positivity)]
    have h1 : L ^ (-aρ) ≤ (L ^ 3)⁻¹ := by
      rw [← hϖe, fixed_ϖ]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h2 : Θ ^ 2 ≤ L := (pow_le_pow_left₀ hΘ0.le hΘ𝔪 2).trans (hp 2 (by norm_num))
    calc L ^ (-aρ) * L * Θ ^ 2 ≤ (L ^ 3)⁻¹ * L * L := by gcongr
      _ = 1 / L := by field_simp
      _ ≤ 1 := by rw [div_le_one hL0]; exact hL1
  · intro r hr e he1 he2
    have hrN : k r ≤ k N := hdiv.1.monotone hr.le
    set β := m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r)) with hβ
    have hβ0 : 0 < β := mul_pos (pow_pos hY 2) (hrv _)
    have hβi := hβinv _ hrN
    have h2e : (0 : ℝ) < 2 ^ e := by positivity
    have hlow : ((2 : ℝ) ^ e)⁻¹ ≤ 𝔪 ^ 7 := by
      rw [inv_le_iff_one_le_mul₀ h2e]
      refine he1.trans ?_
      have : 64 * Θ ≤ 𝔪 ^ 7 := by
        calc 64 * Θ ≤ 2 ^ 6 * 𝔪 := by linarith
          _ ≤ 𝔪 ^ 6 * 𝔪 := by gcongr
          _ = 𝔪 ^ 7 := by ring
      gcongr
    refine ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
    · have h3 : (2 : ℝ) ^ (-e) ≤ ((l : ℝ) ^ 2) ^ 4 := by
        rw [_root_.zpow_neg]
        exact hlow.trans ((hp 7 (by norm_num)).trans (le_self_pow₀ hL1 (by norm_num)))
      have := fs_zpow hl16 h3
      omega
    · refine fs_zpow hl16 ?_
      by_contra hc
      have h3 : L ^ 4 < 2 ^ e := not_le.1 hc
      have h4 : β * ((2 : ℝ) ^ e) ^ 2 ≤ 1 := by
        refine le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hΘ1)) he2
      have h5 : ((2 : ℝ) ^ e) ^ 2 ≤ L := by
        refine le_trans ?_ (hβi.trans (hp 63 (by norm_num)))
        rw [le_inv_comm₀ (by positivity) hβ0, ← one_div, le_div_iff₀ (by positivity)]
        exact h4
      have h6 : L ≤ L ^ 4 := le_self_pow₀ hL1 (by norm_num)
      nlinarith
    · have hx0 : 0 < 2 ^ e * β / Θ ^ 20 := by positivity
      have h3 : fixed_δ Θ β (2 ^ e) ^ (-(1 / 3) : ℝ) ≤ 𝔪 ^ 45 := by
        unfold fixed_δ
        rw [← Real.rpow_mul hx0.le, show (3 / 2 : ℝ) * (-(1 / 3)) = -(1 / 2) by norm_num,
          Real.rpow_neg hx0.le, ← Real.inv_rpow hx0.le, ← Real.sqrt_eq_rpow]
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [inv_div, div_eq_mul_inv, mul_inv]
        calc Θ ^ 20 * (((2 : ℝ) ^ e)⁻¹ * β⁻¹) ≤ 𝔪 ^ 20 * (𝔪 ^ 7 * 𝔪 ^ 63) := by gcongr
          _ = (𝔪 ^ 45) ^ 2 := by ring
      have h4 := fs_two_pow (𝔪 := 𝔪) (c := 200) h𝔪1 (q := 100) (by norm_num)
      refine le_trans ?_ h4
      calc 2 * fixed_δ Θ β (2 ^ e) ^ (-(1 / 3) : ℝ) ≤ 𝔪 * 𝔪 ^ 45 :=
            mul_le_mul h𝔪2 h3 (Real.rpow_nonneg (Real.rpow_nonneg hx0.le _) _) h𝔪0.le
        _ = 𝔪 ^ 46 := by ring
        _ ≤ 𝔪 ^ 100 := pow_le_pow_right₀ h𝔪1 (by norm_num)

variable [NeZero l]

/-- On a good draw every step of the grid lies in the step ball and has a small remainder. -/
theorem fixed_stp {aρ 𝔪 : ℝ} (h𝔪 : 1 ≤ 𝔪) (haρ : 19 ≤ aρ) (hl0 : 4000 ≤ (l : ℝ) ^ 2)
    (hl : 2 * fixed_C₁ < (l : ℝ) ^ 2) {g : GridNodes n}
    (hmesh : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(4 * (fixed_A₁ + aρ + 40))))
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (ω : GridSpace (Site l) n Ωs) {i : ℕ}
    (hi : i < n) : fixed_Stp 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) ((l : ℝ) ^ 2) (fixed_ϖ l) g ω i := by
  have hC1 : 1 ≤ fixed_C₁ := fixed_runStep.choose_spec.choose_spec.choose_spec.1
  have hA1 : 18 ≤ fixed_A₁ := fixed_runStep.choose_spec.choose_spec.choose_spec.2.1
  have h1 := rowNode_steps g ω (𝔪 := 𝔪) (L := (l : ℝ) ^ 2) (K := 1) (C₁ := fixed_C₁)
    (A₁ := fixed_A₁) (aρ := aρ) h𝔪 (by linarith) one_pos (by linarith) (by linarith) haρ
    (by linarith) (by rw [Real.one_rpow]; linarith) hmesh i hi
  rw [one_mul] at h1
  exact fun hd => ⟨(h1 hd).2.1, (h1 hd).2.2⟩

end Scale

end Anderson2D.Stage
