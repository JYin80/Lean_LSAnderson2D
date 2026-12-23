module

public import Anderson2D.SiteTest.Improve
public import Anderson2D.SiteTest.GlobalSmoothing
public import Anderson2D.Flow.LowMoments
public import Anderson2D.Flow.StopRun
public import Anderson2D.Flow.DerivCaps
public import Anderson2D.Flow.FieldEnvelope
public import Anderson2D.Flow.RootAlong
public import Anderson2D.Flow.Compactness
public import Anderson2D.Flow.RowDrift

/-!
# The closure of the high moments along the stopped run

The guard family along the run, the step caps of the ratios assembled at every node, the
singleton crossings, the moving cap of (7.1) from (9.9) with the far cutoff at one accuracy, the
overshoot at the stop, and `I₄₀` from `J₆₀` (§9.1.5).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm

noncomputable section

namespace Anderson2D.Flow

/-! ### Helpers: the order inclusion, the dyadic shells, node times -/

/-- `I₈ ≤ I₄₀` for nonnegative masses and `D ≥ 0`: `(1 + ρ)^8 ≤ (1 + ρ)^{40}` termwise. -/
private theorem hc_I_mono_le {l : ℕ} [NeZero l] (d : RespData l) (hc : ∀ a, 0 ≤ d.mass a)
    (hD0 : ∀ a b, 0 ≤ d.D a b) : d.I 8 ≤ d.I 40 := by
  refine ciSup_mono (Set.finite_range _).bddAbove fun a => Finset.sum_le_sum fun b _ => ?_
  have h1 : 1 ≤ 1 + d.rho a b := le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h1 (by norm_num)) (hc b)) (hD0 a b)

/-- At any state of `H₀ + diag Z` with `γ > 0`, the masses and the kernel `D` are nonnegative. -/
private theorem hc_state_nonneg {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (hγ : 0 < γ) (p : (Site l → ℝ) × ℝ) :
    (∀ a, 0 ≤ (stateData' H0 E γ p).mass a) ∧ ∀ a b, 0 ≤ (stateData' H0 E γ p).D a b := by
  have hm : 0 < (stateData' H0 E γ p).m := by
    change (0 : ℝ) < 1 / γ
    positivity
  have hβ : 0 < (stateData' H0 E γ p).β := by
    change 0 < remVar γ p.2
    unfold remVar
    positivity
  have hh : 0 ≤ (stateData' H0 E γ p).h := (div_pos hβ hm).le
  have hc : ∀ a, 0 ≤ (stateData' H0 E γ p).mass a := fun a =>
    mul_nonneg hh (sq_nonneg _)
  refine ⟨hc, fun a b => div_nonneg (sq_nonneg _) ?_⟩
  exact mul_nonneg (mul_nonneg hm.le (hc a)) (hc b)

/-- The row sum `∑_b c_bρ_ab^{120}D_ab²` is at most `J₆₀`. -/
private theorem hc_row_le_J {l : ℕ} [NeZero l] (d : RespData l) (a : Site l) :
    ∑ b, d.mass b * d.rho a b ^ (2 * 60) * d.D a b ^ 2 ≤ d.J 60 :=
  le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 60) * d.D a b ^ 2)
    (Set.finite_range _).bddAbove a

/-- One dyadic shell `2^i ≤ ρ_ab < 2^{i+1}` of row `a` contributes at most
`2·3^{40}√(K_VK)2^{−19i}` to `I₄₀` (Cauchy–Schwarz with the mass cap and `J₆₀ ≤ K`). -/
private theorem hc_shell {l : ℕ} [NeZero l] (d : RespData l) (KV K : ℝ)
    (hc : ∀ a, 0 < d.mass a) (hD0 : ∀ a b, 0 ≤ d.D a b) (hV : MassCap d KV)
    (hK : d.J 60 ≤ K) (a : Site l) (i : ℕ) :
    ∑ b, (if (2 : ℝ) ^ i ≤ d.rho a b ∧ d.rho a b < 2 ^ (i + 1) then
        d.mass b * (1 + d.rho a b) ^ 40 * d.D a b else 0) ≤
      2 * 3 ^ 40 * Real.sqrt (KV * K) * ((1 / 2 : ℝ) ^ 19) ^ i := by
  set R : ℝ := (2 : ℝ) ^ i with hRdef
  have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hR0 : 0 < R := by linarith
  have hR2 : (2 : ℝ) ^ (i + 1) = 2 * R := by rw [pow_succ, mul_comm]
  -- signs of the constants
  have hKV : 0 ≤ KV := by
    have h := hV a 1 le_rfl
    have hle : d.mass a ≤ ∑ b, (if d.rho a b ≤ 1 then d.mass b else 0) := by
      have hself : d.rho a a = 0 := by simp [RespData.rho, torusDist, cyclicDist]
      refine le_trans ?_ (Finset.single_le_sum (f := fun b => if d.rho a b ≤ 1 then d.mass b
        else 0) (fun b _ => by split_ifs <;> [exact (hc b).le; exact le_rfl])
        (Finset.mem_univ a))
      simp [hself]
    nlinarith [hc a]
  have hJ0 : 0 ≤ d.J 60 := by
    refine le_trans ?_ (hc_row_le_J d a)
    exact Finset.sum_nonneg fun b _ => mul_nonneg (mul_nonneg (hc b).le (pow_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) _)) (sq_nonneg _)
  have hK0 : 0 ≤ K := hJ0.trans hK
  -- the three shell sums
  set S1 : ℝ := ∑ b, (if (2 : ℝ) ^ i ≤ d.rho a b ∧ d.rho a b < 2 ^ (i + 1) then d.mass b else 0)
    with hS1
  set S2 : ℝ := ∑ b, (if (2 : ℝ) ^ i ≤ d.rho a b ∧ d.rho a b < 2 ^ (i + 1) then
    d.mass b * d.D a b ^ 2 else 0) with hS2
  set S3 : ℝ := ∑ b, (if (2 : ℝ) ^ i ≤ d.rho a b ∧ d.rho a b < 2 ^ (i + 1) then
    d.mass b * d.D a b else 0) with hS3
  have hS1le : S1 ≤ KV * (2 * R) ^ 2 := by
    refine le_trans (Finset.sum_le_sum fun b _ => ?_) (hV a (2 * R) (by linarith))
    by_cases h : (2 : ℝ) ^ i ≤ d.rho a b ∧ d.rho a b < 2 ^ (i + 1)
    · rw [ite_eq_left h, ite_eq_left (by rw [← hR2]; exact h.2.le)]
    · rw [ite_eq_right h]
      split_ifs <;> [exact (hc b).le; exact le_rfl]
  have hS2le : S2 ≤ K / R ^ 120 := by
    have hR120 : 0 < R ^ 120 := by positivity
    rw [le_div_iff₀ hR120, hS2, Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun b _ => ?_) ((hc_row_le_J d a).trans hK)
    by_cases h : (2 : ℝ) ^ i ≤ d.rho a b ∧ d.rho a b < 2 ^ (i + 1)
    · rw [ite_eq_left h]
      have hρ : R ^ 120 ≤ d.rho a b ^ (2 * 60) := pow_le_pow_left₀ hR0.le h.1 _
      have : 0 ≤ d.mass b * d.D a b ^ 2 := mul_nonneg (hc b).le (sq_nonneg _)
      nlinarith
    · rw [ite_eq_right h, zero_mul]
      exact mul_nonneg (mul_nonneg (hc b).le (pow_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (Real.sqrt_nonneg _)) _)) (sq_nonneg _)
  have hS1nn : 0 ≤ S1 := Finset.sum_nonneg fun b _ => by
    split_ifs <;> [exact (hc b).le; exact le_rfl]
  have hS2nn : 0 ≤ S2 := Finset.sum_nonneg fun b _ => by
    split_ifs <;> [exact mul_nonneg (hc b).le (sq_nonneg _); exact le_rfl]
  have hS3nn : 0 ≤ S3 := Finset.sum_nonneg fun b _ => by
    split_ifs <;> [exact mul_nonneg (hc b).le (hD0 a b); exact le_rfl]
  -- Cauchy–Schwarz
  have hCS : S3 ^ 2 ≤ S1 * S2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun b => if (2 : ℝ) ^ i ≤ d.rho a b ∧ d.rho a b < 2 ^ (i + 1) then
        Real.sqrt (d.mass b) else 0)
      (fun b => if (2 : ℝ) ^ i ≤ d.rho a b ∧ d.rho a b < 2 ^ (i + 1) then
        Real.sqrt (d.mass b) * d.D a b else 0)
    have e1 : ∀ b, (if (2 : ℝ) ^ i ≤ d.rho a b ∧ d.rho a b < 2 ^ (i + 1) then
        Real.sqrt (d.mass b) else 0) * (if (2 : ℝ) ^ i ≤ d.rho a b ∧ d.rho a b < 2 ^ (i + 1) then
        Real.sqrt (d.mass b) * d.D a b else 0) =
        if (2 : ℝ) ^ i ≤ d.rho a b ∧ d.rho a b < 2 ^ (i + 1) then d.mass b * d.D a b else 0 :=
      fun b => by
        split_ifs
        · rw [← mul_assoc, Real.mul_self_sqrt (hc b).le]
        · ring
    have e2 : ∀ b, (if (2 : ℝ) ^ i ≤ d.rho a b ∧ d.rho a b < 2 ^ (i + 1) then
        Real.sqrt (d.mass b) else 0) ^ 2 =
        if (2 : ℝ) ^ i ≤ d.rho a b ∧ d.rho a b < 2 ^ (i + 1) then d.mass b else 0 := fun b => by
      split_ifs
      · exact Real.sq_sqrt (hc b).le
      · ring
    have e3 : ∀ b, (if (2 : ℝ) ^ i ≤ d.rho a b ∧ d.rho a b < 2 ^ (i + 1) then
        Real.sqrt (d.mass b) * d.D a b else 0) ^ 2 =
        if (2 : ℝ) ^ i ≤ d.rho a b ∧ d.rho a b < 2 ^ (i + 1) then d.mass b * d.D a b ^ 2
          else 0 := fun b => by
      split_ifs
      · rw [mul_pow, Real.sq_sqrt (hc b).le]
      · ring
    simp only [e1, e2, e3] at h
    exact h
  -- `S₃ ≤ 2R√(K_VK)/R^{60}`
  set X : ℝ := 2 * R * Real.sqrt (KV * K) / R ^ 60 with hX
  have hXnn : 0 ≤ X := by positivity
  have hX2 : X ^ 2 = KV * (2 * R) ^ 2 * (K / R ^ 120) := by
    rw [hX, div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hKV hK0)]
    field_simp
  have hS3X : S3 ≤ X := by
    have h1 : S3 ^ 2 ≤ X ^ 2 := by
      rw [hX2]
      exact hCS.trans (mul_le_mul hS1le hS2le hS2nn (by positivity))
    exact (pow_le_pow_iff_left₀ hS3nn hXnn (by norm_num)).1 h1
  -- the weight `(1 + ρ)^{40} ≤ (3R)^{40}` on the shell
  have hmain : ∑ b, (if (2 : ℝ) ^ i ≤ d.rho a b ∧ d.rho a b < 2 ^ (i + 1) then
      d.mass b * (1 + d.rho a b) ^ 40 * d.D a b else 0) ≤ (3 * R) ^ 40 * S3 := by
    rw [hS3, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    split_ifs with h
    · have hρ0 : 0 ≤ d.rho a b := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      have h1 : (1 + d.rho a b) ^ 40 ≤ (3 * R) ^ 40 :=
        pow_le_pow_left₀ (by linarith) (by rw [hR2] at h; linarith [h.2]) _
      have h2 : 0 ≤ d.mass b * d.D a b := mul_nonneg (hc b).le (hD0 a b)
      nlinarith
    · simp
  refine hmain.trans ?_
  have hfin : (3 * R) ^ 40 * X = 2 * 3 ^ 40 * Real.sqrt (KV * K) * ((1 / 2 : ℝ) ^ 19) ^ i := by
    have hRi : ((1 / 2 : ℝ) ^ 19) ^ i = 1 / R ^ 19 := by
      rw [hRdef, ← pow_mul, ← pow_mul, _root_.one_div_pow, mul_comm]
    rw [hRi, hX]
    field_simp
  rw [← hfin]
  exact mul_le_mul_of_nonneg_left hS3X (by positivity)

/-- Node times are nonnegative. -/
private theorem hc_time_nonneg {n : ℕ} (g : GridNodes n) (k : ℕ) : 0 ≤ gridTime g k := by
  unfold gridTime
  rw [← g.time_zero]
  exact g.strictMono.monotone (Fin.zero_le _)

/-- Node times increase. -/
private theorem hc_time_mono {n : ℕ} (g : GridNodes n) {a b : ℕ} (h : a ≤ b) :
    gridTime g a ≤ gridTime g b :=
  g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n h))

/-- Every node time is at most the last one. -/
private theorem hc_time_le_last {n : ℕ} (g : GridNodes n) (k : ℕ) :
    gridTime g k ≤ gridTime g n := by
  unfold gridTime
  exact g.strictMono.monotone (Fin.mk_le_mk.2 (by simp))

/-- A `C³` cap is monotone in the bound. -/
private theorem hc_derivCap_mono {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ} {Z : ι → ℝ}
    {r K K' : ℝ} (h : Anderson2D.Grid.DerivCap F Z r K) (hK : K ≤ K') :
    Anderson2D.Grid.DerivCap F Z r K' :=
  fun Z' hZ' => ⟨(h Z' hZ').1, fun i hi => ((h Z' hZ').2 i hi).trans hK⟩

/-- A linear form on `ℝ^ι` has norm at most the sum of its values on the unit vectors. -/
private theorem hc_clm_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι] (L : (ι → ℝ) →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ y, |L (Pi.single y 1)| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun y _ => abs_nonneg _)
    fun v => ?_
  have hv : v = ∑ y, v y • (Pi.single y 1 : ι → ℝ) := by
    ext z
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum, Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [map_smul, smul_eq_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v y)
    (abs_nonneg _)


/-! ### Helpers for the overshoot: weighted norms in counting coordinates -/

/-- `‖v‖_{4,c} = ‖v/σ‖_{ℓ⁴}` for `c = σ⁴`, `σ > 0`. -/
private theorem hc_wNorm4 {l : ℕ} [NeZero l] (c σ : Site l → ℝ) (hσ : ∀ a, 0 < σ a)
    (hc : ∀ a, c a = σ a ^ 4) (v : Site l → ℂ) :
    wNorm 4 c v = (∑ a, ‖v a / ((σ a : ℝ) : ℂ)‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
  unfold wNorm
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hσ a), hc a,
    show (1 : ℝ) - 4 / 2 = -1 by norm_num, Real.rpow_neg_one]
  simp only [Real.rpow_ofNat]
  rw [div_pow, inv_mul_eq_div]

/-- `‖x‖_{4/3,c} = ‖σx‖_{ℓ^{4/3}}` for `c = σ⁴`, `σ > 0`. -/
private theorem hc_wNorm43 {l : ℕ} [NeZero l] (c σ : Site l → ℝ) (hσ : ∀ a, 0 < σ a)
    (hc : ∀ a, c a = σ a ^ 4) (x : Site l → ℂ) :
    wNorm (4 / 3) c x = (∑ a, (σ a * ‖x a‖) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
  unfold wNorm
  rw [show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hc a, Real.mul_rpow (hσ a).le (norm_nonneg _), show (1 : ℝ) - 4 / 3 / 2 = 1 / 3 by norm_num,
    ← Real.rpow_natCast_mul (hσ a).le]
  norm_num

/-- A weighted norm with nonnegative masses is nonnegative. -/
private theorem hc_wNorm_nonneg {l : ℕ} [NeZero l] (p : ℝ) (c : Site l → ℝ) (hc : ∀ a, 0 ≤ c a)
    (x : Site l → ℂ) : 0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a) _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- Minkowski in `ℓ⁴` for complex vectors. -/
private theorem hc_mink {l : ℕ} [NeZero l] (v w : Site l → ℂ) :
    (∑ a, ‖v a + w a‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤
      (∑ a, ‖v a‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) + (∑ a, ‖w a‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
  refine le_trans ?_ (Real.Lp_add_le_of_nonneg (s := Finset.univ) (f := fun a => ‖v a‖)
    (g := fun a => ‖w a‖) (by norm_num) (fun a _ => norm_nonneg _) (fun a _ => norm_nonneg _))
  exact Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => Real.rpow_nonneg (norm_nonneg _) _)
    (Finset.sum_le_sum fun a _ => Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _)
      (by norm_num)) (by norm_num)

/-- The crude bound `‖e‖_{ℓ⁴} ≤ N²ε‖u‖_{ℓ^{4/3}}` when `|e_a| ≤ ε∑_b|u_b|`, `N = |Λ|`. -/
private theorem hc_crude {l : ℕ} [NeZero l] (e u : Site l → ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (he : ∀ a, ‖e a‖ ≤ ε * ∑ b, ‖u b‖) :
    (∑ a, ‖e a‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤
      (Fintype.card (Site l) : ℝ) ^ 2 * ε * (∑ b, ‖u b‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
  set N : ℝ := (Fintype.card (Site l) : ℝ) with hN
  have hN1 : 1 ≤ N := by
    rw [hN]
    exact_mod_cast Fintype.card_pos
  set U : ℝ := (∑ b, ‖u b‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) with hU
  have hU0 : 0 ≤ U :=
    Real.rpow_nonneg (Finset.sum_nonneg fun b _ => Real.rpow_nonneg (norm_nonneg _) _) _
  have hub : ∀ b, ‖u b‖ ≤ U := fun b => by
    have h1 : ‖u b‖ ^ (4 / 3 : ℝ) ≤ ∑ b, ‖u b‖ ^ (4 / 3 : ℝ) :=
      Finset.single_le_sum (f := fun b => ‖u b‖ ^ (4 / 3 : ℝ))
        (fun b _ => Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ b)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h1
      (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rwa [← Real.rpow_mul (norm_nonneg _), show (4 / 3 : ℝ) * (3 / 4) = 1 by norm_num,
      Real.rpow_one] at h2
  have hsum : ∑ b, ‖u b‖ ≤ N * U := by
    calc ∑ b, ‖u b‖ ≤ ∑ _b : Site l, U := Finset.sum_le_sum fun b _ => hub b
      _ = N * U := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  set m : ℝ := ε * (N * U) with hm
  have hm0 : 0 ≤ m := by positivity
  have hea : ∀ a, ‖e a‖ ≤ m := fun a => (he a).trans (mul_le_mul_of_nonneg_left hsum hε)
  have hN4 : N ≤ N ^ 4 := by
    have := pow_le_pow_right₀ hN1 (show 1 ≤ 4 by norm_num)
    rwa [pow_one] at this
  have h4 : ∑ a, ‖e a‖ ^ (4 : ℝ) ≤ (N * m) ^ (4 : ℝ) := by
    calc ∑ a, ‖e a‖ ^ (4 : ℝ) ≤ ∑ _a : Site l, m ^ (4 : ℝ) :=
          Finset.sum_le_sum fun a _ => Real.rpow_le_rpow (norm_nonneg _) (hea a) (by norm_num)
      _ = N * m ^ (4 : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ N ^ (4 : ℝ) * m ^ (4 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hm0 _)
          rw [Real.rpow_ofNat]
          exact hN4
      _ = (N * m) ^ (4 : ℝ) := (Real.mul_rpow (by linarith) hm0).symm
  calc (∑ a, ‖e a‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤ ((N * m) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => Real.rpow_nonneg (norm_nonneg _) _) h4
          (by norm_num)
    _ = N * m := by
        rw [← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4) = 1 by norm_num,
          Real.rpow_one]
    _ = N ^ 2 * ε * U := by rw [hm]; ring

/-- Transfer of `‖S‖_{4/3,c→4,c} ≤ C₁` to `S'` with masses `c' = σ'⁴` when the counting kernels
`S'_ab/(σ'_aσ'_b)` and `S_ab/(σ_aσ_b)` differ entrywise by at most `ε`. -/
private theorem hc_transfer {l : ℕ} [NeZero l] (c c' σ σ' : Site l → ℝ) (hσ : ∀ a, 0 < σ a)
    (hσ' : ∀ a, 0 < σ' a) (hc : ∀ a, c a = σ a ^ 4) (hc' : ∀ a, c' a = σ' a ^ 4)
    (S S' : Matrix (Site l) (Site l) ℂ) (C₁ ε : ℝ) (hε : 0 ≤ ε)
    (hE : ∀ a b, ‖S' a b / ((σ' a * σ' b : ℝ) : ℂ) - S a b / ((σ a * σ b : ℝ) : ℂ)‖ ≤ ε)
    (hS : ∀ x, wNorm 4 c (S *ᵥ x) ≤ C₁ * wNorm (4 / 3) c x) (x : Site l → ℂ) :
    wNorm 4 c' (S' *ᵥ x) ≤ (C₁ + (Fintype.card (Site l) : ℝ) ^ 2 * ε) * wNorm (4 / 3) c' x := by
  set u : Site l → ℂ := fun b => ((σ' b : ℝ) : ℂ) * x b with hu
  set y : Site l → ℂ := fun b => u b / ((σ b : ℝ) : ℂ) with hy
  have hσc : ∀ a, ((σ a : ℝ) : ℂ) ≠ 0 := fun a => Complex.ofReal_ne_zero.2 (hσ a).ne'
  have hσc' : ∀ a, ((σ' a : ℝ) : ℂ) ≠ 0 := fun a => Complex.ofReal_ne_zero.2 (hσ' a).ne'
  have hU : wNorm (4 / 3) c' x = (∑ b, ‖u b‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
    rw [hc_wNorm43 c' σ' hσ' hc' x]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hu, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hσ' b)]
  have hY : wNorm (4 / 3) c y = wNorm (4 / 3) c' x := by
    rw [hc_wNorm43 c σ hσ hc y, hU]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hy, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hσ b),
      mul_div_cancel₀ _ (hσ b).ne']
  have e1 : ∀ a, (S' *ᵥ x) a / ((σ' a : ℝ) : ℂ) =
      ∑ b, S' a b / ((σ' a * σ' b : ℝ) : ℂ) * u b := fun a => by
    simp only [mulVec, dotProduct, Finset.sum_div, hu]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := hσc' a
    have := hσc' b
    push_cast
    field_simp
  have e2 : ∀ a, (S *ᵥ y) a / ((σ a : ℝ) : ℂ) =
      ∑ b, S a b / ((σ a * σ b : ℝ) : ℂ) * u b := fun a => by
    simp only [mulVec, dotProduct, Finset.sum_div, hy]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := hσc a
    have := hσc b
    push_cast
    field_simp
  set w : Site l → ℂ := fun a => (S' *ᵥ x) a / ((σ' a : ℝ) : ℂ) - (S *ᵥ y) a / ((σ a : ℝ) : ℂ)
    with hw
  have hwb : ∀ a, ‖w a‖ ≤ ε * ∑ b, ‖u b‖ := fun a => by
    rw [hw]
    simp only
    rw [e1, e2, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hE a b) (norm_nonneg _)
  have hL : wNorm 4 c' (S' *ᵥ x) =
      (∑ a, ‖(S *ᵥ y) a / ((σ a : ℝ) : ℂ) + w a‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
    rw [hc_wNorm4 c' σ' hσ' hc']
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 2
    rw [hw]
    ring
  have h3 : (∑ a, ‖(S *ᵥ y) a / ((σ a : ℝ) : ℂ)‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) =
      wNorm 4 c (S *ᵥ y) := (hc_wNorm4 c σ hσ hc _).symm
  have h1 := hS y
  rw [hY] at h1
  have h2 := hc_crude w u ε hε hwb
  rw [← hU] at h2
  rw [hL, add_mul]
  have h4 := hc_mink (fun a => (S *ᵥ y) a / ((σ a : ℝ) : ℂ)) w
  linarith

/-- A Hermitian base shifted by a real diagonal is Hermitian. -/
private theorem hc_herm {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : (respHam' H0 Z).IsHermitian :=
  hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

/-- A real symmetric base shifted by a real diagonal has real entries. -/
private theorem hc_real {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : ∀ x z, (respHam' H0 Z x z).im = 0 := by
  intro x z
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [hH.2 x z, h2, add_zero]

/-- At a point of the root domain of `H₀ + diag Z` (`H₀` real symmetric, `γ > 0`): `y > 0`,
`‖C‖_{2→2} ≤ 1`, `∑_b P_ab = 1` and `D` symmetric. -/
private theorem hc_state_root {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}
    (hH : RealSym H0) {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) :
    (∀ a, 0 < (stateData' H0 E γ p).y a) ∧ OpNormLe (stateData' H0 E γ p).C 1 ∧
      (∀ a, ∑ b, (stateData' H0 E γ p).P a b = 1) ∧
      ∀ a b, (stateData' H0 E γ p).D a b = (stateData' H0 E γ p).D b a := by
  obtain ⟨ν, q, hν⟩ := hp
  obtain ⟨-, hrf⟩ := rootField_eq' hH hν hγ
  have hm : 0 < (stateData' H0 E γ p).m := by
    change (0 : ℝ) < 1 / γ
    positivity
  have hβ : 0 < (stateData' H0 E γ p).β := by
    change 0 < remVar γ p.2
    unfold remVar
    positivity
  have hpos : IsPositiveRoot (respHam' H0 p.1) E (stateData' H0 E γ p).β
      (stateData' H0 E γ p).ν := by
    change IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p)
    rw [hrf]
    exact hν.1
  have hgap : AnalyticGap (analyticQ (stateData' H0 E γ p).G (stateData' H0 E γ p).β) q := by
    change AnalyticGap (analyticQ (fieldPencil (respHam' H0 p.1) E (remVar γ p.2)
      (rootField' H0 E γ p))⁻¹ (remVar γ p.2)) q
    rw [hrf]
    exact hν.2.2.2
  obtain ⟨hCT, -, -, hop, -, hsum, -⟩ := resp_markov (hc_herm hH p.1) (hc_real hH p.1)
    (stateData' H0 E γ p) hm hβ hpos rfl ⟨hν.2.1, hν.2.2.1⟩ hgap
  refine ⟨fun a => hpos.2.2 a, hop, fun a => hsum a, fun a b => ?_⟩
  have e : (stateData' H0 E γ p).C a b = (stateData' H0 E γ p).C b a := by
    have := congrFun (congrFun hCT b) a
    rwa [Matrix.transpose_apply] at this
  simp only [RespData.D]
  rw [e]
  ring

/-- The mean value bound of a joint cap: on the product ball of radius `r`,
`|F(Z', s') − F(Z, s)| ≤ K max(‖Z' − Z‖, |s' − s|)`. -/
private theorem hc_jointCap_lip {l : ℕ} [NeZero l] (F : (Site l → ℝ) × ℝ → ℝ)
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

/-- One grid step: `0 ≤ s_{k+1} − s_k ≤ M` for a bound `M ≥ 0` of the mesh. -/
private theorem hc_step {n : ℕ} (g : GridNodes n) (k : ℕ) (M : ℝ) (hM : g.mesh ≤ M)
    (hM0 : 0 ≤ M) : 0 ≤ gridTime g (k + 1) - gridTime g k ∧
      gridTime g (k + 1) - gridTime g k ≤ M := by
  refine ⟨sub_nonneg.2 (hc_time_mono g (Nat.le_succ k)), ?_⟩
  by_cases hk : k < n
  · have e1 : gridTime g k = g.time (Fin.castSucc ⟨k, hk⟩) := by
      unfold gridTime
      congr 1
      ext
      simp [Nat.min_eq_left hk.le]
    have e2 : gridTime g (k + 1) = g.time (Fin.succ ⟨k, hk⟩) := by
      unfold gridTime
      congr 1
      ext
      simp [Nat.min_eq_left (Nat.succ_le_of_lt hk)]
    rw [e1, e2]
    refine le_trans ?_ hM
    exact le_ciSup (f := fun i : Fin n => g.time i.succ - g.time i.castSucc)
      (Set.finite_range _).bddAbove ⟨k, hk⟩
  · have e : gridTime g (k + 1) = gridTime g k := by
      simp only [gridTime, Nat.min_eq_right (not_lt.1 hk),
        Nat.min_eq_right ((not_lt.1 hk).trans (Nat.le_succ k))]
    rw [e, sub_self]
    exact hM0

/-- The step variance is at most the time step: `v_k = γ(e^{−s_k} − e^{−s_{k+1}}) ≤ s_{k+1} − s_k`
for `0 ≤ γ ≤ 1`. -/
private theorem hc_stepVar_le {n : ℕ} (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (k : ℕ) : g.stepVarN γ k ≤ gridTime g (k + 1) - gridTime g k := by
  unfold GridNodes.stepVarN
  split_ifs with hk
  · have e1 : gridTime g k = g.time (Fin.castSucc ⟨k, hk⟩) := by
      unfold gridTime
      congr 1
      ext
      simp [Nat.min_eq_left hk.le]
    have e2 : gridTime g (k + 1) = g.time (Fin.succ ⟨k, hk⟩) := by
      unfold gridTime
      congr 1
      ext
      simp [Nat.min_eq_left (Nat.succ_le_of_lt hk)]
    rw [e1, e2]
    unfold GridNodes.stepVar remVar
    set a := g.time (Fin.castSucc ⟨k, hk⟩) with ha
    set b := g.time (Fin.succ ⟨k, hk⟩) with hb
    have ha0 : 0 ≤ a := by
      rw [ha, ← g.time_zero]
      exact g.strictMono.monotone (Fin.zero_le _)
    have hab : a ≤ b := g.strictMono.monotone (Fin.castSucc_le_succ _)
    have hea : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have e : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
      rw [← Real.exp_add]
      ring_nf
    have h1 := Real.add_one_le_exp (-(b - a))
    have h0 : 0 ≤ Real.exp (-a) - Real.exp (-b) := by
      have := Real.exp_le_exp.2 (show -b ≤ -a by linarith)
      linarith
    have h2 : Real.exp (-a) - Real.exp (-b) ≤ b - a := by
      rw [e]
      nlinarith [Real.exp_pos (-a), Real.exp_pos (-(b - a))]
    nlinarith
  · exact sub_nonneg.2 (hc_time_mono g (Nat.le_succ k))

/-- An alive step: alive at `j + 1` means alive and in the guard at `j`, the draw in the box,
and the potential moved by `√v_k` times the draw. -/
private theorem hc_alive_step {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (h : (r.st ω (j + 1)).1 = true) :
    (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) ∧
      (∀ y, |drawAt ω (r.k₀ + j) y| ≤ r.x) ∧
      (r.st ω (j + 1)).2 = (r.st ω j).2 +
        Real.sqrt (r.g.stepVarN r.γ (r.k₀ + j)) • drawAt ω (r.k₀ + j) := by
  have hcond : (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) ∧
      ∀ y, |drawAt ω (r.k₀ + j) y| ≤ r.x := by
    by_contra hc
    have e : r.st ω (j + 1) = (false, (r.st ω j).2) := by
      change frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω (j + 1) = _
      exact ite_eq_right hc
    rw [e] at h
    exact absurd h (by simp)
  have e : r.st ω (j + 1) = (true, (r.st ω j).2 +
      Real.sqrt (r.g.stepVarN r.γ (r.k₀ + j)) • drawAt ω (r.k₀ + j)) := by
    change frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω (j + 1) = _
    exact ite_eq_left hcond
  exact ⟨hcond.1, hcond.2.1, hcond.2.2, by rw [e]⟩

/-- At a state of `H₀ + diag Z` with `γ > 0`: `h = (γe^{−s/2})²`. -/
private theorem hc_h_eq {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (hγ : 0 < γ) (p : (Site l → ℝ) × ℝ) :
    (stateData' H0 E γ p).h = (γ * Real.exp (-p.2 / 2)) ^ 2 := by
  change remVar γ p.2 / (1 / γ) = _
  unfold remVar
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
  field_simp
  ring_nf

/-- The counting kernel of `C` at a positive state: with `σ_a = √(√h y_a)`,
`C_ab/(σ_aσ_b) = √h·G'_ab`, `G' = 𝔪G`. -/
private theorem hc_kernel {l : ℕ} [NeZero l] (d : RespData l) (hm : 0 < d.m) (hh : 0 < d.h)
    (hy : ∀ a, 0 < d.y a) (a b : Site l) :
    d.C a b / ((Real.sqrt (Real.sqrt d.h * d.y a) * Real.sqrt (Real.sqrt d.h * d.y b) : ℝ) : ℂ) =
      ((Real.sqrt d.h : ℝ) : ℂ) * gPr d a b := by
  have hreal : d.β * Real.sqrt (d.y a) * Real.sqrt (d.y b) = Real.sqrt d.h * d.m *
      (Real.sqrt (Real.sqrt d.h * d.y a) * Real.sqrt (Real.sqrt d.h * d.y b)) := by
    rw [Real.sqrt_mul (Real.sqrt_nonneg _), Real.sqrt_mul (Real.sqrt_nonneg _)]
    have h1 : Real.sqrt (Real.sqrt d.h) * Real.sqrt (Real.sqrt d.h) = Real.sqrt d.h :=
      Real.mul_self_sqrt (Real.sqrt_nonneg _)
    have h2 : Real.sqrt d.h * Real.sqrt d.h = d.h := Real.mul_self_sqrt hh.le
    have h3 : d.m * d.h = d.β := by
      rw [RespData.h]
      field_simp
    linear_combination (-(Real.sqrt d.h * d.m * (Real.sqrt (d.y a) * Real.sqrt (d.y b)))) * h1 -
      (d.m * (Real.sqrt (d.y a) * Real.sqrt (d.y b))) * h2 -
      (Real.sqrt (d.y a) * Real.sqrt (d.y b)) * h3
  have hne : ((Real.sqrt (Real.sqrt d.h * d.y a) * Real.sqrt (Real.sqrt d.h * d.y b) : ℝ) : ℂ)
      ≠ 0 := by
    refine Complex.ofReal_ne_zero.2 (mul_pos ?_ ?_).ne'
    · exact Real.sqrt_pos.2 (mul_pos (Real.sqrt_pos.2 hh) (hy a))
    · exact Real.sqrt_pos.2 (mul_pos (Real.sqrt_pos.2 hh) (hy b))
  rw [div_eq_iff hne]
  have hc := congrArg (fun t : ℝ => (t : ℂ)) hreal
  push_cast at hc
  simp only [RespData.C, of_apply, gPr, Matrix.smul_apply, smul_eq_mul]
  push_cast
  linear_combination d.G a b * hc


/-- The sizes of one alive step of the run: `‖Z_{j+1} − Z_j‖ ≤ N_g^{−(A_F+17)}` and
`0 ≤ s_{k+1} − s_k ≤ N_g^{−(A_F+17)}`. -/
private theorem hc_run_step {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (Ng N0 AF D : ℝ) (hsz : GridSizes l r.γ r.g Ng r.x N0 AF D) (hAF : 0 ≤ AF)
    (halive : (r.st ω (j + 1)).1 = true) :
    ‖(r.st ω (j + 1)).2 - (r.st ω j).2‖ ≤ Ng ^ (-(AF + 17)) ∧
      0 ≤ gridTime r.g (r.k₀ + j + 1) - gridTime r.g (r.k₀ + j) ∧
      |gridTime r.g (r.k₀ + j + 1) - gridTime r.g (r.k₀ + j)| ≤ Ng ^ (-(AF + 17)) := by
  obtain ⟨hγ, hγ1, -, -, hlN, hmesh, hx1, -, hx2⟩ := hsz
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hNg1 : 1 ≤ Ng := le_trans (by nlinarith) hlN
  have hNg0 : 0 < Ng := by linarith
  obtain ⟨-, -, hdraw, hZ'⟩ := hc_alive_step r ω j halive
  set M : ℝ := Ng ^ (-(2 * AF + 36)) with hMdef
  have hM0 : 0 < M := Real.rpow_pos_of_pos hNg0 _
  obtain ⟨hΔ0, hΔM⟩ := hc_step r.g (r.k₀ + j) M hmesh hM0.le
  have hMδ : M ≤ Ng ^ (-(AF + 17)) := Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith)
  have hv : r.g.stepVarN r.γ (r.k₀ + j) ≤ M := (hc_stepVar_le r.g hγ.le hγ1 _).trans hΔM
  have hx0 : 0 ≤ r.x := by linarith
  have hxN : r.x ≤ Ng ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt hx0 hNg0.le).2 hx2
  have hsqrtM : Real.sqrt M = Ng ^ (-(AF + 18)) := by
    rw [Real.sqrt_eq_rpow, hMdef, ← Real.rpow_mul hNg0.le]
    congr 1
    ring
  refine ⟨?_, hΔ0, by rw [abs_of_nonneg hΔ0]; exact hΔM.trans hMδ⟩
  rw [hZ', add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hd : ‖drawAt ω (r.k₀ + j)‖ ≤ r.x := (pi_norm_le_iff_of_nonneg hx0).2 fun y => by
    rw [Real.norm_eq_abs]
    exact hdraw y
  calc Real.sqrt (r.g.stepVarN r.γ (r.k₀ + j)) * ‖drawAt ω (r.k₀ + j)‖
      ≤ Real.sqrt M * r.x :=
        mul_le_mul (Real.sqrt_le_sqrt hv) hd (norm_nonneg _) (Real.sqrt_nonneg _)
    _ ≤ Ng ^ (-(AF + 18)) * Ng ^ (1 / 2 : ℝ) := by
        rw [hsqrtM]
        exact mul_le_mul_of_nonneg_left hxN (Real.rpow_nonneg hNg0.le _)
    _ = Ng ^ (-(AF + 18) + 1 / 2) := (Real.rpow_add hNg0 _ _).symm
    _ ≤ Ng ^ (-(AF + 17)) := Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith)

/-- The step size `N_g^{−(A_F+17)}` is inside the radius `cV^{−a₀}` of the joint caps once
`A_F ≥ max(a₀, 0)` and `N_g ≥ max(V, 1/c)`. -/
private theorem hc_radius {l : ℕ} [NeZero l] {n : ℕ} {γ : ℝ} {g : GridNodes n} {x N0 D : ℝ}
    (Ng c a₀ AF : ℝ) (hc : 0 < c) (hAF : max a₀ 0 ≤ AF) (hcN : 1 / c ≤ Ng)
    (hsz : GridSizes l γ g Ng x N0 AF D) : Ng ^ (-(AF + 17)) ≤ c * ((l : ℝ) ^ 2) ^ (-a₀) := by
  have hlN := hsz.2.2.2.2.1
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
  have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := by linarith
  have hNg1 : 1 ≤ Ng := hV1.trans hlN
  have hNg0 : 0 < Ng := by linarith
  set A0 := max a₀ 0 with hA0
  have h1 : Ng ^ (-(AF + 17)) ≤ Ng ^ (-(A0 + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith)
  have h2 : Ng ^ (-(A0 + 1)) = Ng ^ (-A0) * Ng⁻¹ := by
    rw [neg_add, Real.rpow_add hNg0, Real.rpow_neg_one]
  have h3 : Ng ^ (-A0) ≤ ((l : ℝ) ^ 2) ^ (-A0) :=
    Real.rpow_le_rpow_of_nonpos hV0 hlN (by linarith [le_max_right a₀ 0])
  have h4 : ((l : ℝ) ^ 2) ^ (-A0) ≤ ((l : ℝ) ^ 2) ^ (-a₀) :=
    Real.rpow_le_rpow_of_exponent_le hV1 (by linarith [le_max_left a₀ 0])
  have h5 : Ng⁻¹ ≤ c := inv_le_of_inv_le₀ hc (by rwa [one_div] at hcN)
  calc Ng ^ (-(AF + 17)) ≤ Ng ^ (-A0) * Ng⁻¹ := h1.trans h2.le
    _ ≤ ((l : ℝ) ^ 2) ^ (-a₀) * c := mul_le_mul (h3.trans h4) h5 (by positivity) (by positivity)
    _ = c * ((l : ℝ) ^ 2) ^ (-a₀) := mul_comm _ _

/-- Off the root domain the field vanishes, so `C = 0` and every global bound holds. -/
private theorem hc_globalNorm_off {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
    (E γ : ℝ) (hγ : 0 < γ) (p : (Site l → ℝ) × ℝ) (hp : p ∉ rootDomain' H0 E γ) (C' : ℝ)
    (hC' : 0 ≤ C') : GlobalNorm (stateData' H0 E γ p) C' := by
  have hν : rootField' H0 E γ p = 0 := by
    unfold rootField'
    rw [dite_eq_right hp]
  have hy : ∀ a, (stateData' H0 E γ p).y a = 0 := fun a => by
    change (rootField' H0 E γ p a).im = 0
    rw [hν]
    simp
  have hC : (stateData' H0 E γ p).C = 0 := by
    ext a b
    simp [RespData.C, hy]
  intro S hSm x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hSm
  have hS0 : S = 0 := by
    rcases hSm with h | h
    · rw [h, hC]
    · rw [h, hC, conjTranspose_zero]
  rw [hS0, zero_mulVec]
  have h0 : wNorm 4 (stateData' H0 E γ p).mass 0 = 0 := by
    simp [wNorm]
  rw [h0]
  exact mul_nonneg hC' (hc_wNorm_nonneg _ _ (hc_state_nonneg _ _ _ hγ _).1 x)

/-- At a positive state with `‖C‖ ≤ 1`, field cap `V`, `γ ≥ 1/V`, `h = (γe^{−s/2})²` and
`s ≤ 1 + log V`, the counting kernel `C_ab/(σ_aσ_b)` has entries at most `3V⁵`. -/
private theorem hc_kernel_le {l : ℕ} [NeZero l] (d : RespData l) (γ s V : ℝ) (hγ : 0 < γ)
    (hV1 : 1 ≤ V) (hγV : 1 / γ ≤ V) (hsV : s ≤ 1 + Real.log V)
    (hhd : d.h = (γ * Real.exp (-s / 2)) ^ 2) (hy : ∀ a, 0 < d.y a) (hop : OpNormLe d.C 1)
    (hFC : FieldCap d V) (a b : Site l) :
    ‖d.C a b / ((Real.sqrt (Real.sqrt d.h * d.y a) * Real.sqrt (Real.sqrt d.h * d.y b) : ℝ) :
      ℂ)‖ ≤ 3 * V ^ 5 := by
  have hV0 : 0 < V := by linarith
  have hh : 0 < d.h := by rw [hhd]; positivity
  set σa := Real.sqrt (Real.sqrt d.h * d.y a) with hσa
  set σb := Real.sqrt (Real.sqrt d.h * d.y b) with hσb
  have hσσ : 0 < σa * σb := mul_pos (Real.sqrt_pos.2 (mul_pos (Real.sqrt_pos.2 hh) (hy a)))
    (Real.sqrt_pos.2 (mul_pos (Real.sqrt_pos.2 hh) (hy b)))
  have hCb : ‖d.C a b‖ ≤ 1 := by
    classical
    have h := hop (Pi.single b 1)
    rw [mulVec_single_one] at h
    have hs1 : ∑ a, ‖(Pi.single b (1 : ℂ) : Site l → ℂ) a‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single b (fun a _ hab => by simp [hab]) (by simp)]
      simp
    rw [hs1, one_pow, one_mul] at h
    have h2 : ‖d.C a b‖ ^ 2 ≤ 1 := le_trans (Finset.single_le_sum
      (f := fun a => ‖d.C.col b a‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)) h
    nlinarith [norm_nonneg (d.C a b)]
  have hyV : ∀ a, 1 / V ≤ d.y a := fun a => by
    have h1 : 1 / d.y a ≤ V := le_trans (le_add_of_nonneg_left (norm_nonneg _)) (hFC a)
    rw [div_le_iff₀ hV0]
    rw [div_le_iff₀ (hy a)] at h1
    linarith
  have hγV' : 1 / V ≤ γ := by
    rw [div_le_iff₀ hV0]
    rw [div_le_iff₀ hγ] at hγV
    linarith
  have hes : 1 / (3 * V) ≤ Real.exp (-s) := by
    have h1 : Real.exp s ≤ 3 * V := by
      calc Real.exp s ≤ Real.exp (1 + Real.log V) := Real.exp_le_exp.2 hsV
        _ = Real.exp 1 * V := by rw [Real.exp_add, Real.exp_log hV0]
        _ ≤ 3 * V := by
            have := Real.exp_one_lt_d9
            nlinarith
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos s) h1
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσσ]
  set t : ℝ := 1 / (3 * V ^ 5) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one (by positivity)]
    nlinarith [one_le_pow₀ (n := 5) hV1]
  have hsq2 : (σa * σb) ^ 2 = d.h * d.y a * d.y b := by
    have h2a : σa ^ 2 = Real.sqrt d.h * d.y a :=
      Real.sq_sqrt (mul_pos (Real.sqrt_pos.2 hh) (hy a)).le
    have h2b : σb ^ 2 = Real.sqrt d.h * d.y b :=
      Real.sq_sqrt (mul_pos (Real.sqrt_pos.2 hh) (hy b)).le
    rw [mul_pow, h2a, h2b]
    have := Real.mul_self_sqrt hh.le
    linear_combination d.y a * d.y b * this
  have hhl : 1 / (3 * V ^ 3) ≤ d.h := by
    have h1 : (1 / V) ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ (by positivity) hγV' 2
    have h2 : (γ * Real.exp (-s / 2)) ^ 2 = γ ^ 2 * Real.exp (-s) := by
      rw [mul_pow, ← Real.exp_natCast_mul]
      ring_nf
    rw [hhd, h2]
    calc 1 / (3 * V ^ 3) = (1 / V) ^ 2 * (1 / (3 * V)) := by field_simp
      _ ≤ γ ^ 2 * Real.exp (-s) := mul_le_mul h1 hes (by positivity) (by positivity)
  have hlow : t ≤ (σa * σb) ^ 2 := by
    rw [hsq2, ht]
    calc 1 / (3 * V ^ 5) = 1 / (3 * V ^ 3) * (1 / V) * (1 / V) := by field_simp
      _ ≤ d.h * d.y a * d.y b :=
        mul_le_mul (mul_le_mul hhl (hyV a) (by positivity) hh.le) (hyV b) (by positivity)
          (mul_pos hh (hy a)).le
  have hσt : t ≤ σa * σb := by nlinarith
  calc ‖d.C a b‖ / (σa * σb) ≤ 1 / t := by
        rw [div_le_div_iff₀ hσσ ht0]
        nlinarith [norm_nonneg (d.C a b)]
    _ = 3 * V ^ 5 := by rw [ht]; field_simp

/-- The entrywise step of the counting kernel between two positive states at times `s ≤ s'`
(`h = (γe^{−s/2})²`): `|√h'G'' − √hG'| ≤ √h'|G'' − G'| + (s' − s)|√hG'|`. -/
private theorem hc_kernel_step {l : ℕ} [NeZero l] (d d' : RespData l) (γ s s' δ B G : ℝ)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hs'0 : 0 ≤ s') (hss : 0 ≤ s' - s) (hsδ : s' - s ≤ δ)
    (hm : 0 < d.m) (hm' : 0 < d'.m)
    (hhd : d.h = (γ * Real.exp (-s / 2)) ^ 2) (hhd' : d'.h = (γ * Real.exp (-s' / 2)) ^ 2)
    (hy : ∀ a, 0 < d.y a) (hy' : ∀ a, 0 < d'.y a) (a b : Site l)
    (hG : ‖gPr d' a b - gPr d a b‖ ≤ G)
    (hT : ‖d.C a b / ((Real.sqrt (Real.sqrt d.h * d.y a) * Real.sqrt (Real.sqrt d.h * d.y b) :
      ℝ) : ℂ)‖ ≤ B) :
    ‖d'.C a b / ((Real.sqrt (Real.sqrt d'.h * d'.y a) * Real.sqrt (Real.sqrt d'.h * d'.y b) :
      ℝ) : ℂ) - d.C a b / ((Real.sqrt (Real.sqrt d.h * d.y a) *
        Real.sqrt (Real.sqrt d.h * d.y b) : ℝ) : ℂ)‖ ≤ G + δ * B := by
  have hh : 0 < d.h := by rw [hhd]; positivity
  have hh' : 0 < d'.h := by rw [hhd']; positivity
  have hsq : Real.sqrt d.h = γ * Real.exp (-s / 2) := by
    rw [hhd, Real.sqrt_sq (by positivity)]
  have hsq' : Real.sqrt d'.h = γ * Real.exp (-s' / 2) := by
    rw [hhd', Real.sqrt_sq (by positivity)]
  have hT0 := hc_kernel d hm hh hy a b
  have hT1 := hc_kernel d' hm' hh' hy' a b
  have hsh : Real.sqrt d'.h = Real.exp (-(s' - s) / 2) * Real.sqrt d.h := by
    rw [hsq', hsq, mul_left_comm, ← Real.exp_add]
    ring_nf
  have hsplit : d'.C a b / ((Real.sqrt (Real.sqrt d'.h * d'.y a) *
      Real.sqrt (Real.sqrt d'.h * d'.y b) : ℝ) : ℂ) - d.C a b / ((Real.sqrt (Real.sqrt d.h *
        d.y a) * Real.sqrt (Real.sqrt d.h * d.y b) : ℝ) : ℂ) =
      ((Real.sqrt d'.h : ℝ) : ℂ) * (gPr d' a b - gPr d a b) +
        ((Real.exp (-(s' - s) / 2) - 1 : ℝ) : ℂ) * (d.C a b / ((Real.sqrt (Real.sqrt d.h *
          d.y a) * Real.sqrt (Real.sqrt d.h * d.y b) : ℝ) : ℂ)) := by
    rw [hT0, hT1, hsh]
    push_cast
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : Real.sqrt d'.h ≤ 1 := by
    rw [hsq']
    have : Real.exp (-s' / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith [Real.exp_pos (-s' / 2)]
  have h2 : |Real.exp (-(s' - s) / 2) - 1| ≤ δ := by
    have he1 : Real.exp (-(s' - s) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have he2 := Real.add_one_le_exp (-(s' - s) / 2)
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hG0 : 0 ≤ G := (norm_nonneg _).trans hG
  calc Real.sqrt d'.h * ‖gPr d' a b - gPr d a b‖ + |Real.exp (-(s' - s) / 2) - 1| *
        ‖d.C a b / ((Real.sqrt (Real.sqrt d.h * d.y a) * Real.sqrt (Real.sqrt d.h * d.y b) :
          ℝ) : ℂ)‖ ≤ 1 * G + δ * B :=
        add_le_add (mul_le_mul h1 hG (norm_nonneg _) zero_le_one)
          (mul_le_mul h2 hT (norm_nonneg _) ((abs_nonneg _).trans h2))
    _ = G + δ * B := by ring

/-- The arithmetic of row R-E: `V²(2|CV^{a₂}| + 3V⁵)N_g^{−(A_F+17)} ≤ 2N_g^{−9/2}` once
`V ≤ N_g`, `3 ≤ N_g`, `2|C| ≤ N_g` and `A_F ≥ max(a₂, 0)`. -/
private theorem hc_overshoot_arith (Ng V C a₂ A2 AF : ℝ) (hNg3 : 3 ≤ Ng) (hV1 : 1 ≤ V)
    (hVN : V ≤ Ng) (hCN : 2 * |C| ≤ Ng) (ha2 : a₂ ≤ A2) (hA20 : 0 ≤ A2) (hAF : A2 ≤ AF) :
    V ^ 2 * ((2 * |C * V ^ a₂| + 3 * V ^ 5) * Ng ^ (-(AF + 17))) ≤
      2 * Ng ^ (-(9 / 2 : ℝ)) := by
  have hNg1 : 1 ≤ Ng := by linarith
  have hNg0 : 0 < Ng := by linarith
  have hV0 : 0 < V := by linarith
  have hVa2 : V ^ a₂ ≤ Ng ^ A2 :=
    (Real.rpow_le_rpow_of_exponent_le hV1 ha2).trans (Real.rpow_le_rpow hV0.le hVN hA20)
  have hK2 : 2 * |C * V ^ a₂| ≤ Ng ^ (1 + A2) := by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hV0 _), Real.rpow_add hNg0, Real.rpow_one]
    calc 2 * (|C| * V ^ a₂) = (2 * |C|) * V ^ a₂ := by ring
      _ ≤ Ng * Ng ^ A2 := mul_le_mul hCN hVa2 (Real.rpow_nonneg hV0.le _) hNg0.le
  have hV5 : 3 * V ^ 5 ≤ Ng ^ (6 : ℝ) := by
    have e6 : Ng ^ (6 : ℝ) = Ng * Ng ^ 5 := by
      rw [Real.rpow_ofNat]
      ring
    rw [e6]
    exact mul_le_mul hNg3 (pow_le_pow_left₀ hV0.le hVN 5) (by positivity) hNg0.le
  have hsum : 2 * |C * V ^ a₂| + 3 * V ^ 5 ≤ 2 * Ng ^ (6 + A2) := by
    have h1 : Ng ^ (1 + A2) ≤ Ng ^ (6 + A2) := Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith)
    have h2 : Ng ^ (6 : ℝ) ≤ Ng ^ (6 + A2) := Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith)
    linarith
  have hV2 : V ^ 2 ≤ Ng ^ (2 : ℝ) := by
    rw [Real.rpow_ofNat]
    exact pow_le_pow_left₀ hV0.le hVN 2
  have e : Ng ^ (2 : ℝ) * (2 * Ng ^ (6 + A2)) * Ng ^ (-(AF + 17)) =
      2 * Ng ^ ((2 : ℝ) + (6 + A2) + -(AF + 17)) := by
    rw [Real.rpow_add hNg0 ((2 : ℝ) + (6 + A2)), Real.rpow_add hNg0 (2 : ℝ) (6 + A2)]
    ring
  have hexp : Ng ^ ((2 : ℝ) + (6 + A2) + -(AF + 17)) ≤ Ng ^ (-(9 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith)
  have hsum0 : 0 ≤ 2 * |C * V ^ a₂| + 3 * V ^ 5 := by positivity
  have hδ0 : 0 < Ng ^ (-(AF + 17)) := Real.rpow_pos_of_pos hNg0 _
  calc V ^ 2 * ((2 * |C * V ^ a₂| + 3 * V ^ 5) * Ng ^ (-(AF + 17)))
      = (V ^ 2 * (2 * |C * V ^ a₂| + 3 * V ^ 5)) * Ng ^ (-(AF + 17)) := by ring
    _ ≤ (Ng ^ (2 : ℝ) * (2 * Ng ^ (6 + A2))) * Ng ^ (-(AF + 17)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hV2 hsum hsum0 (Real.rpow_nonneg hNg0.le _))
          hδ0.le
    _ = 2 * Ng ^ ((2 : ℝ) + (6 + A2) + -(AF + 17)) := e
    _ ≤ 2 * Ng ^ (-(9 / 2 : ℝ)) := by linarith

/-- The overshoot at a step between two positive root states of `H₀ + diag Z` (row R-E): from
the joint caps of `G'` at the first state, the step sizes and the arithmetic of the row. -/
private theorem hc_overshoot_on {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
    (E γ q aH c a₀ a₂ C A2 AF Ng C₁ : ℝ)
    (hS : ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ V s : ℝ)
      (Z : Site l → ℝ), BaseMat H0 aH V → |E| ≤ 4 → 0 < γ → γ ≤ 1 → 1 ≤ V →
      1 / γ ≤ V → (l : ℝ) ^ 2 ≤ V → 0 ≤ s → s ≤ 1 + Real.log V → CappedPt H0 E γ q V Z s →
      ∀ a b : Site l,
        JointCap (fun p => Real.log (rootField' H0 E γ p a).im) Z s (c * V ^ (-a₀))
          (C * V ^ a₂) ∧
        JointCap (fun p => (rootField' H0 E γ p a).re) Z s (c * V ^ (-a₀)) (C * V ^ a₂) ∧
        JointCap (fun p => (rootField' H0 E γ p a).im) Z s (c * V ^ (-a₀)) (C * V ^ a₂) ∧
        JointCap (fun p => (analyticQ (stateG' H0 E γ p) (remVar γ p.2) a b).re) Z s
          (c * V ^ (-a₀)) (C * V ^ a₂) ∧
        JointCap (fun p => (analyticQ (stateG' H0 E γ p) (remVar γ p.2) a b).im) Z s
          (c * V ^ (-a₀)) (C * V ^ a₂) ∧
        JointCap (fun p => (gPr (stateData' H0 E γ p) a b).re) Z s (c * V ^ (-a₀))
          (C * V ^ a₂) ∧
        JointCap (fun p => (gPr (stateData' H0 E γ p) a b).im) Z s (c * V ^ (-a₀))
          (C * V ^ a₂))
    (hA20 : 0 ≤ A2) (ha2 : a₂ ≤ A2) (hAF : A2 ≤ AF) (hNg3 : 3 ≤ Ng)
    (hCN : 2 * |C| ≤ Ng) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hγl : 1 / γ ≤ (l : ℝ) ^ 2)
    (hlN : (l : ℝ) ^ 2 ≤ Ng) (hB : BaseMat H0 aH ((l : ℝ) ^ 2)) (hE : |E| ≤ 4)
    {q' J Ac KV K40 : ℝ} {n : ℕ} {g : GridNodes n} {k : ℕ} {Z Z' : Site l → ℝ} {s' : ℝ}
    (hq' : q' = q) (hZg : Z ∈ respGuardSet' H0 E γ q' J Ac KV K40 ((l : ℝ) ^ 2) 40 g k)
    (hdom' : (Z', s') ∈ rootDomain' H0 E γ) (hs0 : 0 ≤ gridTime g k)
    (hsV : gridTime g k ≤ 1 + Real.log ((l : ℝ) ^ 2)) (hΔ0 : 0 ≤ s' - gridTime g k)
    (hstepS : |s' - gridTime g k| ≤ Ng ^ (-(AF + 17)))
    (hstepZ : ‖Z' - Z‖ ≤ Ng ^ (-(AF + 17)))
    (hrad : Ng ^ (-(AF + 17)) ≤ c * ((l : ℝ) ^ 2) ^ (-a₀))
    (hG : GlobalNorm (stateData' H0 E γ (Z, gridTime g k)) C₁) :
    GlobalNorm (stateData' H0 E γ (Z', s')) (C₁ + 2 * Ng ^ (-(9 / 2 : ℝ))) := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
  have hNg0 : 0 < Ng := by linarith
  set s := gridTime g k with hsdef
  set δ : ℝ := Ng ^ (-(AF + 17)) with hδdef
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hNg0 _
  obtain ⟨hdom, ⟨hQ, -⟩, hFC⟩ := hZg
  have hcap : CappedPt H0 E γ q ((l : ℝ) ^ 2) Z s := ⟨hdom, hq' ▸ hQ, hFC⟩
  obtain ⟨hy, hop, -, -⟩ := hc_state_root hB.1 hγ hdom
  obtain ⟨hy', -, -, -⟩ := hc_state_root hB.1 hγ hdom'
  have hcapS := hS l H0 E γ ((l : ℝ) ^ 2) s Z hB hE hγ hγ1 hV1 hγl le_rfl hs0 hsV hcap
  set d := stateData' H0 E γ (Z, s) with hd
  set d' := stateData' H0 E γ (Z', s') with hd'
  have hm : 0 < d.m := by
    change (0 : ℝ) < 1 / γ
    positivity
  have hm' : 0 < d'.m := by
    change (0 : ℝ) < 1 / γ
    positivity
  have hhd : d.h = (γ * Real.exp (-s / 2)) ^ 2 := hc_h_eq _ _ _ hγ (Z, s)
  have hhd' : d'.h = (γ * Real.exp (-s' / 2)) ^ 2 := hc_h_eq _ _ _ hγ (Z', s')
  have hh : 0 < d.h := by rw [hhd]; positivity
  have hh' : 0 < d'.h := by rw [hhd']; positivity
  set σ : Site l → ℝ := fun a => Real.sqrt (Real.sqrt d.h * d.y a) with hσ
  set σ' : Site l → ℝ := fun a => Real.sqrt (Real.sqrt d'.h * d'.y a) with hσ'
  have hσ0 : ∀ a, 0 < σ a := fun a => Real.sqrt_pos.2 (mul_pos (Real.sqrt_pos.2 hh) (hy a))
  have hσ0' : ∀ a, 0 < σ' a := fun a => Real.sqrt_pos.2 (mul_pos (Real.sqrt_pos.2 hh') (hy' a))
  have hσ4 : ∀ a, d.mass a = σ a ^ 4 := fun a => by
    have h2 : σ a ^ 2 = Real.sqrt d.h * d.y a :=
      Real.sq_sqrt (mul_pos (Real.sqrt_pos.2 hh) (hy a)).le
    rw [show σ a ^ 4 = (σ a ^ 2) ^ 2 by ring, h2, mul_pow, Real.sq_sqrt hh.le]
    rfl
  have hσ4' : ∀ a, d'.mass a = σ' a ^ 4 := fun a => by
    have h2 : σ' a ^ 2 = Real.sqrt d'.h * d'.y a :=
      Real.sq_sqrt (mul_pos (Real.sqrt_pos.2 hh') (hy' a)).le
    rw [show σ' a ^ 4 = (σ' a ^ 2) ^ 2 by ring, h2, mul_pow, Real.sq_sqrt hh'.le]
    rfl
  -- the caps of `G'` give its step
  set K : ℝ := C * ((l : ℝ) ^ 2) ^ a₂ with hK
  have hmax : max ‖Z' - Z‖ |s' - s| ≤ δ := max_le hstepZ hstepS
  have hmax0 : 0 ≤ max ‖Z' - Z‖ |s' - s| := le_max_of_le_left (norm_nonneg _)
  have hKm : K * max ‖Z' - Z‖ |s' - s| ≤ |K| * δ :=
    (mul_le_mul_of_nonneg_right (le_abs_self K) hmax0).trans
      (mul_le_mul_of_nonneg_left hmax (abs_nonneg K))
  have hlipG : ∀ a b, ‖gPr d' a b - gPr d a b‖ ≤ 2 * |K| * δ := fun a b => by
    obtain ⟨-, -, -, -, -, hre, him⟩ := hcapS a b
    have h1 : |(gPr d' a b).re - (gPr d a b).re| ≤ K * max ‖Z' - Z‖ |s' - s| :=
      hc_jointCap_lip _ Z s _ K hre Z' s' (hstepZ.trans hrad) (hstepS.trans hrad)
    have h2 : |(gPr d' a b).im - (gPr d a b).im| ≤ K * max ‖Z' - Z‖ |s' - s| :=
      hc_jointCap_lip _ Z s _ K him Z' s' (hstepZ.trans hrad) (hstepS.trans hrad)
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im]
    linarith
  have hdiff : ∀ a b, ‖d'.C a b / ((σ' a * σ' b : ℝ) : ℂ) - d.C a b / ((σ a * σ b : ℝ) : ℂ)‖ ≤
      (2 * |K| + 3 * ((l : ℝ) ^ 2) ^ 5) * δ := fun a b => by
    have h := hc_kernel_step d d' γ s s' δ (3 * ((l : ℝ) ^ 2) ^ 5) (2 * |K| * δ) hγ hγ1
      (by linarith) hΔ0 ((le_abs_self _).trans hstepS) hm hm' hhd hhd' hy hy' a b (hlipG a b)
      (hc_kernel_le d γ s ((l : ℝ) ^ 2) hγ hV1 hγl hsV hhd hy hop hFC a b)
    calc _ ≤ 2 * |K| * δ + δ * (3 * ((l : ℝ) ^ 2) ^ 5) := h
      _ = (2 * |K| + 3 * ((l : ℝ) ^ 2) ^ 5) * δ := by ring
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
    simp [Site, ZMod.card, sq]
  have hfinal := hc_overshoot_arith Ng ((l : ℝ) ^ 2) C a₂ A2 AF hNg3 hV1 hlN hCN ha2 hA20 hAF
  rw [← hcard] at hfinal
  have hε0 : 0 ≤ (2 * |K| + 3 * ((l : ℝ) ^ 2) ^ 5) * δ := by positivity
  intro S hSm x
  have hW : 0 ≤ wNorm (4 / 3) d'.mass x :=
    hc_wNorm_nonneg _ _ (fun a => by rw [hσ4' a]; positivity) x
  have hfin : C₁ + (Fintype.card (Site l) : ℝ) ^ 2 * ((2 * |K| + 3 * ((l : ℝ) ^ 2) ^ 5) * δ) ≤
      C₁ + 2 * Ng ^ (-(9 / 2 : ℝ)) := by
    rw [hcard] at hfinal ⊢
    linarith
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hSm
  rcases hSm with h | h
  · rw [h]
    exact (hc_transfer d.mass d'.mass σ σ' hσ0 hσ0' hσ4 hσ4' d.C d'.C C₁ _ hε0 hdiff
      (hG d.C (Set.mem_insert _ _)) x).trans (mul_le_mul_of_nonneg_right hfin hW)
  · rw [h]
    have hstar : ∀ (A : Matrix (Site l) (Site l) ℂ) (τ : Site l → ℝ) (a b : Site l),
        Aᴴ a b / ((τ a * τ b : ℝ) : ℂ) = star (A b a / ((τ b * τ a : ℝ) : ℂ)) := by
      intro A τ a b
      rw [conjTranspose_apply, star_div₀, mul_comm (τ b)]
      congr 1
      exact (Complex.conj_ofReal _).symm
    have hdiffH : ∀ a b, ‖d'.Cᴴ a b / ((σ' a * σ' b : ℝ) : ℂ) -
        d.Cᴴ a b / ((σ a * σ b : ℝ) : ℂ)‖ ≤ (2 * |K| + 3 * ((l : ℝ) ^ 2) ^ 5) * δ :=
      fun a b => by
        rw [hstar, hstar, ← star_sub, norm_star]
        exact hdiff b a
    exact (hc_transfer d.mass d'.mass σ σ' hσ0 hσ0' hσ4 hσ4' d.Cᴴ d'.Cᴴ C₁ _ hε0 hdiffH
      (hG d.Cᴴ (Set.mem_insert_of_mem _ rfl)) x).trans (mul_le_mul_of_nonneg_right hfin hW)


/-! ### Helpers: the singleton probes -/

/-- `torusDist` is symmetric. -/
private theorem hc_torusDist_comm {l : ℕ} (a b : Site l) : torusDist a b = torusDist b a := by
  simp only [torusDist, cyclicDist, min_comm (a.1 - b.1).val, min_comm (a.2 - b.2).val]

/-- `ρ_{x{b}} = ρ_{bx}`. -/
private theorem hc_rhoSet_single {l : ℕ} [NeZero l] (d : RespData l) (b x : Site l) :
    rhoSet d {b} x = d.rho b x := by
  unfold rhoSet
  rw [dite_eq_left (Finset.singleton_nonempty b), Finset.inf'_singleton]
  unfold RespData.rho
  rw [hc_torusDist_comm]

/-- The singleton outputs (§7.2.1): for `ξ = e_b`, `|z_x|² = |ẑ_x|² = 𝔪y_bP_bx` at a state
with `𝔪, h, y > 0` and `D` symmetric. -/
private theorem hc_out_sq {l : ℕ} [NeZero l] (d : RespData l) (hm : 0 < d.m) (hh : 0 < d.h)
    (hy : ∀ a, 0 < d.y a) (hDs : ∀ a b, d.D a b = d.D b a) (o : Bool) (b x : Site l) :
    ‖probeOut o d (Pi.single b 1) x‖ ^ 2 = d.m * d.y b * d.P b x := by
  classical
  have hβ : d.β = d.h * d.m := by
    unfold RespData.h
    field_simp
  have hβ0 : 0 < d.β := by rw [hβ]; positivity
  have hCn : ∀ a a', ‖d.C a a'‖ = d.β * Real.sqrt (d.y a) * ‖d.G a a'‖ * Real.sqrt (d.y a') :=
    fun a a' => by
      simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hβ0, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsq : ∀ a : Site l, (Real.sqrt (d.y a)) ^ 2 = d.y a := fun a => Real.sq_sqrt (hy a).le
  have hDbx : d.P b x = d.mass x * (d.β ^ 2 * d.y b * d.y x * ‖d.G b x‖ ^ 2) /
      (d.m * d.mass b * d.mass x) := by
    unfold RespData.P RespData.D
    rw [hCn, mul_pow, mul_pow, mul_pow, hsq b, hsq x]
    ring
  have hDxb : d.P b x = d.mass x * (d.β ^ 2 * d.y x * d.y b * ‖d.G x b‖ ^ 2) /
      (d.m * d.mass x * d.mass b) := by
    unfold RespData.P
    rw [hDs b x]
    unfold RespData.D
    rw [hCn, mul_pow, mul_pow, mul_pow, hsq b, hsq x]
    ring
  have hyb := hy b
  have hyx := hy x
  have hsqx : Real.sqrt (d.h * d.y x) ^ 2 = d.h * d.y x := Real.sq_sqrt (by positivity)
  cases o
  · change ‖((d.m * Real.sqrt (d.h * d.y x) : ℝ) : ℂ) * (d.Gᴴ *ᵥ Pi.single b 1) x‖ ^ 2 = _
    rw [mulVec_single_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, col_apply,
      conjTranspose_apply, norm_star, mul_pow, sq_abs, mul_pow, hsqx, hDbx, hβ]
    unfold RespData.mass
    field_simp
  · change ‖((d.m * Real.sqrt (d.h * d.y x) : ℝ) : ℂ) * (d.G *ᵥ Pi.single b 1) x‖ ^ 2 = _
    rw [mulVec_single_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, col_apply,
      mul_pow, sq_abs, mul_pow, hsqx, hDxb, hβ]
    unfold RespData.mass
    field_simp

/-- The singleton ratio: if `|z_x|² = K P_bx` with `K > 0` and `∑_x P_bx = 1`, then
`F_v(z)/R² = ∑_x v_x⁴c_xD_bx²`. -/
private theorem hc_ratio_single {l : ℕ} [NeZero l] (d : RespData l) (hc : ∀ a, 0 < d.mass a)
    (b : Site l) (hP : ∑ x, d.P b x = 1) (z : Site l → ℂ) (K : ℝ) (hK : 0 < K)
    (hz : ∀ x, ‖z x‖ ^ 2 = K * d.P b x) (v : Site l → ℝ) :
    probeF d v z / sqSum z ^ 2 = ∑ x, v x ^ 4 * d.mass x * d.D b x ^ 2 := by
  have hR : sqSum z = K := by
    unfold sqSum
    simp_rw [hz]
    rw [← Finset.mul_sum, hP, mul_one]
  rw [hR]
  unfold probeF
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h4 : ‖z x‖ ^ 4 = (‖z x‖ ^ 2) ^ 2 := by ring
  rw [h4, hz]
  unfold RespData.P
  have := hc x
  field_simp


/-- The row `∑_x c_xρ_{bx}^{2k}D_{bx}²` is at most `J_k`. -/
private theorem hc_row_le_Jk {l : ℕ} [NeZero l] (d : RespData l) (k : ℕ) (b : Site l) :
    ∑ x, d.mass x * d.rho b x ^ (2 * k) * d.D b x ^ 2 ≤ d.J k :=
  le_ciSup (f := fun a => ∑ x, d.mass x * d.rho a x ^ (2 * k) * d.D a x ^ 2)
    (Set.finite_range _).bddAbove b

/-- The rows of `J_k` are nonnegative at nonnegative masses. -/
private theorem hc_row_nonneg {l : ℕ} [NeZero l] (d : RespData l) (hc : ∀ a, 0 ≤ d.mass a)
    (k : ℕ) (b : Site l) : 0 ≤ ∑ x, d.mass x * d.rho b x ^ (2 * k) * d.D b x ^ 2 :=
  Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (hc x) (pow_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) _)) (sq_nonneg _)

/-- A positive state (the root states of §9.1): `𝔪, h, y > 0`, `∑_x P_bx = 1` and `D`
symmetric. -/
def highClosure_pos {l : ℕ} [NeZero l] (d : RespData l) : Prop :=
  0 < d.m ∧ 0 < d.h ∧ (∀ a, 0 < d.y a) ∧ (∀ a, ∑ x, d.P a x = 1) ∧ ∀ a b, d.D a b = d.D b a

/-- `Y_m` of a singleton probe (§7.2.1): `(d_mα)^{4m}` times row `b` of `J_{2m}`. -/
private theorem hc_ratioYm_single {l : ℕ} [NeZero l] (d : RespData l) (hd : highClosure_pos d)
    (o : Bool) (b : Site l) (α w : ℝ) (m : ℕ) :
    ratioYm d α w m {b} (probeOut o d (Pi.single b 1)) =
      (w * α) ^ (4 * m) * ∑ x, d.mass x * d.rho b x ^ (2 * (2 * m)) * d.D b x ^ 2 := by
  obtain ⟨hm, hh, hy, hP, hDs⟩ := hd
  have hc : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
  unfold ratioYm
  rw [hc_ratio_single d hc b (hP b) _ (d.m * d.y b) (mul_pos hm (hy b))
    (hc_out_sq d hm hh hy hDs o b), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hc_rhoSet_single]
  ring

/-- `Y₀` of a singleton probe (§7.2.1) at `0 ≤ α ≤ 1` is at most `(J₀ + J₆₀)/H`. -/
private theorem hc_ratioY0_single {l : ℕ} [NeZero l] (d : RespData l) (hd : highClosure_pos d)
    (o : Bool) (b : Site l) (H α : ℝ) (hH : 0 < H) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ratioY0 d H α {b} (probeOut o d (Pi.single b 1)) ≤ (d.J 0 + d.J 60) / H := by
  have hd' := hd
  obtain ⟨hm, hh, hy, hP, hDs⟩ := hd
  have hc : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
  have hK : 0 < d.m * d.y b := mul_pos hm (hy b)
  have hz := hc_out_sq d hm hh hy hDs o b
  have hR : 0 < sqSum (probeOut o d (Pi.single b 1)) := by
    unfold sqSum
    simp_rw [hz]
    rw [← Finset.mul_sum, hP b, mul_one]
    exact hK
  have e : ratioY0 d H α {b} (probeOut o d (Pi.single b 1)) =
      (probeF d (fun _ => 1) (probeOut o d (Pi.single b 1)) /
          sqSum (probeOut o d (Pi.single b 1)) ^ 2 +
        probeF d (fun x => (α * rhoSet d {b} x) ^ 30) (probeOut o d (Pi.single b 1)) /
          sqSum (probeOut o d (Pi.single b 1)) ^ 2) / H := by
    unfold ratioY0
    field_simp
  rw [e, hc_ratio_single d hc b (hP b) _ _ hK hz, hc_ratio_single d hc b (hP b) _ _ hK hz]
  apply div_le_div_of_nonneg_right _ hH.le
  apply add_le_add
  · refine le_trans (le_of_eq ?_) (hc_row_le_Jk d 0 b)
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  · refine le_trans (Finset.sum_le_sum fun x _ => ?_) (hc_row_le_Jk d 60 b)
    rw [hc_rhoSet_single]
    have hρ : 0 ≤ d.rho b x := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    have hα : α ^ 120 ≤ 1 := pow_le_one₀ hα0 hα1
    have e2 : ((α * d.rho b x) ^ 30) ^ 4 * d.mass x * d.D b x ^ 2 =
        α ^ 120 * (d.mass x * d.rho b x ^ (2 * 60) * d.D b x ^ 2) := by ring
    rw [e2]
    have h0 : 0 ≤ d.mass x * d.rho b x ^ (2 * 60) * d.D b x ^ 2 :=
      mul_nonneg (mul_nonneg (hc x).le (pow_nonneg hρ _)) (sq_nonneg _)
    nlinarith

/-- Off the root domain every `J_k` vanishes: the masses are zero. -/
private theorem hc_J_off {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) (hp : p ∉ rootDomain' H0 E γ) (k : ℕ) :
    (stateData' H0 E γ p).J k = 0 := by
  have hν : rootField' H0 E γ p = 0 := by
    unfold rootField'
    rw [dite_eq_right hp]
  have hc : ∀ a, (stateData' H0 E γ p).mass a = 0 := fun a => by
    have hy : (stateData' H0 E γ p).y a = 0 := by
      change (rootField' H0 E γ p a).im = 0
      rw [hν]
      simp
    unfold RespData.mass
    rw [hy]
    ring
  unfold RespData.J
  simp [hc]

/-- A positive root state: on the root domain, for a real symmetric base and `γ > 0`. -/
private theorem hc_pos_root {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}
    (hH : RealSym H0) {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) : highClosure_pos (stateData' H0 E γ p) := by
  obtain ⟨hy, -, hP, hDs⟩ := hc_state_root hH hγ hp
  refine ⟨?_, ?_, hy, hP, hDs⟩
  · change (0 : ℝ) < 1 / γ
    positivity
  · rw [hc_h_eq _ _ _ hγ p]
    positivity


/-- The union bound of row J3, first term: `V·N_F·48(1 + kΔ)e^{−X} ≤ V^{−D}/2` for
`N_F ≤ 12kp + 1`, `0 ≤ Δ ≤ p` and `X ≥ (D + 3 + log(2·1248k²))p`, `p = 1 + log V`. -/
private theorem hc_term1 (k : ℕ) (hk : 1 ≤ k) (V D Nm Δ X : ℝ) (hV : 1 ≤ V) (hD : 0 < D)
    (hNm : Nm ≤ 12 * k * (1 + Real.log V) + 1) (hΔ0 : 0 ≤ Δ)
    (hΔ : Δ ≤ 1 + Real.log V)
    (hX : (D + 3 + Real.log (2 * (1248 * (k : ℝ) ^ 2))) * (1 + Real.log V) ≤ X) :
    V * Nm * (48 * (1 + k * Δ) * Real.exp (-X)) ≤ V ^ (-D) / 2 := by
  have hV0 : 0 < V := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog0 : 0 ≤ Real.log V := Real.log_nonneg hV
  have hlogV : Real.log V ≤ V - 1 := Real.log_le_sub_one_of_pos hV0
  set p := 1 + Real.log V with hp
  set C : ℝ := 1248 * (k : ℝ) ^ 2 with hC
  have hC1 : 1 ≤ 2 * C := by nlinarith
  have hlC : 0 ≤ Real.log (2 * C) := Real.log_nonneg hC1
  have hkV : 1 ≤ k * V := by nlinarith
  have hNm' : Nm ≤ 13 * k * V := by nlinarith
  have hkΔ : 1 + k * Δ ≤ 2 * k * V := by nlinarith
  have hpoly : V * Nm * (48 * (1 + k * Δ)) ≤ C * V ^ 3 := by
    have h1 : V * Nm ≤ V * (13 * k * V) := mul_le_mul_of_nonneg_left hNm' hV0.le
    have h2 : 0 ≤ 1 + k * Δ := by positivity
    calc V * Nm * (48 * (1 + k * Δ)) ≤ V * (13 * k * V) * (48 * (2 * k * V)) :=
          mul_le_mul h1 (by linarith) (by positivity) (by positivity)
      _ = C * V ^ 3 := by rw [hC]; ring
  have hexp : Real.exp (-X) ≤ V ^ (-(D + 3)) * (1 / (2 * C)) := by
    have e1 : V ^ (-(D + 3)) = Real.exp (-(D + 3) * Real.log V) := by
      rw [Real.rpow_def_of_pos hV0]
      ring_nf
    have e2 : 1 / (2 * C) = Real.exp (-Real.log (2 * C)) := by
      rw [Real.exp_neg, Real.exp_log (by linarith), one_div]
    rw [e1, e2, ← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith
  have hVD : V ^ (3 : ℕ) * V ^ (-(D + 3)) = V ^ (-D) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hV0]
    congr 1
    push_cast
    ring
  have hC0 : 0 < C := by linarith
  calc V * Nm * (48 * (1 + k * Δ) * Real.exp (-X))
      = V * Nm * (48 * (1 + k * Δ)) * Real.exp (-X) := by ring
    _ ≤ C * V ^ 3 * (V ^ (-(D + 3)) * (1 / (2 * C))) :=
        mul_le_mul hpoly hexp (Real.exp_pos _).le (by positivity)
    _ = V ^ (3 : ℕ) * V ^ (-(D + 3)) / 2 := by field_simp
    _ = V ^ (-D) / 2 := by rw [hVD]

/-- The union bound of row J3, second term: `V·N_F·24e^{−N_g/2} ≤ V^{−D}/2` for
`N_F ≤ 12kp + 1`, `V ≤ N_g` and `N_g^{n₀}e^{−N_g/2} ≤ 1/(624k)` with `n₀ ≥ D + 2`. -/
private theorem hc_term2 (k : ℕ) (hk : 1 ≤ k) (V D Nm Ng : ℝ) (n0 : ℕ) (hV : 1 ≤ V)
    (hVN : V ≤ Ng) (hD : 0 < D) (hn0 : D + 2 ≤ n0)
    (hNm : Nm ≤ 12 * k * (1 + Real.log V) + 1)
    (hNe : Ng ^ n0 * Real.exp (-Ng / 2) ≤ 1 / (624 * k)) :
    V * Nm * (12 * (2 * Real.exp (-Ng / 2))) ≤ V ^ (-D) / 2 := by
  have hV0 : 0 < V := by linarith
  have hNg1 : 1 ≤ Ng := by linarith
  have hNg0 : 0 < Ng := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlogV : Real.log V ≤ V - 1 := Real.log_le_sub_one_of_pos hV0
  have hkV : 1 ≤ k * V := by nlinarith
  have hNm' : Nm ≤ 13 * k * V := by nlinarith
  set e := Real.exp (-Ng / 2) with he
  have he0 : 0 < e := Real.exp_pos _
  have h1 : V * Nm ≤ 13 * k * Ng ^ 2 := by
    calc V * Nm ≤ V * (13 * k * V) := mul_le_mul_of_nonneg_left hNm' hV0.le
      _ = 13 * k * V ^ 2 := by ring
      _ ≤ 13 * k * Ng ^ 2 := by gcongr
  have h2 : Ng ^ (2 : ℕ) = Ng ^ (-D) * Ng ^ (2 + D) := by
    rw [← Real.rpow_add hNg0, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have h3 : Ng ^ (2 + D) ≤ Ng ^ n0 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith)
  have h4 : Ng ^ (-D) ≤ V ^ (-D) := Real.rpow_le_rpow_of_nonpos hV0 hVN (by linarith)
  have hND : 0 ≤ Ng ^ (-D) := Real.rpow_nonneg hNg0.le _
  have hk0 : (0 : ℝ) < 624 * k := by positivity
  calc V * Nm * (12 * (2 * e)) ≤ 13 * k * Ng ^ 2 * (24 * e) := by
        have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 24 * e by positivity)
        linarith
    _ = 312 * k * Ng ^ (-D) * (Ng ^ (2 + D) * e) := by rw [h2]; ring
    _ ≤ 312 * k * Ng ^ (-D) * (Ng ^ n0 * e) := by
        gcongr
    _ ≤ 312 * k * Ng ^ (-D) * (1 / (624 * k)) := by gcongr
    _ = Ng ^ (-D) / 2 := by field_simp; ring
    _ ≤ V ^ (-D) / 2 := by linarith

/-- `N_g^{n}e^{−N_g/2} ≤ ε` for all large `N_g`. -/
private theorem hc_exp_small (n0 : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N1 : ℝ, ∀ Ng : ℝ, N1 ≤ Ng → Ng ^ n0 * Real.exp (-Ng / 2) ≤ ε := by
  have ht := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n0
  have hε' : 0 < ε / 2 ^ n0 := by positivity
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 ht).2 _ hε')
  refine ⟨2 * N1, fun Ng hNg => ?_⟩
  have h := (hN1 (Ng / 2) (by linarith)).le
  have e : Ng ^ n0 * Real.exp (-Ng / 2) = 2 ^ n0 * ((Ng / 2) ^ n0 * Real.exp (-(Ng / 2))) := by
    rw [div_pow, neg_div]
    field_simp
  rw [e]
  calc 2 ^ n0 * ((Ng / 2) ^ n0 * Real.exp (-(Ng / 2))) ≤ 2 ^ n0 * (ε / 2 ^ n0) := by gcongr
    _ = ε := by field_simp


/-- The mesh ends of row J3: for a spacing `η > 0` there are ends `k₀ ≤ e_i ≤ n`,
`i ≤ ⌊s_n/η⌋`, such that every node `k₀ ≤ K ≤ n` has an end `e_i ≥ K` with
`s_{e_i} ≤ s_K + η`. -/
private theorem hc_meshEnd {n : ℕ} (g : GridNodes n) (η : ℝ) (hη : 0 < η) (k₀ : ℕ)
    (hk₀ : k₀ ≤ n) :
    ∃ e : ℕ → ℕ, (∀ i, k₀ ≤ e i ∧ e i ≤ n) ∧ ∀ K, k₀ ≤ K → K ≤ n →
      ∃ i < ⌊gridTime g n / η⌋₊ + 1, K ≤ e i ∧ gridTime g (e i) ≤ gridTime g K + η := by
  classical
  refine ⟨fun i => max k₀ (Nat.findGreatest (fun K => gridTime g K ≤ (i + 1) * η) n),
    fun i => ⟨le_max_left _ _, max_le hk₀ (Nat.findGreatest_le n)⟩, fun K hK hKn => ?_⟩
  set i := ⌊gridTime g K / η⌋₊ with hi
  have hs0 : 0 ≤ gridTime g K / η := div_nonneg (hc_time_nonneg g K) hη.le
  have hlt : gridTime g K < (i + 1) * η := by
    have := Nat.lt_floor_add_one (gridTime g K / η)
    rw [div_lt_iff₀ hη] at this
    exact this
  have hle : (i : ℝ) * η ≤ gridTime g K := by
    have := Nat.floor_le hs0
    rw [le_div_iff₀ hη] at this
    exact this
  have hP : gridTime g K ≤ ((i : ℕ) + 1 : ℝ) * η := hlt.le
  have hKF : K ≤ Nat.findGreatest (fun K => gridTime g K ≤ ((i : ℕ) + 1 : ℝ) * η) n :=
    Nat.le_findGreatest hKn hP
  refine ⟨i, Nat.lt_succ_of_le (Nat.floor_le_floor (div_le_div_of_nonneg_right
    (hc_time_le_last g K) hη.le)), le_max_of_le_right hKF, ?_⟩
  have hmax : max k₀ (Nat.findGreatest (fun K => gridTime g K ≤ ((i : ℕ) + 1 : ℝ) * η) n) =
      Nat.findGreatest (fun K => gridTime g K ≤ ((i : ℕ) + 1 : ℝ) * η) n :=
    max_eq_right (hK.trans hKF)
  simp only
  rw [hmax]
  have := Nat.findGreatest_spec (P := fun K => gridTime g K ≤ ((i : ℕ) + 1 : ℝ) * η) hKn hP
  linarith

/-- The number of mesh ends at spacing `log 2/(8k)`: `⌊s_n/η⌋ + 1 ≤ 12kp + 1` for
`0 ≤ s_n ≤ p`. -/
private theorem hc_meshCount (k : ℕ) (hk : 1 ≤ k) (sn p : ℝ) (hs0 : 0 ≤ sn) (hsp : sn ≤ p) :
    ((⌊sn / (Real.log 2 / (8 * k))⌋₊ + 1 : ℕ) : ℝ) ≤ 12 * k * p + 1 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl2 := Real.log_two_gt_d9
  have hη : 0 < Real.log 2 / (8 * k) := by positivity
  push_cast
  have h1 := Nat.floor_le (div_nonneg hs0 hη.le)
  have h2 : sn / (Real.log 2 / (8 * k)) ≤ 12 * k * p := by
    rw [div_le_iff₀ hη]
    have hp0 : 0 ≤ p := hs0.trans hsp
    calc sn ≤ p := hsp
      _ ≤ 12 * k * p * (Real.log 2 / (8 * k)) := by
          field_simp
          nlinarith
  linarith


/-- Row J1: at a positive state with `d_m^{4m}J_{2m} ≥ 2` and `α^{4m} ≥ 1/2`, the singleton
probe at a maximizing site `b` has `Y_m ≥ 1` in the orientation `ẑ`. -/
private theorem hc_hit {l : ℕ} [NeZero l] (d : RespData l) (hd : highClosure_pos d) (w α : ℝ)
    (m : ℕ) (hα : 1 / 2 ≤ α ^ (4 * m)) (hbad : 2 ≤ w ^ (4 * m) * d.J (2 * m)) :
    ∃ b : Site l, 1 ≤ ratioYm d α w m {b} (probeZhat d (Pi.single b 1)) := by
  obtain ⟨b, hb⟩ := exists_eq_ciSup_of_finite
    (f := fun a => ∑ x, d.mass x * d.rho a x ^ (2 * (2 * m)) * d.D a x ^ 2)
  refine ⟨b, ?_⟩
  have h := hc_ratioYm_single d hd false b α w m
  change ratioYm d α w m {b} (probeZhat d (Pi.single b 1)) = _ at h
  rw [h, hb, mul_pow]
  change 1 ≤ w ^ (4 * m) * α ^ (4 * m) * d.J (2 * m)
  nlinarith

/-- Row J2: at a positive start state with `J₀ ≤ J`, `J₆₀ ≤ K₆₀`, `H ≥ 8(J + max(K₆₀, 0))`,
`s ≤ f` and `d_m^{4m}J_{2m} ≤ 10^{−12}` for `m ∈ 𝓜`, every singleton probe starts good. -/
private theorem hc_good {l : ℕ} [NeZero l] (sc : Schedule) (d : RespData l)
    (hd : highClosure_pos d) (H s f J K60 : ℝ) (hH : 8 * (J + max K60 0) ≤ H) (hH0 : 0 < H)
    (hsf : s ≤ f) (hJ0 : d.J 0 ≤ J) (hJ60 : d.J 60 ≤ K60)
    (hst : ∀ m ∈ sc.orders, sc.dw m s ^ (4 * m) * d.J (2 * m) ≤ 10 ^ (-12 : ℤ)) (b : Site l) :
    GoodStart sc d H s f {b} (Pi.single b 1) := by
  have hα0 : 0 ≤ Real.exp ((s - f) / 4) := (Real.exp_pos _).le
  have hα1 : Real.exp ((s - f) / 4) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hR : ∀ o : Bool, RatiosLe sc d H s f {b} (probeOut o d (Pi.single b 1)) (1 / 8) := by
    intro o
    refine ⟨(hc_ratioY0_single d hd o b H _ hH0 hα0 hα1).trans ?_, fun m hm => ?_⟩
    · rw [div_le_iff₀ hH0]
      have := le_max_left K60 0
      linarith
    · rw [hc_ratioYm_single d hd o b, mul_pow]
      have hc : ∀ a, 0 ≤ d.mass a := fun a => mul_nonneg hd.2.1.le (sq_nonneg _)
      have hrow := hc_row_le_Jk d (2 * m) b
      have hrow0 := hc_row_nonneg d hc (2 * m) b
      have hw : 0 ≤ sc.dw m s ^ (4 * m) := by
        rw [pow_mul]
        positivity
      have hα : Real.exp ((s - f) / 4) ^ (4 * m) ≤ 1 := pow_le_one₀ hα0 hα1
      have hα' : 0 ≤ Real.exp ((s - f) / 4) ^ (4 * m) := pow_nonneg hα0 _
      have h12 := hst m hm
      have h12' : (10 : ℝ) ^ (-12 : ℤ) ≤ 1 / 8 := by norm_num
      calc sc.dw m s ^ (4 * m) * Real.exp ((s - f) / 4) ^ (4 * m) *
            ∑ x, d.mass x * d.rho b x ^ (2 * (2 * m)) * d.D b x ^ 2
          ≤ sc.dw m s ^ (4 * m) * 1 * d.J (2 * m) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hα hw) hrow hrow0 (by positivity)
        _ ≤ 1 / 8 := by rw [mul_one]; exact h12.trans h12'
  exact ⟨hR true, hR false⟩


/-- The choice of `c_vol` (rows J3 and `γ₀`): with `p ≤ c_vol/γ`,
`c_vol = min(κ/λ, γ₀/Ā²)`, `κ = k/(204800B₀²Ā²)`, `p ≥ 1`, `0 < L ≤ Ā` and `0 ≤ A ≤ Ā`, one has
`γA² ≤ γ₀` and `λp ≤ k𝔪/(204800B₀²L²)`. -/
private theorem hc_cvol (k : ℕ) (B₀ γ₀ lam Ab γ p L As : ℝ) (hk : 1 ≤ k) (hB₀ : 1 ≤ B₀)
    (hγ₀ : 0 < γ₀) (hlam0 : 0 < lam) (hAb1 : 1 ≤ Ab) (hγ : 0 < γ) (hp1 : 1 ≤ p)
    (hpV : p ≤ min (k / (204800 * B₀ ^ 2 * Ab ^ 2) / lam) (γ₀ / Ab ^ 2) / γ) (hL0 : 0 < L)
    (hLb : L ≤ Ab) (hAs0 : 0 ≤ As) (hAsb : As ≤ Ab) :
    γ * As ^ 2 ≤ γ₀ ∧ lam * p ≤ k * (1 / γ) / (204800 * B₀ ^ 2 * L ^ 2) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hB0 : 0 < B₀ := by linarith
  set κ : ℝ := k / (204800 * B₀ ^ 2 * Ab ^ 2) with hκdef
  have hκ0 : 0 < κ := by positivity
  set cvol : ℝ := min (κ / lam) (γ₀ / Ab ^ 2) with hcvol
  have hcvol0 : 0 < cvol := lt_min (div_pos hκ0 hlam0) (by positivity)
  have hγc : γ * p ≤ cvol := by
    have := (le_div_iff₀ hγ).1 hpV
    linarith
  have hγcv : γ ≤ cvol := by nlinarith
  refine ⟨?_, ?_⟩
  · have h1 : γ * Ab ^ 2 ≤ γ₀ := by
      have h3 : γ ≤ γ₀ / Ab ^ 2 := hγcv.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h3
      exact h3
    have h2 : As ^ 2 ≤ Ab ^ 2 := pow_le_pow_left₀ hAs0 hAsb 2
    exact (mul_le_mul_of_nonneg_left h2 hγ.le).trans h1
  · have h1 : lam ≤ κ / cvol := by
      rw [le_div_iff₀ hcvol0]
      have := min_le_left (κ / lam) (γ₀ / Ab ^ 2)
      rw [← hcvol, le_div_iff₀ hlam0] at this
      linarith
    have h2 : p / cvol ≤ 1 / γ := by
      rw [div_le_div_iff₀ hcvol0 hγ]
      linarith
    have h3 : L ^ 2 ≤ Ab ^ 2 := pow_le_pow_left₀ hL0.le hLb 2
    calc lam * p ≤ κ / cvol * p := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = k * (p / cvol) / (204800 * B₀ ^ 2 * Ab ^ 2) := by
          rw [hκdef]
          field_simp
      _ ≤ k * (1 / γ) / (204800 * B₀ ^ 2 * L ^ 2) := by
          apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h2 (by positivity))
            (by positivity)
          exact mul_le_mul_of_nonneg_left h3 (by positivity)

/-- The cover of the bad event (rows J1–J2): a bad alive node `j ≤ τ` on `A ∩ ℰ` lies in the
crossing event of a site `b` and a mesh end `e_i ≥ k₀ + j`, `s_{e_i} ≤ s_{k₀+j} + η`,
`4kη ≤ log 2/2`, in the window `min(τ, e_i − k₀)`. -/
private theorem hc_singleton_cover {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (sc : Schedule) (k : ℕ) (H J K60 η : ℝ)
    (τ : GridSpace (Site l) n Ωs → ℕ) (ℰ A : Set (GridSpace (Site l) n Ωs)) (e : ℕ → ℕ)
    (Nm : ℕ) (hγ : 0 < r.γ) (hH8 : 8 * (J + max K60 0) ≤ H) (hH0 : 0 < H) (hgJ : r.gp.J = J)
    (hBOK : r.BaseOK) (hstop : r.IsStop τ) (halive : r.AliveBefore τ)
    (hM : ∀ m ∈ sc.orders, m ≤ 4 * k) (hη : 4 * k * η ≤ Real.log 2 / 2)
    (he : ∀ i, r.k₀ ≤ e i ∧ e i ≤ n)
    (hcov : ∀ K, r.k₀ ≤ K → K ≤ n →
      ∃ i < Nm, K ≤ e i ∧ gridTime r.g (e i) ≤ gridTime r.g K + η)
    (hstart : ∀ ω ∈ A, ∀ m ∈ sc.orders,
        sc.dw m (r.t 0) ^ (4 * m) * (r.dat ω 0).J (2 * m) ≤ 10 ^ (-12 : ℤ))
    (hnode : ∀ ω ∈ A, ∀ j < τ ω, (r.dat ω j).J 60 ≤ K60) :
    A ∩ (ℰ ∩ {ω | ∃ j ≤ τ ω, (r.st ω j).1 = true ∧
      ∃ m ∈ sc.orders, 2 ≤ sc.dw m (r.t j) ^ (4 * m) * (r.dat ω j).J (2 * m)}) ⊆
      ⋃ b ∈ (Finset.univ : Finset (Site l)), ⋃ i ∈ Finset.range Nm, A ∩ ℰ ∩ {ω |
        GoodStart sc (r.dat ω 0) H (gridTime r.g r.k₀) (gridTime r.g (e i)) {b}
            (Pi.single b 1) ∧
          ∃ t ≤ min (τ ω) (e i - r.k₀), Hit sc (r.dat ω t) H (gridTime r.g (r.k₀ + t))
            (gridTime r.g (e i)) {b} (Pi.single b 1)} := by
  rintro ω ⟨hωA, hωE, j, hjτ, -, m, hm, hbad⟩
  have hj0 : j ≠ 0 := by
    rintro rfl
    have := hstart ω hωA m hm
    have h12 : (10 : ℝ) ^ (-12 : ℤ) < 2 := by norm_num
    linarith
  have hτ0 : 0 < τ ω := by omega
  obtain ⟨-, hdom0, hRG0, -⟩ := halive ω 0 hτ0
  have hpos0 : highClosure_pos (r.dat ω 0) := hc_pos_root (hBOK.2 ω) hγ hdom0
  have hJ60 : (r.dat ω 0).J 60 ≤ K60 := hnode ω hωA 0 hτ0
  have hJ0 : (r.dat ω 0).J 0 ≤ J := hgJ ▸ hRG0.2.1
  have hdomj : ((r.st ω j).2, r.t j) ∈ rootDomain' (r.H0 ω) r.E r.γ := by
    by_contra hc
    have h0 : (r.dat ω j).J (2 * m) = 0 := hc_J_off (r.H0 ω) r.E r.γ _ hc (2 * m)
    rw [h0, mul_zero] at hbad
    norm_num at hbad
  have hposj : highClosure_pos (r.dat ω j) := hc_pos_root (hBOK.2 ω) hγ hdomj
  have hKn : r.k₀ + j ≤ n := (Nat.add_le_add_left hjτ _).trans (hstop.2 ω)
  obtain ⟨i, hi, hKe, hse⟩ := hcov (r.k₀ + j) (Nat.le_add_right _ _) hKn
  have hsf : r.t j ≤ gridTime r.g (e i) := hc_time_mono r.g hKe
  have hα : 1 / 2 ≤ Real.exp ((r.t j - gridTime r.g (e i)) / 4) ^ (4 * m) := by
    rw [← Real.exp_natCast_mul]
    have hm4 : (m : ℝ) ≤ 4 * k := by exact_mod_cast hM m hm
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hd : gridTime r.g (e i) - r.t j ≤ η := by
      change gridTime r.g (e i) - gridTime r.g (r.k₀ + j) ≤ η
      linarith
    have hd0 : 0 ≤ gridTime r.g (e i) - r.t j := by linarith
    have hη0 : 0 ≤ η := hd0.trans hd
    have h2 : (m : ℝ) * (gridTime r.g (e i) - r.t j) ≤ 4 * k * η :=
      mul_le_mul hm4 hd hd0 (by positivity)
    have e3 : ((4 * m : ℕ) : ℝ) * ((r.t j - gridTime r.g (e i)) / 4) =
        -((m : ℝ) * (gridTime r.g (e i) - r.t j)) := by
      push_cast
      ring
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : -Real.log 2 ≤ ((4 * m : ℕ) : ℝ) * ((r.t j - gridTime r.g (e i)) / 4) := by
      rw [e3]
      linarith
    calc (1 : ℝ) / 2 = Real.exp (-Real.log 2) := by
          rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
      _ ≤ _ := Real.exp_le_exp.2 h1
  obtain ⟨b, hb⟩ := hc_hit (r.dat ω j) hposj (sc.dw m (r.t j)) _ m hα hbad
  refine Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ b))
    (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hi)) ?_)
  refine ⟨⟨hωA, hωE⟩, ?_, j, le_min hjτ (by omega), ?_⟩
  · exact hc_good sc (r.dat ω 0) hpos0 H (gridTime r.g r.k₀) (gridTime r.g (e i)) J K60 hH8
      hH0 (hc_time_mono r.g (he i).1) hJ0 hJ60 (hstart ω hωA) b
  · exact ⟨probeZhat (r.dat ω j) (Pi.single b 1), Set.mem_insert_of_mem _ rfl,
      Or.inr ⟨m, hm, hb⟩⟩

/-- The union bound of row J3: a set covered by `⋃_{b, i < N}E_{b,i}` with
`μ(E_{b,i}) ≤ T μ(A)` has measure at most `V N T μ(A)`, `V` the number of sites. -/
private theorem hc_union {l : ℕ} [NeZero l] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A S : Set Ω) (Ev : Site l → ℕ → Set Ω) (Nm : ℕ) {T X : ℝ}
    (hS : S ⊆ ⋃ b ∈ (Finset.univ : Finset (Site l)), ⋃ i ∈ Finset.range Nm, Ev b i)
    (hE : ∀ b i, μ (Ev b i) ≤ ENNReal.ofReal T * μ A)
    (hX : (Fintype.card (Site l) : ℝ) * Nm * T ≤ X) :
    μ S ≤ ENNReal.ofReal X * μ A := by
  calc μ S ≤ ∑ b : Site l, ∑ i ∈ Finset.range Nm, μ (Ev b i) :=
        (measure_mono hS).trans ((measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun b _ => measure_biUnion_finset_le _ _))
    _ ≤ ∑ _b : Site l, ∑ _i ∈ Finset.range Nm, ENNReal.ofReal T * μ A :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun i _ => hE b i
    _ = ENNReal.ofReal ((Fintype.card (Site l) : ℝ) * Nm * T) * μ A := by
        simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
        ring
    _ ≤ ENNReal.ofReal X * μ A := by
        gcongr


/-- The truncation level is monotone in its exponent for `N_g ≥ 1`. -/
private theorem hc_truncCap_mono (d n : ℕ) {Ng D D' : ℝ} (hN : 1 ≤ Ng) (h : D ≤ D') :
    truncCap d n Ng D ≤ truncCap d n Ng D' := by
  unfold truncCap
  apply Real.sqrt_le_sqrt
  have := mul_le_mul_of_nonneg_right h (Real.log_nonneg hN)
  linarith

/-! ### The pins -/

/-- The §5 guard at order 40 for `H₀ + diag Z` lies in the guard at order 8 with the same
parameters (§9.1.3), for `γ > 0`. -/
theorem highClosure_guard_sub {l : ℕ} [NeZero l] {n : ℕ} (H0 : Matrix (Site l) (Site l) ℂ)
    (E γ : ℝ) (hγ : 0 < γ) (q J Ac KV K40 V : ℝ) (g : GridNodes n) (k : ℕ) :
    respGuardSet' H0 E γ q J Ac KV K40 V 40 g k ⊆ respGuardSet' H0 E γ q J Ac KV K40 V 8 g k := by
  rintro Z ⟨hdom, ⟨h1, h2, h3, h4, h5, h6⟩, hcap⟩
  obtain ⟨hc, hD⟩ := hc_state_nonneg H0 E γ hγ (Z, gridTime g k)
  exact ⟨hdom, ⟨h1, h2, h3, (hc_I_mono_le _ hc hD).trans h4, h5, h6⟩, hcap⟩

/-- The step caps of `Y₀`, `Y_m` (orders `m ≤ M`, weights `c ≤ D_w`) at every node and every
point of the run guard (§9.1.3, rows C1–C2): from the joint caps of the ratios at `f ≥ 0` and
their grid form, with `A_F⁰` and `N₀` after `q, a_H, H, M, D_w`. -/
theorem highClosure_stepCaps (q : ℝ) (hq : 0 ≤ q ∧ q < 1) (aH H : ℝ) (hH : 0 < H) (M : ℕ)
    (Dw : ℝ) :
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (Ng D : ℝ)
      (sc : Schedule),
      GridSizes l r.γ r.g Ng r.x N0 AF D → |r.E| ≤ 4 → r.gp.q = q →
      (∀ ω, BaseMat (r.H0 ω) aH ((l : ℝ) ^ 2)) → gridTime r.g n ≤ pVol l →
      (∀ m ∈ sc.orders, m ≤ M) →
      ∀ ω (kf k : ℕ) (B : Finset (Site l)) (ζ : Site l → ℂ) (o : Bool), ζ ≠ 0 →
        ∀ Z ∈ r.guard ω k,
        StepCaps (Y0Fun' (r.H0 ω) r.E r.γ H (gridTime r.g kf) B ζ o) (gridTime r.g k)
            (gridTime r.g (k + 1)) Z (Real.sqrt (r.g.stepVarN r.γ k) * r.x) (Ng ^ AF) ∧
        ∀ m ∈ sc.orders, ∀ c : ℝ, 0 < c → c ≤ Dw →
          StepCaps (YmFun' (r.H0 ω) r.E r.γ (gridTime r.g kf) c m B ζ o) (gridTime r.g k)
            (gridTime r.g (k + 1)) Z (Real.sqrt (r.g.stepVarN r.γ k) * r.x) (Ng ^ AF) := by
  obtain ⟨c, hc, a₀, a₂, C, hR⟩ := derivCaps_ratios'' q hq aH M (max Dw 0) H hH
  obtain ⟨AFg, hG⟩ := derivCaps_grid c a₀ a₂ C hc
  refine ⟨AFg + 1, fun AF hAF => ?_⟩
  obtain ⟨N0, hN⟩ := hG (AF - 1) (by linarith)
  refine ⟨N0, fun l _ n Ωs _ r Ng D sc hsz hE hq' hB hT hM ω kf k B ζ o _ Z hZ => ?_⟩
  obtain ⟨hγ, hγ1, hγl, hN0, hlN, hmesh, -, -, hx2⟩ := hsz
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
  have hNg1 : 1 ≤ Ng := hV1.trans hlN
  have hNg0 : 0 < Ng := by linarith
  have hmesh' : r.g.MeshCond Ng (2 * (AF - 1) + 10) :=
    hmesh.trans (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith))
  have hpow : Ng ^ (AF - 1) ≤ Ng ^ AF := Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith)
  have hpow' : (l : ℝ) ^ 2 * Ng ^ (AF - 1) ≤ Ng ^ AF := by
    have e : Ng ^ AF = Ng * Ng ^ (AF - 1) := by
      conv_lhs => rw [show AF = 1 + (AF - 1) by ring]
      rw [Real.rpow_add hNg0, Real.rpow_one]
    rw [e]
    exact mul_le_mul_of_nonneg_right hlN (Real.rpow_nonneg hNg0.le _)
  have hΔ : 0 ≤ gridTime r.g (k + 1) - gridTime r.g k :=
    sub_nonneg.2 (hc_time_mono r.g (Nat.le_succ k))
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
    simp [Site, ZMod.card, sq]
  -- the guard points are capped gapped points
  have hcap : ∀ k', ∀ Z' ∈ r.guard ω k', CappedPt (r.H0 ω) r.E r.γ q ((l : ℝ) ^ 2) Z'
      (gridTime r.g k') := by
    rintro k' Z' ⟨hdom, ⟨hQ, -⟩, hFC⟩
    exact ⟨hdom, hq' ▸ hQ, hFC⟩
  have hs : ∀ k', 0 ≤ gridTime r.g k' ∧ gridTime r.g k' ≤ 1 + Real.log ((l : ℝ) ^ 2) :=
    fun k' => ⟨hc_time_nonneg r.g k', (hc_time_le_last r.g k').trans hT⟩
  have hf : 0 ≤ gridTime r.g kf := hc_time_nonneg r.g kf
  -- every functional with joint caps at the guard points has the step caps
  have key : ∀ F : ℝ → (Site l → ℝ) → ℝ, (∀ k', ∀ Z' ∈ r.guard ω k',
      JointCap (fun p => F p.2 p.1) Z' (gridTime r.g k') (c * ((l : ℝ) ^ 2) ^ (-a₀))
        (C * ((l : ℝ) ^ 2) ^ a₂)) →
      StepCaps F (gridTime r.g k) (gridTime r.g (k + 1)) Z
        (Real.sqrt (r.g.stepVarN r.γ k) * r.x) (Ng ^ AF) := by
    intro F hF
    obtain ⟨h1, h2, h3, h4, -⟩ :=
      hN l n r.g r.γ Ng r.x (r.guard ω) F hγ hγ1 hN0 hlN hmesh' hx2 hF k Z hZ
    refine ⟨hc_derivCap_mono h1 hpow, h2.trans (mul_le_mul_of_nonneg_right hpow (sq_nonneg _)),
      h3.trans (mul_le_mul_of_nonneg_right hpow hΔ), ?_⟩
    classical
    refine (hc_clm_norm_le _).trans ?_
    have hsum : ∑ y : Site l, |(fderiv ℝ (F (gridTime r.g (k + 1))) Z -
        fderiv ℝ (F (gridTime r.g k)) Z) (Pi.single y 1)| ≤
        ∑ _y : Site l, Ng ^ (AF - 1) * (gridTime r.g (k + 1) - gridTime r.g k) :=
      Finset.sum_le_sum fun y _ => by
        rw [sub_apply]
        exact h4 y
    refine hsum.trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpow' hΔ
  refine ⟨key _ fun k' Z' hZ' => ?_, fun m hm c' hc' hcD => key _ fun k' Z' hZ' => ?_⟩
  · have h := hR l (r.H0 ω) r.E r.γ ((l : ℝ) ^ 2) (gridTime r.g k') Z' (hB ω) hE hγ hγ1 hV1
      hγl le_rfl (hs k').1 (hs k').2 (hcap k' Z' hZ') (gridTime r.g kf) 0 0 B ζ hf le_rfl
      (le_max_right _ _) (Nat.zero_le M)
    cases o
    · exact h.2.1
    · exact h.1
  · have h := hR l (r.H0 ω) r.E r.γ ((l : ℝ) ^ 2) (gridTime r.g k') Z' (hB ω) hE hγ hγ1 hV1
      hγl le_rfl (hs k').1 (hs k').2 (hcap k' Z' hZ') (gridTime r.g kf) c' m B ζ hf hc'.le
      (hcD.trans (le_max_left _ _)) (hM m hm)
    cases o
    · exact h.2.2.2
    · exact h.2.2.1

/-- The singleton probes of §7.2.1 on the stopped run (rows J1–J3): with the run guard
`⟨q, J, 𝒜, K_V, K₄₀⟩`, the start margin `10^{−12}`, the node items before `τ` on `A` and the
moving cap `η₀` before `τ` on `ℰ`, outside conditional probability `V^{−D}` every alive node
`≤ τ` has `d_m^{4m}J_{2m} < 2`; `η₀`, `A_min₀` before `𝒜`, `c_vol` after it. -/
theorem highClosure_singleton (q J K60 KV K40 κm κp : ℝ) (hq : 0 ≤ q ∧ q < 1) (hJ : 1 ≤ J)
    (hκ : 0 < κm ∧ κm ≤ κp) :
    ∀ k : ℕ, 600 ≤ k →
    ∃ η₀ : ℕ → ℝ, (∀ m, 0 < η₀ m) ∧ ∀ δ lamOp : ℝ, 0 < δ → 0 < lamOp → lamOp ≤ 1 →
    ∃ Amin₀ : ℝ, ∀ (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin → sc.k = k →
      sc.lamOp = lamOp → Amin₀ ≤ Amin → ∀ Ac aH D : ℝ, 1 ≤ Ac → 0 < D →
    ∃ cvol : ℝ, 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (G : ℕ → Spatial.CellGrid l) (τ : GridSpace (Site l) n Ωs → ℕ)
      (ℰ A : Set (GridSpace (Site l) n Ωs)),
      GridSizes l r.γ r.g Ng r.x N0 AF D → |r.E| ≤ 4 → r.gp = ⟨q, J, Ac, KV, K40⟩ →
      r.BaseOK → (∀ ω, BaseMat (r.H0 ω) aH ((l : ℝ) ^ 2)) → pVol l ≤ cvol / r.γ →
      0 ≤ r.t 0 → gridTime r.g n ≤ pVol l → Measurable[gridPast r.k₀] r.z₀ →
      MeasurableSet[gridPast r.k₀] A → r.IsStop τ → r.AliveBefore τ →
      (∀ ω ∈ A, ∀ m ∈ sc.orders,
        sc.dw m (r.t 0) ^ (4 * m) * (r.dat ω 0).J (2 * m) ≤ 10 ^ (-12 : ℤ)) →
      (∀ ω ∈ A, ∀ j < τ ω, (r.dat ω j).J 60 ≤ K60 ∧
        (G j).Comparable κm κp (ellOf (r.dat ω j)) ∧ MatrixBounds sc (r.dat ω j) (r.t j) (G j)) →
      (∀ ω ∈ ℰ, ∀ j < τ ω, EtaBound sc (r.dat ω j) (r.t j) η₀) →
      CondFail l (gridMeasure P) A (ℰ ∩ {ω | ∃ j ≤ τ ω, (r.st ω j).1 = true ∧
        ∃ m ∈ sc.orders, 2 ≤ sc.dw m (r.t j) ^ (4 * m) * (r.dat ω j).J (2 * m)}) D := by
  intro k hk
  have hk1 : 1 ≤ k := by omega
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  obtain ⟨D60, -, hcr⟩ := probe_crossing' q J K60 KV K40 κm κp 1 hq hJ hκ
  set H : ℝ := 10 ^ 14 * (1 + J + (1 + D60 ^ 2) * max K60 0) with hHdef
  have hKm : K60 ≤ max K60 0 := le_max_left _ _
  have hKm0 : 0 ≤ max K60 0 := le_max_right _ _
  have hD2 : 0 ≤ D60 ^ 2 := sq_nonneg _
  have hHle : 10 ^ 14 * (1 + J + (1 + D60 ^ 2) * K60) ≤ H := by
    have : (1 + D60 ^ 2) * K60 ≤ (1 + D60 ^ 2) * max K60 0 :=
      mul_le_mul_of_nonneg_left hKm (by positivity)
    rw [hHdef]
    linarith
  have hH8 : 8 * (J + max K60 0) ≤ H := by
    rw [hHdef]
    nlinarith [mul_nonneg hD2 hKm0]
  have hH0 : 0 < H := by
    rw [hHdef]
    have : 0 ≤ (1 + D60 ^ 2) * max K60 0 := by positivity
    have : (0 : ℝ) < 1 + J + (1 + D60 ^ 2) * max K60 0 := by linarith
    positivity
  obtain ⟨B₀, hB₀, hcr⟩ := hcr H hHle
  obtain ⟨η₀, hη₀, hcr⟩ := hcr k hk
  refine ⟨η₀, hη₀, fun δ lamOp hδ hlo0 hlo1 => ?_⟩
  obtain ⟨Amin₀, γ₀, hγ₀, hcr⟩ := hcr δ lamOp hδ hlo0 hlo1
  refine ⟨Amin₀, fun sc Amin hV hsk hsl hAm Ac aH D hAc hD => ?_⟩
  have hcr := hcr sc Amin hV hsk hsl hAm Ac hAc
  obtain ⟨AFs, hsc⟩ := highClosure_stepCaps q hq aH H hH0 (4 * k) (max δ 1)
  have hM : ∀ m ∈ sc.orders, m ≤ 4 * k := by
    intro m hm
    rcases hV.2.1 with h | h <;> rw [h, hsk] at hm <;> simp at hm <;> omega
  obtain ⟨-, -, -, -, -, -, -, hAanti, -, hAmin1, hAmin, -, -⟩ := hV
  -- the constants of the union bound
  set Ab : ℝ := sc.A 0 ^ (2 + dExp) with hAb
  have hdE : 0 ≤ 2 + dExp := by unfold dExp; norm_num
  have hA0 : 1 ≤ sc.A 0 := hAmin1.trans (hAmin 0)
  have hAb1 : 1 ≤ Ab := Real.one_le_rpow hA0 hdE
  set C1 : ℝ := 1248 * (k : ℝ) ^ 2 with hC1
  set lam : ℝ := D + 3 + Real.log (2 * C1) with hlam
  have hlC : 0 ≤ Real.log (2 * C1) := Real.log_nonneg (by rw [hC1]; nlinarith)
  have hlam0 : 0 < lam := by rw [hlam]; linarith
  set κ : ℝ := k / (204800 * B₀ ^ 2 * Ab ^ 2) with hκdef
  have hκ0 : 0 < κ := by
    have : 0 < B₀ := by linarith
    positivity
  set cvol : ℝ := min (κ / lam) (γ₀ / Ab ^ 2) with hcvol
  have hcvol0 : 0 < cvol := lt_min (div_pos hκ0 hlam0) (by positivity)
  refine ⟨cvol, hcvol0, max AFs 0, fun AF hAF => ?_⟩
  obtain ⟨N0c, hN0c⟩ := hcr AF ((le_max_right _ _).trans hAF)
  obtain ⟨N0s, hN0s⟩ := hsc AF ((le_max_left _ _).trans hAF)
  set n0 : ℕ := ⌈D⌉₊ + 2 with hn0
  have hn0D : D + 2 ≤ n0 := by
    rw [hn0]
    push_cast
    linarith [Nat.le_ceil D]
  obtain ⟨N1, hN1⟩ := hc_exp_small n0 (1 / (624 * k)) (by positivity)
  refine ⟨max (max N0c N0s) N1, ?_⟩
  intro l _ n Ωs _ P _ r Ng G τ ℰ A hsz hE hgp hBOK hBase hpV _ hTn hz0 hAmeas hstop halive
    hstart hnode heta
  have hsz' := hsz
  obtain ⟨hγ, hγ1, hγl, hN0, hlN, hmesh, hx1, htr, hx2⟩ := hsz
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
  have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := by linarith
  have hNg1 : 1 ≤ Ng := hV1.trans hlN
  have hNg0 : 0 < Ng := by linarith
  have hlog0 : 0 ≤ Real.log ((l : ℝ) ^ 2) := Real.log_nonneg hV1
  have hp : pVol l = 1 + Real.log ((l : ℝ) ^ 2) := rfl
  have hp1 : 1 ≤ pVol l := by rw [hp]; linarith
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
    simp [Site, ZMod.card, sq]
  have hgq : r.gp.q = q := by rw [hgp]
  have hgJ : r.gp.J = J := by rw [hgp]
  have hgA : r.gp.Ac = Ac := by rw [hgp]
  have hgV : r.gp.KV = KV := by rw [hgp]
  have hg4 : r.gp.K40 = K40 := by rw [hgp]
  -- `k₀ ≤ n`, else there is no history
  by_cases hk₀n : r.k₀ ≤ n
  swap
  · have : IsEmpty (GridSpace (Site l) n Ωs) :=
      ⟨fun ω => hk₀n ((Nat.le_add_right _ _).trans (hstop.2 ω))⟩
    unfold CondFail
    rw [Subsingleton.elim (A ∩ _) ∅, measure_empty]
    exact zero_le
  -- `γ ≤ c_vol/p` and the exponent of the crossing bound
  set s₀ := gridTime r.g r.k₀ with hs₀
  have hs₀0 : 0 ≤ s₀ := hc_time_nonneg _ _
  have hAs : 1 ≤ sc.A s₀ := hAmin1.trans (hAmin _)
  have hAsb : sc.A s₀ ^ (2 + dExp) ≤ Ab := Real.rpow_le_rpow (by linarith) (hAanti hs₀0) hdE
  have hAs1 : 1 ≤ sc.A s₀ ^ (2 + dExp) := Real.one_le_rpow hAs hdE
  have hLe : sc.Lfun s₀ = lamOp * sc.A s₀ ^ (2 + dExp) := by
    unfold Schedule.Lfun
    rw [hsl]
  obtain ⟨hγ₀s, hexpo⟩ := hc_cvol k B₀ γ₀ lam Ab r.γ (pVol l) (sc.Lfun s₀)
    (sc.A s₀ ^ (2 + dExp)) hk1 hB₀ hγ₀ hlam0 hAb1 hγ hp1 hpV
    (by rw [hLe]; positivity)
    (by
      rw [hLe]
      calc lamOp * sc.A s₀ ^ (2 + dExp) ≤ 1 * sc.A s₀ ^ (2 + dExp) :=
            mul_le_mul_of_nonneg_right hlo1 (by linarith)
        _ ≤ Ab := by rw [one_mul]; exact hAsb)
    (by linarith) hAsb
  have hγ₀' : r.γ * sc.A s₀ ^ (2 * (2 + dExp)) ≤ γ₀ := by
    have e : sc.A s₀ ^ (2 * (2 + dExp)) = (sc.A s₀ ^ (2 + dExp)) ^ 2 := by
      rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_two]
    rw [e]
    exact hγ₀s
  -- the mesh ends
  set η : ℝ := Real.log 2 / (8 * k) with hη
  have hl2 := Real.log_two_gt_d9
  have hη0 : 0 < η := by positivity
  obtain ⟨e, he, hcov⟩ := hc_meshEnd r.g η hη0 r.k₀ hk₀n
  set Nm : ℕ := ⌊gridTime r.g n / η⌋₊ + 1 with hNm
  have hNmb : (Nm : ℝ) ≤ 12 * k * (1 + Real.log ((l : ℝ) ^ 2)) + 1 :=
    hc_meshCount k hk1 _ _ (hc_time_nonneg _ _) (hTn.trans_eq hp)
  -- the crossing bound at one site and one mesh end
  set T : ℝ := 48 * (1 + k * pVol l) * Real.exp (-(lam * pVol l)) +
    12 * (2 * Real.exp (-Ng / 2)) with hT
  have hcross : ∀ (b : Site l) (i : ℕ), gridMeasure P (A ∩ ℰ ∩ {ω |
      GoodStart sc (r.dat ω 0) H s₀ (gridTime r.g (e i)) {b} (Pi.single b 1) ∧
        ∃ t ≤ min (τ ω) (e i - r.k₀), Hit sc (r.dat ω t) H (gridTime r.g (r.k₀ + t))
          (gridTime r.g (e i)) {b} (Pi.single b 1)}) ≤ ENNReal.ofReal T * gridMeasure P A := by
    intro b i
    have hmesh' : r.g.MeshCond Ng (2 * AF + 10) :=
      hmesh.trans (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith))
    have htr' : truncCap (Fintype.card (Site l)) n Ng (AF + 4) ≤ r.x :=
      (hc_truncCap_mono _ _ hNg1 (le_max_right (D + 2) (AF + 4))).trans htr
    have htime : gridTime r.g (e i) - gridTime r.g r.k₀ ≤ 1 + Real.log ((l : ℝ) ^ 2) := by
      have := (hc_time_le_last r.g (e i)).trans hTn
      rw [hp] at this
      linarith
    have hszs : GridSizes l r.γ r.g Ng r.x N0s AF D :=
      ⟨hγ, hγ1, hγl, ((le_max_right _ _).trans (le_max_left _ _)).trans hN0, hlN, hmesh, hx1,
        htr, hx2⟩
    have h := hN0c l r.E r.γ n Ωs P r.g Ng r.x r.k₀ (e i) r.z₀ r.H0 (fun _ => Pi.single b 1) {b}
      (fun H' => respGuardSet' H' r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40
        ((l : ℝ) ^ 2) 40 r.g) G (fun ω => min (τ ω) (e i - r.k₀)) ℰ A hγ hγ1
      (((le_max_left _ _).trans (le_max_left _ _)).trans hN0) hlN hmesh' hx1 htr' hx2 (he i).1
      (he i).2 htime hγ₀' hz0 hBOK.1 hBOK.2 (fun _ => measurable_const)
      (fun _ => by
        intro h0
        have := congrFun h0 b
        simp at this)
      (fun _ a ha => by
        rw [Finset.mem_singleton] at ha
        exact Pi.single_eq_of_ne ha 1)
      (Finset.singleton_nonempty b)
      (fun a ha a' ha' => by
        rw [Finset.mem_singleton] at ha ha'
        rw [ha, ha']
        have : torusDist b b = 0 := by simp [torusDist, cyclicDist]
        rw [this, Nat.cast_zero]
        positivity)
      (fun ω kk => by
        rw [hgq, hgJ, hgA, hgV, hg4]
        exact highClosure_guard_sub (r.H0 ω) r.E r.γ hγ q J Ac KV K40 _ r.g kk)
      (fun kk => stopRun_guard_measurable r.E r.γ hγ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40
        ((l : ℝ) ^ 2) 40 r.g kk)
      (fun j => by
        have e1 : {ω | (fun ω => min (τ ω) (e i - r.k₀)) ω ≤ j} =
            {ω | τ ω ≤ j} ∪ {_ω | e i - r.k₀ ≤ j} := by
          ext ω
          simp [min_le_iff]
        rw [e1]
        exact (hstop.1 j).union (MeasurableSet.const _))
      (fun ω => by
        have := (he i).1
        have := min_le_right (τ ω) (e i - r.k₀)
        change r.k₀ + min (τ ω) (e i - r.k₀) ≤ e i
        omega)
      hAmeas
      (fun ω hω j hj => by
        have hjτ : j < τ ω := lt_of_lt_of_le hj (min_le_left _ _)
        obtain ⟨h1, h2⟩ := halive ω j hjτ
        obtain ⟨h3, h4, h5⟩ := hnode ω hω j hjτ
        exact ⟨h1, h2, h3, h4, h5⟩)
      (fun ω hω j hj => heta ω hω j (lt_of_lt_of_le hj (min_le_left _ _)))
      (fun ω kk ζ o hζ Z hZ =>
        hN0s l n Ωs r Ng D sc hszs hE hgq hBase hTn hM ω (e i) kk {b} ζ o hζ Z hZ)
    refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    -- the crossing bound at this end is at most `T`
    have hΔ : gridTime r.g (e i) - gridTime r.g r.k₀ ≤ pVol l := by rw [hp]; exact htime
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have hkΔ : 48 * (1 + k * (gridTime r.g (e i) - gridTime r.g r.k₀)) ≤ 48 * (1 + k * pVol l) := by
      have := mul_le_mul_of_nonneg_left hΔ hk0
      linarith
    have hex : Real.exp (-(k * (1 / r.γ)) / (204800 * B₀ ^ 2 * sc.Lfun s₀ ^ 2)) ≤
        Real.exp (-(lam * pVol l)) := by
      apply Real.exp_le_exp.2
      rw [neg_div]
      exact neg_le_neg hexpo
    rw [hT]
    apply add_le_add_left
    exact mul_le_mul hkΔ hex (Real.exp_pos _).le (by positivity)
  -- the cover of the bad event
  have hcover := hc_singleton_cover r sc k H J K60 η τ ℰ A e Nm hγ hH8 hH0 hgJ hBOK hstop halive
    hM (by rw [hη]; field_simp; linarith) he hcov hstart (fun ω hω j hj => (hnode ω hω j hj).1)
  -- the union bound
  have hVT : (Fintype.card (Site l) : ℝ) * Nm * T ≤ ((l : ℝ) ^ 2) ^ (-D) := by
    rw [hcard, hT, mul_add]
    have h1 := hc_term1 k hk1 ((l : ℝ) ^ 2) D Nm (pVol l) (lam * pVol l) hV1 hD hNmb
      (by linarith) (le_of_eq hp) (by rw [hp, hlam, hC1])
    have h2 := hc_term2 k hk1 ((l : ℝ) ^ 2) D Nm Ng n0 hV1 hlN hD hn0D hNmb
      (hN1 Ng ((le_max_right _ _).trans hN0))
    linarith
  exact hc_union _ _ _ _ _ hcover hcross hVT

/-- (9.9) at order `2k` gives the moving cap of (7.1) (row E1) with the far cutoff at one
accuracy `w > 0` depending on `k, η₀(k), C_sh` only: for a state with the shell bound at
`K = 4/δ^{4k}`, `δ^{4k}K_* ≤ 4` and the far cutoff at `(w, R_*)`, `‖(δρ)^kP‖_{L²(c)} ≤ η₀(k)`. -/
theorem highClosure_etaBound' (k : ℕ) (hk : 30 ≤ k) (η₀ : ℕ → ℝ) (hη : 0 < η₀ k) (Csh : ℝ)
    (hC : 0 < Csh) :
    ∃ w : ℝ, 0 < w ∧ ∀ Rs : ℝ, ∃ Kst : ℝ, 0 < Kst ∧ ∀ (l : ℕ) [NeZero l] (sc : Schedule)
      (d : RespData l) (s : ℝ),
      sc.orders = {k} → 0 < sc.dw k s → Kst * sc.dw k s ^ (4 * k) ≤ 4 →
      (∀ a, 0 < d.mass a) → (∀ a, ∑ b, d.P a b = 1) → (∀ a b, d.D a b = d.D b a) →
      Shell d Csh (2 * k) (4 / sc.dw k s ^ (4 * k)) → FarCut d w Rs →
      EtaBound sc d s η₀ := by
  obtain ⟨w, hw, h⟩ := flow_weightedKernel' (2 * k) (by omega) (η₀ k / 2) Csh (by positivity) hC
  refine ⟨w, hw, fun Rs => ?_⟩
  obtain ⟨Kst, hKst, h'⟩ := h Rs
  refine ⟨Kst, hKst, fun l _ sc d s hord hδ hKδ hc hP hD hSh hFar => ?_⟩
  set δ := sc.dw k s with hδdef
  have hδk : 0 < δ ^ (4 * k) := pow_pos hδ _
  set K : ℝ := 4 / δ ^ (4 * k) with hKdef
  have hK0 : 0 < K := by positivity
  have hKK : Kst ≤ K := by rw [hKdef, le_div_iff₀ hδk]; exact hKδ
  have hL := h' l d K hKK hc hP hD hSh hFar
  intro m hm
  rw [hord, Finset.mem_singleton] at hm
  subst hm
  intro f
  -- `(δρ)^kP = δ^k ρ^{(2k)/2}P`
  have hM : (of fun a b => (((sc.dw m s * d.rho a b) ^ m * d.P a b : ℝ) : ℂ)) =
      ((δ ^ m : ℝ) : ℂ) • weightP d (2 * m) := by
    ext a b
    have e : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
    simp only [weightP, of_apply, Matrix.smul_apply, smul_eq_mul, e, Real.rpow_natCast]
    push_cast
    ring
  have hv : ∀ a, ‖((of fun a b => (((sc.dw m s * d.rho a b) ^ m * d.P a b : ℝ) : ℂ)) *ᵥ f) a‖ ^ 2
      = δ ^ (2 * m) * ‖(weightP d (2 * m) *ᵥ f) a‖ ^ 2 := fun a => by
    rw [hM, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (pow_pos hδ m), mul_pow, ← pow_mul, mul_comm m 2]
  have hsum := hL f
  simp only [hv]
  rw [← Finset.sum_congr rfl fun a _ => (mul_left_comm (d.mass a) (δ ^ (2 * m)) _).symm,
    ← Finset.mul_sum]
  -- `(δ^kK^{1/4})² = 2`
  set u : ℝ := K ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hK0.le _
  have hu4 : u ^ 4 = K := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hK0.le]
    norm_num
  have hδu : (δ ^ m * u) ^ 2 = 2 := by
    have h4 : ((δ ^ m * u) ^ 2) ^ 2 = 4 := by
      rw [← pow_mul, mul_pow, hu4, ← pow_mul, hKdef, mul_comm m 4]
      field_simp
    have hnn : 0 ≤ (δ ^ m * u) ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg ((δ ^ m * u) ^ 2 - 2), sq_nonneg ((δ ^ m * u) ^ 2 + 2)]
  have hS0 : 0 ≤ ∑ a, d.mass a * ‖f a‖ ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _)
  calc δ ^ (2 * m) * ∑ a, d.mass a * ‖(weightP d (2 * m) *ᵥ f) a‖ ^ 2
      ≤ δ ^ (2 * m) * ((η₀ m / 2 * u) ^ 2 * ∑ a, d.mass a * ‖f a‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (η₀ m) ^ 2 / 4 * (δ ^ m * u) ^ 2 * ∑ a, d.mass a * ‖f a‖ ^ 2 := by ring
    _ ≤ η₀ m ^ 2 * ∑ a, d.mass a * ‖f a‖ ^ 2 := by
        rw [hδu]
        nlinarith [sq_nonneg (η₀ m)]

/-- The overshoot of one alive step (row R-E): the global norm `‖S‖_{4/3,c→4,c}` at the next
node exceeds the bound `C₁ ≤ C_max` at the current node by at most `2N_g^{−9/2}`; `A_F⁰`, `N₀`
after `q, a_H, C_max`. -/
theorem highClosure_overshoot (q : ℝ) (hq : 0 ≤ q ∧ q < 1) (aH Cmax : ℝ) :
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (Ng D : ℝ)
      (ω : GridSpace (Site l) n Ωs) (j : ℕ) (C₁ : ℝ),
      GridSizes l r.γ r.g Ng r.x N0 AF D → |r.E| ≤ 4 → r.gp.q = q →
      BaseMat (r.H0 ω) aH ((l : ℝ) ^ 2) → 0 ≤ r.t 0 → gridTime r.g n ≤ pVol l →
      (r.st ω (j + 1)).1 = true → 0 ≤ C₁ → C₁ ≤ Cmax → GlobalNorm (r.dat ω j) C₁ →
      GlobalNorm (r.dat ω (j + 1)) (C₁ + 2 * Ng ^ (-(9 / 2 : ℝ))) := by
  obtain ⟨c, hc, a₀, a₂, C, hS⟩ := derivCaps_state' q hq aH
  set A0 : ℝ := max a₀ 0 with hA0
  set A2 : ℝ := max a₂ 0 with hA2
  refine ⟨A0 + A2, fun AF hAF => ⟨max (max 3 (1 / c)) (2 * |C|), ?_⟩⟩
  intro l _ n Ωs _ r Ng D ω j C₁ hsz hE hq' hB _ hT halive hC0 _ hG
  have hA00 : 0 ≤ A0 := le_max_right _ _
  have hA20 : 0 ≤ A2 := le_max_right _ _
  have hN0 := hsz.2.2.2.1
  have hNg3 : 3 ≤ Ng := (le_max_left _ _).trans ((le_max_left _ _).trans hN0)
  have hcN : 1 / c ≤ Ng := (le_max_right _ _).trans ((le_max_left _ _).trans hN0)
  have hCN : 2 * |C| ≤ Ng := (le_max_right _ _).trans hN0
  obtain ⟨hstepZ, hΔ0, hstepS⟩ := hc_run_step r ω j Ng _ AF D hsz (by linarith) halive
  have hrad := hc_radius Ng c a₀ AF hc (by linarith) hcN hsz
  obtain ⟨-, hZg, -, -⟩ := hc_alive_step r ω j halive
  have hRHS : 0 ≤ C₁ + 2 * Ng ^ (-(9 / 2 : ℝ)) := by
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ Ng by linarith) (-(9 / 2 : ℝ))
    linarith
  change GlobalNorm (stateData' (r.H0 ω) r.E r.γ ((r.st ω (j + 1)).2,
    gridTime r.g (r.k₀ + j + 1))) _
  change GlobalNorm (stateData' (r.H0 ω) r.E r.γ ((r.st ω j).2,
    gridTime r.g (r.k₀ + j))) _ at hG
  by_cases hdom' : ((r.st ω (j + 1)).2, gridTime r.g (r.k₀ + j + 1)) ∈
    rootDomain' (r.H0 ω) r.E r.γ
  swap
  · exact hc_globalNorm_off _ _ _ hsz.1 _ hdom' _ hRHS
  exact hc_overshoot_on (r.H0 ω) r.E r.γ q aH c a₀ a₂ C A2 AF Ng C₁ hS hA20 (le_max_left _ _)
    (by linarith) hNg3 hCN hsz.1 hsz.2.1 hsz.2.2.1 hsz.2.2.2.2.1 hB hE hq' hZg hdom'
    (hc_time_nonneg r.g _) ((hc_time_le_last r.g _).trans hT) hΔ0 hstepS hstepZ hrad hG

/-- `I₄₀` from `J₆₀` and the mass cap (row K40, §9.1.3): on dyadic shells
`∫(1 + ρ)^{40}D ≤ 2·3^{40}√(K_VJ₆₀)R^{−19}`, and `ρ < 1` contributes at most `2^{40}`. -/
theorem highClosure_I40 {l : ℕ} [NeZero l] (d : RespData l) (KV K : ℝ)
    (hc : ∀ a, 0 < d.mass a) (hD0 : ∀ a b, 0 ≤ d.D a b) (hP : ∀ a, ∑ b, d.P a b = 1)
    (hV : MassCap d KV) (hK : d.J 60 ≤ K) :
    d.I 40 ≤ 2 ^ 40 + 2 * 3 ^ 40 / (1 - 2 ^ (-19 : ℝ)) * Real.sqrt (KV * K) := by
  have hr : (2 : ℝ) ^ (-19 : ℝ) = (1 / 2) ^ 19 := by
    rw [Real.rpow_neg (by norm_num), show (19 : ℝ) = ((19 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, _root_.one_div_pow, one_div]
  rw [hr]
  set r : ℝ := (1 / 2 : ℝ) ^ 19 with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hrdef]; norm_num
  have hKV : 0 ≤ Real.sqrt (KV * K) := Real.sqrt_nonneg _
  refine ciSup_le fun a => ?_
  -- a dyadic scale beyond every distance of the row
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (∑ b, |d.rho a b|) (by norm_num : (1 : ℝ) < 2)
  have hρN : ∀ b, d.rho a b < 2 ^ N := fun b =>
    lt_of_le_of_lt ((le_abs_self _).trans (Finset.single_le_sum (f := fun b => |d.rho a b|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ b))) hN
  set f : Site l → ℝ := fun b => d.mass b * (1 + d.rho a b) ^ 40 * d.D a b with hf
  -- the decomposition into `ρ < 1` and the shells `2^i ≤ ρ < 2^{i+1}`, `i < N`
  have hdec : ∀ b, f b = (if d.rho a b < 1 then f b else 0) + ∑ i ∈ Finset.range N,
      (if (2 : ℝ) ^ i ≤ d.rho a b ∧ d.rho a b < 2 ^ (i + 1) then f b else 0) := fun b => by
    have htel : ∑ i ∈ Finset.range N,
        (if (2 : ℝ) ^ i ≤ d.rho a b ∧ d.rho a b < 2 ^ (i + 1) then f b else 0) =
        ∑ i ∈ Finset.range N, ((if d.rho a b < (2 : ℝ) ^ (i + 1) then f b else 0) -
          (if d.rho a b < (2 : ℝ) ^ i then f b else 0)) :=
      Finset.sum_congr rfl fun i _ => by
        have hmono : (2 : ℝ) ^ i ≤ 2 ^ (i + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ i)
        by_cases h1 : d.rho a b < (2 : ℝ) ^ i
        · rw [ite_eq_right (fun h => by linarith [h.1]), ite_eq_left h1, ite_eq_left (by linarith)]
          ring
        · rw [ite_eq_right h1, sub_zero]
          by_cases h2 : d.rho a b < (2 : ℝ) ^ (i + 1)
          · rw [ite_eq_left ⟨not_lt.1 h1, h2⟩, ite_eq_left h2]
          · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right h2]
    rw [htel, Finset.sum_range_sub (fun i => if d.rho a b < (2 : ℝ) ^ i then f b else 0) N,
      ite_eq_left (hρN b), pow_zero]
    ring
  rw [show (∑ b, d.mass b * (1 + d.rho a b) ^ 40 * d.D a b) = ∑ b, f b from rfl]
  rw [Finset.sum_congr rfl fun b _ => hdec b, Finset.sum_add_distrib, Finset.sum_comm]
  refine add_le_add ?_ ?_
  · -- `ρ < 1`: `(1 + ρ)^{40} ≤ 2^{40}` and `∑_b P_ab = 1`
    have h1 : ∑ b, (if d.rho a b < 1 then f b else 0) ≤ ∑ b, 2 ^ 40 * d.P a b :=
      Finset.sum_le_sum fun b _ => by
        have hP0 : 0 ≤ d.P a b := mul_nonneg (hc b).le (hD0 a b)
        split_ifs with h
        · have hρ0 : 0 ≤ d.rho a b := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
          have h2 : (1 + d.rho a b) ^ 40 ≤ 2 ^ 40 := pow_le_pow_left₀ (by linarith) (by linarith) _
          have e : f b = (1 + d.rho a b) ^ 40 * d.P a b := by
            simp only [hf, RespData.P]
            ring
          rw [e]
          exact mul_le_mul_of_nonneg_right h2 hP0
        · positivity
    refine h1.trans ?_
    rw [← Finset.mul_sum, hP a, mul_one]
  · -- the shells: a geometric series
    refine (Finset.sum_le_sum fun i _ => hc_shell d KV K hc hD0 hV hK a i).trans ?_
    rw [← Finset.mul_sum]
    have hgeom : ∑ i ∈ Finset.range N, r ^ i ≤ 1 / (1 - r) := by
      have h1r : 0 < 1 - r := by linarith
      have e : ∑ i ∈ Finset.range N, r ^ i = (1 - r ^ N) / (1 - r) := by
        rw [geom_sum_eq hr1.ne N, ← neg_div_neg_eq]
        ring_nf
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 N]) h1r.le
    calc 2 * 3 ^ 40 * Real.sqrt (KV * K) * ∑ i ∈ Finset.range N, r ^ i
        ≤ 2 * 3 ^ 40 * Real.sqrt (KV * K) * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 2 * 3 ^ 40 / (1 - r) * Real.sqrt (KV * K) := by ring

/-- The singleton probes of §7.2.1 on the stopped run as in `highClosure_singleton`, with
`c_vol`, `A_F⁰`, `N₀` chosen after a cap `Ā` and before the schedule, which enters only through
`Valid δ A_min`, `k`, `λ_op` and `A(0) ≤ Ā`. -/
theorem highClosure_singleton' (q J K60 KV K40 κm κp : ℝ) (hq : 0 ≤ q ∧ q < 1) (hJ : 1 ≤ J)
    (hκ : 0 < κm ∧ κm ≤ κp) :
    ∀ k : ℕ, 600 ≤ k →
    ∃ η₀ : ℕ → ℝ, (∀ m, 0 < η₀ m) ∧ ∀ δ lamOp : ℝ, 0 < δ → 0 < lamOp → lamOp ≤ 1 →
    ∃ Amin₀ : ℝ, ∀ Ac aH D : ℝ, 1 ≤ Ac → 0 < D → ∀ Abar : ℝ, 1 ≤ Abar →
    ∃ cvol : ℝ, 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin → sc.k = k →
      sc.lamOp = lamOp → Amin₀ ≤ Amin → sc.A 0 ≤ Abar →
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (G : ℕ → Spatial.CellGrid l) (τ : GridSpace (Site l) n Ωs → ℕ)
      (ℰ A : Set (GridSpace (Site l) n Ωs)),
      GridSizes l r.γ r.g Ng r.x N0 AF D → |r.E| ≤ 4 → r.gp = ⟨q, J, Ac, KV, K40⟩ →
      r.BaseOK → (∀ ω, BaseMat (r.H0 ω) aH ((l : ℝ) ^ 2)) → pVol l ≤ cvol / r.γ →
      0 ≤ r.t 0 → gridTime r.g n ≤ pVol l → Measurable[gridPast r.k₀] r.z₀ →
      MeasurableSet[gridPast r.k₀] A → r.IsStop τ → r.AliveBefore τ →
      (∀ ω ∈ A, ∀ m ∈ sc.orders,
        sc.dw m (r.t 0) ^ (4 * m) * (r.dat ω 0).J (2 * m) ≤ 10 ^ (-12 : ℤ)) →
      (∀ ω ∈ A, ∀ j < τ ω, (r.dat ω j).J 60 ≤ K60 ∧
        (G j).Comparable κm κp (ellOf (r.dat ω j)) ∧ MatrixBounds sc (r.dat ω j) (r.t j) (G j)) →
      (∀ ω ∈ ℰ, ∀ j < τ ω, EtaBound sc (r.dat ω j) (r.t j) η₀) →
      CondFail l (gridMeasure P) A (ℰ ∩ {ω | ∃ j ≤ τ ω, (r.st ω j).1 = true ∧
        ∃ m ∈ sc.orders, 2 ≤ sc.dw m (r.t j) ^ (4 * m) * (r.dat ω j).J (2 * m)}) D := by
  intro k hk
  have hk1 : 1 ≤ k := by omega
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  obtain ⟨D60, -, hcr⟩ := probe_crossing'' q J K60 KV K40 κm κp 1 hq hJ hκ
  set H : ℝ := 10 ^ 14 * (1 + J + (1 + D60 ^ 2) * max K60 0) with hHdef
  have hKm : K60 ≤ max K60 0 := le_max_left _ _
  have hKm0 : 0 ≤ max K60 0 := le_max_right _ _
  have hD2 : 0 ≤ D60 ^ 2 := sq_nonneg _
  have hHle : 10 ^ 14 * (1 + J + (1 + D60 ^ 2) * K60) ≤ H := by
    have : (1 + D60 ^ 2) * K60 ≤ (1 + D60 ^ 2) * max K60 0 :=
      mul_le_mul_of_nonneg_left hKm (by positivity)
    rw [hHdef]
    linarith
  have hH8 : 8 * (J + max K60 0) ≤ H := by
    rw [hHdef]
    nlinarith [mul_nonneg hD2 hKm0]
  have hH0 : 0 < H := by
    rw [hHdef]
    have : 0 ≤ (1 + D60 ^ 2) * max K60 0 := by positivity
    have : (0 : ℝ) < 1 + J + (1 + D60 ^ 2) * max K60 0 := by linarith
    positivity
  obtain ⟨B₀, hB₀, hcr⟩ := hcr H hHle
  obtain ⟨η₀, hη₀, hcr⟩ := hcr k hk
  refine ⟨η₀, hη₀, fun δ lamOp hδ hlo0 hlo1 => ?_⟩
  obtain ⟨Amin₀, γ₀, hγ₀, hcr⟩ := hcr δ lamOp hδ hlo0 hlo1
  refine ⟨Amin₀, fun Ac aH D hAc hD Abar hAbar => ?_⟩
  have hcr := hcr Ac hAc
  obtain ⟨AFs, hsc⟩ := highClosure_stepCaps q hq aH H hH0 (4 * k) (max δ 1)
  -- the constants of the union bound, at the cap `Ā`
  set Ab : ℝ := Abar ^ (2 + dExp) with hAb
  have hdE : 0 ≤ 2 + dExp := by unfold dExp; norm_num
  have hAb1 : 1 ≤ Ab := Real.one_le_rpow hAbar hdE
  set C1 : ℝ := 1248 * (k : ℝ) ^ 2 with hC1
  set lam : ℝ := D + 3 + Real.log (2 * C1) with hlam
  have hlC : 0 ≤ Real.log (2 * C1) := Real.log_nonneg (by rw [hC1]; nlinarith)
  have hlam0 : 0 < lam := by rw [hlam]; linarith
  set κ : ℝ := k / (204800 * B₀ ^ 2 * Ab ^ 2) with hκdef
  have hκ0 : 0 < κ := by
    have : 0 < B₀ := by linarith
    positivity
  set cvol : ℝ := min (κ / lam) (γ₀ / Ab ^ 2) with hcvol
  have hcvol0 : 0 < cvol := lt_min (div_pos hκ0 hlam0) (by positivity)
  refine ⟨cvol, hcvol0, max AFs 0, fun AF hAF => ?_⟩
  obtain ⟨N0c, hN0c⟩ := hcr AF ((le_max_right _ _).trans hAF)
  obtain ⟨N0s, hN0s⟩ := hsc AF ((le_max_left _ _).trans hAF)
  set n0 : ℕ := ⌈D⌉₊ + 2 with hn0
  have hn0D : D + 2 ≤ n0 := by
    rw [hn0]
    push_cast
    linarith [Nat.le_ceil D]
  obtain ⟨N1, hN1⟩ := hc_exp_small n0 (1 / (624 * k)) (by positivity)
  refine ⟨max (max N0c N0s) N1, ?_⟩
  intro sc Amin hV hsk hsl hAm hcap
  have hN0c := hN0c sc Amin hV hsk hsl hAm
  have hM : ∀ m ∈ sc.orders, m ≤ 4 * k := by
    intro m hm
    rcases hV.2.1 with h | h <;> rw [h, hsk] at hm <;> simp at hm <;> omega
  obtain ⟨-, -, -, -, -, -, -, hAanti, -, hAmin1, hAmin, -, -⟩ := hV
  intro l _ n Ωs _ P _ r Ng G τ ℰ A hsz hE hgp hBOK hBase hpV _ hTn hz0 hAmeas hstop halive
    hstart hnode heta
  have hsz' := hsz
  obtain ⟨hγ, hγ1, hγl, hN0, hlN, hmesh, hx1, htr, hx2⟩ := hsz
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
  have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := by linarith
  have hNg1 : 1 ≤ Ng := hV1.trans hlN
  have hNg0 : 0 < Ng := by linarith
  have hlog0 : 0 ≤ Real.log ((l : ℝ) ^ 2) := Real.log_nonneg hV1
  have hp : pVol l = 1 + Real.log ((l : ℝ) ^ 2) := rfl
  have hp1 : 1 ≤ pVol l := by rw [hp]; linarith
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
    simp [Site, ZMod.card, sq]
  have hgq : r.gp.q = q := by rw [hgp]
  have hgJ : r.gp.J = J := by rw [hgp]
  have hgA : r.gp.Ac = Ac := by rw [hgp]
  have hgV : r.gp.KV = KV := by rw [hgp]
  have hg4 : r.gp.K40 = K40 := by rw [hgp]
  -- `k₀ ≤ n`, else there is no history
  by_cases hk₀n : r.k₀ ≤ n
  swap
  · have : IsEmpty (GridSpace (Site l) n Ωs) :=
      ⟨fun ω => hk₀n ((Nat.le_add_right _ _).trans (hstop.2 ω))⟩
    unfold CondFail
    rw [Subsingleton.elim (A ∩ _) ∅, measure_empty]
    exact zero_le
  -- `γ ≤ c_vol/p` and the exponent of the crossing bound
  set s₀ := gridTime r.g r.k₀ with hs₀
  have hs₀0 : 0 ≤ s₀ := hc_time_nonneg _ _
  have hAs : 1 ≤ sc.A s₀ := hAmin1.trans (hAmin _)
  have hAsb : sc.A s₀ ^ (2 + dExp) ≤ Ab :=
    Real.rpow_le_rpow (by linarith) ((hAanti hs₀0).trans hcap) hdE
  have hAs1 : 1 ≤ sc.A s₀ ^ (2 + dExp) := Real.one_le_rpow hAs hdE
  have hLe : sc.Lfun s₀ = lamOp * sc.A s₀ ^ (2 + dExp) := by
    unfold Schedule.Lfun
    rw [hsl]
  obtain ⟨hγ₀s, hexpo⟩ := hc_cvol k B₀ γ₀ lam Ab r.γ (pVol l) (sc.Lfun s₀)
    (sc.A s₀ ^ (2 + dExp)) hk1 hB₀ hγ₀ hlam0 hAb1 hγ hp1 hpV
    (by rw [hLe]; positivity)
    (by
      rw [hLe]
      calc lamOp * sc.A s₀ ^ (2 + dExp) ≤ 1 * sc.A s₀ ^ (2 + dExp) :=
            mul_le_mul_of_nonneg_right hlo1 (by linarith)
        _ ≤ Ab := by rw [one_mul]; exact hAsb)
    (by linarith) hAsb
  have hγ₀' : r.γ * sc.A s₀ ^ (2 * (2 + dExp)) ≤ γ₀ := by
    have e : sc.A s₀ ^ (2 * (2 + dExp)) = (sc.A s₀ ^ (2 + dExp)) ^ 2 := by
      rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_two]
    rw [e]
    exact hγ₀s
  -- the mesh ends
  set η : ℝ := Real.log 2 / (8 * k) with hη
  have hl2 := Real.log_two_gt_d9
  have hη0 : 0 < η := by positivity
  obtain ⟨e, he, hcov⟩ := hc_meshEnd r.g η hη0 r.k₀ hk₀n
  set Nm : ℕ := ⌊gridTime r.g n / η⌋₊ + 1 with hNm
  have hNmb : (Nm : ℝ) ≤ 12 * k * (1 + Real.log ((l : ℝ) ^ 2)) + 1 :=
    hc_meshCount k hk1 _ _ (hc_time_nonneg _ _) (hTn.trans_eq hp)
  -- the crossing bound at one site and one mesh end
  set T : ℝ := 48 * (1 + k * pVol l) * Real.exp (-(lam * pVol l)) +
    12 * (2 * Real.exp (-Ng / 2)) with hT
  have hcross : ∀ (b : Site l) (i : ℕ), gridMeasure P (A ∩ ℰ ∩ {ω |
      GoodStart sc (r.dat ω 0) H s₀ (gridTime r.g (e i)) {b} (Pi.single b 1) ∧
        ∃ t ≤ min (τ ω) (e i - r.k₀), Hit sc (r.dat ω t) H (gridTime r.g (r.k₀ + t))
          (gridTime r.g (e i)) {b} (Pi.single b 1)}) ≤ ENNReal.ofReal T * gridMeasure P A := by
    intro b i
    have hmesh' : r.g.MeshCond Ng (2 * AF + 10) :=
      hmesh.trans (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith))
    have htr' : truncCap (Fintype.card (Site l)) n Ng (AF + 4) ≤ r.x :=
      (hc_truncCap_mono _ _ hNg1 (le_max_right (D + 2) (AF + 4))).trans htr
    have htime : gridTime r.g (e i) - gridTime r.g r.k₀ ≤ 1 + Real.log ((l : ℝ) ^ 2) := by
      have := (hc_time_le_last r.g (e i)).trans hTn
      rw [hp] at this
      linarith
    have hszs : GridSizes l r.γ r.g Ng r.x N0s AF D :=
      ⟨hγ, hγ1, hγl, ((le_max_right _ _).trans (le_max_left _ _)).trans hN0, hlN, hmesh, hx1,
        htr, hx2⟩
    have h := hN0c l r.E r.γ n Ωs P r.g Ng r.x r.k₀ (e i) r.z₀ r.H0 (fun _ => Pi.single b 1) {b}
      (fun H' => respGuardSet' H' r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40
        ((l : ℝ) ^ 2) 40 r.g) G (fun ω => min (τ ω) (e i - r.k₀)) ℰ A hγ hγ1
      (((le_max_left _ _).trans (le_max_left _ _)).trans hN0) hlN hmesh' hx1 htr' hx2 (he i).1
      (he i).2 htime hγ₀' hz0 hBOK.1 hBOK.2 (fun _ => measurable_const)
      (fun _ => by
        intro h0
        have := congrFun h0 b
        simp at this)
      (fun _ a ha => by
        rw [Finset.mem_singleton] at ha
        exact Pi.single_eq_of_ne ha 1)
      (Finset.singleton_nonempty b)
      (fun a ha a' ha' => by
        rw [Finset.mem_singleton] at ha ha'
        rw [ha, ha']
        have : torusDist b b = 0 := by simp [torusDist, cyclicDist]
        rw [this, Nat.cast_zero]
        positivity)
      (fun ω kk => by
        rw [hgq, hgJ, hgA, hgV, hg4]
        exact highClosure_guard_sub (r.H0 ω) r.E r.γ hγ q J Ac KV K40 _ r.g kk)
      (fun kk => stopRun_guard_measurable r.E r.γ hγ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40
        ((l : ℝ) ^ 2) 40 r.g kk)
      (fun j => by
        have e1 : {ω | (fun ω => min (τ ω) (e i - r.k₀)) ω ≤ j} =
            {ω | τ ω ≤ j} ∪ {_ω | e i - r.k₀ ≤ j} := by
          ext ω
          simp [min_le_iff]
        rw [e1]
        exact (hstop.1 j).union (MeasurableSet.const _))
      (fun ω => by
        have := (he i).1
        have := min_le_right (τ ω) (e i - r.k₀)
        change r.k₀ + min (τ ω) (e i - r.k₀) ≤ e i
        omega)
      hAmeas
      (fun ω hω j hj => by
        have hjτ : j < τ ω := lt_of_lt_of_le hj (min_le_left _ _)
        obtain ⟨h1, h2⟩ := halive ω j hjτ
        obtain ⟨h3, h4, h5⟩ := hnode ω hω j hjτ
        exact ⟨h1, h2, h3, h4, h5⟩)
      (fun ω hω j hj => heta ω hω j (lt_of_lt_of_le hj (min_le_left _ _)))
      (fun ω kk ζ o hζ Z hZ =>
        hN0s l n Ωs r Ng D sc hszs hE hgq hBase hTn hM ω (e i) kk {b} ζ o hζ Z hZ)
    refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    -- the crossing bound at this end is at most `T`
    have hΔ : gridTime r.g (e i) - gridTime r.g r.k₀ ≤ pVol l := by rw [hp]; exact htime
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have hkΔ : 48 * (1 + k * (gridTime r.g (e i) - gridTime r.g r.k₀)) ≤ 48 * (1 + k * pVol l) := by
      have := mul_le_mul_of_nonneg_left hΔ hk0
      linarith
    have hex : Real.exp (-(k * (1 / r.γ)) / (204800 * B₀ ^ 2 * sc.Lfun s₀ ^ 2)) ≤
        Real.exp (-(lam * pVol l)) := by
      apply Real.exp_le_exp.2
      rw [neg_div]
      exact neg_le_neg hexpo
    rw [hT]
    apply add_le_add_left
    exact mul_le_mul hkΔ hex (Real.exp_pos _).le (by positivity)
  -- the cover of the bad event
  have hcover := hc_singleton_cover r sc k H J K60 η τ ℰ A e Nm hγ hH8 hH0 hgJ hBOK hstop halive
    hM (by rw [hη]; field_simp; linarith) he hcov hstart (fun ω hω j hj => (hnode ω hω j hj).1)
  -- the union bound
  have hVT : (Fintype.card (Site l) : ℝ) * Nm * T ≤ ((l : ℝ) ^ 2) ^ (-D) := by
    rw [hcard, hT, mul_add]
    have h1 := hc_term1 k hk1 ((l : ℝ) ^ 2) D Nm (pVol l) (lam * pVol l) hV1 hD hNmb
      (by linarith) (le_of_eq hp) (by rw [hp, hlam, hC1])
    have h2 := hc_term2 k hk1 ((l : ℝ) ^ 2) D Nm Ng n0 hV1 hlN hD hn0D hNmb
      (hN1 Ng ((le_max_right _ _).trans hN0))
    linarith
  exact hc_union _ _ _ _ _ hcover hcross hVT

end Anderson2D.Flow
