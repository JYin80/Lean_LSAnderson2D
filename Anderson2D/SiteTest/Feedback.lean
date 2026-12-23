module

public import Anderson2D.SiteTest.Weights
public import Anderson2D.Flow.LocalDrift

/-!
# Feedback bounds and weighted outputs

The bounds (7.5)–(7.8) at a frozen state with an analytic gap, and the weighted outputs (7.10),
(7.11), (7.13) of the probe up to the first hit.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace Anderson2D.Probe

section Aux

variable {l : ℕ} [NeZero l]

/-- `ρ ≥ 0`. -/
private theorem feedback_rho_nonneg (d : RespData l) (x y : Site l) : 0 ≤ d.rho x y :=
  mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- The triangle inequality in `L²(c)`. -/
private theorem feedback_sqrt_add {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) (f g : Site l → ℂ) :
    Real.sqrt (∑ a, c a * ‖(f + g) a‖ ^ 2) ≤
      Real.sqrt (∑ a, c a * ‖f a‖ ^ 2) + Real.sqrt (∑ a, c a * ‖g a‖ ^ 2) := by
  have e : ∀ v : Site l → ℂ, Real.sqrt (∑ a, c a * ‖v a‖ ^ 2) =
      ‖WithLp.toLp 2 (fun a => (Real.sqrt (c a) : ℂ) * v a)‖ := fun v => by
    rw [EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun a _ => ?_)
    rw [PiLp.toLp_apply, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (hc a)]
  have hadd : (fun a => (Real.sqrt (c a) : ℂ) * (f + g) a) =
      (fun a => (Real.sqrt (c a) : ℂ) * f a) + fun a => (Real.sqrt (c a) : ℂ) * g a := by
    funext a
    simp [mul_add]
  rw [e, e, e, hadd, WithLp.toLp_add]
  exact norm_add_le _ _

/-- The layer bound `(1 + x)^{−4} ≤ ∑_{k ≤ N} 16^{1−k} 1[x ≤ 2^k]` for `0 ≤ x ≤ 2^N`. -/
private theorem feedback_layer {x : ℝ} (hx : 0 ≤ x) (N : ℕ) (hN : x ≤ 2 ^ N) :
    1 / (1 + x) ^ 4 ≤
      ∑ k ∈ Finset.range (N + 1), 16 * (1 / 16 : ℝ) ^ k * (if x ≤ 2 ^ k then 1 else 0) := by
  induction N with
  | zero =>
    have h1 : 1 / (1 + x) ^ 4 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by linarith)
    rw [Finset.sum_range_one, pow_zero]
    simp only [hN, ↓reduceIte]
    linarith
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hsum : 0 ≤ ∑ k ∈ Finset.range (n + 1),
        16 * (1 / 16 : ℝ) ^ k * (if x ≤ 2 ^ k then 1 else 0) :=
      Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
    by_cases h : x ≤ 2 ^ n
    · have hlast : 0 ≤ 16 * (1 / 16 : ℝ) ^ (n + 1) * (if x ≤ 2 ^ (n + 1) then 1 else 0) := by
        simp only [hN, ↓reduceIte]
        positivity
      linarith [ih h]
    · push Not at h
      simp only [hN, ↓reduceIte]
      have h16 : ((2 : ℝ) ^ n) ^ 4 = 16 ^ n := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      have e : 16 * (1 / 16 : ℝ) ^ (n + 1) * 1 = 1 / ((2 : ℝ) ^ n) ^ 4 := by
        rw [h16, pow_succ, _root_.one_div_pow]
        field_simp
      have : 1 / (1 + x) ^ 4 ≤ 16 * (1 / 16 : ℝ) ^ (n + 1) * 1 := by
        rw [e]
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_left₀ (by positivity) (by linarith) 4)
      linarith

/-- `∫_b (1 + ρ_ob)^{−4} ≤ 22K_V` from the volume bound `c(B_{Rℓ}(o)) ≤ K_V R²`, `R ≥ 1`. -/
private theorem feedback_volume (d : RespData l) {KV : ℝ} (hc : ∀ a, 0 ≤ d.mass a)
    (o : Site l)
    (hV : ∀ R : ℝ, 1 ≤ R → ∑ b, (if d.rho o b ≤ R then d.mass b else 0) ≤ KV * R ^ 2) :
    ∑ b, d.mass b * (1 / (1 + d.rho o b) ^ 2) ^ 2 ≤ 22 * KV := by
  have hKV : 0 ≤ KV := by
    have := hV 1 le_rfl
    have h0 : 0 ≤ ∑ b, (if d.rho o b ≤ 1 then d.mass b else 0) :=
      Finset.sum_nonneg fun b _ => by
        split_ifs
        · exact hc b
        · exact le_rfl
    nlinarith
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (∑ b, d.rho o b) (by norm_num : (1 : ℝ) < 2)
  have hxN : ∀ b, d.rho o b ≤ 2 ^ N := fun b =>
    (Finset.single_le_sum (f := fun b => d.rho o b)
      (fun b _ => feedback_rho_nonneg d o b) (Finset.mem_univ b)).trans hN.le
  have hpt : ∀ b, d.mass b * (1 / (1 + d.rho o b) ^ 2) ^ 2 ≤
      ∑ k ∈ Finset.range (N + 1),
        16 * (1 / 16 : ℝ) ^ k * (if d.rho o b ≤ 2 ^ k then d.mass b else 0) := fun b => by
    have e : (1 / (1 + d.rho o b) ^ 2) ^ 2 = 1 / (1 + d.rho o b) ^ 4 := by
      rw [div_pow, one_pow, ← pow_mul]
    rw [e]
    refine (mul_le_mul_of_nonneg_left (feedback_layer (feedback_rho_nonneg d o b) N (hxN b))
      (hc b)).trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  have hgeom : ∑ k ∈ Finset.range (N + 1), (1 / 4 : ℝ) ^ k ≤ 4 / 3 := by
    rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]
    have : (0 : ℝ) ≤ (1 / 4) ^ (N + 1) := by positivity
    linarith
  calc ∑ b, d.mass b * (1 / (1 + d.rho o b) ^ 2) ^ 2
      ≤ ∑ b, ∑ k ∈ Finset.range (N + 1),
          16 * (1 / 16 : ℝ) ^ k * (if d.rho o b ≤ 2 ^ k then d.mass b else 0) :=
        Finset.sum_le_sum fun b _ => hpt b
    _ = ∑ k ∈ Finset.range (N + 1),
          16 * (1 / 16 : ℝ) ^ k * ∑ b, (if d.rho o b ≤ 2 ^ k then d.mass b else 0) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range (N + 1), 16 * (1 / 16 : ℝ) ^ k * (KV * (2 ^ k) ^ 2) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          (hV _ (one_le_pow₀ (by norm_num))) (by positivity)
    _ = 16 * KV * ∑ k ∈ Finset.range (N + 1), (1 / 4 : ℝ) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h4 : (1 / 16 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ 2 = (1 / 4) ^ k := by
          rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]
          norm_num
        rw [← h4]
        ring
    _ ≤ 16 * KV * (4 / 3) := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ 22 * KV := by nlinarith

/-- Consequences of (5.11) used below: positive mass, `D ≥ 0`, `C` symmetric with
`∑_b |C_ab|² = 𝔪c_a`, `|𝒬_ab| = c_bD_ab`, `‖𝒬‖_{L²(c)} ≤ q` and `𝒮 = I + 𝒬𝒮`. -/
private theorem feedback_setup {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E q : ℝ} (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (hq : 0 ≤ q ∧ q < 1) (hgap : AnalyticGap (analyticQ d.G d.β) q) :
    (∀ a, 0 < d.mass a) ∧ (∀ a b, 0 ≤ d.D a b) ∧
      (∀ a b, d.C a b = d.C b a) ∧ (∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a) ∧
      (∀ a b, ‖d.Qd a b‖ = d.mass b * d.D a b) ∧
      (∀ f : Site l → ℂ, ∑ a, d.mass a * ‖(d.Qd *ᵥ f) a‖ ^ 2 ≤
        q ^ 2 * ∑ a, d.mass a * ‖f a‖ ^ 2) ∧
      ∀ f : Site l → ℂ, d.S *ᵥ f = f + d.Qd *ᵥ (d.S *ᵥ f) := by
  obtain ⟨hsym, -, -, -, -, hsum, hmass, -, hdet, hQ⟩ :=
    resp_markov hH hHr d hm hβ hν hG hq hgap
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hc : ∀ a, 0 < d.mass a := fun a => (hmass a).1
  have hCs : ∀ a b, d.C a b = d.C b a := fun a b => by
    have := congrFun (congrFun hsym b) a
    rwa [transpose_apply] at this
  have hD0 : ∀ a b, 0 ≤ d.D a b := fun a b =>
    div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hm.le (hc a).le) (hc b).le)
  have hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a := fun a => by
    have e : ∀ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a * (d.mass b * d.D a b) := fun b => by
      have := (hc a).ne'
      have := (hc b).ne'
      have := hm.ne'
      rw [RespData.D]
      field_simp
    rw [Finset.sum_congr rfl fun b _ => e b, ← Finset.mul_sum, hsum a, mul_one]
  have hQn : ∀ a b, ‖d.Qd a b‖ = d.mass b * d.D a b := fun a b => by
    have hya := hy a
    have hyb := hy b
    simp only [RespData.Qd, RespData.D, RespData.C, RespData.mass, RespData.h, of_apply,
      norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos hβ, abs_of_pos (div_pos hyb hya), abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, mul_pow, Real.sq_sqrt hya.le,
      Real.sq_sqrt hyb.le]
    field_simp
  have hS : ∀ f : Site l → ℂ, d.S *ᵥ f = f + d.Qd *ᵥ (d.S *ᵥ f) := fun f => by
    have h2 : (1 - d.Qd) * d.S = 1 := mul_nonsing_inv _ hdet
    have h3 : d.S = 1 + d.Qd * d.S := by
      rw [Matrix.sub_mul, Matrix.one_mul] at h2
      rw [← h2]
      abel
    conv_lhs => rw [h3]
    rw [add_mulVec, one_mulVec, ← mulVec_mulVec]
  exact ⟨hc, hD0, hCs, hrow, hQn, hQ, hS⟩

/-- `∫_b D_ab² ≤ J₀`. -/
private theorem feedback_J (d : RespData l) (a : Site l) :
    ∑ b, d.mass b * d.D a b ^ 2 ≤ d.J 0 := by
  refine le_ciSup_of_le (Finite.bddAbove_range _) a (le_of_eq ?_)
  simp

/-- `∫_b ρ_ab^{120} D_ab² ≤ J₆₀`. -/
private theorem feedback_J60 (d : RespData l) (a : Site l) :
    ∑ b, d.mass b * d.rho a b ^ 120 * d.D a b ^ 2 ≤ d.J 60 :=
  le_ciSup_of_le (Finite.bddAbove_range _) a le_rfl

/-- `(1 + ρ)^{20} ≤ 2^{20}(2 + ρ^{120})` for `ρ ≥ 0`. -/
private theorem feedback_pow20 {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (1 + ρ) ^ 20 ≤ 2 ^ 20 * (2 + ρ ^ 120) := by
  have h120 : 0 ≤ ρ ^ 120 := pow_nonneg hρ _
  rcases le_total ρ 1 with h | h
  · have : (1 + ρ) ^ 20 ≤ 2 ^ 20 := pow_le_pow_left₀ (by linarith) (by linarith) 20
    nlinarith
  · have h1 : (1 + ρ) ^ 20 ≤ (2 * ρ) ^ 20 := pow_le_pow_left₀ (by linarith) (by linarith) 20
    have h2 : ρ ^ 20 ≤ ρ ^ 120 := pow_le_pow_right₀ h (by norm_num)
    rw [mul_pow] at h1
    nlinarith

/-- `I₈ ≤ (22K_V)^{1/2}(2^{20}(2K_J + K₆₀))^{1/2}` from `J₀ ≤ K_J`, `J₆₀ ≤ K₆₀` and the volume
bound, by Cauchy–Schwarz with the weight `(1 + ρ)^{−2}`. -/
private theorem feedback_I8 (d : RespData l) {KJ K60 KV : ℝ} (hmass : ∀ a, 0 < d.mass a)
    (hJ0 : d.J 0 ≤ KJ) (hJ60 : d.J 60 ≤ K60)
    (hV : ∀ a, ∀ R : ℝ, 1 ≤ R → ∑ b, (if d.rho a b ≤ R then d.mass b else 0) ≤ KV * R ^ 2) :
    d.I 8 ≤ Real.sqrt (22 * KV) * Real.sqrt (2 ^ 20 * (2 * KJ + K60)) := by
  refine ciSup_le fun a => ?_
  have hvol := feedback_volume d (fun a => (hmass a).le) a (hV a)
  have hmom : ∑ b, (Real.sqrt (d.mass b) * (1 + d.rho a b) ^ 10 * d.D a b) ^ 2 ≤
      2 ^ 20 * (2 * KJ + K60) := by
    have hpt : ∀ b, (Real.sqrt (d.mass b) * (1 + d.rho a b) ^ 10 * d.D a b) ^ 2 ≤
        2 ^ 20 * (2 * (d.mass b * d.D a b ^ 2) + d.mass b * d.rho a b ^ 120 * d.D a b ^ 2) :=
      fun b => by
        have e : (Real.sqrt (d.mass b) * (1 + d.rho a b) ^ 10 * d.D a b) ^ 2 =
            d.mass b * d.D a b ^ 2 * (1 + d.rho a b) ^ 20 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (hmass b).le, ← pow_mul]
          ring
        rw [e]
        have h1 := feedback_pow20 (feedback_rho_nonneg d a b)
        have h2 : 0 ≤ d.mass b * d.D a b ^ 2 := mul_nonneg (hmass b).le (sq_nonneg _)
        nlinarith [mul_le_mul_of_nonneg_left h1 h2]
    refine (Finset.sum_le_sum fun b _ => hpt b).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := (feedback_J d a).trans hJ0
    have := (feedback_J60 d a).trans hJ60
    linarith
  calc ∑ b, d.mass b * (1 + d.rho a b) ^ 8 * d.D a b
      = ∑ b, (Real.sqrt (d.mass b) * (1 / (1 + d.rho a b) ^ 2)) *
          (Real.sqrt (d.mass b) * (1 + d.rho a b) ^ 10 * d.D a b) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        have h1 : 0 < 1 + d.rho a b := by linarith [feedback_rho_nonneg d a b]
        have h2 : Real.sqrt (d.mass b) * Real.sqrt (d.mass b) = d.mass b :=
          Real.mul_self_sqrt (hmass b).le
        field_simp
        rw [Real.sq_sqrt (hmass b).le]
        ring
    _ ≤ Real.sqrt (∑ b, (Real.sqrt (d.mass b) * (1 / (1 + d.rho a b) ^ 2)) ^ 2) *
          Real.sqrt (∑ b, (Real.sqrt (d.mass b) * (1 + d.rho a b) ^ 10 * d.D a b) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt (22 * KV) * Real.sqrt (2 ^ 20 * (2 * KJ + K60)) := by
        refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt hmom) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)) hvol
        rw [mul_pow, Real.sq_sqrt (hmass b).le]

/-- `|x_b| ≤ c_b^{−1/4}‖x‖_{4/3,c}`. -/
private theorem feedback_ptwise {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (x : Site l → ℂ)
    (b : Site l) : ‖x b‖ ≤ c b ^ (-(1 / 4 : ℝ)) * wNorm (4 / 3) c x := by
  have hW : wNorm (4 / 3) c x =
      (∑ a, c a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
    unfold wNorm
    norm_num
  have hterm : c b ^ (1 / 3 : ℝ) * ‖x b‖ ^ (4 / 3 : ℝ) ≤
      ∑ a, c a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ) :=
    Finset.single_le_sum (f := fun a => c a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ))
      (fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _))
      (Finset.mem_univ b)
  have h1 : (c b ^ (1 / 3 : ℝ) * ‖x b‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) =
      c b ^ (1 / 4 : ℝ) * ‖x b‖ := by
    rw [Real.mul_rpow (Real.rpow_nonneg (hc b).le _) (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (hc b).le, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have h2 : c b ^ (1 / 4 : ℝ) * ‖x b‖ ≤ wNorm (4 / 3) c x := by
    rw [hW, ← h1]
    exact Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (hc b).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)) hterm (by norm_num)
  have e : ‖x b‖ = c b ^ (-(1 / 4 : ℝ)) * (c b ^ (1 / 4 : ℝ) * ‖x b‖) := by
    rw [← mul_assoc, ← Real.rpow_add (hc b)]
    simp
  rw [e]
  exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (hc b).le _)

/-- `‖y‖_{4,c} ≤ (∑_a c_a⁻¹)^{1/4} M` when `|y_a| ≤ M`. -/
private theorem feedback_wNorm4_le {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (y : Site l → ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hy : ∀ a, ‖y a‖ ≤ M) :
    wNorm 4 c y ≤ (∑ a, (c a)⁻¹) ^ (1 / 4 : ℝ) * M := by
  have e : wNorm 4 c y = (∑ a, (c a)⁻¹ * ‖y a‖ ^ 4) ^ (1 / 4 : ℝ) := by
    unfold wNorm
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (1 - 4 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_ofNat]
  have hsum : ∑ a, (c a)⁻¹ * ‖y a‖ ^ 4 ≤ (∑ a, (c a)⁻¹) * M ^ 4 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hy a) 4) (inv_nonneg.mpr (hc a).le)
  have h0 : 0 ≤ ∑ a, (c a)⁻¹ * ‖y a‖ ^ 4 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (inv_nonneg.mpr (hc a).le) (by positivity)
  have hS0 : 0 ≤ ∑ a, (c a)⁻¹ := Finset.sum_nonneg fun a _ => inv_nonneg.mpr (hc a).le
  rw [e]
  refine (Real.rpow_le_rpow h0 hsum (by norm_num)).trans_eq ?_
  rw [Real.mul_rpow hS0 (by positivity), show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.pow_rpow_inv_natCast hM (by norm_num)]

/-- Every matrix is bounded from `L^{4/3}(c)` to `L⁴(c)` on the finite torus. -/
private theorem feedback_smooth (M : Matrix (Site l) (Site l) ℂ) {c : Site l → ℝ}
    (hc : ∀ a, 0 < c a) :
    ∃ Ac : ℝ, ∀ x, wNorm 4 c (M *ᵥ x) ≤ Ac ^ 2 * wNorm (4 / 3) c x := by
  set K : ℝ := ∑ a, ∑ b, ‖M a b‖ * c b ^ (-(1 / 4 : ℝ)) with hK
  set P : ℝ := (∑ a, (c a)⁻¹) ^ (1 / 4 : ℝ) with hP
  have hrow0 : ∀ a b, 0 ≤ ‖M a b‖ * c b ^ (-(1 / 4 : ℝ)) := fun a b =>
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (hc b).le _)
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hrow0 a b
  have hP0 : 0 ≤ P :=
    Real.rpow_nonneg (Finset.sum_nonneg fun a _ => inv_nonneg.mpr (hc a).le) _
  refine ⟨Real.sqrt (P * K), fun x => ?_⟩
  rw [Real.sq_sqrt (mul_nonneg hP0 hK0)]
  set W := wNorm (4 / 3) c x with hWdef
  have hW0 : 0 ≤ W :=
    Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)) _
  have hy : ∀ a, ‖(M *ᵥ x) a‖ ≤ K * W := fun a => by
    calc ‖(M *ᵥ x) a‖ ≤ ∑ b, ‖M a b‖ * ‖x b‖ := by
          rw [mulVec, dotProduct]
          refine (norm_sum_le _ _).trans_eq ?_
          simp only [norm_mul]
      _ ≤ ∑ b, ‖M a b‖ * (c b ^ (-(1 / 4 : ℝ)) * W) :=
          Finset.sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (feedback_ptwise hc x b) (norm_nonneg _)
      _ = (∑ b, ‖M a b‖ * c b ^ (-(1 / 4 : ℝ))) * W := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by ring
      _ ≤ K * W := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun a => ∑ b, ‖M a b‖ * c b ^ (-(1 / 4 : ℝ)))
            (fun a _ => Finset.sum_nonneg fun b _ => hrow0 a b) (Finset.mem_univ a)) hW0
  refine (feedback_wNorm4_le hc _ (mul_nonneg hK0 hW0) hy).trans_eq ?_
  ring

/-- `|g_a| ≤ ‖B‖` from the Euclidean norms of the row and column of `C` at `a`. -/
private theorem feedback_gd_le (d : RespData l) (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    (hCs : ∀ a b, d.C a b = d.C b a) (hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a)
    {t : ℝ} (ht : 0 ≤ t) (hB : OpNormLe d.B t) (a : Site l) : ‖d.gd a‖ ≤ t := by
  set r : Site l → ℂ := fun y => d.C a y with hr
  have hCBC : (d.C * d.B * d.C) a a = ∑ y, r y * (d.B *ᵥ r) y := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.mul_apply]
    simp only [hr, mulVec, dotProduct, hCs _ a]
  have hr2 : ∑ y, ‖r y‖ ^ 2 = d.m * d.mass a := hrow a
  have hpos : 0 < d.m * d.mass a := mul_pos hm (hmass a)
  have hnorm : ‖(d.C * d.B * d.C) a a‖ ≤ t * (d.m * d.mass a) := by
    rw [hCBC]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    have hBr : Real.sqrt (∑ y, ‖(d.B *ᵥ r) y‖ ^ 2) ≤ t * Real.sqrt (∑ y, ‖r y‖ ^ 2) := by
      refine (Real.sqrt_le_sqrt (hB r)).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
    refine (mul_le_mul_of_nonneg_left hBr (Real.sqrt_nonneg _)).trans_eq ?_
    rw [hr2, mul_left_comm, Real.mul_self_sqrt hpos.le]
  rw [RespData.gd, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
    div_le_iff₀ hpos]
  exact hnorm

/-- `‖M + N‖ ≤ s + t` from `‖M‖ ≤ s` and `‖N‖ ≤ t`. -/
private theorem feedback_opNorm_add {M N : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hM : OpNormLe M s) (hN : OpNormLe N t) : OpNormLe (M + N) (s + t) := by
  intro x
  have h1 : ∀ v : Site l → ℂ, Real.sqrt (∑ a, (fun _ => (1 : ℝ)) a * ‖v a‖ ^ 2) =
      Real.sqrt (∑ a, ‖v a‖ ^ 2) := fun v => by simp
  have htri := feedback_sqrt_add (c := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    (M *ᵥ x) (N *ᵥ x)
  rw [h1, h1, h1, ← add_mulVec] at htri
  have hM' : Real.sqrt (∑ a, ‖(M *ᵥ x) a‖ ^ 2) ≤ s * Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
    refine (Real.sqrt_le_sqrt (hM x)).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]
  have hN' : Real.sqrt (∑ a, ‖(N *ᵥ x) a‖ ^ 2) ≤ t * Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
    refine (Real.sqrt_le_sqrt (hN x)).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  have hX := Real.sqrt_nonneg (∑ a, ‖x a‖ ^ 2)
  have hfin : Real.sqrt (∑ a, ‖((M + N) *ᵥ x) a‖ ^ 2) ≤
      (s + t) * Real.sqrt (∑ a, ‖x a‖ ^ 2) := by linarith
  have h0 : 0 ≤ ∑ a, ‖((M + N) *ᵥ x) a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have h0' : 0 ≤ ∑ a, ‖x a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hfin 2
  rwa [Real.sq_sqrt h0, mul_pow, Real.sq_sqrt h0'] at this

/-- `‖diag(v)‖ ≤ t` when `|v_a| ≤ t` for all `a`. -/
private theorem feedback_opNorm_diag {v : Site l → ℂ} {t : ℝ} (hv : ∀ a, ‖v a‖ ≤ t) :
    OpNormLe (diagonal v) t := by
  intro x
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mulVec_diagonal, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hv a) 2) (sq_nonneg _)

/-- The row sum `∑_b |𝒮_ab|` is the value at `a` of `𝒮f` for a test vector `‖f‖_∞ ≤ 1`. -/
private theorem feedback_row (S : Matrix (Site l) (Site l) ℂ) (a : Site l) :
    ∃ f : Site l → ℂ, (∀ b, ‖f b‖ ≤ 1) ∧ ∑ b, ‖S a b‖ = ‖(S *ᵥ f) a‖ := by
  refine ⟨fun b => starRingEnd ℂ (S a b) / (‖S a b‖ : ℂ), fun b => ?_, ?_⟩
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
    exact div_self_le_one _
  · have e : (S *ᵥ fun b => starRingEnd ℂ (S a b) / (‖S a b‖ : ℂ)) a =
        ((∑ b, ‖S a b‖ : ℝ) : ℂ) := by
      rw [mulVec, dotProduct, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← mul_div_assoc, Complex.mul_conj']
      by_cases h : ‖S a b‖ = 0
      · simp [h]
      · have : (‖S a b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
        field_simp
    rw [e, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun b _ => norm_nonneg _)]

/-- From `∑_b |𝒮_ab| ≤ s` and `‖B‖ ≤ t`: `‖v‖_∞ ≤ st` and `‖𝒱‖ ≤ st + t`. -/
private theorem feedback_global (d : RespData l) (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    (hCs : ∀ a b, d.C a b = d.C b a) (hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a)
    {s t : ℝ} (hs : ∀ a, ∑ b, ‖d.S a b‖ ≤ s) (ht : 0 ≤ t) (hB : OpNormLe d.B t) :
    ∃ t₁ t₂ : ℝ, 0 ≤ t₂ ∧ t₁ + t₂ = 2 * s * t + t ∧ (∀ a, ‖d.v a‖ ≤ t₁) ∧
      OpNormLe d.Vc t₂ := by
  have hs0 : 0 ≤ s := (Finset.sum_nonneg fun b _ => norm_nonneg _).trans (hs 0)
  have hg := feedback_gd_le d hm hmass hCs hrow ht hB
  have hv : ∀ a, ‖d.v a‖ ≤ s * t := fun a => by
    rw [RespData.v, mulVec, dotProduct]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ b, ‖d.S a b * d.gd b‖ ≤ ∑ b, ‖d.S a b‖ * t :=
          Finset.sum_le_sum fun b _ => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hg b) (norm_nonneg _)
      _ = (∑ b, ‖d.S a b‖) * t := by rw [Finset.sum_mul]
      _ ≤ s * t := mul_le_mul_of_nonneg_right (hs a) ht
  refine ⟨s * t, s * t + t, by positivity, by ring, hv, ?_⟩
  exact feedback_opNorm_add (mul_nonneg hs0 ht) ht (feedback_opNorm_diag hv) hB

/-- When every `ρ_ab ≤ 1`, so that `∫ c ≤ K_V`: `∑_b |𝒮_ab| ≤ 1 + (K_JK_V)^{1/2}/(1 − q)`, from
`𝒮 = I + 𝒬𝒮`, `|𝒬_ab| = c_bD_ab` and `‖𝒮‖_{L²(c)} ≤ (1 − q)⁻¹`. -/
private theorem feedback_rowS (d : RespData l) {q KJ KV : ℝ} (hq : 0 ≤ q ∧ q < 1)
    (hmass : ∀ a, 0 < d.mass a) (hQn : ∀ a b, ‖d.Qd a b‖ = d.mass b * d.D a b)
    (hQ : ∀ f : Site l → ℂ, ∑ a, d.mass a * ‖(d.Qd *ᵥ f) a‖ ^ 2 ≤
      q ^ 2 * ∑ a, d.mass a * ‖f a‖ ^ 2)
    (hS : ∀ f : Site l → ℂ, d.S *ᵥ f = f + d.Qd *ᵥ (d.S *ᵥ f))
    (hJa : ∀ a, ∑ b, d.mass b * d.D a b ^ 2 ≤ KJ) (htot : ∑ b, d.mass b ≤ KV) (a : Site l) :
    ∑ b, ‖d.S a b‖ ≤ 1 + Real.sqrt KJ * Real.sqrt KV / (1 - q) := by
  have h1q : 0 < 1 - q := by linarith [hq.2]
  obtain ⟨f, hf, hfa⟩ := feedback_row d.S a
  rw [hfa]
  set w := d.S *ᵥ f with hw
  have hc0 : ∀ a, 0 ≤ d.mass a := fun a => (hmass a).le
  set N : (Site l → ℂ) → ℝ := fun v => Real.sqrt (∑ a, d.mass a * ‖v a‖ ^ 2) with hN
  have hNf : N f ≤ Real.sqrt KV := by
    refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun b _ => ?_).trans htot)
    exact mul_le_of_le_one_right (hc0 b) (pow_le_one₀ (norm_nonneg _) (hf b))
  have hNQ : N (d.Qd *ᵥ w) ≤ q * N w := by
    refine (Real.sqrt_le_sqrt (hQ w)).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq.1]
  have hNw : N w ≤ Real.sqrt KV / (1 - q) := by
    have htri : N w ≤ N f + N (d.Qd *ᵥ w) := by
      have := feedback_sqrt_add hc0 f (d.Qd *ᵥ w)
      rwa [← hS f] at this
    rw [le_div_iff₀ h1q]
    nlinarith
  have hQa : ‖(d.Qd *ᵥ w) a‖ ≤ Real.sqrt KJ * N w := by
    calc ‖(d.Qd *ᵥ w) a‖ ≤ ∑ b, ‖d.Qd a b‖ * ‖w b‖ := by
          rw [mulVec, dotProduct]
          refine (norm_sum_le _ _).trans_eq ?_
          simp only [norm_mul]
      _ = ∑ b, (Real.sqrt (d.mass b) * d.D a b) * (Real.sqrt (d.mass b) * ‖w b‖) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hQn, show (Real.sqrt (d.mass b) * d.D a b) * (Real.sqrt (d.mass b) * ‖w b‖) =
            Real.sqrt (d.mass b) ^ 2 * (d.D a b * ‖w b‖) by ring, Real.sq_sqrt (hc0 b)]
          ring
      _ ≤ Real.sqrt (∑ b, (Real.sqrt (d.mass b) * d.D a b) ^ 2) *
            Real.sqrt (∑ b, (Real.sqrt (d.mass b) * ‖w b‖) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = Real.sqrt (∑ b, d.mass b * d.D a b ^ 2) * N w := by
          congr 1
          · congr 1
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [mul_pow, Real.sq_sqrt (hc0 b)]
          · congr 1
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [mul_pow, Real.sq_sqrt (hc0 b)]
      _ ≤ Real.sqrt KJ * N w :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hJa a)) (Real.sqrt_nonneg _)
  have hwa : w a = f a + (d.Qd *ᵥ w) a := by
    have := congrFun (hS f) a
    rwa [Pi.add_apply] at this
  rw [hwa]
  refine (norm_add_le _ _).trans ?_
  have h2 : Real.sqrt KJ * N w ≤ Real.sqrt KJ * (Real.sqrt KV / (1 - q)) :=
    mul_le_mul_of_nonneg_left hNw (Real.sqrt_nonneg _)
  rw [mul_div_assoc]
  linarith [hf a]

end Aux

/-- (7.5) to (7.8) at a gapped frozen state: the white bound for `υ`,
the row bound (7.6) for `B₁`, `‖v‖_∞ + ‖V₁‖ ≤ C/√𝔪` (7.7), and the variance (7.8) of the scalar
noise of `R`, with `K_Ξ = (1 − q₀)⁻¹`. -/
theorem probe_feedback (q₀ KJ K60 KV : ℝ) (hq : 0 ≤ q₀ ∧ q₀ < 1) (hKJ : 1 ≤ KJ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (H : Matrix (Site l) (Site l) ℂ) (E : ℝ)
      (d : RespData l), H.IsHermitian → (∀ x z, (H x z).im = 0) → 0 < d.β → 0 < d.m →
      IsPositiveRoot H E d.β d.ν → d.G = (fieldPencil H E d.β d.ν)⁻¹ →
      AnalyticGap (analyticQ d.G d.β) q₀ → d.J 0 ≤ KJ → d.J 60 ≤ K60 →
      (∀ a, ∀ R : ℝ, 1 ≤ R → ∑ b, (if d.rho a b ≤ R then d.mass b else 0) ≤ KV * R ^ 2) →
      (∀ a, ∑ j, ‖d.u j a‖ ^ 2 ≤ KJ / ((1 - q₀) ^ 2 * d.m)) ∧
      (∀ (x : Site l → ℂ) a, ‖(d.B *ᵥ x) a‖ ^ 2 / d.mass a ≤
        C * d.J 0 / d.m * ∑ b, d.D a b * ‖x b‖ ^ 2) ∧
      (∃ t₁ t₂ : ℝ, 0 ≤ t₂ ∧ t₁ + t₂ ≤ C / Real.sqrt d.m ∧ (∀ a, ‖d.v a‖ ≤ t₁) ∧
        OpNormLe d.Vc t₂) ∧
      ∀ ξ : Site l → ℂ,
        ∑ j, ‖∑ a, star (probeZhat d ξ a) * d.ξ j a * probeZ d ξ a‖ ^ 2 ≤
          1 / ((1 - q₀) ^ 2 * d.m) * ∑ a, ‖probeZhat d ξ a‖ ^ 2 * ‖probeZ d ξ a‖ ^ 2 / d.mass a :=
  by
  have h1q : 0 < 1 - q₀ := by linarith [hq.2]
  set Cq : ℝ := (2 + q₀) / (1 - q₀) ^ 2 with hCq
  have hCq0 : 0 < Cq := div_pos (by linarith [hq.1]) (by positivity)
  set C8 : ℝ := Real.sqrt (22 * KV) * Real.sqrt (2 ^ 20 * (2 * KJ + K60)) with hC8
  obtain ⟨Cs, hCs0, hCs⟩ := resp_supNorm q₀ KV C8 hq
  set s₂ : ℝ := 1 + Real.sqrt KJ * Real.sqrt KV / (1 - q₀) with hs₂
  have hs₂0 : 0 ≤ s₂ := by positivity
  set C₂ : ℝ := (2 * s₂ + 1) * Cq * Real.sqrt KJ with hC₂
  set C : ℝ := max (max (Cq ^ 2) (Cs * KJ)) C₂ with hC
  have hCq2 : Cq ^ 2 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCsC : Cs * KJ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC₂C : C₂ ≤ C := le_max_right _ _
  refine ⟨C, (by positivity : 0 < Cq ^ 2).trans_le hCq2, ?_⟩
  intro l _ H E d hH hHr hβ hm hν hG hgap hJ0 hJ60 hV
  obtain ⟨hmass, hD, hCsym, hrow, hQn, hQ, hS⟩ := feedback_setup hH hHr d hm hβ hν hG hq hgap
  obtain ⟨hw1, -, hw3, -⟩ := resp_white hH hHr d hm hβ hν hG hq hgap
  have hsm : 0 < Real.sqrt d.m := Real.sqrt_pos.mpr hm
  refine ⟨fun a => ?_, fun x a => ?_, ?_, fun ξ => ?_⟩
  · -- (7.5)
    refine (hw3 a).trans ?_
    rw [mul_comm d.m]
    exact div_le_div_of_nonneg_right ((feedback_J d a).trans hJ0) (by positivity)
  · -- (7.6)
    obtain ⟨hBe, hHk, -⟩ := resp_drift hH hHr d hm hβ hν hG hq hgap (J := d.J 0) le_rfl
    have hca := hmass a
    have hJ00 : 0 ≤ d.J 0 :=
      (Finset.sum_nonneg fun b _ => mul_nonneg (hmass b).le (sq_nonneg _)).trans (feedback_J d a)
    set T : ℝ := ∑ b, ‖d.C a b‖ * ‖d.Hk a b‖ * ‖x b‖ with hT
    set Sx : ℝ := ∑ b, d.D a b * ‖x b‖ ^ 2 with hSx
    have hSx0 : 0 ≤ Sx := Finset.sum_nonneg fun b _ => mul_nonneg (hD a b) (sq_nonneg _)
    have hBa : ‖(d.B *ᵥ x) a‖ ≤ T / d.m := by
      rw [mulVec, dotProduct, hT, Finset.sum_div]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [hBe, norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
      apply le_of_eq
      ring
    have hCab : ∀ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a * d.mass b * d.D a b := fun b => by
      have := (hmass b).ne'
      have := hca.ne'
      have := hm.ne'
      rw [RespData.D]
      field_simp
    have hCS : T ^ 2 ≤ (Cq ^ 2 * d.J 0) * (d.m * d.mass a * Sx) := by
      have e : T = ∑ b, (Real.sqrt (d.mass b) * ‖d.Hk a b‖) *
          (‖d.C a b‖ * ‖x b‖ / Real.sqrt (d.mass b)) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        have : Real.sqrt (d.mass b) ≠ 0 := (Real.sqrt_pos.mpr (hmass b)).ne'
        field_simp
      rw [e]
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul ?_ (le_of_eq ?_)
        (Finset.sum_nonneg fun b _ => sq_nonneg _) (by positivity))
      · refine le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)) (hHk a)
        rw [mul_pow, Real.sq_sqrt (hmass b).le]
      · rw [hSx, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have := (hmass b).ne'
        rw [div_pow, mul_pow, hCab, Real.sq_sqrt (hmass b).le]
        field_simp
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun b _ => by positivity
    have hB2 : ‖(d.B *ᵥ x) a‖ ^ 2 ≤ T ^ 2 / d.m ^ 2 := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hBa 2
    rw [div_le_iff₀ hca]
    calc ‖(d.B *ᵥ x) a‖ ^ 2 ≤ T ^ 2 / d.m ^ 2 := hB2
      _ ≤ (Cq ^ 2 * d.J 0) * (d.m * d.mass a * Sx) / d.m ^ 2 :=
          div_le_div_of_nonneg_right hCS (by positivity)
      _ = Cq ^ 2 * d.J 0 / d.m * Sx * d.mass a := by
          field_simp
      _ ≤ C * d.J 0 / d.m * Sx * d.mass a := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hSx0) hca.le
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCq2 hJ00) hm.le
  · -- (7.7)
    by_cases hl : 1 / d.h ≤ (l : ℝ) ^ 2
    · obtain ⟨Ac, hAc⟩ := feedback_smooth d.C hmass
      have hI8 : d.I 8 ≤ C8 := feedback_I8 d hmass hJ0 hJ60 hV
      have hguard : RespGuard d q₀ KJ Ac KV C8 8 := ⟨hgap, hJ0, hAc, hI8, hV, hl⟩
      obtain ⟨-, t₁, t₂, h0, hsum, hv, hVc⟩ := hCs l H E KJ Ac d hH hHr hβ hm hKJ hν hG hguard
      refine ⟨t₁, t₂, h0, hsum.trans ?_, hv, hVc⟩
      exact div_le_div_of_nonneg_right (by linarith) hsm.le
    · have hh : 0 < d.h := div_pos hβ hm
      have hdist : ∀ a b : Site l, (torusDist a b : ℝ) ≤ l := fun a b => by
        have h1 : cyclicDist a.1 b.1 ≤ l := (min_le_left _ _).trans (ZMod.val_lt _).le
        have h2 : cyclicDist a.2 b.2 ≤ l := (min_le_left _ _).trans (ZMod.val_lt _).le
        exact_mod_cast max_le h1 h2
      have hlh : (l : ℝ) * Real.sqrt d.h ≤ 1 := by
        push Not at hl
        have e1 : ((l : ℝ) * Real.sqrt d.h) ^ 2 = (l : ℝ) ^ 2 * d.h := by
          rw [mul_pow, Real.sq_sqrt hh.le]
        have e2 : (l : ℝ) ^ 2 * d.h < 1 := by
          rw [one_div, inv_eq_one_div, lt_div_iff₀ hh] at hl
          linarith
        nlinarith [Real.sqrt_nonneg d.h, (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
      have hρ1 : ∀ a b, d.rho a b ≤ 1 := fun a b =>
        (mul_le_mul_of_nonneg_right (hdist a b) (Real.sqrt_nonneg _)).trans hlh
      have htot : ∑ b, d.mass b ≤ KV := by
        have := hV 0 1 le_rfl
        rw [one_pow, mul_one] at this
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)) this
        simp only [hρ1 0 b, ↓reduceIte]
      have hrowS := feedback_rowS d hq hmass hQn hQ hS
        (fun a => (feedback_J d a).trans hJ0) htot
      obtain ⟨-, -, hB⟩ := resp_drift hH hHr d hm hβ hν hG hq hgap (J := KJ) hJ0
      obtain ⟨t₁, t₂, h0, hsum, hv, hVc⟩ :=
        feedback_global d hm hmass hCsym hrow hrowS (by positivity) hB
      refine ⟨t₁, t₂, h0, ?_, hv, hVc⟩
      rw [hsum]
      have e : 2 * s₂ * (Cq * Real.sqrt (KJ / d.m)) + Cq * Real.sqrt (KJ / d.m) =
          C₂ / Real.sqrt d.m := by
        rw [Real.sqrt_div' _ hm.le, hC₂]
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_right hC₂C hsm.le
  · -- (7.8)
    set f : Site l → ℂ := fun a => star (probeZhat d ξ a) * probeZ d ξ a / (d.mass a : ℂ)
      with hf
    have hc : ∀ a, (d.mass a : ℂ) ≠ 0 := fun a => Complex.ofReal_ne_zero.mpr (hmass a).ne'
    have e1 : ∀ j, ∑ a, star (probeZhat d ξ a) * d.ξ j a * probeZ d ξ a =
        ∑ a, (d.mass a : ℂ) * f a * d.ξ j a := fun j =>
      Finset.sum_congr rfl fun a _ => by
        rw [hf]
        field_simp [hc a]
    have e2 : ∑ a, d.mass a * ‖f a‖ ^ 2 =
        ∑ a, ‖probeZhat d ξ a‖ ^ 2 * ‖probeZ d ξ a‖ ^ 2 / d.mass a :=
      Finset.sum_congr rfl fun a _ => by
        have := (hmass a).ne'
        rw [hf, norm_div, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hmass a)]
        field_simp
    simp only [e1]
    refine (hw1 f).trans (le_of_eq ?_)
    rw [e2]
    field_simp

/-! ### Norms, Hölder and Minkowski for the weighted outputs -/

section Weighted

variable {l : ℕ} [NeZero l]

/-- The weighted `L⁴` norm `(∑_a f_a⁴/c_a)^{1/4}` of a real field. -/
def feedback_N4 (c f : Site l → ℝ) : ℝ := (∑ a, f a ^ 4 / c a) ^ (1 / 4 : ℝ)

private theorem wout_sum4_nonneg {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (f : Site l → ℝ) :
    0 ≤ ∑ a, f a ^ 4 / c a :=
  Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a).le

private theorem wout_N4_nonneg {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (f : Site l → ℝ) :
    0 ≤ feedback_N4 c f :=
  Real.rpow_nonneg (wout_sum4_nonneg hc f) _

private theorem wout_N4_pow {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (f : Site l → ℝ) :
    feedback_N4 c f ^ 4 = ∑ a, f a ^ 4 / c a := by
  rw [feedback_N4, show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.rpow_inv_natCast_pow (wout_sum4_nonneg hc f) (by norm_num)

private theorem wout_N4_le {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (f : Site l → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (h : ∑ a, f a ^ 4 / c a ≤ t ^ 4) : feedback_N4 c f ≤ t := by
  rw [← wout_N4_pow hc f] at h
  exact le_of_pow_le_pow_left₀ (by norm_num) ht h

/-- Monotonicity of `feedback_N4` in `|f|`. -/
private theorem wout_N4_mono {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {f g : Site l → ℝ}
    (h : ∀ a, |f a| ≤ g a) : feedback_N4 c f ≤ feedback_N4 c g := by
  refine wout_N4_le hc f (wout_N4_nonneg hc g) ?_
  rw [wout_N4_pow hc g]
  refine Finset.sum_le_sum fun a _ => div_le_div_of_nonneg_right ?_ (hc a).le
  rw [← Even.pow_abs (by decide : Even 4) (f a)]
  exact pow_le_pow_left₀ (abs_nonneg _) (h a) 4

/-- `feedback_N4 (r f) = r feedback_N4 f` for `r ≥ 0`. -/
private theorem wout_N4_smul {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (f : Site l → ℝ) {r : ℝ}
    (hr : 0 ≤ r) : feedback_N4 c (fun a => r * f a) = r * feedback_N4 c f := by
  have h : ∑ a, (r * f a) ^ 4 / c a = r ^ 4 * ∑ a, f a ^ 4 / c a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [feedback_N4, feedback_N4, h, Real.mul_rpow (by positivity) (wout_sum4_nonneg hc f),
    show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast hr (by norm_num)]

/-- `feedback_N4` through the unweighted `ℓ⁴` sum of `f c^{−1/4}`. -/
private theorem wout_N4_eq_Lp {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (f : Site l → ℝ) :
    feedback_N4 c f = (∑ a, |f a * (c a)⁻¹ ^ (1 / 4 : ℝ)| ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) := by
  rw [feedback_N4]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hk : ((c a)⁻¹ ^ (1 / 4 : ℝ)) ^ 4 = (c a)⁻¹ := by
    rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow (inv_nonneg.2 (hc a).le) (by norm_num)
  rw [Real.rpow_ofNat, abs_mul, abs_of_nonneg (Real.rpow_nonneg (inv_nonneg.2 (hc a).le) _),
    mul_pow, hk, Even.pow_abs (by decide : Even 4), div_eq_mul_inv]

/-- The triangle inequality for `feedback_N4`. -/
private theorem wout_N4_add {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (f g : Site l → ℝ) :
    feedback_N4 c (fun a => f a + g a) ≤ feedback_N4 c f + feedback_N4 c g := by
  rw [wout_N4_eq_Lp hc, wout_N4_eq_Lp hc f, wout_N4_eq_Lp hc g]
  have := Real.Lp_add_le Finset.univ (fun a => f a * (c a)⁻¹ ^ (1 / 4 : ℝ))
    (fun a => g a * (c a)⁻¹ ^ (1 / 4 : ℝ)) (p := 4) (by norm_num)
  refine le_of_eq_of_le ?_ this
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [add_mul]

/-- The triangle inequality for a finite sum. -/
private theorem wout_N4_sum {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {ι : Type*} (s : Finset ι)
    (f : ι → Site l → ℝ) : feedback_N4 c (fun a => ∑ i ∈ s, f i a) ≤ ∑ i ∈ s, feedback_N4 c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine wout_N4_le hc _ le_rfl ?_
    simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (wout_N4_add hc _ _).trans (add_le_add le_rfl ih)

/-- `wNorm 4` is `feedback_N4` of the modulus. -/
private theorem wout_wNorm4 (c : Site l → ℝ) (x : Site l → ℂ) :
    wNorm 4 c x = feedback_N4 c (fun a => ‖x a‖) := by
  rw [wNorm, feedback_N4]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (1 - 4 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_ofNat,
      div_eq_mul_inv, mul_comm]


/-- `wNorm p` as `(∑_a c_a F_a^p)^{1/p}` with the field `F = |x| c^{−1/2}`. -/
private theorem wout_wNorm_eq {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (p : ℝ) (x : Site l → ℂ) :
    wNorm p c x = (∑ a, c a * (‖x a‖ * c a ^ (-(1 / 2 : ℝ))) ^ p) ^ (1 / p) := by
  rw [wNorm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.mul_rpow (norm_nonneg _) (Real.rpow_nonneg (hc a).le _), ← Real.rpow_mul (hc a).le,
    show (1 - p / 2 : ℝ) = 1 + -(1 / 2) * p by ring, Real.rpow_add (hc a), Real.rpow_one]
  ring

omit [NeZero l] in
private theorem wout_F_nonneg {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (x : Site l → ℂ)
    (a : Site l) : 0 ≤ ‖x a‖ * c a ^ (-(1 / 2 : ℝ)) :=
  mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (hc a).le _)

/-- Hölder on a set of finite mass: for `0 < p ≤ q` and `x` supported in `S`,
`‖x‖_p ≤ c(S)^{1/p − 1/q} ‖x‖_q`. -/
private theorem wout_wNorm_supp {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {p q : ℝ} (hp : 0 < p)
    (hpq : p ≤ q) (S : Finset (Site l)) {x : Site l → ℂ} (hx : ∀ a ∉ S, x a = 0) :
    wNorm p c x ≤ (∑ a ∈ S, c a) ^ (1 / p - 1 / q) * wNorm q c x := by
  have hq : 0 < q := hp.trans_le hpq
  set F : Site l → ℝ := fun a => ‖x a‖ * c a ^ (-(1 / 2 : ℝ)) with hF
  have hF0 : ∀ a, 0 ≤ F a := fun a => wout_F_nonneg hc x a
  have hFS : ∀ a ∉ S, F a = 0 := fun a ha => by simp [hF, hx a ha]
  set w : Site l → ℝ := fun a => if a ∈ S then c a else 0 with hw
  have hw0 : ∀ a, 0 ≤ w a := fun a => by
    simp only [hw]
    split_ifs
    · exact (hc a).le
    · exact le_rfl
  have hsupp : ∀ r : ℝ, 0 < r → ∑ a, c a * F a ^ r = ∑ a, w a * F a ^ r := fun r hr =>
    Finset.sum_congr rfl fun a _ => by
      by_cases ha : a ∈ S
      · simp [hw, ha]
      · simp [hw, ha, hFS a ha, Real.zero_rpow hr.ne']
  have hwS : ∑ a, w a = ∑ a ∈ S, c a := by
    simp only [hw]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hH := Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ (p := q / p)
    ((one_le_div hp).2 hpq) w (fun a => F a ^ p) hw0 fun a => Real.rpow_nonneg (hF0 a) _
  have hpow : ∀ a, (F a ^ p) ^ (q / p) = F a ^ q := fun a => by
    rw [← Real.rpow_mul (hF0 a), mul_div_cancel₀ _ hp.ne']
  simp only [hpow] at hH
  rw [← hsupp p hp, ← hsupp q hq, hwS, inv_div] at hH
  rw [wout_wNorm_eq hc, wout_wNorm_eq hc]
  have hA0 : 0 ≤ ∑ a ∈ S, c a := Finset.sum_nonneg fun a _ => (hc a).le
  have hB0 : 0 ≤ ∑ a, c a * F a ^ q :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (Real.rpow_nonneg (hF0 a) _)
  have hP0 : 0 ≤ ∑ a, c a * F a ^ p :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (Real.rpow_nonneg (hF0 a) _)
  refine (Real.rpow_le_rpow hP0 hH (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hA0 _) (Real.rpow_nonneg hB0 _), ← Real.rpow_mul hA0,
    ← Real.rpow_mul hB0]
  congr 2
  · field_simp
  · field_simp

/-- `‖x‖_2` is the counting `ℓ²` norm. -/
private theorem wout_wNorm2 (c : Site l → ℝ) (x : Site l → ℂ) :
    wNorm 2 c x = Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  rw [wNorm, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (1 - 2 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero, one_mul, Real.rpow_ofNat]

/-- Hölder `‖φx‖_{4/3} ≤ ‖φ‖_{L²(c)} ‖x‖_4`. -/
private theorem wout_holder43 {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (φ x : Site l → ℂ) :
    wNorm (4 / 3) c (fun a => φ a * x a) ≤
      Real.sqrt (∑ a, c a * ‖φ a‖ ^ 2) * wNorm 4 c x := by
  set F : Site l → ℝ := fun a => ‖x a‖ * c a ^ (-(1 / 2 : ℝ)) with hF
  have hF0 : ∀ a, 0 ≤ F a := fun a => wout_F_nonneg hc x a
  set u : Site l → ℝ := fun a => c a * ‖φ a‖ ^ 2 with hu
  set v : Site l → ℝ := fun a => c a * F a ^ 4 with hv
  have hu0 : ∀ a, 0 ≤ u a := fun a => mul_nonneg (hc a).le (sq_nonneg _)
  have hv0 : ∀ a, 0 ≤ v a := fun a => mul_nonneg (hc a).le (by positivity)
  have hterm : ∀ a, c a * (‖φ a * x a‖ * c a ^ (-(1 / 2 : ℝ))) ^ (4 / 3 : ℝ) =
      u a ^ (2 / 3 : ℝ) * v a ^ (1 / 3 : ℝ) := fun a => by
    have hL : 0 ≤ c a * (‖φ a * x a‖ * c a ^ (-(1 / 2 : ℝ))) ^ (4 / 3 : ℝ) :=
      mul_nonneg (hc a).le (Real.rpow_nonneg (wout_F_nonneg hc (fun a => φ a * x a) a) _)
    have hR : 0 ≤ u a ^ (2 / 3 : ℝ) * v a ^ (1 / 3 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg (hu0 a) _) (Real.rpow_nonneg (hv0 a) _)
    refine (pow_left_inj₀ hL hR (by norm_num : (3 : ℕ) ≠ 0)).1 ?_
    have e1 : ((‖φ a * x a‖ * c a ^ (-(1 / 2 : ℝ))) ^ (4 / 3 : ℝ)) ^ 3 =
        (‖φ a‖ * F a) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (wout_F_nonneg hc (fun a => φ a * x a) a),
        norm_mul, mul_assoc]
      norm_num
      rfl
    have e2 : (u a ^ (2 / 3 : ℝ)) ^ 3 = u a ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hu0 a)]
      norm_num
    have e3 : (v a ^ (1 / 3 : ℝ)) ^ 3 = v a := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hv0 a)]
      norm_num
    rw [mul_pow, e1, mul_pow (u a ^ _), e2, e3]
    simp only [hu, hv]
    ring
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
    ((Real.holderConjugate_iff_eq_conjExponent (by norm_num : (1 : ℝ) < 3 / 2)).2
      (by norm_num : (3 : ℝ) = 3 / 2 / (3 / 2 - 1)))
    (f := fun a => u a ^ (2 / 3 : ℝ)) (g := fun a => v a ^ (1 / 3 : ℝ))
    (fun a _ => Real.rpow_nonneg (hu0 a) _) (fun a _ => Real.rpow_nonneg (hv0 a) _)
  have hp1 : ∀ a, (u a ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = u a := fun a => by
    rw [← Real.rpow_mul (hu0 a)]
    norm_num
  have hp2 : ∀ a, (v a ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = v a := fun a => by
    rw [← Real.rpow_mul (hv0 a)]
    norm_num
  simp only [hp1, hp2] at hH
  rw [wout_wNorm_eq hc, wout_wNorm_eq hc, Finset.sum_congr rfl fun a _ => hterm a,
    Real.sqrt_eq_rpow]
  have hU0 : 0 ≤ ∑ a, u a := Finset.sum_nonneg fun a _ => hu0 a
  have hV0 : 0 ≤ ∑ a, v a := Finset.sum_nonneg fun a _ => hv0 a
  have hS0 : 0 ≤ ∑ a, u a ^ (2 / 3 : ℝ) * v a ^ (1 / 3 : ℝ) := Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hu0 a) _) (Real.rpow_nonneg (hv0 a) _)
  have hv' : ∑ a, c a * (‖x a‖ * c a ^ (-(1 / 2 : ℝ))) ^ (4 : ℝ) = ∑ a, v a := by
    simp only [hv, hF, Real.rpow_ofNat]
  rw [hv']
  refine (Real.rpow_le_rpow hS0 hH (by norm_num)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hU0 _) (Real.rpow_nonneg hV0 _), ← Real.rpow_mul hU0,
    ← Real.rpow_mul hV0]
  norm_num

/-- Minkowski in `ℓ²` of the index: `‖(∑_j F_j²)^{1/2}‖₄² ≤ ∑_j ‖F_j‖₄²`. -/
private theorem wout_N4_sqrt_sum {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {ι : Type*} [Fintype ι]
    (F : ι → Site l → ℝ) :
    feedback_N4 c (fun y => Real.sqrt (∑ j, F j y ^ 2)) ^ 2 ≤ ∑ j, feedback_N4 c (F j) ^ 2 := by
  set G : ι → Site l → ℝ := fun j y => F j y ^ 2 / Real.sqrt (c y) with hG
  have hsq : ∀ f : Site l → ℝ, feedback_N4 c f ^ 2 = Real.sqrt (∑ a, f a ^ 4 / c a) := fun f => by
    rw [← wout_N4_pow hc f, show 4 = 2 * 2 by rfl, pow_mul,
      Real.sqrt_sq (pow_nonneg (wout_N4_nonneg hc f) 2)]
  have hnorm : ∀ g : Site l → ℝ,
      ‖(WithLp.toLp 2 g : EuclideanSpace ℝ (Site l))‖ = Real.sqrt (∑ a, g a ^ 2) := fun g => by
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hL : feedback_N4 c (fun y => Real.sqrt (∑ j, F j y ^ 2)) ^ 2 =
      ‖(WithLp.toLp 2 (∑ j, G j) : EuclideanSpace ℝ (Site l))‖ := by
    rw [hsq, hnorm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have h0 : 0 ≤ ∑ j, F j a ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    rw [Finset.sum_apply, hG, ← Finset.sum_div, div_pow, Real.sq_sqrt (hc a).le,
      show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt h0]
  rw [hL, WithLp.toLp_sum]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [hnorm, hsq]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hG, div_pow, Real.sq_sqrt (hc a).le, ← pow_mul]

/-- The Schur bound on cells: if `1 ≤ φ_i ψ_i`, `0 ≤ φ_i ≤ 1` and `∑_i φ_i ≤ Φ`, then
`‖∑_i F_i‖₄⁴ ≤ Φ³ ∑_i ‖ψ_i F_i‖₄⁴`. -/
private theorem wout_schur {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {ι : Type*} [Fintype ι]
    (φ ψ F : ι → Site l → ℝ) {Φ Y : ℝ} (hφ0 : ∀ i y, 0 ≤ φ i y) (hφ1 : ∀ i y, φ i y ≤ 1)
    (hΦ : ∀ y, ∑ i, φ i y ≤ Φ) (hF : ∀ i y, 0 ≤ F i y) (hψ : ∀ i y, 1 ≤ φ i y * ψ i y)
    (hψ0 : ∀ i y, 0 ≤ ψ i y) (hY : 0 ≤ Y)
    (hY4 : Φ ^ 3 * ∑ i, feedback_N4 c (fun y => ψ i y * F i y) ^ 4 ≤ Y ^ 4) :
    feedback_N4 c (fun y => ∑ i, F i y) ≤ Y := by
  have hΦ0 : 0 ≤ Φ :=
    (Finset.sum_nonneg fun i _ => hφ0 i (0, 0)).trans (hΦ (0, 0))
  have hpt : ∀ y, (∑ i, F i y) ^ 4 ≤ Φ ^ 3 * ∑ i, (ψ i y * F i y) ^ 4 := fun y => by
    set H : ι → ℝ := fun i => ψ i y * F i y with hH
    have hH0 : ∀ i, 0 ≤ H i := fun i => mul_nonneg (hψ0 i y) (hF i y)
    have h1 : ∑ i, F i y ≤ ∑ i, φ i y * H i := Finset.sum_le_sum fun i _ => by
      have := mul_le_mul_of_nonneg_right (hψ i y) (hF i y)
      rw [one_mul] at this
      simp only [hH]
      linarith
    have h2 : (∑ i, φ i y * H i) ^ 2 ≤ (∑ i, φ i y) * ∑ i, φ i y * H i ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => hφ0 i y)
        (fun i _ => mul_nonneg (hφ0 i y) (sq_nonneg _)) fun i _ => le_of_eq (by ring)
    have h3 : (∑ i, φ i y * H i ^ 2) ^ 2 ≤ (∑ i, φ i y) * ∑ i, φ i y * H i ^ 4 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => hφ0 i y)
        (fun i _ => mul_nonneg (hφ0 i y) (by positivity)) fun i _ => le_of_eq (by ring)
    have h4 : ∑ i, φ i y * H i ^ 4 ≤ ∑ i, H i ^ 4 := Finset.sum_le_sum fun i _ => by
      have := mul_le_mul_of_nonneg_right (hφ1 i y) (by positivity : 0 ≤ H i ^ 4)
      linarith
    have hs0 : 0 ≤ ∑ i, F i y := Finset.sum_nonneg fun i _ => hF i y
    have hφs0 : 0 ≤ ∑ i, φ i y := Finset.sum_nonneg fun i _ => hφ0 i y
    have hA0 : 0 ≤ ∑ i, φ i y * H i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hφ0 i y) (sq_nonneg _)
    calc (∑ i, F i y) ^ 4 ≤ (∑ i, φ i y * H i) ^ 4 := pow_le_pow_left₀ hs0 h1 4
      _ = ((∑ i, φ i y * H i) ^ 2) ^ 2 := by ring
      _ ≤ ((∑ i, φ i y) * ∑ i, φ i y * H i ^ 2) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) h2 2
      _ = (∑ i, φ i y) ^ 2 * (∑ i, φ i y * H i ^ 2) ^ 2 := by ring
      _ ≤ (∑ i, φ i y) ^ 2 * ((∑ i, φ i y) * ∑ i, φ i y * H i ^ 4) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = (∑ i, φ i y) ^ 3 * ∑ i, φ i y * H i ^ 4 := by ring
      _ ≤ Φ ^ 3 * ∑ i, H i ^ 4 :=
          mul_le_mul (pow_le_pow_left₀ hφs0 (hΦ y) 3) h4
            (Finset.sum_nonneg fun i _ => mul_nonneg (hφ0 i y) (by positivity))
            (pow_nonneg hΦ0 3)
  refine wout_N4_le hc _ hY ?_
  refine le_trans ?_ hY4
  simp only [wout_N4_pow hc]
  calc ∑ a, (∑ i, F i a) ^ 4 / c a ≤ ∑ a, Φ ^ 3 * ∑ i, (ψ i a * F i a) ^ 4 / c a :=
        Finset.sum_le_sum fun a _ => by
          rw [← Finset.sum_div, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right (hpt a) (hc a).le
    _ = Φ ^ 3 * ∑ i, ∑ a, (ψ i a * F i a) ^ 4 / c a := by
        rw [← Finset.mul_sum, Finset.sum_comm]

/-- `(∑ a_i b_i)⁴ ≤ (∑ a_i⁴)(∑ b_i²)(∑ b_i)²` for `a, b ≥ 0`. -/
private theorem wout_cs3 {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    (∑ i ∈ s, a i * b i) ^ 4 ≤ (∑ i ∈ s, a i ^ 4) * (∑ i ∈ s, b i ^ 2) * (∑ i ∈ s, b i) ^ 2 := by
  have h1 : (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2 * b i) * ∑ i ∈ s, b i :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => mul_nonneg (sq_nonneg _) (hb i))
      (fun i _ => hb i) fun i _ => le_of_eq (by ring)
  have h2 : (∑ i ∈ s, a i ^ 2 * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 4) * ∑ i ∈ s, b i ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => by positivity)
      (fun i _ => sq_nonneg _) fun i _ => le_of_eq (by ring)
  have hS : 0 ≤ ∑ i ∈ s, b i := Finset.sum_nonneg fun i _ => hb i
  calc (∑ i ∈ s, a i * b i) ^ 4 = ((∑ i ∈ s, a i * b i) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i ∈ s, a i ^ 2 * b i) * ∑ i ∈ s, b i) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (∑ i ∈ s, a i ^ 2 * b i) ^ 2 * (∑ i ∈ s, b i) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

/-- `(∑ e_i a_i b_i)⁴ ≤ (∑ e_i²)²(∑ a_i⁴)(∑ b_i⁴)` for `e, a, b ≥ 0`. -/
private theorem wout_cs4 {ι : Type*} (s : Finset ι) (e a b : ι → ℝ) :
    (∑ i ∈ s, e i * a i * b i) ^ 4 ≤
      (∑ i ∈ s, e i ^ 2) ^ 2 * (∑ i ∈ s, a i ^ 4) * ∑ i ∈ s, b i ^ 4 := by
  have h1 : (∑ i ∈ s, e i * a i * b i) ^ 2 ≤ (∑ i ∈ s, e i ^ 2) * ∑ i ∈ s, a i ^ 2 * b i ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => sq_nonneg _)
      (fun i _ => by positivity) fun i _ => le_of_eq (by ring)
  have h2 : (∑ i ∈ s, a i ^ 2 * b i ^ 2) ^ 2 ≤ (∑ i ∈ s, a i ^ 4) * ∑ i ∈ s, b i ^ 4 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => by positivity)
      (fun i _ => by positivity) fun i _ => le_of_eq (by ring)
  calc (∑ i ∈ s, e i * a i * b i) ^ 4 = ((∑ i ∈ s, e i * a i * b i) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i ∈ s, e i ^ 2) * ∑ i ∈ s, a i ^ 2 * b i ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (∑ i ∈ s, e i ^ 2) ^ 2 * (∑ i ∈ s, a i ^ 2 * b i ^ 2) ^ 2 := by ring
    _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

/-- A fourth root bounded crudely: `a⁴ ≤ K b⁴` gives `a ≤ max 1 K · b`. -/
private theorem wout_root4 {a b K : ℝ} (hb : 0 ≤ b) (h : a ^ 4 ≤ K * b ^ 4) :
    a ≤ max 1 K * b := by
  have hM : 1 ≤ max 1 K := le_max_left _ _
  have hK : K ≤ max 1 K ^ 4 :=
    (le_max_right 1 K).trans (le_self_pow₀ hM (by norm_num))
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (mul_nonneg (zero_le_one.trans hM) hb) ?_
  rw [mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right hK (by positivity))


/-! ### Distances, cells and packing -/

omit [NeZero l] in
/-- The cyclic distance is symmetric. -/
private theorem wout_cyclicDist_comm (x y : ZMod l) : cyclicDist x y = cyclicDist y x := by
  unfold cyclicDist
  exact min_comm _ _

/-- `ρ` is symmetric. -/
private theorem wout_rho_comm (d : RespData l) (x y : Site l) : d.rho x y = d.rho y x := by
  unfold RespData.rho torusDist
  rw [wout_cyclicDist_comm x.1, wout_cyclicDist_comm x.2]

/-- The triangle inequality for the cyclic distance. -/
private theorem wout_cyclicDist_triangle (x y z : ZMod l) :
    cyclicDist x z ≤ cyclicDist x y + cyclicDist y z := by
  obtain ⟨a, ha⟩ : ∃ a, x - y = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, y - z = b := ⟨_, rfl⟩
  have h1 : x - z = a + b := by rw [← ha, ← hb]; ring
  have h2 : z - x = -a + -b := by rw [← ha, ← hb]; ring
  have h3 : y - x = -a := by rw [← ha]; ring
  have h4 : z - y = -b := by rw [← hb]; ring
  simp only [cyclicDist, h1, h2, h3, h4, ha, hb]
  have mixed : ∀ u v : ZMod l, min (u + v).val (-u + -v).val ≤ u.val + (-v).val := by
    intro u v
    rcases le_total (-v).val u.val with h | h
    · have e : u + v = u - -v := by ring
      exact (min_le_left _ _).trans (by rw [e, ZMod.val_sub h]; omega)
    · have e : -u + -v = -v - u := by ring
      exact (min_le_right _ _).trans (by rw [e, ZMod.val_sub h]; omega)
  have m1 := mixed a b
  have m2 := mixed b a
  rw [add_comm b a, add_comm (-b) (-a)] at m2
  have p := ZMod.val_add_le a b
  have q := ZMod.val_add_le (-a) (-b)
  omega

/-- The triangle inequality for `ρ`. -/
private theorem wout_rho_triangle (d : RespData l) (x y z : Site l) :
    d.rho x z ≤ d.rho x y + d.rho y z := by
  have h : torusDist x z ≤ torusDist x y + torusDist y z :=
    max_le
      ((wout_cyclicDist_triangle x.1 y.1 z.1).trans
        (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((wout_cyclicDist_triangle x.2 y.2 z.2).trans
        (add_le_add (le_max_right _ _) (le_max_right _ _)))
  unfold RespData.rho
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Real.sqrt_nonneg _)

/-- `ρ_{xB} ≥ 0`. -/
private theorem wout_rhoSet_nonneg (d : RespData l) (B : Finset (Site l)) (x : Site l) :
    0 ≤ rhoSet d B x := by
  unfold rhoSet
  split_ifs with hB
  · exact Finset.le_inf' _ _ fun b _ => feedback_rho_nonneg d x b
  · exact le_rfl

/-- `ρ_{xB}` is attained in `B`. -/
private theorem wout_rhoSet_attained (d : RespData l) {B : Finset (Site l)} (hB : B.Nonempty)
    (x : Site l) : ∃ b ∈ B, rhoSet d B x = d.rho x b := by
  obtain ⟨b, hb, e⟩ := Finset.exists_mem_eq_inf' hB (d.rho x)
  exact ⟨b, hb, by rw [rhoSet, dite_eq_left hB, e]⟩

/-- `ρ_{xB} ≤ ρ_{xb}` for `b ∈ B`. -/
private theorem wout_rhoSet_le (d : RespData l) {B : Finset (Site l)} {b : Site l} (hb : b ∈ B)
    (x : Site l) : rhoSet d B x ≤ d.rho x b := by
  rw [rhoSet, dite_eq_left ⟨b, hb⟩]
  exact Finset.inf'_le _ hb

/-- `ρ_{yB} ≤ ρ_{yx} + ρ_{xB}`. -/
private theorem wout_rhoSet_lip (d : RespData l) {B : Finset (Site l)} (hB : B.Nonempty)
    (x y : Site l) : rhoSet d B y ≤ d.rho y x + rhoSet d B x := by
  obtain ⟨b, hb, e⟩ := wout_rhoSet_attained d hB x
  rw [e]
  exact (wout_rhoSet_le d hb y).trans (wout_rho_triangle d y x b)

/-- Two points of a cyclic arc of length `len` are at cyclic distance at most `len`. -/
private theorem wout_cyclicDist_arc {a s t : ZMod l} {len : ℕ} (hs : (s - a).val < len)
    (ht : (t - a).val < len) : cyclicDist s t ≤ len := by
  rcases le_total (t - a).val (s - a).val with h | h
  · have e : s - t = (s - a) - (t - a) := by ring
    exact (min_le_left _ _).trans (by rw [e, ZMod.val_sub h]; omega)
  · have e : t - s = (t - a) - (s - a) := by ring
    exact (min_le_right _ _).trans (by rw [e, ZMod.val_sub h]; omega)

/-- Every cell of a comparable grid is nonempty. -/
private theorem wout_cell_nonempty (G : Spatial.CellGrid l) {κm κp ℓ : ℝ}
    (hG : G.Comparable κm κp ℓ) (I : Fin G.k₁ × Fin G.k₂) : (cellSet G I).Nonempty := by
  obtain ⟨a₁, n₁, hn₁, -, hm₁, -, -⟩ := hG.1 I.1
  obtain ⟨a₂, n₂, hn₂, -, hm₂, -, -⟩ := hG.2 I.2
  exact ⟨(a₁, a₂), Finset.mem_filter.2 ⟨Finset.mem_univ _,
    Prod.ext ((hm₁ a₁).2 (by simpa using hn₁)) ((hm₂ a₂).2 (by simpa using hn₂))⟩⟩

/-- Two sites of one cell of a grid comparable to `ℓ = h^{−1/2}` are at scaled distance at most
`κ₊`. -/
private theorem wout_cell_diam (d : RespData l) (G : Spatial.CellGrid l) {κm κp : ℝ}
    (hh : 0 < d.h) (hG : G.Comparable κm κp (1 / Real.sqrt d.h)) {x y : Site l}
    (hxy : G.cell x = G.cell y) : d.rho x y ≤ κp := by
  obtain ⟨a₁, n₁, -, -, hm₁, -, hu₁⟩ := hG.1 (G.cx x.1)
  obtain ⟨a₂, n₂, -, -, hm₂, -, hu₂⟩ := hG.2 (G.cy x.2)
  have e1 : G.cx y.1 = G.cx x.1 := (congrArg Prod.fst hxy).symm
  have e2 : G.cy y.2 = G.cy x.2 := (congrArg Prod.snd hxy).symm
  have h1 := wout_cyclicDist_arc ((hm₁ x.1).1 rfl) ((hm₁ y.1).1 e1)
  have h2 := wout_cyclicDist_arc ((hm₂ x.2).1 rfl) ((hm₂ y.2).1 e2)
  have hs : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  have hd : (torusDist x y : ℝ) ≤ κp * (1 / Real.sqrt d.h) := by
    have : (torusDist x y : ℝ) ≤ max (n₁ : ℝ) n₂ := by
      unfold torusDist
      exact_mod_cast max_le_max h1 h2
    exact this.trans (max_le hu₁ hu₂)
  unfold RespData.rho
  calc (torusDist x y : ℝ) * Real.sqrt d.h ≤ κp * (1 / Real.sqrt d.h) * Real.sqrt d.h :=
        mul_le_mul_of_nonneg_right hd hs.le
    _ = κp := by field_simp

/-- The mass of a cell is at most `K_V max(1, κ₊)²`. -/
private theorem wout_cell_mass (d : RespData l) (G : Spatial.CellGrid l) {κm κp KV : ℝ}
    (hh : 0 < d.h) (hG : G.Comparable κm κp (1 / Real.sqrt d.h)) (hc : ∀ a, 0 < d.mass a)
    (hV : ∀ a, ∀ R : ℝ, 1 ≤ R → ∑ b, (if d.rho a b ≤ R then d.mass b else 0) ≤ KV * R ^ 2)
    (I : Fin G.k₁ × Fin G.k₂) : ∑ a ∈ cellSet G I, d.mass a ≤ KV * max 1 κp ^ 2 := by
  obtain ⟨a₀, ha₀⟩ := wout_cell_nonempty G hG I
  refine le_trans ?_ (hV a₀ _ (le_max_left _ _))
  rw [cellSet, Finset.sum_filter]
  refine Finset.sum_le_sum fun b _ => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso
    refine h2 ((wout_cell_diam d G hh hG ?_).trans (le_max_right _ _))
    rw [(Finset.mem_filter.1 ha₀).2, h1]
  · exact (hc b).le
  · exact le_rfl

/-- The value at a site of a cell bounds the infimum over the cell from above. -/
private theorem wout_iInf_term (d : RespData l) (G : Spatial.CellGrid l) (B : Finset (Site l))
    {α : ℝ} (hα : 0 < α) (n : ℕ) {I : Fin G.k₁ × Fin G.k₂} {x₀ : Site l} (hx₀ : G.cell x₀ = I) :
    1 / (1 + α * rhoSet d B x₀) ^ n ≤
      (⨅ x : {x // G.cell x = I}, (1 + α * rhoSet d B x)) ^ (-(n : ℝ)) := by
  rw [one_div]
  have : Nonempty {x // G.cell x = I} := ⟨⟨x₀, hx₀⟩⟩
  have hlow : 1 ≤ ⨅ x : {x // G.cell x = I}, (1 + α * rhoSet d B x) :=
    le_ciInf fun x => le_add_of_nonneg_right (mul_nonneg hα.le (wout_rhoSet_nonneg d B x))
  have hup : ⨅ x : {x // G.cell x = I}, (1 + α * rhoSet d B x) ≤ 1 + α * rhoSet d B x₀ :=
    ciInf_le (Finite.bddBelow_range _) (⟨x₀, hx₀⟩ : {x // G.cell x = I})
  have h := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hlow) hup
    (by linarith : -(n : ℝ) ≤ 0)
  rwa [Real.rpow_neg (zero_le_one.trans (hlow.trans hup)), Real.rpow_natCast] at h

/-- Packing (7.9) for any choice of sites `x_I` in the cells:
`∑_I (1 + αρ_{x_I B})^{−n} ≤ C α^{−4}` for `n ≥ 3`. -/
private theorem wout_pack (κm κp C₀ : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) (n : ℕ) (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l) (G : Spatial.CellGrid l)
      (B : Finset (Site l)) (α : ℝ) (xI : Fin G.k₁ × Fin G.k₂ → Site l), 0 < d.h →
      B.Nonempty → 0 < α → α ≤ 1 → G.Comparable κm κp (1 / Real.sqrt d.h) →
      (∀ a ∈ B, ∀ b ∈ B, d.rho a b ≤ C₀ * α ^ (-2 : ℤ)) → (∀ I, G.cell (xI I) = I) →
      ∑ I, 1 / (1 + α * rhoSet d B (xI I)) ^ n ≤ C * α ^ (-4 : ℤ) := by
  have hn2 : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  obtain ⟨C, hC, hP⟩ := probe_cellPacking κm κp C₀ n hκ hn2
  refine ⟨C, hC, fun l _ d G B α xI hh hB hα hα1 hG hdiam hxI => ?_⟩
  exact (Finset.sum_le_sum fun I _ => wout_iInf_term d G B hα n (hxI I)).trans
    (hP l d G B α hh hB hα hα1 hG hdiam)

/-- `∑_I (1 + ρ_{yI})^{−3} ≤ Φ` on a comparable grid. -/
private theorem wout_phi_sum (κm κp : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) :
    ∃ Φ : ℝ, 0 < Φ ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l) (G : Spatial.CellGrid l), 0 < d.h →
      G.Comparable κm κp (1 / Real.sqrt d.h) →
      ∀ y, ∑ I, 1 / (1 + rhoSet d (cellSet G I) y) ^ 3 ≤ Φ := by
  obtain ⟨C, hC, hP⟩ := wout_pack κm κp 0 hκ 3 le_rfl
  refine ⟨C, hC, fun l _ d G hh hG y => ?_⟩
  have hrep : ∀ I, ∃ x ∈ cellSet G I, rhoSet d (cellSet G I) y = d.rho y x := fun I =>
    wout_rhoSet_attained d (wout_cell_nonempty G hG I) y
  choose xI hxI hxIe using hrep
  have h := hP l d G {y} 1 xI hh (Finset.singleton_nonempty y) one_pos le_rfl hG
    (fun a ha b hb => by
      rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]
      simp [RespData.rho, torusDist, cyclicDist])
    (fun I => (Finset.mem_filter.1 (hxI I)).2)
  simp only [one_mul, _root_.one_zpow, mul_one] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun I _ => ?_) h
  rw [hxIe I, wout_rho_comm d y, rhoSet, dite_eq_left (Finset.singleton_nonempty y),
    Finset.inf'_singleton]


/-! ### The weight `U` -/

/-- `(a + b)ⁿ ≤ 2ⁿ(aⁿ + bⁿ)` for `a, b ≥ 0`. -/
private theorem wout_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (a + b) ^ n ≤ 2 ^ n * (a ^ n + b ^ n) := by
  have h1 : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have h2 : max a b ^ n ≤ a ^ n + b ^ n := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg ha n]
    · rw [max_eq_left h]; linarith [pow_nonneg hb n]
  calc (a + b) ^ n ≤ (2 * max a b) ^ n := pow_le_pow_left₀ (add_nonneg ha hb) h1 n
    _ = 2 ^ n * max a b ^ n := mul_pow _ _ _
    _ ≤ 2 ^ n * (a ^ n + b ^ n) := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- `(∑_{i ∈ s} a_i)⁴ ≤ |s|³ ∑ a_i⁴`. -/
private theorem wout_sum_pow4 {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ i ∈ s, a i ^ 4 := by
  have hcs : ∀ g : ι → ℝ, (∑ i ∈ s, g i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, g i ^ 2 := fun g => by
    have := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (r := g) (f := fun _ => (1 : ℝ))
      (g := fun i => g i ^ 2) (fun i _ => zero_le_one) (fun i _ => sq_nonneg _)
      fun i _ => le_of_eq (by ring)
    simpa using this
  have h1 := hcs a
  have h2 := hcs fun i => a i ^ 2
  have hc : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  calc (∑ i ∈ s, a i) ^ 4 = ((∑ i ∈ s, a i) ^ 2) ^ 2 := by ring
    _ ≤ ((s.card : ℝ) * ∑ i ∈ s, a i ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (s.card : ℝ) ^ 2 * (∑ i ∈ s, a i ^ 2) ^ 2 := by ring
    _ ≤ (s.card : ℝ) ^ 2 * ((s.card : ℝ) * ∑ i ∈ s, (a i ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = (s.card : ℝ) ^ 3 * ∑ i ∈ s, a i ^ 4 := by
        simp only [← pow_mul]
        ring

/-- The weight `w(t) = t³⁰ + ∑_{m ∈ 𝓜} (d_m t)^m` of §7.1.3, so that `U = 1 + w(W)`. -/
def feedback_w (sc : Schedule) (s t : ℝ) : ℝ :=
  t ^ 30 + ∑ m ∈ sc.orders, (sc.dw m s * t) ^ m

/-- `U = 1 + w(αρ_{·B})`. -/
private theorem wout_Uw_eq (sc : Schedule) (d : RespData l) (s f : ℝ) (B : Finset (Site l))
    (x : Site l) : Uw sc d s f B x = 1 + feedback_w sc s (Real.exp ((s - f) / 4) * rhoSet d B x) := by
  simp only [Uw, feedback_w, mul_assoc]
  ring

/-- The facts on a valid schedule used below. -/
private theorem wout_sched {sc : Schedule} {δ Amin : ℝ} (hv : sc.Valid δ Amin) :
    (∀ m ∈ sc.orders, m = sc.k ∨ m = 4 * sc.k) ∧ sc.orders.card ≤ 2 ∧ sc.k ∈ sc.orders ∧
      (∀ m ∈ sc.orders, ∀ s, 0 < sc.dw m s ∧ sc.dw m s ≤ max 1 δ) ∧ 600 ≤ sc.k ∧ 0 < δ ∧
      (∀ s, sc.dw sc.k s = δ) ∧ (∀ s, 1 ≤ sc.A s) ∧ 0 < sc.lamOp ∧ sc.lamOp ≤ 1 := by
  obtain ⟨hk, hord, hδ, hdk, hdm, -, -, -, -, hA1, hAmin, hl0, hl1⟩ := hv
  have hmem : ∀ m ∈ sc.orders, m = sc.k ∨ m = 4 * sc.k := fun m hm => by
    rcases hord with h | h <;> rw [h] at hm <;> simp at hm <;> omega
  refine ⟨hmem, ?_, ?_, fun m hm s => ?_, hk, hδ, hdk, fun s => hA1.trans (hAmin s), hl0, hl1⟩
  · rcases hord with h | h <;> rw [h]
    · simp
    · exact (Finset.card_insert_le _ _).trans (by simp)
  · rcases hord with h | h <;> rw [h] <;> simp
  · by_cases hmk : m = sc.k
    · subst hmk
      rw [hdk s]
      exact ⟨hδ, le_max_right _ _⟩
    · obtain ⟨h1, h2⟩ := hdm m hm hmk s
      exact ⟨h1, h2.trans (le_max_left _ _)⟩

section WeightW

variable (sc : Schedule) (s : ℝ) {K : ℕ}

private theorem wout_w_nonneg (hd : ∀ m ∈ sc.orders, 0 ≤ sc.dw m s) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ feedback_w sc s t :=
  add_nonneg (pow_nonneg ht _)
    (Finset.sum_nonneg fun m hm => pow_nonneg (mul_nonneg (hd m hm) ht) _)

private theorem wout_w_mono (hd : ∀ m ∈ sc.orders, 0 ≤ sc.dw m s) {t t' : ℝ} (ht : 0 ≤ t)
    (htt : t ≤ t') : feedback_w sc s t ≤ feedback_w sc s t' :=
  add_le_add (pow_le_pow_left₀ ht htt _) (Finset.sum_le_sum fun m hm =>
    pow_le_pow_left₀ (mul_nonneg (hd m hm) ht) (mul_le_mul_of_nonneg_left htt (hd m hm)) _)

/-- `w(αt) ≤ α³⁰ w(t)` for `0 ≤ α ≤ 1`. -/
private theorem wout_w_scale (hd : ∀ m ∈ sc.orders, 0 ≤ sc.dw m s)
    (h30 : ∀ m ∈ sc.orders, 30 ≤ m) {α t : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (ht : 0 ≤ t) :
    feedback_w sc s (α * t) ≤ α ^ 30 * feedback_w sc s t := by
  unfold feedback_w
  rw [mul_add, Finset.mul_sum, mul_pow]
  refine add_le_add le_rfl (Finset.sum_le_sum fun m hm => ?_)
  rw [mul_left_comm, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hα hα1 (h30 m hm))
    (pow_nonneg (mul_nonneg (hd m hm) ht) _)

/-- `w(t + t') ≤ 2^K (w(t) + w(t'))` when every order is at most `K`. -/
private theorem wout_w_add (hd : ∀ m ∈ sc.orders, 0 ≤ sc.dw m s) (hK : ∀ m ∈ sc.orders, m ≤ K)
    (h30 : 30 ≤ K) {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    feedback_w sc s (t + t') ≤ 2 ^ K * (feedback_w sc s t + feedback_w sc s t') := by
  have h2 : ∀ n, n ≤ K → (2 : ℝ) ^ n ≤ 2 ^ K := fun n hn => pow_le_pow_right₀ (by norm_num) hn
  have e : feedback_w sc s t + feedback_w sc s t' = (t ^ 30 + t' ^ 30) +
      ∑ m ∈ sc.orders, ((sc.dw m s * t) ^ m + (sc.dw m s * t') ^ m) := by
    unfold feedback_w
    rw [Finset.sum_add_distrib]
    ring
  rw [e, mul_add, Finset.mul_sum]
  unfold feedback_w
  refine add_le_add ((wout_add_pow ht ht' 30).trans
    (mul_le_mul_of_nonneg_right (h2 30 h30) (by positivity))) (Finset.sum_le_sum fun m hm => ?_)
  rw [mul_add]
  have hdm := hd m hm
  exact (wout_add_pow (mul_nonneg hdm ht) (mul_nonneg hdm ht') m).trans
    (mul_le_mul_of_nonneg_right (h2 m (hK m hm))
      (add_nonneg (pow_nonneg (mul_nonneg hdm ht) _) (pow_nonneg (mul_nonneg hdm ht') _)))

/-- `w(t) ≤ 3(D max(1, t))^K` when `d_m ≤ D`, `1 ≤ D`, every order is at most `K` and there
are at most two orders. -/
private theorem wout_w_le (hd : ∀ m ∈ sc.orders, 0 ≤ sc.dw m s) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : ∀ m ∈ sc.orders, sc.dw m s ≤ D) (hK : ∀ m ∈ sc.orders, m ≤ K) (h30 : 30 ≤ K)
    (hcard : sc.orders.card ≤ 2) {t : ℝ} (ht : 0 ≤ t) :
    feedback_w sc s t ≤ 3 * (D * max 1 t) ^ K := by
  have hT1 : 1 ≤ D * max 1 t := one_le_mul_of_one_le_of_one_le hD1 (le_max_left _ _)
  have hpow : ∀ n, n ≤ K → (D * max 1 t) ^ n ≤ (D * max 1 t) ^ K := fun n hn =>
    pow_le_pow_right₀ hT1 hn
  have h1 : t ^ 30 ≤ (D * max 1 t) ^ K := by
    refine le_trans ?_ (hpow 30 h30)
    refine pow_le_pow_left₀ ht ?_ 30
    calc t ≤ max 1 t := le_max_right _ _
      _ = 1 * max 1 t := (one_mul _).symm
      _ ≤ D * max 1 t := mul_le_mul_of_nonneg_right hD1 (zero_le_one.trans (le_max_left _ _))
  have h2 : ∀ m ∈ sc.orders, (sc.dw m s * t) ^ m ≤ (D * max 1 t) ^ K := fun m hm => by
    refine le_trans (pow_le_pow_left₀ (mul_nonneg (hd m hm) ht)
      (mul_le_mul (hD m hm) (le_max_right _ _) ht (zero_le_one.trans hD1)) m) (hpow m (hK m hm))
  have h3 : ∑ m ∈ sc.orders, (sc.dw m s * t) ^ m ≤ 2 * (D * max 1 t) ^ K := by
    refine (Finset.sum_le_card_nsmul _ _ _ h2).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  unfold feedback_w
  linarith

/-- `w(ρ) ≤ 1 + δ^{−k}(δρ)^k + ∑_{m ∈ 𝓜}(d_mρ)^m` for `k ≥ 30`. -/
private theorem wout_w_interp {k : ℕ} (hk : 30 ≤ k) {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 ≤ ρ) :
    feedback_w sc s ρ ≤ 1 + (δ ^ k)⁻¹ * (δ * ρ) ^ k + ∑ m ∈ sc.orders, (sc.dw m s * ρ) ^ m := by
  have h : ρ ^ 30 ≤ 1 + ρ ^ k := by
    rcases le_total ρ 1 with h | h
    · linarith [pow_le_one₀ hρ h (n := 30), pow_nonneg hρ k]
    · linarith [pow_le_pow_right₀ h hk]
  have e : (δ ^ k)⁻¹ * (δ * ρ) ^ k = ρ ^ k := by
    rw [mul_pow, ← mul_assoc, inv_mul_cancel₀ (pow_pos hδ k).ne', one_mul]
  unfold feedback_w
  rw [e]
  linarith

/-- `w(t)⁴ ≤ 128(t¹²⁰ + ∑_{m ∈ 𝓜}(d_m t)^{4m})` with at most two orders. -/
private theorem wout_w_pow4 (hd : ∀ m ∈ sc.orders, 0 ≤ sc.dw m s) (hcard : sc.orders.card ≤ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    feedback_w sc s t ^ 4 ≤ 128 * (t ^ 120 + ∑ m ∈ sc.orders, (sc.dw m s * t) ^ (4 * m)) := by
  have hS0 : 0 ≤ ∑ m ∈ sc.orders, (sc.dw m s * t) ^ m :=
    Finset.sum_nonneg fun m hm => pow_nonneg (mul_nonneg (hd m hm) ht) _
  have h1 := wout_add_pow (pow_nonneg ht 30) hS0 4
  have h2 := wout_sum_pow4 sc.orders fun m => (sc.dw m s * t) ^ m
  have hc : (sc.orders.card : ℝ) ^ 3 ≤ 8 := by
    have : (sc.orders.card : ℝ) ≤ 2 := by exact_mod_cast hcard
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) this 3]
  have h3 : ∑ m ∈ sc.orders, ((sc.dw m s * t) ^ m) ^ 4 =
      ∑ m ∈ sc.orders, (sc.dw m s * t) ^ (4 * m) :=
    Finset.sum_congr rfl fun m _ => by rw [← pow_mul, mul_comm m 4]
  have hS4 : 0 ≤ ∑ m ∈ sc.orders, (sc.dw m s * t) ^ (4 * m) :=
    Finset.sum_nonneg fun m hm => pow_nonneg (mul_nonneg (hd m hm) ht) _
  rw [h3] at h2
  unfold feedback_w
  have e : (t ^ 30) ^ 4 = t ^ 120 := by rw [← pow_mul]
  rw [e] at h1
  have h4 : (∑ m ∈ sc.orders, (sc.dw m s * t) ^ m) ^ 4 ≤
      8 * ∑ m ∈ sc.orders, (sc.dw m s * t) ^ (4 * m) :=
    h2.trans (mul_le_mul_of_nonneg_right hc hS4)
  norm_num at h1
  have h5 : 0 ≤ t ^ 120 := pow_nonneg ht _
  linarith

end WeightW


/-- `U_y ≤ 2^K (U_x + w(αρ_{yx}))`, `α = e^{(s−f)/4}`. -/
private theorem wout_U_two (sc : Schedule) (d : RespData l) (s f : ℝ) {B : Finset (Site l)}
    (hB : B.Nonempty) {K : ℕ} (hd : ∀ m ∈ sc.orders, 0 ≤ sc.dw m s)
    (hK : ∀ m ∈ sc.orders, m ≤ K) (h30 : 30 ≤ K) (x y : Site l) :
    Uw sc d s f B y ≤
      2 ^ K * (Uw sc d s f B x + feedback_w sc s (Real.exp ((s - f) / 4) * d.rho y x)) := by
  set α := Real.exp ((s - f) / 4) with hα
  have hα0 : 0 < α := Real.exp_pos _
  have hW : α * rhoSet d B y ≤ α * d.rho y x + α * rhoSet d B x := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (wout_rhoSet_lip d hB x y) hα0.le
  have h0 : 0 ≤ α * rhoSet d B y := mul_nonneg hα0.le (wout_rhoSet_nonneg d B y)
  have h1 : 0 ≤ α * d.rho y x := mul_nonneg hα0.le (feedback_rho_nonneg d y x)
  have h2 : 0 ≤ α * rhoSet d B x := mul_nonneg hα0.le (wout_rhoSet_nonneg d B x)
  have hm := wout_w_mono sc s hd h0 hW
  have ha := wout_w_add sc s hd hK h30 h1 h2
  have hw1 := wout_w_nonneg sc s hd h1
  have hw2 := wout_w_nonneg sc s hd h2
  have hK1 : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  rw [wout_Uw_eq, wout_Uw_eq]
  nlinarith

/-- The split of `U` at an input cell `S` of diameter at most `κ` with a site `x₀ ∈ S`:
`U_y ≤ 2^{2K}(1 + 3(D max(1, κ))^K)(U_{x₀} + α³⁰ w(ρ_{yS}))`. -/
private theorem wout_U_cell (sc : Schedule) (d : RespData l) {s f : ℝ} (hsf : s ≤ f)
    {B : Finset (Site l)} (hB : B.Nonempty) {K : ℕ} (hd : ∀ m ∈ sc.orders, 0 ≤ sc.dw m s)
    (h30m : ∀ m ∈ sc.orders, 30 ≤ m) (hK : ∀ m ∈ sc.orders, m ≤ K) (h30 : 30 ≤ K) {D : ℝ}
    (hD1 : 1 ≤ D) (hD : ∀ m ∈ sc.orders, sc.dw m s ≤ D) (hcard : sc.orders.card ≤ 2)
    {S : Finset (Site l)} (hS : S.Nonempty) {κ : ℝ} (hκ : 0 ≤ κ)
    (hdS : ∀ a ∈ S, ∀ b ∈ S, d.rho a b ≤ κ) {x₀ : Site l} (hx₀ : x₀ ∈ S) (y : Site l) :
    Uw sc d s f B y ≤ 2 ^ (2 * K) * (1 + 3 * (D * max 1 κ) ^ K) *
      (Uw sc d s f B x₀ + Real.exp ((s - f) / 4) ^ 30 * feedback_w sc s (rhoSet d S y)) := by
  set α := Real.exp ((s - f) / 4) with hα
  have hα0 : 0 < α := Real.exp_pos _
  have hα1 : α ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  obtain ⟨x', hx', e⟩ := wout_rhoSet_attained d hS y
  have hρ : d.rho y x₀ ≤ rhoSet d S y + κ := by
    rw [e]
    exact (wout_rho_triangle d y x' x₀).trans (add_le_add le_rfl (hdS x' hx' x₀ hx₀))
  have hr0 := wout_rhoSet_nonneg d S y
  have hU := wout_U_two sc d s f hB hd hK h30 x₀ y
  have hm : feedback_w sc s (α * d.rho y x₀) ≤ feedback_w sc s (α * rhoSet d S y + α * κ) := by
    refine wout_w_mono sc s hd (mul_nonneg hα0.le (feedback_rho_nonneg d y x₀)) ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hρ hα0.le
  have ha := wout_w_add sc s hd hK h30 (mul_nonneg hα0.le hr0) (mul_nonneg hα0.le hκ)
  have hs1 := wout_w_scale sc s hd h30m hα0.le hα1 hr0
  have hs2 := wout_w_scale sc s hd h30m hα0.le hα1 hκ
  have hκw := wout_w_le sc s hd hD1 hD hK h30 hcard hκ
  have hα30 : α ^ 30 ≤ 1 := pow_le_one₀ hα0.le hα1
  have hwκ0 := wout_w_nonneg sc s hd hκ
  have hwS0 := wout_w_nonneg sc s hd hr0
  have hU1 : 1 ≤ Uw sc d s f B x₀ := by
    rw [wout_Uw_eq]
    linarith [wout_w_nonneg sc s hd (mul_nonneg hα0.le (wout_rhoSet_nonneg d B x₀))]
  set W := 3 * (D * max 1 κ) ^ K with hWdef
  have hW0 : 0 ≤ W := by positivity
  have hK1 : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  have h2K : (2 : ℝ) ^ (2 * K) = 2 ^ K * 2 ^ K := by rw [two_mul, pow_add]
  have hstep :
      feedback_w sc s (α * d.rho y x₀) ≤ 2 ^ K * (α ^ 30 * feedback_w sc s (rhoSet d S y) + W) := by
    refine hm.trans (ha.trans (mul_le_mul_of_nonneg_left (add_le_add hs1 ?_) (by positivity)))
    exact hs2.trans ((mul_le_of_le_one_left hwκ0 hα30).trans hκw)
  have hαw : 0 ≤ α ^ 30 * feedback_w sc s (rhoSet d S y) := mul_nonneg (by positivity) hwS0
  rw [h2K]
  calc Uw sc d s f B y ≤ 2 ^ K * (Uw sc d s f B x₀ +
        2 ^ K * (α ^ 30 * feedback_w sc s (rhoSet d S y) + W)) :=
        hU.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hstep) (by positivity))
    _ ≤ 2 ^ K * 2 ^ K * (1 + W) * (Uw sc d s f B x₀ + α ^ 30 * feedback_w sc s (rhoSet d S y)) := by
        have h5 : W ≤ W * Uw sc d s f B x₀ := le_mul_of_one_le_right hW0 hU1
        have h6 : 0 ≤ (2 : ℝ) ^ K := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hK1 (by positivity : (0 : ℝ) ≤ Uw sc d s f B x₀),
          mul_nonneg h6 hαw, mul_nonneg h6 (mul_nonneg hW0 hαw),
          mul_nonneg (mul_nonneg h6 h6) (mul_nonneg hW0 hαw),
          mul_le_mul_of_nonneg_left hK1 (mul_nonneg hW0 (zero_le_one.trans hU1))]

omit [NeZero l] in
/-- `restrictTo S x` vanishes off `S`. -/
private theorem wout_restrict_off (S : Finset (Site l)) (x : Site l → ℂ) :
    ∀ a ∉ S, restrictTo S x a = 0 := fun a ha => by simp [restrictTo, ha]

/-- `∑_a |(P_S x)_a|² = ∑_{a ∈ S} |x_a|²`. -/
private theorem wout_restrict_sq (S : Finset (Site l)) (x : Site l → ℂ) :
    ∑ a, ‖restrictTo S x a‖ ^ 2 = ∑ a ∈ S, ‖x a‖ ^ 2 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  have h1 : Finset.univ.filter (· ∈ S) = S := by ext a; simp
  rw [h1, Finset.sum_eq_zero (s := Finset.univ.filter (· ∉ S)) fun a ha => by
    simp [restrictTo, (Finset.mem_filter.1 ha).2], add_zero]
  exact Finset.sum_congr rfl fun a ha => by simp [restrictTo, ha]

/-- `X^e ≤ C` for `0 ≤ X ≤ C`, `1 ≤ C` and `0 ≤ e ≤ 1`. -/
private theorem wout_rpow_le {X C e : ℝ} (hX : 0 ≤ X) (hXC : X ≤ C) (hC : 1 ≤ C) (he : 0 ≤ e)
    (he1 : e ≤ 1) : X ^ e ≤ C := by
  rcases le_total X 1 with h | h
  · exact (Real.rpow_le_one hX h he).trans hC
  · exact (Real.rpow_le_rpow_of_exponent_le h he1).trans (by rw [Real.rpow_one]; exact hXC)

/-- `‖P_S x‖_{4/3} ≤ C_c ‖P_S x‖₂` on a set of mass at most `C_c ≥ 1`. -/
private theorem wout_cell43 {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (S : Finset (Site l)) {Cc : ℝ}
    (hCc : 1 ≤ Cc) (hS : ∑ a ∈ S, c a ≤ Cc) (x : Site l → ℂ) :
    wNorm (4 / 3) c (restrictTo S x) ≤ Cc * Real.sqrt (∑ a ∈ S, ‖x a‖ ^ 2) := by
  have h := wout_wNorm_supp hc (p := 4 / 3) (q := 2) (by norm_num) (by norm_num) S
    (wout_restrict_off S x)
  rw [wout_wNorm2, wout_restrict_sq] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  exact wout_rpow_le (Finset.sum_nonneg fun a _ => (hc a).le) hS hCc (by norm_num) (by norm_num)

/-- `Λ_s(P_S x) ≤ (C_c + 1)‖P_S x‖_{4/3}` on a set of mass at most `C_c ≥ 1`, `A(s) ≥ 1`. -/
private theorem wout_Lam_le (sc : Schedule) (s : ℝ) {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    (S : Finset (Site l)) {Cc : ℝ} (hCc : 1 ≤ Cc) (hS : ∑ a ∈ S, c a ≤ Cc) (hA : 1 ≤ sc.A s)
    (x : Site l → ℂ) :
    sc.Lam c s (restrictTo S x) ≤ (Cc + 1) * wNorm (4 / 3) c (restrictTo S x) := by
  have hb0 : 0 < bStar := by unfold bStar dExp; norm_num
  have hb1 : bStar ≤ 4 / 3 := by unfold bStar dExp; norm_num
  have h := wout_wNorm_supp hc hb0 hb1 S (wout_restrict_off S x)
  have he : 1 / bStar - 1 / (4 / 3) = 1 / 80 := by unfold bStar dExp; norm_num
  rw [he] at h
  have hW0 : 0 ≤ wNorm (4 / 3) c (restrictTo S x) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)) _
  have h1 : (∑ a ∈ S, c a) ^ (1 / 80 : ℝ) ≤ Cc :=
    wout_rpow_le (Finset.sum_nonneg fun a _ => (hc a).le) hS hCc (by norm_num) (by norm_num)
  have h2 : sc.A s ^ (-dExp) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hA (by unfold dExp; norm_num)
  unfold Schedule.Lam
  nlinarith [mul_le_mul_of_nonneg_right h1 hW0, mul_le_mul_of_nonneg_right h2 hW0]


/-! ### The weighted operator bound (7.10) [eq-A8-8-279] in `ℓ²`-valued form -/

/-- Minkowski in `ℓ²` of the index `j`. -/
private theorem wout_sqrt_sum_le {ι κ : Type*} [Fintype ι] (s : Finset κ) (a : ι → κ → ℝ) :
    Real.sqrt (∑ j, (∑ i ∈ s, a j i) ^ 2) ≤ ∑ i ∈ s, Real.sqrt (∑ j, a j i ^ 2) := by
  have hnorm : ∀ g : ι → ℝ,
      ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖ = Real.sqrt (∑ j, g j ^ 2) := fun g => by
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have e : (fun j => ∑ i ∈ s, a j i) = ∑ i ∈ s, fun j => a j i := by
    funext j
    rw [Finset.sum_apply]
  calc Real.sqrt (∑ j, (∑ i ∈ s, a j i) ^ 2)
      = ‖(WithLp.toLp 2 (fun j => ∑ i ∈ s, a j i) : EuclideanSpace ℝ ι)‖ := (hnorm _).symm
    _ = ‖∑ i ∈ s, (WithLp.toLp 2 (fun j => a j i) : EuclideanSpace ℝ ι)‖ := by
        rw [e, WithLp.toLp_sum]
    _ ≤ ∑ i ∈ s, ‖(WithLp.toLp 2 (fun j => a j i) : EuclideanSpace ℝ ι)‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, Real.sqrt (∑ j, a j i ^ 2) := Finset.sum_congr rfl fun i _ => hnorm _

/-- The output of `M` is the sum of the outputs of the cells. -/
private theorem wout_mulVec_cells (G : Spatial.CellGrid l) (M : Matrix (Site l) (Site l) ℂ)
    (x : Site l → ℂ) (y : Site l) :
    (M *ᵥ x) y = ∑ I, (M *ᵥ restrictTo (cellSet G I) x) y := by
  have hx : x = ∑ I, restrictTo (cellSet G I) x := by
    funext a
    rw [Finset.sum_apply]
    simp only [restrictTo, cellSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.sum_ite_eq]
    simp
  conv_lhs => rw [hx]
  rw [Matrix.mulVec_sum, Finset.sum_apply]

/-- `χ √(∑_j n_j²) = √(∑_j (χ n_j)²)` for `χ ≥ 0`. -/
private theorem wout_mul_sqrt {ι : Type*} [Fintype ι] {χ : ℝ} (hχ : 0 ≤ χ) (n : ι → ℝ) :
    χ * Real.sqrt (∑ j, n j ^ 2) = Real.sqrt (∑ j, (χ * n j) ^ 2) := by
  have e : ∑ j, (χ * n j) ^ 2 = χ ^ 2 * ∑ j, n j ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hχ]

/-- The weighted operator bound (7.10) in `ℓ²`-valued form for a matrix `M` with cell bounds:
the output weight splits as `U_y ≤ K_U U_I + K' ω_I(y)`; `ω_I` and `ψ_I` are cell weights with
`2 → 4` bounds `K_ω`, `K_ψ`; `φ_I ψ_I ≥ 1` with `∑_I φ_I ≤ Φ` gives the Schur bound of the
first part. -/
private theorem wout_engine {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (G : Spatial.CellGrid l)
    (M : Matrix (Site l) (Site l) ℂ) {ι : Type*} [Fintype ι] (x : ι → Site l → ℂ)
    (U : Site l → ℝ) (UI : Fin G.k₁ × Fin G.k₂ → ℝ) (ω φ ψ : Fin G.k₁ × Fin G.k₂ → Site l → ℝ)
    {KU K' Kω Kψ Φ Y : ℝ} (hU : ∀ y, 0 ≤ U y) (hUI : ∀ I, 0 ≤ UI I) (hω : ∀ I y, 0 ≤ ω I y)
    (hφ0 : ∀ I y, 0 ≤ φ I y) (hφ1 : ∀ I y, φ I y ≤ 1) (hΦ : ∀ y, ∑ I, φ I y ≤ Φ)
    (hψ : ∀ I y, 1 ≤ φ I y * ψ I y) (hψ0 : ∀ I y, 0 ≤ ψ I y) (hKU : 0 ≤ KU) (hK' : 0 ≤ K')
    (hKω : 0 ≤ Kω) (hKψ : 0 ≤ Kψ) (hsplit : ∀ I y, U y ≤ KU * UI I + K' * ω I y)
    (hMω : ∀ I (v : Site l → ℂ),
      feedback_N4 c (fun y => ω I y * ‖(M *ᵥ restrictTo (cellSet G I) v) y‖) ≤
        Kω * Real.sqrt (∑ a ∈ cellSet G I, ‖v a‖ ^ 2))
    (hMψ : ∀ I (v : Site l → ℂ),
      feedback_N4 c (fun y => ψ I y * ‖(M *ᵥ restrictTo (cellSet G I) v) y‖) ≤
        Kψ * Real.sqrt (∑ a ∈ cellSet G I, ‖v a‖ ^ 2))
    (hY : 0 ≤ Y)
    (hY4 : Φ ^ 3 * ∑ I, (Kψ * UI I * Real.sqrt (∑ a ∈ cellSet G I, ∑ j, ‖x j a‖ ^ 2)) ^ 4 ≤
      Y ^ 4) :
    feedback_N4 c (fun y => Real.sqrt (∑ j, (U y * ‖(M *ᵥ x j) y‖) ^ 2)) ≤
      KU * Y + K' * Kω * ∑ I, Real.sqrt (∑ a ∈ cellSet G I, ∑ j, ‖x j a‖ ^ 2) := by
  set τ : Fin G.k₁ × Fin G.k₂ → Site l → ℝ := fun I y =>
    Real.sqrt (∑ j, ‖(M *ᵥ restrictTo (cellSet G I) (x j)) y‖ ^ 2) with hτ
  set sI : Fin G.k₁ × Fin G.k₂ → ℝ := fun I =>
    Real.sqrt (∑ a ∈ cellSet G I, ∑ j, ‖x j a‖ ^ 2) with hsI
  have hτ0 : ∀ I y, 0 ≤ τ I y := fun I y => Real.sqrt_nonneg _
  -- a cell weight with a `2 → 4` bound passes to the `ℓ²`-valued output
  have hweight : ∀ (χ : Fin G.k₁ × Fin G.k₂ → Site l → ℝ) (Kχ : ℝ), (∀ I y, 0 ≤ χ I y) →
      0 ≤ Kχ → (∀ I (v : Site l → ℂ),
        feedback_N4 c (fun y => χ I y * ‖(M *ᵥ restrictTo (cellSet G I) v) y‖) ≤
          Kχ * Real.sqrt (∑ a ∈ cellSet G I, ‖v a‖ ^ 2)) →
      ∀ I, feedback_N4 c (fun y => χ I y * τ I y) ≤ Kχ * sI I := by
    intro χ Kχ hχ hKχ hM I
    have e : (fun y => χ I y * τ I y) = fun y =>
        Real.sqrt (∑ j, (χ I y * ‖(M *ᵥ restrictTo (cellSet G I) (x j)) y‖) ^ 2) := by
      funext y
      exact wout_mul_sqrt (hχ I y) _
    rw [e]
    have h1 := wout_N4_sqrt_sum hc fun j y => χ I y * ‖(M *ᵥ restrictTo (cellSet G I) (x j)) y‖
    have h2 : ∑ j, feedback_N4 c (fun y => χ I y * ‖(M *ᵥ restrictTo (cellSet G I) (x j)) y‖) ^ 2 ≤
        (Kχ * sI I) ^ 2 := by
      calc ∑ j, feedback_N4 c (fun y => χ I y * ‖(M *ᵥ restrictTo (cellSet G I) (x j)) y‖) ^ 2
          ≤ ∑ j, (Kχ * Real.sqrt (∑ a ∈ cellSet G I, ‖x j a‖ ^ 2)) ^ 2 :=
            Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (wout_N4_nonneg hc _) (hM I (x j)) 2
        _ = (Kχ * sI I) ^ 2 := by
            simp only [mul_pow, hsI]
            rw [← Finset.mul_sum, Real.sq_sqrt (Finset.sum_nonneg fun a _ =>
              Finset.sum_nonneg fun j _ => sq_nonneg _)]
            congr 1
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (Finset.sum_nonneg fun a _ =>
              sq_nonneg _)
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num)
      (mul_nonneg hKχ (Real.sqrt_nonneg _)) (h1.trans h2)
  -- the pointwise split of the output
  have hpt : ∀ y, |Real.sqrt (∑ j, (U y * ‖(M *ᵥ x j) y‖) ^ 2)| ≤
      KU * (∑ I, UI I * τ I y) + K' * (∑ I, ω I y * τ I y) := fun y => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), ← wout_mul_sqrt (hU y)]
    have h1 : Real.sqrt (∑ j, ‖(M *ᵥ x j) y‖ ^ 2) ≤ ∑ I, τ I y := by
      refine le_trans ?_ (wout_sqrt_sum_le Finset.univ
        fun j I => ‖(M *ᵥ restrictTo (cellSet G I) (x j)) y‖)
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [wout_mulVec_cells G M (x j) y]
      exact norm_sum_le _ _
    calc U y * Real.sqrt (∑ j, ‖(M *ᵥ x j) y‖ ^ 2) ≤ U y * ∑ I, τ I y :=
          mul_le_mul_of_nonneg_left h1 (hU y)
      _ = ∑ I, U y * τ I y := Finset.mul_sum _ _ _
      _ ≤ ∑ I, (KU * UI I + K' * ω I y) * τ I y :=
          Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_right (hsplit I y) (hτ0 I y)
      _ = KU * (∑ I, UI I * τ I y) + K' * (∑ I, ω I y * τ I y) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun I _ => by ring
  have hS1 : feedback_N4 c (fun y => ∑ I, UI I * τ I y) ≤ Y := by
    refine wout_schur hc φ ψ (fun I y => UI I * τ I y) hφ0 hφ1 hΦ
      (fun I y => mul_nonneg (hUI I) (hτ0 I y)) hψ hψ0 hY (le_trans ?_ hY4)
    have hΦ0 : 0 ≤ Φ := (Finset.sum_nonneg fun I _ => hφ0 I (0, 0)).trans (hΦ (0, 0))
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ => ?_) (pow_nonneg hΦ0 3)
    have e : (fun y => ψ I y * (UI I * τ I y)) = fun y => UI I * (ψ I y * τ I y) := by
      funext y
      ring
    rw [e, wout_N4_smul hc _ (hUI I)]
    have h := hweight ψ Kψ hψ0 hKψ hMψ I
    refine pow_le_pow_left₀ (mul_nonneg (hUI I) (wout_N4_nonneg hc _)) ?_ 4
    calc UI I * feedback_N4 c (fun y => ψ I y * τ I y) ≤ UI I * (Kψ * sI I) :=
          mul_le_mul_of_nonneg_left h (hUI I)
      _ = Kψ * UI I * sI I := by ring
  have hS2 : feedback_N4 c (fun y => ∑ I, ω I y * τ I y) ≤ Kω * ∑ I, sI I := by
    rw [Finset.mul_sum]
    exact (wout_N4_sum hc Finset.univ fun I y => ω I y * τ I y).trans
      (Finset.sum_le_sum fun I _ => hweight ω Kω hω hKω hMω I)
  calc feedback_N4 c (fun y => Real.sqrt (∑ j, (U y * ‖(M *ᵥ x j) y‖) ^ 2))
      ≤ feedback_N4 c (fun y => KU * (∑ I, UI I * τ I y) + K' * (∑ I, ω I y * τ I y)) :=
        wout_N4_mono hc hpt
    _ ≤ feedback_N4 c (fun y => KU * (∑ I, UI I * τ I y)) +
          feedback_N4 c (fun y => K' * (∑ I, ω I y * τ I y)) := wout_N4_add hc _ _
    _ = KU * feedback_N4 c (fun y => ∑ I, UI I * τ I y) +
          K' * feedback_N4 c (fun y => ∑ I, ω I y * τ I y) := by
        rw [wout_N4_smul hc _ hKU, wout_N4_smul hc _ hK']
    _ ≤ KU * Y + K' * (Kω * ∑ I, sI I) :=
        add_le_add (mul_le_mul_of_nonneg_left hS1 hKU) (mul_le_mul_of_nonneg_left hS2 hK')
    _ = KU * Y + K' * Kω * ∑ I, sI I := by ring


/-- `∑_I (∑_{a ∈ I} v_a²)² ≤ C_c ∑_a v_a⁴/c_a` when every cell has mass at most `C_c`. -/
private theorem wout_cells4 {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (G : Spatial.CellGrid l)
    {Cc : ℝ} (hCc : ∀ I, ∑ a ∈ cellSet G I, c a ≤ Cc) (v : Site l → ℝ) :
    ∑ I, (∑ a ∈ cellSet G I, v a ^ 2) ^ 2 ≤ Cc * ∑ a, v a ^ 4 / c a := by
  have h1 : ∀ I, (∑ a ∈ cellSet G I, v a ^ 2) ^ 2 ≤ Cc * ∑ a ∈ cellSet G I, v a ^ 4 / c a :=
    fun I => by
      have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (cellSet G I) (r := fun a => v a ^ 2)
        (f := c) (g := fun a => v a ^ 4 / c a) (fun a _ => (hc a).le)
        (fun a _ => div_nonneg (by positivity) (hc a).le) fun a _ => le_of_eq (by
          field_simp [(hc a).ne'])
      exact h.trans (mul_le_mul_of_nonneg_right (hCc I)
        (Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a).le))
  refine (Finset.sum_le_sum fun I _ => h1 I).trans (le_of_eq ?_)
  rw [← Finset.mul_sum]
  congr 1
  exact Finset.sum_fiberwise Finset.univ G.cell fun a => v a ^ 4 / c a

/-- `(1 + αρ_{xB})^{30n} ≤ 2^{30n} Uⁿ`. -/
private theorem wout_U_low (sc : Schedule) (d : RespData l) (s f : ℝ) (B : Finset (Site l))
    (hd : ∀ m ∈ sc.orders, 0 ≤ sc.dw m s) (x : Site l) (n : ℕ) :
    ((Uw sc d s f B x) ^ n)⁻¹ ≤
      2 ^ (30 * n) * ((1 + Real.exp ((s - f) / 4) * rhoSet d B x) ^ (30 * n))⁻¹ := by
  set W := Real.exp ((s - f) / 4) * rhoSet d B x with hW
  have hW0 : 0 ≤ W := mul_nonneg (Real.exp_pos _).le (wout_rhoSet_nonneg d B x)
  have h1 : (1 + W) ^ 30 ≤ 2 ^ 30 * Uw sc d s f B x := by
    refine (wout_add_pow zero_le_one hW0 30).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [wout_Uw_eq, one_pow]
    unfold feedback_w
    linarith [Finset.sum_nonneg fun m hm => pow_nonneg (mul_nonneg (hd m hm) hW0) m]
  have h2 : (1 + W) ^ (30 * n) ≤ 2 ^ (30 * n) * Uw sc d s f B x ^ n := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 n
  have hp : 0 < (1 + W) ^ (30 * n) := by positivity
  rw [inv_le_comm₀ (by
      have : 0 < Uw sc d s f B x := by
        rw [wout_Uw_eq]; linarith [wout_w_nonneg sc s hd hW0]
      positivity) (by positivity), mul_inv, inv_inv]
  calc (2 ^ (30 * n))⁻¹ * (1 + W) ^ (30 * n) ≤ (2 ^ (30 * n))⁻¹ * (2 ^ (30 * n) *
        Uw sc d s f B x ^ n) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = Uw sc d s f B x ^ n := by field_simp

/-- `(1 + ρ)³ ≤ (1 + r)³(1 + (ρ/r)^k)` for `ρ ≥ 0`, `r > 0`, `k ≥ 3`. -/
private theorem wout_phipsi {ρ r : ℝ} (hρ : 0 ≤ ρ) (hr : 0 < r) {k : ℕ} (hk : 3 ≤ k) :
    (1 + ρ) ^ 3 ≤ (1 + r) ^ 3 * (1 + (ρ / r) ^ k) := by
  have hq0 : 0 ≤ (ρ / r) ^ k := pow_nonneg (div_nonneg hρ hr.le) k
  rcases le_total ρ r with h | h
  · have := pow_le_pow_left₀ (by linarith) (by linarith : 1 + ρ ≤ 1 + r) 3
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + r) 3]
  · have hq1 : 1 ≤ ρ / r := (one_le_div hr).2 h
    have h1 : (1 + ρ) ≤ (1 + r) * (ρ / r) := by
      rw [mul_div_assoc', le_div_iff₀ hr]
      nlinarith
    have h2 : (1 + ρ) ^ 3 ≤ (1 + r) ^ 3 * (ρ / r) ^ 3 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) h1 3
    have h3 : (ρ / r) ^ 3 ≤ (ρ / r) ^ k := pow_le_pow_right₀ hq1 hk
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + r) 3]


private theorem wout_wNorm_nonneg {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (p : ℝ)
    (x : Site l → ℂ) : 0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
    (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- (7.10) [eq-A8-8-279] for `C` in `ℓ²`-valued form: at a state with the bounds (7.1)–(7.2)
on a comparable grid, `‖(∑_j |U Cx_j|²)^{1/2}‖₄ ≤ K A(s)^{2+d} ‖U(∑_j |x_j|²)^{1/2}‖₄`, with `K`
depending on `k, δ, κ₊`, the cell mass and the packing constants. -/
private theorem wout_engineC (sc : Schedule) {δ Amin : ℝ} (hv : sc.Valid δ Amin)
    (d : RespData l) {s f : ℝ} (hsf : s ≤ f) (G : Spatial.CellGrid l) {κm κp : ℝ} (hκp : 0 ≤ κp)
    (hh : 0 < d.h) (hG : G.Comparable κm κp (1 / Real.sqrt d.h)) (hc : ∀ a, 0 < d.mass a)
    {Cc : ℝ} (hCc1 : 1 ≤ Cc) (hCc : ∀ I, ∑ a ∈ cellSet G I, d.mass a ≤ Cc)
    {B : Finset (Site l)} (hB : B.Nonempty) (hMB : MatrixBounds sc d s G) {Φ P30 P60 : ℝ}
    (hΦ : ∀ y, ∑ I, 1 / (1 + rhoSet d (cellSet G I) y) ^ 3 ≤ Φ)
    (hP30 : ∀ xI : Fin G.k₁ × Fin G.k₂ → Site l, (∀ I, G.cell (xI I) = I) →
      ∑ I, 1 / (1 + Real.exp ((s - f) / 4) * rhoSet d B (xI I)) ^ 30 ≤
        P30 * (Real.exp ((s - f) / 4) ^ 4)⁻¹)
    (hP60 : ∀ xI : Fin G.k₁ × Fin G.k₂ → Site l, (∀ I, G.cell (xI I) = I) →
      ∑ I, 1 / (1 + Real.exp ((s - f) / 4) * rhoSet d B (xI I)) ^ 60 ≤
        P60 * (Real.exp ((s - f) / 4) ^ 4)⁻¹)
    {ι : Type*} [Fintype ι] (x : ι → Site l → ℂ) :
    feedback_N4 d.mass (fun y => Real.sqrt (∑ j, (Uw sc d s f B y * ‖(d.C *ᵥ x j) y‖) ^ 2)) ≤
      2 ^ (2 * (4 * sc.k)) * (1 + 3 * (max 1 δ * max 1 κp) ^ (4 * sc.k)) *
        (Cc * (1 + ((δ ^ sc.k)⁻¹ + 2) * (Cc + 1))) *
        (8 * max 1 (Φ ^ 3 * Cc) + max 1 (Cc * 2 ^ 120 * P60 * P30 ^ 2)) *
        sc.A s ^ (2 + dExp) *
        feedback_N4 d.mass (fun a => Uw sc d s f B a * Real.sqrt (∑ j, ‖x j a‖ ^ 2)) := by
  simp only [one_div] at hΦ hP30 hP60
  obtain ⟨hord, hcard, hkmem, hdw, hk600, hδ, hdk, hA1, hl0, hl1⟩ := wout_sched hv
  set k := sc.k with hkdef
  set α := Real.exp ((s - f) / 4) with hα
  have hα0 : 0 < α := Real.exp_pos _
  have hα1 : α ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set A := sc.A s with hAdef
  have hA : 1 ≤ A := hA1 s
  set L := sc.Lfun s with hL
  have hL0 : 0 ≤ L := mul_nonneg hl0.le (Real.rpow_nonneg (zero_le_one.trans hA) _)
  set U := Uw sc d s f B with hUdef
  set ρI : Fin G.k₁ × Fin G.k₂ → Site l → ℝ := fun I y => rhoSet d (cellSet G I) y with hρI
  have hρI0 : ∀ I y, 0 ≤ ρI I y := fun I y => wout_rhoSet_nonneg d _ y
  have hd : ∀ m ∈ sc.orders, 0 ≤ sc.dw m s := fun m hm => (hdw m hm s).1.le
  have hD : ∀ m ∈ sc.orders, sc.dw m s ≤ max 1 δ := fun m hm => (hdw m hm s).2
  have h30m : ∀ m ∈ sc.orders, 30 ≤ m := fun m hm => by rcases hord m hm with h | h <;> omega
  have hK : ∀ m ∈ sc.orders, m ≤ 4 * k := fun m hm => by rcases hord m hm with h | h <;> omega
  have h30 : 30 ≤ 4 * k := by omega
  have hU1 : ∀ y, 1 ≤ U y := fun y => by
    rw [hUdef, wout_Uw_eq]
    linarith [wout_w_nonneg sc s hd (mul_nonneg hα0.le (wout_rhoSet_nonneg d B y))]
  -- representatives of the cells
  have hrep : ∀ I, ∃ x ∈ cellSet G I, ∀ y ∈ cellSet G I, U x ≤ U y := fun I =>
    Finset.exists_min_image _ U (wout_cell_nonempty G hG I)
  choose xI hxI hxImin using hrep
  have hxIc : ∀ I, G.cell (xI I) = I := fun I => (Finset.mem_filter.1 (hxI I)).2
  set UI : Fin G.k₁ × Fin G.k₂ → ℝ := fun I => U (xI I) with hUI
  have hUI1 : ∀ I, 1 ≤ UI I := fun I => hU1 _
  have hUI0 : ∀ I, 0 < UI I := fun I => zero_lt_one.trans_le (hUI1 I)
  -- the split of the weight
  set KU : ℝ := 2 ^ (2 * (4 * k)) * (1 + 3 * (max 1 δ * max 1 κp) ^ (4 * k)) with hKU
  have hKU0 : 0 ≤ KU := by positivity
  have hsplit : ∀ I y, U y ≤ KU * UI I + KU * α ^ 30 * feedback_w sc s (ρI I y) := fun I y => by
    have h := wout_U_cell sc d hsf hB hd h30m hK h30 (le_max_left 1 δ) hD hcard
      (wout_cell_nonempty G hG I) hκp (fun a ha b hb => wout_cell_diam d G hh hG (by
        rw [(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2])) (hxI I) y
    calc U y ≤ KU * (UI I + α ^ 30 * feedback_w sc s (ρI I y)) := h
      _ = _ := by ring
  -- the cell bounds of `C`
  have hCmem : d.C ∈ ({d.C, d.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)) := Set.mem_insert _ _
  have hglob : ∀ v : Site l → ℂ, feedback_N4 d.mass (fun y => ‖(d.C *ᵥ v) y‖) ≤
      A ^ 2 * wNorm (4 / 3) d.mass v := fun v => by
    rw [← wout_wNorm4]
    exact (hMB.2 d.C hCmem).1 v
  have hcellm : ∀ I (v : Site l → ℂ), ∀ m ∈ sc.orders,
      feedback_N4 d.mass (fun y => (sc.dw m s * ρI I y) ^ m *
        ‖(d.C *ᵥ restrictTo (cellSet G I) v) y‖) ≤
        L * sc.Lam d.mass s (restrictTo (cellSet G I) v) := fun I v m hm => by
    have h := (hMB.2 d.C hCmem).2 I v m hm
    rw [wout_wNorm4] at h
    refine le_of_eq_of_le ?_ h
    congr 1
    funext y
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (mul_nonneg (hd m hm) (hρI0 I y)) m)]
  have hcellk : ∀ I (v : Site l → ℂ),
      feedback_N4 d.mass (fun y => (δ * ρI I y) ^ k * ‖(d.C *ᵥ restrictTo (cellSet G I) v) y‖) ≤
        L * sc.Lam d.mass s (restrictTo (cellSet G I) v) := fun I v => by
    have h := hcellm I v k hkmem
    rwa [hdk s] at h
  have hΛ : ∀ I (v : Site l → ℂ), sc.Lam d.mass s (restrictTo (cellSet G I) v) ≤
      (Cc + 1) * wNorm (4 / 3) d.mass (restrictTo (cellSet G I) v) := fun I v =>
    wout_Lam_le sc s hc _ hCc1 (hCc I) hA v
  have h43 : ∀ I (v : Site l → ℂ), wNorm (4 / 3) d.mass (restrictTo (cellSet G I) v) ≤
      Cc * Real.sqrt (∑ a ∈ cellSet G I, ‖v a‖ ^ 2) := fun I v =>
    wout_cell43 hc _ hCc1 (hCc I) v
  set Mw : ℝ := Cc * (A ^ 2 + ((δ ^ k)⁻¹ + 2) * (Cc + 1) * L) with hMw
  have hδk : 0 < (δ ^ k)⁻¹ := inv_pos.2 (pow_pos hδ k)
  have hMw0 : 0 ≤ Mw := by positivity
  have hnψ : ∀ I (v : Site l → ℂ), feedback_N4 d.mass (fun y => 8 * (1 + (δ ^ k)⁻¹ *
      (δ * ρI I y) ^ k) * ‖(d.C *ᵥ restrictTo (cellSet G I) v) y‖) ≤
      8 * Mw * Real.sqrt (∑ a ∈ cellSet G I, ‖v a‖ ^ 2) := fun I v => by
    set n : Site l → ℝ := fun y => ‖(d.C *ᵥ restrictTo (cellSet G I) v) y‖ with hn
    set W := wNorm (4 / 3) d.mass (restrictTo (cellSet G I) v) with hW
    have hW0 : 0 ≤ W := wout_wNorm_nonneg hc _ _
    have h1 : feedback_N4 d.mass (fun y => 8 * (1 + (δ ^ k)⁻¹ * (δ * ρI I y) ^ k) * n y) ≤
        8 * feedback_N4 d.mass n +
          8 * (δ ^ k)⁻¹ * feedback_N4 d.mass (fun y => (δ * ρI I y) ^ k * n y) := by
      have e : (fun y => 8 * (1 + (δ ^ k)⁻¹ * (δ * ρI I y) ^ k) * n y) =
          fun y => 8 * n y + 8 * (δ ^ k)⁻¹ * ((δ * ρI I y) ^ k * n y) := by
        funext y
        ring
      rw [e]
      refine (wout_N4_add hc _ _).trans (le_of_eq ?_)
      rw [wout_N4_smul hc _ (by norm_num), wout_N4_smul hc _ (by positivity)]
    have h2 := hglob (restrictTo (cellSet G I) v)
    have h3 := (hcellk I v).trans (mul_le_mul_of_nonneg_left (hΛ I v) hL0)
    have h4 := h43 I v
    have hS := Real.sqrt_nonneg (∑ a ∈ cellSet G I, ‖v a‖ ^ 2)
    calc _ ≤ 8 * feedback_N4 d.mass n + 8 * (δ ^ k)⁻¹ *
          feedback_N4 d.mass (fun y => (δ * ρI I y) ^ k * n y) := h1
      _ ≤ 8 * (A ^ 2 * W) + 8 * (δ ^ k)⁻¹ * (L * ((Cc + 1) * W)) :=
          add_le_add (mul_le_mul_of_nonneg_left h2 (by norm_num))
            (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ = 8 * (A ^ 2 + (δ ^ k)⁻¹ * (Cc + 1) * L) * W := by ring
      _ ≤ 8 * (A ^ 2 + (δ ^ k)⁻¹ * (Cc + 1) * L) * (Cc * Real.sqrt
          (∑ a ∈ cellSet G I, ‖v a‖ ^ 2)) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ 8 * Mw * Real.sqrt (∑ a ∈ cellSet G I, ‖v a‖ ^ 2) := by
          rw [hMw]
          nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ Cc + 1) hL0) hS,
            mul_nonneg (by linarith : (0 : ℝ) ≤ Cc) (mul_nonneg (mul_nonneg
              (by positivity : (0 : ℝ) ≤ Cc + 1) hL0) hS)]
  have hnω : ∀ I (v : Site l → ℂ), feedback_N4 d.mass (fun y => feedback_w sc s (ρI I y) *
      ‖(d.C *ᵥ restrictTo (cellSet G I) v) y‖) ≤
      Mw * Real.sqrt (∑ a ∈ cellSet G I, ‖v a‖ ^ 2) := fun I v => by
    set n : Site l → ℝ := fun y => ‖(d.C *ᵥ restrictTo (cellSet G I) v) y‖ with hn
    set W := wNorm (4 / 3) d.mass (restrictTo (cellSet G I) v) with hW
    have hW0 : 0 ≤ W := wout_wNorm_nonneg hc _ _
    have hpt : ∀ y, |feedback_w sc s (ρI I y) * n y| ≤ (n y + (δ ^ k)⁻¹ * ((δ * ρI I y) ^ k * n y)) +
        ∑ m ∈ sc.orders, (sc.dw m s * ρI I y) ^ m * n y := fun y => by
      rw [abs_of_nonneg (mul_nonneg (wout_w_nonneg sc s hd (hρI0 I y)) (norm_nonneg _))]
      have h := mul_le_mul_of_nonneg_right
        (wout_w_interp sc s (by omega : 30 ≤ k) hδ (hρI0 I y)) (norm_nonneg
          ((d.C *ᵥ restrictTo (cellSet G I) v) y))
      calc feedback_w sc s (ρI I y) * n y ≤ _ := h
        _ = _ := by rw [add_mul, add_mul, Finset.sum_mul]; ring
    have h1 := (wout_N4_mono hc hpt).trans (wout_N4_add hc _ _)
    have h1' : feedback_N4 d.mass (fun y => n y + (δ ^ k)⁻¹ * ((δ * ρI I y) ^ k * n y)) ≤
        A ^ 2 * W + (δ ^ k)⁻¹ * (L * ((Cc + 1) * W)) := by
      refine (wout_N4_add hc _ _).trans (add_le_add (hglob _) ?_)
      rw [wout_N4_smul hc _ hδk.le]
      exact mul_le_mul_of_nonneg_left ((hcellk I v).trans
        (mul_le_mul_of_nonneg_left (hΛ I v) hL0)) hδk.le
    have h2 : feedback_N4 d.mass (fun y => ∑ m ∈ sc.orders, (sc.dw m s * ρI I y) ^ m * n y) ≤
        2 * (L * ((Cc + 1) * W)) := by
      refine (wout_N4_sum hc sc.orders _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (L * ((Cc + 1) * W)) fun m hm =>
        (hcellm I v m hm).trans (mul_le_mul_of_nonneg_left (hΛ I v) hL0)).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    have h4 := h43 I v
    have hS := Real.sqrt_nonneg (∑ a ∈ cellSet G I, ‖v a‖ ^ 2)
    calc _ ≤ _ := h1
      _ ≤ A ^ 2 * W + (δ ^ k)⁻¹ * (L * ((Cc + 1) * W)) + 2 * (L * ((Cc + 1) * W)) :=
          add_le_add h1' h2
      _ = (A ^ 2 + ((δ ^ k)⁻¹ + 2) * (Cc + 1) * L) * W := by ring
      _ ≤ (A ^ 2 + ((δ ^ k)⁻¹ + 2) * (Cc + 1) * L) * (Cc * Real.sqrt
          (∑ a ∈ cellSet G I, ‖v a‖ ^ 2)) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = Mw * Real.sqrt (∑ a ∈ cellSet G I, ‖v a‖ ^ 2) := by rw [hMw]; ring
  -- the Schur weights
  have hφ0 : ∀ I y, 0 ≤ ((1 + ρI I y) ^ 3)⁻¹ := fun I y => inv_nonneg.2 (by
    have := hρI0 I y; positivity)
  have hφ1 : ∀ I y, ((1 + ρI I y) ^ 3)⁻¹ ≤ 1 := fun I y =>
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [hρI0 I y]))
  have hψ : ∀ I y, 1 ≤ ((1 + ρI I y) ^ 3)⁻¹ * (8 * (1 + (δ ^ k)⁻¹ * (δ * ρI I y) ^ k)) :=
    fun I y => by
      have h := wout_phipsi (hρI0 I y) one_pos (by omega : 3 ≤ k)
      have e : (δ ^ k)⁻¹ * (δ * ρI I y) ^ k = (ρI I y / 1) ^ k := by
        rw [div_one, mul_pow, ← mul_assoc, inv_mul_cancel₀ (pow_pos hδ k).ne', one_mul]
      have hp : 0 < (1 + ρI I y) ^ 3 := by have := hρI0 I y; positivity
      rw [e, ← div_eq_inv_mul, le_div_iff₀ hp, one_mul]
      norm_num at h ⊢
      linarith
  have hψ0 : ∀ I y, 0 ≤ 8 * (1 + (δ ^ k)⁻¹ * (δ * ρI I y) ^ k) := fun I y => by
    have := hρI0 I y; positivity
  have hΦ0 : 0 ≤ Φ := (Finset.sum_nonneg fun I _ => hφ0 I (0, 0)).trans (hΦ (0, 0))
  -- the source quantities
  set N := feedback_N4 d.mass (fun a => U a * Real.sqrt (∑ j, ‖x j a‖ ^ 2)) with hN
  have hN0 : 0 ≤ N := wout_N4_nonneg hc _
  set sI : Fin G.k₁ × Fin G.k₂ → ℝ := fun I =>
    Real.sqrt (∑ a ∈ cellSet G I, ∑ j, ‖x j a‖ ^ 2) with hsI
  have hsI0 : ∀ I, 0 ≤ sI I := fun I => Real.sqrt_nonneg _
  have hUs : ∑ I, (UI I * sI I) ^ 4 ≤ Cc * N ^ 4 := by
    have h1 : ∀ I, (UI I * sI I) ^ 4 ≤
        (∑ a ∈ cellSet G I, (U a * Real.sqrt (∑ j, ‖x j a‖ ^ 2)) ^ 2) ^ 2 := fun I => by
      have h2 : (UI I * sI I) ^ 2 ≤
          ∑ a ∈ cellSet G I, (U a * Real.sqrt (∑ j, ‖x j a‖ ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun j _ =>
          sq_nonneg _), Finset.mul_sum]
        refine Finset.sum_le_sum fun a ha => ?_
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hUI0 I).le (hxImin I a ha) 2)
          (Finset.sum_nonneg fun j _ => sq_nonneg _)
      calc (UI I * sI I) ^ 4 = ((UI I * sI I) ^ 2) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) h2 2
    refine (Finset.sum_le_sum fun I _ => h1 I).trans ?_
    rw [hN, wout_N4_pow hc]
    exact wout_cells4 hc G hCc _
  set Y := max 1 (Φ ^ 3 * Cc) * (8 * Mw) * N with hY
  have hY0 : 0 ≤ Y := by positivity
  have hY4 : Φ ^ 3 * ∑ I, (8 * Mw * UI I * sI I) ^ 4 ≤ Y ^ 4 := by
    have e : ∑ I, (8 * Mw * UI I * sI I) ^ 4 = (8 * Mw) ^ 4 * ∑ I, (UI I * sI I) ^ 4 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun I _ => by ring
    have hmax : Φ ^ 3 * Cc ≤ max 1 (Φ ^ 3 * Cc) ^ 4 :=
      (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by norm_num))
    rw [e, hY]
    calc Φ ^ 3 * ((8 * Mw) ^ 4 * ∑ I, (UI I * sI I) ^ 4) ≤
        Φ ^ 3 * ((8 * Mw) ^ 4 * (Cc * N ^ 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUs (by positivity))
            (by positivity)
      _ = (Φ ^ 3 * Cc) * ((8 * Mw) ^ 4 * N ^ 4) := by ring
      _ ≤ max 1 (Φ ^ 3 * Cc) ^ 4 * ((8 * Mw) ^ 4 * N ^ 4) :=
          mul_le_mul_of_nonneg_right hmax (by positivity)
      _ = (max 1 (Φ ^ 3 * Cc) * (8 * Mw) * N) ^ 4 := by ring
  have hE := wout_engine hc G d.C x U UI (fun I y => feedback_w sc s (ρI I y))
    (fun I y => ((1 + ρI I y) ^ 3)⁻¹) (fun I y => 8 * (1 + (δ ^ k)⁻¹ * (δ * ρI I y) ^ k))
    (KU := KU) (K' := KU * α ^ 30) (Kω := Mw) (Kψ := 8 * Mw) (Φ := Φ) (Y := Y)
    (fun y => zero_le_one.trans (hU1 y)) (fun I => (hUI0 I).le)
    (fun I y => wout_w_nonneg sc s hd (hρI0 I y)) hφ0 hφ1 hΦ hψ hψ0 hKU0 (by positivity) hMw0
    (by positivity) hsplit hnω hnψ hY0 hY4
  -- the sum of the cell norms
  have hsum : ∑ I, sI I ≤ max 1 (Cc * 2 ^ 120 * P60 * P30 ^ 2) * ((α ^ 3)⁻¹ * N) := by
    have e : ∑ I, sI I = ∑ I, (UI I * sI I) * (UI I)⁻¹ := Finset.sum_congr rfl fun I _ => by
      field_simp [(hUI0 I).ne']
    have h1 := wout_cs3 Finset.univ (fun I => UI I * sI I) (fun I => (UI I)⁻¹)
      fun I => inv_nonneg.2 (hUI0 I).le
    have h2 : ∑ I, ((UI I)⁻¹) ^ 2 ≤ 2 ^ 60 * (P60 * (α ^ 4)⁻¹) := by
      calc ∑ I, ((UI I)⁻¹) ^ 2 ≤ ∑ I, 2 ^ 60 * ((1 + α * rhoSet d B (xI I)) ^ 60)⁻¹ :=
            Finset.sum_le_sum fun I _ => by
              rw [inv_pow]
              exact wout_U_low sc d s f B hd (xI I) 2
        _ = 2 ^ 60 * ∑ I, ((1 + α * rhoSet d B (xI I)) ^ 60)⁻¹ := by rw [Finset.mul_sum]
        _ ≤ 2 ^ 60 * (P60 * (α ^ 4)⁻¹) :=
            mul_le_mul_of_nonneg_left (hP60 xI hxIc) (by positivity)
    have h3 : ∑ I, (UI I)⁻¹ ≤ 2 ^ 30 * (P30 * (α ^ 4)⁻¹) := by
      calc ∑ I, (UI I)⁻¹ ≤ ∑ I, 2 ^ 30 * ((1 + α * rhoSet d B (xI I)) ^ 30)⁻¹ :=
            Finset.sum_le_sum fun I _ => by
              have h := wout_U_low sc d s f B hd (xI I) 1
              rwa [pow_one] at h
        _ = 2 ^ 30 * ∑ I, ((1 + α * rhoSet d B (xI I)) ^ 30)⁻¹ := by rw [Finset.mul_sum]
        _ ≤ 2 ^ 30 * (P30 * (α ^ 4)⁻¹) :=
            mul_le_mul_of_nonneg_left (hP30 xI hxIc) (by positivity)
    have h3' : (∑ I, (UI I)⁻¹) ^ 2 ≤ (2 ^ 30 * (P30 * (α ^ 4)⁻¹)) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun I _ => inv_nonneg.2 (hUI0 I).le) h3 2
    have hb2 : 0 ≤ ∑ I, ((UI I)⁻¹) ^ 2 := Finset.sum_nonneg fun I _ => sq_nonneg _
    have h4 : (∑ I, sI I) ^ 4 ≤ (Cc * 2 ^ 120 * P60 * P30 ^ 2) * ((α ^ 3)⁻¹ * N) ^ 4 := by
      rw [e]
      refine h1.trans ?_
      calc (∑ I, (UI I * sI I) ^ 4) * (∑ I, ((UI I)⁻¹) ^ 2) * (∑ I, (UI I)⁻¹) ^ 2 ≤
          (Cc * N ^ 4) * (2 ^ 60 * (P60 * (α ^ 4)⁻¹)) * (2 ^ 30 * (P30 * (α ^ 4)⁻¹)) ^ 2 := by
            refine mul_le_mul (mul_le_mul hUs h2 hb2 (by positivity)) h3' (sq_nonneg _)
              (mul_nonneg (by positivity) (hb2.trans h2))
        _ = (Cc * 2 ^ 120 * P60 * P30 ^ 2) * ((α ^ 3)⁻¹ * N) ^ 4 := by
            field_simp
    exact wout_root4 (by positivity) h4
  -- assembly
  have hα27 : α ^ 30 * (α ^ 3)⁻¹ ≤ 1 := by
    rw [show α ^ 30 = α ^ 27 * α ^ 3 by ring, mul_assoc, mul_inv_cancel₀ (pow_pos hα0 3).ne',
      mul_one]
    exact pow_le_one₀ hα0.le hα1
  set M1 := max 1 (Φ ^ 3 * Cc) with hM1
  set M2 := max 1 (Cc * 2 ^ 120 * P60 * P30 ^ 2) with hM2
  have hM20 : 0 ≤ M2 := zero_le_one.trans (le_max_left _ _)
  have hAd : A ^ 2 ≤ A ^ (2 + dExp) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hA (by unfold dExp; norm_num)
  have hLd : L ≤ A ^ (2 + dExp) := by
    rw [hL, Schedule.Lfun]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (zero_le_one.trans hA) _) hl1
  have hMw' : Mw ≤ Cc * (1 + ((δ ^ k)⁻¹ + 2) * (Cc + 1)) * A ^ (2 + dExp) := by
    rw [hMw]
    have h1 : ((δ ^ k)⁻¹ + 2) * (Cc + 1) * L ≤ ((δ ^ k)⁻¹ + 2) * (Cc + 1) * A ^ (2 + dExp) :=
      mul_le_mul_of_nonneg_left hLd (by positivity)
    nlinarith
  calc _ ≤ KU * Y + KU * α ^ 30 * Mw * ∑ I, sI I := hE
    _ ≤ KU * Y + KU * α ^ 30 * Mw * (M2 * ((α ^ 3)⁻¹ * N)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = KU * Mw * N * (8 * M1 + (α ^ 30 * (α ^ 3)⁻¹) * M2) := by rw [hY]; ring
    _ ≤ KU * Mw * N * (8 * M1 + M2) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_of_le_one_left hM20 hα27))
          (by positivity)
    _ ≤ KU * (Cc * (1 + ((δ ^ k)⁻¹ + 2) * (Cc + 1)) * A ^ (2 + dExp)) * N * (8 * M1 + M2) := by
        gcongr
    _ = _ := by ring


/-- The weighted row bound for `B₁`: from `|(Bx)_a|²/c_a ≤ R𝔪⁻¹∑_b D_ab|x_b|²`, the split
`U_a ≤ K(U_b + ω_ab)`, the moments `∑_a c_a D_ab² ω_ab⁴ ≤ M_ω` and `∑_b c_b U_b^{−4} ≤ M_U`,
`‖U Bz‖₄⁴ ≤ 8(RK²/𝔪)²(1 + M_ω M_U)‖Uz‖₄⁴`. -/
private theorem wout_Bz (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a)
    (hD0 : ∀ a b, 0 ≤ d.D a b) (hDs : ∀ a b, d.D a b = d.D b a)
    (hsum : ∀ a, ∑ b, d.mass b * d.D a b = 1) {R : ℝ} (hR : 0 ≤ R)
    (hrow : ∀ (x : Site l → ℂ) a, ‖(d.B *ᵥ x) a‖ ^ 2 / d.mass a ≤
      R / d.m * ∑ b, d.D a b * ‖x b‖ ^ 2)
    (U : Site l → ℝ) (hU : ∀ a, 0 < U a) (ω : Site l → Site l → ℝ)
    {K : ℝ} (hsplit : ∀ a b, U a ≤ K * (U b + ω a b)) {Mω MU : ℝ}
    (hMω : ∀ b, ∑ a, d.mass a * d.D a b ^ 2 * ω a b ^ 4 ≤ Mω) (hMω0 : 0 ≤ Mω)
    (hMU : ∑ b, d.mass b * (U b ^ 4)⁻¹ ≤ MU) (z : Site l → ℂ) :
    feedback_N4 d.mass (fun a => U a * ‖(d.B *ᵥ z) a‖) ^ 4 ≤
      8 * (R * K ^ 2 / d.m) ^ 2 * (1 + Mω * MU) * feedback_N4 d.mass (fun a => U a * ‖z a‖) ^ 4 := by
  set F := ∑ b, (U b * ‖z b‖) ^ 4 / d.mass b with hF
  have hF0 : 0 ≤ F := wout_sum4_nonneg hc _
  set P : Site l → ℝ := fun a => ∑ b, d.D a b * (U b ^ 2 * ‖z b‖ ^ 2) with hP
  set Q : Site l → ℝ := fun a => ∑ b, d.D a b * (ω a b ^ 2 * ‖z b‖ ^ 2) with hQ
  have hP0 : ∀ a, 0 ≤ P a := fun a =>
    Finset.sum_nonneg fun b _ => mul_nonneg (hD0 a b) (by positivity)
  have hQ0 : ∀ a, 0 ≤ Q a := fun a =>
    Finset.sum_nonneg fun b _ => mul_nonneg (hD0 a b) (by positivity)
  set T := 2 * (R * K ^ 2 / d.m) with hT
  have hT0 : 0 ≤ T := by positivity
  -- the row bound with the weight
  have hrowU : ∀ a, (U a * ‖(d.B *ᵥ z) a‖) ^ 2 / d.mass a ≤ T * (P a + Q a) := fun a => by
    have h := hrow ((U a : ℂ) • z) a
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hU a)] at h
    refine h.trans ?_
    have hb : ∀ b, d.D a b * ‖((U a : ℂ) • z) b‖ ^ 2 ≤
        2 * K ^ 2 * (d.D a b * (U b ^ 2 * ‖z b‖ ^ 2) + d.D a b * (ω a b ^ 2 * ‖z b‖ ^ 2)) :=
      fun b => by
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hU a)]
        have h1 : U a ^ 2 ≤ 2 * K ^ 2 * (U b ^ 2 + ω a b ^ 2) := by
          have h2 := pow_le_pow_left₀ (hU a).le (hsplit a b) 2
          nlinarith [sq_nonneg (U b - ω a b)]
        have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (hD0 a b) (sq_nonneg ‖z b‖))
        nlinarith
    calc R / d.m * ∑ b, d.D a b * ‖((U a : ℂ) • z) b‖ ^ 2 ≤ R / d.m * ∑ b, 2 * K ^ 2 *
          (d.D a b * (U b ^ 2 * ‖z b‖ ^ 2) + d.D a b * (ω a b ^ 2 * ‖z b‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hb b) (by positivity)
      _ = T * (P a + Q a) := by
          rw [hT, hP, hQ, ← Finset.mul_sum, Finset.sum_add_distrib]
          ring
  -- the two moments
  have hPsum : ∑ a, d.mass a * P a ^ 2 ≤ F := by
    have h1 : ∀ a, P a ^ 2 ≤ ∑ b, d.mass b * d.D a b * (U b ^ 2 * ‖z b‖ ^ 2 / d.mass b) ^ 2 :=
      fun a => by
        have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
          (r := fun b => d.D a b * (U b ^ 2 * ‖z b‖ ^ 2)) (f := fun b => d.mass b * d.D a b)
          (g := fun b => d.mass b * d.D a b * (U b ^ 2 * ‖z b‖ ^ 2 / d.mass b) ^ 2)
          (fun b _ => mul_nonneg (hc b).le (hD0 a b))
          (fun b _ => mul_nonneg (mul_nonneg (hc b).le (hD0 a b)) (sq_nonneg _))
          fun b _ => le_of_eq (by field_simp [(hc b).ne'])
        rwa [hsum a, one_mul] at h
    calc ∑ a, d.mass a * P a ^ 2 ≤ ∑ a, d.mass a * ∑ b, d.mass b * d.D a b *
          (U b ^ 2 * ‖z b‖ ^ 2 / d.mass b) ^ 2 :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h1 a) (hc a).le
      _ = ∑ b, d.mass b * (U b ^ 2 * ‖z b‖ ^ 2 / d.mass b) ^ 2 * ∑ a, d.mass a * d.D b a := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
            rw [hDs a b]; ring
      _ = F := by
          rw [hF]
          exact Finset.sum_congr rfl fun b _ => by
            rw [hsum b, mul_one]
            field_simp [(hc b).ne']
  have hQsum : ∑ a, d.mass a * Q a ^ 2 ≤ Mω * MU * F := by
    have h1 : ∀ a, Q a ^ 2 ≤ (∑ b, d.mass b * d.D a b ^ 2 * ω a b ^ 4 * (U b ^ 4)⁻¹) * F :=
      fun a => by
        have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
          (r := fun b => d.D a b * (ω a b ^ 2 * ‖z b‖ ^ 2))
          (f := fun b => d.mass b * d.D a b ^ 2 * ω a b ^ 4 * (U b ^ 4)⁻¹)
          (g := fun b => (U b * ‖z b‖) ^ 4 / d.mass b)
          (fun b _ => by have := hU b; have := hc b; positivity)
          (fun b _ => div_nonneg (by positivity) (hc b).le)
          fun b _ => le_of_eq (by field_simp [(hc b).ne', (hU b).ne'])
        exact h
    calc ∑ a, d.mass a * Q a ^ 2 ≤ ∑ a, d.mass a *
          ((∑ b, d.mass b * d.D a b ^ 2 * ω a b ^ 4 * (U b ^ 4)⁻¹) * F) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h1 a) (hc a).le
      _ = (∑ b, d.mass b * (U b ^ 4)⁻¹ * ∑ a, d.mass a * d.D a b ^ 2 * ω a b ^ 4) * F := by
          rw [Finset.sum_mul]
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
      _ ≤ (∑ b, d.mass b * (U b ^ 4)⁻¹ * Mω) * F := by
          refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (hMω b) ?_) hF0
          have := hU b; have := hc b; positivity
      _ ≤ Mω * MU * F := by
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ hF0
          rw [mul_comm Mω]
          exact mul_le_mul_of_nonneg_right hMU hMω0
  rw [wout_N4_pow hc, wout_N4_pow hc, ← hF]
  calc ∑ a, (U a * ‖(d.B *ᵥ z) a‖) ^ 4 / d.mass a =
      ∑ a, d.mass a * ((U a * ‖(d.B *ᵥ z) a‖) ^ 2 / d.mass a) ^ 2 :=
        Finset.sum_congr rfl fun a _ => by field_simp [(hc a).ne']
    _ ≤ ∑ a, d.mass a * (T * (P a + Q a)) ^ 2 := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (sq_nonneg _) (hc a).le)
          (hrowU a) 2) (hc a).le
    _ ≤ ∑ a, d.mass a * (T ^ 2 * (2 * (P a ^ 2 + Q a ^ 2))) := Finset.sum_le_sum fun a _ => by
        refine mul_le_mul_of_nonneg_left ?_ (hc a).le
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (P a - Q a)]) (sq_nonneg _)
    _ = 2 * T ^ 2 * ((∑ a, d.mass a * P a ^ 2) + ∑ a, d.mass a * Q a ^ 2) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ ≤ 2 * T ^ 2 * (F + Mω * MU * F) :=
        mul_le_mul_of_nonneg_left (add_le_add hPsum hQsum) (by positivity)
    _ = 8 * (R * K ^ 2 / d.m) ^ 2 * (1 + Mω * MU) * F := by rw [hT]; ring


/-- `∑_I ∑_{a ∈ I} F_a = ∑_a F_a`. -/
private theorem wout_fiber (G : Spatial.CellGrid l) (F : Site l → ℝ) :
    ∑ I, ∑ a ∈ cellSet G I, F a = ∑ a, F a :=
  Finset.sum_fiberwise Finset.univ G.cell F

/-- `∑_I ‖1_I f‖₄⁴ = ‖f‖₄⁴`. -/
private theorem wout_N4_fiber {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (G : Spatial.CellGrid l)
    (f : Site l → ℝ) :
    ∑ I, feedback_N4 c (fun a => if a ∈ cellSet G I then f a else 0) ^ 4 = feedback_N4 c f ^ 4 := by
  simp only [wout_N4_pow hc]
  rw [← wout_fiber G]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ cellSet G I)]
  have h0 : ∑ a ∈ Finset.univ.filter (fun a => a ∉ cellSet G I),
      (if a ∈ cellSet G I then f a else 0) ^ 4 / c a = 0 :=
    Finset.sum_eq_zero fun a ha => by
      simp [(Finset.mem_filter.1 ha).2]
  rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact Finset.sum_congr rfl fun a ha => by simp [ha]

/-- On a set where `u ≥ μ > 0`: `‖1_S φz‖_{4/3} ≤ ‖1_S φ‖_{L²(c)} μ⁻¹ ‖1_S uz‖₄`. -/
private theorem wout_cell_holder {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (S : Finset (Site l))
    (φ z : Site l → ℂ) (u : Site l → ℝ) {μ : ℝ} (hμ : 0 < μ) (hu : ∀ a ∈ S, μ ≤ u a) :
    wNorm (4 / 3) c (restrictTo S (fun a => φ a * z a)) ≤
      Real.sqrt (∑ a ∈ S, c a * ‖φ a‖ ^ 2) *
        (μ⁻¹ * feedback_N4 c (fun a => if a ∈ S then u a * ‖z a‖ else 0)) := by
  have e : restrictTo S (fun a => φ a * z a) = fun a => restrictTo S φ a * restrictTo S z a := by
    funext a
    simp only [restrictTo]
    split_ifs <;> simp
  rw [e]
  refine (wout_holder43 hc _ _).trans ?_
  have e2 : ∑ a, c a * ‖restrictTo S φ a‖ ^ 2 = ∑ a ∈ S, c a * ‖φ a‖ ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
    have h0 : ∑ a ∈ Finset.univ.filter (fun a => a ∉ S), c a * ‖restrictTo S φ a‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun a ha => by
        simp [restrictTo, (Finset.mem_filter.1 ha).2]
    rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_congr rfl fun a ha => by simp [restrictTo, ha]
  rw [e2]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [wout_wNorm4, ← wout_N4_smul hc _ (inv_nonneg.2 hμ.le)]
  refine wout_N4_mono hc fun a => ?_
  rw [abs_of_nonneg (norm_nonneg _)]
  by_cases ha : a ∈ S
  · simp only [restrictTo, ha, ite_true]
    rw [← mul_assoc]
    have h1 : 1 ≤ μ⁻¹ * u a := by
      rw [inv_mul_eq_div, one_le_div hμ]
      exact hu a ha
    nlinarith [norm_nonneg (z a)]
  · simp [restrictTo, ha]

/-- `∑_{I} E_I² = ‖φ‖²_{L²(c)}` for the cell norms `E_I = ‖1_I φ‖_{L²(c)}`. -/
private theorem wout_E_sum {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (G : Spatial.CellGrid l)
    (φ : Site l → ℂ) :
    ∑ I, Real.sqrt (∑ a ∈ cellSet G I, c a * ‖φ a‖ ^ 2) ^ 2 = ∑ a, c a * ‖φ a‖ ^ 2 := by
  rw [← wout_fiber G]
  exact Finset.sum_congr rfl fun I _ => Real.sq_sqrt (Finset.sum_nonneg fun a _ =>
    mul_nonneg (hc a).le (sq_nonneg _))


/-- (7.13) [eq-A8-8-289] at a state with the bounds (7.2) on a comparable grid, for `g = φz`
and an order `m ∈ 𝓜`: the split (7.12) [eq:probe-split] of `(d_m αρ_{yB})^m` against the cells
gives the main term `(3/2) L(s) (C_c + 1) ‖φ‖_{L²(c)} ‖Uz‖₄` (packing (7.9)) and a remainder of
order `A(s)² T³ ‖φ‖_{L²(c)} ‖Uz‖₄` with `L(s) ≤ T^k A(s)²`. -/
private theorem wout_conj3 (sc : Schedule) {δ Amin : ℝ} (hv : sc.Valid δ Amin)
    (d : RespData l) {s f : ℝ} (hsf : s ≤ f) (G : Spatial.CellGrid l) {κm κp : ℝ} (hκp : 0 ≤ κp)
    (hh : 0 < d.h) (hG : G.Comparable κm κp (1 / Real.sqrt d.h)) (hc : ∀ a, 0 < d.mass a)
    {Cc : ℝ} (hCc1 : 1 ≤ Cc) (hCc : ∀ I, ∑ a ∈ cellSet G I, d.mass a ≤ Cc)
    {B : Finset (Site l)} (hB : B.Nonempty) (hMB : MatrixBounds sc d s G) {Φ P120 : ℝ}
    (hΦ : ∀ y, ∑ I, 1 / (1 + rhoSet d (cellSet G I) y) ^ 3 ≤ Φ)
    (hP120 : ∀ xI : Fin G.k₁ × Fin G.k₂ → Site l, (∀ I, G.cell (xI I) = I) →
      ∑ I, 1 / (1 + Real.exp ((s - f) / 4) * rhoSet d B (xI I)) ^ 120 ≤
        P120 * (Real.exp ((s - f) / 4) ^ 4)⁻¹)
    (z φ : Site l → ℂ) {e CH : ℝ} (he : 0 ≤ e) (hφ : ∑ a, d.mass a * ‖φ a‖ ^ 2 ≤ e ^ 2)
    (hCH : feedback_N4 d.mass (fun a => Uw sc d s f B a * ‖z a‖) ≤ CH)
    {m : ℕ} (hm : m ∈ sc.orders) {Cm : ℝ} (hCm0 : 0 ≤ Cm)
    (hCm : ∀ a t tI : ℝ, 0 ≤ a → 0 ≤ tI → 0 ≤ t → t ≤ a + tI + max 1 δ * κp →
      t ^ m ≤ 3 / 2 * a ^ m + Cm * (1 + tI) ^ m)
    {T : ℝ} (hT1 : 1 ≤ T) (hLT : sc.Lfun s ≤ T ^ sc.k * sc.A s ^ 2) :
    feedback_N4 d.mass (fun y => (sc.dw m s * Real.exp ((s - f) / 4) * rhoSet d B y) ^ m *
        ‖(d.C *ᵥ fun a => φ a * z a) y‖) ≤
      3 / 2 * sc.Lfun s * (Cc + 1) * max 1 (2 ^ 120 * P120) * e * CH +
        Cm * 2 ^ m * max 1 (Φ ^ 3) * ((1 + 1 / δ) ^ 3 * (Cc + 2)) * (sc.A s ^ 2 * T ^ 3) *
          e * CH := by
  simp only [one_div] at hΦ hP120
  obtain ⟨hord, -, hkmem, hdw, hk600, hδ, hdk, hA1, hl0, -⟩ := wout_sched hv
  set k := sc.k with hkdef
  set α := Real.exp ((s - f) / 4) with hα
  have hα0 : 0 < α := Real.exp_pos _
  have hα1 : α ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set A := sc.A s with hAdef
  have hA : 1 ≤ A := hA1 s
  set L := sc.Lfun s with hL
  have hL0 : 0 ≤ L := mul_nonneg hl0.le (Real.rpow_nonneg (zero_le_one.trans hA) _)
  set U := Uw sc d s f B with hUdef
  set ρI : Fin G.k₁ × Fin G.k₂ → Site l → ℝ := fun I y => rhoSet d (cellSet G I) y with hρI
  have hρI0 : ∀ I y, 0 ≤ ρI I y := fun I y => wout_rhoSet_nonneg d _ y
  have hd : ∀ m ∈ sc.orders, 0 ≤ sc.dw m s := fun m hm => (hdw m hm s).1.le
  have hm1 : 1 ≤ m := by rcases hord m hm with h | h <;> omega
  have hU1 : ∀ y, 1 ≤ U y := fun y => by
    rw [hUdef, wout_Uw_eq]
    linarith [wout_w_nonneg sc s hd (mul_nonneg hα0.le (wout_rhoSet_nonneg d B y))]
  have hrep : ∀ I, ∃ x ∈ cellSet G I, ∀ y ∈ cellSet G I, U x ≤ U y := fun I =>
    Finset.exists_min_image _ U (wout_cell_nonempty G hG I)
  choose xI hxI hxImin using hrep
  have hxIc : ∀ I, G.cell (xI I) = I := fun I => (Finset.mem_filter.1 (hxI I)).2
  set UI : Fin G.k₁ × Fin G.k₂ → ℝ := fun I => U (xI I) with hUI
  have hUI0 : ∀ I, 0 < UI I := fun I => zero_lt_one.trans_le (hU1 _)
  set g : Site l → ℂ := fun a => φ a * z a with hg
  set E : Fin G.k₁ × Fin G.k₂ → ℝ := fun I =>
    Real.sqrt (∑ a ∈ cellSet G I, d.mass a * ‖φ a‖ ^ 2) with hE
  set NI : Fin G.k₁ × Fin G.k₂ → ℝ := fun I =>
    feedback_N4 d.mass (fun a => if a ∈ cellSet G I then U a * ‖z a‖ else 0) with hNI
  have hE0 : ∀ I, 0 ≤ E I := fun I => Real.sqrt_nonneg _
  have hNI0 : ∀ I, 0 ≤ NI I := fun I => wout_N4_nonneg hc _
  have hEsum : ∑ I, E I ^ 2 ≤ e ^ 2 := by
    rw [hE, wout_E_sum hc G φ]
    exact hφ
  have hCH0 : 0 ≤ CH := (wout_N4_nonneg hc _).trans hCH
  have hNsum : ∑ I, NI I ^ 4 ≤ CH ^ 4 := by
    rw [hNI, wout_N4_fiber hc G]
    exact pow_le_pow_left₀ (wout_N4_nonneg hc _) hCH 4
  have hg43 : ∀ I, wNorm (4 / 3) d.mass (restrictTo (cellSet G I) g) ≤
      E I * ((UI I)⁻¹ * NI I) := fun I =>
    wout_cell_holder hc _ φ z U (hUI0 I) fun a ha => hxImin I a ha
  have hCmem : d.C ∈ ({d.C, d.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)) := Set.mem_insert _ _
  -- the split (7.12) against a cell
  set W : Site l → ℝ := fun y => sc.dw m s * α * rhoSet d B y with hW
  have hdm := hdw m hm s
  have hDα0 : 0 ≤ sc.dw m s * α := mul_nonneg hdm.1.le hα0.le
  have hDα1 : sc.dw m s * α ≤ max 1 δ :=
    (mul_le_of_le_one_right hdm.1.le hα1).trans hdm.2
  have hW0 : ∀ y, 0 ≤ W y := fun y => mul_nonneg hDα0 (wout_rhoSet_nonneg d B y)
  have hWsplit : ∀ I y, W y ^ m ≤
      3 / 2 * (α * (sc.dw m s * ρI I y) ^ m) + Cm * 2 ^ m * UI I := fun I y => by
    obtain ⟨a', ha', e'⟩ := wout_rhoSet_attained d (wout_cell_nonempty G hG I) y
    have h1 : rhoSet d B y ≤ d.rho y a' + rhoSet d B a' := wout_rhoSet_lip d hB a' y
    have h2 : rhoSet d B a' ≤ d.rho a' (xI I) + rhoSet d B (xI I) :=
      wout_rhoSet_lip d hB (xI I) a'
    have h3 : d.rho a' (xI I) ≤ κp :=
      wout_cell_diam d G hh hG (by rw [(Finset.mem_filter.1 ha').2, hxIc I])
    have hρ : rhoSet d B y ≤ ρI I y + κp + rhoSet d B (xI I) := by
      have : ρI I y = d.rho y a' := e'
      linarith
    set tI := sc.dw m s * α * rhoSet d B (xI I) with htI
    have htI0 : 0 ≤ tI := mul_nonneg hDα0 (wout_rhoSet_nonneg d B _)
    have hW' : W y ≤ sc.dw m s * α * ρI I y + tI + max 1 δ * κp := by
      have h4 := mul_le_mul_of_nonneg_left hρ hDα0
      have h5 : sc.dw m s * α * κp ≤ max 1 δ * κp := mul_le_mul_of_nonneg_right hDα1 hκp
      have e5 : W y = sc.dw m s * α * rhoSet d B y := rfl
      nlinarith
    have hs := hCm _ (W y) tI (mul_nonneg hDα0 (hρI0 I y)) htI0 (hW0 y) hW'
    have ha : (sc.dw m s * α * ρI I y) ^ m ≤ α * (sc.dw m s * ρI I y) ^ m := by
      rw [show sc.dw m s * α * ρI I y = α * (sc.dw m s * ρI I y) by ring, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hα0.le hα1 (by omega))
        (pow_nonneg (mul_nonneg hdm.1.le (hρI0 I y)) _)
    have ht : (1 + tI) ^ m ≤ 2 ^ m * UI I := by
      have h5 := wout_add_pow zero_le_one htI0 m
      have h6 : 1 + tI ^ m ≤ UI I := by
        have eU : UI I = 1 + feedback_w sc s (α * rhoSet d B (xI I)) := by
          rw [hUI, hUdef]
          exact wout_Uw_eq sc d s f B (xI I)
        rw [eU]
        unfold feedback_w
        have h7 := Finset.single_le_sum
          (f := fun m' => (sc.dw m' s * (α * rhoSet d B (xI I))) ^ m')
          (fun m' hm' => pow_nonneg (mul_nonneg (hd m' hm') (mul_nonneg hα0.le
            (wout_rhoSet_nonneg d B _))) _) hm
        have h8 : 0 ≤ (α * rhoSet d B (xI I)) ^ 30 :=
          pow_nonneg (mul_nonneg hα0.le (wout_rhoSet_nonneg d B _)) _
        have e9 : tI = sc.dw m s * (α * rhoSet d B (xI I)) := by rw [htI]; ring
        rw [e9]
        linarith
      rw [one_pow] at h5
      exact h5.trans (mul_le_mul_of_nonneg_left h6 (by positivity))
    calc W y ^ m ≤ 3 / 2 * (sc.dw m s * α * ρI I y) ^ m + Cm * (1 + tI) ^ m := hs
      _ ≤ 3 / 2 * (α * (sc.dw m s * ρI I y) ^ m) + Cm * (2 ^ m * UI I) :=
          add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num))
            (mul_le_mul_of_nonneg_left ht hCm0)
      _ = _ := by ring
  -- the pointwise split of the output
  set n : Fin G.k₁ × Fin G.k₂ → Site l → ℝ := fun I y =>
    ‖(d.C *ᵥ restrictTo (cellSet G I) g) y‖ with hn
  have hn0 : ∀ I y, 0 ≤ n I y := fun I y => norm_nonneg _
  have hpt : ∀ y, |W y ^ m * ‖(d.C *ᵥ g) y‖| ≤
      3 / 2 * α * (∑ I, (sc.dw m s * ρI I y) ^ m * n I y) +
        Cm * 2 ^ m * (∑ I, UI I * n I y) := fun y => by
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg (hW0 y) m) (norm_nonneg _))]
    have h1 : ‖(d.C *ᵥ g) y‖ ≤ ∑ I, n I y := by
      rw [wout_mulVec_cells G d.C g y]
      exact norm_sum_le _ _
    calc W y ^ m * ‖(d.C *ᵥ g) y‖ ≤ W y ^ m * ∑ I, n I y :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg (hW0 y) m)
      _ = ∑ I, W y ^ m * n I y := Finset.mul_sum _ _ _
      _ ≤ ∑ I, (3 / 2 * (α * (sc.dw m s * ρI I y) ^ m) + Cm * 2 ^ m * UI I) * n I y :=
          Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_right (hWsplit I y) (hn0 I y)
      _ = _ := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun I _ => by ring
  -- the main term
  have hUI4 : ∑ I, ((UI I)⁻¹) ^ 4 ≤ 2 ^ 120 * (P120 * (α ^ 4)⁻¹) := by
    calc ∑ I, ((UI I)⁻¹) ^ 4 ≤ ∑ I, 2 ^ 120 * ((1 + α * rhoSet d B (xI I)) ^ 120)⁻¹ :=
          Finset.sum_le_sum fun I _ => by
            rw [inv_pow]
            exact wout_U_low sc d s f B hd (xI I) 4
      _ = 2 ^ 120 * ∑ I, ((1 + α * rhoSet d B (xI I)) ^ 120)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ 2 ^ 120 * (P120 * (α ^ 4)⁻¹) :=
          mul_le_mul_of_nonneg_left (hP120 xI hxIc) (by positivity)
  have hmain : feedback_N4 d.mass (fun y => ∑ I, (sc.dw m s * ρI I y) ^ m * n I y) ≤
      L * (Cc + 1) * (max 1 (2 ^ 120 * P120) * (α⁻¹ * (e * CH))) := by
    refine (wout_N4_sum hc _ _).trans ?_
    have hcell : ∀ I, feedback_N4 d.mass (fun y => (sc.dw m s * ρI I y) ^ m * n I y) ≤
        L * (Cc + 1) * (E I * NI I * (UI I)⁻¹) := fun I => by
      have h := (hMB.2 d.C hCmem).2 I g m hm
      rw [wout_wNorm4] at h
      calc feedback_N4 d.mass (fun y => (sc.dw m s * ρI I y) ^ m * n I y)
          = feedback_N4 d.mass (fun y => ‖(((sc.dw m s * rhoSet d (cellSet G I) y) ^ m : ℝ) : ℂ) *
              (d.C *ᵥ restrictTo (cellSet G I) g) y‖) := by
            congr 1
            funext y
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (pow_nonneg (mul_nonneg hdm.1.le (hρI0 I y)) m)]
        _ ≤ L * sc.Lam d.mass s (restrictTo (cellSet G I) g) := h
        _ ≤ L * ((Cc + 1) * wNorm (4 / 3) d.mass (restrictTo (cellSet G I) g)) :=
            mul_le_mul_of_nonneg_left (wout_Lam_le sc s hc _ hCc1 (hCc I) hA g) hL0
        _ ≤ L * ((Cc + 1) * (E I * ((UI I)⁻¹ * NI I))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg43 I) (by positivity)) hL0
        _ = L * (Cc + 1) * (E I * NI I * (UI I)⁻¹) := by ring
    refine (Finset.sum_le_sum fun I _ => hcell I).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := wout_cs4 Finset.univ E NI fun I => (UI I)⁻¹
    have hE2 : 0 ≤ ∑ I, E I ^ 2 := Finset.sum_nonneg fun I _ => sq_nonneg _
    have hN4 : 0 ≤ ∑ I, NI I ^ 4 := Finset.sum_nonneg fun I _ => by positivity
    have hb4 : 0 ≤ ∑ I, ((UI I)⁻¹) ^ 4 := Finset.sum_nonneg fun I _ => by positivity
    have h4 : (∑ I, E I * NI I * (UI I)⁻¹) ^ 4 ≤
        (2 ^ 120 * P120) * (α⁻¹ * (e * CH)) ^ 4 := by
      refine h1.trans ?_
      calc (∑ I, E I ^ 2) ^ 2 * (∑ I, NI I ^ 4) * ∑ I, ((UI I)⁻¹) ^ 4 ≤
          (e ^ 2) ^ 2 * CH ^ 4 * (2 ^ 120 * (P120 * (α ^ 4)⁻¹)) :=
            mul_le_mul (mul_le_mul (pow_le_pow_left₀ hE2 hEsum 2) hNsum hN4 (by positivity))
              hUI4 hb4 (by positivity)
        _ = (2 ^ 120 * P120) * (α⁻¹ * (e * CH)) ^ 4 := by ring
    exact wout_root4 (by positivity) h4
  -- the remainder: Schur with `φ_I = (1 + ρ_{yI})^{−3}`, `ψ_I = (1 + r)³(1 + (ρ_{yI}/r)^k)`
  set r : ℝ := T / δ with hr
  have hr0 : 0 < r := div_pos (zero_lt_one.trans_le hT1) hδ
  have hTk : 0 < T ^ k := pow_pos (zero_lt_one.trans_le hT1) k
  set ψ : Fin G.k₁ × Fin G.k₂ → Site l → ℝ := fun I y =>
    (1 + r) ^ 3 * (1 + (T ^ k)⁻¹ * (δ * ρI I y) ^ k) with hψdef
  have hφ0 : ∀ I y, 0 ≤ ((1 + ρI I y) ^ 3)⁻¹ := fun I y => inv_nonneg.2 (by
    have := hρI0 I y; positivity)
  have hφ1 : ∀ I y, ((1 + ρI I y) ^ 3)⁻¹ ≤ 1 := fun I y =>
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [hρI0 I y]))
  have hψ0 : ∀ I y, 0 ≤ ψ I y := fun I y => by have := hρI0 I y; positivity
  have hψ : ∀ I y, 1 ≤ ((1 + ρI I y) ^ 3)⁻¹ * ψ I y := fun I y => by
    have h := wout_phipsi (hρI0 I y) hr0 (by omega : 3 ≤ k)
    have e : (ρI I y / r) ^ k = (T ^ k)⁻¹ * (δ * ρI I y) ^ k := by
      rw [hr, div_div_eq_mul_div, div_pow, mul_comm (ρI I y) δ, div_eq_inv_mul]
    have hp : 0 < (1 + ρI I y) ^ 3 := by have := hρI0 I y; positivity
    rw [← div_eq_inv_mul, le_div_iff₀ hp, one_mul, hψdef]
    rw [e] at h
    exact h
  have hΦ0 : 0 ≤ Φ := (Finset.sum_nonneg fun I _ => hφ0 I (0, 0)).trans (hΦ (0, 0))
  have hr3 : (1 + r) ^ 3 ≤ (1 + 1 / δ) ^ 3 * T ^ 3 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    rw [hr]
    have : T / δ = 1 / δ * T := by ring
    nlinarith [one_div_pos.2 hδ]
  set K : ℝ := (1 + 1 / δ) ^ 3 * (Cc + 2) * (A ^ 2 * T ^ 3) with hK
  have hK0 : 0 ≤ K := by positivity
  have hnψ : ∀ I, feedback_N4 d.mass (fun y => ψ I y * (UI I * n I y)) ≤ K * (E I * NI I) :=
    fun I => by
      set W43 := wNorm (4 / 3) d.mass (restrictTo (cellSet G I) g) with hW43
      have hW430 : 0 ≤ W43 := wout_wNorm_nonneg hc _ _
      have e : (fun y => ψ I y * (UI I * n I y)) = fun y =>
          (UI I * (1 + r) ^ 3) * (n I y + (T ^ k)⁻¹ * ((δ * ρI I y) ^ k * n I y)) := by
        funext y
        rw [hψdef]
        ring
      have hglob : feedback_N4 d.mass (n I) ≤ A ^ 2 * W43 := by
        rw [← wout_wNorm4]
        exact (hMB.2 d.C hCmem).1 _
      have hk : feedback_N4 d.mass (fun y => (δ * ρI I y) ^ k * n I y) ≤ L * ((Cc + 1) * W43) := by
        have h := (hMB.2 d.C hCmem).2 I g k hkmem
        rw [wout_wNorm4, hdk s] at h
        calc feedback_N4 d.mass (fun y => (δ * ρI I y) ^ k * n I y)
            = feedback_N4 d.mass (fun y => ‖(((δ * rhoSet d (cellSet G I) y) ^ k : ℝ) : ℂ) *
                (d.C *ᵥ restrictTo (cellSet G I) g) y‖) := by
              congr 1
              funext y
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (pow_nonneg (mul_nonneg hδ.le (hρI0 I y)) k)]
          _ ≤ L * sc.Lam d.mass s (restrictTo (cellSet G I) g) := h
          _ ≤ L * ((Cc + 1) * W43) :=
              mul_le_mul_of_nonneg_left (wout_Lam_le sc s hc _ hCc1 (hCc I) hA g) hL0
      have hTL : (T ^ k)⁻¹ * L ≤ A ^ 2 := by
        rw [inv_mul_le_iff₀ hTk]
        exact hLT
      rw [e, wout_N4_smul hc _ (by have := hUI0 I; positivity)]
      have h2 : feedback_N4 d.mass (fun y => n I y + (T ^ k)⁻¹ * ((δ * ρI I y) ^ k * n I y)) ≤
          A ^ 2 * W43 + (T ^ k)⁻¹ * (L * ((Cc + 1) * W43)) := by
        refine (wout_N4_add hc _ _).trans (add_le_add hglob ?_)
        rw [wout_N4_smul hc _ (inv_nonneg.2 hTk.le)]
        exact mul_le_mul_of_nonneg_left hk (inv_nonneg.2 hTk.le)
      have h3 : A ^ 2 * W43 + (T ^ k)⁻¹ * (L * ((Cc + 1) * W43)) ≤ A ^ 2 * (Cc + 2) * W43 := by
        have := mul_le_mul_of_nonneg_right hTL (by positivity : 0 ≤ (Cc + 1) * W43)
        nlinarith
      have h4 : UI I * W43 ≤ E I * NI I := by
        have h := mul_le_mul_of_nonneg_left (hg43 I) (hUI0 I).le
        calc UI I * W43 ≤ UI I * (E I * ((UI I)⁻¹ * NI I)) := h
          _ = E I * NI I := by field_simp [(hUI0 I).ne']
      calc UI I * (1 + r) ^ 3 * feedback_N4 d.mass
            (fun y => n I y + (T ^ k)⁻¹ * ((δ * ρI I y) ^ k * n I y))
          ≤ UI I * (1 + r) ^ 3 * (A ^ 2 * (Cc + 2) * W43) :=
            mul_le_mul_of_nonneg_left (h2.trans h3) (by have := hUI0 I; positivity)
        _ = (1 + r) ^ 3 * (A ^ 2 * (Cc + 2)) * (UI I * W43) := by ring
        _ ≤ ((1 + 1 / δ) ^ 3 * T ^ 3) * (A ^ 2 * (Cc + 2)) * (E I * NI I) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hr3 (by positivity)) h4
              (by have := hUI0 I; positivity) (by positivity)
        _ = K * (E I * NI I) := by rw [hK]; ring
  set Y : ℝ := max 1 (Φ ^ 3) * K * e * CH with hY
  have hY0 : 0 ≤ Y := by positivity
  have hY4 : Φ ^ 3 * ∑ I, feedback_N4 d.mass (fun y => ψ I y * (UI I * n I y)) ^ 4 ≤ Y ^ 4 := by
    have h1 : ∑ I, feedback_N4 d.mass (fun y => ψ I y * (UI I * n I y)) ^ 4 ≤
        K ^ 4 * ((e ^ 2) ^ 2 * CH ^ 4) := by
      calc ∑ I, feedback_N4 d.mass (fun y => ψ I y * (UI I * n I y)) ^ 4
          ≤ ∑ I, (K * (E I * NI I)) ^ 4 :=
            Finset.sum_le_sum fun I _ => pow_le_pow_left₀ (wout_N4_nonneg hc _) (hnψ I) 4
        _ = K ^ 4 * ∑ I, (E I ^ 2) ^ 2 * NI I ^ 4 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun I _ => by ring
        _ ≤ K ^ 4 * ∑ I, (e ^ 2) ^ 2 * NI I ^ 4 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ => ?_) (by positivity)
            refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) ?_ 2)
              (by have := hNI0 I; positivity)
            exact (Finset.single_le_sum (f := fun I => E I ^ 2) (fun I _ => sq_nonneg _)
              (Finset.mem_univ I)).trans hEsum
        _ ≤ K ^ 4 * ((e ^ 2) ^ 2 * CH ^ 4) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNsum (by positivity))
              (by positivity)
    have hmax : Φ ^ 3 ≤ max 1 (Φ ^ 3) ^ 4 :=
      (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by norm_num))
    calc Φ ^ 3 * ∑ I, feedback_N4 d.mass (fun y => ψ I y * (UI I * n I y)) ^ 4
        ≤ Φ ^ 3 * (K ^ 4 * ((e ^ 2) ^ 2 * CH ^ 4)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ max 1 (Φ ^ 3) ^ 4 * (K ^ 4 * ((e ^ 2) ^ 2 * CH ^ 4)) :=
          mul_le_mul_of_nonneg_right hmax (by positivity)
      _ = Y ^ 4 := by rw [hY]; ring
  have hrem : feedback_N4 d.mass (fun y => ∑ I, UI I * n I y) ≤ Y :=
    wout_schur hc (fun I y => ((1 + ρI I y) ^ 3)⁻¹) ψ (fun I y => UI I * n I y) hφ0 hφ1 hΦ
      (fun I y => mul_nonneg (hUI0 I).le (hn0 I y)) hψ hψ0 hY0 hY4
  -- assembly
  calc feedback_N4 d.mass (fun y => (sc.dw m s * Real.exp ((s - f) / 4) * rhoSet d B y) ^ m *
        ‖(d.C *ᵥ fun a => φ a * z a) y‖)
      ≤ feedback_N4 d.mass (fun y => 3 / 2 * α * (∑ I, (sc.dw m s * ρI I y) ^ m * n I y) +
          Cm * 2 ^ m * (∑ I, UI I * n I y)) := wout_N4_mono hc hpt
    _ ≤ 3 / 2 * α * feedback_N4 d.mass (fun y => ∑ I, (sc.dw m s * ρI I y) ^ m * n I y) +
          Cm * 2 ^ m * feedback_N4 d.mass (fun y => ∑ I, UI I * n I y) := by
        refine (wout_N4_add hc _ _).trans (le_of_eq ?_)
        rw [wout_N4_smul hc _ (by positivity), wout_N4_smul hc _ (by positivity)]
    _ ≤ 3 / 2 * α * (L * (Cc + 1) * (max 1 (2 ^ 120 * P120) * (α⁻¹ * (e * CH)))) +
          Cm * 2 ^ m * Y :=
        add_le_add (mul_le_mul_of_nonneg_left hmain (by positivity))
          (mul_le_mul_of_nonneg_left hrem (by positivity))
    _ = _ := by
        rw [hY, hK]
        field_simp


/-- The white bound in dual form: if `∑_j |⟨f, ξ(j)⟩_c|² ≤ ‖f‖²_{L²(c)}/M` for all `f`, then
`‖∑_j θ_j ξ(j)‖²_{L²(c)} ≤ 1/M` for a unit real `θ`. -/
private theorem wout_Xi (d : RespData l) (hc : ∀ a, 0 < d.mass a) {M : ℝ} (hM : 0 < M)
    (hW : ∀ f : Site l → ℂ, ∑ j, ‖∑ a, (d.mass a : ℂ) * f a * d.ξ j a‖ ^ 2 ≤
      (∑ a, d.mass a * ‖f a‖ ^ 2) / M)
    (θ : Site l → ℝ) (hθ : ∑ j, θ j ^ 2 = 1) :
    ∑ a, d.mass a * ‖∑ j, (θ j : ℂ) * d.ξ j a‖ ^ 2 ≤ 1 / M := by
  set Ξ : Site l → ℂ := fun a => ∑ j, (θ j : ℂ) * d.ξ j a with hΞ
  set S := ∑ a, d.mass a * ‖Ξ a‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _)
  set w : Site l → ℂ := fun j => ∑ a, (d.mass a : ℂ) * starRingEnd ℂ (Ξ a) * d.ξ j a with hw
  have hsum : ∑ j, (θ j : ℂ) * w j = (S : ℂ) := by
    rw [hS, Complex.ofReal_sum]
    simp only [hw, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : ∑ j, (θ j : ℂ) * ((d.mass a : ℂ) * starRingEnd ℂ (Ξ a) * d.ξ j a) =
        (d.mass a : ℂ) * (starRingEnd ℂ (Ξ a) * Ξ a) := by
      rw [hΞ, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
  have hW' := hW fun a => starRingEnd ℂ (Ξ a)
  simp only [Complex.norm_conj] at hW'
  have h1 : S ≤ ∑ j, |θ j| * ‖w j‖ := by
    have : S = ‖(S : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS0]
    rw [this, ← hsum]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : (∑ j, |θ j| * ‖w j‖) ^ 2 ≤ (∑ j, |θ j| ^ 2) * ∑ j, ‖w j‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  simp only [sq_abs, hθ, one_mul] at h2
  have h3 : S ^ 2 ≤ S / M :=
    (pow_le_pow_left₀ hS0 h1 2).trans (h2.trans hW')
  rcases hS0.lt_or_eq with hpos | hzero
  · have h4 : S ≤ 1 / M := by
      rw [div_eq_mul_one_div] at h3
      nlinarith [one_div_pos.2 hM]
    exact h4
  · rw [← hzero]
    exact (one_div_pos.2 hM).le


/-- `∑_a c_a ρ_{ab}^{2n} D_{ab}² ≤ J_n` (symmetric kernel). -/
private theorem wout_Jcol (d : RespData l) (hDs : ∀ a b, d.D a b = d.D b a) (n : ℕ)
    (b : Site l) : ∑ a, d.mass a * d.rho a b ^ (2 * n) * d.D a b ^ 2 ≤ d.J n := by
  refine le_ciSup_of_le (Finite.bddAbove_range _) b (le_of_eq ?_)
  exact Finset.sum_congr rfl fun a _ => by rw [wout_rho_comm d a b, hDs a b]

/-- The moment `∑_a c_a D_ab² w(αρ_ab)⁴ ≤ 128 α^{120}(K₆₀ + 8)` from (7.1) and `J₆₀ ≤ K₆₀`. -/
private theorem wout_Momega (sc : Schedule) {δ Amin : ℝ} (hv : sc.Valid δ Amin)
    (d : RespData l) (s : ℝ) (hc : ∀ a, 0 < d.mass a)
    (hDs : ∀ a b, d.D a b = d.D b a) {K60 : ℝ} (hJ60 : d.J 60 ≤ K60)
    (hMB1 : ∀ m ∈ sc.orders, sc.dw m s ^ (4 * m) * d.J (2 * m) ≤ 4) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (b : Site l) :
    ∑ a, d.mass a * d.D a b ^ 2 * feedback_w sc s (α * d.rho a b) ^ 4 ≤
      128 * α ^ 120 * (K60 + 8) := by
  obtain ⟨hord, hcard, -, hdw, hk600, -⟩ := wout_sched hv
  have hd : ∀ m ∈ sc.orders, 0 ≤ sc.dw m s := fun m hm => (hdw m hm s).1.le
  have h30 : ∀ m ∈ sc.orders, 30 ≤ m := fun m hm => by rcases hord m hm with h | h <;> omega
  have hpt : ∀ a, feedback_w sc s (α * d.rho a b) ^ 4 ≤ α ^ 120 *
      (128 * (d.rho a b ^ 120 + ∑ m ∈ sc.orders, (sc.dw m s * d.rho a b) ^ (4 * m))) := fun a => by
    have hρ := feedback_rho_nonneg d a b
    have h1 := wout_w_scale sc s hd h30 hα0 hα1 hρ
    have h2 := pow_le_pow_left₀ (wout_w_nonneg sc s hd (mul_nonneg hα0 hρ)) h1 4
    have h3 := wout_w_pow4 sc s hd hcard hρ
    calc _ ≤ (α ^ 30 * feedback_w sc s (d.rho a b)) ^ 4 := h2
      _ = α ^ 120 * feedback_w sc s (d.rho a b) ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hJm : ∀ m ∈ sc.orders,
      ∑ a, d.mass a * d.D a b ^ 2 * (sc.dw m s * d.rho a b) ^ (4 * m) ≤ 4 := fun m hm => by
    have h := wout_Jcol d hDs (2 * m) b
    have e : ∑ a, d.mass a * d.D a b ^ 2 * (sc.dw m s * d.rho a b) ^ (4 * m) =
        sc.dw m s ^ (4 * m) * ∑ a, d.mass a * d.rho a b ^ (2 * (2 * m)) * d.D a b ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show 2 * (2 * m) = 4 * m by ring, mul_pow]
      ring
    rw [e]
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg (hd m hm) _)).trans (hMB1 m hm)
  have h60 : ∑ a, d.mass a * d.D a b ^ 2 * d.rho a b ^ 120 ≤ K60 := by
    refine le_trans (le_of_eq ?_) ((wout_Jcol d hDs 60 b).trans hJ60)
    exact Finset.sum_congr rfl fun a _ => by ring
  have hw0 : ∀ a, 0 ≤ d.mass a * d.D a b ^ 2 := fun a => mul_nonneg (hc a).le (sq_nonneg _)
  calc ∑ a, d.mass a * d.D a b ^ 2 * feedback_w sc s (α * d.rho a b) ^ 4
      ≤ ∑ a, d.mass a * d.D a b ^ 2 * (α ^ 120 *
          (128 * (d.rho a b ^ 120 + ∑ m ∈ sc.orders, (sc.dw m s * d.rho a b) ^ (4 * m)))) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpt a) (hw0 a)
    _ = ∑ a, (128 * α ^ 120 * (d.mass a * d.D a b ^ 2 * d.rho a b ^ 120) + 128 * α ^ 120 *
          ∑ m ∈ sc.orders, d.mass a * d.D a b ^ 2 * (sc.dw m s * d.rho a b) ^ (4 * m)) :=
        Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum]; ring
    _ = 128 * α ^ 120 * ((∑ a, d.mass a * d.D a b ^ 2 * d.rho a b ^ 120) +
          ∑ m ∈ sc.orders, ∑ a, d.mass a * d.D a b ^ 2 * (sc.dw m s * d.rho a b) ^ (4 * m)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_comm (s := Finset.univ), mul_add]
    _ ≤ 128 * α ^ 120 * (K60 + 2 * 4) := by
        refine mul_le_mul_of_nonneg_left (add_le_add h60 ?_) (by positivity)
        refine (Finset.sum_le_card_nsmul _ _ 4 hJm).trans ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
    _ = 128 * α ^ 120 * (K60 + 8) := by norm_num

/-- `∑_b c_b U_b^{−4} ≤ 2^{120} C_c P₁₂₀ α^{−4}` from the cell masses and the packing (7.9). -/
private theorem wout_MU (sc : Schedule) (d : RespData l) (s f : ℝ) (hc : ∀ a, 0 < d.mass a)
    (G : Spatial.CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ) {Cc : ℝ}
    (hCc : ∀ I, ∑ a ∈ cellSet G I, d.mass a ≤ Cc) (B : Finset (Site l))
    (hd : ∀ m ∈ sc.orders, 0 ≤ sc.dw m s) {P120 : ℝ}
    (hP120 : ∀ xI : Fin G.k₁ × Fin G.k₂ → Site l, (∀ I, G.cell (xI I) = I) →
      ∑ I, 1 / (1 + Real.exp ((s - f) / 4) * rhoSet d B (xI I)) ^ 120 ≤
        P120 * (Real.exp ((s - f) / 4) ^ 4)⁻¹) :
    ∑ b, d.mass b * (Uw sc d s f B b ^ 4)⁻¹ ≤
      2 ^ 120 * Cc * (P120 * (Real.exp ((s - f) / 4) ^ 4)⁻¹) := by
  simp only [one_div] at hP120
  set α := Real.exp ((s - f) / 4) with hα
  have hα0 : 0 < α := Real.exp_pos _
  set F : Site l → ℝ := fun b => ((1 + α * rhoSet d B b) ^ 120)⁻¹ with hF
  have hF0 : ∀ b, 0 ≤ F b := fun b => inv_nonneg.2 (pow_nonneg (by
    have := mul_nonneg hα0.le (wout_rhoSet_nonneg d B b); linarith) _)
  have hrep : ∀ I, ∃ x ∈ cellSet G I, ∀ y ∈ cellSet G I, F y ≤ F x := fun I =>
    Finset.exists_max_image _ F (wout_cell_nonempty G hG I)
  choose xI hxI hxImax using hrep
  have hxIc : ∀ I, G.cell (xI I) = I := fun I => (Finset.mem_filter.1 (hxI I)).2
  have hCc0 : 0 ≤ Cc := (Finset.sum_nonneg fun a _ => (hc a).le).trans (hCc (G.cell (0, 0)))
  calc ∑ b, d.mass b * (Uw sc d s f B b ^ 4)⁻¹ ≤ ∑ b, d.mass b * (2 ^ 120 * F b) :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
          (wout_U_low sc d s f B hd b 4) (hc b).le
    _ = 2 ^ 120 * ∑ I, ∑ b ∈ cellSet G I, d.mass b * F b := by
        rw [wout_fiber G, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    _ ≤ 2 ^ 120 * ∑ I, Cc * F (xI I) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ => ?_) (by positivity)
        calc ∑ b ∈ cellSet G I, d.mass b * F b ≤ ∑ b ∈ cellSet G I, d.mass b * F (xI I) :=
              Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hxImax I b hb) (hc b).le
          _ = (∑ b ∈ cellSet G I, d.mass b) * F (xI I) := by rw [Finset.sum_mul]
          _ ≤ Cc * F (xI I) := mul_le_mul_of_nonneg_right (hCc I) (hF0 _)
    _ = 2 ^ 120 * Cc * ∑ I, F (xI I) := by rw [← Finset.mul_sum]; ring
    _ ≤ 2 ^ 120 * Cc * (P120 * (α ^ 4)⁻¹) :=
        mul_le_mul_of_nonneg_left (hP120 xI hxIc) (by positivity)


/-- The input of (7.10) [eq-A8-8-279] for `𝒱z`: `‖U𝒱z‖₄ ≤ (t₁ + K/√𝔪)‖Uz‖₄` from
`‖v‖_∞ ≤ t₁`, the row bound (7.6) for `B₁` with constant `R`, (7.1), `J₆₀ ≤ K₆₀` and the
packing (7.9). -/
private theorem wout_Vz (sc : Schedule) {δ Amin : ℝ} (hv : sc.Valid δ Amin) (d : RespData l)
    {s f : ℝ} (hsf : s ≤ f) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a) (hD0 : ∀ a b, 0 ≤ d.D a b)
    (hDs : ∀ a b, d.D a b = d.D b a) (hsum : ∀ a, ∑ b, d.mass b * d.D a b = 1) {R : ℝ}
    (hR : 0 ≤ R) (hrow : ∀ (x : Site l → ℂ) a, ‖(d.B *ᵥ x) a‖ ^ 2 / d.mass a ≤
      R / d.m * ∑ b, d.D a b * ‖x b‖ ^ 2) {K60 : ℝ} (hJ60 : d.J 60 ≤ K60)
    (hMB1 : ∀ m ∈ sc.orders, sc.dw m s ^ (4 * m) * d.J (2 * m) ≤ 4) (G : Spatial.CellGrid l)
    {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ) {Cc : ℝ} (hCc1 : 1 ≤ Cc)
    (hCc : ∀ I, ∑ a ∈ cellSet G I, d.mass a ≤ Cc) {B : Finset (Site l)} (hB : B.Nonempty)
    {P120 : ℝ} (hP0 : 0 ≤ P120)
    (hP120 : ∀ xI : Fin G.k₁ × Fin G.k₂ → Site l, (∀ I, G.cell (xI I) = I) →
      ∑ I, 1 / (1 + Real.exp ((s - f) / 4) * rhoSet d B (xI I)) ^ 120 ≤
        P120 * (Real.exp ((s - f) / 4) ^ 4)⁻¹)
    {t₁ : ℝ} (hv1 : ∀ a, ‖d.v a‖ ≤ t₁) (z : Site l → ℂ) :
    feedback_N4 d.mass (fun a => Uw sc d s f B a * ‖(d.Vc *ᵥ z) a‖) ≤
      (t₁ + max 1 (8 * (R * (2 ^ (4 * sc.k)) ^ 2) ^ 2 *
        (1 + 128 * (K60 + 8) * (2 ^ 120 * Cc * P120))) / Real.sqrt d.m) *
        feedback_N4 d.mass (fun a => Uw sc d s f B a * ‖z a‖) := by
  obtain ⟨hord, -, -, hdw, hk600, -⟩ := wout_sched hv
  have hd : ∀ m ∈ sc.orders, 0 ≤ sc.dw m s := fun m hm => (hdw m hm s).1.le
  have hK : ∀ m ∈ sc.orders, m ≤ 4 * sc.k := fun m hm => by rcases hord m hm with h | h <;> omega
  set α := Real.exp ((s - f) / 4) with hα
  have hα0 : 0 < α := Real.exp_pos _
  have hα1 : α ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set U := Uw sc d s f B with hUdef
  have hU1 : ∀ y, 1 ≤ U y := fun y => by
    rw [hUdef, wout_Uw_eq]
    linarith [wout_w_nonneg sc s hd (mul_nonneg hα0.le (wout_rhoSet_nonneg d B y))]
  set N := feedback_N4 d.mass (fun a => U a * ‖z a‖) with hN
  have hN0 : 0 ≤ N := wout_N4_nonneg hc _
  have hJ0 : 0 ≤ d.J 60 := (Finset.sum_nonneg fun b _ => mul_nonneg (mul_nonneg (hc b).le
    (pow_nonneg (feedback_rho_nonneg d _ b) _)) (sq_nonneg _)).trans (feedback_J60 d (0, 0))
  have hK60 : 0 ≤ K60 + 8 := by linarith
  set Mω := 128 * α ^ 120 * (K60 + 8) with hMω
  set MU := 2 ^ 120 * Cc * (P120 * (α ^ 4)⁻¹) with hMU
  have hBz := wout_Bz d hm hc hD0 hDs hsum hR hrow U (fun a => zero_lt_one.trans_le (hU1 a))
    (fun a b => feedback_w sc s (α * d.rho a b)) (K := 2 ^ (4 * sc.k))
    (fun a b => wout_U_two sc d s f hB hd hK (by omega) b a)
    (fun b => wout_Momega sc hv d s hc hDs hJ60 hMB1 hα0.le hα1 b) (by positivity)
    (wout_MU sc d s f hc G hG hCc B hd hP120) z
  set K'' := 8 * (R * (2 ^ (4 * sc.k)) ^ 2) ^ 2 * (1 + 128 * (K60 + 8) * (2 ^ 120 * Cc * P120))
    with hK''
  have hMM : Mω * MU ≤ 128 * (K60 + 8) * (2 ^ 120 * Cc * P120) := by
    have e : Mω * MU = 128 * (K60 + 8) * (2 ^ 120 * Cc * P120) * α ^ 116 := by
      rw [hMω, hMU]
      field_simp
    rw [e]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hα0.le hα1)
  have hsm : 0 < Real.sqrt d.m := Real.sqrt_pos.2 hm
  have hB4 : (Real.sqrt d.m * feedback_N4 d.mass (fun a => U a * ‖(d.B *ᵥ z) a‖)) ^ 4 ≤
      K'' * N ^ 4 := by
    have hsq : Real.sqrt d.m ^ 4 = d.m ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hm.le]
    rw [mul_pow, hsq]
    calc d.m ^ 2 * feedback_N4 d.mass (fun a => U a * ‖(d.B *ᵥ z) a‖) ^ 4
        ≤ d.m ^ 2 * (8 * (R * (2 ^ (4 * sc.k)) ^ 2 / d.m) ^ 2 * (1 + Mω * MU) * N ^ 4) :=
          mul_le_mul_of_nonneg_left hBz (by positivity)
      _ = 8 * (R * (2 ^ (4 * sc.k)) ^ 2) ^ 2 * (1 + Mω * MU) * N ^ 4 := by
          field_simp
      _ ≤ K'' * N ^ 4 := by
          rw [hK'']
          gcongr
  have hBz' := wout_root4 hN0 hB4
  have hBz'' : feedback_N4 d.mass (fun a => U a * ‖(d.B *ᵥ z) a‖) ≤ max 1 K'' / Real.sqrt d.m * N := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hsm, mul_comm]
    exact hBz'
  have ht0 : 0 ≤ t₁ := (norm_nonneg _).trans (hv1 (0, 0))
  have hpt : ∀ a, |U a * ‖(d.Vc *ᵥ z) a‖| ≤ t₁ * (U a * ‖z a‖) + U a * ‖(d.B *ᵥ z) a‖ :=
    fun a => by
      have hU0 : 0 ≤ U a := zero_le_one.trans (hU1 a)
      rw [abs_of_nonneg (mul_nonneg hU0 (norm_nonneg _))]
      have e : (d.Vc *ᵥ z) a = d.v a * z a + (d.B *ᵥ z) a := by
        rw [RespData.Vc, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
      rw [e]
      have h1 := norm_add_le (d.v a * z a) ((d.B *ᵥ z) a)
      rw [norm_mul] at h1
      have h2 : ‖d.v a‖ * ‖z a‖ ≤ t₁ * ‖z a‖ := mul_le_mul_of_nonneg_right (hv1 a) (norm_nonneg _)
      nlinarith
  calc feedback_N4 d.mass (fun a => U a * ‖(d.Vc *ᵥ z) a‖)
      ≤ feedback_N4 d.mass (fun a => t₁ * (U a * ‖z a‖) + U a * ‖(d.B *ᵥ z) a‖) :=
        wout_N4_mono hc hpt
    _ ≤ t₁ * N + max 1 K'' / Real.sqrt d.m * N := by
        refine (wout_N4_add hc _ _).trans (add_le_add (le_of_eq ?_) hBz'')
        rw [wout_N4_smul hc _ ht0]
    _ = (t₁ + max 1 K'' / Real.sqrt d.m) * N := by ring


/-- `x^{30} ≤ T^{30} + T^{−(k−30)} x^k` for `x ≥ 0`, `T ≥ 1`, `k ≥ 30`. -/
private theorem wout_pow30 {x T : ℝ} (hx : 0 ≤ x) (hT : 1 ≤ T) {k : ℕ} (hk : 30 ≤ k) :
    x ^ 30 ≤ T ^ 30 + (T ^ (k - 30))⁻¹ * x ^ k := by
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hp : 0 < T ^ (k - 30) := pow_pos hT0 _
  rcases le_total x T with h | h
  · have := pow_le_pow_left₀ hx h 30
    have : 0 ≤ (T ^ (k - 30))⁻¹ * x ^ k := by positivity
    linarith
  · have e : x ^ k = x ^ 30 * x ^ (k - 30) := by rw [← pow_add]; congr 1; omega
    have h1 : T ^ (k - 30) ≤ x ^ (k - 30) := pow_le_pow_left₀ hT0.le h _
    have h2 : x ^ 30 ≤ (T ^ (k - 30))⁻¹ * x ^ k := by
      rw [e, inv_mul_eq_div, le_div_iff₀ hp]
      exact mul_le_mul_of_nonneg_left h1 (pow_nonneg hx _)
    have : 0 ≤ T ^ 30 := by positivity
    linarith

/-- (7.13) [eq-A8-8-289] for the low weight `1 + (αρ_{xB})^{30}` from the order-`k` weight:
`‖(1 + x^{30})n‖₄ ≤ (1 + T^{30})‖n‖₄ + T^{−(k−30)} δ^{−k} ‖(δx)^k n‖₄`. -/
private theorem wout_conj4 {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {x n : Site l → ℝ}
    (hx : ∀ a, 0 ≤ x a) (hn : ∀ a, 0 ≤ n a) {T δ : ℝ} (hT : 1 ≤ T) (hδ : 0 < δ) {k : ℕ}
    (hk : 30 ≤ k) :
    feedback_N4 c (fun a => (1 + x a ^ 30) * n a) ≤
      (1 + T ^ 30) * feedback_N4 c n +
        (T ^ (k - 30))⁻¹ * (δ ^ k)⁻¹ * feedback_N4 c (fun a => (δ * x a) ^ k * n a) := by
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hpt : ∀ a, |(1 + x a ^ 30) * n a| ≤
      (1 + T ^ 30) * n a + (T ^ (k - 30))⁻¹ * (δ ^ k)⁻¹ * ((δ * x a) ^ k * n a) := fun a => by
    rw [abs_of_nonneg (mul_nonneg (by have := pow_nonneg (hx a) 30; linarith) (hn a))]
    have h := wout_pow30 (hx a) hT hk
    have e : (T ^ (k - 30))⁻¹ * (δ ^ k)⁻¹ * ((δ * x a) ^ k * n a) =
        (T ^ (k - 30))⁻¹ * x a ^ k * n a := by
      rw [mul_pow]
      field_simp
    rw [e]
    nlinarith [hn a]
  refine (wout_N4_mono hc hpt).trans ((wout_N4_add hc _ _).trans (le_of_eq ?_))
  rw [wout_N4_smul hc _ (by positivity), wout_N4_smul hc _ (by positivity)]


/-- The powers of `A(s)` through `T = A^{d/k}`: `A^{2+d} = A²T^k`, `A^{2(2+d)} = (A²T^k)²`,
`A^{2+30d/k} = A²T^{30}`, and `T^{k−3} ≥ X` once `A ≥ X^{40}`. -/
private theorem wout_Tpow {A : ℝ} (hA : 1 ≤ A) {k : ℕ} (hk : 6 ≤ k) :
    1 ≤ A ^ (dExp / k) ∧ A ^ (2 + dExp) = A ^ 2 * (A ^ (dExp / k)) ^ k ∧
      A ^ (2 * (2 + dExp)) = (A ^ 2 * (A ^ (dExp / k)) ^ k) ^ 2 ∧
      A ^ (2 + 30 * dExp / k) = A ^ 2 * (A ^ (dExp / k)) ^ 30 ∧
      ∀ X : ℝ, 0 ≤ X → X ^ 40 ≤ A → X ≤ (A ^ (dExp / k)) ^ (k - 3) := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hd : dExp = 1 / 20 := rfl
  have hpow : ∀ n : ℕ, (A ^ (dExp / k)) ^ n = A ^ (dExp / k * n) := fun n => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le]
  have h2 : A ^ (2 : ℝ) = A ^ 2 := by exact_mod_cast Real.rpow_natCast A 2
  refine ⟨Real.one_le_rpow hA (by rw [hd]; positivity), ?_, ?_, ?_, ?_⟩
  · rw [hpow, Real.rpow_add hA0, h2]
    congr 2
    field_simp
  · rw [hpow, ← h2, ← Real.rpow_add hA0, ← Real.rpow_natCast, ← Real.rpow_mul hA0.le]
    congr 1
    field_simp
    ring
  · rw [hpow, ← h2, ← Real.rpow_add hA0]
    congr 1
    push_cast
    ring
  · intro X hX hXA
    have h1 : X = (X ^ 40) ^ ((40 : ℕ) : ℝ)⁻¹ := (Real.pow_rpow_inv_natCast hX (by norm_num)).symm
    have h3 : (X ^ 40) ^ ((40 : ℕ) : ℝ)⁻¹ ≤ A ^ ((40 : ℕ) : ℝ)⁻¹ :=
      Real.rpow_le_rpow (pow_nonneg hX _) hXA (by positivity)
    have h4 : A ^ ((40 : ℕ) : ℝ)⁻¹ ≤ A ^ (dExp / k * ((k - 3 : ℕ) : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le hA ?_
      rw [hd, Nat.cast_sub (by omega : 3 ≤ k)]
      have hk6 : (6 : ℝ) ≤ k := by exact_mod_cast hk
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      push_cast
      nlinarith
    rw [hpow]
    linarith


end Weighted

/-- (7.10), (7.11) and (7.13) at a gapped state up to
the first hit (`R = 1`, `‖Uz‖₄ + ‖Uẑ‖₄ ≤ C_H`): the weighted outputs of `CV₁z`, `C[υ]z` and of
`Cg`, `g = −[Ξ(θ)]z`, for unit real directions `θ`. `B₀` comes from the low data and `H`;
`C_*` and `A_min` after `k, δ, λ_op`; the two bounds of (7.11) carry
`A(s)^{2+d}` and `A(s)^{2(2+d)}`; the second is the square function in `j`, which bounds the
Gaussian fourth moment `E_s‖UC[υ]z‖₄²` of the paper. -/
theorem probe_weightedOutput (q₀ KJ K60 KV CH κm κp C₀ : ℝ) (hq : 0 ≤ q₀ ∧ q₀ < 1)
    (hκ : 0 < κm ∧ κm ≤ κp) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ (k : ℕ) (δ lamOp : ℝ), 600 ≤ k → 0 < δ → 0 < lamOp → lamOp ≤ 1 →
    ∃ Cst Amin₀ : ℝ, 0 < Cst ∧ ∀ (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin → sc.k = k →
      sc.lamOp = lamOp → Amin₀ ≤ Amin →
      ∀ (l : ℕ) [NeZero l] (H : Matrix (Site l) (Site l) ℂ) (E s f : ℝ)
      (d : RespData l) (G : Spatial.CellGrid l) (B : Finset (Site l)) (ξ : Site l → ℂ)
      (η : ℕ → ℝ), H.IsHermitian → (∀ x z, (H x z).im = 0) → 0 < d.β → 0 < d.m → s ≤ f →
      IsPositiveRoot H E d.β d.ν → d.G = (fieldPencil H E d.β d.ν)⁻¹ →
      AnalyticGap (analyticQ d.G d.β) q₀ → d.J 0 ≤ KJ → d.J 60 ≤ K60 →
      (∀ a, ∀ R : ℝ, 1 ≤ R → ∑ b, (if d.rho a b ≤ R then d.mass b else 0) ≤ KV * R ^ 2) →
      G.Comparable κm κp (1 / Real.sqrt d.h) → MatrixBounds sc d s G → EtaBound sc d s η →
      B.Nonempty → (∀ a ∈ B, ∀ b ∈ B, d.rho a b ≤ C₀ * Real.exp ((f - s) / 2)) →
      sqSum (probeZ d ξ) = 1 →
      wNorm 4 d.mass (fun x => (Uw sc d s f B x : ℂ) * probeZ d ξ x) +
        wNorm 4 d.mass (fun x => (Uw sc d s f B x : ℂ) * probeZhat d ξ x) ≤ CH →
      wNorm 4 d.mass (fun x => (Uw sc d s f B x : ℂ) * (d.C *ᵥ (d.Vc *ᵥ probeZ d ξ)) x) ≤
          Cst * sc.A s ^ (2 + dExp) / Real.sqrt d.m ∧
      wNorm 4 d.mass (fun x => ((Real.sqrt (∑ j, ‖(Uw sc d s f B x : ℂ) *
          (d.C *ᵥ fun y => d.u j y * probeZ d ξ y) x‖ ^ 2) : ℝ) : ℂ)) ^ 2 ≤
        Cst * sc.A s ^ (2 * (2 + dExp)) / d.m ∧
      ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 →
        (∀ m ∈ sc.orders, wNorm 4 d.mass (fun x =>
          ((sc.dw m s * Real.exp ((s - f) / 4) * rhoSet d B x) ^ m : ℝ) *
            (d.C *ᵥ fun y => -(∑ j, (θ j : ℂ) * d.ξ j y) * probeZ d ξ y) x) ≤
          2 * B₀ * sc.Lfun s / Real.sqrt d.m) ∧
        wNorm 4 d.mass (fun x => ((1 + (Real.exp ((s - f) / 4) * rhoSet d B x) ^ 30 : ℝ) : ℂ) *
            (d.C *ᵥ fun y => -(∑ j, (θ j : ℂ) * d.ξ j y) * probeZ d ξ y) x) ≤
          Cst * sc.A s ^ (2 + 30 * dExp / k) / Real.sqrt d.m := by
  have h1q : 0 < 1 - q₀ := by linarith [hq.2]
  have hκp : 0 ≤ κp := hκ.1.le.trans hκ.2
  obtain ⟨KJ', hKJ'⟩ : ∃ x : ℝ, x = max KJ 1 := ⟨_, rfl⟩
  have hKJ'1 : 1 ≤ KJ' := hKJ' ▸ le_max_right _ _
  obtain ⟨Cf, hCf0, hFB⟩ := probe_feedback q₀ KJ' K60 KV hq hKJ'1
  obtain ⟨Cc, hCc⟩ : ∃ x : ℝ, x = max 1 (KV * max 1 κp ^ 2) := ⟨_, rfl⟩
  have hCc1 : 1 ≤ Cc := hCc ▸ le_max_left _ _
  obtain ⟨Φ, hΦ0, hΦ⟩ := wout_phi_sum κm κp hκ
  obtain ⟨P30, hP30pos, hP30⟩ := wout_pack κm κp C₀ hκ 30 (by norm_num)
  obtain ⟨P60, hP60pos, hP60⟩ := wout_pack κm κp C₀ hκ 60 (by norm_num)
  obtain ⟨P120, hP120pos, hP120⟩ := wout_pack κm κp C₀ hκ 120 (by norm_num)
  obtain ⟨CH', hCH'⟩ : ∃ x : ℝ, x = max 0 CH := ⟨_, rfl⟩
  have hCH'0 : 0 ≤ CH' := hCH' ▸ le_max_left _ _
  obtain ⟨M120, hM120⟩ : ∃ x : ℝ, x = max 1 (2 ^ 120 * P120) := ⟨_, rfl⟩
  have hM1201 : 1 ≤ M120 := hM120 ▸ le_max_left _ _
  obtain ⟨B₀, hB₀⟩ : ∃ x : ℝ, x = 1 + (Cc + 1) * M120 * (CH' / (1 - q₀)) := ⟨_, rfl⟩
  have hB₀1 : 1 ≤ B₀ := by
    rw [hB₀]
    have : 0 ≤ (Cc + 1) * M120 * (CH' / (1 - q₀)) := by positivity
    linarith
  refine ⟨B₀, hB₀1, fun k δ lamOp hk hδ hl0 hl1 => ?_⟩
  obtain ⟨Ck, hCk0, hCk⟩ := probe_split k (by omega) (max 1 δ * κp) (by positivity)
  obtain ⟨C4k, hC4k0, hC4k⟩ := probe_split (4 * k) (by omega) (max 1 δ * κp) (by positivity)
  obtain ⟨Cm, hCm⟩ : ∃ x : ℝ, x = max Ck C4k := ⟨_, rfl⟩
  have hCm0 : 0 ≤ Cm := hCm ▸ hCk0.le.trans (le_max_left _ _)
  obtain ⟨KE, hKE⟩ : ∃ x : ℝ, x = 2 ^ (2 * (4 * k)) * (1 + 3 * (max 1 δ * max 1 κp) ^ (4 * k)) *
      (Cc * (1 + ((δ ^ k)⁻¹ + 2) * (Cc + 1))) *
      (8 * max 1 (Φ ^ 3 * Cc) + max 1 (Cc * 2 ^ 120 * P60 * P30 ^ 2)) := ⟨_, rfl⟩
  have hKE0 : 0 ≤ KE := by
    rw [hKE]
    have : 0 ≤ 8 * max 1 (Φ ^ 3 * Cc) + max 1 (Cc * 2 ^ 120 * P60 * P30 ^ 2) :=
      add_nonneg (by positivity) (zero_le_one.trans (le_max_left _ _))
    have : 0 ≤ Cc := zero_le_one.trans hCc1
    positivity
  obtain ⟨K'', hK''⟩ : ∃ x : ℝ, x = 8 * (Cf * KJ' * (2 ^ (4 * k)) ^ 2) ^ 2 *
      (1 + 128 * (K60 + 8) * (2 ^ 120 * Cc * P120)) := ⟨_, rfl⟩
  have hK''1 : 0 ≤ max 1 K'' := zero_le_one.trans (le_max_left _ _)
  obtain ⟨C3, hC3⟩ : ∃ x : ℝ, x = Cm * 2 ^ (4 * k) * max 1 (Φ ^ 3) *
      ((1 + 1 / δ) ^ 3 * (Cc + 2)) * (CH' / (1 - q₀)) := ⟨_, rfl⟩
  have hC30 : 0 ≤ C3 := by
    rw [hC3]
    have : 0 ≤ Cc := zero_le_one.trans hCc1
    have : 0 ≤ max 1 (Φ ^ 3) := zero_le_one.trans (le_max_left _ _)
    positivity
  obtain ⟨Cst1, hCst1⟩ : ∃ x : ℝ, x = KE * (Cf + max 1 K'') * CH' := ⟨_, rfl⟩
  obtain ⟨Cst2, hCst2⟩ : ∃ x : ℝ, x = KE ^ 2 * (KJ' / (1 - q₀) ^ 2) * CH' ^ 2 := ⟨_, rfl⟩
  obtain ⟨Cst4, hCst4⟩ : ∃ x : ℝ, x = 2 * (CH' / (1 - q₀)) + 2 * B₀ * (δ ^ k)⁻¹ := ⟨_, rfl⟩
  have hCst10 : 0 ≤ Cst1 := by rw [hCst1]; positivity
  have hCst20 : 0 ≤ Cst2 := by rw [hCst2]; positivity
  have hCst40 : 0 ≤ Cst4 := by rw [hCst4]; positivity
  refine ⟨1 + Cst1 + Cst2 + Cst4, max 1 ((2 * C3 / (B₀ * lamOp)) ^ 40), by positivity, ?_⟩
  intro sc Amin hv hsk hsl hAmin l _ H E s f d G B ξ η hH hHr hβ hm hsf hν hG hgap hJ0 hJ60 hV
    hGc hMB _ hB hdiam hz hCHyp
  subst hsk hsl
  obtain ⟨hord, -, hkmem, hdw, -, -, hdk, hA1, -, -⟩ := wout_sched hv
  have hAm : ∀ s, Amin ≤ sc.A s := hv.2.2.2.2.2.2.2.2.2.2.1
  have hh : 0 < d.h := div_pos hβ hm
  obtain ⟨hc, hD0, hCs, -, -, -, -⟩ := feedback_setup hH hHr d hm hβ hν hG hq hgap
  obtain ⟨-, -, -, -, -, hsum, -⟩ := resp_markov hH hHr d hm hβ hν hG hq hgap
  have hDs : ∀ a b, d.D a b = d.D b a := fun a b => by
    unfold RespData.D
    rw [hCs a b]
    ring
  obtain ⟨hU2, hrowB, ⟨t₁, t₂, ht₂, ht, hv1, -⟩, -⟩ :=
    hFB l H E d hH hHr hβ hm hν hG hgap (hJ0.trans (hKJ' ▸ le_max_left _ _)) hJ60 hV
  obtain ⟨hwhite, -⟩ := resp_white hH hHr d hm hβ hν hG hq hgap
  set α := Real.exp ((s - f) / 4) with hα
  have hα0 : 0 < α := Real.exp_pos _
  have hα1 : α ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hdiam' : ∀ a ∈ B, ∀ b ∈ B, d.rho a b ≤ C₀ * α ^ (-2 : ℤ) := fun a ha b hb => by
    have e : α ^ (-2 : ℤ) = Real.exp ((f - s) / 2) := by
      rw [_root_.zpow_neg, zpow_ofNat, hα, sq, ← Real.exp_add, ← Real.exp_neg]
      congr 1
      ring
    rw [e]
    exact hdiam a ha b hb
  have hCcI : ∀ I, ∑ a ∈ cellSet G I, d.mass a ≤ Cc := fun I =>
    (wout_cell_mass d G hh hGc hc hV I).trans (hCc ▸ le_max_right _ _)
  have hconv : ∀ {P : ℝ} (n : ℕ), (∀ xI : Fin G.k₁ × Fin G.k₂ → Site l,
      (∀ I, G.cell (xI I) = I) → ∑ I, 1 / (1 + α * rhoSet d B (xI I)) ^ n ≤ P * α ^ (-4 : ℤ)) →
      ∀ xI : Fin G.k₁ × Fin G.k₂ → Site l, (∀ I, G.cell (xI I) = I) →
        ∑ I, 1 / (1 + α * rhoSet d B (xI I)) ^ n ≤ P * (α ^ 4)⁻¹ := fun n h xI hxI => by
    have := h xI hxI
    rwa [_root_.zpow_neg, zpow_ofNat] at this
  have hP30' := hconv 30 fun xI hxI => hP30 l d G B α xI hh hB hα0 hα1 hGc hdiam' hxI
  have hP60' := hconv 60 fun xI hxI => hP60 l d G B α xI hh hB hα0 hα1 hGc hdiam' hxI
  have hP120' := hconv 120 fun xI hxI => hP120 l d G B α xI hh hB hα0 hα1 hGc hdiam' hxI
  have hΦ' := hΦ l d G hh hGc
  set U := Uw sc d s f B with hUdef
  have hd : ∀ m ∈ sc.orders, 0 ≤ sc.dw m s := fun m hm => (hdw m hm s).1.le
  have hU1 : ∀ y, 1 ≤ U y := fun y => by
    rw [hUdef, wout_Uw_eq]
    linarith [wout_w_nonneg sc s hd (mul_nonneg hα0.le (wout_rhoSet_nonneg d B y))]
  have hU0 : ∀ y, 0 ≤ U y := fun y => zero_le_one.trans (hU1 y)
  set z := probeZ d ξ with hzdef
  set N := feedback_N4 d.mass (fun a => U a * ‖z a‖) with hNdef
  have hN0 : 0 ≤ N := wout_N4_nonneg hc _
  have hN : N ≤ CH' := by
    have h1 : wNorm 4 d.mass (fun x => (U x : ℂ) * z x) = N := by
      rw [wout_wNorm4, hNdef]
      congr 1
      funext a
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hU0 a)]
    have h2 : 0 ≤ wNorm 4 d.mass (fun x => (U x : ℂ) * probeZhat d ξ x) :=
      wout_wNorm_nonneg hc _ _
    rw [h1] at hCHyp
    exact (by linarith : N ≤ CH).trans (hCH' ▸ le_max_right _ _)
  set A := sc.A s with hAdef
  have hA : 1 ≤ A := hA1 s
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  obtain ⟨hT1, hTd, hTd2, hT30, hTX⟩ := wout_Tpow hA (by omega : 6 ≤ sc.k)
  set T := A ^ (dExp / sc.k) with hTdef
  have hsm : 0 < Real.sqrt d.m := Real.sqrt_pos.2 hm
  have hLA : sc.Lfun s = sc.lamOp * (A ^ 2 * T ^ sc.k) := by
    rw [Schedule.Lfun, ← hAdef, hTd]
  -- the engine for `C`
  have hEng := fun {ι : Type} [Fintype ι] (x : ι → Site l → ℂ) =>
    wout_engineC sc hv d hsf G hκp hh hGc hc hCc1 hCcI hB hMB hΦ' hP30' hP60' x
  have hKEe : 2 ^ (2 * (4 * sc.k)) * (1 + 3 * (max 1 δ * max 1 κp) ^ (4 * sc.k)) *
      (Cc * (1 + ((δ ^ sc.k)⁻¹ + 2) * (Cc + 1))) *
      (8 * max 1 (Φ ^ 3 * Cc) + max 1 (Cc * 2 ^ 120 * P60 * P30 ^ 2)) = KE := hKE.symm
  have hAd0 : 0 ≤ A ^ (2 + dExp) := Real.rpow_nonneg hA0.le _
  have hnormU : ∀ (y : Site l) (w : ℂ), ‖(U y : ℂ) * w‖ = U y * ‖w‖ := fun y w => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hU0 y)]
  -- (7.10) for `𝒱z`
  have hC1 : wNorm 4 d.mass (fun x => (U x : ℂ) * (d.C *ᵥ (d.Vc *ᵥ z)) x) ≤
      Cst1 * A ^ (2 + dExp) / Real.sqrt d.m := by
    have hE := hEng (ι := Unit) fun _ => d.Vc *ᵥ z
    rw [hKEe] at hE
    have e1 : (fun y => Real.sqrt (∑ _j : Unit, (U y * ‖(d.C *ᵥ (d.Vc *ᵥ z)) y‖) ^ 2)) =
        fun y => U y * ‖(d.C *ᵥ (d.Vc *ᵥ z)) y‖ := funext fun y => by
      rw [Fintype.sum_unique, Real.sqrt_sq (mul_nonneg (hU0 y) (norm_nonneg _))]
    have e2 : (fun a => U a * Real.sqrt (∑ _j : Unit, ‖(d.Vc *ᵥ z) a‖ ^ 2)) =
        fun a => U a * ‖(d.Vc *ᵥ z) a‖ := funext fun a => by
      rw [Fintype.sum_unique, Real.sqrt_sq (norm_nonneg _)]
    rw [e1, e2] at hE
    have hrow' : ∀ (x : Site l → ℂ) a, ‖(d.B *ᵥ x) a‖ ^ 2 / d.mass a ≤
        Cf * KJ' / d.m * ∑ b, d.D a b * ‖x b‖ ^ 2 := fun x a => by
      refine (hrowB x a).trans (mul_le_mul_of_nonneg_right ?_
        (Finset.sum_nonneg fun b _ => mul_nonneg (hD0 a b) (sq_nonneg _)))
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCf0.le) hm.le
      exact hJ0.trans (hKJ' ▸ le_max_left _ _)
    have hVz := wout_Vz sc hv d hsf hm hc hD0 hDs hsum (R := Cf * KJ') (by positivity) hrow'
      hJ60 hMB.1 G hGc hCc1 hCcI hB hP120pos.le hP120' hv1 z
    rw [← hK''] at hVz
    have ht1 : t₁ ≤ Cf / Real.sqrt d.m := by linarith
    have ht10 : 0 ≤ t₁ := (norm_nonneg _).trans (hv1 (0, 0))
    have h1 : wNorm 4 d.mass (fun x => (U x : ℂ) * (d.C *ᵥ (d.Vc *ᵥ z)) x) =
        feedback_N4 d.mass (fun y => U y * ‖(d.C *ᵥ (d.Vc *ᵥ z)) y‖) := by
      rw [wout_wNorm4]
      congr 1
      funext y
      exact hnormU y _
    rw [h1]
    calc feedback_N4 d.mass (fun y => U y * ‖(d.C *ᵥ (d.Vc *ᵥ z)) y‖)
        ≤ KE * A ^ (2 + dExp) * feedback_N4 d.mass (fun a => U a * ‖(d.Vc *ᵥ z) a‖) := hE
      _ ≤ KE * A ^ (2 + dExp) * ((t₁ + max 1 K'' / Real.sqrt d.m) * N) :=
          mul_le_mul_of_nonneg_left hVz (by positivity)
      _ ≤ KE * A ^ (2 + dExp) * ((Cf / Real.sqrt d.m + max 1 K'' / Real.sqrt d.m) * CH') := by
          gcongr
      _ = Cst1 * A ^ (2 + dExp) / Real.sqrt d.m := by
          rw [hCst1]
          field_simp
  -- (7.11) as a square function in `j`
  have hC2 : wNorm 4 d.mass (fun x => ((Real.sqrt (∑ j, ‖(U x : ℂ) *
      (d.C *ᵥ fun y => d.u j y * z y) x‖ ^ 2) : ℝ) : ℂ)) ^ 2 ≤
      Cst2 * A ^ (2 * (2 + dExp)) / d.m := by
    have hE := hEng (ι := Site l) fun j y => d.u j y * z y
    rw [hKEe] at hE
    have h1 : wNorm 4 d.mass (fun x => ((Real.sqrt (∑ j, ‖(U x : ℂ) *
        (d.C *ᵥ fun y => d.u j y * z y) x‖ ^ 2) : ℝ) : ℂ)) =
        feedback_N4 d.mass (fun y => Real.sqrt (∑ j,
          (U y * ‖(d.C *ᵥ fun y => d.u j y * z y) y‖) ^ 2)) := by
      rw [wout_wNorm4]
      congr 1
      funext y
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      simp only [hnormU]
    set σ := Real.sqrt (KJ' / ((1 - q₀) ^ 2 * d.m)) with hσ
    have hsrc : feedback_N4 d.mass (fun a => U a * Real.sqrt (∑ j, ‖d.u j a * z a‖ ^ 2)) ≤ σ * N := by
      rw [hNdef, ← wout_N4_smul hc _ (Real.sqrt_nonneg _)]
      refine wout_N4_mono hc fun a => ?_
      rw [abs_of_nonneg (mul_nonneg (hU0 a) (Real.sqrt_nonneg _))]
      have e : ∑ j, ‖d.u j a * z a‖ ^ 2 = (∑ j, ‖d.u j a‖ ^ 2) * ‖z a‖ ^ 2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by rw [norm_mul, mul_pow]
      rw [e, Real.sqrt_mul (Finset.sum_nonneg fun j _ => sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      have h2 : Real.sqrt (∑ j, ‖d.u j a‖ ^ 2) ≤ σ := Real.sqrt_le_sqrt (hU2 a)
      have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (hU0 a) (norm_nonneg (z a)))
      linarith
    have hO : feedback_N4 d.mass (fun y => Real.sqrt (∑ j,
        (U y * ‖(d.C *ᵥ fun y => d.u j y * z y) y‖) ^ 2)) ≤ KE * A ^ (2 + dExp) * (σ * CH') :=
      hE.trans (mul_le_mul_of_nonneg_left ((hsrc.trans (mul_le_mul_of_nonneg_left hN
        (Real.sqrt_nonneg _)))) (by positivity))
    rw [h1]
    calc feedback_N4 d.mass (fun y => Real.sqrt (∑ j,
          (U y * ‖(d.C *ᵥ fun y => d.u j y * z y) y‖) ^ 2)) ^ 2
        ≤ (KE * A ^ (2 + dExp) * (σ * CH')) ^ 2 :=
          pow_le_pow_left₀ (wout_N4_nonneg hc _) hO 2
      _ = KE ^ 2 * (A ^ (2 + dExp)) ^ 2 * σ ^ 2 * CH' ^ 2 := by ring
      _ = Cst2 * A ^ (2 * (2 + dExp)) / d.m := by
          rw [hσ, Real.sq_sqrt (by positivity), hCst2, hTd, hTd2]
          field_simp
  have hAT : 0 ≤ A ^ 2 * T ^ sc.k := by positivity
  have hCsum : Cst1 + Cst2 + Cst4 ≤ 1 + Cst1 + Cst2 + Cst4 := by linarith
  refine ⟨hC1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith) hAd0) hsm.le), hC2.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hA0.le _)) hm.le),
      fun θ hθ => ?_⟩
  -- the direction `g = −[Ξ(θ)]z`
  set φ : Site l → ℂ := fun y => -(∑ j, (θ j : ℂ) * d.ξ j y) with hφdef
  set e : ℝ := 1 / ((1 - q₀) * Real.sqrt d.m) with he
  have he0 : 0 ≤ e := by positivity
  have hφ : ∑ a, d.mass a * ‖φ a‖ ^ 2 ≤ e ^ 2 := by
    have h := wout_Xi d hc (M := d.m * (1 - q₀) ^ 2) (by positivity) hwhite θ hθ
    have e2 : e ^ 2 = 1 / (d.m * (1 - q₀) ^ 2) := by
      rw [he, div_pow, mul_pow, Real.sq_sqrt hm.le]
      ring
    rw [e2]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun a _ => ?_) h
    rw [hφdef, norm_neg]
  have hCmk : ∀ m ∈ sc.orders, ∀ a t tI : ℝ, 0 ≤ a → 0 ≤ tI → 0 ≤ t →
      t ≤ a + tI + max 1 δ * κp → t ^ m ≤ 3 / 2 * a ^ m + Cm * (1 + tI) ^ m :=
    fun m hm a t tI ha htI ht hle => by
      have hp : 0 ≤ (1 + tI) ^ m := pow_nonneg (by linarith) m
      rcases hord m hm with h | h
      · subst h
        exact (hCk a t tI ha htI ht hle).trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_right (hCm ▸ le_max_left _ _) hp))
      · subst h
        exact (hC4k a t tI ha htI ht hle).trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_right (hCm ▸ le_max_right _ _) hp))
  have hlam0 : 0 < sc.lamOp := hv.2.2.2.2.2.2.2.2.2.2.2.1
  have hlam1 : sc.lamOp ≤ 1 := hv.2.2.2.2.2.2.2.2.2.2.2.2
  have hLT : sc.Lfun s ≤ T ^ sc.k * A ^ 2 := by
    rw [hLA]
    calc sc.lamOp * (A ^ 2 * T ^ sc.k) ≤ 1 * (A ^ 2 * T ^ sc.k) :=
          mul_le_mul_of_nonneg_right hlam1 hAT
      _ = T ^ sc.k * A ^ 2 := by ring
  have hL0 : 0 ≤ sc.Lfun s := by rw [hLA]; exact mul_nonneg hlam0.le hAT
  have hconj3 : ∀ m ∈ sc.orders,
      feedback_N4 d.mass (fun y => (sc.dw m s * α * rhoSet d B y) ^ m *
        ‖(d.C *ᵥ fun a => φ a * z a) y‖) ≤ 2 * B₀ * sc.Lfun s / Real.sqrt d.m := fun m hm => by
    have h := wout_conj3 sc hv d hsf G hκp hh hGc hc hCc1 hCcI hB hMB hΦ' hP120' z φ he0 hφ
      (hN.trans le_rfl : N ≤ CH') hm hCm0 (hCmk m hm) hT1 hLT
    refine h.trans ?_
    have hm4 : m ≤ 4 * sc.k := by rcases hord m hm with h | h <;> omega
    have h2m : (2 : ℝ) ^ m ≤ 2 ^ (4 * sc.k) := pow_le_pow_right₀ (by norm_num) hm4
    have hM120' : max 1 (2 ^ 120 * P120) = M120 := hM120.symm
    rw [hM120']
    -- the main term
    have hmain : 3 / 2 * sc.Lfun s * (Cc + 1) * M120 * e * CH' ≤
        3 / 2 * B₀ * sc.Lfun s / Real.sqrt d.m := by
      have hB : (Cc + 1) * M120 * (CH' / (1 - q₀)) ≤ B₀ := by rw [hB₀]; linarith
      have e1 : 3 / 2 * sc.Lfun s * (Cc + 1) * M120 * e * CH' =
          3 / 2 * sc.Lfun s * ((Cc + 1) * M120 * (CH' / (1 - q₀))) / Real.sqrt d.m := by
        rw [he]
        field_simp
      rw [e1]
      refine div_le_div_of_nonneg_right ?_ hsm.le
      have := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 3 / 2 * sc.Lfun s)
      linarith
    -- the remainder
    have hrem : Cm * 2 ^ m * max 1 (Φ ^ 3) * ((1 + 1 / δ) ^ 3 * (Cc + 2)) *
        (A ^ 2 * T ^ 3) * e * CH' ≤ 1 / 2 * B₀ * sc.Lfun s / Real.sqrt d.m := by
      have hΦ1 : 0 ≤ max 1 (Φ ^ 3) := zero_le_one.trans (le_max_left _ _)
      have hCc0 : 0 ≤ Cc := zero_le_one.trans hCc1
      have h1 : Cm * 2 ^ m * max 1 (Φ ^ 3) * ((1 + 1 / δ) ^ 3 * (Cc + 2)) *
          (A ^ 2 * T ^ 3) * e * CH' ≤ C3 * (A ^ 2 * T ^ 3) / Real.sqrt d.m := by
        have e1 : C3 * (A ^ 2 * T ^ 3) / Real.sqrt d.m = Cm * 2 ^ (4 * sc.k) * max 1 (Φ ^ 3) *
            ((1 + 1 / δ) ^ 3 * (Cc + 2)) * (A ^ 2 * T ^ 3) * e * CH' := by
          rw [hC3, he]
          field_simp
        rw [e1]
        gcongr
      refine h1.trans ?_
      have hX : 2 * C3 / (B₀ * sc.lamOp) ≤ T ^ (sc.k - 3) :=
        hTX _ (by positivity)
          ((le_max_right _ _).trans (hAmin.trans (hAm s)))
      have hBl : 0 < B₀ * sc.lamOp := mul_pos (zero_lt_one.trans_le hB₀1) hlam0
      have hX' : 2 * C3 ≤ B₀ * sc.lamOp * T ^ (sc.k - 3) := by
        rw [div_le_iff₀ hBl] at hX
        linarith
      have hTk : T ^ sc.k = T ^ 3 * T ^ (sc.k - 3) := by rw [← pow_add]; congr 1; omega
      rw [hLA, hTk]
      have hT3 : 0 ≤ A ^ 2 * T ^ 3 := by positivity
      rw [div_le_div_iff_of_pos_right hsm]
      have h5 := mul_le_mul_of_nonneg_left hX' hT3
      calc C3 * (A ^ 2 * T ^ 3) = 1 / 2 * ((A ^ 2 * T ^ 3) * (2 * C3)) := by ring
        _ ≤ 1 / 2 * ((A ^ 2 * T ^ 3) * (B₀ * sc.lamOp * T ^ (sc.k - 3))) :=
            mul_le_mul_of_nonneg_left h5 (by norm_num)
        _ = 1 / 2 * B₀ * (sc.lamOp * (A ^ 2 * (T ^ 3 * T ^ (sc.k - 3)))) := by ring
    have hrem' : Cm * 2 ^ m * max 1 (Φ ^ 3) * ((1 + 1 / δ) ^ 3 * (Cc + 2)) *
        (sc.A s ^ 2 * T ^ 3) * e * CH' ≤ 1 / 2 * B₀ * sc.Lfun s / Real.sqrt d.m := hrem
    calc _ ≤ 3 / 2 * B₀ * sc.Lfun s / Real.sqrt d.m + 1 / 2 * B₀ * sc.Lfun s / Real.sqrt d.m :=
          add_le_add hmain hrem'
      _ = 2 * B₀ * sc.Lfun s / Real.sqrt d.m := by ring
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [wout_wNorm4]
    refine le_of_eq_of_le ?_ (hconj3 m hm)
    congr 1
    funext y
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg
      (mul_nonneg (mul_nonneg (hd m hm) hα0.le) (wout_rhoSet_nonneg d B y)) m)]
  · set n : Site l → ℝ := fun y => ‖(d.C *ᵥ fun a => φ a * z a) y‖ with hn
    have hx0 : ∀ y, 0 ≤ α * rhoSet d B y := fun y => mul_nonneg hα0.le (wout_rhoSet_nonneg d B y)
    have h4 := wout_conj4 hc (x := fun y => α * rhoSet d B y) (n := n) hx0
      (fun y => norm_nonneg _) hT1 hδ (by omega : 30 ≤ sc.k)
    have hk3 : feedback_N4 d.mass (fun y => (δ * (α * rhoSet d B y)) ^ sc.k * n y) ≤
        2 * B₀ * sc.Lfun s / Real.sqrt d.m := by
      refine le_of_eq_of_le ?_ (hconj3 sc.k hkmem)
      congr 1
      funext y
      rw [hdk s, mul_assoc]
    have hn4 : feedback_N4 d.mass n ≤ A ^ 2 * (e * CH') := by
      have h1 : feedback_N4 d.mass n ≤ A ^ 2 * wNorm (4 / 3) d.mass (fun a => φ a * z a) := by
        rw [hn, ← wout_wNorm4]
        exact (hMB.2 d.C (Set.mem_insert _ _)).1 _
      have h2 := wout_holder43 hc φ z
      have h3 : wNorm 4 d.mass z ≤ N := by
        rw [wout_wNorm4, hNdef]
        refine wout_N4_mono hc fun a => ?_
        rw [abs_of_nonneg (norm_nonneg _)]
        exact le_mul_of_one_le_left (norm_nonneg _) (hU1 a)
      have h5 : Real.sqrt (∑ a, d.mass a * ‖φ a‖ ^ 2) ≤ e := (Real.sqrt_le_left he0).2 hφ
      calc feedback_N4 d.mass n ≤ A ^ 2 * wNorm (4 / 3) d.mass (fun a => φ a * z a) := h1
        _ ≤ A ^ 2 * (e * CH') := by
            refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
            exact mul_le_mul h5 (h3.trans hN) (wout_wNorm_nonneg hc _ _) he0
    have hTk : T ^ sc.k = T ^ 30 * T ^ (sc.k - 30) := by rw [← pow_add]; congr 1; omega
    have hTp : 0 < T ^ (sc.k - 30) := pow_pos (zero_lt_one.trans_le hT1) _
    have hT300 : 0 ≤ T ^ 30 := by positivity
    have hL' : (T ^ (sc.k - 30))⁻¹ * sc.Lfun s ≤ A ^ 2 * T ^ 30 := by
      rw [hLA, hTk]
      have e1 : (T ^ (sc.k - 30))⁻¹ * (sc.lamOp * (A ^ 2 * (T ^ 30 * T ^ (sc.k - 30)))) =
          sc.lamOp * (A ^ 2 * T ^ 30) := by field_simp
      rw [e1]
      exact mul_le_of_le_one_left (by positivity) hlam1
    have hfirst : (1 + T ^ 30) * feedback_N4 d.mass n ≤
        2 * (CH' / (1 - q₀)) * (A ^ 2 * T ^ 30) / Real.sqrt d.m := by
      have h1 : 1 + T ^ 30 ≤ 2 * T ^ 30 := by
        have := one_le_pow₀ (n := 30) hT1
        linarith
      calc (1 + T ^ 30) * feedback_N4 d.mass n ≤ (2 * T ^ 30) * (A ^ 2 * (e * CH')) :=
            mul_le_mul h1 hn4 (wout_N4_nonneg hc _) (by positivity)
        _ = 2 * (CH' / (1 - q₀)) * (A ^ 2 * T ^ 30) / Real.sqrt d.m := by
            rw [he]
            field_simp
    have hsecond : (T ^ (sc.k - 30))⁻¹ * (δ ^ sc.k)⁻¹ *
        feedback_N4 d.mass (fun y => (δ * (α * rhoSet d B y)) ^ sc.k * n y) ≤
        2 * B₀ * (δ ^ sc.k)⁻¹ * (A ^ 2 * T ^ 30) / Real.sqrt d.m := by
      have hδk : 0 ≤ (δ ^ sc.k)⁻¹ := by positivity
      calc (T ^ (sc.k - 30))⁻¹ * (δ ^ sc.k)⁻¹ *
            feedback_N4 d.mass (fun y => (δ * (α * rhoSet d B y)) ^ sc.k * n y)
          ≤ (T ^ (sc.k - 30))⁻¹ * (δ ^ sc.k)⁻¹ * (2 * B₀ * sc.Lfun s / Real.sqrt d.m) :=
            mul_le_mul_of_nonneg_left hk3 (by positivity)
        _ = 2 * B₀ * (δ ^ sc.k)⁻¹ * ((T ^ (sc.k - 30))⁻¹ * sc.Lfun s) / Real.sqrt d.m := by
            ring
        _ ≤ 2 * B₀ * (δ ^ sc.k)⁻¹ * (A ^ 2 * T ^ 30) / Real.sqrt d.m := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL'
              (by have := hB₀1; positivity)) hsm.le
    have hconv4 : wNorm 4 d.mass (fun x => ((1 + (α * rhoSet d B x) ^ 30 : ℝ) : ℂ) *
        (d.C *ᵥ fun y => -(∑ j, (θ j : ℂ) * d.ξ j y) * z y) x) =
        feedback_N4 d.mass (fun y => (1 + (α * rhoSet d B y) ^ 30) * n y) := by
      rw [wout_wNorm4]
      congr 1
      funext y
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by have := pow_nonneg (hx0 y) 30; linarith)]
    rw [hconv4, hT30]
    refine h4.trans ((add_le_add hfirst hsecond).trans ?_)
    have hAT30 : 0 ≤ A ^ 2 * T ^ 30 := by positivity
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hsm.le
    have e2 : 2 * (CH' / (1 - q₀)) * (A ^ 2 * T ^ 30) + 2 * B₀ * (δ ^ sc.k)⁻¹ * (A ^ 2 * T ^ 30) =
        Cst4 * (A ^ 2 * T ^ 30) := by rw [hCst4]; ring
    rw [e2]
    exact mul_le_mul_of_nonneg_right (by linarith) hAT30


end Anderson2D.Probe
