module

public import Anderson2D.Native.Interval2
public import Anderson2D.Native.Contact
public import Anderson2D.Native.Shift
public import Anderson2D.Native.RootAnalytic

/-!
# The regularized tests on the second interval at real shifts

The δ-regularized tests of (40.6) at `δ = η_f^{100(o₂+100)}` fail at a node of `[k₁, n]` on `A`
with conditional probability at most `V_*^{−60}`, for every real `|z| ≤ e^{P/8}`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open scoped ENNReal
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Native
open Filter Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Native

section Aux

variable {L : ℕ} [NeZero L]

/-- The adjacency part of the torus Hamiltonian is symmetric. -/
private theorem i2r_hop_symm : ((hopping L).map Complex.re)ᵀ = (hopping L).map Complex.re := by
  ext x y
  have h₁ : ∀ e : Site L, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site L, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
  ring_nf

/-- The torus Hamiltonian is symmetric. -/
private theorem i2r_ham_symm (v : Site L → ℝ) : (torusHam L v)ᵀ = torusHam L v := by
  simp only [torusHam, Matrix.transpose_add, i2r_hop_symm, Matrix.diagonal_transpose]

/-- The scaled native matrix is the complexification of a real matrix. -/
private theorem i2r_ctNative_eq (Y E : ℝ) (v : Site L → ℝ) :
    ctNative Y E v = (Y • (torusHam L v - E • (1 : Matrix (Site L) (Site L) ℝ))).map
      (fun t : ℝ => (t : ℂ)) := by
  ext x z
  simp only [ctNative, Matrix.smul_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases h : x = z <;> simp [h]

/-- The scaled native matrix is real symmetric. -/
private theorem i2r_realSym (Y E : ℝ) (v : Site L → ℝ) : RealSym (ctNative Y E v) := by
  rw [i2r_ctNative_eq]
  have hsym : (Y • (torusHam L v - E • (1 : Matrix (Site L) (Site L) ℝ)))ᵀ =
      Y • (torusHam L v - E • 1) := by
    rw [Matrix.transpose_smul, Matrix.transpose_sub, i2r_ham_symm, Matrix.transpose_smul,
      Matrix.transpose_one]
  refine ⟨?_, fun x z => by simp⟩
  ext x z
  have h := congrFun (congrFun hsym z) x
  simp only [Matrix.transpose_apply] at h
  simp [Matrix.conjTranspose_apply, Matrix.map_apply, h]

/-- The number of sites is `L²`. -/
private theorem i2r_card : (Fintype.card (Site L) : ℝ) = (L : ℝ) ^ 2 := by
  rw [show Fintype.card (Site L) = L * L from by
    simp only [Site, Fintype.card_prod, ZMod.card]]
  push_cast
  ring

/-- The torus distance is at most the side. -/
private theorem i2r_dist_le (a b : Site L) : (torusDist a b : ℝ) ≤ L := by
  have h1 : cyclicDist a.1 b.1 ≤ L := (min_le_left _ _).trans (ZMod.val_le _)
  have h2 : cyclicDist a.2 b.2 ≤ L := (min_le_left _ _).trans (ZMod.val_le _)
  exact_mod_cast max_le h1 h2

/-- An operator bound controls every entry. -/
private theorem i2r_entry_le {M : Matrix (Site L) (Site L) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (a b : Site L) : ‖M a b‖ ≤ t := by
  have h1 := h (Pi.single b 1)
  have e1 : ∑ x, ‖(M *ᵥ (Pi.single b (1 : ℂ) : Site L → ℂ)) x‖ ^ 2 = ∑ x, ‖M x b‖ ^ 2 := by
    simp only [Matrix.mulVec_single_one, Matrix.col_apply]
  have e2 : ∑ x, ‖(Pi.single b (1 : ℂ) : Site L → ℂ) x‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single b (fun x _ hx => by simp [hx])
      (fun h => absurd (Finset.mem_univ b) h)]
    simp
  have h3 : ‖M a b‖ ^ 2 ≤ ∑ x, ‖M x b‖ ^ 2 :=
    Finset.single_le_sum (f := fun x => ‖M x b‖ ^ 2) (fun x _ => by positivity)
      (Finset.mem_univ a)
  rw [e1, e2, mul_one] at h1
  exact (abs_le_of_sq_le_sq' (h3.trans h1) ht).2

end Aux

section Jmom

variable {L : ℕ} [NeZero L]

/-- The summand of `J_k` in terms of `G`: `c_b ρ^{2k} D_ab² = (βm/y_a²) ρ^{2k} |G_ab|⁴`. -/
private theorem i2r_J_term (d : RespData L) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (a b : Site L) (k : ℕ) :
    d.mass b * d.rho a b ^ (2 * k) * d.D a b ^ 2 =
      d.β * d.m / d.y a ^ 2 * (d.rho a b ^ (2 * k) * ‖d.G a b‖ ^ 4) := by
  have hya := hy a
  have hyb := hy b
  have hC : ‖d.C a b‖ ^ 2 = d.β ^ 2 * d.y a * d.y b * ‖d.G a b‖ ^ 2 := by
    simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hya.le, Real.sq_sqrt hyb.le]
    ring
  simp only [RespData.D, RespData.mass, RespData.h, hC]
  field_simp

/-- One summand of the supremum is at most `J_k`. -/
private theorem i2r_le_J (d : RespData L) (k : ℕ) (a : Site L) :
    ∑ b, d.mass b * d.rho a b ^ (2 * k) * d.D a b ^ 2 ≤ d.J k := by
  unfold RespData.J
  exact le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * k) * d.D a b ^ 2)
    (Set.finite_range _).bddAbove a

/-- `(x + e)⁴ ≤ 8 (x⁴ + e⁴)`. -/
private theorem i2r_pow4 (x e : ℝ) : (x + e) ^ 4 ≤ 8 * (x ^ 4 + e ^ 4) := by
  have h1 : (x + e) ^ 2 ≤ 2 * (x ^ 2 + e ^ 2) := by nlinarith [sq_nonneg (x - e)]
  have h2 : (x ^ 2 + e ^ 2) ^ 2 ≤ 2 * (x ^ 4 + e ^ 4) := by nlinarith [sq_nonneg (x ^ 2 - e ^ 2)]
  calc (x + e) ^ 4 = ((x + e) ^ 2) ^ 2 := by ring
    _ ≤ (2 * (x ^ 2 + e ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = 4 * (x ^ 2 + e ^ 2) ^ 2 := by ring
    _ ≤ 8 * (x ^ 4 + e ^ 4) := by linarith

/-- The moment `J_k` at a state with the same `m`, `β`, the resolvent moved entrywise by at
most `ε` and `y ≥ y₀/2`: `J'_k ≤ 32 (J_k + βm B² ε⁴ L² L^{2k})`. -/
private theorem i2r_J_le (d d' : RespData L) (hm : d'.m = d.m) (hβ : d'.β = d.β)
    (hm0 : 0 < d.m) (hβ0 : 0 < d.β) (hy : ∀ a, 0 < d.y a) (hy' : ∀ a, d.y a / 2 ≤ d'.y a)
    {B ε : ℝ} (hB : ∀ a, 1 / d.y a ≤ B)
    (hε : ∀ a b, ‖d'.G a b - d.G a b‖ ≤ ε) (hh1 : d.β / d.m ≤ 1) (k : ℕ) :
    d'.J k ≤ 32 * (d.J k + d.β * d.m * B ^ 2 * ε ^ 4 * (L : ℝ) ^ 2 * (L : ℝ) ^ (2 * k)) := by
  have hhh : d'.h = d.h := by simp only [RespData.h, hm, hβ]
  have hrho : d'.rho = d.rho := by
    funext a b
    simp only [RespData.rho, hhh]
  have hy'0 : ∀ a, 0 < d'.y a := fun a => lt_of_lt_of_le (half_pos (hy a)) (hy' a)
  have hs1 : Real.sqrt d.h ≤ 1 := Real.sqrt_le_one.2 hh1
  unfold RespData.J
  refine ciSup_le fun a => ?_
  have hterm : ∀ b, d'.mass b * d'.rho a b ^ (2 * k) * d'.D a b ^ 2 =
      d'.β * d'.m / d'.y a ^ 2 * (d.rho a b ^ (2 * k) * ‖d'.G a b‖ ^ 4) := fun b => by
    rw [i2r_J_term d' (by rw [hm]; exact hm0) (by rw [hβ]; exact hβ0) hy'0 a b k, hrho]
  simp only [hterm]
  rw [← Finset.mul_sum]
  have hrho0 : ∀ b, 0 ≤ d.rho a b ^ (2 * k) := fun b => by
    simp only [RespData.rho]
    positivity
  have hrhoL : ∀ b, d.rho a b ^ (2 * k) ≤ (L : ℝ) ^ (2 * k) := fun b => by
    refine pow_le_pow_left₀ (by simp only [RespData.rho]; positivity) ?_ _
    calc d.rho a b = (torusDist a b : ℝ) * Real.sqrt d.h := rfl
      _ ≤ (L : ℝ) * 1 :=
          mul_le_mul (i2r_dist_le a b) hs1 (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      _ = L := mul_one _
  have hpt : ∀ b, ‖d'.G a b‖ ^ 4 ≤ 8 * (‖d.G a b‖ ^ 4 + ε ^ 4) := fun b => by
    have h1 : ‖d'.G a b‖ ≤ ‖d.G a b‖ + ε := by
      have := norm_sub_norm_le (d'.G a b) (d.G a b)
      linarith [hε a b]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 4).trans (i2r_pow4 _ _)
  have hsum : ∑ b, d.rho a b ^ (2 * k) * ‖d'.G a b‖ ^ 4 ≤
      8 * (∑ b, d.rho a b ^ (2 * k) * ‖d.G a b‖ ^ 4) +
        8 * ε ^ 4 * (L : ℝ) ^ 2 * (L : ℝ) ^ (2 * k) := by
    calc ∑ b, d.rho a b ^ (2 * k) * ‖d'.G a b‖ ^ 4
        ≤ ∑ b, (8 * (d.rho a b ^ (2 * k) * ‖d.G a b‖ ^ 4) + 8 * ε ^ 4 * (L : ℝ) ^ (2 * k)) :=
          Finset.sum_le_sum fun b _ => by
            have := mul_le_mul_of_nonneg_left (hpt b) (hrho0 b)
            have h2 : d.rho a b ^ (2 * k) * (8 * ε ^ 4) ≤ (L : ℝ) ^ (2 * k) * (8 * ε ^ 4) :=
              mul_le_mul_of_nonneg_right (hrhoL b) (by positivity)
            nlinarith
      _ = 8 * (∑ b, d.rho a b ^ (2 * k) * ‖d.G a b‖ ^ 4) +
            8 * ε ^ 4 * (L : ℝ) ^ 2 * (L : ℝ) ^ (2 * k) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, i2r_card]
          ring
  have hyc : d'.β * d'.m / d'.y a ^ 2 ≤ 4 * (d.β * d.m / d.y a ^ 2) := by
    rw [hm, hβ]
    have h1 : d.y a ^ 2 / 4 ≤ d'.y a ^ 2 := by nlinarith [hy' a, hy a]
    calc d.β * d.m / d'.y a ^ 2 ≤ d.β * d.m / (d.y a ^ 2 / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by have := hy a; positivity) h1
      _ = 4 * (d.β * d.m / d.y a ^ 2) := by have := hy a; field_simp
  have hJ : d.β * d.m / d.y a ^ 2 * (∑ b, d.rho a b ^ (2 * k) * ‖d.G a b‖ ^ 4) ≤ d.J k := by
    rw [Finset.mul_sum]
    calc ∑ b, d.β * d.m / d.y a ^ 2 * (d.rho a b ^ (2 * k) * ‖d.G a b‖ ^ 4)
        = ∑ b, d.mass b * d.rho a b ^ (2 * k) * d.D a b ^ 2 :=
          Finset.sum_congr rfl fun b _ => (i2r_J_term d hm0 hβ0 hy a b k).symm
      _ ≤ d.J k := i2r_le_J d k a
  have hcoef : d.β * d.m / d.y a ^ 2 ≤ d.β * d.m * B ^ 2 := by
    have hya := hy a
    have h1 : (1 / d.y a) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by positivity) (hB a) 2
    calc d.β * d.m / d.y a ^ 2 = d.β * d.m * (1 / d.y a) ^ 2 := by field_simp
      _ ≤ d.β * d.m * B ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hcoef0 : 0 ≤ d.β * d.m / d.y a ^ 2 := by have := hy a; positivity
  calc d'.β * d'.m / d'.y a ^ 2 * ∑ b, d.rho a b ^ (2 * k) * ‖d'.G a b‖ ^ 4
      ≤ 4 * (d.β * d.m / d.y a ^ 2) * (8 * (∑ b, d.rho a b ^ (2 * k) * ‖d.G a b‖ ^ 4) +
          8 * ε ^ 4 * (L : ℝ) ^ 2 * (L : ℝ) ^ (2 * k)) :=
        mul_le_mul hyc hsum (Finset.sum_nonneg fun b _ => by
          exact mul_nonneg (hrho0 b) (by positivity)) (by positivity)
    _ = 32 * (d.β * d.m / d.y a ^ 2 * (∑ b, d.rho a b ^ (2 * k) * ‖d.G a b‖ ^ 4)) +
          32 * ((d.β * d.m / d.y a ^ 2) * (ε ^ 4 * (L : ℝ) ^ 2 * (L : ℝ) ^ (2 * k))) := by ring
    _ ≤ 32 * d.J k + 32 * (d.β * d.m * B ^ 2 * (ε ^ 4 * (L : ℝ) ^ 2 * (L : ℝ) ^ (2 * k))) := by
        have h2 := mul_le_mul_of_nonneg_right hcoef (by positivity :
          0 ≤ ε ^ 4 * (L : ℝ) ^ 2 * (L : ℝ) ^ (2 * k))
        linarith
    _ = 32 * (d.J k + d.β * d.m * B ^ 2 * ε ^ 4 * (L : ℝ) ^ 2 * (L : ℝ) ^ (2 * k)) := by ring

end Jmom

section CellW

variable {L : ℕ} [NeZero L]

/-- `1 ≤ 4` in `ℝ≥0∞`, for the `ℓ⁴` norm. -/
private theorem i2r_fact_four : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

attribute [local instance] i2r_fact_four

/-- The `ℓ⁴` norm: `‖toLp 4 v‖⁴ = ∑ |v_a|⁴`. -/
private theorem i2r_lp4 (v : Site L → ℂ) :
    ‖(WithLp.toLp 4 v : PiLp 4 fun _ : Site L => ℂ)‖ ^ 4 = ∑ a, ‖v a‖ ^ 4 := by
  rw [PiLp.norm_eq_sum (by norm_num)]
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  simp only [h4]
  have hS : 0 ≤ ∑ a, ‖v a‖ ^ (4 : ℝ) := Finset.sum_nonneg fun a _ => by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
  norm_num

/-- `‖toLp 4 v‖ ≤ N μ` when every coordinate is at most `μ`. -/
private theorem i2r_lp4_le (v : Site L → ℂ) (μ : ℝ) (hμ : 0 ≤ μ) (hv : ∀ a, ‖v a‖ ≤ μ) :
    ‖(WithLp.toLp 4 v : PiLp 4 fun _ : Site L => ℂ)‖ ≤ (Fintype.card (Site L) : ℝ) * μ := by
  have hN1 : (1 : ℝ) ≤ Fintype.card (Site L) := by
    exact_mod_cast Fintype.card_pos
  have h := i2r_lp4 v
  have h2 : ∑ a, ‖v a‖ ^ 4 ≤ ((Fintype.card (Site L) : ℝ) * μ) ^ 4 := by
    calc ∑ a, ‖v a‖ ^ 4 ≤ ∑ _a : Site L, μ ^ 4 :=
          Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hv a) 4
      _ = (Fintype.card (Site L) : ℝ) * μ ^ 4 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (Fintype.card (Site L) : ℝ) ^ 4 * μ ^ 4 := by
          gcongr
          calc (Fintype.card (Site L) : ℝ) = (Fintype.card (Site L) : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ _ := pow_le_pow_right₀ hN1 (by norm_num)
      _ = _ := by ring
  rw [← h] at h2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).1 h2

/-- `‖v‖_{4,h} = h^{−1/4} ‖v‖₄` for a constant weight `h > 0`. -/
private theorem i2r_wNorm4 (h : ℝ) (hh : 0 < h) (v : Site L → ℂ) :
    wNorm 4 (fun _ => h) v =
      h ^ (-(1 / 4 : ℝ)) * ‖(WithLp.toLp 4 v : PiLp 4 fun _ : Site L => ℂ)‖ := by
  rw [PiLp.norm_eq_sum (by norm_num)]
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  simp only [h4]
  unfold wNorm
  rw [← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg hh.le _)
    (Finset.sum_nonneg fun a _ => by positivity), ← Real.rpow_mul hh.le]
  norm_num

/-- `h^{1/4} |w_b| ≤ ‖w‖_{4/3,h}`. -/
private theorem i2r_wNorm43_ge (h : ℝ) (hh : 0 < h) (w : Site L → ℂ) (b : Site L) :
    h ^ (1 / 4 : ℝ) * ‖w b‖ ≤ wNorm (4 / 3) (fun _ => h) w := by
  unfold wNorm
  have e1 : (1 : ℝ) - 4 / 3 / 2 = 1 / 3 := by norm_num
  have e2 : (1 : ℝ) / (4 / 3) = 3 / 4 := by norm_num
  rw [e1, e2]
  have hsum : h ^ (1 / 3 : ℝ) * ‖w b‖ ^ (4 / 3 : ℝ) ≤
      ∑ a, h ^ (1 / 3 : ℝ) * ‖w a‖ ^ (4 / 3 : ℝ) :=
    Finset.single_le_sum (f := fun a => h ^ (1 / 3 : ℝ) * ‖w a‖ ^ (4 / 3 : ℝ))
      (fun a _ => by positivity) (Finset.mem_univ b)
  calc h ^ (1 / 4 : ℝ) * ‖w b‖ = (h ^ (1 / 3 : ℝ) * ‖w b‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hh.le,
          ← Real.rpow_mul (norm_nonneg _)]
        norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hsum (by norm_num)

/-- The `ℓ⁴` weighted norm with a constant weight is subadditive. -/
private theorem i2r_wNorm4_add (h : ℝ) (hh : 0 < h) (v w : Site L → ℂ) :
    wNorm 4 (fun _ => h) (v + w) ≤ wNorm 4 (fun _ => h) v + wNorm 4 (fun _ => h) w := by
  rw [i2r_wNorm4 h hh, i2r_wNorm4 h hh, i2r_wNorm4 h hh, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hh.le _)
  have e : (WithLp.toLp 4 (v + w) : PiLp 4 fun _ : Site L => ℂ) =
      WithLp.toLp 4 v + WithLp.toLp 4 w := rfl
  rw [e]
  exact norm_add_le _ _

/-- `wNorm` depends only on the moduli of the coordinates. -/
private theorem i2r_wNorm_congr (p : ℝ) (c : Site L → ℝ) (v w : Site L → ℂ)
    (h : ∀ a, ‖v a‖ = ‖w a‖) : wNorm p c v = wNorm p c w := by
  unfold wNorm
  simp only [h]

/-- With `G` symmetric, `|(C^* v)_a| = |(C v̄)_a|`. -/
private theorem i2r_CH (d : RespData L) (hsym : ∀ i j, d.G i j = d.G j i)
    (v : Site L → ℂ) (a : Site L) : ‖(d.Cᴴ *ᵥ v) a‖ = ‖(d.C *ᵥ star v) a‖ := by
  have hC : ∀ i j, d.C i j = d.C j i := by
    intro i j; simp only [RespData.C, of_apply, hsym i j]; ring
  have e : (d.Cᴴ *ᵥ v) a = star ((d.C *ᵥ star v) a) := by
    simp only [mulVec, dotProduct, conjTranspose_apply, Pi.star_apply, star_sum, star_mul',
      star_star]
    exact Finset.sum_congr rfl fun b _ => by rw [hC b a]
  rw [e, norm_star]

omit [NeZero L] in
/-- Restriction commutes with conjugation. -/
private theorem i2r_restrict_star (U : Finset (Site L)) (x : Site L → ℂ) :
    restrictTo U (star x) = star (restrictTo U x) := by
  funext a
  simp only [restrictTo, Pi.star_apply]
  split_ifs <;> simp

/-- `ρ_{xB}` lies in `[0, L]` when `h ≤ 1`. -/
private theorem i2r_rhoSet_bounds (d : RespData L) (hh1 : d.h ≤ 1) (U : Finset (Site L))
    (a : Site L) : 0 ≤ rhoSet d U a ∧ rhoSet d U a ≤ L := by
  have hs1 : Real.sqrt d.h ≤ 1 := Real.sqrt_le_one.2 hh1
  have hr : ∀ b, 0 ≤ d.rho a b ∧ d.rho a b ≤ L := fun b => by
    refine ⟨by simp only [RespData.rho]; positivity, ?_⟩
    calc d.rho a b = (torusDist a b : ℝ) * Real.sqrt d.h := rfl
      _ ≤ (L : ℝ) * 1 :=
          mul_le_mul (i2r_dist_le a b) hs1 (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      _ = L := mul_one _
  unfold rhoSet
  split_ifs with hne
  · obtain ⟨b, hb, hb'⟩ := Finset.exists_mem_eq_inf' hne (d.rho a)
    refine ⟨?_, (Finset.inf'_le _ hne.choose_spec).trans (hr _).2⟩
    rw [hb']
    exact (hr b).1
  · exact ⟨le_rfl, Nat.cast_nonneg _⟩

/-- `CellWeighted` in fixed-norm form: for `w` supported on a cell,
`‖[W]βG w‖_{4,h} ≤ C ‖w‖_{4/3,h}`. -/
private theorem i2r_cw_fixed (d : RespData L) (G : CellGrid L) (k : ℕ) (C : ℝ)
    (hy : ∀ a, 0 < d.y a) (hβ : 0 < d.β) (hm : 0 < d.m) (hCW : CellWeighted d k C G)
    (I : Fin G.k₁ × Fin G.k₂) (w : Site L → ℂ) (hw : restrictTo (cellSet G I) w = w) :
    wNorm 4 (fun _ => d.h) (fun a => (((1 + rhoSet d (cellSet G I) a) ^ k : ℝ) : ℂ) *
        (((d.β : ℂ) • d.G) *ᵥ w) a) ≤ C * wNorm (4 / 3) (fun _ => d.h) w := by
  have hsqrt : ∀ b, ((Real.sqrt (d.y b) : ℝ) : ℂ) ≠ 0 := fun b => by
    exact_mod_cast (Real.sqrt_pos.2 (hy b)).ne'
  have hCW' := hCW d.C (Set.mem_insert _ _) I (fun b => w b / ((Real.sqrt (d.y b) : ℝ) : ℂ))
  have hres : restrictTo (cellSet G I) (fun b => w b / ((Real.sqrt (d.y b) : ℝ) : ℂ)) =
      fun b => w b / ((Real.sqrt (d.y b) : ℝ) : ℂ) := by
    funext b
    simp only [restrictTo]
    split_ifs with hb
    · rfl
    · have : w b = 0 := by
        have := congrFun hw b
        simp only [restrictTo, hb, ite_false] at this
        exact this.symm
      rw [this, zero_div]
  have hmul : (fun b => ((Real.sqrt (d.y b) : ℝ) : ℂ) *
      (w b / ((Real.sqrt (d.y b) : ℝ) : ℂ))) = w := by
    funext b
    field_simp [hsqrt b]
  have hfx := ct_fixednorm_cell d hy hβ hm (fun y => (1 + rhoSet d (cellSet G I) y) ^ k)
    (fun b => w b / ((Real.sqrt (d.y b) : ℝ) : ℂ))
  rw [hres] at hCW'
  rw [hfx.1, hfx.2, hmul] at hCW'
  exact hCW'

/-- `CellWeighted` from its fixed-norm form, for a symmetric resolvent. -/
private theorem i2r_cw_of_fixed (d : RespData L) (G : CellGrid L) (k : ℕ) (C : ℝ)
    (hy : ∀ a, 0 < d.y a) (hβ : 0 < d.β) (hm : 0 < d.m)
    (hsym : ∀ i j, d.G i j = d.G j i)
    (hfix : ∀ (I : Fin G.k₁ × Fin G.k₂) (w : Site L → ℂ), restrictTo (cellSet G I) w = w →
      wNorm 4 (fun _ => d.h) (fun a => (((1 + rhoSet d (cellSet G I) a) ^ k : ℝ) : ℂ) *
        (((d.β : ℂ) • d.G) *ᵥ w) a) ≤ C * wNorm (4 / 3) (fun _ => d.h) w) :
    CellWeighted d k C G := by
  have hCcase : ∀ (I : Fin G.k₁ × Fin G.k₂) (x : Site L → ℂ),
      wNorm 4 d.mass (fun y => ((1 + rhoSet d (cellSet G I) y) ^ k : ℝ) *
        (d.C *ᵥ restrictTo (cellSet G I) x) y) ≤
        C * wNorm (4 / 3) d.mass (restrictTo (cellSet G I) x) := by
    intro I x
    have hfx := ct_fixednorm_cell d hy hβ hm (fun y => (1 + rhoSet d (cellSet G I) y) ^ k)
      (restrictTo (cellSet G I) x)
    rw [hfx.1, hfx.2]
    refine hfix I _ ?_
    funext b
    simp only [restrictTo]
    split_ifs <;> simp
  intro S hS I x
  rcases hS with rfl | hS
  · exact hCcase I x
  · rw [Set.mem_singleton_iff] at hS
    subst hS
    have e1 : wNorm 4 d.mass (fun y => ((1 + rhoSet d (cellSet G I) y) ^ k : ℝ) *
        (d.Cᴴ *ᵥ restrictTo (cellSet G I) x) y) =
        wNorm 4 d.mass (fun y => ((1 + rhoSet d (cellSet G I) y) ^ k : ℝ) *
        (d.C *ᵥ restrictTo (cellSet G I) (star x)) y) := by
      apply i2r_wNorm_congr
      intro a
      rw [norm_mul, norm_mul, i2r_CH d hsym, i2r_restrict_star]
    have e2 : wNorm (4 / 3) d.mass (restrictTo (cellSet G I) x) =
        wNorm (4 / 3) d.mass (restrictTo (cellSet G I) (star x)) := by
      apply i2r_wNorm_congr
      intro a
      rw [i2r_restrict_star, Pi.star_apply, norm_star]
    rw [e1, e2]
    exact hCcase I (star x)

/-- The weighted `ℓ⁴` norm of `W · (β E w)` for an entrywise small `E` and a bounded weight. -/
private theorem i2r_cw_err (h₀ β ε K : ℝ) (hh0 : 0 < h₀) (hβ0 : 0 ≤ β) (hε0 : 0 ≤ ε)
    (E : Matrix (Site L) (Site L) ℂ) (hE : ∀ a b, ‖E a b‖ ≤ ε) (W : Site L → ℝ)
    (hW0 : ∀ a, 0 ≤ W a) (hWK : ∀ a, W a ≤ K) (w : Site L → ℂ) :
    wNorm 4 (fun _ => h₀) (fun a => ((W a : ℝ) : ℂ) * (((β : ℂ) • E) *ᵥ w) a) ≤
      h₀ ^ (-(1 / 4 : ℝ)) * h₀ ^ (-(1 / 4 : ℝ)) * ((L : ℝ) ^ 4 * K * β * ε) *
        wNorm (4 / 3) (fun _ => h₀) w := by
  set Ψ := wNorm (4 / 3) (fun _ => h₀) w with hΨ
  have hK0 : 0 ≤ K := by
    have := hWK (Classical.arbitrary _)
    exact (hW0 _).trans this
  have hq : h₀ ^ (-(1 / 4 : ℝ)) * h₀ ^ (1 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add hh0]; norm_num
  have hΨ0 : 0 ≤ Ψ := by
    rw [hΨ]; unfold wNorm; positivity
  have hw : ∀ b, ‖w b‖ ≤ h₀ ^ (-(1 / 4 : ℝ)) * Ψ := fun b => by
    have h1 := i2r_wNorm43_ge h₀ hh0 w b
    calc ‖w b‖ = h₀ ^ (-(1 / 4 : ℝ)) * (h₀ ^ (1 / 4 : ℝ) * ‖w b‖) := by
          rw [← mul_assoc, hq, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hh0.le _)
  have hμ : ∀ a, ‖((W a : ℝ) : ℂ) * (((β : ℂ) • E) *ᵥ w) a‖ ≤
      K * ((L : ℝ) ^ 2 * (β * ε * (h₀ ^ (-(1 / 4 : ℝ)) * Ψ))) := fun a => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW0 a)]
    refine mul_le_mul (hWK a) ?_ (norm_nonneg _) hK0
    calc ‖(((β : ℂ) • E) *ᵥ w) a‖ = ‖∑ b, (β : ℂ) * E a b * w b‖ := by
          simp only [mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
      _ ≤ ∑ b : Site L, β * ε * (h₀ ^ (-(1 / 4 : ℝ)) * Ψ) := (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun b _ => by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ0]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hE a b) hβ0) (hw b) (norm_nonneg _)
              (by positivity))
      _ = (L : ℝ) ^ 2 * (β * ε * (h₀ ^ (-(1 / 4 : ℝ)) * Ψ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, i2r_card]
  have h1 := i2r_lp4_le (fun a => ((W a : ℝ) : ℂ) * (((β : ℂ) • E) *ᵥ w) a) _
    (by positivity) hμ
  rw [i2r_wNorm4 h₀ hh0, i2r_card] at *
  calc h₀ ^ (-(1 / 4 : ℝ)) * ‖(WithLp.toLp 4 fun a => ((W a : ℝ) : ℂ) *
          (((β : ℂ) • E) *ᵥ w) a : PiLp 4 fun _ : Site L => ℂ)‖
      ≤ h₀ ^ (-(1 / 4 : ℝ)) * ((L : ℝ) ^ 2 * (K * ((L : ℝ) ^ 2 *
          (β * ε * (h₀ ^ (-(1 / 4 : ℝ)) * Ψ))))) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hh0.le _)
    _ = h₀ ^ (-(1 / 4 : ℝ)) * h₀ ^ (-(1 / 4 : ℝ)) * ((L : ℝ) ^ 4 * K * β * ε) * Ψ := by ring

/-- `CellWeighted` transfers to a state with the same `m`, `β` and an entrywise close resolvent:
the constant grows by one when `L⁵ (1 + L)^k ε ≤ 1`. -/
private theorem i2r_cw_transfer (d d' : RespData L) (G : CellGrid L) (k : ℕ) (C ε : ℝ)
    (hm : d'.m = d.m) (hβ : d'.β = d.β) (hm0 : 0 < d.m) (hβ0 : 0 < d.β) (hβ1 : d.β ≤ 1)
    (hmV : d.m ≤ (L : ℝ) ^ 2) (hy : ∀ a, 0 < d.y a) (hy' : ∀ a, 0 < d'.y a)
    (hsym : ∀ i j, d'.G i j = d'.G j i) (hε : ∀ a b, ‖d'.G a b - d.G a b‖ ≤ ε)
    (hh1 : d.β / d.m ≤ 1) (hsm : (L : ℝ) ^ 5 * (1 + L) ^ k * ε ≤ 1)
    (hCW : CellWeighted d k C G) {C' : ℝ} (hC' : C + 1 ≤ C') : CellWeighted d' k C' G := by
  have hh0 : 0 < d.β / d.m := div_pos hβ0 hm0
  have hhh : d'.h = d.h := by simp only [RespData.h, hm, hβ]
  have hh0' : 0 < d.h := hh0
  have hrho : d'.rho = d.rho := by
    funext a b
    simp only [RespData.rho, hhh]
  have hrs : ∀ U : Finset (Site L), rhoSet d' U = rhoSet d U := fun U => by
    funext a
    simp only [rhoSet, hrho]
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε (Classical.arbitrary _) (Classical.arbitrary _))
  have hh1' : d.h ≤ 1 := hh1
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  refine i2r_cw_of_fixed d' G k C' hy' (by rw [hβ]; exact hβ0) (by rw [hm]; exact hm0)
    hsym fun I w hw => ?_
  rw [hhh, hβ]
  simp only [hrs]
  have hmain := i2r_cw_fixed d G k C hy hβ0 hm0 hCW I w hw
  have herr := i2r_cw_err (L := L) d.h d.β ε ((1 + L) ^ k) hh0' hβ0.le hε0
    (d'.G - d.G) (fun a b => by simpa using hε a b)
    (fun a => (1 + rhoSet d (cellSet G I) a) ^ k)
    (fun a => pow_nonneg (by linarith [(i2r_rhoSet_bounds d hh1' (cellSet G I) a).1]) _)
    (fun a => pow_le_pow_left₀
      (by linarith [(i2r_rhoSet_bounds d hh1' (cellSet G I) a).1])
      (by linarith [(i2r_rhoSet_bounds d hh1' (cellSet G I) a).2]) k) w
  have hsplit : (fun a => (((1 + rhoSet d (cellSet G I) a) ^ k : ℝ) : ℂ) *
        (((d.β : ℂ) • d'.G) *ᵥ w) a) =
      (fun a => (((1 + rhoSet d (cellSet G I) a) ^ k : ℝ) : ℂ) * (((d.β : ℂ) • d.G) *ᵥ w) a) +
      (fun a => (((1 + rhoSet d (cellSet G I) a) ^ k : ℝ) : ℂ) *
        (((d.β : ℂ) • (d'.G - d.G)) *ᵥ w) a) := by
    funext a
    simp only [Pi.add_apply, smul_sub, Matrix.sub_mulVec, Pi.sub_apply]
    ring
  have hsq : Real.sqrt d.h = d.h ^ (1 / 4 : ℝ) * d.h ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hh0']; norm_num
  have hq : d.h ^ (-(1 / 4 : ℝ)) * d.h ^ (1 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add hh0']; norm_num
  have hβs : d.β = Real.sqrt (d.β * d.m) * Real.sqrt d.h := by
    rw [← Real.sqrt_mul (by positivity)]
    have : d.β * d.m * d.h = d.β ^ 2 := by simp only [RespData.h]; field_simp
    rw [this, Real.sqrt_sq hβ0.le]
  have hβm : Real.sqrt (d.β * d.m) ≤ L := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have key : d.h ^ (-(1 / 4 : ℝ)) * d.h ^ (-(1 / 4 : ℝ)) *
      ((L : ℝ) ^ 4 * (1 + L) ^ k * d.β * ε) =
      (L : ℝ) ^ 4 * (1 + L) ^ k * ε * Real.sqrt (d.β * d.m) := by
    have e1 : d.β = Real.sqrt (d.β * d.m) * (d.h ^ (1 / 4 : ℝ) * d.h ^ (1 / 4 : ℝ)) := by
      rw [← hsq]; exact hβs
    calc _ = (L : ℝ) ^ 4 * (1 + L) ^ k * ε * Real.sqrt (d.β * d.m) *
          (d.h ^ (-(1 / 4 : ℝ)) * d.h ^ (1 / 4 : ℝ)) ^ 2 := by
          conv_lhs => rw [e1]
          ring
      _ = _ := by rw [hq]; ring
  have hfac : d.h ^ (-(1 / 4 : ℝ)) * d.h ^ (-(1 / 4 : ℝ)) *
      ((L : ℝ) ^ 4 * (1 + L) ^ k * d.β * ε) ≤ 1 := by
    rw [key]
    calc (L : ℝ) ^ 4 * (1 + L) ^ k * ε * Real.sqrt (d.β * d.m)
        ≤ (L : ℝ) ^ 4 * (1 + L) ^ k * ε * L :=
          mul_le_mul_of_nonneg_left hβm (by positivity)
      _ = (L : ℝ) ^ 5 * (1 + L) ^ k * ε := by ring
      _ ≤ 1 := hsm
  have hΨ0 : 0 ≤ wNorm (4 / 3) (fun _ => d.h) w := by unfold wNorm; positivity
  rw [hsplit]
  calc wNorm 4 (fun _ => d.h) (_ + _)
      ≤ _ + _ := i2r_wNorm4_add d.h hh0' _ _
    _ ≤ C * wNorm (4 / 3) (fun _ => d.h) w + 1 * wNorm (4 / 3) (fun _ => d.h) w :=
        add_le_add hmain (herr.trans (mul_le_mul_of_nonneg_right hfac hΨ0))
    _ = (C + 1) * wNorm (4 / 3) (fun _ => d.h) w := by ring
    _ ≤ C' * wNorm (4 / 3) (fun _ => d.h) w := mul_le_mul_of_nonneg_right hC' hΨ0

end CellW

section Cell

variable {L : ℕ} [NeZero L]

/-- A lattice square of side `R` has at most `R²` sites. -/
private theorem i2r_card_sqrW (x₀ y₀ : ZMod L) (R : ℕ) :
    ((sqrW x₀ y₀ R).card : ℝ) ≤ (R : ℝ) ^ 2 := by
  have h : (sqrW x₀ y₀ R).card ≤ (Finset.range R ×ˢ Finset.range R).card := by
    refine Finset.card_le_card_of_injOn (fun a => ((a.1 - x₀).val, (a.2 - y₀).val)) ?_ ?_
    · intro a ha
      simp only [sqrW, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      exact ha
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      have h1 := ZMod.val_injective L hab.1
      have h2 := ZMod.val_injective L hab.2
      exact Prod.ext (sub_left_inj.1 h1) (sub_left_inj.1 h2)
  rw [Finset.card_product, Finset.card_range] at h
  have : ((sqrW x₀ y₀ R).card : ℝ) ≤ ((R * R : ℕ) : ℝ) := by exact_mod_cast h
  rw [sq]
  exact_mod_cast this

/-- A cell of a comparable grid lies in a lattice square of side `R ≥ κ₊ ℓ`. -/
private theorem i2r_cell_sub {G : CellGrid L} {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    (I : Fin G.k₁ × Fin G.k₂) (R : ℕ) (hR : κp * ℓ ≤ R) :
    ∃ x₀ y₀ : ZMod L, cellSet G I ⊆ sqrW x₀ y₀ R := by
  obtain ⟨ax, lx, -, -, hxc, -, hlx⟩ := hG.1 I.1
  obtain ⟨ay, ly, -, -, hyc, -, hly⟩ := hG.2 I.2
  refine ⟨ax, ay, fun a ha => ?_⟩
  have ha' : G.cell a = I := (Finset.mem_filter.1 ha).2
  have h1 : G.cx a.1 = I.1 := (Prod.ext_iff.1 ha').1
  have h2 : G.cy a.2 = I.2 := (Prod.ext_iff.1 ha').2
  have hx := (hxc a.1).1 h1
  have hy := (hyc a.2).1 h2
  have hlxR : lx ≤ R := by exact_mod_cast hlx.trans hR
  have hlyR : ly ≤ R := by exact_mod_cast hly.trans hR
  simp only [sqrW, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨lt_of_lt_of_le hx hlxR, lt_of_lt_of_le hy hlyR⟩

/-- The cell sums of the field of a state `Δ`-close to one with the empirical error `1`:
`√h ‖1_U ν'‖₂ ≤ 3 (1 + |C_m|)(max(κ₊, ρ₀) + 1)`. -/
private theorem i2r_cell_sum (d : RespData L) (ν' : Site L → ℂ) (m : ℂ)
    (Cm κm κp ρ₀ Δ : ℝ) (G : CellGrid L) (hh0 : 0 < d.h) (hh1 : d.h ≤ 1) (hρ : 0 < ρ₀)
    (hΔ : Δ ≤ 1) (hΔν : ∀ a, ‖ν' a - d.ν a‖ ≤ Δ) (hm : ‖m‖ ≤ Cm) (hE : EmpErr d m ρ₀ 1)
    (hcomp : G.Comparable κm κp (ellOf d)) (I : Fin G.k₁ × Fin G.k₂) :
    Real.sqrt d.h * Real.sqrt (∑ a ∈ cellSet G I, ‖ν' a‖ ^ 2) ≤
      3 * (1 + |Cm|) * (max κp ρ₀ + 1) := by
  have hΔ0 : 0 ≤ Δ := (norm_nonneg _).trans (hΔν (Classical.arbitrary _))
  have hs0 : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh0
  have hs1 : Real.sqrt d.h ≤ 1 := Real.sqrt_le_one.2 hh1
  have hℓ : ellOf d = 1 / Real.sqrt d.h := rfl
  have hsℓ : Real.sqrt d.h * ellOf d = 1 := by rw [hℓ]; field_simp
  have hℓ0 : 0 < ellOf d := by rw [hℓ]; positivity
  set μ := max κp ρ₀ with hμ
  have hμ0 : 0 < μ := lt_of_lt_of_le hρ (le_max_right _ _)
  set R : ℕ := ⌈μ * ellOf d⌉₊ with hR
  have hRge : μ * ellOf d ≤ R := Nat.le_ceil _
  have hRlt : (R : ℝ) < μ * ellOf d + 1 := Nat.ceil_lt_add_one (by positivity)
  have hκR : κp * ellOf d ≤ R :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hℓ0.le).trans hRge
  have hρR : ρ₀ * ellOf d ≤ R :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hℓ0.le).trans hRge
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  obtain ⟨x₀, y₀, hsub⟩ := i2r_cell_sub hcomp I R hκR
  have hemp := hE x₀ y₀ R hρR
  rw [one_mul] at hemp
  have hemp2 : ∑ a ∈ sqrW x₀ y₀ R, ‖d.ν a - m‖ ^ 2 ≤ (R : ℝ) ^ 2 :=
    (Real.sqrt_le_left hR0).1 hemp
  have hcard := i2r_card_sqrW x₀ y₀ R
  have hCm0 : 0 ≤ Cm := (norm_nonneg _).trans hm
  have hm2 : ‖m‖ ^ 2 ≤ Cm ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hm 2
  have hpt : ∀ a, ‖ν' a‖ ^ 2 ≤ 3 * (‖d.ν a - m‖ ^ 2 + Δ ^ 2 + Cm ^ 2) := fun a => by
    have h1 : ‖ν' a‖ ≤ ‖d.ν a - m‖ + Δ + ‖m‖ := by
      calc ‖ν' a‖ = ‖(ν' a - d.ν a) + (d.ν a - m) + m‖ := by ring_nf
        _ ≤ ‖ν' a - d.ν a‖ + ‖d.ν a - m‖ + ‖m‖ := norm_add₃_le
        _ ≤ ‖d.ν a - m‖ + Δ + ‖m‖ := by linarith [hΔν a]
    have h2 : ‖ν' a‖ ^ 2 ≤ (‖d.ν a - m‖ + Δ + ‖m‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖d.ν a - m‖ - Δ), sq_nonneg (‖d.ν a - m‖ - ‖m‖), sq_nonneg (Δ - ‖m‖)]
  have hsum : ∑ a ∈ cellSet G I, ‖ν' a‖ ^ 2 ≤ (3 * (R : ℝ) * (1 + |Cm|)) ^ 2 := by
    calc ∑ a ∈ cellSet G I, ‖ν' a‖ ^ 2 ≤ ∑ a ∈ sqrW x₀ y₀ R, ‖ν' a‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => sq_nonneg _
      _ ≤ ∑ a ∈ sqrW x₀ y₀ R, 3 * (‖d.ν a - m‖ ^ 2 + Δ ^ 2 + Cm ^ 2) :=
          Finset.sum_le_sum fun a _ => hpt a
      _ = 3 * ((∑ a ∈ sqrW x₀ y₀ R, ‖d.ν a - m‖ ^ 2) +
            (sqrW x₀ y₀ R).card * (Δ ^ 2 + Cm ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ 3 * ((R : ℝ) ^ 2 + (R : ℝ) ^ 2 * (1 + Cm ^ 2)) := by
          have h1 : (sqrW x₀ y₀ R).card * (Δ ^ 2 + Cm ^ 2) ≤ (R : ℝ) ^ 2 * (1 + Cm ^ 2) :=
            mul_le_mul hcard (by nlinarith) (by positivity) (by positivity)
          linarith
      _ ≤ (3 * (R : ℝ) * (1 + |Cm|)) ^ 2 := by
          have : |Cm| ^ 2 = Cm ^ 2 := sq_abs _
          nlinarith [sq_nonneg (R : ℝ), abs_nonneg Cm,
            mul_nonneg (sq_nonneg (R : ℝ)) (abs_nonneg Cm)]
  have hsq : Real.sqrt (∑ a ∈ cellSet G I, ‖ν' a‖ ^ 2) ≤ 3 * (R : ℝ) * (1 + |Cm|) :=
    (Real.sqrt_le_left (by positivity)).2 hsum
  calc Real.sqrt d.h * Real.sqrt (∑ a ∈ cellSet G I, ‖ν' a‖ ^ 2)
      ≤ Real.sqrt d.h * (3 * (R : ℝ) * (1 + |Cm|)) := mul_le_mul_of_nonneg_left hsq hs0.le
    _ = 3 * (1 + |Cm|) * (Real.sqrt d.h * R) := by ring
    _ ≤ 3 * (1 + |Cm|) * (μ + 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc Real.sqrt d.h * R ≤ Real.sqrt d.h * (μ * ellOf d + 1) :=
              mul_le_mul_of_nonneg_left hRlt.le hs0.le
          _ = μ * (Real.sqrt d.h * ellOf d) + Real.sqrt d.h := by ring
          _ ≤ μ + 1 := by rw [hsℓ]; linarith

end Cell

section State

variable {L : ℕ} [NeZero L]

/-- `Ĥ_w = Ĥ_v + diag(w − v)`. -/
private theorem i2r_ham_diff (v w : Site L → ℝ) :
    torusHam L w = torusHam L v + Matrix.diagonal (w - v) := by
  ext i j
  simp only [torusHam, Matrix.add_apply, Matrix.diagonal_apply, Pi.sub_apply]
  split_ifs <;> ring

/-- The scaled pencil of (40.6) at the potential `vk` is the pencil of the base `ctNative` at
`v₀` shifted by `Z = Y(vk − v₀) + Yz a` and the diagonal `−iYδ`. -/
private theorem i2r_pencil_eq (Y E δ z η β : ℝ) (v₀ vk a Zs : Site L → ℝ) (hβ : β = Y ^ 2 * η)
    (hZs : Zs = Y • (vk - v₀) + (Y * z) • a) (νs : Site L → ℂ) :
    fieldPencil ((Y : ℂ) • ((torusHam L vk).map (fun t => (t : ℂ)) +
      (z : ℂ) • diagonal (fun x => ((a x : ℝ) : ℂ)) - (Complex.I * δ) • 1)) (Y * E) (Y ^ 2 * η) νs =
    fieldPencil (respHam' (ctNative Y E v₀) Zs +
      diagonal (fun _ : Site L => -(Complex.I * ((Y * δ : ℝ) : ℂ)))) 0 β νs := by
  have hZ : ∀ i, Zs i = Y * (vk i - v₀ i) + Y * z * a i := fun i => by
    rw [hZs]; simp
  have hH : ∀ i j, torusHam L vk i j =
      torusHam L v₀ i j + (if i = j then vk i - v₀ i else 0) := fun i j => by
    rw [i2r_ham_diff v₀ vk]
    simp [Matrix.diagonal_apply]
  subst hβ
  ext i j
  by_cases h : i = j
  · subst h
    simp only [fieldPencil, respHam', ctNative, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.map_apply, diagonal_apply_eq, Matrix.one_apply_eq, smul_eq_mul,
      hH, hZ, ite_true]
    push_cast
    ring
  · simp only [fieldPencil, respHam', ctNative, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.map_apply, diagonal_apply_ne _ h, Matrix.one_apply_ne h,
      smul_eq_mul, hH, h, ite_false]
    push_cast
    ring

/-- The regularized state of (40.6) at real `z` is the state with the field `ν'` of the
perturbed positive root. -/
private theorem i2r_regState_eq (Y E δ γ s z : ℝ) (v₀ vk a Zs : Site L → ℝ) (hY : 0 < Y)
    (hγ : 0 < γ) (hδ : 0 < δ) (ha : ∀ x, 0 ≤ a x) (hZs : Zs = Y • (vk - v₀) + (Y * z) • a)
    (ν' : Site L → ℂ)
    (hroot : IsPositiveRoot (respHam' (ctNative Y E v₀) Zs +
      diagonal (fun _ : Site L => -(Complex.I * ((Y * δ : ℝ) : ℂ)))) 0 (remVar γ s) ν') :
    ctRegState Y E δ γ s vk a (z : ℂ) =
      ⟨1 / γ, remVar γ s, (fieldPencil (respHam' (ctNative Y E v₀) Zs +
        diagonal (fun _ : Site L => -(Complex.I * ((Y * δ : ℝ) : ℂ)))) 0 (remVar γ s) ν')⁻¹,
        ν'⟩ := by
  have hβ0 : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = remVar γ s / Y ^ 2 := ⟨_, rfl⟩
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hβη : remVar γ s = Y ^ 2 * η := by rw [hη]; field_simp
  have hpe := i2r_pencil_eq Y E δ z η (remVar γ s) v₀ vk a Zs hβη hZs ν'
  obtain ⟨hs1, hs2, hs3⟩ := hroot
  have hsc := ctRoot_scaled (torusHam L vk) a E δ η Y hY (z : ℂ) ν' (by rw [hpe]; exact hs1)
    (fun x => by rw [hpe]; exact hs2 x) (fun x => (hs3 x).le)
  have huniq := ctRoot_exists_unique (torusHam L vk) (i2r_ham_symm vk) a ha E δ η hδ hη0
    (z : ℂ) (by simp)
  have hctRoot : ctRoot (torusHam L vk) a E δ η (z : ℂ) = fun x => (Y : ℂ) * ν' x := by
    have hex : ∃ ν, IsCtRoot (torusHam L vk) a E δ η (z : ℂ) ν := ⟨_, hsc.1⟩
    unfold ctRoot
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact huniq.unique hex.choose_spec hsc.1
  unfold ctRegState
  rw [← hη, hctRoot, hsc.2, hpe]
  have hYc : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have hY1 : ((Y⁻¹ : ℝ) : ℂ) * (Y : ℂ) = 1 := by
    push_cast
    field_simp
  simp only [RespData.mk.injEq]
  refine ⟨trivial, trivial, ?_, ?_⟩
  · rw [smul_smul, hY1, one_smul]
  · funext x
    rw [← mul_assoc, hY1, one_mul]

omit [NeZero L] in
/-- A real symmetric base matrix shifted by a real diagonal is real symmetric. -/
private theorem i2r_realSym_add {H0 : Matrix (Site L) (Site L) ℂ} (hH : RealSym H0)
    (Z : Site L → ℝ) : RealSym (respHam' H0 Z) := by
  refine ⟨hH.1.add (isHermitian_diagonal_of_self_adjoint _
    (funext fun x => Complex.conj_ofReal (Z x))), fun x z => ?_⟩
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [hH.2 x z, h2, add_zero]

/-- The inverse of the pencil of a symmetric matrix is symmetric. -/
private theorem i2r_inv_symm {H : Matrix (Site L) (Site L) ℂ} (hH : Hᵀ = H) (E β : ℝ)
    (w : Site L → ℂ) (x a : Site L) :
    (fieldPencil H E β w)⁻¹ x a = (fieldPencil H E β w)⁻¹ a x := by
  have hT : (fieldPencil H E β w)ᵀ = fieldPencil H E β w := by
    rw [root_pencil_eq, transpose_sub, diagonal_transpose, hH]
  rw [← Matrix.transpose_apply (fieldPencil H E β w)⁻¹ a x, transpose_nonsing_inv, hT]

/-- The operator bound is monotone in the constant. -/
private theorem i2r_opNorm_mono {M : Matrix (Site L) (Site L) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (h : OpNormLe M s) : OpNormLe M t := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun _ _ => by positivity))

omit [NeZero L] in
/-- Numeric facts for `0 < b ≤ 1/10`. -/
private theorem i2r_bfacts {b : ℝ} (hb : 0 < b) (hb10 : b ≤ 1 / 10) :
    1 ≤ b ^ (-(1 / 100 : ℝ)) ∧ b ≤ (b ^ (-(1 / 100 : ℝ)))⁻¹ ∧
      4 * b ^ (-(5 : ℝ)) * b ^ (100 : ℕ) ≤ b ∧ b ^ (-(1 / 100 : ℝ)) / 2 ≤ b ^ (-(1 / 10 : ℝ)) := by
  have hb1 : b ≤ 1 := by linarith
  refine ⟨Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb hb1 (by norm_num), ?_, ?_, ?_⟩
  · rw [Real.rpow_neg hb.le, inv_inv]
    calc b = b ^ (1 : ℝ) := (Real.rpow_one b).symm
      _ ≤ b ^ (1 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hb hb1 (by norm_num)
  · have e : b ^ (-(5 : ℝ)) * b ^ (100 : ℕ) = b ^ 95 := by
      rw [Real.rpow_neg hb.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    have h94 : b ^ 94 ≤ b := pow_le_of_le_one hb.le hb1 (by norm_num)
    calc 4 * b ^ (-(5 : ℝ)) * b ^ (100 : ℕ) = 4 * (b ^ (-(5 : ℝ)) * b ^ (100 : ℕ)) := by ring
      _ = 4 * b ^ 94 * b := by rw [e]; ring
      _ ≤ b := by nlinarith
  · exact (half_le_self (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_ge hb hb1 (by norm_num))

omit [NeZero L] in
/-- The field test at one site: a field moved by at most `Δ ≤ 1/B` from one with
`‖ν‖ + 1/y ≤ env ≤ B/2` keeps `y' ≥ y/2` and `‖ν'‖ + 1/y' ≤ 2B`. -/
private theorem i2r_fieldtest {ν ν' : ℂ} {Δ env B : ℝ} (hB1 : 1 ≤ B) (henv : env ≤ B / 2)
    (hy : 0 < ν.im) (h1 : ‖ν‖ + 1 / ν.im ≤ env) (hΔ : ‖ν' - ν‖ ≤ Δ) (hΔB : Δ ≤ 1 / B)
    (hΔ1 : Δ ≤ 1) : 0 < ν'.im ∧ ν.im / 2 ≤ ν'.im ∧ ‖ν'‖ + 1 / ν'.im ≤ 2 * B := by
  have hB0 : 0 < B := lt_of_lt_of_le one_pos hB1
  have h1y : 1 / ν.im ≤ env := by linarith [norm_nonneg ν]
  have h2y : 1 / ν.im ≤ B / 2 := h1y.trans henv
  have hy2 : 2 / B ≤ ν.im := by
    rw [div_le_iff₀ hB0]
    rw [div_le_iff₀ hy] at h2y
    nlinarith
  have hΔy : Δ ≤ ν.im / 2 := by
    calc Δ ≤ 1 / B := hΔB
      _ = (2 / B) / 2 := by ring
      _ ≤ ν.im / 2 := by linarith
  have him : ν.im - Δ ≤ ν'.im := by
    have h3 : (ν - ν').im ≤ ‖ν - ν'‖ := Complex.im_le_norm _
    rw [Complex.sub_im, norm_sub_rev] at h3
    linarith
  have hy'2 : ν.im / 2 ≤ ν'.im := by linarith
  have hy'0 : 0 < ν'.im := lt_of_lt_of_le (by positivity) hy'2
  have hinv : 1 / ν'.im ≤ 2 * (1 / ν.im) := by
    rw [div_le_iff₀ hy'0]
    have : 1 / ν.im * ν.im = 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hy'2 (by positivity : (0 : ℝ) ≤ 2 * (1 / ν.im))]
  have hnorm : ‖ν'‖ ≤ ‖ν‖ + Δ := by
    have := norm_sub_norm_le ν' ν
    linarith
  refine ⟨hy'0, hy'2, ?_⟩
  nlinarith [norm_nonneg ν]

omit [NeZero L] in
/-- The smallness facts used for the moments and for `CellWeighted`. -/
private theorem i2r_small (o : ℕ) (hL1 : (1 : ℝ) ≤ L) {env ε β m : ℝ} (hε0 : 0 ≤ ε)
    (henv0 : 0 < env) (hm0 : 0 < m) (hβ1 : β ≤ 1) (hmV : m ≤ (L : ℝ) ^ 2)
    (hsm : (2 * (L : ℝ) ^ 2) ^ (o + 3) * ε * (1 + env) ≤ 1) :
    (∀ k, k ≤ 2 * o → β * m * env ^ 2 * ε ^ 4 * (L : ℝ) ^ 2 * (L : ℝ) ^ (2 * k) ≤ 1) ∧
      (L : ℝ) ^ 5 * (1 + L) ^ o * ε ≤ 1 := by
  have hL0 : (0 : ℝ) < L := by linarith
  have hX0 : 0 ≤ (2 * (L : ℝ) ^ 2) ^ (o + 3) * ε := by positivity
  have hX1 : (2 * (L : ℝ) ^ 2) ^ (o + 3) * ε ≤ 1 := by nlinarith
  have hXe : env * ((2 * (L : ℝ) ^ 2) ^ (o + 3) * ε) ≤ 1 := by nlinarith
  have hLpow : (L : ℝ) ^ (4 * o + 4) ≤ ((2 * (L : ℝ) ^ 2) ^ (o + 3)) ^ 4 := by
    calc (L : ℝ) ^ (4 * o + 4) ≤ (L : ℝ) ^ (8 * (o + 3)) := pow_le_pow_right₀ hL1 (by omega)
      _ = ((L : ℝ) ^ 2) ^ (4 * (o + 3)) := by rw [← pow_mul]; ring_nf
      _ ≤ (2 * (L : ℝ) ^ 2) ^ (4 * (o + 3)) :=
          pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (L : ℝ)]) _
      _ = ((2 * (L : ℝ) ^ 2) ^ (o + 3)) ^ 4 := by rw [← pow_mul]; ring_nf
  refine ⟨fun k hk => ?_, ?_⟩
  · have hβm : β * m ≤ (L : ℝ) ^ 2 := by
      calc β * m ≤ 1 * (L : ℝ) ^ 2 := mul_le_mul hβ1 hmV hm0.le zero_le_one
        _ = (L : ℝ) ^ 2 := one_mul _
    have hk4 : (L : ℝ) ^ (2 * k) ≤ (L : ℝ) ^ (4 * o) := pow_le_pow_right₀ hL1 (by omega)
    calc β * m * env ^ 2 * ε ^ 4 * (L : ℝ) ^ 2 * (L : ℝ) ^ (2 * k)
        ≤ (L : ℝ) ^ 2 * env ^ 2 * ε ^ 4 * (L : ℝ) ^ 2 * (L : ℝ) ^ (4 * o) := by gcongr
      _ = env ^ 2 * ε ^ 4 * (L : ℝ) ^ (4 * o + 4) := by ring
      _ ≤ env ^ 2 * ε ^ 4 * ((2 * (L : ℝ) ^ 2) ^ (o + 3)) ^ 4 := by gcongr
      _ = (env * ((2 * (L : ℝ) ^ 2) ^ (o + 3) * ε)) ^ 2 *
            ((2 * (L : ℝ) ^ 2) ^ (o + 3) * ε) ^ 2 := by ring
      _ ≤ 1 := by
          have h1 : (env * ((2 * (L : ℝ) ^ 2) ^ (o + 3) * ε)) ^ 2 ≤ 1 := by
            nlinarith [mul_nonneg henv0.le hX0]
          have h2 : ((2 * (L : ℝ) ^ 2) ^ (o + 3) * ε) ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg (env * ((2 * (L : ℝ) ^ 2) ^ (o + 3) * ε)),
            sq_nonneg ((2 * (L : ℝ) ^ 2) ^ (o + 3) * ε)]
  · have h1 : (1 + (L : ℝ)) ^ o ≤ (2 * (L : ℝ) ^ 2) ^ o :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) o
    have h2 : (L : ℝ) ^ 5 ≤ (2 * (L : ℝ) ^ 2) ^ 3 := by
      calc (L : ℝ) ^ 5 ≤ (L : ℝ) ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
        _ ≤ 8 * (L : ℝ) ^ 6 := by nlinarith [pow_pos hL0 6]
        _ = (2 * (L : ℝ) ^ 2) ^ 3 := by ring
    calc (L : ℝ) ^ 5 * (1 + L) ^ o * ε ≤ (2 * (L : ℝ) ^ 2) ^ 3 * (2 * (L : ℝ) ^ 2) ^ o * ε := by
          gcongr
      _ = (2 * (L : ℝ) ^ 2) ^ (o + 3) * ε := by rw [← pow_add]; ring_nf
      _ ≤ 1 := hX1

/-- The tests for a state `d'` with the same `m`, `β` as `d`, whose field moves by at most
`Δ ≤ 1/B` and resolvent entrywise by at most `ε`, when `d` has the field envelope
`env ≤ B/2`, empirical error `1`, comparable cells, `J₀ ≤ K₀`, `J_{2o} ≤ C_high` and (9.3). -/
private theorem i2r_tests (d d' : RespData L) (m : ℂ) (Gr : CellGrid L)
    (κm κp ρ₀ Cm q' env B Δ ε Chigh K₀ : ℝ) (o : ℕ) (hL1 : (1 : ℝ) ≤ L)
    (hm : d'.m = d.m) (hβ : d'.β = d.β) (hm0 : 0 < d.m) (hβ0 : 0 < d.β) (hβ1 : d.β ≤ 1)
    (hmV : d.m ≤ (L : ℝ) ^ 2) (hh1 : d.β / d.m ≤ 1) (hy : ∀ a, 0 < d.y a)
    (hfield : ∀ a, ‖d.ν a‖ + 1 / d.y a ≤ env) (henv : env ≤ B / 2) (hB1 : 1 ≤ B)
    (hΔ : ∀ a, ‖d'.ν a - d.ν a‖ ≤ Δ) (hΔB : Δ ≤ 1 / B) (hΔ1 : Δ ≤ 1)
    (hε : ∀ a b, ‖d'.G a b - d.G a b‖ ≤ ε) (hsym : ∀ i j, d'.G i j = d'.G j i)
    (hρ : 0 < ρ₀) (hCm : ‖m‖ ≤ Cm) (hemp : EmpErr d m ρ₀ 1)
    (hcomp : Gr.Comparable κm κp (ellOf d)) (hJ0 : d.J 0 ≤ K₀) (hJ2 : d.J (2 * o) ≤ Chigh)
    (hcw : CellWeighted d o Chigh Gr) (hCh : 0 < Chigh)
    (hsm : (2 * (L : ℝ) ^ 2) ^ (o + 3) * ε * (1 + env) ≤ 1)
    (hgap : OpNormLe (analyticQ d'.G d'.β) q') :
    CtRegTests d' q' (2 * B) (3 * (1 + |Cm|) * (max κp ρ₀ + 1)) (32 * (|K₀| + Chigh) + 64) o
      Gr := by
  have hfld : ∀ a, 0 < d'.y a ∧ d.y a / 2 ≤ d'.y a ∧ ‖d'.ν a‖ + 1 / d'.y a ≤ 2 * B := fun a =>
    i2r_fieldtest (ν := d.ν a) (ν' := d'.ν a) hB1 henv (hy a) (hfield a) (hΔ a) hΔB hΔ1
  have hdm : 0 < d.m := hm0
  have henv0 : 0 < env := by
    have h1 : 0 < 1 / d.y (Classical.arbitrary _) := by
      have := hy (Classical.arbitrary _); positivity
    have := hfield (Classical.arbitrary _)
    linarith [norm_nonneg (d.ν (Classical.arbitrary _))]
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε (Classical.arbitrary _) (Classical.arbitrary _))
  obtain ⟨hJerr, hsm'⟩ := i2r_small o hL1 hε0 henv0 hm0 hβ1 hmV hsm
  have hB' : ∀ a, 1 / d.y a ≤ env := fun a => by
    have := hfield a
    linarith [norm_nonneg (d.ν a)]
  have hy' : ∀ a, d.y a / 2 ≤ d'.y a := fun a => (hfld a).2.1
  have hJ0' := i2r_J_le d d' hm hβ hm0 hβ0 hy hy' (B := env) (ε := ε) hB' hε hh1 0
  have hJ2' := i2r_J_le d d' hm hβ hm0 hβ0 hy hy' (B := env) (ε := ε) hB' hε hh1 (2 * o)
  have hT0 := hJerr 0 (Nat.zero_le _)
  have hT2 := hJerr (2 * o) le_rfl
  have hk0 : K₀ ≤ |K₀| := le_abs_self _
  refine ⟨hgap, fun a => ⟨(hfld a).1, (hfld a).2.2⟩, fun I => ?_, ?_, ?_⟩
  · have hdh : d'.h = d.h := by simp only [RespData.h, hm, hβ]
    rw [hdh]
    have hh0 : 0 < d.h := div_pos hβ0 hm0
    exact i2r_cell_sum d (d'.ν) m Cm κm κp ρ₀ Δ Gr hh0 hh1 hρ hΔ1 hΔ
      hCm hemp hcomp I
  · nlinarith [hT0, hT2, hJ0, hJ2, hJ0', hJ2']
  · exact i2r_cw_transfer d d' Gr o Chigh ε hm hβ hm0 hβ0 hβ1 hmV hy (fun a => (hfld a).1) hsym hε
      hh1 hsm' hcw (by nlinarith [abs_nonneg K₀])

/-- One node of the regularized run: at a state of the real continuation that is in the domain and
satisfies `ContGood` with field envelope `env ≤ b^{−1/100}/2`, the regularized state of (40.6)
passes the tests `CtRegTests` at the gap `q′ ≥ q₂ + b⁸⁰`, field `2 b^{−1/100}`, cell bound
`3 (1 + |C_m|)(max κ₊ ρ₀ + 1)` and moments `32 (|K_low(0)| + C_high) + 64`. -/
private theorem i2r_node (q₂ cκ' : ℝ) (hq : 0 ≤ q₂ ∧ q₂ < 1) (hc : 0 < cκ' ∧ cκ' ≤ 1) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ → b ≤ 1 / 10 →
    ∀ (L : ℕ) [NeZero L] (q' ρ₀ κm κp Cm Y E z δ γ s env bf Bf mlo mhi Chigh : ℝ)
      (Klow : ℕ → ℝ) (o : ℕ) (m : ℂ) (Gr : CellGrid L) (v₀ vk a Zs : Site L → ℝ),
      q₂ + b ^ 80 ≤ q' → 0 < Chigh → 0 < ρ₀ → 0 < Y → 0 < γ → γ ≤ 1 → 1 / γ ≤ (L : ℝ) ^ 2 →
      0 < δ → (∀ x, 0 ≤ a x) → Zs = Y • (vk - v₀) + (Y * z) • a →
      1 + Real.log ((L : ℝ) ^ 2) ≤ b ^ (-(1 / 2 : ℝ)) →
      cκ' ^ 2 * b ≤ remVar γ s → remVar γ s ≤ 1 →
      env ≤ b ^ (-(1 / 100 : ℝ)) / 2 → Y * δ ≤ b ^ (100 : ℕ) →
      (∀ e : ℝ, 0 ≤ e → e ≤ b ^ (-(1 / 100 : ℝ)) / 2 →
        (2 * (L : ℝ) ^ 2) ^ (o + 3) * (10 * b ^ (-(9 : ℝ)) * (Y * δ)) * (1 + e) ≤ 1) →
      ‖m‖ ≤ Cm → (Zs, s) ∈ rootDomain' (ctNative Y E v₀) 0 γ →
      ContGood (stateData' (ctNative Y E v₀) 0 γ (Zs, s)) q₂ m ρ₀ 1 bf Bf mlo mhi Gr {0, 60}
        Klow o Chigh env →
      Gr.Comparable κm κp (ellOf (stateData' (ctNative Y E v₀) 0 γ (Zs, s))) →
      CtRegTests (ctRegState Y E δ γ s vk a (z : ℂ)) q' (2 * b ^ (-(1 / 100 : ℝ)))
        (3 * (1 + |Cm|) * (max κp ρ₀ + 1)) (32 * (|Klow 0| + Chigh) + 64) o Gr := by
  obtain ⟨b₀, hb₀, -, hct⟩ := ct_shift q₂ cκ' hq hc
  refine ⟨b₀, hb₀, fun b hb hbb₀ hb10 L _ q' ρ₀ κm κp Cm Y E z δ γ s env bf Bf mlo mhi Chigh Klow
    o m Gr v₀ vk a Zs hq' hCh hρ hY hγ0 hγ1 hγV hδ ha hZs hvol hβl hβ1 henv hu hsm hm hrd hcg
    hcomp => ?_⟩
  obtain ⟨hB1, hbB, hΔb, hB10⟩ := i2r_bfacts hb hb10
  have hB0 : 0 < b ^ (-(1 / 100 : ℝ)) := lt_of_lt_of_le one_pos hB1
  have hb1 : b ≤ 1 := by linarith
  have hhs : RealSym (ctNative Y E v₀) := i2r_realSym Y E v₀
  have hβ0 : 0 < remVar γ s := mul_pos hγ0 (Real.exp_pos _)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  -- the real state
  obtain ⟨ν, q₁, hν⟩ := hrd
  have hrf : rootField' (ctNative Y E v₀) 0 γ (Zs, s) = ν := (rootField_eq' hhs hν hγ0).2
  have hd : stateData' (ctNative Y E v₀) 0 γ (Zs, s) =
      ⟨1 / γ, remVar γ s, (fieldPencil (respHam' (ctNative Y E v₀) Zs) 0 (remVar γ s) ν)⁻¹,
        ν⟩ := by
    simp only [stateData', stateG', hrf]
  rw [hd] at hcg hcomp
  obtain ⟨hgap, hemp, -, -, hlow, hJ2o, -, hcw, hfield⟩ := hcg
  -- the perturbed root
  set U : Site L → ℂ := fun _ => -(Complex.I * ((Y * δ : ℝ) : ℂ)) with hU
  have hYδ0 : 0 < Y * δ := mul_pos hY hδ
  have hUn : ∀ x, ‖U x‖ ≤ Y * δ := fun x => by
    simp only [hU, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hYδ0.le]
    exact le_rfl
  obtain ⟨ν', hroot', hΔ, hdiff, hgap', -⟩ := hct b hb hbb₀ L hvol (remVar γ s) hβl hβ1
    (respHam' (ctNative Y E v₀) Zs) 0 ν (i2r_realSym_add hhs Zs) hν.1 hgap
    (fun x => (hfield x).trans (henv.trans hB10)) U (Y * δ) hUn hu
  have hΔle : 4 * b ^ (-(5 : ℝ)) * (Y * δ) ≤ b :=
    calc 4 * b ^ (-(5 : ℝ)) * (Y * δ) ≤ 4 * b ^ (-(5 : ℝ)) * b ^ (100 : ℕ) :=
          mul_le_mul_of_nonneg_left hu (by positivity)
      _ ≤ b := hΔb
  have hΔB : 4 * b ^ (-(5 : ℝ)) * (Y * δ) ≤ 1 / b ^ (-(1 / 100 : ℝ)) :=
    hΔle.trans (by rw [one_div]; exact hbB)
  have hhε : ∀ a b' : Site L, ‖((fieldPencil (respHam' (ctNative Y E v₀) Zs + diagonal U) 0
      (remVar γ s) ν')⁻¹ - (fieldPencil (respHam' (ctNative Y E v₀) Zs) 0 (remVar γ s) ν)⁻¹) a b'‖
      ≤ 10 * b ^ (-(9 : ℝ)) * (Y * δ) := fun a b' =>
    i2r_entry_le (by positivity) hdiff a b'
  have hsymm : ∀ i j, ((fieldPencil (respHam' (ctNative Y E v₀) Zs + diagonal U) 0
      (remVar γ s) ν')⁻¹) i j = ((fieldPencil (respHam' (ctNative Y E v₀) Zs + diagonal U) 0
      (remVar γ s) ν')⁻¹) j i := fun i j => by
    have hT : (respHam' (ctNative Y E v₀) Zs + diagonal U)ᵀ =
        respHam' (ctNative Y E v₀) Zs + diagonal U := by
      rw [transpose_add, diagonal_transpose, root_transpose_eq (i2r_realSym_add hhs Zs).1
        (i2r_realSym_add hhs Zs).2]
    exact i2r_inv_symm hT 0 (remVar γ s) ν' i j
  have hreg := i2r_regState_eq Y E δ γ s z v₀ vk a Zs hY hγ0 hδ ha hZs ν' hroot'
  rw [hreg]
  have henv0 : 0 ≤ env := by
    have h1 : ‖ν (Classical.arbitrary (Site L))‖ + 1 / (ν (Classical.arbitrary (Site L))).im ≤
        env := hfield _
    have h2 : 0 < 1 / (ν (Classical.arbitrary (Site L))).im := by
      have := hν.1.2.2 (Classical.arbitrary (Site L))
      positivity
    linarith [norm_nonneg (ν (Classical.arbitrary (Site L)))]
  have hdm0 : 0 < (1 / γ : ℝ) := by positivity
  have hh1 : remVar γ s / (1 / γ) ≤ 1 := by
    rw [div_div_eq_mul_div, div_one]
    nlinarith
  exact i2r_tests ⟨1 / γ, remVar γ s, _, ν⟩ ⟨1 / γ, remVar γ s, _, ν'⟩ m Gr κm κp ρ₀ Cm q' env
    (b ^ (-(1 / 100 : ℝ))) (4 * b ^ (-(5 : ℝ)) * (Y * δ)) (10 * b ^ (-(9 : ℝ)) * (Y * δ)) Chigh
    (Klow 0) o hL1 rfl rfl hdm0 hβ0 hβ1 hγV hh1 (fun a => hν.1.2.2 a) hfield henv hB1 hΔ hΔB
    (hΔle.trans hb1) hhε hsymm hρ hm hemp hcomp (hlow 0 (by simp)) hJ2o hcw hCh (hsm env henv0 henv)
    (i2r_opNorm_mono (add_nonneg hq.1 (by positivity)) hq' hgap')

/-- The scale `ℓ` of the state at time `s` is `ellAt (1/γ) s`. -/
private theorem i2r_ellOf {H0 : Matrix (Site L) (Site L) ℂ} {E γ : ℝ} (hγ : 0 < γ)
    (Z : Site L → ℝ) (s : ℝ) : ellOf (stateData' H0 E γ (Z, s)) = ellAt (1 / γ) s := by
  have h : (stateData' H0 E γ (Z, s)).h = (γ * Real.exp (-(s / 2))) ^ 2 := by
    change remVar γ s / (1 / γ) = _
    rw [mul_pow, ← Real.exp_natCast_mul]
    unfold remVar
    field_simp
    congr 1
    push_cast
    ring
  unfold ellOf
  rw [h, Real.sqrt_sq (by positivity)]
  unfold ellAt
  rw [Real.exp_neg]
  field_simp

end State

section Grid

variable {L : ℕ} [NeZero L]

/-- `2 log M ≤ C lastTime M` for large `M`, `C > 0`. -/
private theorem i2r_eventually_log_le_lastTime {C : ℝ} (hC : 0 < C) :
    ∀ᶠ M in atTop, 2 * Real.log M ≤ C * lastTime M := by
  have h := (isLittleO_log_rpow_atTop (r := 1 - 1 / 10 ^ 8) (by norm_num)).bound
    (c := C / 2) (by positivity)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with M hM hM1
  have hM0 : 0 < M := by linarith
  have e : lastTime M = M ^ (1 - 1 / 10 ^ 8 : ℝ) := by
    unfold lastTime dPow Transmission.transD
    rw [← Real.rpow_mul hM0.le,
      show (1 - 1 / 10 ^ 8 : ℝ) = 1 + (1 / 10000 * -(1 / 10000)) by norm_num,
      Real.rpow_add hM0, Real.rpow_one]
  rw [e]
  rw [Real.norm_of_nonneg (Real.log_nonneg hM1), Real.norm_of_nonneg (by positivity)] at hM
  linarith

open Classical in
/-- The frozen value of an alive run is the start value plus the accumulated increments. -/
private theorem i2r_frozen_value {n : ℕ} (g : GridNodes n) (γ : ℝ)
    (guard : ℕ → Set (Site L → ℝ)) (x : ℝ) (k₁ : ℕ)
    (z₀ : GridSpace (Site L) n (fun _ => Site L → ℝ) → Site L → ℝ)
    (ω : GridSpace (Site L) n (fun _ => Site L → ℝ)) (j : ℕ)
    (h : (frozenSeq g γ guard x k₁ z₀ ω j).1 = true) :
    (frozenSeq g γ guard x k₁ z₀ ω j).2 = z₀ ω +
      ∑ i ∈ Finset.range j, Real.sqrt (g.stepVarN γ (k₁ + i)) • drawAt ω (k₁ + i) := by
  induction j with
  | zero => simp [frozenSeq]
  | succ j ih =>
    have hdef : frozenSeq g γ guard x k₁ z₀ ω (j + 1) =
        if (frozenSeq g γ guard x k₁ z₀ ω j).1 = true ∧
            (frozenSeq g γ guard x k₁ z₀ ω j).2 ∈ guard (k₁ + j) ∧
            ∀ y, |drawAt ω (k₁ + j) y| ≤ x then
          (true, (frozenSeq g γ guard x k₁ z₀ ω j).2 +
            Real.sqrt (g.stepVarN γ (k₁ + j)) • drawAt ω (k₁ + j))
        else (false, (frozenSeq g γ guard x k₁ z₀ ω j).2) := rfl
    rw [hdef] at h ⊢
    split_ifs at h ⊢ with hc
    simp only
    rw [ih hc.1, Finset.sum_range_succ]
    abel

/-- On an alive node `k₁ + j`, the frozen value is `Y(v_k − v₀) + Y z a` for the history
potential `v_k`, the seed `v₀` at `k₀` and the strengths `a`. -/
private theorem i2r_frozen_Z {n : ℕ} (Y γ z : ℝ) (hY : 0 < Y) (g : GridNodes n)
    (k₀ k₁ : Fin (n + 1))
    (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ))
    (guard : ℕ → Set (Site L → ℝ)) (x : ℝ)
    (ω : GridSpace (Site L) n (fun _ => Site L → ℝ)) (j : ℕ)
    (h : (frozenSeq g γ guard x (k₁ : ℕ)
      (fun ω' => ctGridZ g γ ω' k₁ - ctGridZ g γ ω' k₀ +
        Y • ((Φ (ctHistVi Y γ g k₀ k₁ ω', ω'.1 k₁)).1 +
          z • (Φ (ctHistVi Y γ g k₀ k₁ ω', ω'.1 k₁)).2)) ω j).1 = true) :
    (frozenSeq g γ guard x (k₁ : ℕ)
      (fun ω' => ctGridZ g γ ω' k₁ - ctGridZ g γ ω' k₀ +
        Y • ((Φ (ctHistVi Y γ g k₀ k₁ ω', ω'.1 k₁)).1 +
          z • (Φ (ctHistVi Y γ g k₀ k₁ ω', ω'.1 k₁)).2)) ω j).2 =
      Y • (ctHistPot Y γ g k₀ k₁ Φ ω ((k₁ : ℕ) + j) - ω.1 k₀) +
        (Y * z) • ctHistStr Y γ g k₀ k₁ Φ ω := by
  rw [i2r_frozen_value g γ guard x k₁ _ ω j h]
  ext y
  have hsum : ctGridZ g γ ω ((k₁ : ℕ) + j) y = ctGridZ g γ ω k₁ y +
      ∑ i ∈ Finset.range j,
        Real.sqrt (g.stepVarN γ ((k₁ : ℕ) + i)) * drawAt ω ((k₁ : ℕ) + i) y := by
    simp only [ctGridZ]
    rw [Finset.sum_range_add]
  have hs : (∑ i ∈ Finset.range j, Real.sqrt (g.stepVarN γ ((k₁ : ℕ) + i)) •
      drawAt ω ((k₁ : ℕ) + i)) y =
      ∑ i ∈ Finset.range j,
        Real.sqrt (g.stepVarN γ ((k₁ : ℕ) + i)) * drawAt ω ((k₁ : ℕ) + i) y := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hs]
  simp only [ctHistPot, ctHistVi, ctHistStr, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [hsum]
  field_simp
  ring

end Grid

/-- A node `k₁ ≤ k ≤ n` has its time between the mark and the observation time. -/
private theorem i2r_time_between {n : ℕ} (g : GridNodes n) (k₁ : Fin (n + 1)) {k : ℕ}
    (hk1 : (k₁ : ℕ) ≤ k) (hkn : k ≤ n) :
    g.time k₁ ≤ gridTime g k ∧ gridTime g k ≤ g.time (Fin.last n) := by
  have hk : k < n + 1 := Nat.lt_succ_of_le hkn
  have e : gridTime g k = g.time ⟨k, hk⟩ := by
    unfold gridTime
    congr 1
    exact Fin.ext (min_eq_left hkn)
  rw [e]
  exact ⟨g.strictMono.monotone (Fin.le_def.2 hk1), g.strictMono.monotone (Fin.le_last _)⟩

/-- The smallness of the shift perturbation at the field threshold `η`: from the moment and
volume rows, `(2V)^{o+3} · 10 η^{−9} · Yδ · (1 + env) ≤ 1` for `δ = η^{100(o+100)}`. -/
private theorem i2r_numeric (o : ℕ) {θ Y V env : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10)
    (hY : 0 ≤ Y) (hV1 : 1 ≤ V) (h16 : Y * θ ^ (49 * o + 4989) ≤ 1)
    (h21 : V * θ ^ (20 : ℕ) ≤ 1) (he0 : 0 ≤ env) (he : env ≤ θ ^ (-(1 / 100 : ℝ)) / 2) :
    (2 * V) ^ (o + 3) * (10 * θ ^ (-(9 : ℝ)) * (Y * θ ^ (100 * (o + 100)))) * (1 + env) ≤ 1 := by
  set T : ℝ := θ⁻¹ with hT
  have hT0 : 0 < T := inv_pos.2 hθ
  have hT10 : 10 ≤ T := by
    rw [hT, le_inv_comm₀ (by norm_num) hθ]
    simpa using hθ1
  have hpow : ∀ n : ℕ, θ ^ n * T ^ n = 1 := fun n => by
    rw [← mul_pow, hT, mul_inv_cancel₀ hθ.ne', one_pow]
  have hbd : ∀ (n : ℕ) (W : ℝ), 0 ≤ W → W * θ ^ n ≤ 1 → W ≤ T ^ n := fun n W hW h => by
    calc W = W * (θ ^ n * T ^ n) := by rw [hpow, mul_one]
      _ = (W * θ ^ n) * T ^ n := by ring
      _ ≤ 1 * T ^ n := mul_le_mul_of_nonneg_right h (by positivity)
      _ = T ^ n := one_mul _
  have hYT : Y ≤ T ^ (49 * o + 4989) := hbd _ _ hY h16
  have hVT : V ≤ T ^ 20 := hbd 20 V (by linarith) h21
  have hθ9 : θ ^ (-(9 : ℝ)) = T ^ 9 := by
    rw [Real.rpow_neg hθ.le, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hT,
      inv_pow]
  have hθ1' : θ ≤ 1 := by linarith
  have heT : env ≤ T := by
    refine he.trans ((half_le_self (by positivity)).trans ?_)
    rw [hT, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hθ hθ1' (by norm_num)
  have hT1 : 1 ≤ T := by linarith
  have h2V : 2 * V ≤ T ^ 21 := by
    calc 2 * V ≤ T * T ^ 20 := mul_le_mul (by linarith) hVT (by linarith) hT0.le
      _ = T ^ 21 := by ring
  have hA : (2 * V) ^ (o + 3) ≤ T ^ (21 * (o + 3)) := by
    calc (2 * V) ^ (o + 3) ≤ (T ^ 21) ^ (o + 3) := pow_le_pow_left₀ (by linarith) h2V _
      _ = T ^ (21 * (o + 3)) := by rw [← pow_mul]
  have he2 : 1 + env ≤ T ^ 2 := by nlinarith
  have hmain : (2 * V) ^ (o + 3) * (10 * T ^ 9 * Y) * (1 + env) ≤ T ^ (100 * (o + 100)) := by
    calc (2 * V) ^ (o + 3) * (10 * T ^ 9 * Y) * (1 + env)
        ≤ T ^ (21 * (o + 3)) * (T * T ^ 9 * T ^ (49 * o + 4989)) * T ^ 2 := by
          gcongr
      _ = T ^ (21 * (o + 3) + 1 + 9 + (49 * o + 4989) + 2) := by
          ring
      _ ≤ T ^ (100 * (o + 100)) := pow_le_pow_right₀ hT1 (by omega)
  rw [hθ9]
  calc (2 * V) ^ (o + 3) * (10 * T ^ 9 * (Y * θ ^ (100 * (o + 100)))) * (1 + env)
      = ((2 * V) ^ (o + 3) * (10 * T ^ 9 * Y) * (1 + env)) * θ ^ (100 * (o + 100)) := by ring
    _ ≤ T ^ (100 * (o + 100)) * θ ^ (100 * (o + 100)) :=
        mul_le_mul_of_nonneg_right hmain (by positivity)
    _ = 1 := by rw [mul_comm, hpow]

/-- (40.3) [ct:real], regularized: with the hypotheses of `ct_interval2`, for every real
`|z| ≤ e^{P/8}` the regularized tests of (40.6) at `δ = η_f^{100(o₂+100)}`, gap `q′ ∈ (q₂, 1)`,
field `env′η_f^{−1/100}`, cell bound `C₀′` and moments `C_n′` at order `o₂` fail at a node
`k ∈ [k₁, n]` on `A` with probability `≤ V_*^{−60}μ(A)`. -/
theorem ct_interval2_reg (q₁ ρ₀ bf Bf mlo mhi Cm κm κp cκ Cκ : ℝ) (Klow₁ : ℕ → ℝ)
    (hq : 0 ≤ q₁ ∧ q₁ < 1) (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 16) (hb : 0 < bf ∧ bf ≤ Bf)
    (hm : 0 < mlo ∧ mlo ≤ mhi) (hκ : 0 < κm ∧ κm ≤ κp) (hc : 0 < cκ ∧ cκ ≤ Cκ) :
    ∃ q₂ : ℝ, 0 ≤ q₂ ∧ q₂ < 1 ∧ ∀ kmin : ℕ, ∃ o₂ : ℕ, kmin ≤ o₂ ∧ 600 ≤ o₂ ∧
    ∀ o₁ : ℕ, o₂ + 10 ≤ o₁ → ∀ Chigh₁ : ℝ, 0 < Chigh₁ →
    ∀ q' : ℝ, q₂ < q' → q' < 1 →
    ∃ env' C₀' Cn' : ℝ, 0 < env' ∧ 0 < C₀' ∧ 0 < Cn' ∧ ∃ ei₂ : ℝ, 0 < ei₂ ∧
    ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ ei₂ / 2 →
    ∃ AF₀ : ℝ, ∀ AF : ℝ, AF₀ ≤ AF → ∃ N₀ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ E Y : ℝ, |E| ≤ 4 → cκ ≤ Y → Y ≤ Cκ * Real.log M → cκ * height M E ≤ Y →
      Y ≤ Cκ * height M E →
    ∀ (L : ℕ) [NeZero L], L = hostSide .transmission M →
    ∀ (n : ℕ) (g : GridNodes n) (k₀ k₁ : Fin (n + 1)) (Ng x : ℝ)
      (P : ∀ _ : Fin (n + 1), Measure (Site L → ℝ)) [∀ k, IsProbabilityMeasure (P k)]
      (Gr : ℕ → CellGrid L)
      (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)) (c₀ : Site L) (m : ℂ)
      (A : Set (GridSpace (Site L) n fun _ => Site L → ℝ)),
      GridSizes L (Y / trialMass M) g Ng x N₀ AF 60 → k₀ < k₁ →
      g.time k₁ = markTime M Y → g.time (Fin.last n) = obsTime .transmission M Y →
      (∀ k, (Gr k).Comparable κm κp (ellAt (1 / (Y / trialMass M)) (gridTime g k))) →
      CtShiftProps M L c₀ Φ → ‖m‖ ≤ Cm → 1 ≤ m.im → MeasurableSet[gridPast k₁] A →
      (∀ ω ∈ A, OpNormLe (ctNative Y E (ω.1 k₀)) ((L : ℝ) ^ 2) ∧
        (ctGridZ g (Y / trialMass M) ω k₁ - ctGridZ g (Y / trialMass M) ω k₀, markTime M Y) ∈
          rootDomain' (ctNative Y E (ω.1 k₀)) 0 (Y / trialMass M) ∧
        ContGood (stateData' (ctNative Y E (ω.1 k₀)) 0 (Y / trialMass M)
            (ctGridZ g (Y / trialMass M) ω k₁ - ctGridZ g (Y / trialMass M) ω k₀,
              markTime M Y))
          q₁ m ρ₀ ε₁ bf Bf mlo mhi (Gr k₁) {0, 60} Klow₁ o₁ Chigh₁
          (markVar M ^ (-(1 / 10 : ℝ)))) →
    ∀ z : ℝ, |z| ≤ Real.exp (transP M / 8) →
      gridMeasure P (A ∩ {ω | ∃ k : ℕ, (k₁ : ℕ) ≤ k ∧ k ≤ n ∧
        ¬ CtRegTests (ctRegState Y E (etaF M ^ (100 * (o₂ + 100))) (Y / trialMass M)
            (gridTime g k) (ctHistPot Y (Y / trialMass M) g k₀ k₁ Φ ω k)
            (ctHistStr Y (Y / trialMass M) g k₀ k₁ Φ ω) (z : ℂ))
          q' (env' * etaF M ^ (-(1 / 100 : ℝ))) C₀' Cn' o₂ (Gr k)}) ≤
        ENNReal.ofReal (((L : ℝ) ^ 2) ^ (-60 : ℝ)) * gridMeasure P A := by
  obtain ⟨q₂, J₂, KV₂, K40₂, hq2a, hq2b, bf₂, Bf₂, mlo₂, mhi₂, hbf₂, hbB₂, hmlo₂, hmm₂, Klow₂,
      hmain⟩ := ct_interval2 q₁ ρ₀ bf Bf mlo mhi Cm κm κp cκ Cκ Klow₁ hq hρ hb hm hκ hc
  have hq20 : 0 ≤ q₂ := by linarith [hq.1]
  have hρ0 : 0 < ρ₀ := hρ.1
  have hκp : 0 < κp := lt_of_lt_of_le hκ.1 hκ.2
  refine ⟨q₂, hq20, hq2b, fun kmin => ?_⟩
  obtain ⟨o₂, hko, hk600, hmain2⟩ := hmain kmin
  refine ⟨o₂, hko, hk600, fun o₁ ho₁ Chigh₁ hCh₁ q' hq'a hq'b => ?_⟩
  obtain ⟨Ac₂, Chigh₂, C₂, Cs₂, hAc, hCh, hCs, hmain3⟩ := hmain2 o₁ ho₁ Chigh₁ hCh₁
  obtain ⟨ei₂, hei, hei2, hmain4⟩ := hmain3 1 one_pos
  have hc1 : 0 < min cκ 1 ∧ min cκ 1 ≤ 1 := ⟨lt_min hc.1 one_pos, min_le_right _ _⟩
  obtain ⟨b₀n, hb₀n, hnode⟩ := i2r_node q₂ (min cκ 1) ⟨hq20, hq2b⟩ hc1
  refine ⟨2, 3 * (1 + |Cm|) * (max κp ρ₀ + 1), 32 * (|Klow₂ 0| + Chigh₂) + 64, two_pos,
    by positivity, by positivity, ei₂, hei, fun ε₁ hε₁ hε₁ei => ?_⟩
  obtain ⟨AF₀, hAF⟩ := hmain4 ε₁ hε₁ (by linarith) hε₁ei
  refine ⟨AF₀, fun AF hAF₀ => ?_⟩
  obtain ⟨N₀, M₀, hF⟩ := hAF AF hAF₀
  have hb₀pos : 0 < min (min b₀n (q' - q₂)) (1 / 10) :=
    lt_min (lt_min hb₀n (by linarith)) (by norm_num)
  obtain ⟨b₀, hb₀def⟩ : ∃ b₀ : ℝ, b₀ = min (min b₀n (q' - q₂)) (1 / 10) := ⟨_, rfl⟩
  rw [← hb₀def] at hb₀pos
  have hrows := ct_rows cκ Cκ 2 1 1 1 1 1 0 0 0 C₂ Cs₂ q₁ b₀ 1 1 o₂ hc ⟨one_pos, one_lt_two⟩
    ⟨one_pos, one_pos⟩ ⟨one_pos, one_pos⟩ hq.2 hb₀pos one_pos
  obtain ⟨Mr, hMr⟩ := Filter.eventually_atTop.1
    (hrows.and (i2r_eventually_log_le_lastTime (lt_of_lt_of_le hc.1 hc.2)))
  refine ⟨N₀, max M₀ Mr, fun M hM E Y hE hY1 hY2 hY3 hY4 L _ hL n g k₀ k₁ Ng x P _ Gr Φ c₀ m A
    hGS hk hk1 hkn hcomp hshift hm1 hm2 hA hent z hz => ?_⟩
  have hF2 := hF M ((le_max_left _ _).trans hM) E Y hE hY1 hY2 hY3 hY4 L hL n g k₀ k₁ Ng x P Gr
    Φ c₀ m A hGS hk hk1 hkn hcomp hshift hm1 hm2 hA hent z hz
  subst hL
  obtain ⟨hR, hjlog⟩ := hMr M ((le_max_right _ _).trans hM)
  obtain ⟨⟨hγ0, hγ1, hγV⟩, -, -, -, -, -, -, -, hE10, -, -, ⟨-, hS4⟩, ⟨-, -, hrb⟩, hS5, hS6, -, -,
    hE16, -, -, hE21⟩ := hR E Y hY1 hY2 hY3 hY4 (Cκ * lastTime M) hjlog le_rfl
  have hY0 : 0 < Y := lt_of_lt_of_le hc.1 hY1
  have hη0 : 0 < etaF M := Real.exp_pos _
  have hηb0 : etaF M ≤ b₀ := hrb
  have hη10 : etaF M ≤ 1 / 10 := by
    rw [hb₀def] at hηb0; exact hηb0.trans (min_le_right _ _)
  have hηn : etaF M ≤ b₀n := by
    rw [hb₀def] at hηb0; exact hηb0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hηq : etaF M ≤ q' - q₂ := by
    rw [hb₀def] at hηb0; exact hηb0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hqb : q₂ + etaF M ^ 80 ≤ q' := by
    have := pow_le_of_le_one hη0.le (hη10.trans (by norm_num)) (by norm_num : (80 : ℕ) ≠ 0)
    linarith
  have hδ0 : 0 < etaF M ^ (100 * (o₂ + 100)) := pow_pos hη0 _
  have hV1 : (1 : ℝ) ≤ ((hostSide .transmission M : ℕ) : ℝ) ^ 2 :=
    (one_le_one_div hγ0 hγ1).trans hγV
  have h16 : Y * etaF M ^ (49 * o₂ + 4989) ≤ 1 := by simpa using hE16
  have h21 : ((hostSide .transmission M : ℕ) : ℝ) ^ 2 * etaF M ^ (20 : ℕ) ≤ 1 := by
    have hp : 0 ≤ (((hostSide .transmission M : ℕ) : ℝ) ^ 2) ^ (-60 : ℝ) := by positivity
    calc ((hostSide .transmission M : ℕ) : ℝ) ^ 2 * etaF M ^ (20 : ℕ)
        ≤ ((hostSide .transmission M : ℕ) : ℝ) ^ 2 *
          (2 * (((hostSide .transmission M : ℕ) : ℝ) ^ 2) ^ (-60 : ℝ) + 1 * etaF M ^ (20 : ℕ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ 1 := hE21
  have hsmall : ∀ e : ℝ, 0 ≤ e → e ≤ etaF M ^ (-(1 / 100 : ℝ)) / 2 →
      (2 * ((hostSide .transmission M : ℕ) : ℝ) ^ 2) ^ (o₂ + 3) *
        (10 * etaF M ^ (-(9 : ℝ)) * (Y * etaF M ^ (100 * (o₂ + 100)))) * (1 + e) ≤ 1 :=
    fun e he0 he => i2r_numeric o₂ hη0 hη10 hY0.le hV1 h16 h21 he0 he
  refine (measure_mono ?_).trans hF2
  rintro ω ⟨hωA, k, hk1k, hkn', hnot⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = (k₁ : ℕ) + j := ⟨k - k₁, by omega⟩
  refine ⟨hωA, j, by omega, fun hgood => hnot ?_⟩
  obtain ⟨halive, hdom, hcg⟩ := hgood
  obtain ⟨hs1, hs2⟩ := i2r_time_between g k₁ (Nat.le_add_right _ _) hkn'
  rw [hk1] at hs1
  rw [hkn] at hs2
  have hZsEq := i2r_frozen_Z Y (Y / trialMass M) z hY0 g k₀ k₁ Φ _ x ω j halive
  have ha : ∀ x, 0 ≤ ctHistStr Y (Y / trialMass M) g k₀ k₁ Φ ω x := fun x => by
    unfold ctHistStr
    rcases hshift.2.2.2 (ctHistVi Y (Y / trialMass M) g k₀ k₁ ω, ω.1 k₁) x with h | ⟨-, h⟩
    · exact le_of_eq h.symm
    · rw [h]
      exact (Real.exp_pos _).le
  have hcompZ : ∀ Zs : Site (hostSide .transmission M) → ℝ,
      (Gr ((k₁ : ℕ) + j)).Comparable κm κp
        (ellOf (stateData' (ctNative Y E (ω.1 k₀)) 0 (Y / trialMass M)
          (Zs, gridTime g ((k₁ : ℕ) + j)))) := fun Zs => by
    rw [i2r_ellOf hγ0]
    exact hcomp _
  exact hnode (etaF M) hη0 hηn hη10 (hostSide .transmission M) q' ρ₀ κm κp Cm Y E z _
    (Y / trialMass M) (gridTime g ((k₁ : ℕ) + j)) _ bf₂ Bf₂ mlo₂ mhi₂ Chigh₂ Klow₂ o₂ m
    (Gr ((k₁ : ℕ) + j)) (ω.1 k₀) _ _ _ hqb hCh hρ0 hY0 hγ0 hγ1 hγV hδ0 ha hZsEq hS4
    (hS6 _ hs1 hs2).1 (hS6 _ hs1 hs2).2 (hE10 _ hs1 hs2) hS5 hsmall hm1 hdom hcg (hcompZ _)


end Anderson2D.Native
