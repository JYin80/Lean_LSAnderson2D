module

public import Anderson2D.Evol.Response
public import Anderson2D.Free.Hls
public import Anderson2D.Free.Profile
public import Anderson2D.Free.Root
public import Anderson2D.Fourier.Torus
public import Anderson2D.Grid.Space

/-!
# Column tests near zero

The column `w_x` of §13.4, the three column tests (13.18), the barriers of (13.34), and the
operator bounds (13.19) of the field resolvent under the column tests.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-- The column `w_x = g_x^{ph} − g_x⁰ = G̃e_x − Fe_x` of §13.4. -/
def wCol (L : ℕ) [NeZero L] (z : ℂ) (Gt : Matrix (Site L) (Site L) ℂ) (x : Site L) :
    Site L → ℂ :=
  fun j => Gt j x - freeKernel L z j x

/-- The three column tests (13.18) at levels `L_b, H_b, U_b`:
`L' = max‖w_x‖₄`, `H' = max‖p_o w_x‖₂`, `U' = max‖p_o 𝖠 p_x‖` (norms in `μ`). -/
def ColTests (L : ℕ) [NeZero L] (z : ℂ) (Gt : Matrix (Site L) (Site L) ℂ) (Lb Hb Ub : ℝ) : Prop :=
  (∀ x, muNorm L z.im 4 (wCol L z Gt x) ≤ Lb) ∧
    (∀ o x, muNorm L z.im 2 (fun j => (colProfile L z o j : ℂ) * wCol L z Gt x j) ≤ Hb) ∧
    ∀ o x, MuBounded L z.im 2 2 Ub (weightedKernel L (colProfile L z o) (colProfile L z x) Gt)

/-- The barrier `L_b = T₀^{.24}(T/T₀)^{.04}` of (13.34). -/
def barL (T₀ T : ℝ) : ℝ := T₀ ^ (0.24 : ℝ) * (T / T₀) ^ (0.04 : ℝ)

/-- The barrier `H_b = T₀^{.46}(T/T₀)^{.03}` of (13.34). -/
def barH (T₀ T : ℝ) : ℝ := T₀ ^ (0.46 : ℝ) * (T / T₀) ^ (0.03 : ℝ)

/-- The barrier `U_b = T₀^{.93}(T/T₀)^{.08}` of (13.34). -/
def barU (T₀ T : ℝ) : ℝ := T₀ ^ (0.93 : ℝ) * (T / T₀) ^ (0.08 : ℝ)

/-! ### Norms, pairings and integral operators in `μ` -/

/-- `‖f‖_{p,μ} ≥ 0` for `η ≥ 0`. -/
private lemma columns_muNorm_nonneg {η p : ℝ} (hη : 0 ≤ η) (f : Site l → ℂ) :
    0 ≤ muNorm l η p f :=
  Real.rpow_nonneg
    (mul_nonneg hη (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)) _

/-- `‖f‖_{n,μ}^n = η Σ_x |f(x)|^n` for a natural exponent `n ≥ 1`. -/
private lemma columns_muNorm_pow {η : ℝ} (hη : 0 ≤ η) (n : ℕ) (hn : n ≠ 0) (f : Site l → ℂ) :
    muNorm l η n f ^ n = η * ∑ x, ‖f x‖ ^ n := by
  unfold muNorm
  simp_rw [Real.rpow_natCast]
  rw [one_div]
  exact Real.rpow_inv_natCast_pow (mul_nonneg hη (Finset.sum_nonneg fun _ _ => by positivity)) hn

/-- `‖f‖_{2,μ}² = η Σ_x |f(x)|²`. -/
private lemma columns_two {η : ℝ} (hη : 0 ≤ η) (f : Site l → ℂ) :
    muNorm l η 2 f ^ 2 = η * ∑ x, ‖f x‖ ^ 2 := by
  have h := columns_muNorm_pow hη 2 two_ne_zero f
  rwa [Nat.cast_ofNat] at h

/-- `‖f‖_{4,μ}⁴ = η Σ_x |f(x)|⁴`. -/
private lemma columns_four {η : ℝ} (hη : 0 ≤ η) (f : Site l → ℂ) :
    muNorm l η 4 f ^ 4 = η * ∑ x, ‖f x‖ ^ 4 := by
  have h := columns_muNorm_pow hη 4 four_ne_zero f
  rwa [Nat.cast_ofNat] at h

/-- `‖f‖_{8,μ}⁸ = η Σ_x |f(x)|⁸`. -/
private lemma columns_eight {η : ℝ} (hη : 0 ≤ η) (f : Site l → ℂ) :
    muNorm l η 8 f ^ 8 = η * ∑ x, ‖f x‖ ^ 8 := by
  have h := columns_muNorm_pow hη 8 (by norm_num) f
  rwa [Nat.cast_ofNat] at h

/-- Hölder's inequality in `μ`: `η Σ |a||b| ≤ ‖a‖_{p,μ} ‖b‖_{p',μ}`. -/
private lemma columns_holder {η p p' : ℝ} (hη : 0 ≤ η) (hpp : p.HolderConjugate p')
    (a b : Site l → ℂ) :
    η * ∑ x, ‖a x‖ * ‖b x‖ ≤ muNorm l η p a * muNorm l η p' b := by
  have hp := hpp.pos
  have hp' := hpp.symm.pos
  have hsum : 1 / p + 1 / p' = 1 := by rw [one_div, one_div, hpp.inv_add_inv_eq_one]
  have hη2 : η = η ^ (1 / p) * η ^ (1 / p') := by
    rw [← Real.rpow_add' hη (by rw [hsum]; norm_num), hsum, Real.rpow_one]
  have e : ∀ x, η * (‖a x‖ * ‖b x‖) = (η ^ (1 / p) * ‖a x‖) * (η ^ (1 / p') * ‖b x‖) := by
    intro x
    calc η * (‖a x‖ * ‖b x‖) = (η ^ (1 / p) * η ^ (1 / p')) * (‖a x‖ * ‖b x‖) := by
          rw [← hη2]
      _ = _ := by ring
  rw [Finset.mul_sum, Finset.sum_congr rfl fun x _ => e x]
  refine (Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpp (fun x _ => by positivity)
    (fun x _ => by positivity)).trans_eq ?_
  have h1 : ∀ r : ℝ, 0 < r → ∀ c : Site l → ℂ,
      ∑ x, (η ^ (1 / r) * ‖c x‖) ^ r = η * ∑ x, ‖c x‖ ^ r := by
    intro r hr c
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul hη,
      one_div_mul_cancel hr.ne', Real.rpow_one]
  rw [h1 p hp a, h1 p' hp' b]
  rfl

/-- `4/3` and `4` are conjugate exponents. -/
private lemma columns_conj_four : (4 / 3 : ℝ).HolderConjugate 4 :=
  Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩

/-- A pairing in `μ` is bounded by the integral of the product of the moduli. -/
private lemma columns_pair_le {η : ℝ} (hη : 0 ≤ η) (a b : Site l → ℂ) :
    ‖(η : ℂ) * ∑ x, a x * b x‖ ≤ η * ∑ x, ‖a x‖ * ‖b x‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) hη
  simp only [norm_mul]

/-- The integral operator of a weighted kernel: `(w K v) f = w · K(v f)`. -/
private lemma columns_weighted_apply (η : ℝ) (w v : Site l → ℝ) (K : Matrix (Site l) (Site l) ℂ)
    (f : Site l → ℂ) (x : Site l) :
    muApply l η (weightedKernel l w v K) f x =
      (w x : ℂ) * muApply l η K (fun y => (v y : ℂ) * f y) x := by
  simp only [muApply, weightedKernel, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-- For a symmetric kernel the bilinear pairing moves the operator to the other side. -/
private lemma columns_swap {η : ℝ} {K : Matrix (Site l) (Site l) ℂ} (hK : ∀ x y, K y x = K x y)
    (a b : Site l → ℂ) :
    ∑ x, a x * muApply l η K b x = ∑ y, b y * muApply l η K a y := by
  simp only [muApply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [hK y x]
  ring

/-! ### The Ward inequality -/

/-- For `G = (H − diag c)⁻¹` with `H` Hermitian, `Im c ≥ δ` and `η ≤ Kδ`, the Ward inequality
in `μ`: `‖𝖠g‖²_{2,μ} ≤ K |⟨g, 𝖠g⟩_μ|`, `𝖠` the integral operator of `G`. -/
private lemma columns_ward {H G : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    {c : Site l → ℂ} (hG : (H - diagonal c) * G = 1) {η δ K : ℝ} (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hc : ∀ x, δ ≤ (c x).im) (hKδ : η ≤ K * δ) (g : Site l → ℂ) :
    η * ∑ x, ‖muApply l η G g x‖ ^ 2 ≤
      K * ‖(η : ℂ) * ∑ x, star (g x) * muApply l η G g x‖ := by
  set v : Site l → ℂ := G *ᵥ g with hv
  have happ : ∀ x, muApply l η G g x = (η : ℂ) * v x := fun x => rfl
  have hgv : g = (H - diagonal c) *ᵥ v := by
    rw [hv, mulVec_mulVec, hG, one_mulVec]
  have hHv : (star v ⬝ᵥ H *ᵥ v).im = 0 := Matrix.IsHermitian.im_star_dotProduct_mulVec_self hH v
  have hdv : (star v ⬝ᵥ (diagonal c *ᵥ v)).im = ∑ x, (c x).im * ‖v x‖ ^ 2 := by
    simp only [dotProduct, mulVec_diagonal, Complex.im_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.mul_im, Complex.normSq_apply]
    ring
  have hflip : (star g ⬝ᵥ v).im = -(star v ⬝ᵥ g).im := by
    simp only [dotProduct, Complex.im_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Complex.mul_im]
    ring
  have hIm : (star g ⬝ᵥ v).im = ∑ x, (c x).im * ‖v x‖ ^ 2 := by
    rw [hflip, hgv, sub_mulVec, dotProduct_sub, Complex.sub_im, hHv, hdv]
    ring
  have hpair : (η : ℂ) * ∑ x, star (g x) * muApply l η G g x =
      ((η ^ 2 : ℝ) : ℂ) * (star g ⬝ᵥ v) := by
    simp only [happ, dotProduct, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    push_cast
    ring
  have hlow : η ^ 2 * (δ * ∑ x, ‖v x‖ ^ 2) ≤
      ‖(η : ℂ) * ∑ x, star (g x) * muApply l η G g x‖ := by
    rw [hpair]
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.im_ofReal_mul, hIm]
    refine le_trans ?_ (le_abs_self _)
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hc x) (sq_nonneg _)
  have hS : 0 ≤ ∑ x, ‖v x‖ ^ 2 := by positivity
  have hlhs : η * ∑ x, ‖muApply l η G g x‖ ^ 2 = η ^ 2 * (η * ∑ x, ‖v x‖ ^ 2) := by
    simp only [happ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hη, mul_pow,
      ← Finset.mul_sum]
    ring
  rw [hlhs]
  calc η ^ 2 * (η * ∑ x, ‖v x‖ ^ 2) ≤ η ^ 2 * ((K * δ) * ∑ x, ‖v x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKδ hS) (sq_nonneg _)
    _ = K * (η ^ 2 * (δ * ∑ x, ‖v x‖ ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow hK

/-! ### The hopping matrix and the resolvents -/

/-- The hopping matrix is Hermitian. -/
private lemma columns_hopping_herm : (hopping l).IsHermitian := by
  refine Matrix.IsHermitian.ext fun x y => ?_
  have h₁ : ∀ e : Site l, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site l, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [hopping, Matrix.of_apply, star_add, apply_ite star, star_one, star_zero, h₁, h₂]
  ring

/-- The hopping matrix has real entries. -/
private lemma columns_hopping_real : ∀ x y, (hopping l x y).im = 0 := by
  intro x y
  simp only [hopping, Matrix.of_apply]
  split_ifs <;> simp

/-- `A + diag Z` is Hermitian. -/
private lemma columns_resp_herm (Z : Site l → ℝ) : (respHam Z).IsHermitian :=
  columns_hopping_herm.add
    (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

/-- `A + diag Z` has real entries. -/
private lemma columns_resp_real (Z : Site l → ℝ) : ∀ x y, (respHam Z x y).im = 0 := by
  intro x y
  rw [respHam, Matrix.add_apply, Complex.add_im, columns_hopping_real, zero_add]
  by_cases h : x = y
  · subst h
    simp
  · simp [diagonal_apply_ne _ h]

/-- The free kernel `F = (A − z)⁻¹` is symmetric off the real axis. -/
private lemma columns_free_symm (z : ℂ) (hz : z.im ≠ 0) (x y : Site l) :
    freeKernel l z y x = freeKernel l z x y := by
  have hA := hopping_sub_smul_mul_freeKernel (L := l) z hz
  have hT : (hopping l)ᵀ = hopping l := root_transpose_eq columns_hopping_herm columns_hopping_real
  have hAt : (hopping l - z • (1 : Matrix (Site l) (Site l) ℂ))ᵀ =
      hopping l - z • (1 : Matrix (Site l) (Site l) ℂ) := by
    rw [transpose_sub, transpose_smul, transpose_one, hT]
  have h1 : (hopping l - z • (1 : Matrix (Site l) (Site l) ℂ)) * (freeKernel l z)ᵀ = 1 := by
    have h := congrArg transpose (mul_eq_one_comm.mp hA)
    rwa [transpose_mul, transpose_one, hAt] at h
  have h2 : (freeKernel l z)ᵀ = freeKernel l z := by
    rw [← inv_eq_right_inv h1, inv_eq_right_inv hA]
  exact congrFun (congrFun h2 x) y

/-! ### Two absorption inequalities -/

/-- If `a⁴ ≤ 4t³a + 2Q` and `Q⁴ ≤ κt¹⁰a⁶` with `a, Q, t, κ ≥ 0`, then `a ≤ (16 + 256κ)t`. -/
private lemma columns_absorb_one {a Q t κ : ℝ} (ha : 0 ≤ a) (hQ : 0 ≤ Q) (ht : 0 ≤ t)
    (hκ : 0 ≤ κ) (h1 : a ^ 4 ≤ 4 * t ^ 3 * a + 2 * Q) (h2 : Q ^ 4 ≤ κ * t ^ 10 * a ^ 6) :
    a ≤ (16 + 256 * κ) * t := by
  set c : ℝ := 16 + 256 * κ with hc
  by_contra hlt
  push Not at hlt
  have hc16 : 16 ≤ c := by linarith
  have hct : 0 ≤ c * t := by positivity
  have hapos : 0 < a := hct.trans_lt hlt
  have h3 : (c * t) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hct hlt.le 3
  have h10 : (c * t) ^ 10 ≤ a ^ 10 := pow_le_pow_left₀ hct hlt.le 10
  have hA : 16 * t ^ 3 ≤ a ^ 3 := by
    have hc3 : 16 ≤ c ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) hc16 3
      linarith
    calc 16 * t ^ 3 ≤ c ^ 3 * t ^ 3 := mul_le_mul_of_nonneg_right hc3 (by positivity)
      _ = (c * t) ^ 3 := by ring
      _ ≤ a ^ 3 := h3
  have hB : Q ≤ a ^ 4 / 4 := by
    have hc10 : 256 * κ ≤ c ^ 10 := by
      have h1c : 1 ≤ c := by linarith
      calc 256 * κ ≤ c := by linarith
        _ = c ^ 1 := (pow_one c).symm
        _ ≤ c ^ 10 := pow_le_pow_right₀ h1c (by norm_num)
    have h4 : Q ^ 4 ≤ (a ^ 4 / 4) ^ 4 := by
      calc Q ^ 4 ≤ κ * t ^ 10 * a ^ 6 := h2
        _ ≤ (c ^ 10 / 256) * t ^ 10 * a ^ 6 := by gcongr; linarith
        _ = (c * t) ^ 10 * a ^ 6 / 256 := by ring
        _ ≤ a ^ 10 * a ^ 6 / 256 := by gcongr
        _ = (a ^ 4 / 4) ^ 4 := by ring
    exact (pow_le_pow_iff_left₀ hQ (by positivity) (by norm_num)).mp h4
  have hA' : 4 * t ^ 3 * a ≤ a ^ 4 / 4 := by nlinarith
  have h0 : a ^ 4 ≤ 0 := by linarith
  linarith [pow_pos hapos 4]

/-- If `b⁴ ≤ 4t⁴ + 2Q` and `Q² ≤ b⁴(κt)⁴` with `Q, t ≥ 0`, then `b ≤ (2 + 8κ²)t`. -/
private lemma columns_absorb_two {b Q t κ : ℝ} (hQ : 0 ≤ Q) (ht : 0 ≤ t)
    (h1 : b ^ 4 ≤ 4 * t ^ 4 + 2 * Q) (h2 : Q ^ 2 ≤ b ^ 4 * (κ * t) ^ 4) :
    b ≤ (2 + 8 * κ ^ 2) * t := by
  set c : ℝ := 2 + 8 * κ ^ 2 with hc
  by_contra hlt
  push Not at hlt
  have hc2 : 2 ≤ c := by nlinarith
  have hct : 0 ≤ c * t := by positivity
  have hbpos : 0 < b := hct.trans_lt hlt
  have h2' : (c * t) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hct hlt.le 2
  have h4' : (c * t) ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ hct hlt.le 4
  have hQ' : Q ≤ b ^ 2 * (κ * t) ^ 2 := by
    have h : Q ^ 2 ≤ (b ^ 2 * (κ * t) ^ 2) ^ 2 := by
      calc Q ^ 2 ≤ b ^ 4 * (κ * t) ^ 4 := h2
        _ = (b ^ 2 * (κ * t) ^ 2) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ hQ (by positivity) two_ne_zero).mp h
  have hκt : 16 * (κ * t) ^ 2 ≤ b ^ 2 := by
    have hκc : 16 * κ ^ 2 ≤ c ^ 2 := by nlinarith
    calc 16 * (κ * t) ^ 2 = 16 * κ ^ 2 * t ^ 2 := by ring
      _ ≤ c ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right hκc (sq_nonneg _)
      _ = (c * t) ^ 2 := by ring
      _ ≤ b ^ 2 := h2'
  have ht4 : 16 * t ^ 4 ≤ b ^ 4 := by
    have hc4 : 16 ≤ c ^ 4 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hc2 4
      linarith
    calc 16 * t ^ 4 ≤ c ^ 4 * t ^ 4 := mul_le_mul_of_nonneg_right hc4 (by positivity)
      _ = (c * t) ^ 4 := by ring
      _ ≤ b ^ 4 := h4'
  have hQ2 : 16 * Q ≤ b ^ 4 := by
    calc 16 * Q ≤ b ^ 2 * (16 * (κ * t) ^ 2) := by nlinarith
      _ ≤ b ^ 2 * b ^ 2 := mul_le_mul_of_nonneg_left hκt (sq_nonneg _)
      _ = b ^ 4 := by ring
  have h0 : b ^ 4 ≤ 0 := by linarith
  linarith [pow_pos hbpos 4]

/-- If `0 ≤ X`, `0 ≤ K` and `X² ≤ KX`, then `X ≤ K`. -/
private lemma columns_le_of_sq {X K : ℝ} (hX : 0 ≤ X) (hK : 0 ≤ K) (h : X ^ 2 ≤ K * X) :
    X ≤ K := by
  rcases hX.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact hK
  · nlinarith

/-- `(x^a)^n = x^{an}` for `x ≥ 0`. -/
private lemma columns_rpow_pow {x : ℝ} (hx : 0 ≤ x) (a : ℝ) (n : ℕ) :
    (x ^ a) ^ n = x ^ (a * n) :=
  (Real.rpow_mul_natCast hx a n).symm

/-- `‖ḡ‖_{p,μ} = ‖g‖_{p,μ}`. -/
private lemma columns_muNorm_star {η p : ℝ} (g : Site l → ℂ) :
    muNorm l η p (fun x => star (g x)) = muNorm l η p g := by
  unfold muNorm
  simp_rw [norm_star]

/-- `c ≤ a + b` with `c ≥ 0` gives `c² ≤ 2a² + 2b²`. -/
private lemma columns_sq_le {a b c : ℝ} (hc : 0 ≤ c) (h : c ≤ a + b) :
    c ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- `c² ≤ X + 2Y` gives `c⁴ ≤ c²X + 2c²Y`. -/
private lemma columns_four_le {c X Y : ℝ} (h : c ^ 2 ≤ X + 2 * Y) :
    c ^ 4 ≤ c ^ 2 * X + 2 * (c ^ 2 * Y) := by
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg c)
  calc c ^ 4 = c ^ 2 * c ^ 2 := by ring
    _ ≤ c ^ 2 * (X + 2 * Y) := h'
    _ = _ := by ring

/-! ### (13.19) -/

/-- (13.19): under the column tests `L', H', U' ≤ L_b, H_b, U_b` (all `≥ 1`) at a
positive root with `ỹ ∈ [Y/2, 2Y]` and `T = e^s`, `‖𝖠‖_{4/3→4} ≲ A_b = T^{1/3}L_b^{2/3}`,
`‖p_o𝖠‖ ≲ (TU_b)^{1/2}`, `‖p_o𝖠‖_{4/3→2} + ‖𝖠p_o‖_{2→4} ≲ B_b = H_b^{1/2}(TU_b)^{1/4}`. -/
theorem cl_legs (aE : ℝ) (haE : 0 < aE) : ∃ C 𝔪₀ : ℝ, 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) →
    ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (Z : Site l → ℝ) (s : ℝ) (ν : Site l → ℂ) (Lb Hb Ub : ℝ),
    0 ≤ s → IsPositiveRoot (respHam Z) E (remVar (1 / 𝔪) s) ν →
    (∀ x, m.im / 2 ≤ (ν x).im ∧ (ν x).im ≤ 2 * m.im) → 1 ≤ Lb → 1 ≤ Hb → 1 ≤ Ub →
    let Gt := (fieldPencil (respHam Z) E (remVar (1 / 𝔪) s) ν)⁻¹
    let T := Real.exp s
    ColTests l z Gt Lb Hb Ub →
    MuBounded l z.im (4 / 3) 4 (C * T ^ (1 / 3 : ℝ) * Lb ^ (2 / 3 : ℝ)) Gt ∧
      MuBounded l z.im 2 4 (C * Real.sqrt (T * (T ^ (1 / 3 : ℝ) * Lb ^ (2 / 3 : ℝ)))) Gt ∧
      ∀ o, MuBounded l z.im 2 2 (C * Real.sqrt (T * Ub))
          (weightedKernel l (colProfile l z o) 1 Gt) ∧
        MuBounded l z.im (4 / 3) 2 (C * Hb ^ (1 / 2 : ℝ) * (T * Ub) ^ (1 / 4 : ℝ))
          (weightedKernel l (colProfile l z o) 1 Gt) ∧
        MuBounded l z.im 2 4 (C * Hb ^ (1 / 2 : ℝ) * (T * Ub) ^ (1 / 4 : ℝ))
          (weightedKernel l 1 (colProfile l z o) Gt) := by
  obtain ⟨_, -, hW⟩ := freeRoot_window aE haE
  obtain ⟨r₀, CF, hr₀, hCF, hmap⟩ := freeKernel_map
  obtain ⟨𝔪₀, h𝔪₀⟩ := hW r₀ hr₀
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℝ, c = 16 + 256 * (4 * CF ^ 8) := ⟨_, rfl⟩
  obtain ⟨c₅, hc₅⟩ : ∃ c : ℝ, c = 2 + 8 * CF ^ 2 := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁]; positivity
  have hc₅0 : 0 ≤ c₅ := by rw [hc₅]; positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = c₁ + Real.sqrt (2 * c₁) + Real.sqrt 2 + c₅ := ⟨_, rfl⟩
  have hs1 := Real.sqrt_nonneg (2 * c₁)
  have hs2 := Real.sqrt_nonneg 2
  have hc₁C : c₁ ≤ C := by rw [hC]; linarith
  have hc₅C : c₅ ≤ C := by rw [hC]; linarith
  have hs1C : Real.sqrt (2 * c₁) ≤ C := by rw [hC]; linarith
  have hs2C : Real.sqrt 2 ≤ C := by rw [hC]; linarith
  refine ⟨C, max 𝔪₀ 1, by rw [hC]; positivity, fun 𝔪 h𝔪 l _ hl E hE m hm => ?_⟩
  intro z _ Z s ν Lb Hb Ub hs hroot hν hLb hHb hUb Gt T hCT
  obtain ⟨hη, hr, hL2, -⟩ := h𝔪₀ 𝔪 ((le_max_left _ _).trans h𝔪) l hl E hE m hm
  have h𝔪1 : 1 ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hη0 : 0 ≤ z.im := hη.le
  have hzim : z.im = 1 / 𝔪 * m.im := by simp [z]
  have hT1 : 1 ≤ T := Real.one_le_exp hs
  have hT0 : 0 ≤ T := by linarith
  have hβ0 : 0 ≤ remVar (1 / 𝔪) s := by unfold remVar; positivity
  have hTβ : T * remVar (1 / 𝔪) s = 1 / 𝔪 := by
    simp only [T, remVar, Real.exp_neg]
    rw [mul_left_comm, mul_inv_cancel₀ (Real.exp_pos s).ne', mul_one]
  -- the resolvents
  obtain ⟨hdet, -, -⟩ := hroot
  have hH := columns_resp_herm Z
  have hG : (respHam Z - diagonal (fun x => (E : ℂ) + ((remVar (1 / 𝔪) s : ℝ) : ℂ) * ν x)) *
      Gt = 1 := by
    rw [← root_pencil_eq]
    exact mul_nonsing_inv _ hdet
  have hGs : ∀ x y, Gt y x = Gt x y := root_resolvent_symm hH (columns_resp_real Z) hdet
  have hFs : ∀ x y, freeKernel l z y x = freeKernel l z x y := columns_free_symm z hη.ne'
  have hward : ∀ g : Site l → ℂ, z.im * ∑ x, ‖muApply l z.im Gt g x‖ ^ 2 ≤
      2 * T * ‖(z.im : ℂ) * ∑ x, star (g x) * muApply l z.im Gt g x‖ := by
    intro g
    refine columns_ward hH hG hη0 (by positivity) (δ := remVar (1 / 𝔪) s * (m.im / 2))
      (fun x => ?_) ?_ g
    · have e : ((E : ℂ) + ((remVar (1 / 𝔪) s : ℝ) : ℂ) * ν x).im =
          remVar (1 / 𝔪) s * (ν x).im := by simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (hν x).1 hβ0
    · refine le_of_eq ?_
      calc z.im = (T * remVar (1 / 𝔪) s) * m.im := by rw [hTβ, hzim]
        _ = 2 * T * (remVar (1 / 𝔪) s * (m.im / 2)) := by ring
  -- the free bounds
  obtain ⟨-, hF8, -, -, -, hFw⟩ := hmap l z hη hr hL2
  have hFw' : ∀ o, MuBounded l z.im 2 4 CF
      (weightedKernel l 1 (colProfile l z o) (freeKernel l z)) := by
    intro o
    have h := hFw o 0 ⟨le_rfl, by norm_num⟩
    simp only [Real.rpow_zero] at h
    exact h
  obtain ⟨hL', hH', hU'⟩ := hCT
  -- the levels
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = T ^ (1 / 3 : ℝ) * Lb ^ (2 / 3 : ℝ) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Hb ^ (1 / 2 : ℝ) * (T * Ub) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hTU : 1 ≤ T * Ub := one_le_mul_of_one_le_of_one_le hT1 hUb
  have hA1 : 1 ≤ A := by
    rw [hA]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hT1 (by norm_num))
      (Real.one_le_rpow hLb (by norm_num))
  have hB1 : 1 ≤ B := by
    rw [hB]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hHb (by norm_num))
      (Real.one_le_rpow hTU (by norm_num))
  have hA3 : A ^ 3 = T * Lb ^ 2 := by
    rw [hA, mul_pow, columns_rpow_pow hT0, columns_rpow_pow (by linarith)]
    have e1 : (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 := by norm_num
    have e2 : (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [e1, e2, Real.rpow_one, Real.rpow_natCast]
  have hB4 : B ^ 4 = Hb ^ 2 * (T * Ub) := by
    rw [hB, mul_pow, columns_rpow_pow (by linarith), columns_rpow_pow (by linarith)]
    have e1 : (1 / 2 : ℝ) * ((4 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    have e2 : (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 := by norm_num
    rw [e1, e2, Real.rpow_one, Real.rpow_natCast]
  have hTA : T ≤ A ^ 5 := by
    have h1 : T ≤ A ^ 3 := by
      rw [hA3]
      exact le_mul_of_one_le_right hT0 (one_le_pow₀ hLb)
    have h2 : A ^ 3 ≤ A ^ 5 := pow_le_pow_right₀ hA1 (by norm_num)
    linarith
  -- the rows of `𝖠 − A_*` are the columns `w_j`
  have hD1 : ∀ (f : Site l → ℂ) j,
      ‖muApply l z.im Gt f j - muApply l z.im (freeKernel l z) f j‖ ≤
        Lb * muNorm l z.im (4 / 3) f := by
    intro f j
    have e : muApply l z.im Gt f j - muApply l z.im (freeKernel l z) f j =
        (z.im : ℂ) * ∑ y, wCol l z Gt j y * f y := by
      simp only [muApply, wCol, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hGs j y, hFs j y]
      ring
    rw [e]
    refine (columns_pair_le hη0 _ _).trans
      ((columns_holder hη0 columns_conj_four.symm _ _).trans ?_)
    exact mul_le_mul_of_nonneg_right (hL' j) (columns_muNorm_nonneg hη0 _)
  have hD5 : ∀ o (g : Site l → ℂ) j,
      ‖muApply l z.im Gt (fun y => (colProfile l z o y : ℂ) * g y) j -
        muApply l z.im (freeKernel l z) (fun y => (colProfile l z o y : ℂ) * g y) j‖ ≤
        Hb * muNorm l z.im 2 g := by
    intro o g j
    have e : muApply l z.im Gt (fun y => (colProfile l z o y : ℂ) * g y) j -
        muApply l z.im (freeKernel l z) (fun y => (colProfile l z o y : ℂ) * g y) j =
        (z.im : ℂ) * ∑ y, ((colProfile l z o y : ℂ) * wCol l z Gt j y) * g y := by
      simp only [muApply, wCol, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hGs j y, hFs j y]
      ring
    rw [e]
    refine (columns_pair_le hη0 _ _).trans
      ((columns_holder hη0 Real.HolderConjugate.two_two _ _).trans ?_)
    exact mul_le_mul_of_nonneg_right (hH' o j) (columns_muNorm_nonneg hη0 _)
  -- the Ward bound with the weight `p_o`
  have hWp : ∀ o (g : Site l → ℂ),
      muNorm l z.im 2 (muApply l z.im Gt (fun y => (colProfile l z o y : ℂ) * g y)) ^ 2 ≤
        2 * T * Ub * muNorm l z.im 2 g ^ 2 := by
    intro o g
    rw [columns_two hη0]
    refine (hward _).trans ?_
    have e : (z.im : ℂ) * ∑ x, star ((colProfile l z o x : ℂ) * g x) *
        muApply l z.im Gt (fun y => (colProfile l z o y : ℂ) * g y) x =
        (z.im : ℂ) * ∑ x, star (g x) *
          muApply l z.im (weightedKernel l (colProfile l z o) (colProfile l z o) Gt) g x := by
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [columns_weighted_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    rw [e]
    have h1 : ‖(z.im : ℂ) * ∑ x, star (g x) *
        muApply l z.im (weightedKernel l (colProfile l z o) (colProfile l z o) Gt) g x‖ ≤
        Ub * muNorm l z.im 2 g ^ 2 := by
      refine (columns_pair_le hη0 _ _).trans ?_
      simp only [norm_star]
      refine (columns_holder hη0 Real.HolderConjugate.two_two g _).trans ?_
      calc muNorm l z.im 2 g * muNorm l z.im 2
            (muApply l z.im (weightedKernel l (colProfile l z o) (colProfile l z o) Gt) g)
          ≤ muNorm l z.im 2 g * (Ub * muNorm l z.im 2 g) :=
            mul_le_mul_of_nonneg_left (hU' o o g) (columns_muNorm_nonneg hη0 _)
        _ = Ub * muNorm l z.im 2 g ^ 2 := by ring
    calc 2 * T * ‖(z.im : ℂ) * ∑ x, star (g x) *
          muApply l z.im (weightedKernel l (colProfile l z o) (colProfile l z o) Gt) g x‖
        ≤ 2 * T * (Ub * muNorm l z.im 2 g ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * T * Ub * muNorm l z.im 2 g ^ 2 := by ring
  have hWp' : ∀ o (g : Site l → ℂ),
      muNorm l z.im 2 (muApply l z.im Gt (fun y => (colProfile l z o y : ℂ) * g y)) ≤
        Real.sqrt (2 * T * Ub) * muNorm l z.im 2 g := by
    intro o g
    refine (pow_le_pow_iff_left₀ (columns_muNorm_nonneg hη0 _)
      (mul_nonneg (Real.sqrt_nonneg _) (columns_muNorm_nonneg hη0 _)) two_ne_zero).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hWp o g
  -- the `4/3 → 4` bound of `𝖠`
  have h1 : ∀ f : Site l → ℂ, muNorm l z.im 4 (muApply l z.im Gt f) ≤
      c₁ * (A * muNorm l z.im (4 / 3) f) := by
    intro f
    obtain ⟨φ, hφ⟩ : ∃ φ, φ = muNorm l z.im (4 / 3) f := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u, u = muApply l z.im Gt f := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = muApply l z.im (freeKernel l z) f := ⟨_, rfl⟩
    rw [← hφ, ← hu]
    have hφ0 : 0 ≤ φ := hφ ▸ columns_muNorm_nonneg hη0 _
    have ha0 : 0 ≤ muNorm l z.im 4 u := columns_muNorm_nonneg hη0 _
    have hv8 : muNorm l z.im 8 v ≤ CF * φ := by rw [hv, hφ]; exact hF8 f
    have hS2 : muNorm l z.im 2 u ^ 2 ≤ 2 * T * (φ * muNorm l z.im 4 u) := by
      rw [columns_two hη0, hu]
      refine (hward f).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine (columns_pair_le hη0 _ _).trans ?_
      simp only [norm_star]
      rw [hφ]
      exact columns_holder hη0 columns_conj_four f _
    have hpt : ∀ x, ‖u x‖ ^ 2 ≤ 2 * (Lb * φ) ^ 2 + 2 * ‖v x‖ ^ 2 := by
      intro x
      have h1 : ‖u x‖ ≤ Lb * φ + ‖v x‖ := by
        calc ‖u x‖ = ‖(u x - v x) + v x‖ := by rw [sub_add_cancel]
          _ ≤ ‖u x - v x‖ + ‖v x‖ := norm_add_le _ _
          _ ≤ Lb * φ + ‖v x‖ := by
              gcongr
              rw [hu, hv, hφ]
              exact hD1 f x
      exact columns_sq_le (norm_nonneg _) h1
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = z.im * ∑ x, ‖u x‖ ^ 2 * ‖v x‖ ^ 2 := ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P, P = z.im * ∑ x, ‖u x‖ ^ 2 * ‖v x‖ ^ 4 := ⟨_, rfl⟩
    have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
    have hP0 : 0 ≤ P := by rw [hP]; positivity
    have hS4 : muNorm l z.im 4 u ^ 4 ≤
        2 * (Lb * φ) ^ 2 * muNorm l z.im 2 u ^ 2 + 2 * Q := by
      rw [columns_four hη0, columns_two hη0, hQ]
      have hx : ∀ x, ‖u x‖ ^ 4 ≤
          ‖u x‖ ^ 2 * (2 * (Lb * φ) ^ 2) + 2 * (‖u x‖ ^ 2 * ‖v x‖ ^ 2) := by
        intro x
        exact columns_four_le (hpt x)
      calc z.im * ∑ x, ‖u x‖ ^ 4
          ≤ z.im * ∑ x, (‖u x‖ ^ 2 * (2 * (Lb * φ) ^ 2) + 2 * (‖u x‖ ^ 2 * ‖v x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hx x) hη0
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
            ring
    have hQ2 : Q ^ 2 ≤ muNorm l z.im 2 u ^ 2 * P := by
      rw [columns_two hη0, hQ, hP]
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖u x‖)
        (fun x => ‖u x‖ * ‖v x‖ ^ 2)
      have e1 : ∑ x, ‖u x‖ ^ 2 * ‖v x‖ ^ 2 = ∑ x, ‖u x‖ * (‖u x‖ * ‖v x‖ ^ 2) :=
        Finset.sum_congr rfl fun x _ => by ring
      have e2 : ∑ x, ‖u x‖ ^ 2 * ‖v x‖ ^ 4 = ∑ x, (‖u x‖ * ‖v x‖ ^ 2) ^ 2 :=
        Finset.sum_congr rfl fun x _ => by ring
      rw [e1, e2]
      calc (z.im * ∑ x, ‖u x‖ * (‖u x‖ * ‖v x‖ ^ 2)) ^ 2
          = z.im ^ 2 * (∑ x, ‖u x‖ * (‖u x‖ * ‖v x‖ ^ 2)) ^ 2 := by ring
        _ ≤ z.im ^ 2 * ((∑ x, ‖u x‖ ^ 2) * ∑ x, (‖u x‖ * ‖v x‖ ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ = _ := by ring
    have hP2 : P ^ 2 ≤ muNorm l z.im 4 u ^ 4 * muNorm l z.im 8 v ^ 8 := by
      rw [columns_four hη0, columns_eight hη0, hP]
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖u x‖ ^ 2)
        (fun x => ‖v x‖ ^ 4)
      have e1 : ∑ x, ‖u x‖ ^ 4 = ∑ x, (‖u x‖ ^ 2) ^ 2 := Finset.sum_congr rfl fun x _ => by ring
      have e2 : ∑ x, ‖v x‖ ^ 8 = ∑ x, (‖v x‖ ^ 4) ^ 2 := Finset.sum_congr rfl fun x _ => by ring
      rw [e1, e2]
      calc (z.im * ∑ x, ‖u x‖ ^ 2 * ‖v x‖ ^ 4) ^ 2
          = z.im ^ 2 * (∑ x, ‖u x‖ ^ 2 * ‖v x‖ ^ 4) ^ 2 := by ring
        _ ≤ z.im ^ 2 * ((∑ x, (‖u x‖ ^ 2) ^ 2) * ∑ x, (‖v x‖ ^ 4) ^ 2) :=
            mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ = _ := by ring
    set a := muNorm l z.im 4 u with ha
    have hS2' : 0 ≤ muNorm l z.im 2 u ^ 2 := sq_nonneg _
    have hQ4 : Q ^ 4 ≤ 4 * CF ^ 8 * (A * φ) ^ 10 * a ^ 6 := by
      have hv8' : muNorm l z.im 8 v ^ 8 ≤ (CF * φ) ^ 8 :=
        pow_le_pow_left₀ (columns_muNorm_nonneg hη0 _) hv8 8
      have hT2 : T ^ 2 ≤ A ^ 10 := by
        calc T ^ 2 ≤ (A ^ 5) ^ 2 := pow_le_pow_left₀ hT0 hTA 2
          _ = A ^ 10 := by ring
      calc Q ^ 4 = (Q ^ 2) ^ 2 := by ring
        _ ≤ (muNorm l z.im 2 u ^ 2 * P) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hQ2 2
        _ = (muNorm l z.im 2 u ^ 2) ^ 2 * P ^ 2 := by ring
        _ ≤ (2 * T * (φ * a)) ^ 2 * (a ^ 4 * (CF * φ) ^ 8) := by
            gcongr
            exact hP2.trans (mul_le_mul_of_nonneg_left hv8' (by positivity))
        _ = 4 * CF ^ 8 * T ^ 2 * φ ^ 10 * a ^ 6 := by ring
        _ ≤ 4 * CF ^ 8 * A ^ 10 * φ ^ 10 * a ^ 6 := by gcongr
        _ = 4 * CF ^ 8 * (A * φ) ^ 10 * a ^ 6 := by ring
    have hS4' : a ^ 4 ≤ 4 * (A * φ) ^ 3 * a + 2 * Q := by
      calc a ^ 4 ≤ 2 * (Lb * φ) ^ 2 * muNorm l z.im 2 u ^ 2 + 2 * Q := hS4
        _ ≤ 2 * (Lb * φ) ^ 2 * (2 * T * (φ * a)) + 2 * Q := by gcongr
        _ = 4 * (T * Lb ^ 2) * φ ^ 3 * a + 2 * Q := by ring
        _ = 4 * (A * φ) ^ 3 * a + 2 * Q := by rw [← hA3]; ring
    have h := columns_absorb_one ha0 hQ0 (by positivity) (by positivity) hS4' hQ4
    rw [hc₁]
    calc a ≤ (16 + 256 * (4 * CF ^ 8)) * (A * φ) := h
      _ = _ := by ring
  -- the `2 → 4` bound of `𝖠`
  have h2 : ∀ f : Site l → ℂ, muNorm l z.im 4 (muApply l z.im Gt f) ≤
      Real.sqrt (2 * c₁ * (T * A)) * muNorm l z.im 2 f := by
    intro f
    obtain ⟨u, hu⟩ : ∃ u, u = muApply l z.im Gt f := ⟨_, rfl⟩
    rw [← hu]
    set a := muNorm l z.im 4 u with ha
    have ha0 : 0 ≤ a := columns_muNorm_nonneg hη0 _
    have ha4 : a ^ 4 = z.im * ∑ x, ‖u x‖ ^ 4 := columns_four hη0 u
    obtain ⟨h, hh⟩ : ∃ h : Site l → ℂ, h = fun x => star (u x) * ((‖u x‖ ^ 2 : ℝ) : ℂ) :=
      ⟨_, rfl⟩
    have hn : ∀ x, ‖h x‖ = ‖u x‖ ^ 3 := by
      intro x
      rw [hh, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      ring
    have hh3 : muNorm l z.im (4 / 3) h = a ^ 3 := by
      have e1 : ∀ x, ‖h x‖ ^ (4 / 3 : ℝ) = ‖u x‖ ^ 4 := by
        intro x
        rw [hn x, ← Real.rpow_natCast_mul (norm_nonneg _), ← Real.rpow_natCast]
        norm_num
      have e2 : muNorm l z.im (4 / 3) h = (a ^ 4) ^ (1 / (4 / 3) : ℝ) := by
        rw [ha4]
        change (z.im * ∑ x, ‖h x‖ ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3) : ℝ) = _
        rw [Finset.sum_congr rfl fun x _ => e1 x]
      rw [e2, ← Real.rpow_natCast_mul ha0, ← Real.rpow_natCast]
      norm_num
    have hpair : ((a ^ 4 : ℝ) : ℂ) = (z.im : ℂ) * ∑ y, f y * muApply l z.im Gt h y := by
      rw [← columns_swap hGs h f, ha4, ← hu]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      have hc : star (u x) * u x = ((‖u x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']
        push_cast
        ring
      rw [hh, mul_right_comm, hc]
      push_cast
      ring
    have hA4 : a ^ 4 ≤ muNorm l z.im 2 f * muNorm l z.im 2 (muApply l z.im Gt h) := by
      have h0 := columns_pair_le hη0 f (muApply l z.im Gt h)
      rw [← hpair, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h0
      exact h0.trans (columns_holder hη0 Real.HolderConjugate.two_two _ _)
    have hAh : muNorm l z.im 2 (muApply l z.im Gt h) ^ 2 ≤ 2 * c₁ * (T * A) * a ^ 6 := by
      rw [columns_two hη0]
      refine (hward h).trans ?_
      have h3 : ‖(z.im : ℂ) * ∑ x, star (h x) * muApply l z.im Gt h x‖ ≤
          a ^ 3 * (c₁ * (A * a ^ 3)) := by
        refine (columns_pair_le hη0 _ _).trans ?_
        simp only [norm_star]
        refine (columns_holder hη0 columns_conj_four h _).trans ?_
        rw [hh3]
        exact mul_le_mul_of_nonneg_left ((h1 h).trans_eq (by rw [hh3])) (by positivity)
      calc 2 * T * ‖(z.im : ℂ) * ∑ x, star (h x) * muApply l z.im Gt h x‖
          ≤ 2 * T * (a ^ 3 * (c₁ * (A * a ^ 3))) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 2 * c₁ * (T * A) * a ^ 6 := by ring
    have hF0 : 0 ≤ muNorm l z.im 2 f := columns_muNorm_nonneg hη0 _
    have hX : a ^ 2 * a ^ 6 ≤ (2 * c₁ * (T * A) * muNorm l z.im 2 f ^ 2) * a ^ 6 := by
      have hsq : (a ^ 4) ^ 2 ≤
          (muNorm l z.im 2 f * muNorm l z.im 2 (muApply l z.im Gt h)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hA4 2
      calc a ^ 2 * a ^ 6 = (a ^ 4) ^ 2 := by ring
        _ ≤ (muNorm l z.im 2 f * muNorm l z.im 2 (muApply l z.im Gt h)) ^ 2 := hsq
        _ = muNorm l z.im 2 f ^ 2 * muNorm l z.im 2 (muApply l z.im Gt h) ^ 2 := by ring
        _ ≤ muNorm l z.im 2 f ^ 2 * (2 * c₁ * (T * A) * a ^ 6) := by gcongr
        _ = _ := by ring
    have ha2 : a ^ 2 ≤ 2 * c₁ * (T * A) * muNorm l z.im 2 f ^ 2 := by
      rcases ha0.eq_or_lt with h0 | hpos
      · rw [← h0, zero_pow two_ne_zero]
        positivity
      · exact le_of_mul_le_mul_right hX (pow_pos hpos 6)
    refine (pow_le_pow_iff_left₀ ha0 (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact ha2
  -- the `2 → 4` bound of `𝖠p_o`
  have h5 : ∀ o (g : Site l → ℂ),
      muNorm l z.im 4 (muApply l z.im Gt (fun y => (colProfile l z o y : ℂ) * g y)) ≤
        c₅ * (B * muNorm l z.im 2 g) := by
    intro o g
    obtain ⟨F, hF⟩ : ∃ F, F = muNorm l z.im 2 g := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u, u = muApply l z.im Gt (fun y => (colProfile l z o y : ℂ) * g y) :=
      ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = muApply l z.im (freeKernel l z)
        (fun y => (colProfile l z o y : ℂ) * g y) := ⟨_, rfl⟩
    rw [← hF, ← hu]
    have hF0 : 0 ≤ F := hF ▸ columns_muNorm_nonneg hη0 _
    have hv4 : muNorm l z.im 4 v ≤ CF * F := by
      have h := hFw' o g
      have e : muApply l z.im (weightedKernel l 1 (colProfile l z o) (freeKernel l z)) g = v := by
        funext x
        rw [columns_weighted_apply, hv]
        simp
      rwa [e, ← hF] at h
    have hpt : ∀ x, ‖u x‖ ^ 2 ≤ 2 * (Hb * F) ^ 2 + 2 * ‖v x‖ ^ 2 := by
      intro x
      have h1 : ‖u x‖ ≤ Hb * F + ‖v x‖ := by
        calc ‖u x‖ = ‖(u x - v x) + v x‖ := by rw [sub_add_cancel]
          _ ≤ ‖u x - v x‖ + ‖v x‖ := norm_add_le _ _
          _ ≤ Hb * F + ‖v x‖ := by
              gcongr
              rw [hu, hv, hF]
              exact hD5 o g x
      exact columns_sq_le (norm_nonneg _) h1
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = z.im * ∑ x, ‖u x‖ ^ 2 * ‖v x‖ ^ 2 := ⟨_, rfl⟩
    have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
    have hS4 : muNorm l z.im 4 u ^ 4 ≤
        2 * (Hb * F) ^ 2 * muNorm l z.im 2 u ^ 2 + 2 * Q := by
      rw [columns_four hη0, columns_two hη0, hQ]
      have hx : ∀ x, ‖u x‖ ^ 4 ≤
          ‖u x‖ ^ 2 * (2 * (Hb * F) ^ 2) + 2 * (‖u x‖ ^ 2 * ‖v x‖ ^ 2) := by
        intro x
        exact columns_four_le (hpt x)
      calc z.im * ∑ x, ‖u x‖ ^ 4
          ≤ z.im * ∑ x, (‖u x‖ ^ 2 * (2 * (Hb * F) ^ 2) + 2 * (‖u x‖ ^ 2 * ‖v x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hx x) hη0
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
            ring
    have hQ2 : Q ^ 2 ≤ muNorm l z.im 4 u ^ 4 * muNorm l z.im 4 v ^ 4 := by
      rw [columns_four hη0, columns_four hη0, hQ]
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖u x‖ ^ 2)
        (fun x => ‖v x‖ ^ 2)
      have e1 : ∑ x, ‖u x‖ ^ 4 = ∑ x, (‖u x‖ ^ 2) ^ 2 := Finset.sum_congr rfl fun x _ => by ring
      have e2 : ∑ x, ‖v x‖ ^ 4 = ∑ x, (‖v x‖ ^ 2) ^ 2 := Finset.sum_congr rfl fun x _ => by ring
      rw [e1, e2]
      calc (z.im * ∑ x, ‖u x‖ ^ 2 * ‖v x‖ ^ 2) ^ 2
          = z.im ^ 2 * (∑ x, ‖u x‖ ^ 2 * ‖v x‖ ^ 2) ^ 2 := by ring
        _ ≤ z.im ^ 2 * ((∑ x, (‖u x‖ ^ 2) ^ 2) * ∑ x, (‖v x‖ ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ = _ := by ring
    have hS2 : muNorm l z.im 2 u ^ 2 ≤ 2 * T * Ub * F ^ 2 := by
      rw [hu, hF]
      exact hWp o g
    have hBF : F ≤ B * F := le_mul_of_one_le_left hF0 hB1
    have h1' : muNorm l z.im 4 u ^ 4 ≤ 4 * (B * F) ^ 4 + 2 * Q := by
      calc muNorm l z.im 4 u ^ 4 ≤ 2 * (Hb * F) ^ 2 * muNorm l z.im 2 u ^ 2 + 2 * Q := hS4
        _ ≤ 2 * (Hb * F) ^ 2 * (2 * T * Ub * F ^ 2) + 2 * Q := by gcongr
        _ = 4 * (Hb ^ 2 * (T * Ub)) * F ^ 4 + 2 * Q := by ring
        _ = 4 * (B * F) ^ 4 + 2 * Q := by rw [← hB4]; ring
    have h2' : Q ^ 2 ≤ muNorm l z.im 4 u ^ 4 * (CF * (B * F)) ^ 4 := by
      refine hQ2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine pow_le_pow_left₀ (columns_muNorm_nonneg hη0 _) (hv4.trans ?_) 4
      exact mul_le_mul_of_nonneg_left hBF hCF.le
    have h := columns_absorb_two hQ0 (by positivity) h1' h2'
    rw [hc₅]
    exact h
  -- the `2 → 2` and `4/3 → 2` bounds of `p_o𝖠`
  have hdual : ∀ o (f : Site l → ℂ),
      muNorm l z.im 2 (muApply l z.im (weightedKernel l (colProfile l z o) 1 Gt) f) ^ 2 ≤
        z.im * ∑ y, ‖f y‖ * ‖muApply l z.im Gt (fun x => (colProfile l z o x : ℂ) *
          star (muApply l z.im (weightedKernel l (colProfile l z o) 1 Gt) f x)) y‖ := by
    intro o f
    obtain ⟨u, hu⟩ : ∃ u, u = muApply l z.im (weightedKernel l (colProfile l z o) 1 Gt) f :=
      ⟨_, rfl⟩
    rw [← hu]
    have hux : ∀ x, u x = (colProfile l z o x : ℂ) * muApply l z.im Gt f x := by
      intro x
      rw [hu, columns_weighted_apply]
      simp
    have e : ((muNorm l z.im 2 u ^ 2 : ℝ) : ℂ) = (z.im : ℂ) * ∑ y, f y *
        muApply l z.im Gt (fun x => (colProfile l z o x : ℂ) * star (u x)) y := by
      rw [← columns_swap hGs, columns_two hη0]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_comm (colProfile l z o x : ℂ), mul_assoc, ← hux x, Complex.star_def,
        Complex.conj_mul']
    have h0 := columns_pair_le hη0 f
      (muApply l z.im Gt (fun x => (colProfile l z o x : ℂ) * star (u x)))
    rwa [← e, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h0
  have h3 : ∀ o (f : Site l → ℂ),
      muNorm l z.im 2 (muApply l z.im (weightedKernel l (colProfile l z o) 1 Gt) f) ≤
        Real.sqrt (2 * T * Ub) * muNorm l z.im 2 f := by
    intro o f
    have hd := hdual o f
    set u := muApply l z.im (weightedKernel l (colProfile l z o) 1 Gt) f
    refine columns_le_of_sq (columns_muNorm_nonneg hη0 _)
      (mul_nonneg (Real.sqrt_nonneg _) (columns_muNorm_nonneg hη0 _)) ?_
    refine hd.trans ((columns_holder hη0 Real.HolderConjugate.two_two _ _).trans ?_)
    have h := hWp' o (fun x => star (u x))
    rw [columns_muNorm_star] at h
    calc muNorm l z.im 2 f * muNorm l z.im 2
          (muApply l z.im Gt (fun x => (colProfile l z o x : ℂ) * star (u x)))
        ≤ muNorm l z.im 2 f * (Real.sqrt (2 * T * Ub) * muNorm l z.im 2 u) :=
          mul_le_mul_of_nonneg_left h (columns_muNorm_nonneg hη0 _)
      _ = _ := by ring
  have h4 : ∀ o (f : Site l → ℂ),
      muNorm l z.im 2 (muApply l z.im (weightedKernel l (colProfile l z o) 1 Gt) f) ≤
        c₅ * (B * muNorm l z.im (4 / 3) f) := by
    intro o f
    have hd := hdual o f
    set u := muApply l z.im (weightedKernel l (colProfile l z o) 1 Gt) f
    refine columns_le_of_sq (columns_muNorm_nonneg hη0 _)
      (mul_nonneg hc₅0 (mul_nonneg (by linarith) (columns_muNorm_nonneg hη0 _))) ?_
    refine hd.trans ((columns_holder hη0 columns_conj_four _ _).trans ?_)
    have h := h5 o (fun x => star (u x))
    rw [columns_muNorm_star] at h
    calc muNorm l z.im (4 / 3) f * muNorm l z.im 4
          (muApply l z.im Gt (fun x => (colProfile l z o x : ℂ) * star (u x)))
        ≤ muNorm l z.im (4 / 3) f * (c₅ * (B * muNorm l z.im 2 u)) :=
          mul_le_mul_of_nonneg_left h (columns_muNorm_nonneg hη0 _)
      _ = _ := by ring
  -- the five bounds with the common constant
  have hA0 : 0 ≤ A := by linarith
  have hB0 : 0 ≤ B := by linarith
  refine ⟨fun f => ?_, fun f => ?_, fun o => ⟨fun f => ?_, fun f => ?_, fun f => ?_⟩⟩
  · have e : C * T ^ (1 / 3 : ℝ) * Lb ^ (2 / 3 : ℝ) = C * A := by rw [hA]; ring
    rw [e]
    calc muNorm l z.im 4 (muApply l z.im Gt f) ≤ c₁ * (A * muNorm l z.im (4 / 3) f) := h1 f
      _ ≤ C * (A * muNorm l z.im (4 / 3) f) :=
          mul_le_mul_of_nonneg_right hc₁C (mul_nonneg hA0 (columns_muNorm_nonneg hη0 _))
      _ = C * A * muNorm l z.im (4 / 3) f := by ring
  · rw [← hA]
    calc muNorm l z.im 4 (muApply l z.im Gt f)
        ≤ Real.sqrt (2 * c₁ * (T * A)) * muNorm l z.im 2 f := h2 f
      _ = Real.sqrt (2 * c₁) * Real.sqrt (T * A) * muNorm l z.im 2 f := by
          rw [Real.sqrt_mul (by positivity)]
      _ ≤ C * Real.sqrt (T * A) * muNorm l z.im 2 f := by
          gcongr
          exact columns_muNorm_nonneg hη0 _
  · calc muNorm l z.im 2 (muApply l z.im (weightedKernel l (colProfile l z o) 1 Gt) f)
        ≤ Real.sqrt (2 * T * Ub) * muNorm l z.im 2 f := h3 o f
      _ = Real.sqrt 2 * Real.sqrt (T * Ub) * muNorm l z.im 2 f := by
          rw [mul_assoc 2 T Ub, Real.sqrt_mul (by norm_num)]
      _ ≤ C * Real.sqrt (T * Ub) * muNorm l z.im 2 f := by
          gcongr
          exact columns_muNorm_nonneg hη0 _
  · have e : C * Hb ^ (1 / 2 : ℝ) * (T * Ub) ^ (1 / 4 : ℝ) = C * B := by rw [hB]; ring
    rw [e]
    calc muNorm l z.im 2 (muApply l z.im (weightedKernel l (colProfile l z o) 1 Gt) f)
        ≤ c₅ * (B * muNorm l z.im (4 / 3) f) := h4 o f
      _ ≤ C * (B * muNorm l z.im (4 / 3) f) :=
          mul_le_mul_of_nonneg_right hc₅C (mul_nonneg hB0 (columns_muNorm_nonneg hη0 _))
      _ = C * B * muNorm l z.im (4 / 3) f := by ring
  · have e : C * Hb ^ (1 / 2 : ℝ) * (T * Ub) ^ (1 / 4 : ℝ) = C * B := by rw [hB]; ring
    rw [e]
    have e2 : muApply l z.im (weightedKernel l 1 (colProfile l z o) Gt) f =
        muApply l z.im Gt (fun y => (colProfile l z o y : ℂ) * f y) := by
      funext x
      rw [columns_weighted_apply]
      simp
    rw [e2]
    calc muNorm l z.im 4 (muApply l z.im Gt (fun y => (colProfile l z o y : ℂ) * f y))
        ≤ c₅ * (B * muNorm l z.im 2 f) := h5 o f
      _ ≤ C * (B * muNorm l z.im 2 f) :=
          mul_le_mul_of_nonneg_right hc₅C (mul_nonneg hB0 (columns_muNorm_nonneg hη0 _))
      _ = C * B * muNorm l z.im 2 f := by ring

end Anderson2D.Evol
