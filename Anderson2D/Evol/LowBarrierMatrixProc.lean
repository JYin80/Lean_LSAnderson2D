module

public import Anderson2D.Evol.LowBarrierGrid

/-!
# The matrix `p_o𝖠p_x` and its barrier, §13.8

The noise rate (13.38) and the drift of the matrix `p_o𝖠p_x` at a node, and the barrier `U_b` of
(13.34) for `‖p_o𝖠p_x‖` after `T₀`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-! ### Operator bounds in counting coordinates -/

section Norm

open scoped Matrix.Norms.L2Operator

/-- `∑‖(Ax)_i‖² ≤ ‖A‖²∑‖x_i‖²` for the Hilbert operator norm. -/
private theorem lbm_sum_le (A : Matrix (Site l) (Site l) ℂ) (x : Site l → ℂ) :
    ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  have h := (toEuclideanCLM (n := Site l) (𝕜 := ℂ) A).le_opNorm (WithLp.toLp 2 x)
  rw [toEuclideanCLM_toLp, l2_opNorm_toEuclideanCLM] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simpa using h2

/-- The Hilbert operator norm from the quadratic bound. -/
private theorem lbm_norm_le {A : Matrix (Site l) (Site l) ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : OpNormLe A c) : ‖A‖ ≤ c := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simpa using h (WithLp.ofLp x)

/-- `OpNormLe A t ↔ ‖A‖ ≤ t` for `t ≥ 0`. -/
private theorem lbm_opNormLe_iff {A : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t) :
    OpNormLe A t ↔ ‖A‖ ≤ t :=
  ⟨lbm_norm_le ht, fun h x => (lbm_sum_le A x).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩

/-- The entrywise conjugate has the same operator bound. -/
private theorem lbm_map_star {A : Matrix (Site l) (Site l) ℂ} {t : ℝ} (h : OpNormLe A t) :
    OpNormLe (A.map star) t := by
  intro x
  have e : ∀ a, ‖((A.map star) *ᵥ x) a‖ = ‖(A *ᵥ star x) a‖ := by
    intro a
    have : ((A.map star) *ᵥ x) a = star ((A *ᵥ star x) a) := by
      simp only [mulVec, dotProduct, map_apply, Pi.star_apply, star_sum, star_mul', star_star]
    rw [this, norm_star]
  have hx := h (star x)
  simp only [Pi.star_apply, norm_star] at hx
  simpa only [e] using hx

/-- The transpose has the same operator bound. -/
private theorem lbm_transpose {A : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe A t) : OpNormLe Aᵀ t := by
  have hH : OpNormLe Aᴴ t := by
    rw [lbm_opNormLe_iff ht, l2_opNorm_conjTranspose]
    exact (lbm_opNormLe_iff ht).1 h
  have e : Aᵀ = Aᴴ.map star := by
    ext a b
    simp [conjTranspose_apply]
  rw [e]
  exact lbm_map_star hH

/-- Products: `‖AB‖ ≤ ab` from `‖A‖ ≤ a`, `‖B‖ ≤ b`. -/
private theorem lbm_mul {A B : Matrix (Site l) (Site l) ℂ} {a b : ℝ}
    (hA : OpNormLe A a) (hB : OpNormLe B b) : OpNormLe (A * B) (a * b) := by
  intro x
  rw [← mulVec_mulVec]
  calc _ ≤ a ^ 2 * ∑ i, ‖(B *ᵥ x) i‖ ^ 2 := hA _
    _ ≤ a ^ 2 * (b ^ 2 * ∑ i, ‖x i‖ ^ 2) := mul_le_mul_of_nonneg_left (hB x) (by positivity)
    _ = _ := by ring

/-- Real scalars: `‖cA‖ ≤ ca` for `c ≥ 0`. -/
private theorem lbm_smul {A : Matrix (Site l) (Site l) ℂ} {a c : ℝ} (hc : 0 ≤ c)
    (hA : OpNormLe A a) : OpNormLe (((c : ℝ) : ℂ) • A) (c * a) := by
  intro x
  have e : ∀ i, ‖((((c : ℝ) : ℂ) • A) *ᵥ x) i‖ ^ 2 = c ^ 2 * ‖(A *ᵥ x) i‖ ^ 2 := by
    intro i
    have : ((((c : ℝ) : ℂ) • A) *ᵥ x) i = ((c : ℝ) : ℂ) * (A *ᵥ x) i := by
      simp only [mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, mul_pow]
  simp only [e, ← Finset.mul_sum]
  calc c ^ 2 * ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ c ^ 2 * (a ^ 2 * ∑ i, ‖x i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hA x) (by positivity)
    _ = _ := by ring

/-- The operator bound by the sum of the moduli of the entries. -/
private theorem lbm_entries (A : Matrix (Site l) (Site l) ℂ) :
    OpNormLe A (∑ a, ∑ b, ‖A a b‖) := by
  intro x
  have hrow : ∀ a, ‖(A *ᵥ x) a‖ ^ 2 ≤ (∑ b, ‖A a b‖ ^ 2) * ∑ b, ‖x b‖ ^ 2 := by
    intro a
    have h1 : ‖(A *ᵥ x) a‖ ≤ ∑ b, ‖A a b‖ * ‖x b‖ := by
      simp only [mulVec, dotProduct]
      exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => norm_mul _ _))
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have hF : ∑ a, ∑ b, ‖A a b‖ ^ 2 ≤ (∑ a, ∑ b, ‖A a b‖) ^ 2 := by
    calc ∑ a, ∑ b, ‖A a b‖ ^ 2 ≤ ∑ a, (∑ b, ‖A a b‖) ^ 2 :=
          Finset.sum_le_sum fun a _ => Finset.sum_sq_le_sq_sum_of_nonneg fun b _ => norm_nonneg _
      _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg fun a _ =>
          Finset.sum_nonneg fun b _ => norm_nonneg _
  calc ∑ a, ‖(A *ᵥ x) a‖ ^ 2 ≤ ∑ a, (∑ b, ‖A a b‖ ^ 2) * ∑ b, ‖x b‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => hrow a
    _ = (∑ a, ∑ b, ‖A a b‖ ^ 2) * ∑ b, ‖x b‖ ^ 2 := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hF (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- An operator bound from the unit vectors. -/
private theorem lbm_of_unit {A : Matrix (Site l) (Site l) ℂ} {r : ℝ}
    (h : ∀ w : Site l → ℂ, ∑ p, ‖w p‖ ^ 2 = 1 → ∑ p, ‖(A *ᵥ w) p‖ ^ 2 ≤ r ^ 2) :
    OpNormLe A r := by
  intro x
  set s : ℝ := ∑ p, ‖x p‖ ^ 2 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hs0.eq_or_lt with h0 | h0
  · have hx : x = 0 := by
      funext p
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => sq_nonneg ‖x p‖)).1 h0.symm p
        (Finset.mem_univ p)
      simpa using this
    simp only [hx, mulVec_zero, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero]
    rw [← h0, mul_zero]
  · set c : ℝ := 1 / Real.sqrt s with hc
    have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0
    have hsp : 0 < Real.sqrt s := Real.sqrt_pos.2 h0
    have hc2 : c ^ 2 * s = 1 := by
      rw [hc, div_pow, one_pow, hsq]
      field_simp
    have hw : ∑ p, ‖(((c : ℝ) : ℂ) • x) p‖ ^ 2 = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, mul_pow,
        ← Finset.mul_sum, ← hs, Real.norm_eq_abs, sq_abs]
      exact hc2
    have h1 := h _ hw
    have e : ∀ p, ‖(A *ᵥ (((c : ℝ) : ℂ) • x)) p‖ ^ 2 = c ^ 2 * ‖(A *ᵥ x) p‖ ^ 2 := by
      intro p
      rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [e, ← Finset.mul_sum] at h1
    have hc0 : 0 < c ^ 2 := by positivity
    nlinarith

end Norm

/-- The `μ`-operator of a weighted kernel is bounded on `L²(μ)` by `C` exactly when the counting
matrix `ηwKv` is bounded on `ℓ²` by `C`. -/
private theorem lbm_mu_iff {η C : ℝ} (hη : 0 < η) (hC : 0 ≤ C) (w v : Site l → ℝ)
    (K : Matrix (Site l) (Site l) ℂ) :
    MuBounded l η 2 2 C (weightedKernel l w v K) ↔
      OpNormLe (of fun a b => (η : ℂ) * (w a : ℂ) * K a b * (v b : ℂ)) C := by
  have hm : ∀ f : Site l → ℂ, muApply l η (weightedKernel l w v K) f =
      (of fun a b => (η : ℂ) * (w a : ℂ) * K a b * (v b : ℂ)) *ᵥ f := by
    intro f
    funext a
    simp only [muApply, weightedKernel, of_apply, mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hn : ∀ f : Site l → ℂ, muNorm l η 2 f = Real.sqrt (η * ∑ x, ‖f x‖ ^ 2) := by
    intro f
    rw [muNorm, Real.sqrt_eq_rpow]
    simp only [Real.rpow_two]
  constructor
  · intro h x
    have h1 := h x
    rw [hm, hn, hn] at h1
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h2
    nlinarith
  · intro h f
    rw [hm, hn, hn]
    have h1 := h f
    calc Real.sqrt (η * ∑ x, ‖((of fun a b => (η : ℂ) * (w a : ℂ) * K a b * (v b : ℂ)) *ᵥ f) x‖ ^ 2)
        ≤ Real.sqrt (C ^ 2 * (η * ∑ x, ‖f x‖ ^ 2)) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = C * Real.sqrt (η * ∑ x, ‖f x‖ ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC]

/-- `‖f‖_{2,μ} = (η∑_x|f(x)|²)^{1/2}`. -/
private theorem lbm_muNorm_two (η : ℝ) (f : Site l → ℂ) :
    muNorm l η 2 f = Real.sqrt (η * ∑ x, ‖f x‖ ^ 2) := by
  rw [muNorm, Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]

/-- `‖f‖_{2,μ} ≤ H` gives `η∑_x|f(x)|² ≤ H²` for `η ≥ 0`. -/
private theorem lbm_muNorm_sq {η H : ℝ} (hη : 0 ≤ η) {f : Site l → ℂ}
    (h : muNorm l η 2 f ≤ H) : η * ∑ x, ‖f x‖ ^ 2 ≤ H ^ 2 := by
  rw [lbm_muNorm_two] at h
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rwa [Real.sq_sqrt (mul_nonneg hη (Finset.sum_nonneg fun _ _ => sq_nonneg _))] at h2

/-- The hopping matrix has real entries. -/
private theorem lbm_hop_real : ∀ x y, (hopping l x y).im = 0 := by
  intro x y
  simp only [hopping, Matrix.of_apply]
  split_ifs <;> simp

/-- The free kernel `F = (A − z)⁻¹` is symmetric off the real axis. -/
private theorem lbm_free_symm (z : ℂ) (hz : z.im ≠ 0) (x y : Site l) :
    freeKernel l z y x = freeKernel l z x y := by
  have hA := hopping_sub_smul_mul_freeKernel (L := l) z hz
  have hT : (hopping l)ᵀ = hopping l := root_transpose_eq hopping_isHermitian lbm_hop_real
  have hAt : (hopping l - z • (1 : Matrix (Site l) (Site l) ℂ))ᵀ =
      hopping l - z • (1 : Matrix (Site l) (Site l) ℂ) := by
    rw [transpose_sub, transpose_smul, transpose_one, hT]
  have h1 : (hopping l - z • (1 : Matrix (Site l) (Site l) ℂ)) * (freeKernel l z)ᵀ = 1 := by
    have h := congrArg transpose (mul_eq_one_comm.mp hA)
    rwa [transpose_mul, transpose_one, hAt] at h
  have h2 : (freeKernel l z)ᵀ = freeKernel l z := by
    rw [← inv_eq_right_inv h1, inv_eq_right_inv hA]
  exact congrFun (congrFun h2 x) y

/-- `S = (I − Q)⁻¹` is symmetric for a symmetric resolvent. -/
private theorem lbm_physS_symm {d : RespData l} (hG : ∀ a b, d.G b a = d.G a b) (i y : Site l) :
    physS d y i = physS d i y := by
  have hG' : d.Gᵀ = d.G := by
    ext a b
    exact hG a b
  have hQ : (analyticQ d.G d.β)ᵀ = analyticQ d.G d.β := by
    ext x y
    simp only [transpose_apply, analyticQ, of_apply]
    rw [← transpose_apply d.G x y, hG']
  have h : (physS d)ᵀ = physS d := by
    rw [physS, transpose_nonsing_inv, transpose_sub, transpose_one, hQ]
  exact congrFun (congrFun h i) y


/-! ### The noise rate (13.38) -/

/-- `(G diag(f) G')_ab = ∑_i G_ai f_i G'_ib`. -/
private theorem lbm_triple (G G' : Matrix (Site l) (Site l) ℂ) (f : Site l → ℂ) (a b : Site l) :
    (G * diagonal f * G') a b = ∑ i, G a i * f i * G' i b := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

/-- The first bracket of (13.38) in counting coordinates: if
`η∑_a p_o(a)²|G_ai|² ≤ K(1 + H² + p_o(i)²)` for every `i`, `S` is symmetric with `‖S‖ ≤ C_S`,
`‖ηG[p_x]‖ ≤ A` and `‖η[p_o]G[p_x]‖ ≤ U`, then `B_y = −η[p_o]G diag(Se_y)G[p_x]` has
`η∑_y‖B_yv‖² ≤ C_S²K((1 + H²)A² + U²)‖v‖²`. -/
private theorem lbm_bracket {η CS K H A U : ℝ} (hη : 0 < η) (hK : 0 ≤ K)
    (G S : Matrix (Site l) (Site l) ℂ) (po px : Site l → ℝ)
    (hS : ∀ i y, S y i = S i y) (hSn : OpNormLe S CS)
    (hcol : ∀ i, η * ∑ a, po a ^ 2 * ‖G a i‖ ^ 2 ≤ K * (1 + H ^ 2 + po i ^ 2))
    (hA : OpNormLe (of fun a b => (η : ℂ) * G a b * (px b : ℂ)) A)
    (hU : OpNormLe (of fun a b => (η : ℂ) * (po a : ℂ) * G a b * (px b : ℂ)) U)
    (v : Site l → ℂ) :
    η * ∑ y, ∑ a, ‖((of fun a b => (η : ℂ) * (po a : ℂ) *
        (-(G * diagonal (fun i => S i y) * G) a b) * (px b : ℂ)) *ᵥ v) a‖ ^ 2 ≤
      CS ^ 2 * K * ((1 + H ^ 2) * A ^ 2 + U ^ 2) * ∑ a, ‖v a‖ ^ 2 := by
  set u : Site l → ℂ := fun i => ∑ b, G i b * (px b : ℂ) * v b with hu
  have hentry : ∀ y a, ((of fun a b => (η : ℂ) * (po a : ℂ) *
        (-(G * diagonal (fun i => S i y) * G) a b) * (px b : ℂ)) *ᵥ v) a =
      -((η : ℂ) * (po a : ℂ)) * ∑ i, S y i * (G a i * u i) := by
    intro y a
    have e3 : ∀ b, (G * diagonal (fun i => S i y) * G) a b = ∑ i, G a i * S i y * G i b := by
      intro b
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal]
    simp only [mulVec, dotProduct, of_apply, e3, hu,
      Finset.mul_sum, Finset.sum_mul, neg_mul, mul_neg, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_)
    rw [hS i y]
    ring
  have hrow : ∀ a, ∑ y, ‖((of fun a b => (η : ℂ) * (po a : ℂ) *
        (-(G * diagonal (fun i => S i y) * G) a b) * (px b : ℂ)) *ᵥ v) a‖ ^ 2 ≤
      η ^ 2 * po a ^ 2 * (CS ^ 2 * ∑ i, ‖G a i‖ ^ 2 * ‖u i‖ ^ 2) := by
    intro a
    have hS' := hSn (fun i => G a i * u i)
    have e : ∀ y, ‖((of fun a b => (η : ℂ) * (po a : ℂ) *
        (-(G * diagonal (fun i => S i y) * G) a b) * (px b : ℂ)) *ᵥ v) a‖ ^ 2 =
        η ^ 2 * po a ^ 2 * ‖(S *ᵥ fun i => G a i * u i) y‖ ^ 2 := by
      intro y
      rw [hentry, norm_mul, norm_neg, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
      rfl
    simp only [e, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (hS'.trans (le_of_eq ?_)) (by positivity)
    simp only [norm_mul, mul_pow]
  have hsum : η * ∑ y, ∑ a, ‖((of fun a b => (η : ℂ) * (po a : ℂ) *
        (-(G * diagonal (fun i => S i y) * G) a b) * (px b : ℂ)) *ᵥ v) a‖ ^ 2 ≤
      η ^ 2 * CS ^ 2 * ∑ i, ‖u i‖ ^ 2 * (η * ∑ a, po a ^ 2 * ‖G a i‖ ^ 2) := by
    rw [Finset.sum_comm]
    calc _ ≤ η * ∑ a, η ^ 2 * po a ^ 2 * (CS ^ 2 * ∑ i, ‖G a i‖ ^ 2 * ‖u i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hrow a) hη.le
      _ = _ := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
          ring
  have hU' : η ^ 2 * ∑ i, po i ^ 2 * ‖u i‖ ^ 2 ≤ U ^ 2 * ∑ a, ‖v a‖ ^ 2 := by
    refine le_trans (le_of_eq ?_) (hU v)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ((of fun a b => (η : ℂ) * (po a : ℂ) * G a b * (px b : ℂ)) *ᵥ v) i =
        ((η * po i : ℝ) : ℂ) * u i := by
      simp only [mulVec, dotProduct, of_apply, hu, Finset.mul_sum]
      push_cast
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hA' : η ^ 2 * ∑ i, ‖u i‖ ^ 2 ≤ A ^ 2 * ∑ a, ‖v a‖ ^ 2 := by
    refine le_trans (le_of_eq ?_) (hA v)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ((of fun a b => (η : ℂ) * G a b * (px b : ℂ)) *ᵥ v) i = (η : ℂ) * u i := by
      simp only [mulVec, dotProduct, of_apply, hu, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hv0 : 0 ≤ ∑ a, ‖v a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc _ ≤ η ^ 2 * CS ^ 2 * ∑ i, ‖u i‖ ^ 2 * (η * ∑ a, po a ^ 2 * ‖G a i‖ ^ 2) := hsum
    _ ≤ η ^ 2 * CS ^ 2 * ∑ i, ‖u i‖ ^ 2 * (K * (1 + H ^ 2 + po i ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hcol i) (sq_nonneg _)) (by positivity)
    _ = CS ^ 2 * K * ((1 + H ^ 2) * (η ^ 2 * ∑ i, ‖u i‖ ^ 2) +
          η ^ 2 * ∑ i, po i ^ 2 * ‖u i‖ ^ 2) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ ≤ CS ^ 2 * K * ((1 + H ^ 2) * (A ^ 2 * ∑ a, ‖v a‖ ^ 2) + U ^ 2 * ∑ a, ‖v a‖ ^ 2) := by
        gcongr
    _ = _ := by ring

/-- (13.38): in the window and the low ratio, at a state with
`0 ≤ s ≤ C_T log 𝔪` where the node conditions hold and `G̃` passes the tests (13.18)
 at levels `L_b, H_b, U_b ≥ 1`, the first-order coefficients
`B_y = η[p_o]∂_yG̃[p_x]` of the matrix `p_o𝖠p_x` in counting coordinates have both brackets
`β̃∑_y‖B_yv‖²`, `β̃∑_y‖B_y^*v‖²` at most `C((1 + H_b²)U_b + U_b²/T)/Y · ‖v‖²`. -/
theorem lowBarrierMatrixProc_rate (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ → ∃ C 𝔪₁ : ℝ, 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ CT * Real.log 𝔪 →
    comparisonNode_margin E 𝔪 cg m p ν₀ →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let Gf := lowBarrierGrid_fn E 𝔪 ρ ν₀
    let G := (branchData 𝔪 E (1 / 𝔪) (fun _ => ν₀) p).G
    let T := Real.exp p.2
    ∀ Lb Hb Ub : ℝ, 1 ≤ Lb → 1 ≤ Hb → 1 ≤ Ub → ColTests l z G Lb Hb Ub →
    ∀ o x : Site l,
    let B : Site l → Matrix (Site l) (Site l) ℂ := fun y => of fun a b =>
      (z.im : ℂ) * (colProfile l z o a : ℂ) * lowBarrierGrid_d1 (fun q => Gf q a b) p y *
        (colProfile l z x b : ℂ)
    ∀ v : Site l → ℂ,
      remVar (1 / 𝔪) p.2 * ∑ y, ∑ a, ‖(B y *ᵥ v) a‖ ^ 2 ≤
          C * ((1 + Hb ^ 2) * Ub + Ub ^ 2 / T) / m.im * ∑ a, ‖v a‖ ^ 2 ∧
        remVar (1 / 𝔪) p.2 * ∑ y, ∑ a, ‖((B y)ᴴ *ᵥ v) a‖ ^ 2 ≤
          C * ((1 + Hb ^ 2) * Ub + Ub ^ 2 / T) / m.im * ∑ a, ‖v a‖ ^ 2 := by
  intro haE hcg hCL hCT haρ
  obtain ⟨CS, 𝔪s, hCS, hnoise⟩ := lowBarrierGrid_noise aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨C₁, A₁, 𝔪n, -, -, h𝔪n2, hnode⟩ :=
    typicalMixtureSteps_node aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪b, -, hbr⟩ := comparisonNode_branch aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Cl, 𝔪l, hCl, hlegs⟩ := cl_legs aE haE
  obtain ⟨CF, 𝔪f, hCF, hconv⟩ := colProfile_conv aE haE
  refine ⟨CS ^ 2 * (2 * CF + 2) * (Cl ^ 2 + 1), max (max 𝔪s 𝔪n) (max 𝔪b (max 𝔪l 𝔪f)),
    by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap z hlow p ν₀ hs0 hsT hmarg ρ Gf G T Lb Hb Ub hLb hHb hUb
    hcol o x B v
  have h𝔪s : 𝔪s ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪n : 𝔪n ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪b : 𝔪b ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪
  have h𝔪l : 𝔪l ≤ 𝔪 :=
    le_trans (le_trans (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))) h𝔪
  have h𝔪f : 𝔪f ≤ 𝔪 :=
    le_trans (le_trans (le_max_right _ _) ((le_max_right _ _).trans (le_max_right _ _))) h𝔪
  obtain ⟨hY, -, -, -, -, -, -, -, -, -, hsym, -⟩ :=
    hnode 𝔪 h𝔪n l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  obtain ⟨hd1, hSn⟩ := hnoise 𝔪 h𝔪s l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  obtain ⟨-, -, -, hy, -⟩ := hbr 𝔪 h𝔪b l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  set d := branchData 𝔪 E (1 / 𝔪) (fun _ => ν₀) p with hd
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < m.im := by linarith
  have hη : z.im = 1 / 𝔪 * m.im := by simp [z]
  have hη0 : 0 < z.im := by rw [hη]; positivity
  have hT0 : 0 < T := Real.exp_pos _
  have hU0 : 0 ≤ Ub := by linarith
  have hH0 : 0 ≤ Hb := by linarith
  have hCF0 : 0 ≤ 2 * CF + 2 := by positivity
  -- the resolvent is symmetric, and so are `S` and the first-order coefficients
  have hGs : ∀ a b, G b a = G a b := hsym
  have hSs : ∀ i y, physS d y i = physS d i y := lbm_physS_symm hsym
  set D1 : Site l → Site l → Site l → ℂ := fun a b y =>
    lowBarrierGrid_d1 (fun q => Gf q a b) p y with hD1
  have hD1e : ∀ a b y, D1 a b y = -(G * diagonal (fun i => physS d i y) * G) a b := hd1
  have hD1s : ∀ a b y, D1 b a y = D1 a b y := by
    intro a b y
    rw [hD1e, hD1e, lbm_triple, lbm_triple]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hGs b i, hGs i a]
    ring
  -- the legs `‖ηG[p_x]‖ ≤ C(TU)^{1/2}` from (13.19)
  have hνim : ∀ y, m.im / 2 ≤ (ν₀ y).im ∧ (ν₀ y).im ≤ 2 * m.im := by
    intro y
    obtain ⟨h1, h2⟩ := hy y
    change 1 / 2 ≤ (ν₀ y / (m.im : ℂ)).im at h1
    change (ν₀ y / (m.im : ℂ)).im ≤ 2 at h2
    rw [Complex.div_ofReal_im] at h1 h2
    rw [le_div_iff₀ hY0] at h1
    rw [div_le_iff₀ hY0] at h2
    constructor <;> linarith
  have hleg := (hlegs 𝔪 h𝔪l l hl E hE m hm hlow p.1 p.2 ν₀ Lb Hb Ub hs0 hmarg.1 hνim hLb hHb hUb
    hcol).2.2
  have hA : ∀ x : Site l, OpNormLe (of fun a b => (z.im : ℂ) * G a b * (colProfile l z x b : ℂ))
      (Cl * Real.sqrt (T * Ub)) := by
    intro x
    have h1 := (lbm_mu_iff hη0 (by positivity) _ _ _).1 (hleg x).1
    have h2 := lbm_transpose (by positivity) h1
    convert h2 using 1
    ext a b
    simp only [of_apply, transpose_apply, Pi.one_apply, Complex.ofReal_one, mul_one]
    change (z.im : ℂ) * G a b * (colProfile l z x b : ℂ) =
      (z.im : ℂ) * (colProfile l z x b : ℂ) * G b a
    rw [hGs a b]
    ring
  -- the columns of `G` weighted by `p_o²`, from the `H` test and (12.7)
  have hcolw : ∀ o i : Site l, z.im * ∑ a, colProfile l z o a ^ 2 * ‖G a i‖ ^ 2 ≤
      (2 * CF + 2) * (1 + Hb ^ 2 + colProfile l z o i ^ 2) := by
    intro o i
    obtain ⟨-, -, hF, -, -⟩ := hconv 𝔪 h𝔪f l hl E hE m hm o
    have hFi := hF i
    have hH := lbm_muNorm_sq hη0.le (hcol.2.1 o i)
    have eF : ‖muApply l z.im (kernelSq l z) (fun x => ((colProfile l z o x ^ 2 : ℝ) : ℂ)) i‖ =
        z.im * ∑ a, colProfile l z o a ^ 2 * ‖freeKernel l z a i‖ ^ 2 := by
      have e : muApply l z.im (kernelSq l z) (fun x => ((colProfile l z o x ^ 2 : ℝ) : ℂ)) i =
          ((z.im * ∑ a, colProfile l z o a ^ 2 * ‖freeKernel l z a i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [muApply, kernelSq, of_apply]
        push_cast
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [lbm_free_symm z hη0.ne' i a]
        ring
      rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [eF] at hFi
    have hsplit : ∀ a, colProfile l z o a ^ 2 * ‖G a i‖ ^ 2 ≤
        2 * ‖(colProfile l z o a : ℂ) * wCol l z G i a‖ ^ 2 +
          2 * (colProfile l z o a ^ 2 * ‖freeKernel l z a i‖ ^ 2) := by
      intro a
      have hw : G a i = wCol l z G i a + freeKernel l z a i := by
        simp only [wCol]
        ring
      have h1 : ‖G a i‖ ≤ ‖wCol l z G i a‖ + ‖freeKernel l z a i‖ := by
        rw [hw]
        exact norm_add_le _ _
      have h2 : ‖G a i‖ ^ 2 ≤ 2 * ‖wCol l z G i a‖ ^ 2 + 2 * ‖freeKernel l z a i‖ ^ 2 := by
        nlinarith [norm_nonneg (G a i), norm_nonneg (wCol l z G i a),
          norm_nonneg (freeKernel l z a i), sq_nonneg (‖wCol l z G i a‖ - ‖freeKernel l z a i‖)]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      nlinarith [sq_nonneg (colProfile l z o a)]
    have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hsplit a
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hp0 : 0 ≤ colProfile l z o i ^ 2 := sq_nonneg _
    calc z.im * ∑ a, colProfile l z o a ^ 2 * ‖G a i‖ ^ 2
        ≤ z.im * (2 * (∑ a, ‖(colProfile l z o a : ℂ) * wCol l z G i a‖ ^ 2) +
          2 * ∑ a, colProfile l z o a ^ 2 * ‖freeKernel l z a i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum hη0.le
      _ = 2 * (z.im * ∑ a, ‖(colProfile l z o a : ℂ) * wCol l z G i a‖ ^ 2) +
          2 * (z.im * ∑ a, colProfile l z o a ^ 2 * ‖freeKernel l z a i‖ ^ 2) := by ring
      _ ≤ 2 * Hb ^ 2 + 2 * (CF * (1 + colProfile l z o i ^ 2)) := by gcongr
      _ ≤ _ := by nlinarith
  -- the first bracket at every pair of sites
  have hβ : remVar (1 / 𝔪) p.2 = Real.exp (-p.2) / m.im * z.im := by
    rw [hη, remVar]
    field_simp
  have heT : Real.exp (-p.2) * T = 1 := by
    rw [← Real.exp_add]
    simp
  have hfirst : ∀ (o x : Site l) (v : Site l → ℂ),
      remVar (1 / 𝔪) p.2 * ∑ y, ∑ a, ‖((of fun a b => (z.im : ℂ) * (colProfile l z o a : ℂ) *
          D1 a b y * (colProfile l z x b : ℂ)) *ᵥ v) a‖ ^ 2 ≤
        CS ^ 2 * (2 * CF + 2) * (Cl ^ 2 + 1) * ((1 + Hb ^ 2) * Ub + Ub ^ 2 / T) / m.im *
          ∑ a, ‖v a‖ ^ 2 := by
    intro o x v
    have hU := (lbm_mu_iff hη0 hU0 _ _ _).1 (hcol.2.2 o x)
    have key := lbm_bracket hη0 hCF0 G (physS d) (colProfile l z o) (colProfile l z x) hSs hSn
      (hcolw o) (hA x) hU v
    have e : (fun y => of fun a b => (z.im : ℂ) * (colProfile l z o a : ℂ) * D1 a b y *
        (colProfile l z x b : ℂ)) = fun y => of fun a b => (z.im : ℂ) * (colProfile l z o a : ℂ) *
        (-(G * diagonal (fun i => physS d i y) * G) a b) * (colProfile l z x b : ℂ) := by
      funext y
      ext a b
      simp only [of_apply, hD1e]
    have e' := congrFun e
    simp only [e']
    have hv0 : 0 ≤ ∑ a, ‖v a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    set X := ∑ y, ∑ a, ‖((of fun a b => (z.im : ℂ) * (colProfile l z o a : ℂ) *
        (-(G * diagonal (fun i => physS d i y) * G) a b) * (colProfile l z x b : ℂ)) *ᵥ v) a‖ ^ 2
    have hsq : (Cl * Real.sqrt (T * Ub)) ^ 2 = Cl ^ 2 * T * Ub := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hsq] at key
    have he0 : 0 < Real.exp (-p.2) / m.im := by positivity
    calc remVar (1 / 𝔪) p.2 * X = Real.exp (-p.2) / m.im * (z.im * X) := by rw [hβ]; ring
      _ ≤ Real.exp (-p.2) / m.im * (CS ^ 2 * (2 * CF + 2) *
          ((1 + Hb ^ 2) * (Cl ^ 2 * T * Ub) + Ub ^ 2) * ∑ a, ‖v a‖ ^ 2) :=
          mul_le_mul_of_nonneg_left key he0.le
      _ = CS ^ 2 * (2 * CF + 2) * ((1 + Hb ^ 2) * Cl ^ 2 * Ub * (Real.exp (-p.2) * T) +
          Ub ^ 2 * Real.exp (-p.2)) / m.im * ∑ a, ‖v a‖ ^ 2 := by ring
      _ = CS ^ 2 * (2 * CF + 2) * ((1 + Hb ^ 2) * Cl ^ 2 * Ub + Ub ^ 2 / T) / m.im *
          ∑ a, ‖v a‖ ^ 2 := by
          rw [heT, mul_one]
          congr 4
          rw [div_eq_mul_inv, ← Real.exp_neg]
      _ ≤ CS ^ 2 * (2 * CF + 2) * ((Cl ^ 2 + 1) * ((1 + Hb ^ 2) * Ub + Ub ^ 2 / T)) / m.im *
          ∑ a, ‖v a‖ ^ 2 := by
          have h1 : 0 ≤ (1 + Hb ^ 2) * Ub := by positivity
          have h2 : 0 ≤ Ub ^ 2 / T := by positivity
          have hin : (1 + Hb ^ 2) * Cl ^ 2 * Ub + Ub ^ 2 / T ≤
              (Cl ^ 2 + 1) * ((1 + Hb ^ 2) * Ub + Ub ^ 2 / T) := by nlinarith [sq_nonneg Cl]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hin (by positivity)) hY0.le) hv0
      _ = _ := by ring
  refine ⟨hfirst o x v, ?_⟩
  -- the second bracket is the first at the pair `(x, o)` and `v̄`
  have e : ∀ y a, ‖((B y)ᴴ *ᵥ v) a‖ = ‖((of fun a b => (z.im : ℂ) * (colProfile l z x a : ℂ) *
      D1 a b y * (colProfile l z o b : ℂ)) *ᵥ star v) a‖ := by
    intro y a
    have : ((B y)ᴴ *ᵥ v) a = star (((of fun a b => (z.im : ℂ) * (colProfile l z x a : ℂ) *
        D1 a b y * (colProfile l z o b : ℂ)) *ᵥ star v) a) := by
      simp only [B, mulVec, dotProduct, conjTranspose_apply, of_apply, Pi.star_apply, star_sum,
        star_mul', star_star]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hD1s b a y]
      simp only [D1, Complex.star_def, Complex.conj_ofReal]
      ring
    rw [this, norm_star]
  simp only [e]
  have h := hfirst x o (star v)
  simpa only [Pi.star_apply, norm_star] using h

/-- (13.39), third term: in the window and the low ratio, at a state where the node
conditions hold and `G̃` passes the tests (13.18) at levels `L_b, H_b, U_b ≥ 1`,
with `‖𝒵‖ ≤ z_b`, `z_b ≥ 0`, the drift `η[p_o]𝓛G̃[p_x]` of the matrix `p_o𝖠p_x` has norm at most
`C U_b z_b`. -/
theorem lowBarrierMatrixProc_drift (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ → ∃ C 𝔪₁ : ℝ, 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ CT * Real.log 𝔪 →
    comparisonNode_margin E 𝔪 cg m p ν₀ →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let Gf := lowBarrierGrid_fn E 𝔪 ρ ν₀
    let d := branchData 𝔪 E (1 / 𝔪) (fun _ => ν₀) p
    ∀ Lb Hb Ub zb : ℝ, 1 ≤ Lb → 1 ≤ Hb → 1 ≤ Ub → 0 ≤ zb → ColTests l z d.G Lb Hb Ub →
    OpNormLe (physZ d m.im) zb →
    ∀ o x : Site l,
      OpNormLe (of fun a b => (z.im : ℂ) * (colProfile l z o a : ℂ) * genM (1 / 𝔪) Gf p a b *
        (colProfile l z x b : ℂ)) (C * Ub * zb) := by
  intro haE hcg hCL hCT haρ
  obtain ⟨C₁, A₁, 𝔪n, -, -, h𝔪n2, hnode⟩ :=
    typicalMixtureSteps_node aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪b, -, hbr⟩ := comparisonNode_branch aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Cl, 𝔪l, hCl, hlegs⟩ := cl_legs aE haE
  refine ⟨Cl ^ 2, max 𝔪n (max 𝔪b 𝔪l), by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap z hlow p ν₀ hs0 hsT hmarg ρ Gf d Lb Hb Ub zb hLb hHb hUb
    hzb hcol hZ o x
  have h𝔪n : 𝔪n ≤ 𝔪 := le_trans (le_max_left _ _) h𝔪
  have h𝔪b : 𝔪b ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪
  have h𝔪l : 𝔪l ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h𝔪
  obtain ⟨hY, -, -, -, -, -, -, -, hgen, -, hsym, -⟩ :=
    hnode 𝔪 h𝔪n l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  obtain ⟨-, -, -, hy, -⟩ := hbr 𝔪 h𝔪b l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < m.im := by linarith
  have hη : z.im = 1 / 𝔪 * m.im := by simp [z]
  have hη0 : 0 < z.im := by rw [hη]; positivity
  set T := Real.exp p.2 with hT
  have hT0 : 0 < T := Real.exp_pos _
  have hνim : ∀ y, m.im / 2 ≤ (ν₀ y).im ∧ (ν₀ y).im ≤ 2 * m.im := by
    intro y
    obtain ⟨h1, h2⟩ := hy y
    change 1 / 2 ≤ (ν₀ y / (m.im : ℂ)).im at h1
    change (ν₀ y / (m.im : ℂ)).im ≤ 2 at h2
    rw [Complex.div_ofReal_im] at h1 h2
    rw [le_div_iff₀ hY0] at h1
    rw [div_le_iff₀ hY0] at h2
    constructor <;> linarith
  have hleg := (hlegs 𝔪 h𝔪l l hl E hE m hm hlow p.1 p.2 ν₀ Lb Hb Ub hs0 hmarg.1 hνim hLb hHb hUb
    hcol).2.2
  set A₁ : Matrix (Site l) (Site l) ℂ := of fun a b => (z.im : ℂ) * (colProfile l z o a : ℂ) *
    d.G a b * (((1 : Site l → ℝ) b : ℝ) : ℂ) with hA₁
  set A₂ : Matrix (Site l) (Site l) ℂ := of fun a b => (z.im : ℂ) * (colProfile l z x a : ℂ) *
    d.G a b * (((1 : Site l → ℝ) b : ℝ) : ℂ) with hA₂
  have hc0 : 0 ≤ Cl * Real.sqrt (T * Ub) := by positivity
  have h1 : OpNormLe A₁ (Cl * Real.sqrt (T * Ub)) := (lbm_mu_iff hη0 hc0 _ _ _).1 (hleg o).1
  have h2 : OpNormLe A₂ᵀ (Cl * Real.sqrt (T * Ub)) :=
    lbm_transpose hc0 ((lbm_mu_iff hη0 hc0 _ _ _).1 (hleg x).1)
  have hprod := lbm_smul (Real.exp_pos (-p.2)).le (lbm_mul (lbm_mul h1 hZ) h2)
  have e : (of fun a b => (z.im : ℂ) * (colProfile l z o a : ℂ) * genM (1 / 𝔪) Gf p a b *
      (colProfile l z x b : ℂ)) = ((Real.exp (-p.2) : ℝ) : ℂ) • (A₁ * physZ d m.im * A₂ᵀ) := by
    ext a b
    have hg : gen (1 / 𝔪) (fun q => Gf q a b) p =
        (((Real.exp (-p.2) * (1 / 𝔪 * m.im) : ℝ) : ℂ) • (d.G * physZ d m.im * d.G)) a b :=
      hgen a b
    simp only [genM, of_apply]
    change (z.im : ℂ) * (colProfile l z o a : ℂ) * gen (1 / 𝔪) (fun q => Gf q a b) p *
      (colProfile l z x b : ℂ) = _
    rw [hg]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, hA₁, hA₂, of_apply,
      transpose_apply, Pi.one_apply, Complex.ofReal_one, mul_one, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hsym j b, hη]
    push_cast
    ring
  rw [e]
  have eb : Real.exp (-p.2) * (Cl * Real.sqrt (T * Ub) * zb * (Cl * Real.sqrt (T * Ub))) =
      Cl ^ 2 * Ub * zb := by
    have hs : Real.sqrt (T * Ub) * Real.sqrt (T * Ub) = T * Ub :=
      Real.mul_self_sqrt (by positivity)
    have heT : Real.exp (-p.2) * T = 1 := by
      rw [hT, ← Real.exp_add]
      simp
    calc _ = Cl ^ 2 * zb * (Real.sqrt (T * Ub) * Real.sqrt (T * Ub)) * Real.exp (-p.2) := by
          ring
      _ = Cl ^ 2 * zb * Ub * (Real.exp (-p.2) * T) := by rw [hs]; ring
      _ = _ := by rw [heT]; ring
  rwa [eb] at hprod

/-! ### The matrix tail with increasing weights -/

section Tail

open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- Abel summation with increasing weights in a normed space: for `‖N_i‖ ≤ C` at `i ≤ n` and
`k₀ ≤ k ≤ n`, `‖∑_{k₀≤j<k} b_j(N_{j+1} − N_j)‖ ≤ 4b_kC`. -/
private theorem lbm_abel {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] (b : ℕ → ℝ)
    (hb : ∀ j, 0 ≤ b j) (hbm : Monotone b) (N : ℕ → M) {C : ℝ} {k₀ k : ℕ} (hkk : k₀ ≤ k)
    (hkn : k ≤ n) (hN : ∀ i ≤ n, ‖N i‖ ≤ C) :
    ‖∑ j ∈ Finset.Ico k₀ k, b j • (N (j + 1) - N j)‖ ≤ 4 * b k * C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hN 0 (Nat.zero_le _))
  rcases Nat.eq_or_lt_of_le hkk with h | h
  · subst h
    simp only [Finset.Ico_self, Finset.sum_empty, norm_zero]
    have := hb k₀
    positivity
  have hm : 0 < k - k₀ := by omega
  have key := grid_duhamel.2 M (fun i => b (k₀ + i)) (fun i => N (k₀ + i) - N k₀) (k - k₀)
    (2 * C) hm (by simp) (fun i => hb _) (fun i i' hii' => hbm (by omega)) (fun i hi => by
      calc ‖N (k₀ + i) - N k₀‖ ≤ ‖N (k₀ + i)‖ + ‖N k₀‖ := norm_sub_le _ _
        _ ≤ C + C := add_le_add (hN _ (by omega)) (hN _ (by omega))
        _ = 2 * C := by ring)
  have e : ∑ j ∈ Finset.Ico k₀ k, b j • (N (j + 1) - N j) =
      ∑ i ∈ Finset.range (k - k₀), b (k₀ + i) •
        ((N (k₀ + (i + 1)) - N k₀) - (N (k₀ + i) - N k₀)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [sub_sub_sub_cancel_right]
    rfl
  rw [e]
  refine key.trans ?_
  have hb' : b (k₀ + (k - k₀ - 1)) ≤ b k := hbm (by omega)
  nlinarith

/-- The second-order term of a step for a family of real matrices `H_{(a,b,t)}`: the complex
matrix with entries `(gᵀH_{(a,b,1)}g − tr H_{(a,b,1)}) + i(gᵀH_{(a,b,0)}g − tr H_{(a,b,0)})`. -/
def lowBarrierMatrixProc_qm (Hq : Site l × Site l × Bool → Matrix (Site l) (Site l) ℝ)
    (w : Site l → ℝ) :
    Matrix (Site l) (Site l) ℂ :=
  of fun a b => (((w ⬝ᵥ (Hq (a, b, true) *ᵥ w) - (Hq (a, b, true)).trace : ℝ)) : ℂ) +
    Complex.I * (((w ⬝ᵥ (Hq (a, b, false) *ᵥ w) - (Hq (a, b, false)).trace : ℝ)) : ℂ)

/-- The normalized maximal step of §13.8 for a matrix process: for predictable coefficients
`B_{j,y}` with both brackets at most `σ²`, predictable real matrices `H_{j,c}` with entries at
most `h`, weights `0 < b_0 ≤ b_1 ≤ ⋯` and a box `x`, outside probability
`2|Λ|e^{−r²/(2σ²)} + 2|Λ|²·12|Λ|⁴h²(∑_jv_j²)/r′²` no matrix sequence `F` with
`‖F_{j+1} − F_j − b_j(√v_j∑_yg_j(y)B_{j,y} + (v_j/2)Q_j)‖ ≤ e_j` on `k₀ ≤ j < k ≤ n`, with the
draws in the box, has `‖F_k‖ > ‖F_{k₀}‖ + b_k(4r + 4|Λ|²r′ + ∑_{k₀≤j<k}e_j/b_j)` (operator norms;
the dilation tail, the chaos union bound and Abel summation with weights `b_j`). -/
private theorem lbm_tail (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ)
    (B : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
    (hBm : ∀ j y, Measurable[gridPast j] (B j y))
    (Hq : Site l × Site l × Bool → ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (hHm : ∀ c j, Measurable[gridPast j] (Hq c j)) {σ h r r' x : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r)
    (hr' : 0 < r')
    (hcap1 : ∀ ω (w : Site l → ℂ), ∑ j ∈ Finset.range n, g.stepVarN γ j *
      ∑ y, ∑ p, ‖(B j y ω *ᵥ w) p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖w p‖ ^ 2)
    (hcap2 : ∀ ω (w : Site l → ℂ), ∑ j ∈ Finset.range n, g.stepVarN γ j *
      ∑ y, ∑ p, ‖((B j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖w p‖ ^ 2)
    (hH : ∀ c j ω a b, |Hq c j ω a b| ≤ h) (b : ℕ → ℝ) (hb : ∀ j, 0 < b j) (hbm : Monotone b) :
    (gridMeasure P).real {ω | ∃ (k₀ k : ℕ) (F : ℕ → Matrix (Site l) (Site l) ℂ) (e : ℕ → ℝ),
        k₀ ≤ k ∧ k ≤ n ∧
        (∀ j, k₀ ≤ j → j < k → 0 ≤ e j ∧
          boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) = Real.sqrt (g.stepVarN γ j) ∧
          ‖F (j + 1) - F j - b j • (((Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
              (∑ y, ((drawAt ω j y : ℝ) : ℂ) • B j y ω) +
            ((g.stepVarN γ j / 2 : ℝ) : ℂ) •
              lowBarrierMatrixProc_qm (fun c => Hq c j ω) (drawAt ω j))‖ ≤ e j) ∧
        ‖F k₀‖ + b k * (4 * r + 4 * (Fintype.card (Site l) : ℝ) ^ 2 * r' +
          ∑ j ∈ Finset.Ico k₀ k, e j / b j) < ‖F k‖} ≤
      2 * Fintype.card (Site l) * Real.exp (-r ^ 2 / (2 * σ ^ 2)) +
        Fintype.card (Site l × Site l × Bool) * (12 * (Fintype.card (Site l) : ℝ) ^ 4 * h ^ 2 *
          (∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2) / r' ^ 2) := by
  classical
  set V : ℝ := (Fintype.card (Site l) : ℝ) with hV
  have hdil := grid_dilation (Site l) n Ωs P g γ x σ r (Site l) B hγ hσ hr hBm hcap1 hcap2
  have hch := typicalImproveSteps_chaos (γ := γ) P g hr' Hq hHm hH
  set Mp : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ := fun k ω =>
    ∑ j ∈ Finset.range k, ((boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
      ∑ y, ((drawAt ω j y : ℝ) : ℂ) • B j y ω with hMp
  set Qc : Site l × Site l × Bool → ℕ → GridSpace (Site l) n Ωs → ℝ := fun c k ω =>
    ∑ j ∈ Finset.range k, g.stepVarN γ j *
      (drawAt ω j ⬝ᵥ (Hq c j ω *ᵥ drawAt ω j) - Matrix.trace (Hq c j ω)) with hQc
  set Qm : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ := fun k ω =>
    (1 / 2 : ℝ) • of fun a b => ((Qc (a, b, true) k ω : ℝ) : ℂ) +
      Complex.I * ((Qc (a, b, false) k ω : ℝ) : ℂ) with hQm
  have hsub : {ω | ∃ (k₀ k : ℕ) (F : ℕ → Matrix (Site l) (Site l) ℂ) (e : ℕ → ℝ),
        k₀ ≤ k ∧ k ≤ n ∧
        (∀ j, k₀ ≤ j → j < k → 0 ≤ e j ∧
          boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) = Real.sqrt (g.stepVarN γ j) ∧
          ‖F (j + 1) - F j - b j • (((Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
              (∑ y, ((drawAt ω j y : ℝ) : ℂ) • B j y ω) +
            ((g.stepVarN γ j / 2 : ℝ) : ℂ) •
              lowBarrierMatrixProc_qm (fun c => Hq c j ω) (drawAt ω j))‖ ≤ e j) ∧
        ‖F k₀‖ + b k * (4 * r + 4 * V ^ 2 * r' +
          ∑ j ∈ Finset.Ico k₀ k, e j / b j) < ‖F k‖} ⊆
      {ω | ∃ k ≤ n, ∃ w : Site l → ℂ, ∑ p, ‖w p‖ ^ 2 = 1 ∧
        r ≤ Real.sqrt (∑ p, ‖((∑ j ∈ Finset.range k,
          ((boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
            ∑ y, ((drawAt ω j y : ℝ) : ℂ) • B j y ω) *ᵥ w) p‖ ^ 2)} ∪
      {ω | ∃ c, ∃ k ≤ n, r' ≤ |∑ j ∈ Finset.range k, g.stepVarN γ j *
        (drawAt ω j ⬝ᵥ (Hq c j ω *ᵥ drawAt ω j) - Matrix.trace (Hq c j ω))|} := by
    intro ω hω
    obtain ⟨k₀, k, F, e, hkk, hkn, hstep, hlt⟩ := hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hcon
    obtain ⟨hA, hB⟩ := hcon
    have hb0 : ∀ j, 0 ≤ b j := fun j => (hb j).le
    -- the Gaussian primitive stays below `r`
    have hMpb : ∀ i ≤ n, ‖Mp i ω‖ ≤ r := by
      intro i hi
      refine lbm_norm_le hr (lbm_of_unit fun w hw => ?_)
      have h1 := hA i hi w hw
      have h0 : 0 ≤ ∑ p, ‖(Mp i ω *ᵥ w) p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h2 := Real.sq_sqrt h0
      have h3 := Real.sqrt_nonneg (∑ p, ‖(Mp i ω *ᵥ w) p‖ ^ 2)
      change Real.sqrt (∑ p, ‖(Mp i ω *ᵥ w) p‖ ^ 2) < r at h1
      nlinarith
    -- the chaos stays below `V²r'`
    have hQmb : ∀ i ≤ n, ‖Qm i ω‖ ≤ V ^ 2 * r' := by
      intro i hi
      have hent : ∀ a b, ‖(of fun a b => ((Qc (a, b, true) i ω : ℝ) : ℂ) +
          Complex.I * ((Qc (a, b, false) i ω : ℝ) : ℂ)) a b‖ ≤ 2 * r' := by
        intro a b
        rw [of_apply]
        calc _ ≤ ‖((Qc (a, b, true) i ω : ℝ) : ℂ)‖ +
              ‖Complex.I * ((Qc (a, b, false) i ω : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = |Qc (a, b, true) i ω| + |Qc (a, b, false) i ω| := by
              rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ r' + r' := add_le_add (hB _ i hi).le (hB _ i hi).le
          _ = 2 * r' := by ring
      have hF := lbm_norm_le (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        norm_nonneg _) (lbm_entries (of fun a b => ((Qc (a, b, true) i ω : ℝ) : ℂ) +
          Complex.I * ((Qc (a, b, false) i ω : ℝ) : ℂ)))
      have hS : ∑ a, ∑ b, ‖(of fun a b => ((Qc (a, b, true) i ω : ℝ) : ℂ) +
          Complex.I * ((Qc (a, b, false) i ω : ℝ) : ℂ)) a b‖ ≤ V ^ 2 * (2 * r') := by
        calc _ ≤ ∑ _a : Site l, ∑ _b : Site l, 2 * r' :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hent a b
          _ = V ^ 2 * (2 * r') := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hV]
              ring
      rw [hQm, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      nlinarith
    -- the increments
    have hdM : ∀ j, k₀ ≤ j → j < k → Mp (j + 1) ω - Mp j ω =
        ((Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) • ∑ y, ((drawAt ω j y : ℝ) : ℂ) • B j y ω := by
      intro j hj1 hj2
      simp only [hMp, Finset.sum_range_succ, add_sub_cancel_left]
      rw [(hstep j hj1 hj2).2.1]
    have hdQ : ∀ j, Qm (j + 1) ω - Qm j ω =
        ((g.stepVarN γ j / 2 : ℝ) : ℂ) •
          lowBarrierMatrixProc_qm (fun c => Hq c j ω) (drawAt ω j) := by
      intro j
      ext a b
      simp only [hQm, hQc, lowBarrierMatrixProc_qm, Matrix.sub_apply, Matrix.smul_apply, of_apply,
        Finset.sum_range_succ, smul_eq_mul, Complex.real_smul]
      push_cast
      ring
    have hF : F k - F k₀ = ∑ j ∈ Finset.Ico k₀ k, (b j • (Mp (j + 1) ω - Mp j ω) +
        b j • (Qm (j + 1) ω - Qm j ω) + (F (j + 1) - F j - b j •
          (((Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) • (∑ y, ((drawAt ω j y : ℝ) : ℂ) • B j y ω) +
            ((g.stepVarN γ j / 2 : ℝ) : ℂ) •
              lowBarrierMatrixProc_qm (fun c => Hq c j ω) (drawAt ω j)))) := by
      rw [← Finset.sum_Ico_sub F hkk]
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
      rw [hdM j hj1 hj2, hdQ j, smul_add]
      abel
    have h1 := lbm_abel b hb0 hbm (fun i => Mp i ω) hkk hkn hMpb
    have h2 := lbm_abel b hb0 hbm (fun i => Qm i ω) hkk hkn hQmb
    have h3 : ‖∑ j ∈ Finset.Ico k₀ k, (F (j + 1) - F j - b j •
          (((Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) • (∑ y, ((drawAt ω j y : ℝ) : ℂ) • B j y ω) +
            ((g.stepVarN γ j / 2 : ℝ) : ℂ) •
              lowBarrierMatrixProc_qm (fun c => Hq c j ω) (drawAt ω j)))‖ ≤
        b k * ∑ j ∈ Finset.Ico k₀ k, e j / b j := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
      obtain ⟨he0, -, he⟩ := hstep j hj1 hj2
      refine he.trans ?_
      have hbj : b j ≤ b k := hbm hj2.le
      rw [mul_div_assoc', le_div_iff₀ (hb j)]
      nlinarith
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hF
    have hFk : ‖F k‖ ≤ ‖F k₀‖ + (4 * b k * r + 4 * b k * (V ^ 2 * r') +
        b k * ∑ j ∈ Finset.Ico k₀ k, e j / b j) := by
      have e1 : F k = F k₀ + (F k - F k₀) := by abel
      rw [e1, hF]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
    have : ‖F k₀‖ + b k * (4 * r + 4 * V ^ 2 * r' + ∑ j ∈ Finset.Ico k₀ k, e j / b j) =
        ‖F k₀‖ + (4 * b k * r + 4 * b k * (V ^ 2 * r') +
          b k * ∑ j ∈ Finset.Ico k₀ k, e j / b j) := by ring
    linarith
  have hP : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
    unfold gridMeasure; infer_instance
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add hdil hch

end Tail

/-! ### Arithmetic of the barriers and of the node times -/

/-- `T₀^a(e^s/T₀)^b = exp(a log T₀ + b(s − log T₀))` for `T₀ > 0`. -/
private theorem lbm_bar_exp {T₀ : ℝ} (hT₀ : 0 < T₀) (a b s : ℝ) :
    T₀ ^ a * (Real.exp s / T₀) ^ b = Real.exp (a * Real.log T₀ + b * (s - Real.log T₀)) := by
  rw [Real.rpow_def_of_pos hT₀, Real.rpow_def_of_pos (div_pos (Real.exp_pos s) hT₀),
    Real.log_div (Real.exp_pos s).ne' hT₀.ne', Real.log_exp, ← Real.exp_add]
  congr 1
  ring

/-- `∑_{j∈S}(s_{j+1} − s_j)e^{−a(s_j−c)} ≤ e^a/a` for increasing `s` with steps at most `1`,
`a > 0`, over a set `S ⊆ [0, n)` of indices with `s_j > c`. -/
private theorem lbm_tele (s : ℕ → ℝ) (hs : Monotone s) (h1 : ∀ j, s (j + 1) - s j ≤ 1)
    {a c : ℝ} (ha : 0 < a) (n : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range n)
    (hSc : ∀ j ∈ S, c < s j) :
    ∑ j ∈ S, (s (j + 1) - s j) * Real.exp (-(a * (s j - c))) ≤ Real.exp a / a := by
  set f : ℕ → ℝ := fun j => Real.exp (-(a * (max (s j) c - c))) with hf
  have hmono : ∀ j, f (j + 1) ≤ f j := by
    intro j
    simp only [hf]
    refine Real.exp_le_exp.2 ?_
    have : max (s j) c ≤ max (s (j + 1)) c := max_le_max (hs (Nat.le_succ j)) le_rfl
    nlinarith
  have hea : 0 < Real.exp a / a := div_pos (Real.exp_pos a) ha
  have hterm : ∀ j ∈ S, (s (j + 1) - s j) * Real.exp (-(a * (s j - c))) ≤
      Real.exp a / a * (f j - f (j + 1)) := by
    intro j hj
    have hc := hSc j hj
    have hc' : c < s (j + 1) := lt_of_lt_of_le hc (hs (Nat.le_succ j))
    have hΔ0 : 0 ≤ s (j + 1) - s j := sub_nonneg.2 (hs (Nat.le_succ j))
    have hΔ1 : s (j + 1) - s j ≤ 1 := h1 j
    have ef : f j = Real.exp (-(a * (s j - c))) := by simp only [hf, max_eq_left hc.le]
    have ef' : f (j + 1) = Real.exp (-(a * (s j - c))) * Real.exp (-(a * (s (j + 1) - s j))) := by
      simp only [hf, max_eq_left hc'.le, ← Real.exp_add]
      congr 1
      ring
    rw [ef, ef']
    set Δ := s (j + 1) - s j
    set X := Real.exp (-(a * (s j - c)))
    have hX : 0 < X := Real.exp_pos _
    have k1 : a * Δ + 1 ≤ Real.exp (a * Δ) := Real.add_one_le_exp _
    have k2 : Real.exp (-(a * Δ)) * Real.exp (a * Δ) = 1 := by rw [← Real.exp_add]; simp
    have k3 : Real.exp (-a) ≤ Real.exp (-(a * Δ)) := Real.exp_le_exp.2 (by nlinarith)
    have k4 : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
    have hE0 := Real.exp_pos (-(a * Δ))
    have k5 : a * Δ * Real.exp (-(a * Δ)) ≤ 1 - Real.exp (-(a * Δ)) := by nlinarith
    have haΔ : 0 ≤ a * Δ := mul_nonneg ha.le hΔ0
    have k6 : a * Δ * Real.exp (-a) ≤ 1 - Real.exp (-(a * Δ)) :=
      le_trans (mul_le_mul_of_nonneg_left k3 haΔ) k5
    have k7 := mul_le_mul_of_nonneg_left k6 (by positivity : 0 ≤ Real.exp a * X)
    have e1 : Real.exp a * X * (a * Δ * Real.exp (-a)) = a * (Δ * X) := by
      calc _ = a * (Δ * X) * (Real.exp a * Real.exp (-a)) := by ring
        _ = _ := by rw [k4, mul_one]
    rw [e1] at k7
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    nlinarith
  have hnn : ∀ j ∈ Finset.range n, 0 ≤ Real.exp a / a * (f j - f (j + 1)) :=
    fun j _ => mul_nonneg hea.le (sub_nonneg.2 (hmono j))
  have hf0 : f 0 ≤ 1 := by
    simp only [hf]
    rw [Real.exp_le_one_iff]
    have : 0 ≤ max (s 0) c - c := by have := le_max_right (s 0) c; linarith
    nlinarith
  have hfn : 0 ≤ f n := (Real.exp_pos _).le
  calc _ ≤ ∑ j ∈ S, Real.exp a / a * (f j - f (j + 1)) := Finset.sum_le_sum hterm
    _ ≤ ∑ j ∈ Finset.range n, Real.exp a / a * (f j - f (j + 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS fun j hj _ => hnn j hj
    _ = Real.exp a / a * (f 0 - f n) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ Real.exp a / a * 1 := mul_le_mul_of_nonneg_left (by linarith) hea.le
    _ = _ := mul_one _

/-- `Y^{−1/2}(1 + log Y)⁶ ≤ ε` for large `Y`. -/
private theorem lbm_smallY {ε : ℝ} (hε : 0 < ε) : ∃ Y₁ : ℝ, 1 ≤ Y₁ ∧ ∀ Y : ℝ, Y₁ ≤ Y →
    Y ^ (-(1 / 2 : ℝ)) * (1 + Real.log Y) ^ 6 ≤ ε := by
  refine ⟨max 1 ((15 ^ 6 / ε) ^ (14 : ℕ)), le_max_left _ _, fun Y hY => ?_⟩
  have hY1 : 1 ≤ Y := (le_max_left _ _).trans hY
  have hY0 : 0 < Y := by linarith
  set q := Y ^ (1 / 14 : ℝ) with hq
  have hq1 : 1 ≤ q := Real.one_le_rpow hY1 (by norm_num)
  have hlog : Real.log Y ≤ 14 * q := by
    have h := Real.log_le_rpow_div hY0.le (by norm_num : (0 : ℝ) < 1 / 14)
    have e : Y ^ (1 / 14 : ℝ) / (1 / 14) = 14 * q := by rw [hq]; ring
    linarith
  have hlog0 : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have h1 : (1 + Real.log Y) ^ 6 ≤ (15 * q) ^ 6 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 6
  have hq7 : q ^ 7 = Y ^ (1 / 2 : ℝ) := by
    rw [hq, ← Real.rpow_mul_natCast hY0.le]
    norm_num
  have hq14 : q ^ 14 = Y := by
    rw [hq, ← Real.rpow_mul_natCast hY0.le]
    norm_num
  have hneg : Y ^ (-(1 / 2 : ℝ)) = (q ^ 7)⁻¹ := by rw [Real.rpow_neg hY0.le, hq7]
  have hqε : 15 ^ 6 / ε ≤ q := by
    by_contra hc
    push Not at hc
    have h2 : q ^ 14 < (15 ^ 6 / ε) ^ 14 := pow_lt_pow_left₀ hc (by linarith) (by norm_num)
    rw [hq14] at h2
    have := le_max_right 1 ((15 ^ 6 / ε) ^ (14 : ℕ))
    linarith
  have hq0 : 0 < q := by linarith
  rw [hneg]
  calc (q ^ 7)⁻¹ * (1 + Real.log Y) ^ 6 ≤ (q ^ 7)⁻¹ * (15 * q) ^ 6 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 15 ^ 6 / q := by field_simp
    _ ≤ ε := by
        rw [div_le_iff₀ hq0]
        rw [div_le_iff₀ hε] at hqε
        linarith

/-- `k_{T₀} ≤ n`. -/
private theorem lbm_nodeT0_le {n : ℕ} (g : GridNodes n) (T₀ : ℝ) : nodeT0 g T₀ ≤ n := by
  unfold nodeT0
  refine Finset.sup_le fun k hk => ?_
  have := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
  simp only [id]
  omega

/-- A node `k ≤ n` after `k_{T₀}` has `s_k > log T₀`. -/
private theorem lbm_nodeT0_gt {n : ℕ} (g : GridNodes n) (T₀ : ℝ) {k : ℕ} (hkn : k ≤ n)
    (hk : nodeT0 g T₀ < k) : Real.log T₀ < gridTime g k := by
  by_contra hc
  push Not at hc
  have hmem : k ∈ (Finset.range (n + 1)).filter fun k => gridTime g k ≤ Real.log T₀ :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hc⟩
  have hle : k ≤ nodeT0 g T₀ := Finset.le_sup (f := id) hmem
  omega

/-- A node with `s_k > log T₀` comes after `k_{T₀}`, for `T₀ ≥ 1`. -/
private theorem lbm_nodeT0_lt {n : ℕ} (g : GridNodes n) {T₀ : ℝ} (hT₀ : 1 ≤ T₀) {k : ℕ}
    (hk : Real.log T₀ < gridTime g k) : nodeT0 g T₀ < k := by
  by_contra h
  push Not at h
  exact absurd (typicalImproveSteps_nodeT0 g hT₀ h) (not_le.2 hk)

/-- Each barrier (13.34) is at least `1` for `T₀, T ≥ 1`. -/
private theorem lbm_bar_one {T₀ T : ℝ} (hT₀ : 1 ≤ T₀) (hT : 1 ≤ T) :
    1 ≤ barL T₀ T ∧ 1 ≤ barH T₀ T ∧ 1 ≤ barU T₀ T := by
  have h0 : 0 < T₀ := by linarith
  have key : ∀ a c : ℝ, 0 ≤ c → c ≤ a → 1 ≤ T₀ ^ a * (T / T₀) ^ c := by
    intro a c hc hca
    have h1 : T₀ ^ a * (T / T₀) ^ c = T₀ ^ (a - c) * T ^ c := by
      rw [Real.div_rpow (by linarith) h0.le, Real.rpow_sub h0]
      field_simp
    rw [h1]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hT₀ (by linarith))
      (Real.one_le_rpow hT hc)
  exact ⟨key _ _ (by norm_num) (by norm_num), key _ _ (by norm_num) (by norm_num),
    key _ _ (by norm_num) (by norm_num)⟩

/-- The column levels of §13.8 are at least `1` for `L₁, T₀ ≥ 1` and `s ≥ 0`. -/
private theorem lbm_lowBar_one {L₁ T₀ s : ℝ} (hL₁ : 1 ≤ L₁) (hT₀ : 1 ≤ T₀) (hs : 0 ≤ s) :
    1 ≤ lowBar L₁ T₀ barL s ∧ 1 ≤ lowBar L₁ T₀ barH s ∧ 1 ≤ lowBar L₁ T₀ barU s := by
  obtain ⟨h1, h2, h3⟩ := lbm_bar_one hT₀ (Real.one_le_exp hs)
  by_cases h : s ≤ Real.log T₀
  · simp only [lowBar, h, ↓reduceIte]
    exact ⟨hL₁, hL₁, hL₁⟩
  · simp only [lowBar, h, ↓reduceIte]
    exact ⟨h1, h2, h3⟩

/-- `|p_o(j)| ≤ 2/η` for `0 < η = Im z ≤ 1`. -/
private theorem lbm_profile_le {z : ℂ} (hz : 0 < z.im) (hz1 : z.im ≤ 1) (o j : Site l) :
    |colProfile l z o j| ≤ 2 / z.im := by
  have hw : 1 ≤ crossWeight l j o := by
    unfold crossWeight
    have h1 : (0 : ℝ) ≤ (cyclicDist (j.1 + j.2) (o.1 + o.2) : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (cyclicDist (j.1 - j.2) (o.1 - o.2) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have ht0 : 0 < z.im * crossWeight l j o := by positivity
  have hzt : z.im ≤ z.im * crossWeight l j o := by nlinarith
  have hR : 0 < kernelRatio z := by unfold kernelRatio; positivity
  obtain ⟨hlo, hhi⟩ := convProfile_bounds (kernelRatio z) hR _ ht0 (1 / 2)
    ⟨by norm_num, by norm_num⟩
  have hp : colProfile l z o j = convProfile (kernelRatio z) (z.im * crossWeight l j o) := rfl
  have hpos : 0 ≤ convProfile (kernelRatio z) (z.im * crossWeight l j o) :=
    le_trans (le_min (Real.rpow_nonneg ht0.le _) (inv_nonneg.2 ht0.le)) hlo
  rw [hp, abs_of_nonneg hpos]
  calc _ ≤ (z.im * crossWeight l j o) ^ (-(1 / 2 : ℝ)) := hhi
    _ ≤ z.im ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hz hzt (by norm_num)
    _ ≤ z.im ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_ge hz hz1 (by norm_num)
    _ = 1 / z.im := by rw [Real.rpow_neg_one, one_div]
    _ ≤ 2 / z.im := div_le_div_of_nonneg_right (by norm_num) hz.le

/-- The entry `N ↦ N_ab` is `C³` with derivatives of order `≤ 3` at most `R + 1` on the ball of
radius `R`. -/
private theorem lbm_proj_caps (a b : Site l) {R : ℝ} (M : Site l → Site l → ℂ) (hM : ‖M‖ ≤ R) :
    ∀ i ≤ (3 : ℕ), ‖iteratedFDeriv ℝ i (fun N : Site l → Site l → ℂ => N a b) M‖ ≤ R + 1 := by
  set L : (Site l → Site l → ℂ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site l => ℂ) b).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site l => Site l → ℂ) a) with hLdef
  have hL : (fun N : Site l → Site l → ℂ => N a b) = ⇑L := rfl
  have hab : ∀ N : Site l → Site l → ℂ, ‖N a b‖ ≤ ‖N‖ :=
    fun N => (norm_le_pi_norm (N a) b).trans (norm_le_pi_norm N a)
  have hLn : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun N => by
    rw [one_mul]
    exact hab N
  have hR : 0 ≤ R := (norm_nonneg _).trans hM
  intro i hi
  rcases i with _ | i
  · rw [norm_iteratedFDeriv_zero]
    linarith [hab M]
  · rw [← norm_iteratedFDeriv_fderiv, hL]
    have hd : fderiv ℝ (⇑L) = fun _ => L := funext fun _ => L.fderiv
    rw [hd]
    rcases i with _ | i
    · rw [norm_iteratedFDeriv_zero]
      linarith
    · rw [iteratedFDeriv_const_of_ne (by omega)]
      simp only [Pi.zero_apply, norm_zero]
      linarith

/-- The second-order term of a complex matrix `X` at a real vector `w` in real and imaginary
parts: `c((wᵀX′w − tr X′) + i(wᵀX″w − tr X″)) = wᵀXw − tr X` with `X′ = Re X/c`,
`X″ = Im X/c`. -/
private theorem lbm_quad_reim (X : Matrix (Site l) (Site l) ℂ) (w : Site l → ℝ) {c : ℝ}
    (hc : c ≠ 0) :
    (c : ℂ) * ((((w ⬝ᵥ ((of fun y y' => (X y y').re / c) *ᵥ w) -
        (of fun y y' => (X y y').re / c).trace : ℝ)) : ℂ) +
      Complex.I * (((w ⬝ᵥ ((of fun y y' => (X y y').im / c) *ᵥ w) -
        (of fun y y' => (X y y').im / c).trace : ℝ)) : ℂ)) =
      (fun y => (w y : ℂ)) ⬝ᵥ (X *ᵥ fun y => (w y : ℂ)) - X.trace := by
  have hX : ∀ y y', X y y' = ((X y y').re : ℂ) + Complex.I * ((X y y').im : ℂ) := by
    intro y y'
    apply Complex.ext <;> simp
  simp only [dotProduct, mulVec, trace, diag, of_apply]
  push_cast
  conv_rhs => rw [show X = of fun y y' => ((X y y').re : ℂ) + Complex.I * ((X y y').im : ℂ) from
    by ext y y'; exact hX y y']
  simp only [of_apply]
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
  simp only [Finset.mul_sum, mul_add, add_mul, Finset.sum_add_distrib, mul_sub]
  field_simp
  ring_nf

/-- `∑_p|(cAx)_p|² = c²∑_p|(Ax)_p|²` and the same for `(cA)^*`, for a real `c`. -/
private theorem lbm_smul_sum (c : ℝ) (A : Matrix (Site l) (Site l) ℂ) (w : Site l → ℂ) :
    ∑ p, ‖((((c : ℝ) : ℂ) • A) *ᵥ w) p‖ ^ 2 = c ^ 2 * ∑ p, ‖(A *ᵥ w) p‖ ^ 2 ∧
      ∑ p, ‖(((((c : ℝ) : ℂ) • A))ᴴ *ᵥ w) p‖ ^ 2 = c ^ 2 * ∑ p, ‖(Aᴴ *ᵥ w) p‖ ^ 2 := by
  have key : ∀ B : Matrix (Site l) (Site l) ℂ,
      ∑ p, ‖((((c : ℝ) : ℂ) • B) *ᵥ w) p‖ ^ 2 = c ^ 2 * ∑ p, ‖(B *ᵥ w) p‖ ^ 2 := by
    intro B
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have e : ((((c : ℝ) : ℂ) • B) *ᵥ w) p = ((c : ℝ) : ℂ) * (B *ᵥ w) p := by
      simp only [mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  refine ⟨key A, ?_⟩
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  exact key Aᴴ

/-- `(1/e^X)² = e^{−2X}`. -/
private theorem lbm_inv_sq_exp (X : ℝ) : (1 / Real.exp X) ^ 2 = Real.exp (-(2 * X)) := by
  rw [one_div, inv_pow, ← Real.exp_natCast_mul, ← Real.exp_neg]
  norm_num

/-- The normalized (13.38) rate at a node (rows M1, M2): with `c = log T₀`, `b = U_b(e^s)` and
`R = (1 + H²)U + U²/T` at the column levels of §13.8 at `s`, the term `b^{−2}Δs·C R/Y` is at most
`3CL₁³e^{.16−.01c}/Y` at a node with `s ≤ c` whose successor passes `c`, and at most
`Δs·3Ce^{−.01c}/Y·e^{−.02(s−c)}` at a node with `s > c`. -/
private theorem lbm_key {Cn L₁ T₀ Y s s' : ℝ} (hCn : 0 < Cn) (hL₁ : 1 ≤ L₁) (hT₀ : 1 ≤ T₀)
    (hY : 0 < Y) (hs0 : 0 ≤ s) (hss : s ≤ s') (hΔ1 : s' - s ≤ 1) :
    (s ≤ Real.log T₀ → Real.log T₀ < s' →
      (1 / barU T₀ (Real.exp s)) ^ 2 * (s' - s) * (Cn * ((1 + lowBar L₁ T₀ barH s ^ 2) *
        lowBar L₁ T₀ barU s + lowBar L₁ T₀ barU s ^ 2 / Real.exp s) / Y) ≤
        Cn * (3 * L₁ ^ 3) * Real.exp (0.16 - 0.01 * Real.log T₀) / Y) ∧
    (Real.log T₀ < s →
      (1 / barU T₀ (Real.exp s)) ^ 2 * (s' - s) * (Cn * ((1 + lowBar L₁ T₀ barH s ^ 2) *
        lowBar L₁ T₀ barU s + lowBar L₁ T₀ barU s ^ 2 / Real.exp s) / Y) ≤
        (s' - s) * (3 * Cn * Real.exp (-(0.01 * Real.log T₀)) / Y) *
          Real.exp (-(0.02 * (s - Real.log T₀)))) := by
  have hT₀0 : 0 < T₀ := by linarith
  have hc0 : 0 ≤ Real.log T₀ := Real.log_nonneg hT₀
  have hΔ0 : 0 ≤ s' - s := by linarith
  have hbe : barU T₀ (Real.exp s) =
      Real.exp (0.93 * Real.log T₀ + 0.08 * (s - Real.log T₀)) := lbm_bar_exp hT₀0 _ _ _
  refine ⟨fun hsle hnx => ?_, fun hsgt => ?_⟩
  · have hRtb : (1 + lowBar L₁ T₀ barH s ^ 2) * lowBar L₁ T₀ barU s +
        lowBar L₁ T₀ barU s ^ 2 / Real.exp s ≤ 3 * L₁ ^ 3 := by
      simp only [lowBar, hsle, ↓reduceIte]
      have hT1 : 1 ≤ Real.exp s := Real.one_le_exp hs0
      have h1 : L₁ ^ 2 / Real.exp s ≤ L₁ ^ 2 := div_le_self (sq_nonneg _) hT1
      have hL2 : L₁ ^ 2 ≤ L₁ ^ 3 := by nlinarith
      have hL1 : L₁ ≤ L₁ ^ 3 := by nlinarith
      nlinarith
    have hb : (1 / barU T₀ (Real.exp s)) ^ 2 ≤ Real.exp (0.16 - 0.01 * Real.log T₀) := by
      rw [hbe, lbm_inv_sq_exp]
      exact Real.exp_le_exp.2 (by nlinarith)
    have hRt0 : 0 ≤ (1 + lowBar L₁ T₀ barH s ^ 2) * lowBar L₁ T₀ barU s +
        lowBar L₁ T₀ barU s ^ 2 / Real.exp s := by
      obtain ⟨-, -, hU1⟩ := lbm_lowBar_one (s := s) hL₁ hT₀ hs0
      exact add_nonneg (mul_nonneg (by positivity) (by linarith))
        (div_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    calc _ ≤ Real.exp (0.16 - 0.01 * Real.log T₀) * 1 * (Cn * (3 * L₁ ^ 3) / Y) := by
          gcongr
      _ = _ := by ring
  · have hnle : ¬ s ≤ Real.log T₀ := not_le.2 hsgt
    have hU : lowBar L₁ T₀ barU s =
        Real.exp (0.93 * Real.log T₀ + 0.08 * (s - Real.log T₀)) := by
      simp only [lowBar, hnle, ↓reduceIte]
      exact lbm_bar_exp hT₀0 _ _ _
    have hH : lowBar L₁ T₀ barH s =
        Real.exp (0.46 * Real.log T₀ + 0.03 * (s - Real.log T₀)) := by
      simp only [lowBar, hnle, ↓reduceIte]
      exact lbm_bar_exp hT₀0 _ _ _
    set c := Real.log T₀ with hc
    set u : ℝ := s - c with hu
    have hu0 : 0 < u := by linarith
    have hratio : (1 / barU T₀ (Real.exp s)) ^ 2 * ((1 + lowBar L₁ T₀ barH s ^ 2) *
        lowBar L₁ T₀ barU s + lowBar L₁ T₀ barU s ^ 2 / Real.exp s) ≤
        3 * Real.exp (-(0.01 * c) + -(0.02 * u)) := by
      rw [hU, hH, hbe]
      have e : (1 / Real.exp (0.93 * c + 0.08 * u)) ^ 2 *
          ((1 + Real.exp (0.46 * c + 0.03 * u) ^ 2) * Real.exp (0.93 * c + 0.08 * u) +
            Real.exp (0.93 * c + 0.08 * u) ^ 2 / Real.exp s) =
          Real.exp (-(0.93 * c + 0.08 * u)) +
            Real.exp (2 * (0.46 * c + 0.03 * u) + -(0.93 * c + 0.08 * u)) +
            Real.exp (-s) := by
        have e2 : Real.exp (2 * (0.46 * c + 0.03 * u)) = Real.exp (0.46 * c + 0.03 * u) ^ 2 := by
          rw [← Real.exp_natCast_mul]
          norm_num
        rw [Real.exp_add (2 * (0.46 * c + 0.03 * u)), Real.exp_neg, Real.exp_neg, e2]
        have ha := (Real.exp_pos (0.93 * c + 0.08 * u)).ne'
        have ht := (Real.exp_pos s).ne'
        field_simp
      rw [e]
      have k1 : Real.exp (-(0.93 * c + 0.08 * u)) ≤ Real.exp (-(0.01 * c) + -(0.02 * u)) :=
        Real.exp_le_exp.2 (by nlinarith)
      have k2 : Real.exp (2 * (0.46 * c + 0.03 * u) + -(0.93 * c + 0.08 * u)) ≤
          Real.exp (-(0.01 * c) + -(0.02 * u)) := Real.exp_le_exp.2 (by nlinarith)
      have k3 : Real.exp (-s) ≤ Real.exp (-(0.01 * c) + -(0.02 * u)) :=
        Real.exp_le_exp.2 (by rw [hu]; nlinarith)
      linarith
    have eA : (s' - s) * (3 * Cn * Real.exp (-(0.01 * c)) / Y) * Real.exp (-(0.02 * u)) =
        (s' - s) * Cn / Y * (3 * Real.exp (-(0.01 * c) + -(0.02 * u))) := by
      rw [Real.exp_add]
      ring
    rw [eA]
    calc _ = (s' - s) * Cn / Y * ((1 / barU T₀ (Real.exp s)) ^ 2 *
          ((1 + lowBar L₁ T₀ barH s ^ 2) * lowBar L₁ T₀ barU s +
            lowBar L₁ T₀ barU s ^ 2 / Real.exp s)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hratio (by positivity)

/-- The normalized drift row M4 at a node: with `c = log T₀`, `b = U_b(e^s)` and
`z_b = C_z e₁e₂((1 + H)/T + (1 + L²)/√T)` at the column levels of §13.8 at `s`, the term
`Δs·C U z_b/b` is at most `4C C_z e₁e₂L₁³` at a node with `s ≤ c`, and at most
`2C C_z e₁e₂Δs(e^{−.97(s−c)} + e^{−.42(s−c)})` at a node with `s > c`. -/
private theorem lbm_dkey {Cn Cz e1 e2 L₁ T₀ s s' : ℝ} (hCn : 0 < Cn) (hCz : 0 < Cz)
    (he1 : 0 ≤ e1) (he2 : 0 ≤ e2) (hL₁ : 1 ≤ L₁) (hT₀ : 1 ≤ T₀) (hs0 : 0 ≤ s) (hss : s ≤ s')
    (hΔ1 : s' - s ≤ 1) :
    (s ≤ Real.log T₀ → (s' - s) * (Cn * lowBar L₁ T₀ barU s * (Cz * e1 * e2 *
      ((1 + lowBar L₁ T₀ barH s) / Real.exp s +
        (1 + lowBar L₁ T₀ barL s ^ 2) / Real.sqrt (Real.exp s)))) / barU T₀ (Real.exp s) ≤
      Cn * Cz * (e1 * e2) * (4 * L₁ ^ 3)) ∧
    (Real.log T₀ < s → (s' - s) * (Cn * lowBar L₁ T₀ barU s * (Cz * e1 * e2 *
      ((1 + lowBar L₁ T₀ barH s) / Real.exp s +
        (1 + lowBar L₁ T₀ barL s ^ 2) / Real.sqrt (Real.exp s)))) / barU T₀ (Real.exp s) ≤
      Cn * Cz * (e1 * e2) * (2 * ((s' - s) * Real.exp (-(0.97 * (s - Real.log T₀)))) +
        2 * ((s' - s) * Real.exp (-(0.42 * (s - Real.log T₀)))))) := by
  have hT₀0 : 0 < T₀ := by linarith
  have hc0 : 0 ≤ Real.log T₀ := Real.log_nonneg hT₀
  have hΔ0 : 0 ≤ s' - s := by linarith
  have hb1 : 1 ≤ barU T₀ (Real.exp s) := (lbm_bar_one hT₀ (Real.one_le_exp hs0)).2.2
  have hT1 : 1 ≤ Real.exp s := Real.one_le_exp hs0
  have hsq1 : 1 ≤ Real.sqrt (Real.exp s) := by
    rw [← Real.exp_half]
    exact Real.one_le_exp (by linarith)
  have hCCe : 0 ≤ Cn * Cz * (e1 * e2) := by positivity
  refine ⟨fun hsle => ?_, fun hsgt => ?_⟩
  · simp only [lowBar, hsle, ↓reduceIte]
    have h1 : (1 + L₁) / Real.exp s ≤ 1 + L₁ := div_le_self (by linarith) hT1
    have h2 : (1 + L₁ ^ 2) / Real.sqrt (Real.exp s) ≤ 1 + L₁ ^ 2 :=
      div_le_self (by positivity) hsq1
    have hX0 : 0 ≤ (1 + L₁) / Real.exp s + (1 + L₁ ^ 2) / Real.sqrt (Real.exp s) := by positivity
    have hX : (1 + L₁) / Real.exp s + (1 + L₁ ^ 2) / Real.sqrt (Real.exp s) ≤ 4 * L₁ ^ 2 := by
      nlinarith
    have hnum : (s' - s) * (Cn * L₁ * (Cz * e1 * e2 * ((1 + L₁) / Real.exp s +
        (1 + L₁ ^ 2) / Real.sqrt (Real.exp s)))) ≤ Cn * Cz * (e1 * e2) * (4 * L₁ ^ 3) := by
      calc _ = (s' - s) * (Cn * Cz * (e1 * e2) * L₁ * ((1 + L₁) / Real.exp s +
            (1 + L₁ ^ 2) / Real.sqrt (Real.exp s))) := by ring
        _ ≤ 1 * (Cn * Cz * (e1 * e2) * L₁ * (4 * L₁ ^ 2)) := by
            gcongr
        _ = _ := by ring
    calc _ ≤ (s' - s) * (Cn * L₁ * (Cz * e1 * e2 * ((1 + L₁) / Real.exp s +
          (1 + L₁ ^ 2) / Real.sqrt (Real.exp s)))) :=
          div_le_self (by positivity) hb1
      _ ≤ _ := hnum
  · have hnle : ¬ s ≤ Real.log T₀ := not_le.2 hsgt
    have hU : lowBar L₁ T₀ barU s = barU T₀ (Real.exp s) := by
      simp only [lowBar, hnle, ↓reduceIte]
    have hH : lowBar L₁ T₀ barH s =
        Real.exp (0.46 * Real.log T₀ + 0.03 * (s - Real.log T₀)) := by
      simp only [lowBar, hnle, ↓reduceIte]
      exact lbm_bar_exp hT₀0 _ _ _
    have hL : lowBar L₁ T₀ barL s =
        Real.exp (0.24 * Real.log T₀ + 0.04 * (s - Real.log T₀)) := by
      simp only [lowBar, hnle, ↓reduceIte]
      exact lbm_bar_exp hT₀0 _ _ _
    obtain ⟨hL1, hH1, -⟩ := lbm_bar_one hT₀ hT1
    have hb0 : 0 < barU T₀ (Real.exp s) := by linarith
    rw [hU]
    have e0 : (s' - s) * (Cn * barU T₀ (Real.exp s) * (Cz * e1 * e2 *
        ((1 + lowBar L₁ T₀ barH s) / Real.exp s +
          (1 + lowBar L₁ T₀ barL s ^ 2) / Real.sqrt (Real.exp s)))) / barU T₀ (Real.exp s) =
        Cn * Cz * (e1 * e2) * ((s' - s) * ((1 + lowBar L₁ T₀ barH s) / Real.exp s) +
          (s' - s) * ((1 + lowBar L₁ T₀ barL s ^ 2) / Real.sqrt (Real.exp s))) := by
      field_simp
    rw [e0]
    refine mul_le_mul_of_nonneg_left ?_ hCCe
    have hHl : 1 ≤ lowBar L₁ T₀ barH s := by
      simp only [lowBar, hnle, ↓reduceIte]
      exact hH1
    have hLl : 1 ≤ lowBar L₁ T₀ barL s := by
      simp only [lowBar, hnle, ↓reduceIte]
      exact hL1
    set c := Real.log T₀ with hc
    set u : ℝ := s - c with hu
    have hu0 : 0 < u := by linarith
    have k1 : (1 + lowBar L₁ T₀ barH s) / Real.exp s ≤ 2 * Real.exp (-(0.97 * u)) := by
      rw [div_le_iff₀ (Real.exp_pos s)]
      have : lowBar L₁ T₀ barH s ≤ Real.exp (-(0.97 * u)) * Real.exp s := by
        rw [hH, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by rw [hu]; nlinarith)
      nlinarith
    have k2 : (1 + lowBar L₁ T₀ barL s ^ 2) / Real.sqrt (Real.exp s) ≤
        2 * Real.exp (-(0.42 * u)) := by
      rw [div_le_iff₀ (by positivity), ← Real.exp_half]
      have : lowBar L₁ T₀ barL s ^ 2 ≤ Real.exp (-(0.42 * u)) * Real.exp (s / 2) := by
        rw [hL, ← Real.exp_natCast_mul, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by rw [hu]; push_cast; nlinarith)
      have : 1 ≤ lowBar L₁ T₀ barL s ^ 2 := one_le_pow₀ hLl
      nlinarith
    have := mul_le_mul_of_nonneg_left k1 hΔ0
    have := mul_le_mul_of_nonneg_left k2 hΔ0
    nlinarith

/-- The caps of the entry `N ↦ N_ab` and the weight `|ηp_o(a)p_x(b)| ≤ 4V`:
`4V·V²·((C₁V^{A₁} + 1)C₁V^{A₁}) ≤ 8C₁²V^{2A₁+3}`. -/
private theorem lbm_Kbound {V C₁ A₁ : ℝ} (hV : 1 ≤ V) (hC₁ : 1 ≤ C₁) (hA₁ : 0 ≤ A₁) :
    4 * V * V ^ 2 * ((C₁ * V ^ A₁ + 1) * (C₁ * V ^ A₁)) ≤ 8 * C₁ ^ 2 * V ^ (2 * A₁ + 3) ∧
      4 * V * ((C₁ * V ^ A₁ + 1) * (C₁ * V ^ A₁)) ≤ 8 * C₁ ^ 2 * V ^ (2 * A₁ + 3) := by
  have hV0 : 0 < V := by linarith
  have hq : 1 ≤ C₁ * V ^ A₁ := by
    have : 1 ≤ V ^ A₁ := Real.one_le_rpow hV hA₁
    nlinarith
  have e : V ^ (2 * A₁ + 3) = (V ^ A₁) ^ 2 * V ^ 3 := by
    rw [Real.rpow_add hV0, mul_comm (2 : ℝ) A₁, Real.rpow_mul hV0.le]
    norm_num
  have h1 : (C₁ * V ^ A₁ + 1) * (C₁ * V ^ A₁) ≤ 2 * (C₁ ^ 2 * (V ^ A₁) ^ 2) := by nlinarith
  have hV3 : 4 * V * V ^ 2 = 4 * V ^ 3 := by ring
  have hVV : V ≤ V ^ 3 := by nlinarith [pow_succ V 2]
  have hP : 0 ≤ (C₁ * V ^ A₁ + 1) * (C₁ * V ^ A₁) := by positivity
  refine ⟨?_, ?_⟩
  · rw [hV3, e]
    nlinarith [pow_pos hV0 3]
  · rw [e]
    have : 4 * V * ((C₁ * V ^ A₁ + 1) * (C₁ * V ^ A₁)) ≤
        4 * V ^ 3 * ((C₁ * V ^ A₁ + 1) * (C₁ * V ^ A₁)) := by nlinarith
    nlinarith [pow_pos hV0 3]

/-- The dilation tail with `r = 1/20` (row M3): if `800σ²(2C_L + D_* + 2)log 𝔪 ≤ 1`,
`𝔪 ≥ 2` and `V ≤ 𝔪^{2C_L}`, then `2V e^{−r²/(2σ²)} ≤ 𝔪^{−D_*−1}`. -/
private theorem lbm_tailexp {σ2 𝔪 V CL DS : ℝ} (hσ : 0 < σ2) (h𝔪 : 2 ≤ 𝔪)
    (hV : V ≤ 𝔪 ^ (2 * CL))
    (hsm : 800 * σ2 * (2 * CL + DS + 2) * Real.log 𝔪 ≤ 1) :
    2 * V * Real.exp (-(1 / 20 : ℝ) ^ 2 / (2 * σ2)) ≤ 𝔪 ^ (-(DS + 1)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hlog : 0 < Real.log 𝔪 := Real.log_pos (by linarith)
  have h1 : -(1 / 20 : ℝ) ^ 2 / (2 * σ2) ≤ Real.log 𝔪 * (-(2 * CL + DS + 2)) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h2 : Real.exp (-(1 / 20 : ℝ) ^ 2 / (2 * σ2)) ≤ 𝔪 ^ (-(2 * CL + DS + 2)) := by
    rw [Real.rpow_def_of_pos h𝔪0]
    exact Real.exp_le_exp.2 h1
  have e : 𝔪 ^ (-(DS + 1)) = 𝔪 ^ (2 * CL) * 𝔪 ^ (-(2 * CL + DS + 2)) * 𝔪 := by
    rw [← Real.rpow_add h𝔪0, ← Real.rpow_add_one h𝔪0.ne']
    ring_nf
  rw [e]
  have h3 : 0 ≤ 𝔪 ^ (-(2 * CL + DS + 2)) := Real.rpow_nonneg h𝔪0.le _
  have h4 : 0 ≤ Real.exp (-(1 / 20 : ℝ) ^ 2 / (2 * σ2)) := (Real.exp_pos _).le
  calc 2 * V * Real.exp (-(1 / 20 : ℝ) ^ 2 / (2 * σ2))
      ≤ 2 * 𝔪 ^ (2 * CL) * 𝔪 ^ (-(2 * CL + DS + 2)) := by
        rw [mul_assoc, mul_assoc]
        gcongr
    _ ≤ _ := by
        have : 0 ≤ 𝔪 ^ (2 * CL) * 𝔪 ^ (-(2 * CL + DS + 2)) := by positivity
        nlinarith

/-- The chaos bound (row M5): with `h = C_bV^{A₂}` and `r′ = 1/(100V²)`,
`2V²·12V⁴h²S/r′² ≤ 𝔪^{−D_*−1}` once `S ≤ V^{−A_g}`, `A_g ≥ 2A₂ + D_* + 12`,
`240000C_b² ≤ V` and `1 ≤ 𝔪 ≤ V`. -/
private theorem lbm_chaosexp {V Cb A₂ Ag DS 𝔪 S : ℝ} (h𝔪 : 1 ≤ 𝔪) (hV : 𝔪 ≤ V)
    (hK : 240000 * Cb ^ 2 ≤ V) (hDS : 0 < DS) (hAg : 2 * A₂ + DS + 12 ≤ Ag)
    (hS : S ≤ V ^ (-Ag)) :
    V * V * 2 * (12 * V ^ 4 * (Cb * V ^ A₂) ^ 2 * S / (1 / (100 * V ^ 2)) ^ 2) ≤
      𝔪 ^ (-(DS + 1)) := by
  have hV0 : 0 < V := by linarith
  have hvt := typicalImproveSteps_vtail (K := 240000 * Cb ^ 2) (a := 10 + 2 * A₂) (b := Ag)
    (D := DS + 1) h𝔪 hV hK (by linarith) (by linarith)
  have e : V * V * 2 * (12 * V ^ 4 * (Cb * V ^ A₂) ^ 2 * S / (1 / (100 * V ^ 2)) ^ 2) =
      240000 * Cb ^ 2 * V ^ (10 + 2 * A₂) * S := by
    have e1 : V ^ (10 + 2 * A₂) = V ^ 10 * (V ^ A₂) ^ 2 := by
      rw [Real.rpow_add hV0, mul_comm 2 A₂, Real.rpow_mul hV0.le]
      norm_num
    rw [e1]
    field_simp
    ring
  rw [e]
  calc _ ≤ 240000 * Cb ^ 2 * V ^ (10 + 2 * A₂) * V ^ (-Ag) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ ≤ _ := hvt

/-- The drift row M4 summed over the barrier phase: with `k₀ = k_{T₀}` and mesh at most `1`, the
normalized drifts `Δs_j·C U z_b/b_j` over `k₀ ≤ j < k ≤ n` sum to at most `e₁e₂K_d ≤ 1/100`,
`K_d = C C_z(4L₁³ + 2e^{.97}/.97 + 2e^{.42}/.42)`. -/
private theorem lbm_driftsum {n : ℕ} (g : GridNodes n) {Cn Cz e1 e2 L₁ T₀ : ℝ} (hCn : 0 < Cn)
    (hCz : 0 < Cz) (he1 : 0 ≤ e1) (he2 : 0 ≤ e2) (hL₁ : 1 ≤ L₁) (hT₀ : 1 ≤ T₀)
    (hmesh1 : g.mesh ≤ 1) {k : ℕ} (hkn : k ≤ n)
    (hsm : e1 * e2 * (Cn * Cz * (4 * L₁ ^ 3 + (2 * Real.exp 0.97 / 0.97 +
      2 * Real.exp 0.42 / 0.42))) ≤ 1 / 100) :
    ∑ j ∈ Finset.Ico (nodeT0 g T₀) k, (gridTime g (j + 1) - gridTime g j) *
      (Cn * lowBar L₁ T₀ barU (gridTime g j) * (Cz * e1 * e2 *
        ((1 + lowBar L₁ T₀ barH (gridTime g j)) / Real.exp (gridTime g j) +
          (1 + lowBar L₁ T₀ barL (gridTime g j) ^ 2) / Real.sqrt (Real.exp (gridTime g j))))) /
        barU T₀ (Real.exp (gridTime g j)) ≤ 1 / 100 := by
  set k₀ := nodeT0 g T₀ with hk₀
  set c := Real.log T₀ with hc
  have hsmono : Monotone (gridTime g) := by
    intro a b hab
    simp only [gridTime]
    refine g.strictMono.monotone ?_
    rw [Fin.mk_le_mk]
    exact min_le_min_right n hab
  have hΔ1 : ∀ j, gridTime g (j + 1) - gridTime g j ≤ 1 := fun j =>
    (typicalImproveSteps_time g j).2.2.2.1.trans hmesh1
  set A : ℝ := Cn * Cz * (e1 * e2) with hA
  have hA0 : 0 ≤ A := by positivity
  set S := (Finset.Ico k₀ k).filter fun j => c < gridTime g j with hS
  have hpt : ∀ j ∈ Finset.Ico k₀ k, (gridTime g (j + 1) - gridTime g j) *
      (Cn * lowBar L₁ T₀ barU (gridTime g j) * (Cz * e1 * e2 *
        ((1 + lowBar L₁ T₀ barH (gridTime g j)) / Real.exp (gridTime g j) +
          (1 + lowBar L₁ T₀ barL (gridTime g j) ^ 2) / Real.sqrt (Real.exp (gridTime g j))))) /
        barU T₀ (Real.exp (gridTime g j)) ≤ (if j = k₀ then A * (4 * L₁ ^ 3) else 0) +
      (if c < gridTime g j then A * (2 * ((gridTime g (j + 1) - gridTime g j) *
        Real.exp (-(0.97 * (gridTime g j - c)))) + 2 * ((gridTime g (j + 1) - gridTime g j) *
          Real.exp (-(0.42 * (gridTime g j - c))))) else 0) := by
    intro j hj
    obtain ⟨hj0, hjk⟩ := Finset.mem_Ico.1 hj
    have hs0 : 0 ≤ gridTime g j := (typicalImproveSteps_time g j).1
    obtain ⟨hd1, hd2⟩ := lbm_dkey (s' := gridTime g (j + 1)) hCn hCz he1 he2 hL₁ hT₀ hs0
      (hsmono (Nat.le_succ j)) (hΔ1 j)
    have hΔ0 : 0 ≤ gridTime g (j + 1) - gridTime g j := sub_nonneg.2 (hsmono (Nat.le_succ j))
    have hnn : 0 ≤ A * (2 * ((gridTime g (j + 1) - gridTime g j) *
        Real.exp (-(0.97 * (gridTime g j - c)))) + 2 * ((gridTime g (j + 1) - gridTime g j) *
          Real.exp (-(0.42 * (gridTime g j - c))))) := by positivity
    by_cases hjk₀ : j = k₀
    · have hsle : gridTime g j ≤ c := by
        rw [hjk₀]
        exact typicalImproveSteps_nodeT0 g hT₀ le_rfl
      have hnc : ¬ c < gridTime g j := not_lt.2 hsle
      simp only [hjk₀, ↓reduceIte] at hd1 ⊢
      rw [← hjk₀] at hd1 ⊢
      simp only [hnc, ↓reduceIte, add_zero]
      exact hd1 hsle
    · have hlt : k₀ < j := lt_of_le_of_ne hj0 (Ne.symm hjk₀)
      have hsgt : c < gridTime g j := lbm_nodeT0_gt g T₀ (by omega) hlt
      simp only [hjk₀, hsgt, ↓reduceIte, zero_add]
      exact hd2 hsgt
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.sum_filter]
  have h1 : (if k₀ ∈ Finset.Ico k₀ k then A * (4 * L₁ ^ 3) else 0) ≤ A * (4 * L₁ ^ 3) := by
    split_ifs
    · exact le_rfl
    · positivity
  have hSsub : S ⊆ Finset.range n := by
    intro j hj
    have := (Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1).2
    exact Finset.mem_range.2 (by omega)
  have hSc : ∀ j ∈ S, c < gridTime g j := fun j hj => (Finset.mem_filter.1 hj).2
  have t1 := lbm_tele (gridTime g) hsmono hΔ1 (a := 0.97) (c := c) (by norm_num) n S hSsub hSc
  have t2 := lbm_tele (gridTime g) hsmono hΔ1 (a := 0.42) (c := c) (by norm_num) n S hSsub hSc
  have e : ∑ j ∈ S, A * (2 * ((gridTime g (j + 1) - gridTime g j) *
      Real.exp (-(0.97 * (gridTime g j - c)))) + 2 * ((gridTime g (j + 1) - gridTime g j) *
        Real.exp (-(0.42 * (gridTime g j - c))))) =
      A * (2 * (∑ j ∈ S, (gridTime g (j + 1) - gridTime g j) *
        Real.exp (-(0.97 * (gridTime g j - c)))) + 2 * ∑ j ∈ S,
          (gridTime g (j + 1) - gridTime g j) * Real.exp (-(0.42 * (gridTime g j - c)))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  rw [e]
  have h2 : A * (2 * (∑ j ∈ S, (gridTime g (j + 1) - gridTime g j) *
        Real.exp (-(0.97 * (gridTime g j - c)))) + 2 * ∑ j ∈ S,
          (gridTime g (j + 1) - gridTime g j) * Real.exp (-(0.42 * (gridTime g j - c)))) ≤
      A * (2 * (Real.exp 0.97 / 0.97) + 2 * (Real.exp 0.42 / 0.42)) := by
    gcongr
  have e2 : A * (4 * L₁ ^ 3) + A * (2 * (Real.exp 0.97 / 0.97) + 2 * (Real.exp 0.42 / 0.42)) =
      e1 * e2 * (Cn * Cz * (4 * L₁ ^ 3 + (2 * Real.exp 0.97 / 0.97 +
        2 * Real.exp 0.42 / 0.42))) := by
    rw [hA]
    ring
  linarith

section Step

open scoped Matrix.Norms.L2Operator

/-- One step of the matrix `c∘G` (entrywise product) from the entrywise expansion (the grid form
of (13.21)): if every entry of `G` moves by `Δs·g + ∑_y√v w_y d_y + (v/2)(wᵀHw − tr H)` up to
`rem`, and `|c_ab| ≤ K`, then `c∘G` moves by `b(√v∑_yw_yB_y + (v/2)Q)` up to
`Δs‖c∘g‖ + |Λ|²K·rem` (operator norms), with `B_y = (c/b)∘d_y` and `Q` the second-order term of
the real and imaginary parts of `(c∘H)/b`. -/
private theorem lbm_step (G G' : Matrix (Site l) (Site l) ℂ) (cf gn : Site l → Site l → ℂ)
    (d1 : Site l → Site l → Site l → ℂ) (H : Site l → Site l → Matrix (Site l) (Site l) ℂ)
    (w : Site l → ℝ) {Δs v b rem K : ℝ} (hb : 0 < b) (hΔs : 0 ≤ Δs)
    (hcf : ∀ a c, ‖cf a c‖ ≤ K)
    (hent : ∀ a c, ‖G' a c - G a c - (Δs : ℂ) * gn a c -
      (∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) * d1 a c y) -
      ((v / 2 : ℝ) : ℂ) * ((fun y => (w y : ℂ)) ⬝ᵥ (H a c *ᵥ fun y => (w y : ℂ)) - (H a c).trace)‖
        ≤ rem) :
    ‖(of fun a c => cf a c * G' a c) - (of fun a c => cf a c * G a c) -
        b • (((Real.sqrt v : ℝ) : ℂ) • (∑ y, ((w y : ℝ) : ℂ) •
          (of fun a c => cf a c / (b : ℂ) * d1 a c y)) +
          ((v / 2 : ℝ) : ℂ) • lowBarrierMatrixProc_qm (fun κ => of fun y y' =>
            (if κ.2.2 then (cf κ.1 κ.2.1 * H κ.1 κ.2.1 y y').re
              else (cf κ.1 κ.2.1 * H κ.1 κ.2.1 y y').im) / b) w)‖ ≤
      Δs * ‖of fun a c => cf a c * gn a c‖ + (Fintype.card (Site l) : ℝ) ^ 2 * (K * rem) := by
  set Lm : Matrix (Site l) (Site l) ℂ := (of fun a c => cf a c * G' a c) -
    (of fun a c => cf a c * G a c) - b • (((Real.sqrt v : ℝ) : ℂ) • (∑ y, ((w y : ℝ) : ℂ) •
      (of fun a c => cf a c / (b : ℂ) * d1 a c y)) +
      ((v / 2 : ℝ) : ℂ) • lowBarrierMatrixProc_qm (fun κ => of fun y y' =>
        (if κ.2.2 then (cf κ.1 κ.2.1 * H κ.1 κ.2.1 y y').re
          else (cf κ.1 κ.2.1 * H κ.1 κ.2.1 y y').im) / b) w) with hLm
  set Dr : Matrix (Site l) (Site l) ℂ := of fun a c => cf a c * gn a c with hDr
  set D : Matrix (Site l) (Site l) ℂ := Lm - Δs • Dr with hDdef
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  have hD : ∀ a c, D a c = cf a c * (G' a c - G a c - (Δs : ℂ) * gn a c -
      (∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) * d1 a c y) -
      ((v / 2 : ℝ) : ℂ) * ((fun y => (w y : ℂ)) ⬝ᵥ (H a c *ᵥ fun y => (w y : ℂ)) -
        (H a c).trace)) := by
    intro a c
    have hq := lbm_quad_reim (of fun y y' => cf a c * H a c y y') w hb.ne'
    have hX : (fun y => (w y : ℂ)) ⬝ᵥ ((of fun y y' => cf a c * H a c y y') *ᵥ
        fun y => (w y : ℂ)) - (of fun y y' => cf a c * H a c y y').trace =
        cf a c * ((fun y => (w y : ℂ)) ⬝ᵥ (H a c *ᵥ fun y => (w y : ℂ)) - (H a c).trace) := by
      simp only [dotProduct, mulVec, trace, diag, of_apply, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
      ring
    have hsum : (b : ℂ) * ((Real.sqrt v : ℂ) * ∑ y, (w y : ℂ) * (cf a c / (b : ℂ) * d1 a c y)) =
        cf a c * ∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) * d1 a c y := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      push_cast
      field_simp
    simp only [hDdef, hLm, hDr, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.sum_apply, of_apply, lowBarrierMatrixProc_qm,
      smul_eq_mul, Complex.real_smul, ↓reduceIte,
      Bool.false_eq_true]
    simp only [of_apply] at hq
    linear_combination (-1 : ℂ) * hsum - ((v / 2 : ℝ) : ℂ) * (hq.trans hX)
  have hDn : ‖D‖ ≤ (Fintype.card (Site l) : ℝ) ^ 2 * (K * rem) := by
    have hent' : ∀ a c, ‖D a c‖ ≤ K * rem := by
      intro a c
      rw [hD, norm_mul]
      exact mul_le_mul (hcf a c) (hent a c) (norm_nonneg _) ((norm_nonneg _).trans (hcf a c))
    refine (lbm_norm_le (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ =>
      norm_nonneg _) (lbm_entries D)).trans ?_
    calc ∑ a, ∑ c, ‖D a c‖ ≤ ∑ _a : Site l, ∑ _c : Site l, K * rem :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => hent' a c
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have hL : Lm = Δs • Dr + D := by rw [hDdef]; abel
  rw [hL]
  calc ‖Δs • Dr + D‖ ≤ ‖Δs • Dr‖ + ‖D‖ := norm_add_le _ _
    _ = Δs * ‖Dr‖ + ‖D‖ := by rw [norm_smul, Real.norm_of_nonneg hΔs]
    _ ≤ _ := add_le_add le_rfl hDn

end Step

/-- The node pins at the nodes of the `U` event: in the window and the low ratio, with
`T₀ = Y^δ`, `0 < δ ≤ 1/4`, at every node `j` before `τ₂`, the (13.39) drift of `p_o𝖠p_x` is at
most `C U_b z_b` and both (13.38) brackets are at most `C((1 + H_b²)U_b + U_b²/T)/Y`, at the
column levels `L_b, H_b, U_b` of §13.8 at `s_j` and with `z_b` of (13.36), second line. -/
private theorem lbm_node (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∀ CL CT aρ L₁ : ℝ, 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ → 1 ≤ L₁ →
    ∃ C Cz 𝔪₀ : ℝ, 0 < C ∧ 0 < Cz ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let T₀ := m.im ^ δ
    ∀ (ω : GridSpace (Site l) n Ωs) (j : ℕ), j < secondStop E 𝔪 cg ρ m g L₁ T₀ ω →
    let s := gridTime g j
    let p : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) j ω, s)
    let Gf := lowBarrierGrid_fn E 𝔪 ρ ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)
    let zb := Cz * m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log m.im) ^ 6 *
      ((1 + lowBar L₁ T₀ barH s) / Real.exp s +
        (1 + lowBar L₁ T₀ barL s ^ 2) / Real.sqrt (Real.exp s))
    ∀ o x : Site l,
      OpNormLe (of fun a b => (z.im : ℂ) * (colProfile l z o a : ℂ) * genM (1 / 𝔪) Gf p a b *
        (colProfile l z x b : ℂ)) (C * lowBar L₁ T₀ barU s * zb) ∧
      ∀ v : Site l → ℂ,
        remVar (1 / 𝔪) s * ∑ y, ∑ a, ‖((of fun a b => (z.im : ℂ) * (colProfile l z o a : ℂ) *
            lowBarrierGrid_d1 (fun q => Gf q a b) p y * (colProfile l z x b : ℂ)) *ᵥ v) a‖ ^ 2 ≤
          C * ((1 + lowBar L₁ T₀ barH s ^ 2) * lowBar L₁ T₀ barU s +
            lowBar L₁ T₀ barU s ^ 2 / Real.exp s) / m.im * ∑ a, ‖v a‖ ^ 2 ∧
        remVar (1 / 𝔪) s * ∑ y, ∑ a, ‖((of fun a b => (z.im : ℂ) * (colProfile l z o a : ℂ) *
            lowBarrierGrid_d1 (fun q => Gf q a b) p y * (colProfile l z x b : ℂ))ᴴ *ᵥ v) a‖ ^ 2 ≤
          C * ((1 + lowBar L₁ T₀ barH s ^ 2) * lowBar L₁ T₀ barU s +
            lowBar L₁ T₀ barU s ^ 2 / Real.exp s) / m.im * ∑ a, ‖v a‖ ^ 2 := by
  intro CL CT aρ L₁ hCL hCT haρ hL₁
  obtain ⟨Cm, 𝔪r, hCm, hrate⟩ :=
    lowBarrierMatrixProc_rate aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Cd, 𝔪d, hCd, hdrift⟩ :=
    lowBarrierMatrixProc_drift aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Cz, 𝔪z, hCz, hZ⟩ := cl_compactZ aE cg Cg haE hcg hCg CL CT aρ L₁ hCL hCT haρ hL₁
  obtain ⟨𝔪y, -, hY⟩ := typicalImproveSteps_largeY aE haE 1
  refine ⟨max Cm Cd, Cz, max (max 𝔪r 𝔪d) (max 𝔪z 𝔪y), lt_max_of_lt_left hCm, hCz, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap z hlow n Ωs _ g hT δ hδ0 hδ ρ T₀ ω j hj s p Gf zb o x
  have h𝔪r : 𝔪r ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪d : 𝔪d ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪z : 𝔪z ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪
  have h𝔪y : 𝔪y ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h𝔪
  obtain ⟨-, hY1, -, -, -⟩ := hY 𝔪 h𝔪y l hl E hE m hm
  have hY0 : 0 < m.im := by linarith
  have hT₀ : 1 ≤ T₀ := Real.one_le_rpow hY1 hδ0.le
  obtain ⟨hpre1, hpre2, -⟩ := lowStop_prefix E 𝔪 cg ρ m g L₁ T₀ (m.im ^ (3 : ℝ))
    (m.im ^ (0.8 : ℝ)) (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) (m.im ^ (-(0.45 : ℝ)))
    (m.im ^ (-(1.3 : ℝ))) ω
  have htest := hpre2 j hj
  have hs3 : gridTime g j ≤ 3 * Real.log m.im := by
    have h3 := typicalImproveSteps_nodeT0 g (Real.one_le_rpow hY1 (by norm_num))
      ((le_of_lt hj).trans hpre1)
    rwa [Real.log_rpow hY0] at h3
  have hs0 : 0 ≤ gridTime g j := (typicalImproveSteps_time g j).1
  have hsT : gridTime g j ≤ CT * Real.log 𝔪 := (typicalImproveSteps_time g j).2.1.trans hT
  have htest' := htest
  obtain ⟨⟨⟨-, hmarg⟩, hcol⟩, -, -⟩ := htest'
  obtain ⟨hℓL, hℓH, hℓU⟩ := lbm_lowBar_one (s := gridTime g j) hL₁ hT₀ hs0
  have hzb := hZ 𝔪 h𝔪z l hl hlC E hE m hm hgap hlow n Ωs g ω δ j hδ0.le (by linarith) hsT hs3
    htest
  have hzb0 : 0 ≤ zb := by positivity
  have hU0 : 0 ≤ lowBar L₁ T₀ barU s * zb := mul_nonneg (by linarith) hzb0
  have hX : ∀ v : Site l → ℂ, 0 ≤ ((1 + lowBar L₁ T₀ barH s ^ 2) * lowBar L₁ T₀ barU s +
      lowBar L₁ T₀ barU s ^ 2 / Real.exp s) / m.im * ∑ a, ‖v a‖ ^ 2 := fun v => by positivity
  have hmax : ∀ v : Site l → ℂ, Cm * ((1 + lowBar L₁ T₀ barH s ^ 2) * lowBar L₁ T₀ barU s +
      lowBar L₁ T₀ barU s ^ 2 / Real.exp s) / m.im * ∑ a, ‖v a‖ ^ 2 ≤
      max Cm Cd * ((1 + lowBar L₁ T₀ barH s ^ 2) * lowBar L₁ T₀ barU s +
      lowBar L₁ T₀ barU s ^ 2 / Real.exp s) / m.im * ∑ a, ‖v a‖ ^ 2 := by
    intro v
    have h := mul_le_mul_of_nonneg_right (le_max_left Cm Cd) (hX v)
    calc _ = Cm * (((1 + lowBar L₁ T₀ barH s ^ 2) * lowBar L₁ T₀ barU s +
          lowBar L₁ T₀ barU s ^ 2 / Real.exp s) / m.im * ∑ a, ‖v a‖ ^ 2) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  refine ⟨?_, fun v => ?_⟩
  · have h := hdrift 𝔪 h𝔪d l hl hlC E hE m hm hgap hlow _ _ hs0 hsT hmarg _ _ _ _ hℓL hℓH hℓU
      hzb0 hcol hzb o x
    refine fun f => (h f).trans ?_
    have : Cd * lowBar L₁ T₀ barU s * zb ≤ max Cm Cd * lowBar L₁ T₀ barU s * zb := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hU0
    have hCd0 : 0 ≤ Cd * lowBar L₁ T₀ barU s * zb := by
      rw [mul_assoc]; exact mul_nonneg hCd.le hU0
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hCd0 this 2)
      (Finset.sum_nonneg fun a _ => sq_nonneg _)
  · have h := hrate 𝔪 h𝔪r l hl hlC E hE m hm hgap hlow _ _ hs0 hsT hmarg _ _ _ hℓL hℓH hℓU hcol
      o x v
    exact ⟨h.1.trans (hmax v), h.2.trans (hmax v)⟩

/-! ### The barrier `U_b` -/

set_option maxHeartbeats 1000000 in
-- the proof unfolds the stopped coefficients of all `l⁴` entries at once
open scoped Matrix.Norms.L2Operator in
/-- The statement of `lowBarrier_U`, proved from the node pins, the matrix tail, the step ball
and the remainder sums. -/
private theorem lbm_U (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∀ CL DS CT aρ L₁ : ℝ, 4 ≤ CL → 0 < DS → 0 < CT → CT ≤ 7 → 19 ≤ aρ → 1 ≤ L₁ →
    ∃ δ₀ Ag : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let T₀ := m.im ^ δ
    ∀ τ : GridSpace (Site l) n Ωs → ℕ, IsStopIdx 0 τ → ∀ o x : Site l,
    (gridMeasure P).real {ω |
      MuBounded l z.im 2 2 L₁ (weightedKernel l (colProfile l z o) (colProfile l z x)
        (typData E 𝔪 ρ m g ω (nodeT0 g T₀)).G) ∧
      ∃ k : ℕ, k ≤ min (min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) n ∧
        Real.log T₀ < gridTime g k ∧
        ¬ MuBounded l z.im 2 2 (L₁ + 0.3 * barU T₀ (Real.exp (gridTime g k)))
          (weightedKernel l (colProfile l z o) (colProfile l z x) (typData E 𝔪 ρ m g ω k).G)} ≤
      𝔪 ^ (-DS) := by
  intro CL DS CT aρ L₁ hCL hDS hCT0 hCT haρ hL₁
  obtain ⟨Cn, Cz, 𝔪n, hCn, hCz, hnode⟩ :=
    lbm_node aE cg Cg haE hcg hCg CL CT aρ L₁ hCL hCT haρ hL₁
  obtain ⟨C₁, A₁, 𝔪e, hC₁, hA₁, hexp⟩ :=
    lowBarrierGrid_expand aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪m, hmeas⟩ := lowBarrierGrid_measurable aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪s, hstop⟩ := lowStop_isStopIdx aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  set Cb : ℝ := 8 * C₁ ^ 2 with hCb
  set A₂ : ℝ := 2 * A₁ + 3 with hA₂
  have hCb1 : 1 ≤ Cb := by nlinarith only [hC₁]
  have hA₂0 : 0 ≤ A₂ := by linarith only [hA₁]
  obtain ⟨Ab, 𝔪b, hAb, hball⟩ := typicalImproveSteps_ballProb Cb A₂ DS hCb1 hA₂0 hDS
  set Ag : ℝ := max Ab (2 * A₂ + DS + 12) with hAg
  refine ⟨1 / 4, Ag, by norm_num, ?_⟩
  intro δ hδ0 hδ
  set cY : ℝ := min aE 1 / (4 * Real.pi) with hcY
  have hcY0 : 0 < cY := by
    have := lt_min haE one_pos
    positivity
  set Kσ : ℝ := Cn * (3 * L₁ ^ 3 * Real.exp 0.16 + 3 * Real.exp 0.02 / 0.02) with hKσ
  have hKσ0 : 0 < Kσ := by positivity
  set Q : ℝ := 800 * Kσ * (2 * CL + DS + 2) / cY with hQ
  have hQ0 : 0 < Q := by
    have : 0 < 2 * CL + DS + 2 := by linarith only [hCL, hDS]
    positivity
  set Kd : ℝ := Cn * Cz * (4 * L₁ ^ 3 + (2 * Real.exp 0.97 / 0.97 + 2 * Real.exp 0.42 / 0.42))
    with hKd
  have hKd0 : 0 < Kd := by positivity
  obtain ⟨Y₁, hY₁, hsmall⟩ := lbm_smallY (ε := 1 / (100 * Kd)) (by positivity)
  obtain ⟨𝔪y, h𝔪y2, hY⟩ := typicalImproveSteps_largeY aE haE (max Y₁ (Q ^ (100 / δ)))
  refine ⟨max (max (max 𝔪n 𝔪e) (max 𝔪m 𝔪s)) (max (max 𝔪b 𝔪y) (240000 * Cb ^ 2 + 7 * Cb)), ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap z hlow n Ωs _ P _ g hT hmesh ρ T₀ τ hτ o x
  have h𝔪n : 𝔪n ≤ 𝔪 := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _))) h𝔪
  have h𝔪e : 𝔪e ≤ 𝔪 := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _))) h𝔪
  have h𝔪m : 𝔪m ≤ 𝔪 := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_left _ _))) h𝔪
  have h𝔪s : 𝔪s ≤ 𝔪 := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_left _ _))) h𝔪
  have h𝔪b : 𝔪b ≤ 𝔪 := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))) h𝔪
  have h𝔪y : 𝔪y ≤ 𝔪 := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))) h𝔪
  have h𝔪K : 240000 * Cb ^ 2 + 7 * Cb ≤ 𝔪 := le_trans (le_max_right _ _) (le_trans
    (le_max_right _ _) h𝔪)
  have h𝔪2 : 2 ≤ 𝔪 := le_trans h𝔪y2 h𝔪y
  have h𝔪0 : 0 < 𝔪 := by linarith only [h𝔪2]
  have hC₁0 : 0 < C₁ := by linarith only [hC₁]
  have h𝔪7 : 7 * Cb ≤ 𝔪 := by linarith only [h𝔪K, sq_nonneg Cb]
  have h𝔪24 : 240000 * Cb ^ 2 ≤ 𝔪 := by linarith only [h𝔪K, hCb1]
  obtain ⟨hYY, hY1, hYlog, hlogY, -⟩ := hY 𝔪 h𝔪y l hl E hE m hm
  have hY0 : 0 < m.im := by linarith only [hY1]
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hlog0 : 0 < Real.log 𝔪 := Real.log_pos (by linarith only [h𝔪2])
  set V : ℝ := (l : ℝ) ^ 2 with hV
  have hV1 : 1 ≤ V :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hV0 : 0 < V := by linarith only [hV1]
  have h𝔪8 : 𝔪 ^ 8 ≤ V := by
    have h := pow_le_pow_left₀ (by positivity) hl 2
    calc 𝔪 ^ 8 = (𝔪 ^ 4) ^ 2 := by ring
      _ ≤ _ := h
  have h𝔪V : 𝔪 ≤ V := by
    have : 𝔪 ≤ 𝔪 ^ 8 := by
      have h1 : (1 : ℝ) ≤ 𝔪 ^ 7 := one_le_pow₀ (by linarith only [h𝔪2])
      nlinarith only [pow_succ 𝔪 7, h1, h𝔪2]
    linarith only [this, h𝔪8]
  have hcard : (Fintype.card (Site l) : ℝ) = V := typicalImproveSteps_cardSite
  have hzim : z.im = 1 / 𝔪 * m.im := by simp [z]
  have hz0 : 0 < z.im := by rw [hzim]; positivity
  have hz1 : z.im ≤ 1 := by
    rw [hzim, div_mul_eq_mul_div, one_mul, div_le_one h𝔪0]
    have := Real.log_le_sub_one_of_pos h𝔪0
    linarith only [this, hYlog]
  have hzV : 1 / z.im ≤ V := by
    have e : 1 / z.im = 𝔪 / m.im := by rw [hzim]; field_simp
    rw [e, div_le_iff₀ hY0]
    calc 𝔪 ≤ V := h𝔪V
      _ ≤ V * m.im := le_mul_of_one_le_right hV0.le hY1
  -- the coefficients `ηp_o(a)p_x(b)`
  have hcf : ∀ a b, ‖(z.im : ℂ) * (colProfile l z o a : ℂ) * (colProfile l z x b : ℂ)‖ ≤ 4 * V := by
    intro a b
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hz0]
    have h1 := lbm_profile_le hz0 hz1 o a
    have h2 := lbm_profile_le hz0 hz1 x b
    calc z.im * |colProfile l z o a| * |colProfile l z x b| ≤ z.im * (2 / z.im) * (2 / z.im) := by
          gcongr
      _ = 4 * (1 / z.im) := by field_simp; ring
      _ ≤ 4 * V := by linarith only [hzV]
  -- the times
  set T₀c : ℝ := Real.log T₀ with hT₀c
  have hT₀1 : 1 ≤ T₀ := Real.one_le_rpow hY1 hδ0.le
  have hT₀0 : 0 < T₀ := by linarith only [hT₀1]
  have hc0 : 0 ≤ T₀c := Real.log_nonneg hT₀1
  have hmesh0 : 0 ≤ g.mesh := le_trans (typicalImproveSteps_time g 0).2.2.1
    (typicalImproveSteps_time g 0).2.2.2.1
  have hmeshAb : g.mesh ≤ V ^ (-Ab) :=
    hmesh.trans (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_left _ _)))
  have hmeshA2 : g.mesh ≤ V ^ (-(2 * A₂ + 6)) :=
    hmesh.trans (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg
      ((by linarith only [hDS] : 2 * A₂ + 6 ≤ 2 * A₂ + DS + 12).trans (le_max_right _ _))))
  have hmesh1 : g.mesh ≤ 1 :=
    hmesh.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by
      have := le_max_right Ab (2 * A₂ + DS + 12)
      linarith only [this, hA₂0, hDS]))
  have hΔ : ∀ j, 0 ≤ gridTime g (j + 1) - gridTime g j ∧ gridTime g (j + 1) - gridTime g j ≤ 1 :=
    fun j => ⟨(typicalImproveSteps_time g j).2.2.1,
      (typicalImproveSteps_time g j).2.2.2.1.trans hmesh1⟩
  have hsmono : Monotone (gridTime g) := by
    intro a b hab
    simp only [gridTime]
    refine g.strictMono.monotone ?_
    rw [Fin.mk_le_mk]
    exact min_le_min_right n hab
  -- the stops
  set k₀ := nodeT0 g T₀ with hk₀
  set τ₂ : GridSpace (Site l) n Ωs → ℕ := secondStop E 𝔪 cg ρ m g L₁ T₀ with hτ₂
  have hτ₂s : IsStopIdx (ι := Site l) 0 τ₂ :=
    (hstop 𝔪 h𝔪s l hl hlC E hE m hm hgap n Ωs g hT L₁ T₀ (m.im ^ (3 : ℝ)) (m.im ^ (0.8 : ℝ))
      (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) (m.im ^ (-(0.45 : ℝ)))
      (m.im ^ (-(1.3 : ℝ)))).2
  have hstp : ∀ ω j, j < τ₂ ω → j < n ∧ comparisonStep_good E 𝔪 cg ρ m g ω j := by
    intro ω j hj
    obtain ⟨hpre1, hpre2, -⟩ := lowStop_prefix E 𝔪 cg ρ m g L₁ T₀ (m.im ^ (3 : ℝ))
      (m.im ^ (0.8 : ℝ)) (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) (m.im ^ (-(0.45 : ℝ)))
      (m.im ^ (-(1.3 : ℝ))) ω
    refine ⟨lt_of_lt_of_le hj (hpre1.trans (lbm_nodeT0_le g _)), ?_⟩
    obtain ⟨⟨hg, -⟩, -⟩ := hpre2 j hj
    exact hg
  -- the weights `b_j = U_b(e^{s_j})`
  set bw : ℕ → ℝ := fun j => barU T₀ (Real.exp (gridTime g j)) with hbw
  have hbwe : ∀ j, bw j = Real.exp (0.93 * T₀c + 0.08 * (gridTime g j - T₀c)) :=
    fun j => lbm_bar_exp hT₀0 _ _ _
  have hbw1 : ∀ j, 1 ≤ bw j := fun j =>
    (lbm_bar_one hT₀1 (Real.one_le_exp (typicalImproveSteps_time g j).1)).2.2
  have hbw0 : ∀ j, 0 < bw j := fun j => by linarith only [hbw1 j]
  have hbwm : Monotone bw := by
    intro a b hab
    rw [hbwe, hbwe]
    exact Real.exp_le_exp.2 (by linarith only [hsmono hab])
  -- the stopped normalized coefficients
  classical
  set cfC : Site l → Site l → ℂ := fun a b =>
    (z.im : ℂ) * (colProfile l z o a : ℂ) * (colProfile l z x b : ℂ) with hcfC
  set Bs : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ := fun j y ω =>
    if j < τ ω then (if j < τ₂ ω then (if k₀ ≤ j then of fun a b =>
      cfC a b / (bw j : ℂ) * lowBarrierGrid_lin E 𝔪 cg ρ m g (fun N => N a b) j y ω
      else 0) else 0) else 0 with hBs
  set Hq : Site l × Site l × Bool → ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ :=
    fun κ j ω => if j < τ ω then (if j < τ₂ ω then (if k₀ ≤ j then of fun y y' =>
      (if κ.2.2 then (cfC κ.1 κ.2.1 *
          lowBarrierGrid_quad E 𝔪 cg ρ m g (fun N => N κ.1 κ.2.1) j ω y y').re
        else (cfC κ.1 κ.2.1 *
          lowBarrierGrid_quad E 𝔪 cg ρ m g (fun N => N κ.1 κ.2.1) j ω y y').im) / bw j
      else 0) else 0) else 0 with hHq
  have hlinm : ∀ a b j y, Measurable[gridPast j] (lowBarrierGrid_lin (Ωs := Ωs) E 𝔪 cg ρ m g
      (fun N : Site l → Site l → ℂ => N a b) j y) := fun a b j y =>
    (hmeas 𝔪 h𝔪m l hl hlC E hE m hm hgap n Ωs g hT (fun N => N a b)
      (contDiff_apply_apply ℝ a b) j).1 y
  have hquadm : ∀ a b j y y', Measurable[gridPast j] (fun ω => lowBarrierGrid_quad (Ωs := Ωs)
      E 𝔪 cg ρ m g (fun N : Site l → Site l → ℂ => N a b) j ω y y') := by
    intro a b j y y'
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
    have hq : Measurable (lowBarrierGrid_quad (Ωs := Ωs) E 𝔪 cg ρ m g
        (fun N : Site l → Site l → ℂ => N a b) j) :=
      (hmeas 𝔪 h𝔪m l hl hlC E hE m hm hgap n Ωs g hT (fun N => N a b)
        (contDiff_apply_apply ℝ a b) j).2
    exact measurable_pi_iff.mp (measurable_pi_iff.mp hq y) y'
  have hBm : ∀ j y, Measurable[gridPast j] (Bs j y) := by
    intro j y
    refine typicalImproveSteps_stopMeas hτ j (typicalImproveSteps_stopMeas hτ₂s j ?_)
    by_cases hj : k₀ ≤ j
    · simp only [hj, ↓reduceIte]
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
      refine Matrix.measurable_iff.2 fun a b => ?_
      simp only [of_apply]
      exact measurable_const.mul (hlinm a b j y)
    · simp only [hj, ↓reduceIte]
      exact measurable_const
  have hHm : ∀ κ j, Measurable[gridPast j] (Hq κ j) := by
    intro κ j
    refine typicalImproveSteps_stopMeas hτ j (typicalImproveSteps_stopMeas hτ₂s j ?_)
    by_cases hj : k₀ ≤ j
    · simp only [hj, ↓reduceIte]
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
      refine measurable_pi_iff.mpr fun y => measurable_pi_iff.mpr fun y' => ?_
      simp only [of_apply]
      cases κ.2.2
      · exact (Complex.measurable_im.comp
          (measurable_const.mul (hquadm _ _ j y y'))).div_const _
      · exact (Complex.measurable_re.comp
          (measurable_const.mul (hquadm _ _ j y y'))).div_const _
    · simp only [hj, ↓reduceIte]
      exact measurable_const
  -- the coefficients at a node of the support
  have hBsupp : ∀ ω j, j < τ ω → j < τ₂ ω → k₀ ≤ j → ∀ y, Bs j y ω =
      ((1 / bw j : ℝ) : ℂ) • (of fun a b => (z.im : ℂ) * (colProfile l z o a : ℂ) *
        lowBarrierGrid_d1 (fun q => lowBarrierGrid_fn E 𝔪 ρ
          ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q a b) (gridX g (1 / 𝔪) j ω, gridTime g j) y *
        (colProfile l z x b : ℂ)) := by
    intro ω j h1 h2 h3 y
    have hg := (hstp ω j h2).2
    ext a b
    simp only [hBs, h1, h2, h3, ↓reduceIte, of_apply, Matrix.smul_apply, smul_eq_mul,
      lowBarrierGrid_lin, hg, hcfC]
    have := hbw0 j
    push_cast
    field_simp
  have hBzero : ∀ ω j, ¬ (j < τ ω ∧ j < τ₂ ω ∧ k₀ ≤ j) → ∀ y, Bs j y ω = 0 := by
    intro ω j hc y
    simp only [hBs]
    split_ifs with h1 h2 h3
    · exact absurd ⟨h1, h2, h3⟩ hc
    · rfl
    · rfl
    · rfl
  -- the bracket caps (rows M1, M2)
  set A0 : ℝ := Cn * (3 * L₁ ^ 3) * Real.exp (0.16 - 0.01 * T₀c) / m.im with hA0
  set A1 : ℝ := 3 * Cn * Real.exp (-(0.01 * T₀c)) / m.im with hA1
  have hA00 : 0 ≤ A0 := by positivity
  have hA10 : 0 ≤ A1 := by positivity
  set ρj : ℕ → ℝ := fun j => if j = k₀ then A0 else (if T₀c < gridTime g j then
    (gridTime g (j + 1) - gridTime g j) * A1 * Real.exp (-(0.02 * (gridTime g j - T₀c)))
    else 0) with hρj
  have hρj0 : ∀ j, 0 ≤ ρj j := by
    intro j
    have := (hΔ j).1
    simp only [hρj]
    split_ifs <;> positivity
  have hper : ∀ ω j, j < n → ∀ w : Site l → ℂ,
      g.stepVarN (1 / 𝔪) j * ∑ y, ∑ p, ‖(Bs j y ω *ᵥ w) p‖ ^ 2 ≤ ρj j * ∑ p, ‖w p‖ ^ 2 ∧
      g.stepVarN (1 / 𝔪) j * ∑ y, ∑ p, ‖((Bs j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤ ρj j * ∑ p, ‖w p‖ ^ 2 := by
    intro ω j hjn w
    have hw0 : 0 ≤ ∑ p, ‖w p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hR0 : 0 ≤ ρj j * ∑ p, ‖w p‖ ^ 2 := mul_nonneg (hρj0 j) hw0
    by_cases hsup : j < τ ω ∧ j < τ₂ ω ∧ k₀ ≤ j
    swap
    · simp only [hBzero ω j hsup, zero_mulVec, conjTranspose_zero, Pi.zero_apply, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
        mul_zero]
      exact ⟨hR0, hR0⟩
    obtain ⟨h1, h2, h3⟩ := hsup
    obtain ⟨-, hbr⟩ := hnode 𝔪 h𝔪n l hl hlC E hE m hm hgap hlow n Ωs g hT δ hδ0 hδ ω j h2 o x
    obtain ⟨hr1, hr2⟩ := hbr w
    have hs0 : 0 ≤ gridTime g j := (typicalImproveSteps_time g j).1
    obtain ⟨hv0, hvle, -⟩ := typicalImproveSteps_stepVar g hγ.le j
    have hrv : 0 ≤ remVar (1 / 𝔪) (gridTime g j) := by unfold remVar; positivity
    -- the normalized rate
    set Rt : ℝ := (1 + lowBar L₁ T₀ barH (gridTime g j) ^ 2) * lowBar L₁ T₀ barU (gridTime g j) +
      lowBar L₁ T₀ barU (gridTime g j) ^ 2 / Real.exp (gridTime g j) with hRt
    have hkey : (1 / bw j) ^ 2 * (gridTime g (j + 1) - gridTime g j) * (Cn * Rt / m.im) ≤ ρj j := by
      obtain ⟨hk1, hk2⟩ := lbm_key (s' := gridTime g (j + 1)) hCn hL₁ hT₀1 hY0 hs0
        (hsmono (Nat.le_succ j)) (hΔ j).2
      by_cases hjk : j = k₀
      · have hsle : gridTime g j ≤ T₀c := by
          rw [hjk]
          exact typicalImproveSteps_nodeT0 g hT₀1 le_rfl
        have hnx : T₀c < gridTime g (j + 1) := lbm_nodeT0_gt g T₀ (by omega) (by omega)
        simp only [hρj, hjk, ↓reduceIte]
        rw [← hjk]
        exact hk1 hsle hnx
      · have hlt : k₀ < j := lt_of_le_of_ne h3 (Ne.symm hjk)
        have hsgt : T₀c < gridTime g j := lbm_nodeT0_gt g T₀ hjn.le hlt
        simp only [hρj, hjk, hsgt, ↓reduceIte]
        exact hk2 hsgt
    have hb2 : ∀ B : Site l → Matrix (Site l) (Site l) ℂ,
        remVar (1 / 𝔪) (gridTime g j) * ∑ y, ∑ p, ‖(B y *ᵥ w) p‖ ^ 2 ≤
          Cn * Rt / m.im * ∑ p, ‖w p‖ ^ 2 →
        g.stepVarN (1 / 𝔪) j * ∑ y, ∑ p, ‖((((1 / bw j : ℝ) : ℂ) • B y) *ᵥ w) p‖ ^ 2 ≤
          ρj j * ∑ p, ‖w p‖ ^ 2 := by
      intro B hB
      simp only [fun y => (lbm_smul_sum (1 / bw j) (B y) w).1, ← Finset.mul_sum]
      have hS0 : 0 ≤ ∑ y, ∑ p, ‖(B y *ᵥ w) p‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc g.stepVarN (1 / 𝔪) j * ((1 / bw j) ^ 2 * ∑ y, ∑ p, ‖(B y *ᵥ w) p‖ ^ 2)
          ≤ remVar (1 / 𝔪) (gridTime g j) * (gridTime g (j + 1) - gridTime g j) *
            ((1 / bw j) ^ 2 * ∑ y, ∑ p, ‖(B y *ᵥ w) p‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hvle (by positivity)
        _ = (1 / bw j) ^ 2 * (gridTime g (j + 1) - gridTime g j) *
            (remVar (1 / 𝔪) (gridTime g j) * ∑ y, ∑ p, ‖(B y *ᵥ w) p‖ ^ 2) := by ring
        _ ≤ (1 / bw j) ^ 2 * (gridTime g (j + 1) - gridTime g j) *
            (Cn * Rt / m.im * ∑ p, ‖w p‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hB (mul_nonneg (sq_nonneg _) (hΔ j).1)
        _ = (1 / bw j) ^ 2 * (gridTime g (j + 1) - gridTime g j) * (Cn * Rt / m.im) *
            ∑ p, ‖w p‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hkey hw0
    have hb2' : ∀ B : Site l → Matrix (Site l) (Site l) ℂ,
        remVar (1 / 𝔪) (gridTime g j) * ∑ y, ∑ p, ‖((B y)ᴴ *ᵥ w) p‖ ^ 2 ≤
          Cn * Rt / m.im * ∑ p, ‖w p‖ ^ 2 →
        g.stepVarN (1 / 𝔪) j * ∑ y, ∑ p, ‖(((((1 / bw j : ℝ) : ℂ) • B y))ᴴ *ᵥ w) p‖ ^ 2 ≤
          ρj j * ∑ p, ‖w p‖ ^ 2 := by
      intro B hB
      simp only [fun y => (lbm_smul_sum (1 / bw j) (B y) w).2, ← Finset.mul_sum]
      have hS0 : 0 ≤ ∑ y, ∑ p, ‖((B y)ᴴ *ᵥ w) p‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc g.stepVarN (1 / 𝔪) j * ((1 / bw j) ^ 2 * ∑ y, ∑ p, ‖((B y)ᴴ *ᵥ w) p‖ ^ 2)
          ≤ remVar (1 / 𝔪) (gridTime g j) * (gridTime g (j + 1) - gridTime g j) *
            ((1 / bw j) ^ 2 * ∑ y, ∑ p, ‖((B y)ᴴ *ᵥ w) p‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hvle (by positivity)
        _ = (1 / bw j) ^ 2 * (gridTime g (j + 1) - gridTime g j) *
            (remVar (1 / 𝔪) (gridTime g j) * ∑ y, ∑ p, ‖((B y)ᴴ *ᵥ w) p‖ ^ 2) := by ring
        _ ≤ (1 / bw j) ^ 2 * (gridTime g (j + 1) - gridTime g j) *
            (Cn * Rt / m.im * ∑ p, ‖w p‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hB (mul_nonneg (sq_nonneg _) (hΔ j).1)
        _ = (1 / bw j) ^ 2 * (gridTime g (j + 1) - gridTime g j) * (Cn * Rt / m.im) *
            ∑ p, ‖w p‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hkey hw0
    simp only [hBsupp ω j h1 h2 h3]
    exact ⟨hb2 _ (by simpa only [hRt, mul_div_assoc] using hr1),
      hb2' _ (by simpa only [hRt, mul_div_assoc] using hr2)⟩
  set σ2 : ℝ := A0 + A1 * (Real.exp 0.02 / 0.02) with hσ2
  have hA0pos : 0 < A0 := by positivity
  have hσ20 : 0 < σ2 := add_pos_of_pos_of_nonneg hA0pos (mul_nonneg hA10 (by positivity))
  have hρsum : ∑ j ∈ Finset.range n, ρj j ≤ σ2 := by
    have hpt : ∀ j ∈ Finset.range n, ρj j ≤ (if j = k₀ then A0 else 0) +
        (if T₀c < gridTime g j then (gridTime g (j + 1) - gridTime g j) * A1 *
          Real.exp (-(0.02 * (gridTime g j - T₀c))) else 0) := by
      intro j _
      have hnn : 0 ≤ (if T₀c < gridTime g j then (gridTime g (j + 1) - gridTime g j) * A1 *
          Real.exp (-(0.02 * (gridTime g j - T₀c))) else 0) := by
        have := (hΔ j).1
        split_ifs <;> positivity
      by_cases h1 : j = k₀
      · simp only [hρj, h1, ↓reduceIte] at hnn ⊢
        linarith only [hnn]
      · simp only [hρj, h1, ↓reduceIte, zero_add]
        exact le_rfl
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.sum_filter]
    have h1 : (if k₀ ∈ Finset.range n then A0 else 0) ≤ A0 := by
      split_ifs
      · exact le_rfl
      · exact hA00
    have h2 := lbm_tele (gridTime g) hsmono (fun j => (hΔ j).2) (a := 0.02) (c := T₀c)
      (by norm_num) n ((Finset.range n).filter fun j => T₀c < gridTime g j)
      (Finset.filter_subset _ _) (fun j hj => (Finset.mem_filter.1 hj).2)
    have e : ∑ j ∈ (Finset.range n).filter (fun j => T₀c < gridTime g j),
        (gridTime g (j + 1) - gridTime g j) * A1 * Real.exp (-(0.02 * (gridTime g j - T₀c))) =
        A1 * ∑ j ∈ (Finset.range n).filter (fun j => T₀c < gridTime g j),
          (gridTime g (j + 1) - gridTime g j) * Real.exp (-(0.02 * (gridTime g j - T₀c))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    have h3 := mul_le_mul_of_nonneg_left h2 hA10
    linarith only [h1, h3, hσ2]
  have hσ0 : 0 < Real.sqrt σ2 := Real.sqrt_pos.2 hσ20
  have hσsq : Real.sqrt σ2 ^ 2 = σ2 := Real.sq_sqrt hσ20.le
  have hcap : ∀ ω (w : Site l → ℂ), (∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j *
      ∑ y, ∑ p, ‖(Bs j y ω *ᵥ w) p‖ ^ 2 ≤ Real.sqrt σ2 ^ 2 * ∑ p, ‖w p‖ ^ 2) ∧
      (∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j *
      ∑ y, ∑ p, ‖((Bs j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤ Real.sqrt σ2 ^ 2 * ∑ p, ‖w p‖ ^ 2) := by
    intro ω w
    have hw0 : 0 ≤ ∑ p, ‖w p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hfin : (∑ j ∈ Finset.range n, ρj j) * ∑ p, ‖w p‖ ^ 2 ≤
        Real.sqrt σ2 ^ 2 * ∑ p, ‖w p‖ ^ 2 := by
      rw [hσsq]
      exact mul_le_mul_of_nonneg_right hρsum hw0
    rw [Finset.sum_mul] at hfin
    exact ⟨(Finset.sum_le_sum fun j hj => (hper ω j (Finset.mem_range.1 hj) w).1).trans hfin,
      (Finset.sum_le_sum fun j hj => (hper ω j (Finset.mem_range.1 hj) w).2).trans hfin⟩
  -- the second-order coefficients (row M5)
  set K : ℝ := C₁ * V ^ A₁ + 1 with hK
  obtain ⟨hKb1, hKb2⟩ := lbm_Kbound hV1 hC₁ hA₁
  have hcapK : ∀ a b (M : Site l → Site l → ℂ), ‖M‖ ≤ C₁ * V ^ A₁ → ∀ i ≤ (3 : ℕ),
      ‖iteratedFDeriv ℝ i (fun N : Site l → Site l → ℂ => N a b) M‖ ≤ K :=
    fun a b M hM => lbm_proj_caps a b M hM
  have hHcap : ∀ κ j ω y y', |Hq κ j ω y y'| ≤ Cb * V ^ A₂ := by
    intro κ j ω y y'
    obtain ⟨a, b, t⟩ := κ
    have hA0' : 0 ≤ Cb * V ^ A₂ := by positivity
    by_cases hsup : j < τ ω ∧ j < τ₂ ω ∧ k₀ ≤ j
    · obtain ⟨h1, h2, h3⟩ := hsup
      obtain ⟨hjn, hg⟩ := hstp ω j h2
      have hHe := (hexp 𝔪 h𝔪e l hl hlC E hE m hm hgap n Ωs g hT (fun N => N a b) K
        (contDiff_apply_apply ℝ a b) (hcapK a b) ω j hjn hg).1 y y'
      have hq : ‖cfC a b * lowBarrierGrid_quad E 𝔪 cg ρ m g (fun N => N a b) j ω y y'‖ ≤
          4 * V * (K * (C₁ * V ^ A₁)) := by
        simp only [lowBarrierGrid_quad, hg, ↓reduceIte]
        rw [norm_mul]
        exact mul_le_mul (hcf a b) hHe (norm_nonneg _) (by positivity)
      have hfin : 4 * V * (K * (C₁ * V ^ A₁)) ≤ Cb * V ^ A₂ := hKb2
      simp only [hHq, h1, h2, h3, ↓reduceIte, of_apply]
      rw [abs_div, abs_of_pos (hbw0 j)]
      refine (div_le_self (abs_nonneg _) (hbw1 j)).trans ?_
      cases t
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (Complex.abs_im_le_norm _).trans (hq.trans hfin)
      · simp only [↓reduceIte]
        exact (Complex.abs_re_le_norm _).trans (hq.trans hfin)
    · have h0 : Hq (a, b, t) j ω = 0 := by
        simp only [hHq]
        by_cases h1 : j < τ ω
        · by_cases h2 : j < τ₂ ω
          · have h3 : ¬ k₀ ≤ j := fun h3 => hsup ⟨h1, h2, h3⟩
            simp only [h1, h2, h3, ↓reduceIte]
          · simp only [h1, h2, ↓reduceIte]
        · simp only [h1, ↓reduceIte]
      rw [h0]
      simpa using hA0'
  -- the matrix tail and the step ball
  set r₁ : ℝ := 1 / Cb * V ^ (-A₂) with hr₁
  set xb : ℝ := ∑ j ∈ Finset.range n, r₁ / Real.sqrt (g.stepVarN (1 / 𝔪) j) with hxb
  have htail := lbm_tail P g hγ Bs hBm Hq hHm (σ := Real.sqrt σ2) (h := Cb * V ^ A₂)
    (r := 1 / 20) (r' := 1 / (100 * V ^ 2)) (x := xb) hσ0 (by norm_num) (by positivity)
    (fun ω w => (hcap ω w).1) (fun ω w => (hcap ω w).2) hHcap bw hbw0 hbwm
  obtain ⟨hB1, hB2⟩ := hball 𝔪 h𝔪b l hl n Ωs P g hmeshAb
  set Bb : Set (GridSpace (Site l) n Ωs) := {ω | ∃ k : Fin n,
      1 / Cb * V ^ (-A₂) ≤ ‖gridX g (1 / 𝔪) ((k : ℕ) + 1) ω - gridX g (1 / 𝔪) k ω‖ +
        (g.time k.succ - g.time k.castSucc)} with hBb
  set Bc : Set (GridSpace (Site l) n Ωs) := {ω | V ^ (-A₂ - 1) / Cb ≤
      ∑ j ∈ Finset.range n, ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3} with hBc
  set Tl : Set (GridSpace (Site l) n Ωs) := {ω | ∃ (k₀ k : ℕ)
      (F : ℕ → Matrix (Site l) (Site l) ℂ) (e : ℕ → ℝ), k₀ ≤ k ∧ k ≤ n ∧
      (∀ j, k₀ ≤ j → j < k → 0 ≤ e j ∧
        boxInd xb (drawAt ω j) * Real.sqrt (g.stepVarN (1 / 𝔪) j) =
          Real.sqrt (g.stepVarN (1 / 𝔪) j) ∧
        ‖F (j + 1) - F j - bw j • (((Real.sqrt (g.stepVarN (1 / 𝔪) j) : ℝ) : ℂ) •
            (∑ y, ((drawAt ω j y : ℝ) : ℂ) • Bs j y ω) +
          ((g.stepVarN (1 / 𝔪) j / 2 : ℝ) : ℂ) •
            lowBarrierMatrixProc_qm (fun c => Hq c j ω) (drawAt ω j))‖ ≤
          e j) ∧
      ‖F k₀‖ + bw k * (4 * (1 / 20) + 4 * (Fintype.card (Site l) : ℝ) ^ 2 *
        (1 / (100 * V ^ 2)) + ∑ j ∈ Finset.Ico k₀ k, e j / bw j) < ‖F k‖} with hTl
  -- the probability budget
  have hfinal : (gridMeasure P).real ((Tl ∪ Bb) ∪ Bc) ≤ 𝔪 ^ (-DS) := by
    have hVCL : V ≤ 𝔪 ^ (2 * CL) := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg l) hlC 2
      rw [← Real.rpow_mul_natCast h𝔪0.le] at h
      simpa [hV, mul_comm] using h
    have hσ2e : σ2 = Kσ * Real.exp (-(0.01 * T₀c)) / m.im := by
      rw [hσ2, hA0, hA1, hKσ, sub_eq_add_neg, Real.exp_add]
      ring
    have hQc : Q ≤ Real.exp (0.01 * T₀c) := by
      have h1 : Q ^ (100 / δ) ≤ m.im := (le_max_right _ _).trans hYY
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hQ0.le _) h1
        (by positivity : (0 : ℝ) ≤ δ / 100)
      rw [← Real.rpow_mul hQ0.le, show 100 / δ * (δ / 100) = (1 : ℝ) by field_simp,
        Real.rpow_one, Real.rpow_def_of_pos hY0] at h2
      have e : 0.01 * T₀c = Real.log m.im * (δ / 100) := by
        rw [hT₀c, Real.log_rpow hY0]
        ring
      rw [e]
      exact h2
    have hsm : 800 * σ2 * (2 * CL + DS + 2) * Real.log 𝔪 ≤ 1 := by
      have hK0 : 0 < 2 * CL + DS + 2 := by linarith only [hCL, hDS]
      have hl : Real.log 𝔪 / m.im ≤ 1 / cY := by
        rw [div_le_iff₀ hY0]
        calc Real.log 𝔪 ≤ m.im / cY := hlogY
          _ = 1 / cY * m.im := by ring
      have he : 0 < Real.exp (-(0.01 * T₀c)) := Real.exp_pos _
      have hQe : Q * Real.exp (-(0.01 * T₀c)) ≤ 1 := by
        have h := mul_le_mul_of_nonneg_right hQc he.le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
      calc 800 * σ2 * (2 * CL + DS + 2) * Real.log 𝔪 =
            800 * Kσ * (2 * CL + DS + 2) * Real.exp (-(0.01 * T₀c)) * (Real.log 𝔪 / m.im) := by
            rw [hσ2e]
            ring
        _ ≤ 800 * Kσ * (2 * CL + DS + 2) * Real.exp (-(0.01 * T₀c)) * (1 / cY) :=
            mul_le_mul_of_nonneg_left hl (by positivity)
        _ = Q * Real.exp (-(0.01 * T₀c)) := by rw [hQ]; ring
        _ ≤ 1 := hQe
    have hT1 : 2 * (Fintype.card (Site l) : ℝ) *
        Real.exp (-(1 / 20 : ℝ) ^ 2 / (2 * Real.sqrt σ2 ^ 2)) ≤ 𝔪 ^ (-(DS + 1)) := by
      rw [hσsq, hcard]
      exact lbm_tailexp hσ20 h𝔪2 hVCL hsm
    have hS : ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ 2 ≤ V ^ (-Ag) := by
      refine (stepVar_sum_pow_le g hγ).1.trans ?_
      have hγ1 : (1 / 𝔪) ^ 2 ≤ 1 := by
        rw [div_pow, one_pow, div_le_one (by positivity)]
        nlinarith only [h𝔪2]
      calc (1 / 𝔪) ^ 2 * g.mesh ≤ 1 * g.mesh := mul_le_mul_of_nonneg_right hγ1 hmesh0
        _ = g.mesh := one_mul _
        _ ≤ _ := hmesh
    have hT2 : (Fintype.card (Site l × Site l × Bool) : ℝ) *
        (12 * (Fintype.card (Site l) : ℝ) ^ 4 * (Cb * V ^ A₂) ^ 2 *
          (∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ 2) / (1 / (100 * V ^ 2)) ^ 2) ≤
        𝔪 ^ (-(DS + 1)) := by
      have e : (Fintype.card (Site l × Site l × Bool) : ℝ) = V * V * 2 := by
        rw [Fintype.card_prod (Site l) (Site l × Bool), Fintype.card_prod (Site l) Bool,
          Fintype.card_bool]
        push_cast
        rw [hcard]
        ring
      rw [e, hcard]
      exact lbm_chaosexp (by linarith only [h𝔪2]) h𝔪V (h𝔪24.trans h𝔪V) hDS (le_max_right _ _) hS
    have hfin4 : 4 * 𝔪 ^ (-(DS + 1)) ≤ 𝔪 ^ (-DS) := by
      have e : 𝔪 ^ (-(DS + 1)) = 𝔪 ^ (-DS) * 𝔪⁻¹ := by
        rw [show -(DS + 1) = -DS + -1 by ring, Real.rpow_add h𝔪0, Real.rpow_neg_one]
      rw [e]
      have h1 : 𝔪⁻¹ ≤ 1 / 4 := by
        rw [← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith only [h𝔪7, hCb1])
      have h2 : 0 ≤ 𝔪 ^ (-DS) := Real.rpow_nonneg h𝔪0.le _
      linarith only [mul_le_mul_of_nonneg_left h1 h2]
    calc _ ≤ (gridMeasure P).real (Tl ∪ Bb) + (gridMeasure P).real Bc :=
          measureReal_union_le _ _
      _ ≤ ((gridMeasure P).real Tl + (gridMeasure P).real Bb) + (gridMeasure P).real Bc := by
          gcongr
          exact measureReal_union_le _ _
      _ ≤ ((𝔪 ^ (-(DS + 1)) + 𝔪 ^ (-(DS + 1))) + 𝔪 ^ (-(DS + 1))) + 𝔪 ^ (-(DS + 1)) := by
          gcongr
          exact htail.trans (add_le_add hT1 hT2)
      _ = 4 * 𝔪 ^ (-(DS + 1)) := by ring
      _ ≤ _ := hfin4
  have hP : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
    unfold gridMeasure; infer_instance
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hfinal
  -- the event lies in the three bad events
  rintro ω ⟨hstart, k, hk, hsk, hcon⟩
  by_cases hBb' : ω ∈ Bb
  · exact Or.inl (Or.inr hBb')
  by_cases hBc' : ω ∈ Bc
  · exact Or.inr hBc'
  refine Or.inl (Or.inl ?_)
  have hkτ : k ≤ τ ω := hk.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hkτ₂ : k ≤ τ₂ ω := hk.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hkn : k ≤ n := hk.trans (min_le_right _ _)
  have hk₀k : k₀ < k := lbm_nodeT0_lt g hT₀1 hsk
  have hj : ∀ j, k₀ ≤ j → j < k → j < τ ω ∧ j < τ₂ ω ∧ j < n ∧
      comparisonStep_good E 𝔪 cg ρ m g ω j := by
    intro j _ hjk
    have h2 : j < τ₂ ω := lt_of_lt_of_le hjk hkτ₂
    obtain ⟨hjn, hg⟩ := hstp ω j h2
    exact ⟨lt_of_lt_of_le hjk hkτ, h2, hjn, hg⟩
  have hballj : ∀ j, j < n → ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ +
      (gridTime g (j + 1) - gridTime g j) < r₁ := by
    intro j hjn
    have et : gridTime g (j + 1) - gridTime g j =
        g.time (⟨j, hjn⟩ : Fin n).succ - g.time (⟨j, hjn⟩ : Fin n).castSucc := by
      simp only [gridTime, Fin.succ_mk, Fin.castSucc_mk]
      congr 2
      · ext; simp only; omega
      · ext; simp only; omega
    rw [et]
    exact not_le.1 fun h => hBb' ⟨⟨j, hjn⟩, h⟩
  set zbf : ℕ → ℝ := fun j => Cz * m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log m.im) ^ 6 *
    ((1 + lowBar L₁ T₀ barH (gridTime g j)) / Real.exp (gridTime g j) +
      (1 + lowBar L₁ T₀ barL (gridTime g j) ^ 2) / Real.sqrt (Real.exp (gridTime g j)))
    with hzbf
  set remf : ℕ → ℝ := fun j => K * (C₁ * V ^ A₁ *
    (‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 +
      (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ))) with hremf
  set ef : ℕ → ℝ := fun j => (gridTime g (j + 1) - gridTime g j) *
    (Cn * lowBar L₁ T₀ barU (gridTime g j) * zbf j) +
    (Fintype.card (Site l) : ℝ) ^ 2 * (4 * V * remf j) with hef
  set Fm : ℕ → Matrix (Site l) (Site l) ℂ := fun j =>
    of fun a c => cfC a c * (typData E 𝔪 ρ m g ω j).G a c with hFm
  have hzb0 : ∀ j, 0 ≤ zbf j := by
    intro j
    obtain ⟨hℓL, hℓH, -⟩ := lbm_lowBar_one (s := gridTime g j) hL₁ hT₀1
      (typicalImproveSteps_time g j).1
    exact mul_nonneg (by positivity) (add_nonneg
      (div_nonneg (by linarith only [hℓH]) (Real.exp_pos _).le)
      (div_nonneg (by positivity) (Real.sqrt_nonneg _)))
  have hrem0 : ∀ j, 0 ≤ remf j := fun j => mul_nonneg (by positivity)
    (mul_nonneg (by positivity) (add_nonneg (by positivity)
      (Real.rpow_nonneg (hΔ j).1 _)))
  have hMu : ∀ j, of (fun a b => (z.im : ℂ) * (colProfile l z o a : ℂ) *
      (typData E 𝔪 ρ m g ω j).G a b * (colProfile l z x b : ℂ)) = Fm j := by
    intro j
    ext a c
    simp only [hFm, of_apply, hcfC]
    ring
  refine ⟨k₀, k, Fm, ef, hk₀k.le, hkn, fun j hj0 hjk => ?_, ?_⟩
  · obtain ⟨h1, h2, hjn, hg⟩ := hj j hj0 hjk
    have hΔ0 := (hΔ j).1
    have hs0 : 0 ≤ gridTime g j := (typicalImproveSteps_time g j).1
    obtain ⟨-, -, hℓU⟩ := lbm_lowBar_one (s := gridTime g j) hL₁ hT₀1 hs0
    refine ⟨add_nonneg (mul_nonneg hΔ0 (mul_nonneg (mul_nonneg hCn.le
      (by linarith only [hℓU])) (hzb0 j))) (mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (hrem0 j))), ?_, ?_⟩
    · -- the draws lie in the box
      have hv0 : 0 ≤ g.stepVarN (1 / 𝔪) j := (typicalImproveSteps_stepVar g hγ.le j).1
      rcases hv0.eq_or_lt with hv | hv
      · rw [← hv, Real.sqrt_zero, mul_zero]
      · have hsv : 0 < Real.sqrt (g.stepVarN (1 / 𝔪) j) := Real.sqrt_pos.2 hv
        have hall : ∀ y, |drawAt ω j y| ≤ xb := by
          intro y
          have hy := norm_le_pi_norm (gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω) y
          have e : (gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω) y =
              Real.sqrt (g.stepVarN (1 / 𝔪) j) * drawAt ω j y := by
            rw [gridX_succ_sub g (1 / 𝔪) j hjn ω]
          rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos hsv] at hy
          have hb := hballj j hjn
          have hlt : Real.sqrt (g.stepVarN (1 / 𝔪) j) * |drawAt ω j y| < r₁ := by
            linarith only [hy, hb, hΔ0]
          have h3 : |drawAt ω j y| ≤ r₁ / Real.sqrt (g.stepVarN (1 / 𝔪) j) := by
            rw [le_div_iff₀ hsv]
            linarith only [hlt]
          refine h3.trans ?_
          rw [hxb]
          exact Finset.single_le_sum (f := fun i => r₁ / Real.sqrt (g.stepVarN (1 / 𝔪) i))
            (fun i _ => by positivity) (Finset.mem_range.2 hjn)
        have hbox : boxInd xb (drawAt ω j) = 1 := by
          unfold boxInd
          simp only [hall, implies_true, ↓reduceIte]
        rw [hbox, one_mul]
    · -- the step from the entrywise expansion
      have hballA : ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ +
          (gridTime g (j + 1) - gridTime g j) < 1 / C₁ * V ^ (-A₁) :=
        typicalImproveSteps_ballMono hV1 hC₁0 (by nlinarith only [hC₁])
          (by linarith only [hA₁]) (hballj j hjn)
      have hexpj := fun a c => (hexp 𝔪 h𝔪e l hl hlC E hE m hm hgap n Ωs g hT (fun N => N a c) K
        (contDiff_apply_apply ℝ a c) (hcapK a c) ω j hjn hg).2 hballA
      obtain ⟨hG0, hG1, -⟩ := hexpj o o
      have hΔZ := gridX_succ_sub g (1 / 𝔪) j hjn ω
      have hent : ∀ a c, ‖(typData E 𝔪 ρ m g ω (j + 1)).G a c - (typData E 𝔪 ρ m g ω j).G a c -
          ((gridTime g (j + 1) - gridTime g j : ℝ) : ℂ) * gen (1 / 𝔪) (fun q =>
            lowBarrierGrid_fn E 𝔪 ρ ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q a c)
            (gridX g (1 / 𝔪) j ω, gridTime g j) -
          (∑ y, ((Real.sqrt (g.stepVarN (1 / 𝔪) j) * drawAt ω j y : ℝ) : ℂ) *
            lowBarrierGrid_d1 (fun q => lowBarrierGrid_fn E 𝔪 ρ
              ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q a c)
              (gridX g (1 / 𝔪) j ω, gridTime g j) y) -
          ((g.stepVarN (1 / 𝔪) j / 2 : ℝ) : ℂ) * ((fun y => (drawAt ω j y : ℂ)) ⬝ᵥ
            (lowBarrierGrid_d2 (fun q => lowBarrierGrid_fn E 𝔪 ρ
              ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q a c)
              (gridX g (1 / 𝔪) j ω, gridTime g j) *ᵥ fun y => (drawAt ω j y : ℂ)) -
            (lowBarrierGrid_d2 (fun q => lowBarrierGrid_fn E 𝔪 ρ
              ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q a c)
              (gridX g (1 / 𝔪) j ω, gridTime g j)).trace)‖ ≤ remf j := by
        intro a c
        obtain ⟨-, -, hr⟩ := hexpj a c
        rw [hG0, hG1]
        have e : ∑ y, ((gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω) y : ℂ) *
            lowBarrierGrid_d1 (fun q => lowBarrierGrid_fn E 𝔪 ρ
              ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q a c)
              (gridX g (1 / 𝔪) j ω, gridTime g j) y =
            ∑ y, ((Real.sqrt (g.stepVarN (1 / 𝔪) j) * drawAt ω j y : ℝ) : ℂ) *
            lowBarrierGrid_d1 (fun q => lowBarrierGrid_fn E 𝔪 ρ
              ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q a c)
              (gridX g (1 / 𝔪) j ω, gridTime g j) y := by
          rw [hΔZ]
        rw [← e]
        exact hr
      have hBsj : ∀ y, Bs j y ω = of fun a c => cfC a c / (bw j : ℂ) *
          lowBarrierGrid_d1 (fun q => lowBarrierGrid_fn E 𝔪 ρ
            ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q a c)
            (gridX g (1 / 𝔪) j ω, gridTime g j) y := by
        intro y
        simp only [hBs, h1, h2, hj0, ↓reduceIte, lowBarrierGrid_lin, hg]
      have hHqj : (fun κ => Hq κ j ω) = fun κ => of fun y y' =>
          (if κ.2.2 then (cfC κ.1 κ.2.1 * lowBarrierGrid_d2 (fun q => lowBarrierGrid_fn E 𝔪 ρ
              ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q κ.1 κ.2.1)
              (gridX g (1 / 𝔪) j ω, gridTime g j) y y').re
            else (cfC κ.1 κ.2.1 * lowBarrierGrid_d2 (fun q => lowBarrierGrid_fn E 𝔪 ρ
              ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q κ.1 κ.2.1)
              (gridX g (1 / 𝔪) j ω, gridTime g j) y y').im) / bw j := by
        funext κ
        simp only [hHq, h1, h2, hj0, ↓reduceIte, lowBarrierGrid_quad, hg]
      simp only [hBsj]
      rw [hHqj]
      have hst := lbm_step (typData E 𝔪 ρ m g ω j).G (typData E 𝔪 ρ m g ω (j + 1)).G cfC
        (fun a c => gen (1 / 𝔪) (fun q => lowBarrierGrid_fn E 𝔪 ρ
          ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q a c) (gridX g (1 / 𝔪) j ω, gridTime g j))
        (fun a c y => lowBarrierGrid_d1 (fun q => lowBarrierGrid_fn E 𝔪 ρ
          ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q a c) (gridX g (1 / 𝔪) j ω, gridTime g j) y)
        (fun a c => lowBarrierGrid_d2 (fun q => lowBarrierGrid_fn E 𝔪 ρ
          ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q a c) (gridX g (1 / 𝔪) j ω, gridTime g j))
        (drawAt ω j) (hbw0 j) hΔ0 hcf hent
      refine hst.trans ?_
      obtain ⟨hdr, -⟩ := hnode 𝔪 h𝔪n l hl hlC E hE m hm hgap hlow n Ωs g hT δ hδ0 hδ ω j h2 o x
      have hd0 : 0 ≤ Cn * lowBar L₁ T₀ barU (gridTime g j) * zbf j :=
        mul_nonneg (mul_nonneg hCn.le (by linarith only [hℓU])) (hzb0 j)
      have hdn : ‖of fun a c => cfC a c * gen (1 / 𝔪) (fun q => lowBarrierGrid_fn E 𝔪 ρ
          ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q a c) (gridX g (1 / 𝔪) j ω, gridTime g j)‖ ≤
          Cn * lowBar L₁ T₀ barU (gridTime g j) * zbf j := by
        refine lbm_norm_le hd0 ?_
        convert hdr using 1
        ext a c
        simp only [of_apply, hcfC]
        change _ = (z.im : ℂ) * (colProfile l z o a : ℂ) * gen (1 / 𝔪) (fun q =>
          lowBarrierGrid_fn E 𝔪 ρ ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q a c)
          (gridX g (1 / 𝔪) j ω, gridTime g j) * (colProfile l z x c : ℂ)
        ring
      exact add_le_add (mul_le_mul_of_nonneg_left hdn hΔ0) le_rfl
  · -- the contact
    have hFk₀ : ‖Fm k₀‖ ≤ L₁ := by
      refine lbm_norm_le (by linarith only [hL₁]) ?_
      rw [← hMu]
      exact (lbm_mu_iff hz0 (by linarith only [hL₁]) _ _ _).1 hstart
    have hbk := hbw0 k
    have hFk : L₁ + 0.3 * bw k < ‖Fm k‖ := by
      by_contra hc
      push Not at hc
      apply hcon
      refine (lbm_mu_iff hz0 (by linarith only [hL₁, hbk]) _ _ _).2 ?_
      rw [hMu]
      exact (lbm_opNormLe_iff (by linarith only [hL₁, hbk])).2 hc
    -- the normalized error sums
    have hsplit : ∑ j ∈ Finset.Ico k₀ k, ef j / bw j =
        (∑ j ∈ Finset.Ico k₀ k, (gridTime g (j + 1) - gridTime g j) *
          (Cn * lowBar L₁ T₀ barU (gridTime g j) * zbf j) / bw j) +
        ∑ j ∈ Finset.Ico k₀ k, (Fintype.card (Site l) : ℝ) ^ 2 * (4 * V * remf j) / bw j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => add_div _ _ _
    have hD : ∑ j ∈ Finset.Ico k₀ k, (gridTime g (j + 1) - gridTime g j) *
        (Cn * lowBar L₁ T₀ barU (gridTime g j) * zbf j) / bw j ≤ 1 / 100 := by
      have hsmY := hsmall m.im ((le_max_left _ _).trans hYY)
      have hsm : m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log m.im) ^ 6 * (Cn * Cz * (4 * L₁ ^ 3 +
          (2 * Real.exp 0.97 / 0.97 + 2 * Real.exp 0.42 / 0.42))) ≤ 1 / 100 := by
        have h := mul_le_mul_of_nonneg_right hsmY hKd0.le
        rw [hKd] at h
        calc _ ≤ 1 / (100 * Kd) * Kd := h
          _ = 1 / 100 := by field_simp
      exact lbm_driftsum g hCn hCz (by positivity) (by positivity) hL₁ hT₀1 hmesh1 hkn hsm
    have hR : ∑ j ∈ Finset.Ico k₀ k, (Fintype.card (Site l) : ℝ) ^ 2 * (4 * V * remf j) / bw j ≤
        1 / 100 := by
      have hcube : ∑ j ∈ Finset.range n,
          ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 < V ^ (-A₂ - 1) / Cb :=
        not_le.1 hBc'
      have hT7 : g.time (Fin.last n) ≤ 7 * Real.log 𝔪 :=
        hT.trans (mul_le_mul_of_nonneg_right hCT hlog0.le)
      have hrs := typicalImproveSteps_remSum g hCb1 h𝔪7 h𝔪8 hT7 hmeshA2
        (fun j => ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖) (fun j => norm_nonneg _)
        hcube hkn
      have hpt : ∀ j ∈ Finset.Ico k₀ k, (Fintype.card (Site l) : ℝ) ^ 2 * (4 * V * remf j) /
          bw j ≤ Cb * V ^ A₂ * (‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 +
            (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ)) := by
        intro j _
        have hX0 : 0 ≤ ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 +
            (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ) :=
          add_nonneg (by positivity) (Real.rpow_nonneg (hΔ j).1 _)
        have hnum0 : 0 ≤ (Fintype.card (Site l) : ℝ) ^ 2 * (4 * V * remf j) :=
          mul_nonneg (by positivity) (mul_nonneg (by positivity) (hrem0 j))
        refine (div_le_self hnum0 (hbw1 j)).trans ?_
        rw [hcard, hremf]
        have e : V ^ 2 * (4 * V * (K * (C₁ * V ^ A₁ *
            (‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 +
              (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ))))) =
            4 * V * V ^ 2 * (K * (C₁ * V ^ A₁)) *
            (‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 +
              (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ)) := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right hKb1 hX0
      have hsub2 : Finset.Ico k₀ k ⊆ Finset.range k := by
        intro j hj
        exact Finset.mem_range.2 (Finset.mem_Ico.1 hj).2
      have h1 := (Finset.sum_le_sum hpt).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub2
        fun j _ _ => mul_nonneg (by positivity) (add_nonneg (by positivity)
          (Real.rpow_nonneg (hΔ j).1 _)))
      have h3 : 2 * V⁻¹ ≤ 1 / 100 := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ hV0 (by norm_num)]
        nlinarith only [h𝔪V, h𝔪24, hCb1]
      linarith only [h1, hrs, h3]
    rw [hsplit]
    have hcV : (Fintype.card (Site l) : ℝ) ^ 2 * (1 / (100 * V ^ 2)) = 1 / 100 := by
      rw [hcard]
      field_simp
    have hS := add_le_add hD hR
    have hmul := mul_le_mul_of_nonneg_left hS hbk.le
    have e4 : 4 * (1 / 20 : ℝ) + 4 * (Fintype.card (Site l) : ℝ) ^ 2 * (1 / (100 * V ^ 2)) =
        6 / 25 := by
      rw [mul_assoc, hcV]
      norm_num
    rw [mul_add, e4]
    linarith only [hFk₀, hFk, hmul, hbk]

/-- The barrier `U_b` of (13.34) for `‖p_o𝖠p_x‖`: in the window and the low
ratio, with `T₀ = Y^δ` for small `δ`, for every stopping index `τ` and sites `o, x`, outside
probability `𝔪^{−D_*}` the following do not occur together: `‖p_o𝖠p_x‖ ≤ L₁` at `k_{T₀}`; and
some node `k ≤ min(τ, τ₂, n)` with `s_k > log T₀` has `‖p_o𝖠p_x‖ > L₁ + .3U_b` at
`T = e^{s_k}` (norms in `μ`). -/
theorem lowBarrier_U (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∀ CL DS CT aρ L₁ : ℝ, 4 ≤ CL → 0 < DS → 0 < CT → CT ≤ 7 → 19 ≤ aρ → 1 ≤ L₁ →
    ∃ δ₀ Ag : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let T₀ := m.im ^ δ
    ∀ τ : GridSpace (Site l) n Ωs → ℕ, IsStopIdx 0 τ → ∀ o x : Site l,
    (gridMeasure P).real {ω |
      MuBounded l z.im 2 2 L₁ (weightedKernel l (colProfile l z o) (colProfile l z x)
        (typData E 𝔪 ρ m g ω (nodeT0 g T₀)).G) ∧
      ∃ k : ℕ, k ≤ min (min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) n ∧
        Real.log T₀ < gridTime g k ∧
        ¬ MuBounded l z.im 2 2 (L₁ + 0.3 * barU T₀ (Real.exp (gridTime g k)))
          (weightedKernel l (colProfile l z o) (colProfile l z x) (typData E 𝔪 ρ m g ω k).G)} ≤
      𝔪 ^ (-DS) :=
  lbm_U aE cg Cg haE hcg hCg

end Anderson2D.Evol
