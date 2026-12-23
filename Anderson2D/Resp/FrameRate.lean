module

public import Anderson2D.Resp.Frame
public import Anderson2D.Resp.FrameGen

/-!
# The rates of the frame functionals

(30.5) [low:E:5], (30.12) [low:E:12] and the drift of the logarithmic determinant, §30.1.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe Anderson2D.Unif

noncomputable section

namespace Anderson2D.Resp

/-! ## Euclidean sums -/

section Sums

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `v* v = ∑ |v_k|²`. -/
theorem frameRate_starDot (v : κ → ℂ) :
    star v ⬝ᵥ v = ((∑ k, ‖v k‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  exact Finset.sum_congr rfl fun k _ => by rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']

/-- `‖Mv‖² = v* (M*M) v`. -/
theorem frameRate_mulVecSq (M : Matrix κ ι ℂ) (v : ι → ℂ) :
    ((∑ k, ‖(M *ᵥ v) k‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) := by
  rw [← frameRate_starDot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

/-- `|a* b| ≤ ∑ |a_k| |b_k|`. -/
theorem frameRate_pair (a b : κ → ℂ) : ‖star a ⬝ᵥ b‖ ≤ ∑ k, ‖a k‖ * ‖b k‖ :=
  (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => by
    rw [norm_mul, Pi.star_apply, norm_star])

/-- The triangle inequality for two families with bounds in units of `N`. -/
private theorem frameRate_l2add (a b : κ → ℂ) {s t N : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hN : 0 ≤ N)
    (ha : ∑ k, ‖a k‖ ^ 2 ≤ s ^ 2 * N) (hb : ∑ k, ‖b k‖ ^ 2 ≤ t ^ 2 * N) :
    ∑ k, ‖a k + b k‖ ^ 2 ≤ (s + t) ^ 2 * N := by
  have hcs : ∑ k, ‖a k‖ * ‖b k‖ ≤ s * t * N := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (mul_nonneg hs ht) hN)
      ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
    refine (mul_le_mul ha hb (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (sq_nonneg _) hN)).trans_eq ?_
    ring
  have h : ∀ k, ‖a k + b k‖ ^ 2 ≤ ‖a k‖ ^ 2 + 2 * (‖a k‖ * ‖b k‖) + ‖b k‖ ^ 2 := fun k => by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans_eq ?_
    ring
  refine (Finset.sum_le_sum fun k _ => h k).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  nlinarith

/-- `‖∑_j A_j²v‖ ≤ τ‖v‖` for Hermitian `A_j` with `∑_j ‖A_j z‖² ≤ τ‖z‖²`. -/
private theorem frameRate_sqSum (A : ι → Matrix κ κ ℂ) (hA : ∀ j, (A j)ᴴ = A j) {τ : ℝ}
    (hτ : 0 ≤ τ) (h : ∀ z : κ → ℂ, ∑ j, ∑ k, ‖(A j *ᵥ z) k‖ ^ 2 ≤ τ * ∑ k, ‖z k‖ ^ 2)
    (v : κ → ℂ) :
    ∑ k, ‖(∑ j, A j *ᵥ (A j *ᵥ v)) k‖ ^ 2 ≤ τ ^ 2 * ∑ k, ‖v k‖ ^ 2 := by
  set w := ∑ j, A j *ᵥ (A j *ᵥ v) with hw
  set N := ∑ k, ‖w k‖ ^ 2 with hN
  set V := ∑ k, ‖v k‖ ^ 2 with hV
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e : (N : ℂ) = ∑ j, star (A j *ᵥ w) ⬝ᵥ (A j *ᵥ v) := by
    have e1 : star w ⬝ᵥ w = ∑ j, star w ⬝ᵥ (A j *ᵥ (A j *ᵥ v)) := by
      conv_lhs => arg 2; rw [hw]
      rw [dotProduct_sum]
    rw [hN, ← frameRate_starDot, e1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mulVec, hA, ← dotProduct_mulVec]
  have h1 : N ≤ ∑ p : ι × κ, ‖(A p.1 *ᵥ w) p.2‖ * ‖(A p.1 *ᵥ v) p.2‖ := by
    have h2 : ‖(N : ℂ)‖ ≤ ∑ j, ∑ k, ‖(A j *ᵥ w) k‖ * ‖(A j *ᵥ v) k‖ := by
      rw [e]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => frameRate_pair _ _)
    rw [Complex.norm_real, Real.norm_of_nonneg hN0] at h2
    rwa [Fintype.sum_prod_type]
  have h3 : N ^ 2 ≤ (τ * N) * (τ * V) := by
    refine (pow_le_pow_left₀ hN0 h1 2).trans ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact mul_le_mul (h w) (h v)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg hτ hN0)
  rcases hN0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg (sq_nonneg _) hV0
  · refine le_of_mul_le_mul_right ?_ h0
    calc N * N = N ^ 2 := (sq N).symm
      _ ≤ (τ * N) * (τ * V) := h3
      _ = τ ^ 2 * V * N := by ring

/-- The entrywise imaginary part of a matrix has at most its operator norm. -/
private theorem frameRate_imOp (M : Matrix κ κ ℂ) {t : ℝ}
    (h : ∀ v : κ → ℂ, ∑ k, ‖(M *ᵥ v) k‖ ^ 2 ≤ t ^ 2 * ∑ k, ‖v k‖ ^ 2) (v : κ → ℂ) :
    ∑ k, ‖((M.map Complex.im).map (fun s => (s : ℂ)) *ᵥ v) k‖ ^ 2 ≤
      t ^ 2 * ∑ k, ‖v k‖ ^ 2 := by
  have e : ∀ k, ((M.map Complex.im).map (fun s => (s : ℂ)) *ᵥ v) k =
      ((M *ᵥ v) k - (starRingEnd ℂ) ((M *ᵥ star v) k)) / (2 * Complex.I) := by
    intro k
    rw [eq_div_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    simp only [mulVec, dotProduct, map_sum, ← Finset.sum_sub_distrib, Finset.sum_mul,
      Matrix.map_apply, Pi.star_apply, Complex.star_def, map_mul, Complex.conj_conj]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sub_mul, Complex.sub_conj]
    push_cast
    ring
  have h2 : ∀ k, ‖((M.map Complex.im).map (fun s => (s : ℂ)) *ᵥ v) k‖ ^ 2 ≤
      (‖(M *ᵥ v) k‖ ^ 2 + ‖(M *ᵥ star v) k‖ ^ 2) / 2 := by
    intro k
    have h3 : ‖((M.map Complex.im).map (fun s => (s : ℂ)) *ᵥ v) k‖ ≤
        (‖(M *ᵥ v) k‖ + ‖(M *ᵥ star v) k‖) / 2 := by
      rw [e, norm_div, norm_mul, Complex.norm_I, Complex.norm_two, mul_one]
      refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans_eq ?_) zero_le_two
      rw [RCLike.norm_conj]
    refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
    nlinarith [sq_nonneg (‖(M *ᵥ v) k‖ - ‖(M *ᵥ star v) k‖)]
  have hs : ∑ k, ‖(star v) k‖ ^ 2 = ∑ k, ‖v k‖ ^ 2 :=
    Finset.sum_congr rfl fun k _ => by rw [Pi.star_apply, norm_star]
  refine (Finset.sum_le_sum fun k _ => h2 k).trans ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  have h4 := h (star v)
  rw [hs] at h4
  linarith [h v]

end Sums

/-! ## Weighted norms on the torus -/

section Weights

variable {l : ℕ} [NeZero l] {c : Site l → ℝ}

/-- Cauchy–Schwarz with the weights `1/c`. -/
private theorem frameRate_cs (hc : ∀ x, 0 < c x) (f g : Site l → ℝ) :
    (∑ x, f x * g x / c x) ^ 2 ≤ (∑ x, f x ^ 2 / c x) * ∑ x, g x ^ 2 / c x := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun x _ => div_nonneg (sq_nonneg _) (hc x).le)
    (fun x _ => div_nonneg (sq_nonneg _) (hc x).le) fun x _ => le_of_eq ?_
  ring

/-- `∑_x |∑_i P_xi Q_xi|²/c_x ≤ ab` from the row square sums of `P` and `Q`. -/
private theorem frameRate_mixed {ι : Type*} [Fintype ι] (hc : ∀ x, 0 < c x)
    (P Q : Site l → ι → ℂ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hP : ∑ x, (∑ i, ‖P x i‖ ^ 2) ^ 2 / c x ≤ a ^ 2)
    (hQ : ∑ x, (∑ i, ‖Q x i‖ ^ 2) ^ 2 / c x ≤ b ^ 2) :
    ∑ x, ‖∑ i, P x i * Q x i‖ ^ 2 / c x ≤ a * b := by
  have h1 : ∀ x, ‖∑ i, P x i * Q x i‖ ^ 2 ≤ (∑ i, ‖P x i‖ ^ 2) * ∑ i, ‖Q x i‖ ^ 2 := by
    intro x
    have h2 : ‖∑ i, P x i * Q x i‖ ≤ ∑ i, ‖P x i‖ * ‖Q x i‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _)
    exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  refine (Finset.sum_le_sum fun x _ => div_le_div_of_nonneg_right (h1 x) (hc x).le).trans ?_
  have h3 := frameRate_cs hc (fun x => ∑ i, ‖P x i‖ ^ 2) (fun x => ∑ i, ‖Q x i‖ ^ 2)
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg ha hb) (h3.trans ?_)
  rw [mul_pow]
  exact mul_le_mul hP hQ (Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hc x).le)
    (sq_nonneg _)

/-- The triangle inequality in `ℓ²(1/c)` for `∑_i |u_i|²`. -/
private theorem frameRate_tri {ι : Type*} [Fintype ι] (hc : ∀ x, 0 < c x) (u : Site l → ι → ℂ)
    (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (hu : ∀ i, ∑ x, ‖u x i‖ ^ 4 / c x ≤ b i ^ 2) :
    ∑ x, (∑ i, ‖u x i‖ ^ 2) ^ 2 / c x ≤ (∑ i, b i) ^ 2 := by
  have h1 : ∀ i j, ∑ x, ‖u x i‖ ^ 2 * ‖u x j‖ ^ 2 / c x ≤ b i * b j := by
    intro i j
    have h := frameRate_cs hc (fun x => ‖u x i‖ ^ 2) (fun x => ‖u x j‖ ^ 2)
    have e : ∀ k, ∑ x, (‖u x k‖ ^ 2) ^ 2 / c x = ∑ x, ‖u x k‖ ^ 4 / c x := fun k =>
      Finset.sum_congr rfl fun x _ => by rw [← pow_mul]
    rw [e, e] at h
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (hb i) (hb j)) (h.trans ?_)
    rw [mul_pow]
    exact mul_le_mul (hu i) (hu j)
      (Finset.sum_nonneg fun x _ => div_nonneg (pow_nonneg (norm_nonneg _) _) (hc x).le)
      (sq_nonneg _)
  have e : ∑ x, (∑ i, ‖u x i‖ ^ 2) ^ 2 / c x =
      ∑ i, ∑ j, ∑ x, ‖u x i‖ ^ 2 * ‖u x j‖ ^ 2 / c x := by
    calc _ = ∑ x, ∑ i, ∑ j, ‖u x i‖ ^ 2 * ‖u x j‖ ^ 2 / c x :=
          Finset.sum_congr rfl fun x _ => by
            rw [sq, Finset.sum_mul_sum, Finset.sum_div]
            simp only [Finset.sum_div]
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [e, sq, Finset.sum_mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j

/-- `‖u‖⁴_{4,c} = ∑ |u_x|⁴/c_x`. -/
theorem frameRate_four (hc : ∀ x, 0 < c x) (u : Site l → ℂ) :
    wNorm 4 c u ^ 4 = ∑ x, ‖u x‖ ^ 4 / c x := by
  have e : ∑ x, c x ^ (1 - 4 / 2 : ℝ) * ‖u x‖ ^ (4 : ℝ) = ∑ x, ‖u x‖ ^ 4 / c x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show (1 - 4 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, div_eq_inv_mul,
      Real.rpow_ofNat]
  rw [wNorm, e, show (1 / 4 : ℝ) = (((4 : ℕ) : ℝ))⁻¹ by norm_num]
  exact Real.rpow_inv_natCast_pow
    (Finset.sum_nonneg fun x _ => div_nonneg (pow_nonneg (norm_nonneg _) _) (hc x).le)
    four_ne_zero

/-- The norm `‖·‖_{p,c}` is nonnegative for positive weights. -/
theorem frameRate_wNorm0 (hc : ∀ x, 0 < c x) (p : ℝ) (u : Site l → ℂ) :
    0 ≤ wNorm p c u :=
  Real.rpow_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (Real.rpow_nonneg (hc x).le _)
    (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- Hölder's inequality for the norms `‖·‖_{4/3,c}` and `‖·‖_{4,c}`. -/
theorem frameRate_holder (hc : ∀ x, 0 < c x) (v u : Site l → ℂ) :
    ∑ x, ‖v x‖ * ‖u x‖ ≤ wNorm (4 / 3) c v * wNorm 4 c u := by
  have hpq : (4 / 3 : ℝ).HolderConjugate 4 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (f := fun x => c x ^ (1 / 4 : ℝ) * ‖v x‖) (g := fun x => c x ^ (-(1 / 4) : ℝ) * ‖u x‖)
    (fun x _ => mul_nonneg (Real.rpow_nonneg (hc x).le _) (norm_nonneg _))
    (fun x _ => mul_nonneg (Real.rpow_nonneg (hc x).le _) (norm_nonneg _))
  have e1 : ∀ x, c x ^ (1 / 4 : ℝ) * ‖v x‖ * (c x ^ (-(1 / 4) : ℝ) * ‖u x‖) =
      ‖v x‖ * ‖u x‖ := by
    intro x
    rw [mul_mul_mul_comm, ← Real.rpow_add (hc x), add_neg_cancel, Real.rpow_zero, one_mul]
  have e2 : ∀ x, (c x ^ (1 / 4 : ℝ) * ‖v x‖) ^ (4 / 3 : ℝ) =
      c x ^ (1 - (4 / 3) / 2 : ℝ) * ‖v x‖ ^ (4 / 3 : ℝ) := by
    intro x
    rw [Real.mul_rpow (Real.rpow_nonneg (hc x).le _) (norm_nonneg _), ← Real.rpow_mul (hc x).le]
    norm_num
  have e3 : ∀ x, (c x ^ (-(1 / 4) : ℝ) * ‖u x‖) ^ (4 : ℝ) =
      c x ^ (1 - 4 / 2 : ℝ) * ‖u x‖ ^ (4 : ℝ) := by
    intro x
    rw [Real.mul_rpow (Real.rpow_nonneg (hc x).le _) (norm_nonneg _), ← Real.rpow_mul (hc x).le]
    norm_num
  simp only [e1, e2, e3] at h
  exact h

/-- `‖Cg‖_{4,c} ≤ 𝒜‖g‖₂` from `C − C* = 2iCC*` and `‖Cx‖_{4,c} ≤ 𝒜²‖x‖_{4/3,c}`. -/
private theorem frameRate_dualC (hc : ∀ x, 0 < c x) {C : Matrix (Site l) (Site l) ℂ} {A : ℝ}
    (hA : 0 ≤ A) (hskew : C - Cᴴ = (2 * Complex.I) • (C * Cᴴ))
    (h43 : ∀ x, wNorm 4 c (C *ᵥ x) ≤ A ^ 2 * wNorm (4 / 3) c x) (g : Site l → ℂ) :
    ∑ x, ‖(C *ᵥ g) x‖ ^ 4 / c x ≤ A ^ 4 * (∑ x, ‖g x‖ ^ 2) ^ 2 := by
  have hCH : ∀ v, ∑ x, ‖(Cᴴ *ᵥ v) x‖ ^ 2 ≤ (A * wNorm (4 / 3) c v) ^ 2 := by
    intro v
    obtain ⟨z, hz⟩ : ∃ z, z = star v ⬝ᵥ (C *ᵥ v) := ⟨_, rfl⟩
    have h1 : ((∑ x, ‖(Cᴴ *ᵥ v) x‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ ((C * Cᴴ) *ᵥ v) := by
      rw [frameRate_mulVecSq, conjTranspose_conjTranspose]
    have h2 : star v ⬝ᵥ (Cᴴ *ᵥ v) = star z := by
      rw [hz, ← star_dotProduct, star_mulVec, ← dotProduct_mulVec]
    have h3 : (2 * Complex.I) * ((∑ x, ‖(Cᴴ *ᵥ v) x‖ ^ 2 : ℝ) : ℂ) = z - star z := by
      rw [h1, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec, ← hskew, sub_mulVec,
        dotProduct_sub, h2, hz]
    have h4 : ∑ x, ‖(Cᴴ *ᵥ v) x‖ ^ 2 = z.im := by
      have h := congrArg Complex.im h3
      rw [Complex.star_def, Complex.sub_conj] at h
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat] at h
      linarith
    have h5 : z.im ≤ wNorm (4 / 3) c v * wNorm 4 c (C *ᵥ v) := by
      refine (Complex.im_le_norm z).trans ?_
      rw [hz]
      exact (frameRate_pair _ _).trans (frameRate_holder hc _ _)
    have h6 := mul_le_mul_of_nonneg_left (h43 v) (frameRate_wNorm0 hc (4 / 3) v)
    rw [h4]
    calc z.im ≤ wNorm (4 / 3) c v * (A ^ 2 * wNorm (4 / 3) c v) := h5.trans h6
      _ = (A * wNorm (4 / 3) c v) ^ 2 := by ring
  obtain ⟨u, hu⟩ : ∃ u, u = C *ᵥ g := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = wNorm 4 c u := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := hw ▸ frameRate_wNorm0 hc 4 u
  have hF : w ^ 4 = ∑ x, ‖u x‖ ^ 4 / c x := hw ▸ frameRate_four hc u
  obtain ⟨v, hv⟩ : ∃ v : Site l → ℂ, v = fun x => ((‖u x‖ ^ 2 / c x : ℝ) : ℂ) * u x :=
    ⟨_, rfl⟩
  have h1 : star v ⬝ᵥ u = ((w ^ 4 : ℝ) : ℂ) := by
    rw [hF, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.star_apply, hv]
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [mul_assoc, Complex.conj_mul']
    push_cast
    ring
  have h2 : star v ⬝ᵥ u = star (Cᴴ *ᵥ v) ⬝ᵥ g := by
    rw [hu, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (∑ x, ‖g x‖ ^ 2) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hs2 : s ^ 2 = ∑ x, ‖g x‖ ^ 2 := by
    rw [hs, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hv43 : wNorm (4 / 3) c v = w ^ 3 := by
    have e : ∀ x, c x ^ (1 - (4 / 3) / 2 : ℝ) * ‖v x‖ ^ (4 / 3 : ℝ) = ‖u x‖ ^ 4 / c x := by
      intro x
      have hnv : ‖v x‖ = ‖u x‖ ^ 3 / c x := by
        rw [hv]
        simp only [norm_mul, Complex.norm_real]
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hc x).le)]
        ring
      have h3 : (‖u x‖ ^ 3) ^ (4 / 3 : ℝ) = ‖u x‖ ^ 4 := by
        rw [← Real.rpow_natCast ‖u x‖ 3, ← Real.rpow_mul (norm_nonneg _),
          show ((3 : ℕ) : ℝ) * (4 / 3) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h4 : c x ^ (4 / 3 : ℝ) = c x ^ (1 - (4 / 3) / 2 : ℝ) * c x := by
        rw [show (4 / 3 : ℝ) = (1 - (4 / 3) / 2) + 1 by norm_num, Real.rpow_add (hc x),
          Real.rpow_one]
        norm_num
      have h5 : (c x) ^ (1 - (4 / 3) / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (hc x) _).ne'
      rw [hnv, Real.div_rpow (pow_nonneg (norm_nonneg _) _) (hc x).le, h3, h4, ← mul_div_assoc,
        mul_div_mul_left _ _ h5]
    rw [wNorm, Finset.sum_congr rfl fun x _ => e x, ← hF, ← Real.rpow_natCast w 4,
      ← Real.rpow_mul hw0, show ((4 : ℕ) : ℝ) * (1 / (4 / 3)) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have h6 : w ^ 4 ≤ (A * w ^ 3) * s := by
    have h7 : w ^ 4 ≤ ∑ x, ‖(Cᴴ *ᵥ v) x‖ * ‖g x‖ := by
      have h := frameRate_pair (Cᴴ *ᵥ v) g
      rw [← h2, h1, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hw0 _)] at h
      exact h
    have h8 : ∑ x, ‖(Cᴴ *ᵥ v) x‖ * ‖g x‖ ≤ (A * w ^ 3) * s := by
      refine le_of_pow_le_pow_left₀ two_ne_zero
        (mul_nonneg (mul_nonneg hA (pow_nonneg hw0 _)) hs0)
        ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
      rw [mul_pow (A * w ^ 3), hs2, ← hv43]
      exact mul_le_mul_of_nonneg_right (hCH v) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact h7.trans h8
  have h9 : w ≤ A * s := by
    rcases hw0.eq_or_lt with h0 | h0
    · rw [← h0]
      exact mul_nonneg hA hs0
    · refine le_of_mul_le_mul_right ?_ (pow_pos h0 3)
      calc w * w ^ 3 = w ^ 4 := by ring
        _ ≤ (A * w ^ 3) * s := h6
        _ = A * s * w ^ 3 := by ring
  rw [← hu, ← hF, ← hs2]
  exact (pow_le_pow_left₀ hw0 h9 4).trans_eq (by ring)

end Weights

/-! ## The noise at a frozen state with `‖Q‖ ≤ 1/8` -/

section State

variable {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}

private theorem frameRate_yPos (hd : StatePt H E d) (a : Site l) : 0 < d.y a :=
  hd.2.2.2.1.2.2 a

/-- The masses `c_x` of a frozen state are positive. -/
theorem frameRate_massPos (hd : StatePt H E d) (a : Site l) : 0 < d.mass a :=
  mul_pos (div_pos hd.2.2.1 hd.2.1) (pow_pos (frameRate_yPos hd a) 2)

private theorem frameRate_symm (hd : StatePt H E d) (a b : Site l) : d.G b a = d.G a b := by
  obtain ⟨hH, -, -, hroot, hG⟩ := hd
  rw [hG]
  exact root_resolvent_symm hH.1 hH.2 hroot.1 a b

/-- At `‖Q‖ ≤ 1/8` the resolvent `(I − Q)⁻¹` exists and has norm at most `8/7`. -/
private theorem frameRate_res {Q : Matrix (Site l) (Site l) ℂ} (hQ : OpNormLe Q (1 / 8)) :
    IsUnit (1 - Q).det ∧ OpNormLe (1 - Q)⁻¹ (8 / 7) := by
  have hnorm : ∀ u : Site l → ℂ, ‖WithLp.toLp 2 (Q *ᵥ u)‖ ≤ 1 / 8 * ‖WithLp.toLp 2 u‖ := by
    intro u
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact hQ u
  have hsolve : ∀ u v : Site l → ℂ, u - Q *ᵥ u = v →
      ‖WithLp.toLp 2 u‖ ≤ 8 / 7 * ‖WithLp.toLp 2 v‖ := by
    intro u v h
    have h1 : WithLp.toLp 2 u = WithLp.toLp 2 v + WithLp.toLp 2 (Q *ᵥ u) := by
      rw [← WithLp.toLp_add, ← h, sub_add_cancel]
    have h2 := norm_add_le (WithLp.toLp 2 v) (WithLp.toLp 2 (Q *ᵥ u))
    rw [← h1] at h2
    have h3 := hnorm u
    linarith
  have hdet : IsUnit (1 - Q).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    rw [sub_mulVec, one_mulVec] at hu
    have h := hsolve u 0 hu
    rw [WithLp.toLp_zero, norm_zero, mul_zero] at h
    exact hu0 ((WithLp.toLp_eq_zero 2).mp (norm_le_zero_iff.mp h))
  refine ⟨hdet, fun v => ?_⟩
  have h1 : (1 - Q)⁻¹ *ᵥ v - Q *ᵥ ((1 - Q)⁻¹ *ᵥ v) = v := by
    have h : (1 - Q) *ᵥ ((1 - Q)⁻¹ *ᵥ v) = v := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    rwa [sub_mulVec, one_mulVec] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (hsolve _ v h1) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  exact h2

/-- `Z(j)_a = δ_aj/(√β y_a)` and `ξ(j)_a = M_aj/(√β y_a)` with `M = (I − Q)⁻¹`. -/
private theorem frameRate_xi (hd : StatePt H E d) (hdet : IsUnit (1 - analyticQ d.G d.β).det) :
    (∀ j a, d.Zdir j a =
      (1 : Matrix (Site l) (Site l) ℂ) a j / ((Real.sqrt d.β * d.y a : ℝ) : ℂ)) ∧
    ∀ j a, d.ξ j a =
      (1 - analyticQ d.G d.β)⁻¹ a j / ((Real.sqrt d.β * d.y a : ℝ) : ℂ) := by
  have hm : 0 < d.m := hd.2.1
  have hβ : 0 < d.β := hd.2.2.1
  have hy := frameRate_yPos hd
  have hy0 : ∀ a, (d.y a : ℂ) ≠ 0 := fun a => Complex.ofReal_ne_zero.mpr (hy a).ne'
  have hsq : ∀ a, Real.sqrt (d.m * d.mass a) = Real.sqrt d.β * d.y a := fun a => by
    have e : d.m * d.mass a = d.β * d.y a ^ 2 := by
      rw [RespData.mass, RespData.h]
      field_simp
    rw [e, Real.sqrt_mul hβ.le, Real.sqrt_sq (hy a).le]
  have hZ : ∀ j a, d.Zdir j a =
      (1 : Matrix (Site l) (Site l) ℂ) a j / ((Real.sqrt d.β * d.y a : ℝ) : ℂ) := fun j a => by
    rw [RespData.Zdir, Matrix.one_apply]
    split_ifs with h
    · subst h
      rw [hsq]
      push_cast
      ring
    · simp
  refine ⟨hZ, fun j a => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, M = (1 - analyticQ d.G d.β)⁻¹ := ⟨_, rfl⟩
  have hQM : (1 - analyticQ d.G d.β) * M = 1 := by rw [hM]; exact mul_nonsing_inv _ hdet
  have hD : diagonal (fun a => (d.y a : ℂ)) * diagonal (fun a => (d.y a : ℂ)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    exact mul_inv_cancel₀ (hy0 a)
  have hD' : diagonal (fun a => (d.y a : ℂ)⁻¹) * diagonal (fun a => (d.y a : ℂ)) = 1 :=
    mul_eq_one_comm.mp hD
  have hQd : d.Qd = diagonal (fun a => (d.y a : ℂ)⁻¹) * analyticQ d.G d.β *
      diagonal (fun a => (d.y a : ℂ)) := by
    ext x z
    rw [mul_diagonal, diagonal_mul]
    simp only [RespData.Qd, analyticQ, of_apply]
    push_cast
    ring
  have hinv : (1 - d.Qd) * (diagonal (fun a => (d.y a : ℂ)⁻¹) * M *
      diagonal (fun a => (d.y a : ℂ))) = 1 := by
    have e : 1 - d.Qd = diagonal (fun a => (d.y a : ℂ)⁻¹) * (1 - analyticQ d.G d.β) *
        diagonal (fun a => (d.y a : ℂ)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hD', hQd]
    rw [e]
    calc _ = diagonal (fun a => (d.y a : ℂ)⁻¹) * ((1 - analyticQ d.G d.β) *
          (diagonal (fun a => (d.y a : ℂ)) * diagonal (fun a => (d.y a : ℂ)⁻¹)) * M) *
          diagonal (fun a => (d.y a : ℂ)) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD, Matrix.mul_one, hQM, Matrix.mul_one, hD']
  have hS : d.S = diagonal (fun a => (d.y a : ℂ)⁻¹) * M * diagonal (fun a => (d.y a : ℂ)) := by
    rw [RespData.S]
    exact Matrix.inv_eq_right_inv hinv
  have e : d.ξ j a = ∑ b, d.S a b * d.Zdir j b := rfl
  rw [e, Finset.sum_eq_single j, ← hM]
  · rw [hZ, Matrix.one_apply_eq, hS, mul_diagonal, diagonal_mul]
    have := hy0 a
    have := hy0 j
    push_cast
    field_simp
  · intro b _ hb
    rw [hZ, Matrix.one_apply_ne hb, zero_div, mul_zero]
  · simp

/-- `M − I` and `M = (I − Q)⁻¹` are symmetric. -/
private theorem frameRate_Msym (hd : StatePt H E d) :
    ((1 - analyticQ d.G d.β)⁻¹)ᵀ = (1 - analyticQ d.G d.β)⁻¹ := by
  have hQsym : (analyticQ d.G d.β)ᵀ = analyticQ d.G d.β := by
    ext a b
    simp only [transpose_apply, analyticQ, of_apply, frameRate_symm hd a b]
  rw [transpose_nonsing_inv, transpose_sub, transpose_one, hQsym]

private theorem frameRate_nsqXi (hd : StatePt H E d) (a : Site l) (w : ℂ) :
    ‖w / ((Real.sqrt d.β * d.y a : ℝ) : ℂ)‖ ^ 2 = ‖w‖ ^ 2 / d.mass a / d.m := by
  have hm : 0 < d.m := hd.2.1
  have hβ : 0 < d.β := hd.2.2.1
  have hmc : d.β * d.y a ^ 2 = d.mass a * d.m := by
    rw [RespData.mass, RespData.h]
    field_simp
  rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt hβ.le, hmc, div_div]

/-- The noise covariance: `∑_j |∑_z ξ_j(z)g_z|² ≤ (64/49)𝔪⁻¹∑_z |g_z|²/c_z`. -/
private theorem frameRate_cov (hd : StatePt H E d) (hQ : OpNormLe (analyticQ d.G d.β) (1 / 8))
    (g : Site l → ℂ) :
    ∑ j, ‖∑ z, d.ξ j z * g z‖ ^ 2 ≤ 64 / 49 / d.m * ∑ z, ‖g z‖ ^ 2 / d.mass z := by
  obtain ⟨hdet, hM⟩ := frameRate_res hQ
  obtain ⟨-, hξ⟩ := frameRate_xi hd hdet
  have hMsym := frameRate_Msym hd
  obtain ⟨f, hf⟩ : ∃ f : Site l → ℂ,
      f = fun z => g z / ((Real.sqrt d.β * d.y z : ℝ) : ℂ) := ⟨_, rfl⟩
  have h1 : ∀ j, ∑ z, d.ξ j z * g z = ((1 - analyticQ d.G d.β)⁻¹ *ᵥ f) j := by
    intro j
    refine Finset.sum_congr rfl fun z _ => ?_
    have e : (1 - analyticQ d.G d.β)⁻¹ j z = (1 - analyticQ d.G d.β)⁻¹ z j := by
      conv_lhs => rw [← hMsym]
      rfl
    change _ = (1 - analyticQ d.G d.β)⁻¹ j z * f z
    rw [hξ, e, hf]
    ring
  simp_rw [h1]
  refine (hM f).trans_eq ?_
  have h2 : ∀ z, ‖f z‖ ^ 2 = ‖g z‖ ^ 2 / d.mass z / d.m := fun z => by
    rw [hf]
    exact frameRate_nsqXi hd z (g z)
  simp only [h2, ← Finset.sum_div]
  ring

/-- `D_za = 𝔪|G_za|²/(y_z y_a)`. -/
private theorem frameRate_Dval (hd : StatePt H E d) (z a : Site l) :
    d.D z a = d.m * ‖d.G z a‖ ^ 2 / (d.y z * d.y a) := by
  have hm : 0 < d.m := hd.2.1
  have hβ : 0 < d.β := hd.2.2.1
  have hy := frameRate_yPos hd
  have hC : ‖d.C z a‖ ^ 2 = d.β ^ 2 * d.y z * d.y a * ‖d.G z a‖ ^ 2 := by
    simp only [RespData.C, of_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hy z).le, Real.sq_sqrt (hy a).le]
    ring
  rw [RespData.D, hC, RespData.mass, RespData.mass, RespData.h]
  have := (hy z).ne'
  have := (hy a).ne'
  field_simp

/-- The noise error: `∑_j |ξ_j(z) − Z_j(z)|² ≤ (64/49)J/𝔪`. -/
private theorem frameRate_err (hd : StatePt H E d) (hQ : OpNormLe (analyticQ d.G d.β) (1 / 8))
    {J : ℝ} (hJ : ∀ a, ∑ b, d.mass b * d.D a b ^ 2 ≤ J) (z : Site l) :
    ∑ j, ‖d.ξ j z - d.Zdir j z‖ ^ 2 ≤ 64 / 49 / d.m * J := by
  have hm : 0 < d.m := hd.2.1
  have hβ : 0 < d.β := hd.2.2.1
  have hy := frameRate_yPos hd
  obtain ⟨hdet, hM⟩ := frameRate_res hQ
  obtain ⟨hZ, hξ⟩ := frameRate_xi hd hdet
  have hMsym := frameRate_Msym hd
  obtain ⟨M, hMd⟩ : ∃ M, M = (1 - analyticQ d.G d.β)⁻¹ := ⟨_, rfl⟩
  rw [← hMd] at hξ hM hMsym
  have hMQ : M - 1 = M * analyticQ d.G d.β := by
    have h : M * (1 - analyticQ d.G d.β) = 1 := by rw [hMd]; exact nonsing_inv_mul _ hdet
    rw [Matrix.mul_sub, Matrix.mul_one] at h
    rw [← h]
    abel
  have h1 : ∀ j, ‖d.ξ j z - d.Zdir j z‖ ^ 2 = ‖(M - 1) j z‖ ^ 2 / (d.β * d.y z ^ 2) := by
    intro j
    have e : (M - 1) z j = (M - 1) j z := by
      have h : (M - 1)ᵀ = M - 1 := by rw [transpose_sub, transpose_one, hMsym]
      conv_lhs => rw [← h]
      rfl
    rw [hξ, hZ, ← sub_div, ← Matrix.sub_apply, e, norm_div, div_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hβ.le]
  have h2 : ∑ j, ‖(M - 1) j z‖ ^ 2 ≤ (8 / 7) ^ 2 * ∑ a, ‖analyticQ d.G d.β a z‖ ^ 2 := by
    have e : ∀ j, (M - 1) j z = (M *ᵥ fun a => analyticQ d.G d.β a z) j := fun j => by
      rw [hMQ]
      rfl
    simp only [e]
    exact hM _
  have h3 : ∑ a, ‖analyticQ d.G d.β a z‖ ^ 2 / (d.β * d.y z ^ 2) =
      (∑ a, d.mass a * d.D z a ^ 2) / d.m := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : ‖analyticQ d.G d.β a z‖ ^ 2 = d.β ^ 2 * ‖d.G z a‖ ^ 4 := by
      rw [analyticQ, of_apply, frameRate_symm hd z a, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hβ.le]
      ring
    rw [e, frameRate_Dval hd, RespData.mass, RespData.h]
    have := (hy z).ne'
    have := (hy a).ne'
    field_simp
  calc ∑ j, ‖d.ξ j z - d.Zdir j z‖ ^ 2 = (∑ j, ‖(M - 1) j z‖ ^ 2) / (d.β * d.y z ^ 2) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => h1 j
    _ ≤ ((8 / 7) ^ 2 * ∑ a, ‖analyticQ d.G d.β a z‖ ^ 2) / (d.β * d.y z ^ 2) :=
        div_le_div_of_nonneg_right h2 (mul_nonneg hβ.le (sq_nonneg _))
    _ = 64 / 49 * ((∑ a, d.mass a * d.D z a ^ 2) / d.m) := by
        rw [mul_div_assoc, Finset.sum_div, h3]
        norm_num
    _ ≤ 64 / 49 * (J / d.m) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hJ z) hm.le) (by norm_num)
    _ = 64 / 49 / d.m * J := by ring

/-- The Markov structure (5.11) at `q = 1/8`. -/
private theorem frameRate_markov (hd : StatePt H E d)
    (hQ : OpNormLe (analyticQ d.G d.β) (1 / 8)) :
    d.Cᵀ = d.C ∧ d.C - d.Cᴴ = (2 * Complex.I) • (d.C * d.Cᴴ) ∧
      (∀ a, ∑ b, d.mass b * d.D a b = 1) ∧
      ∀ f : Site l → ℂ, ∑ a, d.mass a * ‖(d.Qd *ᵥ f) a‖ ^ 2 ≤
        (1 / 8) ^ 2 * ∑ a, d.mass a * ‖f a‖ ^ 2 := by
  have h := resp_markov hd.1.1 hd.1.2 d hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2
    (q := 1 / 8) ⟨by norm_num, by norm_num⟩ hQ
  exact ⟨h.1, h.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

/-- The bare noise `C[Z_j]W` has row square sum at most `∑ l_j²/c_j`. -/
private theorem frameRate_bare (hd : StatePt H E d) (hQ : OpNormLe (analyticQ d.G d.β) (1 / 8))
    {n : ℕ} (W : Matrix (Site l) (Fin n) ℂ) :
    ∑ x, (∑ p : Site l × Fin n, ‖∑ a, d.C x a * d.Zdir p.1 a * W a p.2‖ ^ 2) ^ 2 / d.mass x ≤
      ∑ j, (∑ k, ‖W j k‖ ^ 2) ^ 2 / d.mass j := by
  obtain ⟨hCs, -, hsum, -⟩ := frameRate_markov hd hQ
  have hc := frameRate_massPos hd
  have hm : 0 < d.m := hd.2.1
  have hD0 : ∀ a b, 0 ≤ d.D a b := fun a b =>
    div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hm.le (hc a).le) (hc b).le)
  have hDs : ∀ a b, d.D a b = d.D b a := by
    intro a b
    have e : d.C a b = d.C b a := by
      conv_lhs => rw [← hCs]
      rfl
    rw [RespData.D, RespData.D, e]
    ring
  have hterm : ∀ x j k, ‖∑ a, d.C x a * d.Zdir j a * W a k‖ ^ 2 =
      d.mass x * d.D x j * ‖W j k‖ ^ 2 := by
    intro x j k
    have e : ∑ a, d.C x a * d.Zdir j a * W a k =
        d.C x j * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) * W j k := by
      rw [Finset.sum_eq_single j]
      · rw [RespData.Zdir, ite_eq_left rfl]
      · intro a _ ha
        rw [RespData.Zdir, ite_eq_right ha, mul_zero, zero_mul]
      · simp
    rw [e, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      div_pow, one_pow, Real.sq_sqrt (mul_pos hm (hc j)).le, RespData.D]
    have := (hc x).ne'
    have := (hc j).ne'
    have := hm.ne'
    field_simp
  obtain ⟨L, hL⟩ : ∃ L : Site l → ℝ, L = fun j => ∑ k, ‖W j k‖ ^ 2 := ⟨_, rfl⟩
  have hL0 : ∀ j, 0 ≤ L j := fun j => by
    rw [hL]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsumP : ∀ x, ∑ p : Site l × Fin n, ‖∑ a, d.C x a * d.Zdir p.1 a * W a p.2‖ ^ 2 =
      d.mass x * ∑ j, d.mass j * d.D x j * (L j / d.mass j) := by
    intro x
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hterm, ← Finset.mul_sum, hL]
    have := (hc j).ne'
    field_simp
  have hjen : ∀ x, (∑ j, d.mass j * d.D x j * (L j / d.mass j)) ^ 2 ≤
      ∑ j, d.mass j * d.D x j * (L j / d.mass j) ^ 2 := by
    intro x
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun j => d.mass j * d.D x j * (L j / d.mass j))
      (f := fun j => d.mass j * d.D x j)
      (g := fun j => d.mass j * d.D x j * (L j / d.mass j) ^ 2)
      (fun j _ => mul_nonneg (hc j).le (hD0 x j))
      (fun j _ => mul_nonneg (mul_nonneg (hc j).le (hD0 x j)) (sq_nonneg _))
      (fun j _ => le_of_eq (by ring))
    rwa [hsum x, one_mul] at h
  have h1 : ∀ x, (∑ p : Site l × Fin n,
      ‖∑ a, d.C x a * d.Zdir p.1 a * W a p.2‖ ^ 2) ^ 2 / d.mass x ≤
      ∑ j, d.mass x * d.D x j * (d.mass j * (L j / d.mass j) ^ 2) := by
    intro x
    have e : (d.mass x * ∑ j, d.mass j * d.D x j * (L j / d.mass j)) ^ 2 / d.mass x =
        d.mass x * (∑ j, d.mass j * d.D x j * (L j / d.mass j)) ^ 2 := by
      have := (hc x).ne'
      field_simp
    rw [hsumP, e]
    refine (mul_le_mul_of_nonneg_left (hjen x) (hc x).le).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine (Finset.sum_le_sum fun x _ => h1 x).trans_eq ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ∑ x, d.mass x * d.D x j = 1 := by
    rw [← hsum j]
    exact Finset.sum_congr rfl fun x _ => by rw [hDs]
  rw [← Finset.sum_mul, e, one_mul, hL]
  have := (hc j).ne'
  field_simp

end State

/-! ## The normalized columns `W = XT` -/

section Frame

variable {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l} {n : ℕ}

/-- A real factorization `B⁻¹ = TTᵀ` with `TᵀBT = 1`. -/
theorem frameRate_factor {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) :
    ∃ T : Matrix (Fin n) (Fin n) ℝ, B⁻¹ = T * Tᵀ ∧ Tᵀ * B * T = 1 := by
  have hBi := hB.inv
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = hBi.1.eigenvalues := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Matrix (Fin n) (Fin n) ℝ,
      V = (hBi.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := ⟨_, rfl⟩
  have hsp : B⁻¹ = V * diagonal μ * Vᵀ := by
    have h := hBi.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    rw [hμ, hV]
    simpa [star_eq_conjTranspose] using h
  have hμ0 : ∀ i, 0 < μ i := fun i => hμ ▸ hBi.eigenvalues_pos i
  have hs : (diagonal fun i => Real.sqrt (μ i)) * (diagonal fun i => Real.sqrt (μ i)) =
      diagonal μ := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hμ0 i).le
  have h1 : B⁻¹ = (V * diagonal fun i => Real.sqrt (μ i)) *
      (V * diagonal fun i => Real.sqrt (μ i))ᵀ := by
    rw [transpose_mul, diagonal_transpose, hsp, ← hs]
    simp only [Matrix.mul_assoc]
  refine ⟨_, h1, ?_⟩
  rw [Matrix.mul_assoc]
  refine mul_eq_one_comm.mp ?_
  rw [Matrix.mul_assoc, ← h1, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB.det_pos.ne')]

/-- The complex lift of a real matrix. -/
theorem frameRate_lift {α β γ : Type*} [Fintype β] (M : Matrix α β ℝ)
    (N : Matrix β γ ℝ) :
    (M * N).map (fun t => (t : ℂ)) = M.map (fun t => (t : ℂ)) * N.map (fun t => (t : ℂ)) := by
  change (M * N).map Complex.ofRealHom = M.map Complex.ofRealHom * N.map Complex.ofRealHom
  rw [Matrix.map_mul]

private theorem frameRate_liftH {α β : Type*} (M : Matrix α β ℝ) :
    (M.map (fun t => (t : ℂ)))ᴴ = (M.map (fun t => (t : ℂ)))ᵀ := by
  ext i j
  simp [conjTranspose_apply]

/-- `Tᵀ (Im Y) T = Im (Tᵀ Y T)` for a real `T`. -/
private theorem frameRate_mapIm {ι κ : Type*} [Fintype ι] (T : Matrix ι κ ℝ) (Y : Matrix ι ι ℂ) :
    Tᵀ * Y.map Complex.im * T =
      ((T.map (fun t => (t : ℂ)))ᵀ * Y * T.map (fun t => (t : ℂ))).map Complex.im := by
  ext k k'
  simp only [Matrix.map_apply, Matrix.mul_apply, transpose_apply, Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.im_mul_ofReal, Complex.im_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.im_ofReal_mul]

/-- `W*W + κ T*T = I` for `W = XT`, `TᵀBT = 1`. -/
theorem frameRate_gramW (hd : StatePt H E d) {κ₀ lam : ℝ} (hκ : 0 < κ₀)
    (U : Matrix (Site l) (Fin n) ℝ) {T : Matrix (Fin n) (Fin n) ℝ}
    (hTB : Tᵀ * frameB κ₀ lam U d * T = 1) :
    (frameX U d * T.map (fun t => (t : ℂ)))ᴴ * (frameX U d * T.map (fun t => (t : ℂ))) +
      (regOf κ₀ lam d : ℂ) • ((T.map (fun t => (t : ℂ)))ᴴ * T.map (fun t => (t : ℂ))) = 1 := by
  have hg := (frame_gram (lam := lam) hd hκ U).1
  have hB : (frameB κ₀ lam U d).map (fun t => (t : ℂ)) =
      (frameX U d)ᴴ * frameX U d + (regOf κ₀ lam d : ℂ) • 1 := by
    rw [hg, frameB]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply,
      smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
    split_ifs <;> simp
  have h := congrArg (fun M => M.map (fun t => (t : ℂ))) hTB
  simp only [frameRate_lift] at h
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).map (fun t => (t : ℂ)) = 1 := by
    ext i j
    simp [Matrix.one_apply, apply_ite]
  rw [h1, hB] at h
  have h2 : (Tᵀ).map (fun t => (t : ℂ)) = (T.map (fun t => (t : ℂ)))ᴴ := by
    rw [frameRate_liftH, transpose_map]
  rw [h2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at h
  rw [conjTranspose_mul]
  simpa only [Matrix.mul_assoc] using h

/-- `‖Wα‖² + κ‖Tα‖² = ‖α‖²`. -/
theorem frameRate_quad {W : Matrix (Site l) (Fin n) ℂ} {Tc : Matrix (Fin n) (Fin n) ℂ}
    {r : ℝ} (h : Wᴴ * W + (r : ℂ) • (Tcᴴ * Tc) = 1) (α : Fin n → ℂ) :
    (∑ x, ‖(W *ᵥ α) x‖ ^ 2) + r * (∑ k, ‖(Tc *ᵥ α) k‖ ^ 2) = ∑ k, ‖α k‖ ^ 2 := by
  have h1 := congrArg (fun M => star α ⬝ᵥ (M *ᵥ α)) h
  simp only [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, one_mulVec, smul_eq_mul,
    ← frameRate_mulVecSq, frameRate_starDot] at h1
  exact_mod_cast h1

/-- `l_x = ‖W_x‖²`, `u_x = W_xW_xᵀ` and `B⁻¹ = TTᵀ` on the complex lift. -/
theorem frameRate_rows {κ₀ lam : ℝ} {U : Matrix (Site l) (Fin n) ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : (frameB κ₀ lam U d)⁻¹ = T * Tᵀ) :
    frameBi κ₀ lam U d = T.map (fun t => (t : ℂ)) * (T.map (fun t => (t : ℂ)))ᵀ ∧
    ∀ x, framel κ₀ lam U d x = ∑ k, ‖(frameX U d * T.map (fun t => (t : ℂ))) x k‖ ^ 2 ∧
      frameu κ₀ lam U d x = ∑ k, (frameX U d * T.map (fun t => (t : ℂ))) x k ^ 2 := by
  have hBi : frameBi κ₀ lam U d =
      T.map (fun t => (t : ℂ)) * (T.map (fun t => (t : ℂ)))ᵀ := by
    rw [frameBi, hT, frameRate_lift, transpose_map]
  refine ⟨hBi, fun x => ⟨?_, ?_⟩⟩
  · have hl : frameX U d * frameBi κ₀ lam U d * (frameX U d)ᴴ =
        (frameX U d * T.map (fun t => (t : ℂ))) *
          (frameX U d * T.map (fun t => (t : ℂ)))ᴴ := by
      rw [hBi, conjTranspose_mul, frameRate_liftH]
      simp only [Matrix.mul_assoc]
    rw [framel, hl, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj']
    norm_cast
  · have hu : frameX U d * frameBi κ₀ lam U d * (frameX U d)ᵀ =
        (frameX U d * T.map (fun t => (t : ℂ))) *
          (frameX U d * T.map (fun t => (t : ℂ)))ᵀ := by
      rw [hBi, transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [frameu, hu, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [transpose_apply, sq]

/-- The order-zero source bound on the columns: `‖Wα‖_{4,c} ≤ S₀‖α‖`. -/
private theorem frameRate_source (hd : StatePt H E d) {κ₀ lam : ℝ} (hκ : 0 < κ₀)
    {U : Matrix (Site l) (Fin n) ℝ} (hU : Uᵀ * U = 1) {T : Matrix (Fin n) (Fin n) ℝ}
    (hTB : Tᵀ * frameB κ₀ lam U d * T = 1) {x : Site l} {Sf : ℕ → ℝ} {S0 : ℝ} (hS : Sf 0 ≤ S0)
    (hsrc : SourceBoundOn d (srcSpace (frameP U) x) (regOf κ₀ lam d) 1 Sf) (α : Fin n → ℂ) :
    wNorm 4 d.mass ((frameX U d * T.map (fun t => (t : ℂ))) *ᵥ α) ≤
      S0 * Real.sqrt (∑ k, ‖α k‖ ^ 2) := by
  obtain ⟨Uc, hUc⟩ : ∃ Uc, Uc = U.map (fun t => (t : ℂ)) := ⟨_, rfl⟩
  obtain ⟨Tc, hTc⟩ : ∃ Tc, Tc = T.map (fun t => (t : ℂ)) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = Tc *ᵥ α := ⟨_, rfl⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = Uc *ᵥ β := ⟨_, rfl⟩
  have h1 : (Rmat d * d.G) *ᵥ ξ = (frameX U d * Tc) *ᵥ α := by
    rw [hξ, hβ, ← mulVec_mulVec (M := frameX U d), frameX, hUc,
      mulVec_mulVec (M := Rmat d * d.G)]
  have hUU : Ucᴴ * Uc = 1 := by
    rw [hUc, frameRate_liftH, ← transpose_map, ← frameRate_lift, hU]
    ext i j
    simp [Matrix.one_apply, apply_ite]
  have hξV : ξ ∈ srcSpace (frameP U) x := by
    refine ⟨ξ, 0, ?_⟩
    have h : frameP U * Uc = Uc := by
      rw [frameP, hUc, ← frameRate_lift, Matrix.mul_assoc, hU, Matrix.mul_one]
    rw [Pi.single_zero, add_zero, hξ, mulVec_mulVec, h]
  have hl2 : l2sq ξ = ∑ k, ‖β k‖ ^ 2 := by
    have h := frameRate_mulVecSq Uc β
    rw [hUU, one_mulVec, frameRate_starDot, ← hξ] at h
    exact_mod_cast h
  have hG : d.Gᵀ = d.G := by
    ext a b
    exact frameRate_symm hd a b
  have him : (star ξ ⬝ᵥ (d.G *ᵥ ξ)).im = ∑ y, ‖(frameX U d *ᵥ β) y‖ ^ 2 := by
    obtain ⟨M, hM⟩ : ∃ M, M = Ucᵀ * d.G * Uc := ⟨_, rfl⟩
    have hMs : Mᵀ = M := by
      rw [hM, transpose_mul, transpose_mul, transpose_transpose, hG, Matrix.mul_assoc]
    have e1 : star ξ ⬝ᵥ (d.G *ᵥ ξ) = star β ⬝ᵥ (M *ᵥ β) := by
      rw [hξ, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hM]
      rw [show Ucᴴ = Ucᵀ by rw [hUc, frameRate_liftH]]
    have e2 : M.map Complex.im = Uᵀ * d.G.map Complex.im * U := by
      rw [hM, hUc, frameRate_mapIm]
    have e3 : ∀ N : Matrix (Fin n) (Fin n) ℝ, Nᵀ = N →
        (star (star β ⬝ᵥ ((N.map (fun t => (t : ℂ))) *ᵥ β))) =
          star β ⬝ᵥ ((N.map (fun t => (t : ℂ))) *ᵥ β) := by
      intro N hN
      rw [← star_dotProduct, star_mulVec, ← dotProduct_mulVec, frameRate_liftH, ← transpose_map,
        hN]
    have hRs : (M.map Complex.re)ᵀ = M.map Complex.re := by rw [← transpose_map, hMs]
    have hIs : (M.map Complex.im)ᵀ = M.map Complex.im := by rw [← transpose_map, hMs]
    have hsplit : M = (M.map Complex.re).map (fun t => (t : ℂ)) +
        Complex.I • (M.map Complex.im).map (fun t => (t : ℂ)) := by
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      rw [mul_comm, Complex.re_add_im]
    have hreal : ∀ z : ℂ, star z = z → z.im = 0 := fun z hz => by
      have h := congrArg Complex.im hz
      rw [Complex.star_def, Complex.conj_im] at h
      linarith
    have hR0 := hreal _ (e3 _ hRs)
    have hI0 := hreal _ (e3 _ hIs)
    have e4 : (star β ⬝ᵥ (M *ᵥ β)).im =
        (star β ⬝ᵥ (((M.map Complex.im).map (fun t => (t : ℂ))) *ᵥ β)).re := by
      conv_lhs => rw [hsplit]
      rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.add_im,
        hR0, zero_add, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, zero_add, one_mul]
    have e5 := frameRate_mulVecSq (frameX U d) β
    rw [(frame_gram (lam := lam) hd hκ U).1, ← e2] at e5
    rw [e1, e4, ← e5, Complex.ofReal_re]
  have hW := frameRate_gramW hd hκ U hTB
  rw [← hTc] at hW
  have hN : bNormSq d (regOf κ₀ lam d) ξ = ∑ k, ‖α k‖ ^ 2 := by
    have hq := frameRate_quad hW α
    rw [← mulVec_mulVec, ← hβ] at hq
    rw [bNormSq, him, hl2]
    exact hq
  have h := (hsrc 0 ξ hξV).1 0 (Nat.zero_le _) d.G (Set.mem_insert _ _)
  simp only [derIter, Function.iterate_zero, id_eq] at h
  rw [h1, bNorm, hN] at h
  rw [← hTc]
  exact le_trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
    (h.trans (mul_le_mul_of_nonneg_right hS (Real.sqrt_nonneg _)))

/-- `‖Wᵀu‖² ≤ ∑ |u_x| |(Wβ)_x|` with `β` the conjugate of `Wᵀu`. -/
private theorem frameRate_dualT (W : Matrix (Site l) (Fin n) ℂ) (u : Site l → ℂ) :
    ∑ k, ‖(Wᵀ *ᵥ u) k‖ ^ 2 ≤ ∑ x, ‖u x‖ * ‖(W *ᵥ star (Wᵀ *ᵥ u)) x‖ := by
  have h : star (Wᵀ *ᵥ u) ⬝ᵥ (Wᵀ *ᵥ u) = (W *ᵥ star (Wᵀ *ᵥ u)) ⬝ᵥ u := by
    rw [dotProduct_mulVec, vecMul_transpose]
  rw [frameRate_starDot] at h
  have h1 := congrArg norm h
  rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
  rw [h1]
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun x _ => ?_)
  rw [norm_mul, mul_comm]

/-- A contraction `W` has a contraction for transpose. -/
private theorem frameRate_transLe (W : Matrix (Site l) (Fin n) ℂ)
    (hW : ∀ α : Fin n → ℂ, ∑ x, ‖(W *ᵥ α) x‖ ^ 2 ≤ ∑ k, ‖α k‖ ^ 2) (u : Site l → ℂ) :
    ∑ k, ‖(Wᵀ *ᵥ u) k‖ ^ 2 ≤ ∑ x, ‖u x‖ ^ 2 := by
  obtain ⟨N, hN⟩ : ∃ N, N = ∑ k, ‖(Wᵀ *ᵥ u) k‖ ^ 2 := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := hN ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : ∑ k, ‖(star (Wᵀ *ᵥ u)) k‖ ^ 2 = N := by
    rw [hN]
    exact Finset.sum_congr rfl fun k _ => by rw [Pi.star_apply, norm_star]
  have h1 : N ^ 2 ≤ (∑ x, ‖u x‖ ^ 2) * N := by
    refine (pow_le_pow_left₀ hN0 (hN ▸ frameRate_dualT W u) 2).trans
      ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
    exact mul_le_mul_of_nonneg_left ((hW _).trans_eq hs)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [← hN]
  rcases hN0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact le_of_mul_le_mul_right (by rwa [sq] at h1) h0

/-- `‖Wᵀu‖² ≤ S²‖u‖²_{4/3,c}` when `‖Wα‖_{4,c} ≤ S‖α‖`. -/
private theorem frameRate_trans43 {c : Site l → ℝ} (hc : ∀ x, 0 < c x)
    (W : Matrix (Site l) (Fin n) ℂ) {S : ℝ}
    (hW : ∀ α : Fin n → ℂ, wNorm 4 c (W *ᵥ α) ≤ S * Real.sqrt (∑ k, ‖α k‖ ^ 2))
    (u : Site l → ℂ) :
    ∑ k, ‖(Wᵀ *ᵥ u) k‖ ^ 2 ≤ (S * wNorm (4 / 3) c u) ^ 2 := by
  obtain ⟨N, hN⟩ : ∃ N, N = ∑ k, ‖(Wᵀ *ᵥ u) k‖ ^ 2 := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := hN ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : ∑ k, ‖(star (Wᵀ *ᵥ u)) k‖ ^ 2 = N := by
    rw [hN]
    exact Finset.sum_congr rfl fun k _ => by rw [Pi.star_apply, norm_star]
  have hu0 := frameRate_wNorm0 hc (4 / 3) u
  have h1 : N ≤ (S * wNorm (4 / 3) c u) * Real.sqrt N := by
    have h := hW (star (Wᵀ *ᵥ u))
    rw [hs] at h
    have h2 := (hN ▸ frameRate_dualT W u).trans (frameRate_holder hc u (W *ᵥ star (Wᵀ *ᵥ u)))
    refine (h2.trans (mul_le_mul_of_nonneg_left h hu0)).trans_eq ?_
    ring
  rw [← hN]
  have h3 := pow_le_pow_left₀ hN0 h1 2
  rw [mul_pow, Real.sq_sqrt hN0] at h3
  rcases hN0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact sq_nonneg _
  · exact le_of_mul_le_mul_right (by rwa [sq] at h3) h0

/-- `‖v‖⁴_{4/3,c} ≤ F²S⁴` for `v_x = ū_x w_x/c_x`, `∑|u_x|²/c_x = F` and `‖w‖_{4,c} ≤ S`. -/
private theorem frameRate_vBound {c : Site l → ℝ} (hc : ∀ x, 0 < c x) (u w : Site l → ℂ)
    {S : ℝ} (hw : ∑ x, ‖w x‖ ^ 4 / c x ≤ S ^ 4) :
    wNorm (4 / 3) c (fun x => star (u x) * w x / (c x : ℂ)) ^ 4 ≤
      (∑ x, ‖u x‖ ^ 2 / c x) ^ 2 * S ^ 4 := by
  obtain ⟨F, hF⟩ : ∃ F, F = ∑ x, ‖u x‖ ^ 2 / c x := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ x, ‖w x‖ ^ 4 / c x := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := hF ▸ Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hc x).le
  have hG0 : 0 ≤ G := hG ▸ Finset.sum_nonneg fun x _ =>
    div_nonneg (pow_nonneg (norm_nonneg _) _) (hc x).le
  have hpq : (3 / 2 : ℝ).HolderConjugate 3 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (f := fun x => (‖u x‖ ^ 2 / c x) ^ (2 / 3 : ℝ))
    (g := fun x => (‖w x‖ ^ 4 / c x) ^ (1 / 3 : ℝ))
    (fun x _ => Real.rpow_nonneg (div_nonneg (sq_nonneg _) (hc x).le) _)
    (fun x _ => Real.rpow_nonneg (div_nonneg (pow_nonneg (norm_nonneg _) _) (hc x).le) _)
  have e2 : ∀ x, ((‖u x‖ ^ 2 / c x) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = ‖u x‖ ^ 2 / c x := fun x => by
    rw [← Real.rpow_mul (div_nonneg (sq_nonneg _) (hc x).le),
      show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one]
  have e3 : ∀ x, ((‖w x‖ ^ 4 / c x) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = ‖w x‖ ^ 4 / c x := fun x => by
    rw [← Real.rpow_mul (div_nonneg (pow_nonneg (norm_nonneg _) _) (hc x).le),
      show (1 / 3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one]
  have e1 : ∀ x, c x ^ (1 - (4 / 3) / 2 : ℝ) *
      ‖star (u x) * w x / (c x : ℂ)‖ ^ (4 / 3 : ℝ) =
      (‖u x‖ ^ 2 / c x) ^ (2 / 3 : ℝ) * (‖w x‖ ^ 4 / c x) ^ (1 / 3 : ℝ) := by
    intro x
    have hu : (‖u x‖ ^ 2) ^ (2 / 3 : ℝ) = ‖u x‖ ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast ‖u x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    have hw' : (‖w x‖ ^ 4) ^ (1 / 3 : ℝ) = ‖w x‖ ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast ‖w x‖ 4, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    have h4 : c x ^ (4 / 3 : ℝ) = c x ^ (1 - (4 / 3) / 2 : ℝ) * c x := by
      rw [show (4 / 3 : ℝ) = (1 - (4 / 3) / 2) + 1 by norm_num, Real.rpow_add (hc x),
        Real.rpow_one]
      norm_num
    have h5 : c x ^ (2 / 3 : ℝ) * c x ^ (1 / 3 : ℝ) = c x := by
      rw [← Real.rpow_add (hc x), show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
    rw [norm_div, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (hc x).le,
      Real.div_rpow (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hc x).le,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
      Real.div_rpow (sq_nonneg _) (hc x).le,
      Real.div_rpow (pow_nonneg (norm_nonneg _) _) (hc x).le, hu, hw', h4, div_mul_div_comm, h5,
      ← mul_div_assoc, mul_div_mul_left _ _ (Real.rpow_pos_of_pos (hc x) _).ne']
  simp only [e2, e3] at h
  rw [← hF, ← hG] at h
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ x, (‖u x‖ ^ 2 / c x) ^ (2 / 3 : ℝ) *
      (‖w x‖ ^ 4 / c x) ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := hX ▸ Finset.sum_nonneg fun x _ =>
    mul_nonneg (Real.rpow_nonneg (div_nonneg (sq_nonneg _) (hc x).le) _)
      (Real.rpow_nonneg (div_nonneg (pow_nonneg (norm_nonneg _) _) (hc x).le) _)
  have hv : wNorm (4 / 3) c (fun x => star (u x) * w x / (c x : ℂ)) = X ^ (3 / 4 : ℝ) := by
    rw [wNorm, Finset.sum_congr rfl fun x _ => e1 x, ← hX,
      show (1 / (4 / 3) : ℝ) = 3 / 4 by norm_num]
  have hv4 : (X ^ (3 / 4 : ℝ)) ^ 4 = X ^ 3 := by
    rw [← Real.rpow_mul_natCast hX0,
      show (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [← hX] at h
  have h8 := pow_le_pow_left₀ hX0 h 3
  have e4 : (F ^ (1 / (3 / 2) : ℝ)) ^ 3 = F ^ 2 := by
    rw [← Real.rpow_mul_natCast hF0,
      show (1 / (3 / 2) : ℝ) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have e5 : (G ^ (1 / 3 : ℝ)) ^ 3 = G := by
    rw [← Real.rpow_mul_natCast hG0,
      show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  rw [mul_pow, e4, e5] at h8
  rw [hv, hv4, ← hF]
  exact h8.trans (mul_le_mul_of_nonneg_left (hG ▸ hw) (sq_nonneg _))

/-- `‖Cv‖_{4,c} ≤ 𝒜²S‖u‖_*` for `v_x = ū_x w_x/c_x` with `‖w‖_{4,c} ≤ S`. -/
private theorem frameRate_Cv {c : Site l → ℝ} (hc : ∀ x, 0 < c x) {C : Matrix (Site l) (Site l) ℂ}
    {A : ℝ} (h43 : ∀ x, wNorm 4 c (C *ᵥ x) ≤ A ^ 2 * wNorm (4 / 3) c x) (u w : Site l → ℂ)
    {S : ℝ} (hw : ∑ x, ‖w x‖ ^ 4 / c x ≤ S ^ 4) :
    ∑ x, ‖(C *ᵥ fun y => star (u y) * w y / (c y : ℂ)) x‖ ^ 4 / c x ≤
      (A ^ 4 * S ^ 2 * ∑ x, ‖u x‖ ^ 2 / c x) ^ 2 := by
  obtain ⟨v, hv⟩ : ∃ v : Site l → ℂ, v = fun y => star (u y) * w y / (c y : ℂ) := ⟨_, rfl⟩
  rw [← hv, ← frameRate_four hc]
  refine (pow_le_pow_left₀ (frameRate_wNorm0 hc _ _) (h43 v) 4).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (hv ▸ frameRate_vBound hc u w hw)
    (by positivity)).trans_eq ?_
  ring

end Frame

/-! ## The symmetric noise matrices `E_j = −Im(Wᵀ[ξ_j]W)` -/

section Noise

variable {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l} {n : ℕ}

/-- The bilinear variance `∑_j |vᵀE_jz|² ≤ (64/49)S⁴|v|²|z|²/𝔪`. -/
private theorem frameRate_bil (hd : StatePt H E d) (hQ : OpNormLe (analyticQ d.G d.β) (1 / 8))
    {W : Matrix (Site l) (Fin n) ℂ} {Ej : Site l → Matrix (Fin n) (Fin n) ℝ}
    (hE : ∀ j k k', Ej j k k' = -(∑ a, W a k * d.ξ j a * W a k').im) {S : ℝ}
    (hW : ∀ α : Fin n → ℂ, ∑ x, ‖(W *ᵥ α) x‖ ^ 4 / d.mass x ≤
      S ^ 4 * (∑ k, ‖α k‖ ^ 2) ^ 2)
    (v z : Fin n → ℂ) :
    ∑ j, ‖∑ k, ∑ k', v k * (Ej j k k' : ℂ) * z k'‖ ^ 2 ≤
      64 / 49 / d.m * S ^ 4 * (∑ k, ‖v k‖ ^ 2) * ∑ k, ‖z k‖ ^ 2 := by
  have hc := frameRate_massPos hd
  have hm : 0 < d.m := hd.2.1
  obtain ⟨P, hP⟩ : ∃ P : (Fin n → ℂ) → (Fin n → ℂ) → Site l → ℂ,
      P = fun v z j => ∑ a, d.ξ j a * ((W *ᵥ v) a * (W *ᵥ z) a) := ⟨_, rfl⟩
  have hPb : ∀ v z, ∑ j, ‖P v z j‖ ^ 2 ≤
      64 / 49 / d.m * (S ^ 4 * (∑ k, ‖v k‖ ^ 2) * ∑ k, ‖z k‖ ^ 2) := by
    intro v z
    rw [hP]
    refine (frameRate_cov hd hQ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hcs := frameRate_cs hc (fun a => ‖(W *ᵥ v) a‖ ^ 2) (fun a => ‖(W *ᵥ z) a‖ ^ 2)
    have e : ∀ y : Fin n → ℂ, ∑ a, (‖(W *ᵥ y) a‖ ^ 2) ^ 2 / d.mass a =
        ∑ a, ‖(W *ᵥ y) a‖ ^ 4 / d.mass a := fun y =>
      Finset.sum_congr rfl fun a _ => by rw [← pow_mul]
    rw [e, e] at hcs
    have e' : ∑ a, ‖(W *ᵥ v) a * (W *ᵥ z) a‖ ^ 2 / d.mass a =
        ∑ a, ‖(W *ᵥ v) a‖ ^ 2 * ‖(W *ᵥ z) a‖ ^ 2 / d.mass a :=
      Finset.sum_congr rfl fun a _ => by rw [norm_mul, mul_pow]
    rw [e']
    have hv0 : 0 ≤ ∑ k, ‖v k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hz0 : 0 ≤ ∑ k, ‖z k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hS4 : 0 ≤ S ^ 4 := by positivity
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (mul_nonneg hS4 hv0) hz0)
      (hcs.trans ((mul_le_mul (hW v) (hW z)
        (Finset.sum_nonneg fun a _ => div_nonneg (pow_nonneg (norm_nonneg _) _) (hc a).le)
        (mul_nonneg hS4 (sq_nonneg _))).trans_eq ?_))
    ring
  have hid : ∀ j, ∑ k, ∑ k', v k * (Ej j k k' : ℂ) * z k' =
      -((P v z j - (starRingEnd ℂ) (P (star v) (star z) j)) / (2 * Complex.I)) := by
    intro j
    have h2I : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    obtain ⟨s, hs⟩ : ∃ s : Fin n → Fin n → ℂ,
        s = fun k k' => ∑ a, W a k * d.ξ j a * W a k' := ⟨_, rfl⟩
    have hsum : ∀ v z : Fin n → ℂ, ∑ k, ∑ k', v k * s k k' * z k' = P v z j := by
      intro v z
      have e : ∀ a, d.ξ j a * ((W *ᵥ v) a * (W *ᵥ z) a) =
          ∑ k, ∑ k', v k * (W a k * d.ξ j a * W a k') * z k' := by
        intro a
        simp only [mulVec, dotProduct]
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k' _ => by ring
      simp only [hP, e, hs, Finset.mul_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
    have hconj : (starRingEnd ℂ) (P (star v) (star z) j) =
        ∑ k, ∑ k', v k * (starRingEnd ℂ) (s k k') * z k' := by
      rw [← hsum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun k' _ => ?_
      simp only [map_mul, Pi.star_apply, Complex.star_def, Complex.conj_conj]
    have he : ∀ k k', (Ej j k k' : ℂ) =
        -((s k k' - (starRingEnd ℂ) (s k k')) / (2 * Complex.I)) := by
      intro k k'
      have e : ∑ a, W a k * d.ξ j a * W a k' = s k k' := by rw [hs]
      rw [hE, e, Complex.sub_conj, Complex.ofReal_neg]
      congr 1
      rw [eq_div_iff h2I]
      push_cast
      ring
    rw [← hsum v z, hconj]
    simp only [he, ← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    ring
  have hb : ∀ j, ‖∑ k, ∑ k', v k * (Ej j k k' : ℂ) * z k'‖ ^ 2 ≤
      (‖P v z j‖ ^ 2 + ‖P (star v) (star z) j‖ ^ 2) / 2 := by
    intro j
    have h : ‖∑ k, ∑ k', v k * (Ej j k k' : ℂ) * z k'‖ ≤
        (‖P v z j‖ + ‖P (star v) (star z) j‖) / 2 := by
      rw [hid, norm_neg, norm_div, norm_mul, Complex.norm_I, Complex.norm_two, mul_one]
      refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans_eq ?_) zero_le_two
      rw [RCLike.norm_conj]
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    nlinarith [sq_nonneg (‖P v z j‖ - ‖P (star v) (star z) j‖)]
  have hstar : ∀ y : Fin n → ℂ, ∑ k, ‖(star y) k‖ ^ 2 = ∑ k, ‖y k‖ ^ 2 := fun y =>
    Finset.sum_congr rfl fun k _ => by rw [Pi.star_apply, norm_star]
  refine (Finset.sum_le_sum fun j _ => hb j).trans ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  have h1 := hPb v z
  have h2 := hPb (star v) (star z)
  rw [hstar, hstar] at h2
  have e : 64 / 49 / d.m * S ^ 4 * (∑ k, ‖v k‖ ^ 2) * ∑ k, ‖z k‖ ^ 2 =
      64 / 49 / d.m * (S ^ 4 * (∑ k, ‖v k‖ ^ 2) * ∑ k, ‖z k‖ ^ 2) := by ring
  linarith

/-- `∑_j ‖E_jz‖² ≤ n(64/49)S⁴|z|²/𝔪`. -/
private theorem frameRate_colE (hd : StatePt H E d) (hQ : OpNormLe (analyticQ d.G d.β) (1 / 8))
    {W : Matrix (Site l) (Fin n) ℂ} {Ej : Site l → Matrix (Fin n) (Fin n) ℝ}
    (hE : ∀ j k k', Ej j k k' = -(∑ a, W a k * d.ξ j a * W a k').im) {S : ℝ}
    (hW : ∀ α : Fin n → ℂ, ∑ x, ‖(W *ᵥ α) x‖ ^ 4 / d.mass x ≤
      S ^ 4 * (∑ k, ‖α k‖ ^ 2) ^ 2)
    (z : Fin n → ℂ) :
    ∑ j, ∑ k, ‖((Ej j).map (fun t => (t : ℂ)) *ᵥ z) k‖ ^ 2 ≤
      n * (64 / 49 / d.m * S ^ 4) * ∑ k, ‖z k‖ ^ 2 := by
  have h : ∀ k, ∑ j, ‖((Ej j).map (fun t => (t : ℂ)) *ᵥ z) k‖ ^ 2 ≤
      64 / 49 / d.m * S ^ 4 * ∑ k, ‖z k‖ ^ 2 := by
    intro k
    have h := frameRate_bil hd hQ hE hW (Pi.single k 1) z
    have e1 : ∑ i, ‖(Pi.single k 1 : Fin n → ℂ) i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    have e2 : ∀ j, ∑ i, ∑ k', (Pi.single k 1 : Fin n → ℂ) i * (Ej j i k' : ℂ) * z k' =
        ((Ej j).map (fun t => (t : ℂ)) *ᵥ z) k := by
      intro j
      rw [Finset.sum_eq_single k]
      · simp [mulVec, dotProduct]
      · intro b _ hb
        simp [hb]
      · simp
    simp only [e2, e1, mul_one] at h
    exact h
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun k _ => h k).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end Noise

/-! ## The terms of (30.3) [low:E:3] and (30.4) [low:E:4] -/

section Terms

variable {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l} {n : ℕ}

/-- `E_j = TᵀN_jT` has the entries `−Im ∑_a W_ak ξ_j(a) W_ak'`. -/
private theorem frameRate_Eentry (U : Matrix (Site l) (Fin n) ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (z : Site l → ℂ) (k k' : Fin n) :
    (Tᵀ * frameN U d z * T) k k' =
      -(∑ a, (frameX U d * T.map (fun t => (t : ℂ))) a k * z a *
        (frameX U d * T.map (fun t => (t : ℂ))) a k').im := by
  have e : Tᵀ * frameN U d z * T = -(((frameX U d * T.map (fun t => (t : ℂ)))ᵀ * diagonal z *
      (frameX U d * T.map (fun t => (t : ℂ)))).map Complex.im) := by
    rw [frameN, Matrix.mul_neg, Matrix.neg_mul, frameRate_mapIm, transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [e, Matrix.neg_apply, Matrix.map_apply, Matrix.mul_apply]
  congr 2
  exact Finset.sum_congr rfl fun a _ => by rw [mul_diagonal, transpose_apply]

/-- `N_x` and `D'_x` through `W = XT`, `E_j = TᵀN_jT` and `L_j = −C[ξ_j]W`. -/
private theorem frameRate_expand {κ₀ lam : ℝ} {U : Matrix (Site l) (Fin n) ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : (frameB κ₀ lam U d)⁻¹ = T * Tᵀ)
    {W : Matrix (Site l) (Fin n) ℂ} (hW : W = frameX U d * T.map (fun t => (t : ℂ)))
    {Ec : Site l → Matrix (Fin n) (Fin n) ℂ}
    (hEc : ∀ j, Ec j = (Tᵀ * frameN U d (d.ξ j) * T).map (fun t => (t : ℂ)))
    {L : Site l → Matrix (Site l) (Fin n) ℂ}
    (hL : ∀ j, L j = -(d.C * diagonal (d.ξ j) * W))
    {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M = (∑ j, Ec j * Ec j) - (Tᵀ * frameDr κ₀ lam U d * T).map (fun t => (t : ℂ)))
    (x : Site l) :
    (∀ j, frameNx κ₀ lam U d j x =
      2 * (∑ k, L j x k * W x k) - (∑ k, ∑ k', W x k * Ec j k k' * W x k')) ∧
    frameDx κ₀ lam U d x = 2 * (∑ k, (d.C * d.Vc * W) x k * W x k) +
      (∑ k, ∑ k', W x k * M k k' * W x k') + (∑ j, ∑ k, L j x k ^ 2) -
      2 * (∑ j, ∑ k, L j x k * (Ec j *ᵥ fun i => W x i) k) := by
  obtain ⟨Tc, hTc⟩ : ∃ Tc, Tc = T.map (fun t => (t : ℂ)) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = frameX U d := ⟨_, rfl⟩
  have hBi : frameBi κ₀ lam U d = Tc * Tcᵀ := by
    rw [hTc]
    exact (frameRate_rows hT).1
  have hWX : W = X * Tc := by rw [hW, hTc, hX]
  have hconj : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      (Tᵀ * M * T).map (fun t => (t : ℂ)) = Tcᵀ * M.map (fun t => (t : ℂ)) * Tc := by
    intro M
    rw [frameRate_lift, frameRate_lift, hTc, transpose_map]
  have hEc' : ∀ j, Ec j = Tcᵀ * (frameN U d (d.ξ j)).map (fun t => (t : ℂ)) * Tc := fun j => by
    rw [hEc, hconj]
  have hquad : ∀ (A : Matrix (Site l) (Fin n) ℂ) (M : Matrix (Fin n) (Fin n) ℂ),
      (A * M * Wᵀ) x x = ∑ k, ∑ k', A x k * M k k' * W x k' := by
    intro A M
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have hlin : ∀ A : Matrix (Site l) (Fin n) ℂ, (A * Wᵀ) x x = ∑ k, A x k * W x k := fun A => by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [transpose_apply]
  have hLT : ∀ j, -(d.C * diagonal (d.ξ j) * X) * Tc = L j := fun j => by
    rw [hL, hWX, Matrix.neg_mul]
    simp only [Matrix.mul_assoc]
  have h2 : ∀ (A : Matrix (Site l) (Fin n) ℂ) (j : Site l),
      A * (Tc * Tcᵀ * (frameN U d (d.ξ j)).map (fun t => (t : ℂ)) * (Tc * Tcᵀ)) * Xᵀ =
        (A * Tc) * Ec j * Wᵀ := by
    intro A j
    rw [hEc', hWX, transpose_mul]
    simp only [Matrix.mul_assoc]
  refine ⟨fun j => ?_, ?_⟩
  · have e : (2 : ℂ) • (-(d.C * diagonal (d.ξ j) * X) * (Tc * Tcᵀ) * Xᵀ) -
        X * (Tc * Tcᵀ * (frameN U d (d.ξ j)).map (fun t => (t : ℂ)) * (Tc * Tcᵀ)) * Xᵀ =
          (2 : ℂ) • (L j * Wᵀ) - W * Ec j * Wᵀ := by
      have e1 : -(d.C * diagonal (d.ξ j) * X) * (Tc * Tcᵀ) * Xᵀ = L j * Wᵀ := by
        rw [← hLT, hWX, transpose_mul]
        simp only [Matrix.mul_assoc]
      rw [e1, h2, ← hWX]
    rw [frameNx, hBi, ← hX, e, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hlin, hquad]
  · have e1 : d.C * d.Vc * X * (Tc * Tcᵀ) * Xᵀ = d.C * d.Vc * W * Wᵀ := by
      rw [hWX, transpose_mul]
      simp only [Matrix.mul_assoc]
    have e2 : X * ((∑ j, Tc * Tcᵀ * (frameN U d (d.ξ j)).map (fun t => (t : ℂ)) *
          (Tc * Tcᵀ) * (frameN U d (d.ξ j)).map (fun t => (t : ℂ)) * (Tc * Tcᵀ)) -
          Tc * Tcᵀ * (frameDr κ₀ lam U d).map (fun t => (t : ℂ)) * (Tc * Tcᵀ)) * Xᵀ =
        W * M * Wᵀ := by
      have h3 : (∑ j, Tc * Tcᵀ * (frameN U d (d.ξ j)).map (fun t => (t : ℂ)) *
          (Tc * Tcᵀ) * (frameN U d (d.ξ j)).map (fun t => (t : ℂ)) * (Tc * Tcᵀ)) -
          Tc * Tcᵀ * (frameDr κ₀ lam U d).map (fun t => (t : ℂ)) * (Tc * Tcᵀ) =
          Tc * M * Tcᵀ := by
        rw [hM, Matrix.mul_sub, Matrix.sub_mul, hconj, Matrix.mul_sum, Matrix.sum_mul]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [hEc']
          simp only [Matrix.mul_assoc]
        · simp only [Matrix.mul_assoc]
      rw [h3, hWX, transpose_mul]
      simp only [Matrix.mul_assoc]
    have e3 : ∀ j, -(d.C * diagonal (d.ξ j) * X) * (Tc * Tcᵀ) *
        (-(d.C * diagonal (d.ξ j) * X))ᵀ = L j * (L j)ᵀ := fun j => by
      rw [← hLT, transpose_mul]
      simp only [Matrix.mul_assoc]
    have e4 : ∀ j, -(d.C * diagonal (d.ξ j) * X) *
        (Tc * Tcᵀ * (frameN U d (d.ξ j)).map (fun t => (t : ℂ)) * (Tc * Tcᵀ)) * Xᵀ =
          L j * Ec j * Wᵀ := fun j => by rw [h2, hLT]
    unfold frameDx
    simp only [hBi, ← hX]
    rw [e1, e2, Finset.sum_congr rfl fun j _ => e3 j, Finset.sum_congr rfl fun j _ => e4 j]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.sum_apply]
    rw [hlin, hquad]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [transpose_apply, sq]
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hquad]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- The sum of the squares `∑_{jk} (C[Z_j]W)²_xk` is `c_x (𝒬(u/c))_x`. -/
private theorem frameRate_T0 (hd : StatePt H E d) (W : Matrix (Site l) (Fin n) ℂ)
    (u : Site l → ℂ) (hu : ∀ x, u x = ∑ k, W x k ^ 2) (x : Site l) :
    ∑ j, ∑ k, (∑ a, d.C x a * d.Zdir j a * W a k) ^ 2 =
      (d.mass x : ℂ) * (d.Qd *ᵥ fun j => u j / (d.mass j : ℂ)) x := by
  have hm : 0 < d.m := hd.2.1
  have hβ : 0 < d.β := hd.2.2.1
  have hy := frameRate_yPos hd
  have hc := frameRate_massPos hd
  have h : ∀ j, ∑ k, (∑ a, d.C x a * d.Zdir j a * W a k) ^ 2 =
      (d.mass x : ℂ) * (d.Qd x j * (u j / (d.mass j : ℂ))) := by
    intro j
    have e : ∀ k, ∑ a, d.C x a * d.Zdir j a * W a k =
        d.C x j * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) * W j k := by
      intro k
      rw [Finset.sum_eq_single j]
      · rw [RespData.Zdir, ite_eq_left rfl]
      · intro a _ ha
        rw [RespData.Zdir, ite_eq_right ha, mul_zero, zero_mul]
      · simp
    have hsq : ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) ^ 2 =
        ((1 / (d.m * d.mass j) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, div_pow, one_pow, Real.sq_sqrt (mul_pos hm (hc j)).le]
    have hsq2 : ∀ a, ((Real.sqrt (d.y a) : ℝ) : ℂ) ^ 2 = (d.y a : ℂ) := fun a => by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (hy a).le]
    have hCsq : d.C x j ^ 2 = (d.β : ℂ) ^ 2 * (d.y x : ℂ) * (d.y j : ℂ) * d.G x j ^ 2 := by
      simp only [RespData.C, of_apply, mul_pow, hsq2]
      ring
    have hmass : ∀ a, (d.mass a : ℂ) = (d.β : ℂ) / (d.m : ℂ) * (d.y a : ℂ) ^ 2 := fun a => by
      simp only [RespData.mass, RespData.h, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_pow]
    simp only [e, mul_pow, ← Finset.mul_sum, ← hu]
    rw [hsq, hCsq]
    simp only [RespData.Qd, of_apply]
    push_cast
    rw [hmass, hmass]
    have h1 : (d.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    have h2 : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    have h3 : (d.y x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hy x).ne'
    have h4 : (d.y j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hy j).ne'
    field_simp
  simp only [h, ← Finset.mul_sum]
  rfl

/-- `∑_x |∑_{jk}(C[Z_j]W)²_xk|²/c_x ≤ F/64`. -/
private theorem frameRate_T0norm (hd : StatePt H E d)
    (hQ : OpNormLe (analyticQ d.G d.β) (1 / 8)) (W : Matrix (Site l) (Fin n) ℂ)
    (u : Site l → ℂ) (hu : ∀ x, u x = ∑ k, W x k ^ 2) :
    ∑ x, ‖∑ j, ∑ k, (∑ a, d.C x a * d.Zdir j a * W a k) ^ 2‖ ^ 2 / d.mass x ≤
      (∑ x, ‖u x‖ ^ 2 / d.mass x) / 64 := by
  have hc := frameRate_massPos hd
  obtain ⟨-, -, -, hQd⟩ := frameRate_markov hd hQ
  have h1 : ∀ x, ‖∑ j, ∑ k, (∑ a, d.C x a * d.Zdir j a * W a k) ^ 2‖ ^ 2 / d.mass x =
      d.mass x * ‖(d.Qd *ᵥ fun j => u j / (d.mass j : ℂ)) x‖ ^ 2 := by
    intro x
    rw [frameRate_T0 hd W u hu, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc x).le]
    have := (hc x).ne'
    field_simp
  have h2 : ∀ x, d.mass x * ‖u x / (d.mass x : ℂ)‖ ^ 2 = ‖u x‖ ^ 2 / d.mass x := by
    intro x
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hc x).le]
    have := (hc x).ne'
    field_simp
  rw [Finset.sum_congr rfl fun x _ => h1 x]
  refine (hQd _).trans_eq ?_
  rw [Finset.sum_congr rfl fun x _ => h2 x]
  ring

/-- The remainder `R = D' − T⁰` of (30.4): the four terms of §30.1 in `ℓ²(1/c)`. -/
private theorem frameRate_rem (hd : StatePt H E d) (W H1 : Matrix (Site l) (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) (L L0 : Site l → Matrix (Site l) (Fin n) ℂ)
    (Ec : Site l → Matrix (Fin n) (Fin n) ℂ) {a1 a2 aD τ τM : ℝ} (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (haD : 0 ≤ aD) (hτ : 0 ≤ τ)
    (hW : ∑ x, (∑ k, ‖W x k‖ ^ 2) ^ 2 / d.mass x ≤ a1 ^ 2)
    (hH1 : ∑ x, (∑ k, ‖H1 x k‖ ^ 2) ^ 2 / d.mass x ≤ a2 ^ 2)
    (hM : ∀ v : Fin n → ℂ, ∑ k, ‖(M *ᵥ v) k‖ ^ 2 ≤ τM ^ 2 * ∑ k, ‖v k‖ ^ 2)
    (hΔ : ∑ x, (∑ p : Site l × Fin n, ‖L p.1 x p.2 - L0 p.1 x p.2‖ ^ 2) ^ 2 / d.mass x ≤ aD ^ 2)
    (h0 : ∑ x, (∑ p : Site l × Fin n, ‖L0 p.1 x p.2‖ ^ 2) ^ 2 / d.mass x ≤ a1 ^ 2)
    (hEc : ∀ z : Fin n → ℂ, ∑ j, ∑ k, ‖(Ec j *ᵥ z) k‖ ^ 2 ≤ τ * ∑ k, ‖z k‖ ^ 2)
    (R : Site l → ℂ)
    (hR : ∀ x, R x = 2 * (∑ k, H1 x k * W x k) + (∑ k, ∑ k', W x k * M k k' * W x k') +
      ((∑ j, ∑ k, L j x k ^ 2) - (∑ j, ∑ k, L0 j x k ^ 2)) -
      2 * (∑ j, ∑ k, L j x k * (Ec j *ᵥ fun i => W x i) k)) :
    ∑ x, ‖R x‖ ^ 2 / d.mass x ≤
      4 * (4 * (a2 * a1) + τM ^ 2 * a1 ^ 2 + aD * (12 * a1 + 3 * aD) +
        4 * τ * ((3 * a1 + 3 * aD) * a1)) := by
  have hc := frameRate_massPos hd
  -- the four terms
  obtain ⟨R1, hR1⟩ : ∃ R1 : Site l → ℂ, R1 = fun x => ∑ k, H1 x k * W x k := ⟨_, rfl⟩
  obtain ⟨R2, hR2⟩ : ∃ R2 : Site l → ℂ, R2 = fun x => ∑ k, ∑ k', W x k * M k k' * W x k' :=
    ⟨_, rfl⟩
  obtain ⟨R3, hR3⟩ : ∃ R3 : Site l → ℂ, R3 = fun x => ∑ p : Site l × Fin n,
      (L p.1 x p.2 - L0 p.1 x p.2) * (2 * L0 p.1 x p.2 + (L p.1 x p.2 - L0 p.1 x p.2)) :=
    ⟨_, rfl⟩
  obtain ⟨R4, hR4⟩ : ∃ R4 : Site l → ℂ, R4 = fun x => ∑ p : Site l × Fin n,
      L p.1 x p.2 * (Ec p.1 *ᵥ fun i => W x i) p.2 := ⟨_, rfl⟩
  have hpair : ∀ f : Site l → Fin n → ℂ,
      ∑ p : Site l × Fin n, f p.1 p.2 = ∑ j, ∑ k, f j k := fun f => Fintype.sum_prod_type _
  have hsplit : ∀ x, R x = 2 * R1 x + R2 x + R3 x - 2 * R4 x := by
    intro x
    have e3 : (∑ j, ∑ k, L j x k ^ 2) - (∑ j, ∑ k, L0 j x k ^ 2) = R3 x := by
      rw [hR3]
      dsimp only
      rw [hpair fun j k => (L j x k - L0 j x k) * (2 * L0 j x k + (L j x k - L0 j x k)),
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have e4 : ∑ j, ∑ k, L j x k * (Ec j *ᵥ fun i => W x i) k = R4 x := by
      rw [hR4]
      exact (hpair fun j k => L j x k * (Ec j *ᵥ fun i => W x i) k).symm
    rw [hR, e3, e4, hR1, hR2]
  have h4 : ∀ x, ‖R x‖ ^ 2 ≤
      4 * (4 * ‖R1 x‖ ^ 2 + ‖R2 x‖ ^ 2 + ‖R3 x‖ ^ 2 + 4 * ‖R4 x‖ ^ 2) := by
    intro x
    have h : ‖R x‖ ≤ 2 * ‖R1 x‖ + ‖R2 x‖ + ‖R3 x‖ + 2 * ‖R4 x‖ := by
      rw [hsplit]
      refine (norm_sub_le _ _).trans ?_
      refine (add_le_add (norm_add₃_le) le_rfl).trans_eq ?_
      rw [norm_mul, norm_mul, Complex.norm_two]
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    nlinarith [sq_nonneg (2 * ‖R1 x‖ - ‖R2 x‖), sq_nonneg (2 * ‖R1 x‖ - ‖R3 x‖),
      sq_nonneg (2 * ‖R1 x‖ - 2 * ‖R4 x‖), sq_nonneg (‖R2 x‖ - ‖R3 x‖),
      sq_nonneg (‖R2 x‖ - 2 * ‖R4 x‖), sq_nonneg (‖R3 x‖ - 2 * ‖R4 x‖)]
  -- the mixed term with `H₁`
  have b1 : ∑ x, ‖R1 x‖ ^ 2 / d.mass x ≤ a2 * a1 := by
    rw [hR1]
    exact frameRate_mixed hc _ _ ha2 ha1 hH1 hW
  -- the term with `J'`
  have b2 : ∑ x, ‖R2 x‖ ^ 2 / d.mass x ≤ τM ^ 2 * a1 ^ 2 := by
    have h : ∀ x, ‖R2 x‖ ^ 2 ≤ τM ^ 2 * (∑ k, ‖W x k‖ ^ 2) ^ 2 := by
      intro x
      have e : R2 x = ∑ k, W x k * (M *ᵥ fun i => W x i) k := by
        rw [hR2]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k' _ => by ring
      have h1 : ‖R2 x‖ ≤ ∑ k, ‖W x k‖ * ‖(M *ᵥ fun i => W x i) k‖ := by
        rw [e]
        exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => norm_mul _ _)
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
        ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
      refine (mul_le_mul_of_nonneg_left (hM fun i => W x i)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq ?_
      ring
    refine (Finset.sum_le_sum fun x _ => div_le_div_of_nonneg_right (h x) (hc x).le).trans ?_
    simp only [mul_div_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hW (sq_nonneg _)
  -- the replacement `Z → ξ`
  have hsum : ∑ x, (∑ p : Site l × Fin n,
      ‖2 * L0 p.1 x p.2 + (L p.1 x p.2 - L0 p.1 x p.2)‖ ^ 2) ^ 2 / d.mass x ≤
      (12 * a1 + 3 * aD) ^ 2 := by
    have h : ∀ x, (∑ p : Site l × Fin n,
        ‖2 * L0 p.1 x p.2 + (L p.1 x p.2 - L0 p.1 x p.2)‖ ^ 2) ^ 2 ≤
        128 * (∑ p : Site l × Fin n, ‖L0 p.1 x p.2‖ ^ 2) ^ 2 +
          8 * (∑ p : Site l × Fin n, ‖L p.1 x p.2 - L0 p.1 x p.2‖ ^ 2) ^ 2 := by
      intro x
      have h1 : ∑ p : Site l × Fin n,
          ‖2 * L0 p.1 x p.2 + (L p.1 x p.2 - L0 p.1 x p.2)‖ ^ 2 ≤
          8 * (∑ p : Site l × Fin n, ‖L0 p.1 x p.2‖ ^ 2) +
            2 * ∑ p : Site l × Fin n, ‖L p.1 x p.2 - L0 p.1 x p.2‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun p _ => ?_
        have h2 := norm_add_le (2 * L0 p.1 x p.2) (L p.1 x p.2 - L0 p.1 x p.2)
        rw [norm_mul, Complex.norm_two] at h2
        refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
        nlinarith [sq_nonneg (2 * ‖L0 p.1 x p.2‖ - ‖L p.1 x p.2 - L0 p.1 x p.2‖),
          sq_nonneg (‖L0 p.1 x p.2‖)]
      refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) h1 2).trans ?_
      nlinarith [sq_nonneg (8 * (∑ p : Site l × Fin n, ‖L0 p.1 x p.2‖ ^ 2) -
        2 * ∑ p : Site l × Fin n, ‖L p.1 x p.2 - L0 p.1 x p.2‖ ^ 2)]
    refine (Finset.sum_le_sum fun x _ => div_le_div_of_nonneg_right (h x) (hc x).le).trans ?_
    simp only [add_div, mul_div_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [mul_nonneg ha1 haD, sq_nonneg a1, sq_nonneg aD]
  have b3 : ∑ x, ‖R3 x‖ ^ 2 / d.mass x ≤ aD * (12 * a1 + 3 * aD) := by
    rw [hR3]
    exact frameRate_mixed hc _ _ haD (by positivity) hΔ hsum
  -- the cross term with `E`
  have hL : ∑ x, (∑ p : Site l × Fin n, ‖L p.1 x p.2‖ ^ 2) ^ 2 / d.mass x ≤
      (3 * a1 + 3 * aD) ^ 2 := by
    have h : ∀ x, (∑ p : Site l × Fin n, ‖L p.1 x p.2‖ ^ 2) ^ 2 ≤
        8 * (∑ p : Site l × Fin n, ‖L0 p.1 x p.2‖ ^ 2) ^ 2 +
          8 * (∑ p : Site l × Fin n, ‖L p.1 x p.2 - L0 p.1 x p.2‖ ^ 2) ^ 2 := by
      intro x
      have h1 : ∑ p : Site l × Fin n, ‖L p.1 x p.2‖ ^ 2 ≤
          2 * (∑ p : Site l × Fin n, ‖L0 p.1 x p.2‖ ^ 2) +
            2 * ∑ p : Site l × Fin n, ‖L p.1 x p.2 - L0 p.1 x p.2‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun p _ => ?_
        have h2 := norm_add_le (L0 p.1 x p.2) (L p.1 x p.2 - L0 p.1 x p.2)
        rw [add_sub_cancel] at h2
        refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
        nlinarith [sq_nonneg (‖L0 p.1 x p.2‖ - ‖L p.1 x p.2 - L0 p.1 x p.2‖)]
      refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) h1 2).trans ?_
      nlinarith [sq_nonneg ((∑ p : Site l × Fin n, ‖L0 p.1 x p.2‖ ^ 2) -
        ∑ p : Site l × Fin n, ‖L p.1 x p.2 - L0 p.1 x p.2‖ ^ 2)]
    refine (Finset.sum_le_sum fun x _ => div_le_div_of_nonneg_right (h x) (hc x).le).trans ?_
    simp only [add_div, mul_div_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [mul_nonneg ha1 haD, sq_nonneg a1, sq_nonneg aD]
  have b4 : ∑ x, ‖R4 x‖ ^ 2 / d.mass x ≤ τ * ((3 * a1 + 3 * aD) * a1) := by
    have h : ∀ x, ‖R4 x‖ ^ 2 ≤
        τ * ((∑ p : Site l × Fin n, ‖L p.1 x p.2‖ ^ 2) * ∑ k, ‖W x k‖ ^ 2) := by
      intro x
      have h1 : ‖R4 x‖ ≤ ∑ p : Site l × Fin n,
          ‖L p.1 x p.2‖ * ‖(Ec p.1 *ᵥ fun i => W x i) p.2‖ := by
        rw [hR4]
        exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun p _ => norm_mul _ _)
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
        ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
      have h2 : ∑ p : Site l × Fin n, ‖(Ec p.1 *ᵥ fun i => W x i) p.2‖ ^ 2 ≤
          τ * ∑ k, ‖W x k‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
        exact hEc _
      refine (mul_le_mul_of_nonneg_left h2
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq ?_
      ring
    refine (Finset.sum_le_sum fun x _ => div_le_div_of_nonneg_right (h x) (hc x).le).trans ?_
    simp only [mul_div_assoc, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hτ
    have hcs := frameRate_cs hc (fun x => ∑ p : Site l × Fin n, ‖L p.1 x p.2‖ ^ 2)
      (fun x => ∑ k, ‖W x k‖ ^ 2)
    simp only [mul_div_assoc] at hcs
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hcs.trans ?_)
    rw [mul_pow]
    exact mul_le_mul hL hW (Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hc x).le)
      (sq_nonneg _)
  refine (Finset.sum_le_sum fun x _ => div_le_div_of_nonneg_right (h4 x) (hc x).le).trans ?_
  simp only [mul_div_assoc, add_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- The noise squares of (30.4): `∑_{jx}|N_x(j)|²/c_x`. -/
private theorem frameRate_noise (hd : StatePt H E d)
    (hQ : OpNormLe (analyticQ d.G d.β) (1 / 8)) (W : Matrix (Site l) (Fin n) ℂ)
    {Ej : Site l → Matrix (Fin n) (Fin n) ℝ}
    (hE : ∀ j k k', Ej j k k' = -(∑ a, W a k * d.ξ j a * W a k').im) {S J : ℝ}
    (hJ : ∀ a, ∑ b, d.mass b * d.D a b ^ 2 ≤ J) (hJ0 : 0 ≤ J)
    (hW : ∀ α : Fin n → ℂ, ∑ x, ‖(W *ᵥ α) x‖ ^ 4 / d.mass x ≤
      S ^ 4 * (∑ k, ‖α k‖ ^ 2) ^ 2)
    (L : Site l → Matrix (Site l) (Fin n) ℂ)
    (hL : ∀ j x k, L j x k = -∑ a, d.C x a * d.ξ j a * W a k) (N : Site l → Site l → ℂ)
    (hN : ∀ j x, N j x = 2 * (∑ k, L j x k * W x k) -
      (∑ k, ∑ k', W x k * (Ej j k k' : ℂ) * W x k'))
    {a1 : ℝ} (hWrs : ∑ x, (∑ k, ‖W x k‖ ^ 2) ^ 2 / d.mass x ≤ a1 ^ 2)
    {tr : ℝ} (htr : ∑ x, ∑ k, ‖W x k‖ ^ 2 ≤ tr) :
    ∑ j, ∑ x, ‖N j x‖ ^ 2 / d.mass x ≤
      8 * (64 / 49) * Real.sqrt J * S ^ 2 * tr + 2 * (64 / 49 / d.m * S ^ 4) * a1 ^ 2 := by
  have hc := frameRate_massPos hd
  have hm : 0 < d.m := hd.2.1
  have hD0 : ∀ a b, 0 ≤ d.D a b := fun a b =>
    div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hm.le (hc a).le) (hc b).le)
  have h1 : ∀ x, ∑ j, ‖∑ k, L j x k * W x k‖ ^ 2 / d.mass x ≤
      64 / 49 * Real.sqrt J * S ^ 2 * ∑ k, ‖W x k‖ ^ 2 := by
    intro x
    obtain ⟨g, hg⟩ : ∃ g : Site l → ℂ, g = W *ᵥ fun k => W x k := ⟨_, rfl⟩
    have e : ∀ j, ∑ k, L j x k * W x k = -∑ a, d.ξ j a * (d.C x a * g a) := by
      intro j
      simp only [hL, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, hg, mulVec, dotProduct,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring
    have hcov := frameRate_cov hd hQ (fun a => d.C x a * g a)
    have e2 : ∀ a, ‖d.C x a * g a‖ ^ 2 / d.mass a =
        d.m * d.mass x * (d.D x a * ‖g a‖ ^ 2) := by
      intro a
      rw [norm_mul, mul_pow, RespData.D]
      have := (hc x).ne'
      have := (hc a).ne'
      have := hm.ne'
      field_simp
    simp only [e2, ← Finset.mul_sum] at hcov
    have hl0 : 0 ≤ ∑ k, ‖W x k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hg4 : ∑ a, ‖g a‖ ^ 4 / d.mass a ≤ S ^ 4 * (∑ k, ‖W x k‖ ^ 2) ^ 2 := by
      rw [hg]
      exact hW _
    have hcs : (∑ a, d.D x a * ‖g a‖ ^ 2) ^ 2 ≤
        (∑ a, d.mass a * d.D x a ^ 2) * ∑ a, ‖g a‖ ^ 4 / d.mass a := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (fun a _ => mul_nonneg (hc a).le (sq_nonneg _))
        (fun a _ => div_nonneg (pow_nonneg (norm_nonneg _) _) (hc a).le)
        fun a _ => le_of_eq ?_
      have := (hc a).ne'
      field_simp
    have h3 : ∑ a, d.D x a * ‖g a‖ ^ 2 ≤ Real.sqrt J * (S ^ 2 * ∑ k, ‖W x k‖ ^ 2) := by
      refine le_of_pow_le_pow_left₀ two_ne_zero
        (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (sq_nonneg _) hl0)) (hcs.trans ?_)
      rw [mul_pow, Real.sq_sqrt hJ0]
      refine (mul_le_mul (hJ x) hg4
        (Finset.sum_nonneg fun a _ => div_nonneg (pow_nonneg (norm_nonneg _) _) (hc a).le)
        hJ0).trans_eq ?_
      ring
    have h4 : ∑ j, ‖∑ k, L j x k * W x k‖ ^ 2 ≤
        64 / 49 / d.m * (d.m * d.mass x * (Real.sqrt J * (S ^ 2 * ∑ k, ‖W x k‖ ^ 2))) := by
      simp only [e, norm_neg]
      refine hcov.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact mul_le_mul_of_nonneg_left h3 (mul_nonneg hm.le (hc x).le)
    rw [← Finset.sum_div, div_le_iff₀ (hc x)]
    refine h4.trans_eq ?_
    have := hm.ne'
    field_simp
  have h2 : ∀ x, ∑ j, ‖∑ k, ∑ k', W x k * (Ej j k k' : ℂ) * W x k'‖ ^ 2 ≤
      64 / 49 / d.m * S ^ 4 * (∑ k, ‖W x k‖ ^ 2) ^ 2 := by
    intro x
    refine (frameRate_bil hd hQ hE hW (fun k => W x k) (fun k => W x k)).trans_eq ?_
    ring
  have h3 : ∀ j x, ‖N j x‖ ^ 2 ≤ 8 * ‖∑ k, L j x k * W x k‖ ^ 2 +
      2 * ‖∑ k, ∑ k', W x k * (Ej j k k' : ℂ) * W x k'‖ ^ 2 := by
    intro j x
    have h : ‖N j x‖ ≤ 2 * ‖∑ k, L j x k * W x k‖ +
        ‖∑ k, ∑ k', W x k * (Ej j k k' : ℂ) * W x k'‖ := by
      rw [hN]
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_mul, Complex.norm_two]
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    nlinarith [sq_nonneg (2 * ‖∑ k, L j x k * W x k‖ -
      ‖∑ k, ∑ k', W x k * (Ej j k k' : ℂ) * W x k'‖)]
  have h4 : ∀ x, ∑ j, ‖N j x‖ ^ 2 / d.mass x ≤
      8 * (64 / 49 * Real.sqrt J * S ^ 2 * ∑ k, ‖W x k‖ ^ 2) +
        2 * (64 / 49 / d.m * S ^ 4) * ((∑ k, ‖W x k‖ ^ 2) ^ 2 / d.mass x) := by
    intro x
    refine (Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right (h3 j x) (hc x).le).trans ?_
    simp only [add_div, mul_div_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h5 := mul_le_mul_of_nonneg_left (h1 x) (by norm_num : (0 : ℝ) ≤ 8)
    have h6 : ∑ j, ‖∑ k, ∑ k', W x k * (Ej j k k' : ℂ) * W x k'‖ ^ 2 / d.mass x ≤
        64 / 49 / d.m * S ^ 4 * ((∑ k, ‖W x k‖ ^ 2) ^ 2 / d.mass x) := by
      rw [← Finset.sum_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (h2 x) (hc x).le
    linarith
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun x _ => h4 x).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h7 := mul_le_mul_of_nonneg_left htr (by positivity : (0 : ℝ) ≤
    8 * (64 / 49 * Real.sqrt J * S ^ 2))
  have h8 := mul_le_mul_of_nonneg_left hWrs (by positivity : (0 : ℝ) ≤
    2 * (64 / 49 / d.m * S ^ 4))
  linarith

/-- The bracket of `F`: `∑_j |∑_x ū_x N_x(j)/c_x|²`, (30.12) [low:E:12]. -/
private theorem frameRate_bracket (hd : StatePt H E d)
    (hQ : OpNormLe (analyticQ d.G d.β) (1 / 8)) (W : Matrix (Site l) (Fin n) ℂ)
    {Ej : Site l → Matrix (Fin n) (Fin n) ℝ}
    (hE : ∀ j k k', Ej j k k' = -(∑ a, W a k * d.ξ j a * W a k').im) {S A : ℝ}
    (h43 : ∀ x, wNorm 4 d.mass (d.C *ᵥ x) ≤ A ^ 2 * wNorm (4 / 3) d.mass x)
    (hW : ∀ α : Fin n → ℂ, wNorm 4 d.mass (W *ᵥ α) ≤ S * Real.sqrt (∑ k, ‖α k‖ ^ 2))
    (hW4 : ∀ α : Fin n → ℂ, ∑ x, ‖(W *ᵥ α) x‖ ^ 4 / d.mass x ≤
      S ^ 4 * (∑ k, ‖α k‖ ^ 2) ^ 2)
    (hWrs : ∑ x, (∑ k, ‖W x k‖ ^ 2) ^ 2 / d.mass x ≤ (n * S ^ 2) ^ 2)
    (u : Site l → ℂ) (L : Site l → Matrix (Site l) (Fin n) ℂ)
    (hL : ∀ j x k, L j x k = -∑ a, d.C x a * d.ξ j a * W a k) (N : Site l → Site l → ℂ)
    (hN : ∀ j x, N j x = 2 * (∑ k, L j x k * W x k) -
      (∑ k, ∑ k', W x k * (Ej j k k' : ℂ) * W x k')) :
    ∑ j, ‖∑ x, star (u x) * N j x / (d.mass x : ℂ)‖ ^ 2 ≤
      64 / 49 / d.m * (8 * A ^ 4 * S ^ 4 + 2 * S ^ 8) * (n : ℝ) ^ 2 *
        ∑ x, ‖u x‖ ^ 2 / d.mass x := by
  have hc := frameRate_massPos hd
  have hm : 0 < d.m := hd.2.1
  obtain ⟨F, hF⟩ : ∃ F, F = ∑ x, ‖u x‖ ^ 2 / d.mass x := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := hF ▸ Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hc x).le
  rw [← hF]
  obtain ⟨v, hv⟩ : ∃ v : Fin n → Site l → ℂ,
      v = fun k x => star (u x) * W x k / (d.mass x : ℂ) := ⟨_, rfl⟩
  have hcol : ∀ k, ∑ x, ‖W x k‖ ^ 4 / d.mass x ≤ S ^ 4 := by
    intro k
    have h := hW4 (Pi.single k 1)
    have e1 : ∑ i, ‖(Pi.single k 1 : Fin n → ℂ) i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    rw [e1, one_pow, mul_one] at h
    simpa only [mulVec_single_one, col_apply] using h
  -- the three families of columns
  have hCv : ∑ x, (∑ k, ‖(d.C *ᵥ v k) x‖ ^ 2) ^ 2 / d.mass x ≤
      ((n : ℝ) * (A ^ 4 * S ^ 2 * F)) ^ 2 := by
    have h := frameRate_tri hc (fun x k => (d.C *ᵥ v k) x) (fun _ => A ^ 4 * S ^ 2 * F)
      (fun _ => mul_nonneg (by positivity) hF0) (fun k => by
        rw [hF, hv]
        exact frameRate_Cv hc h43 u (fun x => W x k) (hcol k))
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hβ : ∀ k, ∑ i, ‖(Wᵀ *ᵥ v k) i‖ ^ 2 ≤ S ^ 4 * F := by
    intro k
    refine (frameRate_trans43 hc W hW (v k)).trans ?_
    have h4 : wNorm (4 / 3) d.mass (v k) ^ 4 ≤ F ^ 2 * S ^ 4 := by
      rw [hF, hv]
      exact frameRate_vBound hc u (fun x => W x k) (hcol k)
    have h2 : wNorm (4 / 3) d.mass (v k) ^ 2 ≤ F * S ^ 2 := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hF0 (sq_nonneg _)) ?_
      calc (wNorm (4 / 3) d.mass (v k) ^ 2) ^ 2 = wNorm (4 / 3) d.mass (v k) ^ 4 := by ring
        _ ≤ F ^ 2 * S ^ 4 := h4
        _ = (F * S ^ 2) ^ 2 := by ring
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq ?_
    ring
  have hWW : ∀ γv : Fin n → Fin n → ℂ, (∀ k, ∑ i, ‖γv k i‖ ^ 2 ≤ S ^ 4 * F) →
      ∑ x, (∑ k, ‖(W *ᵥ γv k) x‖ ^ 2) ^ 2 / d.mass x ≤ ((n : ℝ) * (S ^ 6 * F)) ^ 2 := by
    intro γv hγ
    have h := frameRate_tri hc (fun x k => (W *ᵥ γv k) x) (fun _ => S ^ 6 * F)
      (fun _ => mul_nonneg (by positivity) hF0) (fun k => by
        refine (hW4 (γv k)).trans ?_
        have h := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hγ k) 2
        refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
        ring)
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hA1 := hWW (fun k => Wᵀ *ᵥ v k) hβ
  have hA2 := hWW (fun k => star (Wᵀ *ᵥ v k)) (fun k => by
    refine le_of_eq_of_le ?_ (hβ k)
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.star_apply, norm_star])
  -- the covariance bound on the three vectors
  have hcov : ∀ (P : Fin n → Site l → ℂ) (a : ℝ), 0 ≤ a →
      ∑ x, (∑ k, ‖P k x‖ ^ 2) ^ 2 / d.mass x ≤ a ^ 2 →
      ∑ j, ‖∑ z, d.ξ j z * ∑ k, P k z * W z k‖ ^ 2 ≤
        64 / 49 / d.m * (a * ((n : ℝ) * S ^ 2)) := by
    intro P a ha hP
    refine (frameRate_cov hd hQ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact frameRate_mixed hc (fun x k => P k x) (fun x k => W x k) ha (by positivity) hP hWrs
  have b0 := hcov (fun k => d.C *ᵥ v k) _ (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (by positivity) hF0)) hCv
  have b1 := hcov (fun k => W *ᵥ (Wᵀ *ᵥ v k)) _ (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (by positivity) hF0)) hA1
  have b2 := hcov (fun k => W *ᵥ star (Wᵀ *ᵥ v k)) _ (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (by positivity) hF0)) hA2
  obtain ⟨p0, hp0⟩ : ∃ p : Site l → ℂ, p = fun j => ∑ z, d.ξ j z * ∑ k, (d.C *ᵥ v k) z * W z k :=
    ⟨_, rfl⟩
  obtain ⟨p1, hp1⟩ : ∃ p : Site l → ℂ,
      p = fun j => ∑ z, d.ξ j z * ∑ k, (W *ᵥ (Wᵀ *ᵥ v k)) z * W z k := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ p : Site l → ℂ,
      p = fun j => ∑ z, d.ξ j z * ∑ k, (W *ᵥ star (Wᵀ *ᵥ v k)) z * W z k := ⟨_, rfl⟩
  have hsym : ∀ a b, d.C a b = d.C b a := by
    obtain ⟨hCs, -⟩ := frameRate_markov hd hQ
    intro a b
    conv_lhs => rw [← hCs]
    rfl
  have h2I : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hid : ∀ j, ∑ x, star (u x) * N j x / (d.mass x : ℂ) =
      -(2 * p0 j) + (p1 j - (starRingEnd ℂ) (p2 j)) / (2 * Complex.I) := by
    intro j
    have hsplit : ∑ x, star (u x) * N j x / (d.mass x : ℂ) =
        2 * (∑ x, ∑ k, v k x * L j x k) -
          ∑ k, ∑ k', (Ej j k k' : ℂ) * (Wᵀ *ᵥ v k) k' := by
      have e : ∀ x, star (u x) * N j x / (d.mass x : ℂ) =
          2 * (∑ k, v k x * L j x k) -
            ∑ k, ∑ k', (Ej j k k' : ℂ) * (W x k' * v k x) := by
        intro x
        have e1 : star (u x) * (∑ k, L j x k * W x k) / (d.mass x : ℂ) =
            ∑ k, v k x * L j x k := by
          rw [Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun k _ => by rw [hv]; ring
        have e2 : star (u x) * (∑ k, ∑ k', W x k * (Ej j k k' : ℂ) * W x k') /
            (d.mass x : ℂ) = ∑ k, ∑ k', (Ej j k k' : ℂ) * (W x k' * v k x) := by
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun k' _ => by rw [hv]; ring
        rw [hN, ← e1, ← e2]
        ring
      simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [← Finset.mul_sum]
      rfl
    have hpart1 : ∑ x, ∑ k, v k x * L j x k = -p0 j := by
      have e : ∀ z, ∑ k, (d.C *ᵥ v k) z * W z k = ∑ x, ∑ k, v k x * (d.C x z * W z k) := by
        intro z
        simp only [mulVec, dotProduct, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => by
          rw [hsym z x]; ring
      have e' : p0 j = ∑ x, ∑ k, v k x * ∑ a, d.C x a * d.ξ j a * W a k := by
        simp only [hp0, e, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
      rw [e', ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [hL, mul_neg]
    have hpart2 : ∑ k, ∑ k', (Ej j k k' : ℂ) * (Wᵀ *ᵥ v k) k' =
        -((p1 j - (starRingEnd ℂ) (p2 j)) / (2 * Complex.I)) := by
      obtain ⟨s, hs⟩ : ∃ s : Fin n → Fin n → ℂ,
          s = fun k k' => ∑ a, W a k * d.ξ j a * W a k' := ⟨_, rfl⟩
      have hsum : ∀ γv : Fin n → Fin n → ℂ, ∑ k, ∑ k', s k k' * γv k k' =
          ∑ z, d.ξ j z * ∑ k, (W *ᵥ γv k) z * W z k := by
        intro γv
        have e : ∀ z, d.ξ j z * ∑ k, (W *ᵥ γv k) z * W z k =
            ∑ k, ∑ k', (W z k * d.ξ j z * W z k') * γv k k' := by
          intro z
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k' _ => by ring
        simp only [e, hs, Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
      have he : ∀ k k', (Ej j k k' : ℂ) =
          -((s k k' - (starRingEnd ℂ) (s k k')) / (2 * Complex.I)) := by
        intro k k'
        have e : ∑ a, W a k * d.ξ j a * W a k' = s k k' := by rw [hs]
        rw [hE, e, Complex.sub_conj, Complex.ofReal_neg]
        congr 1
        rw [eq_div_iff h2I]
        push_cast
        ring
      have h1 : p1 j = ∑ k, ∑ k', s k k' * (Wᵀ *ᵥ v k) k' := by
        rw [hsum, hp1]
      have h2 : (starRingEnd ℂ) (p2 j) =
          ∑ k, ∑ k', (starRingEnd ℂ) (s k k') * (Wᵀ *ᵥ v k) k' := by
        have h : p2 j = ∑ k, ∑ k', s k k' * (star (Wᵀ *ᵥ v k)) k' := by
          rw [hsum (fun k => star (Wᵀ *ᵥ v k)), hp2]
        rw [h, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [map_mul, Pi.star_apply, Complex.star_def, Complex.conj_conj]
      rw [h1, h2]
      simp only [he, ← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
      ring
    rw [hsplit, hpart1, hpart2]
    ring
  have hb : ∀ j, ‖∑ x, star (u x) * N j x / (d.mass x : ℂ)‖ ^ 2 ≤
      8 * ‖p0 j‖ ^ 2 + (‖p1 j‖ ^ 2 + ‖p2 j‖ ^ 2) := by
    intro j
    have h : ‖∑ x, star (u x) * N j x / (d.mass x : ℂ)‖ ≤
        2 * ‖p0 j‖ + (‖p1 j‖ + ‖p2 j‖) / 2 := by
      rw [hid]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_neg, norm_mul, Complex.norm_two]
      · rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_two, mul_one]
        refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans_eq ?_) zero_le_two
        rw [RCLike.norm_conj]
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    nlinarith [sq_nonneg (2 * ‖p0 j‖ - (‖p1 j‖ + ‖p2 j‖) / 2), sq_nonneg (‖p1 j‖ - ‖p2 j‖)]
  refine (Finset.sum_le_sum fun j _ => hb j).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp0, hp1, hp2]
  have e : 64 / 49 / d.m * (8 * A ^ 4 * S ^ 4 + 2 * S ^ 8) * (n : ℝ) ^ 2 * F =
      8 * (64 / 49 / d.m * ((n : ℝ) * (A ^ 4 * S ^ 2 * F) * ((n : ℝ) * S ^ 2))) +
        (64 / 49 / d.m * ((n : ℝ) * (S ^ 6 * F) * ((n : ℝ) * S ^ 2)) +
          64 / 49 / d.m * ((n : ℝ) * (S ^ 6 * F) * ((n : ℝ) * S ^ 2))) := by ring
  rw [e]
  linarith

end Terms

/-! ## Constant multiples -/

private theorem frameRate_genDiv {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (Φ : RespData l → ℝ) {c : ℝ} (hc : c ≠ 0) (Z : Site l → ℝ) (s : ℝ) :
    genAt H0 E γ (fun d => Φ d / c) Z s = genAt H0 E γ Φ Z s / c := by
  have h1 : deriv (fun t => fOf H0 E γ (fun d => Φ d / c) t Z) s =
      deriv (fun t => fOf H0 E γ Φ t Z) s / c := deriv_div_const _
  have h2 : laplacianAt (fOf H0 E γ (fun d => Φ d / c) s) Z =
      laplacianAt (fOf H0 E γ Φ s) Z / c := by
    have e : fOf H0 E γ (fun d => Φ d / c) s =
        ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c⁻¹ (inv_ne_zero hc)) ∘
          fOf H0 E γ Φ s := by
      funext b
      simp [fOf, div_eq_mul_inv]
    rw [laplacianAt, laplacianAt, e, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ContinuousLinearEquiv.iteratedFDeriv_comp_left]
    simp [div_eq_mul_inv]
  rw [genAt, genAt, h1, h2]
  ring

private theorem frameRate_bracketDiv {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
    (E γ : ℝ) (Φ : RespData l → ℝ) {c : ℝ} (hc : c ≠ 0) (Z : Site l → ℝ) (s : ℝ) :
    bracketAt H0 E γ (fun d => Φ d / c) Z s = bracketAt H0 E γ Φ Z s / c ^ 2 := by
  have e : fOf H0 E γ (fun d => Φ d / c) s =
      ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c⁻¹ (inv_ne_zero hc)) ∘
        fOf H0 E γ Φ s := by
    funext b
    simp [fOf, div_eq_mul_inv]
  rw [bracketAt, bracketAt, e, mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ContinuousLinearEquiv.comp_fderiv]
  simp [div_eq_mul_inv, mul_pow]

/-! ## The bounds -/

/-- (30.5) [low:E:5] and (30.12) [low:E:12]: drift and bracket of `f = F/n²`; `f ≤ C`; the bracket
of `log det B`. The constants depend on the guard and `S₀` only. -/
def FrameRateStmt : Prop :=
  ∀ q J Ac KV K40 S0 : ℝ, 0 ≤ q → q ≤ 1 / 8 → 1 ≤ J → 1 ≤ Ac → 1 ≤ S0 →
    ∃ C m₁ : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l] (n : ℕ) (H0 : Matrix (Site l) (Site l) ℂ)
      (E γ s κ₀ lam : ℝ) (Z : Site l → ℝ) (U : Matrix (Site l) (Fin n) ℝ) (Sf : ℕ → ℝ) (x : Site l),
      RealSym H0 → 0 < γ → m₁ ≤ 1 / γ → (Z, s) ∈ rootDomain' H0 E γ → 0 < κ₀ → 0 < lam →
      lam ≤ 1 / 100 → 1 ≤ n → n * γ ≤ 1 → Uᵀ * U = 1 → Sf 0 ≤ S0 →
      let d := stateData' H0 E γ (Z, s)
      RespGuard d q J Ac KV K40 40 →
      SourceBoundOn d (srcSpace (frameP U) x) (regOf κ₀ lam d) 1 Sf →
      genAt H0 E γ (frameFn κ₀ lam U) Z s ≤
          -frameFn κ₀ lam U d / 2 + C * (lam ^ 2 + n * γ + 1 / n) ∧
        bracketAt H0 E γ (frameFn κ₀ lam U) Z s ≤ C * γ ∧ frameFn κ₀ lam U d ≤ C ∧
        bracketAt H0 E γ (frameLog κ₀ lam U) Z s ≤ C * (n : ℝ) ^ 2 * γ

/-- (30.5) [low:E:5] and (30.12) [low:E:12]. -/
theorem frame_rate (hG : FrameGenStmt) : FrameRateStmt := by
  intro q J Ac KV K40 S0 hq0 hq hJ1 hAc hS0
  obtain ⟨Cs, hCs, m₀, hLD⟩ := resp_localDrift q J Ac KV K40 ⟨hq0, by linarith⟩ hJ1 hAc
  have hJ0 : 0 ≤ J := by linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 64 / 49 * S0 ^ 4 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 64 / 49 * J * Ac ^ 2 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 4 * (4 * Ac ^ 2 * S0 ^ 2 * Cs ^ 2 * J +
      3 * S0 ^ 4 * (σ ^ 2 + Cs ^ 2 * J + 1) + δ * (12 * S0 ^ 2 + 3 * δ) +
      4 * σ * (3 * S0 ^ 2 + 3 * δ) * S0 ^ 2) := ⟨_, rfl⟩
  obtain ⟨CN, hCN⟩ : ∃ CN : ℝ, CN = 8 * (64 / 49) * Real.sqrt J * S0 ^ 2 + 2 * σ * S0 ^ 4 :=
    ⟨_, rfl⟩
  obtain ⟨cB, hcB⟩ : ∃ cB : ℝ, cB = 64 / 49 * (8 * Ac ^ 4 * S0 ^ 4 + 2 * S0 ^ 8) := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := by rw [hσ]; positivity
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hCN0 : 0 ≤ CN := by rw [hCN]; positivity
  have hcB0 : 0 ≤ cB := by rw [hcB]; positivity
  have hS4 : 0 ≤ S0 ^ 4 := by positivity
  have hcBS : 0 ≤ 4 * cB * S0 ^ 4 := by positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 1 + 4 * A + CN + S0 ^ 4 + 4 * cB * S0 ^ 4 +
      64 / 49 * S0 ^ 4 := ⟨_, rfl⟩
  refine ⟨C, max m₀ 1, by rw [hC]; linarith, ?_⟩
  intro l _ n H0 E γ s κ₀ lam Z U Sf x hH hγ hm hp hκ hlam hlam1 hn hnγ hU hSf d hguard hsrc
  -- the frozen state
  obtain ⟨hdm, hdβ, hroot, hdG, -⟩ := dynGenR_state H0 E γ Z s hH hγ hp
  have hd : StatePt (respHam' H0 Z) E d := ⟨dynGenR_ham H0 hH Z, hdm, hdβ, hroot, hdG⟩
  have hmγ : 64 / 49 / d.m = 64 / 49 * γ := by
    change 64 / 49 / (1 / γ) = 64 / 49 * γ
    rw [div_div_eq_mul_div, div_one]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hγ1 : γ ≤ 1 := by nlinarith
  have hγnγ : γ ≤ n * γ := by nlinarith
  obtain ⟨-, t₁, t₂, ht₂, htt, hv, hVc⟩ := hLD l (respHam' H0 Z) E d (dynGenR_ham H0 hH Z).1
    (dynGenR_ham H0 hH Z).2 hdβ (le_trans (le_max_left _ _) hm) hroot hdG hguard
  have ht2 : t₂ ^ 2 ≤ Cs ^ 2 * J * γ := by
    have h1 : 0 ≤ t₁ := (norm_nonneg _).trans (hv 0)
    have h2 : t₂ ≤ Cs * Real.sqrt (J * γ) := by
      have e : J / d.m = J * γ := by
        change J / (1 / γ) = J * γ
        rw [div_div_eq_mul_div, div_one]
      rw [e] at htt
      linarith
    refine (pow_le_pow_left₀ ht₂ h2 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hJ0 hγ.le)]
    ring
  obtain ⟨hgap, hJa, h43, -, -, -⟩ := hguard
  have hQ : OpNormLe (analyticQ d.G d.β) (1 / 8) := fun v =>
    (hgap v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0 hq 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hJ' : ∀ a, ∑ b, d.mass b * d.D a b ^ 2 ≤ J := by
    intro a
    have e : ∑ b, d.mass b * d.D a b ^ 2 =
        ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2 :=
      Finset.sum_congr rfl fun b _ => by rw [mul_zero, pow_zero, mul_one]
    rw [e]
    exact le_trans (le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove a) hJa
  obtain ⟨-, hskew, -, -⟩ := frameRate_markov hd hQ
  have hc := frameRate_massPos hd
  -- the normalized columns
  have hB := (frame_gram (lam := lam) hd hκ U).2.1
  obtain ⟨T, hT, hTB⟩ := frameRate_factor hB
  obtain ⟨W, hW⟩ : ∃ W, W = frameX U d * T.map (fun t => (t : ℂ)) := ⟨_, rfl⟩
  have hgram := frameRate_gramW hd hκ U hTB
  rw [← hW] at hgram
  obtain ⟨hBi, hrows⟩ := frameRate_rows hT
  rw [← hW] at hrows
  have hreg : 0 ≤ regOf κ₀ lam d :=
    (mul_pos hκ (Real.rpow_pos_of_pos (mul_pos hdm hdβ) _)).le
  have hW2 : ∀ α : Fin n → ℂ, ∑ y, ‖(W *ᵥ α) y‖ ^ 2 ≤ ∑ k, ‖α k‖ ^ 2 := by
    intro α
    have h := frameRate_quad hgram α
    have : 0 ≤ regOf κ₀ lam d * ∑ k, ‖(T.map (fun t => (t : ℂ)) *ᵥ α) k‖ ^ 2 :=
      mul_nonneg hreg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  have hWs : ∀ α : Fin n → ℂ, wNorm 4 d.mass (W *ᵥ α) ≤ S0 * Real.sqrt (∑ k, ‖α k‖ ^ 2) := by
    intro α
    rw [hW]
    exact frameRate_source hd hκ hU hTB hSf hsrc α
  have hW4 : ∀ α : Fin n → ℂ, ∑ y, ‖(W *ᵥ α) y‖ ^ 4 / d.mass y ≤
      S0 ^ 4 * (∑ k, ‖α k‖ ^ 2) ^ 2 := by
    intro α
    rw [← frameRate_four hc]
    refine (pow_le_pow_left₀ (frameRate_wNorm0 hc _ _) (hWs α) 4).trans_eq ?_
    have h0 : 0 ≤ ∑ k, ‖α k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [mul_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul (Real.sqrt _), Real.sq_sqrt h0]
  have hcolW : ∀ k, ∑ y, ‖W y k‖ ^ 2 ≤ 1 ∧ ∑ y, ‖W y k‖ ^ 4 / d.mass y ≤ (S0 ^ 2) ^ 2 := by
    intro k
    have e1 : ∑ i, ‖(Pi.single k 1 : Fin n → ℂ) i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    have h1 := hW2 (Pi.single k 1)
    have h2 := hW4 (Pi.single k 1)
    rw [e1] at h1 h2
    rw [one_pow, mul_one] at h2
    simp only [mulVec_single_one, col_apply] at h1 h2
    exact ⟨h1, h2.trans_eq (by ring)⟩
  have hWrs : ∑ y, (∑ k, ‖W y k‖ ^ 2) ^ 2 / d.mass y ≤ (n * S0 ^ 2) ^ 2 := by
    have h := frameRate_tri hc (fun y k => W y k) (fun _ => S0 ^ 2) (fun _ => sq_nonneg _)
      (fun k => (hcolW k).2)
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have htr : ∑ y, ∑ k, ‖W y k‖ ^ 2 ≤ n := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun k _ => (hcolW k).1).trans_eq ?_
    simp
  -- the noise
  obtain ⟨Ej, hEj⟩ : ∃ Ej : Site l → Matrix (Fin n) (Fin n) ℝ,
      Ej = fun j => Tᵀ * frameN U d (d.ξ j) * T := ⟨_, rfl⟩
  have hE : ∀ j k k', Ej j k k' = -(∑ a, W a k * d.ξ j a * W a k').im := by
    intro j k k'
    rw [hEj, hW]
    exact frameRate_Eentry U T (d.ξ j) k k'
  obtain ⟨Ec, hEc⟩ : ∃ Ec : Site l → Matrix (Fin n) (Fin n) ℂ,
      Ec = fun j => (Ej j).map (fun t => (t : ℂ)) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Site l → Matrix (Site l) (Fin n) ℂ,
      L = fun j => -(d.C * diagonal (d.ξ j) * W) := ⟨_, rfl⟩
  have hLe : ∀ j y k, L j y k = -∑ a, d.C y a * d.ξ j a * W a k := by
    intro j y k
    rw [hL]
    simp only [Matrix.neg_apply]
    rw [Matrix.mul_apply]
    simp only [mul_diagonal]
  obtain ⟨M, hM⟩ : ∃ M, M = (∑ j, Ec j * Ec j) -
      (Tᵀ * frameDr κ₀ lam U d * T).map (fun t => (t : ℂ)) := ⟨_, rfl⟩
  have hexp := frameRate_expand (κ₀ := κ₀) (lam := lam) hT hW (Ec := Ec)
    (fun j => by rw [hEc, hEj]) (L := L) (fun j => by rw [hL]) hM
  have hNx : ∀ j y, frameNx κ₀ lam U d j y = 2 * (∑ k, L j y k * W y k) -
      (∑ k, ∑ k', W y k * (Ej j k k' : ℂ) * W y k') := by
    intro j y
    rw [(hexp y).1 j, hEc]
    rfl
  -- the functionals
  obtain ⟨F, hF⟩ : ∃ F, F = frameF κ₀ lam U d := ⟨_, rfl⟩
  have hFu : F = ∑ y, ‖frameu κ₀ lam U d y‖ ^ 2 / d.mass y := by rw [hF, frameF]
  have hF0 : 0 ≤ F := hFu ▸ Finset.sum_nonneg fun y _ => div_nonneg (sq_nonneg _) (hc y).le
  have hFn : F ≤ (n * S0 ^ 2) ^ 2 := by
    refine le_trans ?_ hWrs
    rw [hFu]
    refine Finset.sum_le_sum fun y _ => div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (hc y).le
    rw [(hrows y).2]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => norm_pow _ _)
  have hu : ∀ y, frameu κ₀ lam U d y = ∑ k, W y k ^ 2 := fun y => (hrows y).2
  obtain ⟨hgL, hbL, hgF, hbF⟩ := hG l n H0 E γ s κ₀ lam Z U hH hγ hp hκ
  have hX : 0 ≤ lam ^ 2 + n * γ := by positivity
  have hfn : frameFn κ₀ lam U = fun d => frameF κ₀ lam U d / (n : ℝ) ^ 2 := rfl
  have hn2 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ hn0.ne'
  have hfd : frameFn κ₀ lam U d = F / (n : ℝ) ^ 2 := by rw [hF]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the drift
    have hrem : ∑ y, ‖frameDx κ₀ lam U d y -
        ∑ j, ∑ k, (∑ a, d.C y a * d.Zdir j a * W a k) ^ 2‖ ^ 2 / d.mass y ≤
        A * (n : ℝ) ^ 2 * (lam ^ 2 + n * γ) := by
      obtain ⟨L0, hL0⟩ : ∃ L0 : Site l → Matrix (Site l) (Fin n) ℂ,
          L0 = fun j => Matrix.of fun y k => -∑ a, d.C y a * d.Zdir j a * W a k := ⟨_, rfl⟩
      have hL0e : ∀ j y k, L0 j y k = -∑ a, d.C y a * d.Zdir j a * W a k := fun j y k => by
        rw [hL0]
        rfl
      have hL0sq : ∀ j y k, L0 j y k ^ 2 = (∑ a, d.C y a * d.Zdir j a * W a k) ^ 2 :=
        fun j y k => by rw [hL0e, neg_sq]
      have hH1 : ∑ y, (∑ k, ‖(d.C * d.Vc * W) y k‖ ^ 2) ^ 2 / d.mass y ≤
          (n * (Ac ^ 2 * t₂ ^ 2)) ^ 2 := by
        have h := frameRate_tri hc (fun y k => (d.C * d.Vc * W) y k) (fun _ => Ac ^ 2 * t₂ ^ 2)
          (fun _ => by positivity) (fun k => by
            have e : (fun y => (d.C * d.Vc * W) y k) = d.C *ᵥ (d.Vc *ᵥ fun a => W a k) := by
              funext y
              rw [mulVec_mulVec]
              rfl
            have h := frameRate_dualC hc (by linarith : (0 : ℝ) ≤ Ac) hskew h43
              (d.Vc *ᵥ fun a => W a k)
            rw [← e] at h
            refine h.trans ?_
            have h2 : ∑ a, ‖(d.Vc *ᵥ fun a => W a k) a‖ ^ 2 ≤ t₂ ^ 2 :=
              (hVc _).trans (mul_le_of_le_one_right (sq_nonneg _) (hcolW k).1)
            have h3 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) h2 2
            refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
            ring)
        rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      have hτ0 : 0 ≤ (n : ℝ) * (σ * γ) := by positivity
      have hEcol : ∀ z : Fin n → ℂ, ∑ j, ∑ k, ‖(Ec j *ᵥ z) k‖ ^ 2 ≤
          n * (σ * γ) * ∑ k, ‖z k‖ ^ 2 := by
        intro z
        have h := frameRate_colE hd hQ hE hW4 z
        rw [hmγ] at h
        rw [hEc, hσ]
        refine h.trans_eq ?_
        ring
      have hMb : ∀ v : Fin n → ℂ, ∑ k, ‖(M *ᵥ v) k‖ ^ 2 ≤
          (n * (σ * γ) + t₂ + lam) ^ 2 * ∑ k, ‖v k‖ ^ 2 := by
        intro v
        have hV0 : 0 ≤ ∑ k, ‖v k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hEh : ∀ j, (Ec j)ᴴ = Ec j := by
          intro j
          have hs : (Ej j)ᵀ = Ej j := by
            ext a b
            rw [transpose_apply, hE, hE]
            congr 2
            exact Finset.sum_congr rfl fun y _ => by ring
          rw [hEc]
          dsimp only
          rw [frameRate_liftH, ← transpose_map, hs]
        have h1 := frameRate_sqSum Ec hEh hτ0 hEcol v
        have h2 := frameRate_imOp (Wᵀ * d.Vc * W) (t := t₂) (fun z => by
          have e : (Wᵀ * d.Vc * W) *ᵥ z = Wᵀ *ᵥ (d.Vc *ᵥ (W *ᵥ z)) := by
            rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
          rw [e]
          refine (frameRate_transLe W hW2 _).trans ((hVc _).trans ?_)
          exact mul_le_mul_of_nonneg_left (hW2 z) (sq_nonneg _)) v
        have h3 : ∑ k, ‖v k - ((Wᴴ * W) *ᵥ v) k‖ ^ 2 ≤ 1 ^ 2 * ∑ k, ‖v k‖ ^ 2 := by
          rw [one_pow, one_mul]
          obtain ⟨y, hy⟩ : ∃ y, y = Wᴴ *ᵥ (W *ᵥ v) := ⟨_, rfl⟩
          have hy' : (Wᴴ * W) *ᵥ v = y := by rw [hy, mulVec_mulVec]
          have hdot : star v ⬝ᵥ y = ((∑ a, ‖(W *ᵥ v) a‖ ^ 2 : ℝ) : ℂ) := by
            rw [hy, frameRate_mulVecSq, mulVec_mulVec]
          have hyle : ∑ k, ‖y k‖ ^ 2 ≤ ∑ a, ‖(W *ᵥ v) a‖ ^ 2 := by
            have e : y = star (Wᵀ *ᵥ star (W *ᵥ v)) := by
              rw [hy]
              funext k
              simp only [Pi.star_apply, mulVec, dotProduct, star_sum, star_mul', star_star,
                transpose_apply, conjTranspose_apply]
            have h := frameRate_transLe W hW2 (star (W *ᵥ v))
            have e1 : ∑ k, ‖y k‖ ^ 2 = ∑ k, ‖(Wᵀ *ᵥ star (W *ᵥ v)) k‖ ^ 2 := by
              rw [e]
              exact Finset.sum_congr rfl fun k _ => by rw [Pi.star_apply, norm_star]
            have e2 : ∑ a, ‖(star (W *ᵥ v)) a‖ ^ 2 = ∑ a, ‖(W *ᵥ v) a‖ ^ 2 :=
              Finset.sum_congr rfl fun a _ => by rw [Pi.star_apply, norm_star]
            rw [e1, ← e2]
            exact h
          have hexpand : ∀ k, ‖v k - y k‖ ^ 2 =
              ‖v k‖ ^ 2 + ‖y k‖ ^ 2 - 2 * (star (v k) * y k).re := by
            intro k
            rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
            have e : (v k * (starRingEnd ℂ) (y k)).re = (star (v k) * y k).re := by
              simp [Complex.mul_re]
            rw [e]
          have hre : ∑ k, (star (v k) * y k).re = ∑ a, ‖(W *ᵥ v) a‖ ^ 2 := by
            have h := congrArg Complex.re hdot
            rw [Complex.ofReal_re] at h
            rw [← h, dotProduct, Complex.re_sum]
            rfl
          rw [hy']
          simp only [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hre]
          have : 0 ≤ ∑ a, ‖(W *ᵥ v) a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          linarith
        have hMsplit : ∀ k, (M *ᵥ v) k = (∑ j, Ec j *ᵥ (Ec j *ᵥ v)) k +
            (-(((Wᵀ * d.Vc * W).map Complex.im).map (fun t => (t : ℂ)) *ᵥ v) k +
              (lam : ℂ) * (v k - ((Wᴴ * W) *ᵥ v) k)) := by
          intro k
          have hTt : (regOf κ₀ lam d : ℂ) • ((T.map (fun t => (t : ℂ)))ᴴ *
              T.map (fun t => (t : ℂ))) = 1 - Wᴴ * W := by
            rw [← hgram]
            abel
          have hmap : (Tᵀ * frameDr κ₀ lam U d * T).map (fun t => (t : ℂ)) =
              ((Wᵀ * d.Vc * W).map Complex.im).map (fun t => (t : ℂ)) -
                (lam : ℂ) • ((regOf κ₀ lam d : ℂ) • ((T.map (fun t => (t : ℂ)))ᴴ *
                  T.map (fun t => (t : ℂ)))) := by
            have e : Tᵀ * frameDr κ₀ lam U d * T = (Wᵀ * d.Vc * W).map Complex.im -
                (lam * regOf κ₀ lam d) • (Tᵀ * T) := by
              have e0 : Tᵀ * ((frameX U d)ᵀ * d.Vc * frameX U d).map Complex.im * T =
                  (Wᵀ * d.Vc * W).map Complex.im := by
                rw [frameRate_mapIm, hW, transpose_mul]
                simp only [Matrix.mul_assoc]
              rw [frameDr, Matrix.mul_sub, Matrix.sub_mul, e0, Matrix.mul_smul, Matrix.smul_mul,
                Matrix.mul_one]
            have e1 : (Tᵀ * T).map (fun t => (t : ℂ)) =
                (T.map (fun t => (t : ℂ)))ᴴ * T.map (fun t => (t : ℂ)) := by
              rw [frameRate_lift, frameRate_liftH, transpose_map]
            rw [e, smul_smul, ← Complex.ofReal_mul, ← e1]
            ext a b
            simp [Matrix.sub_apply]
          rw [hM, hmap, hTt, sub_mulVec, sub_mulVec, smul_mulVec, sub_mulVec, one_mulVec,
            sum_mulVec]
          simp only [mulVec_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        have h4 : ∑ k, ‖-(((Wᵀ * d.Vc * W).map Complex.im).map (fun t => (t : ℂ)) *ᵥ v) k‖ ^ 2 ≤
            t₂ ^ 2 * ∑ k, ‖v k‖ ^ 2 := by
          simp only [norm_neg]
          exact h2
        have h5 : ∑ k, ‖(lam : ℂ) * (v k - ((Wᴴ * W) *ᵥ v) k)‖ ^ 2 ≤
            lam ^ 2 * ∑ k, ‖v k‖ ^ 2 := by
          simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
            ← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left (h3.trans_eq ?_) (sq_nonneg _)
          rw [one_pow, one_mul]
        have h6 := frameRate_l2add _ _ ht₂ hlam.le hV0 h4 h5
        have h7 := frameRate_l2add _ _ hτ0 (add_nonneg ht₂ hlam.le) hV0 h1 h6
        simp only [hMsplit]
        refine h7.trans_eq ?_
        ring
      have hΔ : ∑ y, (∑ p : Site l × Fin n, ‖L p.1 y p.2 - L0 p.1 y p.2‖ ^ 2) ^ 2 / d.mass y ≤
          (n * (δ * γ)) ^ 2 := by
        obtain ⟨g, hg⟩ : ∃ g : Site l × Fin n → Site l → ℂ,
            g = fun p a => (d.ξ p.1 a - d.Zdir p.1 a) * W a p.2 := ⟨_, rfl⟩
        have e : ∀ (p : Site l × Fin n) y, L p.1 y p.2 - L0 p.1 y p.2 = -(d.C *ᵥ g p) y := by
          intro p y
          rw [hLe, hL0e, hg, mulVec, dotProduct, neg_sub_neg, ← Finset.sum_sub_distrib,
            ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun a _ => by ring
        have h := frameRate_tri hc (fun y p => (d.C *ᵥ g p) y)
          (fun p => Ac ^ 2 * ∑ a, ‖g p a‖ ^ 2)
          (fun p => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          (fun p => (frameRate_dualC hc (by linarith : (0 : ℝ) ≤ Ac) hskew h43 (g p)).trans_eq
            (by ring))
        have hsum : ∑ p, Ac ^ 2 * ∑ a, ‖g p a‖ ^ 2 ≤ n * (δ * γ) := by
          have h1 : ∑ p : Site l × Fin n, ∑ a, ‖g p a‖ ^ 2 =
              ∑ a, (∑ j, ‖d.ξ j a - d.Zdir j a‖ ^ 2) * ∑ k, ‖W a k‖ ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
              rw [hg, norm_mul, mul_pow]
          have h2 : ∑ a, (∑ j, ‖d.ξ j a - d.Zdir j a‖ ^ 2) * ∑ k, ‖W a k‖ ^ 2 ≤
              64 / 49 * γ * J * n := by
            have h3 : ∀ a, ∑ j, ‖d.ξ j a - d.Zdir j a‖ ^ 2 ≤ 64 / 49 * γ * J := fun a => by
              have h := frameRate_err hd hQ hJ' a
              rwa [hmγ] at h
            refine (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (h3 a)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left htr (by positivity)
          rw [← Finset.mul_sum, h1]
          refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq ?_
          rw [hδ]
          ring
        have e2 : ∑ y, (∑ p : Site l × Fin n, ‖L p.1 y p.2 - L0 p.1 y p.2‖ ^ 2) ^ 2 /
            d.mass y = ∑ y, (∑ p, ‖(d.C *ᵥ g p) y‖ ^ 2) ^ 2 / d.mass y :=
          Finset.sum_congr rfl fun y _ => by simp only [e, norm_neg]
        rw [e2]
        exact h.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun p _ =>
          mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hsum 2)
      have h0 : ∑ y, (∑ p : Site l × Fin n, ‖L0 p.1 y p.2‖ ^ 2) ^ 2 / d.mass y ≤
          (n * S0 ^ 2) ^ 2 := by
        have h := frameRate_bare hd hQ W
        simp only [hL0e, norm_neg]
        exact h.trans hWrs
      have hR := frameRate_rem hd W (d.C * d.Vc * W) M L L0 Ec (a1 := n * S0 ^ 2)
        (a2 := n * (Ac ^ 2 * t₂ ^ 2)) (aD := n * (δ * γ)) (τ := n * (σ * γ))
        (τM := n * (σ * γ) + t₂ + lam) (by positivity) (by positivity) (by positivity) hτ0
        hWrs hH1 hMb hΔ h0 hEcol (fun y => frameDx κ₀ lam U d y -
          ∑ j, ∑ k, (∑ a, d.C y a * d.Zdir j a * W a k) ^ 2) (fun y => by
          rw [(hexp y).2]
          simp only [hL0sq]
          ring)
      refine hR.trans ?_
      have hX1 : γ ≤ lam ^ 2 + n * γ := le_trans hγnγ (le_add_of_nonneg_left (sq_nonneg _))
      have hX2 : n * γ ≤ lam ^ 2 + n * γ := le_add_of_nonneg_left (sq_nonneg _)
      have hX3 : lam ^ 2 ≤ lam ^ 2 + n * γ := le_add_of_nonneg_right (by positivity)
      have hnγ0 : 0 ≤ (n : ℝ) * γ := by positivity
      have hnγ2 : (n * γ) ^ 2 ≤ n * γ := by
        rw [sq]
        exact mul_le_of_le_one_left hnγ0 hnγ
      have ht2X : t₂ ^ 2 ≤ Cs ^ 2 * J * (lam ^ 2 + n * γ) :=
        ht2.trans (mul_le_mul_of_nonneg_left hX1 (by positivity))
      have r1 : 4 * ((n * (Ac ^ 2 * t₂ ^ 2)) * (n * S0 ^ 2)) ≤
          (n : ℝ) ^ 2 * (lam ^ 2 + n * γ) * (4 * Ac ^ 2 * S0 ^ 2 * Cs ^ 2 * J) := by
        have h := mul_le_mul_of_nonneg_left ht2X
          (by positivity : 0 ≤ 4 * (n : ℝ) ^ 2 * Ac ^ 2 * S0 ^ 2)
        nlinarith only [h]
      have r2 : (n * (σ * γ) + t₂ + lam) ^ 2 * (n * S0 ^ 2) ^ 2 ≤
          (n : ℝ) ^ 2 * (lam ^ 2 + n * γ) * (3 * S0 ^ 4 * (σ ^ 2 + Cs ^ 2 * J + 1)) := by
        have h3 : (n * (σ * γ) + t₂ + lam) ^ 2 ≤
            3 * ((n * (σ * γ)) ^ 2 + t₂ ^ 2 + lam ^ 2) := by
          nlinarith only [sq_nonneg (n * (σ * γ) - t₂), sq_nonneg (t₂ - lam),
            sq_nonneg (n * (σ * γ) - lam)]
        have h4 : (n * (σ * γ)) ^ 2 ≤ σ ^ 2 * (lam ^ 2 + n * γ) := by
          have e : (n * (σ * γ)) ^ 2 = σ ^ 2 * (n * γ) ^ 2 := by ring
          rw [e]
          exact mul_le_mul_of_nonneg_left (hnγ2.trans hX2) (sq_nonneg _)
        have h5 : (n * (σ * γ) + t₂ + lam) ^ 2 ≤
            3 * ((σ ^ 2 + Cs ^ 2 * J + 1) * (lam ^ 2 + n * γ)) :=
          h3.trans (by linarith only [h4, ht2X, hX3])
        refine (mul_le_mul_of_nonneg_right h5 (sq_nonneg _)).trans_eq ?_
        ring
      have r3 : n * (δ * γ) * (12 * (n * S0 ^ 2) + 3 * (n * (δ * γ))) ≤
          (n : ℝ) ^ 2 * (lam ^ 2 + n * γ) * (δ * (12 * S0 ^ 2 + 3 * δ)) := by
        have h1 : δ * γ ≤ δ := mul_le_of_le_one_right hδ0 hγ1
        have h2 : 12 * (n * S0 ^ 2) + 3 * (n * (δ * γ)) ≤ n * (12 * S0 ^ 2 + 3 * δ) := by
          have := mul_le_mul_of_nonneg_left h1 hn0.le
          linarith only [this]
        have h3 : n * (δ * γ) ≤ n * (δ * (lam ^ 2 + n * γ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX1 hδ0) hn0.le
        refine (mul_le_mul h3 h2 (by positivity) (by positivity)).trans_eq ?_
        ring
      have r4 : 4 * (n * (σ * γ)) * ((3 * (n * S0 ^ 2) + 3 * (n * (δ * γ))) * (n * S0 ^ 2)) ≤
          (n : ℝ) ^ 2 * (lam ^ 2 + n * γ) * (4 * σ * (3 * S0 ^ 2 + 3 * δ) * S0 ^ 2) := by
        have h1 : δ * γ ≤ δ := mul_le_of_le_one_right hδ0 hγ1
        have h2 : 3 * (n * S0 ^ 2) + 3 * (n * (δ * γ)) ≤ n * (3 * S0 ^ 2 + 3 * δ) := by
          have := mul_le_mul_of_nonneg_left h1 hn0.le
          linarith only [this]
        have h3 : 4 * (n * (σ * γ)) ≤ 4 * σ * (lam ^ 2 + n * γ) := by
          have := mul_le_mul_of_nonneg_left hX2 (by positivity : 0 ≤ 4 * σ)
          linarith only [this]
        refine (mul_le_mul h3 (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
          (by positivity)).trans_eq ?_
        ring
      have eA : A * (n : ℝ) ^ 2 * (lam ^ 2 + n * γ) =
          4 * ((n : ℝ) ^ 2 * (lam ^ 2 + n * γ) * (4 * Ac ^ 2 * S0 ^ 2 * Cs ^ 2 * J) +
            (n : ℝ) ^ 2 * (lam ^ 2 + n * γ) * (3 * S0 ^ 4 * (σ ^ 2 + Cs ^ 2 * J + 1)) +
            (n : ℝ) ^ 2 * (lam ^ 2 + n * γ) * (δ * (12 * S0 ^ 2 + 3 * δ)) +
            (n : ℝ) ^ 2 * (lam ^ 2 + n * γ) * (4 * σ * (3 * S0 ^ 2 + 3 * δ) * S0 ^ 2)) := by
        rw [hA]
        ring
      rw [eA]
      linarith only [r1, r2, r3, r4]
    have hT0 := frameRate_T0norm hd hQ W (frameu κ₀ lam U d) hu
    rw [← hFu] at hT0
    have hNs := frameRate_noise hd hQ W hE hJ' hJ0 hW4 L hLe
      (fun j y => frameNx κ₀ lam U d j y) hNx (a1 := n * S0 ^ 2) hWrs htr
    have hNs' : ∑ j, ∑ y, ‖frameNx κ₀ lam U d j y‖ ^ 2 / d.mass y ≤ CN * n := by
      refine hNs.trans ?_
      rw [hmγ, hCN, hσ]
      have h1 : (64 / 49 * γ * S0 ^ 4) * ((n : ℝ) * S0 ^ 2) ^ 2 ≤
          64 / 49 * S0 ^ 4 * S0 ^ 4 * n := by
        have e : (64 / 49 * γ * S0 ^ 4) * ((n : ℝ) * S0 ^ 2) ^ 2 =
            (64 / 49 * S0 ^ 4 * S0 ^ 4 * n) * (n * γ) := by ring
        rw [e]
        exact mul_le_of_le_one_right (by positivity) hnγ
      nlinarith only [h1]
    have hgen : genAt H0 E γ (frameF κ₀ lam U) Z s ≤
        -F / 2 + 4 * (A * (n : ℝ) ^ 2 * (lam ^ 2 + n * γ)) + CN * n := by
      rw [hgF, ← hF]
      have hpt : ∀ y, 2 * ((star (frameu κ₀ lam U d y) * frameDx κ₀ lam U d y).re / d.mass y) ≤
          (3 / 8) * (‖frameu κ₀ lam U d y‖ ^ 2 / d.mass y) +
          8 * (‖∑ j, ∑ k, (∑ a, d.C y a * d.Zdir j a * W a k) ^ 2‖ ^ 2 / d.mass y) +
          4 * (‖frameDx κ₀ lam U d y -
            ∑ j, ∑ k, (∑ a, d.C y a * d.Zdir j a * W a k) ^ 2‖ ^ 2 / d.mass y) := by
        intro y
        obtain ⟨t, ht⟩ : ∃ t, t = ∑ j, ∑ k, (∑ a, d.C y a * d.Zdir j a * W a k) ^ 2 := ⟨_, rfl⟩
        rw [← ht]
        have h1 : (star (frameu κ₀ lam U d y) * frameDx κ₀ lam U d y).re ≤
            ‖frameu κ₀ lam U d y‖ * ‖t‖ +
              ‖frameu κ₀ lam U d y‖ * ‖frameDx κ₀ lam U d y - t‖ := by
          refine (Complex.re_le_norm _).trans ?_
          rw [norm_mul, norm_star, ← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have h := norm_add_le t (frameDx κ₀ lam U d y - t)
          rwa [add_sub_cancel] at h
        have h2 : 2 * (star (frameu κ₀ lam U d y) * frameDx κ₀ lam U d y).re ≤
            (3 / 8) * ‖frameu κ₀ lam U d y‖ ^ 2 + 8 * ‖t‖ ^ 2 +
              4 * ‖frameDx κ₀ lam U d y - t‖ ^ 2 := by
          nlinarith only [h1, sq_nonneg (‖frameu κ₀ lam U d y‖ - 8 * ‖t‖),
            sq_nonneg (‖frameu κ₀ lam U d y‖ - 4 * ‖frameDx κ₀ lam U d y - t‖)]
        have h3 := div_le_div_of_nonneg_right h2 (hc y).le
        simp only [add_div, mul_div_assoc] at h3
        exact h3
      have h1 := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpt y
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
      rw [← hFu] at h1
      linarith only [h1, hT0, hrem, hNs', hF0]
    rw [hfn, frameRate_genDiv H0 E γ (frameF κ₀ lam U) hn2, ← hfn, hfd, div_le_iff₀ (by positivity)]
    refine hgen.trans ?_
    have e : (-(F / (n : ℝ) ^ 2) / 2 + C * (lam ^ 2 + n * γ + 1 / n)) * (n : ℝ) ^ 2 =
        -F / 2 + C * (n : ℝ) ^ 2 * (lam ^ 2 + n * γ) + C * n := by
      have := hn0.ne'
      field_simp
      ring
    rw [e]
    have h1 : 4 * A ≤ C := by rw [hC]; linarith
    have h2 : CN ≤ C := by rw [hC]; linarith
    have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (sq_nonneg (n : ℝ)) hX)
    have h4 := mul_le_mul_of_nonneg_right h2 hn0.le
    linarith only [h3, h4]
  · -- the bracket of `f`
    have hbr := frameRate_bracket hd hQ W hE h43 hWs hW4 hWrs (frameu κ₀ lam U d) L hLe
      (fun j y => frameNx κ₀ lam U d j y) hNx
    rw [← hFu, hmγ] at hbr
    have h1 : bracketAt H0 E γ (frameF κ₀ lam U) Z s ≤
        4 * (64 / 49 * γ * (8 * Ac ^ 4 * S0 ^ 4 + 2 * S0 ^ 8) * (n : ℝ) ^ 2 * F) := by
      rw [hbF]
      refine le_trans (Finset.sum_le_sum fun j _ => ?_) (le_trans
        (le_of_eq (Finset.mul_sum _ _ _).symm) (mul_le_mul_of_nonneg_left hbr (by norm_num)))
      have e : ∑ y, (star (frameu κ₀ lam U d y) * frameNx κ₀ lam U d j y).re / d.mass y =
          (∑ y, star (frameu κ₀ lam U d y) * frameNx κ₀ lam U d j y / (d.mass y : ℂ)).re := by
        rw [Complex.re_sum]
        exact Finset.sum_congr rfl fun y _ => (Complex.div_ofReal_re _ _).symm
      have hre : ∀ z : ℂ, (2 : ℝ) ^ 2 * z.re ^ 2 ≤ 4 * ‖z‖ ^ 2 := fun z => by
        have h := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm z) 2
        rw [sq_abs] at h
        linarith
      rw [e, mul_pow]
      exact hre _
    have h2 : 4 * (64 / 49 * γ * (8 * Ac ^ 4 * S0 ^ 4 + 2 * S0 ^ 8) * (n : ℝ) ^ 2 * F) ≤
        4 * cB * S0 ^ 4 * γ * ((n : ℝ) ^ 2) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hFn
        (by positivity : 0 ≤ 4 * (cB * γ) * (n : ℝ) ^ 2)
      have e1 : 4 * (64 / 49 * γ * (8 * Ac ^ 4 * S0 ^ 4 + 2 * S0 ^ 8) * (n : ℝ) ^ 2 * F) =
          4 * (cB * γ) * (n : ℝ) ^ 2 * F := by rw [hcB]; ring
      have e2 : 4 * (cB * γ) * (n : ℝ) ^ 2 * (n * S0 ^ 2) ^ 2 =
          4 * cB * S0 ^ 4 * γ * ((n : ℝ) ^ 2) ^ 2 := by ring
      rw [e1, ← e2]
      exact h
    rw [hfn, frameRate_bracketDiv H0 E γ (frameF κ₀ lam U) hn2, div_le_iff₀ (by positivity)]
    refine (h1.trans h2).trans ?_
    have h3 : 4 * cB * S0 ^ 4 ≤ C := by rw [hC]; linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hγ.le) (by positivity)
  · -- `f ≤ C`
    rw [hfd, div_le_iff₀ (by positivity)]
    refine hFn.trans ?_
    have e : ((n : ℝ) * S0 ^ 2) ^ 2 = S0 ^ 4 * (n : ℝ) ^ 2 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (sq_nonneg _)
  · -- the bracket of `log det B`
    have htrE : ∀ j, ((frameB κ₀ lam U d)⁻¹ * frameN U d (d.ξ j)).trace =
        -(∑ a, d.ξ j a * frameu κ₀ lam U d a).im := by
      intro j
      have e1 : ((frameB κ₀ lam U d)⁻¹ * frameN U d (d.ξ j)).trace = (Ej j).trace := by
        rw [hT, hEj, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
        dsimp only
        rw [Matrix.mul_assoc]
      have e2 : ∑ a, d.ξ j a * frameu κ₀ lam U d a = ∑ k, ∑ a, W a k * d.ξ j a * W a k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hu, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [e1, e2, Complex.im_sum, ← Finset.sum_neg_distrib, Matrix.trace]
      exact Finset.sum_congr rfl fun k _ => hE j k k
    rw [hbL]
    have h1 : ∑ j, ((frameB κ₀ lam U d)⁻¹ * frameN U d (d.ξ j)).trace ^ 2 ≤
        64 / 49 * γ * F := by
      have h2 := frameRate_cov hd hQ (frameu κ₀ lam U d)
      rw [hmγ, ← hFu] at h2
      refine le_trans (Finset.sum_le_sum fun j _ => ?_) h2
      rw [htrE, neg_sq]
      exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact Complex.abs_im_le_norm _)
    refine h1.trans ?_
    have h3 : 64 / 49 * S0 ^ 4 ≤ C := by rw [hC]; linarith
    have h4 := mul_le_mul_of_nonneg_left hFn (by positivity : (0 : ℝ) ≤ 64 / 49 * γ)
    refine h4.trans ?_
    have e : 64 / 49 * γ * ((n : ℝ) * S0 ^ 2) ^ 2 = 64 / 49 * S0 ^ 4 * ((n : ℝ) ^ 2 * γ) := by
      ring
    rw [e, mul_assoc C]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)

/-- The drift of the logarithmic determinant (§30.1, before (30.7) [low:E:7]): at most `−c₂n
min(nγ, λ)` as long as `F ≤ ε₀n²`; `ε₀ < c₀/4` and `c₂` are fixed before `a, λ`. -/
def FrameDriftStmt : Prop :=
  ∀ q J Ac KV K40 S1 : ℝ, 0 ≤ q → q ≤ 1 / 8 → 1 ≤ J → 1 ≤ Ac → 1 ≤ KV → 1 ≤ S1 →
    ∃ ε₀ c₂ C m₁ : ℝ, 0 < ε₀ ∧ 0 < c₂ ∧ c₂ ≤ 1 / 4 ∧ 1 ≤ C ∧
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (H0 : Matrix (Site l) (Site l) ℂ) (E γ s κ₀ lam diam : ℝ)
      (Z : Site l → ℝ) (U : Matrix (Site l) (Fin n) ℝ) (S : Finset (Site l)) (Sf : ℕ → ℝ)
      (x₁ : Site l), RealSym H0 → 0 < γ → m₁ ≤ 1 / γ → (Z, s) ∈ rootDomain' H0 E γ → 0 < κ₀ →
      C * Real.sqrt γ ≤ min (n * γ) lam → lam ≤ 1 / 100 → 1 ≤ n → IsFrame U S →
      Sf 0 ≤ S1 → Sf 1 ≤ S1 →
      let d := stateData' H0 E γ (Z, s)
      RespGuard d q J Ac KV K40 40 →
      SourceBoundOn d (srcSpace (frameP U) x₁) (regOf κ₀ lam d) 1 Sf →
      (∀ x ∈ S, ∀ z ∈ S, (torusDist x z : ℝ) ≤ diam) →
      (∑ x ∈ S, d.y x) * (diam ^ 2 * d.h) ≤ regOf κ₀ lam d →
      frameF κ₀ lam U d ≤ ε₀ * (n : ℝ) ^ 2 →
      genAt H0 E γ (frameLog κ₀ lam U) Z s ≤ -(c₂ * n * min (n * γ) lam)

/-- The drift of the logarithmic determinant, §30.1. -/
theorem frame_drift (hG : FrameGenStmt) (hC : FrameContactStmt) : FrameDriftStmt := by
  intro q J Ac KV K40 S1 hq0 hq hJ1 hAc hKV hS1
  obtain ⟨Cs, hCs, m₀, hLD⟩ := resp_localDrift q J Ac KV K40 ⟨hq0, by linarith⟩ hJ1 hAc
  obtain ⟨c₀, hc0, hc1, hcontact⟩ := hC S1 KV hS1 hKV
  have hJ0 : 0 ≤ J := by linarith
  obtain ⟨K, hK⟩ : ∃ K, K = Cs * Real.sqrt J := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨c₀ / 4, c₀ / 20, max 1 (max (20 * K / c₀) (4 * K)), max m₀ 1, by positivity,
    by positivity, by linarith, le_max_left _ _, ?_⟩
  intro l _ n H0 E γ s κ₀ lam diam Z U S Sf x₁ hH hγ hm hp hκ hsize hlam1 hn hF hS0f hS1f d
    hguard hsrc hdiam hscale hFs
  obtain ⟨C, hCd⟩ : ∃ C, C = max 1 (max (20 * K / c₀) (4 * K)) := ⟨_, rfl⟩
  rw [← hCd] at hsize
  have hC1 : 1 ≤ C := hCd ▸ le_max_left _ _
  have hC20 : 20 * K / c₀ ≤ C := hCd ▸ le_trans (le_max_left _ _) (le_max_right _ _)
  have hC4 : 4 * K ≤ C := hCd ▸ le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨hdm, hdβ, hroot, hdG, -⟩ := dynGenR_state H0 E γ Z s hH hγ hp
  have hd : StatePt (respHam' H0 Z) E d := ⟨dynGenR_ham H0 hH Z, hdm, hdβ, hroot, hdG⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hsγ : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  obtain ⟨-, t₁, t₂, ht₂, htt, hv, hVc⟩ := hLD l (respHam' H0 Z) E d (dynGenR_ham H0 hH Z).1
    (dynGenR_ham H0 hH Z).2 hdβ (le_trans (le_max_left _ _) hm) hroot hdG hguard
  have ht2 : t₂ ≤ K * Real.sqrt γ := by
    have h1 : 0 ≤ t₁ := (norm_nonneg _).trans (hv 0)
    have e : J / d.m = J * γ := by
      change J / (1 / γ) = J * γ
      rw [div_div_eq_mul_div, div_one]
    rw [e, Real.sqrt_mul hJ0] at htt
    have e2 : Cs * (Real.sqrt J * Real.sqrt γ) = K * Real.sqrt γ := by rw [hK]; ring
    linarith
  obtain ⟨hgap, -, -, -, hball, -⟩ := hguard
  have hQ : OpNormLe (analyticQ d.G d.β) (1 / 8) := fun v =>
    (hgap v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0 hq 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hc := frameRate_massPos hd
  have hg := frame_gram (κ₀ := κ₀) (lam := lam) hd hκ U
  obtain ⟨T, hT, hTB⟩ := frameRate_factor hg.2.1
  obtain ⟨W, hW⟩ : ∃ W, W = frameX U d * T.map (fun t => (t : ℂ)) := ⟨_, rfl⟩
  have hgram := frameRate_gramW hd hκ U hTB
  rw [← hW] at hgram
  have hreg : 0 < regOf κ₀ lam d := mul_pos hκ (Real.rpow_pos_of_pos (mul_pos hdm hdβ) _)
  have hW2 : ∀ α : Fin n → ℂ, ∑ y, ‖(W *ᵥ α) y‖ ^ 2 ≤ ∑ k, ‖α k‖ ^ 2 := by
    intro α
    have h := frameRate_quad hgram α
    have : 0 ≤ regOf κ₀ lam d * ∑ k, ‖(T.map (fun t => (t : ℂ)) *ᵥ α) k‖ ^ 2 :=
      mul_nonneg hreg.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  have hcol : ∀ k, ∑ y, ‖W y k‖ ^ 2 ≤ 1 := by
    intro k
    have e1 : ∑ i, ‖(Pi.single k 1 : Fin n → ℂ) i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    have h1 := hW2 (Pi.single k 1)
    rw [e1] at h1
    simpa only [mulVec_single_one, col_apply] using h1
  -- the trace of the drift
  have htrD : ((frameB κ₀ lam U d)⁻¹ * frameDr κ₀ lam U d).trace ≤
      n * t₂ - lam * (regOf κ₀ lam d * (frameB κ₀ lam U d)⁻¹.trace) := by
    have e1 : ((frameB κ₀ lam U d)⁻¹ * frameDr κ₀ lam U d).trace =
        (Tᵀ * frameDr κ₀ lam U d * T).trace := by
      rw [hT, Matrix.mul_assoc, trace_mul_comm]
    have e2 : Tᵀ * frameDr κ₀ lam U d * T = (Wᵀ * d.Vc * W).map Complex.im -
        (lam * regOf κ₀ lam d) • (Tᵀ * T) := by
      have e0 : Tᵀ * ((frameX U d)ᵀ * d.Vc * frameX U d).map Complex.im * T =
          (Wᵀ * d.Vc * W).map Complex.im := by
        rw [frameRate_mapIm, hW, transpose_mul]
        simp only [Matrix.mul_assoc]
      rw [frameDr, Matrix.mul_sub, Matrix.sub_mul, e0, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one]
    have e3 : (Tᵀ * T).trace = (frameB κ₀ lam U d)⁻¹.trace := by rw [hT, trace_mul_comm]
    have h1 : ((Wᵀ * d.Vc * W).map Complex.im).trace ≤ n * t₂ := by
      have h : ∀ k, (Wᵀ * d.Vc * W).map Complex.im k k ≤ t₂ := by
        intro k
        have e : (Wᵀ * d.Vc * W) k k = ∑ a, W a k * (d.Vc *ᵥ fun b => W b k) a := by
          rw [Matrix.mul_assoc, Matrix.mul_apply]
          exact Finset.sum_congr rfl fun a _ => rfl
        have h2 : ‖(Wᵀ * d.Vc * W) k k‖ ≤ t₂ := by
          have h3 : ‖(Wᵀ * d.Vc * W) k k‖ ≤
              ∑ a, ‖W a k‖ * ‖(d.Vc *ᵥ fun b => W b k) a‖ := by
            rw [e]
            exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun a _ => norm_mul _ _)
          refine h3.trans (le_of_pow_le_pow_left₀ two_ne_zero ht₂
            ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_))
          have h4 : ∑ a, ‖(d.Vc *ᵥ fun b => W b k) a‖ ^ 2 ≤ t₂ ^ 2 :=
            (hVc _).trans (mul_le_of_le_one_right (sq_nonneg _) (hcol k))
          exact (mul_le_mul (hcol k) h4 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            zero_le_one).trans_eq (one_mul _)
        rw [Matrix.map_apply]
        exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans h2)
      refine (Finset.sum_le_sum fun k _ => h k).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [e1, e2, trace_sub, trace_smul, e3, smul_eq_mul, mul_assoc]
    linarith
  -- the quadratic variation
  have hQV0 : 0 ≤ frameQV κ₀ lam U d := by
    refine Finset.sum_nonneg fun j _ => ?_
    obtain ⟨M, hM⟩ : ∃ M, M = Tᵀ * frameN U d (d.ξ j) * T := ⟨_, rfl⟩
    have h1 : ((frameB κ₀ lam U d)⁻¹ * frameN U d (d.ξ j) *
        ((frameB κ₀ lam U d)⁻¹ * frameN U d (d.ξ j))).trace = (M * M).trace := by
      rw [hT]
      have e1 : T * Tᵀ * frameN U d (d.ξ j) * (T * Tᵀ * frameN U d (d.ξ j)) =
          T * (Tᵀ * frameN U d (d.ξ j) * T * Tᵀ * frameN U d (d.ξ j)) := by
        simp only [Matrix.mul_assoc]
      rw [e1, trace_mul_comm, hM]
      simp only [Matrix.mul_assoc]
    have hsym : ∀ a b, M a b = M b a := by
      intro a b
      rw [hM, frameRate_Eentry, frameRate_Eentry]
      congr 2
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [h1, Matrix.trace]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [diag_apply, Matrix.mul_apply]
    refine Finset.sum_nonneg fun k' _ => ?_
    rw [hsym k' k]
    exact mul_self_nonneg _
  obtain ⟨hgL, -, -, -⟩ := hG l n H0 E γ s κ₀ lam Z U hH hγ hp hκ
  rw [hgL]
  have hmin0 : 0 ≤ min (n * γ) lam :=
    le_trans (mul_nonneg (by linarith) hsγ.le) hsize
  have hlam0 : 0 ≤ lam := le_trans hmin0 (min_le_right _ _)
  have hregtr : 0 ≤ regOf κ₀ lam d * (frameB κ₀ lam U d)⁻¹.trace := by
    refine mul_nonneg hreg.le ?_
    have e : (frameB κ₀ lam U d)⁻¹.trace = ∑ a, ∑ b, T a b * T a b := by
      rw [hT, Matrix.trace]
      exact Finset.sum_congr rfl fun a _ => by
        rw [diag_apply, Matrix.mul_apply]
        rfl
    rw [e]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  by_cases hcase : (n : ℝ) / 2 ≤ ∑ x, framel κ₀ lam U d x
  · have hD := hcontact l n (respHam' H0 Z) E d κ₀ lam diam U S Sf x₁ hd hκ hn hF hball hS1f hsrc
      hdiam hscale hcase
    have hFD : frameF κ₀ lam U d ≤ frameD κ₀ lam U d / 4 := by
      refine hFs.trans ?_
      have e : c₀ / 4 * (n : ℝ) ^ 2 = c₀ * (n : ℝ) ^ 2 / 4 := by ring
      rw [e]
      exact div_le_div_of_nonneg_right hD (by norm_num)
    have hQV := (frame_real_noise (κ₀ := κ₀) (lam := lam) hd hκ hQ U).2 hFD
    have e5 : frameD κ₀ lam U d / (5 * d.m) = frameD κ₀ lam U d * γ / 5 := by
      change frameD κ₀ lam U d / (5 * (1 / γ)) = frameD κ₀ lam U d * γ / 5
      have := hγ.ne'
      field_simp
    rw [e5] at hQV
    have h1 : c₀ * (n : ℝ) ^ 2 * γ ≤ frameD κ₀ lam U d * γ :=
      mul_le_mul_of_nonneg_right hD hγ.le
    have h2 : (n : ℝ) * t₂ ≤ c₀ / 20 * ((n : ℝ) * (n * γ)) := by
      have h3 : K * Real.sqrt γ ≤ c₀ / 20 * (n * γ) := by
        have h4 : K ≤ c₀ / 20 * C := by
          have h := (div_le_iff₀ hc0).mp hC20
          linarith
        have h5 : C * Real.sqrt γ ≤ n * γ := hsize.trans (min_le_left _ _)
        refine (mul_le_mul_of_nonneg_right h4 hsγ.le).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h5 (by positivity)
      have h6 := mul_le_mul_of_nonneg_left (ht2.trans h3) hn0.le
      linarith
    have h7 : c₀ / 20 * n * min (n * γ) lam ≤ c₀ / 20 * n * (n * γ) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    have h8 : 0 ≤ lam * (regOf κ₀ lam d * (frameB κ₀ lam U d)⁻¹.trace) := mul_nonneg hlam0 hregtr
    linarith
  · have h1 : (n : ℝ) / 2 ≤ regOf κ₀ lam d * (frameB κ₀ lam U d)⁻¹.trace := by
      have h := hg.2.2.1
      rw [not_le] at hcase
      linarith
    have h2 : t₂ ≤ lam / 4 := by
      have h3 : C * Real.sqrt γ ≤ lam := hsize.trans (min_le_right _ _)
      have h4 : K * Real.sqrt γ ≤ C / 4 * Real.sqrt γ :=
        mul_le_mul_of_nonneg_right (by linarith) hsγ.le
      linarith [ht2]
    have h5 : (n : ℝ) * t₂ ≤ n * (lam / 4) := mul_le_mul_of_nonneg_left h2 hn0.le
    have h6 := mul_le_mul_of_nonneg_left h1 hlam0
    have h7 : c₀ / 20 * n * min (n * γ) lam ≤ n * lam / 4 := by
      have h8 : c₀ / 20 * n ≤ n / 4 := by nlinarith
      refine (mul_le_mul h8 (min_le_right _ _) hmin0 (by positivity)).trans_eq ?_
      ring
    linarith

end Anderson2D.Resp
