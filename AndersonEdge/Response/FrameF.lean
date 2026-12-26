module

public import AndersonEdge.Response.Objects
public import Anderson2D.Resp.FrameRate

/-!
# The phase observable of a frame

(34.7) [eq:L20]: the drift and the bracket of `f = F/d₁²` along the evolution, for any real frame
with (34.2) [eq:restr], and the bound of `D₂`. The frame is not orthonormal.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe Anderson2D.Resp

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-! ### Euclidean sums -/

section Sums

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The triangle inequality for two families with bounds in units of `N`. -/
private theorem frameF_l2add (a b : κ → ℂ) {s t N : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hN : 0 ≤ N)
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
private theorem frameF_sqSum (A : ι → Matrix κ κ ℂ) (hA : ∀ j, (A j)ᴴ = A j) {τ : ℝ}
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
private theorem frameF_imOp (M : Matrix κ κ ℂ) {t : ℝ}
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

/-! ### Weighted norms on the torus -/

section Weights

variable {c : Site l → ℝ}

/-- Cauchy–Schwarz with the weights `1/c`. -/
private theorem frameF_cs (hc : ∀ x, 0 < c x) (f g : Site l → ℝ) :
    (∑ x, f x * g x / c x) ^ 2 ≤ (∑ x, f x ^ 2 / c x) * ∑ x, g x ^ 2 / c x := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun x _ => div_nonneg (sq_nonneg _) (hc x).le)
    (fun x _ => div_nonneg (sq_nonneg _) (hc x).le) fun x _ => le_of_eq ?_
  ring

/-- `∑_x |∑_i P_xi Q_xi|²/c_x ≤ ab` from the row square sums of `P` and `Q`. -/
private theorem frameF_mixed {ι : Type*} [Fintype ι] (hc : ∀ x, 0 < c x)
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
  have h3 := frameF_cs hc (fun x => ∑ i, ‖P x i‖ ^ 2) (fun x => ∑ i, ‖Q x i‖ ^ 2)
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg ha hb) (h3.trans ?_)
  rw [mul_pow]
  exact mul_le_mul hP hQ (Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hc x).le)
    (sq_nonneg _)

/-- The triangle inequality in `ℓ²(1/c)` for `∑_i |u_i|²`. -/
private theorem frameF_tri {ι : Type*} [Fintype ι] (hc : ∀ x, 0 < c x) (u : Site l → ι → ℂ)
    (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (hu : ∀ i, ∑ x, ‖u x i‖ ^ 4 / c x ≤ b i ^ 2) :
    ∑ x, (∑ i, ‖u x i‖ ^ 2) ^ 2 / c x ≤ (∑ i, b i) ^ 2 := by
  have h1 : ∀ i j, ∑ x, ‖u x i‖ ^ 2 * ‖u x j‖ ^ 2 / c x ≤ b i * b j := by
    intro i j
    have h := frameF_cs hc (fun x => ‖u x i‖ ^ 2) (fun x => ‖u x j‖ ^ 2)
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

/-- `‖Cg‖_{4,c} ≤ 𝒜‖g‖₂` from `C − C* = 2iCC*` and `‖Cx‖_{4,c} ≤ 𝒜²‖x‖_{4/3,c}`. -/
private theorem frameF_dualC (hc : ∀ x, 0 < c x) {C : Matrix (Site l) (Site l) ℂ} {A : ℝ}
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

/-! ### The noise at a frozen state with `‖Q‖ ≤ 1/8` -/

section State

variable {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}

private theorem frameF_yPos (hd : StatePt H E d) (a : Site l) : 0 < d.y a :=
  hd.2.2.2.1.2.2 a

private theorem frameF_symm (hd : StatePt H E d) (a b : Site l) : d.G b a = d.G a b := by
  obtain ⟨hH, -, -, hroot, hG⟩ := hd
  rw [hG]
  exact root_resolvent_symm hH.1 hH.2 hroot.1 a b

/-- At `‖Q‖ ≤ 1/8` the resolvent `(I − Q)⁻¹` exists and has norm at most `8/7`. -/
private theorem frameF_res {Q : Matrix (Site l) (Site l) ℂ} (hQ : OpNormLe Q (1 / 8)) :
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
private theorem frameF_xi (hd : StatePt H E d) (hdet : IsUnit (1 - analyticQ d.G d.β).det) :
    (∀ j a, d.Zdir j a =
      (1 : Matrix (Site l) (Site l) ℂ) a j / ((Real.sqrt d.β * d.y a : ℝ) : ℂ)) ∧
    ∀ j a, d.ξ j a =
      (1 - analyticQ d.G d.β)⁻¹ a j / ((Real.sqrt d.β * d.y a : ℝ) : ℂ) := by
  have hm : 0 < d.m := hd.2.1
  have hβ : 0 < d.β := hd.2.2.1
  have hy := frameF_yPos hd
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
private theorem frameF_Msym (hd : StatePt H E d) :
    ((1 - analyticQ d.G d.β)⁻¹)ᵀ = (1 - analyticQ d.G d.β)⁻¹ := by
  have hQsym : (analyticQ d.G d.β)ᵀ = analyticQ d.G d.β := by
    ext a b
    simp only [transpose_apply, analyticQ, of_apply, frameF_symm hd a b]
  rw [transpose_nonsing_inv, transpose_sub, transpose_one, hQsym]

private theorem frameF_nsqXi (hd : StatePt H E d) (a : Site l) (w : ℂ) :
    ‖w / ((Real.sqrt d.β * d.y a : ℝ) : ℂ)‖ ^ 2 = ‖w‖ ^ 2 / d.mass a / d.m := by
  have hm : 0 < d.m := hd.2.1
  have hβ : 0 < d.β := hd.2.2.1
  have hmc : d.β * d.y a ^ 2 = d.mass a * d.m := by
    rw [RespData.mass, RespData.h]
    field_simp
  rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt hβ.le, hmc, div_div]

/-- The noise covariance: `∑_j |∑_z ξ_j(z)g_z|² ≤ (64/49)𝔪⁻¹∑_z |g_z|²/c_z`. -/
private theorem frameF_cov (hd : StatePt H E d) (hQ : OpNormLe (analyticQ d.G d.β) (1 / 8))
    (g : Site l → ℂ) :
    ∑ j, ‖∑ z, d.ξ j z * g z‖ ^ 2 ≤ 64 / 49 / d.m * ∑ z, ‖g z‖ ^ 2 / d.mass z := by
  obtain ⟨hdet, hM⟩ := frameF_res hQ
  obtain ⟨-, hξ⟩ := frameF_xi hd hdet
  have hMsym := frameF_Msym hd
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
    exact frameF_nsqXi hd z (g z)
  simp only [h2, ← Finset.sum_div]
  ring

/-- `D_za = 𝔪|G_za|²/(y_z y_a)`. -/
private theorem frameF_Dval (hd : StatePt H E d) (z a : Site l) :
    d.D z a = d.m * ‖d.G z a‖ ^ 2 / (d.y z * d.y a) := by
  have hm : 0 < d.m := hd.2.1
  have hβ : 0 < d.β := hd.2.2.1
  have hy := frameF_yPos hd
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
private theorem frameF_err (hd : StatePt H E d) (hQ : OpNormLe (analyticQ d.G d.β) (1 / 8))
    {J : ℝ} (hJ : ∀ a, ∑ b, d.mass b * d.D a b ^ 2 ≤ J) (z : Site l) :
    ∑ j, ‖d.ξ j z - d.Zdir j z‖ ^ 2 ≤ 64 / 49 / d.m * J := by
  have hm : 0 < d.m := hd.2.1
  have hβ : 0 < d.β := hd.2.2.1
  have hy := frameF_yPos hd
  obtain ⟨hdet, hM⟩ := frameF_res hQ
  obtain ⟨hZ, hξ⟩ := frameF_xi hd hdet
  have hMsym := frameF_Msym hd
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
      rw [analyticQ, of_apply, frameF_symm hd z a, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hβ.le]
      ring
    rw [e, frameF_Dval hd, RespData.mass, RespData.h]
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

/-- The Markov structure of `C` and `D`, and `‖Q_d‖ ≤ 1/8` in `ℓ²(c)`. -/
private theorem frameF_markov (hd : StatePt H E d)
    (hQ : OpNormLe (analyticQ d.G d.β) (1 / 8)) :
    d.Cᵀ = d.C ∧ d.C - d.Cᴴ = (2 * Complex.I) • (d.C * d.Cᴴ) ∧
      (∀ a, ∑ b, d.mass b * d.D a b = 1) ∧
      ∀ f : Site l → ℂ, ∑ a, d.mass a * ‖(d.Qd *ᵥ f) a‖ ^ 2 ≤
        (1 / 8) ^ 2 * ∑ a, d.mass a * ‖f a‖ ^ 2 := by
  have h := resp_markov hd.1.1 hd.1.2 d hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2
    (q := 1 / 8) ⟨by norm_num, by norm_num⟩ hQ
  exact ⟨h.1, h.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

/-- The bare noise `C[Z_j]W` has row square sum at most `∑ l_j²/c_j`. -/
private theorem frameF_bare (hd : StatePt H E d) (hQ : OpNormLe (analyticQ d.G d.β) (1 / 8))
    {n : ℕ} (W : Matrix (Site l) (Fin n) ℂ) :
    ∑ x, (∑ p : Site l × Fin n, ‖∑ a, d.C x a * d.Zdir p.1 a * W a p.2‖ ^ 2) ^ 2 / d.mass x ≤
      ∑ j, (∑ k, ‖W j k‖ ^ 2) ^ 2 / d.mass j := by
  obtain ⟨hCs, -, hsum, -⟩ := frameF_markov hd hQ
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

/-! ### The normalized columns `W = XT` -/

section Columns

variable {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l} {n : ℕ}

private theorem frameF_liftH {α β : Type*} (M : Matrix α β ℝ) :
    (M.map (fun t => (t : ℂ)))ᴴ = (M.map (fun t => (t : ℂ)))ᵀ := by
  ext i j
  simp [conjTranspose_apply]

/-- `Tᵀ (Im Y) T = Im (Tᵀ Y T)` for a real `T`. -/
private theorem frameF_mapIm {ι κ : Type*} [Fintype ι] (T : Matrix ι κ ℝ) (Y : Matrix ι ι ℂ) :
    Tᵀ * Y.map Complex.im * T =
      ((T.map (fun t => (t : ℂ)))ᵀ * Y * T.map (fun t => (t : ℂ))).map Complex.im := by
  ext k k'
  simp only [Matrix.map_apply, Matrix.mul_apply, transpose_apply, Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.im_mul_ofReal, Complex.im_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.im_ofReal_mul]

/-- `‖Wᵀu‖² ≤ ∑ |u_x| |(Wβ)_x|` with `β` the conjugate of `Wᵀu`. -/
private theorem frameF_dualT (W : Matrix (Site l) (Fin n) ℂ) (u : Site l → ℂ) :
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
private theorem frameF_transLe (W : Matrix (Site l) (Fin n) ℂ)
    (hW : ∀ α : Fin n → ℂ, ∑ x, ‖(W *ᵥ α) x‖ ^ 2 ≤ ∑ k, ‖α k‖ ^ 2) (u : Site l → ℂ) :
    ∑ k, ‖(Wᵀ *ᵥ u) k‖ ^ 2 ≤ ∑ x, ‖u x‖ ^ 2 := by
  obtain ⟨N, hN⟩ : ∃ N, N = ∑ k, ‖(Wᵀ *ᵥ u) k‖ ^ 2 := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := hN ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : ∑ k, ‖(star (Wᵀ *ᵥ u)) k‖ ^ 2 = N := by
    rw [hN]
    exact Finset.sum_congr rfl fun k _ => by rw [Pi.star_apply, norm_star]
  have h1 : N ^ 2 ≤ (∑ x, ‖u x‖ ^ 2) * N := by
    refine (pow_le_pow_left₀ hN0 (hN ▸ frameF_dualT W u) 2).trans
      ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
    exact mul_le_mul_of_nonneg_left ((hW _).trans_eq hs)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [← hN]
  rcases hN0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact le_of_mul_le_mul_right (by rwa [sq] at h1) h0

/-- `‖Wᵀu‖² ≤ S²‖u‖²_{4/3,c}` when `‖Wα‖_{4,c} ≤ S‖α‖`. -/
private theorem frameF_trans43 {c : Site l → ℝ} (hc : ∀ x, 0 < c x)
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
    have h2 := (hN ▸ frameF_dualT W u).trans (frameRate_holder hc u (W *ᵥ star (Wᵀ *ᵥ u)))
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
private theorem frameF_vBound {c : Site l → ℝ} (hc : ∀ x, 0 < c x) (u w : Site l → ℂ)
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
private theorem frameF_Cv {c : Site l → ℝ} (hc : ∀ x, 0 < c x) {C : Matrix (Site l) (Site l) ℂ}
    {A : ℝ} (h43 : ∀ x, wNorm 4 c (C *ᵥ x) ≤ A ^ 2 * wNorm (4 / 3) c x) (u w : Site l → ℂ)
    {S : ℝ} (hw : ∑ x, ‖w x‖ ^ 4 / c x ≤ S ^ 4) :
    ∑ x, ‖(C *ᵥ fun y => star (u y) * w y / (c y : ℂ)) x‖ ^ 4 / c x ≤
      (A ^ 4 * S ^ 2 * ∑ x, ‖u x‖ ^ 2 / c x) ^ 2 := by
  obtain ⟨v, hv⟩ : ∃ v : Site l → ℂ, v = fun y => star (u y) * w y / (c y : ℂ) := ⟨_, rfl⟩
  rw [← hv, ← frameRate_four hc]
  refine (pow_le_pow_left₀ (frameRate_wNorm0 hc _ _) (h43 v) 4).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (hv ▸ frameF_vBound hc u w hw)
    (by positivity)).trans_eq ?_
  ring

end Columns

/-! ### The symmetric noise matrices `E_j = −Im(Wᵀ[ξ_j]W)` -/

section Noise

variable {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l} {n : ℕ}

/-- The bilinear variance `∑_j |vᵀE_jz|² ≤ (64/49)S⁴|v|²|z|²/𝔪`. -/
private theorem frameF_bil (hd : StatePt H E d) (hQ : OpNormLe (analyticQ d.G d.β) (1 / 8))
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
    refine (frameF_cov hd hQ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hcs := frameF_cs hc (fun a => ‖(W *ᵥ v) a‖ ^ 2) (fun a => ‖(W *ᵥ z) a‖ ^ 2)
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
private theorem frameF_colE (hd : StatePt H E d) (hQ : OpNormLe (analyticQ d.G d.β) (1 / 8))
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
    have h := frameF_bil hd hQ hE hW (Pi.single k 1) z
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

/-! ### The terms of the drift and the bracket of `F` -/

section Terms

variable {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l} {n : ℕ}

/-- `E_j = TᵀN_jT` has the entries `−Im ∑_a W_ak ξ_j(a) W_ak'`. -/
private theorem frameF_Eentry (U : Matrix (Site l) (Fin n) ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (z : Site l → ℂ) (k k' : Fin n) :
    (Tᵀ * frameN U d z * T) k k' =
      -(∑ a, (frameX U d * T.map (fun t => (t : ℂ))) a k * z a *
        (frameX U d * T.map (fun t => (t : ℂ))) a k').im := by
  have e : Tᵀ * frameN U d z * T = -(((frameX U d * T.map (fun t => (t : ℂ)))ᵀ * diagonal z *
      (frameX U d * T.map (fun t => (t : ℂ)))).map Complex.im) := by
    rw [frameN, Matrix.mul_neg, Matrix.neg_mul, frameF_mapIm, transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [e, Matrix.neg_apply, Matrix.map_apply, Matrix.mul_apply]
  congr 2
  exact Finset.sum_congr rfl fun a _ => by rw [mul_diagonal, transpose_apply]

/-- `N_x` and `D'_x` through `W = XT`, `E_j = TᵀN_jT` and `L_j = −C[ξ_j]W`. -/
private theorem frameF_expand {κ₀ lam : ℝ} {U : Matrix (Site l) (Fin n) ℝ}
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
private theorem frameF_T0 (hd : StatePt H E d) (W : Matrix (Site l) (Fin n) ℂ)
    (u : Site l → ℂ) (hu : ∀ x, u x = ∑ k, W x k ^ 2) (x : Site l) :
    ∑ j, ∑ k, (∑ a, d.C x a * d.Zdir j a * W a k) ^ 2 =
      (d.mass x : ℂ) * (d.Qd *ᵥ fun j => u j / (d.mass j : ℂ)) x := by
  have hm : 0 < d.m := hd.2.1
  have hβ : 0 < d.β := hd.2.2.1
  have hy := frameF_yPos hd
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
private theorem frameF_T0norm (hd : StatePt H E d)
    (hQ : OpNormLe (analyticQ d.G d.β) (1 / 8)) (W : Matrix (Site l) (Fin n) ℂ)
    (u : Site l → ℂ) (hu : ∀ x, u x = ∑ k, W x k ^ 2) :
    ∑ x, ‖∑ j, ∑ k, (∑ a, d.C x a * d.Zdir j a * W a k) ^ 2‖ ^ 2 / d.mass x ≤
      (∑ x, ‖u x‖ ^ 2 / d.mass x) / 64 := by
  have hc := frameRate_massPos hd
  obtain ⟨-, -, -, hQd⟩ := frameF_markov hd hQ
  have h1 : ∀ x, ‖∑ j, ∑ k, (∑ a, d.C x a * d.Zdir j a * W a k) ^ 2‖ ^ 2 / d.mass x =
      d.mass x * ‖(d.Qd *ᵥ fun j => u j / (d.mass j : ℂ)) x‖ ^ 2 := by
    intro x
    rw [frameF_T0 hd W u hu, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc x).le]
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

/-- The remainder `R = D' − T⁰` of the drift of `F`: four terms in `ℓ²(1/c)`. -/
private theorem frameF_rem (hd : StatePt H E d) (W H1 : Matrix (Site l) (Fin n) ℂ)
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
    exact frameF_mixed hc _ _ ha2 ha1 hH1 hW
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
    exact frameF_mixed hc _ _ haD (by positivity) hΔ hsum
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
    have hcs := frameF_cs hc (fun x => ∑ p : Site l × Fin n, ‖L p.1 x p.2‖ ^ 2)
      (fun x => ∑ k, ‖W x k‖ ^ 2)
    simp only [mul_div_assoc] at hcs
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hcs.trans ?_)
    rw [mul_pow]
    exact mul_le_mul hL hW (Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hc x).le)
      (sq_nonneg _)
  refine (Finset.sum_le_sum fun x _ => div_le_div_of_nonneg_right (h4 x) (hc x).le).trans ?_
  simp only [mul_div_assoc, add_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- The noise squares of the drift of `F`: `∑_{jx}|N_x(j)|²/c_x`. -/
private theorem frameF_noise (hd : StatePt H E d)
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
    have hcov := frameF_cov hd hQ (fun a => d.C x a * g a)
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
    refine (frameF_bil hd hQ hE hW (fun k => W x k) (fun k => W x k)).trans_eq ?_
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

/-- The bracket of `F`: `∑_j |∑_x ū_x N_x(j)/c_x|²`, for (34.7) [eq:L20]. -/
private theorem frameF_bracket (hd : StatePt H E d)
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
    have h := frameF_tri hc (fun x k => (d.C *ᵥ v k) x) (fun _ => A ^ 4 * S ^ 2 * F)
      (fun _ => mul_nonneg (by positivity) hF0) (fun k => by
        rw [hF, hv]
        exact frameF_Cv hc h43 u (fun x => W x k) (hcol k))
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hβ : ∀ k, ∑ i, ‖(Wᵀ *ᵥ v k) i‖ ^ 2 ≤ S ^ 4 * F := by
    intro k
    refine (frameF_trans43 hc W hW (v k)).trans ?_
    have h4 : wNorm (4 / 3) d.mass (v k) ^ 4 ≤ F ^ 2 * S ^ 4 := by
      rw [hF, hv]
      exact frameF_vBound hc u (fun x => W x k) (hcol k)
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
    have h := frameF_tri hc (fun x k => (W *ᵥ γv k) x) (fun _ => S ^ 6 * F)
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
    refine (frameF_cov hd hQ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact frameF_mixed hc (fun x k => P k x) (fun x k => W x k) ha (by positivity) hP hWrs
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
    obtain ⟨hCs, -⟩ := frameF_markov hd hQ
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

/-! ### Constant multiples -/

private theorem frameF_genDiv {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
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

private theorem frameF_bracketDiv {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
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

/-! ### The normalized frame and (34.2) -/

section Normal

variable {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l} {n : ℕ}

/-- A state of the root domain is a frozen state, with `𝔪 = 1/γ`. -/
private theorem frameF_frozen {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) :
    StatePt (respHam' H0 Z) E (stateData' H0 E γ (Z, s)) ∧
      (stateData' H0 E γ (Z, s)).m = 1 / γ := by
  obtain ⟨hm, hβ, hroot, hG, -⟩ := Anderson2D.Unif.dynGenR_state H0 E γ Z s hH hγ hp
  refine ⟨⟨Anderson2D.Unif.dynGenR_ham H0 hH Z, hm, hβ, hroot, hG⟩, ?_⟩
  simp only [stateData']

/-- `RG (U Tt) = W t` for `W = XT`, `X = RGU`. -/
private theorem frameF_vec (d : RespData l) (U : Matrix (Site l) (Fin n) ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℂ) :
    (Rmat d * d.G) *ᵥ (toC U *ᵥ (toC T *ᵥ t)) =
      (frameX U d * T.map (fun t => (t : ℂ))) *ᵥ t := by
  rw [mulVec_mulVec, mulVec_mulVec]
  rfl

/-- `B(Tt) = |t|²` for `TᵀBT = 1`, with `B(f) = (Uf)*(Im G)(Uf) + κ|f|²`. -/
private theorem frameF_form (hd : StatePt H E d) {κ₀ lam : ℝ} (hκ : 0 < κ₀)
    (U : Matrix (Site l) (Fin n) ℝ) {T : Matrix (Fin n) (Fin n) ℝ}
    (hTB : Tᵀ * frameB κ₀ lam U d * T = 1) (t : Fin n → ℂ) :
    mapForm d (regOf κ₀ lam d) (toC U) (toC T *ᵥ t) = ∑ k, ‖t k‖ ^ 2 := by
  rw [mapForm, ← Anderson2D.Unif.dynGenR_ward_data hd.1.1 d hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2,
    Rq, frameF_vec]
  exact frameRate_quad (frameRate_gramW (lam := lam) hd hκ U hTB) t

/-- The order-zero bound on the columns of `W = XT`: `‖Wα‖_{4,c} ≤ C₀|α|`. -/
private theorem frameF_source (hd : StatePt H E d) {κ₀ lam : ℝ} (hκ : 0 < κ₀) {m : ℕ}
    (U : Matrix (Site l) (Fin n) ℝ) {C : ℕ → ℝ} (hU : RestrAt d (regOf κ₀ lam d) m C U)
    {T : Matrix (Fin n) (Fin n) ℝ} (hTB : Tᵀ * frameB κ₀ lam U d * T = 1) (α : Fin n → ℂ) :
    wNorm 4 d.mass ((frameX U d * T.map (fun t => (t : ℂ))) *ᵥ α) ≤
      C 0 * √(∑ k, ‖α k‖ ^ 2) := by
  have h := (hU 0 false (toC T *ᵥ α)).1 0 (Nat.zero_le _)
  have hder : srcDer d (chord 1 0) 0 false = d.G := by
    simp [srcDer, derIter]
  have hout : srcOut d (chord 1 0) 0 false (toC U *ᵥ (toC T *ᵥ α)) =
      (frameX U d * T.map (fun t => (t : ℂ))) *ᵥ α := by
    rw [srcOut, hder, frameF_vec]
  rw [frameF_form hd hκ U hTB α, hout] at h
  exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans h

/-- Minkowski over the columns: `∑_x (∑_k |W_xk|²)²/c_x ≤ (nS²)²` if `‖Wα‖_{4,c} ≤ S|α|`. -/
private theorem frameF_columns {c : Site l → ℝ} (hc : ∀ x, 0 < c x)
    (W : Matrix (Site l) (Fin n) ℂ) {S : ℝ}
    (hW : ∀ α : Fin n → ℂ, wNorm 4 c (W *ᵥ α) ≤ S * √(∑ k, ‖α k‖ ^ 2)) :
    ∑ y, (∑ k, ‖W y k‖ ^ 2) ^ 2 / c y ≤ ((n : ℝ) * S ^ 2) ^ 2 := by
  have hcol : ∀ k, ∑ y, ‖W y k‖ ^ 4 / c y ≤ (S ^ 2) ^ 2 := by
    intro k
    have e1 : ∑ i, ‖(Pi.single k 1 : Fin n → ℂ) i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    have h := hW (Pi.single k 1)
    rw [e1, Real.sqrt_one, mul_one] at h
    have h4 := pow_le_pow_left₀ (frameRate_wNorm0 hc _ _) h 4
    rw [frameRate_four hc] at h4
    simp only [mulVec_single_one, col_apply] at h4
    exact h4.trans_eq (by ring)
  have h := frameF_tri hc (fun y k => W y k) (fun _ => S ^ 2) (fun _ => sq_nonneg _) hcol
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h

end Normal

/-! ### The statements -/

/-- `F ≤ D₂ ≤ 3C₀⁴d₁²` before (34.7) [eq:L20], from (34.2) [eq:restr] at the order `0` and the
fourth Gaussian moment, and `f ≤ 3C₀⁴`. -/
theorem frameD_le {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l} (hd : StatePt H E d)
    {κ₀ lam : ℝ} (hκ : 0 < κ₀) {d₁ : ℕ} (hd₁ : 1 ≤ d₁) (U : Matrix (Site l) (Fin d₁) ℝ) {C : ℕ → ℝ}
    (hU : RestrAt d (regOf κ₀ lam d) 0 C U) :
    frameF κ₀ lam U d ≤ frameD κ₀ lam U d ∧ frameD κ₀ lam U d ≤ 3 * C 0 ^ 4 * (d₁ : ℝ) ^ 2 ∧
      frameFn κ₀ lam U d ≤ 3 * C 0 ^ 4 := by
  have hg := frame_gram (lam := lam) hd hκ U
  obtain ⟨T, hT, hTB⟩ := frameRate_factor hg.2.1
  have hD : frameD κ₀ lam U d ≤ ((d₁ : ℝ) * C 0 ^ 2) ^ 2 := by
    have hrows := (frameRate_rows (U := U) (d := d) hT).2
    have h := frameF_columns (frameRate_massPos hd) (frameX U d * T.map (fun t => (t : ℂ)))
      (frameF_source hd hκ U hU hTB)
    unfold frameD
    simp only [fun x => (hrows x).1]
    exact h
  have hC4 : 0 ≤ C 0 ^ 4 * (d₁ : ℝ) ^ 2 := by positivity
  have e : ((d₁ : ℝ) * C 0 ^ 2) ^ 2 = C 0 ^ 4 * (d₁ : ℝ) ^ 2 := by ring
  refine ⟨hg.2.2.2, by linarith, ?_⟩
  have hn : (0 : ℝ) < (d₁ : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ d₁ := by exact_mod_cast hd₁
    positivity
  rw [frameFn, div_le_iff₀ hn]
  linarith [hg.2.2.2]

/-- (34.7) [eq:L20]: `𝔇f ≤ −f/2 + C(λ² + d₁/u + 1/d₁)` and `𝔮f ≤ C/d₁`, for every real frame that
satisfies (34.2) [eq:restr] at the orders `0, 1` with constants at most `S₀`. The state has the gap
`‖Q‖ ≤ 1/8` of §34.1 [sub:response-1], and the guard may have a larger one. The constants depend on
the guard and on `S₀` only. -/
theorem frameF_rate (q₁ J Ac KV K40 S₀ : ℝ) (hq₁ : 0 ≤ q₁ ∧ q₁ < 1) (hJ : 1 ≤ J)
    (hAc : 1 ≤ Ac) (hS : 1 ≤ S₀) : ∃ Ce m₁ : ℝ, 1 ≤ Ce ∧ ∀ (l : ℕ) [NeZero l] (d₁ : ℕ)
      (H0 : Matrix (Site l) (Site l) ℂ) (E γ s κ₀ lam : ℝ) (Z : Site l → ℝ)
      (U : Matrix (Site l) (Fin d₁) ℝ) (C : ℕ → ℝ),
      RealSym H0 → 0 < γ → m₁ ≤ 1 / γ → (Z, s) ∈ rootDomain' H0 E γ → 0 < κ₀ → 0 < lam →
      lam ≤ 1 / 100 → 1 ≤ d₁ → d₁ * γ ≤ 1 → C 0 ≤ S₀ → C 1 ≤ S₀ →
      RespGuard (stateData' H0 E γ (Z, s)) q₁ J Ac KV K40 40 →
      OpNormLe (analyticQ (stateData' H0 E γ (Z, s)).G (stateData' H0 E γ (Z, s)).β) (1 / 8) →
      RestrAt (stateData' H0 E γ (Z, s)) (regOf κ₀ lam (stateData' H0 E γ (Z, s))) 1 C U →
      genAt H0 E γ (frameFn κ₀ lam U) Z s ≤
          -frameFn κ₀ lam U (stateData' H0 E γ (Z, s)) / 2 + Ce * (lam ^ 2 + d₁ * γ + 1 / d₁) ∧
        bracketAt H0 E γ (frameFn κ₀ lam U) Z s ≤ Ce / d₁ := by
  obtain ⟨Cs, hCs, m₀, hLD⟩ := resp_localDrift q₁ J Ac KV K40 hq₁ hJ hAc
  have hJ0 : 0 ≤ J := by linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 64 / 49 * S₀ ^ 4 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 64 / 49 * J * Ac ^ 2 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 4 * (4 * Ac ^ 2 * S₀ ^ 2 * Cs ^ 2 * J +
      3 * S₀ ^ 4 * (σ ^ 2 + Cs ^ 2 * J + 1) + δ * (12 * S₀ ^ 2 + 3 * δ) +
      4 * σ * (3 * S₀ ^ 2 + 3 * δ) * S₀ ^ 2) := ⟨_, rfl⟩
  obtain ⟨CN, hCN⟩ : ∃ CN : ℝ, CN = 8 * (64 / 49) * Real.sqrt J * S₀ ^ 2 + 2 * σ * S₀ ^ 4 :=
    ⟨_, rfl⟩
  obtain ⟨cB, hcB⟩ : ∃ cB : ℝ, cB = 64 / 49 * (8 * Ac ^ 4 * S₀ ^ 4 + 2 * S₀ ^ 8) := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := by rw [hσ]; positivity
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hCN0 : 0 ≤ CN := by rw [hCN]; positivity
  have hcB0 : 0 ≤ cB := by rw [hcB]; positivity
  have hcBS : 0 ≤ 4 * cB * S₀ ^ 4 := by positivity
  obtain ⟨Ce, hCe⟩ : ∃ Ce : ℝ, Ce = 1 + 4 * A + CN + 4 * cB * S₀ ^ 4 := ⟨_, rfl⟩
  refine ⟨Ce, max m₀ 1, by rw [hCe]; linarith, ?_⟩
  intro l _ n H0 E γ s κ₀ lam Z U C hH hγ hm hp hκ hlam hlam1 hn hnγ hC0 _ hguard hQ hR
  -- the frozen state
  obtain ⟨hd, hdm⟩ := frameF_frozen hH hγ hp
  obtain ⟨d, hde⟩ : ∃ d, d = stateData' H0 E γ (Z, s) := ⟨_, rfl⟩
  obtain ⟨-, -, hgF, hbF⟩ := frame_gen l n H0 E γ s κ₀ lam Z U hH hγ hp hκ
  rw [← hde] at hd hdm hguard hQ hR hgF hbF ⊢
  have hdm0 : 0 < d.m := hd.2.1
  have hdβ : 0 < d.β := hd.2.2.1
  have hmγ : 64 / 49 / d.m = 64 / 49 * γ := by rw [hdm, div_div_eq_mul_div, div_one]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hγ1 : γ ≤ 1 := by nlinarith
  have hγnγ : γ ≤ n * γ := by nlinarith
  obtain ⟨-, t₁, t₂, ht₂, htt, hv, hVc⟩ := hLD l (respHam' H0 Z) E d hd.1.1 hd.1.2 hdβ
    (by rw [hdm]; exact le_trans (le_max_left _ _) hm) hd.2.2.2.1 hd.2.2.2.2 hguard
  have ht2 : t₂ ^ 2 ≤ Cs ^ 2 * J * γ := by
    have h1 : 0 ≤ t₁ := (norm_nonneg _).trans (hv 0)
    have h2 : t₂ ≤ Cs * Real.sqrt (J * γ) := by
      have e : J / d.m = J * γ := by rw [hdm, div_div_eq_mul_div, div_one]
      rw [e] at htt
      linarith
    refine (pow_le_pow_left₀ ht₂ h2 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hJ0 hγ.le)]
    ring
  obtain ⟨-, hJa, h43, -, -, -⟩ := hguard
  have hJ' : ∀ a, ∑ b, d.mass b * d.D a b ^ 2 ≤ J := by
    intro a
    have e : ∑ b, d.mass b * d.D a b ^ 2 =
        ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2 :=
      Finset.sum_congr rfl fun b _ => by rw [mul_zero, pow_zero, mul_one]
    rw [e]
    exact le_trans (le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove a) hJa
  obtain ⟨-, hskew, -, -⟩ := frameF_markov hd hQ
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
    (mul_pos hκ (Real.rpow_pos_of_pos (mul_pos hdm0 hdβ) _)).le
  have hW2 : ∀ α : Fin n → ℂ, ∑ y, ‖(W *ᵥ α) y‖ ^ 2 ≤ ∑ k, ‖α k‖ ^ 2 := by
    intro α
    have h := frameRate_quad hgram α
    have : 0 ≤ regOf κ₀ lam d * ∑ k, ‖(T.map (fun t => (t : ℂ)) *ᵥ α) k‖ ^ 2 :=
      mul_nonneg hreg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  have hWs : ∀ α : Fin n → ℂ, wNorm 4 d.mass (W *ᵥ α) ≤ S₀ * Real.sqrt (∑ k, ‖α k‖ ^ 2) := by
    intro α
    rw [hW]
    exact (frameF_source hd hκ U hR hTB α).trans
      (mul_le_mul_of_nonneg_right hC0 (Real.sqrt_nonneg _))
  have hW4 : ∀ α : Fin n → ℂ, ∑ y, ‖(W *ᵥ α) y‖ ^ 4 / d.mass y ≤
      S₀ ^ 4 * (∑ k, ‖α k‖ ^ 2) ^ 2 := by
    intro α
    rw [← frameRate_four hc]
    refine (pow_le_pow_left₀ (frameRate_wNorm0 hc _ _) (hWs α) 4).trans_eq ?_
    have h0 : 0 ≤ ∑ k, ‖α k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [mul_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul (Real.sqrt _), Real.sq_sqrt h0]
  have hcolW : ∀ k, ∑ y, ‖W y k‖ ^ 2 ≤ 1 := by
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
  have hWrs : ∑ y, (∑ k, ‖W y k‖ ^ 2) ^ 2 / d.mass y ≤ (n * S₀ ^ 2) ^ 2 :=
    frameF_columns hc W hWs
  have htr : ∑ y, ∑ k, ‖W y k‖ ^ 2 ≤ n := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun k _ => hcolW k).trans_eq ?_
    simp
  -- the noise
  obtain ⟨Ej, hEj⟩ : ∃ Ej : Site l → Matrix (Fin n) (Fin n) ℝ,
      Ej = fun j => Tᵀ * frameN U d (d.ξ j) * T := ⟨_, rfl⟩
  have hE : ∀ j k k', Ej j k k' = -(∑ a, W a k * d.ξ j a * W a k').im := by
    intro j k k'
    rw [hEj, hW]
    exact frameF_Eentry U T (d.ξ j) k k'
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
  have hexp := frameF_expand (κ₀ := κ₀) (lam := lam) hT hW (Ec := Ec)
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
  have hFn : F ≤ (n * S₀ ^ 2) ^ 2 := by
    refine le_trans ?_ hWrs
    rw [hFu]
    refine Finset.sum_le_sum fun y _ => div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (hc y).le
    rw [(hrows y).2]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => norm_pow _ _)
  have hu : ∀ y, frameu κ₀ lam U d y = ∑ k, W y k ^ 2 := fun y => (hrows y).2
  have hX : 0 ≤ lam ^ 2 + n * γ := by positivity
  have hfn : frameFn κ₀ lam U = fun d => frameF κ₀ lam U d / (n : ℝ) ^ 2 := rfl
  have hn2 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ hn0.ne'
  have hfd : frameFn κ₀ lam U d = F / (n : ℝ) ^ 2 := by rw [hF, frameFn]
  refine ⟨?_, ?_⟩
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
        have h := frameF_tri hc (fun y k => (d.C * d.Vc * W) y k) (fun _ => Ac ^ 2 * t₂ ^ 2)
          (fun _ => by positivity) (fun k => by
            have e : (fun y => (d.C * d.Vc * W) y k) = d.C *ᵥ (d.Vc *ᵥ fun a => W a k) := by
              funext y
              rw [mulVec_mulVec]
              rfl
            have h := frameF_dualC hc (by linarith : (0 : ℝ) ≤ Ac) hskew h43
              (d.Vc *ᵥ fun a => W a k)
            rw [← e] at h
            refine h.trans ?_
            have h2 : ∑ a, ‖(d.Vc *ᵥ fun a => W a k) a‖ ^ 2 ≤ t₂ ^ 2 :=
              (hVc _).trans (mul_le_of_le_one_right (sq_nonneg _) (hcolW k))
            have h3 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) h2 2
            refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
            ring)
        rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      have hτ0 : 0 ≤ (n : ℝ) * (σ * γ) := by positivity
      have hEcol : ∀ z : Fin n → ℂ, ∑ j, ∑ k, ‖(Ec j *ᵥ z) k‖ ^ 2 ≤
          n * (σ * γ) * ∑ k, ‖z k‖ ^ 2 := by
        intro z
        have h := frameF_colE hd hQ hE hW4 z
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
          rw [frameF_liftH, ← transpose_map, hs]
        have h1 := frameF_sqSum Ec hEh hτ0 hEcol v
        have h2 := frameF_imOp (Wᵀ * d.Vc * W) (t := t₂) (fun z => by
          have e : (Wᵀ * d.Vc * W) *ᵥ z = Wᵀ *ᵥ (d.Vc *ᵥ (W *ᵥ z)) := by
            rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
          rw [e]
          refine (frameF_transLe W hW2 _).trans ((hVc _).trans ?_)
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
            have h := frameF_transLe W hW2 (star (W *ᵥ v))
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
                rw [frameF_mapIm, hW, transpose_mul]
                simp only [Matrix.mul_assoc]
              rw [frameDr, Matrix.mul_sub, Matrix.sub_mul, e0, Matrix.mul_smul, Matrix.smul_mul,
                Matrix.mul_one]
            have e1 : (Tᵀ * T).map (fun t => (t : ℂ)) =
                (T.map (fun t => (t : ℂ)))ᴴ * T.map (fun t => (t : ℂ)) := by
              rw [frameRate_lift, frameF_liftH, transpose_map]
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
        have h6 := frameF_l2add _ _ ht₂ hlam.le hV0 h4 h5
        have h7 := frameF_l2add _ _ hτ0 (add_nonneg ht₂ hlam.le) hV0 h1 h6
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
        have h := frameF_tri hc (fun y p => (d.C *ᵥ g p) y)
          (fun p => Ac ^ 2 * ∑ a, ‖g p a‖ ^ 2)
          (fun p => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          (fun p => (frameF_dualC hc (by linarith : (0 : ℝ) ≤ Ac) hskew h43 (g p)).trans_eq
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
              have h := frameF_err hd hQ hJ' a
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
          (n * S₀ ^ 2) ^ 2 := by
        have h := frameF_bare hd hQ W
        simp only [hL0e, norm_neg]
        exact h.trans hWrs
      have hR := frameF_rem hd W (d.C * d.Vc * W) M L L0 Ec (a1 := n * S₀ ^ 2)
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
      have r1 : 4 * ((n * (Ac ^ 2 * t₂ ^ 2)) * (n * S₀ ^ 2)) ≤
          (n : ℝ) ^ 2 * (lam ^ 2 + n * γ) * (4 * Ac ^ 2 * S₀ ^ 2 * Cs ^ 2 * J) := by
        have h := mul_le_mul_of_nonneg_left ht2X
          (by positivity : 0 ≤ 4 * (n : ℝ) ^ 2 * Ac ^ 2 * S₀ ^ 2)
        nlinarith only [h]
      have r2 : (n * (σ * γ) + t₂ + lam) ^ 2 * (n * S₀ ^ 2) ^ 2 ≤
          (n : ℝ) ^ 2 * (lam ^ 2 + n * γ) * (3 * S₀ ^ 4 * (σ ^ 2 + Cs ^ 2 * J + 1)) := by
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
      have r3 : n * (δ * γ) * (12 * (n * S₀ ^ 2) + 3 * (n * (δ * γ))) ≤
          (n : ℝ) ^ 2 * (lam ^ 2 + n * γ) * (δ * (12 * S₀ ^ 2 + 3 * δ)) := by
        have h1 : δ * γ ≤ δ := mul_le_of_le_one_right hδ0 hγ1
        have h2 : 12 * (n * S₀ ^ 2) + 3 * (n * (δ * γ)) ≤ n * (12 * S₀ ^ 2 + 3 * δ) := by
          have := mul_le_mul_of_nonneg_left h1 hn0.le
          linarith only [this]
        have h3 : n * (δ * γ) ≤ n * (δ * (lam ^ 2 + n * γ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX1 hδ0) hn0.le
        refine (mul_le_mul h3 h2 (by positivity) (by positivity)).trans_eq ?_
        ring
      have r4 : 4 * (n * (σ * γ)) * ((3 * (n * S₀ ^ 2) + 3 * (n * (δ * γ))) * (n * S₀ ^ 2)) ≤
          (n : ℝ) ^ 2 * (lam ^ 2 + n * γ) * (4 * σ * (3 * S₀ ^ 2 + 3 * δ) * S₀ ^ 2) := by
        have h1 : δ * γ ≤ δ := mul_le_of_le_one_right hδ0 hγ1
        have h2 : 3 * (n * S₀ ^ 2) + 3 * (n * (δ * γ)) ≤ n * (3 * S₀ ^ 2 + 3 * δ) := by
          have := mul_le_mul_of_nonneg_left h1 hn0.le
          linarith only [this]
        have h3 : 4 * (n * (σ * γ)) ≤ 4 * σ * (lam ^ 2 + n * γ) := by
          have := mul_le_mul_of_nonneg_left hX2 (by positivity : 0 ≤ 4 * σ)
          linarith only [this]
        refine (mul_le_mul h3 (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
          (by positivity)).trans_eq ?_
        ring
      have eA : A * (n : ℝ) ^ 2 * (lam ^ 2 + n * γ) =
          4 * ((n : ℝ) ^ 2 * (lam ^ 2 + n * γ) * (4 * Ac ^ 2 * S₀ ^ 2 * Cs ^ 2 * J) +
            (n : ℝ) ^ 2 * (lam ^ 2 + n * γ) * (3 * S₀ ^ 4 * (σ ^ 2 + Cs ^ 2 * J + 1)) +
            (n : ℝ) ^ 2 * (lam ^ 2 + n * γ) * (δ * (12 * S₀ ^ 2 + 3 * δ)) +
            (n : ℝ) ^ 2 * (lam ^ 2 + n * γ) * (4 * σ * (3 * S₀ ^ 2 + 3 * δ) * S₀ ^ 2)) := by
        rw [hA]
        ring
      rw [eA]
      linarith only [r1, r2, r3, r4]
    have hT0 := frameF_T0norm hd hQ W (frameu κ₀ lam U d) hu
    rw [← hFu] at hT0
    have hNs := frameF_noise hd hQ W hE hJ' hJ0 hW4 L hLe
      (fun j y => frameNx κ₀ lam U d j y) hNx (a1 := n * S₀ ^ 2) hWrs htr
    have hNs' : ∑ j, ∑ y, ‖frameNx κ₀ lam U d j y‖ ^ 2 / d.mass y ≤ CN * n := by
      refine hNs.trans ?_
      rw [hmγ, hCN, hσ]
      have h1 : (64 / 49 * γ * S₀ ^ 4) * ((n : ℝ) * S₀ ^ 2) ^ 2 ≤
          64 / 49 * S₀ ^ 4 * S₀ ^ 4 * n := by
        have e : (64 / 49 * γ * S₀ ^ 4) * ((n : ℝ) * S₀ ^ 2) ^ 2 =
            (64 / 49 * S₀ ^ 4 * S₀ ^ 4 * n) * (n * γ) := by ring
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
    rw [hfn, frameF_genDiv H0 E γ (frameF κ₀ lam U) hn2, ← hfn, hfd, div_le_iff₀ (by positivity)]
    refine hgen.trans ?_
    have e : (-(F / (n : ℝ) ^ 2) / 2 + Ce * (lam ^ 2 + n * γ + 1 / n)) * (n : ℝ) ^ 2 =
        -F / 2 + Ce * (n : ℝ) ^ 2 * (lam ^ 2 + n * γ) + Ce * n := by
      have := hn0.ne'
      field_simp
      ring
    rw [e]
    have h1 : 4 * A ≤ Ce := by rw [hCe]; linarith
    have h2 : CN ≤ Ce := by rw [hCe]; linarith
    have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (sq_nonneg (n : ℝ)) hX)
    have h4 := mul_le_mul_of_nonneg_right h2 hn0.le
    linarith only [h3, h4]
  · -- the bracket
    have hbr := frameF_bracket hd hQ W hE h43 hWs hW4 hWrs (frameu κ₀ lam U d) L hLe
      (fun j y => frameNx κ₀ lam U d j y) hNx
    rw [← hFu, hmγ] at hbr
    have h1 : bracketAt H0 E γ (frameF κ₀ lam U) Z s ≤
        4 * (64 / 49 * γ * (8 * Ac ^ 4 * S₀ ^ 4 + 2 * S₀ ^ 8) * (n : ℝ) ^ 2 * F) := by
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
    have h2 : 4 * (64 / 49 * γ * (8 * Ac ^ 4 * S₀ ^ 4 + 2 * S₀ ^ 8) * (n : ℝ) ^ 2 * F) ≤
        4 * cB * S₀ ^ 4 * γ * ((n : ℝ) ^ 2) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hFn
        (by positivity : 0 ≤ 4 * (cB * γ) * (n : ℝ) ^ 2)
      have e1 : 4 * (64 / 49 * γ * (8 * Ac ^ 4 * S₀ ^ 4 + 2 * S₀ ^ 8) * (n : ℝ) ^ 2 * F) =
          4 * (cB * γ) * (n : ℝ) ^ 2 * F := by rw [hcB]; ring
      have e2 : 4 * (cB * γ) * (n : ℝ) ^ 2 * (n * S₀ ^ 2) ^ 2 =
          4 * cB * S₀ ^ 4 * γ * ((n : ℝ) ^ 2) ^ 2 := by ring
      rw [e1, ← e2]
      exact h
    have hγn : Ce * γ ≤ Ce / n := by
      rw [le_div_iff₀ hn0, mul_assoc, mul_comm γ]
      exact mul_le_of_le_one_right (by rw [hCe]; linarith) hnγ
    refine le_trans ?_ hγn
    rw [hfn, frameF_bracketDiv H0 E γ (frameF κ₀ lam U) hn2, div_le_iff₀ (by positivity)]
    refine (h1.trans h2).trans ?_
    have h3 : 4 * cB * S₀ ^ 4 ≤ Ce := by rw [hCe]; linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hγ.le) (by positivity)

end AndersonEdge
