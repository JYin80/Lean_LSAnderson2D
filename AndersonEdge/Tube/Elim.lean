module

public import AndersonEdge.Tube.Bands
public import AndersonEdge.Tube.Forms

/-!
# Elimination of the high modes

Lemma 32 [tube:elim]: the identity (73.4) [tube:completion], the coercive bound
(73.5) [tube:coercive] and the comparison (73.6) [tube:pair] with the operator on the low modes.
-/

@[expose] public section

open Matrix

noncomputable section

namespace AndersonEdge

/-- (73.4) [tube:completion]: `K + 1 = T* D T + b J + b² (c_n - C₁* D⁻¹ C₁)`. -/
theorem tube_completion (n : ℕ) [NeZero n] (b : ℝ) (V : Site n → ℝ) :
    tubeOp b V + 1 = (tubeTri b V).conjTranspose *
        Matrix.diagonal (fun p => ((1 + gridSymbol p : ℝ) : ℂ)) * tubeTri b V +
      (b : ℂ) • tubeNear V + ((b ^ 2 : ℝ) : ℂ) • ((tubeConst n : ℂ) • (1 : Matrix _ _ ℂ) -
        (tubeRaise V).conjTranspose * tubeInvD n * tubeRaise V) := by
  have ha : ∀ p : Site n, ((1 + gridSymbol p : ℝ) : ℂ) ≠ 0 := fun p => by
    have h1 := (gridSymbol_bounds p).1
    have h2 : 0 ≤ freqSq p := by unfold freqSq; positivity
    exact_mod_cast (by linarith : (0 : ℝ) < 1 + gridSymbol p).ne'
  set D : Matrix (Site n) (Site n) ℂ :=
    Matrix.diagonal (fun p => ((1 + gridSymbol p : ℝ) : ℂ)) with hD
  set X : Matrix (Site n) (Site n) ℂ := Matrix.of fun p q => tubeXi V (p - q) with hX
  have hDE : D * tubeInvD n = 1 := by
    rw [hD, tubeInvD, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun p => ?_)
    rw [Complex.ofReal_inv, mul_inv_cancel₀ (ha p)]
  have hED : tubeInvD n * D = 1 := by
    rw [hD, tubeInvD, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun p => ?_)
    rw [Complex.ofReal_inv, inv_mul_cancel₀ (ha p)]
  have hEs : (tubeInvD n).conjTranspose = tubeInvD n := by
    rw [tubeInvD, Matrix.diagonal_conjTranspose]
    refine congrArg Matrix.diagonal (funext fun p => ?_)
    rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  have hTs : (tubeTri b V).conjTranspose =
      1 + (b : ℂ) • ((tubeRaise V).conjTranspose * tubeInvD n) := by
    rw [tubeTri, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, hEs, Complex.star_def, Complex.conj_ofReal]
  have h1 : (tubeTri b V).conjTranspose * D = D + (b : ℂ) • (tubeRaise V).conjTranspose := by
    rw [hTs, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, hED,
      Matrix.mul_one]
  have h2 : (tubeTri b V).conjTranspose * D * tubeTri b V =
      D + (b : ℂ) • tubeRaise V + (b : ℂ) • (tubeRaise V).conjTranspose +
        ((b : ℂ) * b) • ((tubeRaise V).conjTranspose * tubeInvD n * tubeRaise V) := by
    rw [h1, tubeTri, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.mul_smul,
      ← Matrix.mul_assoc D, hDE, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Matrix.mul_assoc (tubeRaise V).conjTranspose]
    abel
  have hK : tubeOp b V + 1 = D + ((b ^ 2 : ℝ) : ℂ) • ((tubeConst n : ℂ) • (1 : Matrix _ _ ℂ)) +
      (b : ℂ) • X := by
    ext p q
    simp only [tubeOp, hD, hX, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · push_cast; ring
    · ring
  have hJ : tubeNear V = X - tubeRaise V - (tubeRaise V).conjTranspose := by rw [tubeNear, hX]
  have hb : ((b ^ 2 : ℝ) : ℂ) = (b : ℂ) * b := by push_cast; ring
  rw [hK, h2, hJ, hb]
  simp only [smul_sub]
  abel

/-- `C₁` raises the frequency, so `P T f = P T P f`, proof of Lemma 32 [tube:elim]. -/
theorem tubeTri_cut (n : ℕ) [NeZero n] (N : ℕ) (b : ℝ) (V : Site n → ℝ) (f : Site n → ℂ) :
    tubeCut N ((tubeTri b V).mulVec f) = tubeCut N ((tubeTri b V).mulVec (tubeCut N f)) := by
  funext p
  by_cases hp : lattice_shell p < N
  swap
  · simp only [tubeCut, hp, ite_false]
  have h1 : ∀ h : Site n → ℂ, (tubeTri b V).mulVec h p =
      h p + (b : ℂ) * ((((1 + gridSymbol p)⁻¹ : ℝ) : ℂ) * ∑ q, tubeRaise V p q * h q) := by
    intro h
    rw [tubeTri, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec, tubeInvD, Matrix.mulVec_diagonal]
    simp only [Matrix.mulVec, dotProduct]
  have h2 : ∑ q, tubeRaise V p q * f q = ∑ q, tubeRaise V p q * tubeCut N f q := by
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : lattice_shell q < N
    · simp only [tubeCut, hq, ite_true]
    have h3 : tubeBand p ≤ tubeBand q := Nat.log_mono_right (by omega)
    have h4 : tubeRaise V p q = 0 := by
      rw [tubeRaise, Matrix.of_apply, ite_eq_right (by omega)]
    rw [h4, zero_mul, zero_mul]
  have h5 : tubeCut N f p = f p := by simp only [tubeCut, hp, ite_true]
  have h6 : (tubeTri b V).mulVec f p = (tubeTri b V).mulVec (tubeCut N f) p := by
    rw [h1, h1, h2, h5]
  simp only [tubeCut, hp, ite_true] at h6 ⊢
  exact h6

section

variable {n : ℕ} [NeZero n]

/-! ### Facts on the norms `H^t` -/

omit [NeZero n] in
/-- The weight `|p|²` is not negative, §73.1 [tube:fourier]. -/
private theorem elim_freq_nonneg (p : Site n) : 0 ≤ freqSq p := by unfold freqSq; positivity

omit [NeZero n] in
/-- `|p|_∞² ≤ |p|²`, §73.1 [tube:fourier]. -/
private theorem elim_shell_sq (p : Site n) : (lattice_shell p : ℝ) ^ 2 ≤ freqSq p := by
  unfold lattice_shell freqSq
  have h : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) ^ 2 = (z : ℝ) ^ 2 := fun z => by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rcases max_cases p.1.valMinAbs.natAbs p.2.valMinAbs.natAbs with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
    rw [h1, h] <;> nlinarith [sq_nonneg (p.1.valMinAbs : ℝ), sq_nonneg (p.2.valMinAbs : ℝ)]

/-- The square of the norm `H^t`, §73.1 [tube:fourier]. -/
private theorem elim_sob_sq (s : ℝ) (f : Site n → ℂ) :
    tubeSob s f ^ 2 = ∑ p, (1 + freqSq p) ^ s * ‖f p‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun p _ => by have := elim_freq_nonneg p; positivity)

/-- The norm `H^t` is not negative, §73.1 [tube:fourier]. -/
private theorem elim_sob_nonneg (s : ℝ) (f : Site n → ℂ) : 0 ≤ tubeSob s f := Real.sqrt_nonneg _

/-- The norm `H^t` increases with `t`, §73.1 [tube:fourier]. -/
private theorem elim_sob_mono {s s' : ℝ} (h : s ≤ s') (f : Site n → ℂ) :
    tubeSob s f ≤ tubeSob s' f := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun p _ => ?_)
  gcongr
  linarith [elim_freq_nonneg p]

/-- The square of the norm `ℓ²`, §73.1 [tube:fourier]. -/
private theorem elim_sob_zero (f : Site n → ℂ) : tubeSob 0 f ^ 2 = ∑ p, ‖f p‖ ^ 2 := by
  rw [elim_sob_sq]
  simp only [Real.rpow_zero, one_mul]

/-- The gain on the modes with `|p|_∞ ≥ N`, proof of Lemma 32 [tube:elim]. -/
private theorem elim_sob_high {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : s ≤ 3 / 4) {f : Site n → ℂ}
    (hf : ∀ p, lattice_shell p < N → f p = 0) :
    tubeSob s f ≤ (N : ℝ) ^ (s - 3 / 4) * tubeSob (3 / 4) f := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (by positivity) (elim_sob_nonneg _ _)) |>.2
  rw [mul_pow, elim_sob_sq, elim_sob_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases hp : lattice_shell p < N
  · simp [hf p hp]
  have h0 := elim_freq_nonneg p
  have h1 : (N : ℝ) ^ 2 ≤ 1 + freqSq p := by
    have : (N : ℝ) ≤ lattice_shell p := by exact_mod_cast not_lt.1 hp
    have h3 : (N : ℝ) ^ 2 ≤ (lattice_shell p : ℝ) ^ 2 := by gcongr
    linarith [elim_shell_sq p]
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h2 : ((N : ℝ) ^ (s - 3 / 4)) ^ 2 = ((N : ℝ) ^ 2) ^ (s - 3 / 4) := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ (s - 3 / 4)), ← Real.rpow_mul hN'.le,
      ← Real.rpow_natCast (N : ℝ), ← Real.rpow_mul hN'.le, mul_comm]
  have h3 : (1 + freqSq p) ^ s = (1 + freqSq p) ^ (s - 3 / 4) * (1 + freqSq p) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add (by linarith), sub_add_cancel]
  rw [h2, h3]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)) (by positivity)

/-- The norm `H^t` as the norm of the weighted vector, §73.1 [tube:fourier]. -/
private theorem elim_sob_norm (s : ℝ) (g : Site n → ℂ) :
    tubeSob s g = ‖(WithLp.toLp 2 (fun p => (((1 + freqSq p) ^ (s / 2) : ℝ) : ℂ) * g p) :
      EuclideanSpace ℂ (Site n))‖ := by
  rw [EuclideanSpace.norm_eq, tubeSob]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun p _ => ?_)
  have h := elim_freq_nonneg p
  have h1 : 0 ≤ (1 + freqSq p) ^ (s / 2) := by positivity
  rw [PiLp.toLp_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1, mul_pow,
    ← Real.rpow_natCast ((1 + freqSq p) ^ (s / 2)), ← Real.rpow_mul (by linarith)]
  norm_num

/-- The triangle inequality for the norm `H^t`, §73.1 [tube:fourier]. -/
private theorem elim_sob_add (s : ℝ) (a c : Site n → ℂ) :
    tubeSob s (a + c) ≤ tubeSob s a + tubeSob s c := by
  rw [elim_sob_norm, elim_sob_norm, elim_sob_norm]
  refine le_trans (le_of_eq ?_) (norm_add_le _ _)
  rw [← WithLp.toLp_add]
  refine congrArg (fun v : Site n → ℂ => ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Site n))‖) ?_
  funext p
  simp only [Pi.add_apply]
  ring

/-- The norm `H^t` is homogeneous, §73.1 [tube:fourier]. -/
private theorem elim_sob_smul (s : ℝ) (c : ℂ) (a : Site n → ℂ) :
    tubeSob s (c • a) = ‖c‖ * tubeSob s a := by
  have h : ∀ p, (1 + freqSq p) ^ s * ‖(c • a) p‖ ^ 2 =
      ‖c‖ ^ 2 * ((1 + freqSq p) ^ s * ‖a p‖ ^ 2) := fun p => by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul]; ring
  rw [tubeSob, Finset.sum_congr rfl fun p _ => h p, ← Finset.mul_sum,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), tubeSob]

/-- Interpolation between `ℓ²` and `H^{3/4}`, proof of Lemma 32 [tube:elim]. -/
private theorem elim_sob_interp {δ : ℝ} (hδ : 0 < δ) (f : Site n → ℂ) :
    tubeSob (5 / 8) f ^ 2 ≤ δ * tubeSob (3 / 4) f ^ 2 + δ⁻¹ ^ 5 * tubeSob 0 f ^ 2 := by
  rw [elim_sob_sq, elim_sob_sq, elim_sob_sq, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have h := elim_freq_nonneg p
  obtain ⟨x, hx⟩ : ∃ x, x = (1 + freqSq p) ^ (1 / 8 : ℝ) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have h5 : (1 + freqSq p) ^ (5 / 8 : ℝ) = x ^ 5 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have h6 : (1 + freqSq p) ^ (3 / 4 : ℝ) = x ^ 6 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  rw [h5, h6, Real.rpow_zero, one_mul, ← mul_assoc, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hd : 0 < δ⁻¹ := by positivity
  rcases le_total δ⁻¹ x with h1 | h1
  · have : 1 ≤ δ * x := by
      calc (1 : ℝ) = δ * δ⁻¹ := by field_simp
        _ ≤ _ := by gcongr
    have h2 : x ^ 5 * 1 ≤ x ^ 5 * (δ * x) := by gcongr
    have : 0 ≤ δ⁻¹ ^ 5 := by positivity
    nlinarith
  · have h2 : x ^ 5 ≤ δ⁻¹ ^ 5 := by gcongr
    have : 0 ≤ δ * x ^ 6 := by positivity
    linarith

/-- The pairing in `ℓ²` is bounded by the product of the norms, §73.1 [tube:fourier]. -/
private theorem elim_dot_le (a c : Site n → ℂ) : ‖star a ⬝ᵥ c‖ ≤ tubeSob 0 a * tubeSob 0 c := by
  have e : ∀ g : Site n → ℂ, tubeSob 0 g = ‖(WithLp.toLp 2 g : EuclideanSpace ℂ (Site n))‖ := by
    intro g; rw [EuclideanSpace.norm_eq, tubeSob]; simp
  rw [e, e]
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 a : EuclideanSpace ℂ (Site n))
    (WithLp.toLp 2 c)
  refine le_trans (le_of_eq ?_) h
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

/-- The Cauchy-Schwarz inequality with the weight `⟨p⟩^s`, §73.1 [tube:fourier]. -/
private theorem elim_cs_sob (s : ℝ) (a c : Site n → ℂ) :
    ∑ p, (1 + freqSq p) ^ s * (‖a p‖ * ‖c p‖) ≤ tubeSob s a * tubeSob s c := by
  have h : ∀ p : Site n, (1 + freqSq p) ^ s * (‖a p‖ * ‖c p‖) =
      (Real.sqrt ((1 + freqSq p) ^ s) * ‖a p‖) * (Real.sqrt ((1 + freqSq p) ^ s) * ‖c p‖) := by
    intro p
    have h0 : 0 ≤ (1 + freqSq p) ^ s := by have := elim_freq_nonneg p; positivity
    conv_lhs => rw [← Real.mul_self_sqrt h0]
    ring
  simp only [h]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_)
  have h1 : ∀ e : Site n → ℂ, Real.sqrt (∑ p, (Real.sqrt ((1 + freqSq p) ^ s) * ‖e p‖) ^ 2) =
      tubeSob s e := fun e => by
    rw [tubeSob]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun p _ => ?_)
    rw [mul_pow, Real.sq_sqrt]
    have := elim_freq_nonneg p; positivity
  rw [h1, h1]

/-! ### The quadratic form -/

/-- `C₁* D⁻¹ C₁` is the centred matrix at `N = 1` plus its mean, proof of Lemma 32
[tube:elim]. -/
private theorem elim_square (V : Site n → ℝ) :
    (tubeRaise V).conjTranspose * tubeInvD n * tubeRaise V =
      tubeQuad 1 V + Matrix.diagonal fun p => (tubeMean 1 p : ℂ) := by
  ext p p'
  simp only [tubeQuad, Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_apply, sub_add_cancel]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [tubeInvD, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  by_cases h : 1 ≤ lattice_shell q
  · rw [ite_eq_left h]
  · have h0 : lattice_shell q = 0 := by omega
    have h1 : tubeRaise V q p' = 0 := by
      rw [tubeRaise, Matrix.of_apply, ite_eq_right]
      rw [tubeBand, tubeBand, h0, Nat.log_zero_right]
      omega
    rw [ite_eq_right h, h1, mul_zero]

/-- The mean of the square is at most `c_n`, §73.1 [tube:fourier]. -/
private theorem elim_mean_le (p : Site n) : tubeMean 1 p ≤ tubeConst n := by
  refine Finset.sum_le_sum fun q _ => ?_
  have g1 := (gridSymbol_bounds q).1
  have g2 := elim_shell_sq q
  split_ifs with h
  · have g3 : (1 : ℝ) ≤ lattice_shell q := by exact_mod_cast h.1
    exact inv_anti₀ (by nlinarith) (by linarith)
  · exact inv_nonneg.2 (by have := elim_freq_nonneg q; linarith)

/-- The form of `K + 1` from below, by (73.4) [tube:completion]. -/
private theorem elim_form_lower {Cn Cq : ℝ}
    (hn : ∀ (n : ℕ) [NeZero n] (V : Site n → ℝ) (f g : Site n → ℂ),
      ‖star f ⬝ᵥ (tubeNear V).mulVec g‖ ≤ Cn * tubeB V * tubeSob (5 / 8) f * tubeSob (5 / 8) g)
    (hq : ∀ (n : ℕ) [NeZero n] (e : ℕ) (V : Site n → ℝ) (f g : Site n → ℂ),
      ‖star f ⬝ᵥ (tubeQuad (2 ^ e) V).mulVec g‖ ≤ Cq * (2 ^ e : ℝ) ^ (-(1 / 8) : ℝ) * tubeB V *
        tubeSob (5 / 8) f * tubeSob (5 / 8) g)
    {b : ℝ} (hb : 0 ≤ b) (V : Site n → ℝ) (f : Site n → ℂ) :
    tubeSob 1 ((tubeTri b V).mulVec f) ^ 2 ≤ (star f ⬝ᵥ (tubeOp b V).mulVec f).re +
      tubeSob 0 f ^ 2 + (b * (Cn * tubeB V) + b ^ 2 * (Cq * tubeB V)) *
        tubeSob (5 / 8) f ^ 2 := by
  set w := (tubeTri b V).mulVec f with hw
  have h1 := congrArg (fun M : Matrix (Site n) (Site n) ℂ => star f ⬝ᵥ M.mulVec f)
    (tube_completion n b V)
  simp only [Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, Matrix.sub_mulVec, dotProduct_sub] at h1
  have ht1 : star f ⬝ᵥ ((tubeTri b V).conjTranspose *
      Matrix.diagonal (fun p : Site n => ((1 + gridSymbol p : ℝ) : ℂ)) * tubeTri b V).mulVec f =
      ((∑ p, (1 + gridSymbol p) * ‖w p‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.star_mulVec, ← hw]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Complex.conj_mul']; ring
  have ht3 : star f ⬝ᵥ (Matrix.diagonal fun p : Site n => (tubeMean 1 p : ℂ)).mulVec f =
      ((∑ p, tubeMean 1 p * ‖f p‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Complex.conj_mul']; ring
  have ht4 : star f ⬝ᵥ f = ((∑ p, ‖f p‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']; push_cast; rfl
  rw [ht1, elim_square, Matrix.add_mulVec, dotProduct_add, ht3, ht4] at h1
  have h2 := congrArg Complex.re h1
  simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re] at h2
  have h3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans (hn n V f f))).1
  have h4 := (abs_le.1 ((Complex.abs_re_le_norm _).trans (hq n 0 V f f))).2
  rw [pow_zero, pow_zero, Real.one_rpow, mul_one] at h4
  have h5 : ∑ p, tubeMean 1 p * ‖f p‖ ^ 2 ≤ tubeConst n * ∑ p, ‖f p‖ ^ 2 := by
    rw [Finset.mul_sum]; gcongr with p; exact elim_mean_le p
  have h6 : tubeSob 1 w ^ 2 ≤ ∑ p, (1 + gridSymbol p) * ‖w p‖ ^ 2 := by
    rw [elim_sob_sq]
    refine Finset.sum_le_sum fun p _ => ?_
    have g1 := (gridSymbol_bounds p).1
    have := elim_freq_nonneg p
    rw [Real.rpow_one]; gcongr; linarith
  rw [elim_sob_zero]
  have h7 := mul_le_mul_of_nonneg_left h3 hb
  have h8 := mul_le_mul_of_nonneg_left h4 (sq_nonneg b)
  have h9 := mul_le_mul_of_nonneg_left h5 (sq_nonneg b)
  nlinarith

end

/-- (73.5) [tube:coercive]. The constants depend on nothing. -/
theorem tube_coercive : ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ (n : ℕ) [NeZero n] (b : ℝ), 0 ≤ b →
    ∀ (V : Site n → ℝ) (f : Site n → ℂ), tubeSob (3 / 4) f ^ 2 ≤
      C * (star f ⬝ᵥ (tubeOp b V).mulVec f).re +
        (C * ((1 + b) * tubeB V)) ^ D * tubeSob 0 f ^ 2 := by
  obtain ⟨Cr, hCr, hr⟩ := tubeRaise_le
  obtain ⟨Cn, hCn, hn⟩ := tubeNear_le
  obtain ⟨Cq, hCq, hq⟩ := tubeQuad_le
  refine ⟨4 + 8 * (Cr + Cn + Cq + 1), 14, by positivity, fun n _ b hb V f => ?_⟩
  have h1 := elim_form_lower hn hq hb V f
  have hB1 := (tubeB_continuous n).2 V
  obtain ⟨G, hG⟩ : ∃ G, G = Cr + Cn + Cq + 1 := ⟨_, rfl⟩
  have hG1 : 1 ≤ G := by rw [hG]; linarith
  rw [← hG]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = G * ((1 + b) * tubeB V) := ⟨_, rfl⟩
  have hbB : 1 ≤ (1 + b) * tubeB V := one_le_mul_of_one_le_of_one_le (by linarith) hB1
  have hY1 : 1 ≤ Y := by rw [hY]; exact one_le_mul_of_one_le_of_one_le hG1 hbB
  set M := b * (Cn * tubeB V) + b ^ 2 * (Cq * tubeB V) with hM
  have hM0 : 0 ≤ M := by positivity
  have hMY : M ≤ Y ^ 2 := by
    rw [hY]
    have g1 : M ≤ G * ((1 + b) ^ 2 * tubeB V) := by
      have : b * Cn + b ^ 2 * Cq ≤ G * (1 + b) ^ 2 := by
        rw [hG]; nlinarith [mul_nonneg hb hCn.le, mul_nonneg hb hCq.le, mul_nonneg hb hCr.le,
          mul_nonneg (sq_nonneg b) hCn.le, mul_nonneg (sq_nonneg b) hCr.le]
      calc M = (b * Cn + b ^ 2 * Cq) * tubeB V := by rw [hM]; ring
        _ ≤ G * (1 + b) ^ 2 * tubeB V := by gcongr
        _ = _ := by ring
    calc M ≤ G * ((1 + b) ^ 2 * tubeB V) := g1
      _ ≤ G ^ 2 * ((1 + b) ^ 2 * tubeB V ^ 2) := by
          gcongr
          · exact le_self_pow₀ hG1 (by norm_num)
          · exact le_self_pow₀ hB1 (by norm_num)
      _ = _ := by ring
  -- `f` against `T f`
  have h2 : tubeSob (3 / 4) f ≤ tubeSob 1 ((tubeTri b V).mulVec f) + Y * tubeSob 0 f := by
    have g1 : f = (tubeTri b V).mulVec f +
        (-(b : ℂ)) • (tubeInvD n * tubeRaise V).mulVec f := by
      rw [tubeTri, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, neg_smul,
        add_neg_cancel_right]
    calc tubeSob (3 / 4) f = tubeSob (3 / 4) ((tubeTri b V).mulVec f +
          (-(b : ℂ)) • (tubeInvD n * tubeRaise V).mulVec f) := by rw [← g1]
      _ ≤ _ := elim_sob_add _ _ _
      _ ≤ _ := by
          refine add_le_add (elim_sob_mono (by norm_num) _) ?_
          rw [elim_sob_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hb]
          refine (mul_le_mul_of_nonneg_left (hr n V f) hb).trans ?_
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (elim_sob_nonneg _ _)
          rw [hY]
          calc b * (Cr * tubeB V) = Cr * (b * tubeB V) := by ring
            _ ≤ G * ((1 + b) * tubeB V) := by gcongr <;> linarith
  have s0 := elim_sob_nonneg 0 f
  have s1 := elim_sob_nonneg 1 ((tubeTri b V).mulVec f)
  have s3 := elim_sob_nonneg (3 / 4) f
  have h3 : tubeSob (3 / 4) f ^ 2 ≤ 2 * tubeSob 1 ((tubeTri b V).mulVec f) ^ 2 +
      2 * Y ^ 2 * tubeSob 0 f ^ 2 := by
    calc _ ≤ (tubeSob 1 ((tubeTri b V).mulVec f) + Y * tubeSob 0 f) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (tubeSob 1 ((tubeTri b V).mulVec f) - Y * tubeSob 0 f)]
  have hδ : 0 < (4 * Y ^ 2)⁻¹ := by positivity
  have h4 := elim_sob_interp hδ f
  rw [inv_inv] at h4
  have h5 : M * tubeSob (5 / 8) f ^ 2 ≤ 1 / 4 * tubeSob (3 / 4) f ^ 2 +
      Y ^ 2 * (4 * Y ^ 2) ^ 5 * tubeSob 0 f ^ 2 := by
    calc _ ≤ Y ^ 2 * ((4 * Y ^ 2)⁻¹ * tubeSob (3 / 4) f ^ 2 +
          (4 * Y ^ 2) ^ 5 * tubeSob 0 f ^ 2) := by gcongr
      _ = _ := by field_simp
  have h6 : tubeSob (3 / 4) f ^ 2 ≤ 4 * (star f ⬝ᵥ (tubeOp b V).mulVec f).re +
      (4 + 4 * Y ^ 2 * (1 + (4 * Y ^ 2) ^ 5)) * tubeSob 0 f ^ 2 := by nlinarith
  -- the form may be negative, so the constant before it is compared with the mass
  obtain ⟨E, hE⟩ : ∃ E, E = 4 + 4 * Y ^ 2 * (1 + (4 * Y ^ 2) ^ 5) := ⟨_, rfl⟩
  rw [← hE] at h6
  have hE1 : E ≤ 4104 * Y ^ 12 := by
    have g1 : 1 ≤ Y ^ 12 := one_le_pow₀ hY1
    have g2 : Y ^ 2 ≤ Y ^ 12 := pow_le_pow_right₀ hY1 (by norm_num)
    rw [hE]
    have g3 : 4 + 4 * Y ^ 2 * (1 + (4 * Y ^ 2) ^ 5) = 4 + 4 * Y ^ 2 + 4096 * Y ^ 12 := by ring
    linarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (4 + 8 * G) * ((1 + b) * tubeB V) := ⟨_, rfl⟩
  have hZY : 8 * Y ≤ Z := by rw [hZ, hY]; nlinarith
  have hZG : 4 + 8 * G ≤ Z := by rw [hZ]; nlinarith
  have hfin : E * (1 + 2 * G) ≤ Z ^ 14 := by
    have g1 : 1 + 2 * G ≤ Z := by linarith
    have g2 : (8 * Y) ^ 12 ≤ Z ^ 12 := by gcongr
    have g3 : 1 ≤ Z := by linarith
    calc E * (1 + 2 * G) ≤ 4104 * Y ^ 12 * Z := by gcongr
      _ ≤ (8 * Y) ^ 12 * Z := by
          rw [mul_pow]; gcongr; norm_num
      _ ≤ Z ^ 12 * Z := by gcongr
      _ = Z ^ 13 := by ring
      _ ≤ Z ^ 14 := pow_le_pow_right₀ g3 (by norm_num)
  rw [← hZ]
  have h8 := mul_le_mul_of_nonneg_right hfin (sq_nonneg (tubeSob 0 f))
  have h9 : 0 ≤ 4 * (star f ⬝ᵥ (tubeOp b V).mulVec f).re + E * tubeSob 0 f ^ 2 :=
    (sq_nonneg _).trans h6
  have h10 := mul_nonneg (by linarith : 0 ≤ 2 * G) h9
  nlinarith

section

variable {n : ℕ} [NeZero n]

/-! ### The extension `Gz` and the identity behind the comparison -/

/-- The extension of Lemma 32 [tube:elim]: existence and its distance to `z`. The constants are
those of the smallness of `b B N^{-3/4}` and do not depend on the array. -/
private theorem elim_pair_ext : ∃ (c₀ C : ℝ), 0 < c₀ ∧ 0 < C ∧
    ∀ (n : ℕ) [NeZero n] (N : ℕ) (b : ℝ), 8 ≤ N → 0 ≤ b →
      ∀ V : Site n → ℝ, b * tubeB V * (N : ℝ) ^ (-(3 / 4) : ℝ) ≤ c₀ → ∀ z : Site n → ℂ,
      tubeCut N z = z → ∃ g : Site n → ℂ, tubeCut N g = z ∧
        (∀ p, N ≤ lattice_shell p → (tubeTri b V).mulVec g p = 0) ∧
        tubeSob (3 / 4) (g - z) ≤ C * b * tubeB V * tubeSob 0 z ∧
        tubeCut N ((tubeTri b V).mulVec g) = tubeCut N ((tubeTri b V).mulVec z) := by
  obtain ⟨Cr, hCr, hr⟩ := tubeRaise_le
  refine ⟨(2 * Cr)⁻¹, 2 * Cr, by positivity, by positivity, ?_⟩
  intro n _ N b hN8 hb V hsm z hz
  have hB1 := (tubeB_continuous n).2 V
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let R : Matrix (Site n) (Site n) ℂ := (b : ℂ) • (tubeInvD n * tubeRaise V)
  let hi : (Site n → ℂ) → Site n → ℂ := fun h p => if lattice_shell p < N then 0 else R.mulVec h p
  have hR : ∀ h, tubeSob (3 / 4) (hi h) ≤ b * (Cr * tubeB V) * tubeSob 0 h := by
    intro h
    have g1 : tubeSob (3 / 4) (hi h) ≤ tubeSob (3 / 4) (R.mulVec h) := by
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun p _ => ?_)
      have := elim_freq_nonneg p
      gcongr
      simp only [hi]; split_ifs
      · simp
      · exact le_rfl
    refine g1.trans ?_
    simp only [R, Matrix.smul_mulVec]
    rw [elim_sob_smul, Complex.norm_real, Real.norm_of_nonneg hb, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hr n V h) hb
  have hR0 : ∀ h, tubeSob 0 (hi h) ≤ 1 / 2 * tubeSob 0 h := by
    intro h
    have s0 := elim_sob_nonneg 0 h
    refine (elim_sob_high (N := N) (by omega) (by norm_num) fun p hp => by
      simp only [hi, hp, ite_true]).trans ?_
    calc _ ≤ (N : ℝ) ^ ((0 : ℝ) - 3 / 4) * (b * (Cr * tubeB V) * tubeSob 0 h) := by
          gcongr; exact hR h
      _ = Cr * (b * tubeB V * (N : ℝ) ^ (-(3 / 4) : ℝ)) * tubeSob 0 h := by
          rw [zero_sub]; ring
      _ ≤ Cr * (2 * Cr)⁻¹ * tubeSob 0 h := by gcongr
      _ = _ := by field_simp
  let L : (Site n → ℂ) →ₗ[ℂ] (Site n → ℂ) :=
    { toFun := fun h => h + hi h
      map_add' := fun a c => by
        funext p; simp only [hi, Matrix.mulVec_add, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c a => by
        funext p; simp only [hi, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; split_ifs <;> ring }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro h hh
    have g1 : h = (-1 : ℂ) • hi h := by
      have : h + hi h = 0 := hh
      rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left this
    have g2 : tubeSob 0 h ≤ 1 / 2 * tubeSob 0 h := by
      calc tubeSob 0 h = tubeSob 0 ((-1 : ℂ) • hi h) := by rw [← g1]
        _ = tubeSob 0 (hi h) := by rw [elim_sob_smul]; simp
        _ ≤ _ := hR0 h
    have g3 : tubeSob 0 h = 0 := le_antisymm (by linarith) (elim_sob_nonneg _ _)
    have g4 := elim_sob_zero h
    rw [g3] at g4
    funext p
    have g5 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => by positivity).1
      (by rw [← g4]; norm_num : ∑ p, ‖h p‖ ^ 2 = 0) p (Finset.mem_univ p)
    simpa using g5
  obtain ⟨g, hg⟩ := (LinearMap.injective_iff_surjective.1 hinj) z
  have hg' : g + hi g = z := hg
  have hz0 : ∀ p, ¬lattice_shell p < N → z p = 0 := fun p hp => by
    rw [← hz]; simp only [tubeCut, hp, ite_false]
  have hgz : tubeCut N g = z := by
    funext p
    have := congrFun hg' p
    simp only [Pi.add_apply, hi] at this
    simp only [tubeCut]
    split_ifs at this ⊢ with hp
    · simpa using this
    · exact (hz0 p hp).symm
  refine ⟨g, hgz, fun p hp => ?_, ?_, ?_⟩
  · have := congrFun hg' p
    simp only [Pi.add_apply, hi, not_lt.2 hp, ite_false] at this
    rw [tubeTri, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, this, hz0 p (not_lt.2 hp)]
  · have g1 : g - z = (-1 : ℂ) • hi g := by rw [← hg', neg_one_smul]; abel
    have g2 : tubeSob 0 g ≤ 2 * tubeSob 0 z := by
      have : tubeSob 0 g ≤ tubeSob 0 z + 1 / 2 * tubeSob 0 g := by
        have g3 : g = z + (-1 : ℂ) • hi g := by rw [← g1]; abel
        calc tubeSob 0 g = tubeSob 0 (z + (-1 : ℂ) • hi g) := by rw [← g3]
          _ ≤ _ := elim_sob_add _ _ _
          _ ≤ _ := by gcongr; rw [elim_sob_smul]; simpa using hR0 g
      linarith
    rw [g1, elim_sob_smul]
    calc _ ≤ 1 * (b * (Cr * tubeB V) * tubeSob 0 g) := by
          rw [norm_neg, norm_one]; gcongr; exact hR g
      _ ≤ 1 * (b * (Cr * tubeB V) * (2 * tubeSob 0 z)) := by gcongr
      _ = _ := by ring
  · rw [tubeTri_cut, hgz]

/-- (73.4) [tube:completion] as an identity of sesquilinear forms. -/
private theorem elim_form_id (b : ℝ) (V : Site n → ℝ) (u v : Site n → ℂ) :
    star u ⬝ᵥ (tubeOp b V).mulVec v = (∑ p, star ((tubeTri b V).mulVec u p) *
        ((1 + gridSymbol p : ℝ) : ℂ) * (tubeTri b V).mulVec v p) +
      (b : ℂ) * star u ⬝ᵥ (tubeNear V).mulVec v +
      (b ^ 2 : ℂ) * ((∑ p, star (u p) * (tubeDiag 1 p : ℂ) * v p) -
        star u ⬝ᵥ (tubeQuad 1 V).mulVec v) - star u ⬝ᵥ v := by
  have h1 := congrArg (fun M : Matrix (Site n) (Site n) ℂ => star u ⬝ᵥ M.mulVec v)
    (tube_completion n b V)
  simp only [Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, Matrix.sub_mulVec, dotProduct_sub] at h1
  have ht1 : star u ⬝ᵥ ((tubeTri b V).conjTranspose *
      Matrix.diagonal (fun p : Site n => ((1 + gridSymbol p : ℝ) : ℂ)) * tubeTri b V).mulVec v =
      ∑ p, star ((tubeTri b V).mulVec u p) * ((1 + gridSymbol p : ℝ) : ℂ) *
        (tubeTri b V).mulVec v p := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.star_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [ht1, elim_square, Matrix.add_mulVec, dotProduct_add] at h1
  have ht3 : ∑ p, star (u p) * (tubeDiag 1 p : ℂ) * v p = (tubeConst n : ℂ) * star u ⬝ᵥ v -
      star u ⬝ᵥ (Matrix.diagonal fun p : Site n => (tubeMean 1 p : ℂ)).mulVec v := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Finset.mul_sum, tubeDiag]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    push_cast; ring
  rw [ht3]
  push_cast at h1 ⊢
  linear_combination h1

/-- The operator on the low modes against the full one on low arguments, proof of Lemma 32
[tube:elim]. -/
private theorem elim_low_id {N : ℕ} (b : ℝ) (V : Site n → ℝ) {z y : Site n → ℂ}
    (hz : tubeCut N z = z) (hy : tubeCut N y = y) : star z ⬝ᵥ (tubeLow N b V).mulVec y =
      star z ⬝ᵥ (tubeOp b V).mulVec y -
        (b ^ 2 : ℂ) * ∑ p, star (z p) * (tubeMean N p : ℂ) * y p := by
  have hy0 : ∀ p, ¬lattice_shell p < N → y p = 0 := fun p hp => by
    rw [← hy]; simp only [tubeCut, hp, ite_false]
  have hz0 : ∀ p, ¬lattice_shell p < N → z p = 0 := fun p hp => by
    rw [← hz]; simp only [tubeCut, hp, ite_false]
  simp only [dotProduct, Pi.star_apply, mulVec, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : lattice_shell p < N
  swap
  · simp [hz0 p hp]
  have e0 : (b ^ 2 : ℂ) * (star (z p) * (tubeMean N p : ℂ) * y p) =
      ∑ q, star (z p) * (if p = q then (b ^ 2 : ℂ) * (tubeMean N p : ℂ) * y q else 0) := by
    simp; ring
  rw [e0, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : lattice_shell q < N
  · by_cases hpq : p = q
    · subst hpq
      simp only [tubeLow, tubeOp, tubeDiag, Matrix.add_apply, Matrix.of_apply,
        Matrix.diagonal_apply_eq, hp, and_self, ite_true]
      push_cast; ring
    · simp only [tubeLow, tubeOp, Matrix.add_apply, Matrix.of_apply,
        Matrix.diagonal_apply_ne _ hpq, hp, hq, hpq, and_self, ite_true, ite_false]
      ring
  · simp [hy0 q hq]

/-- The high part of the triangular factors on low arguments, proof of Lemma 32 [tube:elim]. -/
private theorem elim_high_id {N : ℕ} (b : ℝ) (V : Site n → ℝ) {z y : Site n → ℂ}
    (hz : tubeCut N z = z) (hy : tubeCut N y = y) :
    ∑ p, (if lattice_shell p < N then 0 else star ((tubeTri b V).mulVec z p) *
        ((1 + gridSymbol p : ℝ) : ℂ) * (tubeTri b V).mulVec y p) =
      (b ^ 2 : ℂ) * (star z ⬝ᵥ (tubeQuad N V).mulVec y +
        ∑ p, star (z p) * (tubeMean N p : ℂ) * y p) := by
  have hT : ∀ (h : Site n → ℂ), tubeCut N h = h → ∀ p, ¬lattice_shell p < N →
      (tubeTri b V).mulVec h p =
        (b : ℂ) * (((1 + gridSymbol p)⁻¹ : ℝ) : ℂ) * ∑ q, tubeRaise V p q * h q := by
    intro h hh p hp
    have h0 : h p = 0 := by rw [← hh]; simp only [tubeCut, hp, ite_false]
    rw [tubeTri, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, h0,
      zero_add, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Matrix.mulVec_mulVec, tubeInvD,
      Matrix.mulVec_diagonal]
    simp only [Matrix.mulVec, dotProduct]
  have hQ : star z ⬝ᵥ (tubeQuad N V).mulVec y + ∑ p, star (z p) * (tubeMean N p : ℂ) * y p =
      ∑ q : Site n, if N ≤ lattice_shell q then star (∑ p, tubeRaise V q p * z p) *
        (((1 + gridSymbol q)⁻¹ : ℝ) : ℂ) * ∑ p', tubeRaise V q p' * y p' else 0 := by
    have e1 : star z ⬝ᵥ (tubeQuad N V).mulVec y = (∑ p, ∑ p', star (z p) *
        ((∑ q, if N ≤ lattice_shell q then star (tubeRaise V q p) *
          (((1 + gridSymbol q)⁻¹ : ℝ) : ℂ) * tubeRaise V q p' else 0) * y p')) -
        ∑ p, star (z p) * (tubeMean N p : ℂ) * y p := by
      simp only [dotProduct, Pi.star_apply, mulVec, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      have : star (z p) * (tubeMean N p : ℂ) * y p =
          ∑ p', star (z p) * ((if p = p' then (tubeMean N p : ℂ) else 0) * y p') := by
        simp; ring
      rw [this, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p' _ => ?_
      simp only [tubeQuad, Matrix.of_apply]
      rw [← mul_sub, ← sub_mul]
    rw [e1, sub_add_cancel]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with hq
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p' _ => ?_
      rw [star_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [star_mul']; ring
    · simp
  rw [hQ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : lattice_shell p < N
  · simp [hp, not_le.2 hp]
  · rw [ite_eq_right hp, ite_eq_left (not_lt.1 hp), hT z hz p hp, hT y hy p hp]
    have ha : (1 + gridSymbol p : ℝ) ≠ 0 := by
      have h1 := (gridSymbol_bounds p).1
      have h2 := elim_freq_nonneg p
      exact (by linarith : (0 : ℝ) < 1 + gridSymbol p).ne'
    have ha' : ((1 + gridSymbol p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [Complex.ofReal_inv]
    field_simp

/-- The difference of the two pairings in (73.6) [tube:pair] as an exact sum of five terms, for an
extension `g` of `z` whose image under `T` agrees with that of `z` below `N` and vanishes above. -/
private theorem elim_pair_id {N : ℕ} (b t : ℝ) (V : Site n → ℝ) {z g : Site n → ℂ}
    (f : Site n → ℂ) (hz : tubeCut N z = z)
    (hg2 : ∀ p, N ≤ lattice_shell p → (tubeTri b V).mulVec g p = 0)
    (hg4 : tubeCut N ((tubeTri b V).mulVec g) = tubeCut N ((tubeTri b V).mulVec z)) :
    star g ⬝ᵥ ((tubeOp b V).mulVec f - (t : ℂ) • f) -
      star z ⬝ᵥ ((tubeLow N b V).mulVec (tubeCut N f) - (t : ℂ) • tubeCut N f) =
    (b : ℂ) * (star (g - z) ⬝ᵥ (tubeNear V).mulVec f +
        star z ⬝ᵥ (tubeNear V).mulVec (f - tubeCut N f)) +
      (b ^ 2 : ℂ) * (∑ p, star ((g - z) p) * (tubeDiag 1 p : ℂ) * f p) -
      (b ^ 2 : ℂ) * (star (g - z) ⬝ᵥ (tubeQuad 1 V).mulVec f +
        star z ⬝ᵥ (tubeQuad 1 V).mulVec (f - tubeCut N f)) -
      (b ^ 2 : ℂ) * star z ⬝ᵥ (tubeQuad N V).mulVec (tubeCut N f) -
      ((1 + t : ℝ) : ℂ) * star (g - z) ⬝ᵥ f := by
  set y := tubeCut N f with hy
  have hyy : tubeCut N y = y := by
    funext r; simp only [hy, tubeCut]; split_ifs <;> simp
  have hz0 : ∀ p, ¬lattice_shell p < N → z p = 0 := fun p hp => by
    rw [← hz]; simp only [tubeCut, hp, ite_false]
  have hyf : ∀ p, lattice_shell p < N → y p = f p := fun p hp => by
    simp only [hy, tubeCut, hp, ite_true]
  have hzf : star z ⬝ᵥ f = star z ⬝ᵥ y := by
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : lattice_shell p < N
    · rw [hyf p hp]
    · simp [hz0 p hp]
  have hlowpart : ∑ p, star ((tubeTri b V).mulVec g p) * ((1 + gridSymbol p : ℝ) : ℂ) *
      (tubeTri b V).mulVec f p = (∑ p, star ((tubeTri b V).mulVec z p) *
        ((1 + gridSymbol p : ℝ) : ℂ) * (tubeTri b V).mulVec y p) -
      ∑ p, (if lattice_shell p < N then 0 else star ((tubeTri b V).mulVec z p) *
        ((1 + gridSymbol p : ℝ) : ℂ) * (tubeTri b V).mulVec y p) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : lattice_shell p < N
    · have e1 := congrFun hg4 p
      have e2 := congrFun (tubeTri_cut n N b V f) p
      simp only [tubeCut, hp, ite_true] at e1
      rw [← hy] at e2
      simp only [tubeCut, hp, ite_true] at e2
      rw [e1, e2, ite_eq_left hp, sub_zero]
    · rw [hg2 p (not_lt.1 hp), ite_eq_right hp]; simp
  have hdz : ∑ p, star (z p) * (tubeDiag 1 p : ℂ) * y p =
      ∑ p, star (z p) * (tubeDiag 1 p : ℂ) * f p := by
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : lattice_shell p < N
    · rw [hyf p hp]
    · simp [hz0 p hp]
  have h1 := elim_form_id b V g f
  have h2 := elim_form_id b V z y
  have h3 := elim_low_id b V hz hyy
  have h4 := elim_high_id b V hz hyy
  have h5 : ∑ p, star ((g - z) p) * (tubeDiag 1 p : ℂ) * f p =
      (∑ p, star (g p) * (tubeDiag 1 p : ℂ) * f p) -
        ∑ p, star (z p) * (tubeDiag 1 p : ℂ) * y p := by
    rw [hdz, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Pi.sub_apply, star_sub]; ring
  rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, h3, h1, h2, hlowpart, h4,
    h5]
  simp only [star_sub, sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, hzf, smul_eq_mul]
  push_cast
  ring

/-- The diagonal `d_p` at `N = 1` grows at most like `⟨p⟩^{5/4}`, proof of Lemma 32
[tube:elim]. -/
private theorem elim_diag_le : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (p : Site n),
    0 ≤ tubeDiag 1 p ∧ tubeDiag 1 p ≤ 3 * C * (1 + freqSq p) ^ (5 / 8 : ℝ) := by
  obtain ⟨Cd, hCd, hd⟩ := tubeDiag_bounds
  refine ⟨Cd, hCd, fun n _ p => ?_⟩
  have hfr := elim_freq_nonneg p
  obtain ⟨-, d2⟩ := hd n (lattice_shell p + 1) p (Nat.lt_succ_self _)
  have hmean : tubeMean (lattice_shell p + 1) p ≤ tubeMean 1 p := by
    refine Finset.sum_le_sum fun q _ => ?_
    have := (gridSymbol_bounds q).1
    have := elim_freq_nonneg q
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨by omega, h1.2⟩ h2
    · exact inv_nonneg.2 (by linarith)
    · exact le_rfl
  have hmean2 := elim_mean_le p
  have hd0 : 0 ≤ tubeDiag 1 p := by unfold tubeDiag; linarith
  refine ⟨hd0, ?_⟩
  have e1 : tubeDiag 1 p ≤ Cd * Real.log (2 * (lattice_shell p + 1 : ℕ)) := by
    unfold tubeDiag at d2 ⊢; linarith
  have e2 : Real.log (2 * (lattice_shell p + 1 : ℕ)) ≤ 3 * (1 + freqSq p) ^ (1 / 2 : ℝ) := by
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [← Real.sqrt_eq_rpow]
    have e3 : (lattice_shell p : ℝ) ≤ Real.sqrt (1 + freqSq p) :=
      Real.le_sqrt_of_sq_le (by linarith [elim_shell_sq p])
    have e4 : 1 ≤ Real.sqrt (1 + freqSq p) := Real.one_le_sqrt.2 (by linarith)
    push_cast; linarith
  have e5 : (1 + freqSq p) ^ (1 / 2 : ℝ) ≤ (1 + freqSq p) ^ (5 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  calc _ ≤ Cd * (3 * (1 + freqSq p) ^ (5 / 8 : ℝ)) := e1.trans (by gcongr; linarith)
    _ = _ := by ring

end

/-- The sum of the five terms in the error of (73.6) [tube:pair], from the bounds of its seven
pairings by the product `P` of the norms. -/
private theorem elim_sum_le {b t B G C₁ Cn Cq Cd P : ℝ} (hb : 0 ≤ b) (hB1 : 1 ≤ B) (hG1 : 1 ≤ G)
    (hC₁ : 0 ≤ C₁) (g1 : C₁ ≤ G) (g2 : Cn ≤ G)
    (g3 : Cq ≤ G) (g4 : 3 * Cd ≤ G) (hP0 : 0 ≤ P) {a1 a2 a3 a4 a5 a6 a7 : ℂ}
    (m1 : ‖a1‖ ≤ Cn * B * (C₁ * b * B * P)) (m2 : ‖a2‖ ≤ Cn * B * P)
    (m3 : ‖a3‖ ≤ 3 * Cd * (C₁ * b * B * P)) (m4 : ‖a4‖ ≤ Cq * B * (C₁ * b * B * P))
    (m5 : ‖a5‖ ≤ Cq * B * P) (m6 : ‖a6‖ ≤ Cq * B * P) (m7 : ‖a7‖ ≤ C₁ * b * B * P) :
    ‖(b : ℂ) * (a1 + a2) + (b ^ 2 : ℂ) * a3 - (b ^ 2 : ℂ) * (a4 + a5) - (b ^ 2 : ℂ) * a6 -
        ((1 + t : ℝ) : ℂ) * a7‖ ≤ 8 * (G ^ 2 * ((1 + b) * (1 + |t|) * B) ^ 3 * P) := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (1 + b) * (1 + |t|) * B := ⟨_, rfl⟩
  rw [← hY]
  have hT : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  have hBY : (1 + b) * B ≤ Y := by
    rw [hY]; calc (1 + b) * B = (1 + b) * 1 * B := by ring
      _ ≤ _ := by gcongr
  have hY1 : 1 ≤ Y := (one_le_mul_of_one_le_of_one_le (by linarith) hB1).trans hBY
  have hbY : b ≤ Y := by nlinarith
  have hBB : B ≤ Y := by nlinarith
  have hbB : b * B ≤ Y := by nlinarith
  have hbT : (1 + |t|) * (b * B) ≤ Y := by
    rw [hY]; have : 0 ≤ (1 + |t|) * B := by positivity
    nlinarith
  obtain ⟨R, hR⟩ : ∃ R, R = G ^ 2 * Y ^ 3 * P := ⟨_, rfl⟩
  rw [← hR]
  have hG2 : G ≤ G ^ 2 := le_self_pow₀ hG1 (by norm_num)
  have hY23 : Y ^ 2 ≤ Y ^ 3 := pow_le_pow_right₀ hY1 (by norm_num)
  have hY13 : Y ≤ Y ^ 3 := le_self_pow₀ hY1 (by norm_num)
  have r1 : b * (Cn * B * (C₁ * b * B * P)) ≤ R := by
    calc _ = Cn * C₁ * ((b * B) * (b * B)) * P := by ring
      _ ≤ G * G * (Y * Y) * P := by gcongr
      _ = G ^ 2 * Y ^ 2 * P := by ring
      _ ≤ _ := by rw [hR]; gcongr
  have r2 : b * (Cn * B * P) ≤ R := by
    calc _ = Cn * (b * B) * P := by ring
      _ ≤ G ^ 2 * Y ^ 3 * P := by gcongr <;> linarith
      _ = R := hR.symm
  have r3 : b ^ 2 * (3 * Cd * (C₁ * b * B * P)) ≤ R := by
    calc _ = 3 * Cd * C₁ * (b ^ 2 * (b * B)) * P := by ring
      _ ≤ G * G * (Y ^ 2 * Y) * P := by gcongr
      _ = R := by rw [hR]; ring
  have r4 : b ^ 2 * (Cq * B * (C₁ * b * B * P)) ≤ R := by
    calc _ = Cq * C₁ * (b * (b * B) * (b * B)) * P := by ring
      _ ≤ G * G * (Y * Y * Y) * P := by gcongr
      _ = R := by rw [hR]; ring
  have r5 : b ^ 2 * (Cq * B * P) ≤ R := by
    calc _ = Cq * (b * (b * B)) * P := by ring
      _ ≤ G ^ 2 * (Y * Y) * P := by gcongr; linarith
      _ = G ^ 2 * Y ^ 2 * P := by ring
      _ ≤ _ := by rw [hR]; gcongr
  have r6 : (1 + |t|) * (C₁ * b * B * P) ≤ R := by
    calc _ = C₁ * ((1 + |t|) * (b * B)) * P := by ring
      _ ≤ G ^ 2 * Y ^ 3 * P := by gcongr <;> linarith
      _ = R := hR.symm
  have hbn : ‖(b : ℂ)‖ = b := by rw [Complex.norm_real, Real.norm_of_nonneg hb]
  have hb2n : ‖(b ^ 2 : ℂ)‖ = b ^ 2 := by rw [norm_pow, hbn]
  have htn : ‖((1 + t : ℝ) : ℂ)‖ ≤ 1 + |t| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (by rw [abs_one])
  have hb20 : 0 ≤ b ^ 2 := by positivity
  have t1 : ‖(b : ℂ) * (a1 + a2)‖ ≤ 2 * R := by
    rw [norm_mul, hbn]
    have := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add m1 m2)) hb
    linarith
  have t2 : ‖(b ^ 2 : ℂ) * a3‖ ≤ R := by
    rw [norm_mul, hb2n]; exact (mul_le_mul_of_nonneg_left m3 hb20).trans r3
  have t3 : ‖(b ^ 2 : ℂ) * (a4 + a5)‖ ≤ 2 * R := by
    rw [norm_mul, hb2n]
    have := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add m4 m5)) hb20
    linarith
  have t4 : ‖(b ^ 2 : ℂ) * a6‖ ≤ R := by
    rw [norm_mul, hb2n]; exact (mul_le_mul_of_nonneg_left m6 hb20).trans r5
  have t5 : ‖((1 + t : ℝ) : ℂ) * a7‖ ≤ R := by
    rw [norm_mul]; exact (mul_le_mul htn m7 (norm_nonneg _) (by positivity)).trans r6
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add_left ((norm_sub_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans
    (add_le_add_left (norm_add_le _ _) _)) _)) _).trans ?_
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  linarith

/-- The extension `Gz` of Lemma 32 [tube:elim] and (73.6) [tube:pair]. The extension is chosen
before `t` and `f`. -/
theorem tube_pair : ∃ (c₀ C : ℝ) (D : ℕ), 0 < c₀ ∧ 0 < C ∧ ∀ (n : ℕ) [NeZero n] (N e : ℕ) (b : ℝ),
    N = 2 ^ e → 8 ≤ N → 16 * N < n → 0 ≤ b → ∀ V : Site n → ℝ,
    b * tubeB V * (N : ℝ) ^ (-(3 / 4) : ℝ) ≤ c₀ → ∀ z : Site n → ℂ, tubeCut N z = z →
      ∃ g : Site n → ℂ, tubeCut N g = z ∧
        (∀ p, N ≤ lattice_shell p → (tubeTri b V).mulVec g p = 0) ∧
        tubeSob (3 / 4) (g - z) ≤ C * b * tubeB V * tubeSob 0 z ∧
        ∀ (t : ℝ) (f : Site n → ℂ),
          ‖star g ⬝ᵥ ((tubeOp b V).mulVec f - (t : ℂ) • f) -
              star z ⬝ᵥ ((tubeLow N b V).mulVec (tubeCut N f) - (t : ℂ) • tubeCut N f)‖ ≤
            (N : ℝ) ^ (-(1 / 8) : ℝ) * (C * ((1 + b) * (1 + |t|) * tubeB V)) ^ D *
              tubeSob (5 / 8) z * tubeSob (3 / 4) f := by
  obtain ⟨c₀, C₁, hc₀, hC₁, hext⟩ := elim_pair_ext
  obtain ⟨Cn, hCn, hn⟩ := tubeNear_le
  obtain ⟨Cq, hCq, hq⟩ := tubeQuad_le
  obtain ⟨Cd, hCd, hd⟩ := elim_diag_le
  obtain ⟨G, hG⟩ : ∃ G, G = 1 + C₁ + Cn + Cq + 3 * Cd := ⟨_, rfl⟩
  have hG1 : 1 ≤ G := by rw [hG]; linarith
  have hGG : G ≤ 8 * G ^ 2 := by nlinarith
  refine ⟨c₀, 8 * G ^ 2, 3, hc₀, by positivity, ?_⟩
  intro n _ N e b hNe hN8 _ hb V hsm z hz
  obtain ⟨g, hg1, hg2, hg3, hg4⟩ := hext n N b hN8 hb V hsm z hz
  have hB1 := (tubeB_continuous n).2 V
  have hzz := elim_sob_nonneg 0 z
  refine ⟨g, hg1, hg2, hg3.trans ?_, fun t f => ?_⟩
  · have : C₁ ≤ 8 * G ^ 2 := le_trans (by rw [hG]; linarith) hGG
    gcongr
  rw [elim_pair_id b t V f hz hg2 hg4]
  set y := tubeCut N f with hy
  obtain ⟨ν, hν⟩ : ∃ ν, ν = (N : ℝ) ^ (-(1 / 8) : ℝ) := ⟨_, rfl⟩
  have hν0 : 0 ≤ ν := by rw [hν]; positivity
  rw [← hν]
  -- the norms
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = tubeSob (5 / 8) z := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = tubeSob (3 / 4) f := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by rw [hZ]; exact elim_sob_nonneg _ _
  have hF0 : 0 ≤ F := by rw [hF]; exact elim_sob_nonneg _ _
  have hgz : ∀ p, lattice_shell p < N → (g - z) p = 0 := fun p hp => by
    have := congrFun hg1 p
    simp only [tubeCut, hp, ite_true] at this
    simp [this]
  have hfy : ∀ p, lattice_shell p < N → (f - y) p = 0 := fun p hp => by
    simp [hy, tubeCut, hp]
  have hNh : (N : ℝ) ^ ((5 / 8 : ℝ) - 3 / 4) = ν := by rw [hν]; norm_num
  have n1 : tubeSob (5 / 8) (g - z) ≤ ν * (C₁ * b * tubeB V * Z) := by
    refine (elim_sob_high (N := N) (by omega) (by norm_num) hgz).trans ?_
    rw [hNh]
    refine mul_le_mul_of_nonneg_left (hg3.trans ?_) hν0
    have : tubeSob 0 z ≤ Z := by rw [hZ]; exact elim_sob_mono (by norm_num) z
    gcongr
  have n2 : tubeSob (5 / 8) (f - y) ≤ ν * F := by
    refine (elim_sob_high (N := N) (by omega) (by norm_num) hfy).trans ?_
    rw [hNh]
    refine mul_le_mul_of_nonneg_left ?_ hν0
    rw [hF]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun p _ => ?_)
    have := elim_freq_nonneg p
    gcongr
    simp only [hy, Pi.sub_apply, tubeCut]; split_ifs <;> simp
  have n3 : tubeSob (5 / 8) f ≤ F := by rw [hF]; exact elim_sob_mono (by norm_num) f
  have n4 : tubeSob (5 / 8) y ≤ F := by
    refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun p _ => ?_)) n3
    have := elim_freq_nonneg p
    gcongr
    simp only [hy, tubeCut]; split_ifs <;> simp
  have s1 := elim_sob_nonneg (5 / 8) (g - z)
  have s2 := elim_sob_nonneg (5 / 8) f
  have s3 := elim_sob_nonneg (5 / 8) (f - y)
  have s4 := elim_sob_nonneg (5 / 8) y
  obtain ⟨P, hP⟩ : ∃ P, P = ν * (Z * F) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have k1 : tubeSob (5 / 8) (g - z) * F ≤ C₁ * b * tubeB V * P := by
    calc _ ≤ ν * (C₁ * b * tubeB V * Z) * F := by gcongr
      _ = _ := by rw [hP]; ring
  have k2 : Z * tubeSob (5 / 8) (f - y) ≤ P := by
    calc _ ≤ Z * (ν * F) := by gcongr
      _ = _ := by rw [hP]; ring
  have m1 : ‖star (g - z) ⬝ᵥ (tubeNear V).mulVec f‖ ≤ Cn * tubeB V * (C₁ * b * tubeB V * P) := by
    refine (hn n V _ _).trans ?_
    calc _ ≤ Cn * tubeB V * tubeSob (5 / 8) (g - z) * F := by gcongr
      _ = Cn * tubeB V * (tubeSob (5 / 8) (g - z) * F) := by ring
      _ ≤ _ := by gcongr
  have m2 : ‖star z ⬝ᵥ (tubeNear V).mulVec (f - y)‖ ≤ Cn * tubeB V * P := by
    refine (hn n V _ _).trans ?_
    rw [← hZ, mul_assoc (Cn * tubeB V)]; gcongr
  have m3 : ‖∑ p, star ((g - z) p) * (tubeDiag 1 p : ℂ) * f p‖ ≤
      3 * Cd * (C₁ * b * tubeB V * P) := by
    have h1 : ∀ p, ‖star ((g - z) p) * (tubeDiag 1 p : ℂ) * f p‖ ≤
        3 * Cd * ((1 + freqSq p) ^ (5 / 8 : ℝ) * (‖(g - z) p‖ * ‖f p‖)) := by
      intro p
      obtain ⟨hd0, hd1⟩ := hd n p
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hd0]
      calc _ ≤ ‖(g - z) p‖ * (3 * Cd * (1 + freqSq p) ^ (5 / 8 : ℝ)) * ‖f p‖ := by gcongr
        _ = _ := by ring
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ => h1 p).trans ?_)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((elim_cs_sob _ _ _).trans (le_trans ?_ k1)) (by positivity)
    gcongr
  have hq1 : ∀ u v : Site n → ℂ, ‖star u ⬝ᵥ (tubeQuad 1 V).mulVec v‖ ≤
      Cq * tubeB V * tubeSob (5 / 8) u * tubeSob (5 / 8) v := fun u v => by
    have := hq n 0 V u v
    rwa [pow_zero, pow_zero, Real.one_rpow, mul_one] at this
  have m4 : ‖star (g - z) ⬝ᵥ (tubeQuad 1 V).mulVec f‖ ≤ Cq * tubeB V * (C₁ * b * tubeB V * P) := by
    refine (hq1 _ _).trans ?_
    calc _ ≤ Cq * tubeB V * tubeSob (5 / 8) (g - z) * F := by gcongr
      _ = Cq * tubeB V * (tubeSob (5 / 8) (g - z) * F) := by ring
      _ ≤ _ := by gcongr
  have m5 : ‖star z ⬝ᵥ (tubeQuad 1 V).mulVec (f - y)‖ ≤ Cq * tubeB V * P := by
    refine (hq1 _ _).trans ?_
    rw [← hZ, mul_assoc (Cq * tubeB V)]; gcongr
  have m6 : ‖star z ⬝ᵥ (tubeQuad N V).mulVec y‖ ≤ Cq * tubeB V * P := by
    have h1 := hq n e V z y
    have h2 : ((2 : ℝ) ^ e) = N := by rw [hNe]; push_cast; ring
    rw [← hNe, h2, ← hν, ← hZ] at h1
    refine h1.trans ?_
    calc _ ≤ Cq * ν * tubeB V * Z * F := by gcongr
      _ = _ := by rw [hP]; ring
  have m7 : ‖star (g - z) ⬝ᵥ f‖ ≤ C₁ * b * tubeB V * P := by
    refine (elim_dot_le _ _).trans (le_trans ?_ k1)
    exact mul_le_mul (elim_sob_mono (by norm_num) _)
      ((elim_sob_mono (by norm_num) _).trans n3) (elim_sob_nonneg _ _) s1
  have hfin : 8 * (G ^ 2 * ((1 + b) * (1 + |t|) * tubeB V) ^ 3 * (ν * (Z * F))) ≤
      ν * (8 * G ^ 2 * ((1 + b) * (1 + |t|) * tubeB V)) ^ 3 * Z * F := by
    obtain ⟨Y, hY⟩ : ∃ Y, Y = (1 + b) * (1 + |t|) * tubeB V := ⟨_, rfl⟩
    have hY0 : 0 ≤ Y := by rw [hY]; positivity
    rw [← hY]
    have h1 : 8 * G ^ 2 ≤ (8 * G ^ 2) ^ 3 := le_self_pow₀ (by nlinarith) (by norm_num)
    calc _ = 8 * G ^ 2 * Y ^ 3 * (ν * (Z * F)) := by ring
      _ ≤ (8 * G ^ 2) ^ 3 * Y ^ 3 * (ν * (Z * F)) := by gcongr
      _ = _ := by ring
  rw [← hZ, ← hF]
  rw [← hP] at hfin
  exact (elim_sum_le hb hB1 hG1 hC₁.le (by rw [hG]; linarith)
    (by rw [hG]; linarith) (by rw [hG]; linarith) (by rw [hG]; linarith) hP0
    m1 m2 m3 m4 m5 m6 m7).trans hfin

end AndersonEdge
