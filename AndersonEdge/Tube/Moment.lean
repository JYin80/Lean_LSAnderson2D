module

public import AndersonEdge.Annular.GaussTrace
public import AndersonEdge.Tube.Bands

/-!
# The random matrix on the low modes

(73.9) [tube:matrix] at `a₀ = k`: the norm of `W^{-1/2} V_N W^{-1/2}` is at most
`C k^{-1/2} log k` off an event of probability `1/k`.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace AndersonEdge

/-! ### The characters of the square -/

/-- The character is additive in the frequency, §73.1 [tube:fourier]. -/
private theorem moment_phase_add {n : ℕ} [NeZero n] (k l x : Site n) :
    Anderson2D.Fourier.phase n (k + l) x =
      Anderson2D.Fourier.phase n k x * Anderson2D.Fourier.phase n l x := by
  simp only [Anderson2D.Fourier.phase, Prod.fst_add, Prod.snd_add, add_mul,
    AddChar.map_add_eq_mul]
  ring

/-- Conjugation of a character reflects the frequency, §73.1 [tube:fourier]. -/
private theorem moment_phase_star {n : ℕ} [NeZero n] (k x : Site n) :
    star (Anderson2D.Fourier.phase n k x) = Anderson2D.Fourier.phase n (-k) x := by
  simp only [← starRingEnd_apply, Anderson2D.Fourier.phase, map_mul, Prod.fst_neg, Prod.snd_neg,
    neg_mul, AddChar.map_neg_eq_conj]

/-- Orthogonality for two consecutive differences of frequencies, §73.1 [tube:fourier]. -/
private theorem moment_phase_pair_sum {n : ℕ} [NeZero n] (p q r : Site n) :
    ∑ x, star (Anderson2D.Fourier.phase n (p - q) x) *
        star (Anderson2D.Fourier.phase n (q - r) x) =
      if p = r then (n : ℂ) ^ 2 else 0 := by
  have h : ∀ x : Site n, star (Anderson2D.Fourier.phase n (p - q) x) *
      star (Anderson2D.Fourier.phase n (q - r) x) =
      star (Anderson2D.Fourier.phase n (p - r) x) := by
    intro x
    rw [← star_mul', ← moment_phase_add, sub_add_sub_cancel]
  simp only [h]
  rw [← star_sum, Anderson2D.Fourier.phase_sum]
  simp only [sub_eq_zero]
  split_ifs
  · rw [star_pow, star_natCast]
  · exact star_zero _

/-! ### The matrix `X` as a Gaussian matrix -/

/-- `X = Σ_x V_x M_x` with fixed self-adjoint coefficients, and `Σ_x M_x² = W⁻¹ Tr W⁻¹` on the low
modes, proof of (73.9) [tube:matrix]. -/
theorem tubeX_gauss (n : ℕ) [NeZero n] (N : ℕ) {k μ : ℝ} (hk : 0 < k) :
    ∃ Q : Site n → Matrix (Site n) (Site n) ℂ, (∀ x, (Q x).IsHermitian) ∧
      (∀ V, tubeX N k μ V = Annular.gaussMat Q V) ∧
      ∑ x, Q x * Q x = Matrix.diagonal fun p => if lattice_shell p < N then
        (((tubeWt k μ p)⁻¹ * ∑ q : Site n, if lattice_shell q < N then (tubeWt k μ q)⁻¹ else 0 :
          ℝ) : ℂ) else 0 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hW : ∀ p : Site n, 0 < tubeWt k μ p := fun p => by
    unfold tubeWt; linarith [abs_nonneg (gridSymbol p - μ)]
  set w : Site n → Site n → ℂ := fun p q =>
    (((Real.sqrt (tubeWt k μ p) * Real.sqrt (tubeWt k μ q))⁻¹ : ℝ) : ℂ) with hw
  set Q : Site n → Matrix (Site n) (Site n) ℂ := fun x => Matrix.of fun p q =>
    if lattice_shell p < N ∧ lattice_shell q < N then
      -(n : ℂ)⁻¹ * star (Anderson2D.Fourier.phase n (p - q) x) * w p q else 0 with hQ
  have hwsymm : ∀ p q, w p q = w q p := fun p q => by
    simp only [hw, mul_comm (Real.sqrt (tubeWt k μ p))]
  have hwsq : ∀ p q, w p q * w q p = (((tubeWt k μ p)⁻¹ * (tubeWt k μ q)⁻¹ : ℝ) : ℂ) := by
    intro p q
    rw [hwsymm q p]
    simp only [hw]
    rw [← Complex.ofReal_mul]
    refine congrArg Complex.ofReal ?_
    rw [← mul_inv, mul_mul_mul_comm, Real.mul_self_sqrt (hW p).le,
      Real.mul_self_sqrt (hW q).le, mul_inv]
  refine ⟨Q, fun x => ?_, fun V => ?_, ?_⟩
  · refine Matrix.IsHermitian.ext fun p q => ?_
    simp only [hQ, Matrix.of_apply]
    by_cases h : lattice_shell q < N ∧ lattice_shell p < N
    · rw [ite_eq_left h, ite_eq_left h.symm]
      have hws : star (w q p) = w p q := by
        rw [hwsymm q p]
        simp only [hw, Complex.star_def, Complex.conj_ofReal]
      rw [star_mul', star_mul', star_neg, star_inv₀, star_natCast, star_star, hws,
        moment_phase_star, neg_sub]
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm, star_zero]
  · ext p q
    simp only [tubeX, Annular.gaussMat, hQ, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    split_ifs with h
    · rw [tubeXi, gridHat, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hw]
      push_cast
      field_simp
    · simp
  · ext p r
    rw [Matrix.sum_apply, Matrix.diagonal_apply]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    have hq : ∀ q : Site n, ∑ x, Q x p q * Q x q r =
        if p = r then
          (if lattice_shell p < N ∧ lattice_shell q < N then
            (((tubeWt k μ p)⁻¹ * (tubeWt k μ q)⁻¹ : ℝ) : ℂ) else 0)
        else 0 := by
      intro q
      simp only [hQ, Matrix.of_apply]
      by_cases h1 : lattice_shell p < N ∧ lattice_shell q < N
      · by_cases h2 : lattice_shell q < N ∧ lattice_shell r < N
        · simp only [ite_eq_left h1, ite_eq_left h2]
          have hterm : ∀ x : Site n,
              -(n : ℂ)⁻¹ * star (Anderson2D.Fourier.phase n (p - q) x) * w p q *
                (-(n : ℂ)⁻¹ * star (Anderson2D.Fourier.phase n (q - r) x) * w q r) =
              ((n : ℂ)⁻¹ ^ 2 * (w p q * w q r)) *
                (star (Anderson2D.Fourier.phase n (p - q) x) *
                  star (Anderson2D.Fourier.phase n (q - r) x)) := fun x => by ring
          rw [Finset.sum_congr rfl fun x _ => hterm x, ← Finset.mul_sum, moment_phase_pair_sum]
          split_ifs with hpr
          · subst hpr
            rw [hwsq]
            field_simp
          · rw [mul_zero]
        · simp only [ite_eq_right h2, mul_zero, Finset.sum_const_zero]
          split_ifs with hpr
          · subst hpr
            exact absurd h1.symm h2
          · rfl
      · simp only [ite_eq_right h1, zero_mul, Finset.sum_const_zero, ite_self]
    simp only [hq]
    split_ifs with hpr hp
    · rw [Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hqN : lattice_shell q < N
      · rw [ite_eq_left (And.intro hp hqN), ite_eq_left hqN]
      · rw [ite_eq_right fun h => hqN h.2, ite_eq_right hqN, mul_zero, Complex.ofReal_zero]
    · exact Finset.sum_eq_zero fun q _ => ite_eq_right fun h => hp h.1
    · exact Finset.sum_const_zero

/-! ### The norm of `X` -/

/-- The norm `H^0` is the Euclidean norm, §73.1 [tube:fourier]. -/
private theorem moment_sob_zero {n : ℕ} [NeZero n] (f : Site n → ℂ) :
    tubeSob 0 f ^ 2 = ∑ p, ‖f p‖ ^ 2 := by
  rw [tubeSob, Real.sq_sqrt (by positivity)]
  simp

/-- The norm `H^t` is nonnegative, §73.1 [tube:fourier]. -/
private theorem moment_sob_nonneg {n : ℕ} [NeZero n] (t : ℝ) (f : Site n → ℂ) :
    0 ≤ tubeSob t f :=
  Real.sqrt_nonneg _

/-- The norm of a vector on the full index set is its norm `H^0`, §73.4 [tube:annulus]. -/
private theorem moment_vec_norm {n : ℕ} [NeZero n] (f : Site n → ℂ) :
    ‖(WithLp.toLp 2 f : EuclideanSpace ℂ (Site n))‖ = tubeSob 0 f := by
  rw [EuclideanSpace.norm_eq, tubeSob]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun p _ => ?_)
  rw [Real.rpow_zero, one_mul]

/-- The operator on the full index set whose norm is `tubeNorm`, §73.4 [tube:annulus]. -/
private theorem moment_apply_norm {n : ℕ} [NeZero n] (X : Matrix (Site n) (Site n) ℂ)
    (g : Site n → ℂ) :
    let v : EuclideanSpace ℂ (Finset.univ : Finset (Site n)) := WithLp.toLp 2 fun q => g q
    ‖v‖ = tubeSob 0 g ∧
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (X.submatrix
        (fun x : (Finset.univ : Finset (Site n)) => (x : Site n))
        fun y : (Finset.univ : Finset (Site n)) => (y : Site n))) v‖ = tubeSob 0 (X.mulVec g) := by
  intro v
  have h1 : ∀ p : (Finset.univ : Finset (Site n)), (Matrix.toEuclideanLin (X.submatrix
      (fun x : (Finset.univ : Finset (Site n)) => (x : Site n))
      fun y : (Finset.univ : Finset (Site n)) => (y : Site n)) v) p = X.mulVec g p := by
    intro p
    rw [Matrix.toLpLin_apply]
    simp only [v, mulVec, dotProduct, submatrix_apply]
    exact Finset.sum_coe_sort Finset.univ fun q => X p q * g q
  constructor
  · rw [EuclideanSpace.norm_eq, tubeSob]
    refine congrArg Real.sqrt ?_
    simp only [Real.rpow_zero, one_mul, v]
    exact Finset.sum_coe_sort Finset.univ fun q => ‖g q‖ ^ 2
  · rw [LinearMap.coe_toContinuousLinearMap', EuclideanSpace.norm_eq, tubeSob]
    refine congrArg Real.sqrt ?_
    simp only [Real.rpow_zero, one_mul, h1]
    exact Finset.sum_coe_sort Finset.univ fun q => ‖X.mulVec g q‖ ^ 2

/-- The norm bounds the bilinear form, §73.4 [tube:annulus]. -/
private theorem moment_form_le_norm {n : ℕ} [NeZero n] (X : Matrix (Site n) (Site n) ℂ)
    (f g : Site n → ℂ) :
    ‖star f ⬝ᵥ X.mulVec g‖ ≤ tubeNorm X * tubeSob 0 f * tubeSob 0 g := by
  have h1 : ‖star f ⬝ᵥ X.mulVec g‖ ≤ tubeSob 0 f * tubeSob 0 (X.mulVec g) := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 f : EuclideanSpace ℂ (Site n))
      (WithLp.toLp 2 (X.mulVec g))
    rwa [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, moment_vec_norm, moment_vec_norm] at h
  have h2 : tubeSob 0 (X.mulVec g) ≤ tubeNorm X * tubeSob 0 g := by
    obtain ⟨hv, hXv⟩ := moment_apply_norm X g
    rw [← hXv, ← hv]
    exact ContinuousLinearMap.le_opNorm _ _
  calc _ ≤ tubeSob 0 f * (tubeNorm X * tubeSob 0 g) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (moment_sob_nonneg _ _))
    _ = _ := by ring

/-- A bound of the bilinear form is a bound of the norm, §73.4 [tube:annulus]. -/
private theorem moment_norm_le_form {n : ℕ} [NeZero n] {X : Matrix (Site n) (Site n) ℂ} {T : ℝ}
    (hT : 0 ≤ T)
    (h : ∀ f g : Site n → ℂ, ‖star f ⬝ᵥ X.mulVec g‖ ≤ T * tubeSob 0 f * tubeSob 0 g) :
    tubeNorm X ≤ T := by
  refine ContinuousLinearMap.opNorm_le_bound _ hT fun v => ?_
  obtain ⟨g, rfl⟩ : ∃ g : Site n → ℂ,
      v = (WithLp.toLp 2 fun q : (Finset.univ : Finset (Site n)) => g q) :=
    ⟨fun q => v ⟨q, Finset.mem_univ q⟩, rfl⟩
  obtain ⟨hv, hXv⟩ := moment_apply_norm X g
  rw [hXv, hv]
  have h1 := h (X.mulVec g) g
  have h2 : ‖star (X.mulVec g) ⬝ᵥ X.mulVec g‖ = tubeSob 0 (X.mulVec g) ^ 2 := by
    rw [moment_sob_zero]
    have : star (X.mulVec g) ⬝ᵥ X.mulVec g = ((∑ p, ‖X.mulVec g p‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h2] at h1
  rcases (moment_sob_nonneg 0 (X.mulVec g)).eq_or_lt with h3 | h3
  · rw [← h3]
    exact mul_nonneg hT (moment_sob_nonneg _ _)
  · nlinarith

/-- The norm of `X` is a continuous function of the array, and it bounds the form of `X`, §73.4
[tube:annulus]. -/
theorem tubeNorm_facts (n : ℕ) [NeZero n] (N : ℕ) (k μ : ℝ) :
    Continuous (fun V : Site n → ℝ => tubeNorm (tubeX N k μ V)) ∧
      ∀ (V : Site n → ℝ) (f g : Site n → ℂ), ‖star f ⬝ᵥ (tubeX N k μ V).mulVec g‖ ≤
        tubeNorm (tubeX N k μ V) * tubeSob 0 f * tubeSob 0 g := by
  refine ⟨?_, fun V f g => moment_form_le_norm _ f g⟩
  have hX : Continuous fun V : Site n → ℝ => tubeX N k μ V := by
    refine continuous_matrix fun p q => ?_
    simp only [tubeX, Matrix.of_apply]
    split_ifs
    · unfold tubeXi gridHat
      fun_prop
    · exact continuous_const
  have hL := LinearMap.continuous_of_finiteDimensional
    ((LinearMap.toContinuousLinearMap (𝕜 := ℂ)
        (E := EuclideanSpace ℂ (Finset.univ : Finset (Site n)))
        (F' := EuclideanSpace ℂ (Finset.univ : Finset (Site n)))).toLinearMap ∘ₗ
      (Matrix.toEuclideanLin (𝕜 := ℂ) (m := (Finset.univ : Finset (Site n)))
        (n := (Finset.univ : Finset (Site n)))).toLinearMap)
  exact continuous_norm.comp (hL.comp (hX.matrix_submatrix _ _))

/-! ### The trace moments -/

/-- The law of the array is the standard Gaussian law on the square, proof of (73.9)
[tube:matrix]. -/
private theorem moment_noiseLaw_eq (n : ℕ) [NeZero n] :
    noiseLaw n = Anderson2D.Grid.stdGauss (Site n) := by
  unfold noiseLaw Anderson2D.Grid.stdGauss
  rfl

/-- The numerical end of Markov's inequality at the moment `2q`, `q = ⌈log k⌉`, proof of (73.9)
[tube:matrix]. -/
private theorem moment_num {c S k s : ℝ} {q : ℕ} (hc : 1 ≤ c) (hk : 3 ≤ k) (hkc : c ≤ k)
    (hS0 : 0 ≤ S) (hS : S ≤ c * Real.log k) (hq1 : Real.log k ≤ q)
    (hq2 : (q : ℝ) ≤ 2 * Real.log k)
    (hs : s = 2 * c * Real.exp 2 * (Real.log k / Real.sqrt k)) :
    (2 * q) ^ q * (S ^ (q + 1) * (k / k ^ q)) ≤ k⁻¹ * s ^ (2 * q) := by
  have hk0 : 0 < k := by linarith
  have hL : 1 ≤ Real.log k := by
    rw [Real.le_log_iff_exp_le hk0]; linarith [Real.exp_one_lt_d9]
  set L := Real.log k with hLdef
  have h1 : s ^ (2 * q) = (4 * c ^ 2 * L ^ 2 * Real.exp 4 / k) ^ q := by
    rw [pow_mul, hs]
    refine congrArg (· ^ q) ?_
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hk0.le, mul_pow, ← Real.exp_natCast_mul]
    norm_num
    ring
  have h2 : Real.exp 4 ^ q ≥ k ^ 4 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_log hk0, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast; linarith
  have h3 : c * L ≤ k ^ 2 := by
    have : L ≤ k := (Real.log_le_sub_one_of_pos hk0).trans (by linarith)
    nlinarith
  rw [h1]
  calc (2 * q) ^ q * (S ^ (q + 1) * (k / k ^ q)) ≤
        (4 * L) ^ q * ((c * L) ^ (q + 1) * (k / k ^ q)) := by
        have g1 : (2 * (q : ℝ)) ^ q ≤ (4 * L) ^ q :=
          pow_le_pow_left₀ (by positivity) (by linarith) q
        gcongr
    _ = (4 * c * L ^ 2) ^ q * (c * L) * k / k ^ q := by
        rw [pow_succ, mul_pow, mul_pow, mul_pow, mul_pow]; ring
    _ ≤ (4 * c ^ 2 * L ^ 2) ^ q * (c * L) * k / k ^ q := by
        gcongr; nlinarith
    _ ≤ (4 * c ^ 2 * L ^ 2) ^ q * k ^ 2 * k / k ^ q := by gcongr
    _ = k⁻¹ * ((4 * c ^ 2 * L ^ 2) ^ q * k ^ 4 / k ^ q) := by field_simp
    _ ≤ k⁻¹ * ((4 * c ^ 2 * L ^ 2) ^ q * Real.exp 4 ^ q / k ^ q) := by gcongr
    _ = _ := by rw [div_pow, mul_pow (4 * c ^ 2 * L ^ 2)]

/-- (73.9) [tube:matrix] at `a₀ = k`, with the probability `1/k` of the exceptional event. -/
theorem tube_matrix (A : ℕ) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) : ∃ C k₀ : ℝ, 0 < C ∧ 1 ≤ k₀ ∧
    ∀ (n : ℕ) [NeZero n] (k μ : ℝ), k₀ ≤ k → tubeSize A k ^ 8 ≤ n ^ 3 → c₁ * k ^ 2 ≤ μ →
      μ ≤ C₁ * k ^ 2 → noiseLaw n {V | C * (Real.log k / Real.sqrt k) <
        tubeNorm (tubeX (tubeSize A k) k μ V)} ≤ ENNReal.ofReal k⁻¹ := by
  obtain ⟨c, hc, ht⟩ := tube_weight_trace A C₁
  refine ⟨2 * (c + 1) * Real.exp 2, max 3 (c + 1), by positivity,
    (by norm_num : (1 : ℝ) ≤ 3).trans (le_max_left _ _), ?_⟩
  intro n _ k μ hk hN hμ1 hμ2
  have hk3 : 3 ≤ k := (le_max_left _ _).trans hk
  have hk0 : 0 < k := by linarith
  have hμ0 : 0 ≤ μ := (by positivity : 0 ≤ c₁ * k ^ 2).trans hμ1
  set N := tubeSize A k with hNdef
  have hN4 : N ^ 4 ≤ n ^ 2 := by
    by_contra hcon
    have h1 : n ^ 4 < N ^ 8 := by
      calc n ^ 4 = (n ^ 2) ^ 2 := by ring
        _ < (N ^ 4) ^ 2 := Nat.pow_lt_pow_left (not_le.1 hcon) (by norm_num)
        _ = _ := by ring
    have h2 : n ^ 3 ≤ n ^ 4 :=
      Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne n)) (by norm_num)
    omega
  have hS := ht n k μ hN4 (by linarith) (by rwa [abs_of_nonneg hμ0])
  set S := ∑ p : Site n, if lattice_shell p < N then (tubeWt k μ p)⁻¹ else 0 with hSdef
  have hW : ∀ p : Site n, k ≤ tubeWt k μ p := fun p => by
    unfold tubeWt; linarith [abs_nonneg (gridSymbol p - μ)]
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun p _ => by
    split_ifs
    · exact inv_nonneg.2 (hk0.le.trans (hW p))
    · rfl
  have hL : 1 ≤ Real.log k := by
    rw [Real.le_log_iff_exp_le hk0]; linarith [Real.exp_one_lt_d9]
  obtain ⟨Q, hQ1, hQ2, hQ3⟩ := tubeX_gauss n N hk0 (μ := μ)
  set q := ⌈Real.log k⌉₊ with hq
  have hq1 : Real.log k ≤ q := Nat.le_ceil _
  have hq2 : (q : ℝ) ≤ 2 * Real.log k := by
    have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.log k)).le; linarith
  have hq0 : 1 ≤ q := Nat.one_le_ceil_iff.2 (by linarith)
  have hmom := Annular.gaussMat_trace_le hQ1 hq0
  obtain ⟨hint, -⟩ := Annular.gaussMat_parts Q hq0
  have htr : (((∑ x, Q x * Q x) ^ q).trace).re ≤ S ^ (q + 1) * (k / k ^ q) := by
    rw [hQ3, Matrix.diagonal_pow, Matrix.trace_diagonal, Complex.re_sum]
    have h1 : ∀ p : Site n, (((fun p : Site n => if lattice_shell p < N then
        (((tubeWt k μ p)⁻¹ * S : ℝ) : ℂ) else 0) ^ q) p).re ≤
        (if lattice_shell p < N then (tubeWt k μ p)⁻¹ else 0) * (S ^ q * (k / k ^ q)) := by
      intro p
      rw [Pi.pow_apply]
      split_ifs with hp
      · rw [← Complex.ofReal_pow, Complex.ofReal_re, mul_pow]
        have h2 : (tubeWt k μ p)⁻¹ ^ q ≤ (tubeWt k μ p)⁻¹ * (k / k ^ q) := by
          obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
          have h3 : k / k ^ q = k⁻¹ ^ r := by rw [hr, pow_succ, inv_pow]; field_simp
          rw [h3, hr, pow_succ, mul_comm]
          have h4 : 0 < tubeWt k μ p := hk0.trans_le (hW p)
          gcongr; exact hW p
        calc _ ≤ (tubeWt k μ p)⁻¹ * (k / k ^ q) * S ^ q := by gcongr
          _ = _ := by ring
      · rw [zero_pow (by omega)]; simp
    refine (Finset.sum_le_sum fun p _ => h1 p).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, ← hSdef, pow_succ]; ring
  set s := 2 * (c + 1) * Real.exp 2 * (Real.log k / Real.sqrt k) with hs
  have hs0 : 0 < s := by have := Real.sqrt_pos.2 hk0; positivity
  -- the norm against the trace
  have hherm : ∀ V, (Annular.gaussMat Q V).IsHermitian := by
    intro V
    rw [Matrix.IsHermitian, Annular.gaussMat, conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_smul, (hQ1 i).eq, Complex.star_def, Complex.conj_ofReal]
  have htr0 : ∀ V, 0 ≤ ((Annular.gaussMat Q V ^ (2 * q)).trace).re := by
    intro V
    have h1 := Annular.form_pow_le_trace (hherm V) hq0 (Pi.single 0 1) (Pi.single 0 1)
    have h2 : ∑ i : Site n, ‖(Pi.single 0 1 : Site n → ℂ) i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single 0] <;> simp +contextual
    rw [h2, one_pow, one_mul, mul_one] at h1
    exact (by positivity : (0 : ℝ) ≤ _).trans h1
  have hsub : {V : Site n → ℝ | s < tubeNorm (tubeX N k μ V)} ⊆
      {V | ENNReal.ofReal (s ^ (2 * q)) ≤
        ENNReal.ofReal ((Annular.gaussMat Q V ^ (2 * q)).trace).re} := by
    intro V hV
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra hcon
    push Not at hcon
    refine absurd (moment_norm_le_form hs0.le fun f g => ?_) (not_le.2 hV)
    have h1 := Annular.form_pow_le_trace (hherm V) hq0 f g
    rw [← hQ2 V] at h1 hcon
    refine le_of_pow_le_pow_left₀ (n := 2 * q) (by omega)
      (mul_nonneg (mul_nonneg hs0.le (moment_sob_nonneg _ _)) (moment_sob_nonneg _ _))
      (h1.trans ?_)
    rw [mul_pow, mul_pow, pow_mul (tubeSob 0 f), pow_mul (tubeSob 0 g), moment_sob_zero,
      moment_sob_zero, mul_assoc]
    gcongr
  refine (measure_mono hsub).trans ?_
  have hsp : ENNReal.ofReal (s ^ (2 * q)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  rw [moment_noiseLaw_eq]
  have hmark := meas_ge_le_lintegral_div (μ := Anderson2D.Grid.stdGauss (Site n))
    (f := fun V => ENNReal.ofReal ((Annular.gaussMat Q V ^ (2 * q)).trace).re)
    hint.1.aemeasurable.ennreal_ofReal hsp ENNReal.ofReal_ne_top
  refine hmark.trans ?_
  rw [ENNReal.div_le_iff hsp ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul (by positivity),
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall htr0)]
  refine ENNReal.ofReal_le_ofReal (hmom.trans ?_)
  have h6 : (0 : ℝ) ≤ 2 * q - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq0
    linarith
  calc _ ≤ (2 * q - 1 : ℝ) ^ q * (S ^ (q + 1) * (k / k ^ q)) := by gcongr
    _ ≤ (2 * q : ℝ) ^ q * (S ^ (q + 1) * (k / k ^ q)) := by gcongr; linarith
    _ ≤ _ := moment_num (c := c + 1) (by linarith) hk3 ((le_max_right _ _).trans hk) hS0
        (hS.trans (by nlinarith)) hq1 hq2 hs

end AndersonEdge
