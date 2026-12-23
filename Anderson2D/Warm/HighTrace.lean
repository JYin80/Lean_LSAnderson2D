module

public import Anderson2D.Warm.Diagonal

/-!
# Drift and noise of the diagonal and trace barriers

The ordinary and Itô drifts of `m_j(v) = (Z^{2j})_vv`, the drift and the noise of the trace
`U = Tr Z^{2p}`, for a Hermitian matrix on the paired coordinates (§8.4.2).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace Anderson2D.Warm

/-! ### Spectral calculus of a Hermitian matrix -/

section Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Zⁿ = UΛⁿU*` for a Hermitian `Z = UΛU*`. -/
private theorem ht_pow_eq {Z : Matrix ι ι ℂ} (hZ : Z.IsHermitian) (n : ℕ) :
    Z ^ n = (hZ.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => ((hZ.eigenvalues i ^ n : ℝ) : ℂ)) *
      star (hZ.eigenvectorUnitary : Matrix ι ι ℂ) := by
  have h := hZ.spectral_theorem
  calc Z ^ n = (Unitary.conjStarAlgAut ℂ _ hZ.eigenvectorUnitary
        (diagonal (RCLike.ofReal ∘ hZ.eigenvalues))) ^ n := congrArg (· ^ n) h
    _ = _ := by
        have hd : (diagonal (RCLike.ofReal ∘ hZ.eigenvalues) : Matrix ι ι ℂ) ^ n =
            diagonal (fun i => ((hZ.eigenvalues i ^ n : ℝ) : ℂ)) := by
          rw [diagonal_pow]
          congr 1
          funext i
          simp
        rw [← map_pow, hd, Unitary.conjStarAlgAut_apply]

/-- The columns of a unitary matrix have norm one. -/
private theorem ht_col_one {Z : Matrix ι ι ℂ} (hZ : Z.IsHermitian) (i : ι) :
    ∑ v, ‖(hZ.eigenvectorUnitary : Matrix ι ι ℂ) v i‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Unitary.coe_star_mul_self hZ.eigenvectorUnitary) i) i
  rw [Matrix.mul_apply, one_apply_eq] at h
  have h2 : ∑ v, ((‖(hZ.eigenvectorUnitary : Matrix ι ι ℂ) v i‖ ^ 2 : ℝ) : ℂ) = 1 := by
    refine (Finset.sum_congr rfl fun v _ => ?_).trans h
    rw [star_apply, Complex.star_def, mul_comm, Complex.mul_conj']
    push_cast
    rfl
  exact_mod_cast h2

/-- `Re (Zⁿ)_vv = ∑_i λ_iⁿ|U_vi|²`. -/
private theorem ht_re {Z : Matrix ι ι ℂ} (hZ : Z.IsHermitian) (n : ℕ) (v : ι) :
    ((Z ^ n) v v).re = ∑ i, hZ.eigenvalues i ^ n *
      ‖(hZ.eigenvectorUnitary : Matrix ι ι ℂ) v i‖ ^ 2 := by
  rw [ht_pow_eq hZ n, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_diagonal, star_apply, mul_right_comm, Complex.star_def, Complex.mul_conj']
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- `Re Tr Zⁿ = ∑_i λ_iⁿ`. -/
private theorem ht_trace {Z : Matrix ι ι ℂ} (hZ : Z.IsHermitian) (n : ℕ) :
    (Z ^ n).trace.re = ∑ i, hZ.eigenvalues i ^ n := by
  rw [trace, Complex.re_sum]
  simp only [diag_apply, ht_re hZ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, ht_col_one hZ, mul_one]

/-- `Re (Z^{2k})_vv = ∑_u |(Z^k)_uv|²` for a Hermitian `Z`. -/
private theorem ht_sq {Z : Matrix ι ι ℂ} (hZ : Z.IsHermitian) (k : ℕ) (v : ι) :
    ((Z ^ (2 * k)) v v).re = ∑ u, ‖(Z ^ k) u v‖ ^ 2 := by
  rw [two_mul, pow_add, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← (hZ.pow k).apply v u, Complex.star_def, Complex.conj_mul']
  norm_cast

/-- Under `Re Tr Z^{2p} ≤ R^{2p}` with `p ≥ 1` and `R ≥ 0`, every eigenvalue has `|λ| ≤ R`. -/
private theorem ht_eig_le {Z : Matrix ι ι ℂ} (hZ : Z.IsHermitian) {R : ℝ} (hR : 0 ≤ R) {p : ℕ}
    (hp : 1 ≤ p) (hU : (Z ^ (2 * p)).trace.re ≤ R ^ (2 * p)) (i : ι) :
    |hZ.eigenvalues i| ≤ R := by
  rw [ht_trace hZ] at hU
  have h1 : hZ.eigenvalues i ^ (2 * p) ≤ R ^ (2 * p) := by
    refine le_trans ?_ hU
    exact Finset.single_le_sum (f := fun i => hZ.eigenvalues i ^ (2 * p))
      (fun j _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _) (Finset.mem_univ i)
  rw [pow_mul, pow_mul] at h1
  have h2 := (pow_le_pow_iff_left₀ (sq_nonneg _) (sq_nonneg _) (by omega)).mp h1
  have h3 := sq_le_sq.mp h2
  rwa [abs_of_nonneg hR] at h3

/-- `Zu_i = λ_iu_i` for the `i`-th column `u_i` of `U`. -/
private theorem ht_eigvec {Z : Matrix ι ι ℂ} (hZ : Z.IsHermitian) (i : ι) :
    (Z *ᵥ fun s => (hZ.eigenvectorUnitary : Matrix ι ι ℂ) s i) =
      fun s => (hZ.eigenvalues i : ℂ) * (hZ.eigenvectorUnitary : Matrix ι ι ℂ) s i := by
  have h := hZ.mulVec_eigenvectorBasis i
  funext s
  have := congrFun h s
  simpa [Matrix.IsHermitian.eigenvectorUnitary_apply, RCLike.real_smul_eq_coe_mul] using this

/-- `Tr(ZⁿM) = ∑_i λ_iⁿ u_i*Mu_i` with `u_i` the columns of `U`. -/
private theorem ht_trace_mul {Z : Matrix ι ι ℂ} (hZ : Z.IsHermitian) (n : ℕ) (M : Matrix ι ι ℂ) :
    (Z ^ n * M).trace = ∑ i, ((hZ.eigenvalues i ^ n : ℝ) : ℂ) *
      (star (fun s => (hZ.eigenvectorUnitary : Matrix ι ι ℂ) s i) ⬝ᵥ
        (M *ᵥ fun s => (hZ.eigenvectorUnitary : Matrix ι ι ℂ) s i)) := by
  have e : (hZ.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => ((hZ.eigenvalues i ^ n : ℝ) : ℂ)) *
      star (hZ.eigenvectorUnitary : Matrix ι ι ℂ) * M = (hZ.eigenvectorUnitary : Matrix ι ι ℂ) *
      (diagonal (fun i => ((hZ.eigenvalues i ^ n : ℝ) : ℂ)) *
      (star (hZ.eigenvectorUnitary : Matrix ι ι ℂ) * M)) := by
    simp only [Matrix.mul_assoc]
  rw [ht_pow_eq hZ n, e, trace_mul_comm, Matrix.mul_assoc]
  simp only [trace, diag_apply, diagonal_mul]
  simp only [Matrix.mul_apply, dotProduct, mulVec,
    Pi.star_apply, star_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  ring

/-- `y*(∑_jB_jZⁿB_j)x = ∑_j∑_i λ_iⁿ conj(a_i(B_jy)) a_i(B_jx)` with `a = U*`. -/
private theorem ht_bilin {κ : Type*} [Fintype κ]
    {Z : Matrix ι ι ℂ} (hZ : Z.IsHermitian) (B : κ → Matrix ι ι ℂ)
    (hB : ∀ j, (B j).IsHermitian) (n : ℕ) (x y : ι → ℂ) :
    star y ⬝ᵥ ((∑ j, B j * Z ^ n * B j) *ᵥ x) = ∑ j, ∑ i,
      star ((star (hZ.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ (B j *ᵥ y)) i) *
        ((hZ.eigenvalues i ^ n : ℝ) : ℂ) *
        (star (hZ.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ (B j *ᵥ x)) i := by
  rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hBy : star y ᵥ* B j = star (B j *ᵥ y) := by
    rw [star_mulVec, (hB j).eq]
  have hUU : (star (hZ.eigenvectorUnitary : Matrix ι ι ℂ))ᴴ =
      (hZ.eigenvectorUnitary : Matrix ι ι ℂ) := by
    rw [star_eq_conjTranspose, conjTranspose_conjTranspose]
  have hUy : star (B j *ᵥ y) ᵥ* (hZ.eigenvectorUnitary : Matrix ι ι ℂ) =
      star (star (hZ.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ (B j *ᵥ y)) := by
    rw [star_mulVec (star (hZ.eigenvectorUnitary : Matrix ι ι ℂ)), hUU]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hBy, ht_pow_eq hZ n,
    ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hUy, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal, Pi.star_apply]
  ring

/-- Trace Hölder: for `1 ≤ d ≤ 2p`, `Re Tr Z^{2p} ≤ R^{2p}`, `log n ≤ L` and
`(2p − d)L ≤ 2p`, `∑_i|λ_i|^d ≤ eR^d` (`n` the dimension). -/
private theorem ht_holder {Z : Matrix ι ι ℂ} (hZ : Z.IsHermitian) {R : ℝ} (hR : 0 < R) {p : ℕ}
    (hU : (Z ^ (2 * p)).trace.re ≤ R ^ (2 * p)) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ 2 * p)
    {L : ℝ} (hn : Real.log (Fintype.card ι) ≤ L)
    (hdL : ((2 * p - d : ℕ) : ℝ) * L ≤ 2 * p) :
    ∑ i, |hZ.eigenvalues i| ^ d ≤ Real.exp 1 * R ^ d := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    positivity
  set n : ℝ := (Fintype.card ι : ℝ) with hndef
  have hn0 : 0 < n := by rw [hndef]; exact_mod_cast Fintype.card_pos
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hp0 : (0 : ℝ) < 2 * p := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have : (d : ℝ) ≤ 2 * p := by exact_mod_cast hd
    linarith
  set r : ℝ := (d : ℝ) / (2 * p) with hr
  have hr0 : 0 < r := div_pos hd0 hp0
  have hr1 : r ≤ 1 := by
    rw [hr, div_le_one hp0]
    exact_mod_cast hd
  set S := ∑ i, |hZ.eigenvalues i| ^ d with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => by positivity
  -- power mean with exponent `1/r ≥ 1`
  have hpm := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ (fun _ => n⁻¹)
    (fun i => |hZ.eigenvalues i| ^ d) (fun i _ => inv_nonneg.mpr hn0.le)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hndef, mul_inv_cancel₀ hn0.ne'])
    (fun i _ => by positivity) (p := r⁻¹) (one_le_inv₀ hr0 |>.mpr hr1)
  have hpow : ∀ i, (|hZ.eigenvalues i| ^ d) ^ r⁻¹ = hZ.eigenvalues i ^ (2 * p) := fun i => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), hr, inv_div,
      mul_div_cancel₀ _ hd0.ne', show (2 * (p : ℝ)) = ((2 * p : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_mul, pow_mul, sq_abs]
  simp only [hpow] at hpm
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← ht_trace hZ] at hpm
  have h1 : (n⁻¹ * S) ^ r⁻¹ ≤ (n⁻¹ * R ^ (2 * p)) :=
    hpm.trans (mul_le_mul_of_nonneg_left hU (inv_nonneg.mpr hn0.le))
  have h2 : n⁻¹ * S ≤ (n⁻¹ * R ^ (2 * p)) ^ r := by
    rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) (inv_pos.mpr hr0),
      Real.rpow_rpow_inv (by positivity) hr0.ne']
    exact h1
  have hRr : (R ^ (2 * p)) ^ r = R ^ d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, hr]
    push_cast
    rw [mul_div_cancel₀ _ hp0.ne', Real.rpow_natCast]
  rw [Real.mul_rpow (by positivity) (by positivity), hRr] at h2
  have h3 : S ≤ n * (n⁻¹) ^ r * R ^ d := by
    have := mul_le_mul_of_nonneg_left h2 hn0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul, ← mul_assoc] at this
  have h4 : n * (n⁻¹) ^ r = n ^ (1 - r) := by
    rw [Real.inv_rpow hn0.le, Real.rpow_sub hn0, Real.rpow_one, div_eq_mul_inv]
  have h5 : n ^ (1 - r) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hn0]
    refine Real.exp_le_exp.mpr ?_
    have h1r : 1 - r = ((2 * p - d : ℕ) : ℝ) / (2 * p) := by
      rw [hr, Nat.cast_sub hd]
      push_cast
      rw [sub_div, div_self hp0.ne']
    rw [h1r]
    have hq0 : 0 ≤ ((2 * p - d : ℕ) : ℝ) / (2 * p) := by positivity
    calc Real.log n * (((2 * p - d : ℕ) : ℝ) / (2 * p))
        ≤ L * (((2 * p - d : ℕ) : ℝ) / (2 * p)) := mul_le_mul_of_nonneg_right hn hq0
      _ = ((2 * p - d : ℕ) : ℝ) * L / (2 * p) := by ring
      _ ≤ 1 := by rw [div_le_one hp0]; exact hdL
  rw [h4] at h3
  exact h3.trans (mul_le_mul_of_nonneg_right h5 (by positivity))

end Spectral

/-! ### Elementary sums -/

/-- Log convexity of the moments of a positive measure: `(∑μt^e)(∑μt^f) ≤ (∑μt^c)(∑μt^d)` for
`c ≤ e`, `c ≤ f` and `c + d = e + f`. -/
private theorem ht_logconv {κ : Type*} [Fintype κ] (μ t : κ → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (ht : ∀ i, 0 ≤ t i) {c d e f : ℕ} (hce : c ≤ e) (hcf : c ≤ f) (hs : c + d = e + f) :
    (∑ i, μ i * t i ^ e) * (∑ i, μ i * t i ^ f) ≤
      (∑ i, μ i * t i ^ c) * (∑ i, μ i * t i ^ d) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hce
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hcf
  obtain rfl : d = c + m + n := by omega
  have key : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ (c + m) * y ^ (c + n) + y ^ (c + m) * x ^ (c + n) ≤
      x ^ c * y ^ (c + m + n) + y ^ c * x ^ (c + m + n) := by
    intro x y hx hy
    have h : 0 ≤ (x ^ m - y ^ m) * (x ^ n - y ^ n) := by
      rcases le_total x y with hxy | hxy
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hx hxy m))
          (sub_nonpos.mpr (pow_le_pow_left₀ hx hxy n))
      · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy hxy m))
          (sub_nonneg.mpr (pow_le_pow_left₀ hy hxy n))
    have e : x ^ c * y ^ (c + m + n) + y ^ c * x ^ (c + m + n) -
        (x ^ (c + m) * y ^ (c + n) + y ^ (c + m) * x ^ (c + n)) =
        (x * y) ^ c * ((x ^ m - y ^ m) * (x ^ n - y ^ n)) := by ring
    have := mul_nonneg (pow_nonneg (mul_nonneg hx hy) c) h
    linarith
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  have hL : ∑ i, ∑ j, μ i * t i ^ (c + m) * (μ j * t j ^ (c + n)) =
      ∑ i, ∑ j, μ i * t i ^ (c + n) * (μ j * t j ^ (c + m)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hR : ∑ i, ∑ j, μ i * t i ^ c * (μ j * t j ^ (c + m + n)) =
      ∑ i, ∑ j, μ i * t i ^ (c + m + n) * (μ j * t j ^ c) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hpt : ∀ i j, μ i * t i ^ (c + m) * (μ j * t j ^ (c + n)) +
      μ i * t i ^ (c + n) * (μ j * t j ^ (c + m)) ≤
      μ i * t i ^ c * (μ j * t j ^ (c + m + n)) + μ i * t i ^ (c + m + n) * (μ j * t j ^ c) := by
    intro i j
    have h := mul_le_mul_of_nonneg_left (key (t i) (t j) (ht i) (ht j))
      (mul_nonneg (hμ i) (hμ j))
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt i j
  simp only [Finset.sum_add_distrib] at hsum
  linarith

/-- `∑_{k=lo}^{hi} f(lo + hi − k) = ∑_{k=lo}^{hi} f(k)`. -/
private theorem ht_reflect {M : Type*} [AddCommMonoid M] (f : ℕ → M) (lo hi : ℕ) :
    ∑ k ∈ Finset.Icc lo hi, f (lo + hi - k) = ∑ k ∈ Finset.Icc lo hi, f k := by
  refine Finset.sum_nbij' (fun k => lo + hi - k) (fun k => lo + hi - k) ?_ ?_ ?_ ?_ ?_ <;>
    intro k hk <;> simp only [Finset.mem_Icc] at hk ⊢
  · omega
  · omega
  · omega
  · omega

/-- Summing over `a, d ≥ 1`, `a + d ≤ N` by the value `k = a + d`. -/
private theorem ht_reindex {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (N : ℕ) :
    ∑ a ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N - a), f a d =
      ∑ k ∈ Finset.Icc 2 N, ∑ a ∈ Finset.Icc 1 (k - 1), f a (k - a) := by
  have h1 : ∀ a ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N - a), f a d =
      ∑ k ∈ Finset.Icc (a + 1) N, f a (k - a) := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    refine Finset.sum_nbij' (fun d => a + d) (fun k => k - a) ?_ ?_ ?_ ?_ ?_ <;>
      intro k hk <;> simp only [Finset.mem_Icc] at hk ⊢
    · omega
    · omega
    · omega
    · omega
    · rw [Nat.add_sub_cancel_left]
  rw [Finset.sum_congr rfl h1]
  exact Finset.sum_comm' fun a k => by simp only [Finset.mem_Icc]; omega

/-- The triangle inequality for `(∑ |·|²)^{1/2}` over a finite family. -/
private theorem ht_minkowski {ι κ : Type*} [Fintype ι] (s : Finset κ) (f : κ → ι → ℂ) :
    Real.sqrt (∑ i, ‖∑ a ∈ s, f a i‖ ^ 2) ≤ ∑ a ∈ s, Real.sqrt (∑ i, ‖f a i‖ ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    refine le_trans ?_ (add_le_add_right ih _)
    set x := fun i => f b i
    set y := fun i => ∑ a ∈ s, f a i
    set X := ∑ i, ‖x i‖ ^ 2
    set Y := ∑ i, ‖y i‖ ^ 2
    have hX : 0 ≤ X := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hY : 0 ≤ Y := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖x i‖) (fun i => ‖y i‖)
    have hle : ∑ i, ‖x i + y i‖ ^ 2 ≤ (Real.sqrt X + Real.sqrt Y) ^ 2 := by
      calc ∑ i, ‖x i + y i‖ ^ 2 ≤ ∑ i, (‖x i‖ + ‖y i‖) ^ 2 :=
            Finset.sum_le_sum fun i _ =>
              pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
        _ = X + 2 * (∑ i, ‖x i‖ * ‖y i‖) + Y := by
            simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum, X, Y]
            ring_nf
        _ ≤ X + 2 * (Real.sqrt X * Real.sqrt Y) + Y := by linarith
        _ = (Real.sqrt X + Real.sqrt Y) ^ 2 := by
            rw [add_sq, Real.sq_sqrt hX, Real.sq_sqrt hY]
            ring
    calc Real.sqrt (∑ i, ‖x i + y i‖ ^ 2) ≤ Real.sqrt ((Real.sqrt X + Real.sqrt Y) ^ 2) :=
          Real.sqrt_le_sqrt hle
      _ = Real.sqrt X + Real.sqrt Y :=
          Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- `x^{−3/2} = (x√x)⁻¹` for `x ≥ 0`. -/
private theorem ht_rpow32 {x : ℝ} (hx : 0 ≤ x) : x ^ (-(3 / 2 : ℝ)) = (x * Real.sqrt x)⁻¹ := by
  rcases hx.eq_or_lt with h | h
  · subst h
    simp [Real.zero_rpow (show (-(3 / 2 : ℝ)) ≠ 0 by norm_num)]
  · rw [Real.rpow_neg hx, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h,
      Real.rpow_one, Real.sqrt_eq_rpow]

/-- `x^{−1/2} = (√x)⁻¹` for `x ≥ 0`. -/
private theorem ht_rpow12 {x : ℝ} (hx : 0 ≤ x) : x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by
  rw [Real.rpow_neg hx, Real.sqrt_eq_rpow]

/-- `∑_{m=1}^{N} m^{−3/2} ≤ 3`. -/
private theorem ht_sum32 (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
  have key : ∀ N : ℕ, 1 ≤ N →
      (∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-(3 / 2 : ℝ))) + 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 := by
    intro N hN
    induction N with
    | zero => omega
    | succ N ih =>
      rcases Nat.eq_zero_or_pos N with h0 | hpos
      · subst h0
        norm_num
      have ih := ih hpos
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hpos
      set x := Real.sqrt (N : ℝ) with hx
      set y := Real.sqrt ((N + 1 : ℕ) : ℝ) with hy
      have hx0 : 0 < x := Real.sqrt_pos.mpr hN0
      have hy0 : 0 < y := Real.sqrt_pos.mpr (by positivity)
      have hx2 : x ^ 2 = N := Real.sq_sqrt hN0.le
      have hy2 : y ^ 2 = N + 1 := by rw [hy, Real.sq_sqrt (by positivity)]; push_cast; ring
      have hxy : x ≤ y := Real.sqrt_le_sqrt (by push_cast; linarith)
      rw [ht_rpow12 hN0.le, ← hx] at ih
      rw [ht_rpow32 (by positivity), ht_rpow12 (by positivity), ← hy]
      have hstep : ((N + 1 : ℕ) : ℝ) = y ^ 2 := by rw [hy2]; push_cast; ring
      rw [hstep]
      have h1 : (y ^ 2 * y)⁻¹ + 2 * y⁻¹ ≤ 2 * x⁻¹ := by
        have e : 2 * x⁻¹ - ((y ^ 2 * y)⁻¹ + 2 * y⁻¹) =
            (2 * y ^ 3 - 2 * x * y ^ 2 - x) / (x * y ^ 3) := by
          field_simp
          ring
        have e2 : 2 * y ^ 3 - 2 * x * y ^ 2 - x = (y - x) ^ 2 * (2 * y + x) := by
          linear_combination x * hy2 - x * hx2
        have : 0 ≤ (2 * y ^ 3 - 2 * x * y ^ 2 - x) / (x * y ^ 3) := by
          rw [e2]
          positivity
        linarith
      linarith
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    simp
  · have := key N hpos
    have : 0 ≤ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    linarith

/-- `∑_{m ≤ n} m^{−3/4} ≤ 4n^{1/4}` (the term `m = 0` is `0`). -/
private theorem ht_sum_rpow (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (m : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  induction n with
  | zero => simp [Real.zero_rpow (show (-(3 / 4 : ℝ)) ≠ 0 by norm_num)]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / 4) (w₂ := 3 / 4)
      (p₁ := (n : ℝ)) (p₂ := ((n + 1 : ℕ) : ℝ)) (by norm_num) (by norm_num) hn hn1.le
      (by norm_num)
    have e1 : ((n + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hn1]; norm_num
    have e2 : ((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) =
        ((n + 1 : ℕ) : ℝ) := by
      rw [← Real.rpow_add hn1]; norm_num
    have hp : 0 < ((n + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hn1 _
    refine (add_le_add_left ih _).trans ?_
    refine le_of_mul_le_mul_right ?_ hp
    rw [add_mul, mul_assoc, mul_assoc, e1, e2]
    push_cast at hgm ⊢
    linarith

/-- The convolution of `m^{−3/4}` with itself: for `k ≥ 2`,
`∑_{a=1}^{k−1}a^{−3/4}(k − a)^{−3/4} ≤ 16k^{−1/2}`. -/
private theorem ht_conv {k : ℕ} (hk : 2 ≤ k) :
    ∑ a ∈ Finset.Icc 1 (k - 1), (a : ℝ) ^ (-(3 / 4 : ℝ)) * ((k - a : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) ≤
      16 * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk2 : (0 : ℝ) < (k : ℝ) / 2 := by positivity
  set h : ℕ → ℝ := fun m => (m : ℝ) ^ (-(3 / 4 : ℝ)) with hh
  have hh0 : ∀ m, 0 ≤ h m := fun m => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hpt : ∀ a ∈ Finset.Icc 1 (k - 1), h a * h (k - a) ≤
      ((k : ℝ) / 2) ^ (-(3 / 4 : ℝ)) * (h a + h (k - a)) := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    have hK0 := Real.rpow_nonneg hk2.le (-(3 / 4 : ℝ))
    rcases le_total a (k - a) with hle | hle
    · have hkd : (k : ℝ) / 2 ≤ ((k - a : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        have : (a : ℝ) ≤ ((k - a : ℕ) : ℝ) := by exact_mod_cast hle
        rw [Nat.cast_sub (by omega)] at this
        linarith
      have h1 : h (k - a) ≤ ((k : ℝ) / 2) ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hk2 hkd (by norm_num)
      have := hh0 a
      have := hh0 (k - a)
      nlinarith
    · have hka : (k : ℝ) / 2 ≤ (a : ℝ) := by
        have : ((k - a : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hle
        rw [Nat.cast_sub (by omega)] at this
        linarith
      have h1 : h a ≤ ((k : ℝ) / 2) ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hk2 hka (by norm_num)
      have := hh0 a
      have := hh0 (k - a)
      nlinarith
  have hsum : ∑ a ∈ Finset.Icc 1 (k - 1), (h a + h (k - a)) ≤ 8 * (k : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Finset.sum_add_distrib]
    have hr : ∑ a ∈ Finset.Icc 1 (k - 1), h (k - a) = ∑ a ∈ Finset.Icc 1 (k - 1), h a := by
      rw [← ht_reflect h 1 (k - 1)]
      exact Finset.sum_congr rfl fun a ha => by
        rw [Finset.mem_Icc] at ha
        congr 1
        omega
    rw [hr]
    have hsub : ∑ a ∈ Finset.Icc 1 (k - 1), h a ≤ ∑ a ∈ Finset.range (k - 1 + 1), h a :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun a ha => by rw [Finset.mem_Icc] at ha; rw [Finset.mem_range]; omega)
        (fun a _ _ => hh0 a)
    have h4 := ht_sum_rpow (k - 1)
    have h5 : ((k - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ (k : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le k 1) (by norm_num)
    simp only [hh] at hsub
    linarith
  have hfac : ((k : ℝ) / 2) ^ (-(3 / 4 : ℝ)) * (k : ℝ) ^ (1 / 4 : ℝ) ≤
      2 * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have e : ((k : ℝ) / 2) ^ (-(3 / 4 : ℝ)) * (k : ℝ) ^ (1 / 4 : ℝ) =
        2 ^ (3 / 4 : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.div_rpow hk0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        div_inv_eq_mul, mul_comm _ (2 ^ (3 / 4 : ℝ)), mul_assoc, ← Real.rpow_add hk0]
      norm_num
    rw [e]
    have h1 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hk0.le _)
  have hK0 := Real.rpow_nonneg hk2.le (-(3 / 4 : ℝ))
  calc ∑ a ∈ Finset.Icc 1 (k - 1), (a : ℝ) ^ (-(3 / 4 : ℝ)) * ((k - a : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))
      = ∑ a ∈ Finset.Icc 1 (k - 1), h a * h (k - a) := rfl
    _ ≤ ∑ a ∈ Finset.Icc 1 (k - 1), ((k : ℝ) / 2) ^ (-(3 / 4 : ℝ)) * (h a + h (k - a)) :=
        Finset.sum_le_sum hpt
    _ = ((k : ℝ) / 2) ^ (-(3 / 4 : ℝ)) * ∑ a ∈ Finset.Icc 1 (k - 1), (h a + h (k - a)) := by
        rw [Finset.mul_sum]
    _ ≤ ((k : ℝ) / 2) ^ (-(3 / 4 : ℝ)) * (8 * (k : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum hK0
    _ = 8 * (((k : ℝ) / 2) ^ (-(3 / 4 : ℝ)) * (k : ℝ) ^ (1 / 4 : ℝ)) := by ring
    _ ≤ 8 * (2 * (k : ℝ) ^ (-(1 / 2 : ℝ))) := by linarith
    _ = 16 * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by ring

/-- `u^{−1/2}v^{−3/2} ≤ j^{−1/2}(u^{−3/2} + v^{−3/2})` when `u, v > 0` and `u + v ≥ 2j > 0`. -/
private theorem ht_split {u v j : ℝ} (hu : 0 < u) (hv : 0 < v) (hj : 0 < j) (huv : 2 * j ≤ u + v) :
    u ^ (-(1 / 2 : ℝ)) * v ^ (-(3 / 2 : ℝ)) ≤
      j ^ (-(1 / 2 : ℝ)) * (u ^ (-(3 / 2 : ℝ)) + v ^ (-(3 / 2 : ℝ))) := by
  rw [ht_rpow12 hu.le, ht_rpow32 hv.le, ht_rpow12 hj.le, ht_rpow32 hu.le]
  have hsu := Real.sqrt_pos.mpr hu
  have hsv := Real.sqrt_pos.mpr hv
  have hsj := Real.sqrt_pos.mpr hj
  have hu2 := Real.sq_sqrt hu.le
  have hv2 := Real.sq_sqrt hv.le
  have hj2 := Real.sq_sqrt hj.le
  set a := Real.sqrt u
  set b := Real.sqrt v
  set c := Real.sqrt j
  rw [← hu2, ← hv2, ← hj2] at huv
  rw [← hu2, ← hv2]
  have hsc := hsj
  rcases le_total a b with hab | hab
  · have ha2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hsu.le hab 2
    have hcb : c ≤ b := (pow_le_pow_iff_left₀ hsc.le hsv.le two_ne_zero).mp (by linarith)
    have h1 : a⁻¹ * (b ^ 2 * b)⁻¹ ≤ c⁻¹ * (a ^ 2 * a)⁻¹ := by
      rw [← mul_inv, ← mul_inv]
      refine inv_anti₀ (by positivity) ?_
      have h2 : c * (a * a) ≤ b * (b * b) :=
        mul_le_mul hcb (mul_le_mul hab hab hsu.le hsv.le) (by positivity) hsv.le
      nlinarith
    have : 0 ≤ c⁻¹ * (b ^ 2 * b)⁻¹ := by positivity
    rw [mul_add]
    linarith
  · have hb2 : b ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hsv.le hab 2
    have hca : c ≤ a := (pow_le_pow_iff_left₀ hsc.le hsu.le two_ne_zero).mp (by linarith)
    have h1 : a⁻¹ * (b ^ 2 * b)⁻¹ ≤ c⁻¹ * (b ^ 2 * b)⁻¹ :=
      mul_le_mul_of_nonneg_right (inv_anti₀ hsc hca) (by positivity)
    have : 0 ≤ c⁻¹ * (a ^ 2 * a)⁻¹ := by positivity
    rw [mul_add]
    linarith


/-! ### Paired coordinates -/

section Paired

variable {l : ℕ} [NeZero l]

/-- `y^{−3/2} ≤ c²x^{−3/2}` when `0 < x ≤ cy` and `c ≥ 1`. -/
private theorem ht_rpow_le {x y c : ℝ} (hx : 0 < x) (hc : 1 ≤ c) (h : x ≤ c * y) :
    y ^ (-(3 / 2 : ℝ)) ≤ c ^ 2 * x ^ (-(3 / 2 : ℝ)) := by
  have hc0 : 0 < c := by linarith
  have hy : x / c ≤ y := by rw [div_le_iff₀ hc0]; linarith
  have hxc : 0 < x / c := div_pos hx hc0
  calc y ^ (-(3 / 2 : ℝ)) ≤ (x / c) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hxc hy (by norm_num)
    _ = c ^ (3 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ)) := by
        rw [Real.div_rpow hx.le hc0.le, Real.rpow_neg hc0.le, div_inv_eq_mul, mul_comm]
    _ ≤ c ^ 2 * x ^ (-(3 / 2 : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx.le _)
        calc c ^ (3 / 2 : ℝ) ≤ c ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc (by norm_num)
          _ = c ^ 2 := Real.rpow_two c

omit [NeZero l] in
/-- A nonzero entry of a pair-noise matrix in row `v` sits in column `swap v`. -/
private theorem ht_support {B : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    (hB : ∀ v v', B v v' ≠ 0 → pairOf v = pairOf v' ∧ v ≠ v') (v t : Site l ⊕ Site l)
    (ht : t ≠ v.swap) : B v t = 0 := by
  by_contra h
  obtain ⟨h1, h2⟩ := hB v t h
  apply ht
  rcases v with x | x <;> rcases t with y | y <;> simp_all [pairOf]

/-- `(Bz)_v = B_{v, swap v} z_{swap v}` for a pair-noise matrix. -/
private theorem ht_mulVec_pair {B : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    (hB : ∀ v v', B v v' ≠ 0 → pairOf v = pairOf v' ∧ v ≠ v') (z : Site l ⊕ Site l → ℂ)
    (v : Site l ⊕ Site l) : (B *ᵥ z) v = B v v.swap * z v.swap := by
  simp only [mulVec, dotProduct]
  exact Finset.sum_eq_single v.swap
    (fun t _ ht => by rw [ht_support hB v t ht, zero_mul]) (by simp)

/-- `r_l b̄ z_r + r_r b z_l = Re b (r_lz_r + r_rz_l) + Im b · i(r_rz_l − r_lz_r)`. -/
private theorem ht_pair_term (b rl rr zl zr : ℂ) :
    rl * (star b * zr) + rr * (b * zl) =
      (b.re : ℂ) * (rl * zr + rr * zl) + (b.im : ℂ) * (Complex.I * (rr * zl - rl * zr)) := by
  conv_lhs => rw [← Complex.re_add_im b]
  simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- The pairing `r·Bz` of a pair-noise matrix in terms of `Re b_x` and `Im b_x`,
`b_x = B_{(x,2),(x,1)}`. -/
private theorem ht_pair_eq {B : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    (hBh : B.IsHermitian) (hB : ∀ v v', B v v' ≠ 0 → pairOf v = pairOf v' ∧ v ≠ v')
    (r z : Site l ⊕ Site l → ℂ) :
    r ⬝ᵥ (B *ᵥ z) = ∑ x, (((B (Sum.inr x) (Sum.inl x)).re : ℂ) *
        (r (Sum.inl x) * z (Sum.inr x) + r (Sum.inr x) * z (Sum.inl x)) +
      ((B (Sum.inr x) (Sum.inl x)).im : ℂ) *
        (Complex.I * (r (Sum.inr x) * z (Sum.inl x) - r (Sum.inl x) * z (Sum.inr x)))) := by
  rw [dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ht_mulVec_pair hB, ht_mulVec_pair hB]
  simp only [Sum.swap_inl, Sum.swap_inr]
  rw [← hBh.apply (Sum.inl x) (Sum.inr x)]
  exact ht_pair_term _ _ _ _ _

/-- A real covariance bound `∑_j(∑_xθ_xα_j(x))² ≤ C∑θ²/w` extends to complex `E`. -/
private theorem ht_cov {w : Site l → ℝ} {Cq : ℝ} {κ : Type*} [Fintype κ]
    (α : κ → Site l → ℝ)
    (hα : ∀ θ : Site l → ℝ, ∑ j, (∑ x, θ x * α j x) ^ 2 ≤ Cq * ∑ x, θ x ^ 2 / w x)
    (E : Site l → ℂ) :
    ∑ j, ‖∑ x, (α j x : ℂ) * E x‖ ^ 2 ≤ Cq * ∑ x, ‖E x‖ ^ 2 / w x := by
  have e : ∀ j, ‖∑ x, (α j x : ℂ) * E x‖ ^ 2 =
      (∑ x, (E x).re * α j x) ^ 2 + (∑ x, (E x).im * α j x) ^ 2 := fun j => by
    have hre : (∑ x, (α j x : ℂ) * E x).re = ∑ x, (E x).re * α j x := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [Complex.re_ofReal_mul, mul_comm]
    have him : (∑ x, (α j x : ℂ) * E x).im = ∑ x, (E x).im * α j x := by
      rw [Complex.im_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [Complex.im_ofReal_mul, mul_comm]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    ring
  have e2 : ∑ x, ‖E x‖ ^ 2 / w x = (∑ x, (E x).re ^ 2 / w x) + ∑ x, (E x).im ^ 2 / w x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, e2, mul_add]
  exact add_le_add (hα fun x => (E x).re) (hα fun x => (E x).im)

/-- `‖a + b‖² + ‖i(b − a)‖² = 2(‖a‖² + ‖b‖²)`. -/
private theorem ht_par (a b : ℂ) :
    ‖a + b‖ ^ 2 + ‖Complex.I * (b - a)‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  rw [norm_mul, Complex.norm_I, one_mul]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

/-- The pairing bound of §8.4.2: `∑_j|r·B_jz|² ≤ 4C_q∑_x(|r_{x,1}|²|z_{x,2}|² +
|r_{x,2}|²|z_{x,1}|²)/w_x`. -/
private theorem ht_pairA {w : Site l → ℝ} {Cq : ℝ}
    {B : Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} (hB : PairNoise w Cq B)
    (r z : Site l ⊕ Site l → ℂ) :
    ∑ j, ‖r ⬝ᵥ (B j *ᵥ z)‖ ^ 2 ≤ 4 * Cq * ∑ x, (‖r (Sum.inl x)‖ ^ 2 * ‖z (Sum.inr x)‖ ^ 2 +
      ‖r (Sum.inr x)‖ ^ 2 * ‖z (Sum.inl x)‖ ^ 2) / w x := by
  set E : Site l → ℂ := fun x => r (Sum.inl x) * z (Sum.inr x) + r (Sum.inr x) * z (Sum.inl x)
  set F : Site l → ℂ := fun x =>
    Complex.I * (r (Sum.inr x) * z (Sum.inl x) - r (Sum.inl x) * z (Sum.inr x))
  have hE := ht_cov (fun j x => (B j (Sum.inr x) (Sum.inl x)).re) hB.2.2.1 E
  have hF := ht_cov (fun j x => (B j (Sum.inr x) (Sum.inl x)).im) hB.2.2.2 F
  have h1 : ∀ j, ‖r ⬝ᵥ (B j *ᵥ z)‖ ^ 2 ≤
      2 * ‖∑ x, ((B j (Sum.inr x) (Sum.inl x)).re : ℂ) * E x‖ ^ 2 +
        2 * ‖∑ x, ((B j (Sum.inr x) (Sum.inl x)).im : ℂ) * F x‖ ^ 2 := fun j => by
    rw [ht_pair_eq (hB.1 j) (hB.2.1 j) r z, Finset.sum_add_distrib]
    set a := ∑ x, ((B j (Sum.inr x) (Sum.inl x)).re : ℂ) * E x
    set b := ∑ x, ((B j (Sum.inr x) (Sum.inl x)).im : ℂ) * F x
    have h := norm_add_le a b
    have ha := norm_nonneg a
    have hb := norm_nonneg b
    have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have hEF : ∀ x, ‖E x‖ ^ 2 + ‖F x‖ ^ 2 = 2 * (‖r (Sum.inl x)‖ ^ 2 * ‖z (Sum.inr x)‖ ^ 2 +
      ‖r (Sum.inr x)‖ ^ 2 * ‖z (Sum.inl x)‖ ^ 2) := fun x => by
    rw [ht_par, norm_mul, norm_mul, mul_pow, mul_pow]
  calc ∑ j, ‖r ⬝ᵥ (B j *ᵥ z)‖ ^ 2
      ≤ ∑ j, (2 * ‖∑ x, ((B j (Sum.inr x) (Sum.inl x)).re : ℂ) * E x‖ ^ 2 +
        2 * ‖∑ x, ((B j (Sum.inr x) (Sum.inl x)).im : ℂ) * F x‖ ^ 2) :=
        Finset.sum_le_sum fun j _ => h1 j
    _ = 2 * (∑ j, ‖∑ x, ((B j (Sum.inr x) (Sum.inl x)).re : ℂ) * E x‖ ^ 2) +
        2 * ∑ j, ‖∑ x, ((B j (Sum.inr x) (Sum.inl x)).im : ℂ) * F x‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * (Cq * ∑ x, ‖E x‖ ^ 2 / w x) + 2 * (Cq * ∑ x, ‖F x‖ ^ 2 / w x) := by
        gcongr
    _ = 2 * Cq * ∑ x, (‖E x‖ ^ 2 + ‖F x‖ ^ 2) / w x := by
        simp only [add_div, Finset.sum_add_distrib]
        ring
    _ = 4 * Cq * ∑ x, (‖r (Sum.inl x)‖ ^ 2 * ‖z (Sum.inr x)‖ ^ 2 +
          ‖r (Sum.inr x)‖ ^ 2 * ‖z (Sum.inl x)‖ ^ 2) / w x := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hEF x]
        ring

/-- `𝔫(u)² = (∑_v |u_v|⁴/w_{x(v)})^{1/2}`. -/
private theorem ht_nPair_sq {w : Site l → ℝ} (hw : ∀ x, 0 < w x)
    (u : Site l ⊕ Site l → ℂ) :
    nPair w u ^ 2 = Real.sqrt (∑ v, ‖u v‖ ^ 4 / w (pairOf v)) := by
  have h0 : 0 ≤ ∑ v, ‖u v‖ ^ 4 / w (pairOf v) :=
    Finset.sum_nonneg fun v _ => div_nonneg (by positivity) (hw _).le
  rw [nPair, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast h0]
  norm_num

/-- Cauchy–Schwarz on the pairs: `∑_x(|r_{x,1}|²|z_{x,2}|² + |r_{x,2}|²|z_{x,1}|²)/w_x ≤
𝔫(r)²𝔫(z)²`. -/
private theorem ht_pairB {w : Site l → ℝ} (hw : ∀ x, 0 < w x) (r z : Site l ⊕ Site l → ℂ) :
    ∑ x, (‖r (Sum.inl x)‖ ^ 2 * ‖z (Sum.inr x)‖ ^ 2 +
      ‖r (Sum.inr x)‖ ^ 2 * ‖z (Sum.inl x)‖ ^ 2) / w x ≤ nPair w r ^ 2 * nPair w z ^ 2 := by
  set p : Site l ⊕ Site l → ℝ := fun v => ‖r v‖ ^ 2 / Real.sqrt (w (pairOf v))
  set q : Site l ⊕ Site l → ℝ := fun v => ‖z v‖ ^ 2 / Real.sqrt (w (pairOf v))
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ p (fun v => q v.swap)
  have e1 : ∑ v, p v * q v.swap = ∑ x, (‖r (Sum.inl x)‖ ^ 2 * ‖z (Sum.inr x)‖ ^ 2 +
      ‖r (Sum.inr x)‖ ^ 2 * ‖z (Sum.inl x)‖ ^ 2) / w x := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hs := Real.mul_self_sqrt (hw x).le
    have hs0 := (Real.sqrt_pos.mpr (hw x)).ne'
    simp only [p, q, Sum.swap_inl, Sum.swap_inr, pairOf, Sum.elim_inl, Sum.elim_inr, id]
    rw [div_mul_div_comm, div_mul_div_comm, hs, ← add_div]
  have e2 : ∑ v, p v ^ 2 = ∑ v, ‖r v‖ ^ 4 / w (pairOf v) :=
    Finset.sum_congr rfl fun v _ => by
      simp only [p]
      rw [div_pow, Real.sq_sqrt (hw _).le, ← pow_mul]
  have e3 : ∑ v : Site l ⊕ Site l, q v.swap ^ 2 = ∑ v, ‖z v‖ ^ 4 / w (pairOf v) := by
    rw [show (∑ v : Site l ⊕ Site l, q v.swap ^ 2) = ∑ v, q v ^ 2 from
      Equiv.sum_comp (Equiv.sumComm _ _) (fun v => q v ^ 2)]
    exact Finset.sum_congr rfl fun v _ => by
      simp only [q]
      rw [div_pow, Real.sq_sqrt (hw _).le, ← pow_mul]
  rw [← e1, ht_nPair_sq hw, ht_nPair_sq hw, ← e2, ← e3]
  exact hcs

/-- The diagonal weight `∑_i|λ_i|ⁿ|U_vi|² ≤ 8K_*R^{n−2}n^{−3/2}w_x` of `|Z|ⁿ` for
`2 ≤ n ≤ 2p`, under `m_j ≤ A_j` (`j ≤ p`). -/
private theorem ht_P {K1 R : ℝ} {p : ℕ} {w : Site l → ℝ}
    {Z : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} (hZ : Z.IsHermitian) (hR : 0 < R)
    (hw : ∀ x, 0 < w x)
    (hm : ∀ v, ∀ j ∈ Finset.Icc 1 p, ((Z ^ (2 * j)) v v).re ≤ Aj K1 w R j v)
    {n : ℕ} (hn : n ∈ Finset.Icc 2 (2 * p)) (v : Site l ⊕ Site l) :
    ∑ i, |hZ.eigenvalues i| ^ n *
      ‖(hZ.eigenvectorUnitary : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ) v i‖ ^ 2 ≤
      8 * (32 * max 1 K1) * R ^ (n - 2) * (n : ℝ) ^ (-(3 / 2 : ℝ)) * w (pairOf v) := by
  obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
  set Ks := 32 * max 1 K1 with hKs
  have hKs0 : 0 < Ks := by
    have : 0 < max 1 K1 := lt_of_lt_of_le one_pos (le_max_left _ _)
    positivity
  have hW := hw (pairOf v)
  have hm' : ∀ j, 1 ≤ j → j ≤ p → ∑ i, hZ.eigenvalues i ^ (2 * j) *
      ‖(hZ.eigenvectorUnitary : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ) v i‖ ^ 2 ≤
      Ks * w (pairOf v) * R ^ (2 * j - 2) * (j : ℝ) ^ (-(3 / 2 : ℝ)) := fun j h1 h2 => by
    rw [← ht_re hZ]
    exact hm v j (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  have habs : ∀ i k, |hZ.eigenvalues i| ^ (2 * k) = hZ.eigenvalues i ^ (2 * k) := fun i k => by
    rw [pow_mul, pow_mul, sq_abs]
  obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' n
  · -- `n = 2a`
    have ha1 : 1 ≤ a := by omega
    have hap : a ≤ p := by omega
    simp only [habs]
    refine (hm' a ha1 hap).trans ?_
    have h4 : (a : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 ^ 2 * ((2 * a : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
      ht_rpow_le (by positivity) (by norm_num) (by push_cast; linarith)
    have hR0 : 0 ≤ R ^ (2 * a - 2) := pow_nonneg hR.le _
    have hr0 : 0 ≤ ((2 * a : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    calc Ks * w (pairOf v) * R ^ (2 * a - 2) * (a : ℝ) ^ (-(3 / 2 : ℝ))
        ≤ Ks * w (pairOf v) * R ^ (2 * a - 2) * (2 ^ 2 * ((2 * a : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ 8 * Ks * R ^ (2 * a - 2) * ((2 * a : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * w (pairOf v) := by
          have : 0 ≤ Ks * w (pairOf v) * R ^ (2 * a - 2) * ((2 * a : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
            positivity
          nlinarith
  · -- `n = 2a + 1`
    have ha1 : 1 ≤ a := by omega
    have hap : a + 1 ≤ p := by omega
    set U := (hZ.eigenvectorUnitary : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ)
    set ev := hZ.eigenvalues
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |ev i| ^ a * ‖U v i‖)
      (fun i => |ev i| ^ (a + 1) * ‖U v i‖)
    have e1 : ∑ i, |ev i| ^ (2 * a + 1) * ‖U v i‖ ^ 2 =
        ∑ i, |ev i| ^ a * ‖U v i‖ * (|ev i| ^ (a + 1) * ‖U v i‖) :=
      Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∀ k, ∑ i, (|ev i| ^ k * ‖U v i‖) ^ 2 = ∑ i, ev i ^ (2 * k) * ‖U v i‖ ^ 2 :=
      fun k => Finset.sum_congr rfl fun i _ => by rw [mul_pow, ← pow_mul, mul_comm k 2, habs]
    rw [e1]
    refine hcs.trans ?_
    rw [e2, e2]
    have hA := hm' a ha1 (by omega)
    have hA1 := hm' (a + 1) (by omega) hap
    set Y := 8 * Ks * R ^ (2 * a + 1 - 2) * ((2 * a + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) *
      w (pairOf v)
    have hY : 0 ≤ Y := by
      have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (2 * a + 1)) (-(3 / 2 : ℝ))
      have := pow_nonneg hR.le (2 * a + 1 - 2)
      positivity
    rw [← Real.sqrt_mul (le_trans (Finset.sum_nonneg fun i _ => by
      rw [← habs]; positivity) (le_refl _))]
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hY)
    have hm0 : ∀ k, 0 ≤ ∑ i, ev i ^ (2 * k) * ‖U v i‖ ^ 2 := fun k =>
      Finset.sum_nonneg fun i _ => by rw [← habs]; positivity
    have hn0 : (0 : ℝ) < ((2 * a + 1 : ℕ) : ℝ) := by positivity
    have h9 : (a : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 ^ 2 * ((2 * a + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
      ht_rpow_le hn0 (by norm_num) (by
        push_cast
        have : (1 : ℝ) ≤ a := by exact_mod_cast ha1
        linarith)
    have h4 : ((a + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        2 ^ 2 * ((2 * a + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
      ht_rpow_le hn0 (by norm_num) (by push_cast; linarith)
    have hRe : R ^ (2 * a - 2) * R ^ (2 * (a + 1) - 2) = (R ^ (2 * a + 1 - 2)) ^ 2 := by
      rw [← pow_add, ← pow_mul]
      congr 1
      omega
    set r := ((2 * a + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
    have hr0 : 0 ≤ r := Real.rpow_nonneg hn0.le _
    have ha0 : 0 ≤ (a : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have ha10 : 0 ≤ ((a + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hprod : (a : ℝ) ^ (-(3 / 2 : ℝ)) * ((a + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 64 * r ^ 2 := by
      calc (a : ℝ) ^ (-(3 / 2 : ℝ)) * ((a + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
          ≤ (3 ^ 2 * r) * (2 ^ 2 * r) := mul_le_mul h9 h4 ha10 (by positivity)
        _ ≤ 64 * r ^ 2 := by nlinarith
    have hKW : 0 ≤ Ks * w (pairOf v) := by positivity
    have hRR : 0 ≤ R ^ (2 * a - 2) * R ^ (2 * (a + 1) - 2) := by positivity
    calc (∑ i, ev i ^ (2 * a) * ‖U v i‖ ^ 2) * ∑ i, ev i ^ (2 * (a + 1)) * ‖U v i‖ ^ 2
        ≤ (Ks * w (pairOf v) * R ^ (2 * a - 2) * (a : ℝ) ^ (-(3 / 2 : ℝ))) *
          (Ks * w (pairOf v) * R ^ (2 * (a + 1) - 2) * ((a + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul hA hA1 (hm0 _) (by positivity)
      _ = (Ks * w (pairOf v)) ^ 2 * (R ^ (2 * a - 2) * R ^ (2 * (a + 1) - 2)) *
          ((a : ℝ) ^ (-(3 / 2 : ℝ)) * ((a + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
      _ ≤ (Ks * w (pairOf v)) ^ 2 * (R ^ (2 * a - 2) * R ^ (2 * (a + 1) - 2)) * (64 * r ^ 2) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = Y ^ 2 := by
          rw [hRe]
          simp only [Y, r]
          ring

/-- Cauchy–Schwarz: `|∑_s r_sy_s| ≤ (∑|r|²)^{1/2}(∑|y|²)^{1/2}`. -/
private theorem ht_cs {ι : Type*} [Fintype ι] (r y : ι → ℂ) :
    ‖∑ s, r s * y s‖ ≤ Real.sqrt (∑ s, ‖r s‖ ^ 2) * Real.sqrt (∑ s, ‖y s‖ ^ 2) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- `‖Mx‖ ≤ t‖x‖` from `‖M‖_{2→2} ≤ t`. -/
private theorem ht_opLe_sqrt {M : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} {t : ℝ}
    (ht : 0 ≤ t) (hM : OpLe2 M t) (x : Site l ⊕ Site l → ℂ) :
    Real.sqrt (∑ a, ‖(M *ᵥ x) a‖ ^ 2) ≤ t * Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  rw [← Real.sqrt_sq ht, ← Real.sqrt_mul (sq_nonneg t)]
  exact Real.sqrt_le_sqrt (hM x)

/-- `|(Z^aMZ^d)_vv| ≤ t‖Z^ae_v‖‖Z^de_v‖` for a Hermitian `Z` and `‖M‖_{2→2} ≤ t`. -/
private theorem ht_entry {Z M : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    (hZ : Z.IsHermitian) {t : ℝ} (ht : 0 ≤ t) (hM : OpLe2 M t) (a d : ℕ)
    (v : Site l ⊕ Site l) :
    ‖(Z ^ a * M * Z ^ d) v v‖ ≤
      t * Real.sqrt (∑ u, ‖(Z ^ a) u v‖ ^ 2) * Real.sqrt (∑ u, ‖(Z ^ d) u v‖ ^ 2) := by
  have e : (Z ^ a * M * Z ^ d) v v = ∑ s, (Z ^ a) v s * (M *ᵥ fun u => (Z ^ d) u v) s := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    rfl
  have hrow : ∑ s, ‖(Z ^ a) v s‖ ^ 2 = ∑ s, ‖(Z ^ a) s v‖ ^ 2 :=
    Finset.sum_congr rfl fun s _ => by rw [← (hZ.pow a).apply s v, norm_star]
  rw [e]
  refine (ht_cs _ _).trans ?_
  rw [hrow]
  have := ht_opLe_sqrt ht hM (fun u => (Z ^ d) u v)
  calc Real.sqrt (∑ s, ‖(Z ^ a) s v‖ ^ 2) *
        Real.sqrt (∑ s, ‖(M *ᵥ fun u => (Z ^ d) u v) s‖ ^ 2)
      ≤ Real.sqrt (∑ s, ‖(Z ^ a) s v‖ ^ 2) * (t * Real.sqrt (∑ u, ‖(Z ^ d) u v‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- (8.15) for one column: `‖Z^ae_v‖ ≤ 2^{3/4}(K_*w_x)^{1/2}R^{a−1}a^{−3/4}` for
`1 ≤ a ≤ 2p`. -/
private theorem ht_colnorm {K1 R : ℝ} {p : ℕ} {w : Site l → ℝ}
    {Z : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} (hZ : Z.IsHermitian) (hR : 0 < R)
    (hw : ∀ x, 0 < w x) (hp : 1 ≤ p)
    (hm : ∀ v, ∀ j ∈ Finset.Icc 1 p, ((Z ^ (2 * j)) v v).re ≤ Aj K1 w R j v)
    (hU : (Z ^ (2 * p)).trace.re ≤ R ^ (2 * p)) (v : Site l ⊕ Site l) {a : ℕ}
    (ha : a ∈ Finset.Icc 1 (2 * p)) :
    Real.sqrt (∑ u, ‖(Z ^ a) u v‖ ^ 2) ≤ 2 ^ (3 / 4 : ℝ) *
      Real.sqrt (32 * max 1 K1 * w (pairOf v)) * R ^ (a - 1) * (a : ℝ) ^ (-(3 / 4 : ℝ)) := by
  have hext := warm_extract K1 R p w Z hZ hR hw hp hm hU v a ha
  rw [ht_sq hZ] at hext
  obtain ⟨ha1, -⟩ := Finset.mem_Icc.mp ha
  have hK : 0 ≤ 32 * max 1 K1 * w (pairOf v) := by
    have : 0 < max 1 K1 := lt_of_lt_of_le one_pos (le_max_left _ _)
    have := hw (pairOf v)
    positivity
  have hY : 0 ≤ 2 ^ (3 / 4 : ℝ) * Real.sqrt (32 * max 1 K1 * w (pairOf v)) * R ^ (a - 1) *
      (a : ℝ) ^ (-(3 / 4 : ℝ)) := by
    have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) a) (-(3 / 4 : ℝ))
    have := pow_nonneg hR.le (a - 1)
    positivity
  refine (Real.sqrt_le_sqrt hext).trans
    ((Real.sqrt_le_sqrt (le_of_eq ?_)).trans_eq (Real.sqrt_sq hY))
  have h2 : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = 2 ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have ha2 : ((a : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 = (a : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hR2 : (R ^ (a - 1)) ^ 2 = R ^ (2 * a - 2) := by
    rw [← pow_mul]
    congr 1
    omega
  rw [Aj, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hK, h2, ha2, hR2]
  ring

/-- `(∑_i|r·B_iz|²)^{1/2} ≤ 2C_q^{1/2}𝔫(r)𝔫(z)` for a pair noise `B`. -/
private theorem ht_noise_pair {w : Site l → ℝ} {Cq : ℝ} (hCq : 0 ≤ Cq)
    {B : Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} (hB : PairNoise w Cq B)
    (hw : ∀ x, 0 < w x) (r z : Site l ⊕ Site l → ℂ) :
    Real.sqrt (∑ i, ‖r ⬝ᵥ (B i *ᵥ z)‖ ^ 2) ≤ 2 * Real.sqrt Cq * (nPair w r * nPair w z) := by
  have hA := ht_pairA hB r z
  have hBd := ht_pairB hw r z
  have hNr : 0 ≤ nPair w r := Real.rpow_nonneg
    (Finset.sum_nonneg fun u _ => div_nonneg (by positivity) (hw _).le) _
  have hNz : 0 ≤ nPair w z := Real.rpow_nonneg
    (Finset.sum_nonneg fun u _ => div_nonneg (by positivity) (hw _).le) _
  calc Real.sqrt (∑ i, ‖r ⬝ᵥ (B i *ᵥ z)‖ ^ 2)
      ≤ Real.sqrt (4 * Cq * (nPair w r ^ 2 * nPair w z ^ 2)) :=
        Real.sqrt_le_sqrt (hA.trans (mul_le_mul_of_nonneg_left hBd (by positivity)))
    _ = 2 * Real.sqrt Cq * (nPair w r * nPair w z) := by
        rw [show 4 * Cq * (nPair w r ^ 2 * nPair w z ^ 2) =
            (2 * Real.sqrt Cq * (nPair w r * nPair w z)) ^ 2 by
          rw [mul_pow, mul_pow, Real.sq_sqrt hCq]
          ring]
        exact Real.sqrt_sq (by positivity)

/-- The dimension of the paired coordinates is `n = 2l²`. -/
private theorem ht_card : (Fintype.card (Site l ⊕ Site l) : ℝ) = 2 * (l : ℝ) ^ 2 := by
  simp only [Fintype.card_sum, Fintype.card_prod, ZMod.card]
  push_cast
  ring

/-- With `L = 1 + log(en)`, `n = 2l²`: `L ≥ 2` and `log n ≤ L`. -/
private theorem ht_logL :
    2 ≤ 1 + Real.log (Real.exp 1 * (2 * (l : ℝ) ^ 2)) ∧
      Real.log (Fintype.card (Site l ⊕ Site l)) ≤
        1 + Real.log (Real.exp 1 * (2 * (l : ℝ) ^ 2)) := by
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hn : (0 : ℝ) < 2 * (l : ℝ) ^ 2 := by positivity
  rw [Real.log_mul (Real.exp_pos 1).ne' hn.ne', Real.log_exp, ht_card]
  have : 0 ≤ Real.log (2 * (l : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
  constructor <;> linarith

/-- One term of the high-trace drift: for `k + l' = 2p + 2` and `2 ≤ c ≤ min(k, l')`,
`|∑_iTr(Z^kB_iZ^{l'}B_i)| ≤ 4C_q·16K_*R^{c−2}c^{−3/2}∑_α|λ_α|^{2p+2−c}` (covariance majorant,
log convexity on the pairs, and the diagonals of `|Z|^c` bounded through (8.15) [eq-B8-8-331]). -/
private theorem ht_trace_term {K1 R Cq : ℝ} {p : ℕ} {w : Site l → ℝ}
    {Z : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    {B : Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} (hZ : Z.IsHermitian) (hR : 0 < R)
    (hw : ∀ x, 0 < w x) (hCq : 0 ≤ Cq) (hB : PairNoise w Cq B)
    (hm : ∀ v, ∀ j ∈ Finset.Icc 1 p, ((Z ^ (2 * j)) v v).re ≤ Aj K1 w R j v)
    {k l' c : ℕ} (hkl : k + l' = 2 * p + 2) (hc2 : 2 ≤ c) (hck : c ≤ k) (hcl : c ≤ l') :
    ‖(Z ^ k * ∑ i, B i * Z ^ l' * B i).trace‖ ≤ 4 * Cq * (16 * (32 * max 1 K1) * R ^ (c - 2) *
      (c : ℝ) ^ (-(3 / 2 : ℝ))) * ∑ α, |hZ.eigenvalues α| ^ (2 * p + 2 - c) := by
  set U := (hZ.eigenvectorUnitary : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ) with hUdef
  set ev := hZ.eigenvalues with hev
  set μ : Site l → (Site l ⊕ Site l) → ℝ :=
    fun x γ => ‖U (Sum.inl x) γ‖ ^ 2 + ‖U (Sum.inr x) γ‖ ^ 2 with hμ
  set s : ℕ → Site l → ℝ := fun e x => ∑ γ, μ x γ * |ev γ| ^ e with hs
  have hμ0 : ∀ x γ, 0 ≤ μ x γ := fun x γ => by positivity
  have hs0 : ∀ e x, 0 ≤ s e x := fun e x => Finset.sum_nonneg fun γ _ => by
    have := hμ0 x γ
    positivity
  set a : Site l → (Site l ⊕ Site l) → (Site l ⊕ Site l) → ℂ :=
    fun j α β => (star U *ᵥ (B j *ᵥ fun t => U t α)) β with ha
  have hpair : ∀ α β, ∑ j, ‖a j α β‖ ^ 2 ≤ 4 * Cq * ∑ x, μ x β * μ x α / w x := by
    intro α β
    have h := ht_pairA hB (fun t => star (U t β)) (fun t => U t α)
    have e : ∀ j, a j α β = (fun t => star (U t β)) ⬝ᵥ (B j *ᵥ fun t => U t α) := fun j => by
      simp only [ha, mulVec, dotProduct, star_apply]
    simp only [e]
    refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity))
    simp only [norm_star, hμ]
    refine div_le_div_of_nonneg_right ?_ (hw x).le
    nlinarith [sq_nonneg ‖U (Sum.inl x) β‖, sq_nonneg ‖U (Sum.inr x) β‖,
      sq_nonneg ‖U (Sum.inl x) α‖, sq_nonneg ‖U (Sum.inr x) α‖,
      mul_nonneg (sq_nonneg ‖U (Sum.inl x) β‖) (sq_nonneg ‖U (Sum.inl x) α‖),
      mul_nonneg (sq_nonneg ‖U (Sum.inr x) β‖) (sq_nonneg ‖U (Sum.inr x) α‖)]
  have h12 : ‖(Z ^ k * ∑ i, B i * Z ^ l' * B i).trace‖ ≤
      4 * Cq * ∑ x, s k x * s l' x / w x := by
    rw [ht_trace_mul hZ]
    simp only [ht_bilin hZ B hB.1 l']
    calc ‖∑ α, ((ev α ^ k : ℝ) : ℂ) * ∑ j, ∑ β, star (a j α β) * ((ev β ^ l' : ℝ) : ℂ) *
          a j α β‖
        ≤ ∑ α, |ev α| ^ k * ∑ β, |ev β| ^ l' * ∑ j, ‖a j α β‖ ^ 2 := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Finset.sum_comm]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_pow]
          ring
      _ ≤ ∑ α, |ev α| ^ k * ∑ β, |ev β| ^ l' * (4 * Cq * ∑ x, μ x β * μ x α / w x) := by
          refine Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun β _ => mul_le_mul_of_nonneg_left (hpair α β) (by positivity))
            (by positivity)
      _ = ∑ x, ∑ α, ∑ β, 4 * Cq * (μ x α * |ev α| ^ k) * (μ x β * |ev β| ^ l') / w x := by
          simp only [Finset.mul_sum]
          conv_lhs => arg 2; ext α; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun α _ =>
            Finset.sum_congr rfl fun β _ => ?_
          ring
      _ = 4 * Cq * ∑ x, s k x * s l' x / w x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [hs]
          rw [Finset.sum_mul_sum, Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          ring
  have h3 : ∀ x, s k x * s l' x ≤ s c x * s (2 * p + 2 - c) x := fun x =>
    ht_logconv (μ x) (fun γ => |ev γ|) (hμ0 x) (fun γ => abs_nonneg _) hck hcl (by omega)
  set Q := 16 * (32 * max 1 K1) * R ^ (c - 2) * (c : ℝ) ^ (-(3 / 2 : ℝ)) with hQ
  have h4 : ∀ x, s c x ≤ Q * w x := by
    intro x
    have hc : c ∈ Finset.Icc 2 (2 * p) := Finset.mem_Icc.mpr ⟨hc2, by omega⟩
    have h1 := ht_P hZ hR hw hm hc (Sum.inl x)
    have h2 := ht_P hZ hR hw hm hc (Sum.inr x)
    simp only [← hUdef, ← hev] at h1 h2
    have e : s c x = (∑ i, |ev i| ^ c * ‖U (Sum.inl x) i‖ ^ 2) +
        ∑ i, |ev i| ^ c * ‖U (Sum.inr x) i‖ ^ 2 := by
      simp only [hs, hμ, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    have hw1 : w (pairOf (Sum.inl x : Site l ⊕ Site l)) = w x := rfl
    have hw2 : w (pairOf (Sum.inr x : Site l ⊕ Site l)) = w x := rfl
    rw [hw1] at h1
    rw [hw2] at h2
    rw [hQ]
    linarith
  have h5 : ∑ x, s (2 * p + 2 - c) x = ∑ α, |ev α| ^ (2 * p + 2 - c) := by
    simp only [hs, hμ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have h1 := ht_col_one hZ γ
    simp only [← hUdef] at h1
    rw [← Finset.sum_mul, Finset.sum_add_distrib,
      ← Fintype.sum_sum_type (f := fun v => ‖U v γ‖ ^ 2), h1, one_mul]
  have hQ0 : 0 ≤ Q := by
    have : 0 < max 1 K1 := lt_of_lt_of_le one_pos (le_max_left _ _)
    have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) c) (-(3 / 2 : ℝ))
    have := pow_nonneg hR.le (c - 2)
    positivity
  calc ‖(Z ^ k * ∑ i, B i * Z ^ l' * B i).trace‖
      ≤ 4 * Cq * ∑ x, s k x * s l' x / w x := h12
    _ ≤ 4 * Cq * ∑ x, Q * s (2 * p + 2 - c) x := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
        rw [div_le_iff₀ (hw x)]
        calc s k x * s l' x ≤ s c x * s (2 * p + 2 - c) x := h3 x
          _ ≤ (Q * w x) * s (2 * p + 2 - c) x := mul_le_mul_of_nonneg_right (h4 x) (hs0 _ _)
          _ = Q * s (2 * p + 2 - c) x * w x := by ring
    _ = 4 * Cq * Q * ∑ α, |ev α| ^ (2 * p + 2 - c) := by
        rw [← Finset.mul_sum, h5]
        ring

end Paired


/-- The ordinary drift of `m_j(v)` in §8.4.2: with `‖J'‖ ≤ T`,
`|∑_{a+d=2j+1}(Z^aJ'Z^d)_vv| ≤ CR_*T jA_j(v)` (the convolution with (8.15)). -/
theorem highTrace_ordDrift :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (K1 R T : ℝ) (p : ℕ) (w : Site l → ℝ)
      (Z J : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ), Z.IsHermitian → 0 < R → 0 ≤ T →
      (∀ x, 0 < w x) → 1 ≤ p → OpLe2 J T →
      (∀ v, ∀ j ∈ Finset.Icc 1 p, ((Z ^ (2 * j)) v v).re ≤ Aj K1 w R j v) →
      (Z ^ (2 * p)).trace.re ≤ R ^ (2 * p) →
      ∀ v, ∀ j ∈ Finset.Icc 1 p,
        ‖∑ a ∈ Finset.Icc 1 (2 * j), (Z ^ a * J * Z ^ (2 * j + 1 - a)) v v‖ ≤
          C * R * T * j * Aj K1 w R j v := by
  refine ⟨64, by norm_num, ?_⟩
  intro l _ K1 R T p w Z J hZ hR hT hw hp hJ hm hU v j hj
  obtain ⟨hj1, hjp⟩ := Finset.mem_Icc.mp hj
  set Ks := 32 * max 1 K1 with hKs
  set W := w (pairOf v) with hW
  have hKW : 0 ≤ Ks * W := by
    have : 0 < max 1 K1 := lt_of_lt_of_le one_pos (le_max_left _ _)
    have := hw (pairOf v)
    positivity
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have h2 : (2 : ℝ) ^ (3 / 4 : ℝ) * 2 ^ (3 / 4 : ℝ) = 2 ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  have h24 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
    calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 2 ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by rw [Real.rpow_two]; norm_num
  set X := T * (2 ^ (3 / 2 : ℝ) * (Ks * W) * R ^ (2 * j - 1)) with hX
  have hX0 : 0 ≤ X := by positivity
  have hterm : ∀ a ∈ Finset.Icc 1 (2 * j), ‖(Z ^ a * J * Z ^ (2 * j + 1 - a)) v v‖ ≤
      X * ((a : ℝ) ^ (-(3 / 4 : ℝ)) * ((2 * j + 1 - a : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) := by
    intro a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
    have hA := ht_colnorm hZ hR hw hp hm hU v (a := a) (Finset.mem_Icc.mpr ⟨ha1, by omega⟩)
    have hD := ht_colnorm hZ hR hw hp hm hU v (a := 2 * j + 1 - a)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [← hKs, ← hW] at hA hD
    have eR : R ^ (a - 1) * R ^ (2 * j + 1 - a - 1) = R ^ (2 * j - 1) := by
      rw [← pow_add]
      congr 1
      omega
    refine (ht_entry hZ hT hJ a (2 * j + 1 - a) v).trans ?_
    calc T * Real.sqrt (∑ u, ‖(Z ^ a) u v‖ ^ 2) * Real.sqrt (∑ u, ‖(Z ^ (2 * j + 1 - a)) u v‖ ^ 2)
        ≤ T * (2 ^ (3 / 4 : ℝ) * Real.sqrt (Ks * W) * R ^ (a - 1) * (a : ℝ) ^ (-(3 / 4 : ℝ))) *
          (2 ^ (3 / 4 : ℝ) * Real.sqrt (Ks * W) * R ^ (2 * j + 1 - a - 1) *
            ((2 * j + 1 - a : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) := by
          have := Real.sqrt_nonneg (∑ u, ‖(Z ^ (2 * j + 1 - a)) u v‖ ^ 2)
          have := Real.sqrt_nonneg (∑ u, ‖(Z ^ a) u v‖ ^ 2)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hA hT) hD (by positivity)
            (mul_nonneg hT (le_trans (Real.sqrt_nonneg _) hA))
      _ = T * (2 ^ (3 / 4 : ℝ) * 2 ^ (3 / 4 : ℝ)) * (Real.sqrt (Ks * W) * Real.sqrt (Ks * W)) *
          (R ^ (a - 1) * R ^ (2 * j + 1 - a - 1)) *
          ((a : ℝ) ^ (-(3 / 4 : ℝ)) * ((2 * j + 1 - a : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) := by ring
      _ = X * ((a : ℝ) ^ (-(3 / 4 : ℝ)) * ((2 * j + 1 - a : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) := by
          rw [h2, Real.mul_self_sqrt hKW, eR, hX]
          ring
  have hconv := ht_conv (k := 2 * j + 1) (by omega)
  rw [show 2 * j + 1 - 1 = 2 * j by omega] at hconv
  have hk : ((2 * j + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (j : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hj0 (by push_cast; linarith) (by norm_num)
  have hjA : R * j * Aj K1 w R j v = Ks * W * R ^ (2 * j - 1) * (j : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have e1 : (j : ℝ) * (j : ℝ) ^ (-(3 / 2 : ℝ)) = (j : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_one_add' hj0.le (by norm_num)]
      norm_num
    have e2 : R * R ^ (2 * j - 2) = R ^ (2 * j - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [Aj, ← hKs, ← hW, ← e1, ← e2]
    ring
  have hJ0 : 0 ≤ (j : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hj0.le _
  calc ‖∑ a ∈ Finset.Icc 1 (2 * j), (Z ^ a * J * Z ^ (2 * j + 1 - a)) v v‖
      ≤ ∑ a ∈ Finset.Icc 1 (2 * j), X * ((a : ℝ) ^ (-(3 / 4 : ℝ)) *
          ((2 * j + 1 - a : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = X * ∑ a ∈ Finset.Icc 1 (2 * j), (a : ℝ) ^ (-(3 / 4 : ℝ)) *
          ((2 * j + 1 - a : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ X * (16 * (j : ℝ) ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hconv.trans (by linarith)) hX0
    _ ≤ 64 * R * T * j * Aj K1 w R j v := by
        rw [show 64 * R * T * j * Aj K1 w R j v = 64 * T * (R * j * Aj K1 w R j v) by ring, hjA,
          hX]
        have : 0 ≤ T * (Ks * W) * R ^ (2 * j - 1) * (j : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
        nlinarith

/-- The quadratic Itô drift of `m_j(v)` in §8.4.2: the sum over `a, d ≥ 1`, `l' ≥ 2`,
`a + l' + d = 2j + 2` of `(Z^a∑_iB_iZ^{l'}B_iZ^d)_vv` is at most `CK_*jA_j(v)`, by (8.15)
 and (8.16). -/
theorem highTrace_itoDrift (Cq : ℝ) (hCq : 0 < Cq) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (K1 R : ℝ) (p : ℕ) (w : Site l → ℝ)
      (Z : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ)
      (B : Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ), Z.IsHermitian → 0 < R →
      (∀ x, 0 < w x) → 1 ≤ p → PairNoise w Cq B →
      (∀ v, ∀ j ∈ Finset.Icc 1 p, ((Z ^ (2 * j)) v v).re ≤ Aj K1 w R j v) →
      (Z ^ (2 * p)).trace.re ≤ R ^ (2 * p) →
      ∀ v, ∀ j ∈ Finset.Icc 1 p,
        ‖∑ a ∈ Finset.Icc 1 (2 * j), ∑ d ∈ Finset.Icc 1 (2 * j - a),
          (Z ^ a * (∑ i, B i * Z ^ (2 * j + 2 - a - d) * B i) * Z ^ d) v v‖ ≤
          C * (32 * max 1 K1) * j * Aj K1 w R j v := by
  obtain ⟨C0, hC0, hD⟩ := warm_diagDrift Cq hCq
  refine ⟨384 * C0, by positivity, ?_⟩
  intro l _ K1 R p w Z B hZ hR hw hp hB hm hU v j hj
  obtain ⟨hj1, hjp⟩ := Finset.mem_Icc.mp hj
  set Ks := 32 * max 1 K1 with hKs
  set W := w (pairOf v) with hW
  have hKs0 : 0 < Ks := by
    have : 0 < max 1 K1 := lt_of_lt_of_le one_pos (le_max_left _ _)
    positivity
  have hKW : 0 ≤ Ks * W := by
    have := hw (pairOf v)
    positivity
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have h2 : (2 : ℝ) ^ (3 / 4 : ℝ) * 2 ^ (3 / 4 : ℝ) = 2 ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  have h24 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
    calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 2 ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by rw [Real.rpow_two]; norm_num
  set X := 2 ^ (3 / 2 : ℝ) * C0 * Ks * (Ks * W) * R ^ (2 * j - 2) with hX
  have hX0 : 0 ≤ X := by positivity
  set F : ℕ → ℕ → ℝ := fun a d => (a : ℝ) ^ (-(3 / 4 : ℝ)) * (d : ℝ) ^ (-(3 / 4 : ℝ)) *
    ((2 * j + 2 - a - d : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) with hF
  have hterm : ∀ a ∈ Finset.Icc 1 (2 * j), ∀ d ∈ Finset.Icc 1 (2 * j - a),
      ‖(Z ^ a * (∑ i, B i * Z ^ (2 * j + 2 - a - d) * B i) * Z ^ d) v v‖ ≤ X * F a d := by
    intro a ha d hd
    obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hd1, hd2⟩ := Finset.mem_Icc.mp hd
    have hl' : 2 * j + 2 - a - d ∈ Finset.Icc 2 (2 * p) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hop := hD l K1 R p w Z B hZ hR hw hp hB hm hU _ hl'
    rw [← hKs] at hop
    set t := C0 * Ks * R ^ (2 * j + 2 - a - d - 2) *
      ((2 * j + 2 - a - d : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) with ht
    have ht0 : 0 ≤ t := by
      have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (2 * j + 2 - a - d)) (-(3 / 2 : ℝ))
      have := pow_nonneg hR.le (2 * j + 2 - a - d - 2)
      positivity
    have hA := ht_colnorm hZ hR hw hp hm hU v (a := a) (Finset.mem_Icc.mpr ⟨ha1, by omega⟩)
    have hDd := ht_colnorm hZ hR hw hp hm hU v (a := d) (Finset.mem_Icc.mpr ⟨hd1, by omega⟩)
    rw [← hKs, ← hW] at hA hDd
    have eR : R ^ (2 * j + 2 - a - d - 2) * (R ^ (a - 1) * R ^ (d - 1)) = R ^ (2 * j - 2) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    refine (ht_entry hZ ht0 hop a d v).trans ?_
    calc t * Real.sqrt (∑ u, ‖(Z ^ a) u v‖ ^ 2) * Real.sqrt (∑ u, ‖(Z ^ d) u v‖ ^ 2)
        ≤ t * (2 ^ (3 / 4 : ℝ) * Real.sqrt (Ks * W) * R ^ (a - 1) * (a : ℝ) ^ (-(3 / 4 : ℝ))) *
          (2 ^ (3 / 4 : ℝ) * Real.sqrt (Ks * W) * R ^ (d - 1) * (d : ℝ) ^ (-(3 / 4 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA ht0) hDd (Real.sqrt_nonneg _)
            (mul_nonneg ht0 (le_trans (Real.sqrt_nonneg _) hA))
      _ = C0 * Ks * (2 ^ (3 / 4 : ℝ) * 2 ^ (3 / 4 : ℝ)) *
          (Real.sqrt (Ks * W) * Real.sqrt (Ks * W)) *
          (R ^ (2 * j + 2 - a - d - 2) * (R ^ (a - 1) * R ^ (d - 1))) * F a d := by
          rw [ht, hF]
          ring
      _ = X * F a d := by
          rw [h2, Real.mul_self_sqrt hKW, eR, hX]
          ring
  -- the convolution
  have hF0 : ∀ a d, 0 ≤ F a d := fun a d => by
    have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) a) (-(3 / 4 : ℝ))
    have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) d) (-(3 / 4 : ℝ))
    have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (2 * j + 2 - a - d)) (-(3 / 2 : ℝ))
    positivity
  have hsum : ∑ a ∈ Finset.Icc 1 (2 * j), ∑ d ∈ Finset.Icc 1 (2 * j - a), F a d ≤
      96 * (j : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [ht_reindex F (2 * j)]
    have hk : ∀ k ∈ Finset.Icc 2 (2 * j), ∑ a ∈ Finset.Icc 1 (k - 1), F a (k - a) ≤
        16 * ((j : ℝ) ^ (-(1 / 2 : ℝ)) * ((k : ℝ) ^ (-(3 / 2 : ℝ)) +
          ((2 * j + 2 - k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      have e : ∑ a ∈ Finset.Icc 1 (k - 1), F a (k - a) =
          ((2 * j + 2 - k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ∑ a ∈ Finset.Icc 1 (k - 1),
            (a : ℝ) ^ (-(3 / 4 : ℝ)) * ((k - a : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
        rw [hF]
        simp only
        rw [show 2 * j + 2 - a - (k - a) = 2 * j + 2 - k by omega]
        ring
      rw [e]
      have hc := ht_conv hk1
      have hv0 : (0 : ℝ) < ((2 * j + 2 - k : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < 2 * j + 2 - k by omega)
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hsp := ht_split hk0 hv0 hj0 (by
        rw [Nat.cast_sub (by omega)]
        push_cast
        linarith)
      have hv32 := Real.rpow_nonneg hv0.le (-(3 / 2 : ℝ))
      calc ((2 * j + 2 - k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ∑ a ∈ Finset.Icc 1 (k - 1),
            (a : ℝ) ^ (-(3 / 4 : ℝ)) * ((k - a : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))
          ≤ ((2 * j + 2 - k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * (16 * (k : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hc hv32
        _ = 16 * ((k : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 * j + 2 - k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
            ring
        _ ≤ _ := by linarith
    refine (Finset.sum_le_sum hk).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hs1 : ∑ k ∈ Finset.Icc 2 (2 * j), (k : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 :=
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk => by rw [Finset.mem_Icc] at hk ⊢; omega)
        (fun k _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans (ht_sum32 (2 * j))
    have hs2 : ∑ k ∈ Finset.Icc 2 (2 * j), ((2 * j + 2 - k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
      have e := ht_reflect (fun m => (m : ℝ) ^ (-(3 / 2 : ℝ))) 2 (2 * j)
      calc ∑ k ∈ Finset.Icc 2 (2 * j), ((2 * j + 2 - k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
          = ∑ k ∈ Finset.Icc 2 (2 * j), ((2 + 2 * j - k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
            Finset.sum_congr rfl fun k _ => by rw [show 2 * j + 2 - k = 2 + 2 * j - k by omega]
        _ = ∑ k ∈ Finset.Icc 2 (2 * j), (k : ℝ) ^ (-(3 / 2 : ℝ)) := e
        _ ≤ 3 := hs1
    have hJ0 : 0 ≤ (j : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hj0.le _
    nlinarith
  have hjA : (j : ℝ) * Aj K1 w R j v = Ks * W * R ^ (2 * j - 2) * (j : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have e1 : (j : ℝ) * (j : ℝ) ^ (-(3 / 2 : ℝ)) = (j : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_one_add' hj0.le (by norm_num)]
      norm_num
    rw [Aj, ← hKs, ← hW, ← e1]
    ring
  have hJ0 : 0 ≤ (j : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hj0.le _
  calc ‖∑ a ∈ Finset.Icc 1 (2 * j), ∑ d ∈ Finset.Icc 1 (2 * j - a),
        (Z ^ a * (∑ i, B i * Z ^ (2 * j + 2 - a - d) * B i) * Z ^ d) v v‖
      ≤ ∑ a ∈ Finset.Icc 1 (2 * j), ∑ d ∈ Finset.Icc 1 (2 * j - a), X * F a d :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => hterm a ha d hd))
    _ = X * ∑ a ∈ Finset.Icc 1 (2 * j), ∑ d ∈ Finset.Icc 1 (2 * j - a), F a d := by
        simp only [Finset.mul_sum]
    _ ≤ X * (96 * (j : ℝ) ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hsum hX0
    _ ≤ 384 * C0 * Ks * j * Aj K1 w R j v := by
        rw [show 384 * C0 * Ks * j * Aj K1 w R j v = 384 * C0 * Ks * ((j : ℝ) * Aj K1 w R j v) by
          ring, hjA, hX]
        have : 0 ≤ C0 * Ks * (Ks * W) * R ^ (2 * j - 2) * (j : ℝ) ^ (-(1 / 2 : ℝ)) := by
          positivity
        nlinarith

/-- The high-trace drift of §8.4.2: for `(1 + log(en))³ ≤ p` (`n = 2l²`), the quadratic drift
`∑_{a,d ≥ 1, a+d ≤ 2p} Tr(Z^a∑_iB_iZ^{2p+2−a−d}B_iZ^d)` of `U = Tr Z^{2p}` is at most
`CK_*pR_*^{2p}` (log convexity on the pairs and trace Hölder). -/
theorem highTrace_traceDrift (Cq : ℝ) (hCq : 0 < Cq) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (K1 R : ℝ) (p : ℕ) (w : Site l → ℝ)
      (Z : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ)
      (B : Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ), Z.IsHermitian → 0 < R →
      (∀ x, 0 < w x) → (1 + Real.log (Real.exp 1 * (2 * (l : ℝ) ^ 2))) ^ 3 ≤ p →
      PairNoise w Cq B →
      (∀ v, ∀ j ∈ Finset.Icc 1 p, ((Z ^ (2 * j)) v v).re ≤ Aj K1 w R j v) →
      (Z ^ (2 * p)).trace.re ≤ R ^ (2 * p) →
      ‖∑ a ∈ Finset.Icc 1 (2 * p), ∑ d ∈ Finset.Icc 1 (2 * p - a),
        (Z ^ a * (∑ i, B i * Z ^ (2 * p + 2 - a - d) * B i) * Z ^ d).trace‖ ≤
        C * (32 * max 1 K1) * p * R ^ (2 * p) := by
  refine ⟨1024 * Real.exp 1 * Cq, by positivity, ?_⟩
  intro l _ K1 R p w Z B hZ hR hw hL hB hm hU
  obtain ⟨hL2, hn⟩ := ht_logL (l := l)
  set L := 1 + Real.log (Real.exp 1 * (2 * (l : ℝ) ^ 2)) with hLdef
  have hL0 : 0 < L := by linarith
  have hpL : L ≤ p := by
    have h := mul_nonneg (mul_nonneg hL0.le (by linarith : (0 : ℝ) ≤ L - 1))
      (by linarith : (0 : ℝ) ≤ L + 1)
    nlinarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hp : 1 ≤ p := by exact_mod_cast (show (1 : ℝ) ≤ p by linarith)
  set m0 : ℕ := ⌊2 * (p : ℝ) / L⌋₊ + 2 with hm0
  have hm0L : ((m0 - 2 : ℕ) : ℝ) * L ≤ 2 * p := by
    rw [show m0 - 2 = ⌊2 * (p : ℝ) / L⌋₊ by omega]
    have := Nat.floor_le (show 0 ≤ 2 * (p : ℝ) / L by positivity)
    calc (⌊2 * (p : ℝ) / L⌋₊ : ℝ) * L ≤ 2 * (p : ℝ) / L * L :=
          mul_le_mul_of_nonneg_right this hL0.le
      _ = 2 * p := by field_simp
  have hm0p : (m0 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (p : ℝ)⁻¹ := by
    have h1 : 2 * (p : ℝ) / L < m0 := by
      have := Nat.lt_floor_add_one (2 * (p : ℝ) / L)
      rw [hm0]
      push_cast
      linarith
    have h2 : 2 * (p : ℝ) < m0 * L := by rwa [div_lt_iff₀ hL0] at h1
    have h3 : (2 * (p : ℝ)) ^ 3 < ((m0 : ℝ) * L) ^ 3 :=
      pow_lt_pow_left₀ h2 (by positivity) (by norm_num)
    have h4 : (m0 : ℝ) ^ 3 * L ^ 3 ≤ (m0 : ℝ) ^ 3 * p :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    have h5 : 8 * (p : ℝ) ^ 3 < (m0 : ℝ) ^ 3 * p := by nlinarith
    have h6 : (p : ℝ) ^ 2 ≤ (m0 : ℝ) ^ 3 := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_lt_mul_of_pos_right hcon hp0]
    have hm0pos : (0 : ℝ) < m0 := by positivity
    have h7 : (p : ℝ) ≤ (m0 : ℝ) ^ (3 / 2 : ℝ) := by
      have e : ((m0 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (m0 : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm0pos.le]
        norm_num
      exact (pow_le_pow_iff_left₀ hp0.le (by positivity) two_ne_zero).mp (by rw [e]; exact h6)
    rw [Real.rpow_neg hm0pos.le]
    exact inv_anti₀ hp0 h7
  set Ks := 32 * max 1 K1 with hKs
  have hKs0 : 0 < Ks := by
    have : 0 < max 1 K1 := lt_of_lt_of_le one_pos (le_max_left _ _)
    positivity
  set Y := 64 * Real.exp 1 * Cq * Ks * R ^ (2 * p) with hY
  have hY0 : 0 ≤ Y := by positivity
  set G : ℕ → ℝ := fun k => (k : ℝ) ^ (-(3 / 2 : ℝ)) +
    ((2 * p + 2 - k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) + (m0 : ℝ) ^ (-(3 / 2 : ℝ)) with hG
  have hterm : ∀ a ∈ Finset.Icc 1 (2 * p), ∀ d ∈ Finset.Icc 1 (2 * p - a),
      ‖(Z ^ a * (∑ i, B i * Z ^ (2 * p + 2 - a - d) * B i) * Z ^ d).trace‖ ≤ Y * G (a + d) := by
    intro a ha d hd
    obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hd1, hd2⟩ := Finset.mem_Icc.mp hd
    have e : (Z ^ a * (∑ i, B i * Z ^ (2 * p + 2 - a - d) * B i) * Z ^ d).trace =
        (Z ^ (a + d) * ∑ i, B i * Z ^ (2 * p + 2 - (a + d)) * B i).trace := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, ← pow_add, add_comm d a, Nat.sub_sub]
    rw [e]
    set k := a + d with hk
    set c := min (min k (2 * p + 2 - k)) m0 with hc
    have hc2 : 2 ≤ c := by omega
    have hck : c ≤ k := by omega
    have hcl : c ≤ 2 * p + 2 - k := by omega
    have h1 := ht_trace_term hZ hR hw hCq.le hB hm (k := k) (l' := 2 * p + 2 - k) (c := c)
      (by omega) hc2 hck hcl
    have h2 := ht_holder hZ hR hU (d := 2 * p + 2 - c) (by omega) (by omega) hn (by
      rw [show 2 * p - (2 * p + 2 - c) = c - 2 by omega]
      have : c - 2 ≤ m0 - 2 := by omega
      calc ((c - 2 : ℕ) : ℝ) * L ≤ ((m0 - 2 : ℕ) : ℝ) * L :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast this) hL0.le
        _ ≤ 2 * p := hm0L)
    have hcG : (c : ℝ) ^ (-(3 / 2 : ℝ)) ≤ G k := by
      have h0 : ∀ m : ℕ, 0 ≤ (m : ℝ) ^ (-(3 / 2 : ℝ)) := fun m =>
        Real.rpow_nonneg (Nat.cast_nonneg _) _
      have := h0 k
      have := h0 (2 * p + 2 - k)
      have := h0 m0
      rcases (show c = k ∨ c = 2 * p + 2 - k ∨ c = m0 by omega) with h | h | h <;>
        rw [h, hG] <;> simp only <;> linarith
    have hc0 : 0 ≤ (c : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have eR : R ^ (c - 2) * R ^ (2 * p + 2 - c) = R ^ (2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    calc ‖(Z ^ k * ∑ i, B i * Z ^ (2 * p + 2 - k) * B i).trace‖
        ≤ 4 * Cq * (16 * Ks * R ^ (c - 2) * (c : ℝ) ^ (-(3 / 2 : ℝ))) *
          ∑ α, |hZ.eigenvalues α| ^ (2 * p + 2 - c) := h1
      _ ≤ 4 * Cq * (16 * Ks * R ^ (c - 2) * (c : ℝ) ^ (-(3 / 2 : ℝ))) *
          (Real.exp 1 * R ^ (2 * p + 2 - c)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Y * (c : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [hY, ← eR]
          ring
      _ ≤ Y * G k := mul_le_mul_of_nonneg_left hcG hY0
  have hG0 : ∀ k, 0 ≤ G k := fun k => by
    have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) k) (-(3 / 2 : ℝ))
    have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (2 * p + 2 - k)) (-(3 / 2 : ℝ))
    have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) m0) (-(3 / 2 : ℝ))
    simp only [hG]
    positivity
  have hsum : ∑ a ∈ Finset.Icc 1 (2 * p), ∑ d ∈ Finset.Icc 1 (2 * p - a), G (a + d) ≤
      16 * p := by
    rw [ht_reindex (fun a d => G (a + d)) (2 * p)]
    have hk : ∀ k ∈ Finset.Icc 2 (2 * p), ∑ a ∈ Finset.Icc 1 (k - 1), G (a + (k - a)) ≤
        2 * p * G k := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      have e : ∑ a ∈ Finset.Icc 1 (k - 1), G (a + (k - a)) = ∑ a ∈ Finset.Icc 1 (k - 1), G k :=
        Finset.sum_congr rfl fun a ha => by
          rw [Finset.mem_Icc] at ha
          rw [show a + (k - a) = k by omega]
      rw [e, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hG0 k)
      have : ((k - 1 + 1 - 1 : ℕ) : ℝ) ≤ 2 * p := by
        have : k - 1 + 1 - 1 ≤ 2 * p := by omega
        exact_mod_cast this
      exact this
    refine (Finset.sum_le_sum hk).trans ?_
    rw [← Finset.mul_sum]
    simp only [hG, Finset.sum_add_distrib]
    have hs1 : ∑ k ∈ Finset.Icc 2 (2 * p), (k : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 :=
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk => by rw [Finset.mem_Icc] at hk ⊢; omega)
        (fun k _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans (ht_sum32 (2 * p))
    have hs2 : ∑ k ∈ Finset.Icc 2 (2 * p), ((2 * p + 2 - k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
      have e := ht_reflect (fun m => (m : ℝ) ^ (-(3 / 2 : ℝ))) 2 (2 * p)
      calc ∑ k ∈ Finset.Icc 2 (2 * p), ((2 * p + 2 - k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
          = ∑ k ∈ Finset.Icc 2 (2 * p), ((2 + 2 * p - k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
            Finset.sum_congr rfl fun k _ => by rw [show 2 * p + 2 - k = 2 + 2 * p - k by omega]
        _ = ∑ k ∈ Finset.Icc 2 (2 * p), (k : ℝ) ^ (-(3 / 2 : ℝ)) := e
        _ ≤ 3 := hs1
    have hs3 : ∑ k ∈ Finset.Icc 2 (2 * p), (m0 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hc : ((2 * p + 1 - 2 : ℕ) : ℝ) ≤ 2 * p := by
        have : 2 * p + 1 - 2 ≤ 2 * p := by omega
        exact_mod_cast this
      calc ((2 * p + 1 - 2 : ℕ) : ℝ) * (m0 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 * p * (p : ℝ)⁻¹ :=
            mul_le_mul hc hm0p (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
        _ = 2 := by field_simp
    nlinarith
  calc ‖∑ a ∈ Finset.Icc 1 (2 * p), ∑ d ∈ Finset.Icc 1 (2 * p - a),
        (Z ^ a * (∑ i, B i * Z ^ (2 * p + 2 - a - d) * B i) * Z ^ d).trace‖
      ≤ ∑ a ∈ Finset.Icc 1 (2 * p), ∑ d ∈ Finset.Icc 1 (2 * p - a), Y * G (a + d) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => hterm a ha d hd))
    _ = Y * ∑ a ∈ Finset.Icc 1 (2 * p), ∑ d ∈ Finset.Icc 1 (2 * p - a), G (a + d) := by
        simp only [Finset.mul_sum]
    _ ≤ Y * (16 * p) := mul_le_mul_of_nonneg_left hsum hY0
    _ = 1024 * Real.exp 1 * Cq * Ks * p * R ^ (2 * p) := by
        rw [hY]
        ring

/-- The ordinary drift of `U = Tr Z^{2p}` in §8.4.2: with `‖J'‖ ≤ T`,
`|∑_{a=1}^{2p}Tr(Z^aJ'Z^{2p+1−a})| ≤ 2pTR_*^{2p+1}`. -/
theorem highTrace_traceOrd (l : ℕ) [NeZero l] (R T : ℝ) (p : ℕ)
    (Z J : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ) (hZ : Z.IsHermitian) (hR : 0 < R)
    (hT : 0 ≤ T) (hJ : OpLe2 J T) (hU : (Z ^ (2 * p)).trace.re ≤ R ^ (2 * p)) :
    ‖∑ a ∈ Finset.Icc 1 (2 * p), (Z ^ a * J * Z ^ (2 * p + 1 - a)).trace‖ ≤
      2 * p * T * R ^ (2 * p + 1) := by
  rcases Nat.eq_zero_or_pos p with h0 | hp
  · subst h0
    simp
  have hterm : ∀ a ∈ Finset.Icc 1 (2 * p),
      (Z ^ a * J * Z ^ (2 * p + 1 - a)).trace = (Z ^ (2 * p + 1) * J).trace := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    rw [trace_mul_comm, ← Matrix.mul_assoc, ← pow_add, show 2 * p + 1 - a + a = 2 * p + 1 by omega]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, norm_mul,
    show 2 * p + 1 - 1 = 2 * p by omega]
  have hc : ‖((2 * p : ℕ) : ℂ)‖ = 2 * p := by
    rw [Complex.norm_natCast]
    push_cast
    ring
  rw [hc, mul_assoc (2 * (p : ℝ)) T]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ 2 * (p : ℝ))
  set U := (hZ.eigenvectorUnitary : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ) with hUdef
  have hu : ∀ i, ‖star (fun s => U s i) ⬝ᵥ (J *ᵥ fun s => U s i)‖ ≤ T := by
    intro i
    have h1 := ht_cs (star fun s => U s i) (J *ᵥ fun s => U s i)
    have h2 := ht_opLe_sqrt hT hJ (fun s => U s i)
    have h3 := ht_col_one hZ i
    simp only [← hUdef] at h3
    have e : ∑ s, ‖(star fun s => U s i) s‖ ^ 2 = 1 := by
      simp only [Pi.star_apply, norm_star]
      exact h3
    rw [e, Real.sqrt_one, one_mul] at h1
    rw [h3, Real.sqrt_one, mul_one] at h2
    exact h1.trans h2
  rw [ht_trace_mul hZ]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ i, |hZ.eigenvalues i| ^ (2 * p + 1) ≤ R * hZ.eigenvalues i ^ (2 * p) := by
    intro i
    have h1 := ht_eig_le hZ hR.le hp hU i
    rw [pow_succ', show hZ.eigenvalues i ^ (2 * p) = |hZ.eigenvalues i| ^ (2 * p) by
      rw [pow_mul, pow_mul, sq_abs]]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  calc ∑ i, ‖((hZ.eigenvalues i ^ (2 * p + 1) : ℝ) : ℂ) *
        (star (fun s => U s i) ⬝ᵥ (J *ᵥ fun s => U s i))‖
      ≤ ∑ i, R * hZ.eigenvalues i ^ (2 * p) * T := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow]
        exact mul_le_mul (hb i) (hu i) (norm_nonneg _) (by
          have := hb i
          have : 0 ≤ |hZ.eigenvalues i| ^ (2 * p + 1) := by positivity
          linarith)
    _ = T * R * ((Z ^ (2 * p)).trace.re) := by
        rw [ht_trace hZ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ ≤ T * R * R ^ (2 * p) := mul_le_mul_of_nonneg_left hU (by positivity)
    _ = T * R ^ (2 * p + 1) := by ring

/-- The trace noise of §8.4.2: for `(1 + log(en))³ ≤ p` and `R_* ≥ 4L₁`, the noise of
`U = Tr Z^{2p}`, `∑_{a=1}^{2p}Tr(Z^aB_iZ^{2p+1−a})` in the direction `i`, has `ℓ²` norm over `i`
at most `C_*pσ²R_*^{2p}`. -/
theorem highTrace_traceNoise (Cq K1 Cs L1 : ℝ) (hCq : 0 < Cq) (hL1 : 0 < L1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (R σ : ℝ) (p : ℕ) (w : Site l → ℝ)
      (Z : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ)
      (B : Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ), Z.IsHermitian →
      4 * L1 ≤ R → 0 < σ → (∀ x, 0 < w x) →
      (1 + Real.log (Real.exp 1 * (2 * (l : ℝ) ^ 2))) ^ 3 ≤ p →
      PairNoise w Cq B → PairCols K1 Cs σ w Z →
      (∀ v, ∀ j ∈ Finset.Icc 1 p, ((Z ^ (2 * j)) v v).re ≤ Aj K1 w R j v) →
      (Z ^ (2 * p)).trace.re ≤ R ^ (2 * p) →
      Real.sqrt (∑ i, ‖∑ a ∈ Finset.Icc 1 (2 * p), (Z ^ a * B i * Z ^ (2 * p + 1 - a)).trace‖ ^ 2) ≤
        C * σ ^ 2 * p * R ^ (2 * p) := by
  set Cp := max Cs 0 with hCp
  have hCp0 : 0 ≤ Cp := le_max_right _ _
  refine ⟨Real.exp 1 * Real.sqrt Cq * Cp ^ 2 / L1 + 1, by positivity, ?_⟩
  intro l _ R σ p w Z B hZ hR4 hσ hw hL hB hC hm hU
  have hR : 0 < R := by linarith
  obtain ⟨hL2, hn⟩ := ht_logL (l := l)
  set L := 1 + Real.log (Real.exp 1 * (2 * (l : ℝ) ^ 2)) with hLdef
  have hL0 : 0 < L := by linarith
  have hpL : L ≤ p := by
    have h := mul_nonneg (mul_nonneg hL0.le (by linarith : (0 : ℝ) ≤ L - 1))
      (by linarith : (0 : ℝ) ≤ L + 1)
    nlinarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hp : 1 ≤ p := by exact_mod_cast (show (1 : ℝ) ≤ p by linarith)
  set U := (hZ.eigenvectorUnitary : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ) with hUdef
  set ev := hZ.eigenvalues with hev
  set z : (Site l ⊕ Site l) → (Site l ⊕ Site l) → ℂ := fun α => Z *ᵥ fun s => U s α with hz
  -- each coefficient is `2p Tr(Z^{2p+1}B_i)`, written in the eigenbasis
  have hcoef : ∀ i, ∑ a ∈ Finset.Icc 1 (2 * p), (Z ^ a * B i * Z ^ (2 * p + 1 - a)).trace =
      ∑ α, ((2 * p : ℕ) : ℂ) * ((ev α ^ (2 * p - 1) : ℝ) : ℂ) *
        (star (z α) ⬝ᵥ (B i *ᵥ z α)) := by
    intro i
    have hterm : ∀ a ∈ Finset.Icc 1 (2 * p),
        (Z ^ a * B i * Z ^ (2 * p + 1 - a)).trace = (Z ^ (2 * p + 1) * B i).trace := by
      intro a ha
      rw [Finset.mem_Icc] at ha
      rw [trace_mul_comm, ← Matrix.mul_assoc, ← pow_add,
        show 2 * p + 1 - a + a = 2 * p + 1 by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      show 2 * p + 1 - 1 = 2 * p by omega, ht_trace_mul hZ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hzα : z α = fun s => (ev α : ℂ) * U s α := by
      rw [hz]
      exact ht_eigvec hZ α
    rw [hzα]
    have e : star (fun s => (ev α : ℂ) * U s α) ⬝ᵥ (B i *ᵥ fun s => (ev α : ℂ) * U s α) =
        ((ev α ^ 2 : ℝ) : ℂ) * (star (fun s => U s α) ⬝ᵥ (B i *ᵥ fun s => U s α)) := by
      simp only [dotProduct, mulVec, Pi.star_apply, star_mul', Complex.star_def,
        Complex.conj_ofReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      push_cast
      ring
    rw [e, show 2 * p + 1 = (2 * p - 1) + 2 by omega, pow_add]
    push_cast
    ring
  -- the column bound `𝔫(Zu_α) ≤ C_*σ`
  have hnz : ∀ α, nPair w (z α) ≤ Cp * σ := by
    intro α
    have h := hC.2.2 (fun s => U s α)
    have h1 := ht_col_one hZ α
    simp only [← hUdef] at h1
    rw [h1, Real.sqrt_one, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hσ.le)
  have hnstar : ∀ α, nPair w (star (z α)) = nPair w (z α) := by
    intro α
    simp only [nPair, Pi.star_apply, norm_star]
  have hN0 : ∀ α, 0 ≤ nPair w (z α) := fun α => Real.rpow_nonneg
    (Finset.sum_nonneg fun u _ => div_nonneg (by positivity) (hw _).le) _
  have hrow : ∀ α, Real.sqrt (∑ i, ‖((2 * p : ℕ) : ℂ) * ((ev α ^ (2 * p - 1) : ℝ) : ℂ) *
      (star (z α) ⬝ᵥ (B i *ᵥ z α))‖ ^ 2) ≤
      2 * p * |ev α| ^ (2 * p - 1) * (2 * Real.sqrt Cq * (Cp * σ) ^ 2) := by
    intro α
    have hc : ∀ i, ‖((2 * p : ℕ) : ℂ) * ((ev α ^ (2 * p - 1) : ℝ) : ℂ) *
        (star (z α) ⬝ᵥ (B i *ᵥ z α))‖ ^ 2 =
        (2 * p * |ev α| ^ (2 * p - 1)) ^ 2 * ‖star (z α) ⬝ᵥ (B i *ᵥ z α)‖ ^ 2 := fun i => by
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_pow]
      push_cast
      ring
    simp only [hc]
    rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h := ht_noise_pair hCq.le hB hw (star (z α)) (z α)
    rw [hnstar] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [sq]
    exact mul_le_mul (hnz α) (hnz α) (hN0 α) (by positivity)
  have hhold := ht_holder hZ hR hU (d := 2 * p - 1) (by omega) (by omega) hn (by
    rw [show 2 * p - (2 * p - 1) = 1 by omega]
    push_cast
    linarith)
  have hR1 : 4 * L1 * R ^ (2 * p - 1) ≤ R ^ (2 * p) := by
    rw [show 2 * p = 2 * p - 1 + 1 by omega, pow_succ]
    rw [show 2 * p - 1 + 1 - 1 = 2 * p - 1 by omega]
    nlinarith [pow_nonneg hR.le (2 * p - 1)]
  calc Real.sqrt (∑ i, ‖∑ a ∈ Finset.Icc 1 (2 * p), (Z ^ a * B i * Z ^ (2 * p + 1 - a)).trace‖ ^ 2)
      = Real.sqrt (∑ i, ‖∑ α, ((2 * p : ℕ) : ℂ) * ((ev α ^ (2 * p - 1) : ℝ) : ℂ) *
          (star (z α) ⬝ᵥ (B i *ᵥ z α))‖ ^ 2) := by simp only [hcoef]
    _ ≤ ∑ α, Real.sqrt (∑ i, ‖((2 * p : ℕ) : ℂ) * ((ev α ^ (2 * p - 1) : ℝ) : ℂ) *
          (star (z α) ⬝ᵥ (B i *ᵥ z α))‖ ^ 2) :=
        ht_minkowski Finset.univ (fun α i => ((2 * p : ℕ) : ℂ) * ((ev α ^ (2 * p - 1) : ℝ) : ℂ) *
          (star (z α) ⬝ᵥ (B i *ᵥ z α)))
    _ ≤ ∑ α, 2 * p * |ev α| ^ (2 * p - 1) * (2 * Real.sqrt Cq * (Cp * σ) ^ 2) :=
        Finset.sum_le_sum fun α _ => hrow α
    _ = 4 * p * Real.sqrt Cq * Cp ^ 2 * σ ^ 2 * ∑ α, |ev α| ^ (2 * p - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        ring
    _ ≤ 4 * p * Real.sqrt Cq * Cp ^ 2 * σ ^ 2 * (Real.exp 1 * R ^ (2 * p - 1)) :=
        mul_le_mul_of_nonneg_left hhold (by positivity)
    _ = Real.exp 1 * Real.sqrt Cq * Cp ^ 2 / L1 * σ ^ 2 * p * (4 * L1 * R ^ (2 * p - 1)) := by
        field_simp
    _ ≤ Real.exp 1 * Real.sqrt Cq * Cp ^ 2 / L1 * σ ^ 2 * p * R ^ (2 * p) :=
        mul_le_mul_of_nonneg_left hR1 (by positivity)
    _ ≤ (Real.exp 1 * Real.sqrt Cq * Cp ^ 2 / L1 + 1) * σ ^ 2 * p * R ^ (2 * p) := by
        have : 0 ≤ σ ^ 2 * p * R ^ (2 * p) := by positivity
        nlinarith


end Anderson2D.Warm
