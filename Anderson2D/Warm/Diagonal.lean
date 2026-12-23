module

public import Anderson2D.Warm.Inverse
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Diagonal powers on paired coordinates

The Hermitian dilation, the paired coordinates and their norm, the barriers (8.14), the noise
and column hypotheses of §8.4.2, the covariance majorant (8.12), the extraction (8.15) and the
bounds (8.16)–(8.17).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace Anderson2D.Warm

variable {l : ℕ} [NeZero l]

/-- The Hermitian dilation `[[0, T], [T*, 0]]` of §8.4.1. -/
def dil (T : Matrix (Site l) (Site l) ℂ) : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ :=
  fromBlocks 0 T Tᴴ 0

/-- The pair `x(v)` of a paired coordinate. -/
def pairOf : Site l ⊕ Site l → Site l := Sum.elim id id

/-- `𝔫(u)⁴ = ∑_v |u_v|⁴/w_{x(v)}` of §8.4.2. -/
def nPair (w : Site l → ℝ) (u : Site l ⊕ Site l → ℂ) : ℝ :=
  (∑ v, ‖u v‖ ^ 4 / w (pairOf v)) ^ (1 / 4 : ℝ)

/-- `‖M‖_{2→2} ≤ t` on the paired coordinates. -/
def OpLe2 (M : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ) (t : ℝ) : Prop :=
  ∀ x, ∑ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ t ^ 2 * ∑ a, ‖x a‖ ^ 2

/-- `A_j(v) = K_*w_xR_*^{2j−2}j^{−3/2}`, `K_* = 32max(1, K₁)` of (8.14). -/
def Aj (K1 : ℝ) (w : Site l → ℝ) (R : ℝ) (j : ℕ) (v : Site l ⊕ Site l) : ℝ :=
  32 * max 1 K1 * w (pairOf v) * R ^ (2 * j - 2) * (j : ℝ) ^ (-(3 / 2 : ℝ))

/-- The barriers (8.14): `m_j(v) ≤ A_j(v)` for `1 ≤ j ≤ p` and
`Tr Z^{2p} ≤ R_*^{2p}`, each ratio strictly below one. -/
def Barriers (K1 : ℝ) (w : Site l → ℝ) (R : ℝ) (p : ℕ)
    (Z : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ) : Prop :=
  (∀ v, ∀ j ∈ Finset.Icc 1 p, ((Z ^ (2 * j)) v v).re < Aj K1 w R j v) ∧
    (Z ^ (2 * p)).trace.re < R ^ (2 * p)

/-- The noise hypotheses of §8.4.2 on the paired coordinates: each `B_j` is
self-adjoint with zero diagonal blocks and acts on the pairs by two conjugate entries, and the
real and imaginary covariances are at most `C_q[1/w]`. -/
def PairNoise (w : Site l → ℝ) (Cq : ℝ)
    (B : Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ) : Prop :=
  (∀ j, (B j).IsHermitian) ∧
    (∀ j v v', B j v v' ≠ 0 → pairOf v = pairOf v' ∧ v ≠ v') ∧
    (∀ θ : Site l → ℝ, ∑ j, (∑ x, θ x * (B j (Sum.inr x) (Sum.inl x)).re) ^ 2 ≤
      Cq * ∑ x, θ x ^ 2 / w x) ∧
    ∀ θ : Site l → ℝ, ∑ j, (∑ x, θ x * (B j (Sum.inr x) (Sum.inl x)).im) ^ 2 ≤
      Cq * ∑ x, θ x ^ 2 / w x

/-- The column and operator hypotheses of §8.4.2: `‖Ze_v‖² ≤ K₁w_x`,
`𝔫(Ze_v) ≤ C_*σ√w_x`, `𝔫(Zu) ≤ C_*σ‖u‖`. -/
def PairCols (K1 Cs σ : ℝ) (w : Site l → ℝ)
    (Z : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ) : Prop :=
  (∀ v, ∑ u, ‖Z u v‖ ^ 2 ≤ K1 * w (pairOf v)) ∧
    (∀ v, nPair w (fun u => Z u v) ≤ Cs * σ * Real.sqrt (w (pairOf v))) ∧
    ∀ u, nPair w (Z *ᵥ u) ≤ Cs * σ * Real.sqrt (∑ v, ‖u v‖ ^ 2)

/-! ### Elementary inequalities -/

/-- Weighted Cauchy–Schwarz: `|∑ r h|² ≤ (∑ |r|²/c)(∑ c|h|²)`. -/
private theorem diag_cs {ι : Type*} [Fintype ι] {c : ι → ℝ} (hc : ∀ a, 0 < c a)
    (r h : ι → ℂ) :
    ‖∑ b, r b * h b‖ ^ 2 ≤ (∑ b, ‖r b‖ ^ 2 / c b) * ∑ b, c b * ‖h b‖ ^ 2 := by
  have h1 : ‖∑ b, r b * h b‖ ≤
      ∑ b, (‖r b‖ / Real.sqrt (c b)) * (Real.sqrt (c b) * ‖h b‖) := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
    have := Real.sqrt_pos.mpr (hc b)
    rw [norm_mul]
    field_simp
  calc ‖∑ b, r b * h b‖ ^ 2
      ≤ (∑ b, (‖r b‖ / Real.sqrt (c b)) * (Real.sqrt (c b) * ‖h b‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ b, (‖r b‖ / Real.sqrt (c b)) ^ 2) * ∑ b, (Real.sqrt (c b) * ‖h b‖) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by
        congr 1 <;> refine Finset.sum_congr rfl fun b _ => ?_
        · rw [div_pow, Real.sq_sqrt (hc b).le]
        · rw [mul_pow, Real.sq_sqrt (hc b).le]

/-- A row functional bounded on `L²(c)` has `∑ |r|²/c ≤ K`. -/
private theorem diag_dual {ι : Type*} [Fintype ι] {c : ι → ℝ} (hc : ∀ a, 0 < c a)
    (r : ι → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ g : ι → ℂ, ‖∑ b, r b * g b‖ ^ 2 ≤ K * ∑ b, c b * ‖g b‖ ^ 2) :
    ∑ b, ‖r b‖ ^ 2 / c b ≤ K := by
  set R := ∑ b, ‖r b‖ ^ 2 / c b with hRdef
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun b _ => div_nonneg (sq_nonneg _) (hc b).le
  have e1 : ∑ b, r b * (star (r b) / ((c b : ℝ) : ℂ)) = ((R : ℝ) : ℂ) := by
    rw [hRdef]
    push_cast
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_div_assoc', Complex.star_def, Complex.mul_conj']
  have e2 : ∑ b, c b * ‖star (r b) / ((c b : ℝ) : ℂ)‖ ^ 2 = R := by
    refine Finset.sum_congr rfl fun b _ => ?_
    have := (hc b).ne'
    rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hc b)]
    field_simp
  have h1 := h (fun b => star (r b) / ((c b : ℝ) : ℂ))
  rw [e1, e2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR0] at h1
  rcases hR0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact hK
  · nlinarith

/-- Cauchy–Schwarz for a double sum with weights `μ ≥ 0`. -/
private theorem diag_cs2 {ι κ : Type*} [Fintype ι] [Fintype κ] (μ p q : ι → κ → ℝ)
    (hμ : ∀ i k, 0 ≤ μ i k) :
    ∑ i, ∑ k, μ i k * p i k * q i k ≤
      Real.sqrt (∑ i, ∑ k, μ i k * p i k ^ 2) * Real.sqrt (∑ i, ∑ k, μ i k * q i k ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (ι × κ))
    (fun x => Real.sqrt (μ x.1 x.2) * p x.1 x.2) (fun x => Real.sqrt (μ x.1 x.2) * q x.1 x.2)
  simp only [mul_pow, Real.sq_sqrt (hμ _ _)] at h
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => ?_) h
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (hμ _ _), mul_assoc]

/-- The triangle inequality for `(∑ |·|²)^{1/2}` over a finite family. -/
private theorem diag_minkowski {ι κ : Type*} [Fintype ι] (s : Finset κ) (f : κ → ι → ℂ) :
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

/-- `y^{−3/2} ≤ c²x^{−3/2}` when `0 < x ≤ cy` and `c ≥ 1`. -/
private theorem diag_rpow_le {x y c : ℝ} (hx : 0 < x) (hc : 1 ≤ c) (h : x ≤ c * y) :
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

/-- `(x^r)² = x^{2r}` for `x ≥ 0`. -/
private theorem diag_rpow_sq {x : ℝ} (hx : 0 ≤ x) (r : ℝ) : (x ^ r) ^ 2 = x ^ (r * 2) := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

/-- `∑_{m ≤ n} m^{−3/4} ≤ 4n^{1/4}` (the term `m = 0` is `0`). -/
private theorem diag_sum_rpow (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (m : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  induction n with
  | zero => simp [Real.zero_rpow (show (-(3 / 4 : ℝ)) ≠ 0 by norm_num)]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    -- `n^{1/4}(n+1)^{3/4} ≤ n + 3/4`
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

/-! ### Spectral calculus of a Hermitian matrix -/

section Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Zⁿ = UΛⁿU*` for a Hermitian `Z = UΛU*`. -/
private theorem diag_pow_eq {Z : Matrix ι ι ℂ} (hZ : Z.IsHermitian) (n : ℕ) :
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
private theorem diag_col_one {Z : Matrix ι ι ℂ} (hZ : Z.IsHermitian) (i : ι) :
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
private theorem diag_re {Z : Matrix ι ι ℂ} (hZ : Z.IsHermitian) (n : ℕ) (v : ι) :
    ((Z ^ n) v v).re = ∑ i, hZ.eigenvalues i ^ n *
      ‖(hZ.eigenvectorUnitary : Matrix ι ι ℂ) v i‖ ^ 2 := by
  rw [diag_pow_eq hZ n, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_diagonal, star_apply, mul_right_comm, Complex.star_def, Complex.mul_conj']
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- `Re Tr Zⁿ = ∑_i λ_iⁿ`. -/
private theorem diag_trace {Z : Matrix ι ι ℂ} (hZ : Z.IsHermitian) (n : ℕ) :
    (Z ^ n).trace.re = ∑ i, hZ.eigenvalues i ^ n := by
  rw [trace, Complex.re_sum]
  simp only [diag_apply, diag_re hZ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, diag_col_one hZ, mul_one]

/-- `Re (Z^{2k})_vv = ∑_u |(Z^k)_uv|²` for a Hermitian `Z`. -/
private theorem diag_sq {Z : Matrix ι ι ℂ} (hZ : Z.IsHermitian) (k : ℕ) (v : ι) :
    ((Z ^ (2 * k)) v v).re = ∑ u, ‖(Z ^ k) u v‖ ^ 2 := by
  rw [two_mul, pow_add, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← (hZ.pow k).apply v u, Complex.star_def, Complex.conj_mul']
  norm_cast

/-- Under `Re Tr Z^{2p} ≤ R^{2p}`, every eigenvalue has `λ² ≤ R²`. -/
private theorem diag_eig_le {Z : Matrix ι ι ℂ} (hZ : Z.IsHermitian) {R : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hU : (Z ^ (2 * p)).trace.re ≤ R ^ (2 * p)) (i : ι) :
    hZ.eigenvalues i ^ 2 ≤ R ^ 2 := by
  rw [diag_trace hZ] at hU
  have h1 : hZ.eigenvalues i ^ (2 * p) ≤ R ^ (2 * p) := by
    refine le_trans ?_ hU
    exact Finset.single_le_sum (f := fun i => hZ.eigenvalues i ^ (2 * p))
      (fun j _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _) (Finset.mem_univ i)
  rw [pow_mul, pow_mul] at h1
  exact (pow_le_pow_iff_left₀ (sq_nonneg _) (sq_nonneg _) (by omega)).mp h1

end Spectral

omit [NeZero l] in
/-- `A_j(v) ≥ 0` for `w > 0` and `R ≥ 0`. -/
private theorem Aj_nonneg (K1 : ℝ) {w : Site l → ℝ} (hw : ∀ x, 0 < w x) {R : ℝ} (hR : 0 ≤ R)
    (j : ℕ) (v : Site l ⊕ Site l) : 0 ≤ Aj K1 w R j v := by
  unfold Aj
  have : 0 < max 1 K1 := lt_of_lt_of_le one_pos (le_max_left _ _)
  have := hw (pairOf v)
  have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) j) (-(3 / 2 : ℝ))
  positivity

/-- (8.15): from (8.14),
`m_a(v) ≤ 2^{3/2}K_*w_xR_*^{2a−2}a^{−3/2}` for `1 ≤ a ≤ 2p`. -/
theorem warm_extract (K1 R : ℝ) (p : ℕ) (w : Site l → ℝ)
    (Z : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ) (hZ : Z.IsHermitian) (hR : 0 < R)
    (hw : ∀ x, 0 < w x) (hp : 1 ≤ p)
    (hm : ∀ v, ∀ j ∈ Finset.Icc 1 p, ((Z ^ (2 * j)) v v).re ≤ Aj K1 w R j v)
    (hU : (Z ^ (2 * p)).trace.re ≤ R ^ (2 * p)) :
    ∀ v, ∀ a ∈ Finset.Icc 1 (2 * p), ((Z ^ (2 * a)) v v).re ≤ 2 ^ (3 / 2 : ℝ) * Aj K1 w R a v := by
  intro v a ha
  obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
  have h2 : (1 : ℝ) ≤ 2 ^ (3 / 2 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  by_cases hap : a ≤ p
  · exact (hm v a (Finset.mem_Icc.mpr ⟨ha1, hap⟩)).trans
      (le_mul_of_one_le_left (Aj_nonneg K1 hw hR.le a v) h2)
  push Not at hap
  have hmp := hm v p (Finset.mem_Icc.mpr ⟨hp, le_rfl⟩)
  -- `m_a ≤ R^{2(a−p)} m_p`
  have key : ((Z ^ (2 * a)) v v).re ≤ R ^ (2 * (a - p)) * ((Z ^ (2 * p)) v v).re := by
    rw [diag_re hZ, diag_re hZ, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have e : hZ.eigenvalues i ^ (2 * a) =
        hZ.eigenvalues i ^ (2 * p) * (hZ.eigenvalues i ^ 2) ^ (a - p) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have hl : (hZ.eigenvalues i ^ 2) ^ (a - p) ≤ (R ^ 2) ^ (a - p) :=
      pow_le_pow_left₀ (sq_nonneg _) (diag_eig_le hZ hp hU i) _
    have h0 : 0 ≤ hZ.eigenvalues i ^ (2 * p) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    rw [e, pow_mul R]
    have := mul_le_mul_of_nonneg_left hl h0
    have hn := sq_nonneg ‖(hZ.eigenvectorUnitary : Matrix _ _ ℂ) v i‖
    nlinarith
  have hpa : (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 ^ (3 / 2 : ℝ) * (a : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have hle : (a : ℝ) / 2 ≤ p := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      exact_mod_cast (show a ≤ p * 2 by omega)
    calc (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ((a : ℝ) / 2) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num)
      _ = 2 ^ (3 / 2 : ℝ) * (a : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [Real.div_rpow ha0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            div_inv_eq_mul, mul_comm]
  have hRp : R ^ (2 * (a - p)) * R ^ (2 * p - 2) = R ^ (2 * a - 2) := by
    rw [← pow_add]
    congr 1
    omega
  have hK : 0 ≤ 32 * max 1 K1 * w (pairOf v) := by
    have : 0 < max 1 K1 := lt_of_lt_of_le one_pos (le_max_left _ _)
    have := hw (pairOf v)
    positivity
  have hRpos : 0 ≤ R ^ (2 * (a - p)) := pow_nonneg hR.le _
  calc ((Z ^ (2 * a)) v v).re ≤ R ^ (2 * (a - p)) * ((Z ^ (2 * p)) v v).re := key
    _ ≤ R ^ (2 * (a - p)) * Aj K1 w R p v := mul_le_mul_of_nonneg_left hmp hRpos
    _ = 32 * max 1 K1 * w (pairOf v) * R ^ (2 * a - 2) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [Aj, ← hRp]
        ring
    _ ≤ 32 * max 1 K1 * w (pairOf v) * R ^ (2 * a - 2) *
          (2 ^ (3 / 2 : ℝ) * (a : ℝ) ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hpa (mul_nonneg hK (pow_nonneg hR.le _))
    _ = 2 ^ (3 / 2 : ℝ) * Aj K1 w R a v := by
        rw [Aj]
        ring

/-! ### The covariance majorant (8.12) -/

/-- (8.12), the covariance majorant of the noise block: with `D₀ = R_tR_i⁻¹` and
`‖(I − 𝒬)⁻¹‖_{L²(c_t)} ≤ C₀`, the real and imaginary covariances of the diagonal entries
`D₀²ξ` are at most `C₀²[1/(Nc_i)]`. -/
theorem warm_noiseCov (C₀ : ℝ) (hC₀ : 1 ≤ C₀) (di dt : RespData l) (i t : ℝ) (hit : i ≤ t)
    (hβ : 0 < di.β) (hβt : dt.β = di.β * Real.exp (-(t - i))) (hm : dt.m = di.m)
    (hm0 : 0 < di.m) (hyi : ∀ x, 0 < di.y x) (hyt : ∀ x, 0 < dt.y x) (hinv : InvBound dt C₀) :
    (∀ θ : Site l → ℝ, ∑ j, (∑ x, θ x *
        ((dt.β * dt.y x / (di.β * di.y x) : ℝ) * dt.ξ j x).re) ^ 2 ≤
      C₀ ^ 2 * ∑ x, θ x ^ 2 / (di.m * di.mass x)) ∧
    ∀ θ : Site l → ℝ, ∑ j, (∑ x, θ x *
        ((dt.β * dt.y x / (di.β * di.y x) : ℝ) * dt.ξ j x).im) ^ 2 ≤
      C₀ ^ 2 * ∑ x, θ x ^ 2 / (di.m * di.mass x) := by
  have hβt0 : 0 < dt.β := by rw [hβt]; positivity
  have hmt : 0 < dt.m := by rw [hm]; exact hm0
  have hct : ∀ x, 0 < dt.mass x := fun x => by
    have := hyt x
    simp only [RespData.mass, RespData.h]
    positivity
  have hβle : dt.β ≤ di.β := by
    rw [hβt]
    exact mul_le_of_le_one_right hβ.le (Real.exp_le_one_iff.mpr (by linarith))
  have hξ : ∀ j x, dt.ξ j x = dt.S x j * ((1 / Real.sqrt (dt.m * dt.mass j) : ℝ) : ℂ) := by
    intro j x
    simp only [RespData.ξ, RespData.Zdir, mulVec, dotProduct, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp
  have key : ∀ θ : Site l → ℝ, ∑ j, ‖∑ x, ((θ x * (dt.β * dt.y x / (di.β * di.y x)) : ℝ) : ℂ) *
      dt.ξ j x‖ ^ 2 ≤ C₀ ^ 2 * ∑ x, θ x ^ 2 / (di.m * di.mass x) := by
    intro θ
    set φ : Site l → ℝ := fun x => θ x * (dt.β * dt.y x / (di.β * di.y x)) with hφ
    set r : Site l → ℂ := fun j => ∑ x, (φ x : ℂ) * dt.S x j with hr
    have e1 : ∀ j, ‖∑ x, (φ x : ℂ) * dt.ξ j x‖ ^ 2 = ‖r j‖ ^ 2 / dt.mass j / dt.m := fun j => by
      have hmc := mul_pos hmt (hct j)
      have e : ∑ x, (φ x : ℂ) * dt.ξ j x =
          r j * ((1 / Real.sqrt (dt.m * dt.mass j) : ℝ) : ℂ) := by
        simp only [hξ, hr, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
        Real.sq_sqrt hmc.le, div_div]
      ring
    have hdual : ∑ j, ‖r j‖ ^ 2 / dt.mass j ≤ C₀ ^ 2 * ∑ x, φ x ^ 2 / dt.mass x := by
      refine diag_dual hct r (mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hct x).le)) fun g => ?_
      have e : ∑ b, r b * g b = ∑ x, (φ x : ℂ) * (dt.S *ᵥ g) x := by
        simp only [hr, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => by ring
      rw [e]
      refine (diag_cs hct _ _).trans ?_
      have h0 : 0 ≤ ∑ x, ‖(φ x : ℂ)‖ ^ 2 / dt.mass x :=
        Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hct x).le
      have e2 : ∑ x, ‖(φ x : ℂ)‖ ^ 2 / dt.mass x = ∑ x, φ x ^ 2 / dt.mass x :=
        Finset.sum_congr rfl fun x _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      calc (∑ x, ‖(φ x : ℂ)‖ ^ 2 / dt.mass x) * ∑ x, dt.mass x * ‖(dt.S *ᵥ g) x‖ ^ 2
          ≤ (∑ x, ‖(φ x : ℂ)‖ ^ 2 / dt.mass x) * (C₀ ^ 2 * ∑ x, dt.mass x * ‖g x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hinv.2 g) h0
        _ = C₀ ^ 2 * (∑ x, φ x ^ 2 / dt.mass x) * ∑ x, dt.mass x * ‖g x‖ ^ 2 := by
            rw [e2]
            ring
    have hper : ∀ x, φ x ^ 2 / dt.mass x / dt.m ≤ θ x ^ 2 / (di.m * di.mass x) := fun x => by
      have hyi' := hyi x
      have hyt' := hyt x
      have eL : φ x ^ 2 / dt.mass x / dt.m =
          θ x ^ 2 * (dt.β / (di.β ^ 2 * di.y x ^ 2)) := by
        simp only [hφ, RespData.mass, RespData.h]
        rw [hm] at hmt ⊢
        field_simp
      have eR : θ x ^ 2 / (di.m * di.mass x) = θ x ^ 2 * (di.β / (di.β ^ 2 * di.y x ^ 2)) := by
        simp only [RespData.mass, RespData.h]
        field_simp
      rw [eL, eR]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hβle (by positivity))
        (sq_nonneg _)
    calc ∑ j, ‖∑ x, (φ x : ℂ) * dt.ξ j x‖ ^ 2 = ∑ j, ‖r j‖ ^ 2 / dt.mass j / dt.m :=
          Finset.sum_congr rfl fun j _ => e1 j
      _ = (∑ j, ‖r j‖ ^ 2 / dt.mass j) / dt.m := by rw [Finset.sum_div]
      _ ≤ (C₀ ^ 2 * ∑ x, φ x ^ 2 / dt.mass x) / dt.m :=
          div_le_div_of_nonneg_right hdual hmt.le
      _ = C₀ ^ 2 * ∑ x, φ x ^ 2 / dt.mass x / dt.m := by rw [mul_div_assoc, Finset.sum_div]
      _ ≤ C₀ ^ 2 * ∑ x, θ x ^ 2 / (di.m * di.mass x) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hper x) (sq_nonneg _)
  constructor
  · intro θ
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (key θ)
    have e : ∑ x, θ x * (((dt.β * dt.y x / (di.β * di.y x) : ℝ) : ℂ) * dt.ξ j x).re =
        (∑ x, ((θ x * (dt.β * dt.y x / (di.β * di.y x)) : ℝ) : ℂ) * dt.ξ j x).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      ring
    rw [e, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  · intro θ
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (key θ)
    have e : ∑ x, θ x * (((dt.β * dt.y x / (di.β * di.y x) : ℝ) : ℂ) * dt.ξ j x).im =
        (∑ x, ((θ x * (dt.β * dt.y x / (di.β * di.y x)) : ℝ) : ℂ) * dt.ξ j x).im := by
      rw [Complex.im_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.im_ofReal_mul, Complex.im_ofReal_mul]
      ring
    rw [e, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2

/-! ### The pairing bound on paired coordinates -/

omit [NeZero l] in
/-- A nonzero entry of a pair-noise matrix in row `v` sits in column `swap v`. -/
private theorem diag_support {B : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    (hB : ∀ v v', B v v' ≠ 0 → pairOf v = pairOf v' ∧ v ≠ v') (v t : Site l ⊕ Site l)
    (ht : t ≠ v.swap) : B v t = 0 := by
  by_contra h
  obtain ⟨h1, h2⟩ := hB v t h
  apply ht
  rcases v with x | x <;> rcases t with y | y <;> simp_all [pairOf]

/-- `(Bz)_v = B_{v, swap v} z_{swap v}` for a pair-noise matrix. -/
private theorem diag_mulVec_pair {B : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    (hB : ∀ v v', B v v' ≠ 0 → pairOf v = pairOf v' ∧ v ≠ v') (z : Site l ⊕ Site l → ℂ)
    (v : Site l ⊕ Site l) : (B *ᵥ z) v = B v v.swap * z v.swap := by
  simp only [mulVec, dotProduct]
  exact Finset.sum_eq_single v.swap
    (fun t _ ht => by rw [diag_support hB v t ht, zero_mul]) (by simp)

/-- `r_l b̄ z_r + r_r b z_l = Re b (r_lz_r + r_rz_l) + Im b · i(r_rz_l − r_lz_r)`. -/
private theorem diag_pair_term (b rl rr zl zr : ℂ) :
    rl * (star b * zr) + rr * (b * zl) =
      (b.re : ℂ) * (rl * zr + rr * zl) + (b.im : ℂ) * (Complex.I * (rr * zl - rl * zr)) := by
  conv_lhs => rw [← Complex.re_add_im b]
  simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- The pairing `r·Bz` of a pair-noise matrix in terms of `Re b_x` and `Im b_x`,
`b_x = B_{(x,2),(x,1)}`. -/
private theorem diag_pair_eq {B : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    (hBh : B.IsHermitian) (hB : ∀ v v', B v v' ≠ 0 → pairOf v = pairOf v' ∧ v ≠ v')
    (r z : Site l ⊕ Site l → ℂ) :
    r ⬝ᵥ (B *ᵥ z) = ∑ x, (((B (Sum.inr x) (Sum.inl x)).re : ℂ) *
        (r (Sum.inl x) * z (Sum.inr x) + r (Sum.inr x) * z (Sum.inl x)) +
      ((B (Sum.inr x) (Sum.inl x)).im : ℂ) *
        (Complex.I * (r (Sum.inr x) * z (Sum.inl x) - r (Sum.inl x) * z (Sum.inr x)))) := by
  rw [dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [diag_mulVec_pair hB, diag_mulVec_pair hB]
  simp only [Sum.swap_inl, Sum.swap_inr]
  rw [← hBh.apply (Sum.inl x) (Sum.inr x)]
  exact diag_pair_term _ _ _ _ _

/-- A real covariance bound `∑_j(∑_xθ_xα_j(x))² ≤ C∑θ²/w` extends to complex `E`. -/
private theorem diag_cov {w : Site l → ℝ} {Cq : ℝ} {κ : Type*} [Fintype κ]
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
private theorem diag_par (a b : ℂ) :
    ‖a + b‖ ^ 2 + ‖Complex.I * (b - a)‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  rw [norm_mul, Complex.norm_I, one_mul]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

/-- The pairing bound of §8.4.2: `∑_j|r·B_jz|² ≤ 4C_q∑_x(|r_{x,1}|²|z_{x,2}|² +
|r_{x,2}|²|z_{x,1}|²)/w_x`. -/
private theorem diag_pairA {w : Site l → ℝ} {Cq : ℝ}
    {B : Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} (hB : PairNoise w Cq B)
    (r z : Site l ⊕ Site l → ℂ) :
    ∑ j, ‖r ⬝ᵥ (B j *ᵥ z)‖ ^ 2 ≤ 4 * Cq * ∑ x, (‖r (Sum.inl x)‖ ^ 2 * ‖z (Sum.inr x)‖ ^ 2 +
      ‖r (Sum.inr x)‖ ^ 2 * ‖z (Sum.inl x)‖ ^ 2) / w x := by
  set E : Site l → ℂ := fun x => r (Sum.inl x) * z (Sum.inr x) + r (Sum.inr x) * z (Sum.inl x)
  set F : Site l → ℂ := fun x =>
    Complex.I * (r (Sum.inr x) * z (Sum.inl x) - r (Sum.inl x) * z (Sum.inr x))
  have hE := diag_cov (fun j x => (B j (Sum.inr x) (Sum.inl x)).re) hB.2.2.1 E
  have hF := diag_cov (fun j x => (B j (Sum.inr x) (Sum.inl x)).im) hB.2.2.2 F
  have h1 : ∀ j, ‖r ⬝ᵥ (B j *ᵥ z)‖ ^ 2 ≤
      2 * ‖∑ x, ((B j (Sum.inr x) (Sum.inl x)).re : ℂ) * E x‖ ^ 2 +
        2 * ‖∑ x, ((B j (Sum.inr x) (Sum.inl x)).im : ℂ) * F x‖ ^ 2 := fun j => by
    rw [diag_pair_eq (hB.1 j) (hB.2.1 j) r z, Finset.sum_add_distrib]
    set a := ∑ x, ((B j (Sum.inr x) (Sum.inl x)).re : ℂ) * E x
    set b := ∑ x, ((B j (Sum.inr x) (Sum.inl x)).im : ℂ) * F x
    have h := norm_add_le a b
    have ha := norm_nonneg a
    have hb := norm_nonneg b
    have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have hEF : ∀ x, ‖E x‖ ^ 2 + ‖F x‖ ^ 2 = 2 * (‖r (Sum.inl x)‖ ^ 2 * ‖z (Sum.inr x)‖ ^ 2 +
      ‖r (Sum.inr x)‖ ^ 2 * ‖z (Sum.inl x)‖ ^ 2) := fun x => by
    rw [diag_par, norm_mul, norm_mul, mul_pow, mul_pow]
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
private theorem diag_nPair_sq {w : Site l → ℝ} (hw : ∀ x, 0 < w x)
    (u : Site l ⊕ Site l → ℂ) :
    nPair w u ^ 2 = Real.sqrt (∑ v, ‖u v‖ ^ 4 / w (pairOf v)) := by
  have h0 : 0 ≤ ∑ v, ‖u v‖ ^ 4 / w (pairOf v) :=
    Finset.sum_nonneg fun v _ => div_nonneg (by positivity) (hw _).le
  rw [nPair, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast h0]
  norm_num

/-- Cauchy–Schwarz on the pairs: `∑_x(|r_{x,1}|²|z_{x,2}|² + |r_{x,2}|²|z_{x,1}|²)/w_x ≤
𝔫(r)²𝔫(z)²`. -/
private theorem diag_pairB {w : Site l → ℝ} (hw : ∀ x, 0 < w x) (r z : Site l ⊕ Site l → ℂ) :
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
  rw [← e1, diag_nPair_sq hw, diag_nPair_sq hw, ← e2, ← e3]
  exact hcs

/-! ### The drift bound (8.16) -/

/-- `‖M‖_{2→2} ≤ T` from `|y*Mx| ≤ Q(y)^{1/2}Q(x)^{1/2}` and `Q ≤ T‖·‖²`. -/
private theorem diag_opLe {M : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} {T : ℝ}
    (hT : 0 ≤ T) (Q : (Site l ⊕ Site l → ℂ) → ℝ) (hQ : ∀ x, Q x ≤ T * ∑ a, ‖x a‖ ^ 2)
    (hM : ∀ x y, ‖star y ⬝ᵥ (M *ᵥ x)‖ ≤ Real.sqrt (Q y) * Real.sqrt (Q x)) : OpLe2 M T := by
  intro x
  set y := M *ᵥ x
  set S := ∑ a, ‖y a‖ ^ 2
  set X := ∑ a, ‖x a‖ ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun a _ => sq_nonneg _
  have e : star y ⬝ᵥ y = (S : ℂ) := by
    simp only [S, dotProduct, Pi.star_apply]
    push_cast
    exact Finset.sum_congr rfl fun a _ => by rw [Complex.star_def, Complex.conj_mul']
  have h1 := hM x y
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS0] at h1
  have h2 : S ≤ Real.sqrt (T * S) * Real.sqrt (T * X) :=
    h1.trans (mul_le_mul (Real.sqrt_le_sqrt (hQ y)) (Real.sqrt_le_sqrt (hQ x))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [← Real.sqrt_mul (mul_nonneg hT hS0)] at h2
  have h3 : S ^ 2 ≤ T * S * (T * X) :=
    (pow_le_pow_left₀ hS0 h2 2).trans_eq (Real.sq_sqrt (by positivity))
  rcases hS0.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · have h4 : S * S ≤ S * (T ^ 2 * X) := by nlinarith
    exact le_of_mul_le_mul_left h4 h0

/-- `y*(∑_jB_jZⁿB_j)x = ∑_j∑_i λ_iⁿ conj(a_i(B_jy)) a_i(B_jx)` with `a = U*`. -/
private theorem diag_bilin {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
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
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hBy, diag_pow_eq hZ n,
    ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hUy, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal, Pi.star_apply]
  ring

/-- The diagonal weight `∑_i|λ_i|ⁿ|U_vi|² ≤ 8K_*R^{n−2}n^{−3/2}w_x` of `|Z|ⁿ` for
`2 ≤ n ≤ 2p`, under `m_j ≤ A_j` (`j ≤ p`). -/
private theorem diag_P {K1 R : ℝ} {p : ℕ} {w : Site l → ℝ}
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
    rw [← diag_re hZ]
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
      diag_rpow_le (by positivity) (by norm_num) (by push_cast; linarith)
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
      diag_rpow_le hn0 (by norm_num) (by push_cast; have : (1 : ℝ) ≤ a := by exact_mod_cast ha1
                                         linarith)
    have h4 : ((a + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        2 ^ 2 * ((2 * a + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
      diag_rpow_le hn0 (by norm_num) (by push_cast; linarith)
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

/-- (8.16): under (8.14) and the pair noise,
`‖E_t(dB Z^{l'} dB)‖ = ‖∑_jB_jZ^{l'}B_j‖ ≤ CK_*R_*^{l'−2}(l')^{−3/2}` for `2 ≤ l' ≤ 2p`. -/
theorem warm_diagDrift (Cq : ℝ) (hCq : 0 < Cq) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (K1 R : ℝ) (p : ℕ) (w : Site l → ℝ)
      (Z : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ)
      (B : Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ), Z.IsHermitian → 0 < R →
      (∀ x, 0 < w x) → 1 ≤ p → PairNoise w Cq B →
      (∀ v, ∀ j ∈ Finset.Icc 1 p, ((Z ^ (2 * j)) v v).re ≤ Aj K1 w R j v) →
      (Z ^ (2 * p)).trace.re ≤ R ^ (2 * p) →
      ∀ l' ∈ Finset.Icc 2 (2 * p), OpLe2 (∑ j, B j * Z ^ l' * B j)
        (C * (32 * max 1 K1) * R ^ (l' - 2) * (l' : ℝ) ^ (-(3 / 2 : ℝ))) := by
  refine ⟨32 * Cq, by positivity, ?_⟩
  intro l _ K1 R p w Z B hZ hR hw hp hB hm _ n hn
  obtain ⟨U, hU⟩ : ∃ U, U =
      (hZ.eigenvectorUnitary : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ) := ⟨_, rfl⟩
  set Ks := 32 * max 1 K1 with hKs
  have hKs0 : 0 < Ks := by
    have : 0 < max 1 K1 := lt_of_lt_of_le one_pos (le_max_left _ _)
    positivity
  set T0 := 8 * Ks * R ^ (n - 2) * (n : ℝ) ^ (-(3 / 2 : ℝ))
  have hT0 : 0 ≤ T0 := by
    have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) (-(3 / 2 : ℝ))
    have := pow_nonneg hR.le (n - 2)
    positivity
  have hT : 32 * Cq * Ks * R ^ (n - 2) * (n : ℝ) ^ (-(3 / 2 : ℝ)) = 4 * Cq * T0 := by
    simp only [T0]
    ring
  rw [hT]
  set a : Site l → (Site l ⊕ Site l → ℂ) → Site l ⊕ Site l → ℂ :=
    fun j x => star U *ᵥ (B j *ᵥ x)
  set μ : Site l ⊕ Site l → ℝ := fun i => |hZ.eigenvalues i| ^ n
  set Q : (Site l ⊕ Site l → ℂ) → ℝ := fun x => ∑ j, ∑ i, μ i * ‖a j x i‖ ^ 2
  refine diag_opLe (by positivity) Q ?_ ?_
  · intro x
    have hP := fun v => diag_P hZ hR hw hm hn v
    simp only [← hU] at hP
    have h1 : Q x ≤ ∑ i, μ i * (4 * Cq * ∑ z, (‖U (Sum.inl z) i‖ ^ 2 * ‖x (Sum.inr z)‖ ^ 2 +
        ‖U (Sum.inr z) i‖ ^ 2 * ‖x (Sum.inl z)‖ ^ 2) / w z) := by
      simp only [Q]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h := diag_pairA hB (fun s => star U i s) x
      simp only [star_apply, norm_star] at h
      exact h
    refine h1.trans ?_
    have e : ∑ i, μ i * (4 * Cq * ∑ z, (‖U (Sum.inl z) i‖ ^ 2 * ‖x (Sum.inr z)‖ ^ 2 +
        ‖U (Sum.inr z) i‖ ^ 2 * ‖x (Sum.inl z)‖ ^ 2) / w z) =
        4 * Cq * ∑ z, ((∑ i, μ i * ‖U (Sum.inl z) i‖ ^ 2) * ‖x (Sum.inr z)‖ ^ 2 / w z +
          (∑ i, μ i * ‖U (Sum.inr z) i‖ ^ 2) * ‖x (Sum.inl z)‖ ^ 2 / w z) := by
      simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => by ring
    rw [e, Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have hz := hw z
    have hPl : (∑ i, μ i * ‖U (Sum.inl z) i‖ ^ 2) ≤ T0 * w z := hP (Sum.inl z)
    have hPr : (∑ i, μ i * ‖U (Sum.inr z) i‖ ^ 2) ≤ T0 * w z := hP (Sum.inr z)
    have hl : (∑ i, μ i * ‖U (Sum.inl z) i‖ ^ 2) * ‖x (Sum.inr z)‖ ^ 2 / w z ≤
        T0 * ‖x (Sum.inr z)‖ ^ 2 := by
      rw [div_le_iff₀ hz]
      nlinarith [sq_nonneg ‖x (Sum.inr z)‖]
    have hr : (∑ i, μ i * ‖U (Sum.inr z) i‖ ^ 2) * ‖x (Sum.inl z)‖ ^ 2 / w z ≤
        T0 * ‖x (Sum.inl z)‖ ^ 2 := by
      rw [div_le_iff₀ hz]
      nlinarith [sq_nonneg ‖x (Sum.inl z)‖]
    have h4 : 0 ≤ 4 * Cq := by positivity
    nlinarith
  · intro x y
    rw [diag_bilin hZ B hB.1 n x y, ← hU]
    have hμ : ∀ (j : Site l) i, 0 ≤ μ i := fun j i => by positivity
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _) ?_
    have e : ∀ j i, ‖star ((star U *ᵥ (B j *ᵥ y)) i) * ((hZ.eigenvalues i ^ n : ℝ) : ℂ) *
        (star U *ᵥ (B j *ᵥ x)) i‖ = μ i * ‖a j y i‖ * ‖a j x i‖ := fun j i => by
      simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_pow, μ, a]
      ring
    simp only [e]
    exact diag_cs2 (fun _ i => μ i) (fun j i => ‖a j y i‖) (fun j i => ‖a j x i‖) hμ

/-! ### The noise bound (8.17) -/

/-- `j^{−1/2}` squared is `1/j`. -/
private theorem diag_J_sq {j : ℝ} (hj : 0 < j) : (j ^ (-(1 / 2 : ℝ))) ^ 2 = j⁻¹ := by
  rw [diag_rpow_sq hj.le, show (-(1 / 2 : ℝ)) * 2 = -1 by norm_num, Real.rpow_neg_one]

/-- The boundary terms of (8.17): `(w·2^{3/2}A_{2j−1})^{1/2} ≤ 2K_*wR^{2j−2}j^{−1/2}` for
`K_* ≥ 1`. -/
private theorem diag_bdry {Ks W R : ℝ} (hKs : 1 ≤ Ks) (hW : 0 < W) (hR : 0 < R) {j : ℕ}
    (hj : 1 ≤ j) :
    Real.sqrt (W * (2 ^ (3 / 2 : ℝ) * (Ks * W * R ^ (2 * (2 * j - 1) - 2) *
      ((2 * j - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))))) ≤
      2 * Ks * W * R ^ (2 * j - 2) * (j : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hk : (j : ℝ) ≤ ((2 * j - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  have hX : ((2 * j - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (j : ℝ)⁻¹ := by
    calc ((2 * j - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (j : ℝ) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hj0 hk (by norm_num)
      _ ≤ (j : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hj1 (by norm_num)
      _ = (j : ℝ)⁻¹ := Real.rpow_neg_one _
  have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
    calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 2 ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by rw [Real.rpow_two]; norm_num
  have hR2 : R ^ (2 * (2 * j - 1) - 2) = (R ^ (2 * j - 2)) ^ 2 := by
    rw [← pow_mul]
    congr 1
    omega
  have hY : 0 ≤ 2 * Ks * W * R ^ (2 * j - 2) * (j : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have := Real.rpow_nonneg hj0.le (-(1 / 2 : ℝ))
    have := pow_nonneg hR.le (2 * j - 2)
    positivity
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hY)
  have hX0 : 0 ≤ ((2 * j - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
  have hp : (2 : ℝ) ^ (3 / 2 : ℝ) * ((2 * j - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 4 * (j : ℝ)⁻¹ :=
    mul_le_mul h2 hX hX0 (by norm_num)
  have hQ : 0 ≤ Ks * W ^ 2 * (R ^ (2 * j - 2)) ^ 2 := by positivity
  have hjinv : 0 ≤ 4 * (j : ℝ)⁻¹ := by positivity
  calc W * (2 ^ (3 / 2 : ℝ) * (Ks * W * R ^ (2 * (2 * j - 1) - 2) *
        ((2 * j - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))))
      = Ks * W ^ 2 * (R ^ (2 * j - 2)) ^ 2 *
        (2 ^ (3 / 2 : ℝ) * ((2 * j - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by rw [hR2]; ring
    _ ≤ Ks * W ^ 2 * (R ^ (2 * j - 2)) ^ 2 * (4 * (j : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hp hQ
    _ ≤ Ks * Ks * W ^ 2 * (R ^ (2 * j - 2)) ^ 2 * (4 * (j : ℝ)⁻¹) := by
        have : Ks * W ^ 2 * (R ^ (2 * j - 2)) ^ 2 ≤ Ks * Ks * W ^ 2 * (R ^ (2 * j - 2)) ^ 2 := by
          have h0 : 0 ≤ W ^ 2 * (R ^ (2 * j - 2)) ^ 2 := by positivity
          nlinarith
        exact mul_le_mul_of_nonneg_right this hjinv
    _ = (2 * Ks * W * R ^ (2 * j - 2) * (j : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by
        rw [mul_pow, diag_J_sq hj0]
        ring

/-- `a^{−3/2}d^{−3/2} ≤ ((k/2)^{−3/4}(a^{−3/4} + d^{−3/4}))²` for `a, d ≥ 1`, `a + d = k`. -/
private theorem diag_conv {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) :
    (a : ℝ) ^ (-(3 / 2 : ℝ)) * (d : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      ((((a + d : ℕ) : ℝ) / 2) ^ (-(3 / 4 : ℝ)) *
        ((a : ℝ) ^ (-(3 / 4 : ℝ)) + (d : ℝ) ^ (-(3 / 4 : ℝ)))) ^ 2 := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hk0 : (0 : ℝ) < ((a + d : ℕ) : ℝ) / 2 := by positivity
  have hsq : ∀ x : ℝ, 0 ≤ x → x ^ (-(3 / 2 : ℝ)) = (x ^ (-(3 / 4 : ℝ))) ^ 2 := fun x hx => by
    rw [diag_rpow_sq hx]
    norm_num
  have hA0 := Real.rpow_nonneg ha0.le (-(3 / 4 : ℝ))
  have hD0 := Real.rpow_nonneg hd0.le (-(3 / 4 : ℝ))
  have hK0 := Real.rpow_nonneg hk0.le (-(3 / 4 : ℝ))
  rcases le_total a d with h | h
  · have hkd : ((a + d : ℕ) : ℝ) / 2 ≤ d := by
      push_cast
      have : (a : ℝ) ≤ d := by exact_mod_cast h
      linarith
    have h1 : (d : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (((a + d : ℕ) : ℝ) / 2) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hk0 hkd (by norm_num)
    calc (a : ℝ) ^ (-(3 / 2 : ℝ)) * (d : ℝ) ^ (-(3 / 2 : ℝ))
        ≤ (a : ℝ) ^ (-(3 / 2 : ℝ)) * (((a + d : ℕ) : ℝ) / 2) ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ha0.le _)
      _ = ((((a + d : ℕ) : ℝ) / 2) ^ (-(3 / 4 : ℝ)) * (a : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 := by
          rw [hsq _ ha0.le, hsq _ hk0.le]
          ring
      _ ≤ _ := by
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          exact mul_le_mul_of_nonneg_left (by linarith) hK0
  · have hka : ((a + d : ℕ) : ℝ) / 2 ≤ a := by
      push_cast
      have : (d : ℝ) ≤ a := by exact_mod_cast h
      linarith
    have h1 : (a : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (((a + d : ℕ) : ℝ) / 2) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hk0 hka (by norm_num)
    calc (a : ℝ) ^ (-(3 / 2 : ℝ)) * (d : ℝ) ^ (-(3 / 2 : ℝ))
        ≤ (((a + d : ℕ) : ℝ) / 2) ^ (-(3 / 2 : ℝ)) * (d : ℝ) ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hd0.le _)
      _ = ((((a + d : ℕ) : ℝ) / 2) ^ (-(3 / 4 : ℝ)) * (d : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 := by
          rw [hsq _ hd0.le, hsq _ hk0.le]
          ring
      _ ≤ _ := by
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          exact mul_le_mul_of_nonneg_left (by linarith) hK0

/-- The interior terms of (8.17): for `a, d ≥ 1`, `a + d = k` and `R ≥ 4L₁ > 0`,
`(2^{3/2}A_a · 2^{3/2}A_d)^{1/2} ≤ K_*wR^{k−1}(3/(4L₁))(k/2)^{−3/4}(a^{−3/4} + d^{−3/4})`. -/
private theorem diag_inner {Ks W R L1 : ℝ} (hKs : 0 < Ks) (hW : 0 < W) (hL1 : 0 < L1)
    (hR : 4 * L1 ≤ R) {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) :
    Real.sqrt ((2 ^ (3 / 2 : ℝ) * (Ks * W * R ^ (2 * a - 2) * (a : ℝ) ^ (-(3 / 2 : ℝ)))) *
      (2 ^ (3 / 2 : ℝ) * (Ks * W * R ^ (2 * d - 2) * (d : ℝ) ^ (-(3 / 2 : ℝ))))) ≤
      Ks * W * R ^ (a + d - 1) * (3 / (4 * L1)) *
        ((((a + d : ℕ) : ℝ) / 2) ^ (-(3 / 4 : ℝ)) *
          ((a : ℝ) ^ (-(3 / 4 : ℝ)) + (d : ℝ) ^ (-(3 / 4 : ℝ)))) := by
  have hR0 : 0 < R := by linarith
  set G := (((a + d : ℕ) : ℝ) / 2) ^ (-(3 / 4 : ℝ)) *
    ((a : ℝ) ^ (-(3 / 4 : ℝ)) + (d : ℝ) ^ (-(3 / 4 : ℝ))) with hG
  have hG0 : 0 ≤ G := by
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ ((a + d : ℕ) : ℝ) / 2 by positivity) (-(3 / 4 : ℝ))
    have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) a) (-(3 / 4 : ℝ))
    have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) d) (-(3 / 4 : ℝ))
    positivity
  have hY : 0 ≤ Ks * W * R ^ (a + d - 1) * (3 / (4 * L1)) * G := by
    have := pow_nonneg hR0.le (a + d - 1)
    positivity
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hY)
  have h8 : (2 : ℝ) ^ (3 / 2 : ℝ) * 2 ^ (3 / 2 : ℝ) = 8 := by
    rw [← Real.rpow_add (by norm_num), show (3 / 2 + 3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  have hRe : R ^ (2 * a - 2) * R ^ (2 * d - 2) * R ^ 2 = (R ^ (a + d - 1)) ^ 2 := by
    rw [← pow_add, ← pow_add, ← pow_mul]
    congr 1
    omega
  have hRL : 16 * L1 ^ 2 ≤ R ^ 2 := by nlinarith
  have hconv := diag_conv ha hd
  set P := (a : ℝ) ^ (-(3 / 2 : ℝ)) * (d : ℝ) ^ (-(3 / 2 : ℝ))
  have hP0 : 0 ≤ P := by
    have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) a) (-(3 / 2 : ℝ))
    have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) d) (-(3 / 2 : ℝ))
    positivity
  set E := R ^ (2 * a - 2) * R ^ (2 * d - 2)
  have hE0 : 0 ≤ E := by positivity
  have hL2 : (3 / (4 * L1)) ^ 2 * R ^ 2 ≥ 9 := by
    rw [div_pow, div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ (by positivity)]
    nlinarith
  calc (2 ^ (3 / 2 : ℝ) * (Ks * W * R ^ (2 * a - 2) * (a : ℝ) ^ (-(3 / 2 : ℝ)))) *
        (2 ^ (3 / 2 : ℝ) * (Ks * W * R ^ (2 * d - 2) * (d : ℝ) ^ (-(3 / 2 : ℝ))))
      = (2 ^ (3 / 2 : ℝ) * 2 ^ (3 / 2 : ℝ)) * (Ks * W) ^ 2 * E * P := by
        simp only [E, P]
        ring
    _ ≤ 9 * (Ks * W) ^ 2 * E * G ^ 2 := by
        rw [h8]
        have h1 : 0 ≤ (Ks * W) ^ 2 * E := by positivity
        nlinarith
    _ ≤ ((3 / (4 * L1)) ^ 2 * R ^ 2) * (Ks * W) ^ 2 * E * G ^ 2 := by
        have h1 : 0 ≤ (Ks * W) ^ 2 * E * G ^ 2 := by positivity
        nlinarith
    _ = (Ks * W * R ^ (a + d - 1) * (3 / (4 * L1)) * G) ^ 2 := by
        rw [show (Ks * W * R ^ (a + d - 1) * (3 / (4 * L1)) * G) ^ 2 =
          (3 / (4 * L1)) ^ 2 * (Ks * W) ^ 2 * (R ^ (a + d - 1)) ^ 2 * G ^ 2 by ring, ← hRe]
        ring

/-- The column norms of `Z^{k+1}e_v` from the operator hypothesis. -/
private theorem diag_col_succ {K1 Cs σ : ℝ} {w : Site l → ℝ}
    {Z : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} (hZ : Z.IsHermitian)
    (hC : PairCols K1 Cs σ w Z) (k : ℕ) (v : Site l ⊕ Site l) :
    nPair w (fun u => (Z ^ (k + 1)) u v) ≤ Cs * σ * Real.sqrt (((Z ^ (2 * k)) v v).re) := by
  have e : (fun u => (Z ^ (k + 1)) u v) = Z *ᵥ (fun t => (Z ^ k) t v) := by
    funext u
    rw [pow_succ', Matrix.mul_apply]
    rfl
  rw [e, diag_sq hZ k v]
  exact hC.2.2 _

/-- The `i`-th noise coefficient `(Z^aB_iZ^d)_vv` has
`(∑_i|(Z^aB_iZ^d)_vv|²)^{1/2} ≤ 2C_q^{1/2}𝔫(Z^ae_v)𝔫(Z^de_v)`. -/
private theorem diag_noise_term {w : Site l → ℝ} {Cq : ℝ} (hCq : 0 ≤ Cq)
    {B : Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} (hB : PairNoise w Cq B)
    (hw : ∀ x, 0 < w x) {Z : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    (hZ : Z.IsHermitian) (a d : ℕ) (v : Site l ⊕ Site l) :
    Real.sqrt (∑ i, ‖(Z ^ a * B i * Z ^ d) v v‖ ^ 2) ≤
      2 * Real.sqrt Cq * (nPair w (fun u => (Z ^ a) u v) * nPair w (fun u => (Z ^ d) u v)) := by
  have e : ∀ i, (Z ^ a * B i * Z ^ d) v v =
      (fun s => (Z ^ a) v s) ⬝ᵥ (B i *ᵥ fun t => (Z ^ d) t v) := fun i => by
    simp only [Matrix.mul_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
  have hrow : nPair w (fun s => (Z ^ a) v s) = nPair w (fun u => (Z ^ a) u v) := by
    unfold nPair
    congr 1
    exact Finset.sum_congr rfl fun s _ => by
      change ‖(Z ^ a) v s‖ ^ 4 / w (pairOf s) = ‖(Z ^ a) s v‖ ^ 4 / w (pairOf s)
      rw [← (hZ.pow a).apply s v, norm_star]
  simp only [e]
  have hA := diag_pairA hB (fun s => (Z ^ a) v s) (fun t => (Z ^ d) t v)
  have hBd := diag_pairB hw (fun s => (Z ^ a) v s) (fun t => (Z ^ d) t v)
  rw [hrow] at hBd
  have hNa : 0 ≤ nPair w (fun u => (Z ^ a) u v) := Real.rpow_nonneg
    (Finset.sum_nonneg fun u _ => div_nonneg (by positivity) (hw _).le) _
  have hNd : 0 ≤ nPair w (fun u => (Z ^ d) u v) := Real.rpow_nonneg
    (Finset.sum_nonneg fun u _ => div_nonneg (by positivity) (hw _).le) _
  calc Real.sqrt (∑ i, ‖(fun s => (Z ^ a) v s) ⬝ᵥ (B i *ᵥ fun t => (Z ^ d) t v)‖ ^ 2)
      ≤ Real.sqrt (4 * Cq * (nPair w (fun u => (Z ^ a) u v) ^ 2 *
          nPair w (fun u => (Z ^ d) u v) ^ 2)) :=
        Real.sqrt_le_sqrt (hA.trans (mul_le_mul_of_nonneg_left hBd (by positivity)))
    _ = 2 * Real.sqrt Cq * (nPair w (fun u => (Z ^ a) u v) * nPair w (fun u => (Z ^ d) u v)) := by
        rw [show 4 * Cq * (nPair w (fun u => (Z ^ a) u v) ^ 2 *
            nPair w (fun u => (Z ^ d) u v) ^ 2) = (2 * Real.sqrt Cq *
            (nPair w (fun u => (Z ^ a) u v) * nPair w (fun u => (Z ^ d) u v))) ^ 2 by
          rw [mul_pow, mul_pow, Real.sq_sqrt hCq]
          ring]
        exact Real.sqrt_sq (by positivity)

/-- `∑_{a=1}^{2j}((a−1)^{−3/4} + (2j−a)^{−3/4}) ≤ 8(2j−1)^{1/4}` (terms with `0` vanish). -/
private theorem diag_sum_Icc (j : ℕ) (hj : 1 ≤ j) :
    ∑ a ∈ Finset.Icc 1 (2 * j), (((a - 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) +
      ((2 * j - a : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) ≤ 8 * ((2 * j - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show 2 * j + 1 - 1 = 2 * j by omega, Finset.sum_add_distrib]
  have e1 : ∑ k ∈ Finset.range (2 * j), (((1 + k - 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) =
      ∑ k ∈ Finset.range (2 * j), ((k : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) :=
    Finset.sum_congr rfl fun k _ => by rw [show 1 + k - 1 = k by omega]
  have e2 : ∑ k ∈ Finset.range (2 * j), (((2 * j - (1 + k) : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) =
      ∑ k ∈ Finset.range (2 * j), ((k : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) := by
    rw [← Finset.sum_range_reflect (fun k => ((k : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) (2 * j)]
    exact Finset.sum_congr rfl fun k _ => by rw [show 2 * j - (1 + k) = 2 * j - 1 - k by omega]
  rw [e1, e2]
  have h := diag_sum_rpow (2 * j - 1)
  rw [show 2 * j - 1 + 1 = 2 * j by omega] at h
  linarith

/-- (8.17): the noise of `m_j(v)`, `∑_{a=1}^{2j}(Z^aB_iZ^{2j+1−a})_vv` in the
Brownian direction `i`, has `sd m_j(v) ≤ C_*σ²jA_j(v)` (`R_* ≥ 4L₁`). -/
theorem warm_diagNoise (Cq K1 Cs L1 : ℝ) (hCq : 0 < Cq) (hL1 : 0 < L1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (R σ : ℝ) (p : ℕ) (w : Site l → ℝ)
      (Z : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ)
      (B : Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ), Z.IsHermitian →
      4 * L1 ≤ R → 0 < σ → (∀ x, 0 < w x) → 1 ≤ p → PairNoise w Cq B → PairCols K1 Cs σ w Z →
      (∀ v, ∀ j ∈ Finset.Icc 1 p, ((Z ^ (2 * j)) v v).re ≤ Aj K1 w R j v) →
      (Z ^ (2 * p)).trace.re ≤ R ^ (2 * p) →
      ∀ v, ∀ j ∈ Finset.Icc 1 p, Real.sqrt (∑ i, ‖∑ a ∈ Finset.Icc 1 (2 * j),
        (Z ^ a * B i * Z ^ (2 * j + 1 - a)) v v‖ ^ 2) ≤ C * σ ^ 2 * j * Aj K1 w R j v := by
  set Cp := max Cs 0 with hCp
  have hCp0 : 0 ≤ Cp := le_max_right _ _
  refine ⟨2 * Real.sqrt Cq * Cp ^ 2 * (4 + 12 / L1) + 1, by positivity, ?_⟩
  intro l _ R σ p w Z B hZ hR4 hσ hw hp hB hC hm hU v j hj
  obtain ⟨hj1, hjp⟩ := Finset.mem_Icc.mp hj
  have hR : 0 < R := by linarith
  have hext := warm_extract K1 R p w Z hZ hR hw hp hm hU v
  set Ks := 32 * max 1 K1 with hKs
  have hKs1 : 1 ≤ Ks := by
    have : 1 ≤ max 1 K1 := le_max_left _ _
    rw [hKs]
    linarith
  set W := w (pairOf v) with hWdef
  have hW : 0 < W := hw _
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  set J := (j : ℝ) ^ (-(1 / 2 : ℝ)) with hJ
  have hJ0 : 0 ≤ J := Real.rpow_nonneg hj0.le _
  set Mx := Ks * W * R ^ (2 * j - 2) with hMx
  have hMx0 : 0 ≤ Mx := by
    have := pow_nonneg hR.le (2 * j - 2)
    positivity
  set N : ℕ → ℝ := fun k => nPair w (fun u => (Z ^ k) u v) with hN
  have hN0 : ∀ k, 0 ≤ N k := fun k => Real.rpow_nonneg
    (Finset.sum_nonneg fun u _ => div_nonneg (by positivity) (hw _).le) _
  have hN1 : N 1 ≤ Cp * σ * Real.sqrt W := by
    have h := hC.2.1 v
    simp only [hN, pow_one]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hσ.le
  have hNk : ∀ k, 1 ≤ k → k ≤ 2 * p →
      N (k + 1) ≤ Cp * σ * Real.sqrt (2 ^ (3 / 2 : ℝ) * Aj K1 w R k v) := by
    intro k hk1 hk2
    refine (diag_col_succ hZ hC k v).trans ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hσ.le)
      (Real.sqrt_le_sqrt (hext k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩))) (Real.sqrt_nonneg _)
      (by positivity)
  set k := 2 * j - 1 with hk
  set h : ℕ → ℝ := fun m => (m : ℝ) ^ (-(3 / 4 : ℝ)) with hh
  set Φ : ℕ → ℝ := fun a => (if a = 1 then 2 * J else 0) + (if a = 2 * j then 2 * J else 0) +
    3 / (4 * L1) * (((k : ℝ) / 2) ^ (-(3 / 4 : ℝ)) * (h (a - 1) + h (2 * j - a))) with hΦ
  have hh0 : ∀ m, 0 ≤ h m := fun m => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hk2 : (0 : ℝ) ≤ (k : ℝ) / 2 := by positivity
  have hint0 : ∀ a, 0 ≤ 3 / (4 * L1) * (((k : ℝ) / 2) ^ (-(3 / 4 : ℝ)) *
      (h (a - 1) + h (2 * j - a))) := fun a => by
    have := Real.rpow_nonneg hk2 (-(3 / 4 : ℝ))
    have := hh0 (a - 1)
    have := hh0 (2 * j - a)
    positivity
  have hif0 : ∀ a b : ℕ, 0 ≤ (if a = b then 2 * J else 0) := fun a b => by
    split_ifs <;> positivity
  -- the boundary product
  have hbd : N 1 * N (2 * j) ≤ Cp ^ 2 * σ ^ 2 * (2 * Mx * J) := by
    have h2j : 2 * j = (2 * j - 1) + 1 := by omega
    have hN2 := hNk (2 * j - 1) (by omega) (by omega)
    rw [← h2j] at hN2
    have hsq : Real.sqrt W * Real.sqrt (2 ^ (3 / 2 : ℝ) * Aj K1 w R (2 * j - 1) v) ≤
        2 * Mx * J := by
      rw [← Real.sqrt_mul hW.le]
      have := diag_bdry hKs1 hW hR hj1
      simp only [Aj] at this ⊢
      rw [← hWdef]
      convert this using 1
      simp only [hMx, hJ]
      ring
    calc N 1 * N (2 * j) ≤ (Cp * σ * Real.sqrt W) *
          (Cp * σ * Real.sqrt (2 ^ (3 / 2 : ℝ) * Aj K1 w R (2 * j - 1) v)) :=
          mul_le_mul hN1 hN2 (hN0 _) (by positivity)
      _ = Cp ^ 2 * σ ^ 2 * (Real.sqrt W *
          Real.sqrt (2 ^ (3 / 2 : ℝ) * Aj K1 w R (2 * j - 1) v)) := by ring
      _ ≤ Cp ^ 2 * σ ^ 2 * (2 * Mx * J) := mul_le_mul_of_nonneg_left hsq (by positivity)
  have hterm : ∀ a ∈ Finset.Icc 1 (2 * j),
      N a * N (2 * j + 1 - a) ≤ Cp ^ 2 * σ ^ 2 * Mx * Φ a := by
    intro a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
    have hC2 : 0 ≤ Cp ^ 2 * σ ^ 2 := by positivity
    by_cases h1 : a = 1
    · subst h1
      rw [show 2 * j + 1 - 1 = 2 * j by omega]
      refine hbd.trans ?_
      rw [show Cp ^ 2 * σ ^ 2 * Mx * Φ 1 = Cp ^ 2 * σ ^ 2 * (Mx * Φ 1) by ring]
      refine mul_le_mul_of_nonneg_left ?_ hC2
      have hΦ1 : 2 * J ≤ Φ 1 := by
        simp only [hΦ, ↓reduceIte]
        have := hif0 1 (2 * j)
        have := hint0 1
        linarith
      nlinarith
    by_cases h2 : a = 2 * j
    · subst h2
      rw [show 2 * j + 1 - 2 * j = 1 by omega, mul_comm (N (2 * j))]
      refine hbd.trans ?_
      rw [show Cp ^ 2 * σ ^ 2 * Mx * Φ (2 * j) = Cp ^ 2 * σ ^ 2 * (Mx * Φ (2 * j)) by ring]
      refine mul_le_mul_of_nonneg_left ?_ hC2
      have hΦ1 : 2 * J ≤ Φ (2 * j) := by
        simp only [hΦ, ↓reduceIte]
        have := hif0 (2 * j) 1
        have := hint0 (2 * j)
        linarith
      nlinarith
    -- interior: `2 ≤ a ≤ 2j − 1`
    have hNa := hNk (a - 1) (by omega) (by omega)
    have hNd := hNk (2 * j - a) (by omega) (by omega)
    rw [show a - 1 + 1 = a by omega] at hNa
    rw [show 2 * j - a + 1 = 2 * j + 1 - a by omega] at hNd
    have hin := diag_inner (by positivity : 0 < Ks) hW hL1 hR4
      (show 1 ≤ a - 1 by omega) (show 1 ≤ 2 * j - a by omega)
    rw [show a - 1 + (2 * j - a) = k by omega, show k - 1 = 2 * j - 2 by omega] at hin
    have hAa : 0 ≤ 2 ^ (3 / 2 : ℝ) * Aj K1 w R (a - 1) v :=
      mul_nonneg (by positivity) (Aj_nonneg K1 hw hR.le _ v)
    calc N a * N (2 * j + 1 - a)
        ≤ (Cp * σ * Real.sqrt (2 ^ (3 / 2 : ℝ) * Aj K1 w R (a - 1) v)) *
          (Cp * σ * Real.sqrt (2 ^ (3 / 2 : ℝ) * Aj K1 w R (2 * j - a) v)) :=
          mul_le_mul hNa hNd (hN0 _) (by positivity)
      _ = Cp ^ 2 * σ ^ 2 * Real.sqrt ((2 ^ (3 / 2 : ℝ) * Aj K1 w R (a - 1) v) *
          (2 ^ (3 / 2 : ℝ) * Aj K1 w R (2 * j - a) v)) := by
          rw [Real.sqrt_mul hAa]
          ring
      _ ≤ Cp ^ 2 * σ ^ 2 * (Mx * (3 / (4 * L1) * (((k : ℝ) / 2) ^ (-(3 / 4 : ℝ)) *
          (h (a - 1) + h (2 * j - a))))) := by
          refine mul_le_mul_of_nonneg_left ?_ hC2
          simp only [Aj] at hin ⊢
          rw [← hWdef]
          refine hin.trans_eq ?_
          simp only [hMx, hh]
          ring
      _ ≤ Cp ^ 2 * σ ^ 2 * Mx * Φ a := by
          rw [mul_assoc (Cp ^ 2 * σ ^ 2)]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hMx0) hC2
          simp only [hΦ]
          have := hif0 a 1
          have := hif0 a (2 * j)
          linarith
  -- the sum of `Φ`
  have hΦsum : ∑ a ∈ Finset.Icc 1 (2 * j), Φ a ≤ (4 + 12 / L1) * J := by
    simp only [hΦ, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hm1 : 1 ∈ Finset.Icc 1 (2 * j) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hm2 : 2 * j ∈ Finset.Icc 1 (2 * j) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [hm1, hm2, ↓reduceIte]
    rw [← Finset.sum_add_distrib]
    have hs := diag_sum_Icc j hj1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hjk : (j : ℝ) ≤ k := by
      rw [hk, Nat.cast_sub (by omega)]
      push_cast
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      linarith
    -- `(k/2)^{−3/4}k^{1/4} ≤ 2j^{−1/2}`
    have hkey : ((k : ℝ) / 2) ^ (-(3 / 4 : ℝ)) * (k : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * J := by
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
      have h2 : (k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ J :=
        Real.rpow_le_rpow_of_nonpos hj0 hjk (by norm_num)
      exact mul_le_mul h1 h2 (Real.rpow_nonneg hk0.le _) (by norm_num)
    have hk34 := Real.rpow_nonneg hk2 (-(3 / 4 : ℝ))
    have hL : 0 ≤ 3 / (4 * L1) := by positivity
    have hsum' : ∑ a ∈ Finset.Icc 1 (2 * j), (h (a - 1) + h (2 * j - a)) ≤
        8 * (k : ℝ) ^ (1 / 4 : ℝ) := by
      simp only [hh, hk]
      exact hs
    calc 2 * J + 2 * J + 3 / (4 * L1) * (((k : ℝ) / 2) ^ (-(3 / 4 : ℝ)) *
          ∑ a ∈ Finset.Icc 1 (2 * j), (h (a - 1) + h (2 * j - a)))
        ≤ 2 * J + 2 * J + 3 / (4 * L1) * (((k : ℝ) / 2) ^ (-(3 / 4 : ℝ)) *
          (8 * (k : ℝ) ^ (1 / 4 : ℝ))) :=
          by gcongr
      _ = 2 * J + 2 * J + 3 / (4 * L1) * 8 *
          (((k : ℝ) / 2) ^ (-(3 / 4 : ℝ)) * (k : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ ≤ 2 * J + 2 * J + 3 / (4 * L1) * 8 * (2 * J) := by gcongr
      _ = (4 + 12 / L1) * J := by
          field_simp
          ring
  -- assembly
  have hjA : (j : ℝ) * Aj K1 w R j v = Mx * J := by
    simp only [Aj, hMx, hJ]
    rw [← hWdef]
    have : (j : ℝ) * (j : ℝ) ^ (-(3 / 2 : ℝ)) = (j : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_one_add' hj0.le (by norm_num)]
      norm_num
    rw [← this]
    ring
  have hX0 : 0 ≤ σ ^ 2 * (Mx * J) := by positivity
  calc Real.sqrt (∑ i, ‖∑ a ∈ Finset.Icc 1 (2 * j), (Z ^ a * B i * Z ^ (2 * j + 1 - a)) v v‖ ^ 2)
      ≤ ∑ a ∈ Finset.Icc 1 (2 * j),
          Real.sqrt (∑ i, ‖(Z ^ a * B i * Z ^ (2 * j + 1 - a)) v v‖ ^ 2) :=
        diag_minkowski _ (fun a i => (Z ^ a * B i * Z ^ (2 * j + 1 - a)) v v)
    _ ≤ ∑ a ∈ Finset.Icc 1 (2 * j), 2 * Real.sqrt Cq * (N a * N (2 * j + 1 - a)) :=
        Finset.sum_le_sum fun a _ => diag_noise_term hCq.le hB hw hZ a _ v
    _ ≤ ∑ a ∈ Finset.Icc 1 (2 * j), 2 * Real.sqrt Cq * (Cp ^ 2 * σ ^ 2 * Mx * Φ a) :=
        Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hterm a ha) (by positivity)
    _ = 2 * Real.sqrt Cq * Cp ^ 2 * σ ^ 2 * Mx * ∑ a ∈ Finset.Icc 1 (2 * j), Φ a := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ ≤ 2 * Real.sqrt Cq * Cp ^ 2 * σ ^ 2 * Mx * ((4 + 12 / L1) * J) :=
        mul_le_mul_of_nonneg_left hΦsum (by positivity)
    _ = (2 * Real.sqrt Cq * Cp ^ 2 * (4 + 12 / L1)) * (σ ^ 2 * (Mx * J)) := by ring
    _ ≤ (2 * Real.sqrt Cq * Cp ^ 2 * (4 + 12 / L1) + 1) * (σ ^ 2 * (Mx * J)) :=
        mul_le_mul_of_nonneg_right (by linarith) hX0
    _ = (2 * Real.sqrt Cq * Cp ^ 2 * (4 + 12 / L1) + 1) * σ ^ 2 * j * Aj K1 w R j v := by
        rw [show (2 * Real.sqrt Cq * Cp ^ 2 * (4 + 12 / L1) + 1) * σ ^ 2 * j * Aj K1 w R j v =
          (2 * Real.sqrt Cq * Cp ^ 2 * (4 + 12 / L1) + 1) * (σ ^ 2 * (j * Aj K1 w R j v)) by ring,
          hjA]

end Anderson2D.Warm
