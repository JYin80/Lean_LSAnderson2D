module

public import Anderson2D.Return.JumpLegs
public import Anderson2D.Return.JumpDefsSigned
public import Anderson2D.Evol.PassiveTools
public import Anderson2D.Evol.Reference
public import Anderson2D.Stage.Interp

/-!
# The passive lines of a jump

The scalar form of (15.14) [co:dyadwidth] and (15.4) [co:passive] at error
`C_pK_Qρ¹³M₁(δ + t)`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- The scalar form of (15.14) [co:dyadwidth]: for `ω ≥ 1`,
`(1 + l²)^{.49}/(l² + ω²) ≤ C₀Σ_k 2^{−.02k}min(1, (2^k/ω)²)2^k/(l² + 4^k)`. -/
theorem dyadWidth_scalar :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (x w : ℝ), 1 ≤ w →
      Summable (fun k : ℕ => (2 : ℝ) ^ (-(0.02 : ℝ) * k) * min 1 ((2 : ℝ) ^ k / w) ^ 2 *
        ((2 : ℝ) ^ k / (x ^ 2 + 4 ^ k))) ∧
      (1 + x ^ 2) ^ (0.49 : ℝ) / (x ^ 2 + w ^ 2) ≤
        C₀ * ∑' k : ℕ, (2 : ℝ) ^ (-(0.02 : ℝ) * k) * min 1 ((2 : ℝ) ^ k / w) ^ 2 *
          ((2 : ℝ) ^ k / (x ^ 2 + 4 ^ k)) := by
  refine ⟨10, by norm_num, ?_⟩
  intro x w hw
  have hw0 : 0 < w := by linarith
  set a : ℕ → ℝ := fun k => (2 : ℝ) ^ (-(0.02 : ℝ) * k) * min 1 ((2 : ℝ) ^ k / w) ^ 2 *
    ((2 : ℝ) ^ k / (x ^ 2 + 4 ^ k)) with ha
  have h4k : ∀ k : ℕ, (0 : ℝ) < x ^ 2 + 4 ^ k := fun k => by positivity
  have ha0 : ∀ k, 0 ≤ a k := fun k => by
    have : 0 ≤ min 1 ((2 : ℝ) ^ k / w) := le_min zero_le_one (by positivity)
    have := h4k k
    simp only [ha]
    positivity
  set q : ℝ := (2 : ℝ) ^ (-(0.02 : ℝ)) / 2 with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    have : (2 : ℝ) ^ (-(0.02 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    rw [hq]; linarith
  have hale : ∀ k, a k ≤ q ^ k := fun k => by
    have e1 : (2 : ℝ) ^ (-(0.02 : ℝ) * k) = ((2 : ℝ) ^ (-(0.02 : ℝ))) ^ k :=
      Real.rpow_mul_natCast (by norm_num) _ _
    have h1 : min 1 ((2 : ℝ) ^ k / w) ^ 2 ≤ 1 := by
      have : min 1 ((2 : ℝ) ^ k / w) ≤ 1 := min_le_left _ _
      have h0 : 0 ≤ min 1 ((2 : ℝ) ^ k / w) := le_min zero_le_one (by positivity)
      nlinarith
    have h2 : (2 : ℝ) ^ k / (x ^ 2 + 4 ^ k) ≤ (1 / 2) ^ k := by
      have : (2 : ℝ) ^ k / (x ^ 2 + 4 ^ k) ≤ (2 : ℝ) ^ k / 4 ^ k :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [sq_nonneg x])
      calc _ ≤ (2 : ℝ) ^ k / 4 ^ k := this
        _ = (1 / 2) ^ k := by
          rw [← div_pow]
          congr 1
          norm_num
    have h3 : 0 ≤ min 1 ((2 : ℝ) ^ k / w) ^ 2 := by positivity
    have h5 : 0 ≤ (2 : ℝ) ^ (-(0.02 : ℝ) * k) := by positivity
    have h6 : 0 ≤ (2 : ℝ) ^ k / (x ^ 2 + 4 ^ k) := by
      have := h4k k; positivity
    calc a k = (2 : ℝ) ^ (-(0.02 : ℝ) * k) * (min 1 ((2 : ℝ) ^ k / w) ^ 2 *
          ((2 : ℝ) ^ k / (x ^ 2 + 4 ^ k))) := by simp only [ha]; ring
      _ ≤ ((2 : ℝ) ^ (-(0.02 : ℝ))) ^ k * (1 * (1 / 2) ^ k) := by
          rw [e1]
          exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 h6 zero_le_one) (by positivity)
      _ = q ^ k := by
          simp only [hq, div_pow, one_pow]
          ring
  have hsum : Summable a := Summable.of_nonneg_of_le ha0 hale (summable_geometric_of_lt_one hq0 hq1)
  refine ⟨hsum, ?_⟩
  -- the dominant dyadic term
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (x := 1 + x ^ 2) (y := (4 : ℝ))
    (by nlinarith [sq_nonneg x]) (by norm_num)
  set μ : ℝ := (2 : ℝ) ^ k with hμ
  have hμ0 : 0 < μ := by positivity
  have hμ1 : 1 ≤ μ := one_le_pow₀ (by norm_num)
  have h4μ : (4 : ℝ) ^ k = μ ^ 2 := by
    rw [hμ, ← pow_mul, mul_comm, pow_mul]; norm_num
  have h4μ' : (4 : ℝ) ^ (k + 1) = 4 * μ ^ 2 := by rw [pow_succ, h4μ]; ring
  rw [h4μ] at hk1
  rw [h4μ'] at hk2
  set E : ℝ := μ ^ (-(0.02 : ℝ)) with hE
  set A : ℝ := μ ^ (0.98 : ℝ) with hA
  have hE0 : 0 < E := Real.rpow_pos_of_pos hμ0 _
  have hEA : A = E * μ := by
    rw [hA, hE]
    have := Real.rpow_add hμ0 (-(0.02 : ℝ)) 1
    rw [Real.rpow_one] at this
    rw [← this]
    norm_num
  have h2k : (2 : ℝ) ^ (-(0.02 : ℝ) * k) = E := by
    rw [hE, hμ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    ring_nf
  have hF1 : (1 + x ^ 2) ^ (0.49 : ℝ) ≤ 2 * A := by
    have h4 : (4 : ℝ) ^ (0.49 : ℝ) ≤ 2 := by
      calc (4 : ℝ) ^ (0.49 : ℝ) ≤ (4 : ℝ) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := by
            rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
            norm_num
    have hμA : (μ ^ 2) ^ (0.49 : ℝ) = A := by
      rw [hA, ← Real.rpow_natCast, ← Real.rpow_mul hμ0.le]
      norm_num
    calc (1 + x ^ 2) ^ (0.49 : ℝ) ≤ (4 * μ ^ 2) ^ (0.49 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hk2.le (by norm_num)
      _ = 4 ^ (0.49 : ℝ) * (μ ^ 2) ^ (0.49 : ℝ) := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * A := by
          rw [hμA]
          exact mul_le_mul_of_nonneg_right h4 (by rw [hA]; positivity)
  have hxμ : x ^ 2 + μ ^ 2 ≤ 5 * μ ^ 2 := by nlinarith
  have hxpos : 0 < x ^ 2 + μ ^ 2 := by positivity
  have hak : a k = E * min 1 (μ / w) ^ 2 * (μ / (x ^ 2 + μ ^ 2)) := by
    simp only [ha, h2k, h4μ]
    rfl
  have hle : a k ≤ ∑' j, a j :=
    hsum.le_tsum k (fun j _ => ha0 j)
  have key : (1 + x ^ 2) ^ (0.49 : ℝ) / (x ^ 2 + w ^ 2) ≤ 10 * a k := by
    rw [hak]
    rcases le_or_gt w μ with hμw | hμw
    · have hmin : min 1 (μ / w) = 1 := min_eq_left ((one_le_div hw0).2 hμw)
      rw [hmin]
      have hden : μ ^ 2 ≤ x ^ 2 + w ^ 2 := by nlinarith
      calc (1 + x ^ 2) ^ (0.49 : ℝ) / (x ^ 2 + w ^ 2) ≤ 2 * A / μ ^ 2 :=
            div_le_div₀ (by positivity) hF1 (by positivity) hden
        _ = 2 * E / μ := by rw [hEA]; field_simp
        _ ≤ 10 * (E * 1 ^ 2 * (μ / (x ^ 2 + μ ^ 2))) := by
            have : 2 * E / μ = 10 * (E * 1 ^ 2 * (μ / (5 * μ ^ 2))) := by field_simp; ring
            rw [this]
            gcongr
    · have hmin : min 1 (μ / w) = μ / w := min_eq_right ((div_le_one hw0).2 hμw.le)
      rw [hmin]
      have hden : w ^ 2 ≤ x ^ 2 + w ^ 2 := by nlinarith
      calc (1 + x ^ 2) ^ (0.49 : ℝ) / (x ^ 2 + w ^ 2) ≤ 2 * A / w ^ 2 :=
            div_le_div₀ (by positivity) hF1 (by positivity) hden
        _ = 2 * E * μ / w ^ 2 := by rw [hEA]; ring
        _ ≤ 10 * (E * (μ / w) ^ 2 * (μ / (x ^ 2 + μ ^ 2))) := by
            have : 2 * E * μ / w ^ 2 = 10 * (E * (μ / w) ^ 2 * (μ / (5 * μ ^ 2))) := by
              field_simp; ring
            rw [this]
            gcongr
  calc (1 + x ^ 2) ^ (0.49 : ℝ) / (x ^ 2 + w ^ 2) ≤ 10 * a k := key
    _ ≤ 10 * ∑' j, a j := by gcongr

/-- The weights of the dyadic expansion of (15.14) sum to `O(ω^{−.02})`:
`Σ_k 2^{−.02k}min(1, 2^k/ω)² ≤ Sω^{−.02}`. -/
private theorem dyad_tail : ∃ S : ℝ, 0 < S ∧ ∀ w : ℝ, 1 ≤ w →
    Summable (fun k : ℕ => (2 : ℝ) ^ (-(0.02 : ℝ) * k) * min 1 ((2 : ℝ) ^ k / w) ^ 2) ∧
    ∑' k : ℕ, (2 : ℝ) ^ (-(0.02 : ℝ) * k) * min 1 ((2 : ℝ) ^ k / w) ^ 2 ≤
      S * w ^ (-(0.02 : ℝ)) := by
  set q : ℝ := (2 : ℝ) ^ (-(0.02 : ℝ)) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hqh : 1 / 2 ≤ q := by
    have : (2 : ℝ) ^ (-(1 : ℝ)) ≤ (2 : ℝ) ^ (-(0.02 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_neg_one] at this
    rw [hq]; linarith
  refine ⟨4 + (1 - q)⁻¹, by have : 0 < (1 - q)⁻¹ := inv_pos.2 (by linarith); linarith, ?_⟩
  intro w hw
  have hw0 : 0 < w := by linarith
  set b : ℕ → ℝ := fun k => (2 : ℝ) ^ (-(0.02 : ℝ) * k) * min 1 ((2 : ℝ) ^ k / w) ^ 2 with hb
  have hexp : ∀ k : ℕ, (2 : ℝ) ^ (-(0.02 : ℝ) * k) = q ^ k := fun k =>
    Real.rpow_mul_natCast (by norm_num) _ _
  have hb0 : ∀ k, 0 ≤ b k := fun k => by
    simp only [hb]; positivity
  have hbq : ∀ k, b k ≤ q ^ k := fun k => by
    have h1 : min 1 ((2 : ℝ) ^ k / w) ^ 2 ≤ 1 := by
      have : min 1 ((2 : ℝ) ^ k / w) ≤ 1 := min_le_left _ _
      have h0 : 0 ≤ min 1 ((2 : ℝ) ^ k / w) := le_min zero_le_one (by positivity)
      nlinarith
    calc b k = q ^ k * min 1 ((2 : ℝ) ^ k / w) ^ 2 := by simp only [hb, hexp]
      _ ≤ q ^ k * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = q ^ k := mul_one _
  have hsum : Summable b :=
    Summable.of_nonneg_of_le hb0 hbq (summable_geometric_of_lt_one hq0.le hq1)
  refine ⟨hsum, ?_⟩
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := w) (y := (2 : ℝ)) hw (by norm_num)
  have hqn : q ^ (n + 1) ≤ w ^ (-(0.02 : ℝ)) := by
    have : q ^ (n + 1) = ((2 : ℝ) ^ (n + 1)) ^ (-(0.02 : ℝ)) := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      ring_nf
    rw [this]
    exact Real.rpow_le_rpow_of_nonpos hw0 hn2.le (by norm_num)
  have htail : ∀ j : ℕ, b (j + (n + 1)) = q ^ (n + 1) * q ^ j := fun j => by
    have h2 : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ (j + (n + 1)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hmin : min 1 ((2 : ℝ) ^ (j + (n + 1)) / w) = 1 :=
      min_eq_left ((one_le_div hw0).2 (by linarith))
    simp only [hb, hexp, hmin]
    rw [one_pow, mul_one, pow_add, mul_comm]
  have hhead : ∑ k ∈ Finset.range (n + 1), b k ≤ 4 * w ^ (-(0.02 : ℝ)) := by
    have hk : ∀ k ∈ Finset.range (n + 1), b k = (4 * q) ^ k / w ^ 2 := fun k hk => by
      have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hk'
      have hmin : min 1 ((2 : ℝ) ^ k / w) = (2 : ℝ) ^ k / w :=
        min_eq_right ((div_le_one hw0).2 (by linarith))
      simp only [hb, hexp, hmin]
      rw [mul_pow, div_pow, ← pow_mul, mul_comm k 2, pow_mul]
      norm_num
      ring
    rw [Finset.sum_congr rfl hk, ← Finset.sum_div]
    have hr : 1 < 4 * q := by linarith
    have hg : ∑ k ∈ Finset.range (n + 1), (4 * q) ^ k ≤ (4 * q) ^ (n + 1) := by
      rw [geom_sum_eq hr.ne']
      have h1 : (4 * q) ^ (n + 1) - 1 ≤ (4 * q) ^ (n + 1) := by linarith
      have h2 : 1 ≤ 4 * q - 1 := by linarith
      calc ((4 * q) ^ (n + 1) - 1) / (4 * q - 1) ≤ ((4 * q) ^ (n + 1) - 1) := by
            have : 0 ≤ (4 * q) ^ (n + 1) - 1 := by
              have := one_le_pow₀ (n := n + 1) hr.le
              linarith
            exact div_le_self this h2
        _ ≤ _ := h1
    have h4 : (4 : ℝ) ^ (n + 1) ≤ 4 * w ^ 2 := by
      have : ((2 : ℝ) ^ (n + 1)) ^ 2 ≤ (2 * w) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        rw [pow_succ]; linarith
      calc (4 : ℝ) ^ (n + 1) = ((2 : ℝ) ^ (n + 1)) ^ 2 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ (2 * w) ^ 2 := this
        _ = 4 * w ^ 2 := by ring
    calc (∑ k ∈ Finset.range (n + 1), (4 * q) ^ k) / w ^ 2 ≤ (4 * q) ^ (n + 1) / w ^ 2 :=
          div_le_div_of_nonneg_right hg (by positivity)
      _ = 4 ^ (n + 1) * q ^ (n + 1) / w ^ 2 := by rw [mul_pow]
      _ ≤ (4 * w ^ 2) * q ^ (n + 1) / w ^ 2 := by gcongr
      _ = 4 * q ^ (n + 1) := by field_simp
      _ ≤ 4 * w ^ (-(0.02 : ℝ)) := by gcongr
  have hsplit := hsum.sum_add_tsum_nat_add (n + 1)
  have htl : ∑' j : ℕ, b (j + (n + 1)) = q ^ (n + 1) * (1 - q)⁻¹ := by
    simp only [htail]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1]
  rw [← hsplit, htl]
  have hw2 : 0 < w ^ (-(0.02 : ℝ)) := Real.rpow_pos_of_pos hw0 _
  have hi : 0 < (1 - q)⁻¹ := inv_pos.2 (by linarith)
  calc _ ≤ 4 * w ^ (-(0.02 : ℝ)) + q ^ (n + 1) * (1 - q)⁻¹ := by gcongr
    _ ≤ 4 * w ^ (-(0.02 : ℝ)) + w ^ (-(0.02 : ℝ)) * (1 - q)⁻¹ := by gcongr
    _ = _ := by ring

section SpecCalc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The complex matrix `f(L) = U diag(f(λ)) Uᵀ` of a function `f` on the spectrum of a real
symmetric matrix `L` with orthonormal eigenvectors `U` and eigenvalues `lam`. -/
def jumpPassive_spec (U : Matrix ι ι ℝ) (lam : ι → ℝ) (f : ℝ → ℂ) : Matrix ι ι ℂ :=
  U.map Complex.ofReal * diagonal (fun i => f (lam i)) * Uᵀ.map Complex.ofReal

local notation "sp" => jumpPassive_spec

/-- `ofReal` commutes with matrix products. -/
private theorem pa_map_mul {m n o : Type*} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n o ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- The adjoint of a real matrix is its transpose. -/
private theorem pa_conjTranspose_map {m n : Type*} (A : Matrix m n ℝ) :
    (A.map Complex.ofReal)ᴴ = Aᵀ.map Complex.ofReal := by
  ext i j
  simp [conjTranspose_apply]

private theorem pa_unit {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) :
    Uᵀ.map Complex.ofReal * U.map Complex.ofReal = 1 := by
  rw [← pa_map_mul, hU, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]

private theorem pa_unit' {U : Matrix ι ι ℝ} (hU : U * Uᵀ = 1) :
    U.map Complex.ofReal * Uᵀ.map Complex.ofReal = 1 := by
  rw [← pa_map_mul, hU, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]

/-- Products of functions of `L`. -/
private theorem sp_mul {U : Matrix ι ι ℝ} (lam : ι → ℝ) (hU : Uᵀ * U = 1) (f g : ℝ → ℂ) :
    sp U lam f * sp U lam g = sp U lam (fun x => f x * g x) := by
  unfold jumpPassive_spec
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Uᵀ.map Complex.ofReal), pa_unit hU, Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]

/-- The constant function `1` of `L` is the identity. -/
private theorem sp_one {U : Matrix ι ι ℝ} (lam : ι → ℝ) (hU : U * Uᵀ = 1) :
    sp U lam (fun _ => 1) = 1 := by
  unfold jumpPassive_spec
  have h1 : (diagonal fun i => (fun _ : ℝ => (1 : ℂ)) (lam i)) = (1 : Matrix ι ι ℂ) :=
    diagonal_one
  rw [h1, Matrix.mul_one, pa_unit' hU]

/-- Two functions that agree on the spectrum give the same matrix. -/
private theorem sp_congr (U : Matrix ι ι ℝ) (lam : ι → ℝ) {f g : ℝ → ℂ}
    (h : ∀ i, f (lam i) = g (lam i)) : sp U lam f = sp U lam g := by
  unfold jumpPassive_spec
  congr 3
  funext i
  exact h i

private theorem sp_sub (U : Matrix ι ι ℝ) (lam : ι → ℝ) (f g : ℝ → ℂ) :
    sp U lam f - sp U lam g = sp U lam (fun x => f x - g x) := by
  unfold jumpPassive_spec
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]

private theorem sp_smul (U : Matrix ι ι ℝ) (lam : ι → ℝ) (c : ℂ) (f : ℝ → ℂ) :
    c • sp U lam f = sp U lam (fun x => c * f x) := by
  unfold jumpPassive_spec
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
  rfl

/-- The adjoint of a function of `L`. -/
private theorem sp_conjT (U : Matrix ι ι ℝ) (lam : ι → ℝ) (f : ℝ → ℂ) :
    (sp U lam f)ᴴ = sp U lam (fun x => star (f x)) := by
  unfold jumpPassive_spec
  rw [conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose, pa_conjTranspose_map,
    pa_conjTranspose_map, transpose_transpose, Matrix.mul_assoc]
  rfl

/-- The inverse of a nonvanishing function of `L`. -/
private theorem sp_inv {U : Matrix ι ι ℝ} (lam : ι → ℝ) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
    (f : ℝ → ℂ) (hf : ∀ i, f (lam i) ≠ 0) :
    (sp U lam f)⁻¹ = sp U lam (fun x => (f x)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [sp_mul lam hU, ← sp_one lam hU']
  exact sp_congr U lam (f := fun x => f x * (f x)⁻¹) (g := fun _ => 1)
    fun i => mul_inv_cancel₀ (hf i)

/-- The quadratic form of a function of `L` in the eigenbasis. -/
private theorem sp_quad {U : Matrix ι ι ℝ} (lam : ι → ℝ) (f : ℝ → ℂ) (y : ι → ℂ) :
    star y ⬝ᵥ (sp U lam f *ᵥ y) =
      ∑ i, f (lam i) * ((‖(Uᵀ.map Complex.ofReal *ᵥ y) i‖ ^ 2 : ℝ) : ℂ) := by
  unfold jumpPassive_spec
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  have h1 : star y ᵥ* U.map Complex.ofReal = star (Uᵀ.map Complex.ofReal *ᵥ y) := by
    rw [star_mulVec, ← pa_conjTranspose_map, conjTranspose_conjTranspose]
  rw [h1]
  simp only [dotProduct, Pi.star_apply, mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def]
  push_cast
  rw [mul_comm (f (lam i)), ← mul_assoc, Complex.conj_mul']
  ring

/-- The entries of a function of `L` on the diagonal. -/
private theorem sp_diag {U : Matrix ι ι ℝ} (lam : ι → ℝ) (f : ℝ → ℂ) (x : ι) :
    sp U lam f x x = ∑ i, ((U x i ^ 2 : ℝ) : ℂ) * f (lam i) := by
  unfold jumpPassive_spec
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal]
  simp only [Matrix.map_apply, Matrix.transpose_apply]
  push_cast
  ring

/-- An orthonormal eigenbasis of a real symmetric `L`, with `L` and every `|C|^p` in it. -/
private theorem sp_pkg {L : Matrix ι ι ℝ} (hL : L.IsSymm) :
    ∃ (U : Matrix ι ι ℝ) (lam : ι → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      L.map Complex.ofReal = sp U lam (fun x => (x : ℂ)) ∧
      ∀ g : ℝ → ℝ, (cfc g L).map Complex.ofReal = sp U lam (fun x => ((g x : ℝ) : ℂ)) ∧
        cfc g L = U * diagonal (fun i => g (lam i)) * Uᵀ := by
  have hA : L.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hL
  have hU := (hA.eigenvectorUnitary).property
  have hcfc : ∀ g : ℝ → ℝ, cfc g L = (hA.eigenvectorUnitary : Matrix ι ι ℝ) *
      diagonal (fun i => g (hA.eigenvalues i)) * (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
    intro g
    rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    rfl
  refine ⟨hA.eigenvectorUnitary, hA.eigenvalues, ?_, ?_, ?_, fun g => ⟨?_, hcfc g⟩⟩
  · have h := Unitary.star_mul_self_of_mem hU
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  · have h := Unitary.mul_star_self_of_mem hU
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  · have h := hcfc (fun t => t)
    rw [cfc_id' ℝ L (show IsSelfAdjoint L from hA)] at h
    conv_lhs => rw [h]
    unfold jumpPassive_spec
    rw [pa_map_mul, pa_map_mul, diagonal_map Complex.ofReal_zero]
  · rw [hcfc g]
    unfold jumpPassive_spec
    rw [pa_map_mul, pa_map_mul, diagonal_map Complex.ofReal_zero]

end SpecCalc

section Norms

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Σ ‖(A x)_i‖² ≤ ‖A‖² Σ ‖x_i‖²` for the operator norm. -/
private theorem pa_sum_le_opNorm (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  have h := (toEuclideanCLM (n := ι) (𝕜 := ℂ) A).le_opNorm (WithLp.toLp 2 x)
  rw [toEuclideanCLM_toLp, l2_opNorm_toEuclideanCLM] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simpa using h2

/-- An operator norm bound from the quadratic bound `Σ ‖(A x)_i‖² ≤ c² Σ ‖x_i‖²`. -/
private theorem pa_opNorm_le {A : Matrix ι ι ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : ι → ℂ, ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ c ^ 2 * ∑ i, ‖x i‖ ^ 2) : ‖A‖ ≤ c := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simpa using h (WithLp.ofLp x)

/-- `‖1‖ ≤ 1` for the operator norm. -/
private theorem pa_norm_one_le : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by simp

/-- Neumann series: if `‖M‖ ≤ 1/2`, then `1 + M` is invertible and `‖(1 + M)⁻¹‖ ≤ 2`. -/
private theorem pa_neumann {M : Matrix ι ι ℂ} (hM : ‖M‖ ≤ 1 / 2) :
    IsUnit (1 + M).det ∧ ‖(1 + M)⁻¹‖ ≤ 2 := by
  have hu : IsUnit (1 + M) := by
    refine ⟨Units.oneSub (-M) (by rw [norm_neg]; linarith), ?_⟩
    simp [Units.oneSub]
  have hdet : IsUnit (1 + M).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  refine ⟨hdet, ?_⟩
  have hX : (1 + M)⁻¹ = 1 - M * (1 + M)⁻¹ := by
    have h := mul_nonsing_inv (1 + M) hdet
    rw [Matrix.add_mul, Matrix.one_mul] at h
    rw [eq_sub_iff_add_eq, h]
  have h1 : ‖(1 + M)⁻¹‖ ≤ 1 + 1 / 2 * ‖(1 + M)⁻¹‖ := by
    calc ‖(1 + M)⁻¹‖ = ‖1 - M * (1 + M)⁻¹‖ := by rw [← hX]
      _ ≤ ‖(1 : Matrix ι ι ℂ)‖ + ‖M * (1 + M)⁻¹‖ := norm_sub_le _ _
      _ ≤ 1 + ‖M‖ * ‖(1 + M)⁻¹‖ := add_le_add pa_norm_one_le (norm_mul_le _ _)
      _ ≤ 1 + 1 / 2 * ‖(1 + M)⁻¹‖ := by gcongr
  linarith

omit [DecidableEq ι] in
/-- Cauchy–Schwarz for the pairing `⟨y, z⟩ = Σ ȳ_a z_a`. -/
private theorem pa_cs (y z : ι → ℂ) :
    ‖star y ⬝ᵥ z‖ ≤ Real.sqrt (∑ a, ‖y a‖ ^ 2) * Real.sqrt (∑ a, ‖z a‖ ^ 2) := by
  calc ‖star y ⬝ᵥ z‖ ≤ ∑ a, ‖y a‖ * ‖z a‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
        rw [norm_mul, Pi.star_apply, norm_star]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- The pairing with an operator: `|⟨y, A x⟩| ≤ ‖A‖ ‖y‖₂ ‖x‖₂`. -/
private theorem pa_pair_op (A : Matrix ι ι ℂ) (y x : ι → ℂ) :
    ‖star y ⬝ᵥ (A *ᵥ x)‖ ≤
      ‖A‖ * (Real.sqrt (∑ a, ‖y a‖ ^ 2) * Real.sqrt (∑ a, ‖x a‖ ^ 2)) := by
  refine (pa_cs y _).trans ?_
  have h := pa_sum_le_opNorm A x
  have h2 : Real.sqrt (∑ a, ‖(A *ᵥ x) a‖ ^ 2) ≤ ‖A‖ * Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg A), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt h
  calc _ ≤ Real.sqrt (∑ a, ‖y a‖ ^ 2) * (‖A‖ * Real.sqrt (∑ a, ‖x a‖ ^ 2)) := by gcongr
    _ = _ := by ring

end Norms

section Mixed

/-- Hölder's inequality for the pairing of `‖·‖_{4/3,c}` and `‖·‖_{4,c}`. -/
private theorem pa_holder {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (u v : Site l → ℂ) :
    ∑ a, ‖u a‖ * ‖v a‖ ≤ wNorm (4 / 3) c u * wNorm 4 c v := by
  have hpq : (4 / 3 : ℝ).HolderConjugate 4 := ⟨by norm_num, by norm_num, by norm_num⟩
  have hp : (0 : ℝ) < 4 / 3 := by norm_num
  have hq : (0 : ℝ) < 4 := by norm_num
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (f := fun a => c a ^ ((1 : ℝ) / (4 / 3) - 1 / 2) * ‖u a‖)
    (g := fun a => c a ^ ((1 : ℝ) / 4 - 1 / 2) * ‖v a‖)
    (fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _))
    (fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _))
  have e : ∀ a, (c a ^ ((1 : ℝ) / (4 / 3) - 1 / 2) * ‖u a‖) *
      (c a ^ ((1 : ℝ) / 4 - 1 / 2) * ‖v a‖) = ‖u a‖ * ‖v a‖ := fun a => by
    have : c a ^ ((1 : ℝ) / (4 / 3) - 1 / 2) * c a ^ ((1 : ℝ) / 4 - 1 / 2) = 1 := by
      rw [← Real.rpow_add (hc a)]
      have : (1 : ℝ) / (4 / 3) - 1 / 2 + ((1 : ℝ) / 4 - 1 / 2) = 0 := by norm_num
      rw [this, Real.rpow_zero]
    calc _ = (c a ^ ((1 : ℝ) / (4 / 3) - 1 / 2) * c a ^ ((1 : ℝ) / 4 - 1 / 2)) *
          (‖u a‖ * ‖v a‖) := by ring
      _ = _ := by rw [this, one_mul]
  have ep : ∀ (r : ℝ) (y : Site l → ℂ) (a : Site l), 0 < r →
      (c a ^ ((1 : ℝ) / r - 1 / 2) * ‖y a‖) ^ r = c a ^ (1 - r / 2) * ‖y a‖ ^ r :=
    fun r y a hr => by
      rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _),
        ← Real.rpow_mul (hc a).le]
      congr 2
      field_simp
  simp only [e, ep (4 / 3) u _ hp, ep 4 v _ hq] at h
  exact h

private theorem pa_wNorm_nonneg {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (p : ℝ) (x : Site l → ℂ) :
    0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- A bound `|⟨y, z⟩| ≤ B‖y‖_{4/3,c}` for all `y` bounds `‖z‖_{4,c}` by `B`. -/
private theorem pa_wNorm4_le {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (z : Site l → ℂ) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ y : Site l → ℂ, ‖star y ⬝ᵥ z‖ ≤ B * wNorm (4 / 3) c y) :
    wNorm 4 c z ≤ B := by
  set S : ℝ := ∑ a, ‖z a‖ ^ 4 / c a with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a).le
  have hz4 : wNorm 4 c z = S ^ ((1 : ℝ) / 4) := by
    unfold wNorm
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have e1 : c a ^ (1 - (4 : ℝ) / 2) = (c a)⁻¹ := by
      rw [show (1 : ℝ) - 4 / 2 = -1 by norm_num, Real.rpow_neg_one]
    have e2 : ‖z a‖ ^ (4 : ℝ) = ‖z a‖ ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e1, e2]
    ring
  set y : Site l → ℂ := fun a => ((‖z a‖ ^ 2 / c a : ℝ) : ℂ) * z a with hy
  have hpair : star y ⬝ᵥ z = (S : ℂ) := by
    simp only [dotProduct, Pi.star_apply, hy, hS]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    have : star (((‖z a‖ : ℂ) ^ 2 / (c a : ℂ)) * z a) * z a =
        (‖z a‖ : ℂ) ^ 2 / (c a : ℂ) * ((starRingEnd ℂ) (z a) * z a) := by
      rw [Complex.star_def, map_mul, map_div₀, map_pow, Complex.conj_ofReal, Complex.conj_ofReal]
      ring
    rw [this, Complex.conj_mul']
    ring
  have hy43 : wNorm (4 / 3) c y = S ^ ((3 : ℝ) / 4) := by
    unfold wNorm
    rw [show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have hca := hc a
    have hn : ‖y a‖ = ‖z a‖ ^ 3 / c a := by
      simp only [hy, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (sq_nonneg ‖z a‖) hca.le)]
      ring
    rw [hn, Real.div_rpow (by positivity) hca.le]
    have e1 : (‖z a‖ ^ 3) ^ ((4 : ℝ) / 3) = ‖z a‖ ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    have e2 : c a ^ ((4 : ℝ) / 3) = c a ^ ((1 : ℝ) / 3) * c a := by
      rw [← Real.rpow_add_one hca.ne']
      norm_num
    rw [e1, e2, show (1 : ℝ) - 4 / 3 / 2 = 1 / 3 by norm_num]
    have : 0 < c a ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hca _
    field_simp
  have h1 := h y
  rw [hpair, hy43, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS0] at h1
  rw [hz4]
  rcases hS0.eq_or_lt with h0 | h0
  · rw [← h0, Real.zero_rpow (by norm_num)]
    exact hB
  · have h34 : 0 < S ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos h0 _
    have hsplit : S = S ^ ((1 : ℝ) / 4) * S ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add h0]
      norm_num
    by_contra hcon
    push Not at hcon
    have := mul_lt_mul_of_pos_right hcon h34
    linarith

/-- The mixed norm in pairing form: `|⟨y, M x⟩| ≤ t‖y‖_{4/3,c}‖x‖_{4/3,c}`. -/
private theorem pa_pair_of_mixLe {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (h : MixLe c M t) (y x : Site l → ℂ) :
    ‖star y ⬝ᵥ (M *ᵥ x)‖ ≤ t * wNorm (4 / 3) c y * wNorm (4 / 3) c x := by
  calc ‖star y ⬝ᵥ (M *ᵥ x)‖ ≤ ∑ a, ‖y a‖ * ‖(M *ᵥ x) a‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
        rw [norm_mul, Pi.star_apply, norm_star]
    _ ≤ wNorm (4 / 3) c y * wNorm 4 c (M *ᵥ x) := pa_holder hc _ _
    _ ≤ wNorm (4 / 3) c y * (t * wNorm (4 / 3) c x) :=
        mul_le_mul_of_nonneg_left (h x) (pa_wNorm_nonneg hc _ _)
    _ = _ := by ring

/-- The converse: a pairing bound gives the mixed norm bound. -/
private theorem pa_mixLe_of_pair {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ y x : Site l → ℂ,
      ‖star y ⬝ᵥ (M *ᵥ x)‖ ≤ t * wNorm (4 / 3) c y * wNorm (4 / 3) c x) : MixLe c M t :=
  fun x => pa_wNorm4_le hc _ (mul_nonneg ht (pa_wNorm_nonneg hc _ x)) fun y => by
    have := h y x
    calc _ ≤ _ := this
      _ = _ := by ring

/-- A diagonal multiplier with `|s_a| ≤ σ` has norm at most `σ` on `‖·‖_{p,c}`. -/
private theorem pa_wNorm_diag_le {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {p : ℝ} (hp : 0 < p)
    (s x : Site l → ℂ) {σ : ℝ} (hσ : 0 ≤ σ) (hs : ∀ a, ‖s a‖ ≤ σ) :
    wNorm p c (fun a => s a * x a) ≤ σ * wNorm p c x := by
  unfold wNorm
  set S : ℝ := ∑ a, c a ^ (1 - p / 2) * ‖x a‖ ^ p with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  have h1 : ∑ a, c a ^ (1 - p / 2) * ‖s a * x a‖ ^ p ≤ σ ^ p * S := by
    rw [hSdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    have h2 : ‖s a‖ ^ p ≤ σ ^ p := Real.rpow_le_rpow (norm_nonneg _) (hs a) hp.le
    have h0 := Real.rpow_nonneg (hc a).le (1 - p / 2)
    have h3 := Real.rpow_nonneg (norm_nonneg (x a)) p
    calc c a ^ (1 - p / 2) * (‖s a‖ ^ p * ‖x a‖ ^ p) =
          (c a ^ (1 - p / 2) * ‖x a‖ ^ p) * ‖s a‖ ^ p := by ring
      _ ≤ (c a ^ (1 - p / 2) * ‖x a‖ ^ p) * σ ^ p := mul_le_mul_of_nonneg_left h2 (mul_nonneg h0 h3)
      _ = _ := by ring
  have hnn : 0 ≤ ∑ a, c a ^ (1 - p / 2) * ‖s a * x a‖ ^ p := Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  calc (∑ a, c a ^ (1 - p / 2) * ‖s a * x a‖ ^ p) ^ (1 / p) ≤ (σ ^ p * S) ^ (1 / p) :=
        Real.rpow_le_rpow hnn h1 (by positivity)
    _ = σ * S ^ (1 / p) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hσ _) hS0, ← Real.rpow_mul hσ,
          mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The norms for the weights `r⁴c`: `‖y‖_{4/3,r⁴c} = ‖r y‖_{4/3,c}`. -/
private theorem pa_scale43 {c r : Site l → ℝ} (hc : ∀ a, 0 < c a) (hr : ∀ a, 0 < r a)
    (y : Site l → ℂ) :
    wNorm (4 / 3) (fun a => r a ^ 4 * c a) y =
      wNorm (4 / 3) c (fun a => ((r a : ℝ) : ℂ) * y a) := by
  unfold wNorm
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hra := hr a
  have hca := hc a
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hra,
    Real.mul_rpow hra.le (norm_nonneg _), Real.mul_rpow (by positivity) hca.le]
  have e : (r a ^ 4) ^ (1 - (4 : ℝ) / 3 / 2) = r a ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hra.le]
    norm_num
  rw [e]
  ring

end Mixed


section Core

/-- A real diagonal conjugation moves into the pairing. -/
private theorem pa_pair_diag (r : Site l → ℝ) (M : Matrix (Site l) (Site l) ℂ)
    (y x : Site l → ℂ) :
    star y ⬝ᵥ ((diagonal (fun a => ((r a : ℝ) : ℂ)) * M *
        diagonal (fun a => ((r a : ℝ) : ℂ))) *ᵥ x) =
      star (fun a => ((r a : ℝ) : ℂ) * y a) ⬝ᵥ (M *ᵥ fun a => ((r a : ℝ) : ℂ) * x a) := by
  have hd : ∀ z : Site l → ℂ, diagonal (fun a => ((r a : ℝ) : ℂ)) *ᵥ z =
      fun a => ((r a : ℝ) : ℂ) * z a := fun z => by
    ext a
    simp [mulVec_diagonal]
  rw [← mulVec_mulVec, ← mulVec_mulVec, hd x]
  simp only [dotProduct, Pi.star_apply, hd, Complex.star_def, map_mul, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- Multiplying by `r` with `|r² − 1| ≤ t`: `r ≤ 1 + t`, `|r − 1| ≤ t`. -/
private theorem pa_r_bounds {r t : ℝ} (hr : 0 < r) (h : |r ^ 2 - 1| ≤ t) :
    r ≤ 1 + t ∧ |r - 1| ≤ t := by
  have h1 : |r - 1| ≤ |r ^ 2 - 1| := by
    have : r ^ 2 - 1 = (r - 1) * (r + 1) := by ring
    rw [this, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < r + 1)]
    have : 0 ≤ |r - 1| := abs_nonneg _
    nlinarith
  refine ⟨?_, h1.trans h⟩
  have := (abs_le.1 (h1.trans h)).2
  linarith

variable {c r : Site l → ℝ} {Nw Y X' : Matrix (Site l) (Site l) ℂ} {t η ε₁ : ℝ}

/-- The common frame of the three passive lines: the new matrix is `r(N̂ + X')r` with
`N̂ = N + Y`, and the pairing bounds of `Y` and `X'`. -/
def jumpPassive_frame (c r : Site l → ℝ) (Nw Y X' : Matrix (Site l) (Site l) ℂ) (t η ε₁ : ℝ) :
    Prop :=
  (∀ a, 0 < c a) ∧ (∀ a, 0 < r a) ∧ 0 ≤ t ∧ (∀ a, |r a ^ 2 - 1| ≤ t) ∧ 0 ≤ η ∧ 0 ≤ ε₁ ∧
  (∀ y, 0 ≤ (star y ⬝ᵥ ((Nw + Y) *ᵥ y)).re) ∧
  (∀ y x : Site l → ℂ, ‖star y ⬝ᵥ (Y *ᵥ x)‖ ≤ η * wNorm (4 / 3) c y * wNorm (4 / 3) c x) ∧
  (∀ y x : Site l → ℂ, ‖star y ⬝ᵥ (X' *ᵥ x)‖ ≤
    ε₁ * Real.sqrt ((star y ⬝ᵥ ((Nw + Y) *ᵥ y)).re) *
      Real.sqrt ((star x ⬝ᵥ ((Nw + Y) *ᵥ x)).re))

/-- The weighted norm of `r y` is at most `(1 + t)` times that of `y`, and `r y − y` at most `t`. -/
private theorem pa_frame_scale (h : jumpPassive_frame c r Nw Y X' t η ε₁) (y : Site l → ℂ) :
    wNorm (4 / 3) c (fun a => ((r a : ℝ) : ℂ) * y a) ≤ (1 + t) * wNorm (4 / 3) c y ∧
    wNorm (4 / 3) c (fun a => ((r a : ℝ) : ℂ) * y a - y a) ≤ t * wNorm (4 / 3) c y := by
  obtain ⟨hc, hr, ht, hrt, -⟩ := h
  constructor
  · exact pa_wNorm_diag_le hc (by norm_num) _ y (by linarith) fun a => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr a)]
      exact (pa_r_bounds (hr a) (hrt a)).1
  · have := pa_wNorm_diag_le hc (p := 4 / 3) (by norm_num) (fun a => ((r a : ℝ) : ℂ) - 1) y ht
      fun a => by
        have := (pa_r_bounds (hr a) (hrt a)).2
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact this
    have e : (fun a => ((r a : ℝ) : ℂ) * y a - y a) = fun a => (((r a : ℝ) : ℂ) - 1) * y a := by
      funext a
      ring
    rw [e]
    exact this



/-- `⟨z, (N + Y)z⟩ ≤ (t_in + η)‖z‖²` from the bounds of `N` and `Y`. -/
private theorem pa_frame_qN (h : jumpPassive_frame c r Nw Y X' t η ε₁) {tin : ℝ}
    (hN : MixLe c Nw tin)
    (z : Site l → ℂ) :
    (star z ⬝ᵥ ((Nw + Y) *ᵥ z)).re ≤ (tin + η) * wNorm (4 / 3) c z ^ 2 := by
  obtain ⟨hc, hr, ht, hrt, hη, hε, hq, hY, hX⟩ := h
  have h1 := pa_pair_of_mixLe hc hN z z
  have h2 := hY z z
  rw [add_mulVec, dotProduct_add]
  calc (star z ⬝ᵥ (Nw *ᵥ z) + star z ⬝ᵥ (Y *ᵥ z)).re
      ≤ ‖star z ⬝ᵥ (Nw *ᵥ z) + star z ⬝ᵥ (Y *ᵥ z)‖ := Complex.re_le_norm _
    _ ≤ ‖star z ⬝ᵥ (Nw *ᵥ z)‖ + ‖star z ⬝ᵥ (Y *ᵥ z)‖ := norm_add_le _ _
    _ ≤ tin * wNorm (4 / 3) c z * wNorm (4 / 3) c z +
        η * wNorm (4 / 3) c z * wNorm (4 / 3) c z := add_le_add h1 h2
    _ = _ := by ring

/-- The pairing bound for `X'` in terms of the norms: with `q(z) ≤ τ‖z‖²`,
`|⟨y, X' x⟩| ≤ ε₁ τ ‖y‖‖x‖`. -/
private theorem pa_frame_X (h : jumpPassive_frame c r Nw Y X' t η ε₁) {τ : ℝ} (hτ : 0 ≤ τ)
    (hq : ∀ z, (star z ⬝ᵥ ((Nw + Y) *ᵥ z)).re ≤ τ * wNorm (4 / 3) c z ^ 2) (y x : Site l → ℂ) :
    ‖star y ⬝ᵥ (X' *ᵥ x)‖ ≤ ε₁ * τ * wNorm (4 / 3) c y * wNorm (4 / 3) c x := by
  obtain ⟨hc, hr, ht, hrt, hη, hε, hq0, hY, hX⟩ := h
  have hs : ∀ z, Real.sqrt ((star z ⬝ᵥ ((Nw + Y) *ᵥ z)).re) ≤
      Real.sqrt τ * wNorm (4 / 3) c z := fun z => by
    calc _ ≤ Real.sqrt (τ * wNorm (4 / 3) c z ^ 2) := Real.sqrt_le_sqrt (hq z)
      _ = _ := by rw [Real.sqrt_mul hτ, Real.sqrt_sq (pa_wNorm_nonneg hc _ z)]
  calc ‖star y ⬝ᵥ (X' *ᵥ x)‖ ≤ ε₁ * Real.sqrt ((star y ⬝ᵥ ((Nw + Y) *ᵥ y)).re) *
        Real.sqrt ((star x ⬝ᵥ ((Nw + Y) *ᵥ x)).re) := hX y x
    _ ≤ ε₁ * (Real.sqrt τ * wNorm (4 / 3) c y) * (Real.sqrt τ * wNorm (4 / 3) c x) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hs y) hε) (hs x) (Real.sqrt_nonneg _)
          (mul_nonneg hε (mul_nonneg (Real.sqrt_nonneg _) (pa_wNorm_nonneg hc _ y)))
    _ = ε₁ * (Real.sqrt τ * Real.sqrt τ) * wNorm (4 / 3) c y * wNorm (4 / 3) c x := by ring
    _ = _ := by rw [Real.mul_self_sqrt hτ]

/-- Line two of (15.4) [co:passive]: the bound for the new matrix in the weights `r⁴c`. -/
private theorem pa_core2 (h : jumpPassive_frame c r Nw Y X' t η ε₁) {tin : ℝ} (htin : 0 ≤ tin)
    (hN : MixLe c Nw tin) :
    MixLe (fun a => r a ^ 4 * c a)
      (diagonal (fun a => ((r a : ℝ) : ℂ)) * (Nw + Y + X') *
        diagonal (fun a => ((r a : ℝ) : ℂ))) ((1 + ε₁) * (tin + η)) := by
  have h' := h
  obtain ⟨hc, hr, ht, hrt, hη, hε, hq0, hY, hX⟩ := h
  have hc' : ∀ a, 0 < r a ^ 4 * c a := fun a => by
    have := hr a; have := hc a; positivity
  apply pa_mixLe_of_pair hc' (by positivity)
  intro y x
  rw [pa_pair_diag, pa_scale43 hc hr y, pa_scale43 hc hr x]
  set y' : Site l → ℂ := fun a => ((r a : ℝ) : ℂ) * y a with hy'
  set x' : Site l → ℂ := fun a => ((r a : ℝ) : ℂ) * x a with hx'
  have hqN := pa_frame_qN h' hN
  have hX' := pa_frame_X h' (by positivity : 0 ≤ tin + η) hqN y' x'
  have h1 := pa_pair_of_mixLe hc hN y' x'
  have h2 := hY y' x'
  rw [add_mulVec, dotProduct_add, add_mulVec, dotProduct_add]
  calc ‖star y' ⬝ᵥ (Nw *ᵥ x') + star y' ⬝ᵥ (Y *ᵥ x') + star y' ⬝ᵥ (X' *ᵥ x')‖
      ≤ ‖star y' ⬝ᵥ (Nw *ᵥ x')‖ + ‖star y' ⬝ᵥ (Y *ᵥ x')‖ + ‖star y' ⬝ᵥ (X' *ᵥ x')‖ :=
        norm_add₃_le
    _ ≤ tin * wNorm (4 / 3) c y' * wNorm (4 / 3) c x' + η * wNorm (4 / 3) c y' *
          wNorm (4 / 3) c x' + ε₁ * (tin + η) * wNorm (4 / 3) c y' * wNorm (4 / 3) c x' :=
        add_le_add (add_le_add h1 h2) hX'
    _ = _ := by ring



/-- Line three of (15.4) [co:passive]: the bound for the change of the passive matrix. -/
private theorem pa_core3 (h : jumpPassive_frame c r Nw Y X' t η ε₁) {B3 : ℝ} (hB3 : 0 ≤ B3)
    (hN : MixLe c Nw B3) :
    MixLe c (diagonal (fun a => ((r a : ℝ) : ℂ)) * (Nw + Y + X') *
        diagonal (fun a => ((r a : ℝ) : ℂ)) - Nw)
      (η * (1 + t) ^ 2 + ε₁ * (B3 + η) * (1 + t) ^ 2 + B3 * (t * (1 + t) + t)) := by
  have h' := h
  obtain ⟨hc, hr, ht, hrt, hη, hε, hq0, hY, hX⟩ := h
  have hK : 0 ≤ η * (1 + t) ^ 2 + ε₁ * (B3 + η) * (1 + t) ^ 2 + B3 * (t * (1 + t) + t) := by
    positivity
  apply pa_mixLe_of_pair hc hK
  intro y x
  set y' : Site l → ℂ := fun a => ((r a : ℝ) : ℂ) * y a with hy'
  set x' : Site l → ℂ := fun a => ((r a : ℝ) : ℂ) * x a with hx'
  set dy : Site l → ℂ := fun a => ((r a : ℝ) : ℂ) * y a - y a with hdy
  set dx : Site l → ℂ := fun a => ((r a : ℝ) : ℂ) * x a - x a with hdx
  rw [sub_mulVec, dotProduct_sub, pa_pair_diag]
  have key : star y' ⬝ᵥ ((Nw + Y + X') *ᵥ x') - star y ⬝ᵥ (Nw *ᵥ x) =
      star y' ⬝ᵥ (Y *ᵥ x') + star y' ⬝ᵥ (X' *ᵥ x') +
        (star dy ⬝ᵥ (Nw *ᵥ x') + star y ⬝ᵥ (Nw *ᵥ dx)) := by
    have e1 : y' = dy + y := by funext a; simp [hy', hdy]
    have e2 : x' = dx + x := by funext a; simp [hx', hdx]
    rw [add_mulVec, dotProduct_add, add_mulVec, dotProduct_add]
    conv_lhs => rw [e1]
    conv_rhs => rw [e2]
    simp only [star_add, add_dotProduct, dotProduct_add, mulVec_add]
    rw [e2, e1]
    simp only [star_add, add_dotProduct, dotProduct_add, mulVec_add]
    ring
  rw [key]
  obtain ⟨hy1, hy2⟩ := pa_frame_scale h' y
  obtain ⟨hx1, hx2⟩ := pa_frame_scale h' x
  have n0 := fun z => pa_wNorm_nonneg hc (4 / 3) z
  have h1t : 0 ≤ 1 + t := by linarith
  have p1 : wNorm (4 / 3) c y' * wNorm (4 / 3) c x' ≤
      (1 + t) ^ 2 * (wNorm (4 / 3) c y * wNorm (4 / 3) c x) := by
    calc _ ≤ ((1 + t) * wNorm (4 / 3) c y) * ((1 + t) * wNorm (4 / 3) c x) :=
          mul_le_mul hy1 hx1 (n0 _) (mul_nonneg h1t (n0 _))
      _ = _ := by ring
  have p2 : wNorm (4 / 3) c dy * wNorm (4 / 3) c x' ≤
      t * (1 + t) * (wNorm (4 / 3) c y * wNorm (4 / 3) c x) := by
    calc _ ≤ (t * wNorm (4 / 3) c y) * ((1 + t) * wNorm (4 / 3) c x) :=
          mul_le_mul hy2 hx1 (n0 _) (mul_nonneg ht (n0 _))
      _ = _ := by ring
  have p3 : wNorm (4 / 3) c y * wNorm (4 / 3) c dx ≤
      t * (wNorm (4 / 3) c y * wNorm (4 / 3) c x) := by
    calc _ ≤ wNorm (4 / 3) c y * (t * wNorm (4 / 3) c x) :=
          mul_le_mul_of_nonneg_left hx2 (n0 _)
      _ = _ := by ring
  have hqN := pa_frame_qN h' hN
  have a1 := hY y' x'
  have a2 := pa_frame_X h' (by positivity : 0 ≤ B3 + η) hqN y' x'
  have a3 := pa_pair_of_mixLe hc hN dy x'
  have a4 := pa_pair_of_mixLe hc hN y dx
  have hP := mul_nonneg (n0 y) (n0 x)
  calc ‖star y' ⬝ᵥ (Y *ᵥ x') + star y' ⬝ᵥ (X' *ᵥ x') +
        (star dy ⬝ᵥ (Nw *ᵥ x') + star y ⬝ᵥ (Nw *ᵥ dx))‖
      ≤ ‖star y' ⬝ᵥ (Y *ᵥ x')‖ + ‖star y' ⬝ᵥ (X' *ᵥ x')‖ +
        (‖star dy ⬝ᵥ (Nw *ᵥ x')‖ + ‖star y ⬝ᵥ (Nw *ᵥ dx)‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ η * wNorm (4 / 3) c y' * wNorm (4 / 3) c x' +
        ε₁ * (B3 + η) * wNorm (4 / 3) c y' * wNorm (4 / 3) c x' +
        (B3 * wNorm (4 / 3) c dy * wNorm (4 / 3) c x' + B3 * wNorm (4 / 3) c y *
          wNorm (4 / 3) c dx) := add_le_add (add_le_add a1 a2) (add_le_add a3 a4)
    _ = η * (wNorm (4 / 3) c y' * wNorm (4 / 3) c x') +
        ε₁ * (B3 + η) * (wNorm (4 / 3) c y' * wNorm (4 / 3) c x') +
        (B3 * (wNorm (4 / 3) c dy * wNorm (4 / 3) c x') + B3 * (wNorm (4 / 3) c y *
          wNorm (4 / 3) c dx)) := by ring
    _ ≤ η * ((1 + t) ^ 2 * (wNorm (4 / 3) c y * wNorm (4 / 3) c x)) +
        ε₁ * (B3 + η) * ((1 + t) ^ 2 * (wNorm (4 / 3) c y * wNorm (4 / 3) c x)) +
        (B3 * (t * (1 + t) * (wNorm (4 / 3) c y * wNorm (4 / 3) c x)) + B3 * (t *
          (wNorm (4 / 3) c y * wNorm (4 / 3) c x))) := by
        gcongr
    _ = _ := by ring



/-- The scalar inequality behind line one of (15.4) [co:passive]. -/
private theorem pa_arith {μ s a P X E W₂ W₁ lam1 ε₁ t ξ : ℝ} (hμ : 0 < μ) (hs : 7 / 8 ≤ s)
    (hst : |s - 1| ≤ t) (ha : 0 ≤ a) (hPE : |P - a| ≤ E) (hX : |X| ≤ ε₁ * P)
    (hε : 0 ≤ ε₁) (hE : E ≤ lam1 * μ * W₂) (hW : 0 ≤ W₂) (hW' : W₂ ≤ W₁)
    (hξ1 : 8 / 7 * (ε₁ + t) ≤ ξ) (hξ2 : 8 / 7 * (lam1 * (1 + ε₁)) ≤ ξ) :
    |(P + X) / (s * μ) - a / μ| ≤ ξ * (a / μ + W₁) := by
  have hs0 : 0 < s := by linarith
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hPE
  have ht0 : 0 ≤ t := (abs_nonneg _).trans hst
  have e : (P + X) / (s * μ) - a / μ = (P + X - s * a) / (s * μ) := by
    field_simp
  have hnum : |P + X - s * a| ≤ (1 + ε₁) * E + (ε₁ + t) * a := by
    have h1 : P + X - s * a = (P - a) + X + (1 - s) * a := by ring
    have h2 : |(1 - s) * a| ≤ t * a := by
      rw [abs_mul, abs_of_nonneg ha, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right hst ha
    have h3 : P ≤ a + E := by linarith [(abs_le.1 hPE).2]
    calc |P + X - s * a| = |(P - a) + X + (1 - s) * a| := by rw [h1]
      _ ≤ |P - a| + |X| + |(1 - s) * a| := (abs_add_three _ _ _)
      _ ≤ E + ε₁ * P + t * a := add_le_add (add_le_add hPE hX) h2
      _ ≤ E + ε₁ * (a + E) + t * a := by gcongr
      _ = _ := by ring
  rw [e, abs_div, abs_of_pos (mul_pos hs0 hμ), div_le_iff₀ (mul_pos hs0 hμ)]
  have hq : ξ * (a / μ + W₁) * (s * μ) ≥ ξ * (a / μ + W₁) * (7 / 8 * μ) := by
    have hξ0 : 0 ≤ ξ := le_trans (by positivity) hξ1
    have hW1 : 0 ≤ W₁ := hW.trans hW'
    have h8 : 0 ≤ a / μ + W₁ := by positivity
    exact mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hξ0 h8)
  have hξ0 : 0 ≤ ξ := le_trans (by positivity) hξ1
  have hlast : (1 + ε₁) * E + (ε₁ + t) * a ≤ ξ * (a / μ + W₁) * (7 / 8 * μ) := by
    have e1 : ξ * (a / μ + W₁) * (7 / 8 * μ) = 7 / 8 * ξ * a + 7 / 8 * ξ * (μ * W₁) := by
      field_simp
    rw [e1]
    have h5 : (1 + ε₁) * E ≤ 7 / 8 * ξ * (μ * W₁) := by
      have : (1 + ε₁) * E ≤ (1 + ε₁) * (lam1 * μ * W₂) := by gcongr
      have h6 : 7 / 8 * ξ ≥ lam1 * (1 + ε₁) := by linarith
      calc (1 + ε₁) * E ≤ (1 + ε₁) * (lam1 * μ * W₂) := this
        _ = (lam1 * (1 + ε₁)) * (μ * W₂) := by ring
        _ ≤ (7 / 8 * ξ) * (μ * W₁) := by
            apply mul_le_mul h6 (by gcongr) (by positivity)
            linarith
    have h7 : (ε₁ + t) * a ≤ 7 / 8 * ξ * a := by
      apply mul_le_mul_of_nonneg_right _ ha
      linarith
    linarith
  linarith



/-- Line one of (15.4) [co:passive] at a site: the change of the diagonal ratio. -/
private theorem pa_core1 (h : jumpPassive_frame c r Nw Y X' t η ε₁) (ht8 : t ≤ 1 / 8)
    {m W₂ W₁ lam1 ξ : ℝ} (hm : 0 < m) (hW : 0 ≤ W₂) (hW' : W₂ ≤ W₁)
    (x : Site l) (hPw : 0 ≤ (Nw x x).re) (hYd : ‖Y x x‖ ≤ lam1 * (m * c x) * W₂)
    (hξ1 : 8 / 7 * (ε₁ + t) ≤ ξ) (hξ2 : 8 / 7 * (lam1 * (1 + ε₁)) ≤ ξ) :
    |((diagonal (fun a => ((r a : ℝ) : ℂ)) * (Nw + Y + X') *
        diagonal (fun a => ((r a : ℝ) : ℂ))) x x).re / (m * (r x ^ 4 * c x)) -
      (Nw x x).re / (m * c x)| ≤ ξ * ((Nw x x).re / (m * c x) + W₁) := by
  obtain ⟨hc, hr, ht, hrt, hη, hε, hq, hY, hX⟩ := h
  have hrx := hr x
  have hcx := hc x
  have hNp : ((diagonal (fun a => ((r a : ℝ) : ℂ)) * (Nw + Y + X') *
      diagonal (fun a => ((r a : ℝ) : ℂ))) x x).re =
      r x ^ 2 * ((Nw x x).re + (Y x x).re + (X' x x).re) := by
    rw [mul_diagonal, diagonal_mul]
    simp only [Matrix.add_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, mul_zero, sub_zero, zero_mul]
    ring
  have hs : 7 / 8 ≤ r x ^ 2 := by
    have := (abs_le.1 (hrt x)).1
    linarith
  set e : Site l → ℂ := Pi.single x 1 with he
  have hee : ∀ M : Matrix (Site l) (Site l) ℂ, star e ⬝ᵥ (M *ᵥ e) = M x x := fun M => by
    simp [he]
  have hP0 : 0 ≤ (Nw x x).re + (Y x x).re := by
    have := hq e
    rwa [add_mulVec, dotProduct_add, hee, hee, Complex.add_re] at this
  have hXb : ‖X' x x‖ ≤ ε₁ * ((Nw x x).re + (Y x x).re) := by
    have := hX e e
    rw [hee] at this
    have h2 : (star e ⬝ᵥ ((Nw + Y) *ᵥ e)).re = (Nw x x).re + (Y x x).re := by
      rw [add_mulVec, dotProduct_add, hee, hee, Complex.add_re]
    rw [h2, mul_assoc, Real.mul_self_sqrt hP0] at this
    exact this
  have hXr : |(X' x x).re| ≤ ε₁ * ((Nw x x).re + (Y x x).re) :=
    (Complex.abs_re_le_norm _).trans hXb
  have hYr : |(Y x x).re| ≤ lam1 * (m * c x) * W₂ := (Complex.abs_re_le_norm _).trans hYd
  rw [hNp]
  have e1 : r x ^ 2 * ((Nw x x).re + (Y x x).re + (X' x x).re) / (m * (r x ^ 4 * c x)) =
      ((Nw x x).re + (Y x x).re + (X' x x).re) / (r x ^ 2 * (m * c x)) := by
    field_simp
  rw [e1]
  have hst : |r x ^ 2 - 1| ≤ t := hrt x
  refine pa_arith (a := (Nw x x).re) (P := (Nw x x).re + (Y x x).re) (X := (X' x x).re)
    (E := lam1 * (m * c x) * W₂) (mul_pos hm hcx) hs hst hPw ?_ hXr hε le_rfl hW hW' hξ1 hξ2
  simpa using hYr

end Core

section SpecFacts

local notation "sp" => jumpPassive_spec

/-- The sesquilinear form of a function of `L` in the eigenbasis. -/
private theorem sp_sesq {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℝ} (lam : ι → ℝ)
    (f : ℝ → ℂ) (y x : ι → ℂ) :
    star y ⬝ᵥ (sp U lam f *ᵥ x) = ∑ i, star ((Uᵀ.map Complex.ofReal *ᵥ y) i) *
      (f (lam i) * (Uᵀ.map Complex.ofReal *ᵥ x) i) := by
  unfold jumpPassive_spec
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  have h1 : star y ᵥ* U.map Complex.ofReal = star (Uᵀ.map Complex.ofReal *ᵥ y) := by
    rw [star_mulVec, ← pa_conjTranspose_map, conjTranspose_conjTranspose]
  rw [h1]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply]

/-- The imaginary part `(X − Xᴴ)/(2i)` of a complex matrix. -/
def jumpPassive_im {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (2 * Complex.I)⁻¹ • (X - Xᴴ)

local notation "imx" => jumpPassive_im

private theorem im_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι ℂ) :
    imx (X - Y) = imx X - imx Y := by
  unfold jumpPassive_im
  rw [conjTranspose_sub, ← smul_sub]
  congr 1
  abel

/-- The imaginary part commutes with a real diagonal conjugation. -/
private theorem im_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℝ)
    (X : Matrix ι ι ℂ) :
    imx (diagonal (fun a => ((r a : ℝ) : ℂ)) * X * diagonal (fun a => ((r a : ℝ) : ℂ))) =
      diagonal (fun a => ((r a : ℝ) : ℂ)) * imx X * diagonal (fun a => ((r a : ℝ) : ℂ)) := by
  have hD : (diagonal (fun a => ((r a : ℝ) : ℂ)))ᴴ = diagonal (fun a => ((r a : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.conjTranspose_apply, Complex.conj_ofReal]
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  unfold jumpPassive_im
  rw [conjTranspose_mul, conjTranspose_mul, hD, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [Matrix.mul_sub, Matrix.sub_mul]
  simp only [Matrix.mul_assoc]

/-- `Im T⁻¹ = ω (T⁻¹)ᴴ S T⁻¹` when `Tᴴ − T = 2iω S`. -/
private theorem im_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {T S : Matrix ι ι ℂ}
    (hT : IsUnit T.det) (w : ℝ) (hTS : Tᴴ - T = (2 * Complex.I * (w : ℂ)) • S) :
    imx T⁻¹ = (w : ℂ) • ((T⁻¹)ᴴ * S * T⁻¹) := by
  have hTh : IsUnit (Tᴴ).det := by
    rw [det_conjTranspose]
    exact isUnit_star.2 hT
  have h1 : T⁻¹ - (T⁻¹)ᴴ = (T⁻¹)ᴴ * (Tᴴ - T) * T⁻¹ := by
    rw [conjTranspose_nonsing_inv, Matrix.mul_sub, Matrix.sub_mul,
      nonsing_inv_mul _ hTh, Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hT,
      Matrix.mul_one]
  unfold jumpPassive_im
  rw [h1, hTS, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have h2 : (2 * Complex.I)⁻¹ * (2 * Complex.I * (w : ℂ)) = (w : ℂ) := by
    have : (2 * Complex.I) ≠ 0 := by simp
    field_simp
  rw [h2]


/-- `|⟨y, Im X x⟩| ≤ (|⟨y, X x⟩| + |⟨x, X y⟩|)/2`. -/
private theorem im_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ)
    (y x : ι → ℂ) :
    ‖star y ⬝ᵥ (imx X *ᵥ x)‖ ≤ (‖star y ⬝ᵥ (X *ᵥ x)‖ + ‖star x ⬝ᵥ (X *ᵥ y)‖) / 2 := by
  unfold jumpPassive_im
  rw [smul_mulVec, sub_mulVec, dotProduct_smul, dotProduct_sub]
  have h : star y ⬝ᵥ (Xᴴ *ᵥ x) = star (star x ⬝ᵥ (X *ᵥ y)) := by
    rw [dotProduct_mulVec, ← star_mulVec, star_dotProduct]
  rw [h, smul_eq_mul, norm_mul, norm_inv]
  have h2 : ‖(2 * Complex.I)‖ = 2 := by simp
  rw [h2]
  have := norm_sub_le (star y ⬝ᵥ (X *ᵥ x)) (star (star x ⬝ᵥ (X *ᵥ y)))
  rw [norm_star] at this
  calc 2⁻¹ * ‖star y ⬝ᵥ (X *ᵥ x) - star (star x ⬝ᵥ (X *ᵥ y))‖ ≤
        2⁻¹ * (‖star y ⬝ᵥ (X *ᵥ x)‖ + ‖star x ⬝ᵥ (X *ᵥ y)‖) := by gcongr
    _ = _ := by ring

/-- A real matrix acts on `z = x + iy` by `A x + i A y`. -/
private theorem ri_mulVec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (z : ι → ℂ) (i : ι) :
    (A.map Complex.ofReal *ᵥ z) i =
      ((A *ᵥ fun j => (z j).re) i : ℂ) + ((A *ᵥ fun j => (z j).im) i : ℂ) * Complex.I := by
  simp only [mulVec, dotProduct, map_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← Complex.re_add_im (z j)]
  ring

/-- A real quadratic bound transfers to complex vectors. -/
private theorem ri_split {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (ρ : ℝ)
    (h : ∀ u : ι → ℝ, ∑ x, (A *ᵥ u) x ^ 2 ≤ ρ * (u ⬝ᵥ (B *ᵥ u))) (z : ι → ℂ) :
    ∑ x, ‖(A.map Complex.ofReal *ᵥ z) x‖ ^ 2 ≤
      ρ * (star z ⬝ᵥ (B.map Complex.ofReal *ᵥ z)).re := by
  have hL : ∑ x, ‖(A.map Complex.ofReal *ᵥ z) x‖ ^ 2 =
      (∑ x, (A *ᵥ fun j => (z j).re) x ^ 2) + ∑ x, (A *ᵥ fun j => (z j).im) x ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ri_mulVec A z i, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    ring
  have hR : (star z ⬝ᵥ (B.map Complex.ofReal *ᵥ z)).re =
      (fun j => (z j).re) ⬝ᵥ (B *ᵥ fun j => (z j).re) +
        (fun j => (z j).im) ⬝ᵥ (B *ᵥ fun j => (z j).im) := by
    simp only [dotProduct, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.star_apply, ri_mulVec B z a, Complex.star_def]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im]
    ring
  rw [hL, hR, mul_add]
  exact add_le_add (h _) (h _)

end SpecFacts

section OpN

open scoped Matrix.Norms.L2Operator

/-- A pairing bound `|⟨z, A v⟩| ≤ ρ‖z‖₂‖v‖₂` bounds the operator norm of `A`. -/
private theorem pa_opNorm_of_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ z v : ι → ℂ, ‖star z ⬝ᵥ (A *ᵥ v)‖ ≤
      ρ * (Real.sqrt (∑ a, ‖z a‖ ^ 2) * Real.sqrt (∑ a, ‖v a‖ ^ 2))) :
    ‖A‖ ≤ ρ := by
  refine pa_opNorm_le hρ fun v => ?_
  set S : ℝ := ∑ a, ‖(A *ᵥ v) a‖ ^ 2 with hS
  set V : ℝ := ∑ a, ‖v a‖ ^ 2 with hV
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => by positivity
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun a _ => by positivity
  have h1 := h (A *ᵥ v) v
  have hpair : star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = (S : ℂ) := by
    simp only [dotProduct, Pi.star_apply, hS]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  rw [hpair, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS0, ← hS] at h1
  rcases hS0.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · have hs : 0 < Real.sqrt S := Real.sqrt_pos.2 h0
    have h2 : S = Real.sqrt S * Real.sqrt S := (Real.mul_self_sqrt hS0).symm
    have h3 : Real.sqrt S ≤ ρ * Real.sqrt V := by
      have : Real.sqrt S * Real.sqrt S ≤ ρ * (Real.sqrt S * Real.sqrt V) := by rw [← h2]; exact h1
      nlinarith
    calc S = Real.sqrt S ^ 2 := (Real.sq_sqrt hS0).symm
      _ ≤ (ρ * Real.sqrt V) ^ 2 := pow_le_pow_left₀ hs.le h3 2
      _ = ρ ^ 2 * V := by rw [mul_pow, Real.sq_sqrt hV0]

end OpN

section PassiveSpec

local notation "sp" => jumpPassive_spec
local notation "imx" => jumpPassive_im

/-- A constant function of `L` is a multiple of the identity. -/
private theorem sp_const {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℝ}
    (lam : ι → ℝ) (hU : U * Uᵀ = 1) (z : ℂ) : sp U lam (fun _ => z) = z • 1 := by
  have h := sp_smul U lam z (fun _ => 1)
  rw [sp_one lam hU] at h
  simpa using h.symm

/-- `C_ω = (L − iω)⁻¹` and `N_ω = ω(L² + ω²)⁻¹` in the eigenbasis of `L`. -/
private theorem pa_passive_spec (d : RespData l) {U : Matrix (Site l) (Site l) ℝ}
    {lam : Site l → ℝ} (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1)
    (hLc : (realL d).map Complex.ofReal = sp U lam (fun x => (x : ℂ)))
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    {w : ℝ} (hw : 0 < w) :
    passiveC d.C w = sp U lam (fun x => ((x : ℂ) - Complex.I * w)⁻¹) ∧
    (passiveC d.C w)⁻¹ = (realL d).map Complex.ofReal - (Complex.I * (w : ℂ)) • 1 ∧
    IsUnit (passiveC d.C w).det ∧
    passiveN d.C w = sp U lam (fun x => ((w / (x ^ 2 + w ^ 2) : ℝ) : ℂ)) := by
  have hf : ∀ x : ℝ, ((x : ℂ) - Complex.I * w) ≠ 0 := fun x h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  have hB0 : d.C⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) =
      sp U lam (fun x => (x : ℂ) - Complex.I * w) := by
    have e1 : d.C⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) =
        (realL d).map Complex.ofReal - (Complex.I * (w : ℂ)) • 1 := by
      rw [hroot, sub_sub, ← add_smul]
      congr 2
      push_cast
      ring
    rw [e1, hLc, ← sp_const lam hU2 (Complex.I * w), sp_sub]
  have hC : passiveC d.C w = sp U lam (fun x => ((x : ℂ) - Complex.I * w)⁻¹) := by
    rw [passiveC, hB0, sp_inv lam hU1 hU2 _ (fun i => hf _)]
  have hinv : (passiveC d.C w)⁻¹ = sp U lam (fun x => (x : ℂ) - Complex.I * w) := by
    rw [hC, sp_inv lam hU1 hU2 _ (fun i => inv_ne_zero (hf _))]
    exact sp_congr U lam fun i => inv_inv _
  refine ⟨hC, ?_, ?_, ?_⟩
  · rw [hinv, hLc, ← sp_const lam hU2 (Complex.I * w), sp_sub]
  · refine Matrix.isUnit_det_of_right_inverse (B := sp U lam (fun x => (x : ℂ) - Complex.I * w)) ?_
    rw [hC, sp_mul lam hU1, ← sp_one lam hU2]
    exact sp_congr U lam fun i => inv_mul_cancel₀ (hf _)
  · change imx (passiveC d.C w) = _
    rw [hC]
    unfold jumpPassive_im
    rw [sp_conjT, sp_sub, sp_smul]
    refine sp_congr U lam fun i => ?_
    set x := lam i with hx
    have hD : (x : ℝ) ^ 2 + w ^ 2 ≠ 0 := by positivity
    have h2 : ((x : ℂ) + Complex.I * w) ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp at this
      linarith
    have h3 : star ((x : ℂ) - Complex.I * w)⁻¹ = ((x : ℂ) + Complex.I * w)⁻¹ := by
      rw [star_inv₀, Complex.star_def]
      simp
    rw [h3]
    have hD' : ((x : ℂ) ^ 2 + (w : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hD
    have h1 := hf x
    push_cast
    field_simp
    ring_nf
    simp

/-- The matrix `(1 + L²)^{.49}` (the hypothesis matrix `|C|^{−.98}`) in the eigenbasis. -/
private theorem pa_dpow_spec (L : Matrix (Site l) (Site l) ℝ) {U : Matrix (Site l) (Site l) ℝ}
    {lam : Site l → ℝ}
    (hcfc : ∀ g : ℝ → ℝ, (cfc g L).map Complex.ofReal = sp U lam (fun x => ((g x : ℝ) : ℂ))) :
    (dpow (-0.98) L).map Complex.ofReal =
      sp U lam (fun x => (((1 + x ^ 2) ^ (0.49 : ℝ) : ℝ) : ℂ)) := by
  unfold dpow
  rw [hcfc]
  refine sp_congr U lam fun i => ?_
  norm_num

/-- The hypothesis on `J` for complex vectors. -/
private theorem pa_J_complex (L J : Matrix (Site l) (Site l) ℝ) {U : Matrix (Site l) (Site l) ℝ}
    {lam : Site l → ℝ} {ρ : ℝ}
    (hdp : (dpow (-0.98) L).map Complex.ofReal =
      sp U lam (fun x => (((1 + x ^ 2) ^ (0.49 : ℝ) : ℝ) : ℂ)))
    (hJ : ∀ u : Site l → ℝ, ∑ x, (Jᵀ *ᵥ u) x ^ 2 ≤ ρ * (u ⬝ᵥ (dpow (-0.98) L *ᵥ u)))
    (z : Site l → ℂ) :
    ∑ x, ‖(Jᵀ.map Complex.ofReal *ᵥ z) x‖ ^ 2 ≤
      ρ * (star z ⬝ᵥ (sp U lam (fun x => (((1 + x ^ 2) ^ (0.49 : ℝ) : ℝ) : ℂ)) *ᵥ z)).re := by
  have := ri_split Jᵀ (dpow (-0.98) L) ρ hJ z
  rwa [hdp] at this

/-- The coordinates in the eigenbasis of a function of `L` applied to `y`. -/
private theorem sp_hat {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℝ} (lam : ι → ℝ)
    (hU : Uᵀ * U = 1) (f : ℝ → ℂ) (y : ι → ℂ) :
    Uᵀ.map Complex.ofReal *ᵥ (sp U lam f *ᵥ y) =
      fun i => f (lam i) * (Uᵀ.map Complex.ofReal *ᵥ y) i := by
  unfold jumpPassive_spec
  have e : Uᵀ.map Complex.ofReal * (U.map Complex.ofReal * diagonal (fun i => f (lam i)) *
      Uᵀ.map Complex.ofReal) = diagonal (fun i => f (lam i)) * Uᵀ.map Complex.ofReal := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pa_unit hU, Matrix.one_mul]
  rw [mulVec_mulVec, e, ← mulVec_mulVec]
  ext i
  simp [mulVec_diagonal]

end PassiveSpec

section Hilbert

local notation "sp" => jumpPassive_spec

/-- The spectral function `λ ↦ (1 + λ²)^{.49}` of the matrix `|C|^{−.98}`, as a complex
function. -/
abbrev jumpPassive_h (x : ℝ) : ℂ := (((1 + x ^ 2) ^ (0.49 : ℝ) : ℝ) : ℂ)

/-- Both `J`-vectors of the Woodbury correction are bounded by the form of `𝔥_ω`: for a function
`φ` of `L`, `‖Jᵀ φ(L) y‖² ≤ ρ Σ |φ|²(1 + λ²)^{.49}|ŷ|²`. -/
private theorem pa_Jvec {U : Matrix (Site l) (Site l) ℝ} {lam : Site l → ℝ} (hU1 : Uᵀ * U = 1)
    {J : Matrix (Site l) (Site l) ℝ} {ρ : ℝ}
    (hJc : ∀ z : Site l → ℂ, ∑ x, ‖(Jᵀ.map Complex.ofReal *ᵥ z) x‖ ^ 2 ≤
      ρ * (star z ⬝ᵥ (sp U lam jumpPassive_h *ᵥ z)).re) (φ : ℝ → ℂ) (y : Site l → ℂ) :
    ∑ x, ‖(Jᵀ.map Complex.ofReal *ᵥ (sp U lam φ *ᵥ y)) x‖ ^ 2 ≤
      ρ * ∑ i, (‖φ (lam i)‖ ^ 2 * (1 + lam i ^ 2) ^ (0.49 : ℝ)) *
        ‖(Uᵀ.map Complex.ofReal *ᵥ y) i‖ ^ 2 := by
  refine (hJc _).trans (le_of_eq ?_)
  congr 1
  rw [sp_sesq, sp_hat lam hU1]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : star (φ (lam i) * (Uᵀ.map Complex.ofReal *ᵥ y) i) *
      (jumpPassive_h (lam i) * (φ (lam i) * (Uᵀ.map Complex.ofReal *ᵥ y) i)) =
      (((‖φ (lam i)‖ ^ 2 * (1 + lam i ^ 2) ^ (0.49 : ℝ)) *
        ‖(Uᵀ.map Complex.ofReal *ᵥ y) i‖ ^ 2 : ℝ) : ℂ) := by
    set A : ℂ := φ (lam i) * (Uᵀ.map Complex.ofReal *ᵥ y) i with hA
    have e : star A * (jumpPassive_h (lam i) * A) = jumpPassive_h (lam i) * (star A * A) := by ring
    rw [e, Complex.star_def, Complex.conj_mul', hA, norm_mul]
    unfold jumpPassive_h
    push_cast
    ring
  change (star (φ (lam i) * (Uᵀ.map Complex.ofReal *ᵥ y) i) * (jumpPassive_h (lam i) * _)).re = _
  rw [h1, Complex.ofReal_re]

/-- The dual leg bound: `Σ_λ (1 + λ²)^{−.49}|(Jz)^|² ≤ ρ‖z‖²`, from `J Jᵀ ⪯ ρ(1 + L²)^{.49}`. -/
private theorem pa_dual {U : Matrix (Site l) (Site l) ℝ} {lam : Site l → ℝ}
    (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1) {J : Matrix (Site l) (Site l) ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hJc : ∀ z : Site l → ℂ, ∑ x, ‖(Jᵀ.map Complex.ofReal *ᵥ z) x‖ ^ 2 ≤
      ρ * (star z ⬝ᵥ (sp U lam jumpPassive_h *ᵥ z)).re) (z : Site l → ℂ) :
    ∑ i, (1 + lam i ^ 2) ^ (-0.49 : ℝ) *
      ‖(Uᵀ.map Complex.ofReal *ᵥ (J.map Complex.ofReal *ᵥ z)) i‖ ^ 2 ≤ ρ * ∑ a, ‖z a‖ ^ 2 := by
  set a : Site l → ℂ := J.map Complex.ofReal *ᵥ z with ha
  set g : ℝ → ℂ := fun x => (((1 + x ^ 2) ^ (-0.49 : ℝ) : ℝ) : ℂ) with hg
  set qD : ℝ := ∑ i, (1 + lam i ^ 2) ^ (-0.49 : ℝ) *
      ‖(Uᵀ.map Complex.ofReal *ᵥ a) i‖ ^ 2 with hqD
  have hqD0 : 0 ≤ qD := Finset.sum_nonneg fun i _ => by positivity
  have h1 : star a ⬝ᵥ (sp U lam g *ᵥ a) = (qD : ℂ) := by
    rw [sp_quad]
    simp only [hqD, hg]
    push_cast
    rfl
  set u : Site l → ℂ := sp U lam g *ᵥ a with hu
  have hhg : sp U lam jumpPassive_h * sp U lam g = 1 := by
    rw [sp_mul lam hU1, ← sp_one lam hU2]
    refine sp_congr U lam fun i => ?_
    simp only [jumpPassive_h, hg]
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]
    norm_num
  have h2 : sp U lam jumpPassive_h *ᵥ u = a := by
    rw [hu, mulVec_mulVec, hhg, one_mulVec]
  have h3 : (star u ⬝ᵥ (sp U lam jumpPassive_h *ᵥ u)).re = qD := by
    rw [h2, star_dotProduct, h1]
    simp
  have h4 := hJc u
  rw [h3] at h4
  have h5 : star z ⬝ᵥ (Jᵀ.map Complex.ofReal *ᵥ u) = (qD : ℂ) := by
    rw [dotProduct_mulVec, ← pa_conjTranspose_map, ← star_mulVec, ← ha]
    exact h1
  have h6 := pa_cs z (Jᵀ.map Complex.ofReal *ᵥ u)
  rw [h5, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hqD0] at h6
  set Z : ℝ := ∑ a, ‖z a‖ ^ 2 with hZ
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun a _ => by positivity
  have h7 : qD ≤ Real.sqrt Z * Real.sqrt (ρ * qD) := h6.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h4) (Real.sqrt_nonneg _))
  have h8 : qD ^ 2 ≤ Z * (ρ * qD) := by
    calc qD ^ 2 ≤ (Real.sqrt Z * Real.sqrt (ρ * qD)) ^ 2 := pow_le_pow_left₀ hqD0 h7 2
      _ = Z * (ρ * qD) := by
          rw [mul_pow, Real.sq_sqrt hZ0, Real.sq_sqrt (mul_nonneg hρ hqD0)]
  rcases hqD0.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · nlinarith


/-- The multiplier `(x − iω)⁻¹` is bounded by `(1 + x²)^{−.49}`, for `ω ≥ 1`. -/
private theorem pa_f_le (x w : ℝ) (hw : 1 ≤ w) :
    ((x : ℂ) - Complex.I * w) ≠ 0 ∧
      ‖((x : ℂ) - Complex.I * w)⁻¹‖ ≤ (1 + x ^ 2) ^ (-0.49 : ℝ) := by
  have hn2 : ‖(x : ℂ) - Complex.I * w‖ ^ 2 = x ^ 2 + w ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have h1 : (1 + x ^ 2) ^ (0.49 : ℝ) ≤ ‖(x : ℂ) - Complex.I * w‖ := by
    have h2 : (1 + x ^ 2) ^ (0.49 : ℝ) ≤ (1 + x ^ 2) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg x]) (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h2
    refine h2.trans ?_
    rw [← Real.sqrt_sq (norm_nonneg ((x : ℂ) - Complex.I * w)), hn2]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h3 : 0 < (1 + x ^ 2) ^ (0.49 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨norm_pos_iff.1 (h3.trans_le h1), ?_⟩
  rw [norm_inv, Real.rpow_neg (by positivity)]
  exact inv_anti₀ h3 h1

end Hilbert

section HilbertOp

open scoped Matrix.Norms.L2Operator

local notation "sp" => jumpPassive_spec

/-- `‖JᵀC_ωJ‖ ≤ ρ`, from `J Jᵀ ⪯ ρ(1 + L²)^{.49}` and `|C_ω| ≤ (1 + L²)^{−.49}`. -/
private theorem pa_JCJ {U : Matrix (Site l) (Site l) ℝ} {lam : Site l → ℝ}
    (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1) {J : Matrix (Site l) (Site l) ℝ} {ρ w : ℝ}
    (hρ : 0 ≤ ρ) (hw : 1 ≤ w)
    (hJc : ∀ z : Site l → ℂ, ∑ x, ‖(Jᵀ.map Complex.ofReal *ᵥ z) x‖ ^ 2 ≤
      ρ * (star z ⬝ᵥ (sp U lam jumpPassive_h *ᵥ z)).re)
    {Cw : Matrix (Site l) (Site l) ℂ} (hCw : Cw = sp U lam (fun x => ((x : ℂ) - Complex.I * w)⁻¹)) :
    ‖Jᵀ.map Complex.ofReal * Cw * J.map Complex.ofReal‖ ≤ ρ := by
  refine pa_opNorm_of_pair _ hρ fun z v => ?_
  set a : Site l → ℂ := J.map Complex.ofReal *ᵥ z with ha
  set b : Site l → ℂ := J.map Complex.ofReal *ᵥ v with hb
  have e : star z ⬝ᵥ ((Jᵀ.map Complex.ofReal * Cw * J.map Complex.ofReal) *ᵥ v) =
      star a ⬝ᵥ (Cw *ᵥ b) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← pa_conjTranspose_map,
      ← star_mulVec]
  rw [e, hCw, sp_sesq]
  have hz := pa_dual hU1 hU2 hρ hJc z
  have hv := pa_dual hU1 hU2 hρ hJc v
  rw [← ha] at hz
  rw [← hb] at hv
  set Z : ℝ := ∑ a, ‖z a‖ ^ 2 with hZ
  set V : ℝ := ∑ a, ‖v a‖ ^ 2 with hV
  set g : Site l → ℝ := fun i => (1 + lam i ^ 2) ^ (-0.49 : ℝ) with hg
  have hg0 : ∀ i, 0 ≤ g i := fun i => by simp only [hg]; positivity
  calc ‖∑ i, star ((Uᵀ.map Complex.ofReal *ᵥ a) i) *
        (((lam i : ℂ) - Complex.I * w)⁻¹ * (Uᵀ.map Complex.ofReal *ᵥ b) i)‖
      ≤ ∑ i, (Real.sqrt (g i) * ‖(Uᵀ.map Complex.ofReal *ᵥ a) i‖) *
          (Real.sqrt (g i) * ‖(Uᵀ.map Complex.ofReal *ᵥ b) i‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_star, norm_mul]
        have := (pa_f_le (lam i) w hw).2
        have e2 : Real.sqrt (g i) * ‖(Uᵀ.map Complex.ofReal *ᵥ a) i‖ *
            (Real.sqrt (g i) * ‖(Uᵀ.map Complex.ofReal *ᵥ b) i‖) =
            g i * (‖(Uᵀ.map Complex.ofReal *ᵥ a) i‖ * ‖(Uᵀ.map Complex.ofReal *ᵥ b) i‖) := by
          have := Real.mul_self_sqrt (hg0 i)
          calc _ = (Real.sqrt (g i) * Real.sqrt (g i)) *
                (‖(Uᵀ.map Complex.ofReal *ᵥ a) i‖ * ‖(Uᵀ.map Complex.ofReal *ᵥ b) i‖) := by ring
            _ = _ := by rw [this]
        rw [e2]
        calc ‖(Uᵀ.map Complex.ofReal *ᵥ a) i‖ * (‖((lam i : ℂ) - Complex.I * w)⁻¹‖ *
              ‖(Uᵀ.map Complex.ofReal *ᵥ b) i‖) =
            ‖((lam i : ℂ) - Complex.I * w)⁻¹‖ * (‖(Uᵀ.map Complex.ofReal *ᵥ a) i‖ *
              ‖(Uᵀ.map Complex.ofReal *ᵥ b) i‖) := by ring
          _ ≤ g i * (‖(Uᵀ.map Complex.ofReal *ᵥ a) i‖ * ‖(Uᵀ.map Complex.ofReal *ᵥ b) i‖) :=
            mul_le_mul_of_nonneg_right this (by positivity)
    _ ≤ Real.sqrt (∑ i, (Real.sqrt (g i) * ‖(Uᵀ.map Complex.ofReal *ᵥ a) i‖) ^ 2) *
        Real.sqrt (∑ i, (Real.sqrt (g i) * ‖(Uᵀ.map Complex.ofReal *ᵥ b) i‖) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt (ρ * Z) * Real.sqrt (ρ * V) := by
        have hsq : ∀ c : Site l → ℂ, ∑ i, (Real.sqrt (g i) * ‖(Uᵀ.map Complex.ofReal *ᵥ c) i‖) ^ 2 =
            ∑ i, (1 + lam i ^ 2) ^ (-0.49 : ℝ) * ‖(Uᵀ.map Complex.ofReal *ᵥ c) i‖ ^ 2 := fun c => by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_pow, Real.sq_sqrt (hg0 i)]
        rw [hsq, hsq]
        exact mul_le_mul (Real.sqrt_le_sqrt hz) (Real.sqrt_le_sqrt hv) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = ρ * (Real.sqrt Z * Real.sqrt V) := by
        rw [Real.sqrt_mul hρ, Real.sqrt_mul hρ]
        have := Real.mul_self_sqrt hρ
        calc _ = (Real.sqrt ρ * Real.sqrt ρ) * (Real.sqrt Z * Real.sqrt V) := by ring
          _ = _ := by rw [this]

end HilbertOp

section Algebra

open scoped Matrix.Norms.L2Operator

local notation "imx" => jumpPassive_im

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `Bᴴ − B = 2iω·1` then `ω‖z‖ ≤ ‖B z‖` in the `ℓ²` sense. -/
private theorem pa_lower {B : Matrix ι ι ℂ} {w : ℝ} (hw : 0 < w)
    (hBh : Bᴴ - B = (2 * Complex.I * (w : ℂ)) • 1) (z : ι → ℂ) :
    w ^ 2 * ∑ a, ‖z a‖ ^ 2 ≤ ∑ a, ‖(B *ᵥ z) a‖ ^ 2 := by
  set Z : ℝ := ∑ a, ‖z a‖ ^ 2 with hZ
  set BZ : ℝ := ∑ a, ‖(B *ᵥ z) a‖ ^ 2 with hBZ
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun a _ => by positivity
  set q : ℂ := star z ⬝ᵥ (B *ᵥ z) with hq
  have h1 : star z ⬝ᵥ ((Bᴴ - B) *ᵥ z) = (2 * Complex.I * (w : ℂ)) * (Z : ℂ) := by
    rw [hBh, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [dotProduct, Pi.star_apply, hZ]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  have h2 : star z ⬝ᵥ (Bᴴ *ᵥ z) = star q := by
    rw [hq, dotProduct_mulVec, ← star_mulVec, star_dotProduct]
  have h3 : star z ⬝ᵥ ((Bᴴ - B) *ᵥ z) = star q - q := by
    rw [sub_mulVec, dotProduct_sub, h2]
  rw [h3] at h1
  have h4 : (star q - q).im = -2 * q.im := by simp; ring
  have h5 : ((2 * Complex.I * (w : ℂ)) * (Z : ℂ)).im = 2 * w * Z := by
    simp [Complex.mul_im]
  have h6 : -2 * q.im = 2 * w * Z := by rw [← h4, h1, h5]
  have h7 : w * Z ≤ ‖q‖ := by
    have h8 := Complex.abs_im_le_norm q
    have h9 := neg_le_abs q.im
    nlinarith
  have h10 : ‖q‖ ^ 2 ≤ Z * BZ := by
    have := pa_cs z (B *ᵥ z)
    calc ‖q‖ ^ 2 ≤ (Real.sqrt Z * Real.sqrt BZ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = Z * BZ := by
        rw [mul_pow, Real.sq_sqrt hZ0, Real.sq_sqrt (Finset.sum_nonneg fun a _ => by positivity)]
  rcases hZ0.eq_or_lt with h0 | h0
  · rw [← h0]
    simp only [mul_zero]
    exact Finset.sum_nonneg fun a _ => by positivity
  · have : (w * Z) ^ 2 ≤ Z * BZ := (pow_le_pow_left₀ (by positivity) h7 2).trans h10
    nlinarith

/-- `‖B⁻¹‖ ≤ 1/ω` and invertibility under `Bᴴ − B = 2iω·1`. -/
private theorem pa_inv_bound {B : Matrix ι ι ℂ} {w : ℝ} (hw : 0 < w)
    (hBh : Bᴴ - B = (2 * Complex.I * (w : ℂ)) • 1) : IsUnit B.det ∧ ‖B⁻¹‖ ≤ 1 / w := by
  have hdet : IsUnit B.det := by
    refine isUnit_iff_ne_zero.2 fun h0 => ?_
    obtain ⟨v, hv, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 := pa_lower hw hBh v
    rw [hBv] at h1
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at h1
    obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hv (funext hcon)
    have : 0 < ∑ a, ‖v a‖ ^ 2 :=
      Finset.sum_pos' (fun a _ => by positivity) ⟨a, Finset.mem_univ a, by positivity⟩
    nlinarith [sq_nonneg w, mul_pos (by positivity : 0 < w ^ 2) this]
  refine ⟨hdet, ?_⟩
  refine pa_opNorm_le (by positivity) fun x => ?_
  have h1 := pa_lower hw hBh (B⁻¹ *ᵥ x)
  rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec] at h1
  have hw2 : 0 < w ^ 2 := by positivity
  rw [div_pow, one_pow]
  calc ∑ a, ‖(B⁻¹ *ᵥ x) a‖ ^ 2 = (1 / w ^ 2) * (w ^ 2 * ∑ a, ‖(B⁻¹ *ᵥ x) a‖ ^ 2) := by
        field_simp
    _ ≤ (1 / w ^ 2) * ∑ a, ‖x a‖ ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)


/-- `Im B⁻¹ = ω (B⁻¹)ᴴ B⁻¹` under `Bᴴ − B = 2iω·1`. -/
private theorem pa_imB {B : Matrix ι ι ℂ} {w : ℝ} (hw : 0 < w)
    (hBh : Bᴴ - B = (2 * Complex.I * (w : ℂ)) • 1) :
    imx B⁻¹ = (w : ℂ) • ((B⁻¹)ᴴ * B⁻¹) := by
  have := im_inv (pa_inv_bound hw hBh).1 w (S := 1) (by rw [hBh])
  rwa [Matrix.mul_one] at this

/-- The new passive resolvent `(B − D)⁻¹ = M B⁻¹` has `Im (B − D)⁻¹ = Im B⁻¹ + ω B⁻ᴴ E B⁻¹`
with `‖E‖ ≤ 10t`, for `D = diag(a + iωb)` with `a² + b² ≤ t²`. -/
private theorem pa_T {B : Matrix ι ι ℂ} {w t : ℝ} (hw : 1 ≤ w) (ht : 0 ≤ t) (ht8 : t ≤ 1 / 8)
    (hBh : Bᴴ - B = (2 * Complex.I * (w : ℂ)) • 1) (a b : ι → ℝ)
    (hab : ∀ x, a x ^ 2 + b x ^ 2 ≤ t ^ 2) :
    ∃ E : Matrix ι ι ℂ, ‖E‖ ≤ 10 * t ∧
      IsUnit (B - diagonal (fun x => (a x : ℂ) + Complex.I * w * b x)).det ∧
      imx (B - diagonal (fun x => (a x : ℂ) + Complex.I * w * b x))⁻¹ =
        imx B⁻¹ + (w : ℂ) • ((B⁻¹)ᴴ * E * B⁻¹) := by
  have hw0 : 0 < w := by linarith
  obtain ⟨hBu, hBn⟩ := pa_inv_bound hw0 hBh
  set Ch := B⁻¹ with hCh
  set D : Matrix ι ι ℂ := diagonal (fun x => (a x : ℂ) + Complex.I * w * b x) with hD
  have hDn : ‖D‖ ≤ w * t := by
    rw [hD, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x => ?_
    have h1 : ‖(a x : ℂ) + Complex.I * w * b x‖ ^ 2 = a x ^ 2 + w ^ 2 * b x ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [h1, mul_pow]
    have hw2 : 1 ≤ w ^ 2 := by nlinarith
    have h2 : a x ^ 2 ≤ w ^ 2 * a x ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hw2) (sq_nonneg (a x))]
    nlinarith [hab x, sq_nonneg (b x), mul_nonneg (sq_nonneg w) (sq_nonneg (b x))]
  have hCD : ‖Ch * D‖ ≤ t := by
    calc ‖Ch * D‖ ≤ ‖Ch‖ * ‖D‖ := norm_mul_le _ _
      _ ≤ (1 / w) * (w * t) := mul_le_mul hBn hDn (norm_nonneg _) (by positivity)
      _ = t := by field_simp
  obtain ⟨hMu, hMn⟩ := pa_neumann (M := -(Ch * D)) (by rw [norm_neg]; linarith)
  set M := (1 + -(Ch * D))⁻¹ with hM
  have hMM : M * (1 + -(Ch * D)) = 1 := nonsing_inv_mul _ hMu
  have hM1 : M - 1 = M * (Ch * D) := by
    have h : M - M * (Ch * D) = 1 := by
      rw [← hMM, Matrix.mul_add, Matrix.mul_one, Matrix.mul_neg, ← sub_eq_add_neg]
    rw [← h]
    abel
  have hT : B - D = B * (1 + -(Ch * D)) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_neg, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hBu, Matrix.one_mul, sub_eq_add_neg]
  have hTu : IsUnit (B - D).det := by
    rw [hT, det_mul]
    exact hBu.mul hMu
  have hTi : (B - D)⁻¹ = M * Ch := by
    rw [hT, Matrix.mul_inv_rev]
  set S : Matrix ι ι ℂ := 1 + diagonal (fun x => ((b x : ℝ) : ℂ)) with hS
  have hDh : Dᴴ - D = (-(2 * Complex.I * (w : ℂ))) • diagonal (fun x => ((b x : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [hD, Matrix.diagonal_apply_eq, Complex.conj_ofReal]
      ring
    · simp [hD, Matrix.diagonal_apply_ne _ hij]
  have hTS : (B - D)ᴴ - (B - D) = (2 * Complex.I * (w : ℂ)) • S := by
    have e : (B - D)ᴴ - (B - D) = (Bᴴ - B) - (Dᴴ - D) := by
      rw [conjTranspose_sub]
      abel
    rw [e, hBh, hDh, hS, smul_add, neg_smul, sub_neg_eq_add]
  have hI := im_inv hTu w hTS
  rw [hTi] at hI ⊢
  set E : Matrix ι ι ℂ := Mᴴ * S * M - 1 with hE
  refine ⟨E, ?_, hTu, ?_⟩
  · have hbn : ‖diagonal (fun x => ((b x : ℝ) : ℂ))‖ ≤ t := by
      rw [l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg ht).mpr fun x => ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) ht).1 (by rw [sq_abs]; nlinarith [hab x, sq_nonneg (a x)])
    have hM1n : ‖M - 1‖ ≤ 2 * t := by
      rw [hM1]
      calc ‖M * (Ch * D)‖ ≤ ‖M‖ * ‖Ch * D‖ := norm_mul_le _ _
        _ ≤ 2 * t := mul_le_mul hMn hCD (norm_nonneg _) (by norm_num)
    have hMhn : ‖Mᴴ‖ ≤ 2 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hMn
    have hM1hn : ‖(M - 1)ᴴ‖ ≤ 2 * t := by rw [Matrix.l2_opNorm_conjTranspose]; exact hM1n
    have e1 : E = Mᴴ * diagonal (fun x => ((b x : ℝ) : ℂ)) * M + ((M - 1)ᴴ * M + (M - 1)) := by
      rw [hE, hS, conjTranspose_sub, conjTranspose_one, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul]
      abel
    rw [e1]
    have h2 : ‖Mᴴ * diagonal (fun x => ((b x : ℝ) : ℂ)) * M‖ ≤ 4 * t := by
      calc _ ≤ ‖Mᴴ * diagonal (fun x => ((b x : ℝ) : ℂ))‖ * ‖M‖ := norm_mul_le _ _
        _ ≤ (‖Mᴴ‖ * ‖diagonal (fun x => ((b x : ℝ) : ℂ))‖) * ‖M‖ := by
          gcongr; exact norm_mul_le _ _
        _ ≤ (2 * t) * 2 := by gcongr
        _ = 4 * t := by ring
    have h3 : ‖(M - 1)ᴴ * M + (M - 1)‖ ≤ 6 * t := by
      calc _ ≤ ‖(M - 1)ᴴ * M‖ + ‖M - 1‖ := norm_add_le _ _
        _ ≤ ‖(M - 1)ᴴ‖ * ‖M‖ + ‖M - 1‖ := by gcongr; exact norm_mul_le _ _
        _ ≤ (2 * t) * 2 + 2 * t := by gcongr
        _ = 6 * t := by ring
    calc _ ≤ ‖Mᴴ * diagonal (fun x => ((b x : ℝ) : ℂ)) * M‖ + ‖(M - 1)ᴴ * M + (M - 1)‖ :=
          norm_add_le _ _
      _ ≤ 10 * t := by linarith
  · rw [hI, pa_imB hw0 hBh, ← smul_add]
    congr 1
    have e2 : (M * Ch)ᴴ * S * (M * Ch) = Chᴴ * (E + 1) * Ch := by
      rw [hE, sub_add_cancel, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [e2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
    abel

end Algebra

section State

local notation "imx" => jumpPassive_im

/-- The pencil depends on `(J, Φ)` only through `J Φ Jᵀ`. -/
private theorem pa_pencil_eq (L J Φ M : Matrix (Site l) (Site l) ℝ) (hM : M = J * Φ * Jᵀ)
    (v : Site l → ℂ) : CommonJump.pencil L J Φ v = CommonJump.pencil L 1 M v := by
  subst hM
  simp [CommonJump.pencil]

/-- The continued state of Proposition 9 [co:jump] with a constant independent of `l`:
the fixed point `u`, the field `ν + yu`, the unchanged `𝔪, β` and `C⁺ = rL₁(u)r`. -/
private theorem pa_state (C₇ : ℝ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {l : ℕ} [NeZero l] (d : RespData l)
      (ℰ J Φ : Matrix (Site l) (Site l) ℝ) (ρ δ t KQ : ℝ), ContHyp C₇ C₀ d ℰ J Φ ρ δ t KQ →
      ∃ u : Site l → ℂ, (∀ x, ‖u x‖ ≤ t) ∧ (∀ x, 0 < 1 + (u x).im) ∧
        IsUnit (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u).det ∧
        (jumpState d ℰ t).m = d.m ∧ (jumpState d ℰ t).β = d.β ∧
        (jumpState d ℰ t).ν = (fun x => d.ν x + (d.y x : ℂ) * u x) ∧
        (jumpState d ℰ t).C =
          diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)) *
            (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u)⁻¹ *
            diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)) := by
  classical
  obtain ⟨C₀, hC₀, hcont⟩ := CommonJump.continuation C₇
  refine ⟨C₀, hC₀, ?_⟩
  intro l _ d ℰ J Φ ρ δ t KQ hH
  obtain ⟨hβ, hy, hdet, hroot, hL, hΦs, hΦJ, hρ, hδ, ht, hKQ, hJ, hΦ, h𝔥, hQ, hc1, hc2⟩ := hH
  have hw : ∀ x, 0 < jumpW d x := fun x => by
    have := hy x
    simp only [jumpW]
    positivity
  obtain ⟨u, hu, hpos, hfix, huniq, hdetP, -⟩ :=
    hcont (realL d) J Φ (jumpW d) ρ δ t KQ hL hΦs hw hρ hδ ht hKQ hJ hΦ h𝔥 hQ hc1 hc2
  have hFM : ∀ v, CommonJump.fieldMap (realL d) J Φ (jumpW d) v =
      CommonJump.fieldMap (realL d) 1 (jumpPhi d ℰ) (jumpW d) v := fun v => by
    unfold CommonJump.fieldMap
    rw [pa_pencil_eq (realL d) J Φ _ hΦJ v]
  have hfix' : CommonJump.fieldMap (realL d) 1 (jumpPhi d ℰ) (jumpW d) u = u := by
    rw [← hFM]
    exact hfix
  have hok : JumpOk d ℰ t :=
    ⟨u, ⟨hu, hfix'⟩, fun v hv => huniq v hv.1 (by rw [hFM]; exact hv.2)⟩
  have hch : hok.exists.choose = u := hok.unique hok.exists.choose_spec ⟨hu, hfix'⟩
  have hjs : jumpState d ℰ t =
      ⟨d.m, d.β, (diagonal (jumpRinv d)).map Complex.ofReal *
        (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u)⁻¹ *
        (diagonal (jumpRinv d)).map Complex.ofReal,
        fun x => d.ν x + (d.y x : ℂ) * u x⟩ := by
    rw [jumpState, dite_eq_left_of_eq_true (eq_true hok)]
    simp only [hch]
  refine ⟨u, hu, hpos, by rw [← pa_pencil_eq _ J Φ _ hΦJ]; exact hdetP, by rw [hjs],
    by rw [hjs], by rw [hjs], ?_⟩
  rw [hjs]
  have hy' : ∀ (G' : Matrix (Site l) (Site l) ℂ) (a : Site l),
      ({ m := d.m, β := d.β, G := G', ν := fun x => d.ν x + (d.y x : ℂ) * u x } :
        RespData l).y a = d.y a * (1 + (u a).im) := fun G' a => by
    change (d.ν a + (d.y a : ℂ) * u a).im = _
    simp [RespData.y]
    ring
  rw [Matrix.diagonal_map (by simp)]
  ext a b
  simp only [RespData.C, Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [hy', hy']
  have hβs := Real.sqrt_pos.2 hβ
  have ha := Real.sqrt_pos.2 (hy a)
  have hb := Real.sqrt_pos.2 (hy b)
  have hβ' : ((d.β : ℝ) : ℂ) = ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  simp only [jumpRinv, Real.sqrt_mul hβ.le, Real.sqrt_mul (hy a).le, Real.sqrt_mul (hy b).le, hβ']
  have h1 : ((Real.sqrt d.β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβs.ne'
  have h2 : ((Real.sqrt (d.y a) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have h3 : ((Real.sqrt (d.y b) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  push_cast
  field_simp

/-- A larger first constant keeps the hypotheses of `ContHyp`. -/
private theorem pa_contHyp_mono {C₇ C₀ Cp : ℝ} (h : C₀ ≤ Cp) {d : RespData l}
    {ℰ J Φ : Matrix (Site l) (Site l) ℝ} {ρ δ t KQ : ℝ} (hH : ContHyp C₇ Cp d ℰ J Φ ρ δ t KQ) :
    ContHyp C₇ C₀ d ℰ J Φ ρ δ t KQ := by
  obtain ⟨hβ, hy, hdet, hroot, hL, hΦs, hΦJ, hρ, hδ, ht, hKQ, hJ, hΦ, h𝔥, hQ, hc1, hc2⟩ := hH
  refine ⟨hβ, hy, hdet, hroot, hL, hΦs, hΦJ, hρ, hδ, ht, hKQ, hJ, hΦ, h𝔥, hQ, ?_, ?_⟩
  · refine le_trans ?_ hc1
    have : 0 ≤ KQ * ρ * (δ + t) := by
      have := hρ; have := hKQ; positivity
    nlinarith
  · refine le_trans ?_ hc2
    have : 0 ≤ KQ * ρ * δ := by
      have := hρ; have := hKQ; positivity
    nlinarith

/-- The mass of the continued state: `c⁺ = r⁴ c` with `r² = 1 + Im u`. -/
private theorem pa_mass {d d' : RespData l} {u : Site l → ℂ} (hm : d'.m = d.m) (hβ : d'.β = d.β)
    (hν : d'.ν = fun x => d.ν x + (d.y x : ℂ) * u x) (hpos : ∀ x, 0 < 1 + (u x).im) (x : Site l) :
    d'.mass x = (Real.sqrt (1 + (u x).im)) ^ 4 * d.mass x := by
  have hy : d'.y x = d.y x * (1 + (u x).im) := by
    change (d'.ν x).im = _
    rw [hν]
    simp [RespData.y]
    ring
  have h4 : (Real.sqrt (1 + (u x).im)) ^ 4 = (1 + (u x).im) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (hpos x).le]
  rw [h4, RespData.mass, RespData.mass, RespData.h, RespData.h, hy, hm, hβ]
  ring

/-- The passive resolvent of `r P⁻¹ r` at width `ω`: `r (P − i(ω−1) r²)⁻¹ r`. -/
private theorem pa_passiveC_new (r : Site l → ℝ) (hr : ∀ a, 0 < r a)
    (P : Matrix (Site l) (Site l) ℂ) (hP : IsUnit P.det) (w : ℝ) :
    passiveC (diagonal (fun a => ((r a : ℝ) : ℂ)) * P⁻¹ * diagonal (fun a => ((r a : ℝ) : ℂ))) w =
      diagonal (fun a => ((r a : ℝ) : ℂ)) *
        (P - (Complex.I * ((w - 1 : ℝ) : ℂ)) •
          (diagonal (fun a => ((r a : ℝ) : ℂ)) * diagonal (fun a => ((r a : ℝ) : ℂ))))⁻¹ *
        diagonal (fun a => ((r a : ℝ) : ℂ)) := by
  set R : Matrix (Site l) (Site l) ℂ := diagonal (fun a => ((r a : ℝ) : ℂ)) with hR
  have hRu : IsUnit R.det := by
    rw [hR, det_diagonal]
    refine isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun a _ => ?_)
    exact Complex.ofReal_ne_zero.2 (hr a).ne'
  have hRR : R⁻¹ * R = 1 := nonsing_inv_mul R hRu
  have hRR' : R * R⁻¹ = 1 := mul_nonsing_inv R hRu
  have hinv : (R * P⁻¹ * R)⁻¹ = R⁻¹ * P * R⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hP]
    simp only [Matrix.mul_assoc]
  have hmid : R⁻¹ * P * R⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) =
      R⁻¹ * (P - (Complex.I * ((w - 1 : ℝ) : ℂ)) • (R * R)) * R⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    congr 1
    rw [← Matrix.mul_assoc R⁻¹, hRR, Matrix.one_mul, hRR']
  unfold passiveC
  rw [hinv, hmid, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hRu]
  simp only [Matrix.mul_assoc]

end State

section Qform

/-- The form `Q_ω(y) = Σ_λ (1 + λ²)^{.49}/(λ² + ω²) |ŷ_λ|²` of the matrix `𝔥_ω = f_ω(L)` of (15.14)
[co:dyadwidth], in an orthonormal eigenbasis `(U, λ)` of `L`. -/
def jumpPassive_q {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℝ) (lam : ι → ℝ) (w : ℝ)
    (y : ι → ℂ) : ℝ :=
  ∑ i, ((1 + lam i ^ 2) ^ (0.49 : ℝ) / (lam i ^ 2 + w ^ 2)) *
    ‖(Uᵀ.map Complex.ofReal *ᵥ y) i‖ ^ 2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- (15.14) [co:dyadwidth] for the form `Q_ω`: `Q_ω(y) ≤ C₀ S ω^{−.02} B` when every dyadic
form `Σ_λ 2^k/(λ² + 4^k)|ŷ_λ|²` is at most `B`. -/
private theorem pa_Qle {C₀ S : ℝ} (hC₀ : 0 < C₀)
    (hd : ∀ (x w : ℝ), 1 ≤ w →
      Summable (fun k : ℕ => (2 : ℝ) ^ (-(0.02 : ℝ) * k) * min 1 ((2 : ℝ) ^ k / w) ^ 2 *
        ((2 : ℝ) ^ k / (x ^ 2 + 4 ^ k))) ∧
      (1 + x ^ 2) ^ (0.49 : ℝ) / (x ^ 2 + w ^ 2) ≤
        C₀ * ∑' k : ℕ, (2 : ℝ) ^ (-(0.02 : ℝ) * k) * min 1 ((2 : ℝ) ^ k / w) ^ 2 *
          ((2 : ℝ) ^ k / (x ^ 2 + 4 ^ k)))
    (hS : ∀ w : ℝ, 1 ≤ w →
      Summable (fun k : ℕ => (2 : ℝ) ^ (-(0.02 : ℝ) * k) * min 1 ((2 : ℝ) ^ k / w) ^ 2) ∧
      ∑' k : ℕ, (2 : ℝ) ^ (-(0.02 : ℝ) * k) * min 1 ((2 : ℝ) ^ k / w) ^ 2 ≤
        S * w ^ (-(0.02 : ℝ)))
    {U : Matrix ι ι ℝ} {lam : ι → ℝ} (y : ι → ℂ) {w : ℝ} (hw : 1 ≤ w) {B : ℝ}
    (hB : ∀ k : ℕ, ∑ i, ((2 : ℝ) ^ k / (lam i ^ 2 + 4 ^ k)) *
      ‖(Uᵀ.map Complex.ofReal *ᵥ y) i‖ ^ 2 ≤ B) :
    jumpPassive_q U lam w y ≤ C₀ * S * w ^ (-(0.02 : ℝ)) * B := by
  set n : ι → ℝ := fun i => ‖(Uᵀ.map Complex.ofReal *ᵥ y) i‖ ^ 2 with hn
  have hn0 : ∀ i, 0 ≤ n i := fun i => by positivity
  set a : ℕ → ℝ := fun k => (2 : ℝ) ^ (-(0.02 : ℝ) * k) * min 1 ((2 : ℝ) ^ k / w) ^ 2 with ha
  set g : ℕ → ι → ℝ := fun k i => (2 : ℝ) ^ k / (lam i ^ 2 + 4 ^ k) with hg
  have hw0 : 0 < w := by linarith
  have ha0 : ∀ k, 0 ≤ a k := fun k => by simp only [ha]; positivity
  have hg0 : ∀ k i, 0 ≤ g k i := fun k i => by simp only [hg]; positivity
  obtain ⟨hSs, hSt⟩ := hS w hw
  have hB0 : 0 ≤ B := (Finset.sum_nonneg fun i _ => mul_nonneg (hg0 0 i) (hn0 i)).trans (hB 0)
  have hsum : ∀ i, Summable (fun k => a k * g k i * n i) := fun i =>
    ((hd (lam i) w hw).1).mul_right (n i)
  have h1 : jumpPassive_q U lam w y ≤ ∑ i, C₀ * (∑' k, a k * g k i) * n i := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_right (hd (lam i) w hw).2 (hn0 i)
  have h2 : ∑ i, C₀ * (∑' k, a k * g k i) * n i = C₀ * ∑' k, a k * ∑ i, g k i * n i := by
    have e1 : ∀ i, C₀ * (∑' k, a k * g k i) * n i = C₀ * ∑' k, a k * g k i * n i := fun i => by
      rw [mul_assoc, ← tsum_mul_right]
    simp only [e1]
    rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun i _ => hsum i]
    congr 1
    refine tsum_congr fun k => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hsumB : Summable (fun k => a k * B) := hSs.mul_right B
  have hsumS : Summable (fun k => a k * ∑ i, g k i * n i) := by
    have := summable_sum (s := Finset.univ) fun i _ => hsum i
    refine this.congr fun k => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h3 : ∑' k, a k * ∑ i, g k i * n i ≤ ∑' k, a k * B :=
    hsumS.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (hB k) (ha0 k)) hsumB
  rw [tsum_mul_right] at h3
  calc jumpPassive_q U lam w y ≤ C₀ * ∑' k, a k * ∑ i, g k i * n i := h1.trans h2.le
    _ ≤ C₀ * ((∑' k, a k) * B) := by gcongr
    _ ≤ C₀ * ((S * w ^ (-(0.02 : ℝ))) * B) := by gcongr
    _ = C₀ * S * w ^ (-(0.02 : ℝ)) * B := by ring

end Qform

section Woodbury

open scoped Matrix.Norms.L2Operator

local notation "sp" => jumpPassive_spec

/-- `|(x − iω)⁻¹|² = 1/(x² + ω²)`. -/
private theorem pa_phi_sq (x w : ℝ) : ‖((x : ℂ) - Complex.I * w)⁻¹‖ ^ 2 = 1 / (x ^ 2 + w ^ 2) := by
  rw [norm_inv, inv_pow, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.I_im, one_mul, zero_sub, Complex.sub_im,
    Complex.mul_im, zero_add]
  rw [one_div]
  congr 1
  ring

/-- `‖Jᵀ φ(L) y‖² ≤ ρ Q_ω(y)` for `|φ|² = 1/(λ² + ω²)`. -/
private theorem pa_Jvec_Q {U : Matrix (Site l) (Site l) ℝ} {lam : Site l → ℝ} (hU1 : Uᵀ * U = 1)
    {J : Matrix (Site l) (Site l) ℝ} {ρ w : ℝ}
    (hJc : ∀ z : Site l → ℂ, ∑ x, ‖(Jᵀ.map Complex.ofReal *ᵥ z) x‖ ^ 2 ≤
      ρ * (star z ⬝ᵥ (sp U lam jumpPassive_h *ᵥ z)).re)
    (φ : ℝ → ℂ) (hφ : ∀ x, ‖φ x‖ ^ 2 = 1 / (x ^ 2 + w ^ 2)) (y : Site l → ℂ) :
    ∑ x, ‖(Jᵀ.map Complex.ofReal *ᵥ (sp U lam φ *ᵥ y)) x‖ ^ 2 ≤ ρ * jumpPassive_q U lam w y := by
  refine (pa_Jvec hU1 hJc φ y).trans (le_of_eq ?_)
  unfold jumpPassive_q
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hφ]
  ring

/-- `star y ⬝ (A x) = star (Aᴴ y) ⬝ x`. -/
private theorem pa_adj {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (y v : ι → ℂ) :
    star y ⬝ᵥ (A *ᵥ v) = star (Aᴴ *ᵥ y) ⬝ᵥ v := by
  rw [dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]

/-- The norm of `Φ` for complex vectors. -/
private theorem pa_Phi_norm (Φ : Matrix (Site l) (Site l) ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ u : Site l → ℝ, ∑ x, (Φ *ᵥ u) x ^ 2 ≤ δ ^ 2 * ∑ x, u x ^ 2) :
    ‖Φ.map Complex.ofReal‖ ≤ δ := by
  refine pa_opNorm_le hδ fun z => ?_
  have := ri_split Φ 1 (δ ^ 2) (fun u => by simpa [dotProduct, Matrix.one_mulVec, sq] using h u) z
  refine this.trans (le_of_eq ?_)
  congr 1
  simp only [Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, one_mulVec, dotProduct,
    Pi.star_apply, Complex.star_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- (15.10) [co:wood] at width `ω`: `Ĉ_ω − C_ω` has pairing bound `2δρ √Q(y) √Q(x)`. -/
private theorem pa_Z (d : RespData l) {U : Matrix (Site l) (Site l) ℝ} {lam : Site l → ℝ}
    (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1)
    (hLc : (realL d).map Complex.ofReal = sp U lam (fun x => (x : ℂ)))
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (J Φ : Matrix (Site l) (Site l) ℝ) {ρ δ w : ℝ} (hρ : 1 ≤ ρ) (hδ : 0 ≤ δ) (hρδ : ρ * δ ≤ 1 / 2)
    (hw : 1 ≤ w)
    (hJc : ∀ z : Site l → ℂ, ∑ x, ‖(Jᵀ.map Complex.ofReal *ᵥ z) x‖ ^ 2 ≤
      ρ * (star z ⬝ᵥ (sp U lam jumpPassive_h *ᵥ z)).re)
    (hΘ : ‖Φ.map Complex.ofReal‖ ≤ δ) (y x : Site l → ℂ) :
    ‖star y ⬝ᵥ ((((realL d).map Complex.ofReal + (J * Φ * Jᵀ).map Complex.ofReal -
        (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ - passiveC d.C w) *ᵥ x)‖ ≤
      2 * δ * ρ * (Real.sqrt (jumpPassive_q U lam w y) * Real.sqrt (jumpPassive_q U lam w x)) := by
  have hw0 : 0 < w := by linarith
  have hρ0 : 0 ≤ ρ := by linarith
  obtain ⟨hCw, hCwinv, hCwu, -⟩ := pa_passive_spec d hU1 hU2 hLc hroot hw0
  have hJCJ : ‖(J.map Complex.ofReal)ᵀ * passiveC d.C w * J.map Complex.ofReal‖ ≤ ρ := by
    have := pa_JCJ hU1 hU2 hρ0 hw hJc hCw
    rwa [Matrix.transpose_map] at this
  set Jc : Matrix (Site l) (Site l) ℂ := J.map Complex.ofReal with hJcdef
  set Θ : Matrix (Site l) (Site l) ℂ := Φ.map Complex.ofReal with hΘdef
  set Cw : Matrix (Site l) (Site l) ℂ := passiveC d.C w with hCwdef
  have hKn : ‖Θ * (Jcᵀ * Cw * Jc)‖ ≤ 1 / 2 := by
    calc ‖Θ * (Jcᵀ * Cw * Jc)‖ ≤ ‖Θ‖ * ‖Jcᵀ * Cw * Jc‖ := norm_mul_le _ _
      _ ≤ δ * ρ := mul_le_mul hΘ hJCJ (norm_nonneg _) hδ
      _ ≤ 1 / 2 := by linarith
  obtain ⟨hKu, hKi⟩ := pa_neumann hKn
  have hwood := CommonJump.wood Cw Jc Θ hCwu hKu
  have hB : (realL d).map Complex.ofReal + (J * Φ * Jᵀ).map Complex.ofReal -
      (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) = Cw⁻¹ + Jc * Θ * Jcᵀ := by
    rw [hCwinv, pa_map_mul, pa_map_mul, ← Matrix.transpose_map]
    abel
  rw [hB, hwood, Matrix.neg_mulVec, dotProduct_neg, norm_neg]
  set Km : Matrix (Site l) (Site l) ℂ := (1 + Θ * (Jcᵀ * Cw * Jc))⁻¹ * Θ with hKm
  have hKmn : ‖Km‖ ≤ 2 * δ := by
    calc ‖Km‖ ≤ ‖(1 + Θ * (Jcᵀ * Cw * Jc))⁻¹‖ * ‖Θ‖ := norm_mul_le _ _
      _ ≤ 2 * δ := mul_le_mul hKi hΘ (norm_nonneg _) (by norm_num)
  have e : Cw * Jc * (1 + Θ * (Jcᵀ * Cw * Jc))⁻¹ * Θ * (Jcᵀ * Cw) = Cw * Jc * Km * (Jcᵀ * Cw) := by
    simp only [hKm, Matrix.mul_assoc]
  rw [e, ← mulVec_mulVec, ← mulVec_mulVec, pa_adj]
  have hCwh : Cwᴴ = sp U lam (fun x => star (((x : ℂ) - Complex.I * w)⁻¹)) := by
    rw [hCw, sp_conjT]
  have hJh : Jcᴴ = Jcᵀ := by rw [hJcdef, pa_conjTranspose_map, Matrix.transpose_map]
  have hp : (Cw * Jc)ᴴ *ᵥ y = Jᵀ.map Complex.ofReal *ᵥ (sp U lam (fun x => star (((x : ℂ) -
      Complex.I * w)⁻¹)) *ᵥ y) := by
    rw [conjTranspose_mul, hJh, hCwh, ← mulVec_mulVec, hJcdef, Matrix.transpose_map]
  have hq : Jcᵀ *ᵥ (Cw *ᵥ x) = Jᵀ.map Complex.ofReal *ᵥ (sp U lam (fun x => ((x : ℂ) -
      Complex.I * w)⁻¹) *ᵥ x) := by
    rw [hCw, hJcdef, Matrix.transpose_map]
  rw [← mulVec_mulVec x Jcᵀ Cw, hq, hp]
  refine (pa_pair_op Km _ _).trans ?_
  set P1 := ∑ a, ‖(Jᵀ.map Complex.ofReal *ᵥ (sp U lam (fun x => star (((x : ℂ) -
      Complex.I * w)⁻¹)) *ᵥ y)) a‖ ^ 2 with hP1
  set P2 := ∑ a, ‖(Jᵀ.map Complex.ofReal *ᵥ (sp U lam (fun x => ((x : ℂ) -
      Complex.I * w)⁻¹) *ᵥ x)) a‖ ^ 2 with hP2
  have hP1b : P1 ≤ ρ * jumpPassive_q U lam w y :=
    pa_Jvec_Q hU1 hJc _ (fun x => by rw [norm_star, pa_phi_sq]) y
  have hP2b : P2 ≤ ρ * jumpPassive_q U lam w x :=
    pa_Jvec_Q hU1 hJc _ (fun x => pa_phi_sq x w) x
  have hQy : 0 ≤ jumpPassive_q U lam w y := Finset.sum_nonneg fun i _ => by
    have : 0 ≤ (1 + lam i ^ 2) ^ (0.49 : ℝ) / (lam i ^ 2 + w ^ 2) := by positivity
    positivity
  have hQx : 0 ≤ jumpPassive_q U lam w x := Finset.sum_nonneg fun i _ => by
    have : 0 ≤ (1 + lam i ^ 2) ^ (0.49 : ℝ) / (lam i ^ 2 + w ^ 2) := by positivity
    positivity
  calc ‖Km‖ * (Real.sqrt P1 * Real.sqrt P2) ≤ (2 * δ) * (Real.sqrt (ρ * jumpPassive_q U lam w y) *
        Real.sqrt (ρ * jumpPassive_q U lam w x)) := by
        gcongr
    _ = 2 * δ * ρ *
          (Real.sqrt (jumpPassive_q U lam w y) * Real.sqrt (jumpPassive_q U lam w x)) := by
        rw [Real.sqrt_mul hρ0, Real.sqrt_mul hρ0]
        have := Real.mul_self_sqrt hρ0
        calc _ = 2 * δ * (Real.sqrt ρ * Real.sqrt ρ) * (Real.sqrt (jumpPassive_q U lam w y) *
              Real.sqrt (jumpPassive_q U lam w x)) := by ring
          _ = _ := by rw [this]

end Woodbury

section NewState

open scoped Matrix.Norms.L2Operator

local notation "sp" => jumpPassive_spec
local notation "imx" => jumpPassive_im

/-- The pencil at width `ω` is `B − D` with `B = L + Φ̃ − iω` and `D = diag(Re u + iω Im u)`. -/
private theorem pa_PT (L M : Matrix (Site l) (Site l) ℝ) (u : Site l → ℂ) (w : ℝ)
    (hpos : ∀ x, 0 < 1 + (u x).im) :
    CommonJump.pencil L 1 M u - (Complex.I * ((w - 1 : ℝ) : ℂ)) •
        (diagonal (fun a => ((Real.sqrt (1 + (u a).im) : ℝ) : ℂ)) *
          diagonal (fun a => ((Real.sqrt (1 + (u a).im) : ℝ) : ℂ))) =
      (L.map Complex.ofReal + M.map Complex.ofReal - (Complex.I * (w : ℂ)) • 1) -
        diagonal (fun x => ((u x).re : ℂ) + Complex.I * w * (u x).im) := by
  ext i j
  have hsq : ((Real.sqrt (1 + (u i).im) : ℝ) : ℂ) * ((Real.sqrt (1 + (u i).im) : ℝ) : ℂ) =
      1 + ((u i).im : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hpos i).le]
    push_cast
    ring
  by_cases hij : i = j
  · subst hij
    simp only [CommonJump.pencil, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply_eq,
      Matrix.diagonal_apply_eq, Matrix.diagonal_mul_diagonal, smul_eq_mul, hsq]
    have hu := Complex.re_add_im (u i)
    push_cast
    nth_rewrite 1 [← hu]
    ring
  · simp [CommonJump.pencil, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij,
      Matrix.diagonal_mul_diagonal]

/-- `star v ⬝ v = Σ‖v‖²`. -/
private theorem pa_star_self {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    star v ⬝ᵥ v = ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

/-- `⟨y, ω Ĉᴴ E Ĉ x⟩ = ω ⟨Ĉy, E Ĉx⟩`. -/
private theorem pa_sand {ι : Type*} [Fintype ι] (Ch E : Matrix ι ι ℂ) (w : ℂ)
    (y x : ι → ℂ) :
    star y ⬝ᵥ ((w • (Chᴴ * E * Ch)) *ᵥ x) = w * (star (Ch *ᵥ y) ⬝ᵥ (E *ᵥ (Ch *ᵥ x))) := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec, pa_adj,
    conjTranspose_conjTranspose]

omit [NeZero l] in
/-- A real symmetric matrix and its complexification are Hermitian. -/
private theorem pa_herm (M : Matrix (Site l) (Site l) ℝ) (h : M.IsSymm) :
    (M.map Complex.ofReal)ᴴ = M.map Complex.ofReal := by
  rw [pa_conjTranspose_map, h.eq]

end NewState

section NewState2

open scoped Matrix.Norms.L2Operator

local notation "sp" => jumpPassive_spec
local notation "imx" => jumpPassive_im

/-- The passive state after a jump, in the frame of the incoming passive matrix. -/
private theorem pa_new_state (d d' : RespData l) (ℰ J Φ : Matrix (Site l) (Site l) ℝ)
    {U : Matrix (Site l) (Site l) ℝ} {lam : Site l → ℝ} (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1)
    (hLc : (realL d).map Complex.ofReal = sp U lam (fun x => (x : ℂ)))
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (hΦs : Φ.IsSymm) (hΦJ : jumpPhi d ℰ = J * Φ * Jᵀ)
    {ρ δ t w : ℝ} (hρ : 1 ≤ ρ) (hδ : 0 ≤ δ) (hρδ : ρ * δ ≤ 1 / 2) (hw : 1 ≤ w) (ht : 0 ≤ t)
    (ht8 : t ≤ 1 / 8)
    (hJc : ∀ z : Site l → ℂ, ∑ x, ‖(Jᵀ.map Complex.ofReal *ᵥ z) x‖ ^ 2 ≤
      ρ * (star z ⬝ᵥ (sp U lam jumpPassive_h *ᵥ z)).re)
    (hΘ : ‖Φ.map Complex.ofReal‖ ≤ δ)
    {u : Site l → ℂ} (hu : ∀ x, ‖u x‖ ≤ t) (hpos : ∀ x, 0 < 1 + (u x).im)
    (hPu : IsUnit (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u).det)
    (hC' : d'.C = diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)) *
      (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u)⁻¹ *
      diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ))) :
    ∃ Y X' : Matrix (Site l) (Site l) ℂ,
      passiveN d'.C w = diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)) *
        (passiveN d.C w + Y + X') * diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)) ∧
      (∀ y, 0 ≤ (star y ⬝ᵥ ((passiveN d.C w + Y) *ᵥ y)).re) ∧
      (∀ y x : Site l → ℂ, ‖star y ⬝ᵥ (Y *ᵥ x)‖ ≤ 2 * δ * ρ *
        (Real.sqrt (jumpPassive_q U lam w y) * Real.sqrt (jumpPassive_q U lam w x))) ∧
      (∀ y x : Site l → ℂ, ‖star y ⬝ᵥ (X' *ᵥ x)‖ ≤ 10 * t *
        Real.sqrt ((star y ⬝ᵥ ((passiveN d.C w + Y) *ᵥ y)).re) *
        Real.sqrt ((star x ⬝ᵥ ((passiveN d.C w + Y) *ᵥ x)).re)) := by
  have hw0 : 0 < w := by linarith
  set B : Matrix (Site l) (Site l) ℂ := (realL d).map Complex.ofReal + (J * Φ * Jᵀ).map
    Complex.ofReal - (Complex.I * (w : ℂ)) • 1 with hB
  have hPs : (J * Φ * Jᵀ).IsSymm := by
    unfold Matrix.IsSymm
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hΦs.eq,
      Matrix.mul_assoc]
  have hBh : Bᴴ - B = (2 * Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) := by
    rw [hB, conjTranspose_sub, conjTranspose_add, conjTranspose_smul, conjTranspose_one,
      pa_herm _ hL, pa_herm _ hPs]
    have : star (Complex.I * (w : ℂ)) = -(Complex.I * (w : ℂ)) := by
      simp
    rw [this]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
      ring
    · simp [Matrix.one_apply_ne hij]
  have hab : ∀ x, ((u x).re) ^ 2 + ((u x).im) ^ 2 ≤ t ^ 2 := fun x => by
    have h1 := hu x
    rw [← sq_le_sq₀ (norm_nonneg _) ht, Complex.sq_norm, Complex.normSq_apply] at h1
    nlinarith
  obtain ⟨E, hEn, hTu, hIm⟩ := pa_T hw ht ht8 hBh (fun x => (u x).re) (fun x => (u x).im) hab
  set r : Site l → ℝ := fun x => Real.sqrt (1 + (u x).im) with hr
  have hr0 : ∀ x, 0 < r x := fun x => Real.sqrt_pos.2 (hpos x)
  set Cw : Matrix (Site l) (Site l) ℂ := passiveC d.C w with hCw
  have hZ := pa_Z d hU1 hU2 hLc hroot J Φ hρ hδ hρδ hw hJc hΘ
  have e1 : passiveN d.C w + imx (B⁻¹ - Cw) = imx B⁻¹ := by
    rw [im_sub]
    change imx Cw + _ = _
    abel
  have hq : ∀ y : Site l → ℂ, star y ⬝ᵥ ((passiveN d.C w + imx (B⁻¹ - Cw)) *ᵥ y) =
      ((w * ∑ a, ‖(B⁻¹ *ᵥ y) a‖ ^ 2 : ℝ) : ℂ) := by
    intro y
    have e3 : (B⁻¹)ᴴ * B⁻¹ = (B⁻¹)ᴴ * (1 : Matrix (Site l) (Site l) ℂ) * B⁻¹ := by
      rw [Matrix.mul_one]
    rw [e1, pa_imB hw0 hBh, e3, pa_sand, one_mulVec, pa_star_self]
    push_cast
    rfl
  refine ⟨imx (B⁻¹ - Cw), (w : ℂ) • ((B⁻¹)ᴴ * E * B⁻¹), ?_, ?_, ?_, ?_⟩
  · rw [e1]
    have e2 : passiveC d'.C w = diagonal (fun x => ((r x : ℝ) : ℂ)) * (B - diagonal (fun x =>
        ((u x).re : ℂ) + Complex.I * w * (u x).im))⁻¹ * diagonal (fun x => ((r x : ℝ) : ℂ)) := by
      rw [hC', pa_passiveC_new r hr0 _ hPu w, hΦJ, pa_PT _ _ u w hpos]
    change imx (passiveC d'.C w) = _
    rw [e2, im_diag, hIm]
  · intro y
    rw [hq y, Complex.ofReal_re]
    have : 0 ≤ ∑ a, ‖(B⁻¹ *ᵥ y) a‖ ^ 2 := Finset.sum_nonneg fun a _ => by positivity
    positivity
  · intro y x
    refine (im_pair _ y x).trans ?_
    have h1 : ‖star y ⬝ᵥ ((B⁻¹ - Cw) *ᵥ x)‖ ≤ 2 * δ * ρ *
        (Real.sqrt (jumpPassive_q U lam w y) * Real.sqrt (jumpPassive_q U lam w x)) := hZ y x
    have h2 : ‖star x ⬝ᵥ ((B⁻¹ - Cw) *ᵥ y)‖ ≤ 2 * δ * ρ *
        (Real.sqrt (jumpPassive_q U lam w x) * Real.sqrt (jumpPassive_q U lam w y)) := hZ x y
    rw [mul_comm (Real.sqrt (jumpPassive_q U lam w x))] at h2
    linarith
  · intro y x
    rw [pa_sand, hq y, hq x, Complex.ofReal_re, Complex.ofReal_re, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hw0]
    have hSy : 0 ≤ ∑ a, ‖(B⁻¹ *ᵥ y) a‖ ^ 2 := Finset.sum_nonneg fun a _ => by positivity
    have hSx : 0 ≤ ∑ a, ‖(B⁻¹ *ᵥ x) a‖ ^ 2 := Finset.sum_nonneg fun a _ => by positivity
    have h1 := pa_pair_op E (B⁻¹ *ᵥ y) (B⁻¹ *ᵥ x)
    rw [Real.sqrt_mul hw0.le, Real.sqrt_mul hw0.le]
    have hsw := Real.mul_self_sqrt hw0.le
    calc w * ‖star (B⁻¹ *ᵥ y) ⬝ᵥ (E *ᵥ (B⁻¹ *ᵥ x))‖
        ≤ w * (‖E‖ * (Real.sqrt (∑ a, ‖(B⁻¹ *ᵥ y) a‖ ^ 2) *
          Real.sqrt (∑ a, ‖(B⁻¹ *ᵥ x) a‖ ^ 2))) := by gcongr
      _ ≤ w * ((10 * t) * (Real.sqrt (∑ a, ‖(B⁻¹ *ᵥ y) a‖ ^ 2) *
          Real.sqrt (∑ a, ‖(B⁻¹ *ᵥ x) a‖ ^ 2))) := by gcongr
      _ = 10 * t * (Real.sqrt w * Real.sqrt (∑ a, ‖(B⁻¹ *ᵥ y) a‖ ^ 2)) *
          (Real.sqrt w * Real.sqrt (∑ a, ‖(B⁻¹ *ᵥ x) a‖ ^ 2)) := by
        calc _ = 10 * t * (Real.sqrt w * Real.sqrt w) * (Real.sqrt (∑ a, ‖(B⁻¹ *ᵥ y) a‖ ^ 2) *
            Real.sqrt (∑ a, ‖(B⁻¹ *ᵥ x) a‖ ^ 2)) := by rw [hsw]; ring
          _ = _ := by ring

end NewState2

section Bounds

local notation "sp" => jumpPassive_spec

/-- The dyadic forms of the incoming passive matrix `N_{2^k}` at a vector `y`. -/
private theorem pa_dyadForm (d : RespData l) {U : Matrix (Site l) (Site l) ℝ} {lam : Site l → ℝ}
    (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1)
    (hLc : (realL d).map Complex.ofReal = sp U lam (fun x => (x : ℂ)))
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (k : ℕ) (y : Site l → ℂ) :
    ∑ i, ((2 : ℝ) ^ k / (lam i ^ 2 + 4 ^ k)) * ‖(Uᵀ.map Complex.ofReal *ᵥ y) i‖ ^ 2 =
      (star y ⬝ᵥ (passiveN d.C ((2 : ℝ) ^ k) *ᵥ y)).re := by
  have hk : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  obtain ⟨-, -, -, hN⟩ := pa_passive_spec d hU1 hU2 hLc hroot hk
  rw [hN, sp_quad, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
  congr 1
  rw [show ((2 : ℝ) ^ k) ^ 2 = 4 ^ k by rw [← pow_mul, mul_comm, pow_mul]; norm_num]

/-- (15.14) [co:dyadwidth] for the matrix `𝔥_ω`: the mixed-norm bound and the diagonal bound. -/
private theorem pa_Qbounds (d : RespData l) {U : Matrix (Site l) (Site l) ℝ} {lam : Site l → ℝ}
    (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1)
    (hLc : (realL d).map Complex.ofReal = sp U lam (fun x => (x : ℂ)))
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    {Cd S C M₁ A : ℝ} (hCd : 0 < Cd)
    (hd : ∀ (x w : ℝ), 1 ≤ w →
      Summable (fun k : ℕ => (2 : ℝ) ^ (-(0.02 : ℝ) * k) * min 1 ((2 : ℝ) ^ k / w) ^ 2 *
        ((2 : ℝ) ^ k / (x ^ 2 + 4 ^ k))) ∧
      (1 + x ^ 2) ^ (0.49 : ℝ) / (x ^ 2 + w ^ 2) ≤
        Cd * ∑' k : ℕ, (2 : ℝ) ^ (-(0.02 : ℝ) * k) * min 1 ((2 : ℝ) ^ k / w) ^ 2 *
          ((2 : ℝ) ^ k / (x ^ 2 + 4 ^ k)))
    (hS : ∀ w : ℝ, 1 ≤ w →
      Summable (fun k : ℕ => (2 : ℝ) ^ (-(0.02 : ℝ) * k) * min 1 ((2 : ℝ) ^ k / w) ^ 2) ∧
      ∑' k : ℕ, (2 : ℝ) ^ (-(0.02 : ℝ) * k) * min 1 ((2 : ℝ) ^ k / w) ^ 2 ≤
        S * w ^ (-(0.02 : ℝ)))
    (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a)
    (hdiag : ∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d.C w x x).re / (d.m * d.mass x) ≤ C)
    (hmix : ∀ w : ℝ, 1 ≤ w → MixLe d.mass (passiveN d.C w) (M₁ * A ^ 2)) {w : ℝ} (hw : 1 ≤ w) :
    (∀ y : Site l → ℂ, jumpPassive_q U lam w y ≤
      Cd * S * w ^ (-(0.02 : ℝ)) * (M₁ * A ^ 2 * wNorm (4 / 3) d.mass y ^ 2)) ∧
    (∀ x : Site l, jumpPassive_q U lam w (Pi.single x 1) ≤
      Cd * S * w ^ (-(0.02 : ℝ)) * (C * (d.m * d.mass x))) := by
  refine ⟨fun y => pa_Qle hCd hd hS y hw fun k => ?_, fun x => pa_Qle hCd hd hS _ hw fun k => ?_⟩
  · rw [pa_dyadForm d hU1 hU2 hLc hroot k y]
    have hk : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    refine (Complex.re_le_norm _).trans ((pa_pair_of_mixLe hc (hmix _ hk) y y).trans ?_)
    rw [sq]
    exact le_of_eq (by ring)
  · rw [pa_dyadForm d hU1 hU2 hLc hroot k]
    have hk : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have h1 := hdiag _ hk x
    rw [div_le_iff₀ (mul_pos hm (hc x))] at h1
    have e : (star (Pi.single x (1 : ℂ)) ⬝ᵥ (passiveN d.C ((2 : ℝ) ^ k) *ᵥ Pi.single x 1)) =
        passiveN d.C ((2 : ℝ) ^ k) x x := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [e]
    exact h1

end Bounds

section Final

local notation "sp" => jumpPassive_spec

/-- The mixed norm of a unit vector is positive. -/
private theorem pa_wNorm_single_pos {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (a : Site l) :
    0 < wNorm (4 / 3) c (Pi.single a 1) := by
  unfold wNorm
  apply Real.rpow_pos_of_pos
  rw [Finset.sum_eq_single a]
  · simp [Real.rpow_pos_of_pos (hc a)]
  · intro b _ hb
    simp [hb]
  · simp

/-- A mixed-norm bound has a nonnegative constant. -/
private theorem pa_mixLe_nonneg {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (h : MixLe c M t) : 0 ≤ t := by
  obtain ⟨a⟩ := (inferInstance : Nonempty (Site l))
  have h1 := h (Pi.single a 1)
  have h2 := pa_wNorm_nonneg hc 4 (M *ᵥ Pi.single a (1 : ℂ))
  have h3 := pa_wNorm_single_pos hc a
  by_contra hneg
  push Not at hneg
  nlinarith [mul_neg_of_neg_of_pos hneg h3]

/-- A mixed-norm bound can be enlarged. -/
private theorem pa_mixLe_mono {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    {M : Matrix (Site l) (Site l) ℂ} {a b : ℝ} (h : MixLe c M a) (hab : a ≤ b) : MixLe c M b :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right hab (pa_wNorm_nonneg hc _ x))

/-- The diagonal of `N_ω` is nonnegative. -/
private theorem pa_N_diag_nonneg (d : RespData l) {U : Matrix (Site l) (Site l) ℝ}
    {lam : Site l → ℝ} (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1)
    (hLc : (realL d).map Complex.ofReal = sp U lam (fun x => (x : ℂ)))
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    {w : ℝ} (hw : 0 < w) (x : Site l) : 0 ≤ (passiveN d.C w x x).re := by
  obtain ⟨-, -, -, hN⟩ := pa_passive_spec d hU1 hU2 hLc hroot hw
  rw [hN, sp_diag, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
  positivity

/-- The `Y` pairing bound in the norm `‖·‖_{4/3,c}`. -/
private theorem pa_eta {Q : (Site l → ℂ) → ℝ} {Y : Matrix (Site l) (Site l) ℂ} {c : Site l → ℝ}
    {ε₀ K : ℝ} (hε : 0 ≤ ε₀) (hK : 0 ≤ K) (hc : ∀ a, 0 < c a)
    (hQ : ∀ y, Q y ≤ K * wNorm (4 / 3) c y ^ 2)
    (hY : ∀ y x, ‖star y ⬝ᵥ (Y *ᵥ x)‖ ≤ ε₀ * (Real.sqrt (Q y) * Real.sqrt (Q x)))
    (y x : Site l → ℂ) :
    ‖star y ⬝ᵥ (Y *ᵥ x)‖ ≤ ε₀ * K * wNorm (4 / 3) c y * wNorm (4 / 3) c x := by
  refine (hY y x).trans ?_
  have hsq : ∀ z : Site l → ℂ, Real.sqrt (Q z) ≤ Real.sqrt K * wNorm (4 / 3) c z := fun z => by
    calc Real.sqrt (Q z) ≤ Real.sqrt (K * wNorm (4 / 3) c z ^ 2) := Real.sqrt_le_sqrt (hQ z)
      _ = _ := by rw [Real.sqrt_mul hK, Real.sqrt_sq (pa_wNorm_nonneg hc _ z)]
  have hKK := Real.mul_self_sqrt hK
  calc ε₀ * (Real.sqrt (Q y) * Real.sqrt (Q x))
      ≤ ε₀ * ((Real.sqrt K * wNorm (4 / 3) c y) * (Real.sqrt K * wNorm (4 / 3) c x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hsq y) (hsq x) (Real.sqrt_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (pa_wNorm_nonneg hc _ y))) hε
    _ = ε₀ * K * wNorm (4 / 3) c y * wNorm (4 / 3) c x := by
        calc _ = ε₀ * (Real.sqrt K * Real.sqrt K) * wNorm (4 / 3) c y * wNorm (4 / 3) c x := by
              ring
          _ = _ := by rw [hKK]

/-- The scalar inequalities closing the three lines of (15.4) [co:passive]. -/
private theorem pa_arith2 {P t Cp C₁ C M₁ ξ A2 W2 κ : ℝ} (hP : 0 ≤ P) (ht : 0 ≤ t)
    (ht8 : t ≤ 1 / 8) (hC₁ : 0 ≤ C₁) (hC : 0 ≤ C) (hM₁ : 1 ≤ M₁) (hA2 : 0 ≤ A2)
    (hCp1 : 30 ≤ Cp) (hCp2 : 30 * C₁ ≤ Cp) (hCp3 : 30 * C₁ * C ≤ Cp)
    (hξ : Cp * M₁ * (P + t) ≤ ξ) (hPC : 2 * C₁ * P ≤ 1) (hW0 : 0 ≤ W2) (hW1 : W2 ≤ 1)
    (hκ : κ = 2 * P * C₁ * W2) :
    8 / 7 * (10 * t + t) ≤ ξ ∧ 8 / 7 * ((2 * P * C₁ * C) * (1 + 10 * t)) ≤ ξ ∧ 10 * t ≤ ξ ∧
    (1 + 10 * t) * ((2 * P * C₁) * M₁ * A2) ≤ ξ * A2 ∧
    (κ * (M₁ * A2)) * (1 + t) ^ 2 + (10 * t) * ((M₁ * A2) + κ * (M₁ * A2)) * (1 + t) ^ 2 +
      (M₁ * A2) * (t * (1 + t) + t) ≤ ξ * A2 := by
  have hM0 : 0 ≤ M₁ := by linarith
  have hCp0 : 0 ≤ Cp := by linarith
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hκ1 : κ ≤ 2 * P * C₁ := by
    rw [hκ]
    have : 0 ≤ 2 * P * C₁ := by positivity
    nlinarith
  have hκ2 : κ ≤ 1 := by nlinarith
  have hXP : Cp * M₁ * P ≤ ξ := by
    have : 0 ≤ Cp * M₁ * t := by positivity
    nlinarith
  have hXt : Cp * M₁ * t ≤ ξ := by
    have : 0 ≤ Cp * M₁ * P := by positivity
    nlinarith
  have hMP : 0 ≤ M₁ * P := by positivity
  have hMt : 0 ≤ M₁ * t := by positivity
  have h1 : 30 * C₁ * (M₁ * P) ≤ ξ := by nlinarith [mul_le_mul_of_nonneg_right hCp2 hMP]
  have h2 : 30 * C₁ * C * (M₁ * P) ≤ ξ := by nlinarith [mul_le_mul_of_nonneg_right hCp3 hMP]
  have h3 : 30 * (M₁ * t) ≤ ξ := by nlinarith [mul_le_mul_of_nonneg_right hCp1 hMt]
  have hP1 : P * M₁ ≥ P := by nlinarith
  have ht1 : t * M₁ ≥ t := by nlinarith
  refine ⟨by nlinarith, ?_, by nlinarith, ?_, ?_⟩
  · have : 0 ≤ P * C₁ * C := by positivity
    have h4 : 0 ≤ C₁ * C * (M₁ * P - P) := by
      have : 0 ≤ M₁ * P - P := by nlinarith
      positivity
    nlinarith
  · have h5 : (1 + 10 * t) * (2 * P * C₁) ≤ (9 / 4) * (2 * P * C₁) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h6 : (1 + 10 * t) * (2 * P * C₁) * M₁ ≤ ξ := by
      calc (1 + 10 * t) * (2 * P * C₁) * M₁ ≤ (9 / 4) * (2 * P * C₁) * M₁ :=
            mul_le_mul_of_nonneg_right h5 hM0
        _ = (9 / 2) * C₁ * (M₁ * P) := by ring
        _ ≤ 30 * C₁ * (M₁ * P) := by
            have : 0 ≤ C₁ * (M₁ * P) := by positivity
            nlinarith
        _ ≤ ξ := h1
    calc (1 + 10 * t) * ((2 * P * C₁) * M₁ * A2) = ((1 + 10 * t) * (2 * P * C₁) * M₁) * A2 := by
          ring
      _ ≤ ξ * A2 := mul_le_mul_of_nonneg_right h6 hA2
  · have e1 : (1 + t) ^ 2 ≤ 81 / 64 := by nlinarith
    have e2 : t * (1 + t) + t ≤ 17 / 8 * t := by nlinarith
    have hbr : κ * (1 + t) ^ 2 + (10 * t) * (1 + κ) * (1 + t) ^ 2 + (t * (1 + t) + t) ≤
        3 * P * C₁ + 28 * t := by
      have a1 : κ * (1 + t) ^ 2 ≤ κ * (81 / 64) := mul_le_mul_of_nonneg_left e1 hκ0
      have a2 : (10 * t) * (1 + κ) * (1 + t) ^ 2 ≤ (10 * t) * 2 * (81 / 64) := by
        have : (10 * t) * (1 + κ) ≤ (10 * t) * 2 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        calc (10 * t) * (1 + κ) * (1 + t) ^ 2 ≤ (10 * t) * 2 * (1 + t) ^ 2 :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ ≤ (10 * t) * 2 * (81 / 64) := mul_le_mul_of_nonneg_left e1 (by positivity)
      have a3 : κ * (81 / 64) ≤ 2 * P * C₁ * (81 / 64) :=
        mul_le_mul_of_nonneg_right hκ1 (by norm_num)
      have : 0 ≤ P * C₁ := by positivity
      nlinarith
    have hK : (κ * (M₁ * A2)) * (1 + t) ^ 2 + (10 * t) * ((M₁ * A2) + κ * (M₁ * A2)) * (1 + t) ^ 2 +
        (M₁ * A2) * (t * (1 + t) + t) =
        (M₁ * A2) * (κ * (1 + t) ^ 2 + (10 * t) * (1 + κ) * (1 + t) ^ 2 + (t * (1 + t) + t)) := by
      ring
    rw [hK]
    have h7 : M₁ * (3 * P * C₁ + 28 * t) ≤ ξ := by
      calc M₁ * (3 * P * C₁ + 28 * t) = 3 * C₁ * (M₁ * P) + 28 * (M₁ * t) := by ring
        _ ≤ ξ := by nlinarith
    calc (M₁ * A2) * (κ * (1 + t) ^ 2 + (10 * t) * (1 + κ) * (1 + t) ^ 2 + (t * (1 + t) + t))
        ≤ (M₁ * A2) * (3 * P * C₁ + 28 * t) := mul_le_mul_of_nonneg_left hbr (by positivity)
      _ = (M₁ * (3 * P * C₁ + 28 * t)) * A2 := by ring
      _ ≤ ξ * A2 := mul_le_mul_of_nonneg_right h7 hA2

end Final

section Main

local notation "sp" => jumpPassive_spec

/-- The three lines of (15.4) [co:passive] from the spectral data and the fixed-point facts. -/
private theorem pa_main (d d' : RespData l) (ℰ J Φ : Matrix (Site l) (Site l) ℝ)
    {U : Matrix (Site l) (Site l) ℝ} {lam : Site l → ℝ} (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1)
    (hLc : (realL d).map Complex.ofReal = sp U lam (fun x => (x : ℂ)))
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hdp : (dpow (-0.98) (realL d)).map Complex.ofReal =
      sp U lam (fun x => (((1 + x ^ 2) ^ (0.49 : ℝ) : ℝ) : ℂ)))
    (hL : (realL d).IsSymm) (hΦs : Φ.IsSymm) (hΦJ : jumpPhi d ℰ = J * Φ * Jᵀ)
    {ρ δ t Cp Cd S C M₁ A ξ : ℝ} (hρ : 1 ≤ ρ) (hδ : 0 ≤ δ) (ht : 0 ≤ t) (hM₁ : 1 ≤ M₁)
    (hJ : ∀ u : Site l → ℝ, ∑ x, (Jᵀ *ᵥ u) x ^ 2 ≤ ρ * (u ⬝ᵥ (dpow (-0.98) (realL d) *ᵥ u)))
    (hΦ : ∀ u : Site l → ℝ, ∑ x, (Φ *ᵥ u) x ^ 2 ≤ δ ^ 2 * ∑ x, u x ^ 2)
    (ht8 : t ≤ 1 / 8) (hρδ : ρ * δ ≤ 1 / 2) (hPC : 2 * (Cd * S) * (ρ * δ) ≤ 1)
    (hCp1 : 30 ≤ Cp) (hCp2 : 30 * (Cd * S) ≤ Cp) (hCp3 : 30 * (Cd * S) * C ≤ Cp) (hC : 0 ≤ C)
    (hξ : Cp * M₁ * (ρ * δ + t) ≤ ξ) (hCd : 0 < Cd) (hS0 : 0 < S)
    (hd : ∀ (x w : ℝ), 1 ≤ w →
      Summable (fun k : ℕ => (2 : ℝ) ^ (-(0.02 : ℝ) * k) * min 1 ((2 : ℝ) ^ k / w) ^ 2 *
        ((2 : ℝ) ^ k / (x ^ 2 + 4 ^ k))) ∧
      (1 + x ^ 2) ^ (0.49 : ℝ) / (x ^ 2 + w ^ 2) ≤
        Cd * ∑' k : ℕ, (2 : ℝ) ^ (-(0.02 : ℝ) * k) * min 1 ((2 : ℝ) ^ k / w) ^ 2 *
          ((2 : ℝ) ^ k / (x ^ 2 + 4 ^ k)))
    (hS : ∀ w : ℝ, 1 ≤ w →
      Summable (fun k : ℕ => (2 : ℝ) ^ (-(0.02 : ℝ) * k) * min 1 ((2 : ℝ) ^ k / w) ^ 2) ∧
      ∑' k : ℕ, (2 : ℝ) ^ (-(0.02 : ℝ) * k) * min 1 ((2 : ℝ) ^ k / w) ^ 2 ≤
        S * w ^ (-(0.02 : ℝ)))
    (hm : 0 < d.m) (hy : ∀ x, 0 < d.y x)
    (hdiag : ∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d.C w x x).re / (d.m * d.mass x) ≤ C)
    (hmix : ∀ w : ℝ, 1 ≤ w → MixLe d.mass (passiveN d.C w) (M₁ * A ^ 2))
    {u : Site l → ℂ} (hu : ∀ x, ‖u x‖ ≤ t) (hpos : ∀ x, 0 < 1 + (u x).im)
    (hPu : IsUnit (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u).det)
    (hm' : d'.m = d.m) (hβ' : d'.β = d.β)
    (hν : d'.ν = fun x => d.ν x + (d.y x : ℂ) * u x)
    (hC' : d'.C = diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)) *
      (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u)⁻¹ *
      diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)))
    (hβpos : 0 < d.β) :
    JumpPassive d d' ξ A := by
  intro w hw
  have hw0 : 0 < w := by linarith
  have hc : ∀ a, 0 < d.mass a := fun a => by
    simp only [RespData.mass, RespData.h]
    have := hy a
    have := hm
    positivity
  set r : Site l → ℝ := fun a => Real.sqrt (1 + (u a).im) with hr
  have hr0 : ∀ a, 0 < r a := fun a => Real.sqrt_pos.2 (hpos a)
  have hmass : ∀ a, d'.mass a = r a ^ 4 * d.mass a := fun a => pa_mass hm' hβ' hν hpos a
  have hc' : ∀ a, 0 < r a ^ 4 * d.mass a := fun a => by have := hr0 a; have := hc a; positivity
  have hJc := pa_J_complex (realL d) J hdp hJ
  have hΘ := pa_Phi_norm Φ hδ hΦ
  obtain ⟨Y, X', hNp, hPSD, hY, hX⟩ := pa_new_state d d' ℰ J Φ hU1 hU2 hLc hroot hL hΦs hΦJ hρ hδ
    hρδ hw ht ht8 hJc hΘ hu hpos hPu hC'
  obtain ⟨hQ1, hQ2⟩ := pa_Qbounds d hU1 hU2 hLc hroot hCd hd hS hm hc hdiag hmix hw
  have hW0 : 0 ≤ w ^ (-(0.02 : ℝ)) := Real.rpow_nonneg hw0.le _
  have hW1 : w ^ (-(0.02 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hw (by norm_num)
  have hW21 : w ^ (-(0.02 : ℝ)) ≤ w ^ (-(0.015 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hw (by norm_num)
  set W₂ := w ^ (-(0.02 : ℝ)) with hW₂
  set W₁ := w ^ (-(0.015 : ℝ)) with hW₁
  set C₁ := Cd * S with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hA2 : 0 ≤ A ^ 2 := sq_nonneg A
  have hP0 : 0 ≤ ρ * δ := mul_nonneg (by linarith) hδ
  set P := ρ * δ with hP
  set κ := 2 * P * C₁ * W₂ with hκ
  obtain ⟨hl1, hl2, hl3, hl4, hl5⟩ := pa_arith2 (A2 := A ^ 2) (W2 := W₂) (κ := κ) hP0 ht ht8 hC₁0 hC
    hM₁ hA2 hCp1 hCp2 hCp3 hξ hPC hW0 hW1 hκ
  set K := C₁ * W₂ * (M₁ * A ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  have hQ : ∀ y : Site l → ℂ, jumpPassive_q U lam w y ≤ K * wNorm (4 / 3) d.mass y ^ 2 :=
    fun y => by
      have := hQ1 y
      calc _ ≤ _ := this
        _ = _ := by rw [hK, hC₁]; ring
  have hY' : ∀ y x : Site l → ℂ, ‖star y ⬝ᵥ (Y *ᵥ x)‖ ≤ 2 * P *
      (Real.sqrt (jumpPassive_q U lam w y) * Real.sqrt (jumpPassive_q U lam w x)) := fun y x => by
    have := hY y x
    rwa [show 2 * δ * ρ = 2 * P by rw [hP]; ring] at this
  have hη : ∀ y x : Site l → ℂ, ‖star y ⬝ᵥ (Y *ᵥ x)‖ ≤ (2 * P * K) * wNorm (4 / 3) d.mass y *
      wNorm (4 / 3) d.mass x := fun y x =>
    pa_eta (by positivity) hK0 hc hQ hY' y x
  have hfr : jumpPassive_frame d.mass r (passiveN d.C w) Y X' t (2 * P * K) (10 * t) := by
    refine ⟨hc, hr0, ht, fun a => ?_, by positivity, by positivity, hPSD, hη, hX⟩
    have h1 : r a ^ 2 = 1 + (u a).im := Real.sq_sqrt (hpos a).le
    rw [h1, add_sub_cancel_left]
    exact (Complex.abs_im_le_norm _).trans (hu a)
  have hηκ : 2 * P * K = κ * (M₁ * A ^ 2) := by rw [hK, hκ]; ring
  refine ⟨fun x => ?_, fun tin hN => ?_, ?_⟩
  · have hYd : ‖Y x x‖ ≤ (2 * P * C₁ * C) * (d.m * d.mass x) * W₂ := by
      have e : star (Pi.single x (1 : ℂ)) ⬝ᵥ (Y *ᵥ Pi.single x 1) = Y x x := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      have h1 := hY' (Pi.single x 1) (Pi.single x 1)
      rw [e] at h1
      have hq0 : 0 ≤ jumpPassive_q U lam w (Pi.single x 1) := Finset.sum_nonneg fun i _ => by
        have : 0 ≤ (1 + lam i ^ 2) ^ (0.49 : ℝ) / (lam i ^ 2 + w ^ 2) := by positivity
        positivity
      rw [Real.mul_self_sqrt hq0] at h1
      have h2 := hQ2 x
      calc ‖Y x x‖ ≤ 2 * P * jumpPassive_q U lam w (Pi.single x 1) := h1
        _ ≤ 2 * P * (Cd * S * W₂ * (C * (d.m * d.mass x))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by rw [hC₁]; ring
    have h1 := pa_core1 (r := r) hfr ht8 (m := d.m) (W₂ := W₂) (W₁ := W₁)
      (lam1 := 2 * P * C₁ * C) (ξ := ξ) hm hW0 hW21 x
      (pa_N_diag_nonneg d hU1 hU2 hLc hroot hw0 x) hYd hl1 hl2
    rw [hNp, hmass x, hm']
    exact h1
  · have h2 := pa_core2 hfr (pa_mixLe_nonneg hc hN) hN
    rw [hNp, show d'.mass = fun a => r a ^ 4 * d.mass a from funext hmass]
    refine pa_mixLe_mono hc' h2 ?_
    have ht0 := pa_mixLe_nonneg hc hN
    have e1 : (1 + 10 * t) * (tin + 2 * P * K) = (1 + 10 * t) * tin +
        ((1 + 10 * t) * ((2 * P * C₁) * M₁ * A ^ 2)) * W₂ := by
      rw [hK]; ring
    rw [e1]
    have e2 : ξ * A ^ 2 * W₂ = (ξ * A ^ 2) * W₂ := rfl
    have h3 := mul_le_mul_of_nonneg_right hl4 hW0
    nlinarith [mul_le_mul_of_nonneg_right hl3 ht0]
  · rw [hNp]
    have h3 := pa_core3 hfr (by positivity : 0 ≤ M₁ * A ^ 2) (hmix w hw)
    refine pa_mixLe_mono hc h3 ?_
    rw [hηκ]
    exact hl5

end Main

/-- (15.4) [co:passive] at error `C_pK_Qρ¹³M₁(δ + t)`, where `M₁` bounds the incoming passive mixed
norms `‖N_ω‖_mix ≤ M₁A²` (the paper's `M^{κ_w}`) and `p_{ω,x} ≤ C`. -/
theorem jump_passive (C₇ C : ℝ) (hC : 0 < C) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l) (ℰ J Φ : Matrix (Site l) (Site l) ℝ)
      (ρ δ t KQ A M₁ : ℝ), ContHyp C₇ Cp d ℰ J Φ ρ δ t KQ → (∀ x, d.ν x = d.G x x) →
      (∀ x, C⁻¹ ≤ d.y x ∧ d.y x ≤ C) → 0 < d.m → 0 < A → 1 ≤ M₁ →
      (∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d.C w x x).re / (d.m * d.mass x) ≤ C) →
      (∀ w : ℝ, 1 ≤ w → MixLe d.mass (passiveN d.C w) (M₁ * A ^ 2)) →
      JumpPassive d (jumpState d ℰ t) (Cp * KQ * ρ ^ 13 * M₁ * (δ + t)) A := by
  obtain ⟨C₀, hC₀, hstate⟩ := pa_state C₇
  obtain ⟨Cd, hCd, hd⟩ := dyadWidth_scalar
  obtain ⟨S, hS0, hS⟩ := dyad_tail
  have hCdS : 0 < Cd * S := mul_pos hCd hS0
  refine ⟨C₀ + 8 + 30 * (1 + Cd * S * (1 + C)), by positivity, ?_⟩
  intro l _ d ℰ J Φ ρ δ t KQ A M₁ hH _ _ hm _ hM₁ hdiag hmix
  set Cp : ℝ := C₀ + 8 + 30 * (1 + Cd * S * (1 + C)) with hCp
  have hCpC₀ : C₀ ≤ Cp := by nlinarith [mul_pos hCdS (by linarith : 0 < 1 + C)]
  have hH0 : ContHyp C₇ C₀ d ℰ J Φ ρ δ t KQ := pa_contHyp_mono hCpC₀ hH
  obtain ⟨u, hu, hpos, hPu, hm', hβ', hν', hC'⟩ := hstate d ℰ J Φ ρ δ t KQ hH0
  obtain ⟨hβ, hy, hdet, hroot, hL, hΦs, hΦJ, hρ, hδ, ht, hKQ, hJ, hΦ, h𝔥, hQ, hc1, hc2⟩ := hH
  obtain ⟨U, lam, hU1, hU2, hLc, hcfc⟩ := sp_pkg hL
  have hdp := pa_dpow_spec (realL d) (fun g => (hcfc g).1)
  have hCp8 : 8 ≤ Cp := by nlinarith [mul_pos hCdS (by linarith : 0 < 1 + C)]
  have hCp1 : 30 ≤ Cp := by nlinarith [mul_pos hCdS (by linarith : 0 < 1 + C)]
  have hCp2 : 30 * (Cd * S) ≤ Cp := by nlinarith [mul_pos hCdS (by linarith : 0 < 1 + C)]
  have hCp3 : 30 * (Cd * S) * C ≤ Cp := by nlinarith [mul_pos hCdS hC]
  have hKρ : 1 ≤ KQ * ρ := one_le_mul_of_one_le_of_one_le hKQ hρ
  have hCp0 : 0 ≤ Cp := by linarith
  have hKρ0 : 0 ≤ KQ * ρ := by linarith
  have ht1 : Cp * t ≤ 1 := by
    refine le_trans ?_ hc1
    have : Cp * t ≤ Cp * (KQ * ρ) * t := by
      have : 0 ≤ Cp * t := mul_nonneg hCp0 ht
      nlinarith
    calc Cp * t ≤ Cp * (KQ * ρ) * t := this
      _ ≤ Cp * KQ * ρ * (δ + t) := by
        have : 0 ≤ Cp * (KQ * ρ) * δ := by positivity
        nlinarith
  have ht8 : t ≤ 1 / 8 := by nlinarith
  have hPt : Cp * (ρ * δ) ≤ t := by
    refine le_trans ?_ hc2
    have : 0 ≤ ρ * δ := mul_nonneg (by linarith) hδ
    nlinarith [mul_nonneg (sub_nonneg.2 hKQ) (mul_nonneg hCp0 this)]
  have hP0 : 0 ≤ ρ * δ := mul_nonneg (by linarith) hδ
  have hρδ : ρ * δ ≤ 1 / 2 := by nlinarith
  have hPC : 2 * (Cd * S) * (ρ * δ) ≤ 1 := by nlinarith
  have hρ13 : ρ ≤ ρ ^ 13 := le_self_pow₀ hρ (by norm_num)
  have hξ : Cp * M₁ * (ρ * δ + t) ≤ Cp * KQ * ρ ^ 13 * M₁ * (δ + t) := by
    have h1 : ρ * δ + t ≤ KQ * ρ ^ 13 * (δ + t) := by
      have : 1 ≤ ρ ^ 13 := by linarith
      have h2 : 1 * (ρ * δ) ≤ KQ * ρ ^ 13 * δ := by
        have : ρ ≤ KQ * ρ ^ 13 := by nlinarith
        nlinarith
      have h3 : t ≤ KQ * ρ ^ 13 * t := by
        have : 1 ≤ KQ * ρ ^ 13 := by nlinarith
        nlinarith
      nlinarith
    calc Cp * M₁ * (ρ * δ + t) ≤ Cp * M₁ * (KQ * ρ ^ 13 * (δ + t)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  exact pa_main d (jumpState d ℰ t) ℰ J Φ hU1 hU2 hLc hroot hdp hL hΦs hΦJ hρ hδ ht hM₁ hJ hΦ ht8
    hρδ hPC hCp1 hCp2 hCp3 hC.le hξ hCd hS0 hd hS hm hy hdiag hmix hu hpos hPu hm' hβ' hν' hC' hβ

end Anderson2D.Stage
