module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Compressed powers of the resolvent

The powers `|C|^p = (1 + L²)^{−p/2}` and the passive inverses `N_ω = ω(L² + ω²)⁻¹` of a real
symmetric `L`: the dyadic comparison (15.6), the diagonal bound (15.7), and the lower bound of the
compressed power `(π|C|^{.98}π*)^{3/4}`.
-/

@[expose] public section

open Matrix

noncomputable section

namespace Anderson2D.CommonJump

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `|C|^p = (1 + L²)^{-p/2}` for `C = (L - i)⁻¹`, §15.2. -/
def dpow (p : ℝ) (L : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  cfc (fun t : ℝ => (1 + t ^ 2) ^ (-p / 2)) L

/-- `N_ω = Im C_ω = ω (L² + ω²)⁻¹`, the passive inverse of Section 14 used in §15.2. -/
def passive (ω : ℝ) (L : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  cfc (fun t : ℝ => ω / (t ^ 2 + ω ^ 2)) L

/-! ### Spectral expansion of a real symmetric matrix -/

/-- `f(A) = U diag(f(λ)) Uᵀ` for a real symmetric `A` with orthonormal eigenvectors `U`. -/
private theorem cfc_eq_mul_diagonal_mul {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix ι ι ℝ) *
      diagonal (fun i => f (hA.eigenvalues i)) * (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rfl

/-- Diagonal entries of `f(A)` in an orthonormal eigenbasis. -/
private theorem cfc_apply_diag {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) (x : ι) :
    cfc f A x x =
      ∑ i, (hA.eigenvectorUnitary : Matrix ι ι ℝ) x i ^ 2 * f (hA.eigenvalues i) := by
  rw [cfc_eq_mul_diagonal_mul hA f, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_diagonal, transpose_apply]
  ring

/-- The quadratic form of `f(A)` in an orthonormal eigenbasis. -/
private theorem cfc_quadForm {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) (u : ι → ℝ) :
    u ⬝ᵥ (cfc f A *ᵥ u) =
      ∑ i, f (hA.eigenvalues i) * ((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ u) i ^ 2 := by
  rw [cfc_eq_mul_diagonal_mul hA f, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Parseval identity for the orthonormal eigenbasis of a real symmetric matrix. -/
private theorem sum_sq_eigen_coords {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (u : ι → ℝ) :
    ∑ i, ((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ u) i ^ 2 = ∑ x, u x ^ 2 := by
  have h := cfc_quadForm hA (fun _ => 1) u
  rw [cfc_const_one ℝ A (show IsSelfAdjoint A from hA)] at h
  simp only [one_mulVec, one_mul] at h
  rw [← h]
  simp only [dotProduct, sq]

/-- A lower bound of `f` on the eigenvalues is a lower bound of the form of `f(A)`. -/
private theorem le_cfc_quadForm {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {f : ℝ → ℝ} {c : ℝ}
    (h : ∀ i, c ≤ f (hA.eigenvalues i)) (u : ι → ℝ) :
    c * ∑ x, u x ^ 2 ≤ u ⬝ᵥ (cfc f A *ᵥ u) := by
  rw [cfc_quadForm hA, ← sum_sq_eigen_coords hA u, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

/-- The eigenvectors of a real symmetric matrix have unit length. -/
private theorem sum_sq_eigenvectorBasis {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : ι) :
    ∑ x, (hA.eigenvectorBasis i) x ^ 2 = 1 := by
  rw [← one_pow 2, ← hA.eigenvectorBasis.orthonormal.1 i, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- A lower bound of the form of `A` is a lower bound of its eigenvalues. -/
private theorem le_eigenvalues_of_le_quadForm {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {c : ℝ}
    (h : ∀ u : ι → ℝ, c * ∑ x, u x ^ 2 ≤ u ⬝ᵥ (A *ᵥ u)) (i : ι) : c ≤ hA.eigenvalues i := by
  have h1 := h (⇑(hA.eigenvectorBasis i))
  have h2 : (⇑(hA.eigenvectorBasis i) : ι → ℝ) ⬝ᵥ ⇑(hA.eigenvectorBasis i) = 1 := by
    rw [← sum_sq_eigenvectorBasis hA i]
    simp only [dotProduct, sq]
  rwa [hA.mulVec_eigenvectorBasis i, dotProduct_smul, h2, sum_sq_eigenvectorBasis hA i,
    smul_eq_mul, mul_one, mul_one] at h1

/-! ### The dyadic comparison (15.6), the diagonal bound (15.7) and the compressed power -/

/-- Scalar form of (15.6) [co:dyad]: for `0 < p < 2`,
`2^{-(p+1)} (1+l²)^{-p/2} ≤ Σ_k 2^{(2-p)k}/(l² + 4^k)` and
`Σ_k 2^{(2-p)k}/(l² + 4^k) ≤ (1/(1-2^{p-2}) + 1/(1-2^{-p})) (1+l²)^{-p/2}`. -/
theorem dyad_scalar {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (l : ℝ) :
    Summable (fun k : ℕ => (2 : ℝ) ^ ((2 - p) * k) / (l ^ 2 + 4 ^ k)) ∧
      2 ^ (-(p + 1)) * (1 + l ^ 2) ^ (-p / 2) ≤
        ∑' k : ℕ, (2 : ℝ) ^ ((2 - p) * k) / (l ^ 2 + 4 ^ k) ∧
      ∑' k : ℕ, (2 : ℝ) ^ ((2 - p) * k) / (l ^ 2 + 4 ^ k) ≤
        (1 / (1 - 2 ^ (p - 2)) + 1 / (1 - 2 ^ (-p))) * (1 + l ^ 2) ^ (-p / 2) := by
  set s : ℝ := 2 ^ (-p) with hs
  set r : ℝ := 2 ^ (2 - p) with hr
  have hs0 : 0 < s := Real.rpow_pos_of_pos two_pos _
  have hs1 : s < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hp0)
  have hr1 : 1 < r := Real.one_lt_rpow one_lt_two (by linarith)
  have hterm : ∀ k : ℕ, (2 : ℝ) ^ ((2 - p) * k) = r ^ k := fun k =>
    Real.rpow_mul_natCast two_pos.le _ _
  simp only [hterm]
  have hrs : ∀ k : ℕ, r ^ k = s ^ k * 4 ^ k := fun k => by
    have h4 : (4 : ℝ) = 2 ^ (2 : ℝ) := by rw [Real.rpow_two]; norm_num
    have h : r = s * 4 := by
      rw [hr, hs, h4, ← Real.rpow_add two_pos]
      congr 1
      ring
    rw [h, mul_pow]
  have hden : ∀ k : ℕ, 0 < l ^ 2 + 4 ^ k := fun k => by positivity
  have hnn : ∀ k : ℕ, 0 ≤ r ^ k / (l ^ 2 + 4 ^ k) := fun k =>
    div_nonneg (pow_nonneg (by linarith) k) (hden k).le
  have hb1 : ∀ k : ℕ, r ^ k / (l ^ 2 + 4 ^ k) ≤ s ^ k := fun k => by
    rw [div_le_iff₀ (hden k), hrs k]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg l)) (pow_nonneg hs0.le k)
  have hsum : Summable (fun k : ℕ => r ^ k / (l ^ 2 + 4 ^ k)) :=
    Summable.of_nonneg_of_le hnn hb1 (summable_geometric_of_lt_one hs0.le hs1)
  refine ⟨hsum, ?_⟩
  -- the crossover scale: the first `K` with `4 ^ K ≥ 1 + l²`
  set a : ℝ := Real.sqrt (1 + l ^ 2) with ha
  have hb : (0 : ℝ) < 1 + l ^ 2 := by positivity
  have ha0 : 0 < a := Real.sqrt_pos.mpr hb
  have ha2 : a ^ 2 = 1 + l ^ 2 := Real.sq_sqrt hb.le
  have ha1 : 1 ≤ a := by
    rw [ha, Real.one_le_sqrt]
    linarith [sq_nonneg l]
  have hap : (1 + l ^ 2) ^ (-p / 2) = a ^ (-p) := by
    rw [ha, Real.sqrt_eq_rpow, ← Real.rpow_mul hb.le]
    congr 1
    ring
  rw [hap]
  have hex : ∃ K : ℕ, 1 + l ^ 2 ≤ 4 ^ K := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 + l ^ 2) (by norm_num : (1 : ℝ) < 4)
    exact ⟨n, hn.le⟩
  obtain ⟨K, hK, hKmin⟩ : ∃ K : ℕ, 1 + l ^ 2 ≤ 4 ^ K ∧
      ∀ m, m < K → (4 : ℝ) ^ m < 1 + l ^ 2 := by
    classical
    exact ⟨Nat.find hex, Nat.find_spec hex, fun m hm => not_le.mp (Nat.find_min hex hm)⟩
  have h4 : ∀ n : ℕ, (4 : ℝ) ^ n = (2 ^ n) ^ 2 := fun n => by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have haK : a ≤ 2 ^ K := by
    rw [ha, Real.sqrt_le_left (by positivity), ← h4]
    exact hK
  have hlt : ∀ m, m < K → (2 : ℝ) ^ m < a := fun m hm => by
    rw [ha, Real.lt_sqrt (by positivity), ← h4]
    exact hKmin m hm
  have hKa : (2 : ℝ) ^ K ≤ 2 * a := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h, pow_zero]
      linarith
    · have h1 := hlt (K - 1) (by omega)
      have h2 : (2 : ℝ) ^ K = 2 ^ (K - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel h]
      linarith
  have hsK : s ^ K = (2 ^ K) ^ (-p) := by
    rw [hs, ← Real.rpow_mul_natCast two_pos.le, mul_comm, Real.rpow_natCast_mul two_pos.le]
  have hsKlow : (2 * a) ^ (-p) ≤ s ^ K := by
    rw [hsK]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hKa (by linarith)
  have hsKup : s ^ K ≤ a ^ (-p) := by
    rw [hsK]
    exact Real.rpow_le_rpow_of_nonpos ha0 haK (by linarith)
  have hlow : s ^ K / 2 ≤ r ^ K / (l ^ 2 + 4 ^ K) := by
    rw [le_div_iff₀ (hden K), hrs K]
    have h : l ^ 2 + 4 ^ K ≤ 2 * 4 ^ K := by linarith
    calc s ^ K / 2 * (l ^ 2 + 4 ^ K) ≤ s ^ K / 2 * (2 * 4 ^ K) :=
          mul_le_mul_of_nonneg_left h (by have := pow_nonneg hs0.le K; positivity)
      _ = s ^ K * 4 ^ K := by ring
  constructor
  · calc 2 ^ (-(p + 1)) * a ^ (-p) = (2 * a) ^ (-p) / 2 := by
          rw [Real.mul_rpow two_pos.le ha0.le, neg_add, Real.rpow_add two_pos,
            Real.rpow_neg_one]
          ring
      _ ≤ s ^ K / 2 := by linarith
      _ ≤ r ^ K / (l ^ 2 + 4 ^ K) := hlow
      _ ≤ ∑' k : ℕ, r ^ k / (l ^ 2 + 4 ^ k) := hsum.le_tsum K fun j _ => hnn j
  · have htail : ∑' i : ℕ, r ^ (i + K) / (l ^ 2 + 4 ^ (i + K)) ≤ 1 / (1 - s) * a ^ (-p) := by
      have h1 : ∑' i : ℕ, r ^ (i + K) / (l ^ 2 + 4 ^ (i + K)) ≤ ∑' i : ℕ, s ^ i * s ^ K := by
        refine Summable.tsum_le_tsum (fun i => ?_) ((summable_nat_add_iff K).mpr hsum)
          ((summable_geometric_of_lt_one hs0.le hs1).mul_right _)
        rw [← pow_add]
        exact hb1 _
      rw [tsum_mul_right, tsum_geometric_of_lt_one hs0.le hs1] at h1
      refine h1.trans ?_
      rw [one_div]
      exact mul_le_mul_of_nonneg_left hsKup (inv_nonneg.mpr (by linarith))
    have hhead : ∑ i ∈ Finset.range K, r ^ i / (l ^ 2 + 4 ^ i) ≤
        1 / (1 - 2 ^ (p - 2)) * a ^ (-p) := by
      have hinv : (2 : ℝ) ^ (p - 2) = r⁻¹ := by
        rw [hr, ← Real.rpow_neg two_pos.le, neg_sub]
      rw [hinv]
      have hinv1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
      have hC : (0 : ℝ) ≤ 1 / (1 - r⁻¹) := div_nonneg zero_le_one (by linarith)
      rcases Nat.eq_zero_or_pos K with h | h
      · rw [h, Finset.sum_range_zero]
        exact mul_nonneg hC (Real.rpow_nonneg ha0.le _)
      obtain ⟨m, hm⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
      have h2m : (2 : ℝ) ^ m < a := hlt m (by omega)
      have hrm : r ^ m ≤ a ^ (2 - p) := by
        rw [hr, ← Real.rpow_mul_natCast two_pos.le, mul_comm, Real.rpow_natCast_mul two_pos.le]
        exact Real.rpow_le_rpow (by positivity) h2m.le (by linarith)
      have hapow : a ^ (2 - p) = a ^ (-p) * a ^ 2 := by
        rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha0]
        congr 1
        push_cast
        ring
      rw [hm]
      calc ∑ i ∈ Finset.range (m + 1), r ^ i / (l ^ 2 + 4 ^ i)
          ≤ ∑ i ∈ Finset.range (m + 1), r ^ i / a ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            refine div_le_div_of_nonneg_left (pow_nonneg (by linarith) _) (by positivity) ?_
            rw [ha2]
            have := one_le_pow₀ (n := i) (by norm_num : (1 : ℝ) ≤ 4)
            linarith
        _ = (r ^ (m + 1) - 1) / (r - 1) / a ^ 2 := by
            rw [← Finset.sum_div, geom_sum_eq hr1.ne']
        _ ≤ r ^ (m + 1) / (r - 1) / a ^ 2 := by
            have : 0 ≤ r - 1 := by linarith
            gcongr
            linarith
        _ = 1 / (1 - r⁻¹) * (r ^ m / a ^ 2) := by
            have h1 : r - 1 ≠ 0 := by linarith
            have h2 : r ≠ 0 := by linarith
            rw [pow_succ]
            field_simp
        _ ≤ 1 / (1 - r⁻¹) * a ^ (-p) := by
            refine mul_le_mul_of_nonneg_left ?_ hC
            rw [div_le_iff₀ (by positivity), ← hapow]
            exact hrm
    rw [← hsum.sum_add_tsum_nat_add K]
    refine (add_le_add hhead htail).trans_eq ?_
    ring

/-- Diagonal clause of (15.7) [co:diag]: for `1 < p < 2`, if `(N_{2^k})_xx ≤ C_p w_x` for
every `k`, then `(|C|^p)_xx ≤ 2^{p+1} (1 - 2^{1-p})⁻¹ C_p w_x`. -/
theorem diag_le {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) {L : Matrix ι ι ℝ} (hL : L.IsSymm)
    {w : ι → ℝ} {Cp : ℝ} (hN : ∀ k : ℕ, ∀ x, passive (2 ^ k) L x x ≤ Cp * w x) (x : ι) :
    dpow p L x x ≤ 2 ^ (p + 1) / (1 - 2 ^ (1 - p)) * Cp * w x := by
  have hA : L.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hL
  set t : ℝ := 2 ^ (1 - p) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos two_pos _
  have ht1 : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set c : ι → ℝ := fun i => (hA.eigenvectorUnitary : Matrix ι ι ℝ) x i ^ 2 with hc
  set g : ι → ℕ → ℝ := fun i k =>
    (2 : ℝ) ^ ((2 - p) * k) / (hA.eigenvalues i ^ 2 + 4 ^ k) with hg
  have hgsum : ∀ i, Summable (g i) := fun i =>
    (dyad_scalar (by linarith) hp2 (hA.eigenvalues i)).1
  have hsplit : ∀ k : ℕ, ∑ i, c i * g i k = t ^ k * passive (2 ^ k) L x x := by
    intro k
    rw [passive, cfc_apply_diag hA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (2 : ℝ) ^ ((2 - p) * k) = t ^ k * 2 ^ k := by
      rw [ht, ← Real.rpow_mul_natCast two_pos.le, ← Real.rpow_natCast 2 k,
        ← Real.rpow_add two_pos]
      congr 1
      ring
    have h4 : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    simp only [hg, hc, h2, h4]
    ring
  have hmain : ∀ i, (1 + hA.eigenvalues i ^ 2) ^ (-p / 2) ≤ 2 ^ (p + 1) * ∑' k, g i k := by
    intro i
    have h := (dyad_scalar (by linarith : 0 < p) hp2 (hA.eigenvalues i)).2.1
    rw [Real.rpow_neg two_pos.le, inv_mul_le_iff₀ (by positivity)] at h
    exact h
  have hsumc : Summable (fun k => ∑ i, c i * g i k) :=
    summable_sum fun i _ => (hgsum i).mul_left _
  calc dpow p L x x = ∑ i, c i * (1 + hA.eigenvalues i ^ 2) ^ (-p / 2) :=
        cfc_apply_diag hA _ x
    _ ≤ ∑ i, c i * (2 ^ (p + 1) * ∑' k, g i k) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmain i) (sq_nonneg _)
    _ = 2 ^ (p + 1) * ∑' k, ∑ i, c i * g i k := by
        rw [Summable.tsum_finsetSum fun i _ => (hgsum i).mul_left _, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [tsum_mul_left]
        ring
    _ ≤ 2 ^ (p + 1) * ∑' k : ℕ, t ^ k * (Cp * w x) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Summable.tsum_le_tsum (fun k => ?_) hsumc
          ((summable_geometric_of_lt_one ht0.le ht1).mul_right _)
        rw [hsplit k]
        exact mul_le_mul_of_nonneg_left (hN k x) (pow_nonneg ht0.le k)
    _ = 2 ^ (p + 1) / (1 - t) * Cp * w x := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one ht0.le ht1]
        ring

/-- Lower bound behind the norm clause of (15.2) [co:rank]: if `‖L‖ ≤ Λ` then
`Z_i = (π_i |C|^{.98} π_i^*)^{3/4} ⪰ (1 + Λ²)^{-.3675}`. -/
theorem compress_lower {κ : Type*} [Fintype κ] [DecidableEq κ] {L : Matrix ι ι ℝ}
    (hL : L.IsSymm) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hLn : ∀ u : ι → ℝ, ∑ x, (L *ᵥ u) x ^ 2 ≤ Λ ^ 2 * ∑ x, u x ^ 2) (e : κ ↪ ι)
    (u : κ → ℝ) :
    (1 + Λ ^ 2) ^ (-(0.3675 : ℝ)) * ∑ j, u j ^ 2 ≤
      u ⬝ᵥ (cfc (fun t : ℝ => t ^ (3 / 4 : ℝ)) ((dpow 0.98 L).submatrix e e) *ᵥ u) := by
  have hA : L.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hL
  have heig : ∀ i, hA.eigenvalues i ^ 2 ≤ Λ ^ 2 := fun i => by
    have h := hLn (⇑(hA.eigenvectorBasis i))
    rw [hA.mulVec_eigenvectorBasis i] at h
    simpa only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
      sum_sq_eigenvectorBasis hA i, mul_one] using h
  set c : ℝ := (1 + Λ ^ 2) ^ (-(0.98 : ℝ) / 2) with hc
  have hc0 : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  have hM : ∀ v : ι → ℝ, c * ∑ x, v x ^ 2 ≤ v ⬝ᵥ (dpow 0.98 L *ᵥ v) :=
    le_cfc_quadForm hA fun i =>
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [heig i]) (by norm_num)
  have hMh : (dpow 0.98 L).IsHermitian := cfc_predicate (R := ℝ) (p := IsSelfAdjoint) _ L
  have hB : ((dpow 0.98 L).submatrix e e).IsHermitian := hMh.submatrix e
  -- the compression is the form of `|C|^{.98}` on vectors extended by zero
  have hBform : ∀ v : κ → ℝ,
      c * ∑ j, v j ^ 2 ≤ v ⬝ᵥ ((dpow 0.98 L).submatrix e e *ᵥ v) := fun v => by
    have h0 : ∀ x ∉ Set.range e, Function.extend e v 0 x = 0 := fun x hx => by
      rw [Function.extend_apply' _ _ _ (by simpa using hx)]
      rfl
    have he : ∀ j, Function.extend e v 0 (e j) = v j := fun j => e.injective.extend_apply _ _ _
    have h1 : ∑ j, v j ^ 2 = ∑ x, Function.extend e v 0 x ^ 2 :=
      Fintype.sum_of_injective e e.injective _ _ (fun x hx => by rw [h0 x hx]; ring)
        (fun j => by rw [he])
    have h2 : ∀ y, (dpow 0.98 L *ᵥ Function.extend e v 0) y =
        ∑ j, dpow 0.98 L y (e j) * v j := fun y =>
      (Fintype.sum_of_injective e e.injective (fun j => dpow 0.98 L y (e j) * v j)
        (fun x => dpow 0.98 L y x * Function.extend e v 0 x)
        (fun x hx => by rw [h0 x hx, mul_zero]) (fun j => by rw [he])).symm
    have h3 : v ⬝ᵥ ((dpow 0.98 L).submatrix e e *ᵥ v) =
        Function.extend e v 0 ⬝ᵥ (dpow 0.98 L *ᵥ Function.extend e v 0) :=
      Fintype.sum_of_injective e e.injective _ _ (fun x hx => by rw [h0 x hx, zero_mul])
        (fun j => by rw [he, h2]; rfl)
    rw [h1, h3]
    exact hM _
  have hpow : (1 + Λ ^ 2) ^ (-(0.3675 : ℝ)) = c ^ (3 / 4 : ℝ) := by
    rw [hc, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hpow]
  exact le_cfc_quadForm hB
    (fun j => Real.rpow_le_rpow hc0 (le_eigenvalues_of_le_quadForm hB hBform j) (by norm_num)) u

end Anderson2D.CommonJump
