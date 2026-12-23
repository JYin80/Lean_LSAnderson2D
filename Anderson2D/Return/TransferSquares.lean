module

public import Anderson2D.Return.PatchColumn

/-!
# The squares of a patch, §10.2.3

The local square norm of the diagonal correction and the grid norms of the squared differences in
(10.17) for a patch under the charge bound of §10.2.1, from a bound on the cell
blocks of `C^b + C` (the shape of (10.16)); the weighted norms and the Hölder
inequalities they use; the hypotheses of §10.2.1 at the side-2 torus.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Return

variable {l : ℕ} [NeZero l]

section Vectors

/-- `‖v‖₂² ≥ 0`. -/
theorem transferSquares_l2_nonneg (v : Site l → ℂ) : 0 ≤ l2sq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `‖u‖₂` as the Euclidean norm. -/
theorem transferSquares_nrm_eq (u : Site l → ℂ) :
    Real.sqrt (l2sq u) = ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Site l))‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

/-- The triangle inequality for `‖·‖₂`. -/
theorem transferSquares_nrm_add (u v : Site l → ℂ) :
    Real.sqrt (l2sq (u + v)) ≤ Real.sqrt (l2sq u) + Real.sqrt (l2sq v) := by
  rw [transferSquares_nrm_eq, transferSquares_nrm_eq, transferSquares_nrm_eq, WithLp.toLp_add]
  exact norm_add_le _ _

/-- The triangle inequality for `‖·‖₂` over a finite sum. -/
theorem transferSquares_nrm_sum {ι : Type*} (s : Finset ι) (f : ι → Site l → ℂ) :
    Real.sqrt (l2sq (∑ i ∈ s, f i)) ≤ ∑ i ∈ s, Real.sqrt (l2sq (f i)) := by
  rw [transferSquares_nrm_eq, WithLp.toLp_sum]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun i _ => (transferSquares_nrm_eq _).symm

/-- `‖cv‖₂ = |c|‖v‖₂`. -/
theorem transferSquares_nrm_smul (c : ℂ) (v : Site l → ℂ) :
    Real.sqrt (l2sq (c • v)) = ‖c‖ * Real.sqrt (l2sq v) := by
  rw [transferSquares_nrm_eq, transferSquares_nrm_eq, WithLp.toLp_smul, norm_smul]

/-- `‖−v‖₂ = ‖v‖₂`. -/
theorem transferSquares_nrm_neg (v : Site l → ℂ) :
    Real.sqrt (l2sq (-v)) = Real.sqrt (l2sq v) := by
  rw [transferSquares_nrm_eq, transferSquares_nrm_eq, WithLp.toLp_neg, norm_neg]

/-- An operator bound `‖M‖ ≤ t` in the form `‖Mv‖₂ ≤ t‖v‖₂`. -/
theorem transferSquares_op_nrm {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (h : OpNormLe M t)
    (ht : 0 ≤ t) (v : Site l → ℂ) : Real.sqrt (l2sq (M *ᵥ v)) ≤ t * Real.sqrt (l2sq v) := by
  rw [← Real.sqrt_sq ht, ← Real.sqrt_mul (sq_nonneg t)]
  exact Real.sqrt_le_sqrt (h v)

/-- Cauchy–Schwarz: `|u*w| ≤ ‖u‖‖w‖`. -/
theorem transferSquares_cs (u w : Site l → ℂ) :
    ‖star u ⬝ᵥ w‖ ≤ Real.sqrt (l2sq u) * Real.sqrt (l2sq w) := by
  calc ‖star u ⬝ᵥ w‖ = ‖∑ a, star (u a) * w a‖ := rfl
    _ ≤ ∑ a, ‖star (u a) * w a‖ := norm_sum_le _ _
    _ = ∑ a, ‖u a‖ * ‖w a‖ := by simp only [norm_mul, norm_star]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- `v*v = ‖v‖₂²`. -/
theorem transferSquares_dot_self (v : Site l → ℂ) : star v ⬝ᵥ v = ((l2sq v : ℝ) : ℂ) := by
  simp only [dotProduct, l2sq, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

/-- `‖M*‖ ≤ ‖M‖`. -/
theorem transferSquares_op_adj {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (h : OpNormLe M t)
    (ht : 0 ≤ t) (v : Site l → ℂ) :
    Real.sqrt (l2sq (Mᴴ *ᵥ v)) ≤ t * Real.sqrt (l2sq v) := by
  set u := Mᴴ *ᵥ v
  have e : ((l2sq u : ℝ) : ℂ) = star v ⬝ᵥ (M *ᵥ u) := by
    rw [← transferSquares_dot_self, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]
  have h1 : l2sq u ≤ Real.sqrt (l2sq v) * (t * Real.sqrt (l2sq u)) := by
    have := transferSquares_cs v (M *ᵥ u)
    rw [← e, Complex.norm_real, Real.norm_of_nonneg (transferSquares_l2_nonneg _)] at this
    exact this.trans (mul_le_mul_of_nonneg_left (transferSquares_op_nrm h ht u)
        (Real.sqrt_nonneg _))
  have hs : Real.sqrt (l2sq u) * Real.sqrt (l2sq u) = l2sq u :=
    Real.mul_self_sqrt (transferSquares_l2_nonneg _)
  rcases (Real.sqrt_nonneg (l2sq u)).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg ht (Real.sqrt_nonneg _)
  · have : Real.sqrt (l2sq u) * Real.sqrt (l2sq u) ≤
        t * Real.sqrt (l2sq v) * Real.sqrt (l2sq u) := by
      rw [hs]
      linarith
    exact le_of_mul_le_mul_right this h0

/-- A vector supported in `A` whose entries are sums over `U` with coefficients bounded by `c`
has `‖y‖₂ ≤ √(|A||U|) c ‖v‖₂`. -/
theorem transferSquares_nrm_le (y v : Site l → ℂ) (M : Matrix (Site l) (Site l) ℂ)
    (A U : Finset (Site l)) (c : ℝ) (hc0 : 0 ≤ c) (hy : ∀ a, a ∉ A → y a = 0)
    (hy' : ∀ a ∈ A, y a = ∑ b ∈ U, M a b * v b) (hc : ∀ a ∈ A, ∀ b ∈ U, ‖M a b‖ ≤ c) :
    Real.sqrt (l2sq y) ≤ Real.sqrt ((A.card : ℝ) * U.card) * c * Real.sqrt (l2sq v) := by
  have hsub : ∑ b ∈ U, ‖v b‖ ^ 2 ≤ l2sq v :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun _ _ _ => sq_nonneg _
  have hrow : ∀ a ∈ A, ‖y a‖ ^ 2 ≤ U.card * c ^ 2 * l2sq v := fun a ha => by
    have h1 : ‖y a‖ ≤ c * ∑ b ∈ U, ‖v b‖ := by
      rw [hy' a ha, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hc a ha b hb) (norm_nonneg _)
    have h2 : (∑ b ∈ U, ‖v b‖) ^ 2 ≤ U.card * ∑ b ∈ U, ‖v b‖ ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) fun b => ‖v b‖
      simpa using this
    have h3 : ‖y a‖ ^ 2 ≤ c ^ 2 * (∑ b ∈ U, ‖v b‖) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc ‖y a‖ ^ 2 ≤ c ^ 2 * (U.card * ∑ b ∈ U, ‖v b‖ ^ 2) :=
          h3.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg c))
      _ ≤ c ^ 2 * (U.card * l2sq v) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _))
            (sq_nonneg c)
      _ = _ := by ring
  have hl : l2sq y ≤ A.card * (U.card * c ^ 2 * l2sq v) := by
    have e : l2sq y = ∑ a ∈ A, ‖y a‖ ^ 2 := by
      rw [l2sq]
      exact (Finset.sum_subset (Finset.subset_univ A) fun a _ ha => by rw [hy a ha]; simp).symm
    rw [e]
    calc ∑ a ∈ A, ‖y a‖ ^ 2 ≤ ∑ _a ∈ A, (U.card * c ^ 2 * l2sq v : ℝ) := Finset.sum_le_sum hrow
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  calc Real.sqrt (l2sq y) ≤ Real.sqrt (A.card * (U.card * c ^ 2 * l2sq v)) := Real.sqrt_le_sqrt hl
    _ = _ := by
        rw [show (A.card : ℝ) * (U.card * c ^ 2 * l2sq v) = (A.card * U.card) * c ^ 2 * l2sq v by
          ring, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq hc0]

end Vectors

section Weighted

/-- `‖v‖_{4,c}` as an `ℓ⁴` norm of the rescaled vector `c^{−1/4}|v|`. -/
theorem transferSquares_w4_def (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (v : Site l → ℂ) :
    wNorm 4 c v = (∑ a, (c a ^ (-(1 / 4 : ℝ)) * ‖v a‖) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
  unfold wNorm
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _), ← Real.rpow_mul (hc a).le]
  norm_num

/-- `‖v‖_{4,c} ≥ 0`. -/
theorem transferSquares_w4_nonneg (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (v : Site l → ℂ) :
    0 ≤ wNorm 4 c v :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
    (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- `‖·‖_{4,c}` is monotone in the moduli. -/
theorem transferSquares_w4_mono (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (u v : Site l → ℂ)
    (h : ∀ a, ‖u a‖ ≤ ‖v a‖) : wNorm 4 c u ≤ wNorm 4 c v := by
  unfold wNorm
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => mul_nonneg
    (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _))
    (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (h a) (by norm_num)) (Real.rpow_nonneg (hc a).le _))
    (by norm_num)

/-- `‖·‖_{4,c}` depends only on the moduli. -/
theorem transferSquares_w4_congr (c : Site l → ℝ) (u v : Site l → ℂ)
    (h : ∀ a, ‖u a‖ = ‖v a‖) : wNorm 4 c u = wNorm 4 c v := by
  unfold wNorm
  simp_rw [h]

/-- Minkowski's inequality for `‖·‖_{4,c}`. -/
theorem transferSquares_w4_add (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (u v : Site l → ℂ) :
    wNorm 4 c (u + v) ≤ wNorm 4 c u + wNorm 4 c v := by
  rw [transferSquares_w4_def c hc, transferSquares_w4_def c hc, transferSquares_w4_def c hc]
  have hk : ∀ a, 0 ≤ c a ^ (-(1 / 4 : ℝ)) := fun a => Real.rpow_nonneg (hc a).le _
  have hM := Real.Lp_add_le_of_nonneg (s := Finset.univ)
    (f := fun a => c a ^ (-(1 / 4 : ℝ)) * ‖u a‖) (g := fun a => c a ^ (-(1 / 4 : ℝ)) * ‖v a‖)
    (p := 4) (by norm_num) (fun a _ => mul_nonneg (hk a) (norm_nonneg _))
    (fun a _ => mul_nonneg (hk a) (norm_nonneg _))
  refine le_trans (Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => Real.rpow_nonneg
    (mul_nonneg (hk a) (norm_nonneg _)) _) (Finset.sum_le_sum fun a _ => Real.rpow_le_rpow
      (mul_nonneg (hk a) (norm_nonneg _)) ?_ (by norm_num)) (by norm_num)) hM
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hk a)

/-- `‖0‖_{4,c} = 0`. -/
theorem transferSquares_w4_zero (c : Site l → ℝ) : wNorm 4 c 0 = 0 := by
  unfold wNorm
  simp

/-- The triangle inequality for `‖·‖_{4,c}` over a finite sum. -/
theorem transferSquares_w4_sum (c : Site l → ℝ) (hc : ∀ a, 0 < c a) {ι : Type*} (s : Finset ι)
    (f : ι → Site l → ℂ) : wNorm 4 c (∑ i ∈ s, f i) ≤ ∑ i ∈ s, wNorm 4 c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [transferSquares_w4_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (transferSquares_w4_add c hc _ _).trans (add_le_add le_rfl ih)

/-- `‖tv‖_{4,c} = |t|‖v‖_{4,c}`. -/
theorem transferSquares_w4_smul (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (t : ℂ) (v : Site l → ℂ) :
    wNorm 4 c (t • v) = ‖t‖ * wNorm 4 c v := by
  rw [transferSquares_w4_def c hc, transferSquares_w4_def c hc]
  have hk : ∀ a, 0 ≤ c a ^ (-(1 / 4 : ℝ)) * ‖v a‖ := fun a =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _)
  have e : ∀ a, (c a ^ (-(1 / 4 : ℝ)) * ‖(t • v) a‖) ^ (4 : ℝ) =
      ‖t‖ ^ (4 : ℝ) * (c a ^ (-(1 / 4 : ℝ)) * ‖v a‖) ^ (4 : ℝ) := fun a => by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, ← Real.mul_rpow (norm_nonneg _) (hk a)]
    ring_nf
  simp_rw [e]
  rw [← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _)
    (Finset.sum_nonneg fun a _ => Real.rpow_nonneg (hk a) _), ← Real.rpow_mul (norm_nonneg _)]
  norm_num

/-- One entry of a vector is controlled by its weighted `L⁴` norm. -/
theorem transferSquares_w4_entry (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (v : Site l → ℂ)
    (a : Site l) : (c a)⁻¹ * ‖v a‖ ^ 4 ≤ wNorm 4 c v ^ 4 := by
  have hX : 0 ≤ ∑ b, c b ^ (1 - 4 / 2 : ℝ) * ‖v b‖ ^ (4 : ℝ) :=
    Finset.sum_nonneg fun b _ => mul_nonneg (Real.rpow_nonneg (hc b).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have e : wNorm 4 c v ^ 4 = ∑ b, c b ^ (1 - 4 / 2 : ℝ) * ‖v b‖ ^ (4 : ℝ) := by
    unfold wNorm
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX]
    norm_num
  rw [e]
  have h1 : (c a)⁻¹ * ‖v a‖ ^ 4 = c a ^ (1 - 4 / 2 : ℝ) * ‖v a‖ ^ (4 : ℝ) := by
    rw [show (1 - 4 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_ofNat]
  rw [h1]
  exact Finset.single_le_sum (f := fun b => c b ^ (1 - 4 / 2 : ℝ) * ‖v b‖ ^ (4 : ℝ))
    (fun b _ => mul_nonneg (Real.rpow_nonneg (hc b).le _) (Real.rpow_nonneg (norm_nonneg _) _))
    (Finset.mem_univ a)

/-- `‖·‖_{p,c}` is nonnegative. -/
theorem transferSquares_wp_nonneg (p : ℝ) (c : Site l → ℝ) (hc : ∀ a, 0 < c a)
    (v : Site l → ℂ) : 0 ≤ wNorm p c v :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
    (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- `‖·‖_{p,c}` is monotone in the moduli. -/
theorem transferSquares_wp_mono (p : ℝ) (hp : 0 < p) (c : Site l → ℝ) (hc : ∀ a, 0 < c a)
    (u v : Site l → ℂ) (h : ∀ a, ‖u a‖ ≤ ‖v a‖) : wNorm p c u ≤ wNorm p c v := by
  unfold wNorm
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => mul_nonneg
    (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _))
    (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (h a) hp.le) (Real.rpow_nonneg (hc a).le _))
    (by positivity)

/-- `‖·‖_{p,c}` depends only on the moduli. -/
theorem transferSquares_wp_congr (p : ℝ) (c : Site l → ℝ) (u v : Site l → ℂ)
    (h : ∀ a, ‖u a‖ = ‖v a‖) : wNorm p c u = wNorm p c v := by
  unfold wNorm
  simp_rw [h]

/-- `‖tv‖_{p,c} = |t|‖v‖_{p,c}`. -/
theorem transferSquares_wp_smul (p : ℝ) (hp : 0 < p) (c : Site l → ℝ) (hc : ∀ a, 0 < c a)
    (t : ℂ) (v : Site l → ℂ) : wNorm p c (t • v) = ‖t‖ * wNorm p c v := by
  unfold wNorm
  have e : ∀ a, c a ^ (1 - p / 2) * ‖(t • v) a‖ ^ p =
      ‖t‖ ^ p * (c a ^ (1 - p / 2) * ‖v a‖ ^ p) := fun a => by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    ring
  simp_rw [e]
  rw [← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _)
    (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)), ← Real.rpow_mul (norm_nonneg _),
    mul_one_div_cancel hp.ne', Real.rpow_one]

/-- `‖v‖⁴_{4,c} = ∑ |v_a|⁴/c_a`. -/
theorem transferSquares_w4_pow (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (v : Site l → ℂ) :
    wNorm 4 c v ^ 4 = ∑ a, ‖v a‖ ^ 4 / c a := by
  have hX : 0 ≤ ∑ b, c b ^ (1 - 4 / 2 : ℝ) * ‖v b‖ ^ (4 : ℝ) :=
    Finset.sum_nonneg fun b _ => mul_nonneg (Real.rpow_nonneg (hc b).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  unfold wNorm
  rw [← Real.rpow_natCast, ← Real.rpow_mul hX]
  norm_num
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.rpow_neg_one, inv_mul_eq_div]

/-- Hölder's inequality `|∑ X_a Z_a| ≤ ‖X‖_{4,c}‖Z‖_{4/3,c}`. -/
theorem transferSquares_holder (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (X Z : Site l → ℂ) :
    ‖∑ a, X a * Z a‖ ≤ wNorm 4 c X * wNorm (4 / 3) c Z := by
  refine (norm_sum_le _ _).trans ?_
  have hpq : (4 / 3 : ℝ).HolderConjugate 4 := by
    constructor <;> norm_num
  have h := Real.inner_le_Lp_mul_Lq Finset.univ (fun a => c a ^ (1 / 4 : ℝ) * ‖Z a‖)
    (fun a => c a ^ (-(1 / 4) : ℝ) * ‖X a‖) hpq
  have e1 : ∀ a, ‖X a * Z a‖ = (c a ^ (1 / 4 : ℝ) * ‖Z a‖) *
      (c a ^ (-(1 / 4) : ℝ) * ‖X a‖) := fun a => by
    rw [norm_mul]
    have : c a ^ (1 / 4 : ℝ) * c a ^ (-(1 / 4) : ℝ) = 1 := by
      rw [← Real.rpow_add (hc a)]; norm_num
    calc ‖X a‖ * ‖Z a‖ = (c a ^ (1 / 4 : ℝ) * c a ^ (-(1 / 4) : ℝ)) * (‖X a‖ * ‖Z a‖) := by
          rw [this, one_mul]
      _ = _ := by ring
  have e2 : ∀ a, |c a ^ (1 / 4 : ℝ) * ‖Z a‖| ^ (4 / 3 : ℝ) =
      c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖Z a‖ ^ (4 / 3 : ℝ) := fun a => by
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _)),
      Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _), ← Real.rpow_mul (hc a).le]
    norm_num
  have e3 : ∀ a, |c a ^ (-(1 / 4) : ℝ) * ‖X a‖| ^ (4 : ℝ) =
      c a ^ (1 - (4 : ℝ) / 2) * ‖X a‖ ^ (4 : ℝ) := fun a => by
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _)),
      Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _), ← Real.rpow_mul (hc a).le]
    norm_num
  simp only [e2, e3] at h
  simp only [e1]
  calc _ ≤ _ := h
    _ = wNorm 4 c X * wNorm (4 / 3) c Z := by unfold wNorm; ring

/-- The three-factor Cauchy–Schwarz inequality
`∑ |f_a||Y_a||X_a|/√c_a ≤ ‖f‖₂‖Y‖_{4,c}‖X‖_{4,c}`. -/
theorem transferSquares_cs3 (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (f Y X : Site l → ℂ) :
    ∑ a, ‖f a‖ * ‖Y a‖ * ‖X a‖ / Real.sqrt (c a) ≤
      Real.sqrt (l2sq f) * wNorm 4 c Y * wNorm 4 c X := by
  have hY := transferSquares_w4_pow c hc Y
  have hX := transferSquares_w4_pow c hc X
  have hY0 := transferSquares_w4_nonneg c hc Y
  have hX0 := transferSquares_w4_nonneg c hc X
  have hs : ∀ a, 0 < Real.sqrt (c a) := fun a => Real.sqrt_pos.2 (hc a)
  have e2 : ∀ V : Site l → ℂ, ∑ a, (‖V a‖ ^ 2 / Real.sqrt (c a)) ^ 2 = ∑ a, ‖V a‖ ^ 4 / c a :=
    fun V => Finset.sum_congr rfl fun a _ => by
      rw [div_pow, Real.sq_sqrt (hc a).le]
      ring
  have h1 : ∑ a, (‖Y a‖ * ‖X a‖ / Real.sqrt (c a)) ^ 2 ≤
      wNorm 4 c Y ^ 2 * wNorm 4 c X ^ 2 := by
    have e : ∀ a, (‖Y a‖ * ‖X a‖ / Real.sqrt (c a)) ^ 2 =
        (‖Y a‖ ^ 2 / Real.sqrt (c a)) * (‖X a‖ ^ 2 / Real.sqrt (c a)) := fun a => by
      have := hs a
      field_simp
    simp_rw [e]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_)
    rw [e2, e2, ← hY, ← hX, show wNorm 4 c Y ^ 4 = (wNorm 4 c Y ^ 2) ^ 2 by ring,
      show wNorm 4 c X ^ 4 = (wNorm 4 c X ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity),
      Real.sqrt_sq (by positivity)]
  calc ∑ a, ‖f a‖ * ‖Y a‖ * ‖X a‖ / Real.sqrt (c a)
      = ∑ a, ‖f a‖ * (‖Y a‖ * ‖X a‖ / Real.sqrt (c a)) :=
        Finset.sum_congr rfl fun a _ => by ring
    _ ≤ Real.sqrt (∑ a, ‖f a‖ ^ 2) *
          Real.sqrt (∑ a, (‖Y a‖ * ‖X a‖ / Real.sqrt (c a)) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt (l2sq f) * Real.sqrt (wNorm 4 c Y ^ 2 * wNorm 4 c X ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg _)
    _ = _ := by
        rw [← mul_pow, Real.sqrt_sq (by positivity)]
        ring

/-- The multiplier `F_u = diag(u/a)` maps `4,c` to `4/3,c` with norm `‖u‖₂`:
`‖uX/√c‖_{4/3,c} ≤ ‖u‖₂‖X‖_{4,c}`. -/
theorem transferSquares_mulw (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (u X : Site l → ℂ) :
    wNorm (4 / 3) c (fun a => u a * X a / ((Real.sqrt (c a) : ℝ) : ℂ)) ≤
      Real.sqrt (l2sq u) * wNorm 4 c X := by
  set A : Site l → ℝ := fun a => ‖u a‖ ^ 2 with hA
  set B : Site l → ℝ := fun a => ‖X a‖ ^ 4 / c a with hB
  have hA0 : ∀ a, 0 ≤ A a := fun a => by positivity
  have hB0 : ∀ a, 0 ≤ B a := fun a => div_nonneg (by positivity) (hc a).le
  have hs : ∀ a, 0 < Real.sqrt (c a) := fun a => Real.sqrt_pos.2 (hc a)
  -- the summand
  have hterm : ∀ a, c a ^ (1 - (4 / 3 : ℝ) / 2) *
      ‖u a * X a / ((Real.sqrt (c a) : ℝ) : ℂ)‖ ^ (4 / 3 : ℝ) =
      A a ^ (2 / 3 : ℝ) * B a ^ (1 / 3 : ℝ) := fun a => by
    have hca := hc a
    have hz : ‖u a * X a / ((Real.sqrt (c a) : ℝ) : ℂ)‖ = ‖u a‖ * ‖X a‖ / Real.sqrt (c a) := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs a).le]
    have hz0 : 0 ≤ ‖u a‖ * ‖X a‖ / Real.sqrt (c a) := by positivity
    have k1 : ∀ x : ℝ, 0 ≤ x → x ^ (4 / 3 : ℝ) = (x ^ 4) ^ (1 / 3 : ℝ) := fun x hx => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
      norm_num
    have k2 : ∀ x : ℝ, 0 ≤ x → x ^ (2 / 3 : ℝ) = (x ^ 2) ^ (1 / 3 : ℝ) := fun x hx => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
      norm_num
    rw [hz, show (1 - (4 / 3 : ℝ) / 2) = 1 / 3 by norm_num, k1 _ hz0, k2 _ (hA0 a),
      ← Real.mul_rpow hca.le (by positivity), ← Real.mul_rpow (by positivity) (hB0 a)]
    congr 1
    rw [hA, hB, div_pow, show Real.sqrt (c a) ^ 4 = (Real.sqrt (c a) ^ 2) ^ 2 by ring,
      Real.sq_sqrt hca.le]
    field_simp
  have hpq : (3 / 2 : ℝ).HolderConjugate 3 := by
    constructor <;> norm_num
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (f := fun a => A a ^ (2 / 3 : ℝ)) (g := fun a => B a ^ (1 / 3 : ℝ))
    (fun a _ => Real.rpow_nonneg (hA0 a) _) (fun a _ => Real.rpow_nonneg (hB0 a) _)
  have eA : ∀ a, (A a ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = A a := fun a => by
    rw [← Real.rpow_mul (hA0 a)]; norm_num
  have eB : ∀ a, (B a ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = B a := fun a => by
    rw [← Real.rpow_mul (hB0 a)]; norm_num
  simp only [eA, eB] at hH
  have hSA : 0 ≤ ∑ a, A a := Finset.sum_nonneg fun a _ => hA0 a
  have hSB : 0 ≤ ∑ a, B a := Finset.sum_nonneg fun a _ => hB0 a
  have hwX : wNorm 4 c X = (∑ a, B a) ^ (1 / 4 : ℝ) := by
    have h4 := transferSquares_w4_pow c hc X
    have h0 := transferSquares_w4_nonneg c hc X
    rw [← h4, ← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
  have hsq : Real.sqrt (l2sq u) = (∑ a, A a) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    rfl
  rw [hwX, hsq]
  unfold wNorm
  simp_rw [hterm]
  calc (∑ a, A a ^ (2 / 3 : ℝ) * B a ^ (1 / 3 : ℝ)) ^ (1 / (4 / 3) : ℝ)
      ≤ ((∑ a, A a) ^ (1 / (3 / 2) : ℝ) * (∑ a, B a) ^ (1 / 3 : ℝ)) ^ (1 / (4 / 3) : ℝ) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => mul_nonneg
          (Real.rpow_nonneg (hA0 a) _) (Real.rpow_nonneg (hB0 a) _)) hH (by norm_num)
    _ = (∑ a, A a) ^ (1 / 2 : ℝ) * (∑ a, B a) ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hSA _) (Real.rpow_nonneg hSB _),
          ← Real.rpow_mul hSA, ← Real.rpow_mul hSB]
        norm_num

end Weighted

section Symmetric

omit [NeZero l] in
/-- The pencil `H − E − β[ν]` of a real symmetric `H` is a symmetric matrix. -/
theorem transferSquares_pencil_symm {H : Matrix (Site l) (Site l) ℂ} {E β : ℝ}
    {ν : Site l → ℂ} (hH : RealSym H) : (fieldPencil H E β ν)ᵀ = fieldPencil H E β ν := by
  have hT : Hᵀ = H := by
    ext a b
    have h1 := congrFun (congrFun hH.1 a) b
    rw [conjTranspose_apply] at h1
    rw [transpose_apply, ← h1]
    apply Complex.ext <;> simp [hH.2 b a]
  simp [fieldPencil, transpose_sub, transpose_smul, hT, transpose_one, diagonal_transpose]

/-- `G = (H − E − β[ν])⁻¹` is a symmetric matrix for real symmetric `H`. -/
theorem transferSquares_G_symm {H : Matrix (Site l) (Site l) ℂ} {E β : ℝ} {ν : Site l → ℂ}
    (hH : RealSym H) : ((fieldPencil H E β ν)⁻¹)ᵀ = (fieldPencil H E β ν)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, transferSquares_pencil_symm hH]

/-- For a matrix with real entries, `conj(Δu) = Δ conj(u)`. -/
theorem transferSquares_star_mulVec {Δ : Matrix (Site l) (Site l) ℂ}
    (hΔ : ∀ a b, (Δ a b).im = 0) (u : Site l → ℂ) : star (Δ *ᵥ u) = Δ *ᵥ star u := by
  funext a
  simp only [Pi.star_apply, mulVec, dotProduct, star_sum, star_mul']
  refine Finset.sum_congr rfl fun b _ => ?_
  have h := Complex.conj_eq_iff_im.2 (hΔ a b)
  simp only [Complex.star_def, h]

/-- `‖conj ξ‖_𝓑 = ‖ξ‖_𝓑` when `G` is symmetric. -/
theorem transferSquares_bNorm_star {d : RespData l} (hGs : d.Gᵀ = d.G) (reg : ℝ)
    (ξ : Site l → ℂ) : bNorm d reg (star ξ) = bNorm d reg ξ := by
  have e1 : star (star ξ) ⬝ᵥ (d.G *ᵥ star ξ) = star ξ ⬝ᵥ (d.G *ᵥ ξ) := by
    rw [star_star, dotProduct_mulVec, ← mulVec_transpose, hGs, dotProduct_comm]
  have e2 : l2sq (star ξ) = l2sq ξ := by
    simp only [l2sq, Pi.star_apply, norm_star]
  rw [bNorm, bNorm, bNormSq, bNormSq, e1, e2]

end Symmetric

section Charge

variable {d : RespData l} {Δ : Matrix (Site l) (Site l) ℂ}

/-- The charge bound of §10.2.1 tested against a matrix `M` with `|ζ*Mξ| ≤ λ‖ξ‖_𝓑‖ζ‖_𝓑` on
`ran Δ`: `|tr(MS_b)| ≤ κλ`. -/
theorem transferSquares_charge_scale {reg κ : ℝ} (hch : ChargeLe d Δ reg κ)
    (M : Matrix (Site l) (Site l) ℂ) (lam : ℝ) (hlam : 0 ≤ lam)
    (hM : ∀ u v : Site l → ℂ, ‖star (Δ *ᵥ v) ⬝ᵥ (M *ᵥ (Δ *ᵥ u))‖ ≤
      lam * (bNorm d reg (Δ *ᵥ u) * bNorm d reg (Δ *ᵥ v))) :
    ‖(M * sB d Δ).trace‖ ≤ κ * lam := by
  have hb : ∀ u, 0 ≤ bNorm d reg u := fun u => Real.sqrt_nonneg _
  have hκ : 0 ≤ κ := by
    have h := hch 0 (fun u v => by
      rw [zero_mulVec, dotProduct_zero, norm_zero]
      exact mul_nonneg (hb _) (hb _))
    rwa [Matrix.zero_mul, Matrix.trace_zero, norm_zero] at h
  rcases hlam.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    by_contra hne
    push Not at hne
    set t := ‖(M * sB d Δ).trace‖ with ht
    have h := hch ((((κ + 1) / t : ℝ) : ℂ) • M) (fun u v => by
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul, norm_mul]
      have h1 := hM u v
      rw [← h0, zero_mul] at h1
      rw [le_antisymm h1 (norm_nonneg _), mul_zero]
      exact mul_nonneg (hb _) (hb _))
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← ht, div_mul_cancel₀ _ hne.ne'] at h
    linarith
  · have h := hch (((lam⁻¹ : ℝ) : ℂ) • M) (fun u v => by
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.2 hlam)]
      calc lam⁻¹ * ‖star (Δ *ᵥ v) ⬝ᵥ (M *ᵥ (Δ *ᵥ u))‖ ≤
          lam⁻¹ * (lam * (bNorm d reg (Δ *ᵥ u) * bNorm d reg (Δ *ᵥ v))) :=
            mul_le_mul_of_nonneg_left (hM u v) (inv_nonneg.2 hlam)
        _ = _ := by field_simp)
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hlam), inv_mul_le_iff₀ hpos] at h
    linarith

/-- `∑_{x,z} M_xz Φ_xz = tr(MΦᵀ)`. -/
theorem transferSquares_sum_entry (M Φ : Matrix (Site l) (Site l) ℂ) :
    ∑ x, ∑ z, M x z * Φ x z = (M * Φᵀ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, transpose_apply]

/-- `ζ*(GΦᵀG)ξ = ∑_{x,z} (G conj ζ)_z Φ_xz (Gξ)_x` for a symmetric `G`. -/
theorem transferSquares_adm_eq {G : Matrix (Site l) (Site l) ℂ} (hGs : Gᵀ = G)
    (Φ : Matrix (Site l) (Site l) ℂ) (ζ ξ : Site l → ℂ) :
    star ζ ⬝ᵥ ((G * Φᵀ * G) *ᵥ ξ) = ∑ x, ∑ z, (G *ᵥ star ζ) z * Φ x z * (G *ᵥ ξ) x := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hGs,
    ← mulVec_mulVec]
  generalize G *ᵥ star ζ = Y
  generalize G *ᵥ ξ = X
  simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  ring

/-- The pairing of `G^b − G` with a test matrix `Φ` under the charge bound:
`|∑_{x,z}(G^b − G)_xz Φ_xz| ≤ κλ` when `|∑ (G conj ζ)_z Φ_xz (Gξ)_x| ≤ λ‖ξ‖_𝓑‖ζ‖_𝓑` on
`ran Δ`. -/
theorem transferSquares_pair {reg κ : ℝ} (hch : ChargeLe d Δ reg κ)
    (hgB : gB d Δ = d.G - d.G * sB d Δ * d.G) (hGs : d.Gᵀ = d.G)
    (Φ : Matrix (Site l) (Site l) ℂ) (lam : ℝ) (hlam : 0 ≤ lam)
    (hadm : ∀ u v : Site l → ℂ,
      ‖∑ x, ∑ z, (d.G *ᵥ star (Δ *ᵥ v)) z * Φ x z * (d.G *ᵥ (Δ *ᵥ u)) x‖ ≤
        lam * (bNorm d reg (Δ *ᵥ u) * bNorm d reg (Δ *ᵥ v))) :
    ‖∑ x, ∑ z, (gB d Δ - d.G) x z * Φ x z‖ ≤ κ * lam := by
  have e : ∑ x, ∑ z, (gB d Δ - d.G) x z * Φ x z = -(d.G * Φᵀ * d.G * sB d Δ).trace := by
    rw [hgB, sub_sub_cancel_left, transferSquares_sum_entry, Matrix.neg_mul, Matrix.trace_neg,
      show d.G * sB d Δ * d.G * Φᵀ = (d.G * sB d Δ) * (d.G * Φᵀ) by simp [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp [Matrix.mul_assoc]
  rw [e, norm_neg]
  refine transferSquares_charge_scale hch _ lam hlam fun u v => ?_
  rw [transferSquares_adm_eq hGs]
  exact hadm u v

/-- An operator bound from a bilinear bound:
`|∑_{a,b} u_a M_ab g_b| ≤ t‖u‖₂‖g‖₂` for all `u, g` gives `‖M‖ ≤ t`. -/
theorem transferSquares_op_of_pair (M : Matrix (Site l) (Site l) ℂ) (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ u g : Site l → ℂ, ‖∑ a, ∑ b, u a * M a b * g b‖ ≤
      t * Real.sqrt (l2sq u) * Real.sqrt (l2sq g)) : OpNormLe M t := by
  intro x
  set y := M *ᵥ x with hy
  have e : ((l2sq y : ℝ) : ℂ) = ∑ a, ∑ b, star (y a) * M a b * x b := by
    rw [← transferSquares_dot_self]
    simp only [dotProduct, Pi.star_apply, hy, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have h1 := h (star y) x
  simp only [Pi.star_apply] at h1
  rw [← e, Complex.norm_real, Real.norm_of_nonneg (transferSquares_l2_nonneg _)] at h1
  have e2 : l2sq (star y) = l2sq y := by simp only [l2sq, Pi.star_apply, norm_star]
  rw [e2] at h1
  have hs : Real.sqrt (l2sq y) * Real.sqrt (l2sq y) = l2sq y :=
    Real.mul_self_sqrt (transferSquares_l2_nonneg _)
  have h2 : Real.sqrt (l2sq y) ≤ t * Real.sqrt (l2sq x) := by
    rcases (Real.sqrt_nonneg (l2sq y)).eq_or_lt with h0 | h0
    · rw [← h0]
      exact mul_nonneg ht (Real.sqrt_nonneg _)
    · have : Real.sqrt (l2sq y) * Real.sqrt (l2sq y) ≤
          t * Real.sqrt (l2sq x) * Real.sqrt (l2sq y) := by
        rw [hs]
        linarith
      exact le_of_mul_le_mul_right this h0
  have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  rw [Real.sq_sqrt (transferSquares_l2_nonneg _), mul_pow,
    Real.sq_sqrt (transferSquares_l2_nonneg _)] at h3
  exact h3

end Charge

section Squares

variable {d : RespData l} {Δ : Matrix (Site l) (Site l) ℂ}

/-- `(RGξ)_x = √(βy_x)(Gξ)_x`. -/
theorem transferSquares_unR (ξ : Site l → ℂ) (x : Site l) :
    ((Rmat d * d.G) *ᵥ ξ) x = ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) * (d.G *ᵥ ξ) x := by
  rw [← mulVec_mulVec]
  simp [Rmat, mulVec_diagonal]

/-- `√(βy_z)·√y_z = √𝔪·√c_z`. -/
theorem transferSquares_sqrt_mass (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (z : Site l) :
    Real.sqrt (d.β * d.y z) * Real.sqrt (d.y z) = Real.sqrt d.m * Real.sqrt (d.mass z) := by
  have hyz := hy z
  have hh : d.h = d.β / d.m := rfl
  rw [RespData.mass, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul hm.le, hh]
  congr 1
  field_simp

/-- `√h·(Gζ)_z(Gξ)_z = (RGζ)_z(RGξ)_z/(𝔪√c_z)`. -/
theorem transferSquares_GG (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (ζ ξ : Site l → ℂ) (z : Site l) :
    (d.G *ᵥ ζ) z * ((Real.sqrt d.h : ℝ) : ℂ) * (d.G *ᵥ ξ) z =
      ((Rmat d * d.G) *ᵥ ζ) z * ((Rmat d * d.G) *ᵥ ξ) z /
        ((d.m * Real.sqrt (d.mass z) : ℝ) : ℂ) := by
  have hyz := hy z
  have hh : d.h = d.β / d.m := rfl
  have hhp : 0 < d.h := by rw [hh]; positivity
  have hc : 0 < Real.sqrt (d.mass z) := Real.sqrt_pos.2 (by unfold RespData.mass; positivity)
  have hk : Real.sqrt (d.β * d.y z) ^ 2 = Real.sqrt d.h * (d.m * Real.sqrt (d.mass z)) := by
    rw [Real.sq_sqrt (by positivity), RespData.mass, Real.sqrt_mul hhp.le, Real.sqrt_sq hyz.le]
    have : Real.sqrt d.h * Real.sqrt d.h = d.β / d.m := by rw [Real.mul_self_sqrt hhp.le, hh]
    rw [show Real.sqrt d.h * (d.m * (Real.sqrt d.h * d.y z)) =
      (Real.sqrt d.h * Real.sqrt d.h) * d.m * d.y z by ring, this]
    field_simp
  rw [transferSquares_unR, transferSquares_unR, eq_div_iff (by
    exact_mod_cast (mul_pos hm hc).ne')]
  have hk' : ((Real.sqrt (d.β * d.y z) : ℝ) : ℂ) * ((Real.sqrt (d.β * d.y z) : ℝ) : ℂ) =
      ((Real.sqrt d.h : ℝ) : ℂ) * ((d.m * Real.sqrt (d.mass z) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, hk]
  linear_combination (d.G *ᵥ ζ) z * (d.G *ᵥ ξ) z * hk'.symm

/-- `(Gξ)_x = (RGξ)_x√y_x/(√𝔪√c_x)`. -/
theorem transferSquares_Gy (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (ξ : Site l → ℂ) (x : Site l) :
    (d.G *ᵥ ξ) x = ((Rmat d * d.G) *ᵥ ξ) x * ((Real.sqrt (d.y x) : ℝ) : ℂ) /
      ((Real.sqrt d.m * Real.sqrt (d.mass x) : ℝ) : ℂ) := by
  have hyx := hy x
  have hhp : 0 < d.h := div_pos hβ hm
  have hc : 0 < Real.sqrt (d.mass x) := Real.sqrt_pos.2 (by unfold RespData.mass; positivity)
  have hk := transferSquares_sqrt_mass hm hβ hy x
  have hk' : ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) * ((Real.sqrt (d.y x) : ℝ) : ℂ) =
      ((Real.sqrt d.m * Real.sqrt (d.mass x) : ℝ) : ℂ) := by
    rw [← hk]
    push_cast
    ring
  rw [transferSquares_unR, eq_div_iff (by
    exact_mod_cast (mul_pos (Real.sqrt_pos.2 hm) hc).ne'), ← hk']
  ring

/-- The diagonal test: `|∑_z (G conj ζ)_z √h f_z (Gξ)_z| ≤ ‖f‖₂S₀²‖ξ‖_𝓑‖ζ‖_𝓑/𝔪` on `ran Δ`, from
the output line of (10.8) at order `0` for `G`. -/
theorem transferSquares_diag_adm (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hGs : d.Gᵀ = d.G) (hΔr : ∀ a b, (Δ a b).im = 0) {reg S0 : ℝ} (hS0 : 0 ≤ S0)
    (hsrc : ∀ u, wNorm 4 d.mass ((Rmat d * d.G) *ᵥ (Δ *ᵥ u)) ≤ S0 * bNorm d reg (Δ *ᵥ u))
    (f : Site l → ℂ) (u v : Site l → ℂ) :
    ‖∑ x, ∑ z, (d.G *ᵥ star (Δ *ᵥ v)) z *
        (diagonal fun a => ((Real.sqrt d.h : ℝ) : ℂ) * f a) x z * (d.G *ᵥ (Δ *ᵥ u)) x‖ ≤
      Real.sqrt (l2sq f) * S0 ^ 2 / d.m * (bNorm d reg (Δ *ᵥ u) * bNorm d reg (Δ *ᵥ v)) := by
  have hc : ∀ a, 0 < d.mass a := fun a => by
    have := hy a
    have : 0 < d.h := div_pos hβ hm
    unfold RespData.mass
    positivity
  have e : ∑ x, ∑ z, (d.G *ᵥ star (Δ *ᵥ v)) z *
        (diagonal fun a => ((Real.sqrt d.h : ℝ) : ℂ) * f a) x z * (d.G *ᵥ (Δ *ᵥ u)) x =
      ∑ z, f z * ((Rmat d * d.G) *ᵥ star (Δ *ᵥ v)) z * ((Rmat d * d.G) *ᵥ (Δ *ᵥ u)) z /
        ((d.m * Real.sqrt (d.mass z) : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x (fun z _ hz => by simp [diagonal_apply_ne _ (Ne.symm hz)])
      (by simp), diagonal_apply_eq]
    have := transferSquares_GG hm hβ hy (star (Δ *ᵥ v)) (Δ *ᵥ u) x
    linear_combination f x * this
  rw [e]
  set X := (Rmat d * d.G) *ᵥ (Δ *ᵥ u)
  set Y := (Rmat d * d.G) *ᵥ star (Δ *ᵥ v)
  have hY : wNorm 4 d.mass Y ≤ S0 * bNorm d reg (Δ *ᵥ v) := by
    have h := hsrc (star v)
    rwa [← transferSquares_star_mulVec hΔr, transferSquares_bNorm_star hGs] at h
  have hX : wNorm 4 d.mass X ≤ S0 * bNorm d reg (Δ *ᵥ u) := hsrc u
  have hcs := transferSquares_cs3 d.mass hc f Y X
  have hX0 := transferSquares_w4_nonneg d.mass hc X
  have hY0 := transferSquares_w4_nonneg d.mass hc Y
  calc ‖∑ z, f z * Y z * X z / ((d.m * Real.sqrt (d.mass z) : ℝ) : ℂ)‖
      ≤ ∑ z, ‖f z * Y z * X z / ((d.m * Real.sqrt (d.mass z) : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ = (∑ z, ‖f z‖ * ‖Y z‖ * ‖X z‖ / Real.sqrt (d.mass z)) / d.m := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [norm_div, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg hm.le (Real.sqrt_nonneg _))]
        field_simp
    _ ≤ Real.sqrt (l2sq f) * wNorm 4 d.mass Y * wNorm 4 d.mass X / d.m :=
        div_le_div_of_nonneg_right hcs hm.le
    _ ≤ Real.sqrt (l2sq f) * (S0 * bNorm d reg (Δ *ᵥ v)) * (S0 * bNorm d reg (Δ *ᵥ u)) / d.m := by
        refine div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hY
          (Real.sqrt_nonneg _)) hX hX0 (mul_nonneg (Real.sqrt_nonneg _)
            (mul_nonneg hS0 (Real.sqrt_nonneg _)))) hm.le
    _ = _ := by ring

/-- The block test: for `N` with `‖1_I diag(√y)N diag(√y)w‖_{4,c} ≤ L_b‖w‖_{4/3,c}` on `w`
supported in `J`,
`|∑_{x,z} (G conj ζ)_z (1_I u)_x N_xz (1_J g)_z (Gξ)_x| ≤ L_b‖u‖₂‖g‖₂S₀²‖ξ‖_𝓑‖ζ‖_𝓑/𝔪` on `ran Δ`. -/
theorem transferSquares_block_adm (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hGs : d.Gᵀ = d.G) (hΔr : ∀ a b, (Δ a b).im = 0) {reg S0 : ℝ} (hS0 : 0 ≤ S0)
    (hsrc : ∀ u, wNorm 4 d.mass ((Rmat d * d.G) *ᵥ (Δ *ᵥ u)) ≤ S0 * bNorm d reg (Δ *ᵥ u))
    (I J : Finset (Site l)) (N : Matrix (Site l) (Site l) ℂ) (Lb : ℝ) (hLb : 0 ≤ Lb)
    (hN : ∀ w : Site l → ℂ, (∀ a ∉ J, w a = 0) →
      wNorm 4 d.mass (projOn I *ᵥ ((of fun a b => ((Real.sqrt (d.y a) : ℝ) : ℂ) * N a b *
        ((Real.sqrt (d.y b) : ℝ) : ℂ)) *ᵥ w)) ≤ Lb * wNorm (4 / 3) d.mass w)
    (f g : Site l → ℂ) (u v : Site l → ℂ) :
    ‖∑ x, ∑ z, (d.G *ᵥ star (Δ *ᵥ v)) z *
        ((projOn I *ᵥ f) x * N x z * (projOn J *ᵥ g) z) * (d.G *ᵥ (Δ *ᵥ u)) x‖ ≤
      Lb * Real.sqrt (l2sq f) * Real.sqrt (l2sq g) * S0 ^ 2 / d.m *
        (bNorm d reg (Δ *ᵥ u) * bNorm d reg (Δ *ᵥ v)) := by
  have hc : ∀ a, 0 < d.mass a := fun a => by
    have := hy a
    have : 0 < d.h := div_pos hβ hm
    unfold RespData.mass
    positivity
  set X := (Rmat d * d.G) *ᵥ (Δ *ᵥ u)
  set Y := (Rmat d * d.G) *ᵥ star (Δ *ᵥ v)
  set sc : Site l → ℂ := fun a => ((Real.sqrt d.m * Real.sqrt (d.mass a) : ℝ) : ℂ) with hsc
  set W : Site l → ℂ := fun x => (projOn I *ᵥ f) x * X x / ((Real.sqrt (d.mass x) : ℝ) : ℂ)
  set Z : Site l → ℂ := fun z => (projOn J *ᵥ g) z * Y z / ((Real.sqrt (d.mass z) : ℝ) : ℂ)
  set Nt : Matrix (Site l) (Site l) ℂ := of fun a b => ((Real.sqrt (d.y a) : ℝ) : ℂ) * N a b *
    ((Real.sqrt (d.y b) : ℝ) : ℂ)
  have hPI : ∀ (U : Finset (Site l)) (h : Site l → ℂ) a,
      (projOn U *ᵥ h) a = if a ∈ U then h a else 0 := fun U h a => by
    simp only [projOn, mulVec_diagonal]
    split_ifs <;> simp
  have hZJ : ∀ a ∉ J, Z a = 0 := fun a ha => by simp [Z, hPI, ha]
  have hsm : ((Real.sqrt d.m : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hm).ne'
  have hsc0 : ∀ a, ((Real.sqrt (d.mass a) : ℝ) : ℂ) ≠ 0 := fun a => by
    exact_mod_cast (Real.sqrt_pos.2 (hc a)).ne'
  have hyx : ∀ a, (d.G *ᵥ (Δ *ᵥ u)) a = X a * ((Real.sqrt (d.y a) : ℝ) : ℂ) /
      ((Real.sqrt d.m * Real.sqrt (d.mass a) : ℝ) : ℂ) := transferSquares_Gy hm hβ hy (Δ *ᵥ u)
  have hyz : ∀ a, (d.G *ᵥ star (Δ *ᵥ v)) a = Y a * ((Real.sqrt (d.y a) : ℝ) : ℂ) /
      ((Real.sqrt d.m * Real.sqrt (d.mass a) : ℝ) : ℂ) :=
    transferSquares_Gy hm hβ hy (star (Δ *ᵥ v))
  have e : ∑ x, ∑ z, (d.G *ᵥ star (Δ *ᵥ v)) z *
        ((projOn I *ᵥ f) x * N x z * (projOn J *ᵥ g) z) * (d.G *ᵥ (Δ *ᵥ u)) x =
      (∑ x, W x * (Nt *ᵥ Z) x) / ((d.m : ℝ) : ℂ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hyx x]
    simp_rw [hyz]
    rw [show (Nt *ᵥ Z) x = ∑ z, Nt x z * Z z from rfl, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [W, Z, Nt, of_apply]
    have hm2 : ((Real.sqrt d.m : ℝ) : ℂ) * ((Real.sqrt d.m : ℝ) : ℂ) = ((d.m : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hm.le]
    have hm0 : ((d.m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have hcx := hsc0 x
    have hcz := hsc0 z
    push_cast
    field_simp
    rw [sq, hm2]
    ring
  rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hX : wNorm 4 d.mass X ≤ S0 * bNorm d reg (Δ *ᵥ u) := hsrc u
  have hY : wNorm 4 d.mass Y ≤ S0 * bNorm d reg (Δ *ᵥ v) := by
    have h := hsrc (star v)
    rwa [← transferSquares_star_mulVec hΔr, transferSquares_bNorm_star hGs] at h
  have hl2P : ∀ (U : Finset (Site l)) (h : Site l → ℂ),
      Real.sqrt (l2sq (projOn U *ᵥ h)) ≤ Real.sqrt (l2sq h) := fun U h => by
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)
    rw [hPI]
    split_ifs <;> simp
  have hW : wNorm (4 / 3) d.mass W ≤ Real.sqrt (l2sq f) * (S0 * bNorm d reg (Δ *ᵥ u)) :=
    (transferSquares_mulw d.mass hc (projOn I *ᵥ f) X).trans (mul_le_mul (hl2P I f) hX
      (transferSquares_w4_nonneg _ hc _) (Real.sqrt_nonneg _))
  have hZ : wNorm (4 / 3) d.mass Z ≤ Real.sqrt (l2sq g) * (S0 * bNorm d reg (Δ *ᵥ v)) :=
    (transferSquares_mulw d.mass hc (projOn J *ᵥ g) Y).trans (mul_le_mul (hl2P J g) hY
      (transferSquares_w4_nonneg _ hc _) (Real.sqrt_nonneg _))
  have hNZ : wNorm 4 d.mass (projOn I *ᵥ (Nt *ᵥ Z)) ≤ Lb * wNorm (4 / 3) d.mass Z := hN Z hZJ
  have hWI : ∑ x, W x * (Nt *ᵥ Z) x = ∑ x, (projOn I *ᵥ (Nt *ᵥ Z)) x * W x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hPI]
    by_cases hx : x ∈ I
    · rw [ite_eq_left_iff.2 (fun h => absurd hx h), mul_comm]
    · simp [W, hPI, hx]
  rw [hWI]
  have hH := transferSquares_holder d.mass hc (projOn I *ᵥ (Nt *ᵥ Z)) W
  have hb0 : 0 ≤ bNorm d reg (Δ *ᵥ u) := Real.sqrt_nonneg _
  have hb1 : 0 ≤ bNorm d reg (Δ *ᵥ v) := Real.sqrt_nonneg _
  have hW0 := transferSquares_wp_nonneg (4 / 3) d.mass hc W
  have hZ0 := transferSquares_wp_nonneg (4 / 3) d.mass hc Z
  rw [div_le_iff₀ hm]
  calc ‖∑ x, (projOn I *ᵥ (Nt *ᵥ Z)) x * W x‖
      ≤ wNorm 4 d.mass (projOn I *ᵥ (Nt *ᵥ Z)) * wNorm (4 / 3) d.mass W := hH
    _ ≤ (Lb * (Real.sqrt (l2sq g) * (S0 * bNorm d reg (Δ *ᵥ v)))) *
          (Real.sqrt (l2sq f) * (S0 * bNorm d reg (Δ *ᵥ u))) := by
        refine mul_le_mul (hNZ.trans (mul_le_mul_of_nonneg_left hZ hLb)) hW hW0 ?_
        positivity
    _ = _ := by
        field_simp

variable {reg κ S0 : ℝ}

/-- The squares of a block against the charge: for `N` as in `transferSquares_block_adm`,
`|∑_{x,z}(G^b − G)_xz (1_I u)_x N_xz (1_J g)_z| ≤ κL_b‖u‖₂‖g‖₂S₀²/𝔪`. -/
theorem transferSquares_pairN (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hGs : d.Gᵀ = d.G) (hΔr : ∀ a b, (Δ a b).im = 0) (hS0 : 0 ≤ S0)
    (hsrc : ∀ u, wNorm 4 d.mass ((Rmat d * d.G) *ᵥ (Δ *ᵥ u)) ≤ S0 * bNorm d reg (Δ *ᵥ u))
    (hch : ChargeLe d Δ reg κ) (hgB : gB d Δ = d.G - d.G * sB d Δ * d.G)
    (I J : Finset (Site l)) (N : Matrix (Site l) (Site l) ℂ) (Lb : ℝ) (hLb : 0 ≤ Lb)
    (hN : ∀ w : Site l → ℂ, (∀ a ∉ J, w a = 0) →
      wNorm 4 d.mass (projOn I *ᵥ ((of fun a b => ((Real.sqrt (d.y a) : ℝ) : ℂ) * N a b *
        ((Real.sqrt (d.y b) : ℝ) : ℂ)) *ᵥ w)) ≤ Lb * wNorm (4 / 3) d.mass w)
    (f g : Site l → ℂ) :
    ‖∑ x, ∑ z, (gB d Δ - d.G) x z * ((projOn I *ᵥ f) x * N x z * (projOn J *ᵥ g) z)‖ ≤
      κ * (Lb * Real.sqrt (l2sq f) * Real.sqrt (l2sq g) * S0 ^ 2 / d.m) :=
  transferSquares_pair hch hgB hGs (of fun x z => (projOn I *ᵥ f) x * N x z * (projOn J *ᵥ g) z)
    _ (by positivity) fun u v =>
      transferSquares_block_adm hm hβ hy hGs hΔr hS0 hsrc I J N Lb hLb hN f g u v

/-- `(P_U h)_a = 1_U(a)h_a`. -/
theorem transferSquares_proj_apply (U : Finset (Site l)) (h : Site l → ℂ) (a : Site l) :
    (projOn U *ᵥ h) a = if a ∈ U then h a else 0 := by
  simp only [projOn, mulVec_diagonal]
  split_ifs <;> simp

/-- `(P_I A P_J)_ab = 1_I(a)A_ab1_J(b)`. -/
theorem transferSquares_block_apply (I J : Finset (Site l)) (A : Matrix (Site l) (Site l) ℂ)
    (a b : Site l) :
    (projOn I * A * projOn J) a b = (if a ∈ I then 1 else 0) * A a b * (if b ∈ J then 1 else 0)
        := by
  simp only [projOn, diagonal_mul, mul_diagonal]

/-- `∑_{a,b} u_a (P_I A P_J)_ab g_b = ∑_{a,b} (P_I u)_a A_ab (P_J g)_b`. -/
theorem transferSquares_block_sum (I J : Finset (Site l)) (A : Matrix (Site l) (Site l) ℂ)
    (u g : Site l → ℂ) :
    ∑ a, ∑ b, u a * (projOn I * A * projOn J) a b * g b =
      ∑ a, ∑ b, A a b * ((projOn I *ᵥ u) a * (projOn J *ᵥ g) b) := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [transferSquares_block_apply, transferSquares_proj_apply, transferSquares_proj_apply]
  split_ifs <;> ring

/-- `‖conj u‖₂ = ‖u‖₂`. -/
theorem transferSquares_l2_star (u : Site l → ℂ) : l2sq (star u) = l2sq u := by
  simp only [l2sq, Pi.star_apply, norm_star]

/-- The local square norm of (10.17): `‖√h(G^b − G)_{zz}‖_loc ≤ S₀²κ/𝔪`. -/
theorem transferSquares_loc (cg : CellGrid l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (hGs : d.Gᵀ = d.G) (hΔr : ∀ a b, (Δ a b).im = 0) (hS0 : 0 ≤ S0)
    (hsrc : ∀ u, wNorm 4 d.mass ((Rmat d * d.G) *ᵥ (Δ *ᵥ u)) ≤ S0 * bNorm d reg (Δ *ᵥ u))
    (hch : ChargeLe d Δ reg κ) (hgB : gB d Δ = d.G - d.G * sB d Δ * d.G) :
    LocLe cg (fun z => ((Real.sqrt d.h : ℝ) : ℂ) * (gB d Δ z z - d.G z z)) (S0 ^ 2 * (κ / d.m))
        := by
  intro I
  set U := Probe.cellSet cg I
  set F : Site l → ℂ := fun z => ((Real.sqrt d.h : ℝ) : ℂ) * (gB d Δ z z - d.G z z) with hF
  set fv : Site l → ℂ := fun z => if z ∈ U then star (F z) else 0 with hfv
  set s := ∑ a ∈ U, ‖F a‖ ^ 2 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hl2 : l2sq fv = s := by
    rw [l2sq, hs, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ U)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun a => a ∉ U) (fun a ha => by
      simp only [Finset.mem_filter] at ha
      simp [hfv, ha.2]), add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp [hfv, ha]
  have hpr := transferSquares_pair hch hgB hGs
    (diagonal fun a => ((Real.sqrt d.h : ℝ) : ℂ) * fv a) _ (by positivity)
    fun u v => transferSquares_diag_adm hm hβ hy hGs hΔr hS0 hsrc fv u v
  have he : ∑ x, ∑ z, (gB d Δ - d.G) x z *
      (diagonal fun a => ((Real.sqrt d.h : ℝ) : ℂ) * fv a) x z = ((s : ℝ) : ℂ) := by
    have h1 : ∀ x, ∑ z, (gB d Δ - d.G) x z *
        (diagonal fun a => ((Real.sqrt d.h : ℝ) : ℂ) * fv a) x z =
          if x ∈ U then ((‖F x‖ ^ 2 : ℝ) : ℂ) else 0 := fun x => by
      rw [Finset.sum_eq_single x (fun z _ hz => by simp [diagonal_apply_ne _ (Ne.symm hz)])
        (by simp), diagonal_apply_eq]
      by_cases hx : x ∈ U
      · simp only [hfv, hx, ite_true, hF, Matrix.sub_apply]
        rw [show (gB d Δ x x - d.G x x) * (((Real.sqrt d.h : ℝ) : ℂ) *
          star (((Real.sqrt d.h : ℝ) : ℂ) * (gB d Δ x x - d.G x x))) =
            (((Real.sqrt d.h : ℝ) : ℂ) * (gB d Δ x x - d.G x x)) *
              star (((Real.sqrt d.h : ℝ) : ℂ) * (gB d Δ x x - d.G x x)) by
          simp only [star_mul', Complex.star_def, Complex.conj_ofReal]; ring]
        rw [Complex.star_def, Complex.mul_conj']
        push_cast
        ring
      · simp [hfv, hx]
    simp_rw [h1]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, hs]
    push_cast
    rfl
  rw [he, Complex.norm_real, Real.norm_of_nonneg hs0, hl2] at hpr
  have hsq := Real.mul_self_sqrt hs0
  have hsqrt0 := Real.sqrt_nonneg s
  rcases hsqrt0.eq_or_lt with h0 | hpos
  · have : s = 0 := by rw [← hsq, ← h0, mul_zero]
    rw [this]
    positivity
  · have h2 : Real.sqrt s ≤ S0 ^ 2 * (κ / d.m) := by
      have h3 : Real.sqrt s * Real.sqrt s ≤ (S0 ^ 2 * (κ / d.m)) * Real.sqrt s := by
        rw [hsq]
        calc s ≤ κ * (Real.sqrt s * S0 ^ 2 / d.m) := hpr
          _ = _ := by ring
      exact le_of_mul_le_mul_right h3 hpos
    calc s = Real.sqrt s ^ 2 := by rw [sq, hsq]
      _ ≤ (S0 ^ 2 * (κ / d.m)) ^ 2 := pow_le_pow_left₀ hsqrt0 h2 2

/-- The squares `Q` of (10.17) on one block:
`‖P_I(Q_{C^b} − Q_C)P_J‖ ≤ S₀²L_bκ/𝔪` when `‖1_I(C^b + C)w‖_{4,c} ≤ L_b‖w‖_{4/3,c}` on `w`
supported in `J`, `C^b = RG^bR`. -/
theorem transferSquares_Q (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hGs : d.Gᵀ = d.G) (hΔr : ∀ a b, (Δ a b).im = 0) (hS0 : 0 ≤ S0)
    (hsrc : ∀ u, wNorm 4 d.mass ((Rmat d * d.G) *ᵥ (Δ *ᵥ u)) ≤ S0 * bNorm d reg (Δ *ᵥ u))
    (hch : ChargeLe d Δ reg κ) (hgB : gB d Δ = d.G - d.G * sB d Δ * d.G)
    (I J : Finset (Site l)) (Lb : ℝ) (hLb : 0 ≤ Lb)
    (hB : ∀ w : Site l → ℂ, (∀ a ∉ J, w a = 0) →
      wNorm 4 d.mass (projOn I *ᵥ ((RespData.C ⟨d.m, d.β, gB d Δ, d.ν⟩ + d.C) *ᵥ w)) ≤
        Lb * wNorm (4 / 3) d.mass w) :
    OpNormLe (projOn I * (analyticQ (gB d Δ) d.β - analyticQ d.G d.β) * projOn J)
      (S0 ^ 2 * Lb * (κ / d.m)) := by
  have hκ : 0 ≤ κ := by
    have h := hch 0 (fun u v => by
      rw [zero_mulVec, dotProduct_zero, norm_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rwa [Matrix.zero_mul, Matrix.trace_zero, norm_zero] at h
  set N : Matrix (Site l) (Site l) ℂ := of fun a b => ((d.β : ℝ) : ℂ) * (gB d Δ a b + d.G a b)
  have hNC : (of fun a b => ((Real.sqrt (d.y a) : ℝ) : ℂ) * N a b *
      ((Real.sqrt (d.y b) : ℝ) : ℂ)) = RespData.C ⟨d.m, d.β, gB d Δ, d.ν⟩ + d.C := by
    ext a b
    simp only [N, of_apply, Matrix.add_apply, RespData.C, RespData.y]
    ring
  refine transferSquares_op_of_pair _ _ (by positivity) fun u g => ?_
  rw [transferSquares_block_sum]
  have e : ∑ a, ∑ b, (analyticQ (gB d Δ) d.β - analyticQ d.G d.β) a b *
      ((projOn I *ᵥ u) a * (projOn J *ᵥ g) b) =
      ∑ x, ∑ z, (gB d Δ - d.G) x z * ((projOn I *ᵥ u) x * N x z * (projOn J *ᵥ g) z) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [analyticQ, N, Matrix.sub_apply, of_apply]
    ring
  rw [e]
  refine (transferSquares_pairN hm hβ hy hGs hΔr hS0 hsrc hch hgB I J N Lb hLb
    (by rw [hNC]; exact hB) u g).trans (le_of_eq ?_)
  ring

/-- The squares `K` of (10.17) on one block:
`‖P_I(K_{C^b} − K_C)P_J‖ ≤ S₀²L_bκ/𝔪`, `K_xz = β|G_xz|²`, under the block bound of
`transferSquares_Q`. -/
theorem transferSquares_K (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hGs : d.Gᵀ = d.G) (hΔr : ∀ a b, (Δ a b).im = 0) (hS0 : 0 ≤ S0)
    (hsrc : ∀ u, wNorm 4 d.mass ((Rmat d * d.G) *ᵥ (Δ *ᵥ u)) ≤ S0 * bNorm d reg (Δ *ᵥ u))
    (hch : ChargeLe d Δ reg κ) (hgB : gB d Δ = d.G - d.G * sB d Δ * d.G)
    (I J : Finset (Site l)) (Lb : ℝ) (hLb : 0 ≤ Lb)
    (hB : ∀ w : Site l → ℂ, (∀ a ∉ J, w a = 0) →
      wNorm 4 d.mass (projOn I *ᵥ ((RespData.C ⟨d.m, d.β, gB d Δ, d.ν⟩ + d.C) *ᵥ w)) ≤
        Lb * wNorm (4 / 3) d.mass w) :
    OpNormLe (projOn I * (kMat ⟨d.m, d.β, gB d Δ, d.ν⟩ - kMat d) * projOn J)
      (S0 ^ 2 * Lb * (κ / d.m)) := by
  have hκ : 0 ≤ κ := by
    have h := hch 0 (fun u v => by
      rw [zero_mulVec, dotProduct_zero, norm_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rwa [Matrix.zero_mul, Matrix.trace_zero, norm_zero] at h
  set M := RespData.C ⟨d.m, d.β, gB d Δ, d.ν⟩ + d.C
  set N : Matrix (Site l) (Site l) ℂ :=
    of fun a b => ((d.β : ℝ) : ℂ) * star (gB d Δ a b + d.G a b) with hN
  have hNC : ∀ w : Site l → ℂ, (of fun a b => ((Real.sqrt (d.y a) : ℝ) : ℂ) * N a b *
      ((Real.sqrt (d.y b) : ℝ) : ℂ)) *ᵥ w = star (M *ᵥ star w) := by
    intro w
    funext a
    simp only [mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', star_star, N, M, of_apply,
      Matrix.add_apply, RespData.C, RespData.y]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Complex.star_def, map_mul, map_add, Complex.conj_ofReal]
    ring
  have hB' : ∀ w : Site l → ℂ, (∀ a ∉ J, w a = 0) →
      wNorm 4 d.mass (projOn I *ᵥ ((of fun a b => ((Real.sqrt (d.y a) : ℝ) : ℂ) * N a b *
        ((Real.sqrt (d.y b) : ℝ) : ℂ)) *ᵥ w)) ≤ Lb * wNorm (4 / 3) d.mass w := by
    intro w hw
    have h := hB (star w) (fun a ha => by simp [hw a ha])
    have e1 : wNorm 4 d.mass (projOn I *ᵥ ((of fun a b => ((Real.sqrt (d.y a) : ℝ) : ℂ) * N a b *
        ((Real.sqrt (d.y b) : ℝ) : ℂ)) *ᵥ w)) = wNorm 4 d.mass (projOn I *ᵥ (M *ᵥ star w)) := by
      refine transferSquares_wp_congr 4 d.mass _ _ fun a => ?_
      rw [hNC, transferSquares_proj_apply, transferSquares_proj_apply]
      split_ifs <;> simp
    have e2 : wNorm (4 / 3) d.mass (star w) = wNorm (4 / 3) d.mass w :=
      transferSquares_wp_congr _ d.mass _ _ fun a => by simp
    rw [e1, ← e2]
    exact h
  refine transferSquares_op_of_pair _ _ (by positivity) fun u g => ?_
  rw [transferSquares_block_sum]
  set P1 := ∑ x, ∑ z, (gB d Δ - d.G) x z * ((projOn I *ᵥ u) x * N x z * (projOn J *ᵥ g) z)
  set P2 := ∑ x, ∑ z, (gB d Δ - d.G) x z *
    ((projOn I *ᵥ star u) x * N x z * (projOn J *ᵥ star g) z)
  have e : ∑ a, ∑ b, (kMat ⟨d.m, d.β, gB d Δ, d.ν⟩ - kMat d) a b *
      ((projOn I *ᵥ u) a * (projOn J *ᵥ g) b) = (P1 + star P2) / 2 := by
    simp only [P1, P2, star_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [transferSquares_proj_apply, transferSquares_proj_apply, transferSquares_proj_apply,
      transferSquares_proj_apply]
    simp only [kMat, N, Matrix.sub_apply, of_apply, Pi.star_apply]
    have k1 : ((‖gB d Δ a b‖ : ℝ) : ℂ) ^ 2 = gB d Δ a b * star (gB d Δ a b) := by
      rw [Complex.star_def, Complex.mul_conj']
    have k2 : ((‖d.G a b‖ : ℝ) : ℂ) ^ 2 = d.G a b * star (d.G a b) := by
      rw [Complex.star_def, Complex.mul_conj']
    push_cast
    rw [k1, k2]
    split_ifs <;> simp only [Complex.star_def, map_mul, map_add, map_sub, Complex.conj_ofReal,
      Complex.conj_conj, map_zero] <;> ring
  rw [e]
  have h1 := transferSquares_pairN hm hβ hy hGs hΔr hS0 hsrc hch hgB I J N Lb hLb hB' u g
  have h2 := transferSquares_pairN hm hβ hy hGs hΔr hS0 hsrc hch hgB I J N Lb hLb hB'
    (star u) (star g)
  rw [transferSquares_l2_star, transferSquares_l2_star] at h2
  rw [norm_div, Complex.norm_ofNat]
  calc ‖P1 + star P2‖ / 2 ≤ (‖P1‖ + ‖P2‖) / 2 := by
        gcongr
        exact (norm_add_le _ _).trans (by rw [norm_star])
    _ ≤ (κ * (Lb * Real.sqrt (l2sq u) * Real.sqrt (l2sq g) * S0 ^ 2 / d.m) +
          κ * (Lb * Real.sqrt (l2sq u) * Real.sqrt (l2sq g) * S0 ^ 2 / d.m)) / 2 := by
        gcongr
    _ = _ := by ring

end Squares

section Distance


/-- The cyclic distance is the absolute value of the least-absolute-value representative. -/
theorem transferSquares_cyclicDist_eq (x y : ZMod l) :
    cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- Adding an integer `k` moves the least-absolute-value representative by at most `|k|`. -/
theorem transferSquares_valMinAbs_add_le (a : ZMod l) (k : ℤ) :
    (a + k).valMinAbs.natAbs ≤ a.valMinAbs.natAbs + k.natAbs := by
  have h := ZMod.natAbs_min_of_le_div_two l (a + k).valMinAbs (a.valMinAbs + k)
    (by push_cast [ZMod.coe_valMinAbs]; rfl) (ZMod.natAbs_valMinAbs_le _)
  omega

/-- The cyclic distance is symmetric. -/
theorem transferSquares_cyclicDist_comm (a b : ZMod l) : cyclicDist a b = cyclicDist b a := by
  rw [transferSquares_cyclicDist_eq, transferSquares_cyclicDist_eq, ← neg_sub,
      ZMod.natAbs_valMinAbs_neg]

/-- The triangle inequality for the cyclic distance. -/
theorem transferSquares_cyclicDist_triangle (a b c : ZMod l) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  rw [transferSquares_cyclicDist_eq, transferSquares_cyclicDist_eq, transferSquares_cyclicDist_eq]
  have h := transferSquares_valMinAbs_add_le (a - b) (b - c).valMinAbs
  rw [ZMod.coe_valMinAbs, sub_add_sub_cancel] at h
  omega

/-- The torus distance is symmetric. -/
theorem transferSquares_torusDist_comm (x y : Site l) : torusDist x y = torusDist y x := by
  rw [torusDist, torusDist, transferSquares_cyclicDist_comm x.1,
      transferSquares_cyclicDist_comm x.2]

/-- The triangle inequality for the torus distance. -/
theorem transferSquares_torusDist_triangle (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h1 := transferSquares_cyclicDist_triangle x.1 y.1 z.1
  have h2 := transferSquares_cyclicDist_triangle x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- The distance to a fixed site changes by at most the distance between the two sites. -/
theorem transferSquares_dist_lipschitz (x y z : Site l) :
    |(torusDist x z : ℝ) - torusDist y z| ≤ torusDist x y := by
  have h1 := transferSquares_torusDist_triangle x y z
  have h2 := transferSquares_torusDist_triangle y x z
  rw [transferSquares_torusDist_comm y x] at h2
  have h1' : (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by exact_mod_cast h1
  have h2' : (torusDist y z : ℝ) ≤ torusDist x y + torusDist x z := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

end Distance

section Resolvent

/-- The Schur test: absolute row and column sums at most `r` give `‖M‖ ≤ r`. -/
theorem transferSquares_schur (M : Matrix (Site l) (Site l) ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hrow : ∀ a, ∑ b, ‖M a b‖ ≤ r) (hcol : ∀ b, ∑ a, ‖M a b‖ ≤ r) : OpNormLe M r := by
  intro z
  have h1 : ∀ a, ‖(M *ᵥ z) a‖ ^ 2 ≤ r * ∑ b, ‖M a b‖ * ‖z b‖ ^ 2 := fun a => by
    have e : ‖(M *ᵥ z) a‖ ≤ ∑ b, Real.sqrt ‖M a b‖ * (Real.sqrt ‖M a b‖ * ‖z b‖) := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
      rw [norm_mul, ← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => Real.sqrt ‖M a b‖)
      (fun b => Real.sqrt ‖M a b‖ * ‖z b‖)
    simp only [mul_pow, Real.sq_sqrt (norm_nonneg _)] at hcs
    calc ‖(M *ᵥ z) a‖ ^ 2 ≤ (∑ b, Real.sqrt ‖M a b‖ * (Real.sqrt ‖M a b‖ * ‖z b‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) e 2
      _ ≤ (∑ b, ‖M a b‖) * ∑ b, ‖M a b‖ * ‖z b‖ ^ 2 := hcs
      _ ≤ r * ∑ b, ‖M a b‖ * ‖z b‖ ^ 2 := mul_le_mul_of_nonneg_right (hrow a)
          (Finset.sum_nonneg fun b _ => by positivity)
  calc ∑ a, ‖(M *ᵥ z) a‖ ^ 2 ≤ ∑ a, r * ∑ b, ‖M a b‖ * ‖z b‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => h1 a
    _ = r * ∑ b, (∑ a, ‖M a b‖) * ‖z b‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ r * ∑ b, r * ‖z b‖ ^ 2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_right (hcol b) (sq_nonneg _)) hr
    _ = r ^ 2 * ∑ b, ‖z b‖ ^ 2 := by rw [← Finset.mul_sum]; ring

/-- The Combes–Thomas bound of §10.2.3: for an invertible `P` with `‖P⁻¹‖ ≤ 1/c` and weights
`φ > 0` with `‖[φ]⁻¹P[φ] − P‖ ≤ c/2`, `|(P⁻¹)_{us}|φ_s/φ_u ≤ 2/c`. -/
theorem transferSquares_ct (P : Matrix (Site l) (Site l) ℂ) (hP : IsUnit P.det) {c : ℝ}
    (hc : 0 < c) (hinv : OpNormLe P⁻¹ (1 / c)) (φ : Site l → ℝ) (hφ : ∀ a, 0 < φ a)
    (hQ : OpNormLe (diagonal (fun a => ((φ a : ℝ) : ℂ)⁻¹) * P *
      diagonal (fun a => ((φ a : ℝ) : ℂ)) - P) (c / 2)) (u s : Site l) :
    ‖P⁻¹ u s‖ * (φ s / φ u) ≤ 2 / c := by
  set Dm := diagonal (fun a => ((φ a : ℝ) : ℂ)⁻¹)
  set Dp := diagonal (fun a => ((φ a : ℝ) : ℂ))
  have hφc : ∀ a, ((φ a : ℝ) : ℂ) ≠ 0 := fun a => by exact_mod_cast (hφ a).ne'
  have hDD : Dp * Dm = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    exact mul_inv_cancel₀ (hφc a)
  set z := (Dm * P⁻¹ * Dp) *ᵥ Pi.single s (1 : ℂ) with hz
  have hQz : (Dm * P * Dp) *ᵥ z = Pi.single s 1 := by
    rw [hz, mulVec_mulVec]
    have : Dm * P * Dp * (Dm * P⁻¹ * Dp) = Dm * Dp := by
      calc Dm * P * Dp * (Dm * P⁻¹ * Dp) = Dm * P * (Dp * Dm) * P⁻¹ * Dp := by
            simp only [Matrix.mul_assoc]
        _ = Dm * Dp := by rw [hDD, Matrix.mul_one, Matrix.mul_assoc Dm P, mul_nonsing_inv _ hP,
            Matrix.mul_one]
    rw [this, diagonal_mul_diagonal]
    funext a
    by_cases h : a = s
    · subst h
      simp [inv_mul_cancel₀ (hφc a)]
    · simp [h]
  have hs1 : Real.sqrt (l2sq (Pi.single s (1 : ℂ) : Site l → ℂ)) = 1 := by
    rw [l2sq, Finset.sum_eq_single s (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have hPz : Real.sqrt (l2sq z) ≤ 1 / c * Real.sqrt (l2sq (P *ᵥ z)) := by
    have h := transferSquares_op_nrm hinv (by positivity) (P *ᵥ z)
    rwa [mulVec_mulVec, nonsing_inv_mul _ hP, one_mulVec] at h
  have hsplit : P *ᵥ z = (Dm * P * Dp) *ᵥ z - (Dm * P * Dp - P) *ᵥ z := by
    rw [sub_mulVec]
    abel
  have hPz2 : Real.sqrt (l2sq (P *ᵥ z)) ≤ 1 + c / 2 * Real.sqrt (l2sq z) := by
    rw [hsplit, sub_eq_add_neg]
    refine (transferSquares_nrm_add _ _).trans ?_
    rw [transferSquares_nrm_neg, hQz, hs1]
    exact add_le_add le_rfl (transferSquares_op_nrm hQ (by positivity) z)
  have hzn : Real.sqrt (l2sq z) ≤ 2 / c := by
    have h3 := hPz.trans (mul_le_mul_of_nonneg_left hPz2 (by positivity : (0 : ℝ) ≤ 1 / c))
    have e : 1 / c * (1 + c / 2 * Real.sqrt (l2sq z)) = 1 / c + Real.sqrt (l2sq z) / 2 := by
      field_simp
    rw [e] at h3
    calc Real.sqrt (l2sq z) = 2 * (Real.sqrt (l2sq z) / 2) := by ring
      _ ≤ 2 * (1 / c) := by linarith
      _ = 2 / c := by ring
  have hzu : z u = ((φ u : ℝ) : ℂ)⁻¹ * P⁻¹ u s * ((φ s : ℝ) : ℂ) := by
    rw [hz, ← mulVec_mulVec]
    simp only [Dm, Dp, mulVec, dotProduct, diagonal_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_eq_single s (fun b _ hb => by simp [diagonal_apply_ne _ hb])
      (by simp), diagonal_apply_eq]
  have hent : ‖z u‖ ≤ Real.sqrt (l2sq z) := by
    rw [← Real.sqrt_sq (norm_nonneg (z u))]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun b _ => sq_nonneg ‖z b‖)
      (Finset.mem_univ u))
  rw [hzu, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (hφ u).le, Real.norm_of_nonneg (hφ s).le] at hent
  calc ‖P⁻¹ u s‖ * (φ s / φ u) = (φ u)⁻¹ * ‖P⁻¹ u s‖ * φ s := by ring
    _ ≤ 2 / c := hent.trans hzn

/-- The resolvent identity `A⁻¹ − B⁻¹ = A⁻¹(B − A)B⁻¹`. -/
theorem transferSquares_resolvent (A B : Matrix (Site l) (Site l) ℂ) (hA : IsUnit A.det)
    (hB : IsUnit B.det) : A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, mul_nonsing_inv _ hB, Matrix.mul_one,
    nonsing_inv_mul _ hA, Matrix.one_mul]

omit [NeZero l] in
/-- A real symmetric matrix is symmetric. -/
theorem transferSquares_symm {M : Matrix (Site l) (Site l) ℂ} (hM : RealSym M) (a b : Site l) :
    M a b = M b a := by
  have h1 := congrFun (congrFun hM.1 a) b
  rw [conjTranspose_apply] at h1
  rw [← h1]
  apply Complex.ext <;> simp [hM.2 b a]

omit [NeZero l] in
/-- `H − E − β[ν] + Δ` is the pencil of `H + Δ`. -/
theorem transferSquares_pencil_add (H Δ : Matrix (Site l) (Site l) ℂ) (E β : ℝ) (ν : Site l → ℂ) :
    fieldPencil H E β ν + Δ = fieldPencil (H + Δ) E β ν := by
  simp only [fieldPencil]
  abel

/-- The conjugation of the pencil of `H + Δ` by `e^{σ dist(u,·)}`: for `σK ≤ 1` and hopping
range and row sums `K`, `‖[φ]⁻¹P[φ] − P‖ ≤ 4σK²` (Schur). -/
theorem transferSquares_ct_pencil {H Δ : Matrix (Site l) (Site l) ℂ} (E β : ℝ) (ν : Site l → ℂ)
    (hH : RealSym H) (hΔ : RealSym Δ) {K σ : ℝ} (hσ : 0 ≤ σ) (hσK : σ * K ≤ 1)
    (hHr : HopRange H K) (hΔh : HopRange Δ K) (u : Site l) :
    OpNormLe (diagonal (fun a => ((Real.exp (σ * torusDist u a) : ℝ) : ℂ)⁻¹) *
      fieldPencil (H + Δ) E β ν * diagonal (fun a => ((Real.exp (σ * torusDist u a) : ℝ) : ℂ)) -
        fieldPencil (H + Δ) E β ν) (4 * σ * K ^ 2) := by
  have hK : 0 ≤ K := by
    have := hHr.2 u
    exact le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) this
  set φ : Site l → ℝ := fun a => Real.exp (σ * torusDist u a) with hφ
  set M := diagonal (fun a => ((φ a : ℝ) : ℂ)⁻¹) * fieldPencil (H + Δ) E β ν *
    diagonal (fun a => ((φ a : ℝ) : ℂ)) - fieldPencil (H + Δ) E β ν with hM
  have hent : ∀ a b, ‖M a b‖ ≤ if a = b then 0 else 2 * σ * K * (‖H a b‖ + ‖Δ a b‖) := by
    intro a b
    have hMab : M a b = (((φ b / φ a : ℝ) : ℂ) - 1) * fieldPencil (H + Δ) E β ν a b := by
      simp only [hM, Matrix.sub_apply, diagonal_mul, mul_diagonal]
      push_cast
      field_simp
    split_ifs with hab
    · subst hab
      rw [hMab, div_self (Real.exp_pos _).ne']
      simp
    have hP : fieldPencil (H + Δ) E β ν a b = H a b + Δ a b := by
      simp [fieldPencil, hab, Matrix.one_apply_ne hab]
    rw [hMab, hP, norm_mul]
    by_cases hd : K < (torusDist a b : ℝ)
    · rw [hHr.1 a b hd, hΔh.1 a b hd]
      simp
    push Not at hd
    have hlip := transferSquares_dist_lipschitz b a u
    rw [transferSquares_torusDist_comm b a] at hlip
    have hx : |σ * (torusDist u b : ℝ) - σ * torusDist u a| ≤ σ * K := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hσ, transferSquares_torusDist_comm u b,
        transferSquares_torusDist_comm u a]
      exact mul_le_mul_of_nonneg_left (hlip.trans hd) hσ
    have he : φ b / φ a = Real.exp (σ * torusDist u b - σ * torusDist u a) := by
      rw [hφ, Real.exp_sub]
    have h1 : ‖((φ b / φ a : ℝ) : ℂ) - 1‖ ≤ 2 * (σ * K) := by
      rw [he, show ((Real.exp (σ * torusDist u b - σ * torusDist u a) : ℝ) : ℂ) - 1 =
        ((Real.exp (σ * torusDist u b - σ * torusDist u a) - 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
      refine (Real.abs_exp_sub_one_le (hx.trans hσK)).trans ?_
      linarith
    calc ‖((φ b / φ a : ℝ) : ℂ) - 1‖ * ‖H a b + Δ a b‖ ≤ 2 * (σ * K) * (‖H a b‖ + ‖Δ a b‖) :=
          mul_le_mul h1 (norm_add_le _ _) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hsum : ∀ (f : Site l → ℝ) (a : Site l),
      ∑ b, (if a = b then 0 else f b) = ∑ b ∈ Finset.univ.erase a, f b := fun f a => by
    rw [← Finset.sum_erase Finset.univ (a := a) (f := fun b => if a = b then (0 : ℝ) else f b)
      (by simp)]
    exact Finset.sum_congr rfl fun b hb => by
      simp only [(Finset.ne_of_mem_erase hb).symm, ↓reduceIte]
  refine transferSquares_schur M _ (by positivity) (fun a => ?_) (fun b => ?_)
  · calc ∑ b, ‖M a b‖ ≤ ∑ b, (if a = b then 0 else 2 * σ * K * (‖H a b‖ + ‖Δ a b‖)) :=
          Finset.sum_le_sum fun b _ => hent a b
      _ = 2 * σ * K * ((∑ b ∈ Finset.univ.erase a, ‖H a b‖) + ∑ b ∈ Finset.univ.erase a,
          ‖Δ a b‖) := by rw [hsum, ← Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2 * σ * K * (K + K) := mul_le_mul_of_nonneg_left (add_le_add (hHr.2 a) (hΔh.2 a))
          (by positivity)
      _ = 4 * σ * K ^ 2 := by ring
  · calc ∑ a, ‖M a b‖ ≤ ∑ a, (if b = a then 0 else 2 * σ * K * (‖H b a‖ + ‖Δ b a‖)) :=
          Finset.sum_le_sum fun a _ => by
            have := hent a b
            rw [transferSquares_symm hH a b, transferSquares_symm hΔ a b] at this
            split_ifs at this ⊢ with h1 h2 h2
            · exact this
            · exact absurd h1.symm h2
            · exact absurd h2.symm h1
            · exact this
      _ = 2 * σ * K * ((∑ a ∈ Finset.univ.erase b, ‖H b a‖) + ∑ a ∈ Finset.univ.erase b,
          ‖Δ b a‖) := by rw [hsum, ← Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2 * σ * K * (K + K) := mul_le_mul_of_nonneg_left (add_le_add (hHr.2 b) (hΔh.2 b))
          (by positivity)
      _ = 4 * σ * K ^ 2 := by ring

omit [NeZero l] in
/-- A sum of real symmetric matrices is real symmetric. -/
theorem transferSquares_rs_add {A B : Matrix (Site l) (Site l) ℂ} (hA : RealSym A)
    (hB : RealSym B) :
    RealSym (A + B) :=
  ⟨hA.1.add hB.1, fun x z => by rw [Matrix.add_apply, Complex.add_im, hA.2, hB.2, add_zero]⟩

/-- The absolute row sum of a matrix of range `K` with diagonal entries at most `K`. -/
theorem transferSquares_row (M : Matrix (Site l) (Site l) ℂ) {K : ℝ} (hM : HopRange M K)
    (hd : ∀ a, ‖M a a‖ ≤ K) (s : Site l) : ∑ t, ‖M s t‖ ≤ 2 * K := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  linarith [hd s, hM.2 s]

end Resolvent

section Geometry

open Anderson2D.Host

/-- The value of a difference in `Fin k`. -/
theorem transferSquares_sub_val {k : ℕ} (i j : Fin k) :
    (i - j).val = if j.val ≤ i.val then i.val - j.val else k - j.val + i.val := by
  have hi := i.isLt
  have hj := j.isLt
  rw [Fin.val_sub]
  split_ifs with h
  · rw [show k - j.val + i.val = i.val - j.val + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-- `finDist` in terms of the values. -/
theorem transferSquares_finDist_eq {k : ℕ} (i j : Fin k) :
    finDist i j = min (if j.val ≤ i.val then i.val - j.val else k - j.val + i.val)
      (if i.val ≤ j.val then j.val - i.val else k - i.val + j.val) := by
  rw [finDist, transferSquares_sub_val, transferSquares_sub_val]

/-- `finDist` is symmetric. -/
theorem transferSquares_finDist_comm {k : ℕ} (i j : Fin k) : finDist i j = finDist j i :=
  min_comm _ _

/-- `finDist i i = 0`. -/
theorem transferSquares_finDist_self {k : ℕ} (i : Fin k) : finDist i i = 0 := by
  rw [transferSquares_finDist_eq]
  simp

/-- The triangle inequality for `finDist`. -/
theorem transferSquares_finDist_triangle {k : ℕ} (i j m : Fin k) :
    finDist i m ≤ finDist i j + finDist j m := by
  have := i.isLt
  have := j.isLt
  have := m.isLt
  rw [transferSquares_finDist_eq, transferSquares_finDist_eq i j, transferSquares_finDist_eq j m]
  split_ifs <;> omega


/-- A label equal to `i` or to its cyclic successor is within cyclic distance `1` of `i`. -/
theorem transferSquares_ord_step {k : ℕ} (i j : Fin k)
    (h : j.val = i.val ∨ j.val = (i.val + 1) % k) : finDist i j ≤ 1 := by
  have := i.isLt
  have := j.isLt
  rw [transferSquares_finDist_eq]
  rcases h with h | h
  · split_ifs <;> omega
  · rcases Nat.lt_or_ge (i.val + 1) k with hk | hk
    · rw [Nat.mod_eq_of_lt hk] at h
      split_ifs <;> omega
    · rw [show i.val + 1 = k by omega, Nat.mod_self] at h
      split_ifs <;> omega

/-- On a cyclically ordered coordinate whose arcs are comparable to `ℓ`, labels at cyclic
distance `g` belong to points at cyclic distance at least `gκ₋ℓ − κ₊ℓ`. -/
theorem transferSquares_axis_far {k : ℕ} (cz : ZMod l → Fin k)
    (hord : ∀ t : ZMod l, (cz (t + 1)).val = (cz t).val ∨
      (cz (t + 1)).val = ((cz t).val + 1) % k)
    {κm κp ℓ : ℝ} (hκ : 0 < κm) (hℓ : 0 < ℓ) (hA : ArcComparable cz κm κp ℓ) (x y : ZMod l) :
    (finDist (cz x) (cz y) : ℝ) * (κm * ℓ) ≤ cyclicDist x y + κp * ℓ := by
  choose a len hlen0 hlenl hmem hlow hup using hA
  have hκℓ : 0 < κm * ℓ := mul_pos hκ hℓ
  have hκp : 0 < κp * ℓ := by
    have h1 := hup (cz x)
    have h2 : (0 : ℝ) < len (cz x) := by exact_mod_cast hlen0 (cz x)
    linarith
  by_cases hwhole : ∃ i, len i = l
  · obtain ⟨i, hi⟩ := hwhole
    have hall : ∀ t, cz t = i := fun t => (hmem i t).2 (by rw [hi]; exact ZMod.val_lt _)
    rw [hall x, hall y, transferSquares_finDist_self, Nat.cast_zero, zero_mul]
    have : (0 : ℝ) ≤ cyclicDist x y := Nat.cast_nonneg _
    linarith
  push Not at hwhole
  have hlt : ∀ i, len i < l := fun i => lt_of_le_of_ne (hlenl i) (hwhole i)
  have hp : ∀ i, κm * ℓ ≤ len i := fun i => by
    rcases hlow i with h | h
    · linarith
    · exact absurd h (hwhole i)
  have hlenℓ : ∀ i, (len i : ℝ) ≤ κp * ℓ := fun i => hup i
  obtain ⟨o, ho⟩ : ∃ o : ZMod l → ℕ, o = fun t => (t - a (cz t)).val := ⟨_, rfl⟩
  have hol : ∀ t, o t < len (cz t) := fun t => by rw [ho]; exact (hmem (cz t) t).1 rfl
  have hcast : ∀ t, t - a (cz t) = ((o t : ℕ) : ZMod l) := fun t => by
    rw [ho, ZMod.natCast_zmod_val]
  -- one step without a change of label
  have hsame : ∀ t, cz (t + 1) = cz t → o (t + 1) = o t + 1 := fun t hc => by
    have h1 : t + 1 - a (cz (t + 1)) = ((o t + 1 : ℕ) : ZMod l) := by
      rw [hc]; push_cast; rw [← hcast]; ring
    have h2 : o (t + 1) = (t + 1 - a (cz (t + 1))).val := by rw [ho]
    rw [h2, h1, ZMod.val_cast_of_lt (by have := hol t; have := hlt (cz t); omega)]
  -- one step with a change of label
  have hchg0 : ∀ t, cz (t + 1) ≠ cz t → o (t + 1) = 0 := fun t hc => by
    by_contra hne
    have hpos : 1 ≤ o (t + 1) := Nat.one_le_iff_ne_zero.2 hne
    have h1 : t - a (cz (t + 1)) = ((o (t + 1) - 1 : ℕ) : ZMod l) := by
      rw [Nat.cast_sub hpos, ← hcast]; push_cast; ring
    have h2 : (t - a (cz (t + 1))).val < len (cz (t + 1)) := by
      rw [h1, ZMod.val_cast_of_lt (by have := hol (t + 1); have := hlt (cz (t + 1)); omega)]
      have := hol (t + 1)
      omega
    exact hc ((hmem (cz (t + 1)) t).2 h2).symm
  have hchg1 : ∀ t, cz (t + 1) ≠ cz t → len (cz t) ≤ o t + 1 := fun t hc => by
    by_contra hne
    push Not at hne
    have h1 : t + 1 - a (cz t) = ((o t + 1 : ℕ) : ZMod l) := by
      push_cast; rw [← hcast]; ring
    have h2 : (t + 1 - a (cz t)).val < len (cz t) := by
      rw [h1, ZMod.val_cast_of_lt (by have := hlt (cz t); omega)]
      exact hne
    exact hc ((hmem (cz t) (t + 1)).2 h2)
  -- the walk
  have key : ∀ (n : ℕ) (t : ZMod l), ∃ h : ℕ, finDist (cz t) (cz (t + (n : ZMod l))) ≤ h ∧
      (h : ℝ) * (κm * ℓ) ≤ n + o t := by
    intro n
    induction n with
    | zero =>
      intro t
      refine ⟨0, by rw [Nat.cast_zero, add_zero, transferSquares_finDist_self], ?_⟩
      simp
    | succ n ih =>
      intro t
      obtain ⟨h, h1, h2⟩ := ih (t + 1)
      have e : t + 1 + (n : ZMod l) = t + ((n + 1 : ℕ) : ZMod l) := by push_cast; ring
      rw [e] at h1
      by_cases hc : cz (t + 1) = cz t
      · refine ⟨h, by rw [hc] at h1; exact h1, ?_⟩
        rw [hsame t hc] at h2
        push_cast at h2 ⊢
        linarith
      · refine ⟨h + 1, (transferSquares_finDist_triangle _ (cz (t + 1)) _).trans ?_, ?_⟩
        · have := transferSquares_ord_step (cz t) (cz (t + 1)) (hord t)
          omega
        · rw [hchg0 t hc] at h2
          have h3 : (len (cz t) : ℝ) ≤ o t + 1 := by exact_mod_cast hchg1 t hc
          have h4 := hp (cz t)
          push_cast at h2 ⊢
          linarith
  have hfin : ∀ t s, ((finDist (cz t) (cz (t + ((s - t).val : ZMod l))) : ℕ) : ℝ) * (κm * ℓ) ≤
      (s - t).val + κp * ℓ := fun t s => by
    obtain ⟨h, h1, h2⟩ := key (s - t).val t
    have h3 : (o t : ℝ) ≤ κp * ℓ := by
      have : (o t : ℝ) < len (cz t) := by exact_mod_cast hol t
      linarith [hlenℓ (cz t)]
    have h4 : ((finDist (cz t) (cz (t + ((s - t).val : ZMod l))) : ℕ) : ℝ) ≤ h := by
      exact_mod_cast h1
    nlinarith
  rcases le_total (y - x).val (x - y).val with h | h
  · have hc : cyclicDist x y = (y - x).val := by rw [cyclicDist, min_eq_right h]
    have := hfin x y
    rw [ZMod.natCast_zmod_val, add_sub_cancel] at this
    rw [hc]
    exact this
  · have hc : cyclicDist x y = (x - y).val := by rw [cyclicDist, min_eq_left h]
    have := hfin y x
    rw [ZMod.natCast_zmod_val, add_sub_cancel, transferSquares_finDist_comm] at this
    rw [hc]
    exact this

/-- On a cyclically ordered grid comparable to `ℓ`, cells at grid distance `g` hold only sites at
distance at least `gκ₋ℓ − κ₊ℓ`. -/
theorem transferSquares_cell_far (G : CellGrid l)
    (hox : ∀ t : ZMod l, (G.cx (t + 1)).val = (G.cx t).val ∨
      (G.cx (t + 1)).val = ((G.cx t).val + 1) % G.k₁)
    (hoy : ∀ t : ZMod l, (G.cy (t + 1)).val = (G.cy t).val ∨
      (G.cy (t + 1)).val = ((G.cy t).val + 1) % G.k₂)
    {κm κp ℓ : ℝ} (hκ : 0 < κm) (hℓ : 0 < ℓ) (hG : G.Comparable κm κp ℓ) (a b : Site l) :
    (cellDist G (G.cell a) (G.cell b) : ℝ) * (κm * ℓ) ≤ torusDist a b + κp * ℓ := by
  have h1 := transferSquares_axis_far G.cx hox hκ hℓ hG.1 a.1 b.1
  have h2 := transferSquares_axis_far G.cy hoy hκ hℓ hG.2 a.2 b.2
  have e1 : ((cyclicDist a.1 b.1 : ℕ) : ℝ) ≤ torusDist a b := by
    exact_mod_cast le_max_left _ _
  have e2 : ((cyclicDist a.2 b.2 : ℕ) : ℝ) ≤ torusDist a b := by
    exact_mod_cast le_max_right _ _
  simp only [cellDist, CellGrid.cell]
  rcases le_total (finDist (G.cx a.1) (G.cx b.1)) (finDist (G.cy a.2) (G.cy b.2)) with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

/-- Two points of one arc of length at most `κ₊ℓ` are at cyclic distance at most `κ₊ℓ`. -/
theorem transferSquares_arc_diam {k : ℕ} {cz : ZMod l → Fin k} {κm κp ℓ : ℝ}
    (hA : ArcComparable cz κm κp ℓ) (s t : ZMod l) (h : cz s = cz t) :
    (cyclicDist s t : ℝ) ≤ κp * ℓ := by
  obtain ⟨a, len, -, hlenl, hmem, -, hup⟩ := hA (cz s)
  have hs := (hmem s).1 rfl
  have ht := (hmem t).1 h.symm
  have cs : s - a = (((s - a).val : ℕ) : ZMod l) := (ZMod.natCast_zmod_val _).symm
  have ct : t - a = (((t - a).val : ℕ) : ZMod l) := (ZMod.natCast_zmod_val _).symm
  have hlt : cyclicDist s t < len := by
    rcases le_total (t - a).val (s - a).val with hij | hij
    · have e : s - t = (((s - a).val - (t - a).val : ℕ) : ZMod l) := by
        rw [Nat.cast_sub hij, ← cs, ← ct]
        ring
      have hv : (s - t).val = (s - a).val - (t - a).val := by
        rw [e, ZMod.val_cast_of_lt (by omega)]
      exact (min_le_left _ _).trans_lt (by rw [hv]; omega)
    · have e : t - s = (((t - a).val - (s - a).val : ℕ) : ZMod l) := by
        rw [Nat.cast_sub hij, ← cs, ← ct]
        ring
      have hv : (t - s).val = (t - a).val - (s - a).val := by
        rw [e, ZMod.val_cast_of_lt (by omega)]
      exact (min_le_right _ _).trans_lt (by rw [hv]; omega)
  have : (cyclicDist s t : ℝ) ≤ len := by exact_mod_cast hlt.le
  linarith

/-- Two sites of one cell are at distance at most `κ₊ℓ`. -/
theorem transferSquares_diam (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    (a b : Site l) (h : G.cell a = G.cell b) : (torusDist a b : ℝ) ≤ κp * ℓ := by
  simp only [CellGrid.cell, Prod.mk.injEq] at h
  have h1 := transferSquares_arc_diam hG.1 a.1 b.1 h.1
  have h2 := transferSquares_arc_diam hG.2 a.2 b.2 h.2
  simp only [torusDist]
  rcases le_total (cyclicDist a.1 b.1) (cyclicDist a.2 b.2) with h | h
  · rw [max_eq_right h]
    exact h2
  · rw [max_eq_left h]
    exact h1

/-- `gκ₋ ≤ ρ + κ₊` gives `1 + ρ ≥ c₀(1 + g)` with `c₀ = κ₋/(2(κ₋ + κ₊ + 1))`. -/
theorem transferSquares_rho_lower {κm κp : ℝ} (hκ : 0 < κm) (hκp : 0 ≤ κp) (g ρ : ℝ) (hρ : 0 ≤ ρ)
    (h : g * κm ≤ ρ + κp) : κm / (2 * (κm + κp + 1)) * (1 + g) ≤ 1 + ρ := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

end Geometry

end Anderson2D.Return
