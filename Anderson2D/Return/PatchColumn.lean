module

public import Anderson2D.Return.Scatter

/-!
# The column bound of a patch, §10.2.2

The weighted `L⁴` bound (10.15) on the columns `R G^b e_x` of the patch of the cell of `x`
under the transfer hypotheses, with the product form of the derivatives of `S_b`.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Return

variable {l : ℕ} [NeZero l]

section Vectors

private theorem pcol_l2_nonneg (v : Site l → ℂ) : 0 ≤ l2sq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem pcol_nrm_eq (u : Site l → ℂ) :
    Real.sqrt (l2sq u) = ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Site l))‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

/-- The triangle inequality for `‖·‖₂`. -/
private theorem pcol_nrm_add (u v : Site l → ℂ) :
    Real.sqrt (l2sq (u + v)) ≤ Real.sqrt (l2sq u) + Real.sqrt (l2sq v) := by
  rw [pcol_nrm_eq, pcol_nrm_eq, pcol_nrm_eq, WithLp.toLp_add]
  exact norm_add_le _ _

private theorem pcol_nrm_sum {ι : Type*} (s : Finset ι) (f : ι → Site l → ℂ) :
    Real.sqrt (l2sq (∑ i ∈ s, f i)) ≤ ∑ i ∈ s, Real.sqrt (l2sq (f i)) := by
  rw [pcol_nrm_eq, WithLp.toLp_sum]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun i _ => (pcol_nrm_eq _).symm

private theorem pcol_nrm_smul (c : ℂ) (v : Site l → ℂ) :
    Real.sqrt (l2sq (c • v)) = ‖c‖ * Real.sqrt (l2sq v) := by
  rw [pcol_nrm_eq, pcol_nrm_eq, WithLp.toLp_smul, norm_smul]

private theorem pcol_nrm_neg (v : Site l → ℂ) :
    Real.sqrt (l2sq (-v)) = Real.sqrt (l2sq v) := by
  rw [pcol_nrm_eq, pcol_nrm_eq, WithLp.toLp_neg, norm_neg]

private theorem pcol_op_nrm {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (h : OpNormLe M t)
    (ht : 0 ≤ t) (v : Site l → ℂ) : Real.sqrt (l2sq (M *ᵥ v)) ≤ t * Real.sqrt (l2sq v) := by
  rw [← Real.sqrt_sq ht, ← Real.sqrt_mul (sq_nonneg t)]
  exact Real.sqrt_le_sqrt (h v)

/-- Cauchy–Schwarz: `|u*w| ≤ ‖u‖‖w‖`. -/
private theorem pcol_cs (u w : Site l → ℂ) :
    ‖star u ⬝ᵥ w‖ ≤ Real.sqrt (l2sq u) * Real.sqrt (l2sq w) := by
  calc ‖star u ⬝ᵥ w‖ = ‖∑ a, star (u a) * w a‖ := rfl
    _ ≤ ∑ a, ‖star (u a) * w a‖ := norm_sum_le _ _
    _ = ∑ a, ‖u a‖ * ‖w a‖ := by simp only [norm_mul, norm_star]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

private theorem pcol_dot_self (v : Site l → ℂ) : star v ⬝ᵥ v = ((l2sq v : ℝ) : ℂ) := by
  simp only [dotProduct, l2sq, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

/-- `‖M*‖ ≤ ‖M‖`. -/
private theorem pcol_op_adj {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (h : OpNormLe M t)
    (ht : 0 ≤ t) (v : Site l → ℂ) :
    Real.sqrt (l2sq (Mᴴ *ᵥ v)) ≤ t * Real.sqrt (l2sq v) := by
  set u := Mᴴ *ᵥ v
  have e : ((l2sq u : ℝ) : ℂ) = star v ⬝ᵥ (M *ᵥ u) := by
    rw [← pcol_dot_self, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]
  have h1 : l2sq u ≤ Real.sqrt (l2sq v) * (t * Real.sqrt (l2sq u)) := by
    have := pcol_cs v (M *ᵥ u)
    rw [← e, Complex.norm_real, Real.norm_of_nonneg (pcol_l2_nonneg _)] at this
    exact this.trans (mul_le_mul_of_nonneg_left (pcol_op_nrm h ht u) (Real.sqrt_nonneg _))
  have hs : Real.sqrt (l2sq u) * Real.sqrt (l2sq u) = l2sq u :=
    Real.mul_self_sqrt (pcol_l2_nonneg _)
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
private theorem pcol_nrm_le (y v : Site l → ℂ) (M : Matrix (Site l) (Site l) ℂ)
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
private theorem pcol_w4_def (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (v : Site l → ℂ) :
    wNorm 4 c v = (∑ a, (c a ^ (-(1 / 4 : ℝ)) * ‖v a‖) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
  unfold wNorm
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _), ← Real.rpow_mul (hc a).le]
  norm_num

private theorem pcol_w4_nonneg (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (v : Site l → ℂ) :
    0 ≤ wNorm 4 c v :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
    (Real.rpow_nonneg (norm_nonneg _) _)) _

private theorem pcol_w4_mono (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (u v : Site l → ℂ)
    (h : ∀ a, ‖u a‖ ≤ ‖v a‖) : wNorm 4 c u ≤ wNorm 4 c v := by
  unfold wNorm
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => mul_nonneg
    (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _))
    (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (h a) (by norm_num)) (Real.rpow_nonneg (hc a).le _))
    (by norm_num)

private theorem pcol_w4_congr (c : Site l → ℝ) (u v : Site l → ℂ)
    (h : ∀ a, ‖u a‖ = ‖v a‖) : wNorm 4 c u = wNorm 4 c v := by
  unfold wNorm
  simp_rw [h]

/-- Minkowski's inequality for `‖·‖_{4,c}`. -/
private theorem pcol_w4_add (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (u v : Site l → ℂ) :
    wNorm 4 c (u + v) ≤ wNorm 4 c u + wNorm 4 c v := by
  rw [pcol_w4_def c hc, pcol_w4_def c hc, pcol_w4_def c hc]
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

private theorem pcol_w4_zero (c : Site l → ℝ) : wNorm 4 c 0 = 0 := by
  unfold wNorm
  simp

private theorem pcol_w4_sum (c : Site l → ℝ) (hc : ∀ a, 0 < c a) {ι : Type*} (s : Finset ι)
    (f : ι → Site l → ℂ) : wNorm 4 c (∑ i ∈ s, f i) ≤ ∑ i ∈ s, wNorm 4 c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pcol_w4_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (pcol_w4_add c hc _ _).trans (add_le_add le_rfl ih)

private theorem pcol_w4_smul (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (t : ℂ) (v : Site l → ℂ) :
    wNorm 4 c (t • v) = ‖t‖ * wNorm 4 c v := by
  rw [pcol_w4_def c hc, pcol_w4_def c hc]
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
private theorem pcol_w4_entry (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (v : Site l → ℂ)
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

end Weighted

section Derivations

/-- The entries of `∂^j A`: `(w_a − w_b)^j A_ab`. -/
private theorem pcol_der_apply (w : Site l → ℝ) (j : ℕ) (A : Matrix (Site l) (Site l) ℂ)
    (a b : Site l) : derIter w j A a b = ((w a - w b : ℝ) : ℂ) ^ j * A a b := by
  induction j with
  | zero => simp [derIter]
  | succ j ih =>
    rw [derIter, Function.iterate_succ_apply']
    change der w (derIter w j A) a b = _
    simp only [der, diagR, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, ih]
    push_cast
    ring

private theorem pcol_der_zero (w : Site l → ℝ) (A : Matrix (Site l) (Site l) ℂ) :
    derIter w 0 A = A := rfl

private theorem pcol_der_add (w : Site l → ℝ) (j : ℕ) (A B : Matrix (Site l) (Site l) ℂ) :
    derIter w j (A + B) = derIter w j A + derIter w j B := by
  ext a b
  simp only [pcol_der_apply, Matrix.add_apply]
  ring

private theorem pcol_der_one (w : Site l → ℝ) (j : ℕ) (hj : 1 ≤ j) :
    derIter w j (1 : Matrix (Site l) (Site l) ℂ) = 0 := by
  ext a b
  rw [pcol_der_apply, Matrix.zero_apply, Matrix.one_apply]
  split_ifs with h
  · subst h
    simp [zero_pow (by omega : j ≠ 0)]
  · simp

/-- The Leibniz rule `∂^q(AB) = ∑_p C(q,p) ∂^pA ∂^{q−p}B`. -/
private theorem pcol_der_mul (w : Site l → ℝ) (q : ℕ) (A B : Matrix (Site l) (Site l) ℂ) :
    derIter w q (A * B) = ∑ p ∈ Finset.range (q + 1),
      ((q.choose p : ℕ) : ℂ) • (derIter w p A * derIter w (q - p) B) := by
  ext a c
  simp only [pcol_der_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : ((w a - w c : ℝ) : ℂ) = ((w a - w b : ℝ) : ℂ) + ((w b - w c : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

end Derivations

section Chord

/-- `|sin(π n/l)|` for an integer `n` depends only on `n mod l`. -/
private theorem pcol_abs_sin_shift (x : ℝ) (k : ℤ) :
    |Real.sin (x + k * Real.pi)| = |Real.sin x| := by
  rw [Real.sin_add_int_mul_pi, abs_mul]
  simp

/-- `|sin(π(a − b)/l)| = sin(π d/l)` with `d` the cyclic distance of `a, b`, and Jordan's
inequality `2d/l ≤ sin(π d/l) ≤ π d/l`. -/
private theorem pcol_sin_cyc (a b : ZMod l) :
    |Real.sin (Real.pi * ((a.val : ℝ) - b.val) / l)| =
        Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) ∧
      2 * (cyclicDist a b : ℝ) / l ≤ Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) ∧
      Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) ≤ Real.pi * (cyclicDist a b : ℝ) / l := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hl' : (l : ℝ) ≠ 0 := hl.ne'
  set v := (a - b).val with hv
  set v' := (b - a).val with hv'
  -- the integer representative
  have hint : ((v : ℕ) : ℤ) = ((a.val : ℤ) - b.val) % l := by
    have e : (a - b : ZMod l) = (((a.val : ℤ) - b.val : ℤ) : ZMod l) := by
      push_cast
      simp
    rw [hv, e, ZMod.val_intCast]
  set k : ℤ := ((a.val : ℤ) - b.val) / l
  have hk : ((a.val : ℝ) - b.val) = v + l * k := by
    have h := Int.emod_add_mul_ediv ((a.val : ℤ) - b.val) l
    rw [← hint] at h
    have h' : (((a.val : ℤ) - b.val : ℤ) : ℝ) = (((v : ℤ) + l * k : ℤ) : ℝ) := by rw [h]
    push_cast at h'
    linarith
  have h1 : |Real.sin (Real.pi * ((a.val : ℝ) - b.val) / l)| =
      |Real.sin (Real.pi * (v : ℝ) / l)| := by
    rw [hk, show Real.pi * ((v : ℝ) + l * k) / l = Real.pi * v / l + k * Real.pi by
      field_simp, pcol_abs_sin_shift]
  -- the two representatives
  have hvl : v < l := ZMod.val_lt _
  have hsum : v' = if a - b = 0 then 0 else l - v := by
    rw [hv', show b - a = -(a - b) by ring, ZMod.neg_val]
  have h2 : |Real.sin (Real.pi * (v' : ℝ) / l)| = |Real.sin (Real.pi * (v : ℝ) / l)| := by
    rw [hsum]
    split_ifs with h0
    · have : v = 0 := by rw [hv, h0, ZMod.val_zero]
      simp [this]
    · rw [Nat.cast_sub hvl.le, show Real.pi * ((l : ℝ) - v) / l = Real.pi - Real.pi * v / l by
        field_simp, Real.sin_pi_sub]
  have h2l : 2 * min v v' ≤ l := by
    rw [hsum]
    split_ifs <;> omega
  have hcyc : cyclicDist a b = min v v' := rfl
  have hc2 : 2 * (cyclicDist a b : ℝ) ≤ l := by
    rw [hcyc]
    exact_mod_cast h2l
  have hc0 : (0 : ℝ) ≤ cyclicDist a b := Nat.cast_nonneg _
  have harg0 : 0 ≤ Real.pi * (cyclicDist a b : ℝ) / l := by positivity
  have harg1 : Real.pi * (cyclicDist a b : ℝ) / l ≤ Real.pi / 2 := by
    rw [div_le_iff₀ hl]
    nlinarith [Real.pi_pos]
  have hsin0 : 0 ≤ Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) :=
    Real.sin_nonneg_of_nonneg_of_le_pi harg0 (by linarith [Real.pi_pos])
  refine ⟨?_, ?_, Real.sin_le harg0⟩
  · rw [h1, ← abs_of_nonneg hsin0, hcyc]
    rcases le_total v v' with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, h2]
  · have := Real.mul_le_sin harg0 harg1
    have e : 2 / Real.pi * (Real.pi * (cyclicDist a b : ℝ) / l) = 2 * (cyclicDist a b : ℝ) / l := by
      field_simp
    linarith

/-- For one circle coordinate `θ_t = 2π t/l`: each of `|cos θ_a − cos θ_b|`, `|sin θ_a − sin θ_b|`
is at most `2 sin(π d/l)`, and their sum is at least `2 sin(π d/l)`. -/
private theorem pcol_circle (a b : ZMod l) :
    |Real.cos (2 * Real.pi * (a.val : ℝ) / l) - Real.cos (2 * Real.pi * (b.val : ℝ) / l)| ≤
        2 * Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) ∧
      |Real.sin (2 * Real.pi * (a.val : ℝ) / l) - Real.sin (2 * Real.pi * (b.val : ℝ) / l)| ≤
        2 * Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) ∧
      2 * Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) ≤
        |Real.cos (2 * Real.pi * (a.val : ℝ) / l) - Real.cos (2 * Real.pi * (b.val : ℝ) / l)| +
        |Real.sin (2 * Real.pi * (a.val : ℝ) / l) - Real.sin (2 * Real.pi * (b.val : ℝ) / l)| := by
  obtain ⟨hs, -, -⟩ := pcol_sin_cyc a b
  set ψ := Real.pi * ((a.val : ℝ) - b.val) / l
  set μ := (2 * Real.pi * (a.val : ℝ) / l + 2 * Real.pi * (b.val : ℝ) / l) / 2
  have hψ : (2 * Real.pi * (a.val : ℝ) / l - 2 * Real.pi * (b.val : ℝ) / l) / 2 = ψ := by
    simp only [ψ]
    ring
  rw [Real.cos_sub_cos, Real.sin_sub_sin, hψ]
  rw [← hs]
  have hsμ := Real.abs_sin_le_one μ
  have hcμ := Real.abs_cos_le_one μ
  have hψ0 := abs_nonneg (Real.sin ψ)
  have e1 : |-2 * Real.sin μ * Real.sin ψ| = 2 * |Real.sin μ| * |Real.sin ψ| := by
    rw [abs_mul, abs_mul]
    norm_num
  have e2 : |2 * Real.sin ψ * Real.cos μ| = 2 * |Real.sin ψ| * |Real.cos μ| := by
    rw [abs_mul, abs_mul]
    norm_num
  rw [e1, e2]
  have hpy : 1 ≤ |Real.sin μ| + |Real.cos μ| := by
    have h := Real.sin_sq_add_cos_sq μ
    have h1 : Real.sin μ ^ 2 ≤ |Real.sin μ| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (Real.sin μ)]
    have h2 : Real.cos μ ^ 2 ≤ |Real.cos μ| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (Real.cos μ)]
    linarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- The chord coordinates are `ℓ⁻¹`-Lipschitz in the max distance:
`|w_i(a) − w_i(b)| ≤ dist(a, b)/ℓ`. -/
private theorem pcol_chord_lip (ℓ : ℝ) (hℓ : 0 < ℓ) (i : Fin 4) (a b : Site l) :
    |chord ℓ i a - chord ℓ i b| ≤ (torusDist a b : ℝ) / ℓ := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hκ : 0 < (l : ℝ) / (2 * Real.pi * ℓ) := by positivity
  obtain ⟨c1, s1, -⟩ := pcol_circle a.1 b.1
  obtain ⟨c2, s2, -⟩ := pcol_circle a.2 b.2
  obtain ⟨-, -, u1⟩ := pcol_sin_cyc a.1 b.1
  obtain ⟨-, -, u2⟩ := pcol_sin_cyc a.2 b.2
  have hd1 : (cyclicDist a.1 b.1 : ℝ) ≤ torusDist a b := by
    exact_mod_cast le_max_left _ _
  have hd2 : (cyclicDist a.2 b.2 : ℝ) ≤ torusDist a b := by
    exact_mod_cast le_max_right _ _
  have key : ∀ (X : ℝ) (c : ℕ), X ≤ 2 * Real.sin (Real.pi * (c : ℝ) / l) →
      Real.sin (Real.pi * (c : ℝ) / l) ≤ Real.pi * (c : ℝ) / l →
      (c : ℝ) ≤ torusDist a b → (l : ℝ) / (2 * Real.pi * ℓ) * X ≤ (torusDist a b : ℝ) / ℓ := by
    intro X c hX hs hc
    calc (l : ℝ) / (2 * Real.pi * ℓ) * X ≤ (l : ℝ) / (2 * Real.pi * ℓ) *
          (2 * (Real.pi * (c : ℝ) / l)) := mul_le_mul_of_nonneg_left (by linarith) hκ.le
      _ = (c : ℝ) / ℓ := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hc hℓ.le
  unfold chord
  rw [← mul_sub, abs_mul, abs_of_pos hκ]
  fin_cases i
  · exact key _ _ c1 u1 hd1
  · exact key _ _ s1 u1 hd1
  · exact key _ _ c2 u2 hd2
  · exact key _ _ s2 u2 hd2

/-- The chord comparison: `dist(a, x)/ℓ ≤ (π/2) ∑_i |w_i(a) − w_i(x)|`. -/
private theorem pcol_chord_lower (ℓ : ℝ) (hℓ : 0 < ℓ) (a b : Site l) :
    (torusDist a b : ℝ) / ℓ ≤ Real.pi / 2 * ∑ i : Fin 4, |chord ℓ i a - chord ℓ i b| := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hκ : 0 < (l : ℝ) / (2 * Real.pi * ℓ) := by positivity
  obtain ⟨-, -, l1⟩ := pcol_circle a.1 b.1
  obtain ⟨-, -, l2⟩ := pcol_circle a.2 b.2
  obtain ⟨-, j1, -⟩ := pcol_sin_cyc a.1 b.1
  obtain ⟨-, j2, -⟩ := pcol_sin_cyc a.2 b.2
  have hmax : (torusDist a b : ℝ) ≤ cyclicDist a.1 b.1 + cyclicDist a.2 b.2 := by
    have : torusDist a b ≤ cyclicDist a.1 b.1 + cyclicDist a.2 b.2 := by
      unfold torusDist
      omega
    exact_mod_cast this
  have hsum : ∑ i : Fin 4, |chord ℓ i a - chord ℓ i b| =
      (l : ℝ) / (2 * Real.pi * ℓ) *
        ((|Real.cos (2 * Real.pi * (a.1.val : ℝ) / l) -
              Real.cos (2 * Real.pi * (b.1.val : ℝ) / l)| +
            |Real.sin (2 * Real.pi * (a.1.val : ℝ) / l) -
              Real.sin (2 * Real.pi * (b.1.val : ℝ) / l)|) +
          (|Real.cos (2 * Real.pi * (a.2.val : ℝ) / l) -
              Real.cos (2 * Real.pi * (b.2.val : ℝ) / l)| +
            |Real.sin (2 * Real.pi * (a.2.val : ℝ) / l) -
              Real.sin (2 * Real.pi * (b.2.val : ℝ) / l)|)) := by
    simp only [Fin.sum_univ_four, chord, ← mul_sub, abs_mul, abs_of_pos hκ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hsum]
  have hc1 : 0 ≤ (cyclicDist a.1 b.1 : ℝ) := Nat.cast_nonneg _
  have hc2 : 0 ≤ (cyclicDist a.2 b.2 : ℝ) := Nat.cast_nonneg _
  have e : Real.pi / 2 * ((l : ℝ) / (2 * Real.pi * ℓ) *
      (2 * (2 * (cyclicDist a.1 b.1 : ℝ) / l) + 2 * (2 * (cyclicDist a.2 b.2 : ℝ) / l))) =
      ((cyclicDist a.1 b.1 : ℝ) + cyclicDist a.2 b.2) / ℓ := by
    field_simp
  calc (torusDist a b : ℝ) / ℓ ≤ ((cyclicDist a.1 b.1 : ℝ) + cyclicDist a.2 b.2) / ℓ :=
        div_le_div_of_nonneg_right hmax hℓ.le
    _ = _ := e.symm
    _ ≤ _ := by
        gcongr <;> linarith

private theorem pcol_pow_add (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (j : ℕ) :
    (x + y) ^ j ≤ 2 ^ j * (x ^ j + y ^ j) := by
  rcases le_total x y with h | h
  · calc (x + y) ^ j ≤ (2 * y) ^ j := pow_le_pow_left₀ (by positivity) (by linarith) j
      _ = 2 ^ j * y ^ j := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hx j]) (by positivity)
  · calc (x + y) ^ j ≤ (2 * x) ^ j := pow_le_pow_left₀ (by positivity) (by linarith) j
      _ = 2 ^ j * x ^ j := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hy j]) (by positivity)

/-- `(1 + ρ)^j ≤ 16^j(1 + ∑_i u_i^j)` when `ρ ≤ 2 ∑_i u_i`. -/
private theorem pcol_weight (ρ : ℝ) (u : Fin 4 → ℝ) (hρ : 0 ≤ ρ) (hu : ∀ i, 0 ≤ u i)
    (h : ρ ≤ 2 * ∑ i, u i) (j : ℕ) :
    (1 + ρ) ^ j ≤ 16 ^ j * (1 + ∑ i, u i ^ j) := by
  rw [Fin.sum_univ_four] at h ⊢
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  have h3 := hu 3
  have hA := pcol_pow_add (1 + 2 * (u 0 + u 1)) (2 * (u 2 + u 3)) (by positivity) (by positivity) j
  have hB := pcol_pow_add 1 (2 * (u 0 + u 1)) (by norm_num) (by positivity) j
  have hC := pcol_pow_add (u 0) (u 1) h0 h1 j
  have hD := pcol_pow_add (u 2) (u 3) h2 h3 j
  have p2 : (0 : ℝ) ≤ 2 ^ j := by positivity
  have p0 := pow_nonneg h0 j
  have p1 := pow_nonneg h1 j
  have p2' := pow_nonneg h2 j
  have p3 := pow_nonneg h3 j
  have e16 : (16 : ℝ) ^ j = 2 ^ j * 2 ^ j * 2 ^ j * 2 ^ j := by
    rw [show (16 : ℝ) = 2 * 2 * 2 * 2 by norm_num, mul_pow, mul_pow, mul_pow]
  have hone : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have e01 : (2 * (u 0 + u 1)) ^ j ≤ 2 ^ j * (2 ^ j * (u 0 ^ j + u 1 ^ j)) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hC p2
  have e23 : (2 * (u 2 + u 3)) ^ j ≤ 2 ^ j * (2 ^ j * (u 2 ^ j + u 3 ^ j)) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hD p2
  have hlead : (1 + ρ) ^ j ≤ (1 + 2 * (u 0 + u 1) + 2 * (u 2 + u 3)) ^ j :=
    pow_le_pow_left₀ (by linarith) (by linarith) j
  rw [one_pow] at hB
  set P := (2 : ℝ) ^ j
  have hP4 : 0 ≤ P * P * P := by positivity
  calc (1 + ρ) ^ j ≤ P * ((1 + 2 * (u 0 + u 1)) ^ j + (2 * (u 2 + u 3)) ^ j) := hlead.trans hA
    _ ≤ P * (P * (1 + P * (P * (u 0 ^ j + u 1 ^ j))) + P * (P * (u 2 ^ j + u 3 ^ j))) := by
        gcongr
        exact hB.trans (mul_le_mul_of_nonneg_left (by linarith) p2)
    _ ≤ 16 ^ j * (1 + (u 0 ^ j + u 1 ^ j + u 2 ^ j + u 3 ^ j)) := by
        rw [e16]
        nlinarith [mul_nonneg hP4 p0, mul_nonneg hP4 p1, mul_nonneg hP4 p2', mul_nonneg hP4 p3,
          mul_nonneg (mul_nonneg p2 p2) p2', mul_nonneg (mul_nonneg p2 p2) p3]

end Chord

section Patch

variable (d : RespData l) (Δ : Matrix (Site l) (Site l) ℂ)

private theorem pcol_dot_conj (u v : Site l → ℂ) : star u ⬝ᵥ v = star (star v ⬝ᵥ u) := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- `S_b(I + GΔ) = Δ`. -/
private theorem pcol_sb_right (hinv : IsUnit (1 + d.G * Δ).det) :
    sB d Δ * (1 + d.G * Δ) = Δ := by
  rw [sB, mul_assoc, nonsing_inv_mul _ hinv, mul_one]

/-- `(I + ΔG)S_b = Δ`. -/
private theorem pcol_sb_left (hinv : IsUnit (1 + d.G * Δ).det) :
    (1 + Δ * d.G) * sB d Δ = Δ := by
  have e : (1 + Δ * d.G) * Δ = Δ * (1 + d.G * Δ) := by noncomm_ring
  rw [sB, ← mul_assoc, e, mul_assoc, mul_nonsing_inv _ hinv, mul_one]

/-- `(I + ΔG)(I − S_bG) = I`. -/
private theorem pcol_bm_left (hinv : IsUnit (1 + d.G * Δ).det) :
    (1 + Δ * d.G) * (1 - sB d Δ * d.G) = 1 := by
  have h := pcol_sb_left d Δ hinv
  have e : (1 + Δ * d.G) * (1 - sB d Δ * d.G) =
      1 + (Δ - (1 + Δ * d.G) * sB d Δ) * d.G := by noncomm_ring
  rw [e, h, sub_self, zero_mul, add_zero]

/-- `(I − S_bG)(I + ΔG) = I`. -/
private theorem pcol_bm_right (hinv : IsUnit (1 + d.G * Δ).det) :
    (1 - sB d Δ * d.G) * (1 + Δ * d.G) = 1 := by
  have h := pcol_sb_right d Δ hinv
  have e : (1 - sB d Δ * d.G) * (1 + Δ * d.G) =
      1 + (Δ - sB d Δ * (1 + d.G * Δ)) * d.G := by noncomm_ring
  rw [e, h, sub_self, zero_mul, add_zero]

/-- `(I − S_bG)Δ = S_b`. -/
private theorem pcol_bm_delta (hinv : IsUnit (1 + d.G * Δ).det) :
    (1 - sB d Δ * d.G) * Δ = sB d Δ := by
  have h := pcol_sb_right d Δ hinv
  have e : (1 - sB d Δ * d.G) * Δ = Δ - (sB d Δ * (1 + d.G * Δ) - sB d Δ) := by noncomm_ring
  rw [e, h]
  abel

/-- `G^b = G(I − S_bG)`. -/
private theorem pcol_gB_eq (hinv : IsUnit (1 + d.G * Δ).det) (hGi : d.G⁻¹ * d.G = 1) :
    gB d Δ = d.G * (1 - sB d Δ * d.G) := by
  rw [gB]
  apply inv_eq_right_inv
  have e : (d.G⁻¹ + Δ) * (d.G * (1 - sB d Δ * d.G)) =
      (d.G⁻¹ * d.G + Δ * d.G) * (1 - sB d Δ * d.G) := by noncomm_ring
  rw [e, hGi, pcol_bm_left d Δ hinv]

/-- `ΔG^b = S_bG`. -/
private theorem pcol_delta_gB (hinv : IsUnit (1 + d.G * Δ).det) (hGi : d.G⁻¹ * d.G = 1) :
    Δ * gB d Δ = sB d Δ * d.G := by
  have h := pcol_sb_left d Δ hinv
  rw [pcol_gB_eq d Δ hinv hGi]
  have e : Δ * (d.G * (1 - sB d Δ * d.G)) = (Δ - (1 + Δ * d.G) * sB d Δ + sB d Δ) * d.G := by
    noncomm_ring
  rw [e, h, sub_self, zero_add]

/-- `S_b` vanishes in the rows outside `S`. -/
private theorem pcol_sb_supp (S : Finset (Site l))
    (hsupp : ∀ a b, (a ∉ S ∨ b ∉ S) → Δ a b = 0) (v : Site l → ℂ) (a : Site l) (ha : a ∉ S) :
    (sB d Δ *ᵥ v) a = 0 := by
  rw [sB, ← mulVec_mulVec]
  simp [mulVec, dotProduct, hsupp a _ (Or.inl ha)]

/-- `S_b P_S = S_b`. -/
private theorem pcol_sb_proj (S : Finset (Site l)) (hinv : IsUnit (1 + d.G * Δ).det)
    (hsupp : ∀ a b, (a ∉ S ∨ b ∉ S) → Δ a b = 0) : sB d Δ * projOn S = sB d Δ := by
  have hΔP : Δ * projOn S = Δ := by
    ext a b
    simp only [projOn, mul_diagonal]
    by_cases hb : b ∈ S
    · simp [hb]
    · simp [hb, hsupp a b (Or.inr hb)]
  have h := pcol_sb_right d Δ hinv
  have e : sB d Δ = Δ - sB d Δ * d.G * Δ := by
    have e' : sB d Δ * (1 + d.G * Δ) = sB d Δ + sB d Δ * d.G * Δ := by noncomm_ring
    rw [e'] at h
    exact eq_sub_of_add_eq h
  calc sB d Δ * projOn S = (Δ - sB d Δ * d.G * Δ) * projOn S := by rw [← e]
    _ = Δ * projOn S - sB d Δ * d.G * (Δ * projOn S) := by noncomm_ring
    _ = sB d Δ := by rw [hΔP, ← e]

/-- `S_b*v ∈ ran Δ`. -/
private theorem pcol_sbH_range (hinv : IsUnit (1 + d.G * Δ).det) (hΔH : Δᴴ = Δ)
    (v : Site l → ℂ) : ∃ z, (sB d Δ)ᴴ *ᵥ v = Δ *ᵥ z := by
  have h := pcol_sb_right d Δ hinv
  have e : sB d Δ = Δ - sB d Δ * d.G * Δ := by
    have e' : sB d Δ * (1 + d.G * Δ) = sB d Δ + sB d Δ * d.G * Δ := by noncomm_ring
    rw [e'] at h
    exact eq_sub_of_add_eq h
  have eH : (sB d Δ)ᴴ = Δ * (1 - d.Gᴴ * (sB d Δ)ᴴ) := by
    conv_lhs => rw [e]
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hΔH]
    noncomm_ring
  refine ⟨(1 - d.Gᴴ * (sB d Δ)ᴴ) *ᵥ v, ?_⟩
  conv_lhs => rw [eH]
  rw [← mulVec_mulVec]

/-- For `v = S_bu`: `Im(v*Gv) = −Im(u*v)`. -/
private theorem pcol_sb_im (hinv : IsUnit (1 + d.G * Δ).det) (hΔH : Δᴴ = Δ)
    (u : Site l → ℂ) :
    (star (sB d Δ *ᵥ u) ⬝ᵥ (d.G *ᵥ (sB d Δ *ᵥ u))).im = -(star u ⬝ᵥ (sB d Δ *ᵥ u)).im := by
  set z := (1 + d.G * Δ)⁻¹ *ᵥ u
  have hv : sB d Δ *ᵥ u = Δ *ᵥ z := by rw [sB, ← mulVec_mulVec]
  have hu : u = z + d.G *ᵥ (Δ *ᵥ z) := by
    have h1 : (1 + d.G * Δ) *ᵥ z = u := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hinv, one_mulVec]
    rw [add_mulVec, one_mulVec, ← mulVec_mulVec] at h1
    exact h1.symm
  have hz : (star z ⬝ᵥ (Δ *ᵥ z)).im = 0 := by
    have hH : Δ.IsHermitian := hΔH
    exact Complex.conj_eq_iff_im.mp (hH.star_dotProduct_mulVec_comm z z)
  rw [hv]
  conv_rhs => rw [hu]
  rw [star_add, add_dotProduct, Complex.add_im, hz, zero_add,
    pcol_dot_conj (d.G *ᵥ (Δ *ᵥ z)) (Δ *ᵥ z), Complex.star_def, Complex.conj_im, neg_neg]

/-- With `η_x = (I − S_bG)e_x`: `Gη_x = G^be_x` and `‖η_x‖²_𝓑 = y^b_x + reg‖η_x‖²`. -/
private theorem pcol_eta (hinv : IsUnit (1 + d.G * Δ).det) (hGi : d.G⁻¹ * d.G = 1)
    (hΔH : Δᴴ = Δ) (reg : ℝ) (x : Site l) :
    (1 - sB d Δ * d.G) *ᵥ Pi.single x 1 = Pi.single x 1 - Δ *ᵥ (gB d Δ *ᵥ Pi.single x 1) ∧
      bNormSq d reg ((1 - sB d Δ * d.G) *ᵥ Pi.single x 1) =
        (gB d Δ x x).im + reg * l2sq ((1 - sB d Δ * d.G) *ᵥ Pi.single x 1) := by
  have hη : (1 - sB d Δ * d.G) *ᵥ Pi.single x 1 =
      Pi.single x 1 - Δ *ᵥ (gB d Δ *ᵥ Pi.single x 1) := by
    rw [mulVec_mulVec, pcol_delta_gB d Δ hinv hGi, sub_mulVec, one_mulVec]
  refine ⟨hη, ?_⟩
  have hGη : d.G *ᵥ ((1 - sB d Δ * d.G) *ᵥ Pi.single x 1) = gB d Δ *ᵥ Pi.single x 1 := by
    rw [mulVec_mulVec, ← pcol_gB_eq d Δ hinv hGi]
  have hq : (star (gB d Δ *ᵥ Pi.single x 1) ⬝ᵥ (Δ *ᵥ (gB d Δ *ᵥ Pi.single x 1))).im = 0 := by
    have hH : Δ.IsHermitian := hΔH
    exact Complex.conj_eq_iff_im.mp (hH.star_dotProduct_mulVec_comm _ _)
  rw [bNormSq, hGη]
  congr 1
  rw [hη, star_sub, sub_dotProduct, Complex.sub_im]
  have e1 : star (Pi.single x (1 : ℂ)) ⬝ᵥ (gB d Δ *ᵥ Pi.single x 1) = gB d Δ x x := by
    simp
  have e2 : star (Δ *ᵥ (gB d Δ *ᵥ Pi.single x 1)) ⬝ᵥ (gB d Δ *ᵥ Pi.single x 1) =
      star (gB d Δ *ᵥ Pi.single x 1) ⬝ᵥ (Δ *ᵥ (gB d Δ *ᵥ Pi.single x 1)) := by
    rw [star_mulVec, ← dotProduct_mulVec, hΔH]
  rw [e1, e2, hq, sub_zero]

/-- The relative step of §10.2.2: if `|ζ*u| ≤ N‖ζ‖_𝓑` for all `ζ ∈ ran Δ`, then
`‖S_bu‖_𝓑 ≤ 2N`, provided `reg(∑_S y + reg)‖S_b‖² ≤ 2`. -/
private theorem pcol_rel (hinv : IsUnit (1 + d.G * Δ).det) (hΔH : Δᴴ = Δ) {reg tS Ys N : ℝ}
    (hreg : 0 ≤ reg) (htS : 0 ≤ tS) (hYs : 0 ≤ Ys) (hN : 0 ≤ N) (hSb : OpNormLe (sB d Δ) tS)
    (hform : ∀ z : Site l → ℂ,
      (star (Δ *ᵥ z) ⬝ᵥ (d.G *ᵥ (Δ *ᵥ z))).im ≤ Ys * l2sq (Δ *ᵥ z))
    (hε : reg * (Ys + reg) * tS ^ 2 ≤ 2) (u : Site l → ℂ)
    (hu : ∀ z : Site l → ℂ, ‖star (Δ *ᵥ z) ⬝ᵥ u‖ ≤ N * bNorm d reg (Δ *ᵥ z)) :
    bNorm d reg (sB d Δ *ᵥ u) ≤ 2 * N := by
  obtain ⟨v, hvdef⟩ : ∃ v, v = sB d Δ *ᵥ u := ⟨_, rfl⟩
  rw [← hvdef]
  have hran : ∀ z : Site l → ℂ, bNorm d reg (Δ *ᵥ z) ≤
      Real.sqrt (Ys + reg) * Real.sqrt (l2sq (Δ *ᵥ z)) := fun z => by
    rw [bNorm, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [bNormSq]
    have := hform z
    nlinarith
  -- the Euclidean norm of `v`
  obtain ⟨z', hz'⟩ := pcol_sbH_range d Δ hinv hΔH v
  have hvv : l2sq v ≤ N * Real.sqrt (Ys + reg) * tS * Real.sqrt (l2sq v) := by
    have e : ((l2sq v : ℝ) : ℂ) = star ((sB d Δ)ᴴ *ᵥ v) ⬝ᵥ u := by
      rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, ← hvdef, pcol_dot_self]
    have h1 : l2sq v ≤ N * bNorm d reg ((sB d Δ)ᴴ *ᵥ v) := by
      have := hu z'
      rw [← hz', ← e, Complex.norm_real, Real.norm_of_nonneg (pcol_l2_nonneg _)] at this
      exact this
    have h2 := hran z'
    rw [← hz'] at h2
    have h3 := pcol_op_adj hSb htS v
    calc l2sq v ≤ N * bNorm d reg ((sB d Δ)ᴴ *ᵥ v) := h1
      _ ≤ N * (Real.sqrt (Ys + reg) * (tS * Real.sqrt (l2sq v))) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3
            (Real.sqrt_nonneg _))) hN
      _ = _ := by ring
  have hsv : Real.sqrt (l2sq v) ≤ N * Real.sqrt (Ys + reg) * tS := by
    have hs : Real.sqrt (l2sq v) * Real.sqrt (l2sq v) = l2sq v :=
      Real.mul_self_sqrt (pcol_l2_nonneg _)
    rcases (Real.sqrt_nonneg (l2sq v)).eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    · have : Real.sqrt (l2sq v) * Real.sqrt (l2sq v) ≤
          N * Real.sqrt (Ys + reg) * tS * Real.sqrt (l2sq v) := by rw [hs]; exact hvv
      exact le_of_mul_le_mul_right this h0
  have hregv : reg * l2sq v ≤ 2 * N ^ 2 := by
    have h1 : l2sq v ≤ (N * Real.sqrt (Ys + reg) * tS) ^ 2 := by
      rw [← Real.sq_sqrt (pcol_l2_nonneg v)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsv 2
    have h2 : (N * Real.sqrt (Ys + reg) * tS) ^ 2 = N ^ 2 * ((Ys + reg) * tS ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [h2] at h1
    calc reg * l2sq v ≤ reg * (N ^ 2 * ((Ys + reg) * tS ^ 2)) := mul_le_mul_of_nonneg_left h1 hreg
      _ = N ^ 2 * (reg * (Ys + reg) * tS ^ 2) := by ring
      _ ≤ N ^ 2 * 2 := mul_le_mul_of_nonneg_left hε (sq_nonneg N)
      _ = 2 * N ^ 2 := by ring
  -- the quadratic inequality
  have hvran : v = Δ *ᵥ ((1 + d.G * Δ)⁻¹ *ᵥ u) := by rw [hvdef, sB, ← mulVec_mulVec]
  have hpair : ‖star v ⬝ᵥ u‖ ≤ N * bNorm d reg v := by
    have := hu ((1 + d.G * Δ)⁻¹ *ᵥ u)
    rwa [← hvran] at this
  have hq : bNormSq d reg v ≤ N * bNorm d reg v + 2 * N ^ 2 := by
    rw [bNormSq, hvdef, pcol_sb_im d Δ hinv hΔH u, ← hvdef]
    have h1 : -(star u ⬝ᵥ v).im ≤ ‖star v ⬝ᵥ u‖ := by
      rw [pcol_dot_conj u v, Complex.star_def, Complex.conj_im, neg_neg]
      exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
    linarith
  rcases le_or_gt (bNormSq d reg v) 0 with h0 | h0
  · rw [bNorm, Real.sqrt_eq_zero'.2 h0]
    linarith
  · have hX : bNorm d reg v ^ 2 = bNormSq d reg v := Real.sq_sqrt h0.le
    have hX0 : 0 ≤ bNorm d reg v := Real.sqrt_nonneg _
    nlinarith

end Patch

section Recursion

variable (d : RespData l) (Δ : Matrix (Site l) (Site l) ℂ) (w : Site l → ℝ)

/-- The derivatives of `B = (I + ΔG)⁻¹ = I − S_bG` (§10.2.2): for `q ≥ 1`,
`∂^qB = −∑_{s=1}^q C(q,s) B ∂^s(ΔG) ∂^{q−s}B`, written with `B Δ = S_b` and the Leibniz
expansion of `∂^s(ΔG)`. -/
private theorem pcol_bm_rec (hinv : IsUnit (1 + d.G * Δ).det) (q : ℕ) (hq : 1 ≤ q) :
    derIter w q (1 - sB d Δ * d.G) =
      -∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℂ) •
        (sB d Δ * derIter w (p + 1) d.G * derIter w (q - (p + 1)) (1 - sB d Δ * d.G) +
          ∑ r ∈ Finset.range (p + 1), (((p + 1).choose (r + 1) : ℕ) : ℂ) •
            ((1 - sB d Δ * d.G) * derIter w (r + 1) Δ * derIter w (p - r) d.G *
              derIter w (q - (p + 1)) (1 - sB d Δ * d.G))) := by
  set Bm := 1 - sB d Δ * d.G with hBm
  have h0 : derIter w q ((1 + Δ * d.G) * Bm) = 0 := by
    rw [hBm, pcol_bm_left d Δ hinv, pcol_der_one w q hq]
  rw [pcol_der_mul, Finset.sum_range_succ'] at h0
  simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, pcol_der_zero, Nat.sub_zero] at h0
  have hd : ∀ p, derIter w (p + 1) (1 + Δ * d.G) = derIter w (p + 1) (Δ * d.G) := fun p => by
    rw [pcol_der_add, pcol_der_one w (p + 1) (by omega), zero_add]
  simp only [hd] at h0
  have h1 : (1 + Δ * d.G) * derIter w q Bm = -∑ p ∈ Finset.range q,
      ((q.choose (p + 1) : ℕ) : ℂ) • (derIter w (p + 1) (Δ * d.G) * derIter w (q - (p + 1)) Bm) :=
    eq_neg_of_add_eq_zero_right h0
  have h2 : derIter w q Bm = Bm * ((1 + Δ * d.G) * derIter w q Bm) := by
    rw [← mul_assoc, hBm, pcol_bm_right d Δ hinv, one_mul]
  rw [h2, h1, Matrix.mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_smul]
  congr 1
  rw [pcol_der_mul, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, pcol_der_zero, Nat.sub_zero,
    Nat.add_sub_add_right]
  rw [Matrix.add_mul, Finset.sum_mul, Matrix.mul_add, Finset.mul_sum, add_comm]
  congr 1
  · rw [← mul_assoc, ← mul_assoc, hBm, pcol_bm_delta d Δ hinv]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul]
    simp only [mul_assoc]

/-- The recursion of `pcol_bm_rec` applied to `e_x`. -/
private theorem pcol_gamma_rec (hinv : IsUnit (1 + d.G * Δ).det) (q : ℕ) (hq : 1 ≤ q)
    (x : Site l) :
    derIter w q (1 - sB d Δ * d.G) *ᵥ Pi.single x 1 =
      -∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℂ) •
        (sB d Δ *ᵥ (derIter w (p + 1) d.G *ᵥ
            (derIter w (q - (p + 1)) (1 - sB d Δ * d.G) *ᵥ Pi.single x 1)) +
          ∑ r ∈ Finset.range (p + 1), (((p + 1).choose (r + 1) : ℕ) : ℂ) •
            ((1 - sB d Δ * d.G) *ᵥ (derIter w (r + 1) Δ *ᵥ (derIter w (p - r) d.G *ᵥ
              (derIter w (q - (p + 1)) (1 - sB d Δ * d.G) *ᵥ Pi.single x 1))))) := by
  rw [pcol_bm_rec d Δ w hinv q hq]
  simp only [neg_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, add_mulVec, ← mulVec_mulVec]

/-- `∑_{p<q} C(q,p+1) ≤ 2^q`. -/
private theorem pcol_choose_sum (q : ℕ) :
    ∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℝ) ≤ 2 ^ q := by
  have h := Nat.sum_range_choose q
  rw [Finset.sum_range_succ'] at h
  have h' : (((∑ p ∈ Finset.range q, q.choose (p + 1)) + q.choose 0 : ℕ) : ℝ) =
      ((2 ^ q : ℕ) : ℝ) := by rw [h]
  push_cast at h'
  simp only [Nat.choose_zero_right, Nat.cast_one] at h'
  linarith

/-- `∑_{p<q} C(q,p+1)(1 + ∑_{r≤p} C(p+1,r+1)) ≤ 4^q`. -/
private theorem pcol_coef (q : ℕ) :
    ∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℝ) *
      (1 + ∑ r ∈ Finset.range (p + 1), (((p + 1).choose (r + 1) : ℕ) : ℝ)) ≤ 4 ^ q := by
  have hin : ∀ p, (1 + ∑ r ∈ Finset.range (p + 1), (((p + 1).choose (r + 1) : ℕ) : ℝ)) =
      2 ^ (p + 1) := fun p => by
    have h := Nat.sum_range_choose (p + 1)
    rw [Finset.sum_range_succ'] at h
    have h' : (((∑ r ∈ Finset.range (p + 1), (p + 1).choose (r + 1)) + (p + 1).choose 0 : ℕ) :
        ℝ) =
        ((2 ^ (p + 1) : ℕ) : ℝ) := by rw [h]
    push_cast at h'
    simp only [Nat.choose_zero_right, Nat.cast_one] at h'
    linarith
  have hout := pcol_choose_sum q
  simp_rw [hin]
  calc ∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℝ) * 2 ^ (p + 1)
      ≤ ∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℝ) * 2 ^ q :=
        Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.1 hp)) (Nat.cast_nonneg _)
    _ = (∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℝ)) * 2 ^ q := by rw [Finset.sum_mul]
    _ ≤ 2 ^ q * 2 ^ q := mul_le_mul_of_nonneg_right hout (by positivity)
    _ = 4 ^ q := by rw [← mul_pow]; norm_num

/-- The norm of the recursion: if every term has norm at most `B`, the sum has norm at most
`4^q B`. -/
private theorem pcol_rec_bound (q : ℕ) (X : ℕ → Site l → ℂ) (Y : ℕ → ℕ → Site l → ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hX : ∀ p < q, Real.sqrt (l2sq (X p)) ≤ B)
    (hY : ∀ p < q, ∀ r < p + 1, Real.sqrt (l2sq (Y p r)) ≤ B) :
    Real.sqrt (l2sq (-∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℂ) •
      (X p + ∑ r ∈ Finset.range (p + 1), (((p + 1).choose (r + 1) : ℕ) : ℂ) • Y p r))) ≤
      4 ^ q * B := by
  rw [pcol_nrm_neg]
  refine (pcol_nrm_sum _ _).trans ?_
  have hterm : ∀ p ∈ Finset.range q, Real.sqrt (l2sq (((q.choose (p + 1) : ℕ) : ℂ) •
      (X p + ∑ r ∈ Finset.range (p + 1), (((p + 1).choose (r + 1) : ℕ) : ℂ) • Y p r))) ≤
      ((q.choose (p + 1) : ℕ) : ℝ) *
        (1 + ∑ r ∈ Finset.range (p + 1), (((p + 1).choose (r + 1) : ℕ) : ℝ)) * B := by
    intro p hp
    have hp' := Finset.mem_range.1 hp
    rw [pcol_nrm_smul, Complex.norm_natCast, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine (pcol_nrm_add _ _).trans ?_
    rw [add_mul, one_mul, Finset.sum_mul]
    refine add_le_add (hX p hp') ((pcol_nrm_sum _ _).trans (Finset.sum_le_sum fun r hr => ?_))
    rw [pcol_nrm_smul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hY p hp' r (Finset.mem_range.1 hr)) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (pcol_coef q) hB

/-- The numerical step of the relative recursion: with `M_n = 2^{n²}(2S_J)^n R`,
`2∑_{p<q} C(q,p+1) S_{p+1} M_{q−p−1} ≤ M_q`. -/
private theorem pcol_Mstep (q : ℕ) (hq : 1 ≤ q) (Sf : ℕ → ℝ) (SJ R : ℝ) (hSJ : 1 ≤ SJ)
    (hR : 0 ≤ R) (hS : ∀ p < q, 0 ≤ Sf (p + 1) ∧ Sf (p + 1) ≤ SJ) :
    2 * ∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℝ) * Sf (p + 1) *
        (2 ^ ((q - (p + 1)) ^ 2) * (2 * SJ) ^ (q - (p + 1)) * R) ≤
      2 ^ (q ^ 2) * (2 * SJ) ^ q * R := by
  have h2S : 1 ≤ 2 * SJ := by linarith
  have hterm : ∀ p ∈ Finset.range q, 2 * (((q.choose (p + 1) : ℕ) : ℝ) * Sf (p + 1) *
      (2 ^ ((q - (p + 1)) ^ 2) * (2 * SJ) ^ (q - (p + 1)) * R)) ≤
      ((q.choose (p + 1) : ℕ) : ℝ) * (2 ^ ((q - 1) ^ 2) * (2 * SJ) ^ q * R) := by
    intro p hp
    have hp' := Finset.mem_range.1 hp
    obtain ⟨hS0, hSle⟩ := hS p hp'
    have e1 : (2 : ℝ) ^ ((q - (p + 1)) ^ 2) ≤ 2 ^ ((q - 1) ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega) 2)
    have e2 : 2 * Sf (p + 1) * (2 * SJ) ^ (q - (p + 1)) ≤ (2 * SJ) ^ q := by
      calc 2 * Sf (p + 1) * (2 * SJ) ^ (q - (p + 1)) ≤ (2 * SJ) * (2 * SJ) ^ (q - (p + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (2 * SJ) ^ (q - (p + 1) + 1) := by ring
        _ ≤ (2 * SJ) ^ q := pow_le_pow_right₀ h2S (by omega)
    have hC : (0 : ℝ) ≤ ((q.choose (p + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    calc 2 * (((q.choose (p + 1) : ℕ) : ℝ) * Sf (p + 1) *
          (2 ^ ((q - (p + 1)) ^ 2) * (2 * SJ) ^ (q - (p + 1)) * R))
        = ((q.choose (p + 1) : ℕ) : ℝ) * (2 ^ ((q - (p + 1)) ^ 2) *
            (2 * Sf (p + 1) * (2 * SJ) ^ (q - (p + 1))) * R) := by ring
      _ ≤ ((q.choose (p + 1) : ℕ) : ℝ) * (2 ^ ((q - 1) ^ 2) * (2 * SJ) ^ q * R) := by
          gcongr
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hexp : q + (q - 1) ^ 2 ≤ q ^ 2 := by
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  calc (∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℝ)) * (2 ^ ((q - 1) ^ 2) *
        (2 * SJ) ^ q * R) ≤ 2 ^ q * (2 ^ ((q - 1) ^ 2) * (2 * SJ) ^ q * R) :=
        mul_le_mul_of_nonneg_right (pcol_choose_sum q) (by positivity)
    _ = 2 ^ (q + (q - 1) ^ 2) * (2 * SJ) ^ q * R := by ring
    _ ≤ 2 ^ (q ^ 2) * (2 * SJ) ^ q * R := by
        gcongr
        · norm_num

end Recursion

section Crude

variable (d : RespData l) (Δ : Matrix (Site l) (Site l) ℂ) (w : Site l → ℝ) (S : Finset (Site l))

omit [NeZero l] in
private theorem pcol_card (x : Site l) (L : ℝ) (hcard : (S.card : ℝ) + 1 ≤ L) :
    Real.sqrt ((S.card : ℝ) * (insert x S).card) ≤ L ∧
      Real.sqrt ((S.card : ℝ) * S.card) ≤ L := by
  have h1 : ((insert x S).card : ℝ) ≤ S.card + 1 := by exact_mod_cast Finset.card_insert_le x S
  have h0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hL : 0 ≤ L := by linarith
  have hsq : Real.sqrt (L * L) = L := Real.sqrt_mul_self hL
  constructor
  · rw [← hsq]
    exact Real.sqrt_le_sqrt (mul_le_mul (by linarith) (by linarith) (Nat.cast_nonneg _) hL)
  · rw [← hsq]
    exact Real.sqrt_le_sqrt (mul_le_mul (by linarith) (by linarith) h0 hL)

/-- `‖P_S M v‖₂ ≤ √(|S||U|) c ‖v‖₂` for `v` supported in `U` and entries of `M` at most `c`. -/
private theorem pcol_PG (U : Finset (Site l)) (M : Matrix (Site l) (Site l) ℂ) (c : ℝ)
    (hc0 : 0 ≤ c) (hM : ∀ a b, ‖M a b‖ ≤ c) (v : Site l → ℂ) (hv : ∀ b, b ∉ U → v b = 0) :
    Real.sqrt (l2sq (projOn S *ᵥ (M *ᵥ v))) ≤
      Real.sqrt ((S.card : ℝ) * U.card) * c * Real.sqrt (l2sq v) := by
  refine pcol_nrm_le _ v M S U c hc0 (fun a ha => ?_) (fun a ha => ?_) (fun a _ b _ => hM a b)
  · simp [projOn, mulVec_diagonal, ha]
  · simp only [projOn, mulVec_diagonal, ha, ite_true, one_mul]
    exact (Finset.sum_subset (Finset.subset_univ U) fun b _ hb => by rw [hv b hb, mul_zero]).symm

/-- `‖S_b M v‖₂ ≤ L⁸ Y^p ‖v‖₂` for `v` supported in `U`, `‖S_b‖ ≤ L⁶`, entries of `M` at most
`L Y^p`, `√(|S||U|) ≤ L`. -/
private theorem pcol_SbG (hinv : IsUnit (1 + d.G * Δ).det)
    (hsupp : ∀ a b, (a ∉ S ∨ b ∉ S) → Δ a b = 0) {L Y : ℝ} (hL : 1 ≤ L) (hY : 0 ≤ Y)
    (hSb : OpNormLe (sB d Δ) (L ^ 6)) (U : Finset (Site l))
    (hU : Real.sqrt ((S.card : ℝ) * U.card) ≤ L) (p : ℕ) (M : Matrix (Site l) (Site l) ℂ)
    (hM : ∀ a b, ‖M a b‖ ≤ L * Y ^ p) (v : Site l → ℂ) (hv : ∀ b, b ∉ U → v b = 0) :
    Real.sqrt (l2sq (sB d Δ *ᵥ (M *ᵥ v))) ≤ L ^ 8 * Y ^ p * Real.sqrt (l2sq v) := by
  have e : sB d Δ *ᵥ (M *ᵥ v) = sB d Δ *ᵥ (projOn S *ᵥ (M *ᵥ v)) := by
    conv_rhs => rw [mulVec_mulVec, pcol_sb_proj d Δ S hinv hsupp]
  rw [e]
  have h1 := pcol_op_nrm hSb (by positivity) (projOn S *ᵥ (M *ᵥ v))
  have h2 := pcol_PG S U M (L * Y ^ p) (by positivity) hM v hv
  have hs := Real.sqrt_nonneg (l2sq v)
  calc _ ≤ L ^ 6 * Real.sqrt (l2sq (projOn S *ᵥ (M *ᵥ v))) := h1
    _ ≤ L ^ 6 * (L * (L * Y ^ p) * Real.sqrt (l2sq v)) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hU (by positivity)) hs
    _ = L ^ 8 * Y ^ p * Real.sqrt (l2sq v) := by ring

/-- The entries of `∂^rΔ` vanish off `S × S`. -/
private theorem pcol_D_zero (hsupp : ∀ a b, (a ∉ S ∨ b ∉ S) → Δ a b = 0) (r : ℕ) (a b : Site l)
    (h : a ∉ S ∨ b ∉ S) : derIter w r Δ a b = 0 := by
  rw [pcol_der_apply, hsupp a b h, mul_zero]

private theorem pcol_D_supp (hsupp : ∀ a b, (a ∉ S ∨ b ∉ S) → Δ a b = 0) (r : ℕ)
    (y : Site l → ℂ) (a : Site l) (ha : a ∉ S) : (derIter w r Δ *ᵥ y) a = 0 := by
  simp [mulVec, dotProduct, pcol_D_zero Δ w S hsupp r a _ (Or.inl ha)]

/-- `‖∂^rΔ y‖₂ ≤ √(|S||S|) c ‖P_Sy‖₂` for entries of `∂^rΔ` at most `c`. -/
private theorem pcol_Dv (hsupp : ∀ a b, (a ∉ S ∨ b ∉ S) → Δ a b = 0) (r : ℕ) (c : ℝ)
    (hc0 : 0 ≤ c) (hD : ∀ a b, ‖derIter w r Δ a b‖ ≤ c) (y : Site l → ℂ) :
    Real.sqrt (l2sq (derIter w r Δ *ᵥ y)) ≤
      Real.sqrt ((S.card : ℝ) * S.card) * c * Real.sqrt (l2sq (projOn S *ᵥ y)) := by
  refine pcol_nrm_le _ _ (derIter w r Δ) S S c hc0 (fun a ha => pcol_D_supp Δ w S hsupp r y a ha)
    (fun a ha => ?_) (fun a _ b _ => hD a b)
  simp only [mulVec, dotProduct, projOn, diagonal]
  rw [← Finset.sum_subset (Finset.subset_univ S) fun b _ hb => by
    rw [pcol_D_zero Δ w S hsupp r a b (Or.inr hb), zero_mul]]
  refine Finset.sum_congr rfl fun b hb => ?_
  simp [Matrix.of_apply, hb]

/-- `‖B ∂^rΔ M v‖₂ ≤ L¹² c Y^s ‖v‖₂` with `B = I − S_bG`, `v` supported in `insert x S`. -/
private theorem pcol_BmDG (hinv : IsUnit (1 + d.G * Δ).det)
    (hsupp : ∀ a b, (a ∉ S ∨ b ∉ S) → Δ a b = 0) {L Y : ℝ} (x : Site l) (hL : 2 ≤ L)
    (hY : 0 ≤ Y) (hcard : (S.card : ℝ) + 1 ≤ L) (hSb : OpNormLe (sB d Δ) (L ^ 6))
    (hG0 : ∀ a b, ‖d.G a b‖ ≤ L) (r : ℕ) (c : ℝ) (hc0 : 0 ≤ c)
    (hD : ∀ a b, ‖derIter w r Δ a b‖ ≤ c) (s : ℕ) (M : Matrix (Site l) (Site l) ℂ)
    (hM : ∀ a b, ‖M a b‖ ≤ L * Y ^ s) (v : Site l → ℂ) (hv : ∀ b, b ∉ insert x S → v b = 0) :
    Real.sqrt (l2sq ((1 - sB d Δ * d.G) *ᵥ (derIter w r Δ *ᵥ (M *ᵥ v)))) ≤
      L ^ 12 * c * Y ^ s * Real.sqrt (l2sq v) := by
  obtain ⟨hU1, hU2⟩ := pcol_card S x L hcard
  set u := derIter w r Δ *ᵥ (M *ᵥ v) with hu
  have hus : ∀ b, b ∉ S → u b = 0 := fun b hb => pcol_D_supp Δ w S hsupp r _ b hb
  have hsv := Real.sqrt_nonneg (l2sq v)
  have h1 : Real.sqrt (l2sq u) ≤ L * c * (L * (L * Y ^ s) * Real.sqrt (l2sq v)) := by
    refine (pcol_Dv Δ w S hsupp r c hc0 hD _).trans ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_right hU2 hc0) ?_ (Real.sqrt_nonneg _)
      (by positivity)
    refine (pcol_PG S (insert x S) M (L * Y ^ s) (by positivity) hM v hv).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hU1 (by positivity)) hsv
  have h2 : Real.sqrt (l2sq (sB d Δ *ᵥ (d.G *ᵥ u))) ≤ L ^ 8 * Real.sqrt (l2sq u) := by
    have := pcol_SbG d Δ S hinv hsupp (by linarith) hY hSb S hU2 0 d.G
      (fun a b => by rw [pow_zero, mul_one]; exact hG0 a b) u hus
    rwa [pow_zero, mul_one] at this
  have e : (1 - sB d Δ * d.G) *ᵥ u = u + -(sB d Δ *ᵥ (d.G *ᵥ u)) := by
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, sub_eq_add_neg]
  rw [e]
  have hL8 : 1 + L ^ 8 ≤ L ^ 9 := by
    have : L ^ 9 = L ^ 8 * L := by ring
    have h8 : 1 ≤ L ^ 8 := one_le_pow₀ (by linarith)
    nlinarith
  calc _ ≤ Real.sqrt (l2sq u) + Real.sqrt (l2sq (-(sB d Δ *ᵥ (d.G *ᵥ u)))) := pcol_nrm_add _ _
    _ ≤ (1 + L ^ 8) * Real.sqrt (l2sq u) := by rw [pcol_nrm_neg]; linarith
    _ ≤ L ^ 9 * (L * c * (L * (L * Y ^ s) * Real.sqrt (l2sq v))) :=
        mul_le_mul hL8 h1 (Real.sqrt_nonneg _) (by positivity)
    _ = L ^ 12 * c * Y ^ s * Real.sqrt (l2sq v) := by ring

/-- `B ∂^rΔ y` vanishes outside `S`. -/
private theorem pcol_BmD_supp (hsupp : ∀ a b, (a ∉ S ∨ b ∉ S) → Δ a b = 0) (r : ℕ)
    (y : Site l → ℂ) (a : Site l) (ha : a ∉ S) :
    ((1 - sB d Δ * d.G) *ᵥ (derIter w r Δ *ᵥ y)) a = 0 := by
  rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, Pi.sub_apply, pcol_D_supp Δ w S hsupp r y a ha,
    pcol_sb_supp d Δ S hsupp _ a ha, sub_zero]

/-- The crude bound `‖∂^qB e_x‖₂ ≤ L^{15(q+1)} Y^q`, `q ≤ m₀`, from the recursion of
`pcol_bm_rec`, with the compressed bounds `|(G_p)_{ab}| ≤ L Y^p` and `|(∂^rΔ)_{ab}| ≤ L`;
`∂^qB e_x` is supported in `S ∪ {x}`. -/
private theorem pcol_crude (hinv : IsUnit (1 + d.G * Δ).det)
    (hsupp : ∀ a b, (a ∉ S ∨ b ∉ S) → Δ a b = 0) {L Y : ℝ} (x : Site l) (m0 : ℕ)
    (hL : 2 * 4 ^ m0 ≤ L) (hY : 1 ≤ Y) (hcard : (S.card : ℝ) + 1 ≤ L)
    (hSb : OpNormLe (sB d Δ) (L ^ 6)) (hΔe : ∀ r a b, ‖derIter w r Δ a b‖ ≤ L)
    (hGe : ∀ p ≤ m0, ∀ a b, ‖derIter w p d.G a b‖ ≤ L * Y ^ p)
    (hη : Real.sqrt (l2sq ((1 - sB d Δ * d.G) *ᵥ Pi.single x 1)) ≤ L ^ 6) :
    ∀ q ≤ m0, Real.sqrt (l2sq (derIter w q (1 - sB d Δ * d.G) *ᵥ Pi.single x 1)) ≤
        L ^ (15 * (q + 1)) * Y ^ q ∧
      ∀ a, a ∉ insert x S → (derIter w q (1 - sB d Δ * d.G) *ᵥ Pi.single x 1) a = 0 := by
  have h4 : (1 : ℝ) ≤ 4 ^ m0 := one_le_pow₀ (by norm_num)
  have hL2 : 2 ≤ L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hY0 : 0 ≤ Y := by linarith
  obtain ⟨hU1, -⟩ := pcol_card S x L hcard
  have hG0 : ∀ a b, ‖d.G a b‖ ≤ L := fun a b => by
    have := hGe 0 (Nat.zero_le _) a b
    rwa [pow_zero, mul_one] at this
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
  intro hq
  rcases Nat.eq_zero_or_pos q with rfl | hq1
  · refine ⟨?_, fun a ha => ?_⟩
    · rw [pcol_der_zero, pow_zero, mul_one]
      exact hη.trans (pow_le_pow_right₀ hL1 (by norm_num))
    · have hax : a ≠ x := fun h => ha (h ▸ Finset.mem_insert_self _ _)
      have haS : a ∉ S := fun h => ha (Finset.mem_insert_of_mem h)
      rw [pcol_der_zero, sub_mulVec, one_mulVec, ← mulVec_mulVec, Pi.sub_apply,
        pcol_sb_supp d Δ S hsupp _ a haS, Pi.single_eq_of_ne hax, sub_zero]
  have IH : ∀ p < q, Real.sqrt (l2sq (derIter w (q - (p + 1)) (1 - sB d Δ * d.G) *ᵥ
      Pi.single x 1)) ≤ L ^ (15 * (q - p)) * Y ^ (q - (p + 1)) ∧
      ∀ a, a ∉ insert x S →
        (derIter w (q - (p + 1)) (1 - sB d Δ * d.G) *ᵥ Pi.single x 1) a = 0 := fun p hp => by
    have := ih (q - (p + 1)) (by omega) (by omega)
    rwa [show q - (p + 1) + 1 = q - p by omega] at this
  rw [pcol_gamma_rec d Δ w hinv q hq1 x]
  refine ⟨?_, fun a ha => ?_⟩
  · have hB : 0 ≤ L ^ (13 + 15 * q) * Y ^ q := by positivity
    refine (pcol_rec_bound q _ _ (L ^ (13 + 15 * q) * Y ^ q) hB (fun p hp => ?_)
      (fun p hp r hr => ?_)).trans ?_
    · obtain ⟨hb, hs⟩ := IH p hp
      refine (pcol_SbG d Δ S hinv hsupp hL1 hY0 hSb (insert x S) hU1 (p + 1) _
        (hGe (p + 1) (by omega)) _ hs).trans ?_
      calc L ^ 8 * Y ^ (p + 1) * Real.sqrt (l2sq (derIter w (q - (p + 1))
            (1 - sB d Δ * d.G) *ᵥ Pi.single x 1))
          ≤ L ^ 8 * Y ^ (p + 1) * (L ^ (15 * (q - p)) * Y ^ (q - (p + 1))) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = L ^ (8 + 15 * (q - p)) * Y ^ (p + 1 + (q - (p + 1))) := by ring
        _ ≤ L ^ (13 + 15 * q) * Y ^ q := by
            rw [show p + 1 + (q - (p + 1)) = q by omega]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) (by positivity)
    · obtain ⟨hb, hs⟩ := IH p hp
      refine (pcol_BmDG d Δ w S hinv hsupp x hL2 hY0 hcard hSb hG0 (r + 1) L (by linarith)
        (hΔe (r + 1)) (p - r) _ (hGe (p - r) (by omega)) _ hs).trans ?_
      calc L ^ 12 * L * Y ^ (p - r) * Real.sqrt (l2sq (derIter w (q - (p + 1))
            (1 - sB d Δ * d.G) *ᵥ Pi.single x 1))
          ≤ L ^ 12 * L * Y ^ (p - r) * (L ^ (15 * (q - p)) * Y ^ (q - (p + 1))) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = L ^ (13 + 15 * (q - p)) * Y ^ (p - r + (q - (p + 1))) := by ring
        _ ≤ L ^ (13 + 15 * q) * Y ^ q :=
            mul_le_mul (pow_le_pow_right₀ hL1 (by omega)) (pow_le_pow_right₀ hY (by omega))
              (by positivity) (by positivity)
    · have h4q : (4 : ℝ) ^ q ≤ L := by
        have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num) hq
        linarith
      calc (4 : ℝ) ^ q * (L ^ (13 + 15 * q) * Y ^ q) ≤ L * (L ^ (13 + 15 * q) * Y ^ q) :=
            mul_le_mul_of_nonneg_right h4q hB
        _ = L ^ (14 + 15 * q) * Y ^ q := by ring
        _ ≤ L ^ (15 * (q + 1)) * Y ^ q :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) (by positivity)
  · have haS : a ∉ S := fun h => ha (Finset.mem_insert_of_mem h)
    simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, Pi.add_apply,
      pcol_sb_supp d Δ S hsupp _ a haS, pcol_BmD_supp d Δ w S hsupp _ _ a haS, smul_zero,
      add_zero, Finset.sum_const_zero, neg_zero]

private theorem pcol_bNorm_neg (reg : ℝ) (v : Site l → ℂ) : bNorm d reg (-v) = bNorm d reg v := by
  simp only [bNorm, bNormSq, l2sq, star_neg, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
    Pi.neg_apply, norm_neg]

/-- The splitting `∂^qB e_x = β_q + δ_q` of §10.2.2 for `q ≤ J ≤ m₀`: `β_q ∈ 𝒱_x` is the
product part (no differentiated change), with `‖β_q‖_𝓑 ≤ 2^{q²}(2S_J)^q R` where
`‖η_x‖_𝓑 ≤ R`; `δ_q` collects the terms with a factor `∂^rΔ`, `r ≥ 1`, is supported in `S`, and
`‖δ_q‖₂ ≤ L^{15(q+1)} Y^q κ / Y`. -/
private theorem pcol_decomp (hinv : IsUnit (1 + d.G * Δ).det) (hΔH : Δᴴ = Δ)
    (hsupp : ∀ a b, (a ∉ S ∨ b ∉ S) → Δ a b = 0) {L Y κ reg Ys R : ℝ} (x : Site l) (m0 J : ℕ)
    (hJ : J ≤ m0) (Sf : ℕ → ℝ) (hSmono : Monotone Sf) (hS1 : ∀ j, 1 ≤ Sf j)
    (hL : 2 * 4 ^ m0 ≤ L) (hY : 1 ≤ Y) (hcard : (S.card : ℝ) + 1 ≤ L)
    (hSb : OpNormLe (sB d Δ) (L ^ 6)) (hΔe : ∀ r a b, ‖derIter w r Δ a b‖ ≤ L)
    (hκ : 0 ≤ κ) (hΔd : ∀ r, 1 ≤ r → ∀ a b, ‖derIter w r Δ a b‖ ≤ L * κ)
    (hGe : ∀ p ≤ m0, ∀ a b, ‖derIter w p d.G a b‖ ≤ L * Y ^ p)
    (hη : Real.sqrt (l2sq ((1 - sB d Δ * d.G) *ᵥ Pi.single x 1)) ≤ L ^ 6)
    (hreg : 0 ≤ reg) (hYs : 0 ≤ Ys)
    (hform : ∀ z : Site l → ℂ,
      (star (Δ *ᵥ z) ⬝ᵥ (d.G *ᵥ (Δ *ᵥ z))).im ≤ Ys * l2sq (Δ *ᵥ z))
    (hε : reg * (Ys + reg) * (L ^ 6) ^ 2 ≤ 2) (hR : 0 ≤ R)
    (hηB : bNorm d reg ((1 - sB d Δ * d.G) *ᵥ Pi.single x 1) ≤ R)
    (hpair : ∀ p, 1 ≤ p → p ≤ m0 → ∀ ξ ∈ srcSpace Δ x, ∀ ζ ∈ srcSpace Δ x,
      ‖star ζ ⬝ᵥ (derIter w p d.G *ᵥ ξ)‖ ≤ Sf p * bNorm d reg ξ * bNorm d reg ζ) :
    ∀ q ≤ J, ∃ β δ : Site l → ℂ,
      derIter w q (1 - sB d Δ * d.G) *ᵥ Pi.single x 1 = β + δ ∧ β ∈ srcSpace Δ x ∧
      bNorm d reg β ≤ 2 ^ (q ^ 2) * (2 * Sf J) ^ q * R ∧ (∀ a, a ∉ S → δ a = 0) ∧
      Real.sqrt (l2sq δ) ≤ L ^ (15 * (q + 1)) * Y ^ q * κ / Y := by
  have h4 : (1 : ℝ) ≤ 4 ^ m0 := one_le_pow₀ (by norm_num)
  have hL2 : 2 ≤ L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hY0 : 0 < Y := by linarith
  obtain ⟨hU1, hU2⟩ := pcol_card S x L hcard
  have hG0 : ∀ a b, ‖d.G a b‖ ≤ L := fun a b => by
    have := hGe 0 (Nat.zero_le _) a b
    rwa [pow_zero, mul_one] at this
  have hA := pcol_crude d Δ w S hinv hsupp x m0 hL hY hcard hSb hΔe hGe hη
  have hran : ∀ z : Site l → ℂ, Δ *ᵥ z ∈ srcSpace Δ x := fun z => ⟨z, 0, by simp⟩
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
  intro hq
  rcases Nat.eq_zero_or_pos q with rfl | hq1
  · refine ⟨(1 - sB d Δ * d.G) *ᵥ Pi.single x 1, 0, by rw [pcol_der_zero, add_zero],
      ⟨-((1 + d.G * Δ)⁻¹ *ᵥ (d.G *ᵥ Pi.single x 1)), 1, ?_⟩, ?_, fun a _ => rfl, ?_⟩
    · rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, sB, ← mulVec_mulVec, mulVec_neg]
      abel
    · simpa using hηB
    · simp only [l2sq, Pi.zero_apply, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
        Real.sqrt_zero]
      positivity
  have IH : ∀ p, p < q → ∃ β δ : Site l → ℂ,
      derIter w (q - (p + 1)) (1 - sB d Δ * d.G) *ᵥ Pi.single x 1 = β + δ ∧
      β ∈ srcSpace Δ x ∧
      bNorm d reg β ≤ 2 ^ ((q - (p + 1)) ^ 2) * (2 * Sf J) ^ (q - (p + 1)) * R ∧
      (∀ a, a ∉ S → δ a = 0) ∧
      Real.sqrt (l2sq δ) ≤ L ^ (15 * (q - p)) * Y ^ (q - (p + 1)) * κ / Y := fun p hp => by
    have := ih (q - (p + 1)) (by omega) (by omega)
    rwa [show q - (p + 1) + 1 = q - p by omega] at this
  choose! βf δf hP using IH
  set u : Site l → ℂ := ∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℂ) •
    (derIter w (p + 1) d.G *ᵥ βf p) with hu
  set E : ℕ → Site l → ℂ := fun p => ∑ r ∈ Finset.range (p + 1),
    (((p + 1).choose (r + 1) : ℕ) : ℂ) • ((1 - sB d Δ * d.G) *ᵥ (derIter w (r + 1) Δ *ᵥ
      (derIter w (p - r) d.G *ᵥ
        (derIter w (q - (p + 1)) (1 - sB d Δ * d.G) *ᵥ Pi.single x 1)))) with hE
  refine ⟨-(sB d Δ *ᵥ u), -∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℂ) •
    (sB d Δ *ᵥ (derIter w (p + 1) d.G *ᵥ δf p) + E p), ?_, ?_, ?_, ?_, ?_⟩
  · rw [pcol_gamma_rec d Δ w hinv q hq1 x]
    have key : ∀ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℂ) •
        (sB d Δ *ᵥ (derIter w (p + 1) d.G *ᵥ
          (derIter w (q - (p + 1)) (1 - sB d Δ * d.G) *ᵥ Pi.single x 1)) + E p) =
        ((q.choose (p + 1) : ℕ) : ℂ) • (sB d Δ *ᵥ (derIter w (p + 1) d.G *ᵥ βf p)) +
        ((q.choose (p + 1) : ℕ) : ℂ) • (sB d Δ *ᵥ (derIter w (p + 1) d.G *ᵥ δf p) + E p) := by
      intro p hp
      rw [(hP p (Finset.mem_range.1 hp)).1, mulVec_add, mulVec_add, add_assoc, smul_add]
    simp only [hE] at key ⊢
    rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, neg_add, hu, mulVec_sum]
    simp only [mulVec_smul]
  · exact ⟨-((1 + d.G * Δ)⁻¹ *ᵥ u), 0, by rw [sB, ← mulVec_mulVec, mulVec_neg]; simp⟩
  · rw [pcol_bNorm_neg]
    set N := ∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℝ) * Sf (p + 1) *
      (2 ^ ((q - (p + 1)) ^ 2) * (2 * Sf J) ^ (q - (p + 1)) * R) with hN
    have hN0 : 0 ≤ N := Finset.sum_nonneg fun p _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (by linarith [hS1 (p + 1)])) (by have := hS1 J; positivity)
    have hrel := pcol_rel d Δ hinv hΔH hreg (by positivity) hYs hN0 hSb hform hε u
      (fun z => ?_)
    · refine hrel.trans ?_
      exact pcol_Mstep q hq1 Sf (Sf J) R (hS1 J) hR fun p hp =>
        ⟨by linarith [hS1 (p + 1)], hSmono (by omega)⟩
    · rw [hu, dotProduct_sum]
      refine (norm_sum_le _ _).trans ?_
      rw [hN, Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp' := Finset.mem_range.1 hp
      obtain ⟨-, hβs, hβb, -, -⟩ := hP p hp'
      rw [dotProduct_smul, smul_eq_mul, norm_mul, Complex.norm_natCast]
      have hpr := hpair (p + 1) (by omega) (by omega) (βf p) hβs (Δ *ᵥ z) (hran z)
      have hb0 : 0 ≤ bNorm d reg (Δ *ᵥ z) := Real.sqrt_nonneg _
      have hS0 : 0 ≤ Sf (p + 1) := by linarith [hS1 (p + 1)]
      calc ((q.choose (p + 1) : ℕ) : ℝ) * ‖star (Δ *ᵥ z) ⬝ᵥ (derIter w (p + 1) d.G *ᵥ βf p)‖
          ≤ ((q.choose (p + 1) : ℕ) : ℝ) * (Sf (p + 1) * bNorm d reg (βf p) *
              bNorm d reg (Δ *ᵥ z)) := mul_le_mul_of_nonneg_left hpr (Nat.cast_nonneg _)
        _ ≤ ((q.choose (p + 1) : ℕ) : ℝ) * (Sf (p + 1) *
              (2 ^ ((q - (p + 1)) ^ 2) * (2 * Sf J) ^ (q - (p + 1)) * R) *
              bNorm d reg (Δ *ᵥ z)) := by gcongr
        _ = _ := by ring
  · intro a ha
    simp only [hE, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, Pi.add_apply,
      pcol_sb_supp d Δ S hsupp _ a ha, pcol_BmD_supp d Δ w S hsupp _ _ a ha, smul_zero,
      add_zero, Finset.sum_const_zero, neg_zero]
  · have hB : 0 ≤ L ^ (13 + 15 * q) * Y ^ q * κ / Y := by positivity
    refine (pcol_rec_bound q _ _ (L ^ (13 + 15 * q) * Y ^ q * κ / Y) hB (fun p hp => ?_)
      (fun p hp r hr => ?_)).trans ?_
    · obtain ⟨-, -, -, hδs, hδb⟩ := hP p hp
      refine (pcol_SbG d Δ S hinv hsupp hL1 hY0.le hSb S hU2 (p + 1) _
        (hGe (p + 1) (by omega)) _ hδs).trans ?_
      calc L ^ 8 * Y ^ (p + 1) * Real.sqrt (l2sq (δf p))
          ≤ L ^ 8 * Y ^ (p + 1) * (L ^ (15 * (q - p)) * Y ^ (q - (p + 1)) * κ / Y) :=
            mul_le_mul_of_nonneg_left hδb (by positivity)
        _ = L ^ (8 + 15 * (q - p)) * Y ^ (p + 1 + (q - (p + 1))) * κ / Y := by ring
        _ ≤ L ^ (13 + 15 * q) * Y ^ q * κ / Y := by
            rw [show p + 1 + (q - (p + 1)) = q by omega]
            gcongr
            all_goals omega
    · obtain ⟨hb, hs⟩ := hA (q - (p + 1)) (by omega)
      refine (pcol_BmDG d Δ w S hinv hsupp x hL2 hY0.le hcard hSb hG0 (r + 1) (L * κ)
        (by positivity) (hΔd (r + 1) (by omega)) (p - r) _ (hGe (p - r) (by omega)) _ hs).trans ?_
      have hYq : Y ^ (p - r) * Y ^ (q - (p + 1)) ≤ Y ^ q / Y := by
        rw [← pow_add, le_div_iff₀ hY0, ← pow_succ]
        exact pow_le_pow_right₀ hY (by omega)
      calc L ^ 12 * (L * κ) * Y ^ (p - r) * Real.sqrt (l2sq (derIter w (q - (p + 1))
            (1 - sB d Δ * d.G) *ᵥ Pi.single x 1))
          ≤ L ^ 12 * (L * κ) * Y ^ (p - r) * (L ^ (15 * (q - (p + 1) + 1)) * Y ^ (q - (p + 1))) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = L ^ (13 + 15 * (q - (p + 1) + 1)) * (Y ^ (p - r) * Y ^ (q - (p + 1))) * κ := by ring
        _ ≤ L ^ (13 + 15 * q) * (Y ^ q / Y) * κ := by
            gcongr
            omega
        _ = L ^ (13 + 15 * q) * Y ^ q * κ / Y := by ring
    · have h4q : (4 : ℝ) ^ q ≤ L := by
        have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num) (hq.trans hJ)
        linarith
      calc (4 : ℝ) ^ q * (L ^ (13 + 15 * q) * Y ^ q * κ / Y) ≤
            L * (L ^ (13 + 15 * q) * Y ^ q * κ / Y) := mul_le_mul_of_nonneg_right h4q hB
        _ = L ^ (14 + 15 * q) * Y ^ q * κ / Y := by ring
        _ ≤ L ^ (15 * (q + 1)) * Y ^ q * κ / Y := by
            gcongr
            omega

end Crude

section Entries

variable (d : RespData l)

/-- An entry is at most the operator norm. -/
private theorem pcol_entry_op {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (a b : Site l) : ‖M a b‖ ≤ t := by
  have h1 := h (Pi.single b 1)
  have e1 : ∑ c, ‖(Pi.single b (1 : ℂ) : Site l → ℂ) c‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (by simp)]
    simp
  have e2 : ∀ c, (M *ᵥ Pi.single b 1) c = M c b := fun c => by
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [e1, mul_one] at h1
  simp_rw [e2] at h1
  have h2 : ‖M a b‖ ^ 2 ≤ t ^ 2 :=
    (Finset.single_le_sum (f := fun c => ‖M c b‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ a)).trans h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) ht two_ne_zero).1 h2

private theorem pcol_col (M : Matrix (Site l) (Site l) ℂ) (x a : Site l) :
    (M *ᵥ Pi.single x 1) a = M a x := by
  simp [mulVec, dotProduct, Pi.single_apply]

/-- `(R∂^jA e_x)_a = (w_a − w_x)^j (RAe_x)_a`. -/
private theorem pcol_Rcol (w : Site l → ℝ) (j : ℕ) (A : Matrix (Site l) (Site l) ℂ)
    (x a : Site l) :
    ((Rmat d * derIter w j A) *ᵥ Pi.single x 1) a =
      ((w a - w x : ℝ) : ℂ) ^ j * ((Rmat d * A) *ᵥ Pi.single x 1) a := by
  rw [pcol_col, pcol_col]
  simp only [Rmat, diagonal_mul, pcol_der_apply]
  ring

private theorem pcol_bsq_single (reg : ℝ) (b : Site l) :
    bNormSq d reg (Pi.single b 1) = (d.G b b).im + reg := by
  have e1 : l2sq (Pi.single b (1 : ℂ)) = 1 := by
    rw [l2sq, Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (by simp)]
    simp
  have e2 : star (Pi.single b (1 : ℂ)) ⬝ᵥ (d.G *ᵥ Pi.single b 1) = d.G b b := by
    rw [dotProduct, Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (by simp)]
    simp [pcol_col]
  rw [bNormSq, e1, e2, mul_one]

/-- The entries from the column bound: `‖R M e_b‖_{4,c} ≤ A` gives
`|M_ab|⁴ ≤ (𝔪β)⁻¹ A⁴`. -/
private theorem pcol_entry_w4 (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (M : Matrix (Site l) (Site l) ℂ) (b : Site l) (A : ℝ)
    (h : wNorm 4 d.mass ((Rmat d * M) *ᵥ Pi.single b 1) ≤ A) (a : Site l) :
    d.m * d.β * ‖M a b‖ ^ 4 ≤ A ^ 4 := by
  have hc : ∀ a, 0 < d.mass a := fun a => by
    unfold RespData.mass RespData.h
    have := hy a
    positivity
  have h1 := pcol_w4_entry d.mass hc ((Rmat d * M) *ᵥ Pi.single b 1) a
  have h2 : wNorm 4 d.mass ((Rmat d * M) *ᵥ Pi.single b 1) ^ 4 ≤ A ^ 4 :=
    pow_le_pow_left₀ (pcol_w4_nonneg _ hc _) h 4
  have e : (d.mass a)⁻¹ * ‖((Rmat d * M) *ᵥ Pi.single b 1) a‖ ^ 4 = d.m * d.β * ‖M a b‖ ^ 4 := by
    rw [pcol_col]
    simp only [Rmat, diagonal_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hya := hy a
    rw [abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      show Real.sqrt (d.β * d.y a) ^ 4 = (Real.sqrt (d.β * d.y a) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by positivity)]
    unfold RespData.mass RespData.h
    field_simp
  rw [← e]
  exact h1.trans h2

/-- Interpolation: `u^n g ≤ e^a`, `g ≤ e^c` give `u^p g ≤ e^c (e^{(a−c)/n})^p` for `p ≤ n`. -/
private theorem pcol_interp (u g a c : ℝ) (n p : ℕ) (hn : 1 ≤ n) (hp : p ≤ n) (hu : 0 ≤ u)
    (hg : 0 ≤ g) (hA : u ^ n * g ≤ Real.exp a) (hC : g ≤ Real.exp c) :
    u ^ p * g ≤ Real.exp c * Real.exp ((a - c) / n) ^ p := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have key : (u ^ p * g) ^ n ≤ (Real.exp c * Real.exp ((a - c) / n) ^ p) ^ n := by
    have e1 : (u ^ p * g) ^ n = (u ^ n * g) ^ p * g ^ (n - p) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm p n, mul_assoc, ← pow_add,
        Nat.add_sub_cancel' hp]
    have e2 : (Real.exp c * Real.exp ((a - c) / n) ^ p) ^ n =
        Real.exp a ^ p * Real.exp c ^ (n - p) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
        ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      rw [Nat.cast_sub hp]
      field_simp
      ring
    rw [e1, e2]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hA p) (pow_le_pow_left₀ hg hC _)
      (by positivity) (by positivity)
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega)).1 key

/-- The weight `(1+ρ_{·x})^j` through the chord coordinates:
`‖(1+ρ_{·x})^j R A e_x‖_{4,c} ≤ 16^j(‖RAe_x‖_{4,c} + ∑_i ‖R∂_i^jA e_x‖_{4,c})`. -/
private theorem pcol_weighted (hc : ∀ a, 0 < d.mass a) (hh : 0 < d.h)
    (A : Matrix (Site l) (Site l) ℂ) (x : Site l) (j : ℕ) (Bc B0 : ℝ)
    (hcoord : ∀ i : Fin 4,
      wNorm 4 d.mass ((Rmat d * derIter (chord (ellOf d) i) j A) *ᵥ Pi.single x 1) ≤ Bc)
    (h0 : wNorm 4 d.mass ((Rmat d * A) *ᵥ Pi.single x 1) ≤ B0) :
    wNorm 4 d.mass (fun a => ((1 + d.rho a x) ^ j : ℝ) * ((Rmat d * A) *ᵥ Pi.single x 1) a) ≤
      16 ^ j * (B0 + 4 * Bc) := by
  set ℓ := ellOf d with hℓdef
  have hℓ : 0 < ℓ := by rw [hℓdef, ellOf]; positivity
  set v := (Rmat d * A) *ᵥ Pi.single x 1 with hv
  set vi : Fin 4 → Site l → ℂ := fun i => (Rmat d * derIter (chord ℓ i) j A) *ᵥ Pi.single x 1
    with hvi
  have hrho : ∀ a, d.rho a x = (torusDist a x : ℝ) / ℓ := fun a => by
    rw [RespData.rho, hℓdef, ellOf, div_div_eq_mul_div, div_one]
  have hpt : ∀ a, ‖((1 + d.rho a x) ^ j : ℝ) * v a‖ ≤
      ‖(((16 : ℂ) ^ j) • ((fun b => ((‖v b‖ : ℝ) : ℂ)) +
        ∑ i, fun b => ((‖vi i b‖ : ℝ) : ℂ))) a‖ := by
    intro a
    have hρ0 : 0 ≤ d.rho a x := by rw [hrho]; positivity
    have hw := pcol_weight (d.rho a x) (fun i => |chord ℓ i a - chord ℓ i x|) hρ0
      (fun i => abs_nonneg _) (by
        rw [hrho]
        refine (pcol_chord_lower ℓ hℓ a x).trans ?_
        have := Real.pi_le_four
        have h0 : 0 ≤ ∑ i : Fin 4, |chord ℓ i a - chord ℓ i x| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        nlinarith) j
    have hvia : ∀ i, ‖vi i a‖ = |chord ℓ i a - chord ℓ i x| ^ j * ‖v a‖ := fun i => by
      simp only [hvi, hv]
      rw [pcol_Rcol, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have e : (((16 : ℂ) ^ j) • ((fun b => ((‖v b‖ : ℝ) : ℂ)) +
        ∑ i, fun b => ((‖vi i b‖ : ℝ) : ℂ))) a =
        (((16 ^ j * (‖v a‖ + ∑ i, ‖vi i a‖)) : ℝ) : ℂ) := by
      simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul]
      push_cast
      ring
    rw [e, Complex.norm_real, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    simp_rw [hvia]
    rw [← Finset.sum_mul]
    calc (1 + d.rho a x) ^ j * ‖v a‖ ≤ 16 ^ j * (1 + ∑ i, |chord ℓ i a - chord ℓ i x| ^ j) *
          ‖v a‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg _)
      _ = _ := by ring
  refine (pcol_w4_mono _ hc _ _ hpt).trans ?_
  rw [pcol_w4_smul _ hc, norm_pow, Complex.norm_ofNat]
  refine mul_le_mul_of_nonneg_left ((pcol_w4_add _ hc _ _).trans (add_le_add ?_ ?_))
    (by positivity)
  · rw [pcol_w4_congr _ _ v (fun b => by rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)])]
    exact h0
  · refine (pcol_w4_sum _ hc _ _).trans ?_
    have : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
        wNorm 4 d.mass (fun b => ((‖vi i b‖ : ℝ) : ℂ)) ≤ Bc := fun i _ => by
      rw [pcol_w4_congr _ _ (vi i) (fun b => by rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)])]
      exact hcoord i
    refine (Finset.sum_le_sum this).trans ?_
    simp

/-- The constants of (10.15): from the coordinate bounds
`‖R∂_i^jAe_x‖_{4,c} ≤ 2^{j²+2j}(1+S_j)^{j+1}√2 z + z` and `‖RAe_x‖_{4,c} ≤ (1+S_0)√2 z + z`,
`‖(1+ρ_{·x})^j RAe_x‖_{4,c} ≤ 16^j(4·2^{j²+2j+1}+7)(1+S_j)^{2j+6} z`. -/
private theorem pcol_final (hc : ∀ a, 0 < d.mass a) (hh : 0 < d.h)
    (A : Matrix (Site l) (Site l) ℂ) (x : Site l) (j : ℕ) (Sf : ℕ → ℝ) (hSmono : Monotone Sf)
    (hS1 : ∀ i, 1 ≤ Sf i) (z : ℝ) (hz : 0 ≤ z)
    (hcoord : ∀ i : Fin 4,
      wNorm 4 d.mass ((Rmat d * derIter (chord (ellOf d) i) j A) *ᵥ Pi.single x 1) ≤
        2 ^ (j ^ 2 + 2 * j) * (1 + Sf j) ^ (j + 1) * (Real.sqrt 2 * z) + z)
    (h0 : wNorm 4 d.mass ((Rmat d * A) *ᵥ Pi.single x 1) ≤ (1 + Sf 0) * (Real.sqrt 2 * z) + z) :
    wNorm 4 d.mass (fun a => ((1 + d.rho a x) ^ j : ℝ) * ((Rmat d * A) *ᵥ Pi.single x 1) a) ≤
      16 ^ j * (4 * 2 ^ (j ^ 2 + 2 * j + 1) + 7) * (1 + Sf j) ^ (2 * j + 6) * z := by
  refine (pcol_weighted d hc hh A x j _ _ hcoord h0).trans ?_
  set s := 1 + Sf j with hs
  have hs2 : 2 ≤ s := by linarith [hS1 j]
  have hs0 : 1 + Sf 0 ≤ s := by linarith [hSmono (Nat.zero_le j)]
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hsq : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hP : (1 : ℝ) ≤ 2 ^ (j ^ 2 + 2 * j) := one_le_pow₀ (by norm_num)
  have hsj : s ≤ s ^ (j + 1) := le_self_pow₀ (by linarith) (by omega)
  have hsj' : s ^ (j + 1) ≤ s ^ (2 * j + 6) := pow_le_pow_right₀ (by linarith) (by omega)
  have hs1 : 1 ≤ s ^ (j + 1) := one_le_pow₀ (by linarith)
  have e : (2 : ℝ) ^ (j ^ 2 + 2 * j + 1) = 2 * 2 ^ (j ^ 2 + 2 * j) := by rw [pow_succ]; ring
  rw [e]
  have hz1 : (1 + Sf 0) * (Real.sqrt 2 * z) ≤ s * (2 * z) :=
    mul_le_mul hs0 (mul_le_mul_of_nonneg_right h2 hz) (by positivity) (by linarith)
  have hz2 : 2 ^ (j ^ 2 + 2 * j) * s ^ (j + 1) * (Real.sqrt 2 * z) ≤
      2 ^ (j ^ 2 + 2 * j) * s ^ (j + 1) * (2 * z) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hz) (by positivity)
  have hz3 : (2 * s + 5) * z ≤ 7 * s ^ (2 * j + 6) * z :=
    mul_le_mul_of_nonneg_right (by nlinarith) hz
  have hz4 : 2 ^ (j ^ 2 + 2 * j) * s ^ (j + 1) * z ≤ 2 ^ (j ^ 2 + 2 * j) * s ^ (2 * j + 6) * z :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsj' (by positivity)) hz
  calc 16 ^ j * ((1 + Sf 0) * (Real.sqrt 2 * z) + z +
        4 * (2 ^ (j ^ 2 + 2 * j) * s ^ (j + 1) * (Real.sqrt 2 * z) + z)) ≤
      16 ^ j * ((4 * (2 * 2 ^ (j ^ 2 + 2 * j)) + 7) * s ^ (2 * j + 6) * z) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith
    _ = _ := by ring

private theorem pcol_op_mono {M : Matrix (Site l) (Site l) ℂ} {t t' : ℝ} (ht : 0 ≤ t)
    (htt : t ≤ t') (h : OpNormLe M t) : OpNormLe M t' := fun v =>
  (h v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht htt 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- `G = P⁻¹` with `P` invertible and `G^b ≠ 0` give the invertibility of `I + GΔ` and
`G⁻¹G = I`. -/
private theorem pcol_inv (P Δ : Matrix (Site l) (Site l) ℂ) (hP : IsUnit P.det)
    (hb : (P⁻¹⁻¹ + Δ)⁻¹ ≠ 0) : IsUnit (1 + P⁻¹ * Δ).det ∧ P⁻¹⁻¹ * P⁻¹ = 1 := by
  rw [Matrix.nonsing_inv_nonsing_inv P hP] at hb ⊢
  refine ⟨?_, Matrix.mul_nonsing_inv P hP⟩
  have hu : IsUnit (P + Δ).det := by
    by_contra h
    exact hb (Matrix.nonsing_inv_apply_not_isUnit _ h)
  have e : 1 + P⁻¹ * Δ = P⁻¹ * (P + Δ) := by
    rw [Matrix.mul_add, Matrix.nonsing_inv_mul P hP]
  rw [e, Matrix.det_mul]
  exact (Matrix.isUnit_nonsing_inv_det P hP).mul hu

end Entries

section Column

variable (d : RespData l) (Δ : Matrix (Site l) (Site l) ℂ) (w : Site l → ℝ) (S : Finset (Site l))

/-- The outside map from `S`: `‖R M v‖_{4,c} ≤ L³‖v‖₂` for `v` supported in `S`, from the
singleton bounds `‖R M e_z‖_{4,c} ≤ L²`. -/
private theorem pcol_outside {L : ℝ} (hL : 1 ≤ L) (hcard : (S.card : ℝ) ≤ L)
    (hc : ∀ a, 0 < d.mass a) (M : Matrix (Site l) (Site l) ℂ)
    (hsing : ∀ z, wNorm 4 d.mass ((Rmat d * M) *ᵥ Pi.single z 1) ≤ L * L)
    (v : Site l → ℂ) (hv : ∀ a, a ∉ S → v a = 0) :
    wNorm 4 d.mass ((Rmat d * M) *ᵥ v) ≤ L ^ 3 * Real.sqrt (l2sq v) := by
  have hvs : v = ∑ z ∈ S, v z • Pi.single z (1 : ℂ) := by
    ext a
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with ha
    · rfl
    · exact hv a ha
  have h1 : wNorm 4 d.mass ((Rmat d * M) *ᵥ v) ≤ ∑ z ∈ S, ‖v z‖ * (L * L) := by
    conv_lhs => rw [hvs]
    rw [mulVec_sum]
    refine (pcol_w4_sum _ hc _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [mulVec_smul, pcol_w4_smul _ hc]
    exact mul_le_mul_of_nonneg_left (hsing z) (norm_nonneg _)
  have h2 : ∑ z ∈ S, ‖v z‖ ≤ Real.sqrt (S.card : ℝ) * Real.sqrt (l2sq v) := by
    have := Real.sum_mul_le_sqrt_mul_sqrt S (fun _ => (1 : ℝ)) fun z => ‖v z‖
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at this
    refine this.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _
  have h3 : Real.sqrt (S.card : ℝ) ≤ L := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  rw [← Finset.sum_mul] at h1
  calc wNorm 4 d.mass ((Rmat d * M) *ᵥ v) ≤ (∑ z ∈ S, ‖v z‖) * (L * L) := h1
    _ ≤ (L * Real.sqrt (l2sq v)) * (L * L) := by
        refine mul_le_mul_of_nonneg_right (h2.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
    _ = L ^ 3 * Real.sqrt (l2sq v) := by ring

/-- The numerical form of the product part of the column:
`∑_p C(j,p) S_p 2^{(j−p)²}(2S_j)^{j−p} R ≤ 2^{j²+2j}(1+S_j)^{j+1} R`. -/
private theorem pcol_main_sum (j : ℕ) (Sf : ℕ → ℝ) (hSmono : Monotone Sf) (hS1 : ∀ i, 1 ≤ Sf i)
    (R : ℝ) (hR : 0 ≤ R) :
    ∑ p ∈ Finset.range (j + 1), ((j.choose p : ℕ) : ℝ) * (Sf p *
      (2 ^ ((j - p) ^ 2) * (2 * Sf j) ^ (j - p) * R)) ≤
      2 ^ (j ^ 2 + 2 * j) * (1 + Sf j) ^ (j + 1) * R := by
  have hSj := hS1 j
  have hterm : ∀ p ∈ Finset.range (j + 1), ((j.choose p : ℕ) : ℝ) * (Sf p *
      (2 ^ ((j - p) ^ 2) * (2 * Sf j) ^ (j - p) * R)) ≤
      ((j.choose p : ℕ) : ℝ) * (Sf j * (2 ^ (j ^ 2) * (2 * Sf j) ^ j * R)) := by
    intro p hp
    have hp' := Finset.mem_range.1 hp
    have h1 : Sf p ≤ Sf j := hSmono (by omega)
    have h0 : 0 ≤ Sf p := by linarith [hS1 p]
    have e1 : (2 : ℝ) ^ ((j - p) ^ 2) ≤ 2 ^ (j ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega) 2)
    have e2 : (2 * Sf j) ^ (j - p) ≤ (2 * Sf j) ^ j := pow_le_pow_right₀ (by linarith) (by omega)
    gcongr
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hC : ∑ p ∈ Finset.range (j + 1), ((j.choose p : ℕ) : ℝ) = 2 ^ j := by
    have := Nat.sum_range_choose j
    exact_mod_cast this
  rw [hC]
  have e : (2 : ℝ) ^ j * (Sf j * (2 ^ (j ^ 2) * (2 * Sf j) ^ j * R)) =
      2 ^ (j ^ 2 + 2 * j) * Sf j ^ (j + 1) * R := by
    rw [mul_pow]
    ring
  rw [e]
  gcongr
  · linarith

/-- The column of one coordinate (§10.2.2, the step to (10.15)):
`‖R ∂^j G^b e_x‖_{4,c} ≤ 2^{j²+2j}(1+S_j)^{j+1} R + L^{15m₀+19} Y^{m₀} κ` for `j ≤ m₀`. -/
private theorem pcol_coord (hinv : IsUnit (1 + d.G * Δ).det) (hGi : d.G⁻¹ * d.G = 1)
    (hΔH : Δᴴ = Δ) (hsupp : ∀ a b, (a ∉ S ∨ b ∉ S) → Δ a b = 0) {L Y κ reg Ys R : ℝ}
    (x : Site l) (m0 j : ℕ) (hj : j ≤ m0) (Sf : ℕ → ℝ) (hSmono : Monotone Sf)
    (hS1 : ∀ j, 1 ≤ Sf j) (hSL : Sf m0 ≤ L)
    (hL : 2 * 4 ^ m0 ≤ L) (hY : 1 ≤ Y) (hcard : (S.card : ℝ) + 1 ≤ L)
    (hSb : OpNormLe (sB d Δ) (L ^ 6)) (hΔe : ∀ r a b, ‖derIter w r Δ a b‖ ≤ L)
    (hκ : 0 ≤ κ) (hΔd : ∀ r, 1 ≤ r → ∀ a b, ‖derIter w r Δ a b‖ ≤ L * κ)
    (hGe : ∀ p ≤ m0, ∀ a b, ‖derIter w p d.G a b‖ ≤ L * Y ^ p)
    (hη : Real.sqrt (l2sq ((1 - sB d Δ * d.G) *ᵥ Pi.single x 1)) ≤ L ^ 6)
    (hreg : 0 ≤ reg) (hYs : 0 ≤ Ys)
    (hform : ∀ z : Site l → ℂ,
      (star (Δ *ᵥ z) ⬝ᵥ (d.G *ᵥ (Δ *ᵥ z))).im ≤ Ys * l2sq (Δ *ᵥ z))
    (hε : reg * (Ys + reg) * (L ^ 6) ^ 2 ≤ 2) (hR : 0 ≤ R)
    (hηB : bNorm d reg ((1 - sB d Δ * d.G) *ᵥ Pi.single x 1) ≤ R)
    (hpair : ∀ p, 1 ≤ p → p ≤ m0 → ∀ ξ ∈ srcSpace Δ x, ∀ ζ ∈ srcSpace Δ x,
      ‖star ζ ⬝ᵥ (derIter w p d.G *ᵥ ξ)‖ ≤ Sf p * bNorm d reg ξ * bNorm d reg ζ)
    (hc : ∀ a, 0 < d.mass a)
    (hsrc : ∀ p ≤ m0, ∀ ξ ∈ srcSpace Δ x,
      wNorm 4 d.mass ((Rmat d * derIter w p d.G) *ᵥ ξ) ≤ Sf p * bNorm d reg ξ)
    (hsing : ∀ z, ∀ p ≤ m0,
      wNorm 4 d.mass ((Rmat d * derIter w p d.G) *ᵥ Pi.single z 1) ≤
        Sf p * bNorm d reg (Pi.single z 1))
    (hsingB : ∀ z, bNorm d reg (Pi.single z 1) ≤ L) :
    wNorm 4 d.mass ((Rmat d * derIter w j (gB d Δ)) *ᵥ Pi.single x 1) ≤
      2 ^ (j ^ 2 + 2 * j) * (1 + Sf j) ^ (j + 1) * R + L ^ (15 * m0 + 19) * Y ^ m0 * κ := by
  have h4 : (1 : ℝ) ≤ 4 ^ m0 := one_le_pow₀ (by norm_num)
  have hL1 : 1 ≤ L := by linarith
  have hY0 : 0 < Y := by linarith
  have hD := pcol_decomp d Δ w S hinv hΔH hsupp x m0 j hj Sf hSmono hS1 hL hY hcard hSb hΔe hκ
    hΔd hGe hη hreg hYs hform hε hR hηB hpair
  choose! βf δf hP using hD
  have hexp : derIter w j (gB d Δ) = ∑ p ∈ Finset.range (j + 1), ((j.choose p : ℕ) : ℂ) •
      (derIter w p d.G * derIter w (j - p) (1 - sB d Δ * d.G)) := by
    rw [pcol_gB_eq d Δ hinv hGi, pcol_der_mul]
  have hvec : (Rmat d * derIter w j (gB d Δ)) *ᵥ Pi.single x 1 =
      ∑ p ∈ Finset.range (j + 1), ((j.choose p : ℕ) : ℂ) •
        ((Rmat d * derIter w p d.G) *ᵥ (βf (j - p) + δf (j - p))) := by
    rw [hexp, Matrix.mul_sum, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.mem_range.1 hp
    rw [Matrix.mul_smul, Matrix.smul_mulVec, ← mul_assoc, ← mulVec_mulVec,
      (hP (j - p) (by omega)).1]
  rw [hvec]
  have hterm : ∀ p ∈ Finset.range (j + 1), wNorm 4 d.mass (((j.choose p : ℕ) : ℂ) •
      ((Rmat d * derIter w p d.G) *ᵥ (βf (j - p) + δf (j - p)))) ≤
      ((j.choose p : ℕ) : ℝ) * (Sf p * (2 ^ ((j - p) ^ 2) * (2 * Sf j) ^ (j - p) * R)) +
      ((j.choose p : ℕ) : ℝ) * (L ^ 3 * (L ^ (15 * (m0 + 1)) * Y ^ m0 * κ)) := by
    intro p hp
    have hp' := Finset.mem_range.1 hp
    obtain ⟨-, hβs, hβb, hδs, hδb⟩ := hP (j - p) (by omega)
    rw [pcol_w4_smul _ hc, Complex.norm_natCast, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [mulVec_add]
    refine (pcol_w4_add _ hc _ _).trans (add_le_add ?_ ?_)
    · refine (hsrc p (by omega) _ hβs).trans ?_
      exact mul_le_mul_of_nonneg_left hβb (by linarith [hS1 p])
    · have hSp : Sf p ≤ L := (hSmono (by omega : p ≤ m0)).trans hSL
      have hout := pcol_outside d S hL1 (by linarith) hc (derIter w p d.G)
        (fun z => (hsing z p (by omega)).trans (mul_le_mul hSp (hsingB z)
          (Real.sqrt_nonneg _) (by linarith))) (δf (j - p)) hδs
      refine hout.trans (mul_le_mul_of_nonneg_left (hδb.trans ?_) (by positivity))
      rw [div_le_iff₀ hY0]
      have e1 : L ^ (15 * (j - p + 1)) ≤ L ^ (15 * (m0 + 1)) := pow_le_pow_right₀ hL1 (by omega)
      have e2 : Y ^ (j - p) ≤ Y ^ m0 * Y := by
        calc Y ^ (j - p) ≤ Y ^ m0 := pow_le_pow_right₀ hY (by omega)
          _ ≤ Y ^ m0 * Y := le_mul_of_one_le_right (by positivity) hY
      calc L ^ (15 * (j - p + 1)) * Y ^ (j - p) * κ ≤ L ^ (15 * (m0 + 1)) * (Y ^ m0 * Y) * κ := by
            gcongr
        _ = _ := by ring
  refine (pcol_w4_sum _ hc _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_add_distrib]
  refine add_le_add (pcol_main_sum j Sf hSmono hS1 R hR) ?_
  rw [← Finset.sum_mul]
  have hC : ∑ p ∈ Finset.range (j + 1), ((j.choose p : ℕ) : ℝ) = 2 ^ j := by
    have := Nat.sum_range_choose j
    exact_mod_cast this
  rw [hC]
  have h2j : (2 : ℝ) ^ j ≤ L := by
    have e : (2 : ℝ) ^ j ≤ 4 ^ m0 :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 4) j).trans
        (pow_le_pow_right₀ (by norm_num) hj)
    linarith
  calc (2 : ℝ) ^ j * (L ^ 3 * (L ^ (15 * (m0 + 1)) * Y ^ m0 * κ)) ≤
        L * (L ^ 3 * (L ^ (15 * (m0 + 1)) * Y ^ m0 * κ)) :=
        mul_le_mul_of_nonneg_right h2j (by positivity)
    _ = L ^ (15 * m0 + 19) * Y ^ m0 * κ := by ring

end Column

section Assembly

/-- The parameter rows of (10.15) at a return time `T ≥ C_log log(e𝔪)` (§10.2.1, §10.2.2), with
`L = e^{τT}`, `K = 𝔪^{C_pol}`, `m₀ = k + 10`: the scattering cap, the room `2e^{αT} ≤ L`,
`2·4^{m₀} + S_{m₀} ≤ L`, the entry row, the Ward row `e^{−bT}L^{12} ≤ e^{−2τT}` and the
error row `L^{15m₀+19}e^{T/4+αT}e^{αT−T/2} ≤ e^{−τT}`. -/
private theorem pcol_num (k : ℕ) (S : ℕ → ℝ) (hS1 : ∀ j, 1 ≤ S j) (b τ α Cpol m T Clog : ℝ)
    (hb2 : b ≤ 1 / 200) (hτ : 0 < τ)
    (hτ' : τ ≤ min (b / 200) (1 / (1000 * ((k : ℝ) + 15)))) (hα : 0 < α) (hατ : α ≤ τ / 100)
    (hCpol : 0 < Cpol) (hm1 : 1 ≤ m)
    (hC1 : Cpol / α ≤ Clog) (hC2 : 71 / (100 * τ) ≤ Clog)
    (hC3 : |Real.log (4 * S (k + 10) ^ 4)| / (6 * α) ≤ Clog)
    (hC4 : (Real.log (2 * 4 ^ (k + 10) + S (k + 10) + 2) + 1) / τ ≤ Clog)
    (hT : Clog * Real.log (Real.exp 1 * m) ≤ T) :
    0 < T ∧ 1 ≤ m ^ Cpol ∧ m ^ Cpol ≤ Real.exp (α * T) ∧
      m ^ Cpol + (m ^ Cpol) ^ 2 * Real.exp (5 * τ * T) ≤ Real.exp (τ * T) ^ 6 ∧
      2 * Real.exp (α * T) ≤ Real.exp (τ * T) ∧
      2 * 4 ^ (k + 10) + S (k + 10) ≤ Real.exp (τ * T) ∧
      Real.log (4 * S (k + 10) ^ 4) ≤ 6 * α * T ∧ 0 ≤ α * T ∧ α * T ≤ T / 2 ∧
      Real.exp (-(b * T)) ≤ 1 ∧
      Real.exp (-(b * T)) * (Real.exp (τ * T) ^ 6) ^ 2 ≤ Real.exp (-(2 * τ * T)) ∧
      Real.exp (-(b * T)) * (Real.exp (τ * T) ^ 6) ^ 2 *
        (2 * Real.exp (α * T) * Real.exp (α * T)) ≤ 2 ∧
      Real.exp (τ * T) ^ (15 * (k + 10) + 19) * Real.exp (T / 4 + α * T) *
        (Real.exp (α * T) / Real.exp (T / 2)) ≤ Real.sqrt (Real.exp (-(2 * τ * T))) := by
  set n0 := k + 10 with hn0
  set A0 := Real.log (2 * 4 ^ n0 + S n0 + 2) + 1 with hA0
  have hCpos : 0 < Clog := lt_of_lt_of_le (by positivity) hC2
  have hmpos : 0 < m := by linarith
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hle : Real.log (Real.exp 1 * m) = 1 + Real.log m := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hmpos.ne', Real.log_exp]
  have hT' := hT
  rw [hle] at hT'
  have hTC : Clog ≤ T := by nlinarith
  have hT0 : 0 < T := lt_of_lt_of_le hCpos hTC
  have hτT : A0 ≤ τ * T := by
    have := hC4.trans hTC
    rw [div_le_iff₀ hτ] at this
    linarith
  have hαT : Real.log (4 * S n0 ^ 4) ≤ 6 * α * T := by
    have := hC3.trans hTC
    rw [div_le_iff₀ (by positivity)] at this
    linarith [le_abs_self (Real.log (4 * S n0 ^ 4))]
  have hτ1 : τ ≤ 1 / (1000 * ((k : ℝ) + 15)) := hτ'.trans (min_le_right _ _)
  have hτb : τ ≤ b / 200 := hτ'.trans (min_le_left _ _)
  have hαle : α * T ≤ τ * T / 100 := by nlinarith
  have hτTT : τ * T ≤ T := mul_le_of_le_one_left hT0.le (by linarith)
  have hbT : 200 * (τ * T) ≤ b * T := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hT0.le
  have hτT0 : 0 ≤ τ * T := by positivity
  have hαT0 : 0 ≤ α * T := by positivity
  have hK1 : 1 ≤ m ^ Cpol := Real.one_le_rpow hm1 hCpol.le
  have hKα : m ^ Cpol ≤ Real.exp (α * T) := by
    rw [Real.rpow_def_of_pos hmpos]
    refine Real.exp_le_exp.2 ?_
    have hCα : Cpol ≤ α * Clog := by
      rw [div_le_iff₀ hα] at hC1
      linarith
    have h1 : Cpol * Real.log m ≤ α * Clog * Real.log m :=
      mul_le_mul_of_nonneg_right hCα hlogm
    have h3 : α * (Clog * (1 + Real.log m)) ≤ α * T := mul_le_mul_of_nonneg_left hT' hα.le
    nlinarith [mul_pos hα hCpos]
  have hcapK := scatter_capRow Cpol τ α Clog m T hτ hα hατ hCpol.le hm1 hC1 hC2 hT
  have hL6 : Real.exp (6 * τ * T) = Real.exp (τ * T) ^ 6 := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [hL6] at hcapK
  have hLbig : 2 * 4 ^ n0 + S n0 + 2 ≤ Real.exp (τ * T) := by
    have hpos : 0 < 2 * 4 ^ n0 + S n0 + 2 := by
      have h1 := hS1 n0
      have h2 : (0 : ℝ) < 4 ^ n0 := by positivity
      linarith
    calc 2 * 4 ^ n0 + S n0 + 2 = Real.exp (Real.log (2 * 4 ^ n0 + S n0 + 2)) :=
          (Real.exp_log hpos).symm
      _ ≤ Real.exp (τ * T) := Real.exp_le_exp.2 (by linarith)
  have hA1 : 1 ≤ A0 := by
    have h1 := hS1 n0
    have h2 : (1 : ℝ) ≤ 4 ^ n0 := one_le_pow₀ (by norm_num)
    have : 0 ≤ Real.log (2 * 4 ^ n0 + S n0 + 2) := Real.log_nonneg (by linarith)
    linarith
  have h2α : 2 * Real.exp (α * T) ≤ Real.exp (τ * T) := by
    have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have h2 : (2 : ℝ) ≤ Real.exp (τ * T - α * T) := by
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp (τ * T - α * T) := Real.exp_le_exp.2 (by norm_num at hl2 ⊢; linarith)
    calc 2 * Real.exp (α * T) ≤ Real.exp (τ * T - α * T) * Real.exp (α * T) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (τ * T) := by rw [← Real.exp_add]; congr 1; ring
  have hL12 : Real.exp (-(b * T)) * (Real.exp (τ * T) ^ 6) ^ 2 ≤ Real.exp (-(2 * τ * T)) := by
    rw [← pow_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast
    linarith
  have hε : Real.exp (-(b * T)) * (Real.exp (τ * T) ^ 6) ^ 2 *
      (2 * Real.exp (α * T) * Real.exp (α * T)) ≤ 2 := by
    rw [← pow_mul, ← Real.exp_natCast_mul]
    have e : Real.exp (-(b * T)) * Real.exp (((6 * 2 : ℕ) : ℝ) * (τ * T)) *
        (2 * Real.exp (α * T) * Real.exp (α * T)) =
        2 * Real.exp (-(b * T) + ((6 * 2 : ℕ) : ℝ) * (τ * T) + α * T + α * T) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add]
      ring
    rw [e]
    have : Real.exp (-(b * T) + ((6 * 2 : ℕ) : ℝ) * (τ * T) + α * T + α * T) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      push_cast
      linarith
    linarith
  have herr : Real.exp (τ * T) ^ (15 * n0 + 19) * Real.exp (T / 4 + α * T) *
      (Real.exp (α * T) / Real.exp (T / 2)) ≤ Real.sqrt (Real.exp (-(2 * τ * T))) := by
    have e2 : Real.exp (-(2 * τ * T)) = Real.exp (-(τ * T)) ^ 2 := by
      rw [sq, ← Real.exp_add]
      ring_nf
    rw [e2, Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_natCast_mul, ← Real.exp_sub,
      ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hk' : ((15 * n0 + 19 : ℕ) : ℝ) * (τ * T) + τ * T ≤ T / 8 := by
      have hc : ((15 * n0 + 19 : ℕ) : ℝ) = 15 * ((k : ℝ) + 10) + 19 := by
        rw [hn0]
        push_cast
        ring
      rw [hc]
      have h1 : τ * (1000 * ((k : ℝ) + 15)) ≤ 1 := by
        rw [le_div_iff₀ (by positivity)] at hτ1
        exact hτ1
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h2 : (15 * ((k : ℝ) + 10) + 19 + 1) * (τ * T) ≤ (125 * ((k : ℝ) + 15)) * (τ * T) :=
        mul_le_mul_of_nonneg_right (by linarith) hτT0
      have h3 : (125 * ((k : ℝ) + 15)) * (τ * T) = τ * (1000 * ((k : ℝ) + 15)) * T / 8 := by ring
      have h4 : τ * (1000 * ((k : ℝ) + 15)) * T ≤ 1 * T := mul_le_mul_of_nonneg_right h1 hT0.le
      linarith
    linarith
  exact ⟨hT0, hK1, hKα, hcapK, h2α, by linarith, hαT, hαT0, by linarith,
    Real.exp_le_one_iff.2 (by linarith), hL12, hε, herr⟩

/-- The compressed entries of `G_p = ∂_i^pG` (§10.2.2): `|(G_p)_{ab}| ≤ L Y^p` for `p ≤ m₀`,
`Y = e^{(T/4+αT)/m₀}`, from the source bound on `e_b` at order `m₀` and `|G_{ab}| ≤ e^{αT}`. -/
private theorem pcol_Gent (d : RespData l) (Δz : Site l → Matrix (Site l) (Site l) ℂ) (n0 : ℕ)
    (hn1 : 1 ≤ n0) (S : ℕ → ℝ) (hS1 : ∀ j, 1 ≤ S j) (T α reg L : ℝ) (hm : 0 < d.m)
    (hβ : 0 < d.β) (hmβ : d.m * d.β = Real.exp (-T)) (hy : ∀ a, 0 < d.y a)
    (hyα : ∀ a, d.y a ≤ Real.exp (α * T)) (hGα : ∀ a b, ‖d.G a b‖ ≤ Real.exp (α * T))
    (hνG : ∀ a, (d.G a a).im = d.y a) (hreg0 : 0 ≤ reg) (hregα : reg ≤ Real.exp (α * T))
    (hαT : Real.log (4 * S n0 ^ 4) ≤ 6 * α * T) (hαL : Real.exp (α * T) ≤ L)
    (hsrc : ∀ z, SourceBoundOn d (srcSpace (Δz z) z) reg n0 S) (i : Fin 4) :
    ∀ p ≤ n0, ∀ a b, ‖derIter (chord (ellOf d) i) p d.G a b‖ ≤
      L * Real.exp ((T / 4 + α * T) / n0) ^ p := by
  have hbsing : ∀ z, bNorm d reg (Pi.single z 1) = Real.sqrt (d.y z + reg) := fun z => by
    rw [bNorm, pcol_bsq_single, hνG]
  have hS0 : 0 < S n0 := lt_of_lt_of_le one_pos (hS1 n0)
  have hGtop : ∀ a b, ‖derIter (chord (ellOf d) i) n0 d.G a b‖ ≤ Real.exp (T / 4 + 2 * α * T) := by
    intro a b
    have hs := le_trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
      (((hsrc b) i (Pi.single b 1) ⟨0, 1, by simp⟩).1 n0 le_rfl d.G (Set.mem_insert _ _))
    have h1 := pcol_entry_w4 d hm hβ hy (derIter (chord (ellOf d) i) n0 d.G) b _ hs a
    rw [hbsing, hmβ, mul_pow, show Real.sqrt (d.y b + reg) ^ 4 =
      (Real.sqrt (d.y b + reg) ^ 2) ^ 2 by ring, Real.sq_sqrt (by linarith [hy b])] at h1
    have h4 : ‖derIter (chord (ellOf d) i) n0 d.G a b‖ ^ 4 ≤
        Real.exp T * S n0 ^ 4 * (d.y b + reg) ^ 2 := by
      have e : ‖derIter (chord (ellOf d) i) n0 d.G a b‖ ^ 4 =
          Real.exp T * (Real.exp (-T) * ‖derIter (chord (ellOf d) i) n0 d.G a b‖ ^ 4) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rw [e, mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    exact column_entryRow _ (S n0) α T (d.y b) reg (norm_nonneg _) hS0 (hy b).le (hyα b) hreg0
      hregα h4 hαT
  intro p hp a b
  have htop := hGtop a b
  rw [pcol_der_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] at htop ⊢
  have h := pcol_interp _ _ _ _ n0 p hn1 hp (abs_nonneg _) (norm_nonneg _) htop (hGα a b)
  have e : (T / 4 + 2 * α * T - α * T) / (n0 : ℝ) = (T / 4 + α * T) / n0 := by ring
  rw [e] at h
  exact h.trans (mul_le_mul_of_nonneg_right hαL (by positivity))

/-- The entries of `∂_i^rΔ` (§10.2.2, the chord is `ℓ⁻¹`-Lipschitz): at most `L`, and at most
`Lκ'` for `r ≥ 1`, `κ' = K/ℓ ≤ 1`, on a patch of range `K` with `‖Δ‖ ≤ t ≤ K ≤ L`. -/
private theorem pcol_Dent (Δ : Matrix (Site l) (Site l) ℂ) (K t ℓ L : ℝ) (hℓ : 0 < ℓ)
    (ht0 : 0 ≤ t) (htop : OpNormLe Δ t) (htK : t ≤ K) (hhop : HopRange Δ K)
    (hκ'1 : K / ℓ ≤ 1) (hKL : K ≤ L) (i : Fin 4) :
    (∀ r a b, ‖derIter (chord ℓ i) r Δ a b‖ ≤ L) ∧
      ∀ r, 1 ≤ r → ∀ a b, ‖derIter (chord ℓ i) r Δ a b‖ ≤ L * (K / ℓ) := by
  have hK0 : 0 ≤ K := ht0.trans htK
  have hκ'0 : 0 ≤ K / ℓ := by positivity
  have hΔd' : ∀ (r : ℕ) (a b : Site l), ‖derIter (chord ℓ i) r Δ a b‖ ≤ (K / ℓ) ^ r * K := by
    intro r a b
    rw [pcol_der_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    by_cases hz : Δ a b = 0
    · rw [hz, norm_zero, mul_zero]
      positivity
    · have hd : (torusDist a b : ℝ) ≤ K := by
        by_contra h
        exact hz (hhop.1 a b (not_le.1 h))
      have hu : |chord ℓ i a - chord ℓ i b| ≤ K / ℓ :=
        (pcol_chord_lip ℓ hℓ i a b).trans (div_le_div_of_nonneg_right hd hℓ.le)
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu r)
        ((pcol_entry_op ht0 htop a b).trans htK) (norm_nonneg _) (by positivity)
  refine ⟨fun r a b => (hΔd' r a b).trans ?_, fun r hr a b => (hΔd' r a b).trans ?_⟩
  · calc (K / ℓ) ^ r * K ≤ 1 * K := mul_le_mul_of_nonneg_right (pow_le_one₀ hκ'0 hκ'1) hK0
      _ ≤ L := by rw [one_mul]; exact hKL
  · calc (K / ℓ) ^ r * K ≤ (K / ℓ) * L :=
          mul_le_mul (pow_le_of_le_one hκ'0 hκ'1 (by omega)) hKL hK0 hκ'0
      _ = L * (K / ℓ) := mul_comm _ _

/-- (10.15) at one site from the unpacked hypotheses of §10.2.1 and the parameter rows of
`pcol_num`: `‖(1+ρ_{·x})^j R G^b e_x‖_{4,c} ≤ 16^j(4·2^{j²+2j+1}+7)(1+S_j)^{2j+6}√(y^b_x)` for
`j ≤ m₀`. -/
private theorem pcol_core {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} (d : RespData l)
    (Δz : Site l → Matrix (Site l) (Site l) ℂ) (Sx : Finset (Site l)) (x : Site l)
    (n0 j : ℕ) (hn1 : 1 ≤ n0) (hj : j ≤ n0) (S : ℕ → ℝ) (hSmono : Monotone S)
    (hS1 : ∀ j, 1 ≤ S j) (T α K L reg tHi tLo : ℝ)
    (hm1 : 1 ≤ d.m) (hβ : d.β = Real.exp (-T) / d.m)
    (hHs : RealSym H) (hroot : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (hcap : ∀ x x' z, ‖d.ν x‖ + 1 / d.y x + ‖d.G x' z‖ ≤ Real.exp (α * T))
    (hpatch : IsPatch (Δz x) Sx K) (hhop : HopRange (Δz x) K)
    (hsrc : ∀ z, SourceBoundOn d (srcSpace (Δz z) z) reg n0 S)
    (htest : InverseTests d (Δz x) Sx x tHi tLo)
    (hK1 : 1 ≤ K) (hKα : K ≤ Real.exp (α * T)) (htHi : 0 ≤ tHi) (htLo : 0 < tLo)
    (hcapK : K + K ^ 2 * tHi ≤ L ^ 6) (h2α : 2 * Real.exp (α * T) ≤ L)
    (hLbig : 2 * 4 ^ n0 + S n0 ≤ L) (hαT : Real.log (4 * S n0 ^ 4) ≤ 6 * α * T)
    (hαT0 : 0 ≤ α * T) (hαhalf : α * T ≤ T / 2) (hreg0 : 0 ≤ reg) (hreg1 : reg ≤ 1)
    (hL12 : reg * (L ^ 6) ^ 2 ≤ tLo)
    (hε : reg * (L ^ 6) ^ 2 * (2 * Real.exp (α * T) * Real.exp (α * T)) ≤ 2)
    (herr : L ^ (15 * n0 + 19) * Real.exp (T / 4 + α * T) *
        (Real.exp (α * T) / Real.exp (T / 2)) ≤ Real.sqrt tLo) :
    wNorm 4 d.mass (fun a => ((1 + d.rho a x) ^ j : ℝ) *
        ((Rmat d * gB d (Δz x)) *ᵥ Pi.single x 1) a) ≤
      16 ^ j * (4 * 2 ^ (j ^ 2 + 2 * j + 1) + 7) * (1 + S j) ^ (2 * j + 6) *
        Real.sqrt (gB d (Δz x) x x).im := by
  obtain ⟨hsupp, hΔrs, t, ht0, htop, hSt⟩ := hpatch
  obtain ⟨htest1, hlo⟩ := htest
  set Δ := Δz x with hΔdef
  -- the data
  have hmpos : 0 < d.m := by linarith
  have hy : ∀ a, 0 < d.y a := hroot.2.2
  have hyα : ∀ a, d.y a ≤ Real.exp (α * T) := fun a => by
    have h := hcap a a a
    have h1 : d.y a ≤ ‖d.ν a‖ := Complex.im_le_norm _
    have h2 : 0 ≤ 1 / d.y a := (one_div_pos.2 (hy a)).le
    linarith [norm_nonneg (d.G a a)]
  have hGα : ∀ a b, ‖d.G a b‖ ≤ Real.exp (α * T) := fun a b => by
    have h := hcap a a b
    have h2 : 0 ≤ 1 / d.y a := (one_div_pos.2 (hy a)).le
    linarith [norm_nonneg (d.ν a)]
  have hνG : ∀ a, (d.G a a).im = d.y a := fun a => by
    rw [RespData.y, hroot.2.1 a, hG]
  have hβpos : 0 < d.β := by rw [hβ]; positivity
  have hmβ : d.m * d.β = Real.exp (-T) := by rw [hβ]; field_simp
  have hh : 0 < d.h := by rw [RespData.h]; positivity
  have hcm : ∀ a, 0 < d.mass a := fun a => by
    unfold RespData.mass
    have := hy a
    positivity
  have hαpos : 1 ≤ Real.exp (α * T) := Real.one_le_exp hαT0
  have hL1 : 1 ≤ L := by linarith
  have hKL : K ≤ L := by linarith
  set ℓ := ellOf d with hℓdef
  have hℓeq : ℓ = d.m * Real.exp (T / 2) := by
    rw [hℓdef, ellOf_eq_ellAt d T hmpos hβ, ellAt]
  have hℓpos : 0 < ℓ := by rw [hℓeq]; positivity
  have hκ'0 : 0 ≤ K / ℓ := by positivity
  have hκ'e : K / ℓ ≤ Real.exp (α * T) / Real.exp (T / 2) := by
    rw [hℓeq]
    calc K / (d.m * Real.exp (T / 2)) ≤ K / (1 * Real.exp (T / 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right hm1 (by positivity))
      _ ≤ Real.exp (α * T) / Real.exp (T / 2) := by
          rw [one_mul]
          exact div_le_div_of_nonneg_right hKα (by positivity)
  have hκ'1 : K / ℓ ≤ 1 := by
    refine hκ'e.trans ?_
    rw [div_le_one (Real.exp_pos _)]
    exact Real.exp_le_exp.2 hαhalf
  -- the patch
  set yb := (gB d Δ x x).im with hybdef
  have hyb0 : 0 < yb := lt_of_lt_of_le htLo hlo
  have hgB0 : gB d Δ ≠ 0 := fun h => by
    rw [hybdef, h] at hyb0
    simp at hyb0
  obtain ⟨hinv, hGi⟩ : IsUnit (1 + d.G * Δ).det ∧ d.G⁻¹ * d.G = 1 := by
    rw [hG]
    refine pcol_inv _ Δ hroot.1 ?_
    rw [← hG]
    exact hgB0
  have hΔH : Δᴴ = Δ := hΔrs.1
  have htK : t ≤ K := by linarith [(Nat.cast_nonneg Sx.card : (0 : ℝ) ≤ Sx.card)]
  have hcardK : (Sx.card : ℝ) ≤ K := by linarith
  have hΔK : OpNormLe Δ K := pcol_op_mono ht0 htK htop
  obtain ⟨hSb0, hη0, hform⟩ := scatter_bounds d x hHs hβpos hroot hG
    ⟨hsupp, hΔrs, t, ht0, htop, hSt⟩ hΔK (by linarith) htHi hinv htest1
  have hSb : OpNormLe (sB d Δ) (L ^ 6) := pcol_op_mono (by positivity) hcapK hSb0
  have hcard : (Sx.card : ℝ) + 1 ≤ L := by linarith
  have hL2 : 2 * 4 ^ n0 ≤ L := by linarith [hS1 n0]
  have hSL : S n0 ≤ L := by
    have : (0 : ℝ) ≤ 4 ^ n0 := by positivity
    linarith
  -- the free column `η_x`
  obtain ⟨hηeq, hηsq⟩ := pcol_eta d Δ hinv hGi hΔH reg x
  have hKt : 1 + K * tHi ≤ L ^ 6 := by
    have : K * tHi ≤ K ^ 2 * tHi :=
      mul_le_mul_of_nonneg_right (by rw [sq]; exact le_mul_of_one_le_left (by linarith) hK1) htHi
    linarith
  have hη : Real.sqrt (l2sq ((1 - sB d Δ * d.G) *ᵥ Pi.single x 1)) ≤ L ^ 6 := by
    rw [hηeq]
    refine (Real.sqrt_le_sqrt hη0).trans ?_
    rw [Real.sqrt_sq (by positivity)]
    exact hKt
  have hηB : bNorm d reg ((1 - sB d Δ * d.G) *ᵥ Pi.single x 1) ≤ Real.sqrt 2 * Real.sqrt yb := by
    rw [bNorm, hηsq, ← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    have h1 : l2sq ((1 - sB d Δ * d.G) *ᵥ Pi.single x 1) ≤ (L ^ 6) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hη 2
      rwa [Real.sq_sqrt (pcol_l2_nonneg _)] at h
    have h2 : reg * l2sq ((1 - sB d Δ * d.G) *ᵥ Pi.single x 1) ≤ yb :=
      (mul_le_mul_of_nonneg_left h1 hreg0).trans (hL12.trans hlo)
    rw [← hybdef]
    linarith
  set Ys := ∑ z ∈ Sx, d.y z with hYsdef
  have hYs : 0 ≤ Ys := Finset.sum_nonneg fun z _ => (hy z).le
  have hε' : reg * (Ys + reg) * (L ^ 6) ^ 2 ≤ 2 := by
    have hYs1 : Ys ≤ Real.exp (α * T) * Real.exp (α * T) := by
      calc Ys ≤ ∑ z ∈ Sx, Real.exp (α * T) := Finset.sum_le_sum fun z _ => hyα z
        _ = Sx.card * Real.exp (α * T) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Real.exp (α * T) * Real.exp (α * T) :=
            mul_le_mul_of_nonneg_right (hcardK.trans hKα) (by positivity)
    have h1 : Ys + reg ≤ 2 * Real.exp (α * T) * Real.exp (α * T) := by
      have : 1 ≤ Real.exp (α * T) * Real.exp (α * T) := one_le_mul_of_one_le_of_one_le hαpos hαpos
      linarith
    calc reg * (Ys + reg) * (L ^ 6) ^ 2 = reg * (L ^ 6) ^ 2 * (Ys + reg) := by ring
      _ ≤ reg * (L ^ 6) ^ 2 * (2 * Real.exp (α * T) * Real.exp (α * T)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 2 := hε
  -- the sources
  have hbsing : ∀ z, bNorm d reg (Pi.single z 1) = Real.sqrt (d.y z + reg) := fun z => by
    rw [bNorm, pcol_bsq_single, hνG]
  have hsingB : ∀ z, bNorm d reg (Pi.single z 1) ≤ L := fun z => by
    rw [hbsing]
    have h1 : d.y z + reg ≤ L ^ 2 := by
      have : L ≤ L ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hL1
      linarith [hyα z]
    calc Real.sqrt (d.y z + reg) ≤ Real.sqrt (L ^ 2) := Real.sqrt_le_sqrt h1
      _ = L := Real.sqrt_sq (by linarith)
  have hsing : ∀ (i : Fin 4) (z : Site l), ∀ p ≤ n0,
      wNorm 4 d.mass ((Rmat d * derIter (chord ℓ i) p d.G) *ᵥ Pi.single z 1) ≤
        S p * bNorm d reg (Pi.single z 1) := fun i z p hp =>
    le_trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
      (((hsrc z) i _ ⟨0, 1, by simp⟩).1 p hp d.G (Set.mem_insert _ _))
  have hsrcx : ∀ (i : Fin 4), ∀ p ≤ n0, ∀ ξ ∈ srcSpace Δ x,
      wNorm 4 d.mass ((Rmat d * derIter (chord ℓ i) p d.G) *ᵥ ξ) ≤ S p * bNorm d reg ξ :=
    fun i p hp ξ hξ => le_trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
      (((hsrc x) i ξ hξ).1 p hp d.G (Set.mem_insert _ _))
  have hpair : ∀ (i : Fin 4) (p : ℕ), 1 ≤ p → p ≤ n0 → ∀ ξ ∈ srcSpace Δ x, ∀ ζ ∈ srcSpace Δ x,
      ‖star ζ ⬝ᵥ (derIter (chord ℓ i) p d.G *ᵥ ξ)‖ ≤ S p * bNorm d reg ξ * bNorm d reg ζ :=
    fun i p hp1 hp ξ hξ ζ hζ => ((hsrc x) i ξ hξ).2 p hp1 hp ζ hζ
  -- the coordinates
  set Y := Real.exp ((T / 4 + α * T) / n0) with hYdef
  have hY1 : 1 ≤ Y := Real.one_le_exp (div_nonneg (by linarith) (Nat.cast_nonneg _))
  have hGe := pcol_Gent d Δz n0 hn1 S hS1 T α reg L hmpos hβpos hmβ hy hyα hGα hνG hreg0
    (hreg1.trans hαpos) hαT (by linarith) hsrc
  have hR : 0 ≤ Real.sqrt 2 * Real.sqrt yb := by positivity
  have hcoord : ∀ (i : Fin 4), ∀ j' ≤ n0,
      wNorm 4 d.mass ((Rmat d * derIter (chord ℓ i) j' (gB d Δ)) *ᵥ Pi.single x 1) ≤
        2 ^ (j' ^ 2 + 2 * j') * (1 + S j') ^ (j' + 1) * (Real.sqrt 2 * Real.sqrt yb) +
          L ^ (15 * n0 + 19) * Y ^ n0 * (K / ℓ) := fun i j' hj' =>
    pcol_coord d Δ (chord ℓ i) Sx hinv hGi hΔH hsupp x n0 j' hj' S hSmono hS1 hSL hL2 hY1 hcard
      hSb (pcol_Dent Δ K t ℓ L hℓpos ht0 htop htK hhop hκ'1 hKL i).1 hκ'0
      (pcol_Dent Δ K t ℓ L hℓpos ht0 htop htK hhop hκ'1 hKL i).2 (hGe i) hη hreg0 hYs hform hε'
      hR hηB (hpair i) hcm (hsrcx i) (hsing i) hsingB
  have hYn : Y ^ n0 = Real.exp (T / 4 + α * T) := by
    rw [hYdef, ← Real.exp_natCast_mul]
    congr 1
    have : (n0 : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ n0 := by exact_mod_cast hn1
      positivity
    field_simp
  have herr' : L ^ (15 * n0 + 19) * Y ^ n0 * (K / ℓ) ≤ Real.sqrt yb := by
    rw [hYn]
    refine le_trans ?_ (herr.trans (Real.sqrt_le_sqrt hlo))
    exact mul_le_mul_of_nonneg_left hκ'e (by positivity)
  refine pcol_final d hcm hh (gB d Δ) x j S hSmono hS1 (Real.sqrt yb) (Real.sqrt_nonneg _)
    (fun i => (hcoord i j hj).trans (add_le_add le_rfl herr')) ?_
  have h0 := (hcoord 0 0 (Nat.zero_le _)).trans (add_le_add le_rfl herr')
  rw [pcol_der_zero] at h0
  simpa using h0

end Assembly

/-- (10.15) for the patch of the cell of `x` under `TransferHyp`:
`‖(1+ρ_{·x})^j R G^b e_x‖_{4,c} ≤ D_j√(y^b_x)` for `j ≤ m₀`, `D_j = C_j(1+S_j)^{2j+6}`,
`C_j` geometric. -/
theorem patch_column (κm κp clo chi : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) (hc : 0 < clo ∧ clo ≤ chi) :
    ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧
    ∀ (k : ℕ) (S : ℕ → ℝ), 120 ≤ k → Monotone S → (∀ j, 1 ≤ S j) →
    ∀ q Hn An b τ α Cpol cvol : ℝ, 0 ≤ q → q < 1 → 0 < Hn → 0 < An → 0 < b → b ≤ 1 / 200 →
      0 < τ → τ ≤ min (b / 200) (1 / (1000 * ((k : ℝ) + 15))) → 0 < α → α ≤ τ / 100 →
      0 < Cpol → 0 < cvol → cvol ≤ 1 →
    ∃ s Clog m₀ : ℝ, 0 < s ∧
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (T κ : ℝ),
      m₀ ≤ d.m → Clog * Real.log (Real.exp 1 * d.m) ≤ T →
      T ≤ pVol l / 100 → pVol l ≤ cvol * d.m →
      TransferHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α T (d.m ^ Cpol) κ →
      (1 ≤ κ ∨ (κ = 0 ∧ Δall = 0)) → κ / d.m ≤ s →
      ∀ x : Site l, ∀ j ≤ k + 10, wNorm 4 d.mass (fun a => ((1 + d.rho a x) ^ j : ℝ) *
            ((Rmat d * gB d (Δc (cg.cell x))) *ᵥ Pi.single x 1) a) ≤
          Cj j * (1 + S j) ^ (2 * j + 6) * Real.sqrt (gB d (Δc (cg.cell x)) x x).im := by
  refine ⟨fun j => 16 ^ j * (4 * 2 ^ (j ^ 2 + 2 * j + 1) + 7), fun j => by positivity, ?_⟩
  intro k S _ hSmono hS1 q Hn An b τ α Cpol cvol _ _ _ _ _ hb2 hτ hτ' hα hατ hCpol _ _
  refine ⟨1, max (max (Cpol / α) (71 / (100 * τ)))
    (max (|Real.log (4 * S (k + 10) ^ 4)| / (6 * α))
      ((Real.log (2 * 4 ^ (k + 10) + S (k + 10) + 2) + 1) / τ)), 1, one_pos, ?_⟩
  intro l _ H Δall E d cg Δc Sc T κ hm1 hT _ _ hTH _ _ x j hj
  obtain ⟨hHs, hroot, hG, -, hβ, -, -, ⟨-, hcap, -, -⟩, -, -, -, hpatch, -, hsite⟩ := hTH
  obtain ⟨hT0, hK1, hKα, hcapK, h2α, hLbig, hαT, hαT0, hαhalf, hreg1, hL12, hε, herr⟩ :=
    pcol_num k S hS1 b τ α Cpol d.m T _ hb2 hτ hτ' hα hατ hCpol hm1
      (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
      (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)) hT
  exact pcol_core (H := H) (E := E) d (fun z => Δc (cg.cell z)) (Sc (cg.cell x)) x (k + 10) j
    (by omega) hj S hSmono hS1 T α (d.m ^ Cpol) (Real.exp (τ * T)) (Real.exp (-(b * T)))
    (Real.exp (5 * τ * T)) (Real.exp (-(2 * τ * T))) hm1 hβ hHs hroot hG hcap
    (hpatch (cg.cell x)).1 (hpatch (cg.cell x)).2.1 (fun z => (hsite z).1) (hsite x).2 hK1 hKα
    (Real.exp_pos _).le (Real.exp_pos _) hcapK h2α hLbig hαT hαT0 hαhalf (Real.exp_pos _).le
    hreg1 hL12 hε herr

end Anderson2D.Return

namespace Anderson2D.Return

/-- (10.15) for the patch of the cell of `x` under `TransferHyp` (§10.2.2), with `C_log` fixed
before the operator bound `A_n`: `‖(1+ρ_{·x})^j R G^b e_x‖_{4,c} ≤ D_j√(y^b_x)` for `j ≤ m₀`,
`D_j = C_j(1+S_j)^{2j+6}`. -/
theorem patch_column' (κm κp clo chi : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) (hc : 0 < clo ∧ clo ≤ chi) :
    ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧
    ∀ (k : ℕ) (S : ℕ → ℝ), 120 ≤ k → Monotone S → (∀ j, 1 ≤ S j) →
    ∀ q Hn b τ α Cpol cvol : ℝ, 0 ≤ q → q < 1 → 0 < Hn → 0 < b → b ≤ 1 / 200 →
      0 < τ → τ ≤ min (b / 200) (1 / (1000 * ((k : ℝ) + 15))) → 0 < α → α ≤ τ / 100 →
      0 < Cpol → 0 < cvol → cvol ≤ 1 →
    ∃ Clog : ℝ, ∀ An : ℝ, 0 < An → ∃ s m₀ : ℝ, 0 < s ∧
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : Spatial.CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (T κ : ℝ),
      m₀ ≤ d.m → Clog * Real.log (Real.exp 1 * d.m) ≤ T →
      T ≤ pVol l / 100 → pVol l ≤ cvol * d.m →
      TransferHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α T (d.m ^ Cpol) κ →
      (1 ≤ κ ∨ (κ = 0 ∧ Δall = 0)) → κ / d.m ≤ s →
      ∀ x : Site l, ∀ j ≤ k + 10, wNorm 4 d.mass (fun a => ((1 + d.rho a x) ^ j : ℝ) *
            ((Rmat d * gB d (Δc (cg.cell x))) *ᵥ Pi.single x 1) a) ≤
          Cj j * (1 + S j) ^ (2 * j + 6) * Real.sqrt (gB d (Δc (cg.cell x)) x x).im := by
  refine ⟨fun j => 16 ^ j * (4 * 2 ^ (j ^ 2 + 2 * j + 1) + 7), fun j => by positivity, ?_⟩
  intro k S _ hSmono hS1 q Hn b τ α Cpol cvol _ _ _ _ hb2 hτ hτ' hα hατ hCpol _ _
  refine ⟨max (max (Cpol / α) (71 / (100 * τ)))
    (max (|Real.log (4 * S (k + 10) ^ 4)| / (6 * α))
      ((Real.log (2 * 4 ^ (k + 10) + S (k + 10) + 2) + 1) / τ)), fun An _ => ⟨1, 1, one_pos, ?_⟩⟩
  intro l _ H Δall E d cg Δc Sc T κ hm1 hT _ _ hTH _ _ x j hj
  obtain ⟨hHs, hroot, hG, -, hβ, -, -, ⟨-, hcap, -, -⟩, -, -, -, hpatch, -, hsite⟩ := hTH
  obtain ⟨hT0, hK1, hKα, hcapK, h2α, hLbig, hαT, hαT0, hαhalf, hreg1, hL12, hε, herr⟩ :=
    pcol_num k S hS1 b τ α Cpol d.m T _ hb2 hτ hτ' hα hατ hCpol hm1
      (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
      (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)) hT
  exact pcol_core (H := H) (E := E) d (fun z => Δc (cg.cell z)) (Sc (cg.cell x)) x (k + 10) j
    (by omega) hj S hSmono hS1 T α (d.m ^ Cpol) (Real.exp (τ * T)) (Real.exp (-(b * T)))
    (Real.exp (5 * τ * T)) (Real.exp (-(2 * τ * T))) hm1 hβ hHs hroot hG hcap
    (hpatch (cg.cell x)).1 (hpatch (cg.cell x)).2.1 (fun z => (hsite z).1) (hsite x).2 hK1 hKα
    (Real.exp_pos _).le (Real.exp_pos _) hcapK h2α hLbig hαT hαT0 hαhalf (Real.exp_pos _).le
    hreg1 hL12 hε herr

end Anderson2D.Return

namespace Anderson2D.Return

/-- The absorption of polynomials in the form `C₀ log(e𝔪) ≤ αT` gives `C log(e𝔪) ≤ T` for every
`C ≤ C₀/α` (§10.2.1). -/
theorem patch_absorb {C C₀ α m T : ℝ} (hα : 0 < α) (hm : 1 ≤ m) (hC : C ≤ C₀ / α)
    (hT : C₀ * Real.log (Real.exp 1 * m) ≤ α * T) : C * Real.log (Real.exp 1 * m) ≤ T := by
  have hlog : 0 ≤ Real.log (Real.exp 1 * m) :=
    Real.log_nonneg (by nlinarith [Real.add_one_le_exp (1 : ℝ)])
  have h1 := mul_le_mul_of_nonneg_right hC hlog
  rw [div_mul_eq_mul_div] at h1
  exact h1.trans ((div_le_iff₀ hα).2 (by linarith only [hT]))

/-- The four thresholds of the column bound (§10.2.2) are at most `C₀/α` when `α ≤ τ/100` and
`C₀` bounds `C_pol` and the two numbers `Y, Z` of the thresholds. -/
theorem patch_absorb_max {Cpol C₀ α τ Y Z : ℝ} (hα : 0 < α) (hατ : α ≤ τ / 100) (hC₀ : 1 ≤ C₀)
    (hP : Cpol ≤ C₀) (hY0 : 0 ≤ Y) (hY : Y ≤ C₀) (hZ0 : 0 ≤ Z) (hZ : Z ≤ C₀) :
    max (max (Cpol / α) (71 / (100 * τ))) (max (Y / (6 * α)) (Z / τ)) ≤ C₀ / α := by
  have hτ : 0 < τ := by linarith
  have hαt : α ≤ τ := by linarith
  refine max_le (max_le (div_le_div_of_nonneg_right hP hα.le) ?_) (max_le ?_ ?_)
  · rw [div_le_div_iff₀ (by positivity) hα]
    nlinarith [mul_le_mul_of_nonneg_right hC₀ hτ.le]
  · rw [div_le_div_iff₀ (by positivity) hα]
    nlinarith [mul_le_mul_of_nonneg_right hY hα.le, mul_nonneg hY0 hα.le]
  · rw [div_le_div_iff₀ hτ hα]
    exact mul_le_mul hZ hαt hα.le (by linarith)

/-- (10.15) for the patch of the cell of `x` under `TransferHyp` (§10.2.2), with the constants
fixed before the exponents `b, τ, α` of the tests: the absorption of polynomials is
`C₀ log(e𝔪) ≤ αT`, with `C₀` fixed before the operator bound `A_n`. -/
theorem patch_column'' (κm κp clo chi : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) (hc : 0 < clo ∧ clo ≤ chi) :
    ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧
    ∀ (k : ℕ) (S : ℕ → ℝ), 120 ≤ k → Monotone S → (∀ j, 1 ≤ S j) →
    ∀ q Hn Cpol cvol : ℝ, 0 ≤ q → q < 1 → 0 < Hn → 0 < Cpol → 0 < cvol → cvol ≤ 1 →
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ An : ℝ, 0 < An → ∃ s m₀ : ℝ, 0 < s ∧
    ∀ b τ α : ℝ, 0 < b → b ≤ 1 / 200 → 0 < τ →
      τ ≤ min (b / 200) (1 / (1000 * ((k : ℝ) + 15))) → 0 < α → α ≤ τ / 100 →
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : Spatial.CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (T κ : ℝ),
      m₀ ≤ d.m → C₀ * Real.log (Real.exp 1 * d.m) ≤ α * T →
      T ≤ pVol l / 100 → pVol l ≤ cvol * d.m →
      TransferHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α T (d.m ^ Cpol) κ →
      (1 ≤ κ ∨ (κ = 0 ∧ Δall = 0)) → κ / d.m ≤ s →
      ∀ x : Site l, ∀ j ≤ k + 10, wNorm 4 d.mass (fun a => ((1 + d.rho a x) ^ j : ℝ) *
            ((Rmat d * gB d (Δc (cg.cell x))) *ᵥ Pi.single x 1) a) ≤
          Cj j * (1 + S j) ^ (2 * j + 6) * Real.sqrt (gB d (Δc (cg.cell x)) x x).im := by
  refine ⟨fun j => 16 ^ j * (4 * 2 ^ (j ^ 2 + 2 * j + 1) + 7), fun j => by positivity, ?_⟩
  intro k S _ hSmono hS1 q Hn Cpol cvol _ _ _ hCpol _ _
  set Y : ℝ := |Real.log (4 * S (k + 10) ^ 4)| with hY
  set Z : ℝ := Real.log (2 * 4 ^ (k + 10) + S (k + 10) + 2) + 1 with hZ
  have hY0 : 0 ≤ Y := abs_nonneg _
  have hZ0 : 0 ≤ Z := by
    have h4 : (0 : ℝ) ≤ 4 ^ (k + 10) := by positivity
    have := Real.log_nonneg (x := 2 * 4 ^ (k + 10) + S (k + 10) + 2)
      (by linarith [hS1 (k + 10)])
    linarith
  refine ⟨1 + Cpol + Y + Z, by linarith, fun An _ => ⟨1, 1, one_pos, ?_⟩⟩
  intro b τ α _ hb2 hτ hτ' hα hατ l _ H Δall E d cg Δc Sc T κ hm1 hT₀ _ _ hTH _ _ x j hj
  have hT := patch_absorb hα hm1 (patch_absorb_max (Cpol := Cpol) (C₀ := 1 + Cpol + Y + Z) hα hατ
    (by linarith) (by linarith) hY0 (by linarith) hZ0 (by linarith)) hT₀
  obtain ⟨hHs, hroot, hG, -, hβ, -, -, ⟨-, hcap, -, -⟩, -, -, -, hpatch, -, hsite⟩ := hTH
  obtain ⟨hT0, hK1, hKα, hcapK, h2α, hLbig, hαT, hαT0, hαhalf, hreg1, hL12, hε, herr⟩ :=
    pcol_num k S hS1 b τ α Cpol d.m T _ hb2 hτ hτ' hα hατ hCpol hm1
      (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
      (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)) hT
  exact pcol_core (H := H) (E := E) d (fun z => Δc (cg.cell z)) (Sc (cg.cell x)) x (k + 10) j
    (by omega) hj S hSmono hS1 T α (d.m ^ Cpol) (Real.exp (τ * T)) (Real.exp (-(b * T)))
    (Real.exp (5 * τ * T)) (Real.exp (-(2 * τ * T))) hm1 hβ hHs hroot hG hcap
    (hpatch (cg.cell x)).1 (hpatch (cg.cell x)).2.1 (fun z => (hsite z).1) (hsite x).2 hK1 hKα
    (Real.exp_pos _).le (Real.exp_pos _) hcapK h2α hLbig hαT hαT0 hαhalf (Real.exp_pos _).le
    hreg1 hL12 hε herr

end Anderson2D.Return
