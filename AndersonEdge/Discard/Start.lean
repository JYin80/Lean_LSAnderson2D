module

public import AndersonEdge.Discard.Objects

/-!
# The start of the discarded map

The inputs of §37.3 [sub:discard-3]: the square sum of the first norms after a projection, the
fourth powers from the second powers at order zero, and the sums of positive order and the pairings
from the source bounds for pairs of sites.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Return Anderson2D.Probe Anderson2D.Resp

noncomputable section

namespace AndersonEdge

/-- The map `(z, w) ↦ ze_x + we_{x'}` of a pair of sites, as in the source bounds for pairs before
(37.6) [eq:L27]. -/
def siteMap {l : ℕ} [NeZero l] (x x' : Site l) : Matrix (Site l) (Fin 2) ℝ :=
  Matrix.of fun y (i : Fin 2) => if y = ![x, x'] i then (1 : ℝ) else 0

/-- The single column `e_z`, the singleton `Y = e_z` of (37.6) [eq:L27]. -/
def unitMap {l : ℕ} [NeZero l] (z : Site l) : Matrix (Site l) Unit ℝ :=
  Matrix.of fun y _ => if y = z then (1 : ℝ) else 0

section Rules

variable {l : ℕ} [NeZero l] {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The trace of an idempotent real matrix is its rank. -/
private theorem start_trace_rank (P : Matrix ι ι ℝ) (hP2 : P * P = P) :
    P.trace = P.rank := by
  classical
  have h : IsIdempotentElem (toLin' P) := by
    change toLin' P * toLin' P = toLin' P
    rw [Module.End.mul_eq_comp, ← toLin'_mul, hP2]
  rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ h).trace,
    Matrix.rank_eq_finrank_range_toLin P (Pi.basisFun ℝ ι) (Pi.basisFun ℝ ι),
    Matrix.toLin_eq_toLin']

/-- The end of §37.3 [sub:discard-3]: for an orthogonal projection `P` of the coefficients,
`∑_i‖w_i − (WP)_i‖₁² ≤ 2(1 + rank P)∑_i‖w_i‖₁²`, in the original coefficient axes. -/
theorem split_first [DecidableEq ι] (W : Matrix (Site l) ι ℝ) (P : Matrix ι ι ℝ) (hP : Pᵀ = P)
    (hP2 : P * P = P) : firstSq (W * (1 - P)) ≤ 2 * (1 + P.rank) * firstSq W := by
  have hF : 0 ≤ firstSq W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum : ∑ j, ∑ i, P i j ^ 2 = (P.rank : ℝ) := by
    rw [← start_trace_rank P hP2]
    unfold Matrix.trace
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : (P * P) j j = ∑ i, P i j ^ 2 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs : P j i = P i j := by
        rw [← Matrix.transpose_apply P i j, hP]
      rw [hs, sq]
    rw [diag_apply, ← e, hP2]
  have hcol : ∀ j, ∑ y, |(W * (1 - P) : Matrix (Site l) ι ℝ) y j| ≤
      (∑ y, |W y j|) + √(∑ i, P i j ^ 2) * √(firstSq W) := by
    intro j
    have hpt : ∀ y, |(W * (1 - P) : Matrix (Site l) ι ℝ) y j| ≤
        |W y j| + ∑ i, |P i j| * |W y i| := by
      intro y
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply]
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, mul_comm]
    refine (Finset.sum_le_sum fun y _ => hpt y).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add le_rfl ?_
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_
    simp only [sq_abs, firstSq]
  have hsq : ∀ j, (∑ y, |(W * (1 - P) : Matrix (Site l) ι ℝ) y j|) ^ 2 ≤
      2 * (∑ y, |W y j|) ^ 2 + 2 * ((∑ i, P i j ^ 2) * firstSq W) := by
    intro j
    have h0 : 0 ≤ ∑ y, |(W * (1 - P) : Matrix (Site l) ι ℝ) y j| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hp : 0 ≤ ∑ i, P i j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine (pow_le_pow_left₀ h0 (hcol j) 2).trans (add_sq_le.trans_eq ?_)
    rw [mul_pow, Real.sq_sqrt hp, Real.sq_sqrt hF]
    ring
  calc firstSq (W * (1 - P))
      ≤ ∑ j, (2 * (∑ y, |W y j|) ^ 2 + 2 * ((∑ i, P i j ^ 2) * firstSq W)) :=
        Finset.sum_le_sum fun j _ => hsq j
    _ = 2 * firstSq W + 2 * ((∑ j, ∑ i, P i j ^ 2) * firstSq W) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
        rfl
    _ = 2 * (1 + P.rank) * firstSq W := by rw [hsum]; ring

/-- The fourth power of the weighted norm of an output is the sum of the fourth powers over the
masses. -/
private theorem start_outF_eq (d : RespData l) (hc : ∀ a, 0 < d.mass a) (φ : Site l → ℝ) (j : ℕ)
    (rev : Bool) (ξ : Site l → ℂ) :
    outF d φ j rev ξ = ∑ a, ‖srcOut d φ j rev ξ a‖ ^ 4 / d.mass a := by
  have h0 : 0 ≤ ∑ a, d.mass a ^ (1 - (4 : ℝ) / 2) * ‖srcOut d φ j rev ξ a‖ ^ (4 : ℝ) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  unfold outF wNorm
  rw [one_div, show (4 : ℝ)⁻¹ = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.rpow_inv_natCast_pow h0 (by norm_num)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_ofNat,
    inv_mul_eq_div]

/-- At order zero the output is `√(βy)` times `Gξ`. -/
private theorem start_out_zero (d : RespData l) (φ : Site l → ℝ) (ξ : Site l → ℂ) (a : Site l) :
    srcOut d φ 0 false ξ a = ((√(d.β * d.y a) : ℝ) : ℂ) * (d.G *ᵥ ξ) a := by
  have h : srcDer d φ 0 false = d.G := by
    simp [srcDer, derIter]
  unfold srcOut Rmat
  rw [h, ← mulVec_mulVec, mulVec_diagonal]

/-- The fourth powers at order zero, §37.3 [sub:discard-3] after (37.6) [eq:L27]: from
`f_{0i} ≤ u(max y⁻¹)max|G|²‖x_i‖₁²N_{0i}` and Cauchy–Schwarz,
`S₀(X) ≤ √u e^{3b/2}(∑_i‖x_i‖₁²)^{1/2}N₀(X)^{1/2}` when all logarithms of entries and of `1/y` are
at most `b`. -/
theorem fourth_start {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l} (hd : StatePt H E d)
    {b : ℝ} (hb : ∀ x z, Real.log (2 + (‖d.G x z‖ + 1 / d.y x)) ≤ b) (φ : Site l → ℝ)
    (X : Matrix (Site l) ι ℝ) :
    sumS d φ 0 X ≤ √d.m * Real.exp (3 / 2 * b) * √(firstSq X) * √(sumN d φ 0 X) := by
  have hm : 0 < d.m := hd.2.1
  have hβ : 0 < d.β := hd.2.2.1
  have hy : ∀ a, 0 < d.y a := hd.2.2.2.1.2.2
  have hc : ∀ a, 0 < d.mass a := fun a => mul_pos (div_pos hβ hm) (pow_pos (hy a) 2)
  have hbd : ∀ x z, ‖d.G x z‖ ≤ Real.exp b ∧ 1 / d.y x ≤ Real.exp b := by
    intro x z
    have h1 : 0 ≤ 1 / d.y x := (one_div_pos.2 (hy x)).le
    have h2 : 0 ≤ ‖d.G x z‖ := norm_nonneg _
    have h3 := (Real.log_le_iff_le_exp (by linarith)).1 (hb x z)
    exact ⟨by linarith, by linarith⟩
  have hcol : ∀ i, √(outF d φ 0 false (colC X i)) ≤ √d.m * Real.exp (3 / 2 * b) *
      ((∑ y, |X y i|) * √(outN d φ 0 false (colC X i))) := by
    intro i
    have ha : 0 ≤ ∑ y, |X y i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hN : 0 ≤ outN d φ 0 false (colC X i) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hg : ∀ a, ‖(d.G *ᵥ colC X i) a‖ ≤ Real.exp b * ∑ y, |X y i| := by
      intro a
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      rw [norm_mul, show ‖colC X i z‖ = |X z i| by rw [colC, Complex.norm_real,
        Real.norm_eq_abs]]
      exact mul_le_mul_of_nonneg_right (hbd a z).1 (abs_nonneg _)
    have hpt : ∀ a, ‖srcOut d φ 0 false (colC X i) a‖ ^ 4 / d.mass a ≤
        d.m * Real.exp b ^ 3 * (∑ y, |X y i|) ^ 2 *
          ‖srcOut d φ 0 false (colC X i) a‖ ^ 2 := by
      intro a
      have hZ : ‖srcOut d φ 0 false (colC X i) a‖ ^ 2 =
          d.β * d.y a * ‖(d.G *ᵥ colC X i) a‖ ^ 2 := by
        rw [start_out_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
          Real.sq_sqrt (mul_pos hβ (hy a)).le]
      have hq : ‖srcOut d φ 0 false (colC X i) a‖ ^ 4 / d.mass a =
          ‖srcOut d φ 0 false (colC X i) a‖ ^ 2 *
            (d.m * ‖(d.G *ᵥ colC X i) a‖ ^ 2 * (1 / d.y a)) := by
        have hmass : d.mass a = d.β / d.m * d.y a ^ 2 := by
          simp only [RespData.mass, RespData.h]
        have h4 : ‖srcOut d φ 0 false (colC X i) a‖ ^ 4 =
            (‖srcOut d φ 0 false (colC X i) a‖ ^ 2) ^ 2 := by ring
        rw [h4, hZ, hmass]
        have := (hy a).ne'
        have := hβ.ne'
        have := hm.ne'
        field_simp
      rw [hq, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      calc d.m * ‖(d.G *ᵥ colC X i) a‖ ^ 2 * (1 / d.y a)
          ≤ d.m * (Real.exp b * ∑ y, |X y i|) ^ 2 * Real.exp b :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hg a) 2)
              hm.le) (hbd a a).2 (one_div_pos.2 (hy a)).le
              (mul_nonneg hm.le (sq_nonneg _))
        _ = d.m * Real.exp b ^ 3 * (∑ y, |X y i|) ^ 2 := by ring
    have hF : outF d φ 0 false (colC X i) ≤
        d.m * Real.exp b ^ 3 * (∑ y, |X y i|) ^ 2 * outN d φ 0 false (colC X i) := by
      rw [start_outF_eq d hc, outN, l2sq, Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => hpt a
    have he : Real.exp (3 / 2 * b) ^ 2 = Real.exp b ^ 3 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
      (mul_nonneg ha (Real.sqrt_nonneg _)), hF.trans_eq ?_⟩
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hm.le, Real.sq_sqrt hN, he]
    ring
  refine (Finset.sum_le_sum fun i _ => hcol i).trans ?_
  rw [← Finset.mul_sum, mul_assoc (√d.m * Real.exp (3 / 2 * b))]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_
  have h : ∀ i, √(outN d φ 0 false (colC X i)) ^ 2 = outN d φ 0 false (colC X i) := fun i =>
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp only [h, firstSq, sumN]

/-- The first column of `siteMap x x'` is `e_x`. -/
private theorem start_site_fst (x x' : Site l) :
    toC (siteMap x x') *ᵥ ![1, 0] = Pi.single x 1 := by
  funext y
  by_cases h : y = x <;> simp [mulVec, dotProduct, toC, siteMap, Fin.sum_univ_two, h]

/-- The second column of `siteMap x x'` is `e_{x'}`. -/
private theorem start_site_snd (x x' : Site l) :
    toC (siteMap x x') *ᵥ ![0, 1] = Pi.single x' 1 := by
  funext y
  by_cases h : y = x' <;> simp [mulVec, dotProduct, toC, siteMap, Fin.sum_univ_two, h]

/-- The form of a coefficient vector that selects one site is `y_z + κ`. -/
private theorem start_form {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) (κ' : ℝ) {D : Matrix (Site l) (Fin 2) ℂ} {f : Fin 2 → ℂ}
    {z : Site l} (hf : D *ᵥ f = Pi.single z 1) (h1 : ∑ i, ‖f i‖ ^ 2 = 1) :
    mapForm d κ' D f = d.y z + κ' := by
  have hG : d.G z z = d.ν z := by
    rw [hd.2.2.2.2, ← hd.2.2.2.1.2.1 z]
  have hs : star (Pi.single z (1 : ℂ) : Site l → ℂ) = Pi.single z 1 := by
    rw [← Pi.single_star, star_one]
  unfold mapForm
  rw [hf, h1, hs, single_dotProduct, one_mul, mulVec_single_one, col_apply, hG, mul_one, RespData.y]

/-- Two different sites of a side at least two. -/
private theorem start_other (hl : 2 ≤ l) (x : Site l) : ∃ x' : Site l, x ≠ x' := by
  have h : 1 < Fintype.card (Site l) := by
    rw [Fintype.card_prod, ZMod.card]
    nlinarith
  obtain ⟨x', hx⟩ := Fintype.exists_ne_of_one_lt_card h x
  exact ⟨x', hx.symm⟩

omit [Fintype ι] in
/-- A weighted norm of the output of a real column is at most the sum over the sites. -/
private theorem start_norm_col (d : RespData l) (φ : Site l → ℝ) (j : ℕ) {p : ℝ} (hp : 1 ≤ p)
    (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (X : Matrix (Site l) ι ℝ) (k : ι) :
    wNorm p c (srcOut d φ j false (colC X k)) ≤
      ∑ x, |X x k| * wNorm p c (srcOut d φ j false (Pi.single x 1)) := by
  have hx : colC X k = ∑ x, ((X x k : ℝ) : ℂ) • (Pi.single x 1 : Site l → ℂ) := by
    funext y
    simp [colC, Finset.sum_apply, Pi.single_apply]
  have h : srcOut d φ j false (colC X k) =
      fun a => ∑ x, ((X x k : ℝ) : ℂ) * srcOut d φ j false (Pi.single x 1) a := by
    funext a
    unfold srcOut
    rw [hx, mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rw [h]
  refine (detect_wNorm_sum Finset.univ p hp c hc
    fun x a => ((X x k : ℝ) : ℂ) * srcOut d φ j false (Pi.single x 1) a).trans_eq ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [detect_wNorm_smul p (by linarith) c hc, Complex.norm_real, Real.norm_eq_abs]

/-- The `ℓ²` norm as the weighted norm of exponent two with unit weights. -/
private theorem start_wNorm_two (v : Site l → ℂ) : wNorm 2 (fun _ => 1) v = √(l2sq v) := by
  unfold wNorm l2sq
  rw [Real.sqrt_eq_rpow]
  simp only [Real.one_rpow, one_mul, Real.rpow_two]

/-- The sums of every order from the bounds (34.2) [eq:restr] for all pairs of sites with the
regularizer `κ`, by the triangle inequality per column: `N_j(X) + S_j(X) ≤ C_j²(M + κ)∑_i‖x_i‖₁²`,
`M ≥ max y`. No factor from the number of columns occurs. -/
theorem sum_of_pairs {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) (hl : 2 ≤ l) {κ' M : ℝ} (hκ : 0 ≤ κ') {m : ℕ} {C : ℕ → ℝ}
    (hC : ∀ j, 0 ≤ C j) (h : ∀ x x' : Site l, x ≠ x' → RestrAt d κ' m C (siteMap x x'))
    (hM : ∀ x, d.y x ≤ M) (i : Fin 4) (j : ℕ) (hj : j ≤ m) (X : Matrix (Site l) ι ℝ) :
    sumN d (chord 1 i) j X + sumS d (chord 1 i) j X ≤ C j ^ 2 * (M + κ') * firstSq X := by
  have hy : ∀ a, 0 < d.y a := hd.2.2.2.1.2.2
  have hc : ∀ a, 0 < d.mass a := fun a =>
    mul_pos (div_pos hd.2.2.1 hd.2.1) (pow_pos (hy a) 2)
  have hMk : 0 ≤ M + κ' := add_nonneg ((hy 0).le.trans (hM 0)) hκ
  have hunit : ∀ x, √(l2sq (srcOut d (chord 1 i) j false (Pi.single x 1))) +
      wNorm 4 d.mass (srcOut d (chord 1 i) j false (Pi.single x 1)) ≤ C j * √(M + κ') := by
    intro x
    obtain ⟨x', hx⟩ := start_other hl x
    have h1 := (h x x' hx i false ![1, 0]).1 j hj
    rw [start_form hd κ' (start_site_fst x x') (by simp), start_site_fst] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (add_le_add (hM x) le_rfl)) (hC j))
  have hcol : ∀ k, outN d (chord 1 i) j false (colC X k) +
      √(outF d (chord 1 i) j false (colC X k)) ≤
        C j ^ 2 * (M + κ') * (∑ y, |X y k|) ^ 2 := by
    intro k
    have h2 := start_norm_col d (chord 1 i) j (p := 2) one_le_two (fun _ => 1)
      (fun _ => one_pos) X k
    simp only [start_wNorm_two] at h2
    have h4 := start_norm_col d (chord 1 i) j (p := 4) (by norm_num) d.mass hc X k
    have hA : 0 ≤ √(l2sq (srcOut d (chord 1 i) j false (colC X k))) := Real.sqrt_nonneg _
    have hB : 0 ≤ wNorm 4 d.mass (srcOut d (chord 1 i) j false (colC X k)) :=
      detect_wNorm_nonneg 4 d.mass hc _
    have hAB : √(l2sq (srcOut d (chord 1 i) j false (colC X k))) +
        wNorm 4 d.mass (srcOut d (chord 1 i) j false (colC X k)) ≤
          C j * √(M + κ') * ∑ y, |X y k| := by
      refine (add_le_add h2 h4).trans ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← mul_add, mul_comm (C j * √(M + κ'))]
      exact mul_le_mul_of_nonneg_left (hunit x) (abs_nonneg _)
    have hN : outN d (chord 1 i) j false (colC X k) =
        √(l2sq (srcOut d (chord 1 i) j false (colC X k))) ^ 2 :=
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
    have hS : √(outF d (chord 1 i) j false (colC X k)) =
        wNorm 4 d.mass (srcOut d (chord 1 i) j false (colC X k)) ^ 2 := by
      rw [outF, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sqrt_sq (sq_nonneg _)]
    rw [hN, hS]
    refine (show ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 from
      fun a b ha hb => by nlinarith [mul_nonneg ha hb]) _ _ hA hB |>.trans ?_
    refine (pow_le_pow_left₀ (add_nonneg hA hB) hAB 2).trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hMk]
  unfold sumN sumS firstSq
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => hcol k

/-- `(∂^jM)_zw = (w_z − w_w)^j M_zw`. -/
private theorem start_iter_apply (w : Site l → ℝ) (j : ℕ) (M : Matrix (Site l) (Site l) ℂ)
    (x z : Site l) : derIter w j M x z = ((w x - w z : ℝ) : ℂ) ^ j * M x z := by
  induction j with
  | zero => simp [derIter]
  | succ j ih =>
    have e : derIter w (j + 1) M = der w (derIter w j M) :=
      Function.iterate_succ_apply' (der w) j M
    rw [e]
    simp only [der, diagR, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, ih]
    push_cast
    ring

/-- The pairings of positive order from the bounds (34.2) [eq:restr] for all pairs of sites:
`‖Yᵗ∂^jGX‖_HS ≤ C_j(M + κ)(∑‖x_i‖₁²)^{1/2}(∑‖y_k‖₁²)^{1/2}`, the start of the second line of (37.6)
[eq:L27]. -/
theorem pair_of_pairs {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) (hl : 2 ≤ l) {κ' M : ℝ} (hκ : 0 ≤ κ') {m : ℕ} {C : ℕ → ℝ}
    (hC : ∀ j, 0 ≤ C j) (h : ∀ x x' : Site l, x ≠ x' → RestrAt d κ' m C (siteMap x x'))
    (hM : ∀ x, d.y x ≤ M) (i : Fin 4) (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ m)
    (Y : Matrix (Site l) κ ℝ) (X : Matrix (Site l) ι ℝ) :
    √(hsSq (pairMat d (chord 1 i) j Y X)) ≤
      C j * (M + κ') * (√(firstSq X) * √(firstSq Y)) := by
  have hy : ∀ a, 0 < d.y a := hd.2.2.2.1.2.2
  have hMk : 0 ≤ M + κ' := add_nonneg ((hy 0).le.trans (hM 0)) hκ
  have hB : 0 ≤ C j * (M + κ') := mul_nonneg (hC j) hMk
  have hent : ∀ z w : Site l,
      ‖srcDer d (chord 1 i) j false z w‖ ≤ C j * (M + κ') := by
    intro z w
    by_cases hzw : z = w
    · subst hzw
      have h0 : srcDer d (chord 1 i) j false z z = 0 := by
        simp [srcDer, start_iter_apply, zero_pow (show j ≠ 0 by omega)]
      rw [h0, norm_zero]
      exact hB
    · have h1 := (h z w hzw i false ![0, 1]).2 j hj1 hj ![1, 0]
      rw [start_form hd κ' (start_site_fst z w) (by simp),
        start_form hd κ' (start_site_snd z w) (by simp), start_site_fst, start_site_snd] at h1
      have h2 : srcPair d (chord 1 i) j false (Pi.single z 1) (Pi.single w 1) =
          srcDer d (chord 1 i) j false z w := by
        have hs : star (Pi.single z (1 : ℂ) : Site l → ℂ) = Pi.single z 1 := by
          rw [← Pi.single_star, star_one]
        unfold srcPair
        rw [hs, single_dotProduct, one_mul, mulVec_single_one, col_apply]
      rw [h2] at h1
      refine h1.trans ?_
      have h3 : √(d.y z + κ') * √(d.y w + κ') ≤ M + κ' := by
        refine (mul_le_mul (Real.sqrt_le_sqrt (add_le_add (hM z) le_rfl))
          (Real.sqrt_le_sqrt (add_le_add (hM w) le_rfl)) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)).trans_eq ?_
        exact Real.mul_self_sqrt hMk
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h3 (hC j)
  have hpair : ∀ k c, ‖pairMat d (chord 1 i) j Y X k c‖ ≤
      C j * (M + κ') * (∑ y, |Y y k|) * ∑ y, |X y c| := by
    intro k c
    have e : pairMat d (chord 1 i) j Y X k c =
        ∑ z, ∑ w, (Y z k : ℂ) * (srcDer d (chord 1 i) j false z w * (X w c : ℂ)) := by
      simp only [pairMat, of_apply, srcPair, dotProduct, mulVec, colC, Pi.star_apply,
        Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
    rw [e, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    calc |Y z k| * (‖srcDer d (chord 1 i) j false z w‖ * |X w c|)
        ≤ |Y z k| * (C j * (M + κ') * |X w c|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hent z w) (abs_nonneg _))
            (abs_nonneg _)
      _ = C j * (M + κ') * (|Y z k| * |X w c|) := by ring
  have hX : 0 ≤ firstSq X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hY : 0 ≤ firstSq Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg hB (mul_nonneg (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)), ?_⟩
  have hsum : hsSq (pairMat d (chord 1 i) j Y X) ≤ ∑ k, ∑ c,
      (C j * (M + κ') * (∑ y, |Y y k|) * ∑ y, |X y c|) ^ 2 :=
    Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun c _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hpair k c) 2
  refine hsum.trans_eq ?_
  rw [mul_pow, mul_pow (√(firstSq X)), Real.sq_sqrt hX, Real.sq_sqrt hY,
    mul_comm (firstSq X), firstSq, firstSq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

end Rules

/-- The direct sum over the parts of a cover, §42.1 [sub:restoration-1]: the first norms and the
second powers of the columns numbered by `Fin n × Fin m₀` are the sums over the parts. -/
theorem parts_sums {l : ℕ} [NeZero l] {m₀ n : ℕ} (W : Fin m₀ → Matrix (Site l) (Fin n) ℝ)
    (P : Fin m₀ → Matrix (Fin n) (Fin n) ℝ) (d : RespData l) (φ : Site l → ℝ) (j : ℕ) :
    let X : Matrix (Site l) (Fin n × Fin m₀) ℝ :=
      (Matrix.of fun x (p : Fin n × Fin m₀) => W p.2 x p.1) * (1 - blockDiagonal P)
    firstSq X = ∑ α, firstSq (W α * (1 - P α)) ∧
      sumN d φ j X = ∑ α, sumN d φ j (W α * (1 - P α)) ∧
      sumS d φ j X = ∑ α, sumS d φ j (W α * (1 - P α)) := by
  intro X
  have hX : ∀ y i α, X y (i, α) = (W α * (1 - P α) : Matrix (Site l) (Fin n) ℝ) y i := by
    intro y i α
    have e : ∑ p : Fin n × Fin m₀, W p.2 y p.1 * blockDiagonal P p (i, α) =
        ∑ k, W α y k * P α k i := by
      rw [Fintype.sum_prod_type_right]
      simp [blockDiagonal_apply, mul_ite, Finset.sum_ite_irrel]
    simp only [X, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, of_apply]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [of_apply]
    rw [e]
  have hcol : ∀ i α, colC X (i, α) = colC (W α * (1 - P α)) i := by
    intro i α
    funext y
    simp only [colC, hX]
  refine ⟨?_, ?_, ?_⟩
  · simp only [firstSq, Fintype.sum_prod_type_right, hX]
  · simp only [sumN, Fintype.sum_prod_type_right, hcol]
  · simp only [sumS, Fintype.sum_prod_type_right, hcol]

end AndersonEdge
