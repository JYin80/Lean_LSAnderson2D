module

public import AndersonEdge.Discard.Start
public import AndersonEdge.Growth.Centered
public import AndersonEdge.Jump.Root

/-!
# The change of the compression over one interval

The algebra of §§38.3 [sub:growth-3], 38.4 [sub:growth-4]: the point columns `X`, their direct sum
over the parts of a cover, the splitting of the change of `XᵗGX` at a projection, the discarded
trace after a jump, and the change of `Z` when labels keep their box and change their site. -/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Return Anderson2D.Probe Anderson2D.Resp
  Anderson2D.TwoGauss

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l] {N m : ℕ}

/-- The columns `X_j = √w_j e_{x_j}` of §38.1 [sub:growth-1]. -/
def pointCols (w : Fin N → ℝ) (x : Fin N → Site l) : Matrix (Site l) (Fin N) ℝ :=
  Matrix.of fun y j => if y = x j then √(w j) else 0

/-- The direct sum of the columns over the `m` parts of a cover, padded by zero columns: the column
`(j, α)` is `x_j` if the label `j` is in the part `α`, §38.3 [sub:growth-3]. -/
def padCols (X : Matrix (Site l) (Fin N) ℝ) (pt : Fin N → Fin m) :
    Matrix (Site l) (Fin N × Fin m) ℝ :=
  Matrix.of fun y p => if pt p.1 = p.2 then X y p.1 else 0

/-! ### The matrix `XᵗGX` -/

/-- `XᵗGX` as a product of matrices. -/
private theorem interval_gram {ι : Type} [Finite ι] (d : RespData l) (X : Matrix (Site l) ι ℝ) :
    gramMat d X = (X.map Complex.ofReal)ᵀ * d.G * X.map Complex.ofReal := by
  have := Fintype.ofFinite ι
  ext i k
  rw [Matrix.mul_assoc]
  simp [gramMat, pairMat, srcPair, srcDer, derIter, colC, Matrix.mul_apply, mulVec, dotProduct]

/-- The entries of `XᵗGX` for the padded columns. -/
private theorem interval_pad_entry (d : RespData l) (X : Matrix (Site l) (Fin N) ℝ)
    (pt : Fin N → Fin m) (p q : Fin N × Fin m) :
    gramMat d (padCols X pt) p q =
      if pt p.1 = p.2 ∧ pt q.1 = q.2 then gramMat d X p.1 q.1 else 0 := by
  have e : ∀ r : Fin N × Fin m,
      colC (padCols X pt) r = if pt r.1 = r.2 then colC X r.1 else 0 := by
    intro r
    funext y
    split_ifs with h <;> simp [colC, padCols, h]
  simp only [gramMat, pairMat, of_apply, e]
  by_cases hp : pt p.1 = p.2 <;> by_cases hq : pt q.1 = q.2 <;> simp [hp, hq, srcPair]

/-- The size of a matrix padded by zero rows and columns does not change. -/
private theorem interval_pad_size (M : Matrix (Fin N) (Fin N) ℂ) (pt : Fin N → Fin m)
    (M' : Matrix (Fin N × Fin m) (Fin N × Fin m) ℂ)
    (h : ∀ p q, M' p q = if pt p.1 = p.2 ∧ pt q.1 = q.2 then M p.1 q.1 else 0) :
    errSize M' = errSize M := by
  have h1 : hsSq M' = hsSq M := by
    unfold hsSq
    simp only [h, Fintype.sum_prod_type, ite_and, apply_ite (‖·‖), norm_zero, ite_pow, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h2 : diagSum M' = diagSum M := by
    unfold diagSum
    simp only [h, Fintype.sum_prod_type, ite_and, apply_ite (‖·‖), norm_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  unfold errSize
  rw [h1, h2]

/-- `Z = XᵗGX = W^{1/2}CW^{1/2}` for the kernel `C` on the label sites, and `∑_j‖X_j‖₁² = ∑_jw_j`,
§38.1 [sub:growth-1]. -/
theorem pointCols_gram (d : RespData l) {w : Fin N → ℝ} (hw : ∀ j, 0 ≤ w j) (x : Fin N → Site l) :
    gramMat d (pointCols w x) = weightA w (d.G.submatrix x x) ∧
      firstSq (pointCols w x) = ∑ j, w j := by
  constructor
  · rw [interval_gram]
    ext i k
    simp [weightA, rdiag, pointCols, Matrix.mul_apply, diagonal_apply, apply_ite Complex.ofReal,
      ite_mul, mul_ite]
  · unfold firstSq
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [pointCols, apply_ite (fun t : ℝ => |t|), abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hw j)]

/-- The matrix `Z` is the restriction of the one of the padded columns, and its size and the first
norms do not change, §38.3 [sub:growth-3]. -/
theorem padCols_gram (d d' : RespData l) (X X' : Matrix (Site l) (Fin N) ℝ) (pt : Fin N → Fin m) :
    gramMat d X = (gramMat d (padCols X pt)).submatrix (fun j => (j, pt j)) (fun j => (j, pt j)) ∧
      firstSq (padCols X pt) = firstSq X ∧
      errSize (gramMat d' (padCols X' pt) - gramMat d (padCols X pt)) =
        errSize (gramMat d' X' - gramMat d X) := by
  refine ⟨?_, ?_, ?_⟩
  · ext j k
    simp [interval_pad_entry]
  · unfold firstSq
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [padCols, apply_ite (fun t : ℝ => |t|), Finset.sum_ite_irrel, ite_pow]
  · refine interval_pad_size _ pt _ fun p q => ?_
    simp only [Matrix.sub_apply, interval_pad_entry]
    split_ifs <;> simp

/-! ### The splitting at a projection -/

/-- The rank of an idempotent matrix is its trace. -/
private theorem interval_rank_trace {K n : Type*} [Field K] [Fintype n] (A : Matrix n n K)
    (h : A * A = A) : (A.rank : K) = A.trace := by
  classical
  have hf : IsIdempotentElem (Matrix.toLin' A) := by
    change Matrix.toLin' A * Matrix.toLin' A = Matrix.toLin' A
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  have ht := (LinearMap.IsIdempotentElem.isProj_range _ hf).trace
  rw [Matrix.trace_toLin'_eq] at ht
  rw [ht, Matrix.toLin'_apply', Matrix.finrank_range_mulVecLin]

/-- The rank is subadditive. -/
private theorem interval_rank_add {n : Type*} [Finite n] (A B : Matrix n n ℂ) :
    (A + B).rank ≤ A.rank + B.rank := by
  have := Fintype.ofFinite n
  simp only [← Matrix.finrank_range_mulVecLin]
  rw [Matrix.mulVecLin_add]
  refine (Submodule.finrank_mono ?_).trans
    (Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range A.mulVecLin)
      (LinearMap.range B.mulVecLin))
  rintro _ ⟨v, rfl⟩
  exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩

/-- The complex copy of a real projection is idempotent. -/
private theorem interval_map_idem {n : Type*} [Fintype n] (P : Matrix n n ℝ) (h : P * P = P) :
    P.map Complex.ofReal * P.map Complex.ofReal = P.map Complex.ofReal := by
  change P.map Complex.ofRealHom * P.map Complex.ofRealHom = P.map Complex.ofRealHom
  rw [← Matrix.map_mul, h]

/-- The complex copy of a real projection has the same rank. -/
private theorem interval_map_rank {n : Type*} [Fintype n] (P : Matrix n n ℝ)
    (h : P * P = P) : (P.map Complex.ofReal).rank = P.rank := by
  have h1 := interval_rank_trace _ (interval_map_idem P h)
  have h2 := interval_rank_trace P h
  have h3 : (P.map Complex.ofReal).trace = ((P.trace : ℝ) : ℂ) := by
    simp [Matrix.trace]
  rw [h3, ← h2, Complex.ofReal_natCast] at h1
  exact_mod_cast h1

/-- `XᵗGX` at the columns `X(I − P)` is the compression of `XᵗGX`. -/
private theorem interval_gram_compl {ι : Type} [Fintype ι] [DecidableEq ι] (d : RespData l)
    (X : Matrix (Site l) ι ℝ) (P : Matrix ι ι ℝ) (hP : Pᵀ = P) :
    gramMat d (X * (1 - P)) =
      (1 - P.map Complex.ofReal) * gramMat d X * (1 - P.map Complex.ofReal) := by
  have e : (X * (1 - P)).map Complex.ofReal =
      X.map Complex.ofReal * (1 - P.map Complex.ofReal) := by
    change (X * (1 - P)).map Complex.ofRealHom =
      X.map Complex.ofRealHom * (1 - P.map Complex.ofRealHom)
    rw [Matrix.map_mul, Matrix.map_sub _ (map_sub Complex.ofRealHom),
      Matrix.map_one _ (map_zero _) (map_one _)]
  have et : (1 - P.map Complex.ofReal)ᵀ = 1 - P.map Complex.ofReal := by
    rw [transpose_sub, transpose_one, ← transpose_map, hP]
  rw [interval_gram, interval_gram, e, transpose_mul, et]
  simp only [Matrix.mul_assoc]

/-- The splitting at the projection `P` on both sides, §38.4 [sub:growth-4]: the change of `Z` over
an interval is a matrix of rank at most `2 rank P` plus an error of the size of
`Vᵗ(G' − G)V`, `V = X(I − P)`. -/
theorem split_change (d d' : RespData l) (X : Matrix (Site l) (Fin N) ℝ) (pt : Fin N → Fin m)
    (P : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ) (hP : Pᵀ = P ∧ P * P = P) :
    ∃ K E : Matrix (Fin N) (Fin N) ℂ, gramMat d' X - gramMat d X = K + E ∧ K.rank ≤ 2 * P.rank ∧
      errSize E ≤ errSize (gramMat d' (padCols X pt * (1 - P)) -
        gramMat d (padCols X pt * (1 - P))) := by
  let f : Fin N ↪ Fin N × Fin m := ⟨fun j => (j, pt j), fun _ _ h => congrArg Prod.fst h⟩
  obtain ⟨D, hD⟩ : ∃ D, D = gramMat d' (padCols X pt) - gramMat d (padCols X pt) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = P.map Complex.ofReal := ⟨_, rfl⟩
  have hΔ : gramMat d' X - gramMat d X = D.submatrix f f := by
    rw [hD, (padCols_gram d d' X X pt).1, (padCols_gram d' d' X X pt).1]
    rfl
  have hV : gramMat d' (padCols X pt * (1 - P)) - gramMat d (padCols X pt * (1 - P)) =
      (1 - R) * D * (1 - R) := by
    rw [interval_gram_compl d' _ P hP.1, interval_gram_compl d _ P hP.1, ← hR, hD,
      ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hsplit : D = (R * D + (1 - R) * D * R) + (1 - R) * D * (1 - R) := by
    noncomm_ring
  refine ⟨(R * D + (1 - R) * D * R).submatrix f f, ((1 - R) * D * (1 - R)).submatrix f f,
    ?_, ?_, ?_⟩
  · rw [hΔ]
    conv_lhs => rw [hsplit]
    rfl
  · have hr : R.rank = P.rank := by rw [hR]; exact interval_map_rank P hP.2
    refine (Matrix.rank_submatrix_le _ f f).trans ((interval_rank_add _ _).trans ?_)
    have h1 := Matrix.rank_mul_le_left R D
    have h2 := Matrix.rank_mul_le_right ((1 - R) * D) R
    omega
  · rw [hV]
    exact (errSize_rules _ 0 f).2.2

/-! ### The discarded trace -/

/-- `N₀(V)` is the imaginary part of the trace of `VᵗGV`. -/
private theorem interval_sumN {ι : Type} [Fintype ι] {H : Matrix (Site l) (Site l) ℂ} {E : ℝ}
    {d : RespData l} (hd : StatePt H E d) (V : Matrix (Site l) ι ℝ) :
    sumN d (fun _ => 0) 0 V = (gramMat d V).trace.im := by
  have e : (gramMat d V).map Complex.im = Vᵀ * d.G.map Complex.im * V := by
    ext i k
    rw [interval_gram]
    simp [Matrix.mul_apply, Complex.im_sum, Finset.sum_mul]
  rw [(sumN_zero hd _ V).1, ← e]
  simp [Matrix.trace, Complex.im_sum]

/-- `|Tr(PD)| ≤ (rank P)^{1/2}‖D‖_HS` for a real projection `P`. -/
private theorem interval_trace_proj {n : Type*} [Fintype n] (P : Matrix n n ℝ)
    (hP : Pᵀ = P ∧ P * P = P) (D : Matrix n n ℂ) :
    ‖(P.map Complex.ofReal * D).trace‖ ≤ √P.rank * √(hsSq D) := by
  classical
  have h1 : ∑ p : n × n, P p.1 p.2 ^ 2 = P.rank := by
    rw [interval_rank_trace P hP.2, Fintype.sum_prod_type]
    conv_rhs => rw [← hP.2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hs : P k i = P i k := by
      conv_lhs => rw [← hP.1]
      rfl
    rw [hs, sq]
  have h2 : ∑ p : n × n, ‖D p.2 p.1‖ ^ 2 = hsSq D := by
    unfold hsSq
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have h3 : ‖(P.map Complex.ofReal * D).trace‖ ≤ ∑ p : n × n, |P p.1 p.2| * ‖D p.2 p.1‖ := by
    rw [Fintype.sum_prod_type]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [diag_apply, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, map_apply, Complex.norm_real, Real.norm_eq_abs]
  refine h3.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_)
  simp only [sq_abs]
  rw [h1, h2]

/-- The change of the discarded trace at a jump, §38.3 [sub:growth-3]:
`|Tr(Q Im ΔZ Q)| ≤ ∑_j|ΔZ_jj| + (rank P)^{1/2}‖ΔZ‖_HS`; the projection is not changed. -/
theorem discard_jump {H H' : Matrix (Site l) (Site l) ℂ} {E E' : ℝ} {d d' : RespData l}
    (hd : StatePt H E d) (hd' : StatePt H' E' d') (X X' : Matrix (Site l) (Fin N) ℝ)
    (pt : Fin N → Fin m) (P : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ) (hP : Pᵀ = P ∧ P * P = P) :
    sumN d' (fun _ => 0) 0 (padCols X' pt * (1 - P)) ≤
      sumN d (fun _ => 0) 0 (padCols X pt * (1 - P)) +
        (1 + √P.rank) * errSize (gramMat d' X' - gramMat d X) := by
  obtain ⟨D, hD⟩ : ∃ D, D = gramMat d' (padCols X' pt) - gramMat d (padCols X pt) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = P.map Complex.ofReal := ⟨_, rfl⟩
  have hQ : (1 - R) * (1 - R) = 1 - R := by
    have h : R * R = R := by rw [hR]; exact interval_map_idem P hP.2
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h]
    simp
  have htr : ∀ Z : Matrix (Fin N × Fin m) (Fin N × Fin m) ℂ,
      ((1 - R) * Z * (1 - R)).trace = Z.trace - (R * Z).trace := by
    intro Z
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ, Matrix.sub_mul, one_mul, trace_sub]
  have hdiff : sumN d' (fun _ => 0) 0 (padCols X' pt * (1 - P)) -
      sumN d (fun _ => 0) 0 (padCols X pt * (1 - P)) = (D.trace - (R * D).trace).im := by
    rw [interval_sumN hd', interval_sumN hd, interval_gram_compl d' _ P hP.1,
      interval_gram_compl d _ P hP.1, ← hR, htr, htr, hD, Matrix.mul_sub, trace_sub, trace_sub]
    simp only [Complex.sub_im]
    ring
  have h1 : ‖D.trace‖ ≤ diagSum D := norm_sum_le _ _
  have h2 : ‖(R * D).trace‖ ≤ √P.rank * √(hsSq D) := by
    rw [hR]; exact interval_trace_proj P hP D
  have h3 : errSize D = errSize (gramMat d' X' - gramMat d X) := by
    rw [hD]; exact (padCols_gram d d' X X' pt).2.2
  have h4 : (D.trace - (R * D).trace).im ≤ (1 + √P.rank) * errSize D := by
    refine (Complex.im_le_norm _).trans ((norm_sub_le _ _).trans ?_)
    have h5 : 0 ≤ √(hsSq D) := Real.sqrt_nonneg _
    have h6 : 0 ≤ diagSum D := (norm_nonneg _).trans h1
    have h7 : 0 ≤ √(P.rank : ℝ) := Real.sqrt_nonneg _
    have h8 := mul_nonneg h7 h6
    unfold errSize
    linarith
  rw [h3] at h4
  linarith

/-! ### Labels which change their site -/

/-- The change of `Z` when the labels outside the set `Mv` keep their site, (38.5) [eq:L31]: with
entries at most `e^b` on both sides and changes of the entries at most `ε`, its size is at most
`2ε∑w + 3e^b(∑_{Mv}w∑w)^{1/2} + 2e^b∑_{Mv}w`. -/
theorem moved_change {w : Fin N → ℝ} (hw : ∀ j, 0 ≤ w j) {x x' : Fin N → Site l}
    {G G' : Matrix (Site l) (Site l) ℂ} {b ε : ℝ} (hG : ∀ y z, ‖G y z‖ ≤ Real.exp b)
    (hG' : ∀ y z, ‖G' y z‖ ≤ Real.exp b) (hε : ∀ y z, ‖G' y z - G y z‖ ≤ ε) (Mv : Finset (Fin N))
    (hM : ∀ j ∉ Mv, x' j = x j) :
    errSize (weightA w (G'.submatrix x' x') - weightA w (G.submatrix x x)) ≤
      2 * ε * (∑ j, w j) + 3 * Real.exp b * √((∑ j ∈ Mv, w j) * ∑ j, w j) +
        2 * Real.exp b * ∑ j ∈ Mv, w j := by
  obtain ⟨D, hD⟩ : ∃ D, D = weightA w (G'.submatrix x' x') - weightA w (G.submatrix x x) :=
    ⟨_, rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : Fin N → ℝ, χ = fun j => if j ∈ Mv then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ j, w j := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = ∑ j ∈ Mv, w j := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε 0 0)
  have hW0 : 0 ≤ W := hW ▸ Finset.sum_nonneg fun j _ => hw j
  have hV0 : 0 ≤ V := hV ▸ Finset.sum_nonneg fun j _ => hw j
  have hVχ : ∑ j, χ j * w j = V := by
    rw [hV, hχ]
    simp [ite_mul]
  have hχ0 : ∀ j, 0 ≤ χ j := fun j => by
    rw [hχ]
    dsimp only
    split_ifs <;> norm_num
  have hnorm : ∀ i j, ‖D i j‖ = √(w i) * √(w j) * ‖G' (x' i) (x' j) - G (x i) (x j)‖ := by
    intro i j
    have e : D i j = (√(w i) : ℂ) * (√(w j) : ℂ) * (G' (x' i) (x' j) - G (x i) (x j)) := by
      rw [hD]
      simp only [weightA, rdiag, Matrix.sub_apply, mul_diagonal, diagonal_mul, submatrix_apply]
      ring
    rw [e, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h2b : ∀ i j, ‖G' (x' i) (x' j) - G (x i) (x j)‖ ≤ 2 * Real.exp b := fun i j => by
    refine (norm_sub_le _ _).trans ?_
    linarith [hG' (x' i) (x' j), hG (x i) (x j)]
  have hkeep : ∀ i j, i ∉ Mv → j ∉ Mv → ‖G' (x' i) (x' j) - G (x i) (x j)‖ ≤ ε := by
    intro i j hi hj
    rw [hM i hi, hM j hj]
    exact hε _ _
  have hsq : ∀ i j, ‖D i j‖ ^ 2 ≤
      w i * w j * (ε ^ 2 + 4 * Real.exp b ^ 2 * (χ i + χ j)) := by
    intro i j
    rw [hnorm, mul_pow, mul_pow, Real.sq_sqrt (hw i), Real.sq_sqrt (hw j)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw i) (hw j))
    by_cases h : i ∉ Mv ∧ j ∉ Mv
    · have h1 := pow_le_pow_left₀ (norm_nonneg _) (hkeep i j h.1 h.2) 2
      have h2 := mul_nonneg (by positivity : 0 ≤ 4 * Real.exp b ^ 2)
        (add_nonneg (hχ0 i) (hχ0 j))
      linarith
    · have h1 := pow_le_pow_left₀ (norm_nonneg _) (h2b i j) 2
      have h2 : 1 ≤ χ i + χ j := by
        rw [hχ]
        dsimp only
        by_cases hi : i ∈ Mv
        · rw [ite_eq_left hi]; split_ifs <;> norm_num
        · have hj : j ∈ Mv := by
            by_contra hj
            exact h ⟨hi, hj⟩
          rw [ite_eq_right hi, ite_eq_left hj]; norm_num
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * Real.exp b ^ 2)
      nlinarith [sq_nonneg ε]
  have hhs : hsSq D ≤ ε ^ 2 * W ^ 2 + 8 * Real.exp b ^ 2 * (V * W) := by
    unfold hsSq
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hsq i j).trans
      (le_of_eq ?_)
    have e : ∀ i j, w i * w j * (ε ^ 2 + 4 * Real.exp b ^ 2 * (χ i + χ j)) =
        ε ^ 2 * (w i * w j) + 4 * Real.exp b ^ 2 * ((χ i * w i) * w j) +
          4 * Real.exp b ^ 2 * (w i * (χ j * w j)) := fun i j => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hVχ, ← hW]
    ring
  have hroot : √(hsSq D) ≤ ε * W + 3 * Real.exp b * √(V * W) := by
    have h1 : 0 ≤ V * W := mul_nonneg hV0 hW0
    rw [Real.sqrt_le_left (by positivity)]
    refine hhs.trans ?_
    have h2 := Real.sq_sqrt h1
    have h3 : 0 ≤ ε * W * (3 * Real.exp b * √(V * W)) := by positivity
    have h4 : 0 ≤ Real.exp b ^ 2 * (V * W) := by positivity
    linear_combination h4 + 2 * h3 - 9 * Real.exp b ^ 2 * h2
  have hdiag : diagSum D ≤ ε * W + 2 * Real.exp b * V := by
    have h1 : ∀ j, ‖D j j‖ ≤ ε * w j + 2 * Real.exp b * (χ j * w j) := by
      intro j
      rw [hnorm, Real.mul_self_sqrt (hw j)]
      by_cases hj : j ∈ Mv
      · have h2 := mul_le_mul_of_nonneg_left (h2b j j) (hw j)
        have h3 := mul_nonneg hε0 (hw j)
        have h4 : χ j = 1 := by rw [hχ]; exact ite_eq_left hj
        rw [h4]
        linarith
      · have h2 := mul_le_mul_of_nonneg_left (hkeep j j hj hj) (hw j)
        have h4 : χ j = 0 := by rw [hχ]; exact ite_eq_right hj
        rw [h4]
        linarith
    unfold diagSum
    refine (Finset.sum_le_sum fun j _ => h1 j).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hVχ, ← hW]
  rw [← hD, ← hW, ← hV]
  unfold errSize
  linarith

end AndersonEdge
