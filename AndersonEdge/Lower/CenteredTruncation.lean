module

public import AndersonEdge.Lower.CenteredDet
public import Anderson2D.TwoGauss.Truncation

/-!
# Singular values and the truncated inverse with the scalar subtraction (§40.2)

The Schur division, the undone conjugation and the truncated inverse `J_F`. The common factor
`e^{−g∑v_i}|det L_F|` cancels in every quotient. The good event is `TruncGood`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator
open Anderson2D.TwoGauss

noncomputable section

namespace AndersonEdge.Lower

/-! ### Elementary bounds -/

/-- Singular values are nonnegative. -/
private theorem centeredTruncation_sv_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (i : ℕ) :
    0 ≤ sv M i :=
  (Matrix.toEuclideanLin M).singularValues_nonneg i

/-- Singular values are nonincreasing in the index. -/
private theorem centeredTruncation_sv_anti {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) {i i' : ℕ}
    (h : i ≤ i') : sv M i' ≤ sv M i :=
  (Matrix.toEuclideanLin M).singularValues_antitone h

/-- A matrix with orthonormal columns has operator norm at most one. -/
private theorem centeredTruncation_norm_frame_le {n j : ℕ} (U : Matrix (Fin n) (Fin j) ℂ)
    (hU : Uᴴ * U = 1) : ‖U‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self U
  rw [hU] at h
  have h1 : ‖(1 : Matrix (Fin j) (Fin j) ℂ)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp
  nlinarith [norm_nonneg U]

/-- `x ≤ e^{log⁺ x}`. -/
private theorem centeredTruncation_le_exp_posLog (x : ℝ) : x ≤ Real.exp (Real.posLog x) := by
  rcases le_or_gt x 0 with h | h
  · exact h.trans (Real.exp_pos _).le
  · calc x = Real.exp (Real.log x) := (Real.exp_log h).symm
      _ ≤ _ := Real.exp_le_exp.2 (le_max_right _ _)

/-- `Q ≥ 1`. -/
private theorem centeredTruncation_one_le_Q {n : ℕ} (σ : ℝ) (w : Fin n → ℝ) (g : ℝ) :
    1 ≤ centeredQ σ w g := by
  unfold centeredQ
  have h1 := Real.posLog_nonneg (x := ‖rdiag w‖ / σ)
  have h2 := Real.posLog_nonneg (x := |g| * ∑ i, w i)
  have h3 : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg _
  linarith

/-- An entry of a nonnegative diagonal is at most the norm of the diagonal matrix. -/
private theorem centeredTruncation_le_norm_rdiag {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    w i ≤ ‖rdiag w‖ := by
  rw [rdiag, l2_opNorm_diagonal]
  have h := norm_le_pi_norm (fun i => (w i : ℂ)) i
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

/-- `‖W^{1/2}‖ ≤ ‖W‖^{1/2}` for a diagonal matrix `W`. -/
private theorem centeredTruncation_norm_sqrt_le {n : ℕ} (w : Fin n → ℝ) :
    ‖rdiag fun i => √(w i)‖ ≤ √‖rdiag w‖ := by
  have h : ‖fun i => ((√(w i) : ℝ) : ℂ)‖ ≤ √‖rdiag w‖ := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (centeredTruncation_le_norm_rdiag w i)
  rwa [← l2_opNorm_diagonal] at h

/-- `‖W^{−1/2}‖ ≤ ‖W^{−1}‖^{1/2}` for a diagonal matrix `W`. -/
private theorem centeredTruncation_norm_sqrt_inv_le {n : ℕ} (w : Fin n → ℝ) :
    ‖rdiag fun i => (√(w i))⁻¹‖ ≤ √‖rdiag w⁻¹‖ := by
  have h := centeredTruncation_norm_sqrt_le w⁻¹
  have e : (fun i => √(w⁻¹ i)) = fun i => (√(w i))⁻¹ :=
    funext fun i => by rw [Pi.inv_apply, Real.sqrt_inv]
  rwa [e] at h

/-- The cost per column of the conjugation by `W^{1/2}`:
`‖BW^{1/2}‖‖W^{−1/2}‖ ≤ e^{log⁺(‖B‖(‖W‖‖W^{−1}‖)^{1/2})}`. -/
private theorem centeredTruncation_column_le {n m : ℕ} (B : Matrix (Fin m) (Fin n) ℂ)
    (w : Fin n → ℝ) :
    ‖B * rdiag (fun i => √(w i))‖ * ‖rdiag (fun i => (√(w i))⁻¹)‖ ≤
      Real.exp (Real.posLog (‖B‖ * √(‖rdiag w‖ * ‖rdiag w⁻¹‖))) := by
  refine le_trans ?_ (centeredTruncation_le_exp_posLog _)
  calc ‖B * rdiag (fun i => √(w i))‖ * ‖rdiag (fun i => (√(w i))⁻¹)‖
      ≤ (‖B‖ * √‖rdiag w‖) * √‖rdiag w⁻¹‖ :=
        mul_le_mul ((l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left
          (centeredTruncation_norm_sqrt_le w) (norm_nonneg _)))
          (centeredTruncation_norm_sqrt_inv_le w) (norm_nonneg _) (by positivity)
    _ = _ := by rw [Real.sqrt_mul (norm_nonneg _), mul_assoc]

/-! ### Singular frames -/

/-- Right singular frame: an orthonormal `P` of `j ≤ k` columns with
`Pᴴ(MᴴM)P = diag(s_1², …, s_j²)`. -/
private theorem centeredTruncation_right_frame {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℂ) (j : ℕ)
    (hj : j ≤ k) :
    ∃ P : Matrix (Fin k) (Fin j) ℂ, Pᴴ * P = 1 ∧
      Pᴴ * (Mᴴ * M) * P = diagonal (fun l : Fin j => ((sv M l : ℝ) : ℂ) ^ 2) := by
  set T := toEuclideanLin M with hT
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin k)) = k := finrank_euclideanSpace_fin
  set b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn with hb
  set P : Matrix (Fin k) (Fin j) ℂ := Matrix.of fun r l => b (Fin.castLE hj l) r with hP
  have hTT : toEuclideanLin (Mᴴ * M) = LinearMap.adjoint T ∘ₗ T := by
    rw [hT, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    ext v r
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hinner : ∀ l l' : Fin k, ∑ r, star (b l r) * b l' r = if l = l' then 1 else 0 := by
    intro l l'
    rw [← b.inner_eq_ite, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp [mul_comm]
  have hcol : ∀ r (l' : Fin j), ((Mᴴ * M) * P) r l' =
      ((sv M l' : ℝ) : ℂ) ^ 2 * b (Fin.castLE hj l') r := by
    intro r l'
    have h1 : ((Mᴴ * M) * P) r l' = (toEuclideanLin (Mᴴ * M) (b (Fin.castLE hj l'))) r := by
      simp [Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, hP]
    have h3 := T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hn (Fin.castLE hj l')
    rw [← hb] at h3
    rw [h1, hTT, h3]
    have h2 := T.sq_singularValues_fin hn (Fin.castLE hj l')
    simp only [Fin.val_castLE] at h2
    rw [sv, ← hT, ← h2]
    simp
  refine ⟨P, ?_, ?_⟩
  · ext l l'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [conjTranspose_apply, hP, Matrix.of_apply]
    rw [hinner]
    simp [Fin.castLE_inj]
  · ext l l'
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.diagonal_apply]
    simp_rw [hcol]
    simp only [conjTranspose_apply, hP, Matrix.of_apply]
    simp_rw [mul_left_comm _ (((sv M l' : ℝ) : ℂ) ^ 2), ← Finset.mul_sum, hinner]
    by_cases h : l = l'
    · subst h
      simp
    · simp [h, Fin.castLE_inj]

/-- Left and right singular frames of the first `j` singular values, when these are positive:
`V'ᴴMP = diag(s_1, …, s_j)`. -/
private theorem centeredTruncation_frames {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℂ) (j : ℕ)
    (hj : j ≤ k) (hpos : ∀ l < j, 0 < sv M l) :
    ∃ P : Matrix (Fin k) (Fin j) ℂ, ∃ V' : Matrix (Fin m) (Fin j) ℂ,
      Pᴴ * P = 1 ∧ V'ᴴ * V' = 1 ∧
        V'ᴴ * M * P = diagonal (fun l : Fin j => ((sv M l : ℝ) : ℂ)) := by
  obtain ⟨P, hP, hdiag⟩ := centeredTruncation_right_frame M j hj
  set Dinv : Matrix (Fin j) (Fin j) ℂ := diagonal fun l => (((sv M l)⁻¹ : ℝ) : ℂ) with hDinv
  set S2 : Matrix (Fin j) (Fin j) ℂ := diagonal fun l => ((sv M l : ℝ) : ℂ) ^ 2 with hS2
  have hne : ∀ l : Fin j, ((sv M l : ℝ) : ℂ) ≠ 0 := fun l =>
    Complex.ofReal_ne_zero.2 (hpos l l.isLt).ne'
  have hDh : Dinvᴴ = Dinv := by
    rw [hDinv, diagonal_conjTranspose]
    refine congrArg diagonal (funext fun l => ?_)
    rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  have hG : Pᴴ * (Mᴴ * (M * P)) = S2 := by
    rw [← hdiag]
    simp only [Matrix.mul_assoc]
  have h1 : Dinv * S2 * Dinv = 1 := by
    rw [hDinv, hS2, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg diagonal (funext fun l => ?_)
    have := hne l
    push_cast
    field_simp
  have h2 : Dinv * S2 = diagonal (fun l : Fin j => ((sv M l : ℝ) : ℂ)) := by
    rw [hDinv, hS2, diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun l => ?_)
    have := hne l
    push_cast
    field_simp
  refine ⟨P, M * P * Dinv, hP, ?_, ?_⟩
  · calc (M * P * Dinv)ᴴ * (M * P * Dinv) = Dinvᴴ * (Pᴴ * (Mᴴ * (M * P))) * Dinv := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hG, hDh, h1]
  · calc (M * P * Dinv)ᴴ * M * P = Dinvᴴ * (Pᴴ * (Mᴴ * (M * P))) := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hG, hDh, h2]

/-! ### The two steps of §40.2 -/

/-- §40.2: the size `k` bound of (40.4) [eq:D15] divided by the budget of order `⌊k/2⌋` gives
`s_{⌊k/2⌋+1}(BL_F^{−1}U_D) ≥ e^{−R}` for one real shift `v` with `|v_i| ≤ w_i`. -/
theorem sv_resolvent_centered {n m k : ℕ} (R ε : ℝ) (C : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin m) (Fin n) ℂ) (U : Matrix (Fin n) (Fin k) ℂ) (V : Matrix (Fin m) (Fin k) ℂ)
    (v w : Fin n → ℝ) (σ g H : ℝ) (hR : 600 ≤ R) (hk : 9 ≤ k) (hkn : k ≤ n) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 1000000) (hσ : 0 < σ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hw0 : ∀ i, 0 < w i)
    (hv : ∀ i, |v i| ≤ w i) (hHR : (H + 1) * centeredQ σ w g ≤ ε * k * R)
    (hBR : (1 + Real.posLog (‖B‖ * √(‖rdiag w‖ * ‖rdiag w⁻¹‖))) * centeredQ σ w g ≤ ε * R)
    (hH : CenteredBudget k C w g H) (hL : IsUnit (1 + rdiag v * C).det)
    (hF : Real.exp (-(k * R / 100)) ≤ Real.exp (-(g * ∑ i, v i)) *
      ‖(bordered (1 + rdiag v * C) U (Vᴴ * B)).det‖) :
    Real.exp (-R) ≤ sv (B * (1 + rdiag v * C)⁻¹ * U) (k / 2) := by
  set L := 1 + rdiag v * C with hLdef
  set M := B * L⁻¹ * U with hM
  set j := k / 2 with hjdef
  have hjk : j ≤ k := Nat.div_le_self k 2
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hR0 : 0 < R := by linarith
  have hQ1 := centeredTruncation_one_le_Q σ w g
  set Q := centeredQ σ w g with hQdef
  set Λ := Real.posLog (‖B‖ * √(‖rdiag w‖ * ‖rdiag w⁻¹‖)) with hΛdef
  have hΛ0 : 0 ≤ Λ := Real.posLog_nonneg
  have hH0 : 0 ≤ H := (centeredBudget_zero C w H).2 g hH
  have hHk : H ≤ ε * k * R :=
    (le_add_of_nonneg_right zero_le_one).trans
      ((le_mul_of_one_le_right (by linarith) hQ1).trans hHR)
  have hΛR : Λ ≤ ε * R :=
    (le_add_of_nonneg_left zero_le_one).trans
      ((le_mul_of_one_le_right (by linarith) hQ1).trans hBR)
  set E := Real.exp (-(g * ∑ i, v i)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  -- the bordered determinant with the frames `U`, `V`
  have hS1 : ‖(bordered L U (Vᴴ * B)).det‖ ≤ ‖L.det‖ * ∏ i ∈ Finset.range k, sv M i := by
    rw [bordered_det_eq_schur L U (Vᴴ * B) hL, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_det_eq_prod_sv]
    refine Finset.prod_le_prod₀ (fun _ _ => centeredTruncation_sv_nonneg _ _) fun i _ => ?_
    have h := sv_mul_mul_le Vᴴ M (1 : Matrix (Fin k) (Fin k) ℂ) i
    have he : Vᴴ * M * (1 : Matrix (Fin k) (Fin k) ℂ) = Vᴴ * B * L⁻¹ * U := by
      rw [Matrix.mul_one, hM]
      simp only [Matrix.mul_assoc]
    rw [he] at h
    have hVn : ‖Vᴴ‖ ≤ 1 := by
      rw [l2_opNorm_conjTranspose]
      exact centeredTruncation_norm_frame_le V hV
    have h1n : ‖(1 : Matrix (Fin k) (Fin k) ℂ)‖ ≤ 1 :=
      centeredTruncation_norm_frame_le 1 (by rw [conjTranspose_one, Matrix.one_mul])
    have hs := centeredTruncation_sv_nonneg M i
    calc sv (Vᴴ * B * L⁻¹ * U) i ≤ ‖Vᴴ‖ * ‖(1 : Matrix (Fin k) (Fin k) ℂ)‖ * sv M i := h
      _ ≤ 1 * 1 * sv M i := by gcongr
      _ = sv M i := by ring
  have hchain0 : Real.exp (-(k * R / 100)) ≤
      E * (‖L.det‖ * ∏ i ∈ Finset.range k, sv M i) :=
    hF.trans (mul_le_mul_of_nonneg_left hS1 hE0.le)
  have hpos : ∀ l < k, 0 < sv M l := by
    intro l hl
    by_contra h
    have h0 : sv M l = 0 := le_antisymm (not_lt.1 h) (centeredTruncation_sv_nonneg M l)
    have h1 : ∏ i ∈ Finset.range k, sv M i = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.2 hl) h0
    rw [h1, mul_zero, mul_zero] at hchain0
    exact absurd hchain0 (not_le.2 (Real.exp_pos _))
  -- the frames of the first `j` singular values
  obtain ⟨P, V', hP, hV', hdiag⟩ :=
    centeredTruncation_frames M j hjk fun l hl => hpos l (by omega)
  set U' := U * P with hU'def
  have hU' : U'ᴴ * U' = 1 := by
    rw [hU'def, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U P, hU,
      Matrix.one_mul, hP]
  have hB2 : E * (‖L.det‖ * ∏ i ∈ Finset.range j, sv M i) ≤ Real.exp (H + j * Λ) := by
    have hdet : (bordered L U' (V'ᴴ * B)).det = L.det * ∏ i : Fin j, ((sv M i : ℝ) : ℂ) := by
      rw [bordered_det_eq_schur L U' (V'ᴴ * B) hL]
      have e : V'ᴴ * B * L⁻¹ * U' = V'ᴴ * M * P := by
        rw [hU'def, hM]
        simp only [Matrix.mul_assoc]
      rw [e, hdiag, det_diagonal]
    have hbd := bordered_centered_le C B w g H hw0 hH hjk (fun i => ((v i : ℝ) : ℂ))
      (fun i => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        linarith [hv i, hw0 i]) U' V' hU' hV'
    have hLv : 1 + diagonal (fun i => ((v i : ℝ) : ℂ)) * C = L := by rw [hLdef, rdiag]
    simp only [Complex.ofReal_re] at hbd
    rw [hLv, hdet, norm_mul, norm_prod] at hbd
    simp only [Complex.norm_real, Real.norm_eq_abs] at hbd
    rw [Fin.prod_univ_eq_prod_range (fun i => |sv M i|) j,
      Finset.prod_congr rfl fun i _ => abs_of_nonneg (centeredTruncation_sv_nonneg M i)] at hbd
    refine hbd.trans ?_
    calc Real.exp H * (‖B * rdiag (fun i => √(w i))‖ * ‖rdiag (fun i => (√(w i))⁻¹)‖) ^ j
        ≤ Real.exp H * Real.exp Λ ^ j :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (centeredTruncation_column_le B w) j) (Real.exp_pos _).le
      _ = Real.exp (H + j * Λ) := by rw [← Real.exp_natCast_mul, ← Real.exp_add]
  have hsplit : ∏ i ∈ Finset.range k, sv M i =
      (∏ i ∈ Finset.range j, sv M i) * ∏ i ∈ Finset.Ico j k, sv M i :=
    (Finset.prod_range_mul_prod_Ico _ hjk).symm
  have htail : ∏ i ∈ Finset.Ico j k, sv M i ≤ sv M j ^ (k - j) := by
    calc ∏ i ∈ Finset.Ico j k, sv M i ≤ ∏ i ∈ Finset.Ico j k, sv M j :=
          Finset.prod_le_prod₀ (fun _ _ => centeredTruncation_sv_nonneg _ _) fun i hi =>
            centeredTruncation_sv_anti M (Finset.mem_Ico.1 hi).1
      _ = sv M j ^ (k - j) := by rw [Finset.prod_const, Nat.card_Ico]
  have hchain : Real.exp (-(k * R / 100)) ≤ Real.exp (H + j * Λ) * sv M j ^ (k - j) := by
    have hp0 : 0 ≤ ∏ i ∈ Finset.Ico j k, sv M i :=
      Finset.prod_nonneg fun _ _ => centeredTruncation_sv_nonneg _ _
    calc Real.exp (-(k * R / 100)) ≤ E * (‖L.det‖ * ∏ i ∈ Finset.range k, sv M i) := hchain0
      _ = E * (‖L.det‖ * ∏ i ∈ Finset.range j, sv M i) * ∏ i ∈ Finset.Ico j k, sv M i := by
          rw [hsplit]
          ring
      _ ≤ Real.exp (H + j * Λ) * sv M j ^ (k - j) :=
          mul_le_mul hB2 htail hp0 (Real.exp_pos _).le
  by_contra hlt
  push Not at hlt
  have hkj : k - j ≠ 0 := by omega
  have hpow : sv M j ^ (k - j) < Real.exp (-R) ^ (k - j) :=
    pow_lt_pow_left₀ hlt (centeredTruncation_sv_nonneg M j) hkj
  rw [← Real.exp_natCast_mul] at hpow
  have hfin : Real.exp (-(k * R / 100)) <
      Real.exp (H + j * Λ + ((k - j : ℕ) : ℝ) * -R) := by
    rw [Real.exp_add (H + j * Λ)]
    exact hchain.trans_lt (mul_lt_mul_of_pos_left hpow (Real.exp_pos _))
  rw [Real.exp_lt_exp, Nat.cast_sub hjk] at hfin
  have hj2 : 2 * (j : ℝ) ≤ k := by exact_mod_cast (show 2 * j ≤ k by omega)
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have h1 : (j : ℝ) * Λ ≤ k / 2 * (1 / 1000000 * R) :=
    mul_le_mul (by linarith) (hΛR.trans (mul_le_mul_of_nonneg_right hε' hR0.le)) hΛ0
      (by positivity)
  have h2 : H ≤ 1 / 1000000 * (k * R) := by
    refine hHk.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hε' (by positivity)
  have h3 : (k : ℝ) / 2 * R ≤ (k - j) * R :=
    mul_le_mul_of_nonneg_right (by linarith) hR0.le
  have h4 : 0 < (k : ℝ) * R := by positivity
  linarith

/-- The similarity of §40.2: `W^{−1/2}(I + diag(v)C)W^{1/2} = I + diag(v/w)W^{1/2}CW^{1/2}` for
positive weights. -/
private theorem centeredTruncation_conj {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (v w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) :
    rdiag (fun i => (√(w i))⁻¹) * (1 + rdiag v * C) * rdiag (fun i => √(w i)) =
      1 + diagonal (fun i => ((v i / w i : ℝ) : ℂ)) * weightA w C := by
  have hs : ∀ i, (√(w i) : ℂ) ≠ 0 := fun i =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hw i)).ne'
  have h1 : rdiag (fun i => (√(w i))⁻¹) * rdiag (fun i => √(w i)) = 1 := by
    rw [rdiag, rdiag, diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg diagonal (funext fun i => ?_)
    rw [Complex.ofReal_inv, inv_mul_cancel₀ (hs i)]
  have h2 : rdiag (fun i => (√(w i))⁻¹) * rdiag v =
      diagonal (fun i => ((v i / w i : ℝ) : ℂ)) * rdiag (fun i => √(w i)) := by
    rw [rdiag, rdiag, rdiag, diagonal_mul_diagonal, diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun i => ?_)
    have hq : (√(w i) : ℂ) * (√(w i) : ℂ) = (w i : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw i).le]
    have hw' : (w i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hw i).ne'
    have hsi := hs i
    rw [Complex.ofReal_div, Complex.ofReal_inv]
    field_simp
    linear_combination (-(v i : ℂ)) * hq
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h1, weightA]
  refine congrArg (fun X => 1 + X) ?_
  simp only [← Matrix.mul_assoc]
  rw [h2]

/-- §40.2: the unbordered bound of (40.4) [eq:D15] allows fewer than `⌈k/300⌉` singular values of
`L_F = I + diag(v)C` below `e^{−R}`. -/
theorem sv_lower_centered {n k : ℕ} (R ε : ℝ) (C : Matrix (Fin n) (Fin n) ℂ) (v w : Fin n → ℝ)
    (σ g H : ℝ) (hR : 600 ≤ R) (hk : 9 ≤ k) (hkn : k ≤ n) (hε : 0 < ε) (hε' : ε ≤ 1 / 1000000)
    (hσ : 0 < σ) (hw0 : ∀ i, 0 < w i) (hv : ∀ i, |v i| ≤ w i)
    (hW : Real.posLog (‖rdiag w‖ + ‖rdiag w⁻¹‖) ≤ ε * R)
    (hHR : (H + 1) * centeredQ σ w g ≤ ε * k * R) (hH : CenteredBudget k C w g H)
    (hdet : Real.exp (-(k * R / 400)) ≤
      Real.exp (-(g * ∑ i, v i)) * ‖(1 + rdiag v * C).det‖) :
    Real.exp (-R) ≤ sv (1 + rdiag v * C) (n - (k + 299) / 300) := by
  set L := 1 + rdiag v * C with hLdef
  set p := (k + 299) / 300 with hp
  have hp1 : 1 ≤ p := by omega
  have hpk : p ≤ k := by omega
  have hpn : p ≤ n := hpk.trans hkn
  have hR0 : 0 < R := by linarith
  have hQ1 := centeredTruncation_one_le_Q σ w g
  have hH0 : 0 ≤ H := (centeredBudget_zero C w H).2 g hH
  have hHk : H ≤ ε * k * R :=
    (le_add_of_nonneg_right zero_le_one).trans
      ((le_mul_of_one_le_right (by linarith) hQ1).trans hHR)
  set E := Real.exp (-(g * ∑ i, v i)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  -- the conjugated matrix `I + diag(v/w)W^{1/2}CW^{1/2}`
  set D₀ : Fin n → ℂ := fun i => ((v i / w i : ℝ) : ℂ) with hD₀def
  set Lt := 1 + diagonal D₀ * weightA w C with hLt
  set S := rdiag (fun i => √(w i)) with hS
  set S' := rdiag (fun i => (√(w i))⁻¹) with hS'
  have hconj : S' * L * S = Lt := centeredTruncation_conj C v w hw0
  have hSS : S' * S = 1 := by
    rw [hS, hS', rdiag, rdiag, diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg diagonal (funext fun i => ?_)
    rw [Complex.ofReal_inv,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hw0 i)).ne')]
  have hD₀ : ∀ i, ‖D₀ i‖ ≤ 4 := by
    intro i
    have h1 : |v i / w i| ≤ 1 := by
      rw [abs_div, abs_of_pos (hw0 i), div_le_one (hw0 i)]
      exact hv i
    simp only [hD₀def, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hsum : ∑ i, (D₀ i).re * w i = ∑ i, v i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hD₀def, Complex.ofReal_re]
    exact div_mul_cancel₀ _ (hw0 i).ne'
  have hbud := hH D₀ hD₀ p hpk
  rw [hsum] at hbud
  have hdetLt : Lt.det = L.det := by
    rw [← hconj, det_mul, det_mul, mul_right_comm, ← det_mul, hSS, det_one, one_mul]
  -- `e^{−g∑v_i}|det L| ≤ e^H s_{n−p+1}(L̃)^p`
  set s := sv Lt (n - p) with hsdef
  have hs0 : 0 ≤ s := centeredTruncation_sv_nonneg _ _
  have hprod : E * ‖L.det‖ ≤ Real.exp H * s ^ p := by
    have htail : ∏ i ∈ Finset.Ico (n - p) n, sv Lt i ≤ s ^ p := by
      calc ∏ i ∈ Finset.Ico (n - p) n, sv Lt i ≤ ∏ i ∈ Finset.Ico (n - p) n, s :=
            Finset.prod_le_prod₀ (fun _ _ => centeredTruncation_sv_nonneg _ _) fun i hi =>
              centeredTruncation_sv_anti Lt (Finset.mem_Ico.1 hi).1
        _ = s ^ p := by
            rw [Finset.prod_const, Nat.card_Ico, Nat.sub_sub_self hpn]
    rw [← hdetLt, norm_det_eq_prod_sv, ← Finset.prod_range_mul_prod_Ico _ (Nat.sub_le n p),
      ← mul_assoc]
    exact mul_le_mul hbud htail
      (Finset.prod_nonneg fun _ _ => centeredTruncation_sv_nonneg _ _) (Real.exp_pos _).le
  -- `s_{n−p+1}(L̃) ≤ ‖W^{−1/2}‖‖W^{1/2}‖ s_{n−p+1}(L)`
  have hcomp := sv_mul_mul_le S' L S (n - p)
  rw [hconj, ← hsdef] at hcomp
  set K := ‖S'‖ * ‖S‖ with hKdef
  have hK : K ≤ Real.exp (ε * R) := by
    have ha := norm_nonneg (rdiag w)
    have hb := norm_nonneg (rdiag w⁻¹)
    have h3 : √‖rdiag w⁻¹‖ * √‖rdiag w‖ ≤ ‖rdiag w‖ + ‖rdiag w⁻¹‖ := by
      rw [← Real.sqrt_mul hb]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith only [ha, hb, mul_nonneg ha hb]
    calc K ≤ √‖rdiag w⁻¹‖ * √‖rdiag w‖ :=
          mul_le_mul (centeredTruncation_norm_sqrt_inv_le w)
            (centeredTruncation_norm_sqrt_le w) (norm_nonneg _) (Real.sqrt_nonneg _)
      _ ≤ ‖rdiag w‖ + ‖rdiag w⁻¹‖ := h3
      _ ≤ _ := (centeredTruncation_le_exp_posLog _).trans (Real.exp_le_exp.2 hW)
  set t := sv L (n - p) with htdef
  by_contra hlt
  push Not at hlt
  have hst : s < Real.exp (ε * R - R) := by
    calc s ≤ K * t := hcomp
      _ ≤ Real.exp (ε * R) * t :=
          mul_le_mul_of_nonneg_right hK (centeredTruncation_sv_nonneg _ _)
      _ < Real.exp (ε * R) * Real.exp (-R) := mul_lt_mul_of_pos_left hlt (Real.exp_pos _)
      _ = Real.exp (ε * R - R) := by rw [← Real.exp_add, sub_eq_add_neg]
  have hpow : s ^ p < Real.exp (ε * R - R) ^ p := pow_lt_pow_left₀ hst hs0 (by omega)
  rw [← Real.exp_natCast_mul] at hpow
  have hfin : Real.exp (-(k * R / 400)) < Real.exp (H + p * (ε * R - R)) := by
    rw [Real.exp_add]
    exact (hdet.trans hprod).trans_lt (mul_lt_mul_of_pos_left hpow (Real.exp_pos _))
  rw [Real.exp_lt_exp] at hfin
  -- the exponent: `k ≤ 300p` and `H ≤ εkR`
  have hkp : (k : ℝ) ≤ 300 * p := by exact_mod_cast (show k ≤ 300 * p by omega)
  have hp1' : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have hkR : (k : ℝ) * R ≤ 300 * p * R := mul_le_mul_of_nonneg_right hkp hR0.le
  have h1 : H ≤ 1 / 1000000 * (300 * p * R) := by
    refine hHk.trans ?_
    rw [mul_assoc]
    exact mul_le_mul hε' hkR (by positivity) (by norm_num)
  have h2 : (p : ℝ) * (ε * R) ≤ p * (1 / 1000000 * R) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hε' hR0.le) (by positivity)
  have hpR : 0 < (p : ℝ) * R := by positivity
  linarith

/-! ### The event -/

/-- Under the uniform law of (39.3) [eq:D10] every coordinate is at most `a` in modulus. -/
private theorem centeredTruncation_ae_le {n : ℕ} {a : ℝ} (ha : 0 < a) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n => intervalLaw a), ∀ i, |x i| ≤ a := by
  have := (halfMoment_interval ha).1
  refine ae_all_iff.2 fun i => ?_
  have h1 : ∀ᵐ t ∂(intervalLaw a), |t| ≤ a := by
    unfold intervalLaw
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact abs_le.2 ht
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => intervalLaw a) i).ae h1

/-- The union bound: with `kR ≥ 5400`, `ε ≤ 10^{−6}` and `c ≤ e^{εkR}` lists, the event for
`det L_F` and the `c` events for the bordered determinants together have probability at most
`e^{−kR/1500}`. -/
private theorem centeredTruncation_union_le (R ε : ℝ) (k c : ℕ) (hR : 600 ≤ R) (hk : 9 ≤ k)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 1000000) (hc : Real.log c ≤ ε * k * R) :
    (1 + (c : ℝ)) * Real.exp (-(k * R / 1000)) ≤ Real.exp (-(1 / 1500 * k * R)) := by
  have hk' : (9 : ℝ) ≤ k := by exact_mod_cast hk
  have hR0 : 0 < R := by linarith
  have hcle : (c : ℝ) ≤ Real.exp (ε * k * R) := by
    rcases (Nat.cast_nonneg (α := ℝ) c).eq_or_lt with h | h
    · rw [← h]
      exact (Real.exp_pos _).le
    · calc (c : ℝ) = Real.exp (Real.log c) := (Real.exp_log h).symm
        _ ≤ _ := Real.exp_le_exp.2 hc
  have h1 : 1 ≤ Real.exp (ε * k * R) := Real.one_le_exp (by positivity)
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 : 1 + (c : ℝ) ≤ Real.exp (1 + ε * k * R) := by
    rw [Real.exp_add]
    calc 1 + (c : ℝ) ≤ 2 * Real.exp (ε * k * R) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have hkR : 5400 ≤ (k : ℝ) * R := by nlinarith
  have hεkR : ε * k * R ≤ 1 / 1000000 * (k * R) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hε' (by positivity)
  calc (1 + (c : ℝ)) * Real.exp (-(k * R / 1000))
      ≤ Real.exp (1 + ε * k * R) * Real.exp (-(k * R / 1000)) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = Real.exp (1 + ε * k * R + -(k * R / 1000)) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- §40.2: outside probability `e^{−ckR}` the first perturbation has a truncated inverse `J_F` with
`‖J_F‖ ≤ e^R`, `J_FL_F` an orthogonal projection with kernel of dimension less than `k/300`, and
`⌊0.48k⌋` singular values of `BJ_F` on every list at least `e^{−R}`. -/
theorem centered_truncation : ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ R₀ : ℝ, ∃ k₀ : ℕ,
    ∀ R : ℝ, R₀ ≤ R → ∀ k : ℕ, k₀ ≤ k → ∀ n : ℕ, k ≤ n → ∀ m : ℕ,
    ∀ (C : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin n) ℂ)
      (𝒟 : Finset (Finset (Fin n))) (U : Finset (Fin n) → Matrix (Fin n) (Fin k) ℂ)
      (d : Fin n → ℝ) (σ a : ℝ) (w : Fin n → ℝ) (g H ℓ : ℝ),
    0 < σ → σ ≤ a → a ≤ 2 * σ → Real.log 𝒟.card ≤ ε * k * R → (∀ D ∈ 𝒟, IsFrame (U D) D) →
    (∀ i, |d i| + a ≤ w i) → Real.posLog (‖rdiag w‖ + ‖rdiag w⁻¹‖) ≤ ε * R →
    (H + 1) * centeredQ σ w g ≤ ε * k * R → 0 ≤ ℓ →
    (∀ D ∈ 𝒟, Real.exp (-ℓ) ≤ sv (B * U D) (k - 1)) →
    (1 + Real.posLog (‖B‖ * √(‖rdiag w‖ * ‖rdiag w⁻¹‖)) + ℓ) * centeredQ σ w g ≤ ε * R →
    CenteredBudget k C w g H →
    (Measure.pi fun _ : Fin n => intervalLaw a) {x | ¬ TruncGood k R σ C B 𝒟 d x} ≤
      ENNReal.ofReal (Real.exp (-(c * k * R))) := by
  obtain ⟨εA, hεA, hA⟩ := centered_bordered_event
  obtain ⟨εC, hεC, hC⟩ := centered_det_event
  refine ⟨1 / 1500, by norm_num, min (min εA εC) (1 / 1000000),
    lt_min (lt_min hεA hεC) (by norm_num), 600, 9, ?_⟩
  intro R hR k hk n hkn m C B 𝒟 U d σ a w g H ℓ hσ hσa ha2 hcard hU hdw hW hHQ hℓ hgram hcol hbud
  set ε := min (min εA εC) (1 / 1000000 : ℝ) with hεdef
  have hε : 0 < ε := lt_min (lt_min hεA hεC) (by norm_num)
  have hεA' : ε ≤ εA := (min_le_left _ _).trans (min_le_left _ _)
  have hεC' : ε ≤ εC := (min_le_left _ _).trans (min_le_right _ _)
  have hε6 : ε ≤ 1 / 1000000 := min_le_right _ _
  have ha : 0 < a := hσ.trans_le hσa
  have hw0 : ∀ i, 0 < w i := fun i =>
    ha.trans_le ((le_add_of_nonneg_left (abs_nonneg _)).trans (hdw i))
  have hV : ∀ D ∈ 𝒟, ∃ V : Matrix (Fin m) (Fin k) ℂ,
      Vᴴ * V = 1 ∧ V * Vᴴ * (B * U D) = B * U D :=
    fun D hD => exists_range_frame _ ((Real.exp_pos _).trans_le (hgram D hD))
  choose! V hV1 hV2 using hV
  -- the events of (40.4) [eq:D15]
  have hAev := fun D (hD : D ∈ 𝒟) =>
    hA ε hε hεA' R hR k hk n hkn m C B (U D) (V D) d σ a w g H ℓ hσ hσa ha2 (hU D hD).1
      (hV1 D hD) (hV2 D hD) hdw hHQ hℓ (hgram D hD) hcol hbud
  have hCev := hC ε hε hεC' R hR k hk n hkn C d σ a w g H hσ hσa ha2 hdw hHQ hbud
  -- off these events the good event holds
  have hgood : ∀ x : Fin n → ℝ, (∀ i, |x i| ≤ a) →
      Real.exp (-(k * R / 400)) ≤ Real.exp (-(g * ∑ i, (d i + x i))) *
        ‖(1 + rdiag (d + x) * C).det‖ →
      (∀ D ∈ 𝒟, Real.exp (-(k * R / 100)) ≤ Real.exp (-(g * ∑ i, (d i + x i))) *
        ‖(bordered (1 + rdiag (d + x) * C) (U D) ((V D)ᴴ * B)).det‖) →
      TruncGood k R σ C B 𝒟 d x := by
    intro x hx hdet hF
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hcut : ∀ i, |x i| ≤ σ * R * n := fun i => by
      have h1 : 2 ≤ R * n :=
        le_trans (by linarith) (le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ R) hn)
      have h2 := mul_le_mul_of_nonneg_left h1 hσ.le
      rw [mul_assoc]
      linarith [hx i]
    have hv : ∀ i, |(d + x) i| ≤ w i := fun i => by
      rw [Pi.add_apply]
      linarith [abs_add_le (d i) (x i), hx i, hdw i]
    have hsum : ∑ i, (d + x) i = ∑ i, (d i + x i) :=
      Finset.sum_congr rfl fun i _ => Pi.add_apply d x i
    have hL : IsUnit (1 + rdiag (d + x) * C).det := by
      refine isUnit_iff_ne_zero.2 fun h => ?_
      rw [h, norm_zero, mul_zero] at hdet
      exact absurd hdet (not_le.2 (Real.exp_pos _))
    have hcol' : (1 + Real.posLog (‖B‖ * √(‖rdiag w‖ * ‖rdiag w⁻¹‖))) * centeredQ σ w g ≤
        ε * R :=
      le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hℓ)
        (zero_le_one.trans (centeredTruncation_one_le_Q σ w g))) hcol
    refine truncGood_of_sv R σ C B 𝒟 U d x (by omega) hkn hcut hU hL ?_ fun D hD => ?_
    · exact sv_lower_centered R ε C (d + x) w σ g H hR hk hkn hε hε6 hσ hw0 hv hW hHQ hbud
        (by rwa [hsum])
    · exact sv_resolvent_centered R ε C B (U D) (V D) (d + x) w σ g H hR hk hkn hε hε6 hσ
        (hU D hD).1 (hV1 D hD) hw0 hv hHQ hcol' hbud hL (by rw [hsum]; exact hF D hD)
  -- the union bound over `det L_F` and the lists
  set μ := Measure.pi fun _ : Fin n => intervalLaw a with hμ
  set SC := {x : Fin n → ℝ | Real.exp (-(g * ∑ i, (d i + x i))) *
    ‖(1 + rdiag (d + x) * C).det‖ < Real.exp (-(k * R / 400))} with hSC
  set SA := fun D => {x : Fin n → ℝ | Real.exp (-(g * ∑ i, (d i + x i))) *
    ‖(bordered (1 + rdiag (d + x) * C) (U D) ((V D)ᴴ * B)).det‖ <
      Real.exp (-(k * R / 100))} with hSA
  have hsub : μ {x | ¬ TruncGood k R σ C B 𝒟 d x} ≤ μ (SC ∪ ⋃ D ∈ 𝒟, SA D) := by
    refine measure_mono_ae ?_
    filter_upwards [centeredTruncation_ae_le (n := n) ha] with x hx hbad
    refine Classical.byContradiction fun hno => hbad (hgood x hx ?_ ?_)
    · exact not_lt.1 fun h => hno (Or.inl h)
    · exact fun D hD => not_lt.1 fun h => hno (Or.inr (Set.mem_biUnion hD h))
  have hb0 : 0 ≤ Real.exp (-(k * R / 1000)) := (Real.exp_pos _).le
  calc μ {x | ¬ TruncGood k R σ C B 𝒟 d x} ≤ μ (SC ∪ ⋃ D ∈ 𝒟, SA D) := hsub
    _ ≤ μ SC + ∑ D ∈ 𝒟, μ (SA D) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _))
    _ ≤ ENNReal.ofReal (Real.exp (-(k * R / 1000))) +
          ∑ D ∈ 𝒟, ENNReal.ofReal (Real.exp (-(k * R / 1000))) :=
        add_le_add hCev (Finset.sum_le_sum hAev)
    _ = ENNReal.ofReal ((1 + (𝒟.card : ℝ)) * Real.exp (-(k * R / 1000))) := by
        rw [Finset.sum_const, nsmul_eq_mul, add_mul, one_mul,
          ENNReal.ofReal_add hb0 (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (Real.exp (-(1 / 1500 * k * R))) :=
        ENNReal.ofReal_le_ofReal
          (centeredTruncation_union_le R ε k 𝒟.card hR hk hε hε6 hcard)

end AndersonEdge.Lower
