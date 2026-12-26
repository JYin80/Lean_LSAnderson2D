module

public import AndersonEdge.Pins.PairMoment
public import AndersonEdge.Pins.Signed

/-!
# The signed pair averaged over all pins

The reduction of (48.6) [eq:P64] to (48.3) [eq:P61] and (48.5) [eq:P63] for a complex symmetric
matrix with a height, §48.3 [sub:fractional-3].
-/

@[expose] public section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace AndersonEdge.Pins

open Anderson2D.Boundary (vecSq)

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-! ### The coefficients of the pair -/

/-- The squared norm of a vector is not negative. -/
private theorem spair_vecSq_nonneg {n : Type*} [Fintype n] (x : n → ℂ) : 0 ≤ vecSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype ι] in
/-- The coefficients of the pair are passive. -/
private theorem spair_pairZ_im {w : ℝ} (hw : 0 ≤ w) (i j : ι) (t : ι → ℝ) (l : ι) :
    (pairZ w 0 i j t l).im ≤ 0 := by
  unfold pairZ
  split_ifs <;> simp [hw]

omit [Fintype ι] in
/-- The coefficients of the pair do not depend on the two pins of the pair. -/
private theorem spair_pairZ_update (w x y : ℝ) (i j : ι) (t : ι → ℝ) :
    pairZ w 0 i j (Function.update (Function.update t i x) j y) = pairZ w 0 i j t := by
  funext l
  unfold pairZ
  split_ifs with hl
  · rfl
  · rw [not_or] at hl
    rw [Function.update_of_ne hl.2, Function.update_of_ne hl.1]

/-- The compression to the pair `i, j` with the damping `-i w` there and real pins elsewhere. -/
def pairY (A : Matrix V V ℂ) (J : Matrix V ι ℝ) (w : ℝ) (i j : ι) (t : ι → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (arrY A J (pairZ w 0 i j t)).submatrix ![i, j] ![i, j]

/-- The readings at real pins of the pair, from those with the damping `-i w` at the pair. -/
theorem pair_split {ε w : ℝ} (hε : 0 < ε) (hw : 0 < w) {A : Matrix V V ℂ} (h : HasHeight ε A)
    (J : Matrix V ι ℝ) {i j : ι} (hij : i ≠ j) (t : ι → ℝ) (q : V → ℂ) :
    ![arrR A J (pinC t) q i, arrR A J (pinC t) q j] =
      pairResp (pairY A J w i j t) w ![arrR A J (pairZ w 0 i j t) q i,
        arrR A J (pairZ w 0 i j t) q j] ![t i, t j] := by
  obtain ⟨z, hz⟩ : ∃ z, z = pairZ w 0 i j t := ⟨_, rfl⟩
  have hpY : pairY A J w i j t = (arrY A J z).submatrix ![i, j] ![i, j] := by
    rw [hz, pairY]
  rw [← hz]
  have him : ∀ l, (z l).im ≤ 0 := fun l => by
    rw [hz]
    exact spair_pairZ_im hw.le i j t l
  have him' : ∀ l, (pinC t l).im ≤ 0 := fun l => by simp [pinC]
  obtain ⟨-, hupd, hdet⟩ := arr_update hε h J him him' q
  set v := arrR A J (pinC t) q with hv
  set u := arrR A J z q with hu
  set Y := arrY A J z with hY
  obtain ⟨d, hd⟩ : ∃ d : Fin 2 → ℂ, d = fun l => ((![t i, t j] l : ℝ) : ℂ) + w * Complex.I :=
    ⟨_, rfl⟩
  have hδi : (pinC t - z) i = d 0 := by
    simp [hz, hd, pinC, pairZ]
  have hδj : (pinC t - z) j = d 1 := by
    simp [hz, hd, pinC, pairZ]
  have hδ0 : ∀ l, l ≠ i → l ≠ j → (pinC t - z) l = 0 := fun l hli hlj => by
    simp [hz, pinC, pairZ, hli, hlj]
  have hvk : ∀ k, v k = u k - (Y k i * (d 0 * v i) + Y k j * (d 1 * v j)) := fun k => by
    have h1 := congrFun hupd k
    rw [Pi.sub_apply] at h1
    refine h1.trans (congrArg (u k - ·) ?_)
    rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_add i j hij]
    · rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, hδi, hδj]
    · intro l hl
      rw [Matrix.mulVec_diagonal, hδ0 l hl.1 hl.2, zero_mul, mul_zero]
  have hM : (1 + pairY A J w i j t * diagonal d) *ᵥ ![v i, v j] = ![u i, u j] := by
    ext k
    rw [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hpY]
    have h2 : ∀ m : ι, v m + (Y m i * (d 0 * v i) + Y m j * (d 1 * v j)) = u m := fun m =>
      eq_sub_iff_add_eq.1 (hvk m)
    have h3 : ∀ m : ι, ∀ e : Fin 2 → ι, e 0 = i → e 1 = j →
        ∑ n : Fin 2, Y m (e n) * (diagonal d *ᵥ ![v i, v j]) n =
          Y m i * (d 0 * v i) + Y m j * (d 1 * v j) := fun m e h0 h1 => by
      rw [Fin.sum_univ_two, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, h0, h1]
      simp
    fin_cases k
    · exact (congrArg (v i + ·) (h3 i ![i, j] rfl rfl)).trans (h2 i)
    · exact (congrArg (v j + ·) (h3 j ![i, j] rfl rfl)).trans (h2 j)
  have hD : (1 + pairY A J w i j t * diagonal d).det ≠ 0 := by
    have h0 : arrD A J (pinC t) ≠ 0 := (arr_isUnit hε h J him').1.ne_zero
    rw [hdet] at h0
    have h1 := (mul_ne_zero_iff.1 h0).2
    obtain ⟨E, hE⟩ : ∃ E : Matrix ι (Fin 2) ℂ,
        E = Matrix.of fun l k => if l = ![i, j] k then 1 else 0 := ⟨_, rfl⟩
    have hE0 : ∀ l, E l 0 = if l = i then (1 : ℂ) else 0 := fun l => by
      rw [hE, Matrix.of_apply]
      exact if_congr (by rw [Matrix.cons_val_zero]) rfl rfl
    have hE1 : ∀ l, E l 1 = if l = j then (1 : ℂ) else 0 := fun l => by
      rw [hE, Matrix.of_apply]
      exact if_congr (by rw [Matrix.cons_val_one, Matrix.cons_val_zero]) rfl rfl
    have hfac : diagonal (pinC t - z) = E * (diagonal d * Eᵀ) := by
      ext l m
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_mul, Matrix.diagonal_mul,
        Matrix.transpose_apply, Matrix.transpose_apply, hE0, hE0, hE1, hE1]
      by_cases hlm : l = m
      · subst hlm
        rw [Matrix.diagonal_apply_eq]
        by_cases hli : l = i
        · subst hli
          simp [hij, hδi]
        · by_cases hlj : l = j
          · subst hlj
            simp [hli, hδj]
          · simp [hli, hlj, hδ0 l hli hlj]
      · have e : ∀ k : ι, ∀ c : ℂ,
            (if l = k then (1 : ℂ) else 0) * (c * if m = k then 1 else 0) = 0 := fun k c => by
          by_cases hlk : l = k
          · rw [ite_eq_right fun hmk : m = k => hlm (hlk.trans hmk.symm), mul_zero, mul_zero]
          · rw [ite_eq_right hlk, zero_mul]
        rw [Matrix.diagonal_apply_ne _ hlm, e, e, add_zero]
    have hY2 : Eᵀ * (Y * E) = pairY A J w i j t := by
      rw [hpY]
      ext k l
      simp [hE, Matrix.mul_apply]
    rw [hfac, Matrix.mul_assoc, Matrix.det_one_add_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc,
      hY2, Matrix.det_one_add_mul_comm] at h1
    exact h1
  rw [pairResp, ← hd, ← hM, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hD), Matrix.one_mulVec]

/-! ### The source against the damped readings -/

/-- The block with all rows and columns does not have a larger norm than the matrix. -/
private theorem spair_blk_univ (Y : Matrix ι ι ℂ) :
    ‖blkOn Y Finset.univ Finset.univ‖ ≤ ‖Y‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  obtain ⟨x, hx⟩ : ∃ x : ι → ℂ, x = fun l => v.ofLp ⟨l, Finset.mem_univ l⟩ := ⟨_, rfl⟩
  have h1 : ‖WithLp.toLp 2 (blkOn Y Finset.univ Finset.univ *ᵥ v.ofLp)‖ =
      ‖WithLp.toLp 2 (Y *ᵥ x)‖ := by
    have e : ∀ k : (Finset.univ : Finset ι),
        (blkOn Y Finset.univ Finset.univ *ᵥ v.ofLp) k = (Y *ᵥ x) k.val := fun k => by
      rw [hx]
      exact Finset.sum_coe_sort Finset.univ fun l => Y k.val l * v.ofLp ⟨l, Finset.mem_univ l⟩
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt ?_
    simp only [e]
    exact Finset.sum_coe_sort Finset.univ fun l => ‖(Y *ᵥ x) l‖ ^ 2
  have h2 : ‖v‖ = ‖WithLp.toLp 2 x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt ?_
    rw [hx]
    exact Finset.sum_coe_sort Finset.univ fun l => ‖v.ofLp ⟨l, Finset.mem_univ l⟩‖ ^ 2
  have h3 : ‖WithLp.toLp 2 (Y *ᵥ x)‖ ≤ ‖Y‖ * ‖WithLp.toLp 2 x‖ := by
    simpa using Y.l2_opNorm_mulVec (WithLp.toLp 2 x)
  rw [← h2, ← h1] at h3
  simpa [Matrix.toLpLin_apply] using h3

/-- The rows in `P` of an image are bounded by the norm of the block from all columns to `P`. -/
private theorem spair_row (Y : Matrix ι ι ℂ) (P : Finset ι) (x : ι → ℂ) :
    ∑ k ∈ P, ‖(Y *ᵥ x) k‖ ^ 2 ≤ ‖blkOn Y P Finset.univ‖ ^ 2 * vecSq x := by
  obtain ⟨x', hx'⟩ : ∃ x' : ↥(Finset.univ : Finset ι) → ℂ, x' = fun l => x l.val := ⟨_, rfl⟩
  have e : ∀ k : P, (blkOn Y P Finset.univ *ᵥ x') k = (Y *ᵥ x) k.val := fun k => by
    rw [hx']
    exact Finset.sum_coe_sort Finset.univ fun l => Y k.val l * x l
  have h1 : ‖WithLp.toLp 2 (blkOn Y P Finset.univ *ᵥ x')‖ ≤
      ‖blkOn Y P Finset.univ‖ * ‖WithLp.toLp 2 x'‖ := by
    simpa using (blkOn Y P Finset.univ).l2_opNorm_mulVec (WithLp.toLp 2 x')
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simp only [e] at h2
  simp only [hx'] at h2
  rw [Finset.sum_coe_sort P fun k => ‖(Y *ᵥ x) k‖ ^ 2,
    Finset.sum_coe_sort Finset.univ fun l => ‖x l‖ ^ 2] at h2
  exact h2

/-- The source `u₀` against the readings `y` with the common damping `-i a` and zero real pins:
`‖u₀‖² ≤ 20 (1 + w ‖Y‖) ‖y‖²`. -/
theorem drive_bound {ε w a₁ : ℝ} (hε : 0 < ε) (ha : 0 < a₁) (haw : a₁ ≤ w) {A : Matrix V V ℂ}
    (h : HasHeight ε A) (J : Matrix V ι ℝ) {i j : ι} (hij : i ≠ j) {t : ι → ℝ}
    (ht : ∀ l, |t l| ≤ 2 * w) (q : V → ℂ) :
    ‖arrR A J (pairZ w 0 i j t) q i‖ ^ 2 + ‖arrR A J (pairZ w 0 i j t) q j‖ ^ 2 ≤
      20 * (1 + w * ‖arrY A J (pairZ w 0 i j t)‖) *
        vecSq (arrR A J (dampAt 0 a₁ Finset.univ) q) := by
  have hw : 0 < w := ha.trans_le haw
  obtain ⟨z, hz⟩ : ∃ z, z = pairZ w 0 i j t := ⟨_, rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z' : ι → ℂ, z' = dampAt 0 a₁ Finset.univ := ⟨_, rfl⟩
  rw [← hz, ← hz']
  have hz'v : ∀ l, z' l = -((a₁ : ℂ) * Complex.I) := fun l => by simp [hz', dampAt]
  have him : ∀ l, (z l).im ≤ 0 := fun l => by
    rw [hz]
    exact spair_pairZ_im hw.le i j t l
  have him' : ∀ l, (z' l).im ≤ 0 := fun l => by simp [hz'v, ha.le]
  have hupd := (arr_update hε h J him him' q).2.1
  set y := arrR A J z' q with hy
  set u := arrR A J z q with hu
  set Y := arrY A J z with hY
  obtain ⟨x, hx⟩ : ∃ x : ι → ℂ, x = diagonal (z' - z) *ᵥ y := ⟨_, rfl⟩
  have huy : ∀ k, u k = y k + (Y *ᵥ x) k := fun k => by
    have h1 := congrFun hupd k
    rw [Pi.sub_apply, ← hx] at h1
    rw [h1, sub_add_cancel]
  have hxy : vecSq x ≤ 5 * w ^ 2 * vecSq y := by
    unfold vecSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have hδ : ‖(z' - z) l‖ ^ 2 ≤ 5 * w ^ 2 := by
      have haw2 : a₁ ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ ha.le haw 2
      rw [Complex.sq_norm, Complex.normSq_apply, Pi.sub_apply, hz'v, hz]
      unfold pairZ
      split_ifs
      · simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im]
        nlinarith
      · simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im]
        have h2 : t l ^ 2 ≤ (2 * w) ^ 2 := sq_le_sq' (abs_le.1 (ht l)).1 (abs_le.1 (ht l)).2
        nlinarith
    rw [hx, Matrix.mulVec_diagonal, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right hδ (sq_nonneg _)
  have hP : ∀ l ∈ ({i, j} : Finset ι), (z l).im ≤ -w := fun l hl => by
    have h1 : l = i ∨ l = j := by simpa using hl
    simp [hz, pairZ, h1]
  have hblk : ‖blkOn Y {i, j} Finset.univ‖ ^ 2 ≤ w⁻¹ * ‖Y‖ :=
    (arr_blocks hε h J him hw hP Finset.univ).2.trans
      (mul_le_mul_of_nonneg_left (spair_blk_univ _) (inv_nonneg.2 hw.le))
  have hrow := (spair_row Y {i, j} x).trans
    (mul_le_mul_of_nonneg_right hblk (spair_vecSq_nonneg x))
  rw [Finset.sum_pair hij] at hrow
  have hrow' : w⁻¹ * ‖Y‖ * vecSq x ≤ 5 * w * ‖Y‖ * vecSq y := by
    calc w⁻¹ * ‖Y‖ * vecSq x ≤ w⁻¹ * ‖Y‖ * (5 * w ^ 2 * vecSq y) :=
          mul_le_mul_of_nonneg_left hxy (mul_nonneg (inv_nonneg.2 hw.le) (norm_nonneg _))
      _ = 5 * w * ‖Y‖ * vecSq y := by field_simp
  have hk : ∀ k, ‖u k‖ ^ 2 ≤ 2 * ‖y k‖ ^ 2 + 2 * ‖(Y *ᵥ x) k‖ ^ 2 := fun k => by
    rw [huy k]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (y k) ((Y *ᵥ x) k)) 2
    nlinarith [sq_nonneg (‖y k‖ - ‖(Y *ᵥ x) k‖)]
  have hy2 : ‖y i‖ ^ 2 + ‖y j‖ ^ 2 ≤ vecSq y := by
    rw [← Finset.sum_pair (f := fun k => ‖y k‖ ^ 2) hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hpos : 0 ≤ w * ‖Y‖ * vecSq y :=
    mul_nonneg (mul_nonneg hw.le (norm_nonneg _)) (spair_vecSq_nonneg y)
  linarith [hk i, hk j, spair_vecSq_nonneg y]

/-! ### The average over all pins -/

/-- The uniform law on a nondegenerate interval is a probability measure. -/
private theorem spair_prob {a b : ℝ} (h : a < b) : IsProbabilityMeasure (pinLaw a b) := by
  constructor
  rw [pinLaw, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
    ENNReal.inv_mul_cancel (by simpa using h) ENNReal.ofReal_ne_top]

omit [DecidableEq ι] in
/-- Almost every point for the law of the pins lies in the box. -/
private theorem spair_ae_box {a b : ι → ℝ} (hab : ∀ l, a l < b l) :
    ∀ᵐ t ∂boxLaw a b, t ∈ Set.Icc a b := by
  have : ∀ l, IsProbabilityMeasure (pinLaw (a l) (b l)) := fun l => spair_prob (hab l)
  have h1 : ∀ l, ∀ᵐ s ∂pinLaw (a l) (b l), s ∈ Set.Icc (a l) (b l) := fun l =>
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
  have h2 : ∀ᵐ t ∂boxLaw a b, ∀ l, t l ∈ Set.Icc (a l) (b l) :=
    ae_all_iff.2 fun l => (Measure.tendsto_eval_ae_ae (i := l)).eventually (h1 l)
  filter_upwards [h2] with t ht
  exact ⟨fun l => (ht l).1, fun l => (ht l).2⟩

/-- Fubini for two coordinates of a product of probability measures: they are integrated first,
with the others fixed. -/
private theorem spair_fubini (μ : ι → Measure ℝ) [∀ l, IsProbabilityMeasure (μ l)] {i j : ι}
    (hij : i ≠ j) {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t, F t ∂Measure.pi μ =
      ∫⁻ t, ∫⁻ x, ∫⁻ y, F (Function.update (Function.update t i x) j y) ∂μ j ∂μ i
        ∂Measure.pi μ := by
  have hm : Measurable (lmarginal μ {i, j} F) := hF.lmarginal μ
  have e : ∀ t, lmarginal μ {i, j} F t =
      ∫⁻ x, ∫⁻ y, F (Function.update (Function.update t i x) j y) ∂μ j ∂μ i := fun t => by
    rw [lmarginal_insert F hF (by simpa using hij) t, lmarginal_singleton]
  simp_rw [← e]
  refine lintegral_eq_of_lmarginal_eq {i, j} hF hm (funext fun t => ?_)
  have h1 : ∀ y : ({i, j} : Finset ι) → ℝ,
      lmarginal μ {i, j} F (Function.updateFinset t {i, j} y) = lmarginal μ {i, j} F t :=
    fun y => lmarginal_congr μ F fun l hl => by
      rw [Function.updateFinset, dite_eq_right hl]
  calc lmarginal μ {i, j} F t
      = ∫⁻ _ : ({i, j} : Finset ι) → ℝ, lmarginal μ {i, j} F t
          ∂Measure.pi fun l : ({i, j} : Finset ι) => μ l := by
        rw [lintegral_const, measure_univ, mul_one]
    _ = lmarginal μ {i, j} (lmarginal μ {i, j} F) t := lintegral_congr fun y => (h1 y).symm

/-- The law of two pins as an iterated integral. -/
private theorem spair_fin2 (a b : Fin 2 → ℝ) (hab : ∀ l, a l < b l) {F : (Fin 2 → ℝ) → ℝ≥0∞}
    (hF : Measurable fun p : ℝ × ℝ => F ![p.1, p.2]) :
    ∫⁻ s, F s ∂boxLaw a b =
      ∫⁻ x, ∫⁻ y, F ![x, y] ∂pinLaw (a 1) (b 1) ∂pinLaw (a 0) (b 0) := by
  have h0 := spair_prob (hab 0)
  have h1 := spair_prob (hab 1)
  have hpi : boxLaw a b = Measure.pi ![pinLaw (a 0) (b 0), pinLaw (a 1) (b 1)] := by
    refine congrArg Measure.pi (funext fun l => ?_)
    fin_cases l <;> simp
  rw [hpi, ← lintegral_prod (fun p : ℝ × ℝ => F ![p.1, p.2]) hF.aemeasurable]
  refine Eq.trans ?_ ((measurePreserving_finTwoArrow_vec _ _).lintegral_comp hF)
  refine lintegral_congr fun s => ?_
  have e : ![s 0, s 1] = s := by
    ext l
    fin_cases l <;> simp
  simp [MeasurableEquiv.finTwoArrow, e]

/-- The inverse is continuous in passive coefficients. -/
private theorem spair_cont_G {ε : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ} (h : HasHeight ε A)
    (J : Matrix V ι ℝ) {z : (ι → ℝ) → ι → ℂ} (hz : Continuous z) (him : ∀ t l, (z t l).im ≤ 0) :
    Continuous fun t => arrG A J (z t) := by
  have hA : Continuous fun t => arrA A J (z t) := by
    unfold arrA
    exact continuous_const.add
      ((continuous_const.matrix_mul hz.matrix_diagonal).matrix_mul continuous_const)
  have e : (fun t => arrG A J (z t)) =
      fun t => ((arrA A J (z t)).det)⁻¹ • (arrA A J (z t)).adjugate := by
    funext t
    simp only [arrG, Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  exact (hA.matrix_det.inv₀ fun t => (arr_isUnit hε h J (him t)).1.ne_zero).smul
    hA.matrix_adjugate

/-- The current of the pair is measurable in the real pins. -/
private theorem spair_meas_current {ε : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ} (h : HasHeight ε A)
    (J : Matrix V ι ℝ) (q : V → ℂ) (i j : ι) :
    Measurable fun t =>
      ENNReal.ofReal |(star (arrR A J (pinC t) q i) * arrR A J (pinC t) q j).im| := by
  have hG : Continuous fun t : ι → ℝ => arrG A J (pinC t) :=
    spair_cont_G hε h J (z := pinC)
      (continuous_pi fun l => Complex.continuous_ofReal.comp (continuous_apply l))
      fun t l => by simp [pinC]
  have hR : ∀ k, Continuous fun t : ι → ℝ => arrR A J (pinC t) q k := fun k => by
    unfold arrR arrV
    exact continuous_const.dotProduct (hG.matrix_mulVec continuous_const)
  exact (ENNReal.continuous_ofReal.comp
    (Complex.continuous_im.comp ((hR i).star.mul (hR j))).abs).measurable

/-- The capped quotient of the pair is measurable in the real pins. -/
private theorem spair_meas_quot {ε w : ℝ} (hε : 0 < ε) (hw : 0 ≤ w) {A : Matrix V V ℂ}
    (h : HasHeight ε A) (J : Matrix V ι ℝ) (H : ℝ) (i j : ι) :
    Measurable fun t => pairQuot H (arrY A J (pairZ w 0 i j t)) i j := by
  have hz : Continuous fun t : ι → ℝ => pairZ w 0 i j t := continuous_pi fun l => by
    unfold pairZ
    split_ifs <;> fun_prop
  have hG := spair_cont_G hε h J hz fun t l => spair_pairZ_im hw i j t l
  have hY : Continuous fun t : ι → ℝ => arrY A J (pairZ w 0 i j t) := by
    unfold arrY
    exact (continuous_const.matrix_mul hG).matrix_mul continuous_const
  unfold pairQuot
  exact measurable_const.min
    ((ENNReal.continuous_ofReal.comp (continuous_const.add hY.norm)).measurable.div
      (ENNReal.continuous_ofReal.comp (hY.matrix_elem i j).norm).measurable)

/-- The two bounds of (48.5) [eq:P63] and the bound of the source give the capped quotient. -/
private theorem spair_quot {I : ℝ≥0∞} {C U R L w ϑ Λ N m : ℝ} (hC : 0 < C) (hR : 0 ≤ R)
    (hL : 1 ≤ L) (hw : 0 < w) (hw1 : w ≤ 1) (hϑ : 0 < ϑ) (hN : 0 ≤ N) (hNΛ : N ≤ Λ) (hm : 0 ≤ m)
    (hUR : U ≤ 20 * (1 + w * N) * R) (h1 : I ≤ ENNReal.ofReal (C * U / ϑ ^ 2))
    (h2 : ENNReal.ofReal (2 * w * m) * I ≤ ENNReal.ofReal (C * U * L ^ 2)) :
    I ≤ ENNReal.ofReal (10 * C * L ^ 2 / w * R) *
      min (ENNReal.ofReal (2 * w * (1 + Λ) / ϑ ^ 2))
        (ENNReal.ofReal (1 + N) / ENNReal.ofReal m) := by
  have hK : 0 ≤ 10 * C * L ^ 2 / w * R := by positivity
  have hwN : w * N ≤ N := mul_le_of_le_one_left hN hw1
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hΛ : 0 ≤ Λ := hN.trans hNΛ
  have hcap : I ≤ ENNReal.ofReal (10 * C * L ^ 2 / w * R) *
      ENNReal.ofReal (2 * w * (1 + Λ) / ϑ ^ 2) := by
    rw [← ENNReal.ofReal_mul hK]
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have e : 10 * C * L ^ 2 / w * R * (2 * w * (1 + Λ) / ϑ ^ 2) =
        C * (20 * L ^ 2 * (1 + Λ) * R) / ϑ ^ 2 := by
      field_simp
      ring
    rw [e]
    have h3 : U ≤ 20 * L ^ 2 * (1 + Λ) * R := by
      have h4 : 0 ≤ 20 * (1 + Λ) * R := mul_nonneg (by linarith) hR
      calc U ≤ 20 * (1 + w * N) * R := hUR
        _ ≤ 20 * (1 + Λ) * R := by
          exact mul_le_mul_of_nonneg_right (by linarith) hR
        _ ≤ L ^ 2 * (20 * (1 + Λ) * R) := le_mul_of_one_le_left h4 hL2
        _ = _ := by ring
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hC.le) (sq_nonneg _)
  rcases hm.eq_or_lt with h0 | h0
  · have h5 : ENNReal.ofReal (1 + N) / ENNReal.ofReal m = ⊤ := by
      rw [← h0, ENNReal.ofReal_zero]
      exact ENNReal.div_zero (ENNReal.ofReal_pos.2 (by linarith)).ne'
    rw [h5, min_eq_left le_top]
    exact hcap
  · refine (le_min hcap ?_).trans_eq (min_mul_mul_left _ _ _)
    have h6 : (0 : ℝ) < 2 * w * m := by positivity
    have h7 : I ≤ ENNReal.ofReal (C * U * L ^ 2 / (2 * w * m)) := by
      rw [ENNReal.ofReal_div_of_pos h6, ENNReal.le_div_iff_mul_le
        (Or.inl (ENNReal.ofReal_pos.2 h6).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact h2
    refine h7.trans ?_
    rw [← ENNReal.ofReal_div_of_pos h0, ← ENNReal.ofReal_mul hK]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ h6]
    have e : 10 * C * L ^ 2 / w * R * ((1 + N) / m) * (2 * w * m) =
        C * (20 * (1 + N) * R) * L ^ 2 := by
      field_simp
      ring
    rw [e]
    have h8 : U ≤ 20 * (1 + N) * R :=
      hUR.trans (mul_le_mul_of_nonneg_right (by linarith) hR)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8 hC.le) (sq_nonneg _)

/-- The compression is symmetric. -/
private theorem spair_symm {ε : ℝ} {A : Matrix V V ℂ} (h : HasHeight ε A) (J : Matrix V ι ℝ)
    (z : ι → ℂ) : (arrY A J z)ᵀ = arrY A J z := by
  have hM : (arrA A J z)ᵀ = arrA A J z := by
    simp [arrA, Matrix.transpose_add, Matrix.transpose_mul, h.symm, Matrix.mul_assoc]
  simp [arrY, arrG, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hM, Matrix.mul_assoc]

/-- (48.6) [eq:P64] in terms of the average (48.3) [eq:P61]: `ϑ` is a lower bound of the defect and
`Λ` a bound of the compression, at every point of the box. -/
theorem signed_pair_moment : ∃ C : ℝ, 0 < C ∧ ∀ (V ι : Type) [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (ε w a₁ ϑ Λ : ℝ) (a b : ι → ℝ) (A : Matrix V V ℂ)
    (J : Matrix V ι ℝ) (i j : ι) (q : V → ℂ), 0 < ε → HasHeight ε A → PinBox w a b → w ≤ 1 →
    0 < a₁ → a₁ ≤ w → i ≠ j → 0 < ϑ → ϑ ≤ 1 / 2 →
    (∀ t ∈ Set.Icc a b, ‖arrY A J (pairZ w 0 i j t)‖ ≤ Λ ∧
      ∀ v, ϑ * vecSq v ≤ vecSq v - vecSq (pairS (pairY A J w i j t) w *ᵥ v)) →
    ∫⁻ t, ENNReal.ofReal |(star (arrR A J (pinC t) q i) * arrR A J (pinC t) q j).im|
        ∂boxLaw a b ≤
      ENNReal.ofReal (C * (1 + Real.log ϑ⁻¹) ^ 2 / w *
          vecSq (arrR A J (dampAt 0 a₁ Finset.univ) q)) *
        ∫⁻ t, pairQuot (2 * w * (1 + Λ) / ϑ ^ 2) (arrY A J (pairZ w 0 i j t)) i j ∂boxLaw a b := by
  obtain ⟨C₂, hC₂, H⟩ := signed_two
  refine ⟨10 * C₂, by positivity, fun V ι _ _ _ _ ε w a₁ ϑ Λ a b A J i j q hε h hbox hw1 ha haw
    hij hϑ hϑ2 hprem => ?_⟩
  have hw := hbox.pos
  have hab : ∀ l, a l < b l := fun l => by
    have h1 := (hbox.left l).2
    have h2 := (hbox.right l).1
    linarith
  have : ∀ l, IsProbabilityMeasure (pinLaw (a l) (b l)) := fun l => spair_prob (hab l)
  have hFm := spair_meas_current hε h J q i j
  have hGm := spair_meas_quot hε hw.le h J (2 * w * (1 + Λ) / ϑ ^ 2) i j
  have hfub := spair_fubini (fun l => pinLaw (a l) (b l)) hij hFm
  rw [← lintegral_const_mul _ hGm]
  refine le_of_eq_of_le hfub (lintegral_mono_ae ?_)
  filter_upwards [spair_ae_box hab] with t ht
  obtain ⟨Y₂, hY₂⟩ : ∃ Y₂, Y₂ = pairY A J w i j t := ⟨_, rfl⟩
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Fin 2 → ℂ, u₀ = ![arrR A J (pairZ w 0 i j t) q i,
      arrR A J (pairZ w 0 i j t) q j] := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin 2 → ℝ) → ℝ≥0∞, φ = fun s =>
      ENNReal.ofReal |(star (pairResp Y₂ w u₀ s 0) * pairResp Y₂ w u₀ s 1).im| := ⟨_, rfl⟩
  have hpt : ∀ x y : ℝ, ENNReal.ofReal |(star (arrR A J (pinC
        (Function.update (Function.update t i x) j y)) q i) *
        arrR A J (pinC (Function.update (Function.update t i x) j y)) q j).im| = φ ![x, y] := by
    intro x y
    obtain ⟨t', ht'⟩ : ∃ t', t' = Function.update (Function.update t i x) j y := ⟨_, rfl⟩
    have hz : pairZ w 0 i j t' = pairZ w 0 i j t := by
      rw [ht', spair_pairZ_update]
    have hY : pairY A J w i j t' = Y₂ := by rw [hY₂, pairY, pairY, hz]
    have hi' : t' i = x := by rw [ht', Function.update_of_ne hij, Function.update_self]
    have hj' : t' j = y := by rw [ht', Function.update_self]
    have hs := pair_split hε hw h J hij t' q
    rw [hz, hY, hi', hj', ← hu₀] at hs
    have h0 : arrR A J (pinC t') q i = pairResp Y₂ w u₀ ![x, y] 0 := by
      rw [← hs, Matrix.cons_val_zero]
    have h1 : arrR A J (pinC t') q j = pairResp Y₂ w u₀ ![x, y] 1 := by
      rw [← hs, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [← ht', h0, h1, hφ]
  have hφm : Measurable fun p : ℝ × ℝ => φ ![p.1, p.2] := by
    have h1 : Measurable fun p : ℝ × ℝ => Function.update (Function.update t i p.1) j p.2 :=
      measurable_update'.comp
        ((measurable_update'.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
    have e : (fun p : ℝ × ℝ => φ ![p.1, p.2]) = fun p => ENNReal.ofReal |(star (arrR A J (pinC
        (Function.update (Function.update t i p.1) j p.2)) q i) *
        arrR A J (pinC (Function.update (Function.update t i p.1) j p.2)) q j).im| :=
      funext fun p => (hpt p.1 p.2).symm
    rw [e]
    exact hFm.comp h1
  have hab2 : ∀ l : Fin 2, ![a i, a j] l < ![b i, b j] l := fun l => by
    fin_cases l
    exacts [hab i, hab j]
  have hinner : (∫⁻ x, ∫⁻ y, ENNReal.ofReal |(star (arrR A J (pinC
        (Function.update (Function.update t i x) j y)) q i) *
        arrR A J (pinC (Function.update (Function.update t i x) j y)) q j).im|
          ∂pinLaw (a j) (b j) ∂pinLaw (a i) (b i)) =
      ∫⁻ s, φ s ∂boxLaw ![a i, a j] ![b i, b j] := by
    rw [spair_fin2 ![a i, a j] ![b i, b j] hab2 hφm]
    simp only [hpt, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine le_of_eq_of_le hinner ?_
  have hbox2 : PinBox w ![a i, a j] ![b i, b j] := by
    refine ⟨hw, fun l => ?_, fun l => ?_⟩
    · fin_cases l
      exacts [hbox.left i, hbox.left j]
    · fin_cases l
      exacts [hbox.right i, hbox.right j]
  have hsym : Y₂ᵀ = Y₂ := by
    rw [hY₂, pairY, Matrix.transpose_submatrix, spair_symm h]
  obtain ⟨hΛ, hdef⟩ := hprem t ht
  rw [← hY₂] at hdef
  obtain ⟨h1, h2⟩ := H w ϑ ![a i, a j] ![b i, b j] Y₂ hbox2 hsym hϑ hϑ2 hdef u₀
  have hY01 : Y₂ 0 1 = arrY A J (pairZ w 0 i j t) i j := by
    rw [hY₂, pairY, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero]
  rw [hY01] at h2
  rw [← hφ] at h1 h2
  have htw : ∀ l, |t l| ≤ 2 * w := fun l => by
    have h3 := ht.1 l
    have h4 := ht.2 l
    have h5 := (hbox.left l).1
    have h6 := (hbox.right l).2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hU : vecSq u₀ ≤ 20 * (1 + w * ‖arrY A J (pairZ w 0 i j t)‖) *
      vecSq (arrR A J (dampAt 0 a₁ Finset.univ) q) := by
    have e : vecSq u₀ = ‖arrR A J (pairZ w 0 i j t) q i‖ ^ 2 +
        ‖arrR A J (pairZ w 0 i j t) q j‖ ^ 2 := by
      rw [vecSq, Fin.sum_univ_two, hu₀, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_zero]
    rw [e]
    exact drive_bound hε ha haw h J hij htw q
  have hL : 1 ≤ 1 + Real.log ϑ⁻¹ := by
    have h3 : (1 : ℝ) ≤ ϑ⁻¹ := (one_le_inv₀ hϑ).2 (hϑ2.trans (by norm_num))
    linarith [Real.log_nonneg h3]
  unfold pairQuot
  exact spair_quot hC₂ (spair_vecSq_nonneg _) hL hw hw1 hϑ (norm_nonneg _) hΛ (norm_nonneg _)
    hU h1 h2

end AndersonEdge.Pins
