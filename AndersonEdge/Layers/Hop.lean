module

public import AndersonEdge.Pins.Response
public import AndersonEdge.Pins.Scalar
public import Mathlib.MeasureTheory.Integral.Marginal

/-!
# One hop of a reading

The transmission of a reading from a pin `j` to a real functional `g`, with the damping `-i a` at
the columns in `R`: the integration of the pin `j`, the integration of a sparse set under an entry
test, (50.3) [eq:P72], and the two averaged forms, (50.4) [eq:P73]; §50.2 [sub:propagation-2].
-/

@[expose] public section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace AndersonEdge.Layers

open Pins

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-! ### The laws of the pins -/

omit [Fintype ι] [DecidableEq ι] in
/-- The uniform law on an interval of a box is a probability measure. -/
private theorem hop_prob {w : ℝ} {a b : ι → ℝ} (hB : PinBox w a b) (j : ι) :
    IsProbabilityMeasure (pinLaw (a j) (b j)) := by
  have h1 := (hB.left j).2
  have h2 := (hB.right j).1
  have h3 := hB.pos
  constructor
  rw [pinLaw, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top]

/-- The uniform law lives on its interval. -/
private theorem hop_ae_pin (a b : ℝ) : ∀ᵐ x ∂pinLaw a b, x ∈ Set.Icc a b :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

/-- A product of uniform laws lives on its box. -/
private theorem hop_ae_box {κ : Type*} [Fintype κ] {a b : κ → ℝ}
    [∀ k, IsProbabilityMeasure (pinLaw (a k) (b k))] :
    ∀ᵐ u ∂Measure.pi (fun k => pinLaw (a k) (b k)), ∀ k, u k ∈ Set.Icc (a k) (b k) :=
  ae_all_iff.2 fun k =>
    (measurePreserving_eval (fun k => pinLaw (a k) (b k)) k).quasiMeasurePreserving.ae
      (hop_ae_pin (a k) (b k))

omit [Fintype ι] in
/-- Resampling some pins inside their intervals stays in the box. -/
private theorem hop_update_mem {a b t : ι → ℝ} (ht : t ∈ Set.Icc a b) {s : Finset ι} {u : s → ℝ}
    (hu : ∀ k : s, u k ∈ Set.Icc (a k) (b k)) : Function.updateFinset t s u ∈ Set.Icc a b := by
  have h : ∀ l, Function.updateFinset t s u l ∈ Set.Icc (a l) (b l) := by
    intro l
    by_cases hl : l ∈ s
    · simpa [Function.updateFinset, hl] using hu ⟨l, hl⟩
    · simpa [Function.updateFinset, hl] using And.intro (ht.1 l) (ht.2 l)
  exact ⟨fun l => (h l).1, fun l => (h l).2⟩

omit [Fintype ι] in
/-- Averaging a second time over some of the pins already averaged changes nothing. -/
private theorem hop_marg_marg (μ : ι → Measure ℝ) [∀ l, IsProbabilityMeasure (μ l)]
    {s s' : Finset ι} (h : s' ⊆ s) {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    lmarginal μ s (lmarginal μ s' F) = lmarginal μ s F := by
  have h1 : lmarginal μ s' (lmarginal μ s' F) = lmarginal μ s' F := by
    funext x
    have h2 : ∀ y : s' → ℝ,
        lmarginal μ s' F (Function.updateFinset x s' y) = lmarginal μ s' F x := fun y =>
      lmarginal_congr μ F fun l hl => by simp [Function.updateFinset, hl]
    conv_lhs => unfold lmarginal
    simp only [← lmarginal.eq_def, h2, lintegral_const, measure_univ, mul_one]
  have hu : s' ∪ s \ s' = s := Finset.union_sdiff_of_subset h
  have hm : Measurable (lmarginal μ s' F) := hF.lmarginal μ
  have h3 := lmarginal_union' μ (lmarginal μ s' F) hm (Finset.disjoint_sdiff (s := s') (t := s))
  have h4 := lmarginal_union' μ F hF (Finset.disjoint_sdiff (s := s') (t := s))
  rw [hu] at h3 h4
  rw [h3, h4, h1]

/-- The mean over the whole box of a mean over some pins is the mean over the whole box. -/
private theorem hop_int_marg (μ : ι → Measure ℝ) [∀ l, IsProbabilityMeasure (μ l)] (s : Finset ι)
    {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t, lmarginal μ s F t ∂Measure.pi μ = ∫⁻ t, F t ∂Measure.pi μ := by
  have h := congrFun (hop_marg_marg μ (Finset.subset_univ s) hF) (fun _ => 0)
  rwa [lmarginal_univ, lmarginal_univ] at h

/-! ### The compression at damped pins -/

omit [Fintype ι] in
/-- Damped real pins are passive. -/
private theorem hop_damp_im (t : ι → ℝ) {a₁ : ℝ} (ha : 0 ≤ a₁) (R : Finset ι) (j : ι) :
    (dampAt t a₁ R j).im ≤ 0 := by
  unfold dampAt
  split_ifs <;> simp [ha]

/-- The reading at damped real pins depends continuously on the pins. -/
private theorem hop_cont {ε a₁ : ℝ} (hε : 0 < ε) (ha : 0 ≤ a₁) {A : Matrix V V ℂ}
    (h : HasHeight ε A) (J : Matrix V ι ℝ) (R : Finset ι) (q : V → ℂ) (g : V → ℝ) :
    Continuous fun t : ι → ℝ => arrV A J (dampAt t a₁ R) q g := by
  have hz : Continuous fun t : ι → ℝ => dampAt t a₁ R := continuous_pi fun j =>
    (Complex.continuous_ofReal.comp (continuous_apply j)).sub continuous_const
  have hM : Continuous fun t : ι → ℝ => arrA A J (dampAt t a₁ R) :=
    continuous_const.add
      ((continuous_const.matrix_mul hz.matrix_diagonal).matrix_mul continuous_const)
  have hG : Continuous fun t : ι → ℝ => arrG A J (dampAt t a₁ R) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have hd := (arr_isUnit hε h J (hop_damp_im t ha R)).1.ne_zero
    refine (continuousAt_matrix_inv _ ?_).comp (f := fun t => arrA A J (dampAt t a₁ R))
      hM.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hd
  exact continuous_const.dotProduct (hG.matrix_mulVec continuous_const)

/-- An entry is bounded by the operator norm. -/
private theorem hop_entry_le {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (i k : n) :
    ‖M i k‖ ≤ ‖M‖ := by
  have h := M.l2_opNorm_mulVec (EuclideanSpace.single k (1 : ℂ))
  rw [PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans (le_of_eq ?_) ((PiLp.norm_apply_le _ i).trans h)
  simp

/-- The entries of the compression are the entries `gᵀ G J_k` at the columns. -/
private theorem hop_Y_apply (A : Matrix V V ℂ) (J : Matrix V ι ℝ) (z : ι → ℂ) (i k : ι) :
    arrY A J z i k = arrE A J z (fun x => J x i) k := by
  rw [arrY, Matrix.mul_assoc]
  rfl

/-- The change of a reading under a change of the coefficients, for a real functional `g`. -/
private theorem hop_shift {ε : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ} (h : HasHeight ε A)
    (J : Matrix V ι ℝ) {z z' : ι → ℂ} (hz : ∀ j, (z j).im ≤ 0) (hz' : ∀ j, (z' j).im ≤ 0)
    (p : V → ℂ) (g : V → ℝ) :
    arrV A J z' p g = arrV A J z p g -
      ∑ k, (z' k - z k) * (arrE A J z g k * arrV A J z' p fun x => J x k) := by
  have hu := (arr_isUnit hε h J hz).1
  have hu' := (arr_isUnit hε h J hz').1
  have hA : arrA A J z' - arrA A J z = colC J * diagonal (z' - z) * (colC J)ᵀ := by
    have hd : diagonal (z' - z) = diagonal z' - diagonal z := (Matrix.diagonal_sub z' z).symm
    rw [arrA, arrA, hd, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have key : arrG A J z' = arrG A J z -
      arrG A J z * (arrA A J z' - arrA A J z) * arrG A J z' := by
    rw [arrG, arrG, Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu', Matrix.mul_one]
    abel
  have hv : ∀ y : ι → ℂ, colC J *ᵥ y = ∑ k, y k • fun x => (J x k : ℂ) := by
    intro y
    funext x
    simp [Matrix.mulVec, dotProduct, colC, Finset.sum_apply, mul_comm]
  have hR : ∀ k, ((colC J)ᵀ *ᵥ (arrG A J z' *ᵥ p)) k = arrV A J z' p fun x => J x k :=
    fun _ => rfl
  unfold arrE
  conv_lhs => unfold arrV
  conv_lhs => rw [key, hA]
  rw [Matrix.sub_mulVec, dotProduct_sub]
  refine congrArg (arrV A J z p g - ·) ?_
  simp only [← Matrix.mulVec_mulVec]
  rw [hv, Matrix.mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mulVec_smul, dotProduct_smul, Matrix.mulVec_diagonal, hR, smul_eq_mul]
  simp only [arrV, Pi.sub_apply]
  ring

open scoped ComplexOrder in
/-- The compression is passive on every block, §48.2 [sub:fractional-2]. -/
private theorem hop_passive {ε : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ} (h : HasHeight ε A)
    (J : Matrix V ι ℝ) {z : ι → ℂ} (hz : ∀ j, (z j).im ≤ 0) (K : Finset ι) :
    ((2 * Complex.I)⁻¹ •
      (blkOn (arrY A J z) K K - (blkOn (arrY A J z) K K)ᴴ)).PosSemidef := by
  have hu := (arr_isUnit hε h J hz).1
  have hCH : (colC J)ᴴ = (colC J)ᵀ := by
    ext i j
    simp [colC]
  have hCT : ((colC J)ᵀ)ᴴ = colC J := by
    ext i j
    simp [colC]
  have hMH : (arrA A J z)ᴴ = Aᴴ + colC J * diagonal (star z) * (colC J)ᵀ := by
    rw [arrA, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hCT, hCH,
      diagonal_conjTranspose, Matrix.mul_assoc]
  have hP : ((2 * Complex.I)⁻¹ • ((arrA A J z)ᴴ - arrA A J z)).PosSemidef := by
    have hd : (2 * Complex.I)⁻¹ • (diagonal (star z) - diagonal z) =
        diagonal fun j => ((-(z j).im : ℝ) : ℂ) := by
      rw [Matrix.diagonal_sub, ← diagonal_smul]
      refine congrArg diagonal (funext fun j => ?_)
      simp only [Pi.smul_apply, Pi.star_apply, smul_eq_mul]
      rw [Complex.star_def, ← neg_sub (z j), Complex.sub_conj]
      push_cast
      field_simp
    have h1 : (arrA A J z)ᴴ - arrA A J z =
        (Aᴴ - A) + colC J * (diagonal (star z) - diagonal z) * (colC J)ᵀ := by
      rw [hMH, arrA, Matrix.mul_sub, Matrix.sub_mul]
      abel
    have e : (2 * Complex.I)⁻¹ • ((arrA A J z)ᴴ - arrA A J z) =
        ((2 * Complex.I)⁻¹ • (Aᴴ - A) - (ε : ℂ) • (1 : Matrix V V ℂ)) + (ε : ℂ) • 1 +
          colC J * diagonal (fun j => ((-(z j).im : ℝ) : ℂ)) * (colC J)ᴴ := by
      rw [sub_add_cancel, h1, smul_add, hCH, ← hd, Matrix.mul_smul, Matrix.smul_mul]
    rw [e]
    refine (h.height.add (PosSemidef.one.smul ?_)).add
      (PosSemidef.mul_mul_conjTranspose_same ?_ (colC J))
    · exact_mod_cast hε.le
    · exact posSemidef_diagonal_iff.2 fun j => Complex.zero_le_real.2 (neg_nonneg.2 (hz j))
  have hMG : arrA A J z * arrG A J z = 1 := Matrix.mul_nonsing_inv _ hu
  have hMGC : arrA A J z * (arrG A J z * colC J) = colC J := by
    rw [← Matrix.mul_assoc, hMG, Matrix.one_mul]
  have h1 : (arrG A J z * colC J)ᴴ * (arrA A J z)ᴴ * (arrG A J z * colC J) = arrY A J z := by
    rw [← conjTranspose_mul, hMGC, hCH, arrY, Matrix.mul_assoc]
  have h2 : (arrG A J z * colC J)ᴴ * arrA A J z * (arrG A J z * colC J) = (arrY A J z)ᴴ := by
    rw [Matrix.mul_assoc, hMGC, arrY, Matrix.mul_assoc (colC J)ᵀ, conjTranspose_mul (colC J)ᵀ, hCT]
  have hfin := (hP.conjTranspose_mul_mul_same (arrG A J z * colC J)).submatrix
    (Subtype.val : K → ι)
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, h1, h2] at hfin
  exact hfin

/-- (50.2) [eq:P71]: on the real fiber of `K` through a point of the box the determinant grows at
most by `(1 + 4 w Λ) ^ #K`, where `Λ` bounds the compression to `K` at the point. -/
private theorem hop_fiber {ε w a₁ Λ : ℝ} {a b : ι → ℝ} (hε : 0 < ε) (ha : 0 ≤ a₁)
    {A : Matrix V V ℂ} (h : HasHeight ε A) (J : Matrix V ι ℝ) (hB : PinBox w a b) {R K : Finset ι}
    {t t' : ι → ℝ} (ht : t ∈ Set.Icc a b) (ht' : t' ∈ Set.Icc a b) (heq : ∀ l ∉ K, t' l = t l)
    (hY : ‖blkOn (arrY A J (dampAt t a₁ R)) K K‖ ≤ Λ) :
    ‖arrD A J (dampAt t' a₁ R)‖ ≤ (1 + 4 * w * Λ) ^ K.card * ‖arrD A J (dampAt t a₁ R)‖ := by
  have hz := hop_damp_im t ha R
  have hz' := hop_damp_im t' ha R
  set z := dampAt t a₁ R with hzdef
  set z' := dampAt t' a₁ R with hz'def
  set Δ : K → ℂ := fun k => z' k - z k with hΔ
  set P : Matrix K ι ℂ := (1 : Matrix ι ι ℂ).submatrix Subtype.val id with hP
  have hdiag : diagonal (z' - z) = Pᵀ * diagonal Δ * P := by
    ext x y
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, transpose_apply, hP, submatrix_apply]
    by_cases hx : x ∈ K
    · rw [Finset.sum_eq_single (⟨x, hx⟩ : K)]
      · by_cases hxy : x = y
        · subst hxy
          have h1 : (1 : Matrix ι ι ℂ) x (id x) = 1 := Matrix.one_apply_eq x
          rw [Matrix.diagonal_apply_eq, h1, one_mul, mul_one]
          simp [hΔ]
        · simp [hxy]
      · intro k _ hk
        have : (k : ι) ≠ x := fun e => hk (Subtype.ext e)
        simp [this]
      · simp
    · have h0 : z' x - z x = 0 := by simp [hzdef, hz'def, dampAt, heq x hx]
      rw [Finset.sum_eq_zero]
      · by_cases hxy : x = y
        · subst hxy
          simp [h0]
        · simp [hxy]
      · intro k _
        have : (k : ι) ≠ x := fun e => hx (e ▸ k.property)
        simp [this]
  have hPY : P * arrY A J z * Pᵀ = blkOn (arrY A J z) K K := by
    ext k l
    simp [Matrix.mul_apply, hP, blkOn, Matrix.one_apply]
  have hdet : (1 + diagonal (z' - z) * arrY A J z).det =
      (1 + diagonal Δ * blkOn (arrY A J z) K K).det := by
    rw [hdiag, show Pᵀ * diagonal Δ * P * arrY A J z = Pᵀ * (diagonal Δ * (P * arrY A J z)) by
      simp only [Matrix.mul_assoc], det_one_add_mul_comm, ← hPY]
    simp only [Matrix.mul_assoc]
  have hw : ∀ k : K, ‖Δ k‖ ≤ 4 * w := fun k => by
    have e : Δ k = ((t' k - t k : ℝ) : ℂ) := by
      simp [hΔ, hzdef, hz'def, dampAt]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h1 := ht.1 k
    have h2 := ht.2 k
    have h3 := ht'.1 k
    have h4 := ht'.2 k
    have h5 := (hB.left k).1
    have h6 := (hB.right k).2
    exact ⟨by linarith, by linarith⟩
  have hdp := (det_passive (hop_passive hε h J hz K) (le_refl (0 : ℝ)) hw).2.2
  rw [Fintype.card_coe] at hdp
  have h3 := (arr_update hε h J hz hz' 0).2.2
  have hw0 : 0 ≤ 4 * w := by linarith [hB.pos]
  rw [h3, norm_mul, hdet, mul_comm]
  refine mul_le_mul_of_nonneg_right (hdp.trans ?_) (norm_nonneg _)
  refine pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg hw0 (norm_nonneg _))) ?_ _
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hY hw0)

/-! ### The hop -/

/-- The entry test for the pair `g, j` at the base `t`: after the further damping `-i R₀` at the
pins in `K` the entry has modulus at least `c`. -/
def EntryTest (A : Matrix V V ℂ) (J : Matrix V ι ℝ) (a₁ R₀ c : ℝ) (R K : Finset ι) (g : V → ℝ)
    (j : ι) (t : ι → ℝ) : Prop :=
  c ≤ ‖arrE A J (fun l => dampAt t a₁ R l - if l ∈ K then (R₀ : ℂ) * Complex.I else 0) g j‖

/-- The integration over the new value of the pin `j ∈ R`, at every old point `t` of the box. The
functional `g` is arbitrary. -/
theorem one_hop {ε w a₁ : ℝ} {a b : ι → ℝ} (hε : 0 < ε) (ha : 0 < a₁) {A : Matrix V V ℂ}
    (h : HasHeight ε A) (J : Matrix V ι ℝ) (hB : PinBox w a b) {R : Finset ι} {j : ι} (hj : j ∈ R)
    (g : V → ℝ) (q : V → ℂ) {t : ι → ℝ} (ht : t ∈ Set.Icc a b) :
    ENNReal.ofReal (w ^ 2 / (24 * (1 + 4 * w / a₁) ^ 4) *
        ‖arrE A J (dampAt t a₁ R) g j * arrV A J (dampAt t a₁ R) q fun x => J x j‖ ^ 2) ≤
      ∫⁻ x, ENNReal.ofReal (‖arrV A J (dampAt (Function.update t j x) a₁ R) q g‖ ^ 2)
        ∂pinLaw (a j) (b j) := by
  have hw := hB.pos
  have hz := hop_damp_im t ha.le R
  set z := dampAt t a₁ R with hzdef
  set E := arrE A J z g j with hEdef
  set Y := arrE A J z (fun x => J x j) j with hYdef
  set vj := arrV A J z q fun x => J x j with hvj
  set vg := arrV A J z q g with hvg
  set β := vg * Y - E * vj with hβ
  have hY : ‖Y‖ ≤ a₁⁻¹ := by
    have h1 := (arr_blocks hε h J hz ha (P := {j}) (fun l hl => by
      rw [Finset.mem_singleton] at hl
      simp [hzdef, dampAt, hl, hj]) {j}).1
    have h2 := hop_entry_le (blkOn (arrY A J z) {j} {j}) ⟨j, Finset.mem_singleton_self j⟩
      ⟨j, Finset.mem_singleton_self j⟩
    rw [hYdef, ← hop_Y_apply]
    exact h2.trans h1
  have hΛ : 0 < 1 + 4 * w / a₁ := by positivity
  have hpt : ∀ x ∈ Set.Icc (a j) (b j),
      ‖(vg - (t j : ℂ) * β) + β * (x : ℂ)‖ ^ 2 / (1 + 4 * w / a₁) ^ 2 ≤
        ‖arrV A J (dampAt (Function.update t j x) a₁ R) q g‖ ^ 2 := by
    intro x hx
    have hz' := hop_damp_im (Function.update t j x) ha.le R
    set z' := dampAt (Function.update t j x) a₁ R with hz'def
    set s : ℂ := (x : ℂ) - (t j : ℂ) with hs
    have hsum : ∀ f : ι → ℂ, ∑ k, (z' k - z k) * f k = s * f j := by
      intro f
      rw [Finset.sum_eq_single j]
      · simp [hz'def, hzdef, dampAt, hs]
      · intro k _ hk
        simp [hz'def, hzdef, dampAt, hk]
      · simp
    have h1 : ∀ (p : V → ℂ) (g' : V → ℝ), arrV A J z' p g' = arrV A J z p g' -
        s * (arrE A J z g' j * arrV A J z' p fun x => J x j) := fun p g' => by
      rw [hop_shift hε h J hz hz' p g', hsum]
    have hY' : arrE A J z' (fun x => J x j) j * (1 + s * Y) = Y := by
      have h2 : arrE A J z' (fun x => J x j) j =
          Y - s * (Y * arrE A J z' (fun x => J x j) j) :=
        h1 (fun x => (J x j : ℂ)) (fun x => J x j)
      linear_combination h2
    have hne : 1 + s * Y ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hY'
      rw [← hY', mul_zero, add_zero] at h0
      exact one_ne_zero h0
    have hvj' : (arrV A J z' q fun x => J x j) * (1 + s * Y) = vj := by
      have h2 : (arrV A J z' q fun x => J x j) =
          vj - s * (Y * arrV A J z' q fun x => J x j) := h1 q fun x => J x j
      linear_combination h2
    have hvg' : arrV A J z' q g * (1 + s * Y) = (vg - (t j : ℂ) * β) + β * (x : ℂ) := by
      have h2 : arrV A J z' q g = vg - s * (E * arrV A J z' q fun x => J x j) := h1 q g
      have e : (vg - (t j : ℂ) * β) + β * (x : ℂ) = vg + s * β := by
        rw [hs]
        ring
      rw [e, hβ]
      linear_combination (1 + s * Y) * h2 - s * E * hvj'
    have hs4 : ‖s‖ ≤ 4 * w := by
      have e : s = ((x - t j : ℝ) : ℂ) := by simp [hs]
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have h1 := ht.1 j
      have h2 := ht.2 j
      have h3 := hx.1
      have h4 := hx.2
      have h5 := (hB.left j).1
      have h6 := (hB.right j).2
      exact ⟨by linarith, by linarith⟩
    have hden : ‖1 + s * Y‖ ≤ 1 + 4 * w / a₁ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, div_eq_mul_inv]
      exact add_le_add le_rfl (mul_le_mul hs4 hY (norm_nonneg _) (by linarith))
    rw [div_le_iff₀ (pow_pos hΛ 2), ← hvg', norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hden 2) (sq_nonneg _)
  have hmean := affine_mean_sq hw (hB.left j).2 (hB.right j).1 (vg - (t j : ℂ) * β) β
    (t₀ := t j) ⟨ht.1 j, ht.2 j⟩
  have e0 : vg - (t j : ℂ) * β + β * (t j : ℂ) = vg := by ring
  rw [e0] at hmean
  set M := max (‖vg‖ ^ 2 / 4) (w ^ 2 * ‖β‖ ^ 2 / 12) with hMdef
  have hnum : w ^ 2 / (24 * (1 + 4 * w / a₁) ^ 4) * ‖E * vj‖ ^ 2 ≤
      ((1 + 4 * w / a₁) ^ 2)⁻¹ * M := by
    have hρ : 0 ≤ w / a₁ := div_nonneg hw.le ha.le
    have h1 : ‖E * vj‖ ≤ ‖vg‖ * a₁⁻¹ + ‖β‖ := by
      have : E * vj = vg * Y - β := by
        rw [hβ]
        ring
      rw [this]
      refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hY (norm_nonneg _)
    have h2 : w * ‖E * vj‖ ≤ w / a₁ * ‖vg‖ + w * ‖β‖ := by
      refine (mul_le_mul_of_nonneg_left h1 hw.le).trans_eq ?_
      ring
    have h3 : (w * ‖E * vj‖) ^ 2 ≤ 24 * (1 + 4 * (w / a₁)) ^ 2 * M := by
      have hM1 : ‖vg‖ ^ 2 ≤ 4 * M := by
        have : ‖vg‖ ^ 2 / 4 ≤ M := le_max_left _ _
        linarith
      have hM2 : (w * ‖β‖) ^ 2 ≤ 12 * M := by
        have : w ^ 2 * ‖β‖ ^ 2 / 12 ≤ M := le_max_right _ _
        rw [mul_pow]
        linarith
      have hM0 : 0 ≤ M := by
        have := sq_nonneg ‖vg‖
        linarith
      have h4 := pow_le_pow_left₀ (mul_nonneg hw.le (norm_nonneg _)) h2 2
      have h5 : (w / a₁ * ‖vg‖ + w * ‖β‖) ^ 2 ≤
          2 * ((w / a₁) ^ 2 * ‖vg‖ ^ 2) + 2 * (w * ‖β‖) ^ 2 := by
        nlinarith [sq_nonneg (w / a₁ * ‖vg‖ - w * ‖β‖)]
      have h6 : (w / a₁) ^ 2 * ‖vg‖ ^ 2 ≤ (w / a₁) ^ 2 * (4 * M) :=
        mul_le_mul_of_nonneg_left hM1 (sq_nonneg _)
      nlinarith [mul_nonneg hρ hM0, mul_nonneg (sq_nonneg (w / a₁)) hM0]
    have e : 1 + 4 * (w / a₁) = 1 + 4 * w / a₁ := by ring
    rw [e, mul_pow] at h3
    rw [div_mul_eq_mul_div, inv_mul_eq_div,
      div_le_div_iff₀ (by positivity) (pow_pos hΛ 2)]
    nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg (1 + 4 * w / a₁))]
  refine (ENNReal.ofReal_le_ofReal hnum).trans ?_
  rw [ENNReal.ofReal_mul (inv_nonneg.2 (sq_nonneg _))]
  refine (mul_le_mul_right hmean _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hop_ae_pin (a j) (b j)] with x hx
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 (sq_nonneg _)), inv_mul_eq_div]
  exact ENNReal.ofReal_le_ofReal (hpt x hx)

/-- (50.3) [eq:P72] with explicit constants: `L` bounds the determinant on the real fiber of `K`
through the base `t`, relative to its value at `t`. -/
theorem hop_entry {ε w a₁ R₀ c L : ℝ} {a b : ι → ℝ} (hε : 0 < ε) (ha : 0 ≤ a₁)
    {A : Matrix V V ℂ} (h : HasHeight ε A) (J : Matrix V ι ℝ) (hB : PinBox w a b) (hR : 0 ≤ R₀)
    (hc : 0 ≤ c) {R K : Finset ι} (g : V → ℝ) (j : ι) (q : V → ℂ) {t : ι → ℝ}
    (ht : t ∈ Set.Icc a b) (hE : EntryTest A J a₁ R₀ c R K g j t)
    (hL : ∀ t' ∈ Set.Icc a b, (∀ l ∉ K, t' l = t l) →
      ‖arrD A J (dampAt t' a₁ R)‖ ≤ L * ‖arrD A J (dampAt t a₁ R)‖) :
    ENNReal.ofReal (((16 * (3 + R₀ / w)) ^ (8 * K.card))⁻¹ * (L ^ 4)⁻¹ * c ^ 2 *
        ‖arrV A J (dampAt t a₁ R) q fun x => J x j‖ ^ 2) ≤
      lmarginal (fun l => pinLaw (a l) (b l)) K (fun t' => ENNReal.ofReal
        (‖arrE A J (dampAt t' a₁ R) g j * arrV A J (dampAt t' a₁ R) q fun x => J x j‖ ^ 2)) t := by
  have hw := hB.pos
  have hz := hop_damp_im t ha R
  have hD : arrD A J (dampAt t a₁ R) ≠ 0 := (arr_isUnit hε h J hz).1.ne_zero
  have hD0 : 0 < ‖arrD A J (dampAt t a₁ R)‖ := norm_pos_iff.2 hD
  have hL1 : 1 ≤ L := by
    have h1 := hL t ht fun _ _ => rfl
    exact le_of_mul_le_mul_right (by rwa [one_mul]) hD0
  have : ∀ k : K, IsProbabilityMeasure (pinLaw (a k) (b k)) := fun k => hop_prob hB k
  -- the coefficients on the fiber of `K`
  obtain ⟨ext, hext⟩ : ∃ ext : (K → ℂ) → ι → ℂ, ext = fun ζ l =>
      (if hl : l ∈ K then ζ ⟨l, hl⟩ else (t l : ℂ)) -
        if l ∈ R then (a₁ : ℂ) * Complex.I else 0 := ⟨_, rfl⟩
  have hreal : ∀ u : K → ℝ,
      ext (pinC u) = dampAt (Function.updateFinset t K u) a₁ R := by
    intro u
    funext l
    by_cases hl : l ∈ K
    · simp [hext, dampAt, pinC, Function.updateFinset, hl]
    · simp [hext, dampAt, Function.updateFinset, hl]
  have hupd : ∀ (ζ : K → ℂ) (k : K) (s : ℂ), ext (Function.update ζ k s) =
      Function.update (ext ζ) k (s - if (k : ι) ∈ R then (a₁ : ℂ) * Complex.I else 0) := by
    intro ζ k s
    funext l
    by_cases hl : l = k
    · subst hl
      simp [hext]
    · rw [Function.update_of_ne hl]
      by_cases hlK : l ∈ K
      · have : (⟨l, hlK⟩ : K) ≠ k := fun e => hl (congrArg Subtype.val e)
        simp [hext, hlK, this]
      · simp [hext, hlK]
  have haff : ∀ F : (ι → ℂ) → ℂ, MultiAffine F → ∀ d : ℂ, MultiAffine fun ζ => F (ext ζ) * d := by
    intro F hF d ζ k s
    have e : ∀ s : ℂ, F (ext (Function.update ζ k s)) =
        (1 - (s - if (k : ι) ∈ R then (a₁ : ℂ) * Complex.I else 0)) *
            F (Function.update (ext ζ) k 0) +
          (s - if (k : ι) ∈ R then (a₁ : ℂ) * Complex.I else 0) *
            F (Function.update (ext ζ) k 1) := fun s => by
      rw [hupd, hF]
    simp only [e]
    ring
  have hB1 := (arr_multiAffine A J (fun x => (J x j : ℂ)) g).2.1
  have hB2 := (arr_multiAffine A J q fun x => J x j).2.1
  have hBeq1 : ∀ y : ι → ℂ, arrD A J y ≠ 0 →
      arrB A J y (fun x => (J x j : ℂ)) g = arrD A J y * arrE A J y g j :=
    (arr_multiAffine A J (fun x => (J x j : ℂ)) g).2.2
  have hBeq2 := (arr_multiAffine A J q fun x => J x j).2.2
  -- the test point and the real point
  have hz₁ : ext (fun k => (t k : ℂ) - (R₀ : ℂ) * Complex.I) =
      fun l => dampAt t a₁ R l - if l ∈ K then (R₀ : ℂ) * Complex.I else 0 := by
    funext l
    by_cases hl : l ∈ K
    · simp only [hext, dampAt, hl, dite_eq_left, ite_true]
      ring
    · simp [hext, dampAt, hl]
  have hz₂ : ext (fun k => (t k : ℂ)) = dampAt t a₁ R := by
    funext l
    by_cases hl : l ∈ K <;> simp [hext, dampAt, hl]
  have hQ₁ : c ≤ ‖arrB A J (ext fun k => (t k : ℂ) - (R₀ : ℂ) * Complex.I)
      (fun x => (J x j : ℂ)) g * (arrD A J (dampAt t a₁ R))⁻¹‖ := by
    rw [hz₁]
    unfold EntryTest at hE
    set y : ι → ℂ := fun l => dampAt t a₁ R l - if l ∈ K then (R₀ : ℂ) * Complex.I else 0 with hy
    have e : y = fun l => dampAt t a₁ R l -
        ((if l ∈ K then R₀ else 0 : ℝ) : ℂ) * Complex.I := by
      funext l
      rw [hy]
      split_ifs <;> simp [*]
    have hy0 : ∀ l, (y l).im ≤ 0 := fun l => by
      have h1 := hz l
      simp only [hy, Complex.sub_im]
      split_ifs <;> simp <;> linarith
    have hDy : arrD A J y ≠ 0 := (arr_isUnit hε h J hy0).1.ne_zero
    have hle : ‖arrD A J (dampAt t a₁ R)‖ ≤ ‖arrD A J y‖ := by
      rw [e]
      exact arr_det_damp hε h J hz (c := fun l => if l ∈ K then R₀ else 0)
        fun l => by split_ifs <;> simp [hR]
    rw [hBeq1 _ hDy, norm_mul, norm_mul, norm_inv, mul_comm, ← mul_assoc]
    refine hE.trans (le_mul_of_one_le_left (norm_nonneg _) ?_)
    rw [inv_mul_eq_div, one_le_div hD0]
    exact hle
  have hQ₂ : arrB A J (ext fun k => (t k : ℂ)) q (fun x => J x j) *
      (arrD A J (dampAt t a₁ R))⁻¹ = arrV A J (dampAt t a₁ R) q fun x => J x j := by
    rw [hz₂, hBeq2 _ hD, mul_comm, inv_mul_cancel_left₀ hD]
  have hbox : PinBox w (fun k : K => a k) (fun k : K => b k) :=
    ⟨hB.pos, fun k => hB.left k, fun k => hB.right k⟩
  have htk : ∀ k : K, |t k| ≤ 2 * w := fun k => by
    have h1 := ht.1 k
    have h2 := ht.2 k
    have h5 := (hB.left k).1
    have h6 := (hB.right k).2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hn₁ : ∀ k : K, ‖(t k : ℂ) - (R₀ : ℂ) * Complex.I‖ ≤ 2 * w + R₀ := fun k => by
    refine (norm_sub_le _ _).trans (add_le_add ?_ (le_of_eq ?_))
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact htk k
    · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg hR]
  have hn₂ : ∀ k : K, ‖(t k : ℂ)‖ ≤ 2 * w + R₀ := fun k => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [htk k]
  have hprod := product_lower (R := 2 * w + R₀) hbox
    (haff _ hB1 (arrD A J (dampAt t a₁ R))⁻¹) (haff _ hB2 (arrD A J (dampAt t a₁ R))⁻¹)
    (z₁ := fun k => (t k : ℂ) - (R₀ : ℂ) * Complex.I) (z₂ := fun k => (t k : ℂ)) hn₁ hn₂
  have hR' : 1 + (2 * w + R₀) / w = 3 + R₀ / w := by
    field_simp
    ring
  rw [hR', Fintype.card_coe, hQ₂] at hprod
  obtain ⟨F, hF⟩ : ∃ F : (ι → ℝ) → ℝ≥0∞, F = fun t' => ENNReal.ofReal
      (‖arrE A J (dampAt t' a₁ R) g j * arrV A J (dampAt t' a₁ R) q fun x => J x j‖ ^ 2) :=
    ⟨_, rfl⟩
  rw [← hF]
  have hup : (∫⁻ u, ENNReal.ofReal
        (‖arrB A J (ext (pinC u)) (fun x => (J x j : ℂ)) g * (arrD A J (dampAt t a₁ R))⁻¹‖ ^ 2 *
          ‖arrB A J (ext (pinC u)) q (fun x => J x j) * (arrD A J (dampAt t a₁ R))⁻¹‖ ^ 2)
        ∂boxLaw (fun k : K => a k) (fun k : K => b k)) ≤
      ENNReal.ofReal (L ^ 4) * lmarginal (fun l => pinLaw (a l) (b l)) K F t := by
    unfold lmarginal boxLaw
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hop_ae_box (a := fun k : K => a k) (b := fun k : K => b k)] with u hu
    have ht' := hop_update_mem ht hu
    have hfib := hL _ ht' fun l hl => by simp [Function.updateFinset, hl]
    have hD' : arrD A J (dampAt (Function.updateFinset t K u) a₁ R) ≠ 0 :=
      (arr_isUnit hε h J (hop_damp_im _ ha R)).1.ne_zero
    rw [hF, ← ENNReal.ofReal_mul (by positivity), hreal, hBeq1 _ hD', hBeq2 _ hD']
    refine ENNReal.ofReal_le_ofReal ?_
    have hr : ‖arrD A J (dampAt (Function.updateFinset t K u) a₁ R)‖ *
        ‖(arrD A J (dampAt t a₁ R))⁻¹‖ ≤ L := by
      rw [norm_inv, ← div_eq_mul_inv, div_le_iff₀ hD0]
      exact hfib
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hr 4) (sq_nonneg _))
    simp only [norm_mul]
    ring
  have hL4 : (0 : ℝ) < L ^ 4 := pow_pos (lt_of_lt_of_le one_pos hL1) 4
  have hC : 0 ≤ ((16 * (3 + R₀ / w)) ^ (8 * K.card))⁻¹ := by
    have : 0 ≤ R₀ / w := div_nonneg hR hw.le
    positivity
  have h0 : ENNReal.ofReal (((16 * (3 + R₀ / w)) ^ (8 * K.card))⁻¹ *
        (c ^ 2 * ‖arrV A J (dampAt t a₁ R) q fun x => J x j‖ ^ 2)) ≤
      ENNReal.ofReal (L ^ 4) * lmarginal (fun l => pinLaw (a l) (b l)) K F t :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hc hQ₁ 2) (sq_nonneg _)) hC)).trans (hprod.trans hup)
  have h1 := mul_le_mul_right h0 (ENNReal.ofReal (L ^ 4)⁻¹)
  rw [← mul_assoc (ENNReal.ofReal (L ^ 4)⁻¹), ← ENNReal.ofReal_mul (inv_nonneg.2 hL4.le),
    ← ENNReal.ofReal_mul (inv_nonneg.2 hL4.le), inv_mul_cancel₀ hL4.ne', ENNReal.ofReal_one,
    one_mul] at h1
  refine le_of_eq_of_le (congrArg ENNReal.ofReal ?_) h1
  ring

/-- The final hop, (50.4) [eq:P73]: the sparse set may leave `R`; the bound `Λ` of the compression
to `K` and the entry test are needed only on the set `S` of bases, which may depend on every pin.
The left mean is over the whole box. -/
theorem hop_last {ε w a₁ R₀ c Λ : ℝ} {a b : ι → ℝ} (hε : 0 < ε) (ha : 0 < a₁) {A : Matrix V V ℂ}
    (h : HasHeight ε A) (J : Matrix V ι ℝ) (hB : PinBox w a b) (hR : 0 ≤ R₀) (hc : 0 ≤ c)
    (hΛ : 0 ≤ Λ) {R K : Finset ι} (g : V → ℝ) {j : ι} (hj : j ∈ R) (hjK : j ∉ K) (q : V → ℂ)
    {S : Set (ι → ℝ)} (hE : ∀ t ∈ Set.Icc a b, t ∈ S → EntryTest A J a₁ R₀ c R K g j t ∧
      ‖blkOn (arrY A J (dampAt t a₁ R)) K K‖ ≤ Λ) :
    ENNReal.ofReal (w ^ 2 * c ^ 2 / (24 * (1 + 4 * w / a₁) ^ 4) *
        ((16 * (3 + R₀ / w)) ^ (8 * K.card) * (1 + 4 * w * Λ) ^ (4 * K.card))⁻¹) *
        ∫⁻ t, S.indicator (fun t => ENNReal.ofReal
          (‖arrV A J (dampAt t a₁ R) q fun x => J x j‖ ^ 2)) t ∂boxLaw a b ≤
      ∫⁻ t, ENNReal.ofReal (‖arrV A J (dampAt t a₁ R) q g‖ ^ 2) ∂boxLaw a b := by
  have : ∀ l, IsProbabilityMeasure (pinLaw (a l) (b l)) := fun l => hop_prob hB l
  obtain ⟨F, hF⟩ : ∃ F : (ι → ℝ) → ℝ≥0∞, F = fun t' => ENNReal.ofReal
      (‖arrE A J (dampAt t' a₁ R) g j * arrV A J (dampAt t' a₁ R) q fun x => J x j‖ ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : (ι → ℝ) → ℝ≥0∞, G = fun t' => ENNReal.ofReal
      (‖arrV A J (dampAt t' a₁ R) q g‖ ^ 2) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : (ι → ℝ) → ℝ≥0∞, H = fun t' => ENNReal.ofReal
      (‖arrV A J (dampAt t' a₁ R) q fun x => J x j‖ ^ 2) := ⟨_, rfl⟩
  rw [← hG, ← hH]
  have hFm : Measurable F := by
    rw [hF]
    exact (((hop_cont hε ha.le h J R (fun x => (J x j : ℂ)) g).mul
      (hop_cont hε ha.le h J R q fun x => J x j)).norm.pow 2).measurable.ennreal_ofReal
  have hGm : Measurable G := by
    rw [hG]
    exact ((hop_cont hε ha.le h J R q g).norm.pow 2).measurable.ennreal_ofReal
  have hae : ∀ᵐ t ∂Measure.pi (fun l => pinLaw (a l) (b l)), t ∈ Set.Icc a b := by
    filter_upwards [hop_ae_box (a := a) (b := b)] with t ht
    exact ⟨fun l => (ht l).1, fun l => (ht l).2⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ((16 * (3 + R₀ / w)) ^ (8 * K.card))⁻¹ *
      (((1 + 4 * w * Λ) ^ K.card) ^ 4)⁻¹ * c ^ 2 := ⟨_, rfl⟩
  unfold boxLaw
  have h1 : ENNReal.ofReal C * ∫⁻ t, S.indicator H t ∂Measure.pi (fun l => pinLaw (a l) (b l)) ≤
      ∫⁻ t, F t ∂Measure.pi (fun l => pinLaw (a l) (b l)) := by
    rw [← hop_int_marg (fun l => pinLaw (a l) (b l)) K hFm,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with t ht
    by_cases hS : t ∈ S
    · rw [Set.indicator_of_mem hS]
      have hfib : ∀ t' ∈ Set.Icc a b, (∀ l ∉ K, t' l = t l) → ‖arrD A J (dampAt t' a₁ R)‖ ≤
          (1 + 4 * w * Λ) ^ K.card * ‖arrD A J (dampAt t a₁ R)‖ := fun t' ht' heq =>
        hop_fiber hε ha.le h J hB ht ht' heq (hE t ht hS).2
      have h2 := hop_entry hε ha.le h J hB hR hc g j q ht (hE t ht hS).1 hfib
      rw [hH, hC]
      dsimp only
      rw [hF, ← ENNReal.ofReal_mul (by
        have : 0 ≤ R₀ / w := div_nonneg hR hB.pos.le
        have := hB.pos
        positivity)]
      exact h2
    · rw [Set.indicator_of_notMem hS, mul_zero]
      exact zero_le
  have h2 : ENNReal.ofReal (w ^ 2 / (24 * (1 + 4 * w / a₁) ^ 4)) *
        ∫⁻ t, F t ∂Measure.pi (fun l => pinLaw (a l) (b l)) ≤
      ∫⁻ t, G t ∂Measure.pi (fun l => pinLaw (a l) (b l)) := by
    rw [← hop_int_marg (fun l => pinLaw (a l) (b l)) {j} hGm,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with t ht
    rw [lmarginal_singleton, hF, hG]
    dsimp only
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact one_hop hε ha h J hB hj g q ht
  have h3 := (mul_le_mul_right h1
    (ENNReal.ofReal (w ^ 2 / (24 * (1 + 4 * w / a₁) ^ 4)))).trans h2
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at h3
  refine le_of_eq_of_le (congrArg (fun r => ENNReal.ofReal r *
    ∫⁻ t, S.indicator H t ∂Measure.pi (fun l => pinLaw (a l) (b l))) ?_) h3
  rw [hC, ← pow_mul (1 + 4 * w * Λ), mul_comm K.card 4]
  simp only [div_eq_mul_inv, mul_inv]
  ring

end AndersonEdge.Layers
