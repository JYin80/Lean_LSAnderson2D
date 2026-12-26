module

public import AndersonEdge.Incident.Minors
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The incident measure on the pin cube

The small column of a matrix with bounded principal minors and the scalar estimate (47.6)
[eq:P56].
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder

noncomputable section

namespace AndersonEdge.Incident

/-! ### The small column -/

/-- The determinant of `I + M` is the sum of the principal minors of `M`. -/
private theorem scalar_det_one_add {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    (1 + M).det = ∑ I : Finset ι, minor M I := by
  have h1 : (1 + M).det =
      ((1 + (Polynomial.X : Polynomial ℂ) • M.map Polynomial.C).det).eval 1 := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.add_apply, Matrix.one_apply, apply_ite]
  have hdeg : ((1 + (Polynomial.X : Polynomial ℂ) • M.map Polynomial.C).det).natDegree <
      Fintype.card ι + 1 := by
    have := Polynomial.natDegree_det_X_add_C_le M 1
    rw [Matrix.map_one _ (map_zero _) (map_one _), add_comm] at this
    omega
  rw [h1, Polynomial.eval_eq_sum_range' hdeg]
  simp only [one_pow, mul_one, Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  rw [← Finset.powerset_univ, Finset.sum_powerset]
  rfl

/-- The principal minors of `diag(d) Aᵀ`. -/
private theorem scalar_minor_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (d : ι → ℂ) (I : Finset ι) :
    minor (Matrix.diagonal d * Aᵀ) I = (∏ i ∈ I, d i) * minor A I := by
  have h : (Matrix.diagonal d * Aᵀ).submatrix (Subtype.val : I → ι) Subtype.val =
      Matrix.diagonal (fun i : I => d i) * (A.submatrix (Subtype.val : I → ι) Subtype.val)ᵀ := by
    ext i j
    simp [Matrix.diagonal_mul]
  rw [minor, h, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose, minor,
    Finset.prod_coe_sort I d]

/-- A matrix with small entries `d` and bounded principal minors gives an invertible
`I + diag(d) Aᵀ`. -/
private theorem scalar_det_ne {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    {P s : ℝ} (hP : 0 ≤ P) (hs : 0 ≤ s) (hA : ∀ I : Finset ι, ‖minor A I‖ ≤ P ^ I.card)
    {d : ι → ℂ} (hd : ∀ i, ‖d i‖ ≤ s) (hn : Fintype.card ι * (s * P) ≤ 1 / 2) :
    (1 + Matrix.diagonal d * Aᵀ).det ≠ 0 := by
  intro h0
  rw [scalar_det_one_add] at h0
  have hx : 0 ≤ s * P := mul_nonneg hs hP
  have h1 : minor (Matrix.diagonal d * Aᵀ) ∅ = 1 := by simp [minor]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), h1] at h0
  have h2 : ∀ I : Finset ι, ‖minor (Matrix.diagonal d * Aᵀ) I‖ ≤ (s * P) ^ I.card := fun I => by
    rw [scalar_minor_diag, norm_mul, mul_pow, norm_prod]
    refine mul_le_mul ?_ (hA I) (norm_nonneg _) (pow_nonneg hs _)
    calc ∏ i ∈ I, ‖d i‖ ≤ ∏ _i ∈ I, s := Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
          fun i _ => hd i
      _ = s ^ I.card := Finset.prod_const _
  have h3 : ∑ I : Finset ι, (s * P) ^ I.card = (s * P + 1) ^ Fintype.card ι := by
    have := Finset.sum_pow_mul_eq_add_pow (s * P) 1 (Finset.univ : Finset ι)
    simpa using this
  have h4 : ‖∑ I ∈ Finset.univ.erase (∅ : Finset ι), minor (Matrix.diagonal d * Aᵀ) I‖ ≤
      (s * P + 1) ^ Fintype.card ι - 1 := by
    rw [← h3, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset ι))]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.card_empty, pow_zero, add_sub_cancel_left]
    exact Finset.sum_le_sum fun I _ => h2 I
  have h5 : (s * P + 1) ^ Fintype.card ι ≤ Real.exp (1 / 2) := by
    calc (s * P + 1) ^ Fintype.card ι ≤ Real.exp (s * P) ^ Fintype.card ι :=
          pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp _) _
      _ = Real.exp (Fintype.card ι * (s * P)) := (Real.exp_natCast_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 hn
  have h6 : Real.exp (1 / 2) < 2 := by
    have h7 : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have := Real.add_one_lt_exp (x := -(1 / 2)) (by norm_num)
    nlinarith [Real.exp_pos (1 / 2)]
  have h8 : ∑ I ∈ Finset.univ.erase (∅ : Finset ι), minor (Matrix.diagonal d * Aᵀ) I = -1 := by
    linear_combination h0
  rw [h8, norm_neg, norm_one] at h4
  linarith

/-- The uniform law on `[-1, 1]` is a probability law. -/
private theorem scalar_jitter_prob : IsProbabilityMeasure jitter := ⟨by
  rw [jitter, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩

attribute [local instance] scalar_jitter_prob

/-- An affine function with a large coefficient is small only on a short interval. -/
private theorem scalar_affine_small {α w : ℂ} {c : ℝ} (hα : α ≠ 0) :
    jitter {x : ℝ | ‖w + (x : ℂ) * α‖ ≤ c} ≤ ENNReal.ofReal (c / ‖α‖) := by
  have hα' : 0 < ‖α‖ := norm_pos_iff.2 hα
  have h1 : volume {x : ℝ | ‖w + (x : ℂ) * α‖ ≤ c} ≤ ENNReal.ofReal (2 * (c / ‖α‖)) := by
    refine (Real.volume_le_diam _).trans (Metric.ediam_le fun x hx y hy => ?_)
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : dist x y * ‖α‖ ≤ 2 * c := by
      have h3 : ((x - y : ℝ) : ℂ) * α = (w + (x : ℂ) * α) - (w + (y : ℂ) * α) := by
        push_cast
        ring
      rw [Real.dist_eq, ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul, h3]
      have hx' : ‖w + (x : ℂ) * α‖ ≤ c := hx
      have hy' : ‖w + (y : ℂ) * α‖ ≤ c := hy
      linarith [norm_sub_le (w + (x : ℂ) * α) (w + (y : ℂ) * α)]
    rw [← mul_div_assoc, le_div_iff₀ hα']
    exact h2
  rw [jitter, _root_.smul_apply, smul_eq_mul]
  refine (mul_le_mul_right ((Measure.restrict_apply_le _ _).trans h1) _).trans ?_
  rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat, ← mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- A linear form with one large coefficient is small only on a small part of the cube. -/
private theorem scalar_form_small {ι : Type*} [Fintype ι] (α : ι → ℂ) {c : ℝ}
    {j : ι} (hj : α j ≠ 0) :
    cubeLaw ι {x | ‖∑ i, (x i : ℂ) * α i‖ ≤ c} ≤ ENNReal.ofReal (c / ‖α j‖) := by
  classical
  have hm : MeasurableSet {x : ι → ℝ | ‖∑ i, (x i : ℂ) * α i‖ ≤ c} := by
    refine measurableSet_le (Continuous.measurable ?_) measurable_const
    fun_prop
  rw [← lintegral_indicator_one hm, cubeLaw]
  refine (lintegral_le_of_lmarginal_le {j} (g := fun _ => ENNReal.ofReal (c / ‖α j‖))
    (measurable_one.indicator hm) measurable_const fun x => ?_).trans_eq (by simp)
  rw [lmarginal_singleton, lmarginal_singleton]
  simp only [lintegral_const, measure_univ, mul_one]
  have h1 : ∀ v : ℝ, ({x : ι → ℝ | ‖∑ i, (x i : ℂ) * α i‖ ≤ c}.indicator 1
      (Function.update x j v) : ℝ≥0∞) = {v : ℝ | ‖(∑ i ∈ Finset.univ.erase j, (x i : ℂ) * α i) +
        (v : ℂ) * α j‖ ≤ c}.indicator 1 v := fun v => by
    have h2 : ∑ i, ((Function.update x j v i : ℝ) : ℂ) * α i =
        (∑ i ∈ Finset.univ.erase j, (x i : ℂ) * α i) + (v : ℂ) * α j := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, h2, Pi.one_apply]
  simp only [h1]
  rw [lintegral_indicator_one]
  · exact scalar_affine_small hj
  · refine measurableSet_le (Continuous.measurable ?_) measurable_const
    fun_prop

/-- Almost every point of the cube has coordinates in `[-1, 1]`. -/
private theorem scalar_ae_cube (ι : Type*) [Fintype ι] :
    ∀ᵐ x ∂cubeLaw ι, ∀ j, |x j| ≤ 1 := by
  rw [ae_all_iff]
  intro j
  have h : ∀ᵐ v ∂jitter, |v| ≤ 1 := by
    rw [jitter]
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    exact abs_le.2 hv
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : ι => jitter) (i := j)).eventually h

/-- A matrix whose principal minors on `I` are at most `P^{|I|}` has a column with entries at most
`C n² P`, end of §47.3 [sub:incident-3]. -/
theorem small_column : ∃ C : ℝ, 1 ≤ C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) (P : ℝ), 1 ≤ P → (∀ I : Finset ι, ‖minor A I‖ ≤ P ^ I.card) →
    ∃ i, ∀ j, ‖A j i‖ ≤ C * Fintype.card ι ^ 2 * P := by
  refine ⟨4, by norm_num, ?_⟩
  intro ι _ _ _ A P hP hA
  by_contra hcon
  push Not at hcon
  choose f hf using hcon
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  set n : ℝ := (Fintype.card ι : ℝ) with hndef
  have hc : 0 < 2 * n * P := by positivity
  have hbig : ∀ i, 0 < ‖A (f i) i‖ := fun i => lt_trans (by positivity) (hf i)
  have h1 : ∀ i, cubeLaw ι {x | ‖∑ j, (x j : ℂ) * A j i‖ ≤ 2 * n * P} ≤
      ENNReal.ofReal (1 / (2 * n)) := fun i => by
    refine (scalar_form_small (fun j => A j i) (norm_pos_iff.1 (hbig i))).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_div_iff₀ (hbig i) (by positivity)]
    nlinarith [hf i]
  have h2 : cubeLaw ι (⋃ i, {x | ‖∑ j, (x j : ℂ) * A j i‖ ≤ 2 * n * P}) < 1 := by
    refine ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => h1 i)).trans_lt ?_
    rw [Finset.sum_const, Finset.card_univ, ← ENNReal.ofReal_nsmul, ← ENNReal.ofReal_one]
    refine (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ?_
    rw [nsmul_eq_mul, ← hndef]
    have : n * (1 / (2 * n)) = 1 / 2 := by field_simp
    linarith
  obtain ⟨x, hx, hx1⟩ : ∃ x, x ∉ (⋃ i, {x : ι → ℝ | ‖∑ j, (x j : ℂ) * A j i‖ ≤ 2 * n * P}) ∧
      ∀ j, |x j| ≤ 1 := by
    by_contra hno
    push Not at hno
    refine h2.ne' ?_
    rw [← (cubeLaw_isProbability ι).measure_univ]
    refine le_antisymm (measure_mono_ae ?_) (measure_mono (Set.subset_univ _))
    filter_upwards [scalar_ae_cube ι] with x hx _
    by_contra hx'
    obtain ⟨j, hj⟩ := hno x hx'
    exact absurd (hx j) (not_le.2 hj)
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hx
  set y : ι → ℂ := fun i => ∑ j, (x j : ℂ) * A j i with hy
  have hy0 : ∀ i, 0 < ‖y i‖ := fun i => hc.trans (hx i)
  refine scalar_det_ne (s := 1 / (2 * n * P)) (by linarith) (by positivity) hA
    (d := fun i => -(x i : ℂ) / y i) (fun i => ?_) ?_ ?_
  · rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact div_le_div₀ zero_le_one (hx1 i) hc (hx i).le
  · rw [← hndef]
    refine le_of_eq ?_
    field_simp
  · refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun i => (x i : ℂ), ?_, ?_⟩
    · intro h0
      obtain ⟨i⟩ := ‹Nonempty ι›
      refine (hy0 i).ne' ?_
      rw [norm_eq_zero, hy]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [show (x j : ℂ) = 0 from congrFun h0 j, zero_mul]
    · funext i
      have h3 : (Aᵀ *ᵥ fun i => (x i : ℂ)) i = y i := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hy]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Pi.add_apply,
        Matrix.mulVec_diagonal, h3, div_mul_cancel₀ _ (norm_pos_iff.1 (hy0 i))]
      simp

/-! ### The contradiction at one point of the cube -/

/-- The data (47.5) [eq:P55] at one point of the cube. -/
def PinData {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (A : Matrix V V ℂ) (pos : ι → V) (o : V) (δ H₁ q₀ : ℝ) (z₀ : ℂ) (R : ι → ℂ) (θ : ι → ℝ) :
    Prop :=
  ∑ i, ‖R i‖ ≤ H₁ ∧ ‖z₀‖ ≤ H₁ ∧
    (∀ i, ‖(∑ j, pinY A pos δ θ i j * R j) + z₀ * pinU A pos o δ θ i‖ ≤ H₁) ∧
    (‖pinResp A pos o δ θ‖ ≤ q₀ → 1 / 2 ≤ ‖∑ i, R i * pinU A pos o δ θ i‖)

/-- The normalized restriction of a matrix to a set of indices has bounded principal minors. -/
private theorem scalar_minor_restrict {ι : Type*} [DecidableEq ι] {M : Matrix ι ι ℂ}
    {P : ℝ} {ℓ : ι → ℝ} (hℓ : ∀ i, 0 < ℓ i)
    (hM : ∀ I : Finset ι, ‖minor M I‖ ≤ P ^ I.card * ∏ i ∈ I, ℓ i) (S : Finset ι)
    (I : Finset S) :
    ‖minor (Matrix.of fun j i : S => M j i * ((ℓ i : ℂ))⁻¹) I‖ ≤ P ^ I.card := by
  set J : Finset ι := I.map (Function.Embedding.subtype _) with hJ
  let e : I ≃ J := Equiv.ofBijective
    (fun i => ⟨(i : S), Finset.mem_map_of_mem (Function.Embedding.subtype _) i.property⟩)
    ⟨fun i j hij => Subtype.ext (Subtype.ext (congrArg (fun x : J => (x : ι)) hij)),
      fun ⟨x, hx⟩ => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
        exact ⟨⟨y, hy⟩, rfl⟩⟩
  have h1 : (Matrix.of fun j i : S => M j i * ((ℓ i : ℂ))⁻¹).submatrix
      (Subtype.val : I → S) Subtype.val =
      (M.submatrix (Subtype.val : J → ι) Subtype.val).submatrix e e *
        Matrix.diagonal fun i : I => ((ℓ i : ℂ))⁻¹ := by
    ext i j
    rw [Matrix.mul_diagonal]
    rfl
  have h2 : ∏ i ∈ J, ℓ i = ∏ i : I, ℓ i := by
    rw [hJ, Finset.prod_map, ← Finset.prod_coe_sort I]
    rfl
  have h3 := hM J
  rw [h2, hJ, Finset.card_map, ← hJ] at h3
  have h4 : 0 < ∏ i : I, ℓ i := Finset.prod_pos fun i _ => hℓ _
  rw [minor, h1, Matrix.det_mul, Matrix.det_submatrix_equiv_self, Matrix.det_diagonal, norm_mul,
    norm_prod]
  have h5 : ∏ i : I, ‖((ℓ i : ℂ))⁻¹‖ = (∏ i : I, ℓ i)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (hℓ _).le]
  rw [h5, ← div_eq_mul_inv, div_le_iff₀ h4]
  exact h3

/-- The numerical contradiction at the small column. -/
private theorem scalar_numbers {ℓ ρ e H κ P C n : ℝ} (hℓ : 1 ≤ ℓ) (he : 0 < e) (hH : 1 ≤ H)
    (hκ : 1 ≤ κ) (hP : 1 ≤ P) (hC : 1 ≤ C) (hn : 1 ≤ n) (h1 : ℓ / 2 ≤ e * ρ)
    (h2 : ρ / 4 ≤ H * (1 + e * ℓ + κ * ℓ * (4 * P + 4) + C * n ^ 2 * P * ℓ))
    (hc : 8 * (10 + C) * (e * H * n ^ 2 * P * κ) < 1) : False := by
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn
  have hPκ : 1 ≤ P * κ := one_le_mul_of_one_le_of_one_le hP hκ
  have hX : P * κ ≤ n ^ 2 * (P * κ) := le_mul_of_one_le_left (by linarith) hn2
  have hX1 : 1 ≤ n ^ 2 * (P * κ) := hPκ.trans hX
  set X := n ^ 2 * (P * κ) with hXdef
  have hHX : 1 ≤ H * X := one_le_mul_of_one_le_of_one_le hH hX1
  have hc' : 8 * (10 + C) * (e * (H * X)) < 1 := by
    have : e * H * n ^ 2 * P * κ = e * (H * X) := by rw [hXdef]; ring
    rwa [this] at hc
  have heX : e ≤ e * (H * X) := le_mul_of_one_le_right he.le hHX
  have he1 : e ≤ 1 := by nlinarith
  have hκP : κ ≤ P * κ := le_mul_of_one_le_left (by linarith) hP
  have h3 : 1 + e * ℓ + κ * ℓ * (4 * P + 4) + C * n ^ 2 * P * ℓ ≤ ℓ * ((10 + C) * X) := by
    have a1 : e * ℓ ≤ 1 * ℓ := by gcongr
    have a2 : κ * (4 * P + 4) ≤ 8 * X := by nlinarith
    have a3 : n ^ 2 * P ≤ X := by
      rw [hXdef]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      exact le_mul_of_one_le_right (by linarith) hκ
    have a4 : C * (n ^ 2 * P) ≤ C * X := by gcongr
    have a5 : 1 + e + κ * (4 * P + 4) + C * (n ^ 2 * P) ≤ (10 + C) * X := by nlinarith
    have a6 := mul_le_mul_of_nonneg_left a5 (by linarith : 0 ≤ ℓ)
    nlinarith
  have h4 : ρ / 4 ≤ H * (ℓ * ((10 + C) * X)) :=
    h2.trans (mul_le_mul_of_nonneg_left h3 (by linarith))
  have h5 := mul_le_mul_of_nonneg_left h4 he.le
  have h6 : e * (H * (ℓ * ((10 + C) * X))) = ℓ * ((10 + C) * (e * (H * X))) := by ring
  rw [h6] at h5
  have h7 := mul_lt_mul_of_pos_left hc' (by linarith : 0 < ℓ)
  nlinarith

/-- The end of §47.3 [sub:incident-3] at one point: the bounds for the entries, for the response
column and for the minors exclude the data (47.5) [eq:P55]. Here `ℓ_i` is the square root of
`1 + |Y_ii|`. -/
private theorem scalar_core {C : ℝ} (hC : 1 ≤ C)
    (hcol : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (A : Matrix ι ι ℂ) (P : ℝ),
      1 ≤ P → (∀ I : Finset ι, ‖minor A I‖ ≤ P ^ I.card) →
        ∃ i, ∀ j, ‖A j i‖ ≤ C * Fintype.card ι ^ 2 * P)
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {Y : Matrix ι ι ℂ} {U r R : ι → ℂ}
    {z₀ : ℂ} {ℓ : ι → ℝ} {e κ P H : ℝ} (he : 0 < e) (hκ : 1 ≤ κ) (hP : 1 ≤ P) (hH : 1 ≤ H)
    (hℓ0 : ∀ i, 0 < ℓ i) (hℓ : ∀ i, ℓ i ^ 2 = 1 + ‖Y i i‖) (hsymm : ∀ i j, Y i j = Y j i)
    (hY : ∀ i j, ‖Y i j‖ ≤ κ * (ℓ i * ℓ j)) (hU : ∀ i, ‖U i‖ ≤ e * ℓ i)
    (hM : ∀ I : Finset ι, ‖minor (Y - vecMulVec U r) I‖ ≤ P ^ I.card * ∏ i ∈ I, ℓ i)
    (hR : ∑ i, ‖R i‖ ≤ H) (hz : ‖z₀‖ ≤ H) (hYR : ∀ i, ‖(∑ j, Y i j * R j) + z₀ * U i‖ ≤ H)
    (hRU : 1 / 2 ≤ ‖∑ i, R i * U i‖)
    (hc : 8 * (10 + C) * (e * H * Fintype.card ι ^ 2 * P * κ) < 1) : False := by
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hn2 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := one_le_pow₀ hn
  have hℓ1 : ∀ i, 1 ≤ ℓ i := fun i => by
    refine (one_le_sq_iff₀ (hℓ0 i).le).1 ?_
    rw [hℓ]
    linarith [norm_nonneg (Y i i)]
  have hsum : ∀ (T : Finset ι) (f : ι → ℂ) (b : ℝ), 0 ≤ b → (∀ j ∈ T, ‖f j‖ ≤ b) →
      ‖∑ j ∈ T, R j * f j‖ ≤ H * b := fun T f b hb hf => by
    calc ‖∑ j ∈ T, R j * f j‖ ≤ ∑ j ∈ T, ‖R j‖ * b := by
          refine norm_sum_le_of_le _ fun j hj => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hf j hj) (norm_nonneg _)
      _ = (∑ j ∈ T, ‖R j‖) * b := (Finset.sum_mul _ _ _).symm
      _ ≤ H * b := mul_le_mul_of_nonneg_right ((Finset.sum_le_univ_sum_of_nonneg
          fun j => norm_nonneg _).trans hR) hb
  set S : Finset ι := Finset.univ.filter fun i => 4 * P + 4 < ℓ i with hS
  have hSc : ∀ j ∈ Sᶜ, ℓ j ≤ 4 * P + 4 := fun j hj => by
    simpa [hS] using hj
  -- the part of `Rᵀ U` on `S`
  have hsmall : H * (e * (4 * P + 4)) ≤ 1 / 4 := by
    have h1 : e * H * P ≤ e * H * Fintype.card ι ^ 2 * P * κ := by
      have h2 : e * H * P * 1 ≤ e * H * P * (Fintype.card ι ^ 2 * κ) :=
        mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hn2 hκ) (by positivity)
      linarith
    have h3 : 0 < e * H := by positivity
    have h4 : 0 ≤ e * H * P := by positivity
    nlinarith
  have hoff : ‖∑ j ∈ Sᶜ, R j * U j‖ ≤ 1 / 4 := by
    refine (hsum Sᶜ U _ (by positivity) fun j hj => ?_).trans hsmall
    exact (hU j).trans (mul_le_mul_of_nonneg_left (hSc j hj) he.le)
  have hon : 1 / 4 ≤ ‖∑ j ∈ S, R j * U j‖ := by
    have h1 := Finset.sum_add_sum_compl S fun j => R j * U j
    have h2 := norm_add_le (∑ j ∈ S, R j * U j) (∑ j ∈ Sᶜ, R j * U j)
    rw [h1] at h2
    linarith
  have hSne : S.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h0
    rw [h0, Finset.sum_empty, norm_zero] at hon
    linarith
  have : Nonempty S := hSne.to_subtype
  -- the small column
  obtain ⟨⟨i, hi⟩, hcoli⟩ := hcol S (Matrix.of fun j i : S =>
    (Y - vecMulVec U r) j i * ((ℓ i : ℂ))⁻¹) P hP (scalar_minor_restrict hℓ0 hM S)
  have hiS : 4 * P + 4 < ℓ i := by simpa [hS] using hi
  have hMi : ∀ j ∈ S, ‖(Y - vecMulVec U r) j i‖ ≤ C * Fintype.card ι ^ 2 * P * ℓ i := by
    intro j hj
    have h1 := hcoli ⟨j, hj⟩
    simp only [Matrix.of_apply] at h1
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hℓ0 i).le,
      ← div_eq_mul_inv, div_le_iff₀ (hℓ0 i)] at h1
    refine h1.trans ?_
    have h2 : (Fintype.card S : ℝ) ≤ Fintype.card ι := by
      rw [Fintype.card_coe]
      exact_mod_cast Finset.card_le_univ S
    have := hℓ0 i
    gcongr
  -- the lower bound for `r_i`
  have hri : ℓ i / 2 ≤ e * ‖r i‖ := by
    have h1 := hM {i}
    rw [Finset.card_singleton, pow_one, Finset.prod_singleton, minor, Matrix.det_unique] at h1
    change ‖Y i i - U i * r i‖ ≤ P * ℓ i at h1
    have h2 := norm_sub_norm_le (Y i i) (U i * r i)
    rw [norm_mul] at h2
    have h3 : ‖Y i i‖ = ℓ i ^ 2 - 1 := by
      rw [hℓ]
      ring
    have h4 : ℓ i ^ 2 / 2 ≤ ‖U i‖ * ‖r i‖ := by nlinarith
    have h5 : ‖U i‖ * ‖r i‖ ≤ e * ℓ i * ‖r i‖ :=
      mul_le_mul_of_nonneg_right (hU i) (norm_nonneg _)
    have h6 : ℓ i * (ℓ i / 2) ≤ ℓ i * (e * ‖r i‖) := by linarith
    exact le_of_mul_le_mul_left h6 (hℓ0 i)
  -- the upper bound for `r_i`
  have hid : r i * ∑ j ∈ S, R j * U j = ((∑ j, Y i j * R j) + z₀ * U i) - z₀ * U i -
      (∑ j ∈ Sᶜ, R j * Y j i) - ∑ j ∈ S, R j * (Y - vecMulVec U r) j i := by
    have h1 : ∑ j, Y i j * R j = (∑ j ∈ S, R j * Y j i) + ∑ j ∈ Sᶜ, R j * Y j i := by
      rw [Finset.sum_add_sum_compl]
      exact Finset.sum_congr rfl fun j _ => by rw [hsymm i j, mul_comm]
    have h2 : ∑ j ∈ S, R j * (Y - vecMulVec U r) j i =
        (∑ j ∈ S, R j * Y j i) - r i * ∑ j ∈ S, R j * U j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.sub_apply, Matrix.vecMulVec_apply]
      ring
    rw [h1, h2]
    ring
  have hup : ‖r i‖ / 4 ≤ H * (1 + e * ℓ i + κ * ℓ i * (4 * P + 4) +
      C * Fintype.card ι ^ 2 * P * ℓ i) := by
    have h1 : ‖r i‖ * (1 / 4) ≤ ‖r i * ∑ j ∈ S, R j * U j‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hon (norm_nonneg _)
    have h2 : ‖z₀ * U i‖ ≤ H * (e * ℓ i) := by
      rw [norm_mul]
      exact mul_le_mul hz (hU i) (norm_nonneg _) (by linarith)
    have h3 : ‖∑ j ∈ Sᶜ, R j * Y j i‖ ≤ H * (κ * ℓ i * (4 * P + 4)) := by
      have := hℓ0 i
      refine hsum Sᶜ (fun j => Y j i) _ (by positivity) fun j hj => (hY j i).trans ?_
      have h4 := mul_le_mul_of_nonneg_left (hSc j hj) (by positivity : 0 ≤ κ * ℓ i)
      linarith
    have h5 : ‖∑ j ∈ S, R j * (Y - vecMulVec U r) j i‖ ≤
        H * (C * Fintype.card ι ^ 2 * P * ℓ i) := by
      have := hℓ0 i
      exact hsum S (fun j => (Y - vecMulVec U r) j i) _ (by positivity) hMi
    rw [hid] at h1
    have h6 := norm_sub_le (((∑ j, Y i j * R j) + z₀ * U i) - z₀ * U i -
      ∑ j ∈ Sᶜ, R j * Y j i) (∑ j ∈ S, R j * (Y - vecMulVec U r) j i)
    have h7 := norm_sub_le (((∑ j, Y i j * R j) + z₀ * U i) - z₀ * U i)
      (∑ j ∈ Sᶜ, R j * Y j i)
    have h8 := norm_sub_le ((∑ j, Y i j * R j) + z₀ * U i) (z₀ * U i)
    have h9 := hYR i
    linarith
  exact scalar_numbers (hℓ1 i) he hH hκ hP hC hn hri hup hc

/-! ### The scalar estimate -/

/-- The choice of the absolute power: the smallness of `q₀` gives the numerical condition of the
contradiction. -/
private theorem scalar_power {C₁ C₂ n B H η q : ℝ} (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂) (hn : 1 ≤ n)
    (hB : 4 ≤ B) (hH : 1 ≤ H) (hη0 : 0 < η) (hη : η < 1 / 2) (hq0 : 0 < q)
    (hq : q ≤ ((256 * (10 + C₂) ^ 2 * C₁ ^ 26) * n * B * H / η) ^
      (-(256 * (10 + C₂) ^ 2 * C₁ ^ 26))) :
    1 ≤ (C₁ * n * B / η) ^ 4 ∧
    8 * (10 + C₂) * (Real.sqrt ((C₁ * n * B / η) ^ 4 * q) * H * n ^ 2 *
      (C₁ * ((C₁ * n * B / η) ^ 4) ^ 2 * (n + 1)) * Real.sqrt ((C₁ * n * B / η) ^ 4)) < 1 := by
  set C := 256 * (10 + C₂) ^ 2 * C₁ ^ 26 with hC
  set Z := n * B / η with hZ
  have hC30 : 30 ≤ C := by
    have h1 : 1 ≤ C₁ ^ 26 := one_le_pow₀ hC₁
    have h2 : 1 ≤ (10 + C₂) ^ 2 := one_le_pow₀ (by linarith)
    have h3 := one_le_mul_of_one_le_of_one_le h2 h1
    rw [hC, mul_assoc]
    linarith
  have hnZ : n ≤ Z := by
    rw [hZ, le_div_iff₀ hη0]
    nlinarith
  have hZ1 : 1 ≤ Z := hn.trans hnZ
  have hK : C₁ * n * B / η = C₁ * Z := by rw [hZ]; ring
  have hT : C * n * B * H / η = C * (Z * H) := by rw [hZ]; ring
  rw [hK]
  rw [hT] at hq
  have hCZ : 1 ≤ C₁ * Z := one_le_mul_of_one_le_of_one_le hC₁ hZ1
  have hK1 : 1 ≤ (C₁ * Z) ^ 4 := one_le_pow₀ hCZ
  refine ⟨hK1, ?_⟩
  set K := (C₁ * Z) ^ 4 with hKdef
  have hZH : 1 ≤ Z * H := one_le_mul_of_one_le_of_one_le hZ1 hH
  have hCT : C ≤ C * (Z * H) := le_mul_of_one_le_right (by linarith) hZH
  have hq30 : q * (C * (Z * H)) ^ 30 ≤ 1 := by
    have hT0 : 0 < C * (Z * H) := by linarith
    have h1 : q ≤ (C * (Z * H)) ^ (-(30 : ℝ)) :=
      hq.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have h2 : (C * (Z * H)) ^ (-(30 : ℝ)) = ((C * (Z * H)) ^ 30)⁻¹ := by
      rw [Real.rpow_neg hT0.le]
      norm_cast
    rw [h2] at h1
    calc q * (C * (Z * H)) ^ 30 ≤ ((C * (Z * H)) ^ 30)⁻¹ * (C * (Z * H)) ^ 30 := by gcongr
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hCq : C * (Z * H) ^ 30 * q < 1 := by
    have h1 : C * (C * (Z * H) ^ 30 * q) ≤ q * (C * (Z * H)) ^ 30 := by
      have h2 : C ^ 2 ≤ C ^ 30 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h3 : 0 ≤ (Z * H) ^ 30 * q := by positivity
      calc C * (C * (Z * H) ^ 30 * q) = C ^ 2 * ((Z * H) ^ 30 * q) := by ring
        _ ≤ C ^ 30 * ((Z * H) ^ 30 * q) := by gcongr
        _ = _ := by ring
    have h4 : 0 ≤ C * (Z * H) ^ 30 * q := by positivity
    nlinarith
  refine (pow_lt_one_iff_of_nonneg (by positivity) two_ne_zero).1 (lt_of_le_of_lt ?_ hCq)
  have h1 : (8 * (10 + C₂) * (Real.sqrt (K * q) * H * n ^ 2 * (C₁ * K ^ 2 * (n + 1)) *
      Real.sqrt K)) ^ 2 =
      64 * (10 + C₂) ^ 2 * (Real.sqrt (K * q) ^ 2) * H ^ 2 * n ^ 4 *
        (C₁ ^ 2 * K ^ 4 * (n + 1) ^ 2) * (Real.sqrt K ^ 2) := by ring
  rw [h1, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have h2 : (n + 1) ^ 2 ≤ 4 * n ^ 2 := by nlinarith
  have h3 : n ^ 6 ≤ Z ^ 6 := by gcongr
  have h4 : H ^ 2 ≤ H ^ 30 := pow_le_pow_right₀ hH (by norm_num)
  calc 64 * (10 + C₂) ^ 2 * (K * q) * H ^ 2 * n ^ 4 * (C₁ ^ 2 * K ^ 4 * (n + 1) ^ 2) * K
      ≤ 64 * (10 + C₂) ^ 2 * (K * q) * H ^ 2 * n ^ 4 * (C₁ ^ 2 * K ^ 4 * (4 * n ^ 2)) * K := by
        gcongr
    _ = 256 * (10 + C₂) ^ 2 * C₁ ^ 26 * (Z ^ 24 * n ^ 6 * H ^ 2) * q := by
        rw [hKdef]
        ring
    _ ≤ 256 * (10 + C₂) ^ 2 * C₁ ^ 26 * (Z ^ 24 * Z ^ 6 * H ^ 30) * q := by gcongr
    _ = C * (Z * H) ^ 30 * q := by
        rw [hC]
        ring

/-- The transmission is a measurable function of the shifts. -/
private theorem scalar_meas_T {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (A : Matrix V V ℂ) (pos : ι → V) (o : V) (k : V → ℂ) (a δ : ℝ) :
    Measurable fun θ : ι → ℝ => pinT A pos o k a δ θ := by
  refine (Finset.measurable_fun_sum _ fun v _ => Measurable.mul_const ?_ _).const_mul _
  have hc : Continuous fun θ : ι → ℝ => pinned A pos δ θ := by
    refine continuous_const.add (Continuous.matrix_diagonal (continuous_pi fun v => ?_))
    refine continuous_finsetSum _ fun j _ => ?_
    split_ifs <;> fun_prop
  have h1 : Measurable fun θ : ι → ℝ => (pinned A pos δ θ).det := hc.matrix_det.measurable
  have h2 : Measurable fun θ : ι → ℝ => (pinned A pos δ θ).adjugate o v :=
    (hc.matrix_adjugate.matrix_elem o v).measurable
  simp only [pinG, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact h1.inv.mul h2

/-- The matrix `Y` is symmetric. -/
private theorem scalar_symm {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    {A : Matrix V V ℂ} (hA : Aᵀ = A) (pos : ι → V) (δ : ℝ) (θ : ι → ℝ) (i j : ι) :
    pinY A pos δ θ i j = pinY A pos δ θ j i := by
  have h1 : (pinG A pos δ θ)ᵀ = pinG A pos δ θ := by
    rw [pinG, Matrix.transpose_nonsing_inv, pinned, Matrix.transpose_add, hA,
      Matrix.diagonal_transpose]
  rw [pinY, Matrix.of_apply, Matrix.of_apply]
  exact congrArg _ (congrFun (congrFun h1 (pos j)) (pos i))

/-- The square of the transmission is integrable on the cube. -/
private theorem scalar_integrable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    {A : Matrix V V ℂ} {o : V} {k : V → ℂ} {a : ℝ} (h : IsPassive A o k a)
    (pos : ι → V) (δ : ℝ) :
    Integrable (fun θ => ‖pinT A pos o k a δ θ‖ ^ 2) (cubeLaw ι) := by
  classical
  refine Integrable.of_bound (C := 1)
    ((scalar_meas_T A pos o k a δ).norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_one₀ (norm_nonneg _) (pinT_le_one h pos δ θ).1

/-- (47.6) [eq:P56], with an absolute power `C`: on the whole cube, for every passive exterior and
every source, the mass of `|t|²` on the small responses. The vector `R` may depend on the point of
the cube. -/
theorem incident_scalar : ∃ C : ℝ, 1 ≤ C ∧ ∀ (V ι : Type) [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (A : Matrix V V ℂ) (o : V) (k : V → ℂ) (a : ℝ) (pos : ι → V)
    (δ B₁ H₁ η₁ q₀ : ℝ) (z₀ : ℂ) (R : (ι → ℝ) → ι → ℂ), IsPassive A o k a →
    Function.Injective pos → 0 < δ → 4 ≤ B₁ → 1 ≤ H₁ → 0 < η₁ → η₁ < 1 / 2 → 0 < q₀ →
    q₀ ≤ (C * Fintype.card ι * B₁ * H₁ / η₁) ^ (-C) →
    ∫ θ in {θ | ‖pinResp A pos o δ θ‖ ≤ q₀}, ‖pinT A pos o k a δ θ‖ ^ 2 ∂cubeLaw ι ≤
      η₁ * ∫ θ, ‖pinT A pos o k a δ θ‖ ^ 2 ∂cubeLaw ι + Real.exp (-B₁) +
        (cubeLaw ι).real {θ | ¬ PinData A pos o δ H₁ q₀ z₀ (R θ) θ} := by
  obtain ⟨C₁, hC₁, hpin⟩ := pin_bounds
  obtain ⟨C₂, hC₂, hcol⟩ := small_column
  refine ⟨256 * (10 + C₂) ^ 2 * C₁ ^ 26, ?_, ?_⟩
  · have h1 : 1 ≤ C₁ ^ 26 := one_le_pow₀ hC₁
    have h2 : 1 ≤ (10 + C₂) ^ 2 := one_le_pow₀ (by linarith)
    have h3 := one_le_mul_of_one_le_of_one_le h2 h1
    rw [mul_assoc]
    linarith
  intro V ι _ _ _ _ _ A o k a pos δ B₁ H₁ η₁ q₀ z₀ R hA hpos hδ hB hH hη0 hη hq0 hq
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  obtain ⟨hK1, hc⟩ := scalar_power hC₁ hC₂ hn hB hH hη0 hη hq0 hq
  obtain ⟨Bad, hBm, hBmass, hgood⟩ := hpin V ι A o k a pos δ B₁ η₁ q₀ hA hpos hδ hB hη0 hη hq0
  set K := (C₁ * Fintype.card ι * B₁ / η₁) ^ 4 with hK
  set P := C₁ * K ^ 2 * (Fintype.card ι + 1) with hP
  have hP1 : 1 ≤ P := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ hK1)) (by linarith)
  set E := {θ : ι → ℝ | ‖pinResp A pos o δ θ‖ ≤ q₀} with hE
  set F := {θ : ι → ℝ | ¬ PinData A pos o δ H₁ q₀ z₀ (R θ) θ} with hF
  have hsub : E ⊆ Bad ∪ F := by
    intro θ hθ
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    obtain ⟨hθB, hθF⟩ := hcon
    obtain ⟨hR, hz, hYR, hRU⟩ : PinData A pos o δ H₁ q₀ z₀ (R θ) θ := not_not.1 hθF
    obtain ⟨hY, hU, hM⟩ := hgood θ hθB
    have hL : ∀ i, 0 < 1 + ‖pinY A pos δ θ i i‖ := fun i => by positivity
    refine scalar_core hC₂ hcol (Y := pinY A pos δ θ) (U := pinU A pos o δ θ)
      (ℓ := fun i => Real.sqrt (1 + ‖pinY A pos δ θ i i‖))
      (e := Real.sqrt (K * q₀)) (κ := Real.sqrt K) (P := P)
      (Real.sqrt_pos.2 (by positivity)) (Real.one_le_sqrt.2 hK1) hP1 hH
      (fun i => Real.sqrt_pos.2 (hL i)) (fun i => Real.sq_sqrt (hL i).le)
      (scalar_symm hA.symm pos δ θ) (fun i j => ?_) (fun i => ?_) hM hR hz hYR (hRU hθ) hc
    · rw [← Real.sqrt_mul (hL i).le, ← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le (hY i j)
    · rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le (hU hθ i)
  -- integration
  set f : (ι → ℝ) → ℝ := fun θ => ‖pinT A pos o k a δ θ‖ ^ 2 with hf
  have hf0 : ∀ θ, 0 ≤ f θ := fun θ => by positivity
  have hfi : Integrable f (cubeLaw ι) := scalar_integrable hA pos δ
  set F' := toMeasurable (cubeLaw ι) F with hF'
  have hF'm : MeasurableSet F' := measurableSet_toMeasurable _ _
  have hsub' : E ⊆ Bad ∪ (F' \ Bad) := fun θ hθ => by
    rcases hsub hθ with h | h
    · exact Or.inl h
    · by_cases hb : θ ∈ Bad
      · exact Or.inl hb
      · exact Or.inr ⟨subset_toMeasurable _ _ h, hb⟩
  have h1 : ∫ θ in E, f θ ∂cubeLaw ι ≤ ∫ θ in Bad ∪ (F' \ Bad), f θ ∂cubeLaw ι :=
    setIntegral_mono_set hfi.integrableOn (Filter.Eventually.of_forall hf0)
      (Filter.Eventually.of_forall hsub')
  rw [setIntegral_union Set.disjoint_sdiff_right (hF'm.diff hBm) hfi.integrableOn
    hfi.integrableOn] at h1
  have h2 : ∫ θ in F' \ Bad, f θ ∂cubeLaw ι ≤ (cubeLaw ι).real F := by
    have h3 : ‖∫ θ in F' \ Bad, f θ ∂cubeLaw ι‖ ≤ 1 * (cubeLaw ι).real (F' \ Bad) := by
      refine norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun θ _ => ?_
      rw [Real.norm_of_nonneg (hf0 θ)]
      exact pow_le_one₀ (norm_nonneg _) (pinT_le_one hA pos δ θ).1
    have h4 : (cubeLaw ι).real (F' \ Bad) ≤ (cubeLaw ι).real F' :=
      measureReal_mono Set.sdiff_subset
    have h5 : (cubeLaw ι).real F' = (cubeLaw ι).real F := by
      rw [measureReal_def, measureReal_def, hF', measure_toMeasurable]
    have h6 := (le_abs_self _).trans h3
    linarith
  linarith

end AndersonEdge.Incident
