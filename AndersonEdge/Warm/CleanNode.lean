module

public import AndersonEdge.Warm.EdgeDefs
public import Anderson2D.PathWarm.TsCompareSteps

/-!
# The continuation step at a node of the clean stage (§17.3)

At a node of the clean stage of §§17.1–17.3, under the data `EdgeClean` and the node conditions
`comparisonNode_margin`, the continuation step from the current root is a smooth branch on an
explicit step ball, with the inverse cap `4/min(1, c)`, polynomial size and the form comparison
`U_s/2 ≼ 𝓛⁻¹ ≼ 2U_s` (`edgeNode_branch`). On a polynomially small ball the entries of `ν/Y`,
`Q`, `𝓛⁻¹`, `𝒫^♮`, `diag(𝒬^j 1)` and of the fourth-moment ratios have polynomial derivative
bounds (`edgeNode_caps`, `edgeNode_powCaps`, `edgeNode_ratioCaps`).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial Anderson2D.PathWarm
open Anderson2D.Warm
open scoped Real

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-! ### Operator bounds in counting coordinates -/

private theorem cleanNode_l2_add (x y : Site l → ℂ) : Real.sqrt (∑ a, ‖x a + y a‖ ^ 2) ≤
    Real.sqrt (∑ a, ‖x a‖ ^ 2) + Real.sqrt (∑ a, ‖y a‖ ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 x : EuclideanSpace ℂ (Site l)) (WithLp.toLp 2 y)
  simpa [EuclideanSpace.norm_eq] using h

private theorem cleanNode_op_sqrt {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (x : Site l → ℂ) :
    Real.sqrt (∑ a, ‖(M *ᵥ x) a‖ ^ 2) ≤ t * Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  rw [← Real.sqrt_sq ht, ← Real.sqrt_mul (sq_nonneg t)]
  exact Real.sqrt_le_sqrt (h x)

private theorem cleanNode_op_of_sqrt {M : Matrix (Site l) (Site l) ℂ} {t : ℝ}
    (h : ∀ x : Site l → ℂ,
      Real.sqrt (∑ a, ‖(M *ᵥ x) a‖ ^ 2) ≤ t * Real.sqrt (∑ a, ‖x a‖ ^ 2)) :
    OpNormLe M t := by
  intro x
  have h0 : 0 ≤ ∑ a, ‖(M *ᵥ x) a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have h1 : 0 ≤ ∑ a, ‖x a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h x) 2
  rwa [mul_pow, Real.sq_sqrt h0, Real.sq_sqrt h1] at h2

/-- Perturbation of `(I − A)⁻¹` in operator norm. -/
private theorem cleanNode_inv_perturb {A B : Matrix (Site l) (Site l) ℂ} {a t : ℝ} (ha : 0 ≤ a)
    (ht : 0 ≤ t) (hat : a * t < 1) (hA : IsUnit (1 - A).det) (hAi : OpNormLe (1 - A)⁻¹ a)
    (hBA : OpNormLe (B - A) t) :
    IsUnit (1 - B).det ∧ OpNormLe (1 - B)⁻¹ (a / (1 - a * t)) := by
  have h1 : 0 < 1 - a * t := by linarith
  have key : ∀ x : Site l → ℂ, (1 - a * t) * Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤
      a * Real.sqrt (∑ i, ‖((1 - B) *ᵥ x) i‖ ^ 2) := by
    intro x
    set u : Site l → ℂ := (1 - B) *ᵥ x with hu
    set w : Site l → ℂ := (B - A) *ᵥ x with hw
    have e1 : (1 - A) *ᵥ x = fun i => u i + w i := by
      rw [hu, hw, ← Pi.add_def, ← add_mulVec]; congr 1; abel
    have e2 : x = (1 - A)⁻¹ *ᵥ ((1 - A) *ᵥ x) := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hA, one_mulVec]
    have s1 := cleanNode_op_sqrt ha hAi ((1 - A) *ᵥ x)
    rw [← e2, e1] at s1
    have s2 := cleanNode_l2_add u w
    have s3 : Real.sqrt (∑ i, ‖w i‖ ^ 2) ≤ t * Real.sqrt (∑ i, ‖x i‖ ^ 2) :=
      cleanNode_op_sqrt ht hBA x
    have s4 := mul_le_mul_of_nonneg_left (s2.trans (add_le_add le_rfl s3)) ha
    nlinarith
  have hunit : IsUnit (1 - B).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have k := key x
    rw [hx] at k
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, Real.sqrt_zero, mul_zero] at k
    have h2 : Real.sqrt (∑ i, ‖x i‖ ^ 2) = 0 :=
      le_antisymm (by nlinarith [Real.sqrt_nonneg (∑ i, ‖x i‖ ^ 2)]) (Real.sqrt_nonneg _)
    have h3 : ∑ i, ‖x i‖ ^ 2 = 0 :=
      le_antisymm (Real.sqrt_eq_zero'.mp h2) (Finset.sum_nonneg fun a _ => sq_nonneg _)
    refine hx0 (funext fun a => ?_)
    have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg ‖x b‖).mp h3 a
      (Finset.mem_univ a)
    simpa using this
  refine ⟨hunit, cleanNode_op_of_sqrt fun y => ?_⟩
  have k := key ((1 - B)⁻¹ *ᵥ y)
  rw [mulVec_mulVec, mul_nonsing_inv _ hunit, one_mulVec] at k
  rw [div_mul_eq_mul_div, le_div_iff₀ h1]
  linarith

/-! ### The projections `Π`, `Π₀` and the quadratic form order -/

private theorem cleanNode_card_ne : (Fintype.card (Site l) : ℝ) ≠ 0 := by
  simp [Fintype.card_prod, ZMod.card, NeZero.ne l]

private theorem cleanNode_PP : (constProj : Matrix (Site l) (Site l) ℝ) * constProj =
    constProj := by
  ext a b
  have := cleanNode_card_ne (l := l)
  simp only [constProj, Matrix.mul_apply, of_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp

private theorem cleanNode_PT : (constProj : Matrix (Site l) (Site l) ℝ)ᵀ = constProj := by
  ext a b; rfl

private theorem cleanNode_offT : (offConst : Matrix (Site l) (Site l) ℝ)ᵀ = offConst := by
  rw [offConst, transpose_sub, transpose_one, cleanNode_PT]

private theorem cleanNode_PX {X : Matrix (Site l) (Site l) ℝ} (hX : Xᵀ = X)
    (hXP : X * constProj = 0) : constProj * X = 0 := by
  have h := congrArg transpose hXP
  rwa [transpose_mul, hX, cleanNode_PT, transpose_zero] at h

/-- `K = X⁻¹` on the range of `Π₀` for symmetric `X` with `XΠ = 0` and `X + Π` invertible. -/
private theorem cleanNode_K {X : Matrix (Site l) (Site l) ℝ} (hX : Xᵀ = X)
    (hXP : X * constProj = 0) (hdet : IsUnit (X + constProj).det) :
    (X + constProj)⁻¹ = offConstInv X + constProj ∧ offConstInv X * constProj = 0 ∧
      constProj * offConstInv X = 0 ∧ X * offConstInv X = offConst ∧
      offConstInv X * X = offConst ∧ (offConstInv X)ᵀ = offConstInv X := by
  have hPX := cleanNode_PX hX hXP
  have h1 : (X + constProj) * constProj = constProj := by
    rw [Matrix.add_mul, hXP, zero_add, cleanNode_PP]
  have h2 : (X + constProj)⁻¹ * constProj = constProj := by
    have h := congrArg ((X + constProj)⁻¹ * ·) h1
    simp only [← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul] at h
    exact h.symm
  have hT : ((X + constProj)⁻¹)ᵀ = (X + constProj)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_add, hX, cleanNode_PT]
  have h3 : constProj * (X + constProj)⁻¹ = constProj := by
    have h := congrArg transpose h2
    rwa [transpose_mul, cleanNode_PT, hT] at h
  have hKP : offConstInv X * constProj = 0 := by
    rw [offConstInv, Matrix.sub_mul, h2, cleanNode_PP, sub_self]
  have hPK : constProj * offConstInv X = 0 := by
    rw [offConstInv, Matrix.mul_sub, h3, cleanNode_PP, sub_self]
  have hKT : (offConstInv X)ᵀ = offConstInv X := by
    rw [offConstInv, transpose_sub, hT, cleanNode_PT]
  have hXK : X * offConstInv X = offConst := by
    have h := mul_nonsing_inv _ hdet
    rw [Matrix.add_mul, h3] at h
    rw [offConstInv, Matrix.mul_sub, hXP, sub_zero, offConst, ← h]
    abel
  refine ⟨by rw [offConstInv, sub_add_cancel], hKP, hPK, hXK, ?_, hKT⟩
  have h := congrArg transpose hXK
  rwa [transpose_mul, hKT, hX, cleanNode_offT] at h

private theorem cleanNode_offInv_eq {X Y : Matrix (Site l) (Site l) ℝ}
    (h : (X + constProj) * (Y + constProj) = 1) :
    offConstInv X = Y ∧ IsUnit (X + constProj).det := by
  refine ⟨?_, isUnit_det_of_right_inverse h⟩
  rw [offConstInv, inv_eq_right_inv h, add_sub_cancel_right]

private theorem cleanNode_offInv_smul {X : Matrix (Site l) (Site l) ℝ} (hX : Xᵀ = X)
    (hXP : X * constProj = 0) (hdet : IsUnit (X + constProj).det) {t : ℝ} (ht : t ≠ 0) :
    offConstInv (t • X) = t⁻¹ • offConstInv X ∧ IsUnit (t • X + constProj).det := by
  obtain ⟨-, hKP, hPK, hXK, -, -⟩ := cleanNode_K hX hXP hdet
  refine cleanNode_offInv_eq ?_
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.smul_mul, Matrix.mul_smul, hXK, hXP, hPK, cleanNode_PP,
    mul_inv_cancel₀ ht, one_smul, smul_zero, smul_zero, add_zero, zero_add, offConst,
    sub_add_cancel]

private theorem cleanNode_offInv_offInv {X : Matrix (Site l) (Site l) ℝ} (hX : Xᵀ = X)
    (hXP : X * constProj = 0) (hdet : IsUnit (X + constProj).det) :
    offConstInv (offConstInv X) = X ∧ IsUnit (offConstInv X + constProj).det := by
  obtain ⟨-, hKP, hPK, -, hKX, -⟩ := cleanNode_K hX hXP hdet
  have hPX := cleanNode_PX hX hXP
  refine cleanNode_offInv_eq ?_
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hKX, hKP, hPX, cleanNode_PP, offConst,
    add_zero, zero_add, sub_add_cancel]

private theorem cleanNode_dot_symm {M : Matrix (Site l) (Site l) ℝ} (hM : Mᵀ = M)
    (u v : Site l → ℝ) : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]

private theorem cleanNode_dot_conj (S M : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ) :
    f ⬝ᵥ ((Sᵀ * M * S) *ᵥ f) = (S *ᵥ f) ⬝ᵥ (M *ᵥ (S *ᵥ f)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private theorem cleanNode_nonneg {A : Matrix (Site l) (Site l) ℝ} (hA0 : LoewnerLe 0 A)
    (f : Site l → ℝ) : 0 ≤ f ⬝ᵥ (A *ᵥ f) := by
  have := hA0 f
  rwa [Matrix.zero_mulVec, dotProduct_zero] at this

private theorem cleanNode_cs {A : Matrix (Site l) (Site l) ℝ} (hA : Aᵀ = A) (hA0 : LoewnerLe 0 A)
    (u v : Site l → ℝ) : (u ⬝ᵥ (A *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ (A *ᵥ u)) * (v ⬝ᵥ (A *ᵥ v)) := by
  have h0 := cleanNode_nonneg hA0
  have hq : ∀ t : ℝ, 0 ≤ v ⬝ᵥ (A *ᵥ v) * (t * t) + 2 * (u ⬝ᵥ (A *ᵥ v)) * t +
      u ⬝ᵥ (A *ᵥ u) := fun t => by
    have h := h0 (u + t • v)
    rw [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, cleanNode_dot_symm hA v u] at h
    simp only [smul_eq_mul] at h
    nlinarith
  have := discrim_le_zero hq
  rw [discrim] at this
  nlinarith

private theorem cleanNode_null {A : Matrix (Site l) (Site l) ℝ} (hA : Aᵀ = A)
    (hA0 : LoewnerLe 0 A) (v : Site l → ℝ) (hv : v ⬝ᵥ (A *ᵥ v) = 0) : A *ᵥ v = 0 := by
  have h := cleanNode_cs hA hA0 (A *ᵥ v) v
  rw [hv, mul_zero] at h
  have h0 : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = 0 := by
    have h2 := sq_nonneg ((A *ᵥ v) ⬝ᵥ (A *ᵥ v))
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h h2)
  exact dotProduct_self_eq_zero.mp h0

private theorem cleanNode_det_of_le {A B : Matrix (Site l) (Site l) ℝ} (hA : Aᵀ = A)
    (hB : Bᵀ = B) (hA0 : LoewnerLe 0 A) (hBP : B * constProj = 0)
    (hdet : IsUnit (A + constProj).det) (hAB : LoewnerLe A B) : IsUnit (B + constProj).det := by
  refine isUnit_iff_ne_zero.mpr fun h0 => ?_
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr h0
  have hPB : constProj * B = 0 := cleanNode_PX hB hBP
  have hPv : constProj *ᵥ v = 0 := by
    have h := congrArg (constProj *ᵥ ·) hv
    simp only [mulVec_mulVec, Matrix.mul_add, hPB, cleanNode_PP, zero_add, mulVec_zero] at h
    exact h
  have hBv : B *ᵥ v = 0 := by
    rw [add_mulVec, hPv, add_zero] at hv
    exact hv
  have hAv : v ⬝ᵥ (A *ᵥ v) = 0 := by
    refine le_antisymm ?_ (cleanNode_nonneg hA0 v)
    have := hAB v
    rwa [hBv, dotProduct_zero] at this
  have hav : (A + constProj) *ᵥ v = 0 := by
    rw [add_mulVec, cleanNode_null hA hA0 v hAv, hPv, add_zero]
  exact hv0 (eq_zero_of_mulVec_eq_zero hdet.ne_zero hav)

private theorem cleanNode_off_nonneg :
    LoewnerLe 0 (offConst : Matrix (Site l) (Site l) ℝ) := by
  intro f
  rw [Matrix.zero_mulVec, dotProduct_zero]
  exact tsEvent_off_nonneg f

private theorem cleanNode_le_trans {A B C : Matrix (Site l) (Site l) ℝ} (h1 : LoewnerLe A B)
    (h2 : LoewnerLe B C) : LoewnerLe A C := fun f => (h1 f).trans (h2 f)

private theorem cleanNode_form_smul (t : ℝ) (A : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ) :
    f ⬝ᵥ ((t • A) *ᵥ f) = t * (f ⬝ᵥ (A *ᵥ f)) := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

private theorem cleanNode_form_add (A B : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ) :
    f ⬝ᵥ ((A + B) *ᵥ f) = f ⬝ᵥ (A *ᵥ f) + f ⬝ᵥ (B *ᵥ f) := by
  rw [add_mulVec, dotProduct_add]

private theorem cleanNode_smul_mono {A : Matrix (Site l) (Site l) ℝ} (hA : LoewnerLe 0 A)
    {s t : ℝ} (hst : s ≤ t) : LoewnerLe (s • A) (t • A) := by
  intro f
  rw [cleanNode_form_smul, cleanNode_form_smul]
  exact mul_le_mul_of_nonneg_right hst (cleanNode_nonneg hA f)

/-- From `(7/8)U⁻¹ ≼ X ≼ (9/8)U⁻¹` on the range of `Π₀`, `U/2 ≼ X⁻¹ ≼ 2U`. -/
private theorem cleanNode_nlap {U X : Matrix (Site l) (Site l) ℝ} (hUT : Uᵀ = U)
    (hU0 : LoewnerLe 0 U) (hUP : U * constProj = 0) (hUdet : IsUnit (U + constProj).det)
    (hXT : Xᵀ = X) (hXP : X * constProj = 0)
    (hlo : LoewnerLe ((7 / 8 : ℝ) • offConstInv U) X)
    (hhi : LoewnerLe X ((9 / 8 : ℝ) • offConstInv U)) :
    IsUnit (X + constProj).det ∧ LoewnerLe 0 (offConstInv X) ∧
      LoewnerLe ((1 / 2 : ℝ) • U) (offConstInv X) ∧
      LoewnerLe (offConstInv X) ((2 : ℝ) • U) := by
  set K := offConstInv U with hK
  obtain ⟨-, hKP, -, -, hKU, hKT⟩ := cleanNode_K hUT hUP hUdet
  obtain ⟨hKK, hKdet⟩ := cleanNode_offInv_offInv hUT hUP hUdet
  have hK0 : LoewnerLe 0 K := by
    have e : K * U * K = K := by
      rw [hKU, offConst, Matrix.sub_mul, Matrix.one_mul, cleanNode_PX hKT hKP, sub_zero]
    intro f
    rw [Matrix.zero_mulVec, dotProduct_zero]
    have h := cleanNode_dot_conj K U f
    rw [hKT, e] at h
    rw [h]
    exact cleanNode_nonneg hU0 _
  have h78 : (7 / 8 : ℝ) ≠ 0 := by norm_num
  have h98 : (9 / 8 : ℝ) ≠ 0 := by norm_num
  have hAT : ((7 / 8 : ℝ) • K)ᵀ = (7 / 8 : ℝ) • K := by rw [transpose_smul, hKT]
  have hBT : ((9 / 8 : ℝ) • K)ᵀ = (9 / 8 : ℝ) • K := by rw [transpose_smul, hKT]
  have hAP : ((7 / 8 : ℝ) • K) * constProj = 0 := by rw [Matrix.smul_mul, hKP, smul_zero]
  have hBP : ((9 / 8 : ℝ) • K) * constProj = 0 := by rw [Matrix.smul_mul, hKP, smul_zero]
  have hA0 : LoewnerLe 0 ((7 / 8 : ℝ) • K) := by
    intro f
    rw [Matrix.zero_mulVec, dotProduct_zero, cleanNode_form_smul]
    exact mul_nonneg (by norm_num) (cleanNode_nonneg hK0 f)
  have hAdet := (cleanNode_offInv_smul hKT hKP hKdet h78).2
  have hXdet := cleanNode_det_of_le hAT hXT hA0 hXP hAdet hlo
  have hX0 : LoewnerLe 0 X := cleanNode_le_trans hA0 hlo
  have hup : LoewnerLe (offConstInv X) ((8 / 7 : ℝ) • U) := by
    have h := loewner_offConstInv_anti hAT hXT hA0 hAP hXP hAdet hlo
    rwa [(cleanNode_offInv_smul hKT hKP hKdet h78).1, hKK,
      show (7 / 8 : ℝ)⁻¹ = 8 / 7 by norm_num] at h
  have hdown : LoewnerLe ((8 / 9 : ℝ) • U) (offConstInv X) := by
    have h := loewner_offConstInv_anti hXT hBT hX0 hXP hBP hXdet hhi
    rwa [(cleanNode_offInv_smul hKT hKP hKdet h98).1, hKK,
      show (9 / 8 : ℝ)⁻¹ = 8 / 9 by norm_num] at h
  have hlow : LoewnerLe ((1 / 2 : ℝ) • U) (offConstInv X) :=
    cleanNode_le_trans (cleanNode_smul_mono hU0 (by norm_num)) hdown
  refine ⟨hXdet, ?_, hlow, cleanNode_le_trans hup (cleanNode_smul_mono hU0 (by norm_num))⟩
  refine cleanNode_le_trans ?_ hlow
  intro f
  rw [Matrix.zero_mulVec, dotProduct_zero, cleanNode_form_smul]
  exact mul_nonneg (by norm_num) (cleanNode_nonneg hU0 f)

/-- The entries of a symmetric `M` with `0 ≼ M ≼ t` are at most `t`. -/
private theorem cleanNode_entry {M : Matrix (Site l) (Site l) ℝ} (hM : Mᵀ = M)
    (h0 : LoewnerLe 0 M) {t : ℝ} (h1 : LoewnerLe M (t • 1)) (a b : Site l) : |M a b| ≤ t := by
  have hf : ∀ i j : Site l, Pi.single i (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single j 1) = M i j := fun i j => by
    simp [mulVec, dotProduct, Pi.single_apply]
  have hsym : M b a = M a b := by
    have := congrFun (congrFun hM a) b
    rwa [transpose_apply] at this
  have q0 := cleanNode_nonneg h0
  have q1 : ∀ f : Site l → ℝ, f ⬝ᵥ (M *ᵥ f) ≤ t * (f ⬝ᵥ f) := fun f => by
    have := h1 f
    rwa [cleanNode_form_smul, Matrix.one_mulVec] at this
  have hs : ∀ i j : Site l, Pi.single i (1 : ℝ) ⬝ᵥ Pi.single j 1 = if i = j then 1 else 0 :=
    fun i j => by
      by_cases h : i = j
      · subst h; simp
      · simp [h]
  have haa := q0 (Pi.single a 1)
  have hbb := q0 (Pi.single b 1)
  have haa1 := q1 (Pi.single a 1)
  rw [hf] at haa hbb
  simp only [hf, hs, ite_true] at haa1
  by_cases hab : a = b
  · subst hab
    rw [abs_le]; constructor <;> linarith
  have e1 := q1 (Pi.single a 1 + Pi.single b 1)
  have e2 := q0 (Pi.single a 1 - Pi.single b 1)
  have e3 := q1 (Pi.single a 1 - Pi.single b 1)
  have e4 := q0 (Pi.single a 1 + Pi.single b 1)
  simp only [mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct,
    sub_dotProduct, hf, hs, ite_true, hab, Ne.symm hab, ite_false, hsym] at e1 e2 e3 e4
  have hbb1 := q1 (Pi.single b 1)
  simp only [hf, hs, ite_true] at hbb1
  rw [abs_le]; constructor <;> nlinarith

/-! ### Translation invariant matrices and their characters -/

private theorem cleanNode_phase_add (k x y : Site l) :
    phase l k (x + y) = phase l k x * phase l k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

private theorem cleanNode_phase_zero (x : Site l) : phase l 0 x = 1 := by
  simp [phase]

/-- The matrix `k(y − x)` is diagonal on the characters. -/
private theorem cleanNode_circ (k : Site l → ℂ) (ξ : Site l) :
    (of fun x y => k (y - x)) *ᵥ phase l ξ = (∑ z, k z * phase l ξ z) • phase l ξ := by
  funext x
  simp only [mulVec, dotProduct, of_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun y => ?_
  simp only [Equiv.subRight_apply]
  rw [mul_assoc, ← cleanNode_phase_add, sub_add_cancel]

/-- A matrix with nonzero eigenvalues on every character is invertible. -/
private theorem cleanNode_eigen_inv {M : Matrix (Site l) (Site l) ℂ} {lam : Site l → ℂ}
    (hM : ∀ ξ, M *ᵥ phase l ξ = lam ξ • phase l ξ) (h0 : ∀ ξ, lam ξ ≠ 0) :
    IsUnit M.det ∧ ∀ ξ, M⁻¹ *ᵥ phase l ξ = (lam ξ)⁻¹ • phase l ξ := by
  have hl : (l : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  set N : Matrix (Site l) (Site l) ℂ :=
    of fun a b => ((l : ℂ) ^ 2)⁻¹ * ∑ ξ, (lam ξ)⁻¹ * phase l ξ (-b) * phase l ξ a with hN
  have hMN : M * N = 1 := by
    ext a b
    have hcol : (fun c => N c b) =
        ∑ ξ, (((l : ℂ) ^ 2)⁻¹ * ((lam ξ)⁻¹ * phase l ξ (-b))) • phase l ξ := by
      funext c
      simp only [hN, of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ξ _ => by ring
    have h1 : (M * N) a b = (M *ᵥ fun c => N c b) a := rfl
    rw [h1, hcol, mulVec_sum, Finset.sum_apply]
    have h2 : ∀ ξ, (M *ᵥ ((((l : ℂ) ^ 2)⁻¹ * ((lam ξ)⁻¹ * phase l ξ (-b))) • phase l ξ)) a =
        ((l : ℂ) ^ 2)⁻¹ * phase l (a - b) ξ := by
      intro ξ
      have e : phase l (a - b) ξ = phase l ξ (-b) * phase l ξ a := by
        have ec : phase l (a - b) ξ = phase l ξ (a - b) := by simp only [phase, mul_comm]
        rw [ec, sub_eq_neg_add, cleanNode_phase_add]
      rw [mulVec_smul, hM ξ, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, e]
      field_simp [h0 ξ]
    simp only [h2]
    rw [← Finset.mul_sum, phase_sum]
    by_cases hab : a = b
    · subst hab
      rw [sub_self, ite_eq_left rfl, inv_mul_cancel₀ hl, one_apply_eq]
    · rw [ite_eq_right (sub_ne_zero.mpr hab), mul_zero, one_apply_ne hab]
  have hdet : IsUnit M.det := isUnit_det_of_right_inverse hMN
  refine ⟨hdet, fun ξ => ?_⟩
  have h1 : M *ᵥ ((lam ξ)⁻¹ • phase l ξ) = phase l ξ := by
    rw [mulVec_smul, hM ξ, smul_smul, inv_mul_cancel₀ (h0 ξ), one_smul]
  have h2 := congrArg (M⁻¹ *ᵥ ·) h1
  simp only [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec] at h2
  exact h2.symm

/-! ### The free kernel at time zero -/

/-- `Σ_x γ|F_{0x}|² = 1` at the free root. -/
private theorem cleanNode_ward_zero {E γ : ℝ} (hγ : 0 < γ) {m : ℂ} (hm : FreeRoot l E γ m) :
    ∑ x : Site l, γ * ‖freeKernel l (freeZ γ E m) 0 x‖ ^ 2 = 1 := by
  have hmi : 0 < m.im := edgeDefs_root_im hγ hm
  set z := freeZ γ E m with hz
  have hzim : z.im = γ * m.im := by simp [hz, freeZ, Complex.add_im, Complex.mul_im]
  have hsw : ∑ x : Site l, ‖freeKernel l z 0 x‖ ^ 2 = ∑ x : Site l, ‖freeKernel l z x 0‖ ^ 2 := by
    refine Fintype.sum_equiv (Equiv.neg (Site l)) _ _ fun x => ?_
    have e : freeKernel l z 0 x = freeKernel l z (-x) 0 := by
      simp only [freeKernel, of_apply, zero_sub, sub_zero]
    rw [e, Equiv.neg_apply]
  have h00 : freeKernel l z 0 0 = m := by
    rw [freeKernel_diag]
    exact hm.2.symm
  have hw := freeKernel_ward (L := l) z 0
  rw [h00, hzim, ← hsw] at hw
  have : γ * ∑ x : Site l, ‖freeKernel l z 0 x‖ ^ 2 = 1 := by
    have h2 : m.im * (γ * ∑ x : Site l, ‖freeKernel l z 0 x‖ ^ 2) = m.im * 1 := by
      rw [mul_one]
      linarith
    exact mul_left_cancel₀ hmi.ne' h2
  rw [← Finset.mul_sum]
  exact this

/-! ### The edge data at a state and at time zero -/

private theorem cleanNode_Qedge {E u γ Y : ℝ} (hY : Y ≠ 0) (p : (Site l → ℝ) × ℝ)
    (ν : Site l → ℂ) :
    analyticQ (clData E u γ Y p ν).G (clData E u γ Y p ν).β =
      analyticQ (fieldPencil (respHam p.1) E (remVar γ p.2) ν)⁻¹ (remVar γ p.2) := by
  ext a b
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY
  simp only [analyticQ, clData, of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp

private theorem cleanNode_Qlib {E γ Y : ℝ} (hY : Y ≠ 0) (p : (Site l → ℝ) × ℝ)
    (ν : Site l → ℂ) :
    analyticQ (Anderson2D.Evol.clData E γ Y p ν).G (Anderson2D.Evol.clData E γ Y p ν).β =
      analyticQ (fieldPencil (respHam p.1) E (remVar γ p.2) ν)⁻¹ (remVar γ p.2) := by
  ext a b
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY
  simp only [analyticQ, Anderson2D.Evol.clData, of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp

private theorem cleanNode_y (E u γ Y : ℝ) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) (x : Site l) :
    (clData E u γ Y p ν).y x = (ν x).im / Y := by
  simp only [RespData.y, clData, Complex.div_ofReal_im]

private theorem cleanNode_ylib (E γ Y : ℝ) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) (x : Site l) :
    (Anderson2D.Evol.clData E γ Y p ν).y x = (ν x).im / Y := by
  simp only [RespData.y, Anderson2D.Evol.clData, Complex.div_ofReal_im]

/-! The common values of `β` and `G` in the two data: they differ in the mass scale only. -/

private theorem cleanNode_beta (E u γ Y : ℝ) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    (clData E u γ Y p ν).β = Y ^ 2 * remVar γ p.2 := by
  simp only [clData]

private theorem cleanNode_betaLib (E γ Y : ℝ) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    (Anderson2D.Evol.clData E γ Y p ν).β = Y ^ 2 * remVar γ p.2 := by
  simp only [Anderson2D.Evol.clData]

private theorem cleanNode_G (E u γ Y : ℝ) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    (clData E u γ Y p ν).G =
      ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam p.1) E (remVar γ p.2) ν)⁻¹ := by
  simp only [clData]

private theorem cleanNode_GLib (E γ Y : ℝ) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    (Anderson2D.Evol.clData E γ Y p ν).G =
      ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam p.1) E (remVar γ p.2) ν)⁻¹ := by
  simp only [Anderson2D.Evol.clData]

/-- `C = β√y G√y` of the edge data is that of the unscaled data. -/
private theorem cleanNode_C {E u γ Y : ℝ} (hY : 0 < Y) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ)
    (hν : ∀ x, 0 ≤ (ν x).im) (a b : Site l) :
    (clData E u γ Y p ν).C a b = (branchData (1 / γ) E γ (fun _ => ν) p).C a b := by
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
  have hsq : (Real.sqrt Y : ℂ) ^ 2 = (Y : ℂ) := by
    exact_mod_cast Real.sq_sqrt hY.le
  have hsY : (Real.sqrt Y : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hY).ne'
  have hya : ∀ x, ((Real.sqrt ((clData E u γ Y p ν).y x) : ℝ) : ℂ) =
      (Real.sqrt (ν x).im : ℂ) / (Real.sqrt Y : ℂ) := by
    intro x
    rw [cleanNode_y, Real.sqrt_div (hν x), Complex.ofReal_div]
  have hβ : (clData E u γ Y p ν).β = Y ^ 2 * remVar γ p.2 := by simp only [clData]
  have hG : (clData E u γ Y p ν).G a b =
      ((Y⁻¹ : ℝ) : ℂ) * (fieldPencil (respHam p.1) E (remVar γ p.2) ν)⁻¹ a b := by
    simp only [clData, Matrix.smul_apply, smul_eq_mul]
  have h1 : (clData E u γ Y p ν).C a b = ((clData E u γ Y p ν).β : ℂ) *
      (Real.sqrt ((clData E u γ Y p ν).y a) : ℂ) * (clData E u γ Y p ν).G a b *
      (Real.sqrt ((clData E u γ Y p ν).y b) : ℂ) := by
    simp only [RespData.C, of_apply]
  have h2 : (branchData (1 / γ) E γ (fun _ => ν) p).C a b = (remVar γ p.2 : ℂ) *
      (Real.sqrt (ν a).im : ℂ) * (fieldPencil (respHam p.1) E (remVar γ p.2) ν)⁻¹ a b *
      (Real.sqrt (ν b).im : ℂ) := by
    simp only [RespData.C, RespData.y, branchData, of_apply]
  rw [h1, h2, hya a, hya b, hβ, hG]
  push_cast
  field_simp
  rw [hsq]
  ring

private theorem cleanNode_Clib {E γ Y : ℝ} (u : ℝ) (p : (Site l → ℝ) × ℝ)
    (ν : Site l → ℂ) (a b : Site l) :
    (Anderson2D.Evol.clData E γ Y p ν).C a b = (clData E u γ Y p ν).C a b := by
  simp only [RespData.C, of_apply, cleanNode_beta, cleanNode_betaLib, cleanNode_G,
    cleanNode_GLib, cleanNode_y, cleanNode_ylib]

/-- `𝓛` of the edge data is `(γu)⁻¹` times that of the data of mass `(γY)⁻¹`. -/
private theorem cleanNode_lap_scale {E u γ Y : ℝ} (hu : 0 < u) (hγ : 0 < γ) (hY : 0 < Y)
    (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    (clData E u γ Y p ν).Lap = (1 / (γ * u)) • (Anderson2D.Evol.clData E γ Y p ν).Lap := by
  have hu' := hu.ne'
  have hγ' := hγ.ne'
  have hY' := hY.ne'
  have hm : (clData E u γ Y p ν).m = u / Y := by simp only [clData]
  have hm' : (Anderson2D.Evol.clData E γ Y p ν).m = 1 / (γ * Y) := by
    simp only [Anderson2D.Evol.clData]
  have hβ : (Anderson2D.Evol.clData E γ Y p ν).β = (clData E u γ Y p ν).β := by
    rw [cleanNode_beta, cleanNode_betaLib]
  have hy : ∀ x, (Anderson2D.Evol.clData E γ Y p ν).y x = (clData E u γ Y p ν).y x := by
    intro x
    rw [cleanNode_y, cleanNode_ylib]
  have hmass : ∀ a, (clData E u γ Y p ν).mass a =
      (1 / (γ * u)) * (Anderson2D.Evol.clData E γ Y p ν).mass a := by
    intro a
    simp only [RespData.mass, RespData.h, hm, hm', hβ, hy]
    field_simp
  have hT : ∀ a b, (clData E u γ Y p ν).T0 a b =
      (1 / (γ * u)) * (Anderson2D.Evol.clData E γ Y p ν).T0 a b := by
    intro a b
    simp only [RespData.T0, hm, hm', cleanNode_Clib u]
    field_simp
  ext a b
  simp only [RespData.Lap, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply,
    of_apply, hmass, hT]
  split_ifs <;> ring

/-- At a positive root `𝓛` is symmetric and kills the constants. -/
private theorem cleanNode_lapFacts {E u γ Y : ℝ} (hu : 0 < u) (hγ : 0 < γ) (hY : 0 < Y)
    {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (hr : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν) :
    (clData E u γ Y p ν).Lapᵀ = (clData E u γ Y p ν).Lap ∧
      (clData E u γ Y p ν).Lap * constProj = 0 := by
  set br := branchData (1 / γ) E γ (fun _ => ν) p with hbr
  have hbm : br.m = 1 / γ := by simp only [hbr, branchData]
  have hbβ : br.β = remVar γ p.2 := by simp only [hbr, branchData]
  have hbν : br.ν = ν := by simp only [hbr, branchData]
  have hbG : br.G = (fieldPencil (respHam p.1) E br.β br.ν)⁻¹ := by
    simp only [hbr, branchData]
  have hm0 : 0 < br.m := by rw [hbm]; positivity
  have hβ0 : 0 < br.β := by rw [hbβ]; exact mul_pos hγ (Real.exp_pos _)
  have hr' : IsPositiveRoot (respHam p.1) E br.β br.ν := by rw [hbβ, hbν]; exact hr
  obtain ⟨-, hCs, hrow⟩ := typicalImproveSteps_wardC (gen_herm p.1) (gen_real p.1) br hm0 hβ0
    hr' hbG
  have hC : ∀ a b, (clData E u γ Y p ν).C a b = br.C a b := fun a b =>
    cleanNode_C hY p ν (fun x => (hr.2.2 x).le) a b
  have hmd : (clData E u γ Y p ν).m = u / Y := by simp only [clData]
  have hTs : ∀ a b, (clData E u γ Y p ν).T0 a b = (clData E u γ Y p ν).T0 b a := by
    intro a b
    simp only [RespData.T0, hC]
    rw [hCs a b]
  have hrow' : ∀ a, ∑ b, (clData E u γ Y p ν).T0 a b = (clData E u γ Y p ν).mass a := by
    intro a
    have h1 : ∑ b, (clData E u γ Y p ν).T0 a b = (∑ b, ‖br.C a b‖ ^ 2) / (u / Y) := by
      simp only [RespData.T0, hC, hmd, Finset.sum_div]
    have hmass : br.mass a = remVar γ p.2 * γ * (ν a).im ^ 2 := by
      simp only [RespData.mass, RespData.h, RespData.y, hbm, hbβ, hbν]
      field_simp
    have hmd' : (clData E u γ Y p ν).mass a = Y * remVar γ p.2 * (ν a).im ^ 2 / u := by
      have hβd : (clData E u γ Y p ν).β = Y ^ 2 * remVar γ p.2 := by simp only [clData]
      simp only [RespData.mass, RespData.h, hβd, hmd, cleanNode_y]
      field_simp
    rw [h1, hrow a, hbm, hmass, hmd']
    field_simp
  constructor
  · ext a b
    simp only [RespData.Lap, transpose_apply, Matrix.sub_apply, of_apply, diagonal_apply]
    rw [hTs b a]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  · ext a b
    simp only [Matrix.mul_apply, constProj, of_apply, Matrix.zero_apply, RespData.Lap,
      Matrix.sub_apply, ← Finset.sum_mul, Finset.sum_sub_distrib, diagonal_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hrow', sub_self, zero_mul]

/-- `𝒬₀ = Q` of the edge data at time zero is `γF∘F`, `F` the free kernel. -/
private theorem cleanNode_Q0 {E u γ : ℝ} (hγ : 0 < γ) {m : ℂ} (hm : FreeRoot l E γ m) :
    analyticQ (clData E u γ m.im (0, 0) (fun _ => m) : RespData l).G
        (clData E u γ m.im (0, 0) (fun _ => m) : RespData l).β =
      of fun x y => (γ : ℂ) * freeKernel l (freeZ γ E m) x y ^ 2 := by
  have hmi : 0 < m.im := edgeDefs_root_im hγ hm
  rw [cleanNode_Qedge hmi.ne']
  have hr0 : remVar γ ((0, 0) : (Site l → ℝ) × ℝ).2 = γ := by simp [remVar]
  have hF := (typicalImproveSteps_freePencil E γ hγ m hm).1
  rw [hr0]
  have h0 : ((0, 0) : (Site l → ℝ) × ℝ).1 = (0 : Site l → ℝ) := rfl
  rw [h0]
  have e : remVar γ 0 = γ := by simp [remVar]
  rw [e] at hF
  rw [hF]
  rfl

/-- `𝓛₀ = h₀(I − P₀)` with `h₀ = Y³γ/u` and `P₀ = γ|F|^{∘2}`. -/
private theorem cleanNode_lap0 {E u γ : ℝ} (hu : 0 < u) (hγ : 0 < γ) {m : ℂ}
    (hm : FreeRoot l E γ m) :
    (clData E u γ m.im (0, 0) (fun _ => m) : RespData l).Lap =
      (m.im ^ 3 * γ / u) • (1 - of fun x y => γ * ‖freeKernel l (freeZ γ E m) x y‖ ^ 2) := by
  have hmi : 0 < m.im := edgeDefs_root_im hγ hm
  have hu' := hu.ne'
  have hY' := hmi.ne'
  set d := (clData E u γ m.im (0, 0) (fun _ => m) : RespData l) with hd
  have hdm : d.m = u / m.im := by simp only [hd, clData]
  have hdβ : d.β = m.im ^ 2 * γ := by
    have e : remVar γ 0 = γ := by simp [remVar]
    simp only [hd, clData, e]
  have hdy : ∀ x, d.y x = 1 := fun x => by
    rw [hd, cleanNode_y]
    exact div_self hY'
  have hG : ∀ a b, d.G a b = ((m.im⁻¹ : ℝ) : ℂ) * freeKernel l (freeZ γ E m) a b := by
    intro a b
    have hF := (typicalImproveSteps_freePencil E γ hγ m hm).1
    have e : d.G = ((m.im⁻¹ : ℝ) : ℂ) •
        (fieldPencil (respHam (0 : Site l → ℝ)) E (remVar γ 0) (fun _ => m))⁻¹ := by
      simp only [hd, clData]
    rw [e, hF, Matrix.smul_apply, smul_eq_mul]
    rfl
  have hC : ∀ a b, d.C a b = (m.im * γ : ℝ) * freeKernel l (freeZ γ E m) a b := by
    intro a b
    have h1 : d.C a b = (d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) * d.G a b *
        (Real.sqrt (d.y b) : ℂ) := by simp only [RespData.C, of_apply]
    rw [h1, hdy, hdy, Real.sqrt_one, hdβ, hG]
    have hY'' : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY'
    push_cast
    field_simp
  have hmass : ∀ a, d.mass a = m.im ^ 3 * γ / u := by
    intro a
    simp only [RespData.mass, RespData.h, hdy, hdm, hdβ]
    field_simp
  have hT : ∀ a b, d.T0 a b =
      (m.im ^ 3 * γ / u) * (γ * ‖freeKernel l (freeZ γ E m) a b‖ ^ 2) := by
    intro a b
    have h1 : d.T0 a b = ‖d.C a b‖ ^ 2 / d.m := by simp only [RespData.T0]
    rw [h1, hC, hdm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
    field_simp
  ext a b
  have h1 : d.Lap a b = diagonal d.mass a b - d.T0 a b := by
    simp only [RespData.Lap, Matrix.sub_apply, of_apply]
  rw [h1, Matrix.smul_apply, Matrix.sub_apply, of_apply, hT, smul_eq_mul, mul_sub]
  by_cases hab : a = b
  · subst hab
    rw [diagonal_apply_eq, hmass, one_apply_eq, mul_one]
  · rw [diagonal_apply_ne _ hab, one_apply_ne hab, mul_zero]

/-! ### Frequencies of the torus -/

private theorem cleanNode_cd_eq (j : ZMod l) :
    j = ((cyclicDist j 0 : ℕ) : ZMod l) ∨ j = -((cyclicDist j 0 : ℕ) : ZMod l) := by
  unfold cyclicDist
  rcases le_total (j - 0).val (0 - j).val with h | h
  · left
    rw [min_eq_left h, sub_zero, ZMod.natCast_zmod_val]
  · right
    rw [min_eq_right h, zero_sub, ZMod.natCast_zmod_val, neg_neg]

private theorem cleanNode_cd_zero (j : ZMod l) (h : cyclicDist j 0 = 0) : j = 0 := by
  rcases cleanNode_cd_eq j with e | e <;> rw [e, h] <;> simp

/-- A nonzero frequency has `|ξ|² ≥ 1/L²`. -/
private theorem cleanNode_freq (k : Site l) (hk : k ≠ 0) :
    ((l : ℝ) ^ 2)⁻¹ ≤ freqNorm l k ^ 2 := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  set a : ℝ := (cyclicDist k.1 0 : ℝ) with ha
  set b : ℝ := (cyclicDist k.2 0 : ℝ) with hb
  have hq : 1 ≤ a ^ 2 + b ^ 2 := by
    by_contra hc
    push Not at hc
    have ha0 : 0 ≤ a := Nat.cast_nonneg _
    have hb0 : 0 ≤ b := Nat.cast_nonneg _
    have h1 : cyclicDist k.1 0 = 0 := by
      by_contra h
      have : (1 : ℝ) ≤ (cyclicDist k.1 0 : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      nlinarith
    have h2 : cyclicDist k.2 0 = 0 := by
      by_contra h
      have : (1 : ℝ) ≤ (cyclicDist k.2 0 : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      nlinarith
    exact hk (Prod.ext (cleanNode_cd_zero _ h1) (cleanNode_cd_zero _ h2))
  have e : freqNorm l k ^ 2 = (2 * π) ^ 2 * (a ^ 2 + b ^ 2) / (l : ℝ) ^ 2 := by
    unfold freqNorm
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [e, inv_eq_one_div]
  have hpi : 1 ≤ (2 * π) ^ 2 := by
    have := Real.pi_gt_three
    nlinarith
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith

/-! ### The thresholds in the size `u` -/

/-- The data of a clean stage at a large size. -/
private theorem cleanNode_size {c C Ab B₀ u γ 𝔟 E : ℝ} {m : ℂ} {L : ℕ} [NeZero L] (hu : 2 ≤ u)
    (h : EdgeClean Ab B₀ c C u γ 𝔟 L E m) :
    0 < γ ∧ γ ≤ 1 ∧ u ^ 63 ≤ γ * (L : ℝ) ^ 2 ∧ u ≤ (L : ℝ) ^ 2 ∧
      u / γ ≤ (L : ℝ) ^ 2 := by
  have hγ : 0 < γ := h.base.1
  have hγu : γ * u ≤ 1 := h.base.2.1
  have h63 : u ^ 63 ≤ γ * (L : ℝ) ^ 2 := h.base.2.2.2.2.2.2.1
  have hu1 : 1 ≤ u := by linarith
  have hγ1 : γ ≤ 1 := le_trans (le_mul_of_one_le_right hγ.le hu1) hγu
  have hu63 : u ≤ u ^ 63 := le_self_pow₀ hu1 (by norm_num)
  have hV : u ^ 63 ≤ (L : ℝ) ^ 2 :=
    h63.trans (mul_le_of_le_one_left (sq_nonneg _) hγ1)
  refine ⟨hγ, hγ1, h63, hu63.trans hV, ?_⟩
  rw [div_le_iff₀ hγ]
  linarith [hu63.trans h63, mul_comm γ ((L : ℝ) ^ 2)]

/-! ### The free multipliers and the deterministic comparisons -/

/-- `(I − Q̄_s)⁻¹` has norm at most `2/min(1, c)`. -/
private theorem cleanNode_refQ {E γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) {m : ℂ}
    (hm : FreeRoot l E γ m) (hq : ∀ ξ : Site l, c ≤ 1 - (freeQhat l γ (freeZ γ E m) ξ).re)
    {s : ℝ} (hs : 0 ≤ s) :
    let Q₀ : Matrix (Site l) (Site l) ℂ :=
      of fun x y => (γ : ℂ) * freeKernel l (freeZ γ E m) x y ^ 2
    IsUnit (1 - refQ Q₀ s).det ∧ OpNormLe (1 - refQ Q₀ s)⁻¹ (2 / min 1 c) := by
  intro Q₀
  set z := freeZ γ E m with hz
  have hm1 : 0 < min 1 c := lt_min one_pos hc
  have hsum := cleanNode_ward_zero hγ hm
  have hQ0 : ∀ ξ, Q₀ *ᵥ phase l ξ = freeQhat l γ z ξ • phase l ξ := by
    intro ξ
    have e : Q₀ = of fun x y => (fun w : Site l => (γ : ℂ) * freeKernel l z 0 w ^ 2) (y - x) := by
      ext x y
      have h1 : freeKernel l z x y = freeKernel l z 0 (y - x) := by
        simp only [freeKernel, of_apply, zero_sub, neg_sub]
      simp only [Q₀, of_apply, ← hz, h1]
    rw [e]
    exact cleanNode_circ (fun w => (γ : ℂ) * freeKernel l z 0 w ^ 2) ξ
  have hqn : ∀ ξ, ‖freeQhat l γ z ξ‖ ≤ 1 := by
    intro ξ
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun x _ => ?_) hsum.le)
    have hp : ‖phase l ξ x‖ = 1 := by simp [phase, ZMod.stdAddChar_apply]
    rw [norm_mul, hp, mul_one, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hγ.le]
  set e : ℂ := ((Real.exp (-s) : ℝ) : ℂ) with he
  set t : ℂ := ((1 - Real.exp (-s) : ℝ) : ℂ) with ht
  have hsc := fun ξ => refQ_scalar (min 1 c) hm1 (min_le_left _ _) (freeQhat l γ z ξ) (hqn ξ)
    ((min_le_right _ _).trans (hq ξ)) s hs
  have hT : ∀ ξ, (1 - t • Q₀) *ᵥ phase l ξ = (1 - t * freeQhat l γ z ξ) • phase l ξ := by
    intro ξ
    rw [sub_mulVec, one_mulVec, smul_mulVec, hQ0, smul_smul, sub_smul, one_smul]
  obtain ⟨-, hTi⟩ := cleanNode_eigen_inv hT (fun ξ => (hsc ξ).1)
  set μ : Site l → ℂ := fun ξ => e * freeQhat l γ z ξ / (1 - t * freeQhat l γ z ξ) with hμ
  have hR : ∀ ξ, (1 - refQ Q₀ s) *ᵥ phase l ξ = (1 - μ ξ) • phase l ξ := by
    intro ξ
    have h1 : refQ Q₀ s *ᵥ phase l ξ = μ ξ • phase l ξ := by
      have e1 : refQ Q₀ s = (e • Q₀) * (1 - t • Q₀)⁻¹ := rfl
      rw [e1, ← mulVec_mulVec, hTi, mulVec_smul, smul_mulVec, hQ0, smul_smul, smul_smul, hμ]
      congr 1
      simp only
      ring
    rw [sub_mulVec, one_mulVec, h1, sub_smul, one_smul]
  obtain ⟨hdet, hRi⟩ := cleanNode_eigen_inv hR (fun ξ => (hsc ξ).2.1)
  exact ⟨hdet, opNormLe_of_phase_eigen _ _ _ hRi fun ξ => (hsc ξ).2.2.2⟩

/-! ### The facts at a node -/

/-- At a node of the clean stage with `u` large: the sizes, the positive root, the inverse bound
`4/min(1, c)`, the field cap, the polynomial size and `7/8 ≤ y ≤ 9/8`. -/
private theorem cleanNode_node (c C Ab B₀ : ℝ) (hc : 0 < c) (hC : 0 < C) (hB₀ : 40 < B₀) :
    ∃ u₀ : ℝ, 2 ≤ u₀ ∧ 4000 / min 1 c ≤ u₀ ∧ ∀ u γ 𝔟 : ℝ, u₀ ≤ u →
    ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ), EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ), 0 ≤ p.2 → p.2 ≤ Real.log u →
    comparisonNode_margin E u γ c m p ν₀ →
    (0 < γ ∧ γ ≤ 1 ∧ c ≤ m.im ∧ m.im ≤ (L : ℝ) ^ 2 ∧ u ≤ (L : ℝ) ^ 2 ∧
      (remVar γ p.2)⁻¹ ≤ (L : ℝ) ^ 2 ∧ remVar γ p.2 ≤ (L : ℝ) ^ 2) ∧
    IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν₀ ∧
    InvBound (branchData (1 / γ) E γ (fun _ => ν₀) p) (4 / min 1 c) ∧
    FieldCap (branchData (1 / γ) E γ (fun _ => ν₀) p) ((L : ℝ) ^ 2) ∧
    InvBound (Anderson2D.Evol.clData E γ m.im p ν₀) (4 / min 1 c) ∧
    PolySize (Anderson2D.Evol.clData E γ m.im p ν₀) u (4 * B₀ + 10) ∧
    ∀ x, 7 / 8 ≤ (ν₀ x).im / m.im ∧ (ν₀ x).im / m.im ≤ 9 / 8 := by
  have hm1 : 0 < min 1 c := lt_min one_pos hc
  have t1 : 0 ≤ 4000 / min 1 c := by positivity
  have t2 : 0 ≤ 5 * C := by positivity
  have t3 : 0 ≤ 8 / (7 * c) := by positivity
  have t4 : 0 ≤ 2 / c ^ 3 := by positivity
  have t5 : 0 ≤ 2 * C ^ 3 := by positivity
  have t6 : 0 ≤ 1 / c := by positivity
  set u₀ := 4000 / min 1 c + 5 * C + 8 / (7 * c) + 2 / c ^ 3 + 2 * C ^ 3 + 1 / c + C + 2
    with hu₀
  refine ⟨u₀, by linarith, by linarith, ?_⟩
  intro u γ 𝔟 hu L _ E m h p ν₀ hs0 hsT hmar
  have hu2 : 2 ≤ u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have huC : C ≤ u := by linarith
  have hu5C : 5 * C + 8 / (7 * c) ≤ u := by linarith
  have huc3 : 2 / c ^ 3 ≤ u := by linarith
  have huC3 : 2 * C ^ 3 ≤ u := by linarith
  have huc : 1 / c ≤ u := by linarith
  obtain ⟨hγ, hγ1, h63, huV, huγ⟩ := cleanNode_size hu2 h
  set Y := m.im with hYdef
  set V := (L : ℝ) ^ 2 with hVdef
  have hcY : c ≤ Y := h.free.im_ge
  have hYC : Y ≤ C := h.free.im_le
  have hY0 : 0 < Y := lt_of_lt_of_le hc hcY
  have hV1 : 1 ≤ V := hu1.trans huV
  have hV0 : 0 < V := by linarith
  have hYV : Y ≤ V := hYC.trans (huC.trans huV)
  have hes : Real.exp p.2 ≤ u := by
    calc Real.exp p.2 ≤ Real.exp (Real.log u) := Real.exp_le_exp.mpr hsT
      _ = u := Real.exp_log hu0
  have hrem : remVar γ p.2 = γ * Real.exp (-p.2) := rfl
  have hr0 : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have hri : (remVar γ p.2)⁻¹ ≤ V := by
    have e : (remVar γ p.2)⁻¹ = Real.exp p.2 / γ := by
      rw [hrem, mul_inv, Real.exp_neg, inv_inv, div_eq_inv_mul]
    rw [e]
    exact (div_le_div_of_nonneg_right hes hγ.le).trans huγ
  have hr1 : remVar γ p.2 ≤ 1 := by
    rw [hrem]
    have h1 : Real.exp (-p.2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact (mul_le_mul hγ1 h1 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
  unfold comparisonNode_margin at hmar
  obtain ⟨hroot, hsup, hop, -, -⟩ := hmar
  have hy0 : ∀ x, 0 < (ν₀ x).im := hroot.2.2
  have hpt : ∀ x, ‖ν₀ x / (Y : ℂ) - m / (Y : ℂ)‖ ≤ 1 / 8 := fun x => by
    have h1 := le_trans (le_ciSup (f := fun x => ‖(clData E u γ Y p ν₀).ν x - m / (Y : ℂ)‖)
      (Set.finite_range _).bddAbove x) hsup
    simpa only [clData] using h1
  have hnorm : ∀ x, ‖ν₀ x - m‖ ≤ Y / 8 := fun x => by
    have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY0.ne'
    have e : ν₀ x - m = (Y : ℂ) * (ν₀ x / (Y : ℂ) - m / (Y : ℂ)) := by field_simp
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hY0.le]
    have := mul_le_mul_of_nonneg_left (hpt x) hY0.le
    linarith
  have him : ∀ x, 7 * Y / 8 ≤ (ν₀ x).im ∧ (ν₀ x).im ≤ 9 * Y / 8 := fun x => by
    have h1 := (Complex.abs_im_le_norm (ν₀ x - m)).trans (hnorm x)
    rw [Complex.sub_im, ← hYdef, abs_le] at h1
    constructor <;> linarith [h1.1, h1.2]
  have hyb : ∀ x, 7 / 8 ≤ (ν₀ x).im / Y ∧ (ν₀ x).im / Y ≤ 9 / 8 := fun x => by
    obtain ⟨h1, h2⟩ := him x
    rw [le_div_iff₀ hY0, div_le_iff₀ hY0]
    constructor <;> linarith
  have hfield : FieldCap (branchData (1 / γ) E γ (fun _ => ν₀) p) V := by
    intro a
    have e1 : (branchData (1 / γ) E γ (fun _ => ν₀) p).ν a = ν₀ a := by simp only [branchData]
    have e2 : (branchData (1 / γ) E γ (fun _ => ν₀) p).y a = (ν₀ a).im := by
      simp only [RespData.y, branchData]
    rw [e1, e2]
    have hm : ‖m‖ ≤ C * (2 + Real.log u) + Y := by
      refine (Complex.norm_le_abs_re_add_abs_im m).trans (add_le_add h.free.re_le ?_)
      rw [← hYdef, abs_of_pos hY0]
    have hlog : Real.log u ≤ u := Real.log_le_self hu0.le
    have h1 : ‖ν₀ a‖ ≤ ‖m‖ + Y / 8 := by
      have := norm_le_norm_add_norm_sub' (ν₀ a) m
      linarith [hnorm a]
    have h2 : 1 / (ν₀ a).im ≤ 8 / (7 * c) := by
      rw [div_le_div_iff₀ (hy0 a) (by positivity)]
      linarith [(him a).1]
    have h3 : ‖ν₀ a‖ ≤ 3 * C * u := by
      have h4 : C * (2 + Real.log u) ≤ C * (2 * u) :=
        mul_le_mul_of_nonneg_left (by linarith) hC.le
      have h5 : Y + Y / 8 ≤ C * u := by
        have : C * 2 ≤ C * u := mul_le_mul_of_nonneg_left hu2 hC.le
        linarith
      linarith
    have h6 : 8 / (7 * c) ≤ 8 / (7 * c) * u := le_mul_of_one_le_right t3 hu1
    have h7 : (3 * C + 8 / (7 * c)) * u ≤ u * u :=
      mul_le_mul_of_nonneg_right (by linarith) hu0.le
    have h8 : u * u ≤ V := by
      have h9 : u * u ≤ u ^ 63 := by
        rw [← sq]; exact pow_le_pow_right₀ hu1 (by norm_num)
      exact h9.trans (h63.trans (mul_le_of_le_one_left (sq_nonneg _) hγ1))
    linarith
  set Qp := analyticQ (fieldPencil (respHam p.1) E (remVar γ p.2) ν₀)⁻¹ (remVar γ p.2) with hQp
  have hFR : FreeRoot L E γ m := h.base.2.2.2.2.2.2.2.2
  have hq : ∀ ξ : Site L, c ≤ 1 - (freeQhat L γ (freeZ γ E m) ξ).re := fun ξ =>
    (h.free.symbol.1 ξ).1
  obtain ⟨hQdet, hQop⟩ := cleanNode_refQ hγ hc hFR hq hs0
  have hQe : analyticQ (clData E u γ Y p ν₀).G (clData E u γ Y p ν₀).β = Qp :=
    cleanNode_Qedge hY0.ne' p ν₀
  rw [hQe, cleanNode_Q0 hγ hFR] at hop
  have hinv : IsUnit (1 - Qp).det ∧ OpNormLe (1 - Qp)⁻¹ (4 / min 1 c) := by
    have ha : (0 : ℝ) ≤ 2 / min 1 c := by positivity
    have ht : (0 : ℝ) ≤ min 1 c / 8 := by positivity
    have hat : 2 / min 1 c * (min 1 c / 8) < 1 := by
      have e : 2 / min 1 c * (min 1 c / 8) = 1 / 4 := by field_simp; ring
      rw [e]; norm_num
    obtain ⟨h1, h2⟩ := cleanNode_inv_perturb ha ht hat hQdet hQop hop
    refine ⟨h1, tsEvent_op_mono (div_nonneg ha (by linarith)) ?_ h2⟩
    have e : 2 / min 1 c / (1 - 2 / min 1 c * (min 1 c / 8)) = 8 / 3 / min 1 c := by
      have h3 : 2 / min 1 c * (min 1 c / 8) = 1 / 4 := by field_simp; ring
      rw [h3]; field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_right (by norm_num) hm1.le
  have hinvb : InvBound (branchData (1 / γ) E γ (fun _ => ν₀) p) (4 / min 1 c) := by
    set br := branchData (1 / γ) E γ (fun _ => ν₀) p with hbr
    have e1 : analyticQ br.G br.β = Qp := by simp only [hbr, branchData, hQp]
    have hh : 0 < br.h := by
      have : br.h = remVar γ p.2 / (1 / γ) := by simp only [RespData.h, hbr, branchData]
      rw [this]; positivity
    have hy : ∀ x, 0 < br.y x := fun x => by
      have : br.y x = (ν₀ x).im := by simp only [RespData.y, hbr, branchData]
      rw [this]; exact hy0 x
    refine (invBound_iff_opNormLe br _ hh hy).mpr ?_
    rw [e1]
    exact hinv
  have hinvd : InvBound (Anderson2D.Evol.clData E γ Y p ν₀) (4 / min 1 c) := by
    set d := Anderson2D.Evol.clData E γ Y p ν₀ with hd
    have e1 : analyticQ d.G d.β = Qp := cleanNode_Qlib hY0.ne' p ν₀
    have hh : 0 < d.h := by
      have : d.h = Y ^ 2 * remVar γ p.2 / (1 / (γ * Y)) := by
        simp only [RespData.h, hd, Anderson2D.Evol.clData]
      rw [this]; positivity
    have hy : ∀ x, 0 < d.y x := fun x => by
      rw [hd, cleanNode_ylib]; exact div_pos (hy0 x) hY0
    refine (invBound_iff_opNormLe d _ hh hy).mpr ?_
    rw [e1]
    exact hinv
  have hps : PolySize (Anderson2D.Evol.clData E γ Y p ν₀) u (4 * B₀ + 10) := by
    set d := Anderson2D.Evol.clData E γ Y p ν₀ with hd
    set w := u ^ B₀ with hw
    have hw1 : 1 ≤ w := Real.one_le_rpow hu1 (by linarith)
    have hw0 : 0 < w := by linarith
    have ha : u ^ (4 * B₀ + 10) = w ^ 4 * u ^ 10 := by
      rw [Real.rpow_add hu0, hw, show 4 * B₀ = B₀ * (4 : ℕ) by push_cast; ring,
        Real.rpow_mul hu0.le, Real.rpow_natCast,
        show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hai : u ^ (-(4 * B₀ + 10)) = (w ^ 4 * u ^ 10)⁻¹ := by
      rw [Real.rpow_neg hu0.le, ha]
    have hP0 : 0 < w ^ 4 * u ^ 10 := by positivity
    have hLw : (L : ℝ) ≤ w * u := by
      have h1 : (L : ℝ) ≤ u ^ (B₀ + 1) := h.base.2.2.2.2.2.2.2.1
      rwa [Real.rpow_add_one hu0.ne'] at h1
    have hVw : V ≤ w ^ 2 * u ^ 2 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg L) hLw 2
      rw [mul_pow] at this
      exact this
    have hγw : u ^ 61 ≤ γ * w ^ 2 := by
      have h1 : u ^ 61 * u ^ 2 ≤ γ * w ^ 2 * u ^ 2 := by
        rw [← pow_add, mul_assoc]
        exact h63.trans (mul_le_mul_of_nonneg_left hVw hγ.le)
      exact le_of_mul_le_mul_right h1 (by positivity)
    have hle : u ≤ w ^ 4 * u ^ 10 := by
      have h1 : u ≤ u ^ 10 := le_self_pow₀ hu1 (by norm_num)
      exact h1.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hw1))
    have hmass : ∀ x, d.mass x = Y * γ * (γ * Real.exp (-p.2)) * (ν₀ x).im ^ 2 := by
      intro x
      have h1 : d.h = Y ^ 2 * remVar γ p.2 / (1 / (γ * Y)) := by
        simp only [RespData.h, hd, Anderson2D.Evol.clData]
      have h2 : d.y x = (ν₀ x).im / Y := by rw [hd, cleanNode_ylib]
      have hY' := hY0.ne'
      have hγ' := hγ.ne'
      simp only [RespData.mass, h1, h2, hrem]
      field_simp
    have hdm : d.m = 1 / (γ * Y) := by simp only [hd, Anderson2D.Evol.clData]
    refine ⟨?_, fun x => ?_, ?_, ?_⟩
    · rw [tsEvent_card, ha]
      refine hVw.trans ?_
      exact mul_le_mul (pow_le_pow_right₀ hw1 (by norm_num))
        (pow_le_pow_right₀ hu1 (by norm_num)) (by positivity) (by positivity)
    · rw [hai, ha, hmass]
      have hexp : u⁻¹ ≤ Real.exp (-p.2) := by
        rw [Real.exp_neg]
        exact inv_anti₀ (Real.exp_pos _) hes
      have hexp1 : Real.exp (-p.2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hIm : 7 * c / 8 ≤ (ν₀ x).im := le_trans (by linarith) (him x).1
      have hIm2 : (ν₀ x).im ≤ 9 * C / 8 := le_trans (him x).2 (by linarith)
      constructor
      · rw [inv_eq_one_div, div_le_iff₀ hP0]
        have h1 : c * γ * (γ * u⁻¹) * (7 * c / 8) ^ 2 ≤
            Y * γ * (γ * Real.exp (-p.2)) * (ν₀ x).im ^ 2 := by
          have h2 : (7 * c / 8) ^ 2 ≤ (ν₀ x).im ^ 2 := pow_le_pow_left₀ (by positivity) hIm 2
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hcY hγ.le)
            (mul_le_mul_of_nonneg_left hexp hγ.le) (by positivity) (by positivity)) h2
            (by positivity) (by positivity)
        have h3 : 1 ≤ c * γ * (γ * u⁻¹) * (7 * c / 8) ^ 2 * (w ^ 4 * u ^ 10) := by
          have e : c * γ * (γ * u⁻¹) * (7 * c / 8) ^ 2 * (w ^ 4 * u ^ 10) =
              49 / 64 * (c ^ 3 * u) * (γ * w ^ 2) ^ 2 * u ^ 8 := by
            field_simp
            ring
          have h4 : 2 ≤ c ^ 3 * u := by
            have := mul_le_mul_of_nonneg_left huc3 (pow_nonneg hc.le 3)
            rwa [mul_div_cancel₀ _ (pow_ne_zero 3 hc.ne')] at this
          have h5 : 1 ≤ (γ * w ^ 2) ^ 2 :=
            one_le_pow₀ (le_trans (one_le_pow₀ hu1) hγw)
          have h6 : 1 ≤ u ^ 8 := one_le_pow₀ hu1
          rw [e]
          have h7 : 1 ≤ 49 / 64 * (c ^ 3 * u) := by linarith
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h7 h5) h6
        exact h3.trans (mul_le_mul_of_nonneg_right h1 hP0.le)
      · have h1 : Y * γ * (γ * Real.exp (-p.2)) * (ν₀ x).im ^ 2 ≤
            C * 1 * (1 * 1) * (9 * C / 8) ^ 2 := by
          have h2 : (ν₀ x).im ^ 2 ≤ (9 * C / 8) ^ 2 := pow_le_pow_left₀ (hy0 x).le hIm2 2
          exact mul_le_mul (mul_le_mul (mul_le_mul hYC hγ1 hγ.le hC.le)
            (mul_le_mul hγ1 hexp1 (Real.exp_pos _).le zero_le_one) (by positivity)
            (by positivity)) h2 (sq_nonneg _) (by positivity)
        refine h1.trans (le_trans ?_ (huC3.trans hle))
        have : 0 ≤ C ^ 3 := by positivity
        linarith
    · rw [hai, hdm, inv_eq_one_div, div_le_div_iff₀ hP0 (by positivity), one_mul, one_mul]
      have h1 : γ * Y ≤ 1 * C := mul_le_mul hγ1 hYC hY0.le zero_le_one
      rw [one_mul] at h1
      exact h1.trans (huC.trans hle)
    · rw [ha, hdm, div_le_iff₀ (mul_pos hγ hY0)]
      have h1 : u ≤ γ * w ^ 4 * u ^ 10 := by
        have h2 : u ≤ γ * w ^ 2 := (le_self_pow₀ hu1 (by norm_num : 61 ≠ 0)).trans hγw
        have h3 : γ * w ^ 2 ≤ γ * w ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw1 (by norm_num)) hγ.le
        exact (h2.trans h3).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hu1))
      have h4 : 1 ≤ u * c := by
        rwa [div_le_iff₀ hc] at huc
      calc (1 : ℝ) ≤ u * c := h4
        _ ≤ (γ * w ^ 4 * u ^ 10) * Y := mul_le_mul h1 hcY hc.le (by positivity)
        _ = w ^ 4 * u ^ 10 * (γ * Y) := by ring
  exact ⟨⟨hγ, hγ1, hcY, hYV, huV, hri, hr1.trans hV1⟩, hroot, hinvb, hfield, hinvd, hps, hyb⟩

/-- `U_s` of the edge data at time zero is symmetric, nonnegative, kills the constants, is
invertible on their complement and is at most `2V²`, `V = L²`. -/
private theorem cleanNode_Us (c C Ab B₀ : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ u γ 𝔟 : ℝ, u₀ ≤ u →
    ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ), EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ s : ℝ, 0 ≤ s → s ≤ Real.log u →
    let d0 : RespData L := clData E u γ m.im (0, 0) (fun _ => m)
    let U := refU d0.Lap (d0.β / d0.m) s
    Uᵀ = U ∧ LoewnerLe 0 U ∧ U * constProj = 0 ∧ IsUnit (U + constProj).det ∧
      LoewnerLe U ((2 * ((L : ℝ) ^ 2) ^ 2) • 1) := by
  have t1 : 0 ≤ 1 / c ^ 3 := by positivity
  have t2 : 0 ≤ 1 / c ^ 2 := by positivity
  have t3 : 0 ≤ 1 / c := by positivity
  set u₀ := 1 / c ^ 3 + 1 / c ^ 2 + 1 / c + C + 2 with hu₀
  refine ⟨u₀, by linarith, ?_⟩
  intro u γ 𝔟 hu L _ E m h s hs0 hsT d0 U
  have hu2 : 2 ≤ u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have huc3 : 1 / c ^ 3 ≤ u := by linarith
  have huc2 : 1 / c ^ 2 ≤ u := by linarith
  have huc : 1 / c ≤ u := by linarith
  obtain ⟨hγ, hγ1, h63, huV, huγ⟩ := cleanNode_size hu2 h
  set Y := m.im with hYdef
  set V := (L : ℝ) ^ 2 with hVdef
  have hcY : c ≤ Y := h.free.im_ge
  have hY0 : 0 < Y := lt_of_lt_of_le hc hcY
  have hV1 : 1 ≤ V := hu1.trans huV
  have hV0 : 0 < V := by linarith
  have hcV : 1 ≤ c * V := by
    have h1 : 1 / c ≤ V := huc.trans huV
    rwa [div_le_iff₀ hc, mul_comm] at h1
  have hFR : FreeRoot L E γ m := h.base.2.2.2.2.2.2.2.2
  have hroot0 : IsPositiveRoot (respHam (0 : Site L → ℝ)) E (remVar γ 0) (fun _ => m) :=
    edgeDefs_root_zero hγ hFR
  have hlap : d0.Lapᵀ = d0.Lap ∧ d0.Lap * constProj = 0 :=
    cleanNode_lapFacts hu0 hγ hY0 (p := (0, 0)) hroot0
  have hlz := edgeDefs_lap_zero (u := u) hu0 hγ hγ1 hFR
  have hL0nn : LoewnerLe 0 (offConstInv d0.Lap) := hlz.2.2
  set c₀ := d0.β / d0.m with hc₀def
  have hc₀ : c₀ = Y ^ 3 * γ / u := by
    have h1 : d0.β = Y ^ 2 * γ := by
      have e : remVar γ 0 = γ := by simp [remVar]
      simp only [d0, clData, e, ← hYdef]
    have h2 : d0.m = u / Y := by simp only [d0, clData, ← hYdef]
    rw [hc₀def, h1, h2]
    field_simp
  have hc₀0 : 0 < c₀ := by rw [hc₀]; positivity
  set F := freeKernel L (freeZ γ E m) with hF
  have hL0 : d0.Lap = c₀ • (1 - of fun x y => γ * ‖F x y‖ ^ 2) := by
    rw [hc₀]; exact cleanNode_lap0 hu0 hγ hFR
  set M : Matrix (Site L) (Site L) ℂ := (d0.Lap + constProj).map Complex.ofRealHom with hMdef
  set lam : Site L → ℂ := fun ξ =>
    (c₀ : ℂ) * (1 - freePhat L γ (freeZ γ E m) ξ) + (if ξ = 0 then 1 else 0) with hlam
  have hcard : (Fintype.card (Site L) : ℝ) = V := tsEvent_card
  have hcardC : (Fintype.card (Site L) : ℂ) = (L : ℂ) ^ 2 := by
    have := congrArg Complex.ofReal (tsEvent_card (l := L))
    simpa using this
  have hL2 : (L : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have hM : ∀ ξ, M *ᵥ phase L ξ = lam ξ • phase L ξ := by
    intro ξ
    set k : Site L → ℂ := fun w => ((γ * ‖F 0 w‖ ^ 2 : ℝ) : ℂ) with hk
    set k' : Site L → ℂ := fun _ => (Fintype.card (Site L) : ℂ)⁻¹ with hk'
    have e : M = (c₀ : ℂ) • (1 - of fun x y => k (y - x)) + of fun x y => k' (y - x) := by
      ext a b
      have h1 : F a b = F 0 (b - a) := by
        simp only [hF, freeKernel, of_apply, zero_sub, neg_sub]
      simp only [hMdef, hL0, map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        of_apply, smul_eq_mul, hk, hk', constProj, h1, map_add, map_mul, map_sub,
        Complex.ofRealHom_eq_coe, Complex.ofReal_inv, Complex.ofReal_natCast, Matrix.one_apply]
      split_ifs <;> push_cast <;> ring
    have h2 : (∑ z, k z * phase L ξ z) = freePhat L γ (freeZ γ E m) ξ := rfl
    have h3 : (∑ z, k' z * phase L ξ z) = if ξ = 0 then 1 else 0 := by
      simp only [hk', ← Finset.mul_sum, phase_sum, hcardC]
      split_ifs with h
      · exact inv_mul_cancel₀ hL2
      · exact mul_zero _
    rw [e, add_mulVec, smul_mulVec, sub_mulVec, one_mulVec, cleanNode_circ, cleanNode_circ, h2,
      h3, hlam]
    simp only [add_smul, mul_smul, sub_smul, one_smul]
  have hsum := cleanNode_ward_zero hγ hFR
  have hp0 : freePhat L γ (freeZ γ E m) 0 = 1 := by
    simp only [freePhat, cleanNode_phase_zero, mul_one, ← Complex.ofReal_sum]
    rw [hsum]
    norm_num
  have hlow : ∀ ξ, (V ^ 2)⁻¹ ≤ ‖lam ξ‖ := by
    intro ξ
    by_cases hξ : ξ = 0
    · have h1 : lam ξ = 1 := by
        simp only [hlam, hξ, hp0, sub_self, mul_zero, zero_add, ite_true]
      rw [h1, norm_one]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hV1)
    · have h1 : lam ξ = (c₀ : ℂ) * (1 - freePhat L γ (freeZ γ E m) ξ) := by
        simp only [hlam, ite_eq_right hξ, add_zero]
      have h2 : (lam ξ).re = c₀ * (1 - (freePhat L γ (freeZ γ E m) ξ).re) := by
        rw [h1, Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re]
      have hsym : c * min (1 / Y) (freqNorm L ξ ^ 2 / c₀) ≤
          1 - (freePhat L γ (freeZ γ E m) ξ).re := by
        have h3 := (h.free.symbol.1 ξ).2.2.1
        have h4 : symScale u γ m = c₀ := by rw [hc₀, symScale]
        rwa [h4] at h3
      have h5 : (V)⁻¹ ≤ c₀ * min (1 / Y) (freqNorm L ξ ^ 2 / c₀) := by
        rw [mul_min_of_nonneg _ _ hc₀0.le, mul_div_cancel₀ _ hc₀0.ne']
        refine le_min ?_ ?_
        · have h6 : c₀ * (1 / Y) = Y ^ 2 * γ / u := by
            rw [hc₀]; field_simp
          rw [h6, inv_eq_one_div, div_le_div_iff₀ hV0 hu0, one_mul]
          have h7 : u ^ 63 ≤ γ * V := h63
          have h8 : u ≤ c ^ 2 * u ^ 63 := by
            have h9 : 1 ≤ c ^ 2 * u := by
              rw [div_le_iff₀ (by positivity)] at huc2
              linarith
            have h10 : u ≤ u ^ 62 := le_self_pow₀ hu1 (by norm_num)
            calc u ≤ u ^ 62 := h10
              _ ≤ (c ^ 2 * u) * u ^ 62 := le_mul_of_one_le_left (by positivity) h9
              _ = c ^ 2 * u ^ 63 := by ring
          calc u ≤ c ^ 2 * u ^ 63 := h8
            _ ≤ Y ^ 2 * (γ * V) :=
                mul_le_mul (pow_le_pow_left₀ hc.le hcY 2) h7 (by positivity) (by positivity)
            _ = Y ^ 2 * γ * V := by ring
        · exact cleanNode_freq ξ hξ
      have h11 : (V ^ 2)⁻¹ ≤ (lam ξ).re := by
        rw [h2]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hsym hc₀0.le)
        rw [mul_left_comm]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h5 hc.le)
        rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hV0, one_mul]
        calc V = 1 * V := (one_mul V).symm
          _ ≤ (c * V) * V := mul_le_mul_of_nonneg_right hcV hV0.le
          _ = c * V ^ 2 := by ring
      exact h11.trans (Complex.re_le_norm _)
  have hlam0 : ∀ ξ, lam ξ ≠ 0 := fun ξ h0 => by
    have h1 := hlow ξ
    rw [h0, norm_zero] at h1
    exact absurd h1 (not_le.mpr (by positivity))
  obtain ⟨hMdet, hMi⟩ := cleanNode_eigen_inv hM hlam0
  have hMop : OpNormLe M⁻¹ (V ^ 2) := by
    refine opNormLe_of_phase_eigen _ _ _ hMi fun ξ => ?_
    rw [norm_inv]
    exact inv_le_of_inv_le₀ (by positivity) (hlow ξ)
  have hdetR : IsUnit (d0.Lap + constProj).det := by
    refine isUnit_iff_ne_zero.mpr fun h0 => hMdet.ne_zero ?_
    have h1 := Complex.ofRealHom.map_det (d0.Lap + constProj)
    rw [h0, map_zero] at h1
    exact h1.symm
  set N := (d0.Lap + constProj)⁻¹ with hN
  have hMinv : M⁻¹ = N.map Complex.ofRealHom := by
    refine inv_eq_right_inv ?_
    rw [hMdef, hN, ← Matrix.map_mul, mul_nonsing_inv _ hdetR]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hNform : ∀ f : Site L → ℝ, f ⬝ᵥ (N *ᵥ f) ≤ V ^ 2 * (f ⬝ᵥ f) := by
    intro f
    have h1 := hMop (fun x => (f x : ℂ))
    have h2 : ∀ a, (M⁻¹ *ᵥ fun x => (f x : ℂ)) a = (((N *ᵥ f) a : ℝ) : ℂ) := by
      intro a
      simp only [hMinv, mulVec, dotProduct, map_apply, Complex.ofRealHom_eq_coe,
        Complex.ofReal_sum, Complex.ofReal_mul]
    simp only [h2, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
    have hff : f ⬝ᵥ f = ∑ a, f a ^ 2 := by
      simp only [dotProduct, sq]
    have hff0 : 0 ≤ ∑ a, f a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    have h3 : (f ⬝ᵥ (N *ᵥ f)) ^ 2 ≤ (V ^ 2 * ∑ a, f a ^ 2) ^ 2 := by
      refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (N *ᵥ f)).trans ?_
      refine (mul_le_mul_of_nonneg_left h1 hff0).trans (le_of_eq ?_)
      ring
    rw [hff]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h3 (by positivity))
  set K0 := offConstInv d0.Lap with hK0
  obtain ⟨hKinv, hKP, -, -, -, hKT⟩ := cleanNode_K hlap.1 hlap.2 hdetR
  have hc₀i : c₀⁻¹ ≤ V := by
    have h1 : c₀⁻¹ = u / (Y ^ 3 * γ) := by
      rw [hc₀, inv_div]
    rw [h1, div_le_iff₀ (by positivity)]
    have h2 : u ≤ c ^ 3 * u ^ 63 := by
      have h3 : 1 ≤ c ^ 3 * u := by
        rw [div_le_iff₀ (by positivity)] at huc3
        linarith
      have h4 : u ≤ u ^ 62 := le_self_pow₀ hu1 (by norm_num)
      calc u ≤ u ^ 62 := h4
        _ ≤ (c ^ 3 * u) * u ^ 62 := le_mul_of_one_le_left (by positivity) h3
        _ = c ^ 3 * u ^ 63 := by ring
    calc u ≤ c ^ 3 * u ^ 63 := h2
      _ ≤ Y ^ 3 * (γ * V) :=
          mul_le_mul (pow_le_pow_left₀ hc.le hcY 3) h63 (by positivity) (by positivity)
      _ = V * (Y ^ 3 * γ) := by ring
  have hes : Real.exp s - 1 ≤ V := by
    have h1 : Real.exp s ≤ u := by
      calc Real.exp s ≤ Real.exp (Real.log u) := Real.exp_le_exp.mpr hsT
        _ = u := Real.exp_log hu0
    linarith
  set t := c₀⁻¹ * (Real.exp s - 1) with ht
  have hes0 : 0 ≤ Real.exp s - 1 := by
    have := Real.one_le_exp hs0
    linarith
  have ht0 : 0 ≤ t := mul_nonneg (inv_nonneg.mpr hc₀0.le) hes0
  have htV : t ≤ V ^ 2 := by
    rw [sq]
    exact mul_le_mul hc₀i hes hes0 hV0.le
  have hU : U = K0 + t • offConst := rfl
  have hoff : (constProj : Matrix (Site L) (Site L) ℝ) * constProj = constProj := cleanNode_PP
  have hUT : Uᵀ = U := by
    rw [hU, transpose_add, transpose_smul, hKT, cleanNode_offT]
  have hUnn : LoewnerLe 0 U := by
    intro f
    rw [Matrix.zero_mulVec, dotProduct_zero, hU, cleanNode_form_add, cleanNode_form_smul]
    exact add_nonneg (cleanNode_nonneg hL0nn f)
      (mul_nonneg ht0 (cleanNode_nonneg cleanNode_off_nonneg f))
  have hUP : U * constProj = 0 := by
    have h1 : (offConst : Matrix (Site L) (Site L) ℝ) * constProj = 0 := by
      rw [offConst, Matrix.sub_mul, Matrix.one_mul, hoff, sub_self]
    rw [hU, Matrix.add_mul, Matrix.smul_mul, hKP, h1, smul_zero, add_zero]
  have hK0det : IsUnit (K0 + constProj).det := by
    rw [← hKinv]
    exact isUnit_nonsing_inv_det _ hdetR
  have hKU : LoewnerLe K0 U := by
    intro f
    rw [hU, cleanNode_form_add, cleanNode_form_smul]
    exact le_add_of_nonneg_right (mul_nonneg ht0 (cleanNode_nonneg cleanNode_off_nonneg f))
  refine ⟨hUT, hUnn, hUP, cleanNode_det_of_le hKT hUT hL0nn hUP hK0det hKU, fun f => ?_⟩
  have hff : 0 ≤ f ⬝ᵥ f := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun a _ => mul_self_nonneg _
  have hPnn : 0 ≤ f ⬝ᵥ ((constProj : Matrix (Site L) (Site L) ℝ) *ᵥ f) := by
    have h1 := cleanNode_dot_conj constProj 1 f
    rw [cleanNode_PT, Matrix.mul_one, hoff] at h1
    rw [h1, one_mulVec]
    simp only [dotProduct]
    exact Finset.sum_nonneg fun a _ => mul_self_nonneg _
  have hK0N : f ⬝ᵥ (K0 *ᵥ f) ≤ V ^ 2 * (f ⬝ᵥ f) := by
    have h1 : N = K0 + constProj := hKinv
    have h2 := hNform f
    rw [h1, cleanNode_form_add] at h2
    linarith
  have hofff : f ⬝ᵥ ((offConst : Matrix (Site L) (Site L) ℝ) *ᵥ f) ≤ f ⬝ᵥ f := by
    rw [offConst, sub_mulVec, one_mulVec, dotProduct_sub]
    linarith
  rw [hU, cleanNode_form_add, cleanNode_form_smul, cleanNode_form_smul, one_mulVec]
  have h1 := mul_le_mul htV hofff (cleanNode_nonneg cleanNode_off_nonneg f) (by positivity)
  linarith

/-! ### The primitive caps along the step -/

private theorem cleanNode_respHam (Z : Site l → ℝ) : respHam' (hopping l) Z = respHam Z := by
  simp only [respHam', respHam]

private theorem cleanNode_base (E γ Y : ℝ) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    baseData (hopping l) E γ Y p ν = Anderson2D.Evol.clData E γ Y p ν := by
  simp only [baseData, Anderson2D.Evol.clData, cleanNode_respHam]

/-- The continuation step from `ν₀` on the branch ball, and the primitive caps of `β`, `ν` and `G`
on every step ball inside it. -/
private theorem cleanNode_prim (c C Ab B₀ aρ : ℝ) (hc : 0 < c) (hC : 0 < C) (hB₀ : 40 < B₀)
    (haρ : 19 ≤ aρ) :
    ∃ Cd A u₀ : ℝ, 0 < Cd ∧ 0 ≤ A ∧ ∀ u γ 𝔟 : ℝ, u₀ ≤ u →
    ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ), EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ), 0 ≤ p.2 → p.2 ≤ Real.log u →
    comparisonNode_margin E u γ c m p ν₀ →
    let V := (L : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    let ν : (Site L → ℝ) × ℝ → Site L → ℂ := fun q => (contStep E γ ρ q ν₀).getD 0
    let U : Set ((Site L → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| <
      1 / (1000 * (4 / min 1 c)) * V ^ (-18 : ℝ) * ρ}
    IsBranch E γ ν U ∧ p ∈ U ∧ ν p = ν₀ ∧ (∀ q ∈ U, contStep E γ ρ q ν₀ = some (ν q)) ∧
    0 < ρ ∧ ρ ≤ c / 4 ∧ (∀ q ∈ U, |q.2 - p.2| < 1 / 2) ∧
    ∀ r : ℝ, r ≤ 1 / (1000 * (4 / min 1 c)) * V ^ (-18 : ℝ) * ρ →
      let W : Set ((Site L → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < r}
      BaseExpand_Prim (hopping L) E γ ν W V ((Cd + 16) * V ^ (A + 2)) ∧
      (∀ q ∈ W, ∀ x, ‖ν q x - ν₀ x‖ ≤ ρ / 2) := by
  have hm1 : 0 < min 1 c := lt_min one_pos hc
  have hCa : 1 ≤ 4 / min 1 c := by
    rw [le_div_iff₀ hm1]; linarith [min_le_left 1 c]
  obtain ⟨uN, hN2, hNc, hN⟩ := cleanNode_node c C Ab B₀ hc hC hB₀
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := contStep_branch (4 / min 1 c) hCa
  refine ⟨Cd, A, uN, hCd, hA, ?_⟩
  intro u γ 𝔟 hu L _ E m h p ν₀ hs0 hsT hmar V ρ ν U
  obtain ⟨⟨hγ, hγ1, hcY, hYV, huV, hri, hrV⟩, hroot, hinvb, hcap, -, -, -⟩ :=
    hN u γ 𝔟 hu L E m h p ν₀ hs0 hsT hmar
  have hu2 : 2 ≤ u := hN2.trans hu
  have hVc : 4000 / min 1 c ≤ V := (hNc.trans hu).trans huV
  have hV1 : 1 ≤ V := by
    have h1 : (1 : ℝ) ≤ u := by linarith
    exact h1.trans huV
  have hV0 : 0 < V := by linarith
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hV0 _
  have hρV : ρ ≤ V⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
  have hρle : ρ ≤ 1 / (1000 * (4 / min 1 c)) * V ^ (-18 : ℝ) := by
    calc ρ ≤ V ^ ((-1 : ℝ) + (-18 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
      _ = V ^ (-1 : ℝ) * V ^ (-18 : ℝ) := Real.rpow_add hV0 _ _
      _ ≤ 1 / (1000 * (4 / min 1 c)) * V ^ (-18 : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hV0.le _)
        have e : 1 / (1000 * (4 / min 1 c)) = min 1 c / 4000 := by field_simp; ring
        rw [Real.rpow_neg_one, e]
        rw [div_le_iff₀ hm1] at hVc
        rw [inv_le_iff_one_le_mul₀ hV0]
        linarith
  have hρc : ρ ≤ c / 4 := by
    refine hρV.trans ?_
    have h1 : 4 / c ≤ V := by
      refine le_trans ?_ hVc
      exact div_le_div₀ (by norm_num) (by norm_num) hm1 (min_le_right _ _)
    rw [inv_le_comm₀ hV0 (by positivity), inv_div]
    exact h1
  obtain ⟨⟨hUo, hνc, hνr⟩, hpU, hνp, hstep, -, hder⟩ :=
    hbr L E γ V ρ p ν₀ hγ le_rfl hri hroot hinvb hcap hρ0 hρle
  have hUr : ∀ q ∈ U, |q.2 - p.2| < 1 / 2 := fun q hq => by
    have h1 : ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / (1000 * (4 / min 1 c)) * V ^ (-18 : ℝ) * ρ := hq
    have h2 : 1 / (1000 * (4 / min 1 c)) * V ^ (-18 : ℝ) * ρ ≤ 1 / 4 := by
      have h3 : 1 / (1000 * (4 / min 1 c)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have h4 : V ^ (-18 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
      have h5 : ρ ≤ 1 := hρV.trans (inv_le_one_of_one_le₀ hV1)
      calc _ ≤ 1 / 4 * 1 * 1 := mul_le_mul (mul_le_mul h3 h4 (by positivity) (by norm_num)) h5
            hρ0.le (by norm_num)
        _ = 1 / 4 := by ring
    linarith [norm_nonneg (q.1 - p.1)]
  refine ⟨⟨hUo, hνc, hνr⟩, hpU, hνp, fun q hq => (hstep q hq).1, hρ0, hρc, hUr, ?_⟩
  intro r hr W
  have hWU : W ⊆ U := fun q hq => lt_of_lt_of_le hq hr
  have hWo : IsOpen W := (be_W p r).1
  have hbrW : IsBranch' (hopping L) E γ ν W := by
    refine ⟨hWo, hνc.mono hWU, fun q hq => ?_⟩
    rw [cleanNode_respHam]
    exact hνr q (hWU hq)
  have hbD : ∀ (N : ℝ) (ν' : (Site L → ℝ) × ℝ → Site L → ℂ) (q),
      branchData' (hopping L) N E γ ν' q = branchData N E γ ν' q := fun N ν' q => by
    simp only [branchData', branchData, cleanNode_respHam]
  have hroot' : IsPositiveRoot (respHam' (hopping L) p.1) E (remVar γ p.2) ν₀ := by
    rw [cleanNode_respHam]; exact hroot
  have hcap' : FieldCap (branchData' (hopping L) (1 / γ) E γ (fun _ => ν₀) p) V := by
    rw [hbD]; exact hcap
  obtain ⟨hP, -⟩ := be_prim (H0 := hopping L) (p := p) (ν := ν) (U := W)
    Anderson2D.Probe.realSym_hopping hγ le_rfl hri hroot' hcap' hρV hCd hA hbrW
    (fun q hq => hUr q (hWU hq)) (fun q hq x => (hstep q (hWU hq)).2 x)
    (fun q hq j hj => by
      refine ⟨(hder q (hWU hq) j hj).1, fun a b => ?_⟩
      simp only [hbD]
      exact (hder q (hWU hq) j hj).2 a b)
  exact ⟨hP, fun q hq x => (hstep q (hWU hq)).2 x⟩

/-! ### Derivative caps on an open set -/

/-- A continuous linear map of norm at most one keeps a cap. -/
private theorem cleanNode_cap_clm {E' F' G' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G']
    {U : Set E'} (hU : IsOpen U) {f : E' → F'} {T : ℝ} (hf : branchStep_cap U f T)
    (L : F' →L[ℝ] G') (hL : ‖L‖ ≤ 1) : branchStep_cap U (fun q => L (f q)) T := by
  obtain ⟨hT, hfc, hfb⟩ := hf
  refine ⟨hT, L.contDiff.comp_contDiffOn hfc, fun q hq j hj => ?_⟩
  have hca : ContDiffAt ℝ 3 f q := hfc.contDiffAt (hU.mem_nhds hq)
  refine (L.norm_iteratedFDeriv_comp_left hca (by exact_mod_cast hj)).trans ?_
  exact (mul_le_mul hL (hfb q hq j hj) (norm_nonneg _) zero_le_one).trans_eq (one_mul T)

private theorem cleanNode_cap_add {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {U : Set E'} (hU : IsOpen U) {f g : E' → F'}
    {T₁ T₂ : ℝ} (hf : branchStep_cap U f T₁) (hg : branchStep_cap U g T₂) :
    branchStep_cap U (fun q => f q + g q) (T₁ + T₂) := by
  refine ⟨add_nonneg hf.1 hg.1, hf.2.1.add hg.2.1, fun q hq j hj => ?_⟩
  have h1 : ContDiffAt ℝ j f q :=
    (hf.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  have h2 : ContDiffAt ℝ j g q :=
    (hg.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  have e : (fun q => f q + g q) = f + g := by
    funext x
    rfl
  rw [e, iteratedFDeriv_add_apply h1 h2]
  exact (norm_add_le _ _).trans (add_le_add (hf.2.2 q hq j hj) (hg.2.2 q hq j hj))

private theorem cleanNode_cap_sum {E' F' ι : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {U : Set E'} (hU : IsOpen U) (s : Finset ι)
    {f : ι → E' → F'} {T : ℝ} (hf : ∀ i ∈ s, branchStep_cap U (f i) T) :
    branchStep_cap U (fun q => ∑ i ∈ s, f i q) (s.card * T) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using be_cap_const (U := U) (c := (0 : F')) (T := 0) (by simp)
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have h3 := cleanNode_cap_add hU h1 h2
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine be_cap_mono h3 (le_of_eq ?_)
    push_cast
    ring

/-- The derivatives of order `≤ 3` of `t ↦ t⁻¹` on `[δ, ∞)` are at most `6δ⁻⁴`. -/
private theorem cleanNode_inv_derivs {δ t : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : δ ≤ t) {i : ℕ}
    (hi : i ≤ 3) :
    ‖iteratedFDerivWithin ℝ i (fun t : ℝ => t⁻¹) (Set.Ici δ) t‖ ≤ 6 * δ⁻¹ ^ 4 := by
  have ht0 : 0 < t := lt_of_lt_of_le hδ ht
  have hca : ContDiffAt ℝ i (fun t : ℝ => t⁻¹) t := contDiffAt_inv ℝ ht0.ne'
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Ici δ) hca ht,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate]
  have e : (fun t : ℝ => t⁻¹) = Inv.inv := by
    funext x
    rfl
  rw [e, iter_deriv_inv (𝕜 := ℝ) i t, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, Real.norm_natCast, Real.norm_eq_abs, abs_of_pos (zpow_pos ht0 _)]
  have hf : (i.factorial : ℝ) ≤ 6 := by
    have : i.factorial ≤ (3 : ℕ).factorial := Nat.factorial_le hi
    exact_mod_cast this.trans (by decide)
  have hz : t ^ (-1 - i : ℤ) ≤ δ⁻¹ ^ 4 := by
    have e' : t ^ (-1 - i : ℤ) = (t ^ (i + 1))⁻¹ := by
      rw [show (-1 - i : ℤ) = -((i + 1 : ℕ) : ℤ) by push_cast; ring, _root_.zpow_neg,
        zpow_natCast]
    rw [e']
    have h1 : δ ^ (i + 1) ≤ t ^ (i + 1) := pow_le_pow_left₀ hδ.le ht _
    have h2 : (t ^ (i + 1))⁻¹ ≤ (δ ^ (i + 1))⁻¹ := inv_anti₀ (by positivity) h1
    have h3 : (δ ^ (i + 1))⁻¹ = δ⁻¹ ^ (i + 1) := by rw [inv_pow]
    have h4 : δ⁻¹ ^ (i + 1) ≤ δ⁻¹ ^ 4 :=
      pow_le_pow_right₀ (one_le_inv_iff₀.mpr ⟨hδ, hδ1⟩) (by omega)
    linarith
  exact mul_le_mul hf hz (zpow_pos ht0 _).le (by norm_num)

/-- The cap of the inverse of a real function bounded below by `δ ∈ (0, 1]`. -/
private theorem cleanNode_cap_inv {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {U : Set E'} (hU : IsOpen U) {f : E' → ℝ} {T δ : ℝ} (hf : branchStep_cap U f T)
    (hT : 1 ≤ T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hlow : ∀ q ∈ U, δ ≤ f q) :
    branchStep_cap U (fun q => (f q)⁻¹) (36 * T ^ 3 * δ⁻¹ ^ 4) := by
  have hne : ∀ q ∈ U, f q ≠ 0 := fun q hq => (lt_of_lt_of_le hδ (hlow q hq)).ne'
  have hc : ContDiffOn ℝ 3 (fun q => (f q)⁻¹) U := hf.2.1.inv hne
  refine ⟨by positivity, hc, fun q hq j hj => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen j hU hq]
  have hg : ContDiffOn ℝ 3 (fun t : ℝ => t⁻¹) (Set.Ici δ) := fun t ht =>
    (contDiffAt_inv ℝ (lt_of_lt_of_le hδ ht).ne').contDiffWithinAt
  have hst : Set.MapsTo f U (Set.Ici δ) := fun q hq => hlow q hq
  have h := norm_iteratedFDerivWithin_comp_le (g := fun t : ℝ => t⁻¹) (f := f) (n := j) (s := U)
    (t := Set.Ici δ) (x := q) (N := 3) hg hf.2.1 (by exact_mod_cast hj) (uniqueDiffOn_Ici δ)
    hU.uniqueDiffOn hst hq (C := 6 * δ⁻¹ ^ 4) (D := T)
    (fun i hi => cleanNode_inv_derivs hδ hδ1 (hlow q hq) (hi.trans hj))
    (fun i hi1 hij => by
      rw [iteratedFDerivWithin_of_isOpen i hU hq]
      refine (hf.2.2 q hq i (hij.trans hj)).trans ?_
      exact le_self_pow₀ hT (by omega))
  refine h.trans ?_
  have hfac : (j.factorial : ℝ) ≤ 6 := by
    have : j.factorial ≤ (3 : ℕ).factorial := Nat.factorial_le hj
    exact_mod_cast this.trans (by decide)
  have hTj : T ^ j ≤ T ^ 3 := pow_le_pow_right₀ hT hj
  have hC0 : 0 ≤ 6 * δ⁻¹ ^ 4 := by positivity
  calc (j.factorial : ℝ) * (6 * δ⁻¹ ^ 4) * T ^ j ≤ 6 * (6 * δ⁻¹ ^ 4) * T ^ 3 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hfac hC0) hTj (by positivity) (by positivity)
    _ = 36 * T ^ 3 * δ⁻¹ ^ 4 := by ring

/-- A cap of a function gives smoothness and the derivative bounds of any function equal to it. -/
private theorem cleanNode_out {f g : (Site l → ℝ) × ℝ → ℂ} {W : Set ((Site l → ℝ) × ℝ)}
    {K B : ℝ} (hf : branchStep_cap W f K) (hfg : ∀ q, g q = f q) (hK : K ≤ B) :
    ContDiffOn ℝ 3 g W ∧ ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j g q‖ ≤ B := by
  obtain rfl : g = f := funext hfg
  exact ⟨hf.2.1, fun q hq j hj => (hf.2.2 q hq j (Finset.mem_Icc.mp hj).2).trans hK⟩

/-- Derivative bounds of a real function pass to its complex value. -/
private theorem cleanNode_cast {g : (Site l → ℝ) × ℝ → ℝ} {W : Set ((Site l → ℝ) × ℝ)}
    (hW : IsOpen W) (hg : ContDiffOn ℝ 3 g W) {B : ℝ}
    (hB : ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j g q‖ ≤ B) :
    ContDiffOn ℝ 3 (fun q => (g q : ℂ)) W ∧
      ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j (fun q => (g q : ℂ)) q‖ ≤ B := by
  have e : (fun q => (g q : ℂ)) = Complex.ofRealLI ∘ g := by
    funext x
    rfl
  refine ⟨Complex.ofRealCLM.contDiff.comp_contDiffOn hg, fun q hq j hj => ?_⟩
  rw [e, LinearIsometry.norm_iteratedFDeriv_comp_left Complex.ofRealLI
    (hg.contDiffAt (hW.mem_nhds hq)) (by exact_mod_cast (Finset.mem_Icc.mp hj).2)]
  exact hB q hq j hj

/-! ### The observables of the edge data along the branch -/

private theorem cleanNode_obsQ (E u γ : ℝ) {Y : ℝ} (hY : Y ≠ 0) (q : (Site l → ℝ) × ℝ)
    (ν : Site l → ℂ) :
    analyticQ (clData E u γ Y q ν).G (clData E u γ Y q ν).β =
      analyticQ (baseData (hopping l) E γ Y q ν).G (baseData (hopping l) E γ Y q ν).β := by
  rw [cleanNode_base, cleanNode_Qedge hY, cleanNode_Qlib hY]

/-- `𝒫^♮` depends on `β` and `G` only. -/
private theorem cleanNode_pNat_congr {d d' : RespData l} (hβ : d.β = d'.β) (hG : d.G = d'.G) :
    pNat d = pNat d' := by
  ext a b
  simp only [pNat, of_apply, hβ, hG]

private theorem cleanNode_obsP (E u γ Y : ℝ) (q : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    pNat (clData E u γ Y q ν) = pNat (baseData (hopping l) E γ Y q ν) :=
  cleanNode_pNat_congr (by rw [cleanNode_base, cleanNode_beta, cleanNode_betaLib])
    (by rw [cleanNode_base, cleanNode_G, cleanNode_GLib])

/-- `𝒬` of the edge data is that of the unscaled base data. -/
private theorem cleanNode_Qd (E u γ : ℝ) {Y : ℝ} (hY : 0 < Y)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (q : (Site l → ℝ) × ℝ) :
    (clData E u γ Y q (ν q)).Qd = baseExpand_Q (hopping l) E γ ν q := by
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  ext a b
  have h1 : (clData E u γ Y q (ν q)).Qd a b = ((clData E u γ Y q (ν q)).β : ℂ) *
      (clData E u γ Y q (ν q)).G a b ^ 2 *
      (((ν q b).im / Y / ((ν q a).im / Y) : ℝ) : ℂ) := by
    simp only [RespData.Qd, Matrix.of_apply, cleanNode_y]
  rw [h1]
  simp only [clData, baseExpand_Q, baseBranch_G, cleanNode_respHam, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [div_div_div_cancel_right₀ hY.ne', div_eq_mul_inv]
  push_cast
  field_simp

/-- The radius `V^{−A₁}/C₁` lies in the branch ball. -/
private theorem cleanNode_radius {V aρ A₁ C₁ Ca : ℝ} (hV : 1 ≤ V) (hCa : 0 < Ca)
    (hC₁ : 1000 * Ca ≤ C₁) (hA₁ : 18 + aρ ≤ A₁) :
    1 / C₁ * V ^ (-A₁) ≤ 1 / (1000 * Ca) * V ^ (-18 : ℝ) * V ^ (-aρ) := by
  have hV0 : 0 < V := by linarith
  rw [mul_assoc, ← Real.rpow_add hV0]
  exact mul_le_mul (one_div_le_one_div_of_le (by positivity) hC₁)
    (Real.rpow_le_rpow_of_exponent_le hV (by linarith)) (Real.rpow_nonneg hV0.le _)
    (by positivity)

/-! ### The four statements -/

/-- §17.3 at a node: under the node conditions the continuation step from `ν₀` is a branch on its
step ball with the inverse cap `C_a = 4/min(1, c)` and polynomial size, `1/2 ≤ y ≤ 2`, and
`U_s/2 ≼ 𝓛⁻¹ ≼ 2U_s`. -/
theorem edgeNode_branch (c C Ab B₀ aρ : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hB₀ : 40 < B₀) (haρ : 19 ≤ aρ) :
    ∃ u₁ : ℝ, ∀ u γ 𝔟 : ℝ, u₁ ≤ u →
    ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ), EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ), 0 ≤ p.2 → p.2 ≤ Real.log u →
    comparisonNode_margin E u γ c m p ν₀ →
    let V := (L : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    let Ca := 4 / min 1 c
    let U : Set ((Site L → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| <
      1 / (1000 * Ca) * V ^ (-18 : ℝ) * ρ}
    let ν : (Site L → ℝ) × ℝ → Site L → ℂ := fun q => (contStep E γ ρ q ν₀).getD 0
    let d := clData E u γ m.im p ν₀
    let d0 := clData E u γ m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    BranchState E γ m.im (4 * B₀ + 10) Ca u ν U p ∧ ν p = ν₀ ∧
      (∀ q ∈ U, (contStep E γ ρ q ν₀).isSome) ∧ (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) ∧
      LoewnerLe ((1 / 2 : ℝ) • refU d0.Lap c₀ p.2) (offConstInv d.Lap) ∧
      LoewnerLe (offConstInv d.Lap) ((2 : ℝ) • refU d0.Lap c₀ p.2) := by
  obtain ⟨uN, hN2, -, hN⟩ := cleanNode_node c C Ab B₀ hc hC hB₀
  obtain ⟨uU, -, hU⟩ := cleanNode_Us c C Ab B₀ hc hC
  obtain ⟨Cd, A, uP, -, -, hP⟩ := cleanNode_prim c C Ab B₀ aρ hc hC hB₀ haρ
  refine ⟨max uN (max uU uP), fun u γ 𝔟 hu L _ E m h p ν₀ hs0 hsT hmar => ?_⟩
  intro V ρ Ca U ν d d0 c₀
  have huN : uN ≤ u := le_trans (le_max_left _ _) hu
  have huU : uU ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu
  have huP : uP ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hu
  obtain ⟨⟨hγ, -, hcY, -, -, -, -⟩, hroot, -, -, hinvd, hps, hyb⟩ :=
    hN u γ 𝔟 huN L E m h p ν₀ hs0 hsT hmar
  obtain ⟨hbranch, hpU, hνp, hstep, -⟩ := hP u γ 𝔟 huP L E m h p ν₀ hs0 hsT hmar
  have hu1 : 1 < u := by linarith
  have hu0 : 0 < u := by linarith
  have hY0 : 0 < m.im := lt_of_lt_of_le hc hcY
  have hcl : branchCl E γ m.im ν p = Anderson2D.Evol.clData E γ m.im p ν₀ := by
    have h1 : ν p = ν₀ := hνp
    unfold branchCl
    rw [h1]
  have hy : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2 := fun x => by
    have e : d.y x = (ν₀ x).im / m.im := cleanNode_y E u γ m.im p ν₀ x
    rw [e]
    constructor <;> linarith [(hyb x).1, (hyb x).2]
  obtain ⟨hUT, hU0, hUP, hUdet, -⟩ := hU u γ 𝔟 huU L E m h p.2 hs0 hsT
  obtain ⟨hlT, hlP⟩ := cleanNode_lapFacts (u := u) hu0 hγ hY0 hroot
  unfold comparisonNode_margin at hmar
  obtain ⟨-, -, -, hlo, hhi⟩ := hmar
  obtain ⟨-, -, hKlo, hKhi⟩ := cleanNode_nlap hUT hU0 hUP hUdet hlT hlP hlo hhi
  refine ⟨⟨hγ, hY0, hu1, hbranch, hpU, by rw [hcl]; exact hinvd, by rw [hcl]; exact hps⟩, hνp,
    fun q hq => ?_, hy, hKlo, hKhi⟩
  rw [hstep q hq]
  rfl

/-- §17.3 at a node: the step succeeds on the ball `‖Z′ − Z‖_∞ + |s′ − s| < V^{−A₁}/C₁`, `V = L²`,
and the entries of `ν/Y`, `Q`, `𝓛⁻¹` and `𝒫^♮` are `C³` there with derivatives at most
`C₁V^{A₁}`. -/
theorem edgeNode_caps (c C Ab B₀ aρ : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hB₀ : 40 < B₀) (haρ : 19 ≤ aρ) :
    ∃ C₁ A₁ u₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ ∀ u γ 𝔟 : ℝ, u₁ ≤ u →
    ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ), EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ), 0 ≤ p.2 → p.2 ≤ Real.log u →
    comparisonNode_margin E u γ c m p ν₀ →
    let V := (L : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    let W : Set ((Site L → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C₁ * V ^ (-A₁)}
    (∀ q ∈ W, (contStep E γ ρ q ν₀).isSome) ∧
      ∀ X : RespData L → Matrix (Site L) (Site L) ℂ,
      (X ∈ comparisonNode_obs (l := L) ∨ X = fun d => pNat d) → ∀ a b : Site L,
        ContDiffOn ℝ 3 (fun q => comparisonNode_fn E u γ m.im ρ X ν₀ q a b) W ∧
        ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3,
          ‖iteratedFDeriv ℝ j (fun q' => comparisonNode_fn E u γ m.im ρ X ν₀ q' a b) q‖ ≤
            C₁ * V ^ A₁ := by
  obtain ⟨Cd, A, uP, hCd, hA, hP⟩ := cleanNode_prim c C Ab B₀ aρ hc hC hB₀ haρ
  obtain ⟨uN, hN2, -, hN⟩ := cleanNode_node c C Ab B₀ hc hC hB₀
  obtain ⟨uU, -, hU⟩ := cleanNode_Us c C Ab B₀ hc hC
  obtain ⟨Ck, hCk, hk⟩ := offConstInv_caps
  have hm1 : 0 < min 1 c := lt_min one_pos hc
  have hCa0 : 0 < 4 / min 1 c := by positivity
  set K0 := Cd + 16 with hK0
  have hK00 : 0 < K0 := by positivity
  set C₁ := 1000 * (4 / min 1 c) + 5248000 * K0 ^ 6 + 128 * K0 ^ 3 + 8 / c * K0 +
    Ck * 524800 ^ 3 * 10 ^ 4 * K0 ^ 18 + 1 with hC₁
  set A₁ := 63 + 18 * A + aρ with hA₁
  have n1 : 0 ≤ 1000 * (4 / min 1 c) := by positivity
  have n2 : 0 ≤ 5248000 * K0 ^ 6 := by positivity
  have n3 : 0 ≤ 128 * K0 ^ 3 := by positivity
  have n4 : 0 ≤ 8 / c * K0 := by positivity
  have n5 : 0 ≤ Ck * 524800 ^ 3 * 10 ^ 4 * K0 ^ 18 := by positivity
  have hC₁a : 1000 * (4 / min 1 c) ≤ C₁ := by rw [hC₁]; linarith
  have hC₁b : 5248000 * K0 ^ 6 ≤ C₁ := by rw [hC₁]; linarith
  have hC₁c : 128 * K0 ^ 3 ≤ C₁ := by rw [hC₁]; linarith
  have hC₁d : 8 / c * K0 ≤ C₁ := by rw [hC₁]; linarith
  have hC₁e : Ck * 524800 ^ 3 * 10 ^ 4 * K0 ^ 18 ≤ C₁ := by rw [hC₁]; linarith
  have hC₁1 : 1 ≤ C₁ := by rw [hC₁]; linarith
  have hC₁0 : 0 < C₁ := by linarith
  refine ⟨C₁, A₁, max uN (max uU uP), hC₁1, by rw [hA₁]; linarith,
    fun u γ 𝔟 hu L _ E m h p ν₀ hs0 hsT hmar => ?_⟩
  intro V ρ W
  have huN : uN ≤ u := le_trans (le_max_left _ _) hu
  have huU : uU ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu
  have huP : uP ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hu
  obtain ⟨⟨hγ, hγ1, hcY, hYV, huV, -, -⟩, hroot, -, -, -, -, -⟩ :=
    hN u γ 𝔟 huN L E m h p ν₀ hs0 hsT hmar
  obtain ⟨-, -, hνp, hstep, -, -, -, hball⟩ := hP u γ 𝔟 huP L E m h p ν₀ hs0 hsT hmar
  have hu2 : 2 ≤ u := hN2.trans huN
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hY0 : 0 < m.im := lt_of_lt_of_le hc hcY
  have hV1 : 1 ≤ V := hu1.trans huV
  have hV0 : 0 < V := by linarith
  set ν : (Site L → ℝ) × ℝ → Site L → ℂ := fun q => (contStep E γ ρ q ν₀).getD 0 with hν
  set r := 1 / C₁ * V ^ (-A₁) with hr
  have hr0 : 0 < r := by positivity
  have hrR : r ≤ 1 / (1000 * (4 / min 1 c)) * V ^ (-18 : ℝ) * ρ :=
    cleanNode_radius hV1 hCa0 hC₁a (by rw [hA₁]; linarith)
  obtain ⟨hPr, -⟩ := hball r hrR
  have hWo : IsOpen W := (be_W p r).1
  have hWc : Convex ℝ W := (be_W p r).2.1
  have hpW : p ∈ W := by
    change ‖p.1 - p.1‖ + |p.2 - p.2| < r
    simp [hr0]
  set T := K0 * V ^ (A + 2) with hT
  have hT1 : 1 ≤ T := hPr.one_le_T
  have hVA : ∀ x : ℝ, x ≤ A₁ → V ^ x ≤ V ^ A₁ := fun x hx =>
    Real.rpow_le_rpow_of_exponent_le hV1 hx
  have hTpow : ∀ n : ℕ, T ^ n = K0 ^ n * V ^ ((A + 2) * n) := fun n => by
    rw [hT, mul_pow, ← Real.rpow_mul_natCast hV0.le]
  have hVA0 : 0 ≤ V ^ A₁ := Real.rpow_nonneg hV0.le _
  have hcapT3 : ∀ k : ℝ, 0 ≤ k → k * K0 ^ 3 ≤ C₁ → k * T ^ 3 ≤ C₁ * V ^ A₁ := by
    intro k hk0 hkC
    rw [hTpow 3, ← mul_assoc]
    refine mul_le_mul hkC (hVA _ ?_) (Real.rpow_nonneg hV0.le _) hC₁0.le
    rw [hA₁]; push_cast; linarith
  have hfn : ∀ (X : RespData L → Matrix (Site L) (Site L) ℂ) (q),
      comparisonNode_fn E u γ m.im ρ X ν₀ q = X (clData E u γ m.im q (ν q)) := fun _ _ => rfl
  let Good := fun (X : RespData L → Matrix (Site L) (Site L) ℂ) (a b : Site L) =>
    ContDiffOn ℝ 3 (fun q => comparisonNode_fn E u γ m.im ρ X ν₀ q a b) W ∧
      ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3,
        ‖iteratedFDeriv ℝ j (fun q' => comparisonNode_fn E u γ m.im ρ X ν₀ q' a b) q‖ ≤
          C₁ * V ^ A₁
  -- `ν/Y`
  have hfield : ∀ a b, Good (fun d => diagonal d.ν) a b := by
    intro a b
    have hYinv : ‖((m.im⁻¹ : ℝ) : ℂ)‖ ≤ 1 / c := by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hY0.le), one_div]
      exact inv_anti₀ hc hcY
    have hbound : 8 * (1 / c) * T ≤ C₁ * V ^ A₁ := by
      have e : 8 * (1 / c) * T = (8 / c * K0) * V ^ (A + 2) := by rw [hT]; ring
      rw [e]
      exact mul_le_mul hC₁d (hVA _ (by rw [hA₁]; linarith)) (Real.rpow_nonneg hV0.le _) hC₁0.le
    by_cases hab : a = b
    · subst hab
      refine cleanNode_out (be_cap_mul hWo (be_cap_const (U := W) hYinv) (hPr.cap_nu a))
        (fun q => ?_) hbound
      rw [hfn]
      have e : (clData E u γ m.im q (ν q)).ν a = ν q a / (m.im : ℂ) := by simp only [clData]
      rw [diagonal_apply_eq, e, Complex.ofReal_inv, div_eq_inv_mul]
    · have h0 : branchStep_cap W (fun _ : (Site L → ℝ) × ℝ => (0 : ℂ)) (8 * (1 / c) * T) :=
        be_cap_const (by rw [norm_zero]; positivity)
      refine cleanNode_out h0 (fun q => ?_) hbound
      rw [hfn, diagonal_apply_ne _ hab]
  -- `Q`
  have hQ : ∀ a b, Good (fun d => analyticQ d.G d.β) a b := by
    intro a b
    refine cleanNode_out (be_obs_Q hPr hY0 a b) (fun q => ?_) (hcapT3 64 (by norm_num) ?_)
    · rw [hfn, cleanNode_obsQ E u γ hY0.ne']
    · exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hC₁c
  -- `𝒫^♮`
  have hPn : ∀ a b, Good (fun d => pNat d) a b := by
    intro a b
    refine cleanNode_out (be_obs_pNat hPr hY0 a b) (fun q => ?_) (hcapT3 128 (by norm_num) hC₁c)
    rw [hfn, cleanNode_obsP]
  -- `𝓛⁻¹`
  have hK : ∀ a b, Good (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) a b := by
    set F : (Site L → ℝ) × ℝ → Matrix (Site L) (Site L) ℝ :=
      fun q => (clData E u γ m.im q (ν q)).Lap with hF
    have hγY : γ * m.im ≤ V ^ 2 := by
      have h1 : γ * m.im ≤ 1 * V := mul_le_mul hγ1 hYV hY0.le zero_le_one
      rw [one_mul] at h1
      exact h1.trans (le_self_pow₀ hV1 two_ne_zero)
    have hcoef : ‖(1 / (γ * u) : ℝ)‖ ≤ V := by
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : 1 / (γ * u) ≤ u / γ := by
        rw [div_le_div_iff₀ (mul_pos hγ hu0) hγ, one_mul]
        have h2 : 1 ≤ u * u := one_le_mul_of_one_le_of_one_le hu1 hu1
        calc γ = γ * 1 := (mul_one γ).symm
          _ ≤ γ * (u * u) := mul_le_mul_of_nonneg_left h2 hγ.le
          _ = u * (γ * u) := by ring
      exact h1.trans (cleanNode_size hu2 h).2.2.2.2
    have hFcap : ∀ a b, branchStep_cap W (fun q => F q a b) (524800 * V ^ 3 * T ^ 6) := by
      intro a b
      have h1 := be_cap_mul hWo (be_cap_const (U := W) hcoef)
        (be_cap_lap hPr hγ hY0 hγY a b)
      have e : (fun q => F q a b) = fun q => 1 / (γ * u) *
          (baseData (hopping L) E γ m.im q (ν q)).Lap a b := by
        funext q
        simp only [hF, cleanNode_base, cleanNode_lap_scale hu0 hγ hY0, Matrix.smul_apply,
          smul_eq_mul]
      rw [e]
      exact be_cap_mono h1 (le_of_eq (by ring))
    have hFp : F p = (clData E u γ m.im p ν₀).Lap := by
      have h1 : ν p = ν₀ := hνp
      simp only [hF, h1]
    obtain ⟨hUT, hU0, hUP, hUdet, hUb⟩ := hU u γ 𝔟 huU L E m h p.2 hs0 hsT
    obtain ⟨hlT, hlP⟩ := cleanNode_lapFacts (u := u) hu0 hγ hY0 hroot
    have hmar' := hmar
    unfold comparisonNode_margin at hmar'
    obtain ⟨-, -, -, hlo, hhi⟩ := hmar'
    obtain ⟨hLdet, hKnn, -, hKhi⟩ := cleanNode_nlap hUT hU0 hUP hUdet hlT hlP hlo hhi
    obtain ⟨hKinv, -, -, -, -, hKT⟩ := cleanNode_K hlT hlP hLdet
    have hcard : (Fintype.card (Site L) : ℝ) = V := tsEvent_card
    have hV2 : 1 ≤ V ^ 2 := one_le_pow₀ hV1
    have hKp : ∀ a b, |(F p + (constProj : Matrix (Site L) (Site L) ℝ))⁻¹ a b| ≤ 5 * V ^ 2 := by
      intro a b
      rw [hFp, hKinv, Matrix.add_apply]
      have h4 : LoewnerLe (offConstInv (clData E u γ m.im p ν₀).Lap) ((4 * V ^ 2) • 1) := by
        refine cleanNode_le_trans hKhi fun f => ?_
        have h1 := hUb f
        rw [cleanNode_form_smul] at h1 ⊢
        rw [cleanNode_form_smul]
        calc 2 * (f ⬝ᵥ (refU _ _ p.2 *ᵥ f)) ≤ 2 * (2 * V ^ 2 * (f ⬝ᵥ (1 *ᵥ f))) :=
              mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ = 4 * V ^ 2 * (f ⬝ᵥ (1 *ᵥ f)) := by ring
      have h5 := cleanNode_entry hKT hKnn h4 a b
      have h6 : |(constProj : Matrix (Site L) (Site L) ℝ) a b| ≤ 1 := by
        simp only [constProj, of_apply, abs_inv, Nat.abs_cast]
        exact inv_le_one_of_one_le₀ (by rw [hcard]; exact hV1)
      calc _ ≤ |offConstInv (clData E u γ m.im p ν₀).Lap a b| +
            |(constProj : Matrix (Site L) (Site L) ℝ) a b| := abs_add_le _ _
        _ ≤ 4 * V ^ 2 + 1 := add_le_add h5 h6
        _ ≤ 5 * V ^ 2 := by linarith
    have hsmall : (Fintype.card (Site L) : ℝ) ^ 2 * (5 * V ^ 2) *
        (524800 * V ^ 3 * T ^ 6 * r) ≤ 1 / 2 := by
      have e : (Fintype.card (Site L) : ℝ) ^ 2 * (5 * V ^ 2) * (524800 * V ^ 3 * T ^ 6 * r) =
          (2624000 * K0 ^ 6 * (1 / C₁)) *
            (V ^ (7 : ℝ) * V ^ ((A + 2) * (6 : ℕ)) * V ^ (-A₁)) := by
        have h7 : V ^ (7 : ℝ) = V ^ 7 := by
          rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [hcard, hTpow 6, hr, h7]
        ring
      have h1 : V ^ (7 : ℝ) * V ^ ((A + 2) * (6 : ℕ)) * V ^ (-A₁) ≤ 1 := by
        rw [← Real.rpow_add hV0, ← Real.rpow_add hV0]
        refine Real.rpow_le_one_of_one_le_of_nonpos hV1 ?_
        rw [hA₁]; push_cast; linarith
      have h2 : 2624000 * K0 ^ 6 * (1 / C₁) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ hC₁0 (by norm_num)]
        linarith
      rw [e]
      exact (mul_le_mul h2 h1 (by positivity) (by norm_num)).trans (by norm_num)
    have hFc : ∀ a b, ContDiffOn ℝ 3 (fun q => F q a b) W := fun a b => (hFcap a b).2.1
    have hpert := be_Kpert (F := F) (W := W) (p := p) (K₁ := 524800 * V ^ 3 * T ^ 6)
      (K := 5 * V ^ 2) (r := r) hWo hWc hpW hFc
      (fun q hq a b => (hFcap a b).2.2 q hq 1 (by norm_num))
      (fun q hq => ((be_W p r).2.2 q).trans (le_of_lt hq)) (by rw [hFp]; exact hLdet) hKp hsmall
    have hinvW : ∀ q ∈ W, ∀ a b, |(F q + (constProj : Matrix (Site L) (Site L) ℝ))⁻¹ a b| ≤
        10 * V ^ 3 := fun q hq a b => by
      refine ((hpert q hq).2 a b).trans (le_of_eq ?_)
      rw [hcard]; ring
    have hK₁ : 1 ≤ 524800 * V ^ 3 * T ^ 6 := by
      have h1 : 1 ≤ V ^ 3 := one_le_pow₀ hV1
      have h2 : 1 ≤ T ^ 6 := one_le_pow₀ hT1
      nlinarith
    have hK₂ : 1 ≤ 10 * V ^ 3 := by
      have h1 : 1 ≤ V ^ 3 := one_le_pow₀ hV1
      linarith
    have hkc := hk L F W (524800 * V ^ 3 * T ^ 6) (10 * V ^ 3) hWo hFc
      (fun q hq => (hpert q hq).1) hK₁ hK₂
      (fun q hq j hj a b => (hFcap a b).2.2 q hq j (Finset.mem_Icc.mp hj).2) hinvW
    have hcapK : Ck * (Fintype.card (Site L) : ℝ) ^ 6 * (524800 * V ^ 3 * T ^ 6) ^ 3 *
        (10 * V ^ 3) ^ 4 ≤ C₁ * V ^ A₁ := by
      have e : Ck * (Fintype.card (Site L) : ℝ) ^ 6 * (524800 * V ^ 3 * T ^ 6) ^ 3 *
          (10 * V ^ 3) ^ 4 = (Ck * 524800 ^ 3 * 10 ^ 4 * K0 ^ 18) *
            (V ^ (27 : ℝ) * V ^ ((A + 2) * (18 : ℕ))) := by
        have h27 : V ^ (27 : ℝ) = V ^ 27 := by
          rw [show (27 : ℝ) = ((27 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have h18 : (T ^ 6) ^ 3 = K0 ^ 18 * V ^ ((A + 2) * (18 : ℕ)) := by
          rw [← pow_mul]; exact hTpow 18
        rw [hcard, h27, mul_pow (524800 * V ^ 3), h18]
        ring
      rw [e, ← Real.rpow_add hV0]
      refine mul_le_mul hC₁e (hVA _ ?_) (Real.rpow_nonneg hV0.le _) hC₁0.le
      rw [hA₁]; push_cast; linarith
    intro a b
    obtain ⟨h5, h6⟩ := hkc a b
    have h7 := cleanNode_cast hWo h5 (fun q hq j hj => (h6 q hq j hj).trans hcapK)
    have e : (fun q => comparisonNode_fn E u γ m.im ρ
        (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) ν₀ q a b) =
          fun q => ((offConstInv (F q) a b : ℝ) : ℂ) := by
      funext q
      rw [hfn, map_apply]
    change ContDiffOn ℝ 3 (fun q => comparisonNode_fn E u γ m.im ρ
        (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) ν₀ q a b) W ∧
      ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j (fun q' => comparisonNode_fn E u γ m.im ρ
        (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) ν₀ q' a b) q‖ ≤ C₁ * V ^ A₁
    rw [e]
    exact h7
  refine ⟨fun q hq => ?_, fun X hX a b => ?_⟩
  · rw [hstep q (lt_of_lt_of_le hq hrR)]
    rfl
  · rcases hX with hX | rfl
    · simp only [comparisonNode_obs, Set.mem_insert_iff, Set.mem_singleton_iff] at hX
      rcases hX with rfl | rfl | rfl
      · exact hfield a b
      · exact hQ a b
      · exact hK a b
    · exact hPn a b

/-- §17.4 at a node: the entries of `diag(𝒬^j1)`, `1 ≤ j < j_max`, are `C³` on a step ball with
second derivatives at most `C₁V^{A₁}`, `V = L²`. -/
theorem edgeNode_powCaps (c C Ab B₀ aρ : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hB₀ : 40 < B₀) (haρ : 19 ≤ aρ) (jmax : ℕ) :
    ∃ C₁ A₁ u₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ ∀ u γ 𝔟 : ℝ, u₁ ≤ u →
    ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ), EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ), 0 ≤ p.2 → p.2 ≤ Real.log u →
    comparisonNode_margin E u γ c m p ν₀ →
    let V := (L : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    let W : Set ((Site L → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C₁ * V ^ (-A₁)}
    ∀ X ∈ cleanObs (l := L) jmax, ∀ a b : Site L,
      ContDiffOn ℝ 3 (fun q => comparisonNode_fn E u γ m.im ρ X ν₀ q a b) W ∧
      ‖iteratedFDeriv ℝ 2 (fun q => comparisonNode_fn E u γ m.im ρ X ν₀ q a b) p‖ ≤
        C₁ * V ^ A₁ := by
  obtain ⟨Cd, A, uP, hCd, hA, hP⟩ := cleanNode_prim c C Ab B₀ aρ hc hC hB₀ haρ
  obtain ⟨uN, hN2, -, hN⟩ := cleanNode_node c C Ab B₀ hc hC hB₀
  have hm1 : 0 < min 1 c := lt_min one_pos hc
  have hCa0 : 0 < 4 / min 1 c := by positivity
  set K0 := Cd + 16 with hK0
  have hK00 : 0 < K0 := by positivity
  have hK01 : 1 ≤ K0 := by rw [hK0]; linarith
  set C₁ := 1000 * (4 / min 1 c) + 128 * K0 ^ 3 + (18874368 * K0 ^ 9) ^ jmax + 1 with hC₁
  set A₁ := 24 + aρ + 3 * A + (9 * A + 19) * jmax with hA₁
  have n1 : 0 ≤ 1000 * (4 / min 1 c) := by positivity
  have n3 : 0 ≤ 128 * K0 ^ 3 := by positivity
  have n4 : 0 ≤ (18874368 * K0 ^ 9) ^ jmax := by positivity
  have hC₁a : 1000 * (4 / min 1 c) ≤ C₁ := by rw [hC₁]; linarith
  have hC₁c : 128 * K0 ^ 3 ≤ C₁ := by rw [hC₁]; linarith
  have hC₁d : (18874368 * K0 ^ 9) ^ jmax ≤ C₁ := by rw [hC₁]; linarith
  have hC₁1 : 1 ≤ C₁ := by rw [hC₁]; linarith
  have hC₁0 : 0 < C₁ := by linarith
  have hjm : 0 ≤ (9 * A + 19) * (jmax : ℝ) := by positivity
  refine ⟨C₁, A₁, max uN uP, hC₁1, by rw [hA₁]; linarith,
    fun u γ 𝔟 hu L _ E m h p ν₀ hs0 hsT hmar => ?_⟩
  intro V ρ W X hX a b
  have huN : uN ≤ u := le_trans (le_max_left _ _) hu
  have huP : uP ≤ u := le_trans (le_max_right _ _) hu
  obtain ⟨⟨hγ, -, hcY, -, huV, -, -⟩, -, -, -, -, -, -⟩ :=
    hN u γ 𝔟 huN L E m h p ν₀ hs0 hsT hmar
  obtain ⟨-, -, -, -, -, -, -, hball⟩ := hP u γ 𝔟 huP L E m h p ν₀ hs0 hsT hmar
  have hu2 : 2 ≤ u := hN2.trans huN
  have hu1 : 1 ≤ u := by linarith
  have hY0 : 0 < m.im := lt_of_lt_of_le hc hcY
  have hV1 : 1 ≤ V := hu1.trans huV
  have hV0 : 0 < V := by linarith
  set ν : (Site L → ℝ) × ℝ → Site L → ℂ := fun q => (contStep E γ ρ q ν₀).getD 0 with hν
  set r := 1 / C₁ * V ^ (-A₁) with hr
  have hr0 : 0 < r := by positivity
  have hrR : r ≤ 1 / (1000 * (4 / min 1 c)) * V ^ (-18 : ℝ) * ρ :=
    cleanNode_radius hV1 hCa0 hC₁a (by rw [hA₁]; linarith)
  obtain ⟨hPr, -⟩ := hball r hrR
  have hWo : IsOpen W := (be_W p r).1
  have hpW : p ∈ W := by
    change ‖p.1 - p.1‖ + |p.2 - p.2| < r
    simp [hr0]
  set T := K0 * V ^ (A + 2) with hT
  have hT1 : 1 ≤ T := hPr.one_le_T
  have hVA : ∀ x : ℝ, x ≤ A₁ → V ^ x ≤ V ^ A₁ := fun x hx =>
    Real.rpow_le_rpow_of_exponent_le hV1 hx
  have hTpow : ∀ n : ℕ, T ^ n = K0 ^ n * V ^ ((A + 2) * n) := fun n => by
    rw [hT, mul_pow, ← Real.rpow_mul_natCast hV0.le]
  have hVA0 : 0 ≤ V ^ A₁ := Real.rpow_nonneg hV0.le _
  have hfn : ∀ (X : RespData L → Matrix (Site L) (Site L) ℂ) (q),
      comparisonNode_fn E u γ m.im ρ X ν₀ q = X (clData E u γ m.im q (ν q)) := fun _ _ => rfl
  -- smoothness and all derivative bounds give the statement
  have hconc : ∀ (f : (Site L → ℝ) × ℝ → ℂ), ContDiffOn ℝ 3 f W →
      (∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j f q‖ ≤ C₁ * V ^ A₁) →
      ContDiffOn ℝ 3 f W ∧ ‖iteratedFDeriv ℝ 2 f p‖ ≤ C₁ * V ^ A₁ :=
    fun f h1 h2 => ⟨h1, h2 p hpW 2 (by simp)⟩
  have hcapT3 : ∀ k : ℝ, 0 ≤ k → k * K0 ^ 3 ≤ C₁ → k * T ^ 3 ≤ C₁ * V ^ A₁ := by
    intro k hk0 hkC
    rw [hTpow 3, ← mul_assoc]
    refine mul_le_mul hkC (hVA _ ?_) (Real.rpow_nonneg hV0.le _) hC₁0.le
    rw [hA₁]; push_cast; linarith
  simp only [cleanObs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_range] at hX
  rcases hX with (rfl | rfl) | ⟨j, hj, rfl⟩
  · have h1 := cleanNode_out (g := fun q => comparisonNode_fn E u γ m.im ρ
        (fun d => analyticQ d.G d.β) ν₀ q a b) (be_obs_Q hPr hY0 a b)
      (fun q => by rw [hfn, cleanNode_obsQ E u γ hY0.ne'])
      (hcapT3 64 (by norm_num)
        (le_trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hC₁c))
    exact hconc _ h1.1 h1.2
  · have h1 := cleanNode_out (g := fun q => comparisonNode_fn E u γ m.im ρ
        pNat ν₀ q a b) (be_obs_pNat hPr hY0 a b)
      (fun q => by rw [hfn, cleanNode_obsP]) (hcapT3 128 (by norm_num) hC₁c)
    exact hconc _ h1.1 h1.2
  -- the powers of `𝒬`
  have hjj : j + 1 ≤ jmax := by omega
  have cim : ∀ x, branchStep_cap W (fun q => (ν q x).im) T := fun x => by
    refine cleanNode_cap_clm hWo (hPr.cap_nu x) Complex.imCLM
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_)
    rw [Complex.imCLM_apply, Real.norm_eq_abs, one_mul]
    exact Complex.abs_im_le_norm z
  have crec : ∀ x, branchStep_cap W (fun q => ((ν q x).im)⁻¹) (576 * T ^ 5) := fun x => by
    have hδ : 0 < (2 * V)⁻¹ := by positivity
    have hδ1 : (2 * V)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h1 := cleanNode_cap_inv hWo (cim x) hT1 hδ hδ1 (fun q hq => (hPr.field q hq x).2)
    refine be_cap_mono h1 ?_
    rw [inv_inv]
    have h4 : (2 * V) ^ 4 ≤ 16 * T ^ 2 := by
      have e : (2 * V) ^ 4 = 16 * (V ^ 2) ^ 2 := by ring
      have : (V ^ 2) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hPr.sq_le 2
      rw [e]
      linarith
    calc 36 * T ^ 3 * (2 * V) ^ 4 ≤ 36 * T ^ 3 * (16 * T ^ 2) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 576 * T ^ 5 := by ring
  have hofReal : ‖Complex.ofRealCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      rw [Complex.ofRealCLM_apply, Complex.norm_real, one_mul]
  have cβ : branchStep_cap W (fun q => ((remVar γ q.2 : ℝ) : ℂ)) T :=
    cleanNode_cap_clm hWo hPr.cap_beta Complex.ofRealCLM hofReal
  have cQ : ∀ a b, branchStep_cap W (fun q => baseExpand_Q (hopping L) E γ ν q a b)
      (2359296 * T ^ 9) := fun a b => by
    have hy := be_cap_mul hWo (cim b) (crec a)
    have hyc : branchStep_cap W (fun q => (((ν q b).im * ((ν q a).im)⁻¹ : ℝ) : ℂ))
        (8 * T * (576 * T ^ 5)) := cleanNode_cap_clm hWo hy Complex.ofRealCLM hofReal
    have h1 := be_cap_mul hWo (be_cap_mul hWo cβ (be_cap_mul hWo (hPr.cap_G a b)
      (hPr.cap_G a b))) hyc
    have h2 := be_cap_mono h1 (show _ ≤ 2359296 * T ^ 9 from le_of_eq (by ring))
    exact h2
  have cpow : ∀ (k : ℕ) (x : Site L), branchStep_cap W
      (fun q => ((baseExpand_Q (hopping L) E γ ν q) ^ k *ᵥ (fun _ => (1 : ℂ))) x)
      ((8 * (Fintype.card (Site L) : ℝ) * (2359296 * T ^ 9)) ^ k) := by
    intro k
    induction k with
    | zero =>
      intro x
      simp only [pow_zero, Matrix.one_mulVec]
      exact be_cap_const (by simp)
    | succ k ih =>
      intro x
      have e : (fun q => ((baseExpand_Q (hopping L) E γ ν q) ^ (k + 1) *ᵥ (fun _ => (1 : ℂ))) x)
          = fun q => ∑ b, baseExpand_Q (hopping L) E γ ν q x b *
            ((baseExpand_Q (hopping L) E γ ν q) ^ k *ᵥ (fun _ => (1 : ℂ))) b := by
        funext q
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        simp only [mulVec, dotProduct]
      have hs := cleanNode_cap_sum hWo Finset.univ (f := fun b q =>
          baseExpand_Q (hopping L) E γ ν q x b *
            ((baseExpand_Q (hopping L) E γ ν q) ^ k *ᵥ (fun _ => (1 : ℂ))) b)
        (T := 8 * (2359296 * T ^ 9) *
          (8 * (Fintype.card (Site L) : ℝ) * (2359296 * T ^ 9)) ^ k)
        (fun b _ => be_cap_mul hWo (cQ x b) (ih b))
      rw [e]
      refine be_cap_mono hs (le_of_eq ?_)
      rw [Finset.card_univ, pow_succ]
      ring
  have hbound : (8 * (Fintype.card (Site L) : ℝ) * (2359296 * T ^ 9)) ^ (j + 1) ≤
      C₁ * V ^ A₁ := by
    have hcard : (Fintype.card (Site L) : ℝ) = V := tsEvent_card
    have e : 8 * V * (2359296 * T ^ 9) = (18874368 * K0 ^ 9) * V ^ ((A + 2) * (9 : ℕ) + 1) := by
      rw [hTpow 9, Real.rpow_add hV0, Real.rpow_one]
      ring
    have h1 : 1 ≤ 8 * V * (2359296 * T ^ 9) := by
      have : 1 ≤ T ^ 9 := one_le_pow₀ hT1
      nlinarith
    rw [hcard]
    refine (pow_le_pow_right₀ h1 hjj).trans ?_
    rw [e, mul_pow, ← Real.rpow_mul_natCast hV0.le]
    refine mul_le_mul hC₁d (hVA _ ?_) (Real.rpow_nonneg hV0.le _) hC₁0.le
    rw [hA₁]; push_cast
    have : 0 ≤ (jmax : ℝ) := Nat.cast_nonneg _
    nlinarith
  by_cases hab : a = b
  · subst hab
    have h1 := cleanNode_out (g := fun q => comparisonNode_fn E u γ m.im ρ
        (fun d => diagonal (d.Qd ^ (j + 1) *ᵥ fun _ => 1)) ν₀ q a a) (cpow (j + 1) a)
      (fun q => by rw [hfn, diagonal_apply_eq, cleanNode_Qd E u γ hY0]) hbound
    exact hconc _ h1.1 h1.2
  · have h0 : branchStep_cap W (fun _ : (Site L → ℝ) × ℝ => (0 : ℂ)) (C₁ * V ^ A₁) :=
      be_cap_const (by rw [norm_zero]; positivity)
    have h1 := cleanNode_out (g := fun q => comparisonNode_fn E u γ m.im ρ
        (fun d => diagonal (d.Qd ^ (j + 1) *ᵥ fun _ => 1)) ν₀ q a b) h0
      (fun q => by rw [hfn, diagonal_apply_ne _ hab]) le_rfl
    exact hconc _ h1.1 h1.2

/-- §17.3 at a node: the fourth-moment ratios against a barrier `b ≥ b₋` with `|b^{(j)}| ≤ C_b b`
are `C³` on the step ball with derivatives at most `C₁V^{A₁}`, `V = L²`. The barrier of `J₀ ≤ b` in
the units of §17.2 is `b/(γu)` in the units of the ratio. -/
theorem edgeNode_ratioCaps (c C Ab B₀ aρ bm CB : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hB₀ : 40 < B₀) (haρ : 19 ≤ aρ) (hbm : 0 < bm) (hCB : 0 ≤ CB) :
    ∃ C₁ A₁ u₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ ∀ u γ 𝔟 : ℝ, u₁ ≤ u →
    ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ), EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ b : ℝ → ℝ, ContDiff ℝ 3 b → (∀ s, bm ≤ b s) →
    (∀ s, ∀ j ∈ Finset.Icc 1 3, |iteratedDeriv j b s| ≤ CB * b s) →
    ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ), 0 ≤ p.2 → p.2 ≤ Real.log u →
    comparisonNode_margin E u γ c m p ν₀ →
    let V := (L : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    let W : Set ((Site L → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C₁ * V ^ (-A₁)}
    let F := tsCompareSteps_ratio E γ m.im ρ (fun s => b s / (γ * u)) ν₀
    ∀ a b' : Site L, ContDiffOn ℝ 3 (fun q => F q a b') W ∧
      ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3,
        ‖iteratedFDeriv ℝ j (fun q' => F q' a b') q‖ ≤ C₁ * V ^ A₁ := by
  obtain ⟨Cd, A, uP, hCd, hA, hP⟩ := cleanNode_prim c C Ab B₀ aρ hc hC hB₀ haρ
  obtain ⟨uN, hN2, -, hN⟩ := cleanNode_node c C Ab B₀ hc hC hB₀
  obtain ⟨Cf, hCf, hXc⟩ := fourthX_caps
  have hm1 : 0 < min 1 c := lt_min one_pos hc
  have hCa0 : 0 < 4 / min 1 c := by positivity
  set K0 := Cd + 16 with hK0
  have hK00 : 0 < K0 := by positivity
  set M4 := 65 + 10 / c with hM4
  have hM40 : 0 < M4 := by positivity
  set C₁ := 1000 * (4 / min 1 c) + 3 * Cf * (1 + CB) ^ 3 * M4 ^ 6 / (bm * c ^ 3) * K0 ^ 18 + 1
    with hC₁
  set A₁ := 40 + 18 * A + aρ with hA₁
  have n1 : 0 ≤ 1000 * (4 / min 1 c) := by positivity
  have n2 : 0 ≤ 3 * Cf * (1 + CB) ^ 3 * M4 ^ 6 / (bm * c ^ 3) * K0 ^ 18 := by positivity
  have hC₁a : 1000 * (4 / min 1 c) ≤ C₁ := by rw [hC₁]; linarith
  have hC₁b : 3 * Cf * (1 + CB) ^ 3 * M4 ^ 6 / (bm * c ^ 3) * K0 ^ 18 ≤ C₁ := by
    rw [hC₁]; linarith
  have hC₁1 : 1 ≤ C₁ := by rw [hC₁]; linarith
  have hC₁0 : 0 < C₁ := by linarith
  refine ⟨C₁, A₁, max uN uP, hC₁1, by rw [hA₁]; linarith,
    fun u γ 𝔟 hu L _ E m h b hb hblo hbd p ν₀ hs0 hsT hmar => ?_⟩
  intro V ρ W F a b'
  have huN : uN ≤ u := le_trans (le_max_left _ _) hu
  have huP : uP ≤ u := le_trans (le_max_right _ _) hu
  obtain ⟨⟨hγ, -, hcY, -, huV, -, -⟩, -, -, -, -, -, hyb⟩ :=
    hN u γ 𝔟 huN L E m h p ν₀ hs0 hsT hmar
  obtain ⟨-, -, -, -, -, hρc, hUr, hball⟩ := hP u γ 𝔟 huP L E m h p ν₀ hs0 hsT hmar
  have hu2 : 2 ≤ u := hN2.trans huN
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hY0 : 0 < m.im := lt_of_lt_of_le hc hcY
  have hV1 : 1 ≤ V := hu1.trans huV
  have hV0 : 0 < V := by linarith
  set ν : (Site L → ℝ) × ℝ → Site L → ℂ := fun q => (contStep E γ ρ q ν₀).getD 0 with hν
  set r := 1 / C₁ * V ^ (-A₁) with hr
  have hr0 : 0 < r := by positivity
  have hrR : r ≤ 1 / (1000 * (4 / min 1 c)) * V ^ (-18 : ℝ) * ρ :=
    cleanNode_radius hV1 hCa0 hC₁a (by rw [hA₁]; linarith)
  obtain ⟨hPr, hstepW⟩ := hball r hrR
  have hWo : IsOpen W := (be_W p r).1
  set T := K0 * V ^ (A + 2) with hT
  have hT1 : 1 ≤ T := hPr.one_le_T
  have hVT : V ≤ T := (le_self_pow₀ hV1 two_ne_zero).trans hPr.sq_le
  have hTpow : ∀ n : ℕ, T ^ n = K0 ^ n * V ^ ((A + 2) * n) := fun n => by
    rw [hT, mul_pow, ← Real.rpow_mul_natCast hV0.le]
  have hVA0 : 0 ≤ C₁ * V ^ A₁ := mul_nonneg hC₁0.le (Real.rpow_nonneg hV0.le _)
  by_cases hab : a = b'
  swap
  · have e : (fun q => F q a b') = fun _ => 0 := by
      funext q
      simp only [F, tsCompareSteps_ratio, diagonal_apply_ne _ hab]
    rw [e]
    refine ⟨contDiffOn_const, fun q _ j hj => ?_⟩
    rw [iteratedFDeriv_const_of_ne (by have := (Finset.mem_Icc.1 hj).1; omega), Pi.zero_apply,
      norm_zero]
    exact hVA0
  subst hab
  set B : ℝ → ℝ := fun s => b s / (γ * u) with hBdef
  have hγu : 0 < γ * u := mul_pos hγ hu0
  have hγu1 : γ * u ≤ 1 := h.base.2.1
  have hB : ContDiff ℝ 3 B := hb.div_const _
  have hBlo : ∀ s, bm ≤ B s := fun s => by
    refine (hblo s).trans ?_
    rw [hBdef, le_div_iff₀ hγu]
    exact mul_le_of_le_one_right (hbm.le.trans (hblo s)) hγu1
  have hBd : ∀ s, ∀ j ∈ Finset.Icc 1 3, |iteratedDeriv j B s| ≤ CB * B s := fun s j hj => by
    rw [hBdef, iteratedDeriv_div_const, abs_div, abs_of_pos hγu, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hbd s j hj) hγu.le
  set yf : (Site L → ℝ) × ℝ → ℂ := fun q => ν q a / (m.im : ℂ) with hyf
  set wf : (Site L → ℝ) × ℝ → Site L → ℂ := fun q k =>
    analyticQ (baseData (hopping L) E γ m.im q (ν q)).G
      (baseData (hopping L) E γ m.im q (ν q)).β k a with hwf
  set T4 := M4 * T ^ 3 with hT4
  set S := Real.log u + 1 with hS
  have hT3 : 1 ≤ T ^ 3 := one_le_pow₀ hT1
  have hTT3 : T ≤ T ^ 3 := le_self_pow₀ hT1 (by norm_num)
  have hc10 : 0 ≤ 10 / c := by positivity
  have hT41 : 1 ≤ T4 := by
    rw [hT4, hM4]
    exact one_le_mul_of_one_le_of_one_le (by linarith) hT3
  have h64 : 64 * T ^ 3 ≤ T4 := by
    rw [hT4, hM4]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hsmall : ∀ k : ℝ, k ≤ 10 → k / c * T ≤ T4 := fun k hk => by
    rw [hT4, hM4]
    refine mul_le_mul ?_ hTT3 (by positivity) (by positivity)
    exact (div_le_div_of_nonneg_right hk hc.le).trans (by linarith)
  have hYinv : ‖((m.im⁻¹ : ℝ) : ℂ)‖ ≤ 1 / c := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hY0.le), one_div]
    exact inv_anti₀ hc hcY
  have hycap : branchStep_cap W yf (8 * (1 / c) * T) := by
    have h1 := be_cap_mul hWo (be_cap_const (U := W) hYinv) (hPr.cap_nu a)
    have e : yf = fun q => ((m.im⁻¹ : ℝ) : ℂ) * ν q a := by
      funext q
      simp only [hyf]
      rw [Complex.ofReal_inv, div_eq_inv_mul]
    rw [e]
    exact h1
  have hwcap : ∀ k, branchStep_cap W (fun q => wf q k) (64 * T ^ 3) := fun k =>
    be_obs_Q hPr hY0 k a
  have hbounds : ∀ q ∈ W, 1 / 2 ≤ (yf q).im ∧ ‖yf q‖ ≤ T4 ∧ q.2 ≤ S ∧ (∀ k, ‖wf q k‖ ≤ T4) ∧
      ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j yf q‖ ≤ T4 ∧
        ∀ k, ‖iteratedFDeriv ℝ j (fun q' => wf q' k) q‖ ≤ T4 := by
    intro q hq
    refine ⟨?_, ?_, ?_, fun k => ?_, fun j hj => ⟨?_, fun k => ?_⟩⟩
    · have h1 := (Complex.abs_im_le_norm (ν q a - ν₀ a)).trans (hstepW q hq a)
      rw [Complex.sub_im, abs_le] at h1
      have h2 : 7 / 8 * m.im ≤ (ν₀ a).im := (le_div_iff₀ hY0).mp (hyb a).1
      have e : (yf q).im = (ν q a).im / m.im := by simp only [hyf, Complex.div_ofReal_im]
      rw [e, le_div_iff₀ hY0]
      linarith [h1.1]
    · have h1 : ‖ν q a‖ ≤ 2 * V := (hPr.field q hq a).1
      have h2 : ‖yf q‖ = ‖ν q a‖ / m.im := by
        simp only [hyf, norm_div, Complex.norm_real, Real.norm_of_nonneg hY0.le]
      rw [h2]
      refine le_trans (div_le_div₀ (by positivity) h1 hc hcY) ?_
      have h3 : 2 * V / c ≤ 2 / c * T := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by linarith) hc.le
      exact h3.trans (hsmall 2 (by norm_num))
    · have h1 : |q.2 - p.2| < 1 / 2 := hUr q (lt_of_lt_of_le hq hrR)
      have h2 := (abs_lt.mp h1).2
      rw [hS]
      linarith
    · have h1 := (hwcap k).2.2 q hq 0 (by norm_num)
      rw [norm_iteratedFDeriv_zero] at h1
      exact h1.trans h64
    · refine (hycap.2.2 q hq j (Finset.mem_Icc.mp hj).2).trans ?_
      have e : 8 * (1 / c) * T = 8 / c * T := by ring
      rw [e]
      exact hsmall 8 (by norm_num)
    · exact ((hwcap k).2.2 q hq j (Finset.mem_Icc.mp hj).2).trans h64
  obtain ⟨hXcd, hXcb⟩ := hXc L W wf yf B T4 S bm CB hWo hT41 hbm hCB hB hBlo hBd hycap.2.1
    (fun k => (hwcap k).2.1) hbounds
  set Xc : (Site L → ℝ) × ℝ → ℂ := fun q =>
    ((Real.exp q.2 * (∑ k, ‖wf q k‖ ^ 2) / (B q.2 * (yf q).im ^ 2) : ℝ) : ℂ) with hXcdef
  set cX : ℝ := 1 / (γ ^ 2 * m.im ^ 3) with hcX
  have hFeq : (fun q => F q a a) = cX • Xc := by
    funext q
    have hw : ∀ k, analyticQ (branchCl E γ m.im ν q).G (branchCl E γ m.im ν q).β k a =
        wf q k := fun k => by
      simp only [hwf, branchCl, cleanNode_base]
    have hy : (branchCl E γ m.im ν q).y a = (yf q).im := by
      simp only [hyf, branchCl, cleanNode_ylib, Complex.div_ofReal_im]
    have h1 : F q a a = (fourthX E γ m.im ν B a q : ℂ) := by
      simp only [F, tsCompareSteps_ratio, diagonal_apply_eq, hν, hBdef]
    have h2 : fourthX E γ m.im ν B a q =
        cX * (Real.exp q.2 * (∑ k, ‖wf q k‖ ^ 2) / (B q.2 * (yf q).im ^ 2)) := by
      rw [fourthX_eq E γ m.im hγ hY0 ν B a q]
      simp only [hw, hy, hcX]
      ring
    rw [h1, h2, Pi.smul_apply, hXcdef, Complex.real_smul, Complex.ofReal_mul]
  have hcX0 : 0 ≤ cX := by positivity
  have hcXV : cX ≤ V ^ 2 / c ^ 3 := by
    have hγi : 1 / γ ≤ V := by
      refine le_trans ?_ (cleanNode_size hu2 h).2.2.2.2
      exact div_le_div_of_nonneg_right hu1 hγ.le
    have e : cX = (1 / γ) ^ 2 / m.im ^ 3 := by
      rw [hcX]
      field_simp
    rw [e]
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hγi 2) (by positivity)
      (pow_le_pow_left₀ hc.le hcY 3)
  have hS3 : Real.exp S ≤ 3 * V := by
    have h3 : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    rw [hS, Real.exp_add, Real.exp_log hu0]
    calc u * Real.exp 1 ≤ V * 3 := mul_le_mul huV h3 (Real.exp_pos _).le hV0.le
      _ = 3 * V := by ring
  rw [hFeq]
  refine ⟨hXcd.const_smul cX, fun q hq j hj => ?_⟩
  have hj3 : j ≤ 3 := (Finset.mem_Icc.mp hj).2
  have hca : ContDiffAt ℝ j Xc q :=
    (hXcd.contDiffAt (hWo.mem_nhds hq)).of_le (by exact_mod_cast hj3)
  rw [iteratedFDeriv_const_smul_apply hca, norm_smul, Real.norm_of_nonneg hcX0]
  refine (mul_le_mul_of_nonneg_left (hXcb q hq j hj) hcX0).trans ?_
  rw [show (Fintype.card (Site L) : ℝ) = V from tsEvent_card]
  have hsize : cX * (Cf * (1 + CB) ^ 3 * Real.exp S / bm * V * T4 ^ 6) ≤
      (3 * Cf * (1 + CB) ^ 3 * M4 ^ 6 / (bm * c ^ 3) * K0 ^ 18) *
        (V ^ 4 * V ^ ((A + 2) * (18 : ℕ))) := by
    have hT46 : T4 ^ 6 = M4 ^ 6 * (K0 ^ 18 * V ^ ((A + 2) * (18 : ℕ))) := by
      rw [hT4, mul_pow, ← pow_mul]
      exact congrArg (M4 ^ 6 * ·) (hTpow 18)
    calc cX * (Cf * (1 + CB) ^ 3 * Real.exp S / bm * V * T4 ^ 6) ≤
          V ^ 2 / c ^ 3 * (Cf * (1 + CB) ^ 3 * (3 * V) / bm * V * T4 ^ 6) := by
          have h0 : 0 ≤ T4 ^ 6 := pow_nonneg (zero_le_one.trans hT41) 6
          exact mul_le_mul hcXV (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS3 (by positivity)) hbm.le)
            hV0.le) h0) (by positivity) (by positivity)
      _ = _ := by rw [hT46]; field_simp
  refine hsize.trans ?_
  have h4 : V ^ 4 = V ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h4, ← Real.rpow_add hV0]
  refine mul_le_mul hC₁b (Real.rpow_le_rpow_of_exponent_le hV1 ?_) (Real.rpow_nonneg hV0.le _)
    hC₁0.le
  rw [hA₁]; push_cast; linarith

end AndersonEdge
