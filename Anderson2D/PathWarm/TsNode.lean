module

public import Anderson2D.PathWarm.Free
public import Anderson2D.Stage.StartTests
public import Anderson2D.Evol.LateSmooth
public import Anderson2D.Evol.LatePrimitive
public import Anderson2D.Evol.ComparisonStep
public import Anderson2D.Evol.Passive
public import Anderson2D.Evol.PassiveTools
public import Anderson2D.Evol.Smooth
public import Anderson2D.Evol.Inverse
public import Anderson2D.Evol.TypicalImproveSteps

/-!
# The node frame of the transition run

The node lemmas of §19.2 for the trials of Proposition 15 [ts:clean] on the transition window
(19.1) [ts:range]: the continuation branch, the derivative caps and the drifts and brackets of
the tracked observables at a node.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-- The size frame of the node lemmas of §19.2: a size `𝔪^{1/3} ≤ 𝔪' ≤ 𝔪`, `|E| ≤ 4`, and a
free root `m` at `γ = 1/𝔪'` with (19.2) [ts:root] and the first two bounds of (19.3) [ts:freq]
at that size. -/
def TsNodeFrame (L : ℕ) [NeZero L] (𝔪 𝔪' E : ℝ) (m : ℂ) (c C : ℝ) : Prop :=
  𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪' ∧ 𝔪' ≤ 𝔪 ∧ |E| ≤ 4 ∧ FreeRoot L E (1 / 𝔪') m ∧
    TsRoot 𝔪' E m c C ∧ TsGapAux L 𝔪' E m c

/-- The node conditions of every trial of §19.2 at a state `p` and a root `ν₀`, size `𝔪`,
`c = min(1, c_g)`: `ν₀` is a positive root of (4.2), `‖ν/Y − m/Y‖_∞ ≤ 1/8` and
`‖Q − Q̄_s‖ ≤ c/8`. -/
def tsMargin (E 𝔪 cg : ℝ) (m : ℂ) (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ) : Prop :=
  let d := clData E (1 / 𝔪) m.im p ν₀
  let d0 := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
  IsPositiveRoot (respHam p.1) E (remVar (1 / 𝔪) p.2) ν₀ ∧
    supNorm (fun x => d.ν x - m / (m.im : ℂ)) ≤ 1 / 8 ∧
    OpNormLe (analyticQ d.G d.β - refQ (analyticQ d0.G d0.β) p.2) (min 1 cg / 8)

/-- The quantities every trial of §19.2 tracks: the field `ν/Y` and `Q = βG∘G`. -/
def tsNodeObs : Set (RespData l → Matrix (Site l) (Site l) ℂ) :=
  {fun d => diagonal d.ν, fun d => analyticQ d.G d.β}

/-! ### Operator bounds in counting coordinates -/

private theorem tsNode_l2_add (x y : Site l → ℂ) : Real.sqrt (∑ a, ‖x a + y a‖ ^ 2) ≤
      Real.sqrt (∑ a, ‖x a‖ ^ 2) + Real.sqrt (∑ a, ‖y a‖ ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 x : EuclideanSpace ℂ (Site l)) (WithLp.toLp 2 y)
  simpa [EuclideanSpace.norm_eq] using h

private theorem tsNode_op_sqrt {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (x : Site l → ℂ) :
    Real.sqrt (∑ a, ‖(M *ᵥ x) a‖ ^ 2) ≤ t * Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  rw [← Real.sqrt_sq ht, ← Real.sqrt_mul (sq_nonneg t)]
  exact Real.sqrt_le_sqrt (h x)

private theorem tsNode_op_of_sqrt {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (h : ∀ x : Site l → ℂ,
      Real.sqrt (∑ a, ‖(M *ᵥ x) a‖ ^ 2) ≤ t * Real.sqrt (∑ a, ‖x a‖ ^ 2)) :
    OpNormLe M t := by
  intro x
  have h0 : 0 ≤ ∑ a, ‖(M *ᵥ x) a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have h1 : 0 ≤ ∑ a, ‖x a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h x) 2
  rwa [mul_pow, Real.sq_sqrt h0, Real.sq_sqrt h1] at h2

/-- Perturbation of `(I − A)⁻¹` in operator norm. -/
private theorem tsNode_inv_perturb {A B : Matrix (Site l) (Site l) ℂ} {a t : ℝ} (ha : 0 ≤ a)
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
    have s1 := tsNode_op_sqrt ha hAi ((1 - A) *ᵥ x)
    rw [← e2, e1] at s1
    have s2 := tsNode_l2_add u w
    have s3 : Real.sqrt (∑ i, ‖w i‖ ^ 2) ≤ t * Real.sqrt (∑ i, ‖x i‖ ^ 2) := tsNode_op_sqrt ht hBA x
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
  refine ⟨hunit, tsNode_op_of_sqrt fun y => ?_⟩
  have k := key ((1 - B)⁻¹ *ᵥ y)
  rw [mulVec_mulVec, mul_nonsing_inv _ hunit, one_mulVec] at k
  rw [div_mul_eq_mul_div, le_div_iff₀ h1]
  linarith

private theorem tsNode_op_mono {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (h : OpNormLe M s) : OpNormLe M t := by
  intro x
  refine (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun a _ => sq_nonneg _))

/-! ### The projections `Π`, `Π₀` and the quadratic form order -/

private theorem tsNode_card_ne : (Fintype.card (Site l) : ℝ) ≠ 0 := by
  simp [Fintype.card_prod, ZMod.card, NeZero.ne l]

private theorem tsNode_PP : (constProj : Matrix (Site l) (Site l) ℝ) * constProj = constProj := by
  ext a b
  have := tsNode_card_ne (l := l)
  simp only [constProj, Matrix.mul_apply, of_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp

private theorem tsNode_PT : (constProj : Matrix (Site l) (Site l) ℝ)ᵀ = constProj := by
  ext a b; rfl

private theorem tsNode_offT : (offConst : Matrix (Site l) (Site l) ℝ)ᵀ = offConst := by
  rw [offConst, transpose_sub, transpose_one, tsNode_PT]

private theorem tsNode_Poff : (constProj : Matrix (Site l) (Site l) ℝ) * offConst = 0 := by
  rw [offConst, Matrix.mul_sub, Matrix.mul_one, tsNode_PP, sub_self]

private theorem tsNode_PX {X : Matrix (Site l) (Site l) ℝ} (hX : Xᵀ = X) (hXP : X * constProj = 0) :
    constProj * X = 0 := by
  have h := congrArg transpose hXP
  rwa [transpose_mul, hX, tsNode_PT, transpose_zero] at h

/-- `K = X⁻¹` on the range of `Π₀` for symmetric `X` with `XΠ = 0` and `X + Π` invertible. -/
private theorem tsNode_K {X : Matrix (Site l) (Site l) ℝ} (hX : Xᵀ = X) (hXP : X * constProj = 0)
    (hdet : IsUnit (X + constProj).det) :
    (X + constProj)⁻¹ = offConstInv X + constProj ∧ offConstInv X * constProj = 0 ∧
      constProj * offConstInv X = 0 ∧ X * offConstInv X = offConst ∧
      offConstInv X * X = offConst ∧ (offConstInv X)ᵀ = offConstInv X := by
  have hPX := tsNode_PX hX hXP
  have h1 : (X + constProj) * constProj = constProj := by
    rw [Matrix.add_mul, hXP, zero_add, tsNode_PP]
  have h2 : (X + constProj)⁻¹ * constProj = constProj := by
    have h := congrArg ((X + constProj)⁻¹ * ·) h1
    simp only [← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul] at h
    exact h.symm
  have hT : ((X + constProj)⁻¹)ᵀ = (X + constProj)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_add, hX, tsNode_PT]
  have h3 : constProj * (X + constProj)⁻¹ = constProj := by
    have h := congrArg transpose h2
    rwa [transpose_mul, tsNode_PT, hT] at h
  have hKP : offConstInv X * constProj = 0 := by
    rw [offConstInv, Matrix.sub_mul, h2, tsNode_PP, sub_self]
  have hPK : constProj * offConstInv X = 0 := by
    rw [offConstInv, Matrix.mul_sub, h3, tsNode_PP, sub_self]
  have hKT : (offConstInv X)ᵀ = offConstInv X := by
    rw [offConstInv, transpose_sub, hT, tsNode_PT]
  have hXK : X * offConstInv X = offConst := by
    have h := mul_nonsing_inv _ hdet
    rw [Matrix.add_mul, h3] at h
    rw [offConstInv, Matrix.mul_sub, hXP, sub_zero, offConst, ← h]
    abel
  refine ⟨by rw [offConstInv, sub_add_cancel], hKP, hPK, hXK, ?_, hKT⟩
  have h := congrArg transpose hXK
  rwa [transpose_mul, hKT, hX, tsNode_offT] at h

private theorem tsNode_offInv_eq {X Y : Matrix (Site l) (Site l) ℝ}
    (h : (X + constProj) * (Y + constProj) = 1) :
    offConstInv X = Y ∧ IsUnit (X + constProj).det := by
  refine ⟨?_, isUnit_det_of_right_inverse h⟩
  rw [offConstInv, inv_eq_right_inv h, add_sub_cancel_right]

private theorem tsNode_offInv_smul {X : Matrix (Site l) (Site l) ℝ} (hX : Xᵀ = X)
    (hXP : X * constProj = 0) (hdet : IsUnit (X + constProj).det) {t : ℝ} (ht : t ≠ 0) :
    offConstInv (t • X) = t⁻¹ • offConstInv X ∧ IsUnit (t • X + constProj).det := by
  obtain ⟨-, hKP, hPK, hXK, -, -⟩ := tsNode_K hX hXP hdet
  refine tsNode_offInv_eq ?_
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.smul_mul, Matrix.mul_smul, hXK, hXP, hPK, tsNode_PP, mul_inv_cancel₀ ht,
    one_smul, smul_zero, smul_zero, add_zero, zero_add, offConst, sub_add_cancel]

private theorem tsNode_offInv_offInv {X : Matrix (Site l) (Site l) ℝ} (hX : Xᵀ = X)
    (hXP : X * constProj = 0) (hdet : IsUnit (X + constProj).det) :
    offConstInv (offConstInv X) = X ∧ IsUnit (offConstInv X + constProj).det := by
  obtain ⟨-, hKP, hPK, -, hKX, -⟩ := tsNode_K hX hXP hdet
  refine tsNode_offInv_eq ?_
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hKX, hKP, hPX_zero, tsNode_PP, offConst,
    add_zero, zero_add, sub_add_cancel]
  where hPX_zero : constProj * X = 0 := tsNode_PX hX hXP

private theorem tsNode_dot_symm {M : Matrix (Site l) (Site l) ℝ} (hM : Mᵀ = M) (u v : Site l → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]

private theorem tsNode_dot_conj (S M : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ) :
    f ⬝ᵥ ((Sᵀ * M * S) *ᵥ f) = (S *ᵥ f) ⬝ᵥ (M *ᵥ (S *ᵥ f)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private theorem tsNode_cs {A : Matrix (Site l) (Site l) ℝ} (hA : Aᵀ = A) (hA0 : LoewnerLe 0 A)
    (u v : Site l → ℝ) : (u ⬝ᵥ (A *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ (A *ᵥ u)) * (v ⬝ᵥ (A *ᵥ v)) := by
  have h0 : ∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (A *ᵥ f) := fun f => by
    have := hA0 f
    rwa [Matrix.zero_mulVec, dotProduct_zero] at this
  have hq : ∀ t : ℝ, 0 ≤ v ⬝ᵥ (A *ᵥ v) * (t * t) + 2 * (u ⬝ᵥ (A *ᵥ v)) * t +
      u ⬝ᵥ (A *ᵥ u) := fun t => by
    have h := h0 (u + t • v)
    rw [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, tsNode_dot_symm hA v u] at h
    simp only [smul_eq_mul] at h
    nlinarith
  have := discrim_le_zero hq
  rw [discrim] at this
  nlinarith

private theorem tsNode_null {A : Matrix (Site l) (Site l) ℝ} (hA : Aᵀ = A) (hA0 : LoewnerLe 0 A)
    (v : Site l → ℝ) (hv : v ⬝ᵥ (A *ᵥ v) = 0) : A *ᵥ v = 0 := by
  have h := tsNode_cs hA hA0 (A *ᵥ v) v
  rw [hv, mul_zero] at h
  have h0 : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = 0 := by
    have h2 := sq_nonneg ((A *ᵥ v) ⬝ᵥ (A *ᵥ v))
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h h2)
  exact dotProduct_self_eq_zero.mp h0

private theorem tsNode_det_of_le {A B : Matrix (Site l) (Site l) ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B)
    (hA0 : LoewnerLe 0 A) (hBP : B * constProj = 0)
    (hdet : IsUnit (A + constProj).det) (hAB : LoewnerLe A B) : IsUnit (B + constProj).det := by
  refine isUnit_iff_ne_zero.mpr fun h0 => ?_
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr h0
  have hPB : constProj * B = 0 := tsNode_PX hB hBP
  have hPv : constProj *ᵥ v = 0 := by
    have h := congrArg (constProj *ᵥ ·) hv
    simp only [mulVec_mulVec, Matrix.mul_add, hPB, tsNode_PP, zero_add, mulVec_zero] at h
    exact h
  have hBv : B *ᵥ v = 0 := by
    rw [add_mulVec, hPv, add_zero] at hv
    exact hv
  have hAv : v ⬝ᵥ (A *ᵥ v) = 0 := by
    refine le_antisymm ?_ ?_
    · have := hAB v
      rwa [hBv, dotProduct_zero] at this
    · have := hA0 v
      rwa [Matrix.zero_mulVec, dotProduct_zero] at this
  have hav : (A + constProj) *ᵥ v = 0 := by
    rw [add_mulVec, tsNode_null hA hA0 v hAv, hPv, add_zero]
  exact hv0 (eq_zero_of_mulVec_eq_zero hdet.ne_zero hav)

private theorem tsNode_off_nonneg : LoewnerLe 0 (offConst : Matrix (Site l) (Site l) ℝ) := by
  intro f
  have h := tsNode_dot_conj offConst 1 f
  rw [tsNode_offT, Matrix.mul_one] at h
  have e : (offConst : Matrix (Site l) (Site l) ℝ) * offConst = offConst := by
    conv_lhs => arg 1; rw [offConst]
    rw [Matrix.sub_mul, Matrix.one_mul, tsNode_Poff, sub_zero]
  rw [e] at h
  rw [Matrix.zero_mulVec, dotProduct_zero, h, Matrix.one_mulVec]
  exact Finset.sum_nonneg fun a _ => mul_self_nonneg _

private theorem tsNode_le_trans {A B C : Matrix (Site l) (Site l) ℝ} (h1 : LoewnerLe A B)
    (h2 : LoewnerLe B C) : LoewnerLe A C := fun f => (h1 f).trans (h2 f)

private theorem tsNode_form_smul (t : ℝ) (A : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ) :
    f ⬝ᵥ ((t • A) *ᵥ f) = t * (f ⬝ᵥ (A *ᵥ f)) := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

private theorem tsNode_form_add (A B : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ) :
    f ⬝ᵥ ((A + B) *ᵥ f) = f ⬝ᵥ (A *ᵥ f) + f ⬝ᵥ (B *ᵥ f) := by
  rw [add_mulVec, dotProduct_add]

private theorem tsNode_smul_mono {A : Matrix (Site l) (Site l) ℝ} (hA : LoewnerLe 0 A) {s t : ℝ}
    (hst : s ≤ t) : LoewnerLe (s • A) (t • A) := by
  intro f
  have h := hA f
  rw [Matrix.zero_mulVec, dotProduct_zero] at h
  rw [tsNode_form_smul, tsNode_form_smul]
  exact mul_le_mul_of_nonneg_right hst h

private theorem tsNode_smul_le {A B : Matrix (Site l) (Site l) ℝ} (h : LoewnerLe A B) {t : ℝ}
    (ht : 0 ≤ t) : LoewnerLe (t • A) (t • B) := by
  intro f
  rw [tsNode_form_smul, tsNode_form_smul]
  exact mul_le_mul_of_nonneg_left (h f) ht

/-! ### Circulant matrices of a real symbol -/

private theorem tsNode_phase_add (k x y : Site l) :
    phase l k (x + y) = phase l k x * phase l k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

private theorem tsNode_phase_neg (k x : Site l) : phase l k (-x) = starRingEnd ℂ (phase l k x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, AddChar.map_neg_eq_conj, map_mul]

private theorem tsNode_phase_negk (k x : Site l) : phase l (-k) x = phase l k (-x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, neg_mul]

private theorem tsNode_phase_comm (k x : Site l) : phase l k x = phase l x k := by
  simp only [phase, mul_comm]

private theorem tsNode_phase_zero (x : Site l) : phase l 0 x = 1 := by
  simp [phase]

private theorem tsNode_phase_norm (k x : Site l) : ‖phase l k x‖ = 1 := by
  simp [phase, ZMod.stdAddChar_apply]

private theorem tsNode_orth (k k' : Site l) :
    ∑ x : Site l, phase l k x * starRingEnd ℂ (phase l k' x) =
      if k = k' then (l : ℂ) ^ 2 else 0 := by
  have h : ∀ x, phase l k x * starRingEnd ℂ (phase l k' x) = phase l (k - k') x := by
    intro x
    calc phase l k x * starRingEnd ℂ (phase l k' x) = phase l k x * phase l (-k') x := by
          rw [tsNode_phase_negk, tsNode_phase_neg]
      _ = phase l x (k + -k') := by
          rw [tsNode_phase_comm k, tsNode_phase_comm (-k'), tsNode_phase_add]
      _ = phase l (k - k') x := by rw [← sub_eq_add_neg, tsNode_phase_comm]
  simp only [h, phase_sum, sub_eq_zero]

private theorem tsNode_ker_sub (σ : Site l → ℝ) (a b : Site l) : inverse_ker σ (a - b) =
      ((l : ℂ) ^ 2)⁻¹ * ∑ k, (σ k : ℂ) * (phase l k a * starRingEnd ℂ (phase l k b)) := by
  simp only [inverse_ker, sub_eq_add_neg, tsNode_phase_add, tsNode_phase_neg]

private theorem tsNode_ker_neg (σ : Site l → ℝ) (x : Site l) :
    inverse_ker σ (-x) = starRingEnd ℂ (inverse_ker σ x) := by
  simp only [inverse_ker, map_mul, map_sum, map_inv₀, map_pow, map_natCast, Complex.conj_ofReal,
    tsNode_phase_neg]

private theorem tsNode_ker_real (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (x : Site l) :
    ((inverse_ker σ x).re : ℂ) = inverse_ker σ x := by
  have h : starRingEnd ℂ (inverse_ker σ x) = inverse_ker σ x := by
    rw [← tsNode_ker_neg]
    simp only [inverse_ker]
    congr 1
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by simp [hσ, tsNode_phase_negk]
  exact Complex.conj_eq_iff_re.mp h

private theorem tsNode_circ_mul (σ τ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k)
    (hτ : ∀ k, τ (-k) = τ k) : inverse_circ σ * inverse_circ τ = inverse_circ (σ * τ) := by
  have hστ : ∀ k, (σ * τ) (-k) = (σ * τ) k := fun k => by simp [hσ, hτ]
  have hL : ((l : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  ext a c
  apply Complex.ofReal_injective
  rw [Matrix.mul_apply]
  push_cast
  simp only [inverse_circ, of_apply, tsNode_ker_real σ hσ, tsNode_ker_real τ hτ,
    tsNode_ker_real _ hστ]
  simp only [tsNode_ker_sub]
  have key : ∀ b : Site l,
      (((l : ℂ) ^ 2)⁻¹ * ∑ k, (σ k : ℂ) * (phase l k a * starRingEnd ℂ (phase l k b))) *
        (((l : ℂ) ^ 2)⁻¹ * ∑ j, (τ j : ℂ) * (phase l j b * starRingEnd ℂ (phase l j c))) =
      ((l : ℂ) ^ 2)⁻¹ ^ 2 * ∑ k, ∑ j, (σ k : ℂ) * (τ j : ℂ) * phase l k a *
        starRingEnd ℂ (phase l j c) * (phase l j b * starRingEnd ℂ (phase l k b)) := by
    intro b
    rw [show ∀ u v w : ℂ, u * v * (u * w) = u ^ 2 * (v * w) from fun u v w => by ring,
      Finset.sum_mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [key]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have e : ∀ k, ∑ b, ∑ j, (σ k : ℂ) * (τ j : ℂ) * phase l k a * starRingEnd ℂ (phase l j c) *
      (phase l j b * starRingEnd ℂ (phase l k b)) =
      (l : ℂ) ^ 2 * (((σ * τ) k : ℂ) * (phase l k a * starRingEnd ℂ (phase l k c))) := by
    intro k
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, tsNode_orth, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Pi.mul_apply]
    push_cast
    ring
  simp only [e, ← Finset.mul_sum]
  field_simp

private theorem tsNode_circ_one : inverse_circ (fun _ : Site l => (1 : ℝ)) = 1 := by
  ext a b
  have hL : ((l : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  simp only [inverse_circ, inverse_ker, of_apply, Complex.ofReal_one, one_mul]
  rw [show (∑ k : Site l, phase l k (a - b)) = ∑ k, phase l (a - b) k from
    Finset.sum_congr rfl fun k _ => tsNode_phase_comm _ _, phase_sum]
  by_cases h : a = b
  · subst h
    simp [hL]
  · rw [ite_eq_right (sub_ne_zero.mpr h), one_apply_ne h]
    simp

private theorem tsNode_constProj :
    (constProj : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 1 else 0) := by
  ext a b
  have e : ((l : ℂ) ^ 2)⁻¹ = ((((l : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  simp only [constProj, inverse_circ, inverse_ker, of_apply]
  rw [Finset.sum_eq_single (0 : Site l) (fun k _ hk => by simp [hk]) (by simp),
    typicalImproveSteps_card, e]
  simp only [↓reduceIte, tsNode_phase_zero, Complex.ofReal_one, mul_one, Complex.ofReal_re]

private theorem tsNode_circ_add (σ τ : Site l → ℝ) :
    inverse_circ (σ + τ) = inverse_circ σ + inverse_circ τ := by
  ext a b
  rw [Matrix.add_apply]
  simp only [inverse_circ, inverse_ker, of_apply, Pi.add_apply, Complex.ofReal_add,
    add_mul, Finset.sum_add_distrib, mul_add, Complex.add_re]

private theorem tsNode_circ_smul (c : ℝ) (σ : Site l → ℝ) :
    inverse_circ (c • σ) = c • inverse_circ σ := by
  ext a b
  rw [Matrix.smul_apply, smul_eq_mul]
  simp only [inverse_circ, inverse_ker, of_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [show (∑ k, (c : ℂ) * (σ k : ℂ) * phase l k (a - b)) =
      (c : ℂ) * ∑ k, (σ k : ℂ) * phase l k (a - b) by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring]
  rw [mul_left_comm, Complex.re_ofReal_mul]

private theorem tsNode_circ_sub (σ τ : Site l → ℝ) :
    inverse_circ (σ - τ) = inverse_circ σ - inverse_circ τ :=
  eq_sub_of_add_eq (by rw [← tsNode_circ_add, sub_add_cancel])

private theorem tsNode_circ_transpose (σ : Site l → ℝ) : (inverse_circ σ)ᵀ = inverse_circ σ := by
  ext a b
  simp only [transpose_apply, inverse_circ, of_apply]
  rw [← neg_sub, tsNode_ker_neg, Complex.conj_re]

private theorem tsNode_offConst :
    (offConst : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 0 else 1) := by
  rw [offConst, tsNode_constProj, ← tsNode_circ_one, ← tsNode_circ_sub]
  congr 1
  funext k
  by_cases h : k = 0 <;> simp [h]

private theorem tsNode_quad (σ f : Site l → ℝ) : f ⬝ᵥ (inverse_circ σ *ᵥ f) =
      ((l : ℝ) ^ 2)⁻¹ * ∑ k, σ k * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
  have h : ((f ⬝ᵥ (inverse_circ σ *ᵥ f) : ℝ) : ℂ) =
      ((((l : ℝ) ^ 2)⁻¹ * ∑ k, σ k * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 : ℝ) : ℂ).re := by
    have e1 : f ⬝ᵥ (inverse_circ σ *ᵥ f) =
        (∑ a, ∑ b, (f a : ℂ) * (f b : ℂ) * inverse_ker σ (a - b)).re := by
      simp only [dotProduct, mulVec, inverse_circ, of_apply, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]
      ring
    have e2 : ∑ a, ∑ b, (f a : ℂ) * (f b : ℂ) * inverse_ker σ (a - b) =
        ((((l : ℝ) ^ 2)⁻¹ * ∑ k, σ k * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 : ℝ) : ℂ) := by
      have e3 : ∀ k : Site l, ((‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 : ℝ) : ℂ) =
          ∑ a, ∑ b, (f a : ℂ) * (f b : ℂ) * (phase l k a * starRingEnd ℂ (phase l k b)) := by
        intro k
        rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [map_mul, Complex.conj_ofReal]
        ring
      have e4 : ((l : ℂ) ^ 2)⁻¹ = ((((l : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [Complex.ofReal_mul, Complex.ofReal_sum, ← e4]
      simp only [Complex.ofReal_mul, e3, Finset.mul_sum, tsNode_ker_sub]
      conv_rhs => rw [Finset.sum_comm]; enter [2, a]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun k _ => by ring
    rw [e1, e2, Complex.ofReal_re]
  rw [Complex.ofReal_re] at h
  exact Complex.ofReal_injective h

private theorem tsNode_quad_mono (σ τ : Site l → ℝ) (h : ∀ k, σ k ≤ τ k) (f : Site l → ℝ) :
    f ⬝ᵥ (inverse_circ σ *ᵥ f) ≤ f ⬝ᵥ (inverse_circ τ *ᵥ f) := by
  rw [tsNode_quad, tsNode_quad]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
  exact mul_le_mul_of_nonneg_right (h k) (sq_nonneg _)

private theorem tsNode_quad_nonneg (σ : Site l → ℝ) (h : ∀ k, 0 ≤ σ k) (f : Site l → ℝ) :
    0 ≤ f ⬝ᵥ (inverse_circ σ *ᵥ f) := by
  rw [tsNode_quad]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => mul_nonneg (h k) (sq_nonneg _))

/-! ### The free data at the state `(0, 0)` and the reference flow (13.1) [cl:reference] -/

private theorem tsNode_F_neg (z : ℂ) (x : Site l) : freeKernel l z 0 (-x) = freeKernel l z 0 x := by
  simp only [freeKernel, of_apply, zero_sub, neg_neg]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by
    simp [tsNode_phase_negk, dispersion_neg]

private theorem tsNode_F_apply (z : ℂ) (a b : Site l) :
    freeKernel l z a b = freeKernel l z 0 (a - b) := by
  rw [← tsNode_F_neg z (a - b)]
  simp [freeKernel]

private theorem tsNode_Phat_real (γ : ℝ) (z : ℂ) (k : Site l) :
    (((freePhat l γ z k).re : ℝ) : ℂ) = freePhat l γ z k := by
  apply Complex.conj_eq_iff_re.mp
  simp only [freePhat, map_sum, map_mul, Complex.conj_ofReal, ← tsNode_phase_neg]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun x => by simp [tsNode_F_neg]

private theorem tsNode_Phat_even (γ : ℝ) (z : ℂ) (k : Site l) :
    freePhat l γ z (-k) = freePhat l γ z k := by
  simp only [freePhat, tsNode_phase_negk]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun x => by simp [tsNode_F_neg]

private theorem tsNode_circ_Phat (γ : ℝ) (z : ℂ) (a b : Site l) :
    inverse_circ (fun k => (freePhat l γ z k).re) a b = γ * ‖freeKernel l z a b‖ ^ 2 := by
  have hL : ((l : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  have key : ∀ y : Site l, ((l : ℂ) ^ 2)⁻¹ * ∑ k, freePhat l γ z k * phase l k y =
      ((γ * ‖freeKernel l z 0 y‖ ^ 2 : ℝ) : ℂ) := by
    intro y
    simp only [freePhat, Finset.sum_mul]
    rw [Finset.sum_comm]
    have e : ∀ x : Site l, ∑ k, ((γ * ‖freeKernel l z 0 x‖ ^ 2 : ℝ) : ℂ) * phase l k x *
        phase l k y = ((γ * ‖freeKernel l z 0 x‖ ^ 2 : ℝ) : ℂ) *
          (if x + y = 0 then (l : ℂ) ^ 2 else 0) := by
      intro x
      rw [← phase_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by
        rw [mul_assoc, ← tsNode_phase_add, tsNode_phase_comm]
    simp only [e]
    rw [Finset.sum_eq_single (-y) (fun x _ hx => by
      rw [ite_eq_right (fun h => hx (eq_neg_of_add_eq_zero_left h)), mul_zero]) (by simp)]
    rw [ite_eq_left (neg_add_cancel y), tsNode_F_neg, mul_comm, mul_assoc, mul_inv_cancel₀ hL,
      mul_one]
  simp only [inverse_circ, inverse_ker, of_apply, tsNode_Phat_real, key, Complex.ofReal_re]
  rw [tsNode_F_apply z a b]

private theorem tsNode_Phat_zero (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
    (freePhat l γ (E + γ * m) 0).re = 1 := by
  have hz : 0 < ((E : ℂ) + γ * m).im := hm.1
  have hW := freeKernel_ward (L := l) ((E : ℂ) + γ * m) 0
  rw [freeKernel_diag, ← hm.2] at hW
  have hzim : ((E : ℂ) + γ * m).im = γ * m.im := by simp
  have hsym : ∀ x : Site l, freeKernel l ((E : ℂ) + γ * m) x 0 =
      freeKernel l ((E : ℂ) + γ * m) 0 x := fun x => by
    rw [tsNode_F_apply, sub_zero]
  simp only [hsym] at hW
  simp only [freePhat, tsNode_phase_zero, mul_one, Complex.re_sum, Complex.ofReal_re]
  rw [← Finset.mul_sum]
  rw [hzim] at hW hz
  have hY : 0 < m.im := pos_of_mul_pos_right hz hγ.le
  field_simp
  nlinarith [hW]

private theorem tsNode_free (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
    let d0 := clData E γ m.im (0, 0) (fun _ => m)
    0 < m.im ∧ d0.β / d0.m = γ ^ 2 * m.im ^ 3 ∧ d0.m = 1 / (γ * m.im) ∧
      d0.Lap = inverse_circ (fun k => d0.β / d0.m * (1 - (freePhat l γ (E + γ * m) k).re)) := by
  intro d0
  have hY : 0 < m.im := by
    have h := hm.1
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul] at h
    exact pos_of_mul_pos_right h hγ.le
  set Y := m.im with hYdef
  set z : ℂ := E + γ * m with hz
  have hfp := (typicalImproveSteps_freePencil E γ hγ m hm).1
  have hinv : (fieldPencil (respHam ((0, 0) : (Site l → ℝ) × ℝ).1) E (remVar γ (0, 0).2)
      (fun _ => m))⁻¹ = freeKernel l z := hfp
  have hβ : d0.β = Y ^ 2 * γ := by
    simp only [d0, clData, remVar, Real.exp_zero, neg_zero, mul_one]
    rfl
  have hdm : d0.m = 1 / (γ * Y) := rfl
  have hcm : d0.β / d0.m = γ ^ 2 * Y ^ 3 := by
    rw [hβ, hdm]; field_simp
  have hy : ∀ x, d0.y x = 1 := fun x => by
    simp only [d0, clData, RespData.y]
    rw [Complex.div_ofReal_im, ← hYdef, div_self hY.ne']
  have hG : ∀ a b, d0.G a b = ((Y⁻¹ : ℝ) : ℂ) * freeKernel l z a b := fun a b => by
    simp only [d0, clData]
    rw [hinv]
    rfl
  refine ⟨hY, hcm, hdm, ?_⟩
  have hsplit : (fun k => d0.β / d0.m * (1 - (freePhat l γ z k).re)) =
      (d0.β / d0.m) • ((fun _ => (1 : ℝ)) - fun k => (freePhat l γ z k).re) := by
    funext k; simp
  rw [hsplit, tsNode_circ_smul, tsNode_circ_sub, tsNode_circ_one]
  ext a b
  rw [Matrix.smul_apply, Matrix.sub_apply, tsNode_circ_Phat, RespData.Lap, Matrix.sub_apply,
    of_apply, smul_eq_mul]
  have hT : d0.T0 a b = γ ^ 2 * Y ^ 3 * (γ * ‖freeKernel l z a b‖ ^ 2) := by
    simp only [RespData.T0, RespData.C, of_apply, hy, Real.sqrt_one, Complex.ofReal_one,
      mul_one, hG, hβ, hdm]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    field_simp
  have hmass : ∀ x, d0.mass x = γ ^ 2 * Y ^ 3 := fun x => by
    simp only [RespData.mass, RespData.h, hy, one_pow, mul_one]
    exact hcm
  rw [hT, hcm]
  by_cases h : a = b
  · subst h; simp [hmass]; ring
  · simp [h]

/-- `U_r` of (13.1) [cl:reference] for `𝓛₀ = circ(c₀A)`: its symbol and form facts. -/
private theorem tsNode_refU (A : Site l → ℝ) (hA : ∀ k, A (-k) = A k) (hA0 : A 0 = 0)
    (hpos : ∀ k, k ≠ 0 → 0 < A k) (c₀ : ℝ) (hc₀ : 0 < c₀) (L0 : Matrix (Site l) (Site l) ℝ)
    (hL0 : L0 = inverse_circ (fun k => c₀ * A k)) (r : ℝ) (hr : 0 ≤ r) :
    refU L0 c₀ r = inverse_circ (fun k => if k = 0 then 0 else
        (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp r - 1)) ∧
      (refU L0 c₀ r)ᵀ = refU L0 c₀ r ∧ LoewnerLe 0 (refU L0 c₀ r) ∧
      refU L0 c₀ r * constProj = 0 ∧ IsUnit (refU L0 c₀ r + constProj).det := by
  set δ : Site l → ℝ := fun k => if k = 0 then (1 : ℝ) else 0 with hδ
  have hδe : ∀ k, δ (-k) = δ k := fun k => by simp only [hδ, neg_eq_zero]
  have hes : 0 ≤ Real.exp r - 1 := by linarith [Real.one_le_exp hr]
  -- the circulant of an even symbol vanishing at zero, positive elsewhere
  have hinv : ∀ u : Site l → ℝ, (∀ k, u (-k) = u k) → u 0 = 0 → (∀ k, k ≠ 0 → 0 < u k) →
      (inverse_circ u + constProj) * inverse_circ (fun k => ((u + δ) k)⁻¹) = 1 := by
    intro u hu hu0 hup
    have hne : ∀ k, (u + δ) k ≠ 0 := fun k => by
      by_cases hk : k = 0
      · simp [hδ, hk, hu0]
      · simp [hδ, hk, (hup k hk).ne']
    have hsym : ∀ k, (u + δ) (-k) = (u + δ) k := fun k => by simp [hu, hδe]
    rw [tsNode_constProj, ← hδ, ← tsNode_circ_add,
      tsNode_circ_mul _ _ hsym (fun k => by simp [hsym]), ← tsNode_circ_one (l := l)]
    congr 1
    funext k
    exact mul_inv_cancel₀ (hne k)
  set σ : Site l → ℝ := fun k => c₀ * A k with hσ
  have hσe : ∀ k, σ (-k) = σ k := fun k => by simp only [hσ, hA]
  have hσ0 : σ 0 = 0 := by simp only [hσ, hA0, mul_zero]
  have hσp : ∀ k, k ≠ 0 → 0 < σ k := fun k hk => mul_pos hc₀ (hpos k hk)
  have hoff : offConstInv (inverse_circ σ) =
      inverse_circ (fun k => if k = 0 then 0 else (σ k)⁻¹) := by
    rw [offConstInv, inv_eq_right_inv (hinv σ hσe hσ0 hσp), tsNode_constProj, ← hδ,
      ← tsNode_circ_sub]
    congr 1
    funext k
    by_cases hk : k = 0
    · subst hk; simp [hδ, hσ0]
    · simp [hδ, hk]
  set u : Site l → ℝ := fun k => if k = 0 then 0 else (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp r - 1)
    with hu
  have hU : refU L0 c₀ r = inverse_circ u := by
    rw [refU, hL0, hoff, tsNode_offConst, ← tsNode_circ_smul, ← tsNode_circ_add]
    congr 1
    funext k
    by_cases hk : k = 0 <;> simp [hk, hu, hσ]
  have hue : ∀ k, u (-k) = u k := fun k => by simp only [hu, neg_eq_zero, hA]
  have hu0 : u 0 = 0 := by simp [hu]
  have hup : ∀ k, k ≠ 0 → 0 < u k := fun k hk => by
    simp only [hu, hk, ↓reduceIte]
    have := mul_pos hc₀ (hpos k hk)
    positivity
  refine ⟨hU, ?_, ?_, ?_, ?_⟩
  · rw [hU]; exact tsNode_circ_transpose u
  · intro f
    rw [hU, Matrix.zero_mulVec, dotProduct_zero]
    refine tsNode_quad_nonneg u (fun k => ?_) f
    by_cases hk : k = 0
    · rw [hk, hu0]
    · exact (hup k hk).le
  · have hzero : inverse_circ (0 : Site l → ℝ) = 0 := by
      have h := tsNode_circ_smul (l := l) 0 (fun _ => (1 : ℝ))
      simpa using h
    rw [hU, tsNode_constProj, ← hδ, tsNode_circ_mul u δ hue hδe, ← hzero]
    congr 1
    funext k
    by_cases hk : k = 0 <;> simp [hk, hu0, hδ]
  · rw [hU]
    exact isUnit_det_of_right_inverse (hinv u hue hu0 hup)

/-! ### The size frame: `c ≤ Y ≤ 𝔪` and the multipliers of `Q̄_s` -/

private theorem tsNode_height (𝔪 E : ℝ) (h𝔪 : 1 ≤ 𝔪) : heightFn 𝔪 E ≤ 1 + Real.log 𝔪 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hpos : 0 < |E| + 1 / 𝔪 := by positivity
  have h1 : Real.log (1 / (|E| + 1 / 𝔪)) ≤ Real.log 𝔪 := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ hpos, mul_add, mul_one_div, div_self h𝔪0.ne']
    linarith [mul_nonneg h𝔪0.le (abs_nonneg E)]
  unfold heightFn
  linarith [max_le (Real.log_nonneg h𝔪) h1]

private theorem tsNode_scale (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ 𝔪₁ : ℝ, 2 ≤ 𝔪₁ ∧ 4000 / min 1 c ≤ 𝔪₁ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (𝔪' E : ℝ) (m : ℂ), 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪' → 𝔪' ≤ 𝔪 → TsRoot 𝔪' E m c C →
    1 ≤ 𝔪' ∧ c ≤ m.im ∧ m.im ≤ 𝔪 ∧ (C + 1 / 8) * m.im + 8 / (7 * c) ≤ 𝔪 ^ 2 ∧
      2 ≤ c ^ 3 * 𝔪 ∧ 1 ≤ c * 𝔪 := by
  refine ⟨max (max (max 2 (9 * C ^ 2)) (C + 1 / 8 + 8 / (7 * c)))
    (max (max (2 / c ^ 3) (1 / c)) (4000 / min 1 c)), ?_, ?_, ?_⟩
  · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact le_trans (le_max_right _ _) (le_max_right _ _)
  intro 𝔪 h𝔪 𝔪' E m h13 hle hR
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨⟨h2, h9⟩, hK⟩, ⟨h3, h1c⟩, -⟩ := h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪'1 : 1 ≤ 𝔪' := le_trans (Real.one_le_rpow h𝔪1 (by norm_num)) h13
  have h𝔪'0 : 0 < 𝔪' := by linarith
  obtain ⟨-, hlo, hhi, -, -⟩ := hR
  have hH1 := Defs_one_le_heightFn 𝔪' E
  have hcY : c ≤ m.im := le_trans (le_mul_of_one_le_right hc.le hH1) hlo
  have hH2 : heightFn 𝔪' E ≤ 1 + 2 * Real.sqrt 𝔪 := by
    have hlog : Real.log 𝔪 ≤ 2 * Real.sqrt 𝔪 := by
      have h := Real.log_le_rpow_div h𝔪0.le (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [← Real.sqrt_eq_rpow] at h
      linarith
    linarith [tsNode_height 𝔪' E h𝔪'1, Real.log_le_log h𝔪'0 hle]
  have hsq1 : 1 ≤ Real.sqrt 𝔪 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt h𝔪1
  have h3C : 3 * C ≤ Real.sqrt 𝔪 := by
    rw [show 3 * C = Real.sqrt ((3 * C) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hY𝔪 : m.im ≤ 𝔪 := by
    refine hhi.trans ((mul_le_mul_of_nonneg_left hH2 hC.le).trans ?_)
    have e : Real.sqrt 𝔪 * Real.sqrt 𝔪 = 𝔪 := Real.mul_self_sqrt h𝔪0.le
    have h4 : C * (1 + 2 * Real.sqrt 𝔪) ≤ 3 * C * Real.sqrt 𝔪 := by
      nlinarith [mul_le_mul_of_nonneg_left hsq1 hC.le]
    have h5 := mul_le_mul_of_nonneg_right h3C (Real.sqrt_nonneg 𝔪)
    linarith
  have hc3 : 0 < c ^ 3 := by positivity
  refine ⟨h𝔪'1, hcY, hY𝔪, ?_, ?_, ?_⟩
  · have h87 : 0 ≤ 8 / (7 * c) := by positivity
    calc (C + 1 / 8) * m.im + 8 / (7 * c) ≤ (C + 1 / 8) * 𝔪 + 8 / (7 * c) * 𝔪 :=
          add_le_add (mul_le_mul_of_nonneg_left hY𝔪 (by linarith)) (le_mul_of_one_le_right h87 h𝔪1)
      _ = (C + 1 / 8 + 8 / (7 * c)) * 𝔪 := by ring
      _ ≤ 𝔪 * 𝔪 := mul_le_mul_of_nonneg_right hK h𝔪0.le
      _ = 𝔪 ^ 2 := (sq 𝔪).symm
  · rw [div_le_iff₀ hc3] at h3; linarith
  · rw [div_le_iff₀ hc] at h1c; linarith

private theorem tsNode_inversion (x : Site l → ℂ) (a : Site l) :
    x a = ∑ k, ((l : ℂ) ^ 2)⁻¹ * (∑ b, x b * phase l k (-b)) * phase l k a := by
  have horth : ∀ b, ∑ k : Site l, phase l k (-b) * phase l k a =
      if b = a then (l : ℂ) ^ 2 else 0 := by
    intro b
    have h := phase_sum (L := l) (a - b)
    simp only [sub_eq_zero] at h
    rw [if_congr eq_comm rfl rfl, ← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← tsNode_phase_add, tsNode_phase_comm, neg_add_eq_sub]
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  calc x a = ((l : ℂ) ^ 2)⁻¹ * ∑ b, x b * ∑ k : Site l, phase l k (-b) * phase l k a := by
        simp only [horth, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        field_simp
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
        ring

/-- Inversion of a matrix with nonzero multipliers on all characters. -/
private theorem tsNode_eigen_inv (A : Matrix (Site l) (Site l) ℂ) (μ : Site l → ℂ)
    (hA : ∀ ξ, A *ᵥ phase l ξ = μ ξ • phase l ξ) (hμ : ∀ ξ, μ ξ ≠ 0) :
    IsUnit A.det ∧ ∀ ξ, A⁻¹ *ᵥ phase l ξ = (μ ξ)⁻¹ • phase l ξ := by
  have hsurj : Function.Surjective A.mulVec := by
    intro x
    refine ⟨∑ k, (((l : ℂ) ^ 2)⁻¹ * (∑ b, x b * phase l k (-b)) * (μ k)⁻¹) • phase l k, ?_⟩
    rw [Matrix.mulVec_sum]
    funext a
    rw [Finset.sum_apply, tsNode_inversion x a]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, hA k, smul_smul, Pi.smul_apply, smul_eq_mul,
      inv_mul_cancel_right₀ (hμ k)]
  have hdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_surjective_iff_isUnit.mp hsurj)
  refine ⟨hdet, fun ξ => ?_⟩
  have h : A *ᵥ ((μ ξ)⁻¹ • phase l ξ) = phase l ξ := by
    rw [Matrix.mulVec_smul, hA, smul_smul, inv_mul_cancel₀ (hμ ξ), one_smul]
  rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, h]

private theorem tsNode_qhat_le (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m)
    (ξ : Site l) : ‖freeQhat l γ ((E : ℂ) + (γ : ℂ) * m) ξ‖ ≤ 1 := by
  have h0 := tsNode_Phat_zero E γ hγ m hm
  set z : ℂ := (E : ℂ) + (γ : ℂ) * m
  have hS : γ * ∑ x : Site l, ‖freeKernel l z 0 x‖ ^ 2 = 1 := by
    rw [← h0]
    simp only [freePhat, tsNode_phase_zero, mul_one, Complex.re_sum, Complex.ofReal_re,
      Finset.mul_sum]
  calc ‖freeQhat l γ z ξ‖ ≤ ∑ x : Site l, ‖(γ : ℂ) * freeKernel l z 0 x ^ 2 * phase l ξ x‖ :=
        norm_sum_le _ _
    _ = γ * ∑ x : Site l, ‖freeKernel l z 0 x‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [norm_mul, norm_mul, tsNode_phase_norm, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hγ.le, mul_one]
    _ = 1 := hS

private theorem tsNode_Q0_eigen (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m)
    (hY : 0 < m.im) (ξ : Site l) :
    let d0 := clData E γ m.im ((0 : Site l → ℝ), 0) (fun _ => m)
    analyticQ d0.G d0.β *ᵥ phase l ξ = freeQhat l γ ((E : ℂ) + (γ : ℂ) * m) ξ • phase l ξ := by
  intro d0
  set z : ℂ := (E : ℂ) + (γ : ℂ) * m with hz
  have hinv : (fieldPencil (respHam (0 : Site l → ℝ)) E γ (fun _ => m))⁻¹ = freeKernel l z := by
    have h := (typicalImproveSteps_freePencil E γ hγ m hm).1
    rwa [show remVar γ 0 = γ by simp [remVar]] at h
  have hQ : analyticQ d0.G d0.β = of fun x y => (γ : ℂ) * freeKernel l z x y ^ 2 := by
    have hYc : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
    ext x y
    simp only [d0, clData, analyticQ, of_apply, Matrix.smul_apply, smul_eq_mul, hinv, remVar,
      neg_zero, Real.exp_zero, mul_one]
    push_cast
    field_simp
  rw [hQ]
  funext a
  simp only [mulVec, dotProduct, of_apply, Pi.smul_apply, smul_eq_mul, freeQhat, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun y => ?_
  have hF : freeKernel l z a y = freeKernel l z 0 (y - a) := by
    simp only [freeKernel, of_apply, zero_sub, neg_sub]
  rw [Equiv.subRight_apply, hF, show phase l ξ y = phase l ξ (y - a) * phase l ξ a by
    rw [← tsNode_phase_add, sub_add_cancel]]
  ring

/-- `‖(I − Q̄_s)⁻¹‖ ≤ 2/min(1, c)` at the free root with `1 − Re q̂ ≥ c`. -/
private theorem tsNode_refQ (E γ c : ℝ) (hγ : 0 < γ) (hc : 0 < c) (m : ℂ)
    (hm : FreeRoot l E γ m) (hY : 0 < m.im)
    (hgap : ∀ ξ : Site l, c ≤ 1 - (freeQhat l γ ((E : ℂ) + (γ : ℂ) * m) ξ).re)
    (s : ℝ) (hs : 0 ≤ s) :
    let d0 := clData E γ m.im ((0 : Site l → ℝ), 0) (fun _ => m)
    IsUnit (1 - refQ (analyticQ d0.G d0.β) s).det ∧
      OpNormLe (1 - refQ (analyticQ d0.G d0.β) s)⁻¹ (2 / min 1 c) := by
  intro d0
  set Q0 := analyticQ d0.G d0.β with hQ0
  set q : Site l → ℂ := fun ξ => freeQhat l γ ((E : ℂ) + (γ : ℂ) * m) ξ with hq
  set e : ℂ := ((Real.exp (-s) : ℝ) : ℂ) with he
  set t : ℂ := ((1 - Real.exp (-s) : ℝ) : ℂ) with ht
  have hsc := fun ξ => refQ_scalar (min 1 c) (lt_min one_pos hc) (min_le_left _ _) (q ξ)
    (tsNode_qhat_le E γ hγ m hm ξ) ((min_le_right _ _).trans (hgap ξ)) s hs
  have hQe : ∀ ξ, Q0 *ᵥ phase l ξ = q ξ • phase l ξ := fun ξ =>
    tsNode_Q0_eigen E γ hγ m hm hY ξ
  have hA : ∀ ξ, (1 - t • Q0) *ᵥ phase l ξ = (1 - t * q ξ) • phase l ξ := fun ξ => by
    rw [sub_mulVec, one_mulVec, smul_mulVec, hQe, smul_smul, sub_smul, one_smul]
  obtain ⟨-, hAi⟩ := tsNode_eigen_inv _ _ hA fun ξ => (hsc ξ).1
  have hR : ∀ ξ, refQ Q0 s *ᵥ phase l ξ = (e * q ξ / (1 - t * q ξ)) • phase l ξ := fun ξ => by
    rw [refQ, ← mulVec_mulVec, hAi ξ, mulVec_smul, smul_mulVec, hQe, smul_smul, smul_smul]
    congr 1
    rw [he, div_eq_mul_inv]
    ring
  have hB : ∀ ξ, (1 - refQ Q0 s) *ᵥ phase l ξ =
      (1 - e * q ξ / (1 - t * q ξ)) • phase l ξ := fun ξ => by
    rw [sub_mulVec, one_mulVec, hR, sub_smul, one_smul]
  obtain ⟨hdet, hBi⟩ := tsNode_eigen_inv _ _ hB fun ξ => (hsc ξ).2.1
  exact ⟨hdet, opNormLe_of_phase_eigen _ _ _ hBi fun ξ => (hsc ξ).2.2.2⟩

/-! ### The Ward identities at a positive root -/

/-- At a positive root of (4.2) the data of §13 give a positive root of `YH`, `YE`. -/
private theorem tsNode_root {E γ Y : ℝ} (hY : 0 < Y) {q : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (hr : IsPositiveRoot (respHam q.1) E (remVar γ q.2) ν) :
    ((Y : ℂ) • respHam q.1).IsHermitian ∧ (∀ x z, (((Y : ℂ) • respHam q.1) x z).im = 0) ∧
      IsPositiveRoot ((Y : ℂ) • respHam q.1) (Y * E) (clData E γ Y q ν).β (clData E γ Y q ν).ν ∧
      (clData E γ Y q ν).G = (fieldPencil ((Y : ℂ) • respHam q.1) (Y * E)
        (clData E γ Y q ν).β (clData E γ Y q ν).ν)⁻¹ := by
  obtain ⟨hdet, hdiag, him⟩ := hr
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hP : fieldPencil ((Y : ℂ) • respHam q.1) (Y * E) (clData E γ Y q ν).β
      (clData E γ Y q ν).ν = (Y : ℂ) • fieldPencil (respHam q.1) E (remVar γ q.2) ν := by
    change fieldPencil _ (Y * E) (Y ^ 2 * remVar γ q.2) (fun x => ν x / (Y : ℂ)) = _
    ext x z
    by_cases h : x = z
    · subst h
      simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq,
        diagonal_apply_eq, smul_eq_mul]
      push_cast
      field_simp
    · simp [fieldPencil, h]
  have hinv : (fieldPencil ((Y : ℂ) • respHam q.1) (Y * E) (clData E γ Y q ν).β
      (clData E γ Y q ν).ν)⁻¹ = (clData E γ Y q ν).G := by
    rw [hP]
    apply Matrix.inv_eq_right_inv
    change _ * (((Y⁻¹ : ℝ) : ℂ) • _) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_nonsing_inv _ hdet]
    push_cast
    rw [mul_inv_cancel₀ hY', one_smul]
  refine ⟨(gen_herm _).smul (Complex.conj_ofReal Y), fun x z => ?_, ⟨?_, fun x => ?_, fun x => ?_⟩,
    hinv.symm⟩
  · simp [Complex.mul_im, gen_real q.1 x z]
  · rw [hP, det_smul]
    exact (IsUnit.pow _ (Ne.isUnit hY')).mul hdet
  · rw [hinv]
    change ν x / (Y : ℂ) = (((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam q.1) E (remVar γ q.2) ν)⁻¹) x x
    rw [Matrix.smul_apply, ← hdiag x, smul_eq_mul]
    push_cast
    field_simp
  · change 0 < (ν x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (him x) hY

private theorem tsNode_lap {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) {q : (Site l → ℝ) × ℝ}
    {ν : Site l → ℂ} (hr : IsPositiveRoot (respHam q.1) E (remVar γ q.2) ν) :
    (clData E γ Y q ν).Lapᵀ = (clData E γ Y q ν).Lap ∧ (clData E γ Y q ν).Lap * constProj = 0 := by
  obtain ⟨hH, hHr, hroot, hG⟩ := tsNode_root hY hr
  set d := clData E γ Y q ν with hd
  have hm : 0 < d.m := by
    change 0 < 1 / (γ * Y)
    positivity
  have hβ : 0 < d.β := by
    change 0 < Y ^ 2 * remVar γ q.2
    exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
  obtain ⟨hmass, hsym, hrow⟩ := typicalImproveSteps_wardC hH hHr d hm hβ hroot hG
  refine ⟨?_, ?_⟩
  · rw [RespData.Lap, transpose_sub, diagonal_transpose]
    congr 1
    ext a b
    simp only [transpose_apply, of_apply, RespData.T0, hsym]
  · have hrow' : ∀ a, ∑ c, d.T0 a c = d.mass a := fun a => by
      have := hmass a
      simp only [RespData.T0, ← Finset.sum_div, hrow a]
      field_simp
    ext a b
    simp only [Matrix.mul_apply, constProj, of_apply, Matrix.zero_apply, RespData.Lap,
      Matrix.sub_apply, ← Finset.sum_mul, Finset.sum_sub_distrib, diagonal_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hrow', sub_self, zero_mul]

/-! ### The node facts of the size frame -/

private theorem tsNode_cd_eq (j : ZMod l) :
    j = ((cyclicDist j 0 : ℕ) : ZMod l) ∨ j = -((cyclicDist j 0 : ℕ) : ZMod l) := by
  unfold cyclicDist
  rcases le_total (j - 0).val (0 - j).val with h | h
  · left
    rw [min_eq_left h, sub_zero, ZMod.natCast_zmod_val]
  · right
    rw [min_eq_right h, zero_sub, ZMod.natCast_zmod_val, neg_neg]

private theorem tsNode_cd_zero (j : ZMod l) (h : cyclicDist j 0 = 0) : j = 0 := by
  rcases tsNode_cd_eq j with e | e <;> rw [e, h] <;> simp

private theorem tsNode_freqNorm_ge (k : Site l) (hk : k ≠ 0) : 2 * Real.pi / l ≤ freqNorm l k := by
  unfold freqNorm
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
    exact hk (Prod.ext (tsNode_cd_zero _ h1) (tsNode_cd_zero _ h2))
  have hs : 1 ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hq
  have := Real.pi_pos
  calc 2 * Real.pi / l = 2 * Real.pi / l * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

private theorem tsNode_nfield {E γ c C : ℝ} {m : ℂ} (hc : 0 < c) (hcY : c ≤ m.im)
    (hm : ‖m‖ ≤ C * m.im) {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (hsup : supNorm (fun x => (clData E γ m.im p ν₀).ν x - m / (m.im : ℂ)) ≤ 1 / 8) :
    (∀ x, 7 / 8 ≤ (clData E γ m.im p ν₀).y x ∧ (clData E γ m.im p ν₀).y x ≤ 9 / 8) ∧
      ∀ x, ‖ν₀ x‖ + 1 / (ν₀ x).im ≤ (C + 1 / 8) * m.im + 8 / (7 * c) := by
  set Y := m.im with hYdef
  have hY0 : 0 < Y := lt_of_lt_of_le hc hcY
  have hpt : ∀ x, ‖ν₀ x / (Y : ℂ) - m / (Y : ℂ)‖ ≤ 1 / 8 := fun x =>
    le_trans (le_ciSup (f := fun x => ‖(clData E γ Y p ν₀).ν x - m / (Y : ℂ)‖)
      (Set.finite_range _).bddAbove x) hsup
  have hdy : ∀ x, (clData E γ Y p ν₀).y x = (ν₀ x).im / Y := fun x => by
    simp only [RespData.y, clData, Complex.div_ofReal_im]
  have hy : ∀ x, 7 / 8 ≤ (clData E γ Y p ν₀).y x ∧ (clData E γ Y p ν₀).y x ≤ 9 / 8 := fun x => by
    have h1 := (Complex.abs_im_le_norm _).trans (hpt x)
    have e : (ν₀ x / (Y : ℂ) - m / (Y : ℂ)).im = (clData E γ Y p ν₀).y x - 1 := by
      rw [hdy, Complex.sub_im, Complex.div_ofReal_im, Complex.div_ofReal_im, ← hYdef,
        div_self hY0.ne']
    rw [e, abs_le] at h1
    constructor <;> linarith [h1.1, h1.2]
  refine ⟨hy, fun x => ?_⟩
  have hn : ‖ν₀ x‖ ≤ ‖m‖ + Y / 8 := by
    have h1 : ‖ν₀ x - m‖ ≤ Y / 8 := by
      have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY0.ne'
      have e : ν₀ x - m = (Y : ℂ) * (ν₀ x / (Y : ℂ) - m / (Y : ℂ)) := by field_simp
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hY0.le]
      nlinarith [hpt x]
    calc ‖ν₀ x‖ = ‖m + (ν₀ x - m)‖ := by ring_nf
      _ ≤ ‖m‖ + ‖ν₀ x - m‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have him : 7 * c / 8 ≤ (ν₀ x).im := by
    have := (hy x).1
    rw [hdy, le_div_iff₀ hY0] at this
    linarith
  have hinv : 1 / (ν₀ x).im ≤ 8 / (7 * c) := by
    have h := one_div_le_one_div_of_le (by positivity) him
    rwa [one_div_div] at h
  linarith

private theorem tsNode_ninv {E γ Y C : ℝ} (hγ : 0 < γ) (hY : 0 < Y) {p : (Site l → ℝ) × ℝ}
    {ν₀ : Site l → ℂ} (hroot : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν₀)
    (hdet : IsUnit (1 - analyticQ (clData E γ Y p ν₀).G (clData E γ Y p ν₀).β).det)
    (hop : OpNormLe (1 - analyticQ (clData E γ Y p ν₀).G (clData E γ Y p ν₀).β)⁻¹ C) :
    Warm.InvBound (clData E γ Y p ν₀) C ∧
      Warm.InvBound (Warm.branchData (1 / γ) E γ (fun _ => ν₀) p) C := by
  have hdh : 0 < (clData E γ Y p ν₀).h := by
    change 0 < (Y ^ 2 * remVar γ p.2) / (1 / (γ * Y))
    rw [remVar]; positivity
  have hdy : ∀ x, 0 < (clData E γ Y p ν₀).y x := fun x => by
    change 0 < (ν₀ x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (hroot.2.2 x) hY
  have hQe : analyticQ (clData E γ Y p ν₀).G (clData E γ Y p ν₀).β =
      analyticQ (Warm.branchData (1 / γ) E γ (fun _ => ν₀) p).G
        (Warm.branchData (1 / γ) E γ (fun _ => ν₀) p).β := by
    ext a b
    simp only [analyticQ, of_apply, clData, Warm.branchData, Matrix.smul_apply, smul_eq_mul]
    have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
    push_cast
    field_simp
  have hbh : 0 < (Warm.branchData (1 / γ) E γ (fun _ => ν₀) p).h := by
    change 0 < remVar γ p.2 / (1 / γ)
    rw [remVar]; positivity
  refine ⟨(invBound_iff_opNormLe _ _ hdh hdy).mpr ⟨hdet, hop⟩,
    (invBound_iff_opNormLe _ _ hbh fun x => hroot.2.2 x).mpr ?_⟩
  rw [← hQe]
  exact ⟨hdet, hop⟩

private theorem tsNode_npoly {E 𝔪 𝔪' c CL : ℝ} {m : ℂ} {p : (Site l → ℝ) × ℝ}
    {ν₀ : Site l → ℂ} (h𝔪 : 2 ≤ 𝔪) (hc : 0 < c) (hCL : 7 ≤ CL) (hlC : (l : ℝ) ≤ 𝔪 ^ CL)
    (h𝔪'1 : 1 ≤ 𝔪') (h𝔪'le : 𝔪' ≤ 𝔪) (hcY : c ≤ m.im) (hY𝔪 : m.im ≤ 𝔪)
    (hc3 : 2 ≤ c ^ 3 * 𝔪) (hc1 : 1 ≤ c * 𝔪) (hs0 : 0 ≤ p.2) (hsT : p.2 ≤ Real.log 𝔪)
    (hy : ∀ x, 7 / 8 ≤ (clData E (1 / 𝔪') m.im p ν₀).y x ∧
      (clData E (1 / 𝔪') m.im p ν₀).y x ≤ 9 / 8) :
    Warm.PolySize (clData E (1 / 𝔪') m.im p ν₀) 𝔪 (2 * CL + 10) := by
  set Y := m.im with hYdef
  set s := p.2 with hsdef
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le hc hcY
  have h𝔪'0 : 0 < 𝔪' := by linarith
  have hes : Real.exp s ≤ 𝔪 := (Real.exp_le_exp.mpr hsT).trans_eq (Real.exp_log h𝔪0)
  set a : ℝ := 2 * CL + 10 with ha
  have hpow : ∀ n : ℕ, (n : ℝ) ≤ a → 𝔪 ^ n ≤ 𝔪 ^ a := fun n hn => by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 hn
  have hma : 𝔪 ^ (-a) ≤ (𝔪 ^ 4)⁻¹ := by
    rw [Real.rpow_neg h𝔪0.le]
    exact inv_anti₀ (by positivity) (hpow 4 (by push_cast; linarith))
  have hmaa : 𝔪 ≤ 𝔪 ^ a := by simpa using hpow 1 (by push_cast; linarith)
  refine ⟨?_, fun x => ?_, ?_, ?_⟩
  · rw [typicalImproveSteps_card]
    calc (l : ℝ) ^ 2 ≤ (𝔪 ^ CL) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hlC 2
      _ = 𝔪 ^ (2 * CL) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]; push_cast; ring_nf
      _ ≤ 𝔪 ^ a := Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith)
  · set y := (clData E (1 / 𝔪') Y p ν₀).y x with hy'
    have hmass : (clData E (1 / 𝔪') Y p ν₀).mass x = Y ^ 3 * (Real.exp s)⁻¹ / 𝔪' ^ 2 * y ^ 2 := by
      change (Y ^ 2 * remVar (1 / 𝔪') s) / (1 / (1 / 𝔪' * Y)) * y ^ 2 = _
      rw [remVar, Real.exp_neg]; field_simp
    set e := (Real.exp s)⁻¹ with he
    have he0 : 0 < e := inv_pos.mpr (Real.exp_pos s)
    have hei : 𝔪⁻¹ ≤ e := inv_anti₀ (Real.exp_pos s) hes
    have hei1 : e ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_exp hs0)
    obtain ⟨hy1, hy2⟩ := hy x
    rw [← hy'] at hy1 hy2
    have hy2' : y ^ 2 ≤ 2 := by nlinarith
    have hy1' : 1 / 2 ≤ y ^ 2 := by nlinarith
    rw [hmass]
    have h𝔪'2 : 1 ≤ 𝔪' ^ 2 := one_le_pow₀ h𝔪'1
    constructor
    · refine hma.trans ?_
      have h1 : c ^ 3 * 𝔪⁻¹ / 𝔪 ^ 2 ≤ Y ^ 3 * e / 𝔪' ^ 2 := div_le_div₀ (by positivity)
          (mul_le_mul (pow_le_pow_left₀ hc.le hcY 3) hei (by positivity) (by positivity))
          (by positivity) (pow_le_pow_left₀ h𝔪'0.le h𝔪'le 2)
      have h2 : (𝔪 ^ 4)⁻¹ ≤ c ^ 3 * 𝔪⁻¹ / 𝔪 ^ 2 / 2 := by
        rw [show c ^ 3 * 𝔪⁻¹ / 𝔪 ^ 2 / 2 = c ^ 3 * 𝔪 / 2 * (𝔪 ^ 4)⁻¹ by field_simp]
        exact le_mul_of_one_le_left (by positivity) (by linarith)
      have h3 : 0 ≤ Y ^ 3 * e / 𝔪' ^ 2 := by positivity
      nlinarith
    · have h1 : Y ^ 3 * e / 𝔪' ^ 2 ≤ 𝔪 ^ 3 :=
        calc Y ^ 3 * e / 𝔪' ^ 2 ≤ Y ^ 3 * e := div_le_self (by positivity) h𝔪'2
          _ ≤ Y ^ 3 := mul_le_of_le_one_right (by positivity) hei1
          _ ≤ 𝔪 ^ 3 := pow_le_pow_left₀ hY0.le hY𝔪 3
      have h3 : 0 ≤ Y ^ 3 * e / 𝔪' ^ 2 := by positivity
      refine le_trans ?_ (hpow 4 (by push_cast; linarith))
      calc Y ^ 3 * e / 𝔪' ^ 2 * y ^ 2 ≤ 𝔪 ^ 3 * 2 :=
            mul_le_mul h1 hy2' (sq_nonneg _) (by positivity)
        _ ≤ 𝔪 ^ 3 * 𝔪 := mul_le_mul_of_nonneg_left h𝔪 (by positivity)
        _ = 𝔪 ^ 4 := by ring
  · change 𝔪 ^ (-a) ≤ 1 / (1 / 𝔪' * Y)
    rw [one_div_mul_eq_div, one_div_div, Real.rpow_neg h𝔪0.le]
    calc (𝔪 ^ a)⁻¹ ≤ 𝔪⁻¹ := inv_anti₀ h𝔪0 hmaa
      _ = 1 / 𝔪 := (one_div 𝔪).symm
      _ ≤ 𝔪' / Y := div_le_div₀ h𝔪'0.le h𝔪'1 hY0 hY𝔪
  · change 1 / (1 / 𝔪' * Y) ≤ 𝔪 ^ a
    rw [one_div_mul_eq_div, one_div_div, div_le_iff₀ hY0]
    have h2 : 𝔪 ^ 2 ≤ 𝔪 ^ a := hpow 2 (by push_cast; linarith)
    have h3 : 𝔪 ≤ 𝔪 ^ 2 * Y := by
      have : 1 ≤ 𝔪 * Y := hc1.trans (by nlinarith)
      nlinarith
    exact h𝔪'le.trans (h3.trans (mul_le_mul_of_nonneg_right h2 hY0.le))

/-- The node facts where `tsMargin` holds in the size frame. -/
private theorem tsNode_node (c C CL : ℝ) (hc : 0 < c) (hC : 0 < C) (hCL : 7 ≤ CL) :
    ∃ 𝔪₁ : ℝ, 2 ≤ 𝔪₁ ∧ 4000 / min 1 c ≤ 𝔪₁ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ 𝔪' : ℝ, ∀ (l : ℕ) [NeZero l], 𝔪 ^ 7 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ (E : ℝ) (m : ℂ), TsNodeFrame l 𝔪 𝔪' E m c C →
    ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ Real.log 𝔪 →
    tsMargin E 𝔪' c m p ν₀ →
    (1 ≤ 𝔪' ∧ c ≤ m.im ∧ m.im ≤ 𝔪 ∧ 𝔪 ^ 14 ≤ (l : ℝ) ^ 2 ∧ 1 ≤ c * 𝔪) ∧
    remVar (1 / 𝔪') p.2 ≤ 1 ∧ (remVar (1 / 𝔪') p.2)⁻¹ ≤ (l : ℝ) ^ 2 ∧
    IsPositiveRoot (respHam p.1) E (remVar (1 / 𝔪') p.2) ν₀ ∧
    Warm.InvBound (Warm.branchData (1 / (1 / 𝔪')) E (1 / 𝔪') (fun _ => ν₀) p) (4 / min 1 c) ∧
    FieldCap (Warm.branchData (1 / (1 / 𝔪')) E (1 / 𝔪') (fun _ => ν₀) p) ((l : ℝ) ^ 2) ∧
    Warm.InvBound (clData E (1 / 𝔪') m.im p ν₀) (4 / min 1 c) ∧
    Warm.PolySize (clData E (1 / 𝔪') m.im p ν₀) 𝔪 (2 * CL + 10) ∧
    (∀ x, 7 / 8 ≤ (clData E (1 / 𝔪') m.im p ν₀).y x ∧ (clData E (1 / 𝔪') m.im p ν₀).y x ≤ 9 / 8) ∧
    (clData E (1 / 𝔪') m.im p ν₀).Lapᵀ = (clData E (1 / 𝔪') m.im p ν₀).Lap ∧
    (clData E (1 / 𝔪') m.im p ν₀).Lap * constProj = 0 := by
  obtain ⟨𝔪S, h2S, h4S, hS⟩ := tsNode_scale c C hc hC
  have hc0 : 0 < min 1 c := lt_min one_pos hc
  refine ⟨𝔪S, h2S, h4S, ?_⟩
  intro 𝔪 h𝔪 𝔪' l _ hl hlC E m hfr p ν₀ hs0 hsT hmarg
  obtain ⟨h13, hle, -, hroot0, hR, haux⟩ := hfr
  obtain ⟨h𝔪'1, hcY, hY𝔪, hfield, hc3, hc1⟩ := hS 𝔪 h𝔪 𝔪' E m h13 hle hR
  have h𝔪2 : 2 ≤ 𝔪 := h2S.trans h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪'0 : 0 < 𝔪' := by linarith
  have hY0 : 0 < m.im := lt_of_lt_of_le hc hcY
  unfold tsMargin at hmarg
  obtain ⟨hroot, hsup, hQm⟩ := hmarg
  have hes : Real.exp p.2 ≤ 𝔪 := (Real.exp_le_exp.mpr hsT).trans_eq (Real.exp_log h𝔪0)
  have hl2 : 𝔪 ^ 14 ≤ (l : ℝ) ^ 2 := by
    calc 𝔪 ^ 14 = (𝔪 ^ 7) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hl 2
  have h𝔪14 : 𝔪 ^ 2 ≤ 𝔪 ^ 14 := pow_le_pow_right₀ h𝔪1 (by norm_num)
  have hβ1 : remVar (1 / 𝔪') p.2 ≤ 1 := by
    rw [remVar, Real.exp_neg]
    have h1 : (Real.exp p.2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_exp hs0)
    have h2 : 1 / 𝔪' ≤ 1 := by rw [div_le_one h𝔪'0]; exact h𝔪'1
    calc 1 / 𝔪' * (Real.exp p.2)⁻¹ ≤ 1 * 1 :=
          mul_le_mul h2 h1 (inv_pos.mpr (Real.exp_pos _)).le zero_le_one
      _ = 1 := one_mul 1
  have hβinv : (remVar (1 / 𝔪') p.2)⁻¹ ≤ (l : ℝ) ^ 2 := by
    rw [remVar, Real.exp_neg, mul_inv, inv_inv, one_div, inv_inv]
    calc 𝔪' * Real.exp p.2 ≤ 𝔪 * 𝔪 := mul_le_mul hle hes (Real.exp_pos _).le h𝔪0.le
      _ = 𝔪 ^ 2 := (sq 𝔪).symm
      _ ≤ _ := h𝔪14.trans hl2
  obtain ⟨hy, hν⟩ := tsNode_nfield hc hcY hR.2.2.2.1 hsup
  have hcap : FieldCap (Warm.branchData (1 / (1 / 𝔪')) E (1 / 𝔪') (fun _ => ν₀) p) ((l : ℝ) ^ 2) :=
    fun x => le_trans (hν x) (hfield.trans (h𝔪14.trans hl2))
  have hγ : 0 < 1 / 𝔪' := one_div_pos.mpr h𝔪'0
  obtain ⟨hrdet, hrinv⟩ := tsNode_refQ E (1 / 𝔪') c hγ hc m hroot0 hY0 (fun ξ => (haux ξ).1) p.2 hs0
  have hQinv := tsNode_inv_perturb (by positivity) (by positivity)
    (show 2 / min 1 c * (min 1 c / 8) < 1 by field_simp; norm_num) hrdet hrinv hQm
  have hQinv' : OpNormLe (1 - analyticQ (clData E (1 / 𝔪') m.im p ν₀).G
      (clData E (1 / 𝔪') m.im p ν₀).β)⁻¹ (4 / min 1 c) := by
    have e : 2 / min 1 c / (1 - 2 / min 1 c * (min 1 c / 8)) = 8 / 3 / min 1 c := by
      field_simp; ring
    rw [e] at hQinv
    refine tsNode_op_mono (by positivity) ?_ hQinv.2
    rw [div_le_div_iff_of_pos_right hc0]; norm_num
  obtain ⟨hinvd, hinvb⟩ := tsNode_ninv hγ hY0 hroot hQinv.1 hQinv'
  have hps := tsNode_npoly h𝔪2 hc hCL hlC h𝔪'1 hle hcY hY𝔪 hc3 hc1 hs0 hsT hy
  obtain ⟨hLT, hLP⟩ := tsNode_lap (E := E) hγ hY0 hroot
  exact ⟨⟨h𝔪'1, hcY, hY𝔪, hl2, hc1⟩, hβ1, hβinv, hroot, hinvb, hcap, hinvd, hps, hy, hLT, hLP⟩

/-! ### The reference operator `U_s` at a size with the rest of (19.3) -/

/-- The symbol `c₀a₀` of `𝓛₀` and its bounds under (19.3) [ts:freq]. -/
private theorem tsNode_sym {𝔪 𝔪' E c C : ℝ} {m : ℂ} (h𝔪 : 2 ≤ 𝔪) (hc : 0 < c)
    (h𝔪'1 : 1 ≤ 𝔪') (h𝔪'le : 𝔪' ≤ 𝔪) (hcY : c ≤ m.im) (hc1 : 1 ≤ c * 𝔪)
    (hl : 𝔪 ^ 7 ≤ (l : ℝ)) (hroot : FreeRoot l E (1 / 𝔪') m)
    (hgap : TsGapOrig l 𝔪' E m c C) :
    let d0 := clData E (1 / 𝔪') m.im ((0 : Site l → ℝ), 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    c₀ = m.im ^ 3 / 𝔪' ^ 2 ∧ ∃ A : Site l → ℝ,
      d0.Lap = inverse_circ (fun k => c₀ * A k) ∧ (∀ k, A (-k) = A k) ∧ A 0 = 0 ∧
      (∀ k, k ≠ 0 → 4 * Real.pi ^ 2 * c / (l : ℝ) ^ 2 ≤ c₀ * A k) ∧
      ∀ k, k ≠ 0 → 0 < A k ∧ (A k)⁻¹ ≤ m.im / c * (1 + (1 / 𝔪' * m.im) ^ 2 / freqNorm l k ^ 2) ∧
        (𝔪' ^ (-(3 / 4 : ℝ)) ≤ freqNorm l k → c ≤ A k) := by
  intro d0 c₀
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪'0 : 0 < 𝔪' := by linarith
  have hγ : 0 < 1 / 𝔪' := one_div_pos.mpr h𝔪'0
  obtain ⟨hY0, hc0e, -, hL0⟩ := tsNode_free E (1 / 𝔪') hγ m hroot
  set Y := m.im with hYdef
  have hc₀e : c₀ = Y ^ 3 / 𝔪' ^ 2 := by
    change d0.β / d0.m = _
    rw [hc0e]; field_simp
  have hc₀0 : 0 < c₀ := by rw [hc₀e]; positivity
  set A : Site l → ℝ :=
    fun k => 1 - (freePhat l (1 / 𝔪') (E + ((1 / 𝔪' : ℝ) : ℂ) * m) k).re with hAdef
  have hAe : ∀ k, A (-k) = A k := fun k => by simp only [hAdef, tsNode_Phat_even]
  have hA0 : A 0 = 0 := by
    simp only [hAdef, tsNode_Phat_zero E (1 / 𝔪') hγ m hroot, sub_self]
  have hl0 : (0 : ℝ) < l := lt_of_lt_of_le (by positivity) hl
  have hpi := Real.pi_pos
  have hz : (freeZ 𝔪' E m).im = Y / 𝔪' := Defs_freeZ_im 𝔪' E m
  have hlo : ∀ k : Site l, c * min 1 ((freqNorm l k / (Y / 𝔪')) ^ 2) / Y ≤ A k ∧
      (𝔪' ^ (-(3 / 4 : ℝ)) ≤ freqNorm l k → c ≤ A k) := fun k => by
    obtain ⟨h1, h2, -⟩ := hgap.1 k
    rw [hz] at h2
    exact ⟨h2, h1⟩
  have hv0 : ∀ k : Site l, k ≠ 0 → 2 * Real.pi / l ≤ freqNorm l k ∧ 0 < freqNorm l k :=
    fun k hk => ⟨tsNode_freqNorm_ge k hk, lt_of_lt_of_le (by positivity) (tsNode_freqNorm_ge k hk)⟩
  have hlow : ∀ k : Site l, k ≠ 0 → 4 * Real.pi ^ 2 * c / (l : ℝ) ^ 2 ≤ c₀ * A k := by
    intro k hk
    set w : ℝ := 2 * Real.pi / l / (Y / 𝔪') with hw
    have hw0 : 0 ≤ w := by positivity
    have hw1 : w ≤ 1 := by
      have e : w = 2 * Real.pi * 𝔪' / (l * Y) := by rw [hw]; field_simp
      rw [e, div_le_one (by positivity)]
      have h5 : (32 : ℝ) ≤ 𝔪 ^ 5 := by
        have := pow_le_pow_left₀ (by norm_num) h𝔪 5
        norm_num at this
        exact this
      have h1 : 2 * Real.pi * 𝔪' ≤ 8 * 𝔪 := by
        have h4 := Real.pi_le_four
        exact mul_le_mul (by linarith) h𝔪'le h𝔪'0.le (by norm_num)
      have h2 : 𝔪 ^ 7 * c ≤ l * Y := mul_le_mul hl hcY hc.le hl0.le
      have h3 : 8 * 𝔪 ≤ 𝔪 ^ 7 * c := by
        have e7 : 𝔪 ^ 7 * c = c * 𝔪 * (𝔪 ^ 5 * 𝔪) := by ring
        rw [e7]
        have h6 : 8 * 𝔪 ≤ 𝔪 ^ 5 * 𝔪 := mul_le_mul_of_nonneg_right (by linarith) h𝔪0.le
        exact h6.trans (le_mul_of_one_le_left (by positivity) hc1)
      linarith
    have hwv : w ≤ freqNorm l k / (Y / 𝔪') := by
      rw [hw]
      exact div_le_div_of_nonneg_right (hv0 k hk).1 (by positivity)
    have hmin : w ^ 2 ≤ min 1 ((freqNorm l k / (Y / 𝔪')) ^ 2) :=
      le_min (pow_le_one₀ hw0 hw1) (pow_le_pow_left₀ hw0 hwv 2)
    have hlo' : c * w ^ 2 / Y ≤ A k :=
      le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmin hc.le) hY0.le) (hlo k).1
    have e : 4 * Real.pi ^ 2 * c / (l : ℝ) ^ 2 = c₀ * (c * w ^ 2 / Y) := by
      rw [hc₀e, hw]; field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hlo' hc₀0.le
  refine ⟨hc₀e, A, hL0, hAe, hA0, hlow, fun k hk => ?_⟩
  have hfn := (hv0 k hk).2
  have hApos : 0 < A k := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) (hlow k hk)) hc₀0.le
  refine ⟨hApos, ?_, (hlo k).2⟩
  set v := freqNorm l k / (Y / 𝔪') with hv
  have hv0' : 0 < v := by positivity
  have e : (1 / 𝔪' * Y) ^ 2 / freqNorm l k ^ 2 = (v ^ 2)⁻¹ := by
    rw [hv]; field_simp
  rw [e]
  have hmin0 : 0 < min 1 (v ^ 2) := lt_min one_pos (by positivity)
  have h1 := inv_anti₀ (div_pos (mul_pos hc hmin0) hY0) (hlo k).1
  refine h1.trans ?_
  rw [inv_div, ← div_div, div_eq_mul_inv (Y / c)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hi : 0 ≤ (v ^ 2)⁻¹ := by positivity
  rcases le_total 1 (v ^ 2) with h | h
  · rw [min_eq_left h, inv_one]; linarith
  · rw [min_eq_right h]; linarith

/-- The form facts of `U_s` of (13.1) [cl:reference] under (19.3) [ts:freq]. -/
private theorem tsNode_Us {𝔪 𝔪' E c C s : ℝ} {m : ℂ} (h𝔪 : 2 ≤ 𝔪) (hc : 0 < c)
    (h𝔪'1 : 1 ≤ 𝔪') (h𝔪'le : 𝔪' ≤ 𝔪) (hcY : c ≤ m.im) (hc1 : 1 ≤ c * 𝔪)
    (hl : 𝔪 ^ 7 ≤ (l : ℝ)) (hroot : FreeRoot l E (1 / 𝔪') m)
    (hgap : TsGapOrig l 𝔪' E m c C) (hs0 : 0 ≤ s) (hsT : s ≤ Real.log 𝔪) :
    let d0 := clData E (1 / 𝔪') m.im ((0 : Site l → ℝ), 0) (fun _ => m)
    let U := refU d0.Lap (d0.β / d0.m) s
    Uᵀ = U ∧ LoewnerLe 0 U ∧ U * constProj = 0 ∧ IsUnit (U + constProj).det ∧
      LoewnerLe U ((((l : ℝ) ^ 2) ^ 2) • (1 : Matrix (Site l) (Site l) ℝ)) := by
  intro d0 U
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪'0 : 0 < 𝔪' := by linarith
  obtain ⟨hc₀e, A, hLc, hAe, hA0, hlow, hA⟩ := tsNode_sym h𝔪 hc h𝔪'1 h𝔪'le hcY hc1 hl hroot hgap
  set Y := m.im with hYdef
  set V : ℝ := (l : ℝ) ^ 2 with hV
  set c₀ : ℝ := d0.β / d0.m with hc₀
  have hY0 : 0 < Y := lt_of_lt_of_le hc hcY
  have hc₀0 : 0 < c₀ := by rw [show c₀ = Y ^ 3 / 𝔪' ^ 2 from hc₀e]; positivity
  obtain ⟨hUe, hUT, hU0, hUP, hUdet⟩ :=
    tsNode_refU A hAe hA0 (fun k hk => (hA k hk).1) c₀ hc₀0 d0.Lap hLc s hs0
  refine ⟨hUT, hU0, hUP, hUdet, ?_⟩
  have hV14 : 𝔪 ^ 14 ≤ V := by
    calc 𝔪 ^ 14 = (𝔪 ^ 7) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hl 2
  have h𝔪V : 2 * 𝔪 ≤ V := by
    refine le_trans ?_ hV14
    calc 2 * 𝔪 ≤ 𝔪 * 𝔪 := mul_le_mul_of_nonneg_right h𝔪 h𝔪0.le
      _ = 𝔪 ^ 2 := (sq 𝔪).symm
      _ ≤ 𝔪 ^ 14 := pow_le_pow_right₀ h𝔪1 (by norm_num)
  have hV0 : 0 < V := by linarith
  have hcinv : c⁻¹ ≤ 𝔪 := by
    rw [inv_le_iff_one_le_mul₀ hc, mul_comm]; exact hc1
  have hsym : ∀ k : Site l, (if k = 0 then 0 else
      (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1)) ≤ V ^ 2 := by
    intro k
    split_ifs with hk
    · positivity
    have hpi := Real.pi_gt_three
    have h1 : (c₀ * A k)⁻¹ ≤ V * 𝔪 := by
      have h2 : c / V ≤ c₀ * A k := by
        refine le_trans (div_le_div_of_nonneg_right ?_ hV0.le) (hlow k hk)
        exact le_mul_of_one_le_left hc.le (by nlinarith)
      have h3 := inv_anti₀ (by positivity) h2
      rw [inv_div, div_eq_mul_inv] at h3
      exact h3.trans (mul_le_mul_of_nonneg_left hcinv hV0.le)
    have h4 : c₀⁻¹ * (Real.exp s - 1) ≤ 𝔪 ^ 6 := by
      have hes : Real.exp s ≤ 𝔪 := (Real.exp_le_exp.mpr hsT).trans_eq (Real.exp_log h𝔪0)
      have h5 : c₀⁻¹ ≤ 𝔪 ^ 5 := by
        rw [show c₀ = Y ^ 3 / 𝔪' ^ 2 from hc₀e, inv_div]
        have h6 : 𝔪' ^ 2 / Y ^ 3 ≤ 𝔪 ^ 2 / c ^ 3 :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ h𝔪'0.le h𝔪'le 2) (by positivity)
            (pow_le_pow_left₀ hc.le hcY 3)
        refine h6.trans ?_
        rw [div_eq_mul_inv, ← inv_pow, show 𝔪 ^ 5 = 𝔪 ^ 2 * 𝔪 ^ 3 by ring]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (inv_nonneg.mpr hc.le) hcinv 3) (sq_nonneg _)
      calc c₀⁻¹ * (Real.exp s - 1) ≤ 𝔪 ^ 5 * 𝔪 :=
            mul_le_mul h5 (by linarith) (by linarith [Real.one_le_exp hs0]) (by positivity)
        _ = 𝔪 ^ 6 := by ring
    have h7 : 𝔪 ^ 6 ≤ V := le_trans (pow_le_pow_right₀ h𝔪1 (by norm_num)) hV14
    have h8 : V * 𝔪 + V ≤ V ^ 2 := by
      have h9 : 𝔪 + 1 ≤ V := by linarith
      calc V * 𝔪 + V = V * (𝔪 + 1) := by ring
        _ ≤ V * V := mul_le_mul_of_nonneg_left h9 hV0.le
        _ = V ^ 2 := (sq V).symm
    linarith
  intro f
  rw [show U = _ from hUe, show (V ^ 2) • (1 : Matrix (Site l) (Site l) ℝ) =
    inverse_circ (fun _ : Site l => V ^ 2) by
      rw [← tsNode_circ_one, ← tsNode_circ_smul]
      congr 1
      funext k
      simp]
  exact tsNode_quad_mono _ _ hsym f

/-- `U/2 ≼ 𝒦 ≼ 2U` from `(7/8)U⁻¹ ≼ 𝓛 ≼ (9/8)U⁻¹` on the range of `Π₀`. -/
private theorem tsNode_nlap {U L : Matrix (Site l) (Site l) ℝ} (hUT : Uᵀ = U)
    (hU0 : LoewnerLe 0 U) (hUP : U * constProj = 0) (hUdet : IsUnit (U + constProj).det)
    (hLT : Lᵀ = L) (hLP : L * constProj = 0)
    (hLlo : LoewnerLe ((7 / 8 : ℝ) • offConstInv U) L)
    (hLhi : LoewnerLe L ((9 / 8 : ℝ) • offConstInv U)) :
    IsUnit (L + constProj).det ∧ LoewnerLe 0 (offConstInv L) ∧
      LoewnerLe ((1 / 2 : ℝ) • U) (offConstInv L) ∧ LoewnerLe (offConstInv L) ((2 : ℝ) • U) := by
  obtain ⟨-, hBP, -, hUB, -, hBT⟩ := tsNode_K hUT hUP hUdet
  obtain ⟨hBB, hBdet⟩ := tsNode_offInv_offInv hUT hUP hUdet
  set B := offConstInv U with hBdef
  have hB0 : LoewnerLe 0 B := fun f => by
    rw [Matrix.zero_mulVec, dotProduct_zero]
    have e : Bᵀ * U * B = B := by
      rw [hBT, Matrix.mul_assoc, hUB, offConst, Matrix.mul_sub, Matrix.mul_one, hBP, sub_zero]
    have := tsNode_dot_conj B U f
    rw [e] at this
    rw [this]
    have h := hU0 (B *ᵥ f)
    rwa [Matrix.zero_mulVec, dotProduct_zero] at h
  have h78 : LoewnerLe 0 ((7 / 8 : ℝ) • B) := by
    simpa using tsNode_smul_le hB0 (show (0 : ℝ) ≤ 7 / 8 by norm_num)
  have hL0 : LoewnerLe 0 L := tsNode_le_trans h78 hLlo
  obtain ⟨hs78, hdet78⟩ := tsNode_offInv_smul hBT hBP hBdet (show (7 / 8 : ℝ) ≠ 0 by norm_num)
  obtain ⟨hs98, -⟩ := tsNode_offInv_smul hBT hBP hBdet (show (9 / 8 : ℝ) ≠ 0 by norm_num)
  have hT78 : ((7 / 8 : ℝ) • B)ᵀ = (7 / 8 : ℝ) • B := by rw [transpose_smul, hBT]
  have hT98 : ((9 / 8 : ℝ) • B)ᵀ = (9 / 8 : ℝ) • B := by rw [transpose_smul, hBT]
  have hP78 : ((7 / 8 : ℝ) • B) * constProj = 0 := by rw [Matrix.smul_mul, hBP, smul_zero]
  have hP98 : ((9 / 8 : ℝ) • B) * constProj = 0 := by rw [Matrix.smul_mul, hBP, smul_zero]
  have hLdet : IsUnit (L + constProj).det := tsNode_det_of_le hT78 hLT h78 hLP hdet78 hLlo
  have hup := loewner_offConstInv_anti hT78 hLT h78 hP78 hLP hdet78 hLlo
  rw [hs78, hBB] at hup
  have hlo := loewner_offConstInv_anti hLT hT98 hL0 hLP hP98 hLdet hLhi
  rw [hs98, hBB] at hlo
  have hK0 : LoewnerLe 0 (offConstInv L) :=
    tsNode_le_trans (by simpa using tsNode_smul_le hU0 (show (0 : ℝ) ≤ (9 / 8)⁻¹ by norm_num)) hlo
  exact ⟨hLdet, hK0, tsNode_le_trans (tsNode_smul_mono hU0 (by norm_num)) hlo,
    tsNode_le_trans hup (tsNode_smul_mono hU0 (by norm_num))⟩

private theorem tsNode_rho {V c aρ : ℝ} (hV : 1 ≤ V) (hc : 0 < c) (haρ : 19 ≤ aρ)
    (hVc : 4000 / c ≤ V) :
    0 < V ^ (-aρ) ∧ V ^ (-aρ) ≤ 1 / (1000 * (4 / c)) * V ^ (-18 : ℝ) := by
  have hV0 : 0 < V := by linarith
  refine ⟨Real.rpow_pos_of_pos hV0 _, ?_⟩
  calc V ^ (-aρ) ≤ V ^ ((-1 : ℝ) + (-18 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hV (by linarith)
    _ = V ^ (-1 : ℝ) * V ^ (-18 : ℝ) := Real.rpow_add hV0 _ _
    _ ≤ 1 / (1000 * (4 / c)) * V ^ (-18 : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hV0.le _)
      rw [Real.rpow_neg_one, show 1 / (1000 * (4 / c)) = c / 4000 by field_simp; ring]
      rw [div_le_iff₀ hc] at hVc
      rw [inv_le_iff_one_le_mul₀ hV0]
      linarith

/-- §19.2 at a node: under the node conditions of a trial, the continuation step from `ν₀` is a
branch on its step ball with the inverse cap `C_a = 4/min(1, c)` and polynomial size, and
`1/2 ≤ y ≤ 2`; at a size with the rest of (19.3) [ts:freq] and the form conditions
`(7/8)𝓛̄_s ≼ 𝓛 ≼ (9/8)𝓛̄_s`, also `U_s/2 ≼ 𝓛⁻¹ ≼ 2U_s`. -/
theorem tsNode_branch (c C CL aρ : ℝ) :
    0 < c → 0 < C → 7 ≤ CL → 19 ≤ aρ → ∃ 𝔪₁ : ℝ, 0 < 𝔪₁ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ 𝔪' : ℝ, ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ (E : ℝ) (m : ℂ), TsNodeFrame L 𝔪 𝔪' E m c C →
    ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ), 0 ≤ p.2 → p.2 ≤ Real.log 𝔪 →
    tsMargin E 𝔪' c m p ν₀ →
    let V := (L : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    let Ca := 4 / min 1 c
    let U : Set ((Site L → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| <
      1 / (1000 * Ca) * V ^ (-18 : ℝ) * ρ}
    let ν : (Site L → ℝ) × ℝ → Site L → ℂ := fun q => (contStep E (1 / 𝔪') ρ q ν₀).getD 0
    let d := clData E (1 / 𝔪') m.im p ν₀
    let d0 := clData E (1 / 𝔪') m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    BranchState E (1 / 𝔪') m.im (2 * CL + 10) Ca 𝔪 ν U p ∧ ν p = ν₀ ∧
      (∀ q ∈ U, (contStep E (1 / 𝔪') ρ q ν₀).isSome) ∧
      (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) ∧
      (TsGapOrig L 𝔪' E m c C → comparisonNode_margin E 𝔪' c m p ν₀ →
        LoewnerLe ((1 / 2 : ℝ) • refU d0.Lap c₀ p.2) (offConstInv d.Lap) ∧
        LoewnerLe (offConstInv d.Lap) ((2 : ℝ) • refU d0.Lap c₀ p.2)) := by
  intro hc hC hCL haρ
  obtain ⟨𝔪N, hN2, hNc, hN⟩ := tsNode_node c C CL hc hC hCL
  have hc0 : 0 < min 1 c := lt_min one_pos hc
  have hCa : 1 ≤ 4 / min 1 c := by
    rw [le_div_iff₀ hc0]; linarith [min_le_left 1 c]
  obtain ⟨Cd, A, -, -, hbr⟩ := contStep_branch (4 / min 1 c) hCa
  refine ⟨𝔪N, by linarith, ?_⟩
  intro 𝔪 h𝔪 𝔪' L _ _ hl hlC E m hfr p ν₀ hs0 hsT hmarg V ρ Ca U ν d d0 c₀
  obtain ⟨⟨h𝔪'1, hcY, -, hl2, hc1⟩, -, hβinv, hroot, hinvb, hcap, hinvd, hps, hy, hLT, hLP⟩ :=
    hN 𝔪 h𝔪 𝔪' L hl hlC E m hfr p ν₀ hs0 hsT hmarg
  have h𝔪2 : 2 ≤ 𝔪 := hN2.trans h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪'0 : 0 < 𝔪' := by linarith
  have hγ : 0 < 1 / 𝔪' := one_div_pos.mpr h𝔪'0
  have h𝔪V : 𝔪 ≤ V := le_trans (le_self_pow₀ h𝔪1 (by norm_num)) hl2
  obtain ⟨hρ0, hρle⟩ := tsNode_rho (V := V) (le_trans h𝔪1 h𝔪V) hc0 haρ
    (le_trans (h𝔪.trans' hNc) h𝔪V)
  obtain ⟨hbranch, hpU, hνp, hstep, -, -⟩ := hbr L E (1 / 𝔪') V ρ p ν₀ hγ le_rfl hβinv hroot
    hinvb hcap hρ0 hρle
  have hcl : branchCl E (1 / 𝔪') m.im ν p = d := congrArg (clData E (1 / 𝔪') m.im p) hνp
  refine ⟨⟨hγ, lt_of_lt_of_le hc hcY, by linarith, hbranch, hpU, by rw [hcl]; exact hinvd,
    by rw [hcl]; exact hps⟩, hνp, fun q hq => ?_, fun x => ⟨by linarith [(hy x).1],
    by linarith [(hy x).2]⟩, fun hgap hcm => ?_⟩
  · rw [(hstep q hq).1]
    rfl
  · obtain ⟨-, hle, -, hroot0, -, -⟩ := hfr
    obtain ⟨hUT, hU0, hUP, hUdet, -⟩ := tsNode_Us h𝔪2 hc h𝔪'1 hle hcY hc1 hl hroot0 hgap hs0 hsT
    unfold comparisonNode_margin at hcm
    obtain ⟨-, -, -, hLlo, hLhi⟩ := hcm
    obtain ⟨-, -, hKlo, hKhi⟩ := tsNode_nlap hUT hU0 hUP hUdet hLT hLP hLlo hLhi
    exact ⟨hKlo, hKhi⟩

/-! ### Derivative caps on the step ball -/

private theorem tsNode_entry {M : Matrix (Site l) (Site l) ℝ} (hM : Mᵀ = M) (h0 : LoewnerLe 0 M)
    {t : ℝ} (h1 : LoewnerLe M (t • 1)) (a b : Site l) : |M a b| ≤ t := by
  have hf : ∀ i j : Site l, Pi.single i (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single j 1) = M i j := fun i j => by
    simp [mulVec, dotProduct, Pi.single_apply]
  have hsym : M b a = M a b := by
    have := congrFun (congrFun hM a) b
    rwa [transpose_apply] at this
  have q0 : ∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (M *ᵥ f) := fun f => by
    have := h0 f
    rwa [Matrix.zero_mulVec, dotProduct_zero] at this
  have q1 : ∀ f : Site l → ℝ, f ⬝ᵥ (M *ᵥ f) ≤ t * (f ⬝ᵥ f) := fun f => by
    have := h1 f
    rwa [tsNode_form_smul, Matrix.one_mulVec] at this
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

private theorem tsNode_W (p : (Site l → ℝ) × ℝ) (r : ℝ) :
    IsOpen {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < r} ∧
      Convex ℝ {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < r} ∧
      ∀ q : (Site l → ℝ) × ℝ, ‖q - p‖ ≤ ‖q.1 - p.1‖ + |q.2 - p.2| := by
  refine ⟨isOpen_lt (by fun_prop) continuous_const, ?_, fun q => ?_⟩
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    obtain rfl : b = 1 - a := by linarith
    have e1 : (a • x + (1 - a) • y).1 - p.1 = a • (x.1 - p.1) + (1 - a) • (y.1 - p.1) := by
      simp only [Prod.fst_add, Prod.smul_fst]; module
    have e2 : (a • x + (1 - a) • y).2 - p.2 = a * (x.2 - p.2) + (1 - a) * (y.2 - p.2) := by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
    have n1 : ‖(a • x + (1 - a) • y).1 - p.1‖ ≤ a * ‖x.1 - p.1‖ + (1 - a) * ‖y.1 - p.1‖ := by
      rw [e1]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have n2 : |(a • x + (1 - a) • y).2 - p.2| ≤ a * |x.2 - p.2| + (1 - a) * |y.2 - p.2| := by
      rw [e2]
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    rcases le_total (‖x.1 - p.1‖ + |x.2 - p.2|) (‖y.1 - p.1‖ + |y.2 - p.2|) with h | h
    · nlinarith
    · nlinarith
  · refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
    · rw [Prod.fst_sub]; linarith [abs_nonneg (q.2 - p.2)]
    · rw [Prod.snd_sub, Real.norm_eq_abs]; linarith [norm_nonneg (q.1 - p.1)]

/-- Entrywise perturbation of `(F + Π)⁻¹` along a convex open set. -/
private theorem tsNode_Kpert {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℝ}
    {W : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ} (hWo : IsOpen W) (hWc : Convex ℝ W)
    (hp : p ∈ W) (hF : ∀ a b, ContDiffOn ℝ 3 (fun q => F q a b) W) {K₁ K r : ℝ}
    (hD : ∀ q ∈ W, ∀ a b, ‖iteratedFDeriv ℝ 1 (fun q' => F q' a b) q‖ ≤ K₁)
    (hr : ∀ q ∈ W, ‖q - p‖ ≤ r) (hpdet : IsUnit (F p + constProj).det)
    (hK : ∀ a b, |(F p + (constProj : Matrix (Site l) (Site l) ℝ))⁻¹ a b| ≤ K)
    (hsmall : (Fintype.card (Site l) : ℝ) ^ 2 * K * (K₁ * r) ≤ 1 / 2) :
    ∀ q ∈ W, IsUnit (F q + constProj).det ∧
      ∀ a b, |(F q + (constProj : Matrix (Site l) (Site l) ℝ))⁻¹ a b| ≤
        2 * Fintype.card (Site l) * K := by
  intro q hq
  obtain ⟨a0⟩ : Nonempty (Site l) := inferInstance
  have hK₁ : 0 ≤ K₁ := (norm_nonneg _).trans (hD p hp a0 a0)
  have hE : ∀ a b, |(F q - F p) a b| ≤ K₁ * r := fun a b => by
    have h := hWc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun q' => F q' a b)
      (fun x hx => ((hF a b).contDiffAt (hWo.mem_nhds hx)).differentiableAt (by norm_num))
      (fun x hx => by rw [← norm_iteratedFDeriv_one]; exact hD x hx a b) hp hq
    rw [Real.norm_eq_abs] at h
    rw [Matrix.sub_apply]
    exact h.trans (mul_le_mul_of_nonneg_left (hr q hq) hK₁)
  have e : F p + constProj + (F q - F p) = F q + constProj := by abel
  have h := matrix_inv_perturb hpdet hK hE hsmall
  rw [e] at h
  exact h

private theorem tsNode_cast {g : (Site l → ℝ) × ℝ → ℝ} {W : Set ((Site l → ℝ) × ℝ)}
    (hWo : IsOpen W) (hg : ContDiffOn ℝ 3 g W) {B : ℝ}
    (hB : ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j g q‖ ≤ B) :
    ContDiffOn ℝ 3 (fun q => (g q : ℂ)) W ∧
      ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j (fun q => (g q : ℂ)) q‖ ≤ B := by
  have e : (fun q => (g q : ℂ)) = Complex.ofRealLI ∘ g := rfl
  refine ⟨Complex.ofRealCLM.contDiff.comp_contDiffOn hg, fun q hq j hj => ?_⟩
  rw [e, LinearIsometry.norm_iteratedFDeriv_comp_left Complex.ofRealLI
    (hg.contDiffAt (hWo.mem_nhds hq)) (by exact_mod_cast (Finset.mem_Icc.mp hj).2)]
  exact hB q hq j hj

/-- Derivative caps for the entries of `diag(ν/Y)`, `Y ≥ c' > 0`. -/
private theorem tsNode_diag {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {W : Set ((Site l → ℝ) × ℝ)}
    (hWo : IsOpen W) (hν : ContDiffOn ℝ 3 ν W) {Y c' B : ℝ} (hc' : 0 < c') (hY : c' ≤ Y)
    (hB0 : 0 ≤ B) (hB : ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j ν q‖ ≤ B)
    (a b : Site l) :
    ContDiffOn ℝ 3 (fun q => diagonal (fun x => ν q x / (Y : ℂ)) a b) W ∧
      ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3,
        ‖iteratedFDeriv ℝ j (fun q => diagonal (fun x => ν q x / (Y : ℂ)) a b) q‖ ≤ B / c' := by
  by_cases hab : a = b
  · subst hab
    set L : (Site l → ℂ) →L[ℝ] ℂ := (Y⁻¹ : ℝ) • ContinuousLinearMap.proj a with hL
    have e : (fun q => diagonal (fun x => ν q x / (Y : ℂ)) a a) = L ∘ ν := by
      funext q
      simp only [diagonal_apply_eq, Function.comp_apply, hL, smul_apply,
        ContinuousLinearMap.proj_apply, Complex.real_smul, Complex.ofReal_inv]
      rw [div_eq_inv_mul]
    have hY0 : 0 < Y := lt_of_lt_of_le hc' hY
    have hLn : ‖L‖ ≤ c'⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc'.le) fun v => ?_
      rw [hL, smul_apply, ContinuousLinearMap.proj_apply, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr hY0).le]
      exact mul_le_mul (inv_anti₀ hc' hY) (norm_le_pi_norm v a) (norm_nonneg _)
        (inv_nonneg.mpr hc'.le)
    rw [e]
    refine ⟨L.contDiff.comp_contDiffOn hν, fun q hq j hj => ?_⟩
    refine (L.norm_iteratedFDeriv_comp_left (hν.contDiffAt (hWo.mem_nhds hq))
      (by exact_mod_cast (Finset.mem_Icc.mp hj).2)).trans ?_
    rw [div_eq_inv_mul]
    exact mul_le_mul hLn (hB q hq j hj) (norm_nonneg _) (inv_nonneg.mpr hc'.le)
  · have e : (fun q => diagonal (fun x => ν q x / (Y : ℂ)) a b) = fun _ => (0 : ℂ) := by
      funext q
      exact diagonal_apply_ne _ hab
    rw [e]
    refine ⟨contDiffOn_const, fun q _ j hj => ?_⟩
    rw [iteratedFDeriv_const_of_ne (by have := (Finset.mem_Icc.mp hj).1; omega), Pi.zero_apply,
      norm_zero]
    exact div_nonneg hB0 hc'.le

/-- §19.2 at a node: the derivative caps on the step ball `‖Z' − Z‖_∞ + |s' − s| < V^{−A₁}/C₁`,
`V = L²`. Under the node conditions of a trial the step succeeds on the ball and the entries
of `ν/Y` and `Q` are `C³` there with derivatives of order `1` to `3` at most `C₁V^{A₁}`; at a
size with the rest of (19.3) [ts:freq] and the form conditions, also those of `𝒦 = 𝓛⁻¹`. -/
theorem tsNode_caps (c C CL aρ : ℝ) :
    0 < c → 0 < C → 7 ≤ CL → 19 ≤ aρ →
    ∃ C₁ A₁ 𝔪₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ 𝔪' : ℝ, ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ (E : ℝ) (m : ℂ), TsNodeFrame L 𝔪 𝔪' E m c C →
    ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ), 0 ≤ p.2 → p.2 ≤ Real.log 𝔪 →
    tsMargin E 𝔪' c m p ν₀ →
    let V := (L : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    let W : Set ((Site L → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C₁ * V ^ (-A₁)}
    (∀ q ∈ W, (contStep E (1 / 𝔪') ρ q ν₀).isSome) ∧
      ∀ X ∈ comparisonNode_obs (l := L),
        (X ∈ tsNodeObs (l := L) ∨
          TsGapOrig L 𝔪' E m c C ∧ comparisonNode_margin E 𝔪' c m p ν₀) →
        ∀ a b : Site L,
        ContDiffOn ℝ 3 (fun q => comparisonNode_fn E (1 / 𝔪') m.im ρ X ν₀ q a b) W ∧
        ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3,
          ‖iteratedFDeriv ℝ j (fun q' => comparisonNode_fn E (1 / 𝔪') m.im ρ X ν₀ q' a b) q‖ ≤
            C₁ * V ^ A₁ := by
  intro hc hC hCL haρ
  obtain ⟨𝔪N, hN2, hNc, hN⟩ := tsNode_node c C CL hc hC hCL
  have hc0 : 0 < min 1 c := lt_min one_pos hc
  have hCa : 1 ≤ 4 / min 1 c := by
    rw [le_div_iff₀ hc0]; linarith [min_le_left 1 c]
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := contStep_branch (4 / min 1 c) hCa
  obtain ⟨Cd', A', hCd', hA', hcaps⟩ := branch_caps (4 / min 1 c) hCa
  obtain ⟨Ck, hCk, hkcaps⟩ := offConstInv_caps
  set Ca := 4 / min 1 c with hCadef
  set M := max 1 Cd' with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMd : Cd' ≤ M := le_max_right _ _
  set C₁ := 1000 * Ca + 8 * M + Cd + Cd / min 1 c + Cd' + 1296 * Ck * M ^ 3 + 1 with hC₁
  set A₁ := 22 + aρ + A + 3 * A' with hA₁
  have hCa0 : 0 < Ca := by positivity
  have hM0 : 0 < M := by linarith
  have h1 : 0 ≤ 1000 * Ca := by positivity
  have h2 : 0 ≤ 8 * M := by positivity
  have h3 : 0 ≤ Cd / min 1 c := by positivity
  have h4 : 0 ≤ 1296 * Ck * M ^ 3 := by positivity
  obtain ⟨hb1, hb2, hb3, hb3', hb4, hb5, hC₁1⟩ : 1000 * Ca ≤ C₁ ∧ 8 * M ≤ C₁ ∧ Cd ≤ C₁ ∧
      Cd / min 1 c ≤ C₁ ∧ Cd' ≤ C₁ ∧ 1296 * Ck * M ^ 3 ≤ C₁ ∧ 1 ≤ C₁ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hC₁] <;> linarith
  have hC₁0 : 0 < C₁ := by linarith
  refine ⟨C₁, A₁, 𝔪N, hC₁1, by rw [hA₁]; linarith, ?_⟩
  intro 𝔪 h𝔪 𝔪' L _ _ hl hlC E m hfr p ν₀ hs0 hsT hmarg V ρ W
  obtain ⟨⟨h𝔪'1, hcY, hY𝔪, hl2, hc1⟩, hβ1, hβinv, hroot, hinvb, hcap, -, -, -, hLT, hLP⟩ :=
    hN 𝔪 h𝔪 𝔪' L hl hlC E m hfr p ν₀ hs0 hsT hmarg
  have h𝔪2 : 2 ≤ 𝔪 := hN2.trans h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪'0 : 0 < 𝔪' := by linarith
  have h𝔪V : 𝔪 ≤ V := le_trans (le_self_pow₀ h𝔪1 (by norm_num)) hl2
  have hV1 : 1 ≤ V := le_trans h𝔪1 h𝔪V
  have hV0 : 0 < V := by linarith
  obtain ⟨hρ0, hρle⟩ := tsNode_rho (V := V) hV1 hc0 haρ (le_trans (h𝔪.trans' hNc) h𝔪V)
  have hγ : (0 : ℝ) < 1 / 𝔪' := one_div_pos.mpr h𝔪'0
  have hγ1 : 1 / 𝔪' ≤ V := le_trans (by rw [div_le_one h𝔪'0]; exact h𝔪'1) hV1
  obtain ⟨⟨hUo, hνc, -⟩, hpU, hνp, hstep, -, hder⟩ := hbr L E (1 / 𝔪') V ρ p ν₀ hγ le_rfl hβinv
    hroot hinvb hcap hρ0 hρle
  have hcp := hcaps L E (1 / 𝔪') m.im V ρ p ν₀ hγ le_rfl hβinv hγ1 (hβ1.trans hV1)
    (lt_of_lt_of_le hc hcY) (hY𝔪.trans h𝔪V) hroot hinvb hcap hρ0 hρle
  set U : Set ((Site L → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| <
      1 / (1000 * Ca) * V ^ (-18 : ℝ) * ρ} with hUdef
  set ν : (Site L → ℝ) × ℝ → Site L → ℂ := fun q => (contStep E (1 / 𝔪') ρ q ν₀).getD 0 with hνdef
  -- the radius
  set r := 1 / C₁ * V ^ (-A₁) with hr
  have hVA : ∀ a b : ℝ, a ≤ b → V ^ a ≤ V ^ b := fun a b h => Real.rpow_le_rpow_of_exponent_le hV1 h
  have hr0 : 0 < r := by positivity
  have hrU : r ≤ 1 / (1000 * Ca) * V ^ (-18 : ℝ) * ρ := by
    change r ≤ 1 / (1000 * Ca) * V ^ (-18 : ℝ) * V ^ (-aρ)
    rw [mul_assoc, ← Real.rpow_add hV0]
    exact mul_le_mul (one_div_le_one_div_of_le (by positivity) hb1)
      (hVA _ _ (by rw [hA₁]; linarith)) (by positivity) (by positivity)
  obtain ⟨hWo, hWc, hWn⟩ := tsNode_W p r
  have hWU : W ⊆ U := fun q hq => lt_of_lt_of_le hq hrU
  have hpW : p ∈ W := by
    change ‖p.1 - p.1‖ + |p.2 - p.2| < r
    simp [hr0]
  have hcapν : Cd * V ^ A ≤ C₁ * V ^ A₁ :=
    mul_le_mul hb3 (hVA _ _ (by rw [hA₁]; linarith)) (by positivity) hC₁0.le
  have hcapν' : Cd * V ^ A / min 1 c ≤ C₁ * V ^ A₁ := by
    rw [mul_div_right_comm]
    exact mul_le_mul hb3' (hVA _ _ (by rw [hA₁]; linarith)) (by positivity) hC₁0.le
  have hcapQ : Cd' * V ^ A' ≤ C₁ * V ^ A₁ :=
    mul_le_mul hb4 (hVA _ _ (by rw [hA₁]; linarith)) (by positivity) hC₁0.le
  let Good := fun (X : RespData L → Matrix (Site L) (Site L) ℂ) (a b : Site L) =>
    ContDiffOn ℝ 3 (fun q => comparisonNode_fn E (1 / 𝔪') m.im ρ X ν₀ q a b) W ∧
      ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j
        (fun q' => comparisonNode_fn E (1 / 𝔪') m.im ρ X ν₀ q' a b) q‖ ≤ C₁ * V ^ A₁
  -- the field
  have hdiag : ∀ a b, Good (fun d => diagonal d.ν) a b := fun a b => by
    obtain ⟨h5, h6⟩ := tsNode_diag hWo (hνc.mono hWU) (Y := m.im) (c' := min 1 c) hc0
      ((min_le_right _ _).trans hcY) (B := Cd * V ^ A) (by positivity)
      (fun q hq j hj => (hder q (hWU hq) j hj).1) a b
    exact ⟨h5, fun q hq j hj => (h6 q hq j hj).trans hcapν'⟩
  -- `Q`
  have hQ : ∀ a b, Good (fun d => analyticQ d.G d.β) a b := fun a b =>
    ⟨(hcp a b).1.mono hWU, fun q hq j hj => ((hcp a b).2.2 q (hWU hq) j hj).1.trans hcapQ⟩
  -- `𝒦 = 𝓛⁻¹`
  have hK : TsGapOrig L 𝔪' E m c C → comparisonNode_margin E 𝔪' c m p ν₀ → ∀ a b,
      Good (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) a b := by
    intro hgap hcm
    obtain ⟨-, hle, -, hroot0, -, -⟩ := hfr
    obtain ⟨hUT, hU0, hUP, hUdet, hUhi⟩ := tsNode_Us h𝔪2 hc h𝔪'1 hle hcY hc1 hl hroot0 hgap hs0 hsT
    unfold comparisonNode_margin at hcm
    obtain ⟨-, -, -, hLlo, hLhi⟩ := hcm
    obtain ⟨hLdet, hK0, -, hKhi⟩ := tsNode_nlap hUT hU0 hUP hUdet hLT hLP hLlo hLhi
    set F : (Site L → ℝ) × ℝ → Matrix (Site L) (Site L) ℝ :=
      fun q => (branchCl E (1 / 𝔪') m.im ν q).Lap
      with hF
    have hFp : F p = (clData E (1 / 𝔪') m.im p ν₀).Lap := by
      change (clData E (1 / 𝔪') m.im p (ν p)).Lap = _
      rw [show ν p = ν₀ from hνp]
    have hK₁ : ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3, ∀ a b,
        ‖iteratedFDeriv ℝ j (fun q' => F q' a b) q‖ ≤ M * V ^ A' := fun q hq j hj a b =>
      ((hcp a b).2.2 q (hWU hq) j hj).2.trans
        (mul_le_mul_of_nonneg_right hMd (Real.rpow_nonneg hV0.le _))
    obtain ⟨hKP0, -, -, -, -, hKT⟩ := tsNode_K hLT hLP hLdet
    have hcard : (Fintype.card (Site L) : ℝ) = V := typicalImproveSteps_card
    have hKp : ∀ a b, |(F p + (constProj : Matrix (Site L) (Site L) ℝ))⁻¹ a b| ≤ 3 * V ^ 2 := by
      intro a b
      rw [hFp, hKP0, Matrix.add_apply]
      have h5 := tsNode_entry hKT hK0 (tsNode_le_trans hKhi (by
          have := tsNode_smul_le hUhi (show (0 : ℝ) ≤ 2 by norm_num)
          rwa [smul_smul] at this)) a b
      have h6 : |(constProj : Matrix (Site L) (Site L) ℝ) a b| ≤ 1 := by
        simp only [constProj, of_apply, abs_inv, Nat.abs_cast]
        exact inv_le_one_of_one_le₀ (by rw [hcard]; exact hV1)
      have h7 : 1 ≤ V ^ 2 := one_le_pow₀ hV1
      calc _ ≤ |offConstInv (clData E (1 / 𝔪') m.im p ν₀).Lap a b| +
            |(constProj : Matrix (Site L) (Site L) ℝ) a b| := abs_add_le _ _
        _ ≤ 2 * V ^ 2 + 1 := add_le_add h5 h6
        _ ≤ 3 * V ^ 2 := by linarith
    have hsmall : (Fintype.card (Site L) : ℝ) ^ 2 * (3 * V ^ 2) * (M * V ^ A' * r) ≤ 1 / 2 := by
      have e : M * V ^ A' * r ≤ (V ^ 4)⁻¹ / 8 := by
        have h5 : r ≤ 1 / (8 * M) * V ^ (-(4 + A')) := by
          exact mul_le_mul (one_div_le_one_div_of_le (by positivity) hb2)
            (hVA _ _ (by rw [hA₁]; linarith)) (by positivity) (by positivity)
        have h6 : V ^ A' * V ^ (-(4 + A')) = (V ^ 4)⁻¹ := by
          rw [← Real.rpow_add hV0, show A' + -(4 + A') = -((4 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_neg hV0.le, Real.rpow_natCast]
        calc M * V ^ A' * r ≤ M * V ^ A' * (1 / (8 * M) * V ^ (-(4 + A'))) :=
              mul_le_mul_of_nonneg_left h5 (by positivity)
          _ = (V ^ A' * V ^ (-(4 + A'))) / 8 := by field_simp
          _ = _ := by rw [h6]
      rw [hcard]
      calc V ^ 2 * (3 * V ^ 2) * (M * V ^ A' * r) ≤ V ^ 2 * (3 * V ^ 2) * ((V ^ 4)⁻¹ / 8) :=
            mul_le_mul_of_nonneg_left e (by positivity)
        _ = 3 / 8 := by field_simp
        _ ≤ 1 / 2 := by norm_num
    have hFc : ∀ a b, ContDiffOn ℝ 3 (fun q => F q a b) W := fun a b => (hcp a b).2.1.mono hWU
    have hinvW := tsNode_Kpert hWo hWc hpW hFc
      (fun q hq a b => hK₁ q hq 1 (by simp) a b) (fun q hq => (hWn q).trans hq.le)
      (by rw [hFp]; exact hLdet) hKp hsmall
    have hK₂ : ∀ q ∈ W, ∀ a b, |(F q + (constProj : Matrix (Site L) (Site L) ℝ))⁻¹ a b| ≤
        6 * V ^ 3 := fun q hq a b => by
      refine ((hinvW q hq).2 a b).trans (le_of_eq ?_)
      rw [hcard]; ring
    have hkc := hkcaps L F W (M * V ^ A') (6 * V ^ 3) hWo hFc (fun q hq => (hinvW q hq).1)
      (one_le_mul_of_one_le_of_one_le hM1 (Real.one_le_rpow hV1 hA'))
      (by nlinarith [one_le_pow₀ (n := 3) hV1]) hK₁ hK₂
    have hcapK : Ck * (Fintype.card (Site L) : ℝ) ^ 6 * (M * V ^ A') ^ 3 * (6 * V ^ 3) ^ 4 ≤
        C₁ * V ^ A₁ := by
      have e : Ck * (Fintype.card (Site L) : ℝ) ^ 6 * (M * V ^ A') ^ 3 * (6 * V ^ 3) ^ 4 =
          (1296 * Ck * M ^ 3) * V ^ (18 + 3 * A') := by
        rw [hcard, Real.rpow_add hV0, show (18 : ℝ) = ((18 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, show 3 * A' = A' * ((3 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_mul hV0.le, Real.rpow_natCast]
        ring
      rw [e]
      exact mul_le_mul hb5 (hVA _ _ (by rw [hA₁]; linarith)) (by positivity) hC₁0.le
    intro a b
    obtain ⟨h5, h6⟩ := hkc a b
    obtain ⟨h7, h8⟩ := tsNode_cast hWo h5 (fun q hq j hj => (h6 q hq j hj).trans hcapK)
    exact ⟨h7, h8⟩
  refine ⟨fun q hq => by rw [(hstep q (hWU hq)).1]; rfl, fun X hX hcond a b => ?_⟩
  rcases hcond with h | ⟨hgap, hcm⟩
  · simp only [tsNodeObs, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl
    · exact hdiag a b
    · exact hQ a b
  · simp only [comparisonNode_obs, Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl | rfl
    · exact hdiag a b
    · exact hQ a b
    · exact hK hgap hcm a b

/-! ### Lattice sums over the frequency torus -/

private theorem tsNode_freqNorm_pos (k : Site l) (hk : k ≠ 0) : 0 < freqNorm l k := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  have := Real.pi_pos
  exact lt_of_lt_of_le (by positivity) (tsNode_freqNorm_ge k hk)

private theorem tsNode_l2 : (0 : ℝ) < (l : ℝ) ^ 2 :=
  pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))) 2

private theorem tsNode_parseval (f : Site l → ℝ) :
    ∑ k, ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 = (l : ℝ) ^ 2 * ∑ x, f x ^ 2 := by
  have h := tsNode_quad (fun _ => (1 : ℝ)) f
  rw [tsNode_circ_one, one_mulVec] at h
  simp only [one_mul] at h
  have hN := (tsNode_l2 (l := l)).ne'
  rw [show f ⬝ᵥ f = ∑ x, f x ^ 2 from Finset.sum_congr rfl fun x _ => (sq _).symm] at h
  rw [h]
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

private theorem tsNode_sum_val (F : ℕ → ℝ) : ∑ j : ZMod l, F j.val = ∑ d ∈ Finset.range l, F d := by
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by have := NeZero.ne l; omega⟩
  exact Fin.sum_univ_eq_sum_range F (n + 1)

private theorem tsNode_sum_cd (F : ℕ → ℝ) (hF : ∀ d, 0 ≤ F d) :
    ∑ j : ZMod l, F (cyclicDist j 0) ≤ 2 * ∑ d ∈ Finset.range l, F d := by
  have h1 : ∀ j : ZMod l, F (cyclicDist j 0) ≤ F j.val + F (-j).val := by
    intro j
    unfold cyclicDist
    rw [sub_zero, zero_sub]
    rcases le_total j.val (-j).val with h | h
    · rw [min_eq_left h]; linarith [hF (-j).val]
    · rw [min_eq_right h]; linarith [hF j.val]
  have h2 : ∑ j : ZMod l, F (-j).val = ∑ j : ZMod l, F j.val :=
    Fintype.sum_equiv (Equiv.neg _) _ _ fun j => rfl
  calc _ ≤ ∑ j : ZMod l, (F j.val + F (-j).val) := Finset.sum_le_sum fun j _ => h1 j
    _ = _ := by rw [Finset.sum_add_distrib, h2, tsNode_sum_val]; ring

private theorem tsNode_count_cd (R : ℝ) (hR : 0 ≤ R) :
    ∑ j : ZMod l, (if (cyclicDist j 0 : ℝ) ≤ R then (1 : ℝ) else 0) ≤ 2 * (R + 1) := by
  have h := tsNode_sum_cd (l := l) (fun d => if (d : ℝ) ≤ R then (1 : ℝ) else 0)
    fun d => by split_ifs <;> norm_num
  have h2 : ∑ d ∈ Finset.range l, (if (d : ℝ) ≤ R then (1 : ℝ) else 0) ≤ R + 1 := by
    rw [Finset.sum_boole]
    have h3 : (Finset.range l).filter (fun d : ℕ => (d : ℝ) ≤ R) ⊆ Finset.range (⌊R⌋₊ + 1) :=
      fun d hd => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.le_floor (Finset.mem_filter.mp hd).2))
    have h4 := Finset.card_le_card h3
    rw [Finset.card_range] at h4
    refine (Nat.cast_le.mpr h4).trans ?_
    push_cast
    linarith [Nat.floor_le hR]
  linarith

omit [NeZero l] in
private theorem tsNode_harmonic (n : ℕ) :
    ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ≤ 1 + Real.log n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · have hn : (0 : ℝ) < n := by exact_mod_cast h0
      have key : 1 / ((n : ℝ) + 1) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log n := by
        rw [← Real.log_div (by positivity) hn.ne']
        have := Real.one_sub_inv_le_log_of_pos (x := ((n + 1 : ℕ) : ℝ) / n) (by positivity)
        rw [inv_div] at this
        push_cast at this ⊢
        have e : 1 - (n : ℝ) / (n + 1) = 1 / ((n : ℝ) + 1) := by field_simp; ring
        linarith
      linarith

private theorem tsNode_count (w : ℝ) :
    ∑ k : Site l, (if k ≠ 0 ∧ freqNorm l k < w then (1 : ℝ) else 0) ≤ (l : ℝ) ^ 2 * w ^ 2 := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  set R : ℝ := w * l / (2 * Real.pi) with hR
  have hpi := Real.pi_pos
  by_cases hR1 : R < 1
  · refine le_of_eq_of_le (Finset.sum_eq_zero fun k _ => ?_) (by positivity)
    rw [ite_eq_right]
    rintro ⟨hk, hkw⟩
    have h := (tsNode_freqNorm_ge k hk).trans_lt hkw
    rw [div_lt_iff₀ hl] at h
    exact absurd hR1 (not_lt.mpr (by rw [hR, le_div_iff₀ (by positivity)]; linarith))
  push Not at hR1
  have hle : ∀ k : Site l, (if k ≠ 0 ∧ freqNorm l k < w then (1 : ℝ) else 0) ≤
      (if (cyclicDist k.1 0 : ℝ) ≤ R then (1 : ℝ) else 0) *
        (if (cyclicDist k.2 0 : ℝ) ≤ R then (1 : ℝ) else 0) := by
    intro k
    by_cases h1 : k ≠ 0 ∧ freqNorm l k < w
    · rw [ite_eq_left h1]
      obtain ⟨-, hw⟩ := h1
      unfold freqNorm at hw
      set q := (cyclicDist k.1 0 : ℝ) ^ 2 + (cyclicDist k.2 0 : ℝ) ^ 2 with hq
      have hsq : Real.sqrt q < R := by
        rw [hR, lt_div_iff₀ (by positivity)]
        rw [← lt_div_iff₀' (by positivity)] at hw
        calc Real.sqrt q * (2 * Real.pi) < w / (2 * Real.pi / l) * (2 * Real.pi) := by gcongr
          _ = w * l := by field_simp
      have e1 : (cyclicDist k.1 0 : ℝ) ≤ Real.sqrt q :=
        Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (cyclicDist k.2 0 : ℝ)])
      have e2 : (cyclicDist k.2 0 : ℝ) ≤ Real.sqrt q :=
        Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (cyclicDist k.1 0 : ℝ)])
      rw [ite_eq_left (by linarith), ite_eq_left (by linarith)]
      norm_num
    · rw [ite_eq_right h1]
      positivity
  have h1 := tsNode_count_cd (l := l) R (by linarith)
  calc _ ≤ ∑ k : Site l, (if (cyclicDist k.1 0 : ℝ) ≤ R then (1 : ℝ) else 0) *
        (if (cyclicDist k.2 0 : ℝ) ≤ R then (1 : ℝ) else 0) := Finset.sum_le_sum fun k _ => hle k
    _ = (∑ j : ZMod l, (if (cyclicDist j 0 : ℝ) ≤ R then (1 : ℝ) else 0)) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    _ ≤ (2 * (R + 1)) ^ 2 := by gcongr
    _ ≤ (4 * R) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ = 16 / (4 * Real.pi ^ 2) * ((l : ℝ) ^ 2 * w ^ 2) := by rw [hR]; field_simp; ring
    _ ≤ 1 * ((l : ℝ) ^ 2 * w ^ 2) := by
        gcongr
        rw [div_le_one (by positivity)]
        nlinarith [Real.two_le_pi]
    _ = _ := one_mul _

private theorem tsNode_sum_inv_sq : ∑ k : Site l, (if k ≠ 0 then (freqNorm l k ^ 2)⁻¹ else 0) ≤
      (l : ℝ) ^ 2 * (2 + Real.log l) ^ 2 := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  have hpi := Real.pi_pos
  set h : ℕ → ℝ := fun d => (max (d : ℝ) 1)⁻¹ with hh
  have hh0 : ∀ d, 0 ≤ h d := fun d => by simp only [hh]; positivity
  have hpair : ∀ k : Site l, (if k ≠ 0 then (freqNorm l k ^ 2)⁻¹ else 0) ≤
      (l : ℝ) ^ 2 / (4 * Real.pi ^ 2) * (h (cyclicDist k.1 0) * h (cyclicDist k.2 0)) := by
    intro k
    split_ifs with hk
    · have hab : ¬(cyclicDist k.1 0 = 0 ∧ cyclicDist k.2 0 = 0) := fun h =>
        hk (Prod.ext (tsNode_cd_zero _ h.1) (tsNode_cd_zero _ h.2))
      have hfn : freqNorm l k ^ 2 = (2 * Real.pi / l) ^ 2 *
          ((cyclicDist k.1 0 : ℝ) ^ 2 + (cyclicDist k.2 0 : ℝ) ^ 2) := by
        unfold freqNorm
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hmain : max (cyclicDist k.1 0 : ℝ) 1 * max (cyclicDist k.2 0 : ℝ) 1 ≤
          (cyclicDist k.1 0 : ℝ) ^ 2 + (cyclicDist k.2 0 : ℝ) ^ 2 := by
        have h1 : ∀ n : ℕ, n ≠ 0 → (1 : ℝ) ≤ n := fun n hn => by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        by_cases ha : cyclicDist k.1 0 = 0 <;> by_cases hb : cyclicDist k.2 0 = 0
        · exact absurd ⟨ha, hb⟩ hab
        · have := h1 _ hb
          rw [ha, Nat.cast_zero, max_eq_left this, max_eq_right zero_le_one]
          nlinarith
        · have := h1 _ ha
          rw [hb, Nat.cast_zero, max_eq_left this, max_eq_right zero_le_one]
          nlinarith
        · have ha' := h1 _ ha
          have hb' := h1 _ hb
          rw [max_eq_left ha', max_eq_left hb']
          nlinarith [sq_nonneg ((cyclicDist k.1 0 : ℝ) - cyclicDist k.2 0)]
      have h2 := inv_anti₀ (by positivity) hmain
      rw [mul_inv] at h2
      have hc : ((2 * Real.pi / l) ^ 2)⁻¹ = (l : ℝ) ^ 2 / (4 * Real.pi ^ 2) := by
        field_simp
        ring
      rw [hfn, mul_inv, hc]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    · exact mul_nonneg (by positivity) (mul_nonneg (hh0 _) (hh0 _))
  have hsum1 : ∑ j : ZMod l, h (cyclicDist j 0) ≤ 2 * (2 + Real.log l) := by
    refine (tsNode_sum_cd h hh0).trans ?_
    obtain ⟨n, hn⟩ : ∃ n, l = n + 1 := ⟨l - 1, by have := NeZero.ne l; omega⟩
    rw [hn, Finset.sum_range_succ']
    have hH : ∑ i ∈ Finset.range n, h (i + 1) = ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hh, Nat.cast_add, Nat.cast_one, one_div]
      rw [max_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) i])]
    rw [hH]
    have h1 := tsNode_harmonic n
    have h2 : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp
      · exact Real.log_le_log (by exact_mod_cast h0) (by push_cast; linarith)
    have h0 : h 0 = 1 := by simp [hh]
    rw [h0]
    linarith
  calc _ ≤ ∑ k : Site l, (l : ℝ) ^ 2 / (4 * Real.pi ^ 2) *
        (h (cyclicDist k.1 0) * h (cyclicDist k.2 0)) := Finset.sum_le_sum fun k _ => hpair k
    _ = (l : ℝ) ^ 2 / (4 * Real.pi ^ 2) * (∑ j : ZMod l, h (cyclicDist j 0)) ^ 2 := by
        rw [← Finset.mul_sum]
        congr 1
        rw [sq, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    _ ≤ (l : ℝ) ^ 2 / (4 * Real.pi ^ 2) * (2 * (2 + Real.log l)) ^ 2 := by gcongr
    _ = (l : ℝ) ^ 2 * (2 + Real.log l) ^ 2 * (1 / Real.pi ^ 2) := by field_simp; norm_num
    _ ≤ (l : ℝ) ^ 2 * (2 + Real.log l) ^ 2 * 1 := by
        gcongr
        rw [div_le_one (by positivity)]
        nlinarith [Real.two_le_pi]
    _ = _ := mul_one _

private theorem tsNode_var_real (d : RespData l) (f : Site l → ℝ) (x : Site l) :
    d.varAt (fun i => (f i : ℂ)) x = ∑ a, d.P x a * (f a - f x) ^ 2 := by
  simp only [RespData.varAt]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem tsNode_varsum (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a)
    (hsym : ∀ a b, ‖d.C b a‖ = ‖d.C a b‖) (hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a)
    (f : Site l → ℝ) :
    ∑ x, d.mass x * d.varAt (fun i => (f i : ℂ)) x = 2 * (f ⬝ᵥ (d.Lap *ᵥ f)) := by
  have hT : ∀ a b, d.mass a * d.P a b = d.T0 a b := fun a b => by
    simp only [RespData.P, RespData.D, RespData.T0]
    have := (hc a).ne'
    have := (hc b).ne'
    have := hm.ne'
    field_simp
  have hTs : ∀ a b, d.T0 b a = d.T0 a b := fun a b => by simp only [RespData.T0, hsym a b]
  have hTr : ∀ a, ∑ b, d.T0 a b = d.mass a := fun a => by
    simp only [RespData.T0, ← Finset.sum_div, hrow a]
    field_simp
  have hL : f ⬝ᵥ (d.Lap *ᵥ f) = (∑ x, d.mass x * f x ^ 2) - ∑ x, ∑ a, d.T0 x a * f x * f a := by
    simp only [RespData.Lap, sub_mulVec, dotProduct_sub]
    congr 1
    · simp only [dotProduct]
      exact Finset.sum_congr rfl fun x _ => by rw [mulVec_diagonal]; ring
    · simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => by ring
  have e0 : ∑ x, d.mass x * d.varAt (fun i => (f i : ℂ)) x =
      ∑ x, ∑ a, d.T0 x a * (f a - f x) ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [tsNode_var_real, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [← mul_assoc, hT]
  have e1 : ∑ x, ∑ a, d.T0 x a * (f a - f x) ^ 2 = (∑ x, ∑ a, d.T0 x a * f a ^ 2) +
      (∑ x, ∑ a, d.T0 x a * f x ^ 2) - 2 * ∑ x, ∑ a, d.T0 x a * f x * f a := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => by ring
  have e2 : ∑ x, ∑ a, d.T0 x a * f a ^ 2 = ∑ x, d.mass x * f x ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hTr a, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [hTs]
  have e3 : ∑ x, ∑ a, d.T0 x a * f x ^ 2 = ∑ x, d.mass x * f x ^ 2 :=
    Finset.sum_congr rfl fun x _ => by rw [← hTr x, Finset.sum_mul]
  rw [e0, e1, e2, e3, hL]
  ring

/-! ### The noise against a circulant form -/

private theorem tsNode_re_sq (z : ℂ) : z.re ^ 2 ≤ ‖z‖ ^ 2 :=
  sq_abs z.re ▸ pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm z) 2

private theorem tsNode_var_le (d : RespData l) (hP : ∀ x a, 0 ≤ d.P x a)
    (hP1 : ∀ x, ∑ a, d.P x a = 1) (u : Site l → ℝ) (hu : ∀ x, |u x| ≤ 1) (x : Site l) :
    d.varAt (fun i => (u i : ℂ)) x ≤ 4 := by
  rw [tsNode_var_real]
  calc ∑ a, d.P x a * (u a - u x) ^ 2 ≤ ∑ a, d.P x a * 4 := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hP x a)
        have h1 := abs_le.mp (hu a)
        have h2 := abs_le.mp (hu x)
        nlinarith
    _ = 4 := by rw [← Finset.sum_mul, hP1, one_mul]

/-- The noise `N_j` of (13.10) against a circulant: `∑_j (N_jf)·U(N_jf)`. -/
private theorem tsNode_noise (d : RespData l) (N : Site l → Matrix (Site l) (Site l) ℂ)
    (hNs : ∀ j, ((N j).map Complex.re)ᵀ = (N j).map Complex.re)
    (σ ρ : Site l → ℝ) (B M K1 K2 : ℝ) (hB : 0 ≤ B) (hM : ∀ x, d.mass x ≤ M)
    (hc : ∀ x, 0 < d.mass x) (hK2 : 0 ≤ K2) (hρ : ∀ k, 0 ≤ ρ k) (hσ : ∀ k, σ k ≤ B + ρ k)
    (hP : ∀ x a, 0 ≤ d.P x a) (hP1 : ∀ x, ∑ a, d.P x a = 1)
    (h1 : ∀ (f : Site l → ℝ) (x : Site l),
      ∑ j, ‖(N j *ᵥ fun i => (f i : ℂ)) x / (d.mass x : ℂ)‖ ^ 2 ≤
        K1 * d.varAt (fun i => (f i : ℂ)) x)
    (h2 : ∀ f h : Site l → ℝ, ∑ j, ‖(fun i => (f i : ℂ)) ⬝ᵥ (N j *ᵥ fun i => (h i : ℂ))‖ ^ 2 ≤
        K2 * ∑ x, d.mass x * d.varAt (fun i => (f i : ℂ)) x * d.varAt (fun i => (h i : ℂ)) x)
    (f : Site l → ℝ) :
    f ⬝ᵥ ((∑ j, (N j).map Complex.re * inverse_circ σ * (N j).map Complex.re) *ᵥ f) ≤
      (B * M * K1 + 8 * K2 * (((l : ℝ) ^ 2)⁻¹ * ∑ k, ρ k)) *
        ∑ x, d.mass x * d.varAt (fun i => (f i : ℂ)) x := by
  set S := ∑ x, d.mass x * d.varAt (fun i => (f i : ℂ)) x with hSdef
  have hV : ∀ (u : Site l → ℝ) x, 0 ≤ d.varAt (fun i => (u i : ℂ)) x := fun u x => by
    rw [tsNode_var_real]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (hP x a) (sq_nonneg _)
  have hS : 0 ≤ S := Finset.sum_nonneg fun x _ => mul_nonneg (hc x).le (hV f x)
  set g : Site l → Site l → ℝ := fun j => (N j).map Complex.re *ᵥ f with hg
  have hgre : ∀ j x, g j x = ((N j *ᵥ fun i => (f i : ℂ)) x).re := fun j x => by
    simp only [hg, mulVec, dotProduct, Matrix.map_apply, Complex.re_sum, Complex.re_mul_ofReal]
  have hl2 : (0 : ℝ) < (l : ℝ) ^ 2 := by
    have : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
    positivity
  set gh : Site l → Site l → ℂ := fun j k => ∑ x, (g j x : ℂ) * phase l k x with hgh
  -- the form of one term
  have hterm : ∀ j, (g j) ⬝ᵥ (inverse_circ σ *ᵥ g j) ≤
      B * (∑ x, g j x ^ 2) + ((l : ℝ) ^ 2)⁻¹ * ∑ k, ρ k * ‖gh j k‖ ^ 2 := fun j => by
    rw [tsNode_quad]
    have hp := tsNode_parseval (g j)
    calc ((l : ℝ) ^ 2)⁻¹ * ∑ k, σ k * ‖∑ x, (g j x : ℂ) * phase l k x‖ ^ 2 ≤
          ((l : ℝ) ^ 2)⁻¹ * ∑ k, (B + ρ k) * ‖gh j k‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right (hσ k) (sq_nonneg _)
      _ = B * (((l : ℝ) ^ 2)⁻¹ * ∑ k, ‖gh j k‖ ^ 2) +
          ((l : ℝ) ^ 2)⁻¹ * ∑ k, ρ k * ‖gh j k‖ ^ 2 := by
          simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      _ = _ := by
          rw [show ∑ k, ‖gh j k‖ ^ 2 = (l : ℝ) ^ 2 * ∑ x, g j x ^ 2 from hp,
            ← mul_assoc ((l : ℝ) ^ 2)⁻¹, inv_mul_cancel₀ hl2.ne', one_mul]
  -- the local clause
  have hloc : ∑ j, ∑ x, g j x ^ 2 ≤ M * K1 * S := by
    rw [Finset.sum_comm, hSdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hcx := hc x
    have hK := h1 f x
    have hL0 : 0 ≤ ∑ j, ‖(N j *ᵥ fun i => (f i : ℂ)) x / (d.mass x : ℂ)‖ ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    have e : ∀ j, ‖(N j *ᵥ fun i => (f i : ℂ)) x‖ ^ 2 =
        d.mass x ^ 2 * ‖(N j *ᵥ fun i => (f i : ℂ)) x / (d.mass x : ℂ)‖ ^ 2 := fun j => by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hcx.le, div_pow]
      field_simp
    calc ∑ j, g j x ^ 2 ≤ ∑ j, ‖(N j *ᵥ fun i => (f i : ℂ)) x‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => by rw [hgre]; exact tsNode_re_sq _
      _ = d.mass x ^ 2 * ∑ j, ‖(N j *ᵥ fun i => (f i : ℂ)) x / (d.mass x : ℂ)‖ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => e j
      _ ≤ d.mass x ^ 2 * (K1 * d.varAt (fun i => (f i : ℂ)) x) :=
          mul_le_mul_of_nonneg_left hK (sq_nonneg _)
      _ ≤ M * K1 * (d.mass x * d.varAt (fun i => (f i : ℂ)) x) := by
          have hKV : 0 ≤ K1 * d.varAt (fun i => (f i : ℂ)) x := hL0.trans hK
          have := mul_le_mul_of_nonneg_right (hM x) (mul_nonneg hcx.le hKV)
          nlinarith
  -- the pairing clause, one frequency at a time
  have hpair : ∀ u : Site l → ℝ, (∀ x, |u x| ≤ 1) →
      ∑ j, (∑ x, g j x * u x) ^ 2 ≤ 4 * K2 * S := fun u hu => by
    have e : ∀ j, ∑ x, g j x * u x =
        ((fun i => (u i : ℂ)) ⬝ᵥ (N j *ᵥ fun i => (f i : ℂ))).re := fun j => by
      simp only [dotProduct, Complex.re_sum, Complex.re_ofReal_mul, hgre]
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    calc ∑ j, (∑ x, g j x * u x) ^ 2 ≤
          ∑ j, ‖(fun i => (u i : ℂ)) ⬝ᵥ (N j *ᵥ fun i => (f i : ℂ))‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => by rw [e]; exact tsNode_re_sq _
      _ ≤ K2 * ∑ x, d.mass x * d.varAt (fun i => (u i : ℂ)) x *
          d.varAt (fun i => (f i : ℂ)) x := h2 u f
      _ ≤ K2 * ∑ x, d.mass x * 4 * d.varAt (fun i => (f i : ℂ)) x := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) hK2
          have := tsNode_var_le d hP hP1 u hu x
          have := hc x
          have := hV f x
          gcongr
      _ = 4 * K2 * S := by
          rw [hSdef, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
  have hfreq : ∀ k, ∑ j, ‖gh j k‖ ^ 2 ≤ 8 * K2 * S := fun k => by
    have hR := hpair (fun x => (phase l k x).re) fun x =>
      (Complex.abs_re_le_norm _).trans (tsNode_phase_norm k x).le
    have hI := hpair (fun x => (phase l k x).im) fun x =>
      (Complex.abs_im_le_norm _).trans (tsNode_phase_norm k x).le
    have e : ∀ j, ‖gh j k‖ ^ 2 = (∑ x, g j x * (phase l k x).re) ^ 2 +
        (∑ x, g j x * (phase l k x).im) ^ 2 := fun j => by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [hgh, Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      ring
    simp only [e, Finset.sum_add_distrib]
    linarith
  -- assembly
  have hsum : f ⬝ᵥ ((∑ j, (N j).map Complex.re * inverse_circ σ * (N j).map Complex.re) *ᵥ f) =
      ∑ j, (g j) ⬝ᵥ (inverse_circ σ *ᵥ g j) := by
    rw [sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← tsNode_dot_conj, hNs j]
  rw [hsum]
  calc ∑ j, (g j) ⬝ᵥ (inverse_circ σ *ᵥ g j) ≤
        ∑ j, (B * (∑ x, g j x ^ 2) + ((l : ℝ) ^ 2)⁻¹ * ∑ k, ρ k * ‖gh j k‖ ^ 2) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = B * (∑ j, ∑ x, g j x ^ 2) + ((l : ℝ) ^ 2)⁻¹ * ∑ k, ρ k * ∑ j, ‖gh j k‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        congr 2
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
    _ ≤ B * (M * K1 * S) + ((l : ℝ) ^ 2)⁻¹ * ∑ k, ρ k * (8 * K2 * S) := by
        gcongr with k
        · exact hρ k
        · exact hfreq k
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- The upper bound for the symbol of `U_s` off zero. -/
private theorem tsNode_usym_le (c₀ cg s a : ℝ) (hc₀ : 0 < c₀) (hcg : 0 < cg) (hs : 0 ≤ s)
    (P : Prop) [Decidable P] (hP : ¬P → cg ≤ a) :
    (c₀ * a)⁻¹ + c₀⁻¹ * (Real.exp s - 1) ≤
      (1 + 1 / cg) * Real.exp s / c₀ + (if P then (c₀ * a)⁻¹ else 0) := by
  have he : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hc : 0 < c₀⁻¹ := inv_pos.mpr hc₀
  have h1 : c₀⁻¹ * (Real.exp s - 1) ≤ c₀⁻¹ * Real.exp s :=
    mul_le_mul_of_nonneg_left (by linarith) hc.le
  have h2 : (1 + 1 / cg) * Real.exp s / c₀ = c₀⁻¹ * Real.exp s + c₀⁻¹ * (1 / cg * Real.exp s) := by
    field_simp
  split_ifs with h
  · have : 0 ≤ c₀⁻¹ * (1 / cg * Real.exp s) := by positivity
    linarith
  · have h3 : (c₀ * a)⁻¹ ≤ c₀⁻¹ * (1 / cg * Real.exp s) := by
      rw [mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      calc a⁻¹ ≤ cg⁻¹ := inv_anti₀ hcg (hP h)
        _ = 1 / cg * 1 := by ring
        _ ≤ 1 / cg * Real.exp s := by gcongr
    linarith

/-- The low frequencies of (13.13): `|ξ| < 𝔪^{−3/4}`. -/
private theorem tsNode_low (𝔪 Y cg c₀ mm : ℝ) (A : Site l → ℝ) (h𝔪 : 1 ≤ 𝔪) (hY : cg ≤ Y)
    (hcg : 0 < cg) (hc₀ : c₀ * mm = Y ^ 2 / 𝔪) (hc₀0 : 0 < c₀) (hmm : 0 < mm)
    (hA : ∀ k, k ≠ 0 → 0 < A k ∧ (A k)⁻¹ ≤ Y / cg * (1 + (1 / 𝔪 * Y) ^ 2 / freqNorm l k ^ 2))
    (hlog : Y * (2 + Real.log l) ^ 2 ≤ 𝔪 ^ (1 / 2 : ℝ)) :
    ((l : ℝ) ^ 2)⁻¹ * ∑ k, (if k ≠ 0 ∧ freqNorm l k < 𝔪 ^ (-(3 / 4) : ℝ) then (c₀ * A k)⁻¹
      else 0) ≤ mm * ((1 / cg ^ 2 + 1 / cg) * 𝔪 ^ (-(1 / 2) : ℝ)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le hcg hY
  have hl2 : (0 : ℝ) < (l : ℝ) ^ 2 := by
    have : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
    positivity
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have hc₀inv : c₀⁻¹ = mm * 𝔪 / Y ^ 2 := by
    have h' : c₀ * mm * 𝔪 = Y ^ 2 := by rw [hc₀]; field_simp
    rw [eq_div_iff (by positivity), inv_mul_eq_iff_eq_mul₀ hc₀0.ne']
    linear_combination -h'
  have hterm : ∀ k, (if k ≠ 0 ∧ freqNorm l k < 𝔪 ^ (-(3 / 4) : ℝ) then (c₀ * A k)⁻¹ else 0) ≤
      mm * (𝔪 / (Y * cg)) * (if k ≠ 0 ∧ freqNorm l k < 𝔪 ^ (-(3 / 4) : ℝ) then 1 else 0) +
      mm * (Y / (𝔪 * cg)) * (if k ≠ 0 then (freqNorm l k ^ 2)⁻¹ else 0) := fun k => by
    by_cases hk : k = 0
    · simp [hk]
    have hfn := tsNode_freqNorm_pos k hk
    have hI : 0 ≤ mm * (Y / (𝔪 * cg)) * (freqNorm l k ^ 2)⁻¹ := by positivity
    by_cases hw : freqNorm l k < 𝔪 ^ (-(3 / 4) : ℝ)
    · simp only [ne_eq, hk, not_false_eq_true, true_and, hw, ↓reduceIte, mul_one]
      obtain ⟨hA0, hAi⟩ := hA k hk
      rw [mul_inv, hc₀inv]
      calc mm * 𝔪 / Y ^ 2 * (A k)⁻¹ ≤
            mm * 𝔪 / Y ^ 2 * (Y / cg * (1 + (1 / 𝔪 * Y) ^ 2 / freqNorm l k ^ 2)) :=
            mul_le_mul_of_nonneg_left hAi (by positivity)
        _ = _ := by field_simp
    · simp only [ne_eq, hk, not_false_eq_true, true_and, hw, ↓reduceIte, mul_zero, zero_add]
      exact hI
  have hcount := tsNode_count (l := l) (𝔪 ^ (-(3 / 4) : ℝ))
  have hinv := tsNode_sum_inv_sq (l := l)
  have hw2 : (𝔪 ^ (-(3 / 4) : ℝ)) ^ 2 * 𝔪 = 𝔪 ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le, ← Real.rpow_add_one h𝔪0.ne']
    norm_num
  have hh2 : 𝔪 ^ (1 / 2 : ℝ) / 𝔪 = 𝔪 ^ (-(1 / 2) : ℝ) := by
    rw [div_eq_iff h𝔪0.ne', ← Real.rpow_add_one h𝔪0.ne']
    norm_num
  have hp : 0 < 𝔪 ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos h𝔪0 _
  calc ((l : ℝ) ^ 2)⁻¹ * ∑ k, (if k ≠ 0 ∧ freqNorm l k < 𝔪 ^ (-(3 / 4) : ℝ) then (c₀ * A k)⁻¹
        else 0) ≤ ((l : ℝ) ^ 2)⁻¹ * (mm * (𝔪 / (Y * cg)) * ((l : ℝ) ^ 2 *
          (𝔪 ^ (-(3 / 4) : ℝ)) ^ 2) + mm * (Y / (𝔪 * cg)) * ((l : ℝ) ^ 2 *
          (2 + Real.log l) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        gcongr
    _ = mm * (1 / (Y * cg) * ((𝔪 ^ (-(3 / 4) : ℝ)) ^ 2 * 𝔪) +
          1 / cg * (Y * (2 + Real.log l) ^ 2) / 𝔪) := by
        field_simp
    _ ≤ mm * (1 / cg ^ 2 * 𝔪 ^ (-(1 / 2) : ℝ) + 1 / cg * 𝔪 ^ (1 / 2 : ℝ) / 𝔪) := by
        rw [hw2]
        have hA1 : 1 / (Y * cg) ≤ 1 / cg ^ 2 := by
          rw [sq]
          exact one_div_le_one_div_of_le (mul_pos hcg hcg) (mul_le_mul_of_nonneg_right hY hcg.le)
        have hB1 : 1 / cg * (Y * (2 + Real.log l) ^ 2) / 𝔪 ≤ 1 / cg * 𝔪 ^ (1 / 2 : ℝ) / 𝔪 := by
          gcongr
        exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hA1 hp.le) hB1)
          hmm.le
    _ = mm * ((1 / cg ^ 2 + 1 / cg) * 𝔪 ^ (-(1 / 2) : ℝ)) := by
        rw [mul_div_assoc, hh2]; ring

/-- `Y(2 + log l)² ≤ 𝔪'^{1/2}` for `𝔪` large and `𝔪' ≥ 𝔪^{1/3}`. -/
private theorem tsNode_polylog (C CL : ℝ) (hC : 0 < C) (hCL : 7 ≤ CL) :
    ∃ 𝔪₁ : ℝ, ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 → ∀ (𝔪' E Y : ℝ) (l : ℕ) [NeZero l], 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪' →
      (l : ℝ) ≤ 𝔪 ^ CL → 0 ≤ Y → Y ≤ C * heightFn 𝔪' E →
      Y * (2 + Real.log l) ^ 2 ≤ 𝔪' ^ (1 / 2 : ℝ) := by
  set K : ℝ := max 3 (3456 * C * (2 + 3 * CL) ^ 2) with hK
  have hK3 : 3 ≤ K := le_max_left _ _
  have hK0 : 0 < K := by linarith
  refine ⟨K ^ 12, fun 𝔪 h𝔪 𝔪' E Y l _ h13 hl hY0 hY => ?_⟩
  have h𝔪0 : 0 < 𝔪 := lt_of_lt_of_le (by positivity) h𝔪
  have hK4 : K ^ 4 ≤ 𝔪' := by
    refine le_trans ?_ h13
    have e : (K ^ 12) ^ (1 / 3 : ℝ) = K ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK0.le, ← Real.rpow_natCast]
      norm_num
    rw [← e]
    exact Real.rpow_le_rpow (by positivity) h𝔪 (by norm_num)
  have h𝔪'3 : 3 ≤ 𝔪' := le_trans (le_trans hK3 (le_self_pow₀ (by linarith) (by norm_num))) hK4
  have h𝔪'0 : 0 < 𝔪' := by linarith
  have hlog1 : 1 ≤ Real.log 𝔪' := by
    rw [Real.le_log_iff_exp_le h𝔪'0]
    linarith [Real.exp_one_lt_d9]
  have hh := tsNode_height 𝔪' E (by linarith)
  have hY2 : Y ≤ 2 * C * Real.log 𝔪' := by
    refine hY.trans ((mul_le_mul_of_nonneg_left hh hC.le).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_left hlog1 hC.le]
  have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  have hll0 : 0 ≤ Real.log l := Real.log_nonneg hl1
  have h3 : Real.log 𝔪 ≤ 3 * Real.log 𝔪' := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos h𝔪0 _) h13
    rw [Real.log_rpow h𝔪0] at h
    linarith
  have hll : Real.log l ≤ 3 * CL * Real.log 𝔪' := by
    calc Real.log l ≤ Real.log (𝔪 ^ CL) := Real.log_le_log (by linarith) hl
      _ = CL * Real.log 𝔪 := Real.log_rpow h𝔪0 CL
      _ ≤ CL * (3 * Real.log 𝔪') := mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = _ := by ring
  have h2 : 2 + Real.log l ≤ (2 + 3 * CL) * Real.log 𝔪' := by nlinarith
  have h4 : Real.log 𝔪' ^ 3 ≤ 1728 * 𝔪' ^ (1 / 4 : ℝ) := by
    have h5 : Real.log 𝔪' ≤ 12 * 𝔪' ^ (1 / 12 : ℝ) := by
      have := Real.log_le_rpow_div h𝔪'0.le (show (0 : ℝ) < 1 / 12 by norm_num)
      linarith [show 𝔪' ^ (1 / 12 : ℝ) / (1 / 12) = 12 * 𝔪' ^ (1 / 12 : ℝ) by ring]
    calc Real.log 𝔪' ^ 3 ≤ (12 * 𝔪' ^ (1 / 12 : ℝ)) ^ 3 := pow_le_pow_left₀ (by linarith) h5 3
      _ = 1728 * 𝔪' ^ (1 / 4 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast (𝔪' ^ (1 / 12 : ℝ)), ← Real.rpow_mul h𝔪'0.le]
          norm_num
  have hKq : K ≤ 𝔪' ^ (1 / 4 : ℝ) := by
    have e : (K ^ 4) ^ (1 / 4 : ℝ) = K := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK0.le]
      norm_num
    rw [← e]
    exact Real.rpow_le_rpow (by positivity) hK4 (by norm_num)
  have e : 𝔪' ^ (1 / 4 : ℝ) * 𝔪' ^ (1 / 4 : ℝ) = 𝔪' ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add h𝔪'0]; norm_num
  calc Y * (2 + Real.log l) ^ 2 ≤
        2 * C * Real.log 𝔪' * ((2 + 3 * CL) * Real.log 𝔪') ^ 2 :=
        mul_le_mul hY2 (pow_le_pow_left₀ (by linarith) h2 2) (sq_nonneg _)
          (mul_nonneg (by positivity) (by linarith))
    _ = 2 * C * (2 + 3 * CL) ^ 2 * Real.log 𝔪' ^ 3 := by ring
    _ ≤ 2 * C * (2 + 3 * CL) ^ 2 * (1728 * 𝔪' ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 3456 * C * (2 + 3 * CL) ^ 2 * 𝔪' ^ (1 / 4 : ℝ) := by ring
    _ ≤ 𝔪' ^ (1 / 4 : ℝ) * 𝔪' ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hKq) (Real.rpow_nonneg h𝔪'0.le _)
    _ = _ := e

/-- (13.13) [cl:inverse] against `U_s`: `∑_j N_jU_sN_j ≼ C(b + w)𝓛`. -/
private theorem tsNode_NUN {cg Cr b w s c₀ K3 W : ℝ} (d : RespData l) (hcg : 0 < cg)
    (hCr : 0 < Cr) (hb : 0 ≤ b) (hw : 0 ≤ w) (hK3 : 0 ≤ K3) (hs : 0 ≤ s) (hc₀ : 0 < c₀)
    (hm' : 0 < d.m) (hrowC : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x)
    (hCs : ∀ a b, ‖d.C b a‖ = ‖d.C a b‖) (hy : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2)
    (hh : d.h = c₀ * Real.exp (-s)) (N : Site l → Matrix (Site l) (Site l) ℂ)
    (hNs : ∀ j, ((N j).map Complex.re)ᵀ = (N j).map Complex.re)
    (h1 : ∀ (f : Site l → ℝ) (x : Site l),
      ∑ j, ‖(N j *ᵥ fun i => (f i : ℂ)) x / (d.mass x : ℂ)‖ ^ 2 ≤
        Cr * b * d.varAt (fun i => (f i : ℂ)) x)
    (h2 : ∀ f h : Site l → ℝ, ∑ j, ‖(fun i => (f i : ℂ)) ⬝ᵥ (N j *ᵥ fun i => (h i : ℂ))‖ ^ 2 ≤
        Cr / d.m * ∑ x, d.mass x * d.varAt (fun i => (f i : ℂ)) x * d.varAt (fun i => (h i : ℂ)) x)
    (A : Site l → ℝ) (hA : ∀ k, k ≠ 0 → 0 < A k ∧ (W ≤ freqNorm l k → cg ≤ A k))
    (hlow : ((l : ℝ) ^ 2)⁻¹ * ∑ k, (if k ≠ 0 ∧ freqNorm l k < W then (c₀ * A k)⁻¹ else 0) ≤
      d.m * (K3 * w))
    (g : Site l → ℝ) :
    g ⬝ᵥ ((∑ j, (N j).map Complex.re * inverse_circ (fun k => if k = 0 then 0 else
        (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1)) * (N j).map Complex.re) *ᵥ g) ≤
      (8 * (1 + 1 / cg) * Cr + 16 * Cr * K3) * (b + w) * (g ⬝ᵥ (d.Lap *ᵥ g)) := by
  have hcs0 : 0 < c₀ * Real.exp (-s) := mul_pos hc₀ (Real.exp_pos _)
  have hc : ∀ x, 0 < d.mass x := fun x => by
    change 0 < d.h * d.y x ^ 2
    rw [hh]
    have := (hy x).1
    positivity
  have hM : ∀ x, d.mass x ≤ 4 * (c₀ * Real.exp (-s)) := fun x => by
    change d.h * d.y x ^ 2 ≤ _
    rw [hh]
    have h1 := (hy x).1
    have h2 := (hy x).2
    have : d.y x ^ 2 ≤ 4 := by nlinarith
    nlinarith
  have hP : ∀ x z, 0 ≤ d.P x z := fun x z => by
    simp only [RespData.P, RespData.D]
    have := hc x
    have := hc z
    positivity
  have hP1 : ∀ x, ∑ z, d.P x z = 1 := fun x => by
    have hx := (hc x).ne'
    have e : ∀ z, d.P x z = ‖d.C x z‖ ^ 2 / (d.m * d.mass x) := fun z => by
      simp only [RespData.P, RespData.D]
      have := (hc z).ne'
      field_simp
    simp only [e, ← Finset.sum_div, hrowC x]
    exact div_self (mul_pos hm' (hc x)).ne'
  have hvar := tsNode_varsum d hm' hc hCs hrowC
  have hV : ∀ (u : Site l → ℝ) x, 0 ≤ d.varAt (fun i => (u i : ℂ)) x := fun u x => by
    rw [tsNode_var_real]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hP x z) (sq_nonneg _)
  have hLpos : 0 ≤ g ⬝ᵥ (d.Lap *ᵥ g) := by
    have := hvar g
    have : 0 ≤ ∑ x, d.mass x * d.varAt (fun i => (g i : ℂ)) x :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hc x).le (hV g x)
    linarith
  set B : ℝ := (1 + 1 / cg) * Real.exp s / c₀ with hB
  have hB0 : 0 ≤ B := by positivity
  set ρ : Site l → ℝ := fun k => if k ≠ 0 ∧ freqNorm l k < W then (c₀ * A k)⁻¹ else 0 with hρ
  have hρ0 : ∀ k, 0 ≤ ρ k := fun k => by
    simp only [hρ]
    split_ifs with h
    · exact (inv_pos.mpr (mul_pos hc₀ (hA k h.1).1)).le
    · exact le_refl 0
  have hσ : ∀ k, (if k = 0 then 0 else (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1)) ≤ B + ρ k := by
    intro k
    by_cases hk : k = 0
    · rw [ite_eq_left hk]
      have := hρ0 k
      linarith
    · rw [ite_eq_right hk]
      refine tsNode_usym_le c₀ cg s (A k) hc₀ hcg hs _ fun hP' => (hA k hk).2 ?_
      by_contra h
      exact hP' ⟨hk, not_le.mp h⟩
  have hN := tsNode_noise d N hNs _ ρ B (4 * (c₀ * Real.exp (-s))) (Cr * b) (Cr / d.m) hB0 hM hc
    (div_nonneg hCr.le hm'.le) hρ0 hσ hP hP1 h1 h2 g
  rw [hvar g] at hN
  refine le_trans hN ?_
  have hBM : B * (4 * (c₀ * Real.exp (-s))) = 4 * (1 + 1 / cg) := by
    rw [hB, Real.exp_neg]
    field_simp
  have hK2 : 8 * (Cr / d.m) * (((l : ℝ) ^ 2)⁻¹ * ∑ k, ρ k) ≤ 8 * Cr * K3 * w := by
    calc 8 * (Cr / d.m) * (((l : ℝ) ^ 2)⁻¹ * ∑ k, ρ k) ≤ 8 * (Cr / d.m) * (d.m * (K3 * w)) :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
      _ = 8 * Cr * K3 * w := by field_simp
  have hcoef : B * (4 * (c₀ * Real.exp (-s))) * (Cr * b) +
      8 * (Cr / d.m) * (((l : ℝ) ^ 2)⁻¹ * ∑ k, ρ k) ≤
      4 * (1 + 1 / cg) * Cr * b + 8 * Cr * K3 * w := by
    rw [hBM, show 4 * (1 + 1 / cg) * (Cr * b) = 4 * (1 + 1 / cg) * Cr * b by ring]
    linarith
  have hC : 2 * (4 * (1 + 1 / cg) * Cr * b + 8 * Cr * K3 * w) ≤
      (8 * (1 + 1 / cg) * Cr + 16 * Cr * K3) * (b + w) := by
    have h3 : 0 ≤ 16 * Cr * K3 * b := by positivity
    have h4 : 0 ≤ 8 * (1 + 1 / cg) * Cr * w := by positivity
    have e : (8 * (1 + 1 / cg) * Cr + 16 * Cr * K3) * (b + w) -
        2 * (4 * (1 + 1 / cg) * Cr * b + 8 * Cr * K3 * w) =
        16 * Cr * K3 * b + 8 * (1 + 1 / cg) * Cr * w := by ring
    linarith
  calc (B * (4 * (c₀ * Real.exp (-s))) * (Cr * b) +
        8 * (Cr / d.m) * (((l : ℝ) ^ 2)⁻¹ * ∑ k, ρ k)) * (2 * (g ⬝ᵥ (d.Lap *ᵥ g))) ≤
        (4 * (1 + 1 / cg) * Cr * b + 8 * Cr * K3 * w) * (2 * (g ⬝ᵥ (d.Lap *ᵥ g))) :=
        mul_le_mul_of_nonneg_right hcoef (by linarith)
    _ = 2 * (4 * (1 + 1 / cg) * Cr * b + 8 * Cr * K3 * w) * (g ⬝ᵥ (d.Lap *ᵥ g)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hC hLpos


/-! ### Noise and generator calculus -/

open Filter Topology in
private theorem tsNode_sZ {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

private theorem tsNode_sS {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : DifferentiableAt ℝ (fun s => F (p.1, s)) p.2 :=
  (hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)

private theorem tsNode_nz_clm (γ : ℝ) (L : ℂ →L[ℝ] ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) (j : Site l) :
    noiseCoef γ (fun p' => L (F p')) p j = L (noiseCoef γ F p j) := by
  simp only [noiseCoef]
  have hd := (tsNode_sZ hF).differentiableAt (by norm_num)
  have h := (L.hasFDerivAt.comp p.1 hd.hasFDerivAt).fderiv
  simp only [Function.comp_def] at h
  rw [h, ContinuousLinearMap.comp_apply, ← Complex.real_smul, ← Complex.real_smul, L.map_smul]

private theorem tsNode_gen_clm (γ : ℝ) (L : ℂ →L[ℝ] ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    gen γ (fun p' => L (F p')) p = L (gen γ F p) := by
  simp only [gen]
  have h1 := (L.hasFDerivAt.comp_hasDerivAt p.2 (tsNode_sS hF).hasDerivAt).deriv
  simp only [Function.comp_def] at h1
  have h2 := L.iteratedFDeriv_comp_left (tsNode_sZ hF) (i := 2) le_rfl
  simp only [Function.comp_def] at h2
  rw [h1, h2]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
  rw [map_add, ← Complex.real_smul, ← Complex.real_smul, L.map_smul, map_sum]

omit [NeZero l] in
open Filter Topology in
private theorem tsNode_nz_congr (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (h : F =ᶠ[𝓝 p] G) (j : Site l) : noiseCoef γ F p j = noiseCoef γ G p j := by
  have ht : Tendsto (fun Z : Site l → ℝ => (Z, p.2)) (𝓝 p.1) (𝓝 p) := by
    have : Continuous (fun Z : Site l → ℝ => (Z, p.2)) := by fun_prop
    simpa using this.tendsto p.1
  have hZ : (fun Z => F (Z, p.2)) =ᶠ[𝓝 p.1] fun Z => G (Z, p.2) := h.comp_tendsto ht
  simp only [noiseCoef, hZ.fderiv_eq]

private theorem tsNode_nz_rsmul (γ r : ℝ) {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (j : Site l) :
    noiseCoef γ (fun p' => (r : ℂ) * F p') p j = (r : ℂ) * noiseCoef γ F p j := by
  have h := tsNode_nz_clm γ (r • ContinuousLinearMap.id ℝ ℂ) hF j
  simpa [Complex.real_smul] using h

private theorem tsNode_gen_rsmul (γ r : ℝ) {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) :
    gen γ (fun p' => (r : ℂ) * F p') p = (r : ℂ) * gen γ F p := by
  have h := tsNode_gen_clm γ (r • ContinuousLinearMap.id ℝ ℂ) hF
  simpa [Complex.real_smul] using h

open Filter Topology in
private theorem tsNode_Nreal {γ : ℝ} {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℝ}
    {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ} (hU : IsOpen U) (hp : p ∈ U)
    (hF : ∀ a b, ContDiffOn ℝ 2 (fun q => F q a b) U) (hsym : ∀ q ∈ U, (F q)ᵀ = F q)
    (y : Site l) :
    noiseM γ (fun q => (F q).map fun r => (r : ℂ)) p y =
        ((noiseM γ (fun q => (F q).map fun r => (r : ℂ)) p y).map Complex.re).map
          (fun r => (r : ℂ)) ∧
      ((noiseM γ (fun q => (F q).map fun r => (r : ℂ)) p y).map Complex.re)ᵀ =
        (noiseM γ (fun q => (F q).map fun r => (r : ℂ)) p y).map Complex.re := by
  have hC : ∀ a b, ContDiffAt ℝ 2 (fun q => ((F q a b : ℝ) : ℂ)) p := fun a b =>
    Complex.ofRealCLM.contDiff.contDiffAt.comp p ((hF a b).contDiffAt (hU.mem_nhds hp))
  constructor
  · ext a b
    simp only [Matrix.map_apply, noiseM, of_apply]
    have h := tsNode_nz_clm γ (Complex.ofRealCLM.comp Complex.imCLM) (hC a b) y
    have e : (fun p' => (Complex.ofRealCLM.comp Complex.imCLM) ((F p' a b : ℝ) : ℂ)) =
        fun _ => (0 : ℂ) := by
      funext p'; simp
    rw [e] at h
    have h0 : noiseCoef γ (fun _ => (0 : ℂ)) p y = 0 := by simp [noiseCoef]
    rw [h0] at h
    simp only [ContinuousLinearMap.comp_apply, Complex.imCLM_apply, Complex.ofRealCLM_apply] at h
    apply Complex.ext
    · simp
    · simp only [Complex.ofReal_im]
      exact_mod_cast h.symm
  · ext a b
    simp only [transpose_apply, Matrix.map_apply, noiseM, of_apply]
    have hev : (fun q => ((F q b a : ℝ) : ℂ)) =ᶠ[𝓝 p] fun q => ((F q a b : ℝ) : ℂ) :=
      Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq => by
        have := congrFun (congrFun (hsym q hq) a) b
        rw [transpose_apply] at this
        change ((F q b a : ℝ) : ℂ) = ((F q a b : ℝ) : ℂ)
        rw [this]
    exact congrArg Complex.re (tsNode_nz_congr γ hev y)

private theorem tsNode_reform (M : Matrix (Site l) (Site l) ℂ) (f : Site l → ℝ) :
    f ⬝ᵥ (M.map Complex.re *ᵥ f) = ((fun i => (f i : ℂ)) ⬝ᵥ (M *ᵥ fun i => (f i : ℂ))).re := by
  simp only [dotProduct, mulVec, Matrix.map_apply, Complex.re_sum, Complex.re_ofReal_mul,
    Complex.re_mul_ofReal]

private theorem tsNode_re_sand (A B : Matrix (Site l) (Site l) ℝ) (G : Matrix (Site l) (Site l) ℂ) :
    ((A.map fun r => (r : ℂ)) * G * (B.map fun r => (r : ℂ))).map Complex.re =
      A * G.map Complex.re * B := by
  ext a b
  simp only [Matrix.map_apply, Matrix.mul_apply, Complex.re_sum, Complex.re_mul_ofReal,
    Complex.re_ofReal_mul, Finset.sum_mul]

private theorem tsNode_cast_mul (A B : Matrix (Site l) (Site l) ℝ) :
    (A.map fun r => (r : ℂ)) * (B.map fun r => (r : ℂ)) = (A * B).map fun r => (r : ℂ) :=
  (Matrix.map_mul (f := Complex.ofRealHom)).symm

omit [NeZero l] in
private theorem tsNode_re_cast (A : Matrix (Site l) (Site l) ℝ) :
    (A.map fun r => (r : ℂ)).map Complex.re = A := by
  ext a b; simp

omit [NeZero l] in
private theorem tsNode_re_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix (Site l) (Site l) ℂ) :
    (∑ y ∈ s, A y).map Complex.re = ∑ y ∈ s, (A y).map Complex.re := by
  ext a b
  simp [Matrix.sum_apply, Complex.re_sum]

/-- The forms of the inverse rule for the drift of `𝒦 = 𝓛⁻¹`. -/
private theorem tsNode_Kforms {K L U D Gr : Matrix (Site l) (Site l) ℝ}
    {Nr : Site l → Matrix (Site l) (Site l) ℝ} {a₁ a₂ e : ℝ} (hKT : Kᵀ = K) (hLT : Lᵀ = L)
    (hLK : L * K = offConst) (hKP : K * offConst = K) (hK0 : LoewnerLe 0 K)
    (hKU : LoewnerLe K ((2 : ℝ) • U)) (hU0 : LoewnerLe 0 U) (hNT : ∀ y, (Nr y)ᵀ = Nr y)
    (hforms : ∀ g : Site l → ℝ, |g ⬝ᵥ ((Gr + L * D * L) *ᵥ g)| ≤ a₁ * (g ⬝ᵥ (L *ᵥ g)))
    (hinv : LoewnerLe (∑ y, Nr y * U * Nr y) (a₂ • L)) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (he : 2 * a₁ + 4 * a₂ ≤ e) :
    LoewnerLe (offConst * D * offConst - e • U) (-(K * Gr * K) + ∑ y, K * Nr y * K * Nr y * K) ∧
      LoewnerLe (-(K * Gr * K) + ∑ y, K * Nr y * K * Nr y * K)
        (offConst * D * offConst + e • U) := by
  have key : ∀ f : Site l → ℝ,
      |f ⬝ᵥ ((-(K * Gr * K) + ∑ y, K * Nr y * K * Nr y * K) *ᵥ f) -
          f ⬝ᵥ ((offConst * D * offConst) *ᵥ f) -
          (∑ y, (Nr y *ᵥ (K *ᵥ f)) ⬝ᵥ (K *ᵥ (Nr y *ᵥ (K *ᵥ f))))|
        ≤ 2 * a₁ * (f ⬝ᵥ (U *ᵥ f)) ∧
      0 ≤ ∑ y, (Nr y *ᵥ (K *ᵥ f)) ⬝ᵥ (K *ᵥ (Nr y *ᵥ (K *ᵥ f))) ∧
      ∑ y, (Nr y *ᵥ (K *ᵥ f)) ⬝ᵥ (K *ᵥ (Nr y *ᵥ (K *ᵥ f))) ≤ 4 * a₂ * (f ⬝ᵥ (U *ᵥ f)) := by
    intro f
    set g := K *ᵥ f with hg
    have hq0 : ∀ (A : Matrix (Site l) (Site l) ℝ), LoewnerLe 0 A → ∀ h, 0 ≤ h ⬝ᵥ (A *ᵥ h) :=
      fun A hA h => by have := hA h; rwa [Matrix.zero_mulVec, dotProduct_zero] at this
    have hKU' : ∀ h, h ⬝ᵥ (K *ᵥ h) ≤ 2 * (h ⬝ᵥ (U *ᵥ h)) := fun h => by
      have := hKU h; rwa [tsNode_form_smul] at this
    have hKKf : f ⬝ᵥ ((K * Gr * K) *ᵥ f) = g ⬝ᵥ (Gr *ᵥ g) := by
      have := tsNode_dot_conj K Gr f; rwa [hKT] at this
    have hgLg : g ⬝ᵥ (L *ᵥ g) = f ⬝ᵥ (K *ᵥ f) := by
      have := tsNode_dot_conj K L f
      rw [hKT, Matrix.mul_assoc, hLK, hKP] at this
      exact this.symm
    have hLg : L *ᵥ g = offConst *ᵥ f := by rw [hg, mulVec_mulVec, hLK]
    have hLDL : g ⬝ᵥ ((L * D * L) *ᵥ g) = f ⬝ᵥ ((offConst * D * offConst) *ᵥ f) := by
      have h1 := tsNode_dot_conj L D g
      have h2 := tsNode_dot_conj offConst D f
      rw [hLT] at h1
      rw [tsNode_offT] at h2
      rw [h1, h2, hLg]
    have hT : ∀ y, f ⬝ᵥ ((K * Nr y * K * Nr y * K) *ᵥ f) =
        (Nr y *ᵥ g) ⬝ᵥ (K *ᵥ (Nr y *ᵥ g)) := fun y => by
      have h1 := tsNode_dot_conj K (Nr y * K * Nr y) f
      have h2 := tsNode_dot_conj (Nr y) K g
      rw [hKT] at h1
      rw [hNT] at h2
      rw [show K * Nr y * K * Nr y * K = K * (Nr y * K * Nr y) * K by simp only [Matrix.mul_assoc],
        h1, h2]
    have hT2 : ∀ y, (Nr y *ᵥ g) ⬝ᵥ (K *ᵥ (Nr y *ᵥ g)) ≤
        2 * (g ⬝ᵥ ((Nr y * U * Nr y) *ᵥ g)) := fun y => by
      have h2 := tsNode_dot_conj (Nr y) U g
      rw [hNT] at h2
      rw [h2]
      exact hKU' _
    have hsum : f ⬝ᵥ ((-(K * Gr * K) + ∑ y, K * Nr y * K * Nr y * K) *ᵥ f) =
        -(g ⬝ᵥ (Gr *ᵥ g)) + ∑ y, (Nr y *ᵥ g) ⬝ᵥ (K *ᵥ (Nr y *ᵥ g)) := by
      rw [tsNode_form_add, sum_mulVec, dotProduct_sum, ← hKKf, Matrix.neg_mulVec, dotProduct_neg]
      exact congrArg _ (Finset.sum_congr rfl fun y _ => hT y)
    have hfm := hforms g
    rw [tsNode_form_add, hLDL, hgLg] at hfm
    have hKf := hKU' f
    have hKf0 := hq0 K hK0 f
    refine ⟨?_, Finset.sum_nonneg fun y _ => hq0 K hK0 _, ?_⟩
    · rw [hsum]
      have : -(g ⬝ᵥ (Gr *ᵥ g)) + (∑ y, (Nr y *ᵥ g) ⬝ᵥ (K *ᵥ (Nr y *ᵥ g))) -
          f ⬝ᵥ ((offConst * D * offConst) *ᵥ f) - (∑ y, (Nr y *ᵥ g) ⬝ᵥ (K *ᵥ (Nr y *ᵥ g))) =
          -(g ⬝ᵥ (Gr *ᵥ g) + f ⬝ᵥ ((offConst * D * offConst) *ᵥ f)) := by ring
      rw [this, abs_neg]
      nlinarith
    · calc ∑ y, (Nr y *ᵥ g) ⬝ᵥ (K *ᵥ (Nr y *ᵥ g))
          ≤ ∑ y, 2 * (g ⬝ᵥ ((Nr y * U * Nr y) *ᵥ g)) := Finset.sum_le_sum fun y _ => hT2 y
        _ = 2 * (g ⬝ᵥ ((∑ y, Nr y * U * Nr y) *ᵥ g)) := by
            rw [sum_mulVec, dotProduct_sum, Finset.mul_sum]
        _ ≤ 2 * (a₂ * (g ⬝ᵥ (L *ᵥ g))) := by
            have := hinv g; rw [tsNode_form_smul] at this; linarith
        _ ≤ 4 * a₂ * (f ⬝ᵥ (U *ᵥ f)) := by rw [hgLg]; nlinarith
  refine ⟨fun f => ?_, fun f => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := key f
    have hU := hU0 f
    rw [Matrix.zero_mulVec, dotProduct_zero] at hU
    rw [sub_mulVec, dotProduct_sub, tsNode_form_smul]
    rw [abs_le] at h1
    nlinarith
  · obtain ⟨h1, h2, h3⟩ := key f
    have hU := hU0 f
    rw [Matrix.zero_mulVec, dotProduct_zero] at hU
    rw [tsNode_form_add (offConst * D * offConst), tsNode_form_smul]
    rw [abs_le] at h1
    nlinarith

private theorem tsNode_WUW {U W : Matrix (Site l) (Site l) ℝ} (hUT : Uᵀ = U)
    (hUP : U * constProj = 0) (hUdet : IsUnit (U + constProj).det) (hWT : Wᵀ = W)
    (hWW : W * W = offConstInv U) : W * U * W = offConst := by
  obtain ⟨-, hBP, hPB, hUB, -, -⟩ := tsNode_K hUT hUP hUdet
  obtain ⟨-, hBdet⟩ := tsNode_offInv_offInv hUT hUP hUdet
  have hWP : W * constProj = 0 := by
    rw [← Matrix.conjTranspose_mul_self_eq_zero, conjTranspose_eq_transpose_of_trivial,
      transpose_mul, tsNode_PT, hWT, Matrix.mul_assoc, ← Matrix.mul_assoc W, hWW, hBP,
      Matrix.mul_zero]
  have e1 : W * U * W * offConstInv U = offConstInv U := by
    have h : W * U * W * (W * W) = W * (U * (W * W)) * W := by simp only [Matrix.mul_assoc]
    rw [hWW] at h
    rw [h, hUB, offConst, Matrix.mul_sub, Matrix.mul_one, hWP, sub_zero, hWW]
  have e2 : W * U * W * constProj = 0 := by rw [Matrix.mul_assoc, hWP, Matrix.mul_zero]
  have e3 : offConst * (offConstInv U + constProj) = offConstInv U := by
    rw [offConst, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, hPB, tsNode_PP, zero_add,
      add_sub_cancel_right]
  have h : W * U * W * (offConstInv U + constProj) = offConst * (offConstInv U + constProj) := by
    rw [Matrix.mul_add, e1, e2, add_zero, e3]
  have h2 := congrArg (· * (offConstInv U + constProj)⁻¹) h
  rwa [Matrix.mul_assoc _ (offConstInv U + constProj), Matrix.mul_assoc offConst,
    mul_nonsing_inv _ hBdet, Matrix.mul_one, Matrix.mul_one] at h2


/-- §19.2 at a node, drifts and noise brackets along the continuation step from `ν₀`,
`γ = 1/𝔪'`, `ε = J₀/K`, `b₂ = ε^{2/3} + ε`: under the node conditions of a trial, the field
drift `≤ 2‖v‖_∞` with bracket `≤ C₂ε`, `𝓛Q = −Q + Q² + O(C₂(‖v‖_∞ + √ε + ε))` with brackets
`≤ C₂b₂` ((13.12) [cl:analytic]); at a size with the rest of (19.3) [ts:freq] and the form
conditions, the inverse rule `Re 𝓛𝒦 = Π₀Γ⁻¹Π₀ ± eU_s`, `e = C₂(‖v‖_∞ + √ε + b₂ + 𝔪'^{−1/2})`,
and the bracket of (13.14) [cl:primitive]. -/
theorem tsNode_drift (c C CL aρ : ℝ) :
    0 < c → 0 < C → 7 ≤ CL → 19 ≤ aρ →
    ∃ C₂ 𝔪₁ : ℝ, 0 < C₂ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ 𝔪' : ℝ, ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ (E : ℝ) (m : ℂ), TsNodeFrame L 𝔪 𝔪' E m c C →
    ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ), 0 ≤ p.2 → p.2 ≤ Real.log 𝔪 →
    tsMargin E 𝔪' c m p ν₀ →
    let γ := 1 / 𝔪'
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    let d := clData E γ m.im p ν₀
    let d0 := clData E γ m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    let ε := d.J 0 / d.m
    let b₂ := ε ^ (2 / 3 : ℝ) + ε
    let Fν := comparisonNode_fn E γ m.im ρ (fun d => diagonal d.ν) ν₀
    let FQ := comparisonNode_fn E γ m.im ρ (fun d => analyticQ d.G d.β) ν₀
    let FK := comparisonNode_fn E γ m.im ρ (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) ν₀
    let e := C₂ * (supNorm d.v + Real.sqrt ε + b₂ + 𝔪' ^ (-(1 / 2 : ℝ)))
    let Γi := offConst * diagonal (fun x => (d.mass x)⁻¹) * offConst
    (∀ x, ‖genM γ Fν p x x‖ ≤ 2 * supNorm d.v) ∧
      (∀ x, ∑ y, ‖noiseM γ Fν p y x x‖ ^ 2 ≤ C₂ * ε) ∧
      OpNormLe (genM γ FQ p - (-FQ p + FQ p * FQ p)) (C₂ * (supNorm d.v + Real.sqrt ε + ε)) ∧
      OpNormLe (∑ y, (noiseM γ FQ p y)ᴴ * noiseM γ FQ p y) (C₂ * b₂) ∧
      OpNormLe (∑ y, noiseM γ FQ p y * (noiseM γ FQ p y)ᴴ) (C₂ * b₂) ∧
      (TsGapOrig L 𝔪' E m c C → comparisonNode_margin E 𝔪' c m p ν₀ →
        LoewnerLe (Γi - e • refU d0.Lap c₀ p.2) ((genM γ FK p).map Complex.re) ∧
        LoewnerLe ((genM γ FK p).map Complex.re) (Γi + e • refU d0.Lap c₀ p.2) ∧
        ∀ r : ℝ, p.2 ≤ r → ∀ W : Matrix (Site L) (Site L) ℝ, Wᵀ = W →
          W * W = refL d0.Lap c₀ r →
          LoewnerLe (∑ y, (W * (noiseM γ FK p y).map Complex.re * W) *
              (W * (noiseM γ FK p y).map Complex.re * W))
            ((C₂ * (b₂ + 𝔪' ^ (-(1 / 2 : ℝ)))) • offConst)) := by
  intro hc hC hCL haρ
  obtain ⟨𝔪N, hN2, hNc, hN⟩ := tsNode_node c C CL hc hC hCL
  obtain ⟨𝔪P, hP⟩ := tsNode_polylog C CL hC hCL
  have hc0 : 0 < min 1 c := lt_min one_pos hc
  have hCa : 1 ≤ 4 / min 1 c := by
    rw [le_div_iff₀ hc0]; linarith [min_le_left 1 c]
  have ha : (0 : ℝ) < 2 * CL + 10 := by linarith
  obtain ⟨Cd, A', -, -, hbr⟩ := contStep_branch (4 / min 1 c) hCa
  obtain ⟨Cd', A'', -, -, hcaps⟩ := branch_caps (4 / min 1 c) hCa
  obtain ⟨Cw, hCw, hwarm⟩ := Warm.warm_inverse (4 / min 1 c) (2 * CL + 10) hCa ha
  obtain ⟨Cf, hCf, hforms⟩ := cl_forms (4 / min 1 c) (2 * CL + 10) hCa ha
  obtain ⟨Can, hCan, hanal⟩ := cl_analytic (4 / min 1 c) (2 * CL + 10) hCa ha
  obtain ⟨Cr, hCr, hrowc⟩ := cl_row (4 / min 1 c) (2 * CL + 10) hCa ha
  set Ci := 8 * (1 + 1 / c) * Cr + 16 * Cr * (1 / c ^ 2 + 1 / c) with hCidef
  have hCi : 0 < Ci := by positivity
  set C₂ := 2 * Cw + Can + 2 * Cf + 8 * Ci + 2 with hC₂
  refine ⟨C₂, max 𝔪N 𝔪P, by positivity, ?_⟩
  intro 𝔪 h𝔪 𝔪' L _ _ hl hlC E m hfr p ν₀ hs0 hsT hmarg γ ρ d d0 c₀ ε b₂ Fν FQ FK e Γi
  obtain ⟨⟨h𝔪'1, hcY, hY𝔪, hl2, hc1⟩, hβ1, hβinv, hroot, hinvb, hcap, hinvd, hps, hy, hLT, hLP⟩ :=
    hN 𝔪 ((le_max_left _ _).trans h𝔪) 𝔪' L hl hlC E m hfr p ν₀ hs0 hsT hmarg
  have h𝔪N := (le_max_left _ _).trans h𝔪
  have h𝔪2 : 2 ≤ 𝔪 := hN2.trans h𝔪N
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪'0 : 0 < 𝔪' := by linarith
  have hY0 : 0 < m.im := lt_of_lt_of_le hc hcY
  set V := (L : ℝ) ^ 2 with hV
  have h𝔪V : 𝔪 ≤ V := le_trans (le_self_pow₀ h𝔪1 (by norm_num)) hl2
  have hV1 : 1 ≤ V := le_trans h𝔪1 h𝔪V
  obtain ⟨hρ0, hρle⟩ := tsNode_rho (V := V) hV1 hc0 haρ (le_trans (h𝔪N.trans' hNc) h𝔪V)
  have hγ : (0 : ℝ) < γ := one_div_pos.mpr h𝔪'0
  have hγ1 : γ ≤ V := le_trans (by rw [div_le_one h𝔪'0]; exact h𝔪'1) hV1
  obtain ⟨hbranch, hpU, hνp, -, -, -⟩ := hbr L E γ V ρ p ν₀ hγ le_rfl hβinv hroot hinvb hcap
    hρ0 hρle
  have hcp := hcaps L E γ m.im V ρ p ν₀ hγ le_rfl hβinv hγ1 (hβ1.trans hV1)
    hY0 (hY𝔪.trans h𝔪V) hroot hinvb hcap hρ0 hρle
  set U : Set ((Site L → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| <
      1 / (1000 * (4 / min 1 c)) * V ^ (-18 : ℝ) * ρ} with hUdef
  set ν : (Site L → ℝ) × ℝ → Site L → ℂ := fun q => (contStep E γ ρ q ν₀).getD 0 with hνdef
  have hUo : IsOpen U := hbranch.1
  have hcl : branchCl E γ m.im ν p = d := congrArg (clData E γ m.im p) hνp
  have hst : BranchState E γ m.im (2 * CL + 10) (4 / min 1 c) 𝔪 ν U p :=
    ⟨hγ, hY0, by linarith, hbranch, hpU, by rw [hcl]; exact hinvd, by rw [hcl]; exact hps⟩
  -- common facts
  obtain ⟨hH, hHr, hroot', hG'⟩ := tsNode_root (E := E) (γ := γ) hY0 hroot
  have hdm : 0 < d.m := by change 0 < 1 / (γ * m.im); positivity
  have hdβ : 0 < d.β := by
    change 0 < m.im ^ 2 * remVar γ p.2
    exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
  obtain ⟨hmass, hCsym, hrowC⟩ := typicalImproveSteps_wardC hH hHr d hdm hdβ hroot' hG'
  have hε0 : 0 ≤ ε := by
    refine div_nonneg (Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ => ?_) hdm.le
    simp only [mul_zero, pow_zero, mul_one]
    exact mul_nonneg (hmass b).le (sq_nonneg _)
  have hsv : 0 ≤ supNorm d.v := Real.iSup_nonneg fun x => norm_nonneg _
  have hm12 : 0 ≤ 𝔪' ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg h𝔪'0.le _
  have hb₂ : ε ≤ b₂ := le_add_of_nonneg_left (Real.rpow_nonneg hε0 _)
  have hb₂0 : 0 ≤ b₂ := hε0.trans hb₂
  have hsqε : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg _
  -- the field
  have hbd : Warm.branchData (1 / γ) E γ ν p = Warm.branchData (1 / γ) E γ (fun _ => ν₀) p := by
    simp only [Warm.branchData, hνp]
  have hdetb : IsUnit (1 - (Warm.branchData (1 / γ) E γ ν p).Qd).det := by
    rw [hbd]; exact hinvb.1
  obtain ⟨-, -, -, hyb, -⟩ := branchCl_scale (E := E) hγ hY0 ν p
  obtain ⟨-, -, hub, -, -, -, hvb, -⟩ := branchCl_unitFree (E := E) hγ hY0 ν p
  rw [hcl] at hyb hub hvb
  have hν2 : ContDiffAt ℝ 2 ν p := (hbranch.2.1.contDiffAt (hUo.mem_nhds hpU)).of_le (by norm_num)
  have hνx : ∀ x, ContDiffAt ℝ 2 (fun q => ν q x) p := fun x =>
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Site L => ℂ) (n := 2) x).contDiffAt.comp p hν2
  have hFν : ∀ x, (fun q => Fν q x x) = fun q => ((m.im⁻¹ : ℝ) : ℂ) * ν q x := fun x => by
    funext q
    simp only [Fν, comparisonNode_fn, diagonal_apply_eq, clData]
    rw [div_eq_inv_mul, Complex.ofReal_inv]
  have hgenν : ∀ x, genM γ Fν p x x = ((d.y x : ℝ) : ℂ) * d.v x := fun x => by
    have h := (branch_response hγ hbranch hpU hdetb x x x).2.1
    simp only [genM, of_apply]
    rw [hFν x, tsNode_gen_rsmul γ _ (hνx x), h, hyb, hvb]
    push_cast
    field_simp
  have hnzν : ∀ j x, noiseM γ Fν p j x x = ((d.y x : ℝ) : ℂ) * d.u j x := fun j x => by
    have h := (branch_response hγ hbranch hpU hdetb j x x).1
    simp only [noiseM, of_apply]
    rw [hFν x, tsNode_nz_rsmul γ _ (hνx x), h, hyb, hub]
    push_cast
    field_simp
  have hw := (hwarm L _ _ 𝔪 d hH hHr hdβ hdm (by linarith) hroot' hG' hinvd hps).1
  -- `Q`
  obtain ⟨hQ1, hQ2, hQ3⟩ := hanal L E γ m.im 𝔪 ν U p hst FQ (Or.inl rfl)
  rw [hcl] at hQ1 hQ2 hQ3
  have hC₂an : Can ≤ C₂ := by rw [hC₂]; linarith only [hCw, hCf, hCi]
  refine ⟨fun x => ?_, fun x => ?_,
    tsNode_op_mono (by positivity) (mul_le_mul_of_nonneg_right hC₂an (by positivity)) hQ1,
    tsNode_op_mono (by positivity) (mul_le_mul_of_nonneg_right hC₂an hb₂0) hQ2,
    tsNode_op_mono (by positivity) (mul_le_mul_of_nonneg_right hC₂an hb₂0) hQ3,
    fun hgap hcm => ?_⟩
  · rw [hgenν, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [(hy x).1])]
    have h1 : ‖d.v x‖ ≤ supNorm d.v :=
      le_ciSup (f := fun x => ‖d.v x‖) (Set.finite_range _).bddAbove x
    nlinarith [(hy x).2, norm_nonneg (d.v x)]
  · simp only [hnzν, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (show 0 ≤ d.y x by linarith only [(hy x).1]), mul_pow, ← Finset.mul_sum]
    have h1 := hw x
    have h2 : d.y x ^ 2 ≤ 2 := by nlinarith [(hy x).1, (hy x).2]
    have h3 : 0 ≤ ∑ j, ‖d.u j x‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    calc d.y x ^ 2 * ∑ j, ‖d.u j x‖ ^ 2 ≤ 2 * (Cw * ε) :=
          mul_le_mul h2 h1 h3 (by norm_num)
      _ ≤ C₂ * ε := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by rw [hC₂]; linarith only [hCw, hCan, hCf, hCi]) hε0
  -- `𝒦`: the data of `U_s`
  obtain ⟨h13, hle, -, hroot0, hR, -⟩ := hfr
  obtain ⟨hc₀e, A, hLc0, hAe, hA0, -, hA⟩ := tsNode_sym h𝔪2 hc h𝔪'1 hle hcY hc1 hl hroot0 hgap
  have hc₀0 : 0 < c₀ := by rw [show c₀ = m.im ^ 3 / 𝔪' ^ 2 from hc₀e]; positivity
  obtain ⟨hUT, hU0, hUP, hUdet, -⟩ := tsNode_Us h𝔪2 hc h𝔪'1 hle hcY hc1 hl hroot0 hgap hs0 hsT
  unfold comparisonNode_margin at hcm
  obtain ⟨-, -, -, hLlo, hLhi⟩ := hcm
  obtain ⟨hLdet, hK0, -, hKhi⟩ := tsNode_nlap hUT hU0 hUP hUdet hLT hLP hLlo hLhi
  have hUe := (tsNode_refU A hAe hA0 (fun k hk => (hA k hk).1) c₀ hc₀0 d0.Lap hLc0 p.2 hs0).1
  -- `𝒦`: the inverse rule
  set F : (Site L → ℝ) × ℝ → Matrix (Site L) (Site L) ℝ := fun q => (branchCl E γ m.im ν q).Lap
    with hFdef
  have hF2 : ∀ a b, ContDiffOn ℝ 2 (fun q => F q a b) U := fun a b =>
    (hcp a b).2.1.of_le (by norm_num)
  have hFsym : ∀ q ∈ U, (F q)ᵀ = F q := fun q hq =>
    (tsNode_lap (E := E) hγ hY0 (hbranch.2.2 q hq)).1
  have hFP : ∀ q ∈ U, F q * constProj = 0 := fun q hq =>
    (tsNode_lap (E := E) hγ hY0 (hbranch.2.2 q hq)).2
  have hFp : F p = d.Lap := congrArg RespData.Lap hcl
  obtain ⟨hnz, hgen⟩ := offConstInv_rule hγ.le hUo hpU hF2 hFsym hFP (by rw [hFp]; exact hLdet)
  set K := offConstInv d.Lap with hKdef
  set Nr : Site L → Matrix (Site L) (Site L) ℝ := fun y =>
    (noiseM γ (fun q => (F q).map fun r => (r : ℂ)) p y).map Complex.re with hNrdef
  have hNre := fun y => tsNode_Nreal (γ := γ) hUo hpU hF2 hFsym y
  have hKc : (offConstInv (F p)).map (fun r => (r : ℂ)) = K.map (fun r => (r : ℂ)) := by rw [hFp]
  have hFK : FK = fun q => (offConstInv (F q)).map fun r => (r : ℂ) := rfl
  have hNK : ∀ y, (noiseM γ FK p y).map Complex.re = -(K * Nr y * K) := fun y => by
    rw [hFK, hnz y]
    beta_reduce
    rw [hKc, (hNre y).1, tsNode_cast_mul, tsNode_cast_mul, Matrix.map_neg _ (fun a => by simp),
      tsNode_re_cast]
  set Gr := (genM γ (fun q => (F q).map fun r => (r : ℂ)) p).map Complex.re with hGr
  have hGK : (genM γ FK p).map Complex.re = -(K * Gr * K) + ∑ y, K * Nr y * K * Nr y * K := by
    rw [hFK, hgen]
    beta_reduce
    rw [hKc, Matrix.map_add _ (fun a b => by simp), Matrix.map_neg _ (fun a => by simp),
      tsNode_re_sand, tsNode_re_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [(hNre y).1, tsNode_cast_mul, tsNode_cast_mul, tsNode_cast_mul, tsNode_cast_mul,
      tsNode_re_cast]
  obtain ⟨-, hKP0, -, hLK, -, hKT⟩ := tsNode_K hLT hLP hLdet
  have hKP : K * offConst = K := by rw [offConst, Matrix.mul_sub, Matrix.mul_one, hKP0, sub_zero]
  have hLc : branchLap E γ m.im ν p = d.Lap.map (fun r => (r : ℂ)) := by
    change (branchCl E γ m.im ν p).Lap.map _ = _
    rw [hcl]
  have hforms' : ∀ g : Site L → ℝ,
      |g ⬝ᵥ ((Gr + d.Lap * diagonal (fun x => (d.mass x)⁻¹) * d.Lap) *ᵥ g)| ≤
        Cf * (supNorm d.v + Real.sqrt ε + ε) * (g ⬝ᵥ (d.Lap *ᵥ g)) := fun g => by
    have h := hforms L E γ m.im 𝔪 ν U p hst g
    rw [hLc, hcl] at h
    refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans h)
    rw [← tsNode_reform, Matrix.map_add _ (fun a b => by simp),
      show (diagonal fun x => (((d.mass x)⁻¹ : ℝ) : ℂ)) =
        (diagonal fun x => (d.mass x)⁻¹).map (fun r => (r : ℂ)) from
        (Matrix.diagonal_map (by simp)).symm,
      tsNode_cast_mul, tsNode_cast_mul, tsNode_re_cast]
    rfl
  -- (13.13) without a window on `E`
  obtain ⟨hr1, hr2⟩ := hrowc L E γ m.im 𝔪 ν U p hst
  rw [hcl] at hr1 hr2
  have hdh : d.h = c₀ * Real.exp (-p.2) := by
    rw [show c₀ = m.im ^ 3 / 𝔪' ^ 2 from hc₀e]
    change m.im ^ 2 * remVar (1 / 𝔪') p.2 / (1 / (1 / 𝔪' * m.im)) = _
    unfold remVar
    field_simp
  have hc₀m : c₀ * d.m = m.im ^ 2 / 𝔪' := by
    rw [show c₀ = m.im ^ 3 / 𝔪' ^ 2 from hc₀e]
    change _ * (1 / (1 / 𝔪' * m.im)) = _
    field_simp
  have hlow := tsNode_low 𝔪' m.im c c₀ d.m A h𝔪'1 hcY hc hc₀m hc₀0 hdm
    (fun k hk => ⟨(hA k hk).1, (hA k hk).2.1⟩)
    (hP 𝔪 ((le_max_right _ _).trans h𝔪) 𝔪' E m.im L h13 hlC hY0.le hR.2.2.1)
  have hNUN : LoewnerLe (∑ y, Nr y * refU d0.Lap c₀ p.2 * Nr y)
      ((Ci * (b₂ + 𝔪' ^ (-(1 / 2 : ℝ)))) • d.Lap) := fun g => by
    rw [hUe, tsNode_form_smul]
    exact tsNode_NUN d hc hCr hb₂0 hm12 (by positivity) hs0 hc₀0 hdm hrowC
      (fun a b => by rw [hCsym a b])
      (fun x => ⟨by linarith only [(hy x).1], by linarith only [(hy x).2]⟩) hdh
      (noiseM γ (branchLap E γ m.im ν) p) (fun y => (hNre y).2) hr1 hr2 A
      (fun k hk => ⟨(hA k hk).1, (hA k hk).2.2⟩) hlow g
  have hX1 : supNorm d.v + Real.sqrt ε + ε ≤
      supNorm d.v + Real.sqrt ε + b₂ + 𝔪' ^ (-(1 / 2 : ℝ)) := by linarith only [hb₂, hm12]
  have hX2 : b₂ + 𝔪' ^ (-(1 / 2 : ℝ)) ≤
      supNorm d.v + Real.sqrt ε + b₂ + 𝔪' ^ (-(1 / 2 : ℝ)) := by linarith only [hsv, hsqε]
  have he : 2 * (Cf * (supNorm d.v + Real.sqrt ε + ε)) +
      4 * (Ci * (b₂ + 𝔪' ^ (-(1 / 2 : ℝ)))) ≤ e := by
    change _ ≤ C₂ * (supNorm d.v + Real.sqrt ε + b₂ + 𝔪' ^ (-(1 / 2 : ℝ)))
    have h0 : 0 ≤ supNorm d.v + Real.sqrt ε + b₂ + 𝔪' ^ (-(1 / 2 : ℝ)) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hX1 hCf.le
    have h2 := mul_le_mul_of_nonneg_left hX2 hCi.le
    have h3 : (2 * Cf + 4 * Ci) * (supNorm d.v + Real.sqrt ε + b₂ + 𝔪' ^ (-(1 / 2 : ℝ))) ≤
        C₂ * (supNorm d.v + Real.sqrt ε + b₂ + 𝔪' ^ (-(1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_right (by rw [hC₂]; linarith only [hCw, hCan, hCi]) h0
    linarith only [h1, h2, h3]
  obtain ⟨hlo, hhi⟩ := tsNode_Kforms (Gr := Gr) (Nr := Nr) hKT hLT hLK hKP hK0 hKhi hU0
    (fun y => (hNre y).2) hforms' hNUN (by positivity) (by positivity) he
  rw [← hGK] at hlo hhi
  refine ⟨hlo, hhi, fun r hr W hWT hWW => ?_⟩
  -- the bracket (13.14)
  obtain ⟨-, hUrT, -, hUrP, hUrdet⟩ :=
    tsNode_refU A hAe hA0 (fun k hk => (hA k hk).1) c₀ hc₀0 d0.Lap hLc0 r (hs0.trans hr)
  have hUsr : LoewnerLe (refU d0.Lap c₀ p.2) (refU d0.Lap c₀ r) := fun f => by
    rw [refU, refU, tsNode_form_add, tsNode_form_add, tsNode_form_smul, tsNode_form_smul]
    have h0 := tsNode_off_nonneg f
    rw [Matrix.zero_mulVec, dotProduct_zero] at h0
    have h1 : c₀⁻¹ * (Real.exp p.2 - 1) ≤ c₀⁻¹ * (Real.exp r - 1) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.exp_le_exp.mpr hr]) (inv_pos.mpr hc₀0).le
    have := mul_le_mul_of_nonneg_right h1 h0
    linarith only [this]
  have hsand := loewner_sandwich (by norm_num : (0 : ℝ) ≤ 2) hKT hUrT hK0 hKP0 hUrP hUrdet
    (tsNode_le_trans hKhi (tsNode_smul_le hUsr (by norm_num)))
  have hb : LoewnerLe (∑ y, (K * Nr y * K) * offConstInv (refU d0.Lap c₀ r) * (K * Nr y * K))
      ((8 * (Ci * (b₂ + 𝔪' ^ (-(1 / 2 : ℝ))))) • refU d0.Lap c₀ r) := fun f => by
    set g := K *ᵥ f with hg
    have hj : ∀ y, f ⬝ᵥ (((K * Nr y * K) * offConstInv (refU d0.Lap c₀ r) * (K * Nr y * K)) *ᵥ f) ≤
          4 * (g ⬝ᵥ ((Nr y * refU d0.Lap c₀ p.2 * Nr y) *ᵥ g)) := fun y => by
      set h := Nr y *ᵥ g with hh
      have hNT : (Nr y)ᵀ = Nr y := (hNre y).2
      have hMs : (K * Nr y * K)ᵀ = K * Nr y * K := by
        rw [transpose_mul, transpose_mul, hKT, hNT, Matrix.mul_assoc]
      have e0 : (K * Nr y * K) *ᵥ f = K *ᵥ h := by rw [hh, hg, mulVec_mulVec, mulVec_mulVec]
      have e1 := tsNode_dot_conj (K * Nr y * K) (offConstInv (refU d0.Lap c₀ r)) f
      have e2 := tsNode_dot_conj K (offConstInv (refU d0.Lap c₀ r)) h
      have e3 := tsNode_dot_conj (Nr y) (refU d0.Lap c₀ p.2) g
      rw [hMs, e0, ← e2, hKT] at e1
      rw [hNT] at e3
      have h1 := hsand h
      have h2 := hKhi h
      rw [tsNode_form_smul] at h1 h2
      rw [e1, e3, ← hh]
      linarith only [h1, h2]
    have hgLg : g ⬝ᵥ (d.Lap *ᵥ g) = f ⬝ᵥ (K *ᵥ f) := by
      have := tsNode_dot_conj K d.Lap f
      rw [hKT, Matrix.mul_assoc, hLK, hKP] at this
      exact this.symm
    have h1 := hNUN g
    have h2 := hKhi f
    have h3 := hUsr f
    rw [tsNode_form_smul] at h1 h2
    have h4 : 0 ≤ Ci * (b₂ + 𝔪' ^ (-(1 / 2 : ℝ))) := by positivity
    have hsum : ∑ y, 4 * (g ⬝ᵥ ((Nr y * refU d0.Lap c₀ p.2 * Nr y) *ᵥ g)) =
        4 * (g ⬝ᵥ ((∑ y, Nr y * refU d0.Lap c₀ p.2 * Nr y) *ᵥ g)) := by
      rw [sum_mulVec, dotProduct_sum, Finset.mul_sum]
    rw [sum_mulVec, dotProduct_sum, tsNode_form_smul]
    refine (Finset.sum_le_sum fun y _ => hj y).trans ?_
    rw [hsum]
    rw [hgLg] at h1
    have h5 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 zero_le_two)) h4
    linarith only [h1, h5]
  have hbW := loewner_conj W hb
  have eL : ∑ y, W * (noiseM γ FK p y).map Complex.re * W *
      (W * (noiseM γ FK p y).map Complex.re * W) =
      Wᵀ * (∑ y, K * Nr y * K * offConstInv (refU d0.Lap c₀ r) * (K * Nr y * K)) * W := by
    rw [hWT, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hNK y, ← show W * W = offConstInv (refU d0.Lap c₀ r) from hWW]
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  have eR : Wᵀ * ((8 * (Ci * (b₂ + 𝔪' ^ (-(1 / 2 : ℝ))))) • refU d0.Lap c₀ r) * W =
      (8 * (Ci * (b₂ + 𝔪' ^ (-(1 / 2 : ℝ))))) • offConst := by
    rw [hWT, Matrix.mul_smul, Matrix.smul_mul, tsNode_WUW hUrT hUrP hUrdet hWT hWW]
  rw [← eL, eR] at hbW
  refine tsNode_le_trans hbW (tsNode_smul_mono tsNode_off_nonneg ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by rw [hC₂]; linarith only [hCw, hCan, hCf]) (by positivity)

end Anderson2D.PathWarm
