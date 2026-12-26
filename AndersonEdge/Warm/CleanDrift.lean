module

public import AndersonEdge.Warm.CleanNode
public import AndersonEdge.Warm.FreeFourth
public import Anderson2D.PathWarm.TsSmoothHeat

/-!
# The low frequencies and the node drift, (17.7) [eq:W7]

The lattice sum over the low frequencies (`edge_lowSum`), the split of the reference `U_s` at the
frequency `√(h₀/Y)` (`edgeRef_low`), the decay of `Q̄_s` (`edgeRefQ_le`), and the drifts and noise
brackets of the field, of `Q` and of `𝓛⁻¹` at a node of the clean stage (`edgeNode_drift`).

The local estimates of the library are for the data with the mass scale `1/(γY)`; the data of
§17.2 have the mass scale `u/Y`, and every relative quantity is the same for the two.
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

/-! ### Matrices orthogonal to constants and their inverses -/

private theorem cleanDrift_op_mono {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (h : OpNormLe M s) : OpNormLe M t := by
  intro x
  refine (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun a _ => sq_nonneg _))

private theorem cleanDrift_card_ne : (Fintype.card (Site l) : ℝ) ≠ 0 := by
  simp [Fintype.card_prod, ZMod.card, NeZero.ne l]

private theorem cleanDrift_PP : (constProj : Matrix (Site l) (Site l) ℝ) * constProj =
    constProj := by
  ext a b
  have := cleanDrift_card_ne (l := l)
  simp only [constProj, Matrix.mul_apply, of_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp

private theorem cleanDrift_PT : (constProj : Matrix (Site l) (Site l) ℝ)ᵀ = constProj := by
  ext a b; rfl

private theorem cleanDrift_offT : (offConst : Matrix (Site l) (Site l) ℝ)ᵀ = offConst := by
  rw [offConst, transpose_sub, transpose_one, cleanDrift_PT]

private theorem cleanDrift_Poff : (constProj : Matrix (Site l) (Site l) ℝ) * offConst = 0 := by
  rw [offConst, Matrix.mul_sub, Matrix.mul_one, cleanDrift_PP, sub_self]

private theorem cleanDrift_PX {X : Matrix (Site l) (Site l) ℝ} (hX : Xᵀ = X)
    (hXP : X * constProj = 0) :
    constProj * X = 0 := by
  have h := congrArg transpose hXP
  rwa [transpose_mul, hX, cleanDrift_PT, transpose_zero] at h

private theorem cleanDrift_K {X : Matrix (Site l) (Site l) ℝ} (hX : Xᵀ = X)
    (hXP : X * constProj = 0)
    (hdet : IsUnit (X + constProj).det) :
    (X + constProj)⁻¹ = offConstInv X + constProj ∧ offConstInv X * constProj = 0 ∧
      constProj * offConstInv X = 0 ∧ X * offConstInv X = offConst ∧
      offConstInv X * X = offConst ∧ (offConstInv X)ᵀ = offConstInv X := by
  have hPX := cleanDrift_PX hX hXP
  have h1 : (X + constProj) * constProj = constProj := by
    rw [Matrix.add_mul, hXP, zero_add, cleanDrift_PP]
  have h2 : (X + constProj)⁻¹ * constProj = constProj := by
    have h := congrArg ((X + constProj)⁻¹ * ·) h1
    simp only [← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul] at h
    exact h.symm
  have hT : ((X + constProj)⁻¹)ᵀ = (X + constProj)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_add, hX, cleanDrift_PT]
  have h3 : constProj * (X + constProj)⁻¹ = constProj := by
    have h := congrArg transpose h2
    rwa [transpose_mul, cleanDrift_PT, hT] at h
  have hKP : offConstInv X * constProj = 0 := by
    rw [offConstInv, Matrix.sub_mul, h2, cleanDrift_PP, sub_self]
  have hPK : constProj * offConstInv X = 0 := by
    rw [offConstInv, Matrix.mul_sub, h3, cleanDrift_PP, sub_self]
  have hKT : (offConstInv X)ᵀ = offConstInv X := by
    rw [offConstInv, transpose_sub, hT, cleanDrift_PT]
  have hXK : X * offConstInv X = offConst := by
    have h := mul_nonsing_inv _ hdet
    rw [Matrix.add_mul, h3] at h
    rw [offConstInv, Matrix.mul_sub, hXP, sub_zero, offConst, ← h]
    abel
  refine ⟨by rw [offConstInv, sub_add_cancel], hKP, hPK, hXK, ?_, hKT⟩
  have h := congrArg transpose hXK
  rwa [transpose_mul, hKT, hX, cleanDrift_offT] at h

private theorem cleanDrift_offInv_eq {X Y : Matrix (Site l) (Site l) ℝ}
    (h : (X + constProj) * (Y + constProj) = 1) :
    offConstInv X = Y ∧ IsUnit (X + constProj).det := by
  refine ⟨?_, isUnit_det_of_right_inverse h⟩
  rw [offConstInv, inv_eq_right_inv h, add_sub_cancel_right]

private theorem cleanDrift_offInv_smul {X : Matrix (Site l) (Site l) ℝ} (hX : Xᵀ = X)
    (hXP : X * constProj = 0) (hdet : IsUnit (X + constProj).det) {t : ℝ} (ht : t ≠ 0) :
    offConstInv (t • X) = t⁻¹ • offConstInv X ∧ IsUnit (t • X + constProj).det := by
  obtain ⟨-, hKP, hPK, hXK, -, -⟩ := cleanDrift_K hX hXP hdet
  refine cleanDrift_offInv_eq ?_
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.smul_mul, Matrix.mul_smul, hXK, hXP, hPK, cleanDrift_PP, mul_inv_cancel₀ ht,
    one_smul, smul_zero, smul_zero, add_zero, zero_add, offConst, sub_add_cancel]

private theorem cleanDrift_offInv_offInv {X : Matrix (Site l) (Site l) ℝ} (hX : Xᵀ = X)
    (hXP : X * constProj = 0) (hdet : IsUnit (X + constProj).det) :
    offConstInv (offConstInv X) = X ∧ IsUnit (offConstInv X + constProj).det := by
  obtain ⟨-, hKP, hPK, -, hKX, -⟩ := cleanDrift_K hX hXP hdet
  refine cleanDrift_offInv_eq ?_
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hKX, hKP, hPX_zero, cleanDrift_PP, offConst,
    add_zero, zero_add, sub_add_cancel]
  where hPX_zero : constProj * X = 0 := cleanDrift_PX hX hXP

private theorem cleanDrift_dot_symm {M : Matrix (Site l) (Site l) ℝ} (hM : Mᵀ = M)
    (u v : Site l → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]

private theorem cleanDrift_dot_conj (S M : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ) :
    f ⬝ᵥ ((Sᵀ * M * S) *ᵥ f) = (S *ᵥ f) ⬝ᵥ (M *ᵥ (S *ᵥ f)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private theorem cleanDrift_cs {A : Matrix (Site l) (Site l) ℝ} (hA : Aᵀ = A) (hA0 : LoewnerLe 0 A)
    (u v : Site l → ℝ) : (u ⬝ᵥ (A *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ (A *ᵥ u)) * (v ⬝ᵥ (A *ᵥ v)) := by
  have h0 : ∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (A *ᵥ f) := fun f => by
    have := hA0 f
    rwa [Matrix.zero_mulVec, dotProduct_zero] at this
  have hq : ∀ t : ℝ, 0 ≤ v ⬝ᵥ (A *ᵥ v) * (t * t) + 2 * (u ⬝ᵥ (A *ᵥ v)) * t +
      u ⬝ᵥ (A *ᵥ u) := fun t => by
    have h := h0 (u + t • v)
    rw [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, cleanDrift_dot_symm hA v u] at h
    simp only [smul_eq_mul] at h
    nlinarith
  have := discrim_le_zero hq
  rw [discrim] at this
  nlinarith

private theorem cleanDrift_null {A : Matrix (Site l) (Site l) ℝ} (hA : Aᵀ = A) (hA0 : LoewnerLe 0 A)
    (v : Site l → ℝ) (hv : v ⬝ᵥ (A *ᵥ v) = 0) : A *ᵥ v = 0 := by
  have h := cleanDrift_cs hA hA0 (A *ᵥ v) v
  rw [hv, mul_zero] at h
  have h0 : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = 0 := by
    have h2 := sq_nonneg ((A *ᵥ v) ⬝ᵥ (A *ᵥ v))
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h h2)
  exact dotProduct_self_eq_zero.mp h0

private theorem cleanDrift_det_of_le {A B : Matrix (Site l) (Site l) ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B)
    (hA0 : LoewnerLe 0 A) (hBP : B * constProj = 0)
    (hdet : IsUnit (A + constProj).det) (hAB : LoewnerLe A B) : IsUnit (B + constProj).det := by
  refine isUnit_iff_ne_zero.mpr fun h0 => ?_
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr h0
  have hPB : constProj * B = 0 := cleanDrift_PX hB hBP
  have hPv : constProj *ᵥ v = 0 := by
    have h := congrArg (constProj *ᵥ ·) hv
    simp only [mulVec_mulVec, Matrix.mul_add, hPB, cleanDrift_PP, zero_add, mulVec_zero] at h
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
    rw [add_mulVec, cleanDrift_null hA hA0 v hAv, hPv, add_zero]
  exact hv0 (eq_zero_of_mulVec_eq_zero hdet.ne_zero hav)

private theorem cleanDrift_off_nonneg : LoewnerLe 0 (offConst : Matrix (Site l) (Site l) ℝ) := by
  intro f
  have h := cleanDrift_dot_conj offConst 1 f
  rw [cleanDrift_offT, Matrix.mul_one] at h
  have e : (offConst : Matrix (Site l) (Site l) ℝ) * offConst = offConst := by
    conv_lhs => arg 1; rw [offConst]
    rw [Matrix.sub_mul, Matrix.one_mul, cleanDrift_Poff, sub_zero]
  rw [e] at h
  rw [Matrix.zero_mulVec, dotProduct_zero, h, Matrix.one_mulVec]
  exact Finset.sum_nonneg fun a _ => mul_self_nonneg _

private theorem cleanDrift_le_trans {A B C : Matrix (Site l) (Site l) ℝ} (h1 : LoewnerLe A B)
    (h2 : LoewnerLe B C) : LoewnerLe A C := fun f => (h1 f).trans (h2 f)

private theorem cleanDrift_form_smul (t : ℝ) (A : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ) :
    f ⬝ᵥ ((t • A) *ᵥ f) = t * (f ⬝ᵥ (A *ᵥ f)) := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

private theorem cleanDrift_form_add (A B : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ) :
    f ⬝ᵥ ((A + B) *ᵥ f) = f ⬝ᵥ (A *ᵥ f) + f ⬝ᵥ (B *ᵥ f) := by
  rw [add_mulVec, dotProduct_add]

private theorem cleanDrift_smul_mono {A : Matrix (Site l) (Site l) ℝ} (hA : LoewnerLe 0 A) {s t : ℝ}
    (hst : s ≤ t) : LoewnerLe (s • A) (t • A) := by
  intro f
  have h := hA f
  rw [Matrix.zero_mulVec, dotProduct_zero] at h
  rw [cleanDrift_form_smul, cleanDrift_form_smul]
  exact mul_le_mul_of_nonneg_right hst h

private theorem cleanDrift_smul_le {A B : Matrix (Site l) (Site l) ℝ} (h : LoewnerLe A B) {t : ℝ}
    (ht : 0 ≤ t) : LoewnerLe (t • A) (t • B) := by
  intro f
  rw [cleanDrift_form_smul, cleanDrift_form_smul]
  exact mul_le_mul_of_nonneg_left (h f) ht

/-! ### Circulant matrices and the symbol of `U_s` -/

private theorem cleanDrift_phase_add (k x y : Site l) :
    phase l k (x + y) = phase l k x * phase l k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

private theorem cleanDrift_phase_neg (k x : Site l) :
    phase l k (-x) = starRingEnd ℂ (phase l k x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, AddChar.map_neg_eq_conj, map_mul]

private theorem cleanDrift_phase_negk (k x : Site l) : phase l (-k) x = phase l k (-x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, neg_mul]

private theorem cleanDrift_phase_comm (k x : Site l) : phase l k x = phase l x k := by
  simp only [phase, mul_comm]

private theorem cleanDrift_phase_zero (x : Site l) : phase l 0 x = 1 := by
  simp [phase]

private theorem cleanDrift_phase_norm (k x : Site l) : ‖phase l k x‖ = 1 := by
  simp [phase, ZMod.stdAddChar_apply]

private theorem cleanDrift_orth (k k' : Site l) :
    ∑ x : Site l, phase l k x * starRingEnd ℂ (phase l k' x) =
      if k = k' then (l : ℂ) ^ 2 else 0 := by
  have h : ∀ x, phase l k x * starRingEnd ℂ (phase l k' x) = phase l (k - k') x := by
    intro x
    calc phase l k x * starRingEnd ℂ (phase l k' x) = phase l k x * phase l (-k') x := by
          rw [cleanDrift_phase_negk, cleanDrift_phase_neg]
      _ = phase l x (k + -k') := by
          rw [cleanDrift_phase_comm k, cleanDrift_phase_comm (-k'), cleanDrift_phase_add]
      _ = phase l (k - k') x := by rw [← sub_eq_add_neg, cleanDrift_phase_comm]
  simp only [h, phase_sum, sub_eq_zero]

private theorem cleanDrift_ker_sub (σ : Site l → ℝ) (a b : Site l) : inverse_ker σ (a - b) =
      ((l : ℂ) ^ 2)⁻¹ * ∑ k, (σ k : ℂ) * (phase l k a * starRingEnd ℂ (phase l k b)) := by
  simp only [inverse_ker, sub_eq_add_neg, cleanDrift_phase_add, cleanDrift_phase_neg]

private theorem cleanDrift_ker_neg (σ : Site l → ℝ) (x : Site l) :
    inverse_ker σ (-x) = starRingEnd ℂ (inverse_ker σ x) := by
  simp only [inverse_ker, map_mul, map_sum, map_inv₀, map_pow, map_natCast, Complex.conj_ofReal,
    cleanDrift_phase_neg]

private theorem cleanDrift_ker_real (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (x : Site l) :
    ((inverse_ker σ x).re : ℂ) = inverse_ker σ x := by
  have h : starRingEnd ℂ (inverse_ker σ x) = inverse_ker σ x := by
    rw [← cleanDrift_ker_neg]
    simp only [inverse_ker]
    congr 1
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by simp [hσ, cleanDrift_phase_negk]
  exact Complex.conj_eq_iff_re.mp h

private theorem cleanDrift_circ_mul (σ τ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k)
    (hτ : ∀ k, τ (-k) = τ k) : inverse_circ σ * inverse_circ τ = inverse_circ (σ * τ) := by
  have hστ : ∀ k, (σ * τ) (-k) = (σ * τ) k := fun k => by simp [hσ, hτ]
  have hL : ((l : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  ext a c
  apply Complex.ofReal_injective
  rw [Matrix.mul_apply]
  push_cast
  simp only [inverse_circ, of_apply, cleanDrift_ker_real σ hσ, cleanDrift_ker_real τ hτ,
    cleanDrift_ker_real _ hστ]
  simp only [cleanDrift_ker_sub]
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
    simp only [← Finset.mul_sum, cleanDrift_orth, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Pi.mul_apply]
    push_cast
    ring
  simp only [e, ← Finset.mul_sum]
  field_simp

private theorem cleanDrift_circ_one : inverse_circ (fun _ : Site l => (1 : ℝ)) = 1 := by
  ext a b
  have hL : ((l : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  simp only [inverse_circ, inverse_ker, of_apply, Complex.ofReal_one, one_mul]
  rw [show (∑ k : Site l, phase l k (a - b)) = ∑ k, phase l (a - b) k from
    Finset.sum_congr rfl fun k _ => cleanDrift_phase_comm _ _, phase_sum]
  by_cases h : a = b
  · subst h
    simp [hL]
  · rw [ite_eq_right (sub_ne_zero.mpr h), one_apply_ne h]
    simp

private theorem cleanDrift_constProj :
    (constProj : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 1 else 0) := by
  ext a b
  have e : ((l : ℂ) ^ 2)⁻¹ = ((((l : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  simp only [constProj, inverse_circ, inverse_ker, of_apply]
  rw [Finset.sum_eq_single (0 : Site l) (fun k _ hk => by simp [hk]) (by simp),
    typicalImproveSteps_card, e]
  simp only [↓reduceIte, cleanDrift_phase_zero, Complex.ofReal_one, mul_one, Complex.ofReal_re]

private theorem cleanDrift_circ_add (σ τ : Site l → ℝ) :
    inverse_circ (σ + τ) = inverse_circ σ + inverse_circ τ := by
  ext a b
  rw [Matrix.add_apply]
  simp only [inverse_circ, inverse_ker, of_apply, Pi.add_apply, Complex.ofReal_add,
    add_mul, Finset.sum_add_distrib, mul_add, Complex.add_re]

private theorem cleanDrift_circ_smul (c : ℝ) (σ : Site l → ℝ) :
    inverse_circ (c • σ) = c • inverse_circ σ := by
  ext a b
  rw [Matrix.smul_apply, smul_eq_mul]
  simp only [inverse_circ, inverse_ker, of_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [show (∑ k, (c : ℂ) * (σ k : ℂ) * phase l k (a - b)) =
      (c : ℂ) * ∑ k, (σ k : ℂ) * phase l k (a - b) by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring]
  rw [mul_left_comm, Complex.re_ofReal_mul]

private theorem cleanDrift_circ_sub (σ τ : Site l → ℝ) :
    inverse_circ (σ - τ) = inverse_circ σ - inverse_circ τ :=
  eq_sub_of_add_eq (by rw [← cleanDrift_circ_add, sub_add_cancel])

private theorem cleanDrift_circ_transpose (σ : Site l → ℝ) :
    (inverse_circ σ)ᵀ = inverse_circ σ := by
  ext a b
  simp only [transpose_apply, inverse_circ, of_apply]
  rw [← neg_sub, cleanDrift_ker_neg, Complex.conj_re]

private theorem cleanDrift_offConst :
    (offConst : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 0 else 1) := by
  rw [offConst, cleanDrift_constProj, ← cleanDrift_circ_one, ← cleanDrift_circ_sub]
  congr 1
  funext k
  by_cases h : k = 0 <;> simp [h]

private theorem cleanDrift_quad (σ f : Site l → ℝ) : f ⬝ᵥ (inverse_circ σ *ᵥ f) =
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
      simp only [Complex.ofReal_mul, e3, Finset.mul_sum, cleanDrift_ker_sub]
      conv_rhs => rw [Finset.sum_comm]; enter [2, a]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun k _ => by ring
    rw [e1, e2, Complex.ofReal_re]
  rw [Complex.ofReal_re] at h
  exact Complex.ofReal_injective h

private theorem cleanDrift_quad_nonneg (σ : Site l → ℝ) (h : ∀ k, 0 ≤ σ k) (f : Site l → ℝ) :
    0 ≤ f ⬝ᵥ (inverse_circ σ *ᵥ f) := by
  rw [cleanDrift_quad]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => mul_nonneg (h k) (sq_nonneg _))

private theorem cleanDrift_F_neg (z : ℂ) (x : Site l) :
    freeKernel l z 0 (-x) = freeKernel l z 0 x := by
  simp only [freeKernel, of_apply, zero_sub, neg_neg]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by
    simp [cleanDrift_phase_negk, dispersion_neg]

private theorem cleanDrift_F_apply (z : ℂ) (a b : Site l) :
    freeKernel l z a b = freeKernel l z 0 (a - b) := by
  rw [← cleanDrift_F_neg z (a - b)]
  simp [freeKernel]

private theorem cleanDrift_Phat_real (γ : ℝ) (z : ℂ) (k : Site l) :
    (((freePhat l γ z k).re : ℝ) : ℂ) = freePhat l γ z k := by
  apply Complex.conj_eq_iff_re.mp
  simp only [freePhat, map_sum, map_mul, Complex.conj_ofReal, ← cleanDrift_phase_neg]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun x => by simp [cleanDrift_F_neg]

private theorem cleanDrift_Phat_even (γ : ℝ) (z : ℂ) (k : Site l) :
    freePhat l γ z (-k) = freePhat l γ z k := by
  simp only [freePhat, cleanDrift_phase_negk]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun x => by simp [cleanDrift_F_neg]

private theorem cleanDrift_circ_Phat (γ : ℝ) (z : ℂ) (a b : Site l) :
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
        rw [mul_assoc, ← cleanDrift_phase_add, cleanDrift_phase_comm]
    simp only [e]
    rw [Finset.sum_eq_single (-y) (fun x _ hx => by
      rw [ite_eq_right (fun h => hx (eq_neg_of_add_eq_zero_left h)), mul_zero]) (by simp)]
    rw [ite_eq_left (neg_add_cancel y), cleanDrift_F_neg, mul_comm, mul_assoc, mul_inv_cancel₀ hL,
      mul_one]
  simp only [inverse_circ, inverse_ker, of_apply, cleanDrift_Phat_real, key, Complex.ofReal_re]
  rw [cleanDrift_F_apply z a b]

private theorem cleanDrift_Phat_zero (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
    (freePhat l γ (E + γ * m) 0).re = 1 := by
  have hz : 0 < ((E : ℂ) + γ * m).im := hm.1
  have hW := freeKernel_ward (L := l) ((E : ℂ) + γ * m) 0
  rw [freeKernel_diag, ← hm.2] at hW
  have hzim : ((E : ℂ) + γ * m).im = γ * m.im := by simp
  have hsym : ∀ x : Site l, freeKernel l ((E : ℂ) + γ * m) x 0 =
      freeKernel l ((E : ℂ) + γ * m) 0 x := fun x => by
    rw [cleanDrift_F_apply, sub_zero]
  simp only [hsym] at hW
  simp only [freePhat, cleanDrift_phase_zero, mul_one, Complex.re_sum, Complex.ofReal_re]
  rw [← Finset.mul_sum]
  rw [hzim] at hW hz
  have hY : 0 < m.im := pos_of_mul_pos_right hz hγ.le
  field_simp
  nlinarith [hW]

private theorem cleanDrift_refU (A : Site l → ℝ) (hA : ∀ k, A (-k) = A k) (hA0 : A 0 = 0)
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
    rw [cleanDrift_constProj, ← hδ, ← cleanDrift_circ_add,
      cleanDrift_circ_mul _ _ hsym (fun k => by simp [hsym]), ← cleanDrift_circ_one (l := l)]
    congr 1
    funext k
    exact mul_inv_cancel₀ (hne k)
  set σ : Site l → ℝ := fun k => c₀ * A k with hσ
  have hσe : ∀ k, σ (-k) = σ k := fun k => by simp only [hσ, hA]
  have hσ0 : σ 0 = 0 := by simp only [hσ, hA0, mul_zero]
  have hσp : ∀ k, k ≠ 0 → 0 < σ k := fun k hk => mul_pos hc₀ (hpos k hk)
  have hoff : offConstInv (inverse_circ σ) =
      inverse_circ (fun k => if k = 0 then 0 else (σ k)⁻¹) := by
    rw [offConstInv, inv_eq_right_inv (hinv σ hσe hσ0 hσp), cleanDrift_constProj, ← hδ,
      ← cleanDrift_circ_sub]
    congr 1
    funext k
    by_cases hk : k = 0
    · subst hk; simp [hδ, hσ0]
    · simp [hδ, hk]
  set u : Site l → ℝ := fun k => if k = 0 then 0 else (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp r - 1)
    with hu
  have hU : refU L0 c₀ r = inverse_circ u := by
    rw [refU, hL0, hoff, cleanDrift_offConst, ← cleanDrift_circ_smul, ← cleanDrift_circ_add]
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
  · rw [hU]; exact cleanDrift_circ_transpose u
  · intro f
    rw [hU, Matrix.zero_mulVec, dotProduct_zero]
    refine cleanDrift_quad_nonneg u (fun k => ?_) f
    by_cases hk : k = 0
    · rw [hk, hu0]
    · exact (hup k hk).le
  · have hzero : inverse_circ (0 : Site l → ℝ) = 0 := by
      have h := cleanDrift_circ_smul (l := l) 0 (fun _ => (1 : ℝ))
      simpa using h
    rw [hU, cleanDrift_constProj, ← hδ, cleanDrift_circ_mul u δ hue hδe, ← hzero]
    congr 1
    funext k
    by_cases hk : k = 0 <;> simp [hk, hu0, hδ]
  · rw [hU]
    exact isUnit_det_of_right_inverse (hinv u hue hu0 hup)

/-! ### Parseval and the counting of frequencies -/

private theorem cleanDrift_cd_eq (j : ZMod l) :
    j = ((cyclicDist j 0 : ℕ) : ZMod l) ∨ j = -((cyclicDist j 0 : ℕ) : ZMod l) := by
  unfold cyclicDist
  rcases le_total (j - 0).val (0 - j).val with h | h
  · left
    rw [min_eq_left h, sub_zero, ZMod.natCast_zmod_val]
  · right
    rw [min_eq_right h, zero_sub, ZMod.natCast_zmod_val, neg_neg]

private theorem cleanDrift_cd_zero (j : ZMod l) (h : cyclicDist j 0 = 0) : j = 0 := by
  rcases cleanDrift_cd_eq j with e | e <;> rw [e, h] <;> simp

private theorem cleanDrift_l2 : (0 : ℝ) < (l : ℝ) ^ 2 :=
  pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))) 2

private theorem cleanDrift_parseval (f : Site l → ℝ) :
    ∑ k, ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 = (l : ℝ) ^ 2 * ∑ x, f x ^ 2 := by
  have h := cleanDrift_quad (fun _ => (1 : ℝ)) f
  rw [cleanDrift_circ_one, one_mulVec] at h
  simp only [one_mul] at h
  have hN := (cleanDrift_l2 (l := l)).ne'
  rw [show f ⬝ᵥ f = ∑ x, f x ^ 2 from Finset.sum_congr rfl fun x _ => (sq _).symm] at h
  rw [h]
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

private theorem cleanDrift_sum_val (F : ℕ → ℝ) :
    ∑ j : ZMod l, F j.val = ∑ d ∈ Finset.range l, F d := by
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by have := NeZero.ne l; omega⟩
  exact Fin.sum_univ_eq_sum_range F (n + 1)

private theorem cleanDrift_sum_cd (F : ℕ → ℝ) (hF : ∀ d, 0 ≤ F d) :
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
    _ = _ := by rw [Finset.sum_add_distrib, h2, cleanDrift_sum_val]; ring

private theorem cleanDrift_count_cd (R : ℝ) (hR : 0 ≤ R) :
    ∑ j : ZMod l, (if (cyclicDist j 0 : ℝ) ≤ R then (1 : ℝ) else 0) ≤ 2 * (R + 1) := by
  have h := cleanDrift_sum_cd (l := l) (fun d => if (d : ℝ) ≤ R then (1 : ℝ) else 0)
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
private theorem cleanDrift_harmonic (n : ℕ) :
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

private theorem cleanDrift_freqNorm_pos (k : Site l) (hk : k ≠ 0) : 0 < freqNorm l k := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  have hpi := Real.pi_pos
  have hq : 0 < (cyclicDist k.1 0 : ℝ) ^ 2 + (cyclicDist k.2 0 : ℝ) ^ 2 := by
    by_cases h1 : cyclicDist k.1 0 = 0
    · have h2 : cyclicDist k.2 0 ≠ 0 := fun h2 =>
        hk (Prod.ext (cleanDrift_cd_zero _ h1) (cleanDrift_cd_zero _ h2))
      have : (0 : ℝ) < cyclicDist k.2 0 := by exact_mod_cast Nat.pos_of_ne_zero h2
      positivity
    · have : (0 : ℝ) < cyclicDist k.1 0 := by exact_mod_cast Nat.pos_of_ne_zero h1
      positivity
  have := Real.sqrt_pos.mpr hq
  unfold freqNorm
  positivity

/-! ### The lattice sum over the low frequencies -/

/-- The lattice sum over the low frequencies of §17.3:
`l^{−2}∑_{0<|ξ|≤r}|ξ|^{−2} ≤ C(1 + log(1 + lr))`. -/
theorem edge_lowSum : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (r : ℝ), 0 ≤ r →
    ((l : ℝ) ^ 2)⁻¹ * ∑ k ∈ Finset.univ.filter (fun k : Site l => k ≠ 0 ∧ freqNorm l k ≤ r),
      (freqNorm l k ^ 2)⁻¹ ≤ C * (1 + Real.log (1 + l * r)) := by
  refine ⟨1, one_pos, fun l _ r hr => ?_⟩
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  have hpi := Real.pi_gt_three
  set R : ℝ := l * r with hR
  have hR0 : 0 ≤ R := by positivity
  set g : ℕ → ℝ := fun n => if 1 ≤ n ∧ (n : ℝ) ≤ R then (n : ℝ)⁻¹ else 0 with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => by simp only [hg]; split_ifs <;> positivity
  set H : ℕ → ℕ → ℝ := fun a b =>
    if (1 ≤ a ∧ (a : ℝ) ≤ R) ∧ (b : ℝ) ≤ a then ((a : ℝ) ^ 2)⁻¹ else 0 with hH
  have hH0 : ∀ a b, 0 ≤ H a b := fun a b => by simp only [hH]; split_ifs <;> positivity
  -- one frequency
  have hterm : ∀ k : Site l, (if k ≠ 0 ∧ freqNorm l k ≤ r then (freqNorm l k ^ 2)⁻¹ else 0) ≤
      (l : ℝ) ^ 2 / (4 * π ^ 2) * (H (cyclicDist k.1 0) (cyclicDist k.2 0) +
        H (cyclicDist k.2 0) (cyclicDist k.1 0)) := by
    intro k
    split_ifs with hk
    swap
    · exact mul_nonneg (by positivity) (add_nonneg (hH0 _ _) (hH0 _ _))
    obtain ⟨hk0, hkr⟩ := hk
    set a := cyclicDist k.1 0 with ha
    set b := cyclicDist k.2 0 with hb
    have hab : ¬(a = 0 ∧ b = 0) := fun h =>
      hk0 (Prod.ext (cleanDrift_cd_zero _ h.1) (cleanDrift_cd_zero _ h.2))
    have hfn : freqNorm l k = 2 * π / l * Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) := by
      simp only [freqNorm, ha, hb]
    have hfn2 : freqNorm l k ^ 2 = 4 * π ^ 2 / (l : ℝ) ^ 2 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) := by
      rw [hfn, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have hsR : Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) ≤ R := by
      have h1 : 1 / (l : ℝ) * Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) ≤ freqNorm l k := by
        rw [hfn]
        gcongr
        linarith
      have h2 := h1.trans hkr
      rw [one_div, inv_mul_le_iff₀ hl] at h2
      exact h2
    have hmain : ∀ a b : ℕ, b ≤ a → ¬(a = 0 ∧ b = 0) →
        Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) ≤ R →
        ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)⁻¹ ≤ H a b := by
      intro a b hba h0 hs
      have ha1 : 1 ≤ a := by omega
      have ha1' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
      have haR : (a : ℝ) ≤ R :=
        (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (b : ℝ)])).trans hs
      have hba' : (b : ℝ) ≤ a := by exact_mod_cast hba
      simp only [hH, ha1, haR, hba', and_self, ite_true]
      exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg (b : ℝ)])
    have hi : (freqNorm l k ^ 2)⁻¹ = (l : ℝ) ^ 2 / (4 * π ^ 2) *
        ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)⁻¹ := by
      rw [hfn2, mul_inv, inv_div]
    rw [hi]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_total b a with h | h
    · exact (hmain a b h hab hsR).trans (le_add_of_nonneg_right (hH0 _ _))
    · have h1 := hmain b a h (fun h' => hab ⟨h'.2, h'.1⟩) (by rwa [add_comm])
      rw [add_comm] at h1
      exact h1.trans (le_add_of_nonneg_left (hH0 _ _))
  -- one row
  have hrow : ∀ a : ℕ, ∑ j : ZMod l, H a (cyclicDist j 0) ≤ 4 * g a := by
    intro a
    by_cases h : 1 ≤ a ∧ (a : ℝ) ≤ R
    · have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast h.1
      have e : ∀ j : ZMod l, H a (cyclicDist j 0) =
          ((a : ℝ) ^ 2)⁻¹ * (if (cyclicDist j 0 : ℝ) ≤ a then (1 : ℝ) else 0) := fun j => by
        simp only [hH, h, true_and, and_self]
        split_ifs <;> simp
      have hc := cleanDrift_count_cd (l := l) (a : ℝ) (by linarith)
      simp only [e, ← Finset.mul_sum, hg, h, and_self, ite_true]
      calc ((a : ℝ) ^ 2)⁻¹ * _ ≤ ((a : ℝ) ^ 2)⁻¹ * (4 * a) :=
            mul_le_mul_of_nonneg_left (hc.trans (by linarith)) (by positivity)
        _ = 4 * (a : ℝ)⁻¹ := by field_simp
    · have e : ∀ j : ZMod l, H a (cyclicDist j 0) = 0 := fun j => by
        simp only [hH, h, false_and, ite_false]
      simp only [e, Finset.sum_const_zero]
      exact mul_nonneg (by norm_num) (hg0 a)
  -- the harmonic sum
  have hgs : ∑ n ∈ Finset.range l, g n ≤ 1 + Real.log (1 + R) := by
    have h1 : ∑ n ∈ Finset.range l, g n ≤ ∑ n ∈ Finset.Ico 1 (⌊R⌋₊ + 1), (n : ℝ)⁻¹ := by
      simp only [hg]
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun n _ _ => by positivity
      obtain ⟨-, h2, h3⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Ico.mpr ⟨h2, Nat.lt_succ_of_le (Nat.le_floor h3)⟩
    have h2 : ∑ n ∈ Finset.Ico 1 (⌊R⌋₊ + 1), (n : ℝ)⁻¹ =
        ∑ i ∈ Finset.range ⌊R⌋₊, 1 / ((i : ℝ) + 1) := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.cast_add, Nat.cast_one, one_div, add_comm]
    have h3 : Real.log (⌊R⌋₊ : ℝ) ≤ Real.log (1 + R) := by
      rcases Nat.eq_zero_or_pos ⌊R⌋₊ with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by linarith)
      · exact Real.log_le_log (by exact_mod_cast h0) (by linarith [Nat.floor_le hR0])
    linarith [cleanDrift_harmonic ⌊R⌋₊]
  have hS1 : ∑ k : Site l, H (cyclicDist k.1 0) (cyclicDist k.2 0) ≤
      8 * (1 + Real.log (1 + R)) := by
    calc ∑ k : Site l, H (cyclicDist k.1 0) (cyclicDist k.2 0) =
          ∑ i : ZMod l, ∑ j : ZMod l, H (cyclicDist i 0) (cyclicDist j 0) := by
          rw [← Finset.univ_product_univ, Finset.sum_product]
      _ ≤ ∑ i : ZMod l, 4 * g (cyclicDist i 0) := Finset.sum_le_sum fun i _ => hrow _
      _ = 4 * ∑ i : ZMod l, g (cyclicDist i 0) := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * (2 * ∑ n ∈ Finset.range l, g n) :=
          mul_le_mul_of_nonneg_left (cleanDrift_sum_cd g hg0) (by norm_num)
      _ ≤ 8 * (1 + Real.log (1 + R)) := by linarith
  have hS2 : ∑ k : Site l, H (cyclicDist k.2 0) (cyclicDist k.1 0) =
      ∑ k : Site l, H (cyclicDist k.1 0) (cyclicDist k.2 0) :=
    Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun k => by
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  have hlog : 0 ≤ 1 + Real.log (1 + R) := by
    have := Real.log_nonneg (show 1 ≤ 1 + R by linarith)
    linarith
  rw [Finset.sum_filter]
  calc ((l : ℝ) ^ 2)⁻¹ * ∑ k : Site l,
        (if k ≠ 0 ∧ freqNorm l k ≤ r then (freqNorm l k ^ 2)⁻¹ else 0)
      ≤ ((l : ℝ) ^ 2)⁻¹ * ∑ k : Site l, (l : ℝ) ^ 2 / (4 * π ^ 2) *
          (H (cyclicDist k.1 0) (cyclicDist k.2 0) + H (cyclicDist k.2 0) (cyclicDist k.1 0)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hterm k) (by positivity)
    _ = 1 / (4 * π ^ 2) * ((∑ k : Site l, H (cyclicDist k.1 0) (cyclicDist k.2 0)) +
          ∑ k : Site l, H (cyclicDist k.2 0) (cyclicDist k.1 0)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        field_simp
    _ ≤ 1 / (4 * π ^ 2) * (16 * (1 + Real.log (1 + R))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hS2]
        linarith
    _ = 4 / π ^ 2 * (1 + Real.log (1 + R)) := by ring
    _ ≤ 1 * (1 + Real.log (1 + R)) := by
        refine mul_le_mul_of_nonneg_right ?_ hlog
        rw [div_le_one (by positivity)]
        nlinarith

/-! ### The data of §17.2 at a positive root -/

/-- At a positive root the data of §17.2, for every mass scale, are those of a positive root of the
matrix `YH` at the energy `YE`. -/
private theorem cleanDrift_root {E γ Y : ℝ} (hY : 0 < Y) {q : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (hr : IsPositiveRoot (respHam q.1) E (remVar γ q.2) ν) {d : RespData l}
    (hβ : d.β = Y ^ 2 * remVar γ q.2)
    (hG : d.G = ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam q.1) E (remVar γ q.2) ν)⁻¹)
    (hν : d.ν = fun x => ν x / (Y : ℂ)) :
    ((Y : ℂ) • respHam q.1).IsHermitian ∧ (∀ x z, (((Y : ℂ) • respHam q.1) x z).im = 0) ∧
      IsPositiveRoot ((Y : ℂ) • respHam q.1) (Y * E) d.β d.ν ∧
      d.G = (fieldPencil ((Y : ℂ) • respHam q.1) (Y * E) d.β d.ν)⁻¹ := by
  obtain ⟨hdet, hdiag, him⟩ := hr
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hP : fieldPencil ((Y : ℂ) • respHam q.1) (Y * E) d.β d.ν =
      (Y : ℂ) • fieldPencil (respHam q.1) E (remVar γ q.2) ν := by
    rw [hβ, hν]
    ext x z
    by_cases h : x = z
    · subst h
      simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq,
        diagonal_apply_eq, smul_eq_mul]
      push_cast
      field_simp
    · simp [fieldPencil, h]
  have hinv : (fieldPencil ((Y : ℂ) • respHam q.1) (Y * E) d.β d.ν)⁻¹ = d.G := by
    rw [hP, hG]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_nonsing_inv _ hdet]
    push_cast
    rw [mul_inv_cancel₀ hY', one_smul]
  refine ⟨(gen_herm _).smul (Complex.conj_ofReal Y), fun x z => ?_, ⟨?_, fun x => ?_, fun x => ?_⟩,
    hinv.symm⟩
  · simp [Complex.mul_im, gen_real q.1 x z]
  · rw [hP, det_smul]
    exact (IsUnit.pow _ (Ne.isUnit hY')).mul hdet
  · rw [hinv, hG, hν, Matrix.smul_apply, ← hdiag x, smul_eq_mul]
    push_cast
    field_simp
  · rw [hν]
    simp only [Complex.div_ofReal_im]
    exact div_pos (him x) hY

/-- The Ward identities make `𝓛` symmetric with `𝓛Π = 0`. -/
private theorem cleanDrift_lap {d : RespData l} (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    (hsym : ∀ a b, d.C b a = d.C a b) (hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a) :
    d.Lapᵀ = d.Lap ∧ d.Lap * constProj = 0 := by
  refine ⟨?_, ?_⟩
  · have hT : ∀ a b, d.T0 b a = d.T0 a b := fun a b => by simp only [RespData.T0, hsym a b]
    ext a b
    simp only [RespData.Lap, transpose_apply, Matrix.sub_apply, of_apply, diagonal_apply]
    rw [hT a b]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  · have hrow' : ∀ a, ∑ c, d.T0 a c = d.mass a := fun a => by
      have := hmass a
      simp only [RespData.T0, ← Finset.sum_div, hrow a]
      field_simp
    ext a b
    simp only [Matrix.mul_apply, constProj, of_apply, Matrix.zero_apply, RespData.Lap,
      Matrix.sub_apply, ← Finset.sum_mul, Finset.sum_sub_distrib, diagonal_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hrow', sub_self, zero_mul]

/-- `𝓛₀` is the circulant matrix of the symbol `h₀(1 − P̂₀)`. -/
private theorem cleanDrift_free {E u γ : ℝ} (hu : 0 < u) (hγ : 0 < γ) {m : ℂ}
    (hm : FreeRoot l E γ m) :
    let d0 := clData (l := l) E u γ m.im (0, 0) (fun _ => m)
    d0.β / d0.m = symScale u γ m ∧
      d0.Lap = inverse_circ
        (fun k => symScale u γ m * (1 - (freePhat l γ (freeZ γ E m) k).re)) := by
  intro d0
  have hY : 0 < m.im := edgeDefs_root_im hγ hm
  set Y := m.im with hYdef
  set z : ℂ := freeZ γ E m with hz
  have hfp := (typicalImproveSteps_freePencil E γ hγ m hm).1
  have hr0 : remVar γ 0 = γ := by simp [remVar]
  have hβ : d0.β = Y ^ 2 * γ := by simp only [d0, clData, hr0, ← hYdef]
  have hdm : d0.m = u / Y := by simp only [d0, clData, ← hYdef]
  have hcm : d0.β / d0.m = symScale u γ m := by
    rw [hβ, hdm, symScale, ← hYdef]; field_simp
  have hy : ∀ x, d0.y x = 1 := fun x => by
    simp only [d0, clData, RespData.y]
    rw [Complex.div_ofReal_im, ← hYdef, div_self hY.ne']
  have hG : ∀ a b, d0.G a b = ((Y⁻¹ : ℝ) : ℂ) * freeKernel l z a b := fun a b => by
    have e : d0.G = ((Y⁻¹ : ℝ) : ℂ) •
        (fieldPencil (respHam (0 : Site l → ℝ)) E (remVar γ 0) (fun _ => m))⁻¹ := by
      simp only [d0, clData, ← hYdef]
    rw [e, hfp, Matrix.smul_apply, smul_eq_mul, hz, freeZ]
  have hu' := hu.ne'
  refine ⟨hcm, ?_⟩
  have hsplit : (fun k => symScale u γ m * (1 - (freePhat l γ z k).re)) =
      symScale u γ m • ((fun _ => (1 : ℝ)) - fun k => (freePhat l γ z k).re) := by
    funext k; simp
  rw [hsplit, cleanDrift_circ_smul, cleanDrift_circ_sub, cleanDrift_circ_one]
  have hs : symScale u γ m = Y ^ 3 * γ / u := by rw [symScale]
  have hT : ∀ a b, d0.T0 a b = symScale u γ m * (γ * ‖freeKernel l z a b‖ ^ 2) := fun a b => by
    simp only [RespData.T0, RespData.C, of_apply, hy, Real.sqrt_one, Complex.ofReal_one,
      mul_one, hG, hβ, hdm, hs]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    field_simp
  have hmass : ∀ x, d0.mass x = symScale u γ m := fun x => by
    simp only [RespData.mass, RespData.h, hy, one_pow, mul_one]
    exact hcm
  ext a b
  rw [Matrix.smul_apply, Matrix.sub_apply, cleanDrift_circ_Phat, RespData.Lap, Matrix.sub_apply,
    of_apply, smul_eq_mul, hT]
  by_cases h : a = b
  · subst h; simp [hmass]; ring
  · simp [h]

/-! ### The reference `U_s` at low frequencies -/

/-- The symbol `h₀a₀` of `𝓛₀`: it is even, vanishes at zero only, and by (17.4) [eq:W4] its inverse
is at most `Y/(ch₀)`, plus `(c|ξ|²)⁻¹` for `|ξ| ≤ √(h₀/Y)`. -/
private theorem cleanDrift_sym {c C Ab B₀ u γ 𝔟 : ℝ} {L : ℕ} [NeZero L] {E : ℝ} {m : ℂ}
    (hc : 0 < c) (hu : 0 < u) (h : EdgeClean Ab B₀ c C u γ 𝔟 L E m) :
    let d0 := clData (l := L) E u γ m.im (0, 0) (fun _ => m)
    let h₀ := symScale u γ m
    0 < h₀ ∧ d0.β / d0.m = h₀ ∧ ∃ A : Site L → ℝ, d0.Lap = inverse_circ (fun k => h₀ * A k) ∧
      (∀ k, A (-k) = A k) ∧ A 0 = 0 ∧ ∀ k, k ≠ 0 → 0 < A k ∧ (h₀ * A k)⁻¹ ≤ m.im / (c * h₀) +
        (if k ≠ 0 ∧ freqNorm L k ≤ Real.sqrt (h₀ / m.im) then (c * freqNorm L k ^ 2)⁻¹ else 0) := by
  intro d0 h₀
  have hγ : 0 < γ := h.base.1
  have hFR : FreeRoot L E γ m := h.base.2.2.2.2.2.2.2.2
  have hY : 0 < m.im := edgeDefs_root_im hγ hFR
  have hh₀ : 0 < h₀ := by simp only [h₀, symScale]; positivity
  obtain ⟨hc₀, hLap⟩ := cleanDrift_free (E := E) hu hγ hFR
  have hz : freeZ γ E m = (E : ℂ) + γ * m := by rw [freeZ]
  refine ⟨hh₀, hc₀, _, hLap, fun k => by simp only [cleanDrift_Phat_even], ?_, fun k hk => ?_⟩
  · rw [hz, cleanDrift_Phat_zero E γ hγ m hFR, sub_self]
  have hsym : c * min (1 / m.im) (freqNorm L k ^ 2 / h₀) ≤
      1 - (freePhat L γ (freeZ γ E m) k).re := (h.free.symbol.1 k).2.2.1
  set a := 1 - (freePhat L γ (freeZ γ E m) k).re with ha
  have hf : 0 < freqNorm L k := cleanDrift_freqNorm_pos k hk
  by_cases hlow : freqNorm L k ≤ Real.sqrt (h₀ / m.im)
  · have h2 : freqNorm L k ^ 2 ≤ h₀ / m.im := by
      have := pow_le_pow_left₀ hf.le hlow 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have h3 : freqNorm L k ^ 2 / h₀ ≤ 1 / m.im := by
      rw [div_le_iff₀ hh₀]
      exact h2.trans_eq (by ring)
    rw [min_eq_right h3] at hsym
    have h4 : c * freqNorm L k ^ 2 ≤ h₀ * a := by
      have := mul_le_mul_of_nonneg_left hsym hh₀.le
      have e : h₀ * (c * (freqNorm L k ^ 2 / h₀)) = c * freqNorm L k ^ 2 := by field_simp
      rwa [e] at this
    have h5 : 0 < c * freqNorm L k ^ 2 := by positivity
    refine ⟨pos_of_mul_pos_right (h5.trans_le h4) hh₀.le, ?_⟩
    rw [ite_eq_left ⟨hk, hlow⟩]
    exact (inv_anti₀ h5 h4).trans (le_add_of_nonneg_left (by positivity))
  · have h3 : 1 / m.im ≤ freqNorm L k ^ 2 / h₀ := by
      have h1 : h₀ / m.im ≤ freqNorm L k ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (not_le.mp hlow).le 2
        rwa [Real.sq_sqrt (by positivity)] at this
      rw [le_div_iff₀ hh₀]
      exact le_trans (le_of_eq (by ring)) h1
    rw [min_eq_left h3] at hsym
    have h4 : c * h₀ / m.im ≤ h₀ * a :=
      le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hsym hh₀.le)
    have h5 : 0 < c * h₀ / m.im := by positivity
    refine ⟨pos_of_mul_pos_right (h5.trans_le h4) hh₀.le, ?_⟩
    rw [ite_eq_right (fun h' => hlow h'.2), add_zero]
    exact (inv_anti₀ h5 h4).trans_eq (inv_div _ _)

/-- The symbol of `U_s` off zero is at most `(1 + C/c)e^s/h₀` plus the low part. -/
private theorem cleanDrift_usym {c C h₀ s x Y ρ : ℝ} (hc : 0 < c) (hh₀ : 0 < h₀) (hs : 0 ≤ s)
    (hYC : Y ≤ C) (hC : 0 < C) (hx : x ≤ Y / (c * h₀) + ρ) :
    x + h₀⁻¹ * (Real.exp s - 1) ≤ (1 + C / c) * Real.exp s / h₀ + ρ := by
  have he : 1 ≤ Real.exp s := Real.one_le_exp hs
  have h1 : Y / (c * h₀) ≤ C / c * Real.exp s / h₀ := by
    calc Y / (c * h₀) ≤ C / (c * h₀) := by gcongr
      _ = C / c * 1 / h₀ := by field_simp
      _ ≤ C / c * Real.exp s / h₀ := by gcongr
  have h2 : h₀⁻¹ * (Real.exp s - 1) ≤ Real.exp s / h₀ := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hh₀.le)
  have h3 : (1 + C / c) * Real.exp s / h₀ = Real.exp s / h₀ + C / c * Real.exp s / h₀ := by ring
  linarith

/-- The split of the reference `U_s` of §17.3 at the frequency `√(h₀/Y)`: outside it `U_s` is at
most `C/h_s`, `h_s = h₀e^{−s}`, and inside it at most `C(1/h_s + |ξ|^{−2})`. -/
theorem edgeRef_low (c C : ℝ) (hc : 0 < c) (hC : 0 < C) : ∃ C' : ℝ, 0 < C' ∧
    ∀ (Ab B₀ u γ 𝔟 : ℝ) (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ), 1 ≤ u →
    EdgeClean Ab B₀ c C u γ 𝔟 L E m → ∀ s : ℝ, 0 ≤ s → ∀ f : Site L → ℝ,
    let d0 := clData E u γ m.im (0, 0) (fun _ => m)
    let h₀ := symScale u γ m
    f ⬝ᵥ (refU d0.Lap (d0.β / d0.m) s *ᵥ f) ≤
      C' * ((h₀ * Real.exp (-s))⁻¹ * (∑ x, f x ^ 2) + ((L : ℝ) ^ 2)⁻¹ *
        ∑ k ∈ Finset.univ.filter
          (fun k : Site L => k ≠ 0 ∧ freqNorm L k ≤ Real.sqrt (h₀ / m.im)),
          (freqNorm L k ^ 2)⁻¹ * ‖∑ x, (f x : ℂ) * phase L k x‖ ^ 2) := by
  refine ⟨1 + (1 + C) / c, by positivity, ?_⟩
  intro Ab B₀ u γ 𝔟 L _ E m hu h s hs f d0 h₀
  obtain ⟨hh₀, hc₀, A, hLap, hAe, hA0, hA⟩ := cleanDrift_sym hc (by linarith) h
  have hYC : m.im ≤ C := h.free.im_le
  obtain ⟨hU, -⟩ := cleanDrift_refU A hAe hA0 (fun k hk => (hA k hk).1) h₀ hh₀ d0.Lap hLap s hs
  rw [show d0.β / d0.m = h₀ from hc₀, hU, cleanDrift_quad]
  set F : Site L → ℝ := fun k => ‖∑ x, (f x : ℂ) * phase L k x‖ ^ 2 with hF
  have hF0 : ∀ k, 0 ≤ F k := fun k => sq_nonneg _
  set P : ℝ := ((L : ℝ) ^ 2)⁻¹ with hP
  have hP0 : 0 < P := inv_pos.mpr cleanDrift_l2
  have hpars : P * ∑ k, F k = ∑ x, f x ^ 2 := by
    rw [hF, cleanDrift_parseval, hP, ← mul_assoc, inv_mul_cancel₀ (cleanDrift_l2 (l := L)).ne',
      one_mul]
  have hCc : 0 < C / c := by positivity
  have hB : (1 + C / c) * Real.exp s / h₀ = (1 + C / c) * (h₀ * Real.exp (-s))⁻¹ := by
    rw [Real.exp_neg]; field_simp
  have hK1 : 1 + C / c ≤ 1 + (1 + C) / c := by
    have : (1 + C) / c = 1 / c + C / c := add_div _ _ _
    have : 0 < 1 / c := by positivity
    linarith
  have hK2 : 1 / c ≤ 1 + (1 + C) / c := by
    have : (1 + C) / c = 1 / c + C / c := add_div _ _ _
    linarith
  have hhs : 0 < (h₀ * Real.exp (-s))⁻¹ := by positivity
  rw [Finset.sum_filter]
  have hterm : ∀ k, (if k = 0 then 0 else (h₀ * A k)⁻¹ + h₀⁻¹ * (Real.exp s - 1)) * F k ≤
      (1 + (1 + C) / c) * ((h₀ * Real.exp (-s))⁻¹ * F k +
        if k ≠ 0 ∧ freqNorm L k ≤ Real.sqrt (h₀ / m.im) then
          (freqNorm L k ^ 2)⁻¹ * F k else 0) := by
    intro k
    by_cases hk : k = 0
    · rw [ite_eq_left hk, zero_mul]
      refine mul_nonneg (by positivity) (add_nonneg (mul_nonneg hhs.le (hF0 k)) ?_)
      split_ifs
      · exact mul_nonneg (by positivity) (hF0 k)
      · exact le_rfl
    rw [ite_eq_right hk]
    have h1 := cleanDrift_usym hc hh₀ hs hYC hC (hA k hk).2
    rw [hB] at h1
    refine (mul_le_mul_of_nonneg_right h1 (hF0 k)).trans ?_
    have h2 : (1 + C / c) * (h₀ * Real.exp (-s))⁻¹ * F k ≤
        (1 + (1 + C) / c) * ((h₀ * Real.exp (-s))⁻¹ * F k) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hK1 (mul_nonneg hhs.le (hF0 k))
    rw [add_mul, mul_add]
    refine add_le_add h2 ?_
    split_ifs
    · rw [mul_inv, ← one_div c, mul_assoc]
      exact mul_le_mul_of_nonneg_right hK2 (mul_nonneg (by positivity) (hF0 k))
    · simp
  calc P * ∑ k, (if k = 0 then 0 else (h₀ * A k)⁻¹ + h₀⁻¹ * (Real.exp s - 1)) * F k
      ≤ P * ∑ k, (1 + (1 + C) / c) * ((h₀ * Real.exp (-s))⁻¹ * F k +
        if k ≠ 0 ∧ freqNorm L k ≤ Real.sqrt (h₀ / m.im) then
          (freqNorm L k ^ 2)⁻¹ * F k else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hterm k) hP0.le
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← hpars]
        ring

/-- The reference `Q̄_s` of §17.3 decays: `‖Q̄_s‖ ≤ e^{−s}/min(1, c)`. -/
theorem edgeRefQ_le {c C Ab B₀ u γ 𝔟 : ℝ} {L : ℕ} [NeZero L] {E : ℝ} {m : ℂ} (hc : 0 < c)
    (h : EdgeClean Ab B₀ c C u γ 𝔟 L E m) (s : ℝ) (hs : 0 ≤ s) :
    let d0 := clData (l := L) E u γ m.im (0, 0) (fun _ => m)
    OpNormLe (refQ (analyticQ d0.G d0.β) s) (Real.exp (-s) / min 1 c) := by
  intro d0
  have hγ : 0 < γ := h.base.1
  have hFR : FreeRoot L E γ m := h.base.2.2.2.2.2.2.2.2
  have hlib := tsSmoothHeat_refQ E γ c hγ hc m hFR (edgeDefs_root_im hγ hFR)
    (fun ξ => (h.free.symbol.1 ξ).1) s hs
  have hG : d0.G = (Anderson2D.Evol.clData E γ m.im ((0 : Site L → ℝ), 0) (fun _ => m)).G := by
    simp only [d0, clData, Anderson2D.Evol.clData]
  have hβ : d0.β = (Anderson2D.Evol.clData E γ m.im ((0 : Site L → ℝ), 0) (fun _ => m)).β := by
    simp only [d0, clData, Anderson2D.Evol.clData]
  rw [hG, hβ]
  exact hlib

/-! ### The noise bracket of `𝓛` against `U_s` -/

private theorem cleanDrift_var_real (d : RespData l) (f : Site l → ℝ) (x : Site l) :
    d.varAt (fun i => (f i : ℂ)) x = ∑ a, d.P x a * (f a - f x) ^ 2 := by
  simp only [RespData.varAt]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem cleanDrift_varsum (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a)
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
    rw [cleanDrift_var_real, Finset.mul_sum]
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

private theorem cleanDrift_re_sq (z : ℂ) : z.re ^ 2 ≤ ‖z‖ ^ 2 :=
  sq_abs z.re ▸ pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm z) 2

private theorem cleanDrift_var_le (d : RespData l) (hP : ∀ x a, 0 ≤ d.P x a)
    (hP1 : ∀ x, ∑ a, d.P x a = 1) (u : Site l → ℝ) (hu : ∀ x, |u x| ≤ 1) (x : Site l) :
    d.varAt (fun i => (u i : ℂ)) x ≤ 4 := by
  rw [cleanDrift_var_real]
  calc ∑ a, d.P x a * (u a - u x) ^ 2 ≤ ∑ a, d.P x a * 4 := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hP x a)
        have h1 := abs_le.mp (hu a)
        have h2 := abs_le.mp (hu x)
        nlinarith
    _ = 4 := by rw [← Finset.sum_mul, hP1, one_mul]

private theorem cleanDrift_noise (d : RespData l) (N : Site l → Matrix (Site l) (Site l) ℂ)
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
    rw [cleanDrift_var_real]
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
    rw [cleanDrift_quad]
    have hp := cleanDrift_parseval (g j)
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
          Finset.sum_le_sum fun j _ => by rw [hgre]; exact cleanDrift_re_sq _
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
          Finset.sum_le_sum fun j _ => by rw [e]; exact cleanDrift_re_sq _
      _ ≤ K2 * ∑ x, d.mass x * d.varAt (fun i => (u i : ℂ)) x *
          d.varAt (fun i => (f i : ℂ)) x := h2 u f
      _ ≤ K2 * ∑ x, d.mass x * 4 * d.varAt (fun i => (f i : ℂ)) x := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) hK2
          have := cleanDrift_var_le d hP hP1 u hu x
          have := hc x
          have := hV f x
          gcongr
      _ = 4 * K2 * S := by
          rw [hSdef, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
  have hfreq : ∀ k, ∑ j, ‖gh j k‖ ^ 2 ≤ 8 * K2 * S := fun k => by
    have hR := hpair (fun x => (phase l k x).re) fun x =>
      (Complex.abs_re_le_norm _).trans (cleanDrift_phase_norm k x).le
    have hI := hpair (fun x => (phase l k x).im) fun x =>
      (Complex.abs_im_le_norm _).trans (cleanDrift_phase_norm k x).le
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
    exact Finset.sum_congr rfl fun j _ => by rw [← cleanDrift_dot_conj, hNs j]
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

private theorem cleanDrift_NUN {B₁ Cr b w s c₀ K3 : ℝ} (d : RespData l) (hB₁ : 0 ≤ B₁)
    (hCr : 0 < Cr) (hb : 0 ≤ b) (hw : 0 ≤ w) (hK3 : 0 ≤ K3) (hc₀ : 0 < c₀)
    (hm' : 0 < d.m) (hrowC : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x)
    (hCs : ∀ a b, ‖d.C b a‖ = ‖d.C a b‖) (hy : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2)
    (hh : d.h = c₀ * Real.exp (-s)) (N : Site l → Matrix (Site l) (Site l) ℂ)
    (hNs : ∀ j, ((N j).map Complex.re)ᵀ = (N j).map Complex.re)
    (h1 : ∀ (f : Site l → ℝ) (x : Site l),
      ∑ j, ‖(N j *ᵥ fun i => (f i : ℂ)) x / (d.mass x : ℂ)‖ ^ 2 ≤
        Cr * b * d.varAt (fun i => (f i : ℂ)) x)
    (h2 : ∀ f h : Site l → ℝ, ∑ j, ‖(fun i => (f i : ℂ)) ⬝ᵥ (N j *ᵥ fun i => (h i : ℂ))‖ ^ 2 ≤
        Cr / d.m * ∑ x, d.mass x * d.varAt (fun i => (f i : ℂ)) x * d.varAt (fun i => (h i : ℂ)) x)
    (σ ρ : Site l → ℝ) (hρ0 : ∀ k, 0 ≤ ρ k) (hσ : ∀ k, σ k ≤ B₁ * Real.exp s / c₀ + ρ k)
    (hlow : ((l : ℝ) ^ 2)⁻¹ * ∑ k, ρ k ≤ d.m * (K3 * w))
    (g : Site l → ℝ) :
    g ⬝ᵥ ((∑ j, (N j).map Complex.re * inverse_circ σ * (N j).map Complex.re) *ᵥ g) ≤
      (8 * B₁ * Cr + 16 * Cr * K3) * (b + w) * (g ⬝ᵥ (d.Lap *ᵥ g)) := by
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
  have hvar := cleanDrift_varsum d hm' hc hCs hrowC
  have hV : ∀ (u : Site l → ℝ) x, 0 ≤ d.varAt (fun i => (u i : ℂ)) x := fun u x => by
    rw [cleanDrift_var_real]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hP x z) (sq_nonneg _)
  have hLpos : 0 ≤ g ⬝ᵥ (d.Lap *ᵥ g) := by
    have := hvar g
    have : 0 ≤ ∑ x, d.mass x * d.varAt (fun i => (g i : ℂ)) x :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hc x).le (hV g x)
    linarith
  set B : ℝ := B₁ * Real.exp s / c₀ with hB
  have hB0 : 0 ≤ B := by positivity
  have hN := cleanDrift_noise d N hNs _ ρ B (4 * (c₀ * Real.exp (-s))) (Cr * b) (Cr / d.m) hB0 hM hc
    (div_nonneg hCr.le hm'.le) hρ0 hσ hP hP1 h1 h2 g
  rw [hvar g] at hN
  refine le_trans hN ?_
  have hBM : B * (4 * (c₀ * Real.exp (-s))) = 4 * B₁ := by
    rw [hB, Real.exp_neg]
    field_simp
  have hK2 : 8 * (Cr / d.m) * (((l : ℝ) ^ 2)⁻¹ * ∑ k, ρ k) ≤ 8 * Cr * K3 * w := by
    calc 8 * (Cr / d.m) * (((l : ℝ) ^ 2)⁻¹ * ∑ k, ρ k) ≤ 8 * (Cr / d.m) * (d.m * (K3 * w)) :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
      _ = 8 * Cr * K3 * w := by field_simp
  have hcoef : B * (4 * (c₀ * Real.exp (-s))) * (Cr * b) +
      8 * (Cr / d.m) * (((l : ℝ) ^ 2)⁻¹ * ∑ k, ρ k) ≤
      4 * B₁ * Cr * b + 8 * Cr * K3 * w := by
    rw [hBM, show 4 * B₁ * (Cr * b) = 4 * B₁ * Cr * b by ring]
    linarith
  have hC : 2 * (4 * B₁ * Cr * b + 8 * Cr * K3 * w) ≤
      (8 * B₁ * Cr + 16 * Cr * K3) * (b + w) := by
    have h3 : 0 ≤ 16 * Cr * K3 * b := by positivity
    have h4 : 0 ≤ 8 * B₁ * Cr * w := by positivity
    have e : (8 * B₁ * Cr + 16 * Cr * K3) * (b + w) -
        2 * (4 * B₁ * Cr * b + 8 * Cr * K3 * w) =
        16 * Cr * K3 * b + 8 * B₁ * Cr * w := by ring
    linarith
  calc (B * (4 * (c₀ * Real.exp (-s))) * (Cr * b) +
        8 * (Cr / d.m) * (((l : ℝ) ^ 2)⁻¹ * ∑ k, ρ k)) * (2 * (g ⬝ᵥ (d.Lap *ᵥ g))) ≤
        (4 * B₁ * Cr * b + 8 * Cr * K3 * w) * (2 * (g ⬝ᵥ (d.Lap *ᵥ g))) :=
        mul_le_mul_of_nonneg_right hcoef (by linarith)
    _ = 2 * (4 * B₁ * Cr * b + 8 * Cr * K3 * w) * (g ⬝ᵥ (d.Lap *ᵥ g)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hC hLpos

/-! ### Real parts, and the forms of the inverse rule -/

open Filter Topology in
private theorem cleanDrift_sZ {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

private theorem cleanDrift_sS {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : DifferentiableAt ℝ (fun s => F (p.1, s)) p.2 :=
  (hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)

private theorem cleanDrift_nz_clm (γ : ℝ) (L : ℂ →L[ℝ] ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) (j : Site l) :
    noiseCoef γ (fun p' => L (F p')) p j = L (noiseCoef γ F p j) := by
  simp only [noiseCoef]
  have hd := (cleanDrift_sZ hF).differentiableAt (by norm_num)
  have h := (L.hasFDerivAt.comp p.1 hd.hasFDerivAt).fderiv
  simp only [Function.comp_def] at h
  rw [h, ContinuousLinearMap.comp_apply, ← Complex.real_smul, ← Complex.real_smul, L.map_smul]

private theorem cleanDrift_gen_clm (γ : ℝ) (L : ℂ →L[ℝ] ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    gen γ (fun p' => L (F p')) p = L (gen γ F p) := by
  simp only [gen]
  have h1 := (L.hasFDerivAt.comp_hasDerivAt p.2 (cleanDrift_sS hF).hasDerivAt).deriv
  simp only [Function.comp_def] at h1
  have h2 := L.iteratedFDeriv_comp_left (cleanDrift_sZ hF) (i := 2) le_rfl
  simp only [Function.comp_def] at h2
  rw [h1, h2]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
  rw [map_add, ← Complex.real_smul, ← Complex.real_smul, L.map_smul, map_sum]

omit [NeZero l] in
open Filter Topology in
private theorem cleanDrift_nz_congr (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (h : F =ᶠ[𝓝 p] G) (j : Site l) : noiseCoef γ F p j = noiseCoef γ G p j := by
  have ht : Tendsto (fun Z : Site l → ℝ => (Z, p.2)) (𝓝 p.1) (𝓝 p) := by
    have : Continuous (fun Z : Site l → ℝ => (Z, p.2)) := by fun_prop
    simpa using this.tendsto p.1
  have hZ : (fun Z => F (Z, p.2)) =ᶠ[𝓝 p.1] fun Z => G (Z, p.2) := h.comp_tendsto ht
  simp only [noiseCoef, hZ.fderiv_eq]

private theorem cleanDrift_nz_rsmul (γ r : ℝ) {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (j : Site l) :
    noiseCoef γ (fun p' => (r : ℂ) * F p') p j = (r : ℂ) * noiseCoef γ F p j := by
  have h := cleanDrift_nz_clm γ (r • ContinuousLinearMap.id ℝ ℂ) hF j
  simpa [Complex.real_smul] using h

private theorem cleanDrift_gen_rsmul (γ r : ℝ) {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) :
    gen γ (fun p' => (r : ℂ) * F p') p = (r : ℂ) * gen γ F p := by
  have h := cleanDrift_gen_clm γ (r • ContinuousLinearMap.id ℝ ℂ) hF
  simpa [Complex.real_smul] using h

open Filter Topology in
private theorem cleanDrift_Nreal {γ : ℝ} {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℝ}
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
    have h := cleanDrift_nz_clm γ (Complex.ofRealCLM.comp Complex.imCLM) (hC a b) y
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
    exact congrArg Complex.re (cleanDrift_nz_congr γ hev y)

private theorem cleanDrift_reform (M : Matrix (Site l) (Site l) ℂ) (f : Site l → ℝ) :
    f ⬝ᵥ (M.map Complex.re *ᵥ f) = ((fun i => (f i : ℂ)) ⬝ᵥ (M *ᵥ fun i => (f i : ℂ))).re := by
  simp only [dotProduct, mulVec, Matrix.map_apply, Complex.re_sum, Complex.re_ofReal_mul,
    Complex.re_mul_ofReal]

private theorem cleanDrift_re_sand (A B : Matrix (Site l) (Site l) ℝ)
    (G : Matrix (Site l) (Site l) ℂ) :
    ((A.map fun r => (r : ℂ)) * G * (B.map fun r => (r : ℂ))).map Complex.re =
      A * G.map Complex.re * B := by
  ext a b
  simp only [Matrix.map_apply, Matrix.mul_apply, Complex.re_sum, Complex.re_mul_ofReal,
    Complex.re_ofReal_mul, Finset.sum_mul]

private theorem cleanDrift_cast_mul (A B : Matrix (Site l) (Site l) ℝ) :
    (A.map fun r => (r : ℂ)) * (B.map fun r => (r : ℂ)) = (A * B).map fun r => (r : ℂ) :=
  (Matrix.map_mul (f := Complex.ofRealHom)).symm

omit [NeZero l] in
private theorem cleanDrift_re_cast (A : Matrix (Site l) (Site l) ℝ) :
    (A.map fun r => (r : ℂ)).map Complex.re = A := by
  ext a b; simp

omit [NeZero l] in
private theorem cleanDrift_re_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix (Site l) (Site l) ℂ) :
    (∑ y ∈ s, A y).map Complex.re = ∑ y ∈ s, (A y).map Complex.re := by
  ext a b
  simp [Matrix.sum_apply, Complex.re_sum]

private theorem cleanDrift_Kforms {K L U D Gr : Matrix (Site l) (Site l) ℝ}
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
      have := hKU h; rwa [cleanDrift_form_smul] at this
    have hKKf : f ⬝ᵥ ((K * Gr * K) *ᵥ f) = g ⬝ᵥ (Gr *ᵥ g) := by
      have := cleanDrift_dot_conj K Gr f; rwa [hKT] at this
    have hgLg : g ⬝ᵥ (L *ᵥ g) = f ⬝ᵥ (K *ᵥ f) := by
      have := cleanDrift_dot_conj K L f
      rw [hKT, Matrix.mul_assoc, hLK, hKP] at this
      exact this.symm
    have hLg : L *ᵥ g = offConst *ᵥ f := by rw [hg, mulVec_mulVec, hLK]
    have hLDL : g ⬝ᵥ ((L * D * L) *ᵥ g) = f ⬝ᵥ ((offConst * D * offConst) *ᵥ f) := by
      have h1 := cleanDrift_dot_conj L D g
      have h2 := cleanDrift_dot_conj offConst D f
      rw [hLT] at h1
      rw [cleanDrift_offT] at h2
      rw [h1, h2, hLg]
    have hT : ∀ y, f ⬝ᵥ ((K * Nr y * K * Nr y * K) *ᵥ f) =
        (Nr y *ᵥ g) ⬝ᵥ (K *ᵥ (Nr y *ᵥ g)) := fun y => by
      have h1 := cleanDrift_dot_conj K (Nr y * K * Nr y) f
      have h2 := cleanDrift_dot_conj (Nr y) K g
      rw [hKT] at h1
      rw [hNT] at h2
      rw [show K * Nr y * K * Nr y * K = K * (Nr y * K * Nr y) * K by simp only [Matrix.mul_assoc],
        h1, h2]
    have hT2 : ∀ y, (Nr y *ᵥ g) ⬝ᵥ (K *ᵥ (Nr y *ᵥ g)) ≤
        2 * (g ⬝ᵥ ((Nr y * U * Nr y) *ᵥ g)) := fun y => by
      have h2 := cleanDrift_dot_conj (Nr y) U g
      rw [hNT] at h2
      rw [h2]
      exact hKU' _
    have hsum : f ⬝ᵥ ((-(K * Gr * K) + ∑ y, K * Nr y * K * Nr y * K) *ᵥ f) =
        -(g ⬝ᵥ (Gr *ᵥ g)) + ∑ y, (Nr y *ᵥ g) ⬝ᵥ (K *ᵥ (Nr y *ᵥ g)) := by
      rw [cleanDrift_form_add, sum_mulVec, dotProduct_sum, ← hKKf, Matrix.neg_mulVec,
        dotProduct_neg]
      exact congrArg _ (Finset.sum_congr rfl fun y _ => hT y)
    have hfm := hforms g
    rw [cleanDrift_form_add, hLDL, hgLg] at hfm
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
            have := hinv g; rw [cleanDrift_form_smul] at this; linarith
        _ ≤ 4 * a₂ * (f ⬝ᵥ (U *ᵥ f)) := by rw [hgLg]; nlinarith
  refine ⟨fun f => ?_, fun f => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := key f
    have hU := hU0 f
    rw [Matrix.zero_mulVec, dotProduct_zero] at hU
    rw [sub_mulVec, dotProduct_sub, cleanDrift_form_smul]
    rw [abs_le] at h1
    nlinarith
  · obtain ⟨h1, h2, h3⟩ := key f
    have hU := hU0 f
    rw [Matrix.zero_mulVec, dotProduct_zero] at hU
    rw [cleanDrift_form_add (offConst * D * offConst), cleanDrift_form_smul]
    rw [abs_le] at h1
    nlinarith

private theorem cleanDrift_WUW {U W : Matrix (Site l) (Site l) ℝ} (hUT : Uᵀ = U)
    (hUP : U * constProj = 0) (hUdet : IsUnit (U + constProj).det) (hWT : Wᵀ = W)
    (hWW : W * W = offConstInv U) : W * U * W = offConst := by
  obtain ⟨-, hBP, hPB, hUB, -, -⟩ := cleanDrift_K hUT hUP hUdet
  obtain ⟨-, hBdet⟩ := cleanDrift_offInv_offInv hUT hUP hUdet
  have hWP : W * constProj = 0 := by
    rw [← Matrix.conjTranspose_mul_self_eq_zero, conjTranspose_eq_transpose_of_trivial,
      transpose_mul, cleanDrift_PT, hWT, Matrix.mul_assoc, ← Matrix.mul_assoc W, hWW, hBP,
      Matrix.mul_zero]
  have e1 : W * U * W * offConstInv U = offConstInv U := by
    have h : W * U * W * (W * W) = W * (U * (W * W)) * W := by simp only [Matrix.mul_assoc]
    rw [hWW] at h
    rw [h, hUB, offConst, Matrix.mul_sub, Matrix.mul_one, hWP, sub_zero, hWW]
  have e2 : W * U * W * constProj = 0 := by rw [Matrix.mul_assoc, hWP, Matrix.mul_zero]
  have e3 : offConst * (offConstInv U + constProj) = offConstInv U := by
    rw [offConst, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, hPB, cleanDrift_PP, zero_add,
      add_sub_cancel_right]
  have h : W * U * W * (offConstInv U + constProj) = offConst * (offConstInv U + constProj) := by
    rw [Matrix.mul_add, e1, e2, add_zero, e3]
  have h2 := congrArg (· * (offConstInv U + constProj)⁻¹) h
  rwa [Matrix.mul_assoc _ (offConstInv U + constProj), Matrix.mul_assoc offConst,
    mul_nonsing_inv _ hBdet, Matrix.mul_one, Matrix.mul_one] at h2

/-! ### The change of the mass scale -/

/-- Two data with the same `β`, `G` and field, with mass scales `𝔪` and `t𝔪`: the masses and `𝓛`
have the ratio `t`, and `J₀/𝔪`, `v` and `V_x(f)` are the same. -/
private theorem cleanDrift_scale {d d' : RespData l} {t : ℝ} (ht : 0 < t) (hm0 : 0 < d.m)
    (hm : d'.m = t * d.m) (hβ : d.β = d'.β) (hG : d.G = d'.G) (hν : d.ν = d'.ν) :
    (∀ a, d.mass a = t * d'.mass a) ∧ d.Lap = t • d'.Lap ∧ d.J 0 / d.m = d'.J 0 / d'.m ∧
      d.v = d'.v ∧ ∀ f x, d.varAt f x = d'.varAt f x := by
  have hy : ∀ a, d.y a = d'.y a := fun a => by simp only [RespData.y, hν]
  have hC : d.C = d'.C := by
    ext a b
    simp only [RespData.C, of_apply, hβ, hG, hy]
  have hmass : ∀ a, d.mass a = t * d'.mass a := fun a => by
    simp only [RespData.mass, RespData.h, hβ, hy, hm]
    field_simp
  have hM : ∀ a, d.m * d.mass a = d'.m * d'.mass a := fun a => by rw [hmass, hm]; ring
  have hD : ∀ a b, d.D a b = t⁻¹ * d'.D a b := fun a b => by
    simp only [RespData.D]
    rw [hM a, hC, hmass b, show d'.m * d'.mass a * (t * d'.mass b) =
      t * (d'.m * d'.mass a * d'.mass b) by ring, ← div_div, div_right_comm, div_eq_inv_mul]
  have hP : ∀ a b, d.P a b = d'.P a b := fun a b => by
    simp only [RespData.P]
    rw [hmass, hD]
    field_simp
  have hT : ∀ a b, d.T0 a b = t * d'.T0 a b := fun a b => by
    simp only [RespData.T0, hC, hm]
    field_simp
  have hJ : d.J 0 = t⁻¹ * d'.J 0 := by
    simp only [RespData.J]
    rw [Real.mul_iSup_of_nonneg (by positivity)]
    refine iSup_congr fun a => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hmass, hD]
    simp only [mul_zero, pow_zero]
    field_simp
  have hQd : d.Qd = d'.Qd := by
    ext a b
    simp only [RespData.Qd, of_apply, hβ, hG, hy]
  have hS : d.S = d'.S := by simp only [RespData.S, hQd]
  have hZ : d.Zdir = d'.Zdir := by
    funext j a
    simp only [RespData.Zdir, hM]
  have hu : d.u = d'.u := by
    funext j
    simp only [RespData.u, hS, hQd, hZ]
  have hB : d.B = d'.B := by simp only [RespData.B, hu, hC, hZ]
  have hg : d.gd = d'.gd := by
    funext a
    simp only [RespData.gd, hC, hB, hM]
  refine ⟨hmass, ?_, ?_, by simp only [RespData.v, hS, hg], fun f x => by
    simp only [RespData.varAt, hP]⟩
  · ext a b
    simp only [RespData.Lap, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply,
      of_apply, hmass, hT]
    split_ifs <;> ring
  · rw [hJ, hm]
    field_simp

/-- The data of §17.2 against those of the library with mass scale `1/(γY)`, the ratio being
`1/(γu)`. -/
private theorem cleanDrift_toLib {E u γ Y : ℝ} (hu : 0 < u) (hγ : 0 < γ) (hY : 0 < Y)
    (q : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    let d := clData E u γ Y q ν
    let d' := Anderson2D.Evol.clData E γ Y q ν
    let t := 1 / (γ * u)
    0 < t ∧ 0 < d.m ∧ d'.m = t * d.m ∧ d.β = d'.β ∧ d.G = d'.G ∧ d.ν = d'.ν := by
  intro d d' t
  have h1 : d.m = u / Y := by simp only [d, clData]
  have h2 : d'.m = 1 / (γ * Y) := by simp only [d', Anderson2D.Evol.clData]
  refine ⟨by positivity, by rw [h1]; positivity, ?_, ?_, ?_, ?_⟩
  · rw [h1, h2]
    simp only [t]
    field_simp
  · simp only [d, d', clData, Anderson2D.Evol.clData]
  · simp only [d, d', clData, Anderson2D.Evol.clData]
  · simp only [d, d', clData, Anderson2D.Evol.clData]

/-- The entries of `𝓛` are smooth where the field and `𝒫^♮` are. -/
private theorem cleanDrift_smooth {E u γ Y : ℝ} (hY : 0 < Y)
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {W : Set ((Site l → ℝ) × ℝ)}
    (hpos : ∀ q ∈ W, ∀ x, 0 < (ν q x).im)
    (h1 : ∀ a, ContDiffOn ℝ 2 (fun q => ν q a / (Y : ℂ)) W)
    (h2 : ∀ a b, ContDiffOn ℝ 2 (fun q => pNat (clData E u γ Y q (ν q)) a b) W) (a b : Site l) :
    ContDiffOn ℝ 2 (fun q => (clData E u γ Y q (ν q)).Lap a b) W := by
  have hyc : ∀ a, ContDiffOn ℝ 2 (fun q => (ν q a / (Y : ℂ)).im) W := fun a =>
    Complex.imCLM.contDiff.comp_contDiffOn (h1 a)
  have hpc : ContDiffOn ℝ 2 (fun q => (pNat (clData E u γ Y q (ν q)) a b).re) W :=
    Complex.reCLM.contDiff.comp_contDiffOn (h2 a b)
  have hβc : ContDiffOn ℝ 2 (fun q : (Site l → ℝ) × ℝ => Y ^ 2 * (γ * Real.exp (-q.2))) W :=
    (contDiff_const.mul (contDiff_const.mul
      (Real.contDiff_exp.comp contDiff_snd.neg))).contDiffOn
  have key : ContDiffOn ℝ 2 (fun q : (Site l → ℝ) × ℝ =>
      (if a = b then Y ^ 2 * (γ * Real.exp (-q.2)) / (u / Y) * (ν q a / (Y : ℂ)).im ^ 2 else 0) -
        Y ^ 2 * (γ * Real.exp (-q.2)) * (ν q a / (Y : ℂ)).im * (ν q b / (Y : ℂ)).im *
          (pNat (clData E u γ Y q (ν q)) a b).re / (u / Y)) W := by
    refine ContDiffOn.sub ?_ ((((hβc.mul (hyc a)).mul (hyc b)).mul hpc).div_const _)
    by_cases hab : a = b
    · simp only [hab, ite_true]
      exact (hβc.div_const _).mul ((hyc b).pow 2)
    · simp only [hab, ite_false]
      exact contDiffOn_const
  refine key.congr fun q hq => ?_
  set d := clData E u γ Y q (ν q) with hd
  have hβ : d.β = Y ^ 2 * (γ * Real.exp (-q.2)) := by simp only [hd, clData, remVar]
  have hm : d.m = u / Y := by simp only [hd, clData]
  have hy : ∀ x, d.y x = (ν q x / (Y : ℂ)).im := fun x => by simp only [hd, RespData.y, clData]
  have hy0 : ∀ x, 0 ≤ d.y x := fun x => by
    rw [hy, Complex.div_ofReal_im]
    exact (div_pos (hpos q hq x) hY).le
  have hp : (pNat d a b).re = d.β * ‖d.G a b‖ ^ 2 := by
    simp only [pNat, of_apply, Complex.ofReal_re]
  have hC : ‖d.C a b‖ ^ 2 = d.β * d.y a * d.y b * (pNat d a b).re := by
    have e : d.C a b = (d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ) := by
      simp only [RespData.C, of_apply]
    rw [e, hp, norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, Complex.norm_real,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, sq_abs, Real.sq_sqrt (hy0 a), Real.sq_sqrt (hy0 b)]
    ring
  have hL : d.Lap a b = (if a = b then d.mass a else 0) - ‖d.C a b‖ ^ 2 / d.m := by
    simp only [RespData.Lap, Matrix.sub_apply, of_apply, diagonal_apply, RespData.T0]
  rw [hL, hC, ← hβ, ← hy, ← hy, ← hm]
  simp only [RespData.mass, RespData.h]

/-! ### The local estimates in the data of §17.2 -/

/-- The row estimate, the bilinear estimate and the form of the error drift of `𝓛`, for the mass
scale `u/Y`. -/
private theorem cleanDrift_local (Ca a : ℝ) (hCa : 1 ≤ Ca) (ha : 0 < a) :
    ∃ Cr Cf : ℝ, 0 < Cr ∧ 0 < Cf ∧ ∀ (l : ℕ) [NeZero l] (E u γ Y : ℝ)
      (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ),
    0 < u → BranchState E γ Y a Ca u ν U p →
    (∀ a b, ContDiffAt ℝ 2 (fun q => (clData E u γ Y q (ν q)).Lap a b) p) →
    let d := clData E u γ Y p (ν p)
    let ε := d.J 0 / d.m
    let Fc := fun q => (clData E u γ Y q (ν q)).Lap.map fun r => (r : ℂ)
    (∀ (f : Site l → ℝ) (x : Site l),
      ∑ j, ‖(noiseM γ Fc p j *ᵥ fun i => (f i : ℂ)) x / (d.mass x : ℂ)‖ ^ 2 ≤
        Cr * (ε ^ (2 / 3 : ℝ) + ε) * d.varAt (fun i => (f i : ℂ)) x) ∧
    (∀ f h : Site l → ℝ,
      ∑ j, ‖(fun i => (f i : ℂ)) ⬝ᵥ (noiseM γ Fc p j *ᵥ fun i => (h i : ℂ))‖ ^ 2 ≤
        Cr / d.m * ∑ x, d.mass x * d.varAt (fun i => (f i : ℂ)) x *
          d.varAt (fun i => (h i : ℂ)) x) ∧
    ∀ f : Site l → ℝ,
      ‖(fun i => (f i : ℂ)) ⬝ᵥ ((genM γ Fc p +
          Fc p * diagonal (fun x => (((d.mass x)⁻¹ : ℝ) : ℂ)) * Fc p) *ᵥ fun i => (f i : ℂ))‖ ≤
        Cf * (supNorm d.v + Real.sqrt ε + ε) * (f ⬝ᵥ (d.Lap *ᵥ f)) := by
  obtain ⟨Cf, hCf, hforms⟩ := cl_forms Ca a hCa ha
  obtain ⟨Cr, hCr, hrow⟩ := cl_row Ca a hCa ha
  refine ⟨Cr, Cf, hCr, hCf, ?_⟩
  intro l _ E u γ Y ν U p hu hst hsm d ε Fc
  have hγ : 0 < γ := hst.1
  have hY : 0 < Y := hst.2.1
  set t : ℝ := 1 / (γ * u) with ht
  have hsc : ∀ q, _ := fun q => cleanDrift_toLib (E := E) hu hγ hY q (ν q)
  have ht0 : 0 < t := (hsc p).1
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  set d' := branchCl E γ Y ν p with hd'
  have hd'e : d' = Anderson2D.Evol.clData E γ Y p (ν p) := by rw [hd', branchCl]
  obtain ⟨-, hm0, hm, hβ, hG, hν⟩ := hsc p
  rw [← hd'e] at hm hβ hG hν
  obtain ⟨hmass, hLap, hε, hv, hvar⟩ := cleanDrift_scale ht0 hm0 hm hβ hG hν
  have hεd : ε = d'.J 0 / d'.m := hε
  have hvd : d.v = d'.v := hv
  have hvard : ∀ f x, d.varAt f x = d'.varAt f x := hvar
  have hmassd : ∀ a, d.mass a = t * d'.mass a := hmass
  -- the family `𝓛` in the two scales
  have hLq : ∀ q, (clData E u γ Y q (ν q)).Lap = t • (branchCl E γ Y ν q).Lap := fun q => by
    obtain ⟨-, k0, k1, k2, k3, k4⟩ := hsc q
    rw [branchCl]
    exact (cleanDrift_scale ht0 k0 k1 k2 k3 k4).2.1
  have hFe : ∀ a b, (fun q => Fc q a b) = fun q => (t : ℂ) * branchLap E γ Y ν q a b :=
    fun a b => by
      funext q
      simp only [Fc, branchLap, Matrix.map_apply, hLq q, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_mul]
  have hFs : ∀ a b, ContDiffAt ℝ 2 (fun q => branchLap E γ Y ν q a b) p := fun a b => by
    have h1 : ContDiffAt ℝ 2 (fun q => ((t⁻¹ * (clData E u γ Y q (ν q)).Lap a b : ℝ) : ℂ)) p :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp p (contDiffAt_const.mul (hsm a b))
    have e : (fun q => ((t⁻¹ * (clData E u γ Y q (ν q)).Lap a b : ℝ) : ℂ)) =
        fun q => branchLap E γ Y ν q a b := by
      funext q
      rw [hLq q, Matrix.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ ht0.ne', branchLap,
        Matrix.map_apply]
    rwa [e] at h1
  have hN : ∀ j, noiseM γ Fc p j = (t : ℂ) • noiseM γ (branchLap E γ Y ν) p j := fun j => by
    ext a b
    simp only [noiseM, of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hFe a b, cleanDrift_nz_rsmul γ t (hFs a b)]
  have hGn : genM γ Fc p = (t : ℂ) • genM γ (branchLap E γ Y ν) p := by
    ext a b
    simp only [genM, of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hFe a b, cleanDrift_gen_rsmul γ t (hFs a b)]
  have hFp : Fc p = (t : ℂ) • branchLap E γ Y ν p := by
    ext a b
    rw [Matrix.smul_apply, smul_eq_mul]
    exact congrFun (hFe a b) p
  obtain ⟨r1, r2⟩ := hrow l E γ Y u ν U p hst
  have r3 := hforms l E γ Y u ν U p hst
  simp only [← hd'] at r1 r2 r3
  refine ⟨fun f x => ?_, fun f h => ?_, fun f => ?_⟩
  · rw [hεd, hvard]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (r1 f x)
    rw [hN j, smul_mulVec, Pi.smul_apply, smul_eq_mul, hmassd, Complex.ofReal_mul,
      mul_div_mul_left _ _ htc]
  · have e1 : ∀ j, ‖(fun i => (f i : ℂ)) ⬝ᵥ (noiseM γ Fc p j *ᵥ fun i => (h i : ℂ))‖ ^ 2 =
        t ^ 2 * ‖(fun i => (f i : ℂ)) ⬝ᵥ (noiseM γ (branchLap E γ Y ν) p j *ᵥ
          fun i => (h i : ℂ))‖ ^ 2 := fun j => by
      rw [hN j, smul_mulVec, dotProduct_smul, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht0.le, mul_pow]
    have e2 : ∀ x, d.mass x * d.varAt (fun i => (f i : ℂ)) x * d.varAt (fun i => (h i : ℂ)) x =
        t * (d'.mass x * d'.varAt (fun i => (f i : ℂ)) x * d'.varAt (fun i => (h i : ℂ)) x) :=
      fun x => by rw [hmassd, hvard, hvard]; ring
    simp only [e1, e2, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (r2 f h) (sq_nonneg t)).trans (le_of_eq ?_)
    have hd0 : 0 < d.m := hm0
    rw [show d'.m = t * d.m from hm]
    generalize ∑ x, d'.mass x * d'.varAt (fun i => (f i : ℂ)) x *
      d'.varAt (fun i => (h i : ℂ)) x = S
    clear_value t d
    field_simp
  · have e1 : diagonal (fun x => (((d.mass x)⁻¹ : ℝ) : ℂ)) =
        (t : ℂ)⁻¹ • diagonal (fun x => (((d'.mass x)⁻¹ : ℝ) : ℂ)) := by
      ext a b
      simp only [diagonal_apply, Matrix.smul_apply, smul_eq_mul, hmassd]
      split_ifs
      · push_cast
        rw [mul_inv]
      · simp
    have e2 : genM γ Fc p + Fc p * diagonal (fun x => (((d.mass x)⁻¹ : ℝ) : ℂ)) * Fc p =
        (t : ℂ) • (genM γ (branchLap E γ Y ν) p + branchLap E γ Y ν p *
          diagonal (fun x => (((d'.mass x)⁻¹ : ℝ) : ℂ)) * branchLap E γ Y ν p) := by
      rw [hGn, hFp, e1, smul_add]
      congr 1
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [inv_mul_cancel₀ htc, mul_one]
    have e3 : f ⬝ᵥ (d.Lap *ᵥ f) = t * (f ⬝ᵥ (d'.Lap *ᵥ f)) := by
      rw [show d.Lap = t • d'.Lap from hLap, cleanDrift_form_smul]
    rw [e2, smul_mulVec, dotProduct_smul, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht0.le, e3, hvd, hεd]
    refine (mul_le_mul_of_nonneg_left (r3 f) ht0.le).trans (le_of_eq ?_)
    ring

/-! ### The node drift -/

/-- The low part of `U_s`: with `w = (1 + log u)/u` and the mass scale `u/Y`, the sum of
`(c|ξ|²)⁻¹` over `0 < |ξ| ≤ √(h₀/Y)` is at most `K₃w·u/Y`, by the lattice sum and
`l√(h₀/Y) ≤ Cu^{B₀+1}`. -/
private theorem cleanDrift_lowPart (c C B₀ : ℝ) (hc : 0 < c) (hC : 0 < C) (hB₀ : 0 ≤ B₀) :
    ∃ K3 : ℝ, 0 < K3 ∧ ∀ (Ab u γ 𝔟 : ℝ) (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ), 1 ≤ u →
    EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L,
      (if k ≠ 0 ∧ freqNorm L k ≤ Real.sqrt (symScale u γ m / m.im) then
        (c * freqNorm L k ^ 2)⁻¹ else 0) ≤ u / m.im * (K3 * ((1 + Real.log u) / u)) := by
  obtain ⟨Cl, hCl, hsum⟩ := edge_lowSum
  have hlogC : 0 ≤ Real.log (1 + C) := Real.log_nonneg (by linarith)
  refine ⟨C * c⁻¹ * Cl * (2 + Real.log (1 + C) + B₀), by positivity, ?_⟩
  intro Ab u γ 𝔟 L _ E m hu h
  have hu0 : 0 < u := by linarith
  have hγ : 0 < γ := h.base.1
  have hγu : γ * u ≤ 1 := h.base.2.1
  have hLu : (L : ℝ) ≤ u ^ (B₀ + 1) := h.base.2.2.2.2.2.2.2.1
  have hY : 0 < m.im := edgeDefs_root_im hγ h.base.2.2.2.2.2.2.2.2
  have hYC : m.im ≤ C := h.free.im_le
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  have hlu : 0 ≤ Real.log u := Real.log_nonneg hu
  set r := Real.sqrt (symScale u γ m / m.im) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrC : r ≤ C := by
    refine Real.sqrt_le_iff.mpr ⟨hC.le, ?_⟩
    have hγ1 : γ ≤ 1 := (le_mul_of_one_le_right hγ.le hu).trans hγu
    have e : symScale u γ m / m.im = m.im ^ 2 * (γ / u) := by
      rw [symScale]; field_simp
    rw [e]
    have h1 : γ / u ≤ 1 := (div_le_one hu0).mpr (hγ1.trans hu)
    calc m.im ^ 2 * (γ / u) ≤ m.im ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ ≤ C ^ 2 := by rw [mul_one]; exact pow_le_pow_left₀ hY.le hYC 2
  have hup : 1 ≤ u ^ (B₀ + 1) := Real.one_le_rpow hu (by linarith)
  have hlog : 1 + Real.log (1 + L * r) ≤ (2 + Real.log (1 + C) + B₀) * (1 + Real.log u) := by
    have h1 : 1 + L * r ≤ (1 + C) * u ^ (B₀ + 1) := by
      have h2 : L * r ≤ u ^ (B₀ + 1) * C := mul_le_mul hLu hrC hr0 (by positivity)
      linarith
    have h3 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hu0] at h3
    nlinarith [mul_nonneg hlogC hlu]
  have e : ∀ k : Site L, (if k ≠ 0 ∧ freqNorm L k ≤ r then (c * freqNorm L k ^ 2)⁻¹ else 0) =
      c⁻¹ * (if k ≠ 0 ∧ freqNorm L k ≤ r then (freqNorm L k ^ 2)⁻¹ else 0) := fun k => by
    split_ifs
    · rw [mul_inv]
    · rw [mul_zero]
  have hs := hsum L r hr0
  rw [Finset.sum_filter] at hs
  simp only [e]
  rw [← Finset.mul_sum, mul_left_comm]
  have hl0 : 0 ≤ 1 + Real.log u := by linarith
  calc c⁻¹ * _ ≤ c⁻¹ * (Cl * (1 + Real.log (1 + L * r))) :=
        mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hc.le)
    _ ≤ c⁻¹ * (Cl * ((2 + Real.log (1 + C) + B₀) * (1 + Real.log u))) := by gcongr
    _ = m.im * (1 / m.im * (c⁻¹ * Cl * (2 + Real.log (1 + C) + B₀) * (1 + Real.log u))) := by
        field_simp
    _ ≤ C * (1 / m.im * (c⁻¹ * Cl * (2 + Real.log (1 + C) + B₀) * (1 + Real.log u))) :=
        mul_le_mul_of_nonneg_right hYC (by positivity)
    _ = _ := by field_simp

/-- (17.7) [eq:W7] at a node, `ε = J₀/K`, `b₂ = ε^{2/3} + ε`: the field drift `≤ 2‖v‖_∞` with
bracket `≤ C₂ε`; `𝒢Q = −Q + Q² + O(‖v‖_∞ + √ε + ε)` with brackets `≤ C₂b₂`; the inverse rule
`Re 𝒢𝓛⁻¹ = Π₀Γ⁻¹Π₀ ± eU_s`, `e = C₂(‖v‖_∞ + √ε + b₂ + (1 + log u)/u)`, and its bracket. The term
`(1 + log u)/u` comes from the frequencies below `√(h₀/Y)`. -/
theorem edgeNode_drift (c C Ab B₀ aρ : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hB₀ : 40 < B₀) (haρ : 19 ≤ aρ) :
    ∃ C₂ u₁ : ℝ, 0 < C₂ ∧ ∀ u γ 𝔟 : ℝ, u₁ ≤ u →
    ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ), EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ), 0 ≤ p.2 → p.2 ≤ Real.log u →
    comparisonNode_margin E u γ c m p ν₀ →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    let d := clData E u γ m.im p ν₀
    let d0 := clData E u γ m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    let ε := d.J 0 / d.m
    let b₂ := ε ^ (2 / 3 : ℝ) + ε
    let Fν := comparisonNode_fn E u γ m.im ρ (fun d => diagonal d.ν) ν₀
    let FQ := comparisonNode_fn E u γ m.im ρ (fun d => analyticQ d.G d.β) ν₀
    let FK := comparisonNode_fn E u γ m.im ρ
      (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) ν₀
    let e := C₂ * (supNorm d.v + Real.sqrt ε + b₂ + (1 + Real.log u) / u)
    let Γi := offConst * diagonal (fun x => (d.mass x)⁻¹) * offConst
    (∀ x, ‖genM γ Fν p x x‖ ≤ 2 * supNorm d.v) ∧
      (∀ x, ∑ y, ‖noiseM γ Fν p y x x‖ ^ 2 ≤ C₂ * ε) ∧
      OpNormLe (genM γ FQ p - (-FQ p + FQ p * FQ p)) (C₂ * (supNorm d.v + Real.sqrt ε + ε)) ∧
      OpNormLe (∑ y, (noiseM γ FQ p y)ᴴ * noiseM γ FQ p y) (C₂ * b₂) ∧
      OpNormLe (∑ y, noiseM γ FQ p y * (noiseM γ FQ p y)ᴴ) (C₂ * b₂) ∧
      LoewnerLe (Γi - e • refU d0.Lap c₀ p.2) ((genM γ FK p).map Complex.re) ∧
      LoewnerLe ((genM γ FK p).map Complex.re) (Γi + e • refU d0.Lap c₀ p.2) ∧
      ∀ r : ℝ, p.2 ≤ r → ∀ W : Matrix (Site L) (Site L) ℝ, Wᵀ = W →
        W * W = refL d0.Lap c₀ r →
        LoewnerLe (∑ y, (W * (noiseM γ FK p y).map Complex.re * W) *
            (W * (noiseM γ FK p y).map Complex.re * W))
          ((C₂ * (b₂ + (1 + Real.log u) / u)) • offConst) := by
  have hc0 : 0 < min 1 c := lt_min one_pos hc
  have hCa : 1 ≤ 4 / min 1 c := by
    rw [le_div_iff₀ hc0]; linarith [min_le_left 1 c]
  have ha : (0 : ℝ) < 4 * B₀ + 10 := by linarith
  obtain ⟨uB, hB⟩ := edgeNode_branch c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨C₁, A₁, uC, hC₁, -, hcaps⟩ := edgeNode_caps c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨K3, hK3, hlowp⟩ := cleanDrift_lowPart c C B₀ hc hC (by linarith)
  obtain ⟨Cw, hCw, hwarm⟩ := Warm.warm_inverse (4 / min 1 c) (4 * B₀ + 10) hCa ha
  obtain ⟨Can, hCan, hanal⟩ := cl_analytic (4 / min 1 c) (4 * B₀ + 10) hCa ha
  obtain ⟨Cr, Cf, hCr, hCf, hlocal⟩ := cleanDrift_local (4 / min 1 c) (4 * B₀ + 10) hCa ha
  set Ci := 8 * (1 + C / c) * Cr + 16 * Cr * K3 with hCidef
  have hCi : 0 < Ci := by positivity
  set C₂ := 4 * Cw + Can + 2 * Cf + 8 * Ci with hC₂
  refine ⟨C₂, max 1 (max uB uC), by positivity, ?_⟩
  intro u γ 𝔟 hu L _ E m h p ν₀ hs0 hsT hmarg ρ d d0 c₀ ε b₂ Fν FQ FK e Γi
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have huB : uB ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu
  have huC : uC ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans hu
  have hu0 : 0 < u := by linarith
  obtain ⟨hst, hνp, -, hy, hKlo₀, hKhi₀⟩ := hB u γ 𝔟 huB L E m h p ν₀ hs0 hsT hmarg
  obtain ⟨-, hsmooth⟩ := hcaps u γ 𝔟 huC L E m h p ν₀ hs0 hsT hmarg
  set V := (L : ℝ) ^ 2 with hV
  have hV0 : 0 < V := cleanDrift_l2
  set ν : (Site L → ℝ) × ℝ → Site L → ℂ := fun q => (contStep E γ ρ q ν₀).getD 0 with hνdef
  set U : Set ((Site L → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| <
      1 / (1000 * (4 / min 1 c)) * V ^ (-18 : ℝ) * ρ} with hUdef
  set U₁ : Set ((Site L → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| <
      1 / C₁ * V ^ (-A₁)} with hU₁def
  have hνpp : ν p = ν₀ := hνp
  have hst' : BranchState E γ m.im (4 * B₀ + 10) (4 / min 1 c) u ν U p := hst
  obtain ⟨hγ, hY0, hu1', hbranch, hpU, hinvd, hps⟩ := hst
  have hYC : m.im ≤ C := h.free.im_le
  have hU₁o : IsOpen U₁ := by
    refine isOpen_lt ?_ continuous_const
    fun_prop
  have hpU₁ : p ∈ U₁ := by
    have h0 : 0 < 1 / C₁ * V ^ (-A₁) := by
      have : 0 < C₁ := one_pos.trans_le hC₁
      positivity
    simpa [hU₁def] using h0
  set O := U ∩ U₁ with hOdef
  have hOo : IsOpen O := hbranch.1.inter hU₁o
  have hpO : p ∈ O := ⟨hpU, hpU₁⟩
  have hOU₁ : O ⊆ U₁ := Set.inter_subset_right
  -- the root at `p`, for the two mass scales
  have hroot : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν₀ := by
    have := hbranch.2.2 p hpU
    rwa [hνpp] at this
  have hcl : branchCl E γ m.im ν p = Anderson2D.Evol.clData E γ m.im p ν₀ := by
    rw [branchCl, hνpp]
  set d' := Anderson2D.Evol.clData E γ m.im p ν₀ with hd'
  obtain ⟨ht0, hdm, hmt, hββ, hGG, hνν⟩ := cleanDrift_toLib (E := E) hu0 hγ hY0 p ν₀
  obtain ⟨-, -, hεε, hvv, -⟩ := cleanDrift_scale ht0 hdm hmt hββ hGG hνν
  have hεd : ε = d'.J 0 / d'.m := hεε
  have hvd : d.v = d'.v := hvv
  have hdm0 : 0 < d.m := hdm
  have hdβ : 0 < d.β := by
    have e1 : d.β = m.im ^ 2 * remVar γ p.2 := by simp only [d, clData]
    rw [e1]
    exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
  have hdβ' : 0 < d'.β := by rw [← hββ]; exact hdβ
  have hdm' : 0 < d'.m := by rw [hmt]; exact mul_pos ht0 hdm
  obtain ⟨hH, hHr, hrootd, hGd⟩ := cleanDrift_root hY0 hroot (d := d)
    (by simp only [d, clData]) (by simp only [d, clData]) (by simp only [d, clData])
  obtain ⟨-, -, hrootd', hGd'⟩ := cleanDrift_root hY0 hroot (d := d')
    (by simp only [hd', Anderson2D.Evol.clData]) (by simp only [hd', Anderson2D.Evol.clData])
    (by simp only [hd', Anderson2D.Evol.clData])
  obtain ⟨hmass, hCsym, hrowC⟩ := typicalImproveSteps_wardC hH hHr d hdm0 hdβ hrootd hGd
  have hε0 : 0 ≤ ε := by
    refine div_nonneg (Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ => ?_) hdm0.le
    simp only [mul_zero, pow_zero, mul_one]
    exact mul_nonneg (hmass b).le (sq_nonneg _)
  have hsv : 0 ≤ supNorm d.v := Real.iSup_nonneg fun x => norm_nonneg _
  set w := (1 + Real.log u) / u with hw
  have hw0 : 0 ≤ w := div_nonneg (by linarith [Real.log_nonneg hu1]) hu0.le
  have hb₂ : ε ≤ b₂ := le_add_of_nonneg_left (Real.rpow_nonneg hε0 _)
  have hb₂0 : 0 ≤ b₂ := hε0.trans hb₂
  have hsqε : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg _
  -- the field
  have hdetb : IsUnit (1 - (Warm.branchData (1 / γ) E γ ν p).Qd).det := by
    rw [← (branchCl_scale (E := E) hγ hY0 ν p).2.1]
    exact hinvd.1
  obtain ⟨-, -, -, hyb, -⟩ := branchCl_scale (E := E) hγ hY0 ν p
  obtain ⟨-, -, hub, -, -, -, hvb, -⟩ := branchCl_unitFree (E := E) hγ hY0 ν p
  rw [hcl] at hyb hub hvb
  have hyd : ∀ x, d.y x = d'.y x := fun x => by simp only [RespData.y, d, hνν, ← hd']
  have hν2 : ContDiffAt ℝ 2 ν p :=
    (hbranch.2.1.contDiffAt (hbranch.1.mem_nhds hpU)).of_le (by norm_num)
  have hνx : ∀ x, ContDiffAt ℝ 2 (fun q => ν q x) p := fun x =>
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Site L => ℂ) (n := 2) x).contDiffAt.comp p hν2
  have hFν : ∀ x, (fun q => Fν q x x) = fun q => ((m.im⁻¹ : ℝ) : ℂ) * ν q x := fun x => by
    funext q
    simp only [Fν, comparisonNode_fn, diagonal_apply_eq, clData]
    rw [div_eq_inv_mul, Complex.ofReal_inv]
  have hgenν : ∀ x, genM γ Fν p x x = ((d.y x : ℝ) : ℂ) * d.v x := fun x => by
    have h1 := (branch_response hγ hbranch hpU hdetb x x x).2.1
    simp only [genM, of_apply]
    rw [hFν x, cleanDrift_gen_rsmul γ _ (hνx x), h1, hyd, hyb, hvd, hvb]
    push_cast
    field_simp
  have hnzν : ∀ j x, noiseM γ Fν p j x x = ((d.y x : ℝ) : ℂ) * d'.u j x := fun j x => by
    have h1 := (branch_response hγ hbranch hpU hdetb j x x).1
    simp only [noiseM, of_apply]
    rw [hFν x, cleanDrift_nz_rsmul γ _ (hνx x), h1, hyd, hyb, hub]
    push_cast
    field_simp
  rw [hcl] at hinvd hps
  have hww := (hwarm L _ _ u d' hH hHr hdβ' hdm' hu1' hrootd' hGd' hinvd hps).1
  rw [← hεd] at hww
  -- `Q`
  have hFQ : FQ = fun q => analyticQ (branchCl E γ m.im ν q).G (branchCl E γ m.im ν q).β := by
    funext q
    obtain ⟨-, -, -, k2, k3, -⟩ := cleanDrift_toLib (E := E) hu0 hγ hY0 q (ν q)
    rw [branchCl, ← k2, ← k3]
    simp only [FQ, comparisonNode_fn, hνdef]
  obtain ⟨hQ1, hQ2, hQ3⟩ := hanal L E γ m.im u ν U p hst' FQ (Or.inl hFQ)
  rw [hcl, ← hεd, ← hvd] at hQ1
  rw [hcl, ← hεd] at hQ2 hQ3
  have hC₂an : Can ≤ C₂ := by rw [hC₂]; linarith only [hCw, hCf, hCi]
  refine ⟨fun x => ?_, fun x => ?_,
    cleanDrift_op_mono (by positivity) (mul_le_mul_of_nonneg_right hC₂an (by positivity)) hQ1,
    cleanDrift_op_mono (by positivity) (mul_le_mul_of_nonneg_right hC₂an hb₂0) hQ2,
    cleanDrift_op_mono (by positivity) (mul_le_mul_of_nonneg_right hC₂an hb₂0) hQ3, ?_⟩
  · have hyx : 1 / 2 ≤ d.y x ∧ d.y x ≤ 2 := hy x
    rw [hgenν, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hyx.1])]
    have h1 : ‖d.v x‖ ≤ supNorm d.v :=
      le_ciSup (f := fun x => ‖d.v x‖) (Set.finite_range _).bddAbove x
    exact mul_le_mul hyx.2 h1 (norm_nonneg _) (by norm_num)
  · have hyx : 1 / 2 ≤ d.y x ∧ d.y x ≤ 2 := hy x
    simp only [hnzν, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (show 0 ≤ d.y x by linarith only [hyx.1]), mul_pow, ← Finset.mul_sum]
    have h2 : d.y x ^ 2 ≤ 4 := by nlinarith only [hyx.1, hyx.2]
    have h3 : 0 ≤ ∑ j, ‖d'.u j x‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    calc d.y x ^ 2 * ∑ j, ‖d'.u j x‖ ^ 2 ≤ 4 * (Cw * ε) :=
          mul_le_mul h2 (hww x) h3 (by norm_num)
      _ ≤ C₂ * ε := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by rw [hC₂]; linarith only [hCan, hCf, hCi]) hε0
  -- `𝓛⁻¹`: the data of `U_s`
  obtain ⟨hh₀, hc₀e, A, hLc0, hAe, hA0, hA⟩ := cleanDrift_sym hc hu0 h
  set h₀ := symScale u γ m with hh₀def
  have hc₀h : c₀ = h₀ := hc₀e
  have hKlo : LoewnerLe ((1 / 2 : ℝ) • refU d0.Lap c₀ p.2) (offConstInv d.Lap) := hKlo₀
  have hKhi : LoewnerLe (offConstInv d.Lap) ((2 : ℝ) • refU d0.Lap c₀ p.2) := hKhi₀
  rw [hc₀h] at hKlo hKhi ⊢
  obtain ⟨hUe, hUT, hU0, hUP, hUdet⟩ :=
    cleanDrift_refU A hAe hA0 (fun k hk => (hA k hk).1) h₀ hh₀ d0.Lap hLc0 p.2 hs0
  obtain ⟨hLT, hLP⟩ := cleanDrift_lap hdm0 hmass hCsym hrowC
  have hLdet : IsUnit (d.Lap + constProj).det := by
    unfold comparisonNode_margin at hmarg
    obtain ⟨-, -, -, hLlo, -⟩ := hmarg
    obtain ⟨-, hKP, -, -, hKU, hKT⟩ := cleanDrift_K hUT hUP hUdet
    obtain ⟨-, hKdet⟩ := cleanDrift_offInv_offInv hUT hUP hUdet
    have hLlo' : LoewnerLe ((7 / 8 : ℝ) • offConstInv (refU d0.Lap h₀ p.2)) d.Lap := by
      rw [← hc₀h]; exact hLlo
    set R := offConstInv (refU d0.Lap h₀ p.2) with hR
    have hR0 : LoewnerLe 0 R := by
      have e1 : R * refU d0.Lap h₀ p.2 * R = R := by
        rw [hKU, offConst, Matrix.sub_mul, Matrix.one_mul, cleanDrift_PX hKT hKP, sub_zero]
      intro f
      have h1 := cleanDrift_dot_conj R (refU d0.Lap h₀ p.2) f
      rw [hKT, e1] at h1
      rw [h1, Matrix.zero_mulVec, dotProduct_zero]
      have h2 := hU0 (R *ᵥ f)
      rwa [Matrix.zero_mulVec, dotProduct_zero] at h2
    refine cleanDrift_det_of_le (by rw [transpose_smul, hKT]) hLT (fun f => ?_) hLP
      (cleanDrift_offInv_smul hKT hKP hKdet (by norm_num)).2 hLlo'
    have h2 := hR0 f
    rw [Matrix.zero_mulVec, dotProduct_zero] at h2 ⊢
    rw [cleanDrift_form_smul]
    positivity
  set K := offConstInv d.Lap with hKdef
  have hK0 : LoewnerLe 0 K := by
    refine cleanDrift_le_trans (fun f => ?_) hKlo
    have h2 := hU0 f
    rw [Matrix.zero_mulVec, dotProduct_zero] at h2 ⊢
    rw [cleanDrift_form_smul]
    exact mul_nonneg (by norm_num) h2
  -- the inverse rule
  set F : (Site L → ℝ) × ℝ → Matrix (Site L) (Site L) ℝ := fun q =>
    (clData E u γ m.im q (ν q)).Lap with hFdef
  have hF2 : ∀ a b, ContDiffOn ℝ 2 (fun q => F q a b) O := by
    have s1 : ∀ a, ContDiffOn ℝ 2 (fun q => ν q a / (m.im : ℂ)) O := fun a => by
      have h1 := ((hsmooth (fun d => diagonal d.ν) (Or.inl (by simp [comparisonNode_obs]))
        a a).1.mono hOU₁).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
      refine h1.congr fun q _ => ?_
      simp only [comparisonNode_fn, diagonal_apply_eq, clData, hνdef, ρ, V]
    have s2 : ∀ a b, ContDiffOn ℝ 2 (fun q => pNat (clData E u γ m.im q (ν q)) a b) O :=
      fun a b => by
        have h1 := ((hsmooth (fun d => pNat d) (Or.inr rfl) a b).1.mono
          hOU₁).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
        exact h1.congr fun q _ => by simp only [comparisonNode_fn, hνdef, ρ, V]
    exact cleanDrift_smooth hY0 (fun q hq x => (hbranch.2.2 q hq.1).2.2 x) s1 s2
  have hFfacts : ∀ q ∈ O, (F q)ᵀ = F q ∧ F q * constProj = 0 := fun q hq => by
    obtain ⟨g1, g2, g3, g4⟩ := cleanDrift_root hY0 (hbranch.2.2 q hq.1)
      (d := clData E u γ m.im q (ν q)) (by simp only [clData]) (by simp only [clData])
      (by simp only [clData])
    have g5 : 0 < (clData E u γ m.im q (ν q)).m := by simp only [clData]; positivity
    have g6 : 0 < (clData E u γ m.im q (ν q)).β := by
      simp only [clData]
      exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
    obtain ⟨g7, g8, g9⟩ := typicalImproveSteps_wardC g1 g2 _ g5 g6 g3 g4
    exact cleanDrift_lap g5 g7 g8 g9
  have hFsym : ∀ q ∈ O, (F q)ᵀ = F q := fun q hq => (hFfacts q hq).1
  have hFP : ∀ q ∈ O, F q * constProj = 0 := fun q hq => (hFfacts q hq).2
  have hFp : F p = d.Lap := by simp only [hFdef, hνpp, d]
  obtain ⟨hnz, hgen⟩ := offConstInv_rule hγ.le hOo hpO hF2 hFsym hFP (by rw [hFp]; exact hLdet)
  set Fc : (Site L → ℝ) × ℝ → Matrix (Site L) (Site L) ℂ :=
    fun q => (F q).map fun r => (r : ℂ) with hFc
  set Nr : Site L → Matrix (Site L) (Site L) ℝ := fun y => (noiseM γ Fc p y).map Complex.re
    with hNrdef
  have hNre := fun y => cleanDrift_Nreal (γ := γ) hOo hpO hF2 hFsym y
  have hKc : (offConstInv (F p)).map (fun r => (r : ℂ)) = K.map (fun r => (r : ℂ)) := by rw [hFp]
  have hFK : FK = fun q => (offConstInv (F q)).map fun r => (r : ℂ) := by
    funext q
    simp only [FK, comparisonNode_fn, hFdef, hνdef]
  have hNK : ∀ y, (noiseM γ FK p y).map Complex.re = -(K * Nr y * K) := fun y => by
    rw [hFK, hnz y]
    beta_reduce
    rw [hKc, (hNre y).1, cleanDrift_cast_mul, cleanDrift_cast_mul,
      Matrix.map_neg _ (fun a => by simp), cleanDrift_re_cast]
  set Gr := (genM γ Fc p).map Complex.re with hGr
  have hGK : (genM γ FK p).map Complex.re = -(K * Gr * K) + ∑ y, K * Nr y * K * Nr y * K := by
    rw [hFK, hgen]
    beta_reduce
    rw [hKc, Matrix.map_add _ (fun a b => by simp), Matrix.map_neg _ (fun a => by simp),
      cleanDrift_re_sand, cleanDrift_re_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [(hNre y).1, cleanDrift_cast_mul, cleanDrift_cast_mul, cleanDrift_cast_mul,
      cleanDrift_cast_mul, cleanDrift_re_cast]
  obtain ⟨-, hKP0, -, hLK, -, hKT⟩ := cleanDrift_K hLT hLP hLdet
  have hKP : K * offConst = K := by rw [offConst, Matrix.mul_sub, Matrix.mul_one, hKP0, sub_zero]
  -- the local estimates
  obtain ⟨hr1, hr2, hr3⟩ := hlocal L E u γ m.im ν U p hu0 hst'
    (fun a b => (hF2 a b).contDiffAt (hOo.mem_nhds hpO))
  rw [hνpp] at hr1 hr2 hr3
  have hFcp : Fc p = d.Lap.map (fun r => (r : ℂ)) := by rw [hFc]; beta_reduce; rw [hFp]
  have hforms' : ∀ g : Site L → ℝ,
      |g ⬝ᵥ ((Gr + d.Lap * diagonal (fun x => (d.mass x)⁻¹) * d.Lap) *ᵥ g)| ≤
        Cf * (supNorm d.v + Real.sqrt ε + ε) * (g ⬝ᵥ (d.Lap *ᵥ g)) := fun g => by
    have h1 : ‖(fun i => (g i : ℂ)) ⬝ᵥ ((genM γ Fc p +
          Fc p * diagonal (fun x => (((d.mass x)⁻¹ : ℝ) : ℂ)) * Fc p) *ᵥ fun i => (g i : ℂ))‖ ≤
        Cf * (supNorm d.v + Real.sqrt ε + ε) * (g ⬝ᵥ (d.Lap *ᵥ g)) := hr3 g
    rw [hFcp] at h1
    refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans h1)
    rw [← cleanDrift_reform, Matrix.map_add _ (fun a b => by simp),
      show (diagonal fun x => (((d.mass x)⁻¹ : ℝ) : ℂ)) =
        (diagonal fun x => (d.mass x)⁻¹).map (fun r => (r : ℂ)) from
        (Matrix.diagonal_map (by simp)).symm,
      cleanDrift_cast_mul, cleanDrift_cast_mul, cleanDrift_re_cast]
  have hdh : d.h = h₀ * Real.exp (-p.2) := by
    simp only [RespData.h, d, clData, hh₀def, symScale, remVar]
    field_simp
  have hdme : d.m = u / m.im := by simp only [d, clData]
  have hNUN : LoewnerLe (∑ y, Nr y * refU d0.Lap h₀ p.2 * Nr y)
      ((Ci * (b₂ + w)) • d.Lap) := fun g => by
    rw [hUe, cleanDrift_form_smul]
    refine cleanDrift_NUN (B₁ := 1 + C / c) (K3 := K3) (s := p.2) (c₀ := h₀) d (by positivity)
      hCr hb₂0 hw0 hK3.le hh₀ hdm0 hrowC (fun a b => by rw [hCsym a b]) hy hdh
      (noiseM γ Fc p) (fun y => (hNre y).2) hr1 hr2 _
      (fun k => if k ≠ 0 ∧ freqNorm L k ≤ Real.sqrt (h₀ / m.im) then
        (c * freqNorm L k ^ 2)⁻¹ else 0) (fun k => ?_) (fun k => ?_) ?_ g
    · split_ifs <;> positivity
    · by_cases hk : k = 0
      · rw [ite_eq_left hk, ite_eq_right (fun h' => h'.1 hk), add_zero]
        positivity
      · rw [ite_eq_right hk]
        exact cleanDrift_usym hc hh₀ hs0 hYC hC (hA k hk).2
    · rw [hdme]
      exact hlowp Ab u γ 𝔟 L E m hu1 h
  have hX1 : supNorm d.v + Real.sqrt ε + ε ≤ supNorm d.v + Real.sqrt ε + b₂ + w := by
    linarith only [hb₂, hw0]
  have hX2 : b₂ + w ≤ supNorm d.v + Real.sqrt ε + b₂ + w := by linarith only [hsv, hsqε]
  have he : 2 * (Cf * (supNorm d.v + Real.sqrt ε + ε)) + 4 * (Ci * (b₂ + w)) ≤ e := by
    have h0 : 0 ≤ supNorm d.v + Real.sqrt ε + b₂ + w := by positivity
    have h1 := mul_le_mul_of_nonneg_left hX1 hCf.le
    have h2 := mul_le_mul_of_nonneg_left hX2 hCi.le
    have h3 : (2 * Cf + 4 * Ci) * (supNorm d.v + Real.sqrt ε + b₂ + w) ≤
        C₂ * (supNorm d.v + Real.sqrt ε + b₂ + w) :=
      mul_le_mul_of_nonneg_right (by rw [hC₂]; linarith only [hCw, hCan, hCi]) h0
    have h4 : e = C₂ * (supNorm d.v + Real.sqrt ε + b₂ + w) := rfl
    linarith only [h1, h2, h3, h4]
  obtain ⟨hlo, hhi⟩ := cleanDrift_Kforms (Gr := Gr) (Nr := Nr) hKT hLT hLK hKP hK0 hKhi hU0
    (fun y => (hNre y).2) hforms' hNUN (by positivity) (by positivity) he
  rw [← hGK] at hlo hhi
  refine ⟨hlo, hhi, fun r hr W hWT hWW => ?_⟩
  -- the bracket of the inverse
  obtain ⟨-, hUrT, -, hUrP, hUrdet⟩ :=
    cleanDrift_refU A hAe hA0 (fun k hk => (hA k hk).1) h₀ hh₀ d0.Lap hLc0 r (hs0.trans hr)
  have hUsr : LoewnerLe (refU d0.Lap h₀ p.2) (refU d0.Lap h₀ r) := fun f => by
    rw [refU, refU, cleanDrift_form_add, cleanDrift_form_add, cleanDrift_form_smul,
      cleanDrift_form_smul]
    have h0 := cleanDrift_off_nonneg f
    rw [Matrix.zero_mulVec, dotProduct_zero] at h0
    have h1 : h₀⁻¹ * (Real.exp p.2 - 1) ≤ h₀⁻¹ * (Real.exp r - 1) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.exp_le_exp.mpr hr]) (inv_pos.mpr hh₀).le
    have := mul_le_mul_of_nonneg_right h1 h0
    linarith only [this]
  have hsand := loewner_sandwich (by norm_num : (0 : ℝ) ≤ 2) hKT hUrT hK0 hKP0 hUrP hUrdet
    (cleanDrift_le_trans hKhi (cleanDrift_smul_le hUsr (by norm_num)))
  have hb : LoewnerLe (∑ y, (K * Nr y * K) * offConstInv (refU d0.Lap h₀ r) * (K * Nr y * K))
      ((8 * (Ci * (b₂ + w))) • refU d0.Lap h₀ r) := fun f => by
    set g := K *ᵥ f with hg
    have hj : ∀ y, f ⬝ᵥ (((K * Nr y * K) * offConstInv (refU d0.Lap h₀ r) * (K * Nr y * K)) *ᵥ f) ≤
          4 * (g ⬝ᵥ ((Nr y * refU d0.Lap h₀ p.2 * Nr y) *ᵥ g)) := fun y => by
      set z := Nr y *ᵥ g with hz
      have hNT : (Nr y)ᵀ = Nr y := (hNre y).2
      have hMs : (K * Nr y * K)ᵀ = K * Nr y * K := by
        rw [transpose_mul, transpose_mul, hKT, hNT, Matrix.mul_assoc]
      have e0 : (K * Nr y * K) *ᵥ f = K *ᵥ z := by rw [hz, hg, mulVec_mulVec, mulVec_mulVec]
      have e1 := cleanDrift_dot_conj (K * Nr y * K) (offConstInv (refU d0.Lap h₀ r)) f
      have e2 := cleanDrift_dot_conj K (offConstInv (refU d0.Lap h₀ r)) z
      have e3 := cleanDrift_dot_conj (Nr y) (refU d0.Lap h₀ p.2) g
      rw [hMs, e0, ← e2, hKT] at e1
      rw [hNT] at e3
      have h1 := hsand z
      have h2 := hKhi z
      rw [cleanDrift_form_smul] at h1 h2
      rw [e1, e3, ← hz]
      linarith only [h1, h2]
    have hgLg : g ⬝ᵥ (d.Lap *ᵥ g) = f ⬝ᵥ (K *ᵥ f) := by
      have := cleanDrift_dot_conj K d.Lap f
      rw [hKT, Matrix.mul_assoc, hLK, hKP] at this
      exact this.symm
    have h1 := hNUN g
    have h2 := hKhi f
    have h3 := hUsr f
    rw [cleanDrift_form_smul] at h1 h2
    have h4 : 0 ≤ Ci * (b₂ + w) := by positivity
    have hsum : ∑ y, 4 * (g ⬝ᵥ ((Nr y * refU d0.Lap h₀ p.2 * Nr y) *ᵥ g)) =
        4 * (g ⬝ᵥ ((∑ y, Nr y * refU d0.Lap h₀ p.2 * Nr y) *ᵥ g)) := by
      rw [sum_mulVec, dotProduct_sum, Finset.mul_sum]
    rw [sum_mulVec, dotProduct_sum, cleanDrift_form_smul]
    refine (Finset.sum_le_sum fun y _ => hj y).trans ?_
    rw [hsum]
    rw [hgLg] at h1
    have h5 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 zero_le_two)) h4
    linarith only [h1, h5]
  have hbW := loewner_conj W hb
  have hWW' : W * W = offConstInv (refU d0.Lap h₀ r) := by rw [hWW, refL]
  have eL : ∑ y, W * (noiseM γ FK p y).map Complex.re * W *
      (W * (noiseM γ FK p y).map Complex.re * W) =
      Wᵀ * (∑ y, K * Nr y * K * offConstInv (refU d0.Lap h₀ r) * (K * Nr y * K)) * W := by
    rw [hWT, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hNK y, ← hWW']
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  have eR : Wᵀ * ((8 * (Ci * (b₂ + w))) • refU d0.Lap h₀ r) * W =
      (8 * (Ci * (b₂ + w))) • offConst := by
    rw [hWT, Matrix.mul_smul, Matrix.smul_mul, cleanDrift_WUW hUrT hUrP hUrdet hWT hWW']
  rw [← eL, eR] at hbW
  refine cleanDrift_le_trans hbW (cleanDrift_smul_mono cleanDrift_off_nonneg ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by rw [hC₂]; linarith only [hCw, hCan, hCf]) (by positivity)

end AndersonEdge
