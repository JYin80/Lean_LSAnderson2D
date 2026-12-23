module

public import Anderson2D.Evol.Comparison
public import Anderson2D.Evol.BranchStep
public import Anderson2D.Evol.InverseRule
public import Anderson2D.Grid.Chaos

/-!
# The node analysis of the claim after (13.7) [cl:integrals] at a state

The continued positive solution and its branch on a step ball, the derivative caps of the
field, of `Q` and of `𝒦 = 𝓛⁻¹` along the branch, their drifts and noise brackets, and the
reference bounds of `U_s`, at a state of the window.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]


/-- A successful continuation step returns a positive root of (4.2) within `ρ` of `ν₀`. -/
theorem contStep_spec {E γ ρ : ℝ} {q : (Site l → ℝ) × ℝ} {ν₀ ν : Site l → ℂ}
    (h : contStep E γ ρ q ν₀ = some ν) :
    IsPositiveRoot (respHam q.1) E (remVar γ q.2) ν ∧ ∀ x, ‖ν x - ν₀ x‖ ≤ ρ := by
  classical
  unfold contStep at h
  split_ifs at h with hex
  rw [Option.some.injEq] at h
  subst h
  exact hex.exists.choose_spec

/-- The data of §13 and of the branch at a state agree in `C`, `𝒬` and `𝔪c`; `y` and `c`
scale by `Y`. -/
theorem branchCl_scale {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p' : (Site l → ℝ) × ℝ) :
    (branchCl E γ Y ν p').C = (branchData (1 / γ) E γ ν p').C ∧
      (branchCl E γ Y ν p').Qd = (branchData (1 / γ) E γ ν p').Qd ∧
      (∀ a, (branchCl E γ Y ν p').m * (branchCl E γ Y ν p').mass a =
        (branchData (1 / γ) E γ ν p').m * (branchData (1 / γ) E γ ν p').mass a) ∧
      (∀ a, (branchCl E γ Y ν p').y a = (branchData (1 / γ) E γ ν p').y a / Y) ∧
      (∀ a, (branchCl E γ Y ν p').mass a = Y * (branchData (1 / γ) E γ ν p').mass a) := by
  have hY0 : Y ≠ 0 := hY.ne'
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hy : ∀ a, (branchCl E γ Y ν p').y a = (branchData (1 / γ) E γ ν p').y a / Y := fun a => by
    simp only [RespData.y, branchCl, clData, branchData, Complex.div_ofReal_im]
  have hs : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt hY.le
  have hs0 : Real.sqrt Y ≠ 0 := (Real.sqrt_pos.2 hY).ne'
  refine ⟨?_, ?_, fun a => ?_, hy, fun a => ?_⟩
  · ext a b
    simp only [RespData.C, of_apply, hy, Real.sqrt_div' _ hY.le]
    simp only [branchCl, clData, branchData, Matrix.smul_apply, smul_eq_mul, RespData.y]
    push_cast
    have hs' : (Real.sqrt Y : ℂ) ^ 2 = (Y : ℂ) := by
      rw [sq, ← Complex.ofReal_mul, hs]
    have hs0' : (Real.sqrt Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0
    have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY0
    field_simp
    rw [hs']
    ring
  · ext a b
    simp only [RespData.Qd, of_apply, hy]
    simp only [branchCl, clData, branchData, Matrix.smul_apply, smul_eq_mul, RespData.y]
    rw [div_div_div_cancel_right₀ hY0]
    have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY0
    push_cast
    field_simp
  · simp only [RespData.mass, RespData.h, hy]
    simp only [branchCl, clData, branchData, RespData.y]
    field_simp
  · simp only [RespData.mass, RespData.h, hy]
    simp only [branchCl, clData, branchData, RespData.y]
    field_simp

/-- The noise, drift and coefficient data of (5.12) are unit free. -/
theorem branchCl_unitFree {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p' : (Site l → ℝ) × ℝ) :
    (branchCl E γ Y ν p').Zdir = (branchData (1 / γ) E γ ν p').Zdir ∧
      (branchCl E γ Y ν p').S = (branchData (1 / γ) E γ ν p').S ∧
      (branchCl E γ Y ν p').u = (branchData (1 / γ) E γ ν p').u ∧
      (branchCl E γ Y ν p').ξ = (branchData (1 / γ) E γ ν p').ξ ∧
      (branchCl E γ Y ν p').Nxi = (branchData (1 / γ) E γ ν p').Nxi ∧
      (branchCl E γ Y ν p').B = (branchData (1 / γ) E γ ν p').B ∧
      (branchCl E γ Y ν p').v = (branchData (1 / γ) E γ ν p').v ∧
      (branchCl E γ Y ν p').Vc = (branchData (1 / γ) E γ ν p').Vc := by
  obtain ⟨hC, hQ, hM, -, -⟩ := branchCl_scale (E := E) hγ hY ν p'
  have hZ : (branchCl E γ Y ν p').Zdir = (branchData (1 / γ) E γ ν p').Zdir := by
    funext j a
    simp only [RespData.Zdir, hM]
  have hS : (branchCl E γ Y ν p').S = (branchData (1 / γ) E γ ν p').S := by
    simp only [RespData.S, hQ]
  have hu : (branchCl E γ Y ν p').u = (branchData (1 / γ) E γ ν p').u := by
    funext j
    simp only [RespData.u, hS, hQ, hZ]
  have hξ : (branchCl E γ Y ν p').ξ = (branchData (1 / γ) E γ ν p').ξ := by
    funext j
    simp only [RespData.ξ, hS, hZ]
  have hN : (branchCl E γ Y ν p').Nxi = (branchData (1 / γ) E γ ν p').Nxi := by
    funext j
    simp only [RespData.Nxi, hC, hξ]
  have hB : (branchCl E γ Y ν p').B = (branchData (1 / γ) E γ ν p').B := by
    simp only [RespData.B, hu, hC, hZ]
  have hv : (branchCl E γ Y ν p').v = (branchData (1 / γ) E γ ν p').v := by
    have hg : (branchCl E γ Y ν p').gd = (branchData (1 / γ) E γ ν p').gd := by
      funext a
      simp only [RespData.gd, hC, hB, hM]
    simp only [RespData.v, hS, hg]
  have hV : (branchCl E γ Y ν p').Vc = (branchData (1 / γ) E γ ν p').Vc := by
    simp only [RespData.Vc, hv, hB]
  exact ⟨hZ, hS, hu, hξ, hN, hB, hv, hV⟩

/-! ### Operator bounds in counting coordinates -/

/-- The triangle inequality of the counting `ℓ²` norm. -/
private theorem cn_l2_add (x y : Site l → ℂ) :
    Real.sqrt (∑ a, ‖x a + y a‖ ^ 2) ≤
      Real.sqrt (∑ a, ‖x a‖ ^ 2) + Real.sqrt (∑ a, ‖y a‖ ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 x : EuclideanSpace ℂ (Site l)) (WithLp.toLp 2 y)
  simpa [EuclideanSpace.norm_eq] using h

/-- `‖M‖ ≤ t` in the square-root form. -/
private theorem cn_op_sqrt {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (x : Site l → ℂ) :
    Real.sqrt (∑ a, ‖(M *ᵥ x) a‖ ^ 2) ≤ t * Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  rw [← Real.sqrt_sq ht, ← Real.sqrt_mul (sq_nonneg t)]
  exact Real.sqrt_le_sqrt (h x)

/-- The square-root form gives `‖M‖ ≤ t`. -/
private theorem cn_op_of_sqrt {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (_ht : 0 ≤ t)
    (h : ∀ x : Site l → ℂ,
      Real.sqrt (∑ a, ‖(M *ᵥ x) a‖ ^ 2) ≤ t * Real.sqrt (∑ a, ‖x a‖ ^ 2)) :
    OpNormLe M t := by
  intro x
  have h0 : 0 ≤ ∑ a, ‖(M *ᵥ x) a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have h1 : 0 ≤ ∑ a, ‖x a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h x) 2
  rwa [mul_pow, Real.sq_sqrt h0, Real.sq_sqrt h1] at h2

/-- A vector of zero counting norm vanishes. -/
private theorem cn_l2_eq_zero {x : Site l → ℂ} (h : Real.sqrt (∑ a, ‖x a‖ ^ 2) ≤ 0) : x = 0 := by
  have h0 : ∑ a, ‖x a‖ ^ 2 = 0 :=
    le_antisymm (Real.sqrt_eq_zero'.mp (le_antisymm h (Real.sqrt_nonneg _)))
      (Finset.sum_nonneg fun a _ => sq_nonneg _)
  funext a
  have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg ‖x b‖).mp h0 a
    (Finset.mem_univ a)
  simpa using this

/-- Perturbation of `(I − A)⁻¹` in operator norm: for `‖(I − A)⁻¹‖ ≤ a`, `‖B − A‖ ≤ t` and
`at < 1`, `I − B` is invertible with `‖(I − B)⁻¹‖ ≤ a/(1 − at)`. -/
private theorem cn_inv_perturb {A B : Matrix (Site l) (Site l) ℂ} {a t : ℝ} (ha : 0 ≤ a)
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
    have s1 := cn_op_sqrt ha hAi ((1 - A) *ᵥ x)
    rw [← e2, e1] at s1
    have s2 := cn_l2_add u w
    have s3 : Real.sqrt (∑ i, ‖w i‖ ^ 2) ≤ t * Real.sqrt (∑ i, ‖x i‖ ^ 2) :=
      cn_op_sqrt ht hBA x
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
    exact hx0 (cn_l2_eq_zero (by nlinarith [Real.sqrt_nonneg (∑ i, ‖x i‖ ^ 2)]))
  refine ⟨hunit, cn_op_of_sqrt (div_nonneg ha h1.le) fun y => ?_⟩
  have k := key ((1 - B)⁻¹ *ᵥ y)
  rw [mulVec_mulVec, mul_nonsing_inv _ hunit, one_mulVec] at k
  rw [div_mul_eq_mul_div, le_div_iff₀ h1]
  linarith

/-- An operator bound can be raised. -/
private theorem cn_op_mono {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (h : OpNormLe M s) : OpNormLe M t := by
  intro x
  refine (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun a _ => sq_nonneg _))

/-- The Hilbert operator norm is attained: `‖M‖_{2→2} ≤ opNorm M`. -/
theorem opNormLe_opNorm (M : Matrix (Site l) (Site l) ℂ) : OpNormLe M (opNorm M) := by
  set S : Set ℝ := {t : ℝ | 0 ≤ t ∧ OpNormLe M t} with hSdef
  have hS : S = Set.Ici 0 ∩
      ⋂ x : Site l → ℂ, {t : ℝ | ∑ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ t ^ 2 * ∑ a, ‖x a‖ ^ 2} := by
    ext t
    simp [hSdef, OpNormLe]
  have hcl : IsClosed S := by
    rw [hS]
    exact isClosed_Ici.inter (isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop))
  set t₀ : ℝ := ∑ a, ∑ b, ‖M a b‖ with ht₀
  have ht₀0 : 0 ≤ t₀ := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg _
  have hcard : (1 : ℝ) ≤ Fintype.card (Site l) := by
    exact_mod_cast Fintype.card_pos
  have hne : S.Nonempty := by
    refine ⟨Fintype.card (Site l) * t₀, by positivity, cn_op_of_sqrt (by positivity) fun x => ?_⟩
    set N := Real.sqrt (∑ a, ‖x a‖ ^ 2)
    have hxb : ∀ b, ‖x b‖ ≤ N := fun b =>
      Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun b => ‖x b‖ ^ 2)
        (fun b _ => sq_nonneg _) (Finset.mem_univ b))
    have hrow : ∀ a, ‖(M *ᵥ x) a‖ ≤ t₀ * N := fun a => by
      calc ‖(M *ᵥ x) a‖ ≤ ∑ b, ‖M a b‖ * ‖x b‖ := by
            simp only [mulVec, dotProduct]
            exact (norm_sum_le _ _).trans (le_of_eq (by simp))
        _ ≤ ∑ b, ‖M a b‖ * N :=
            Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hxb b) (norm_nonneg _)
        _ = (∑ b, ‖M a b‖) * N := by rw [Finset.sum_mul]
        _ ≤ t₀ * N := mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun a => ∑ b, ‖M a b‖)
              (fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg _) (Finset.mem_univ a))
            (Real.sqrt_nonneg _)
    have hsum : ∑ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ Fintype.card (Site l) * (t₀ * N) ^ 2 := by
      calc ∑ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ ∑ _a : Site l, (t₀ * N) ^ 2 :=
            Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hrow a) 2
        _ = _ := by simp
    have hN : 0 ≤ t₀ * N := mul_nonneg ht₀0 (Real.sqrt_nonneg _)
    calc Real.sqrt (∑ a, ‖(M *ᵥ x) a‖ ^ 2)
        ≤ Real.sqrt (Fintype.card (Site l) * (t₀ * N) ^ 2) := Real.sqrt_le_sqrt hsum
      _ ≤ Real.sqrt ((Fintype.card (Site l) * (t₀ * N)) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          have e : (Fintype.card (Site l) * (t₀ * N) : ℝ) ^ 2 -
              Fintype.card (Site l) * (t₀ * N) ^ 2 =
              (Fintype.card (Site l) - 1) * (Fintype.card (Site l) * (t₀ * N) ^ 2) := by ring
          have := mul_nonneg (sub_nonneg.mpr hcard)
            (mul_nonneg (by positivity : (0 : ℝ) ≤ Fintype.card (Site l)) (sq_nonneg (t₀ * N)))
          linarith
      _ = Fintype.card (Site l) * t₀ * N := by
          rw [Real.sqrt_sq (by positivity)]; ring
  have hbdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
  exact (hcl.csInf_mem hne hbdd).2

/-! ### The projections `Π`, `Π₀` and the quadratic form order -/

private theorem cn_card_ne : (Fintype.card (Site l) : ℝ) ≠ 0 := by
  simp [Fintype.card_prod, ZMod.card, NeZero.ne l]

private theorem cn_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

private theorem cn_PP : (constProj : Matrix (Site l) (Site l) ℝ) * constProj = constProj := by
  have hN := cn_card_ne (l := l)
  ext a b
  simp only [constProj, Matrix.mul_apply, of_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp

private theorem cn_PT : (constProj : Matrix (Site l) (Site l) ℝ)ᵀ = constProj := by
  ext a b; rfl

private theorem cn_offT : (offConst : Matrix (Site l) (Site l) ℝ)ᵀ = offConst := by
  rw [offConst, transpose_sub, transpose_one, cn_PT]

private theorem cn_offP : (offConst : Matrix (Site l) (Site l) ℝ) * constProj = 0 := by
  rw [offConst, Matrix.sub_mul, Matrix.one_mul, cn_PP, sub_self]

private theorem cn_offoff : (offConst : Matrix (Site l) (Site l) ℝ) * offConst = offConst := by
  rw [offConst, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, cn_PP]
  abel

private theorem cn_PX {X : Matrix (Site l) (Site l) ℝ} (hX : Xᵀ = X) (hXP : X * constProj = 0) :
    constProj * X = 0 := by
  have h := congrArg transpose hXP
  rwa [transpose_mul, cn_PT, hX, transpose_zero] at h

/-- The inverse on the range of `Π₀` of a symmetric `X` killing constants, with `X + Π`
invertible. -/
private theorem cn_K {X : Matrix (Site l) (Site l) ℝ} (hX : Xᵀ = X) (hXP : X * constProj = 0)
    (hdet : IsUnit (X + constProj).det) :
    (X + constProj)⁻¹ = offConstInv X + constProj ∧
      offConstInv X * constProj = 0 ∧ constProj * offConstInv X = 0 ∧
      X * offConstInv X = offConst ∧ offConstInv X * X = offConst ∧
      (offConstInv X)ᵀ = offConstInv X := by
  have hPX := cn_PX hX hXP
  set Y := (X + constProj)⁻¹ with hY
  have h1 : Y * (X + constProj) = 1 := nonsing_inv_mul _ hdet
  have h2 : (X + constProj) * Y = 1 := mul_nonsing_inv _ hdet
  have hYP : Y * constProj = constProj := by
    have e : (X + constProj) * constProj = constProj := by
      rw [Matrix.add_mul, hXP, zero_add, cn_PP]
    calc Y * constProj = Y * ((X + constProj) * constProj) := by rw [e]
      _ = constProj := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hPY : constProj * Y = constProj := by
    have e : constProj * (X + constProj) = constProj := by
      rw [Matrix.mul_add, hPX, zero_add, cn_PP]
    calc constProj * Y = (constProj * (X + constProj)) * Y := by rw [e]
      _ = constProj := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]
  have hXY : X * Y = 1 - constProj := by
    rw [Matrix.add_mul, hPY] at h2; rw [← h2]; abel
  have hYX : Y * X = 1 - constProj := by
    rw [Matrix.mul_add, hYP] at h1; rw [← h1]; abel
  refine ⟨by rw [offConstInv, ← hY]; abel, ?_, ?_, ?_, ?_, ?_⟩
  · rw [offConstInv, ← hY, Matrix.sub_mul, hYP, cn_PP, sub_self]
  · rw [offConstInv, ← hY, Matrix.mul_sub, hPY, cn_PP, sub_self]
  · rw [offConstInv, ← hY, Matrix.mul_sub, hXY, hXP, sub_zero, offConst]
  · rw [offConstInv, ← hY, Matrix.sub_mul, hYX, hPX, sub_zero, offConst]
  · unfold offConstInv
    rw [transpose_sub, transpose_nonsing_inv, transpose_add, hX, cn_PT]

/-- `offConstInv X = Y` once `(X + Π)(Y + Π) = I`. -/
private theorem cn_offInv_eq {X Y : Matrix (Site l) (Site l) ℝ}
    (h : (X + constProj) * (Y + constProj) = 1) : offConstInv X = Y := by
  rw [offConstInv, Matrix.inv_eq_right_inv h, add_sub_cancel_right]

/-- `offConstInv (tX) = t⁻¹ offConstInv X` for `t ≠ 0`. -/
private theorem cn_offInv_smul {X : Matrix (Site l) (Site l) ℝ} (hX : Xᵀ = X)
    (hXP : X * constProj = 0) (hdet : IsUnit (X + constProj).det) {t : ℝ} (ht : t ≠ 0) :
    offConstInv (t • X) = t⁻¹ • offConstInv X ∧ IsUnit (t • X + constProj).det := by
  obtain ⟨-, hKP, hPK, hXK, -, -⟩ := cn_K hX hXP hdet
  have hPX := cn_PX hX hXP
  have h : (t • X + constProj) * (t⁻¹ • offConstInv X + constProj) = 1 := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.smul_mul, hXK, hXP, hPK, cn_PP, smul_smul, mul_inv_cancel₀ ht,
      one_smul, smul_zero, smul_zero, add_zero, zero_add, offConst, sub_add_cancel]
  exact ⟨cn_offInv_eq h, Matrix.isUnit_det_of_right_inverse h⟩

/-- `offConstInv` is an involution on symmetric matrices killing constants with `X + Π`
invertible. -/
private theorem cn_offInv_offInv {X : Matrix (Site l) (Site l) ℝ} (hX : Xᵀ = X)
    (hXP : X * constProj = 0) (hdet : IsUnit (X + constProj).det) :
    offConstInv (offConstInv X) = X ∧ IsUnit (offConstInv X + constProj).det := by
  obtain ⟨-, hKP, hPK, -, hKX, -⟩ := cn_K hX hXP hdet
  have hPX := cn_PX hX hXP
  have h : (offConstInv X + constProj) * (X + constProj) = 1 := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hKX, hKP, hPX, cn_PP, add_zero, zero_add,
      offConst, sub_add_cancel]
  exact ⟨cn_offInv_eq h, Matrix.isUnit_det_of_right_inverse h⟩

/-- `Π₀` is its own inverse on its range. -/
private theorem cn_offInv_off : offConstInv (offConst : Matrix (Site l) (Site l) ℝ) = offConst :=
  cn_offInv_eq (by rw [offConst, sub_add_cancel, Matrix.one_mul])

/-- `u·(Mv) = v·(Mu)` for symmetric `M`. -/
private theorem cn_dot_symm {M : Matrix (Site l) (Site l) ℝ} (hM : Mᵀ = M) (u v : Site l → ℝ) :
    v ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ (M *ᵥ v) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]

/-- `f·(SᵀMS f) = (Sf)·(M(Sf))`. -/
private theorem cn_dot_conj (S M : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ) :
    f ⬝ᵥ ((Sᵀ * M * S) *ᵥ f) = (S *ᵥ f) ⬝ᵥ (M *ᵥ (S *ᵥ f)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- Cauchy–Schwarz for a symmetric positive semidefinite form. -/
private theorem cn_cs {A : Matrix (Site l) (Site l) ℝ} (hA : Aᵀ = A) (hA0 : LoewnerLe 0 A)
    (u v : Site l → ℝ) :
    (u ⬝ᵥ (A *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ (A *ᵥ u)) * (v ⬝ᵥ (A *ᵥ v)) := by
  set a := u ⬝ᵥ (A *ᵥ u)
  set b := u ⬝ᵥ (A *ᵥ v)
  set c := v ⬝ᵥ (A *ᵥ v)
  have hvu : v ⬝ᵥ (A *ᵥ u) = b := cn_dot_symm hA u v
  have key : ∀ s t : ℝ, 0 ≤ s ^ 2 * a + 2 * s * t * b + t ^ 2 * c := fun s t => by
    have h := hA0 (s • u + t • v)
    simp only [Matrix.zero_mulVec, dotProduct_zero, mulVec_add, mulVec_smul, dotProduct_add,
      add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, hvu] at h
    nlinarith [h]
  have ha : 0 ≤ a := by nlinarith [key 1 0]
  have hc : 0 ≤ c := by nlinarith [key 0 1]
  rcases ha.lt_or_eq with ha | ha
  · nlinarith [key b (-a)]
  rcases hc.lt_or_eq with hc | hc
  · nlinarith [key c (-b)]
  · nlinarith [key 1 (-b)]

/-- A null vector of a symmetric positive semidefinite form is in its kernel. -/
private theorem cn_null {A : Matrix (Site l) (Site l) ℝ} (hA : Aᵀ = A) (hA0 : LoewnerLe 0 A)
    (u : Site l → ℝ) (hu : u ⬝ᵥ (A *ᵥ u) = 0) : A *ᵥ u = 0 := by
  have h := cn_cs hA hA0 (A *ᵥ u) u
  rw [cn_dot_symm hA, hu, mul_zero] at h
  have h0 : (A *ᵥ u) ⬝ᵥ (A *ᵥ u) = 0 := by
    have : u ⬝ᵥ (A *ᵥ (A *ᵥ u)) = (A *ᵥ u) ⬝ᵥ (A *ᵥ u) := by
      rw [cn_dot_symm hA]
    nlinarith [sq_nonneg (u ⬝ᵥ (A *ᵥ (A *ᵥ u)))]
  exact dotProduct_self_eq_zero.mp h0

/-- For `A ≼ B` with `A` symmetric, `A ≽ 0` killing constants and `A + Π` invertible, and `B`
symmetric killing constants, `B + Π` is invertible. -/
private theorem cn_det_of_le {A B : Matrix (Site l) (Site l) ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B)
    (hA0 : LoewnerLe 0 A) (_hAPi : A * constProj = 0) (hBPi : B * constProj = 0)
    (hAdet : IsUnit (A + constProj).det) (hAB : LoewnerLe A B) :
    IsUnit (B + constProj).det := by
  have hPB := cn_PX hB hBPi
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hPx : constProj *ᵥ x = 0 := by
    have h := congrArg (constProj *ᵥ ·) hx
    simp only [mulVec_mulVec, Matrix.mul_add, hPB, cn_PP, zero_add, mulVec_zero] at h
    exact h
  have hBx : B *ᵥ x = 0 := by
    rw [add_mulVec, hPx, add_zero] at hx; exact hx
  have hAx0 : x ⬝ᵥ (A *ᵥ x) = 0 :=
    le_antisymm (by simpa [hBx] using hAB x) (by simpa using hA0 x)
  have hAx : A *ᵥ x = 0 := cn_null hA hA0 x hAx0
  have hAPx : (A + constProj) *ᵥ x = 0 := by rw [add_mulVec, hAx, hPx, add_zero]
  exact hAdet.ne_zero (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hx0, hAPx⟩)

/-- The form of `Π₀`: `f·Π₀f = (Π₀f)·(Π₀f)`. -/
private theorem cn_off_form (f : Site l → ℝ) :
    f ⬝ᵥ (offConst *ᵥ f) = (offConst *ᵥ f) ⬝ᵥ (offConst *ᵥ f) := by
  have h := cn_dot_conj offConst 1 f
  rw [cn_offT, Matrix.mul_one, cn_offoff, Matrix.one_mulVec] at h
  exact h

private theorem cn_dot_self_nonneg (v : Site l → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem cn_off_nonneg : LoewnerLe 0 (offConst : Matrix (Site l) (Site l) ℝ) := by
  intro f
  rw [Matrix.zero_mulVec, dotProduct_zero, cn_off_form]
  exact cn_dot_self_nonneg _

private theorem cn_off_le_one : LoewnerLe (offConst : Matrix (Site l) (Site l) ℝ) 1 := by
  intro f
  have h := cn_off_form f
  have h2 : f ⬝ᵥ (1 *ᵥ f) = (offConst *ᵥ f) ⬝ᵥ (offConst *ᵥ f) +
      (constProj *ᵥ f) ⬝ᵥ (constProj *ᵥ f) := by
    have e : (1 : Matrix (Site l) (Site l) ℝ) = offConst + constProj := by
      rw [offConst, sub_add_cancel]
    have hc := cn_dot_conj constProj 1 f
    rw [cn_PT, Matrix.mul_one, cn_PP, Matrix.one_mulVec] at hc
    rw [e, add_mulVec, dotProduct_add, ← h, ← hc]
  rw [h2, ← h]
  linarith [cn_dot_self_nonneg (constProj *ᵥ f)]

private theorem cn_le_trans {A B C : Matrix (Site l) (Site l) ℝ} (h1 : LoewnerLe A B)
    (h2 : LoewnerLe B C) : LoewnerLe A C := fun f => (h1 f).trans (h2 f)

/-- The form of `tA`. -/
private theorem cn_form_smul (t : ℝ) (A : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ) :
    f ⬝ᵥ ((t • A) *ᵥ f) = t * (f ⬝ᵥ (A *ᵥ f)) := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- The form of `A + B`. -/
private theorem cn_form_add (A B : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ) :
    f ⬝ᵥ ((A + B) *ᵥ f) = f ⬝ᵥ (A *ᵥ f) + f ⬝ᵥ (B *ᵥ f) := by
  rw [add_mulVec, dotProduct_add]

/-- The form of `A − B`. -/
private theorem cn_form_sub (A B : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ) :
    f ⬝ᵥ ((A - B) *ᵥ f) = f ⬝ᵥ (A *ᵥ f) - f ⬝ᵥ (B *ᵥ f) := by
  rw [sub_mulVec, dotProduct_sub]

/-- Scaling a nonnegative form. -/
private theorem cn_smul_mono {A : Matrix (Site l) (Site l) ℝ} (hA : LoewnerLe 0 A) {s t : ℝ}
    (hst : s ≤ t) : LoewnerLe (s • A) (t • A) := by
  intro f
  have h := hA f
  rw [Matrix.zero_mulVec, dotProduct_zero] at h
  rw [cn_form_smul, cn_form_smul]
  exact mul_le_mul_of_nonneg_right hst h

private theorem cn_smul_le {A B : Matrix (Site l) (Site l) ℝ} (h : LoewnerLe A B) {t : ℝ}
    (ht : 0 ≤ t) : LoewnerLe (t • A) (t • B) := by
  intro f
  rw [cn_form_smul, cn_form_smul]
  exact mul_le_mul_of_nonneg_left (h f) ht

/-! ### Circulant forms on the torus -/

private theorem cn_phase_add (k x y : Site l) :
    phase l k (x + y) = phase l k x * phase l k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

private theorem cn_phase_neg (k x : Site l) :
    phase l k (-x) = starRingEnd ℂ (phase l k x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, AddChar.map_neg_eq_conj, map_mul]

private theorem cn_phase_negk (k x : Site l) : phase l (-k) x = phase l k (-x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, neg_mul]

private theorem cn_phase_comm (k x : Site l) : phase l k x = phase l x k := by
  simp only [phase, mul_comm]

private theorem cn_phase_zero (x : Site l) : phase l 0 x = 1 := by
  simp [phase]

private theorem cn_ker_sub (σ : Site l → ℝ) (a b : Site l) :
    inverse_ker σ (a - b) =
      ((l : ℂ) ^ 2)⁻¹ * ∑ k, (σ k : ℂ) * (phase l k a * starRingEnd ℂ (phase l k b)) := by
  simp only [inverse_ker, sub_eq_add_neg, cn_phase_add, cn_phase_neg]

private theorem cn_ker_neg (σ : Site l → ℝ) (x : Site l) :
    inverse_ker σ (-x) = starRingEnd ℂ (inverse_ker σ x) := by
  simp only [inverse_ker, map_mul, map_sum, map_inv₀, map_pow, map_natCast, Complex.conj_ofReal,
    cn_phase_neg]

private theorem cn_circ_one : inverse_circ (fun _ : Site l => (1 : ℝ)) = 1 := by
  ext a b
  have hL : ((l : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  simp only [inverse_circ, inverse_ker, of_apply, Complex.ofReal_one, one_mul]
  rw [show (∑ k : Site l, phase l k (a - b)) = ∑ k, phase l (a - b) k from
    Finset.sum_congr rfl fun k _ => cn_phase_comm _ _, phase_sum]
  by_cases h : a = b
  · subst h
    simp [hL]
  · rw [ite_eq_right (sub_ne_zero.mpr h), one_apply_ne h]
    simp

omit [NeZero l] in
private theorem cn_Nc : ((l : ℂ) ^ 2)⁻¹ = ((((l : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
  push_cast
  rfl

private theorem cn_constProj :
    (constProj : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 1 else 0) := by
  ext a b
  simp only [constProj, inverse_circ, inverse_ker, of_apply]
  rw [Finset.sum_eq_single (0 : Site l) (fun k _ hk => by simp [hk]) (by simp), cn_card,
    cn_Nc]
  simp only [↓reduceIte, cn_phase_zero, Complex.ofReal_one, mul_one,
    Complex.ofReal_re]

private theorem cn_circ_add (σ τ : Site l → ℝ) :
    inverse_circ (σ + τ) = inverse_circ σ + inverse_circ τ := by
  ext a b
  rw [Matrix.add_apply]
  simp only [inverse_circ, inverse_ker, of_apply, Pi.add_apply, Complex.ofReal_add,
    add_mul, Finset.sum_add_distrib, mul_add, Complex.add_re]

private theorem cn_circ_smul (c : ℝ) (σ : Site l → ℝ) :
    inverse_circ (c • σ) = c • inverse_circ σ := by
  ext a b
  rw [Matrix.smul_apply, smul_eq_mul]
  simp only [inverse_circ, inverse_ker, of_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_mul]
  rw [show (∑ k, (c : ℂ) * (σ k : ℂ) * phase l k (a - b)) =
      (c : ℂ) * ∑ k, (σ k : ℂ) * phase l k (a - b) by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring]
  rw [mul_left_comm, Complex.re_ofReal_mul]

private theorem cn_circ_sub (σ τ : Site l → ℝ) :
    inverse_circ (σ - τ) = inverse_circ σ - inverse_circ τ := by
  have h := cn_circ_add (σ - τ) τ
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

private theorem cn_circ_transpose (σ : Site l → ℝ) : (inverse_circ σ)ᵀ = inverse_circ σ := by
  ext a b
  simp only [transpose_apply, inverse_circ, of_apply]
  rw [← neg_sub, cn_ker_neg, Complex.conj_re]

private theorem cn_offConst :
    (offConst : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 0 else 1) := by
  rw [offConst, cn_constProj, ← cn_circ_one, ← cn_circ_sub]
  congr 1
  funext k
  by_cases hk : k = 0 <;> simp [hk]

private theorem cn_sum3 (F : Site l → Site l → Site l → ℂ) :
    ∑ k, ∑ a, ∑ b, F k a b = ∑ a, ∑ b, ∑ k, F k a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- The quadratic form of a circulant: `f·(Cf) = (l²)⁻¹ Σ_k σ_k |f̂_k|²`. -/
private theorem cn_quad (σ f : Site l → ℝ) :
    f ⬝ᵥ (inverse_circ σ *ᵥ f) =
      ((l : ℝ) ^ 2)⁻¹ * ∑ k, σ k * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have hS : ∑ k, (σ k : ℂ) * ((∑ a, (f a : ℂ) * phase l k a) *
      starRingEnd ℂ (∑ b, (f b : ℂ) * phase l k b)) =
      (l : ℂ) ^ 2 * ∑ a, ∑ b, (f a : ℂ) * inverse_ker σ (a - b) * f b := by
    simp only [map_sum, map_mul, Complex.conj_ofReal]
    simp only [Finset.sum_mul_sum]
    simp only [Finset.mul_sum, cn_ker_sub, Finset.sum_mul]
    rw [cn_sum3]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun k _ => ?_
    field_simp
  have hre := congrArg Complex.re hS
  simp only [Complex.mul_conj', Complex.re_sum] at hre
  have e1 : ∀ k, ((σ k : ℂ) * ((‖∑ x, (f x : ℂ) * phase l k x‖ : ℂ) ^ 2)).re =
      σ k * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := fun k => by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [e1] at hre
  have e2 : ((l : ℂ) ^ 2 * ∑ a, ∑ b, (f a : ℂ) * inverse_ker σ (a - b) * f b).re =
      (l : ℝ) ^ 2 * (f ⬝ᵥ (inverse_circ σ *ᵥ f)) := by
    rw [show ((l : ℂ) ^ 2) = (((l : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    congr 1
    simp only [Complex.re_sum, dotProduct, mulVec, inverse_circ, of_apply, Finset.mul_sum,
      Complex.re_mul_ofReal, Complex.re_ofReal_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [e2] at hre
  rw [hre]
  have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

private theorem cn_F_neg (z : ℂ) (x : Site l) : freeKernel l z 0 (-x) = freeKernel l z 0 x := by
  simp only [freeKernel, of_apply, zero_sub, neg_neg]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by simp [cn_phase_negk, dispersion_neg]

private theorem cn_F_apply (z : ℂ) (a b : Site l) :
    freeKernel l z a b = freeKernel l z 0 (a - b) := by
  rw [← cn_F_neg z (a - b)]
  simp [freeKernel]

private theorem cn_Phat_real (γ : ℝ) (z : ℂ) (k : Site l) :
    (((freePhat l γ z k).re : ℝ) : ℂ) = freePhat l γ z k := by
  apply Complex.conj_eq_iff_re.mp
  simp only [freePhat, map_sum, map_mul, Complex.conj_ofReal, ← cn_phase_neg]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun x => by simp [cn_F_neg]

private theorem cn_Phat_inv (γ : ℝ) (z : ℂ) (y : Site l) :
    ((l : ℂ) ^ 2)⁻¹ * ∑ k, freePhat l γ z k * phase l k y =
      ((γ * ‖freeKernel l z 0 y‖ ^ 2 : ℝ) : ℂ) := by
  have hL : ((l : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  simp only [freePhat, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e : ∀ x : Site l, ∑ k, ((γ * ‖freeKernel l z 0 x‖ ^ 2 : ℝ) : ℂ) * phase l k x *
      phase l k y = ((γ * ‖freeKernel l z 0 x‖ ^ 2 : ℝ) : ℂ) *
        (if x + y = 0 then (l : ℂ) ^ 2 else 0) := by
    intro x
    rw [← phase_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, ← cn_phase_add, cn_phase_comm]
  simp only [e]
  rw [Finset.sum_eq_single (-y) (fun x _ hx => by
    rw [ite_eq_right (fun h => hx (eq_neg_of_add_eq_zero_left h)), mul_zero]) (by simp)]
  rw [ite_eq_left (neg_add_cancel y), cn_F_neg]
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

private theorem cn_circ_Phat (γ : ℝ) (z : ℂ) (a b : Site l) :
    inverse_circ (fun k => (freePhat l γ z k).re) a b = γ * ‖freeKernel l z a b‖ ^ 2 := by
  simp only [inverse_circ, inverse_ker, of_apply, cn_Phat_real, cn_Phat_inv, Complex.ofReal_re]
  rw [cn_F_apply z a b]


/-- The free data: `y ≡ 1`, `c = c₀`, `K = 1/(γY)`, and `𝓛₀` is the circulant of `c₀a₀`. -/
private theorem cn_free (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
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
  have hzim : z.im = γ * Y := by simp [hz, hYdef]
  have hpen : fieldPencil (respHam ((0, 0) : (Site l → ℝ) × ℝ).1) E (remVar γ (0, 0).2)
      (fun _ => m) = hopping l - z • (1 : Matrix (Site l) (Site l) ℂ) := by
    simp only [fieldPencil, respHam, remVar, Real.exp_neg, Real.exp_zero, inv_one, mul_one]
    ext a b
    by_cases h : a = b
    · subst h; simp [hz]; ring
    · simp [h, hz]
  have hinv : (fieldPencil (respHam ((0, 0) : (Site l → ℝ) × ℝ).1) E (remVar γ (0, 0).2)
      (fun _ => m))⁻¹ = freeKernel l z := by
    rw [hpen]
    exact Matrix.inv_eq_right_inv (hopping_sub_smul_mul_freeKernel z (by rw [hzim]; positivity))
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
  rw [hsplit, cn_circ_smul, cn_circ_sub, cn_circ_one]
  ext a b
  rw [Matrix.smul_apply, Matrix.sub_apply, cn_circ_Phat, RespData.Lap, Matrix.sub_apply,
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


private theorem cn_cd_eq (j : ZMod l) :
    j = ((cyclicDist j 0 : ℕ) : ZMod l) ∨ j = -((cyclicDist j 0 : ℕ) : ZMod l) := by
  unfold cyclicDist
  rcases le_total (j - 0).val (0 - j).val with h | h
  · left
    rw [min_eq_left h, sub_zero, ZMod.natCast_zmod_val]
  · right
    rw [min_eq_right h, zero_sub, ZMod.natCast_zmod_val, neg_neg]

private theorem cn_cd_zero (j : ZMod l) (h : cyclicDist j 0 = 0) : j = 0 := by
  rcases cn_cd_eq j with e | e <;> rw [e, h] <;> simp

/-- The Ward identity at the root: `P̂₀(0) = γΣ_x|F_0x|² = 1`. -/
private theorem cn_Phat_zero (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
    (freePhat l γ (E + γ * m) 0).re = 1 := by
  have hz : 0 < ((E : ℂ) + γ * m).im := hm.1
  have hW := freeKernel_ward (L := l) ((E : ℂ) + γ * m) 0
  rw [freeKernel_diag, ← hm.2] at hW
  have hzim : ((E : ℂ) + γ * m).im = γ * m.im := by simp
  have hsym : ∀ x : Site l, freeKernel l ((E : ℂ) + γ * m) x 0 =
      freeKernel l ((E : ℂ) + γ * m) 0 x := fun x => by
    rw [cn_F_apply, sub_zero]
  simp only [hsym] at hW
  simp only [freePhat, cn_phase_zero, mul_one, Complex.re_sum, Complex.ofReal_re]
  rw [← Finset.mul_sum]
  rw [hzim] at hW hz
  have hY : 0 < m.im := pos_of_mul_pos_right hz hγ.le
  field_simp
  nlinarith [hW]

/-- Circulant forms are monotone in the symbol. -/
private theorem cn_quad_mono (σ τ : Site l → ℝ) (h : ∀ k, σ k ≤ τ k) (f : Site l → ℝ) :
    f ⬝ᵥ (inverse_circ σ *ᵥ f) ≤ f ⬝ᵥ (inverse_circ τ *ᵥ f) := by
  rw [cn_quad, cn_quad]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
  exact mul_le_mul_of_nonneg_right (h k) (sq_nonneg _)

/-- A circulant with nonnegative symbol is positive semidefinite. -/
private theorem cn_quad_nonneg (σ : Site l → ℝ) (h : ∀ k, 0 ≤ σ k) (f : Site l → ℝ) :
    0 ≤ f ⬝ᵥ (inverse_circ σ *ᵥ f) := by
  rw [cn_quad]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => mul_nonneg (h k) (sq_nonneg _))

/-- A nonzero frequency has `|ξ| ≥ 2π/l`. -/
private theorem cn_freqNorm_ge (k : Site l) (hk : k ≠ 0) : 2 * Real.pi / l ≤ freqNorm l k := by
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
    exact hk (Prod.ext (cn_cd_zero _ h1) (cn_cd_zero _ h2))
  have hs : 1 ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hq
  have := Real.pi_pos
  calc 2 * Real.pi / l = 2 * Real.pi / l * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

/-- The free root in the window: `1 ≤ Y`, `Y ≤ 3√𝔪`, `|Re m| ≤ 1/2`. -/
private theorem cn_Ywin (aE : ℝ) (haE : 0 < aE) : ∃ 𝔪₀ : ℝ, 1 ≤ 𝔪₀ ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ,
    FreeRoot l E (1 / 𝔪) m → 1 ≤ m.im ∧ m.im ≤ 3 * Real.sqrt 𝔪 ∧ |m.re| ≤ 1 / 2 := by
  obtain ⟨𝔪₁, h₁⟩ := freeRoot_central aE haE (1 / 2) (by norm_num)
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  set a' := min aE 1 with ha'
  have ha'0 : 0 < a' := lt_min haE one_pos
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop (4 * Real.pi / a')
  obtain ⟨𝔪₂, h₂⟩ := Filter.eventually_atTop.mp hlog
  refine ⟨max (max 𝔪₁ 𝔪₂) 16, le_trans (by norm_num) (le_max_right _ _),
    fun 𝔪 h𝔪 l _ hl E hE m hm => ?_⟩
  have h𝔪16 : 16 ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hc := (h₁ 𝔪 ((le_max_left _ _).trans ((le_max_left _ _).trans h𝔪)) l hl E hE).2 m hm
  have hlog2 := h₂ 𝔪 ((le_max_right _ _).trans ((le_max_left _ _).trans h𝔪))
  obtain ⟨-, hc2, hc3, -⟩ := hc
  set h := freeHeight E (1 / 𝔪) with hh
  have hpos : 0 < |E| + 1 / 𝔪 := by positivity
  have hup : h ≤ Real.log 16 + Real.log 𝔪 := by
    rw [hh, freeHeight, ← Real.log_mul (by norm_num) h𝔪0.ne']
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hpos]
    have : 1 ≤ 𝔪 * (|E| + 1 / 𝔪) := by
      rw [mul_add, mul_one_div_cancel h𝔪0.ne']
      nlinarith [abs_nonneg E]
    nlinarith
  have hlow : Real.log 8 + a' * Real.log 𝔪 ≤ h := by
    have e1 : |E| ≤ 𝔪 ^ (-a') :=
      hE.trans (Real.rpow_le_rpow_of_exponent_le h𝔪1 (neg_le_neg (min_le_left _ _)))
    have e2 : 1 / 𝔪 ≤ 𝔪 ^ (-a') := by
      rw [Real.rpow_neg h𝔪0.le, one_div]
      apply inv_anti₀ (Real.rpow_pos_of_pos h𝔪0 _)
      calc 𝔪 ^ a' ≤ 𝔪 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h𝔪1 (min_le_right _ _)
        _ = 𝔪 := Real.rpow_one 𝔪
    have hp : 0 < 𝔪 ^ a' := Real.rpow_pos_of_pos h𝔪0 _
    have e3 : 8 * 𝔪 ^ a' ≤ 16 / (|E| + 1 / 𝔪) := by
      rw [le_div_iff₀ hpos]
      have : 𝔪 ^ a' * 𝔪 ^ (-a') = 1 := by
        rw [← Real.rpow_add h𝔪0, add_neg_cancel, Real.rpow_zero]
      nlinarith
    rw [hh, freeHeight]
    calc Real.log 8 + a' * Real.log 𝔪 = Real.log (8 * 𝔪 ^ a') := by
          rw [Real.log_mul (by norm_num) hp.ne', Real.log_rpow h𝔪0]
      _ ≤ _ := Real.log_le_log (by positivity) e3
  have hl8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hlm : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hl16 : Real.log 16 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 / 6 by norm_num)
    have e : Real.log 16 = Real.log (16 / 6) + Real.log 6 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 / 4 by norm_num)
    have e2 : Real.log 6 = Real.log (6 / 4) + Real.log 4 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
    have e3 : Real.log 4 = Real.log (4 / 3) + Real.log 3 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    have e4 : Real.log 3 = Real.log (3 / 2) + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hsq : Real.log 𝔪 ≤ 2 * Real.sqrt 𝔪 := by
    have := Real.log_le_rpow_div h𝔪0.le (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [Real.sqrt_eq_rpow]
    linarith
  have hs4 : 4 ≤ Real.sqrt 𝔪 := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h𝔪16
  rw [abs_le] at hc2 hc3
  have hY1 : 1 ≤ m.im := by
    have : 4 * Real.pi / a' * a' ≤ Real.log 𝔪 * a' := mul_le_mul_of_nonneg_right hlog2 ha'0.le
    rw [div_mul_cancel₀ _ ha'0.ne'] at this
    nlinarith
  refine ⟨hY1, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hpi3.le (show 0 ≤ m.im by linarith)]
  · have e : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).re - E = m.re / 𝔪 := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]; ring
    rw [e] at hc3
    rw [abs_le]
    obtain ⟨c1, c2⟩ := hc3
    constructor
    · have := (le_div_iff₀ h𝔪0).mp (by linarith : -(1 / 𝔪 / 2) ≤ m.re / 𝔪)
      have e2 : -(1 / 𝔪 / 2) * 𝔪 = -(1 / 2) := by field_simp
      linarith
    · have := (div_le_iff₀ h𝔪0).mp (by linarith : m.re / 𝔪 ≤ 1 / 𝔪 / 2)
      have e2 : 1 / 𝔪 / 2 * 𝔪 = 1 / 2 := by field_simp
      linarith

/-- `Π₀ ≼ U_s ≼ (λ⁻¹ + c₀⁻¹(e^s − 1))I` for `U_s` of (13.1) when `𝓛₀` is the circulant of a
symbol vanishing at `0` with values in `[λ, 1]` elsewhere and `𝓛₀ + Π` is invertible. -/
private theorem cn_refU_ops (σ : Site l → ℝ) (L₀ : Matrix (Site l) (Site l) ℝ)
    (hL0c : L₀ = inverse_circ σ) (h0 : σ 0 = 0) {lam : ℝ} (hlam0 : 0 < lam)
    (hσ : ∀ k, k ≠ 0 → lam ≤ σ k ∧ σ k ≤ 1) (hLdet : IsUnit (L₀ + constProj).det)
    {c₀ s : ℝ} (hc0 : 0 < c₀) (hs : 0 ≤ s) :
    LoewnerLe offConst (refU L₀ c₀ s) ∧
      ∀ f : Site l → ℝ, f ⬝ᵥ (refU L₀ c₀ s *ᵥ f) ≤
        (lam⁻¹ + c₀⁻¹ * (Real.exp s - 1)) * (f ⬝ᵥ (1 *ᵥ f)) := by
  have hP0c : (offConst : Matrix (Site l) (Site l) ℝ) =
      inverse_circ (fun k => if k = 0 then 0 else 1) := cn_offConst
  have hsymb0 : ∀ k, 0 ≤ σ k := fun k => by
    by_cases hk : k = 0
    · rw [hk, h0]
    · exact hlam0.le.trans (hσ k hk).1
  have hLT : L₀ᵀ = L₀ := by rw [hL0c]; exact cn_circ_transpose _
  have hL0 : LoewnerLe 0 L₀ := fun f => by
    rw [Matrix.zero_mulVec, dotProduct_zero, hL0c]
    exact cn_quad_nonneg _ hsymb0 f
  have hL1 : L₀ *ᵥ (fun _ => (1 : ℝ)) = 0 := by
    refine cn_null hLT hL0 _ ?_
    rw [hL0c, cn_quad]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
    by_cases hk : k = 0
    · rw [hk, h0, zero_mul]
    · have : ∑ x : Site l, ((1 : ℝ) : ℂ) * phase l k x = 0 := by
        simp only [Complex.ofReal_one, one_mul, phase_sum, hk, ite_false]
      rw [this, norm_zero]; ring
  have hLP : L₀ * constProj = 0 := by
    ext a b
    have h := congrFun hL1 a
    simp only [mulVec, dotProduct, mul_one, Pi.zero_apply] at h
    simp only [Matrix.mul_apply, constProj, of_apply, Matrix.zero_apply, ← Finset.sum_mul, h,
      zero_mul]
  have hlow : LoewnerLe L₀ offConst := fun f => by
    rw [hL0c, hP0c]
    refine cn_quad_mono _ _ (fun k => ?_) f
    by_cases hk : k = 0
    · simp [hk, h0]
    · simp only [hk, ite_false]
      exact (hσ k hk).2
  have h1 := loewner_offConstInv_anti hLT cn_offT hL0 hLP cn_offP hLdet hlow
  rw [cn_offInv_off] at h1
  have hoffdet : IsUnit ((offConst : Matrix (Site l) (Site l) ℝ) + constProj).det := by
    rw [offConst, sub_add_cancel, det_one]; exact isUnit_one
  obtain ⟨hsm, hsmdet⟩ := cn_offInv_smul cn_offT cn_offP hoffdet hlam0.ne'
  have hupL : LoewnerLe (lam • offConst) L₀ := fun f => by
    rw [hL0c, hP0c, ← cn_circ_smul]
    refine cn_quad_mono _ _ (fun k => ?_) f
    by_cases hk : k = 0
    · simp [hk, h0]
    · simp only [Pi.smul_apply, hk, ite_false, smul_eq_mul, mul_one]
      exact (hσ k hk).1
  have h2 := loewner_offConstInv_anti (A := lam • offConst) (B := L₀)
    (by rw [transpose_smul, cn_offT]) hLT
    (by simpa using cn_smul_le cn_off_nonneg hlam0.le) (by rw [Matrix.smul_mul, cn_offP, smul_zero])
    hLP hsmdet hupL
  rw [hsm, cn_offInv_off] at h2
  set a : ℝ := c₀⁻¹ * (Real.exp s - 1) with ha
  have ha0 : 0 ≤ a := mul_nonneg (inv_pos.mpr hc0).le (by linarith [Real.add_one_le_exp s])
  refine ⟨fun f => ?_, fun f => ?_⟩
  · rw [refU, cn_form_add, cn_form_smul]
    have := h1 f
    have := cn_off_nonneg f
    rw [Matrix.zero_mulVec, dotProduct_zero] at this
    nlinarith
  · rw [refU, cn_form_add, cn_form_smul]
    have hA := h2 f
    rw [cn_form_smul] at hA
    have hP1 := cn_off_le_one f
    have hlinv0 : 0 ≤ lam⁻¹ := (inv_pos.mpr hlam0).le
    calc f ⬝ᵥ (offConstInv L₀ *ᵥ f) + a * (f ⬝ᵥ (offConst *ᵥ f))
        ≤ lam⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) + a * (f ⬝ᵥ (offConst *ᵥ f)) := by linarith
      _ = (lam⁻¹ + a) * (f ⬝ᵥ (offConst *ᵥ f)) := by ring
      _ ≤ (lam⁻¹ + a) * (f ⬝ᵥ (1 *ᵥ f)) := mul_le_mul_of_nonneg_left hP1 (by positivity)

/-- The reference operators of (13.1) [cl:reference] on the prefix `0 ≤ s ≤ C_T log 𝔪`,
`C_T ≤ 7`, at the free root in the window: `Π₀ ≼ U_s ≼ V²` with `V = l²`. -/
theorem refU_window (aE cg Cg CT : ℝ) :
    0 < aE → 0 < cg → CT ≤ 7 → ∃ 𝔪₀ : ℝ, 0 < 𝔪₀ ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let d0 := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    ∀ s : ℝ, 0 ≤ s → s ≤ CT * Real.log 𝔪 →
      LoewnerLe offConst (refU d0.Lap c₀ s) ∧
        LoewnerLe (refU d0.Lap c₀ s) ((((l : ℝ) ^ 2) ^ 2) • (1 : Matrix (Site l) (Site l) ℝ)) := by
  intro haE hcg hCT
  obtain ⟨𝔪Y, -, hYw⟩ := cn_Ywin aE haE
  refine ⟨max 𝔪Y (max 3000 (4 / cg)),
    lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro 𝔪 h𝔪 l _ hl E hE m hm hgap d0 c₀ s hs0 hsT
  have h𝔪3 : 3000 ≤ 𝔪 := (le_max_left _ _).trans ((le_max_right _ _).trans h𝔪)
  have h𝔪c : 4 / cg ≤ 𝔪 := (le_max_right _ _).trans ((le_max_right _ _).trans h𝔪)
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  obtain ⟨hY1, hY3, -⟩ := hYw 𝔪 ((le_max_left _ _).trans h𝔪) l hl E hE m hm
  set Y := m.im with hYdef
  have hY0 : 0 < Y := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  obtain ⟨-, hcm, -, hLap⟩ := cn_free E (1 / 𝔪) hγ m hm
  set A : Site l → ℝ := fun k => 1 - (freePhat l (1 / 𝔪) (↑E + ↑(1 / 𝔪) * m) k).re with hAdef
  have hc₀ : c₀ = Y ^ 3 / 𝔪 ^ 2 := by
    change d0.β / d0.m = _
    rw [hcm]; field_simp; rfl
  have hc0 : 0 < c₀ := by rw [hc₀]; positivity
  -- the window: `2Y³ ≤ 𝔪²`, `l ≥ 𝔪⁴`
  have hsq : Real.sqrt 𝔪 ^ 2 = 𝔪 := Real.sq_sqrt h𝔪0.le
  have hs54 : 54 ≤ Real.sqrt 𝔪 := by
    rw [show (54 : ℝ) = Real.sqrt (54 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hY3' : 2 * Y ^ 3 ≤ 𝔪 ^ 2 := by
    have h1 : Y ^ 3 ≤ (3 * Real.sqrt 𝔪) ^ 3 := pow_le_pow_left₀ hY0.le hY3 3
    have h2 : 2 * (3 * Real.sqrt 𝔪) ^ 3 ≤ Real.sqrt 𝔪 ^ 4 := by
      have := Real.sqrt_nonneg 𝔪
      nlinarith [pow_le_pow_left₀ (by norm_num) hs54 3]
    have h3 : Real.sqrt 𝔪 ^ 4 = 𝔪 ^ 2 := by
      calc Real.sqrt 𝔪 ^ 4 = (Real.sqrt 𝔪 ^ 2) ^ 2 := by ring
        _ = 𝔪 ^ 2 := by rw [hsq]
    linarith
  have hc0half : c₀ ≤ 1 / 2 := by
    rw [hc₀, div_le_iff₀ (by positivity)]; linarith
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  have h𝔪4 : 𝔪 ≤ 𝔪 ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h𝔪1 3]
  have hl𝔪 : 𝔪 ≤ l := h𝔪4.trans hl
  -- the symbol
  have hzim : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im = 1 / 𝔪 * Y := by simp [hYdef]
  have hA0 : A 0 = 0 := by
    simp only [hAdef, cn_Phat_zero E _ hγ m hm, sub_self]
  have hA2 : ∀ k, A k ≤ 2 := fun k => by
    obtain ⟨-, h2, -, -, -⟩ := hgap k
    simp only [hAdef]; linarith
  set lam : ℝ := cg / (2 * (l : ℝ) ^ 2) with hlam
  have hlam0 : 0 < lam := by positivity
  have hAlow : ∀ k, k ≠ 0 → lam ≤ c₀ * A k := fun k hk => by
    obtain ⟨-, -, -, h4, h5⟩ := hgap k
    set v := freqNorm l k / ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im with hv
    have hfn := cn_freqNorm_ge k hk
    have hv1 : 𝔪 / (l * Y) ≤ v := by
      rw [hv, hzim]
      have hpi := Real.pi_gt_three
      have e : 𝔪 / (l * Y) = (1 / l) / (1 / 𝔪 * Y) := by field_simp
      rw [e]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      refine le_trans ?_ hfn
      rw [div_le_div_iff_of_pos_right hl0]
      linarith
    set w : ℝ := (𝔪 / (l * Y)) ^ 2 with hw
    have hw0 : 0 ≤ w := sq_nonneg _
    have hw1 : w ≤ 1 := by
      rw [hw, div_pow, div_le_one (by positivity)]
      exact pow_le_pow_left₀ h𝔪0.le (by nlinarith) 2
    have hvw : w ≤ v ^ 2 := pow_le_pow_left₀ (by positivity) hv1 2
    have hcw : c₀ * (cg * (w / 2) / Y) = lam := by
      rw [hc₀, hlam, hw]; field_simp
    by_cases hle : v ≤ 𝔪 ^ (0.0001 : ℝ)
    · have h := h4 hle
      have hlog : w / 2 ≤ Real.log (1 + v ^ 2) := by
        have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + v ^ 2 by positivity)
        have h2 : w / 2 ≤ 1 - (1 + v ^ 2)⁻¹ := by
          rw [show 1 - (1 + v ^ 2)⁻¹ = v ^ 2 / (1 + v ^ 2) by field_simp; ring]
          rw [le_div_iff₀ (by positivity)]
          nlinarith
        linarith
      rw [← hcw]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ h) hc0.le
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hcg.le) hY0.le
    · have h := h5 (lt_of_not_ge hle)
      calc lam ≤ c₀ * cg := by
            rw [hlam, hc₀, div_le_iff₀ (by positivity)]
            have : 1 ≤ Y ^ 3 := one_le_pow₀ hY1
            have : 𝔪 ^ 2 ≤ (l : ℝ) ^ 2 := pow_le_pow_left₀ h𝔪0.le hl𝔪 2
            have e : Y ^ 3 / 𝔪 ^ 2 * cg * (2 * (l : ℝ) ^ 2) =
                cg * (Y ^ 3 * (2 * l ^ 2) / 𝔪 ^ 2) := by
              ring
            rw [e]
            refine le_mul_of_one_le_right hcg.le ?_
            rw [le_div_iff₀ (by positivity)]
            nlinarith
        _ ≤ c₀ * A k := mul_le_mul_of_nonneg_left h hc0.le
  have hL0c : d0.Lap = inverse_circ (fun k => c₀ * A k) := hLap
  have hLdet : IsUnit (d0.Lap + constProj).det := by
    obtain ⟨-, -, -, hU⟩ := refU_facts 𝔪 h𝔪0 l E m cg Cg hcg hm hgap 0 le_rfl
    have e : refU d0.Lap c₀ 0 + constProj = (d0.Lap + constProj)⁻¹ := by
      simp [refU, offConstInv]
    change IsUnit (refU d0.Lap c₀ 0 + constProj).det at hU
    rw [e] at hU
    exact isUnit_nonsing_inv_det_iff.mp hU
  obtain ⟨hlo, hup⟩ := cn_refU_ops (fun k => c₀ * A k) d0.Lap hL0c (by simp only [hA0, mul_zero])
    hlam0 (fun k hk => ⟨hAlow k hk, by nlinarith [hA2 k]⟩) hLdet hc0 hs0
  refine ⟨hlo, fun f => (hup f).trans ?_⟩
  rw [cn_form_smul]
  have hf1 : 0 ≤ f ⬝ᵥ (1 *ᵥ f) := by rw [Matrix.one_mulVec]; exact cn_dot_self_nonneg f
  refine mul_le_mul_of_nonneg_right ?_ hf1
  clear hup hlo hL0c hLap hgap
  have hes : Real.exp s ≤ 𝔪 ^ 7 := by
    have hlog0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
    have h7 := mul_le_mul_of_nonneg_right hCT hlog0
    have : s ≤ (7 : ℕ) * Real.log 𝔪 := by push_cast; linarith
    calc Real.exp s ≤ Real.exp ((7 : ℕ) * Real.log 𝔪) := Real.exp_le_exp.mpr this
      _ = 𝔪 ^ 7 := by rw [Real.exp_natCast_mul, Real.exp_log h𝔪0]
  have hc0inv : c₀⁻¹ ≤ 𝔪 ^ 2 := by
    rw [hc₀, inv_div]
    exact div_le_self (by positivity) (one_le_pow₀ hY1)
  have hl2 : 𝔪 ^ 8 ≤ (l : ℝ) ^ 2 := by
    calc 𝔪 ^ 8 = (𝔪 ^ 4) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hl 2
  have ha9 : c₀⁻¹ * (Real.exp s - 1) ≤ 𝔪 ^ 9 := by
    calc c₀⁻¹ * (Real.exp s - 1) ≤ c₀⁻¹ * Real.exp s :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hc0).le
      _ ≤ 𝔪 ^ 2 * 𝔪 ^ 7 := mul_le_mul hc0inv hes (Real.exp_pos _).le (by positivity)
      _ = 𝔪 ^ 9 := by ring
  have h𝔪7 : 2 ≤ 𝔪 ^ 7 := le_trans (by linarith) (le_self_pow₀ h𝔪1 (by norm_num))
  have hl2c : 4 / cg ≤ (l : ℝ) ^ 2 := by
    refine h𝔪c.trans (le_trans ?_ hl2)
    exact le_self_pow₀ h𝔪1 (by norm_num)
  have hlaminv : lam⁻¹ ≤ ((l : ℝ) ^ 2) ^ 2 / 2 := by
    rw [hlam, inv_div, div_le_div_iff₀ hcg (by norm_num)]
    rw [div_le_iff₀ hcg] at hl2c
    have := mul_le_mul_of_nonneg_left hl2c (by positivity : (0 : ℝ) ≤ (l : ℝ) ^ 2)
    linarith
  have ha' : c₀⁻¹ * (Real.exp s - 1) ≤ ((l : ℝ) ^ 2) ^ 2 / 2 := by
    have h16 : 𝔪 ^ 16 ≤ ((l : ℝ) ^ 2) ^ 2 := by
      calc 𝔪 ^ 16 = (𝔪 ^ 8) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hl2 2
    have e : 𝔪 ^ 16 = 𝔪 ^ 9 * 𝔪 ^ 7 := by ring
    have := mul_le_mul_of_nonneg_left h𝔪7 (pow_pos h𝔪0 9).le
    linarith
  linarith

/-- The upper reference bound of (13.1) [cl:reference] at `s = 0` before the weakening to
`(l²)²`: at the free root in the window, `U₀ ≼ (2/c_g) l²`. -/
theorem refU_window_l2 (aE cg Cg : ℝ) :
    0 < aE → 0 < cg → ∃ 𝔪₀ : ℝ, 0 < 𝔪₀ ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let d0 := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    LoewnerLe (refU d0.Lap c₀ 0) ((2 * (l : ℝ) ^ 2 / cg) • (1 : Matrix (Site l) (Site l) ℝ)) := by
  intro haE hcg
  obtain ⟨𝔪Y, -, hYw⟩ := cn_Ywin aE haE
  refine ⟨max 𝔪Y 3000, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro 𝔪 h𝔪 l _ hl E hE m hm hgap d0 c₀
  have h𝔪3 : 3000 ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  obtain ⟨hY1, hY3, -⟩ := hYw 𝔪 ((le_max_left _ _).trans h𝔪) l hl E hE m hm
  set Y := m.im with hYdef
  have hY0 : 0 < Y := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  obtain ⟨-, hcm, -, hLap⟩ := cn_free E (1 / 𝔪) hγ m hm
  set A : Site l → ℝ := fun k => 1 - (freePhat l (1 / 𝔪) (↑E + ↑(1 / 𝔪) * m) k).re with hAdef
  have hc₀ : c₀ = Y ^ 3 / 𝔪 ^ 2 := by
    change d0.β / d0.m = _
    rw [hcm]; field_simp; rfl
  have hc0 : 0 < c₀ := by rw [hc₀]; positivity
  -- the window: `2Y³ ≤ 𝔪²`, `l ≥ 𝔪⁴`
  have hsq : Real.sqrt 𝔪 ^ 2 = 𝔪 := Real.sq_sqrt h𝔪0.le
  have hs54 : 54 ≤ Real.sqrt 𝔪 := by
    rw [show (54 : ℝ) = Real.sqrt (54 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hY3' : 2 * Y ^ 3 ≤ 𝔪 ^ 2 := by
    have h1 : Y ^ 3 ≤ (3 * Real.sqrt 𝔪) ^ 3 := pow_le_pow_left₀ hY0.le hY3 3
    have h2 : 2 * (3 * Real.sqrt 𝔪) ^ 3 ≤ Real.sqrt 𝔪 ^ 4 := by
      have := Real.sqrt_nonneg 𝔪
      nlinarith [pow_le_pow_left₀ (by norm_num) hs54 3]
    have h3 : Real.sqrt 𝔪 ^ 4 = 𝔪 ^ 2 := by
      calc Real.sqrt 𝔪 ^ 4 = (Real.sqrt 𝔪 ^ 2) ^ 2 := by ring
        _ = 𝔪 ^ 2 := by rw [hsq]
    linarith
  have hc0half : c₀ ≤ 1 / 2 := by
    rw [hc₀, div_le_iff₀ (by positivity)]; linarith
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  have h𝔪4 : 𝔪 ≤ 𝔪 ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h𝔪1 3]
  have hl𝔪 : 𝔪 ≤ l := h𝔪4.trans hl
  -- the symbol
  have hzim : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im = 1 / 𝔪 * Y := by simp [hYdef]
  have hA0 : A 0 = 0 := by
    simp only [hAdef, cn_Phat_zero E _ hγ m hm, sub_self]
  have hA2 : ∀ k, A k ≤ 2 := fun k => by
    obtain ⟨-, h2, -, -, -⟩ := hgap k
    simp only [hAdef]; linarith
  set lam : ℝ := cg / (2 * (l : ℝ) ^ 2) with hlam
  have hlam0 : 0 < lam := by positivity
  have hAlow : ∀ k, k ≠ 0 → lam ≤ c₀ * A k := fun k hk => by
    obtain ⟨-, -, -, h4, h5⟩ := hgap k
    set v := freqNorm l k / ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im with hv
    have hfn := cn_freqNorm_ge k hk
    have hv1 : 𝔪 / (l * Y) ≤ v := by
      rw [hv, hzim]
      have hpi := Real.pi_gt_three
      have e : 𝔪 / (l * Y) = (1 / l) / (1 / 𝔪 * Y) := by field_simp
      rw [e]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      refine le_trans ?_ hfn
      rw [div_le_div_iff_of_pos_right hl0]
      linarith
    set w : ℝ := (𝔪 / (l * Y)) ^ 2 with hw
    have hw0 : 0 ≤ w := sq_nonneg _
    have hw1 : w ≤ 1 := by
      rw [hw, div_pow, div_le_one (by positivity)]
      exact pow_le_pow_left₀ h𝔪0.le (by nlinarith) 2
    have hvw : w ≤ v ^ 2 := pow_le_pow_left₀ (by positivity) hv1 2
    have hcw : c₀ * (cg * (w / 2) / Y) = lam := by
      rw [hc₀, hlam, hw]; field_simp
    by_cases hle : v ≤ 𝔪 ^ (0.0001 : ℝ)
    · have h := h4 hle
      have hlog : w / 2 ≤ Real.log (1 + v ^ 2) := by
        have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + v ^ 2 by positivity)
        have h2 : w / 2 ≤ 1 - (1 + v ^ 2)⁻¹ := by
          rw [show 1 - (1 + v ^ 2)⁻¹ = v ^ 2 / (1 + v ^ 2) by field_simp; ring]
          rw [le_div_iff₀ (by positivity)]
          nlinarith
        linarith
      rw [← hcw]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ h) hc0.le
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hcg.le) hY0.le
    · have h := h5 (lt_of_not_ge hle)
      calc lam ≤ c₀ * cg := by
            rw [hlam, hc₀, div_le_iff₀ (by positivity)]
            have : 1 ≤ Y ^ 3 := one_le_pow₀ hY1
            have : 𝔪 ^ 2 ≤ (l : ℝ) ^ 2 := pow_le_pow_left₀ h𝔪0.le hl𝔪 2
            have e : Y ^ 3 / 𝔪 ^ 2 * cg * (2 * (l : ℝ) ^ 2) =
                cg * (Y ^ 3 * (2 * l ^ 2) / 𝔪 ^ 2) := by
              ring
            rw [e]
            refine le_mul_of_one_le_right hcg.le ?_
            rw [le_div_iff₀ (by positivity)]
            nlinarith
        _ ≤ c₀ * A k := mul_le_mul_of_nonneg_left h hc0.le
  have hL0c : d0.Lap = inverse_circ (fun k => c₀ * A k) := hLap
  have hLdet : IsUnit (d0.Lap + constProj).det := by
    obtain ⟨-, -, -, hU⟩ := refU_facts 𝔪 h𝔪0 l E m cg Cg hcg hm hgap 0 le_rfl
    have e : refU d0.Lap c₀ 0 + constProj = (d0.Lap + constProj)⁻¹ := by
      simp [refU, offConstInv]
    change IsUnit (refU d0.Lap c₀ 0 + constProj).det at hU
    rw [e] at hU
    exact isUnit_nonsing_inv_det_iff.mp hU
  obtain ⟨-, hup⟩ := cn_refU_ops (fun k => c₀ * A k) d0.Lap hL0c (by simp only [hA0, mul_zero])
    hlam0 (fun k hk => ⟨hAlow k hk, by nlinarith [hA2 k]⟩) hLdet hc0 le_rfl
  intro f
  refine (hup f).trans (le_of_eq ?_)
  have e : lam⁻¹ + c₀⁻¹ * (Real.exp 0 - 1) = 2 * (l : ℝ) ^ 2 / cg := by
    rw [Real.exp_zero, sub_self, mul_zero, add_zero, hlam, inv_div]
  rw [e, cn_form_smul]

/-- The node conditions of the claim after (13.7) [cl:integrals] at a state `p` and a root
`ν₀`, with `γ = 1/𝔪`, `c = min(1, c_g)`: `ν₀` is a positive root of (4.2), and (13.3)
[cl:comparison] holds within the margin `1/8`: `‖ν/Y − m/Y‖_∞ ≤ 1/8`, `‖Q − Q̄_s‖ ≤ c/8`,
`(7/8)𝓛̄_s ≼ 𝓛 ≼ (9/8)𝓛̄_s`. -/
def comparisonNode_margin (E 𝔪 cg : ℝ) (m : ℂ) (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ) :
    Prop :=
  let d := clData E (1 / 𝔪) m.im p ν₀
  let d0 := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
  let c₀ := d0.β / d0.m
  IsPositiveRoot (respHam p.1) E (remVar (1 / 𝔪) p.2) ν₀ ∧
    supNorm (fun x => d.ν x - m / (m.im : ℂ)) ≤ 1 / 8 ∧
    OpNormLe (analyticQ d.G d.β - refQ (analyticQ d0.G d0.β) p.2) (min 1 cg / 8) ∧
    LoewnerLe ((7 / 8 : ℝ) • refL d0.Lap c₀ p.2) d.Lap ∧
    LoewnerLe d.Lap ((9 / 8 : ℝ) • refL d0.Lap c₀ p.2)

/-- The three tracked quantities of the data of §13: the field `ν/Y` as a diagonal matrix,
`Q = βG∘G`, and `𝒦 = 𝓛⁻¹` on the range of `Π₀`. -/
def comparisonNode_obs : Set (RespData l → Matrix (Site l) (Site l) ℂ) :=
  {fun d => diagonal d.ν, fun d => analyticQ d.G d.β,
    fun d => (offConstInv d.Lap).map fun r => (r : ℂ)}

/-- A quantity `X` of the data of §13 along the continuation step from `ν₀`, as a function of
the state `q`. -/
def comparisonNode_fn (E γ Y ρ : ℝ) (X : RespData l → Matrix (Site l) (Site l) ℂ)
    (ν₀ : Site l → ℂ) (q : (Site l → ℝ) × ℝ) : Matrix (Site l) (Site l) ℂ :=
  X (clData E γ Y q ((contStep E γ ρ q ν₀).getD 0))

/-! ### The Ward identities at a positive root -/

/-- The Ward identities (5.11) at a positive root of a real symmetric `H` with no gap: `c > 0`,
`C` symmetric and `∑_b|C_ab|² = 𝔪c_a`. -/
private theorem cn_ward {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E : ℝ} (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    (∀ a, 0 < d.mass a) ∧ (∀ a b, d.C b a = d.C a b) ∧
      (∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a) := by
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hh : 0 < d.h := div_pos hβ hm
  have hmass : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
  have hmh : d.m * d.h = d.β := mul_div_cancel₀ d.β hm.ne'
  have hGsym : ∀ x z, d.G z x = d.G x z := fun x z => by
    rw [hG]
    exact root_resolvent_symm hH hHr hν.1 x z
  have hsym : ∀ a b, d.C b a = d.C a b := fun a b => by
    simp only [RespData.C, of_apply, hGsym a b]
    ring
  have hHs : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian :=
    hH.sub (isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
  have hGK : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
      diagonal (fun z => (d.β : ℂ) * d.ν z)) * d.G = 1 := by
    have e : fieldPencil H E d.β d.ν = H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
        diagonal (fun z => (d.β : ℂ) * d.ν z) := by
      rw [fieldPencil, ← diagonal_smul]
      rfl
    rw [← e, hG]
    exact mul_nonsing_inv _ hν.1
  have him : ∀ z, ((d.β : ℂ) * d.ν z).im = d.β * d.y z := fun z => Complex.im_ofReal_mul _ _
  have hW := Ward.normalized_resolvent hHs hGK fun z => by
    rw [him]
    exact (mul_pos hβ (hy z)).le
  have hCR : (diagonal fun z => (Real.sqrt ((d.β : ℂ) * d.ν z).im : ℂ)) * d.G *
      (diagonal fun z => (Real.sqrt ((d.β : ℂ) * d.ν z).im : ℂ)) = d.C := by
    ext a b
    have hsq : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    rw [mul_diagonal, diagonal_mul, him, him, Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
    simp only [RespData.C, of_apply]
    push_cast
    linear_combination (Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ) * hsq
  simp only [hCR] at hW
  obtain ⟨hcol, hnormal⟩ := hW
  have hcomm : d.Cᴴ * d.C = d.C * d.Cᴴ := hnormal.star_comm_self.eq
  have hskew : d.C - d.Cᴴ = (2 * Complex.I) • (d.Cᴴ * d.C) := by
    rw [imaginaryPart_apply_coe, star_eq_conjTranspose] at hcol
    ext a b
    rw [Matrix.smul_apply, ← hcol, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.real_smul, smul_eq_mul]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hskew' : d.C - d.Cᴴ = (2 * Complex.I) • (d.C * d.Cᴴ) := by rw [← hcomm]; exact hskew
  have hdiag : ∀ a, (d.C a a).im = d.m * d.mass a := fun a => by
    have hGa : d.G a a = d.ν a := by
      rw [hG]
      exact (hν.2.1 a).symm
    have hsq : (Real.sqrt (d.y a) : ℂ) * (Real.sqrt (d.y a) : ℂ) = (d.y a : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy a).le]
    have hCa : d.C a a = ((d.β * d.y a : ℝ) : ℂ) * d.ν a := by
      simp only [RespData.C, of_apply, hGa]
      push_cast
      linear_combination (d.β : ℂ) * d.ν a * hsq
    rw [hCa, Complex.im_ofReal_mul]
    change d.β * d.y a * d.y a = d.m * (d.h * d.y a ^ 2)
    rw [← mul_assoc, hmh]
    ring
  have hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a := fun a => by
    have e := congrFun (congrFun hskew' a) a
    rw [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, smul_eq_mul,
      Matrix.mul_apply] at e
    have e2 : ∑ b, d.C a b * d.Cᴴ b a = ((∑ b, ‖d.C a b‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun b _ => by
        rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj']
    rw [e2] at e
    generalize (∑ b, ‖d.C a b‖ ^ 2) = r at e ⊢
    have e3 := congrArg Complex.im e
    rw [Complex.sub_im, Complex.star_def, Complex.conj_im] at e3
    simp [Complex.mul_im] at e3
    rw [← hdiag a]
    linarith
  exact ⟨hmass, hsym, hrow⟩

omit [NeZero l] in
/-- The scaled pencil: `fieldPencil (YH) (YE) (Y²β) (ν/Y) = Y·fieldPencil H E β ν`. -/
private theorem cn_pencil (Y E β : ℝ) (hY : Y ≠ 0) (R : Matrix (Site l) (Site l) ℂ)
    (ν : Site l → ℂ) :
    fieldPencil ((Y : ℂ) • R) (Y * E) (Y ^ 2 * β) (fun x => ν x / (Y : ℂ)) =
      (Y : ℂ) • fieldPencil R E β ν := by
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  ext x z
  by_cases h : x = z
  · subst h
    simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, diagonal_apply_eq,
      smul_eq_mul]
    push_cast
    field_simp
  · simp [fieldPencil, h]

/-- At a positive root `ν` of (4.2), the data of §13 are those of a positive root of `YH`,
`YE`. -/
private theorem cn_root {E γ Y : ℝ} (hY : 0 < Y) {q : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (hr : IsPositiveRoot (respHam q.1) E (remVar γ q.2) ν) :
    ((Y : ℂ) • respHam q.1).IsHermitian ∧ (∀ x z, (((Y : ℂ) • respHam q.1) x z).im = 0) ∧
      IsPositiveRoot ((Y : ℂ) • respHam q.1) (Y * E) (clData E γ Y q ν).β
        (clData E γ Y q ν).ν ∧
      (clData E γ Y q ν).G = (fieldPencil ((Y : ℂ) • respHam q.1) (Y * E)
        (clData E γ Y q ν).β (clData E γ Y q ν).ν)⁻¹ := by
  obtain ⟨hdet, hdiag, him⟩ := hr
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hP : fieldPencil ((Y : ℂ) • respHam q.1) (Y * E) (clData E γ Y q ν).β
      (clData E γ Y q ν).ν = (Y : ℂ) • fieldPencil (respHam q.1) E (remVar γ q.2) ν :=
    cn_pencil Y E _ hY.ne' _ _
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
    change ν x / (Y : ℂ) = (((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam q.1) E (remVar γ q.2)
      ν)⁻¹) x x
    rw [Matrix.smul_apply, ← hdiag x, smul_eq_mul]
    push_cast
    field_simp
  · change 0 < (ν x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (him x) hY

/-- At a positive root of (4.2), `𝓛` of the data of §13 is symmetric and kills constants, and
`c > 0` ((5.11)). -/
private theorem cn_lap {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) {q : (Site l → ℝ) × ℝ}
    {ν : Site l → ℂ} (hr : IsPositiveRoot (respHam q.1) E (remVar γ q.2) ν) :
    (∀ a, 0 < (clData E γ Y q ν).mass a) ∧ (clData E γ Y q ν).Lapᵀ = (clData E γ Y q ν).Lap ∧
      (clData E γ Y q ν).Lap * constProj = 0 := by
  obtain ⟨hH, hHr, hroot, hG⟩ := cn_root hY hr
  set d := clData E γ Y q ν with hd
  have hm : 0 < d.m := by
    change 0 < 1 / (γ * Y)
    positivity
  have hβ : 0 < d.β := by
    change 0 < Y ^ 2 * remVar γ q.2
    exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
  obtain ⟨hmass, hsym, hrow⟩ := cn_ward hH hHr d hm hβ hroot hG
  refine ⟨hmass, ?_, ?_⟩
  · rw [RespData.Lap, transpose_sub, diagonal_transpose]
    congr 1
    ext a b
    simp only [transpose_apply, of_apply, RespData.T0, hsym]
  · have hrow' : ∀ a, ∑ c, d.T0 a c = d.mass a := fun a => by
      simp only [RespData.T0, ← Finset.sum_div, hrow a]
      field_simp
    ext a b
    simp only [Matrix.mul_apply, constProj, of_apply, Matrix.zero_apply, RespData.Lap,
      Matrix.sub_apply, ← Finset.sum_mul, Finset.sum_sub_distrib, diagonal_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hrow', sub_self, zero_mul]

/-! ### The node facts -/

/-- The entries of a symmetric `0 ≼ M ≼ tI` are at most `t` in absolute value. -/
private theorem cn_entry {M : Matrix (Site l) (Site l) ℝ} (hM : Mᵀ = M) (h0 : LoewnerLe 0 M)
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
    rwa [cn_form_smul, Matrix.one_mulVec] at this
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

/-- `e^s ≤ 𝔪⁷` on the prefix `0 ≤ s ≤ C_T log 𝔪`, `C_T ≤ 7`. -/
private theorem cn_exp {𝔪 CT s : ℝ} (h𝔪 : 1 ≤ 𝔪) (hCT : CT ≤ 7) (hs : s ≤ CT * Real.log 𝔪) :
    Real.exp s ≤ 𝔪 ^ 7 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hlog0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪
  have h7 := mul_le_mul_of_nonneg_right hCT hlog0
  have : s ≤ (7 : ℕ) * Real.log 𝔪 := by push_cast; linarith
  calc Real.exp s ≤ Real.exp ((7 : ℕ) * Real.log 𝔪) := Real.exp_le_exp.mpr this
    _ = 𝔪 ^ 7 := by rw [Real.exp_natCast_mul, Real.exp_log h𝔪0]

/-- `2Y³ ≤ 𝔪²` for `Y ≤ 3√𝔪`, `𝔪 ≥ 3000`. -/
private theorem cn_Y3 {𝔪 Y : ℝ} (h𝔪 : 3000 ≤ 𝔪) (hY0 : 0 ≤ Y) (hY : Y ≤ 3 * Real.sqrt 𝔪) :
    2 * Y ^ 3 ≤ 𝔪 ^ 2 ∧ 6 * Real.sqrt 𝔪 + 2 ≤ 𝔪 := by
  have hsq : Real.sqrt 𝔪 ^ 2 = 𝔪 := Real.sq_sqrt (by linarith)
  have hs54 : 54 ≤ Real.sqrt 𝔪 := by
    rw [show (54 : ℝ) = Real.sqrt (54 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h1 : Y ^ 3 ≤ (3 * Real.sqrt 𝔪) ^ 3 := pow_le_pow_left₀ hY0 hY 3
  have h2 : 2 * (3 * Real.sqrt 𝔪) ^ 3 ≤ Real.sqrt 𝔪 ^ 4 := by
    have := Real.sqrt_nonneg 𝔪
    nlinarith [pow_le_pow_left₀ (by norm_num) hs54 3]
  have h3 : Real.sqrt 𝔪 ^ 4 = 𝔪 ^ 2 := by
    calc Real.sqrt 𝔪 ^ 4 = (Real.sqrt 𝔪 ^ 2) ^ 2 := by ring
      _ = 𝔪 ^ 2 := by rw [hsq]
  constructor
  · linarith
  · nlinarith

/-- The field within `1/8` of `m/Y`: `7/8 ≤ y ≤ 9/8` and `‖ν₀‖ + 1/Im ν₀ ≤ 2 + 2Y`. -/
private theorem cn_nfield {E γ : ℝ} {m : ℂ} (hY1 : 1 ≤ m.im) (hRe : |m.re| ≤ 1 / 2)
    {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (hsup : supNorm (fun x => (clData E γ m.im p ν₀).ν x - m / (m.im : ℂ)) ≤ 1 / 8) :
    (∀ x, 7 / 8 ≤ (clData E γ m.im p ν₀).y x ∧ (clData E γ m.im p ν₀).y x ≤ 9 / 8) ∧
      ∀ x, ‖ν₀ x‖ + 1 / (ν₀ x).im ≤ 2 + 2 * m.im := by
  set Y := m.im with hYdef
  have hY0 : 0 < Y := by linarith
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
  have hm' : ‖m‖ ≤ 1 / 2 + Y := by
    have := Complex.norm_le_abs_re_add_abs_im m
    rw [← hYdef, abs_of_pos hY0] at this
    linarith
  have him : 7 / 8 ≤ (ν₀ x).im := by
    have := (hy x).1
    rw [hdy, le_div_iff₀ hY0] at this
    nlinarith
  have hinv : 1 / (ν₀ x).im ≤ 8 / 7 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- The inverse cap in both unit systems from the counting bound on `(I − Q)⁻¹`. -/
private theorem cn_ninv {E γ Y C : ℝ} (hγ : 0 < γ) (hY : 0 < Y) {p : (Site l → ℝ) × ℝ}
    {ν₀ : Site l → ℂ} (hroot : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν₀)
    (hdet : IsUnit (1 - analyticQ (clData E γ Y p ν₀).G (clData E γ Y p ν₀).β).det)
    (hop : OpNormLe (1 - analyticQ (clData E γ Y p ν₀).G (clData E γ Y p ν₀).β)⁻¹ C) :
    InvBound (clData E γ Y p ν₀) C ∧ InvBound (branchData (1 / γ) E γ (fun _ => ν₀) p) C := by
  have hdh : 0 < (clData E γ Y p ν₀).h := by
    change 0 < (Y ^ 2 * remVar γ p.2) / (1 / (γ * Y))
    rw [remVar]; positivity
  have hdy : ∀ x, 0 < (clData E γ Y p ν₀).y x := fun x => by
    change 0 < (ν₀ x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (hroot.2.2 x) hY
  have hQe : analyticQ (clData E γ Y p ν₀).G (clData E γ Y p ν₀).β =
      analyticQ (branchData (1 / γ) E γ (fun _ => ν₀) p).G
        (branchData (1 / γ) E γ (fun _ => ν₀) p).β := by
    ext a b
    simp only [analyticQ, of_apply, clData, branchData, Matrix.smul_apply, smul_eq_mul]
    have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
    push_cast
    field_simp
  have hbh : 0 < (branchData (1 / γ) E γ (fun _ => ν₀) p).h := by
    change 0 < remVar γ p.2 / (1 / γ)
    rw [remVar]; positivity
  refine ⟨(invBound_iff_opNormLe _ _ hdh hdy).mpr ⟨hdet, hop⟩,
    (invBound_iff_opNormLe _ _ hbh fun x => hroot.2.2 x).mpr ?_⟩
  rw [← hQe]
  exact ⟨hdet, hop⟩

/-- The comparison of `𝓛` with `𝓛̄ = U⁻¹` on the range of `Π₀`: from
`(7/8)𝓛̄ ≼ 𝓛 ≼ (9/8)𝓛̄`, `𝓛 + Π` is invertible and `U/2 ≼ 𝒦 ≼ 2U`, `𝒦 ≽ 0`. -/
private theorem cn_nlap {U L : Matrix (Site l) (Site l) ℝ} (hUT : Uᵀ = U) (hU0 : LoewnerLe 0 U)
    (hUP : U * constProj = 0) (hUdet : IsUnit (U + constProj).det) (hLT : Lᵀ = L)
    (hLP : L * constProj = 0) (hLlo : LoewnerLe ((7 / 8 : ℝ) • offConstInv U) L)
    (hLhi : LoewnerLe L ((9 / 8 : ℝ) • offConstInv U)) :
    IsUnit (L + constProj).det ∧ LoewnerLe 0 (offConstInv L) ∧
      LoewnerLe ((1 / 2 : ℝ) • U) (offConstInv L) ∧ LoewnerLe (offConstInv L) ((2 : ℝ) • U) := by
  obtain ⟨-, hBP, -, hUB, -, hBT⟩ := cn_K hUT hUP hUdet
  obtain ⟨hBB, hBdet⟩ := cn_offInv_offInv hUT hUP hUdet
  set B := offConstInv U with hBdef
  have hB0 : LoewnerLe 0 B := fun f => by
    rw [Matrix.zero_mulVec, dotProduct_zero]
    have e : Bᵀ * U * B = B := by
      rw [hBT, Matrix.mul_assoc, hUB, offConst, Matrix.mul_sub, Matrix.mul_one, hBP, sub_zero]
    have := cn_dot_conj B U f
    rw [e] at this
    rw [this]
    have h := hU0 (B *ᵥ f)
    rwa [Matrix.zero_mulVec, dotProduct_zero] at h
  have h78 : LoewnerLe 0 ((7 / 8 : ℝ) • B) := by
    simpa using cn_smul_le hB0 (show (0 : ℝ) ≤ 7 / 8 by norm_num)
  have hL0 : LoewnerLe 0 L := cn_le_trans h78 hLlo
  obtain ⟨hs78, hdet78⟩ := cn_offInv_smul hBT hBP hBdet (show (7 / 8 : ℝ) ≠ 0 by norm_num)
  obtain ⟨hs98, -⟩ := cn_offInv_smul hBT hBP hBdet (show (9 / 8 : ℝ) ≠ 0 by norm_num)
  have hT78 : ((7 / 8 : ℝ) • B)ᵀ = (7 / 8 : ℝ) • B := by rw [transpose_smul, hBT]
  have hT98 : ((9 / 8 : ℝ) • B)ᵀ = (9 / 8 : ℝ) • B := by rw [transpose_smul, hBT]
  have hP78 : ((7 / 8 : ℝ) • B) * constProj = 0 := by rw [Matrix.smul_mul, hBP, smul_zero]
  have hP98 : ((9 / 8 : ℝ) • B) * constProj = 0 := by rw [Matrix.smul_mul, hBP, smul_zero]
  have hLdet : IsUnit (L + constProj).det := cn_det_of_le hT78 hLT h78 hP78 hLP hdet78 hLlo
  have hup := loewner_offConstInv_anti hT78 hLT h78 hP78 hLP hdet78 hLlo
  rw [hs78, hBB] at hup
  have hlo := loewner_offConstInv_anti hLT hT98 hL0 hLP hP98 hLdet hLhi
  rw [hs98, hBB] at hlo
  have hK0 : LoewnerLe 0 (offConstInv L) :=
    cn_le_trans (by simpa using cn_smul_le hU0 (show (0 : ℝ) ≤ (9 / 8)⁻¹ by norm_num)) hlo
  exact ⟨hLdet, hK0, cn_le_trans (cn_smul_mono hU0 (by norm_num)) hlo,
    cn_le_trans hup (cn_smul_mono hU0 (by norm_num))⟩

/-- The polynomial size of the data of §13 at a state of the prefix with `7/8 ≤ y ≤ 9/8`. -/
private theorem cn_npoly {E 𝔪 CL CT : ℝ} {m : ℂ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (h𝔪 : 3000 ≤ 𝔪) (hCL : 4 ≤ CL) (hCT : CT ≤ 7) (hlC : (l : ℝ) ≤ 𝔪 ^ CL)
    (hY1 : 1 ≤ m.im) (hY3 : 2 * m.im ^ 3 ≤ 𝔪 ^ 2) (hY𝔪 : m.im ≤ 𝔪) (hs0 : 0 ≤ p.2)
    (hsT : p.2 ≤ CT * Real.log 𝔪)
    (hy : ∀ x, 7 / 8 ≤ (clData E (1 / 𝔪) m.im p ν₀).y x ∧
      (clData E (1 / 𝔪) m.im p ν₀).y x ≤ 9 / 8) :
    PolySize (clData E (1 / 𝔪) m.im p ν₀) 𝔪 (2 * CL + 10) := by
  set Y := m.im with hYdef
  set s := p.2 with hsdef
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY0 : 0 < Y := by linarith
  have hes := cn_exp h𝔪1 hCT hsT
  set a : ℝ := 2 * CL + 10 with ha
  have hma : 𝔪 ^ (-a) ≤ (𝔪 ^ 10)⁻¹ := by
    rw [Real.rpow_neg h𝔪0.le, ← Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le h𝔪1 (by push_cast; linarith))
  have hma1 : 1 ≤ 𝔪 ^ a := Real.one_le_rpow h𝔪1 (by linarith)
  have hmaa : 𝔪 ≤ 𝔪 ^ a := by
    calc 𝔪 = 𝔪 ^ (1 : ℝ) := (Real.rpow_one 𝔪).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith)
  refine ⟨?_, fun x => ?_, ?_, ?_⟩
  · rw [cn_card]
    calc (l : ℝ) ^ 2 ≤ (𝔪 ^ CL) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hlC 2
      _ = 𝔪 ^ (2 * CL) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]; push_cast; ring_nf
      _ ≤ 𝔪 ^ a := Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith)
  · set y := (clData E (1 / 𝔪) Y p ν₀).y x with hy'
    have hmass : (clData E (1 / 𝔪) Y p ν₀).mass x = Y ^ 3 * (Real.exp s)⁻¹ / 𝔪 ^ 2 * y ^ 2 := by
      change (Y ^ 2 * remVar (1 / 𝔪) s) / (1 / (1 / 𝔪 * Y)) * y ^ 2 = _
      rw [remVar, Real.exp_neg]; field_simp
    set e := (Real.exp s)⁻¹ with he
    have he0 : 0 < e := inv_pos.mpr (Real.exp_pos s)
    have hei : (𝔪 ^ 7)⁻¹ ≤ e := inv_anti₀ (Real.exp_pos s) hes
    have hei1 : e ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_exp hs0)
    have hY31 : 1 ≤ Y ^ 3 := one_le_pow₀ hY1
    obtain ⟨hy1, hy2⟩ := hy x
    rw [← hy'] at hy1 hy2
    have hy2' : y ^ 2 ≤ 2 := by nlinarith
    have hy1' : 1 / 2 ≤ y ^ 2 := by nlinarith
    rw [hmass]
    have hpos : 0 < 𝔪 ^ 2 := by positivity
    constructor
    · refine hma.trans ?_
      have e1 : (𝔪 ^ 10)⁻¹ ≤ (𝔪 ^ 7)⁻¹ / 𝔪 ^ 2 / 2 := by
        rw [show (𝔪 ^ 7)⁻¹ / 𝔪 ^ 2 / 2 = (2 * 𝔪 ^ 9)⁻¹ by field_simp]
        apply inv_anti₀ (by positivity)
        rw [show 𝔪 ^ 10 = 𝔪 * 𝔪 ^ 9 by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      refine e1.trans ?_
      have e2 : (𝔪 ^ 7)⁻¹ / 𝔪 ^ 2 ≤ Y ^ 3 * e / 𝔪 ^ 2 :=
        div_le_div_of_nonneg_right (le_trans hei (le_mul_of_one_le_left he0.le hY31)) hpos.le
      have e3 : 0 ≤ Y ^ 3 * e / 𝔪 ^ 2 := by positivity
      nlinarith
    · refine le_trans ?_ hma1
      have e1 : Y ^ 3 * e / 𝔪 ^ 2 ≤ 1 / 2 := by
        rw [div_le_iff₀ hpos]
        have : Y ^ 3 * e ≤ Y ^ 3 := mul_le_of_le_one_right (by positivity) hei1
        linarith
      have e0 : 0 ≤ Y ^ 3 * e / 𝔪 ^ 2 := by positivity
      nlinarith
  · change 𝔪 ^ (-a) ≤ 1 / (1 / 𝔪 * Y)
    refine le_trans (Real.rpow_le_one_of_one_le_of_nonpos h𝔪1 (by linarith)) ?_
    rw [one_div_mul_eq_div, one_div_div, le_div_iff₀ hY0, one_mul]
    exact hY𝔪
  · change 1 / (1 / 𝔪 * Y) ≤ 𝔪 ^ a
    refine le_trans ?_ hmaa
    rw [one_div_mul_eq_div, one_div_div, div_le_iff₀ hY0]
    nlinarith

/-- The node facts at a state of the prefix where the node conditions hold: the size of
`Y`, `β` and `V = l²`, the hypotheses of the continuation step, the inverse cap `4/c` and the
polynomial size of the data of §13, `7/8 ≤ y ≤ 9/8`, `𝓛` symmetric, killing constants and
invertible on the range of `Π₀`, and `U_s/2 ≼ 𝒦 ≼ 2U_s`, `U_s ≼ V²I`. -/
private theorem cn_node (aE cg Cg CL CT : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCL : 4 ≤ CL)
    (hCT : CT ≤ 7) :
    ∃ 𝔪₁ : ℝ, 3000 ≤ 𝔪₁ ∧ 4000 / min 1 cg ≤ 𝔪₁ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ CT * Real.log 𝔪 →
    comparisonNode_margin E 𝔪 cg m p ν₀ →
    1 ≤ m.im ∧ m.im ≤ 𝔪 ∧ 𝔪 ^ 8 ≤ (l : ℝ) ^ 2 ∧ remVar (1 / 𝔪) p.2 ≤ 1 ∧
    (remVar (1 / 𝔪) p.2)⁻¹ ≤ (l : ℝ) ^ 2 ∧
    IsPositiveRoot (respHam p.1) E (remVar (1 / 𝔪) p.2) ν₀ ∧
    InvBound (branchData (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p) (4 / min 1 cg) ∧
    FieldCap (branchData (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p) ((l : ℝ) ^ 2) ∧
    InvBound (clData E (1 / 𝔪) m.im p ν₀) (4 / min 1 cg) ∧
    PolySize (clData E (1 / 𝔪) m.im p ν₀) 𝔪 (2 * CL + 10) ∧
    (∀ x, 7 / 8 ≤ (clData E (1 / 𝔪) m.im p ν₀).y x ∧ (clData E (1 / 𝔪) m.im p ν₀).y x ≤ 9 / 8) ∧
    (clData E (1 / 𝔪) m.im p ν₀).Lapᵀ = (clData E (1 / 𝔪) m.im p ν₀).Lap ∧
    (clData E (1 / 𝔪) m.im p ν₀).Lap * constProj = 0 ∧
    IsUnit ((clData E (1 / 𝔪) m.im p ν₀).Lap + constProj).det ∧
    LoewnerLe (0 : Matrix (Site l) (Site l) ℝ) (offConstInv (clData E (1 / 𝔪) m.im p ν₀).Lap) ∧
    LoewnerLe ((1 / 2 : ℝ) • refU (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).Lap
      ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m) p.2)
      (offConstInv (clData E (1 / 𝔪) m.im p ν₀).Lap) ∧
    LoewnerLe (offConstInv (clData E (1 / 𝔪) m.im p ν₀).Lap)
      ((2 : ℝ) • refU (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).Lap
      ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m) p.2) ∧
    LoewnerLe (refU (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).Lap
      ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m) p.2)
      ((((l : ℝ) ^ 2) ^ 2) • (1 : Matrix (Site l) (Site l) ℝ)) := by
  obtain ⟨𝔪Y, -, hYw⟩ := cn_Ywin aE haE
  obtain ⟨𝔪U, -, hUw⟩ := refU_window aE cg Cg CT haE hcg hCT
  have hc0 : 0 < min 1 cg := lt_min one_pos hcg
  refine ⟨max (max 𝔪Y 𝔪U) (max 3000 (4000 / min 1 cg)), (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _), ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  have h𝔪3 : 3000 ≤ 𝔪 := (le_max_left _ _).trans ((le_max_right _ _).trans h𝔪)
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  obtain ⟨hY1, hY3, hRe⟩ := hYw 𝔪 ((le_max_left _ _).trans ((le_max_left _ _).trans h𝔪)) l hl
    E hE m hm
  obtain ⟨-, hUhi⟩ := hUw 𝔪 ((le_max_right _ _).trans ((le_max_left _ _).trans h𝔪)) l hl E hE
    m hm hgap p.2 hs0 hsT
  unfold comparisonNode_margin at hmarg
  obtain ⟨hroot, hsup, hQm, hLlo, hLhi⟩ := hmarg
  have hY0 : 0 < m.im := by linarith
  obtain ⟨hY3', h6⟩ := cn_Y3 h𝔪3 hY0.le hY3
  have hsq1 : 1 ≤ Real.sqrt 𝔪 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt h𝔪1
  have hY𝔪 : m.im ≤ 𝔪 := by linarith
  have hes := cn_exp h𝔪1 hCT hsT
  have hl2 : 𝔪 ^ 8 ≤ (l : ℝ) ^ 2 := by
    calc 𝔪 ^ 8 = (𝔪 ^ 4) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hl 2
  have h𝔪8 : 𝔪 ≤ 𝔪 ^ 8 := le_self_pow₀ h𝔪1 (by norm_num)
  have hβ1 : remVar (1 / 𝔪) p.2 ≤ 1 := by
    rw [remVar, Real.exp_neg]
    have h1 : (Real.exp p.2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_exp hs0)
    have h2 : 1 / 𝔪 ≤ 1 := by rw [div_le_one h𝔪0]; exact h𝔪1
    calc 1 / 𝔪 * (Real.exp p.2)⁻¹ ≤ 1 * 1 :=
          mul_le_mul h2 h1 (inv_pos.mpr (Real.exp_pos _)).le zero_le_one
      _ = 1 := one_mul 1
  have hβinv : (remVar (1 / 𝔪) p.2)⁻¹ ≤ (l : ℝ) ^ 2 := by
    rw [remVar, Real.exp_neg, mul_inv, inv_inv, one_div, inv_inv]
    calc 𝔪 * Real.exp p.2 ≤ 𝔪 * 𝔪 ^ 7 := mul_le_mul_of_nonneg_left hes h𝔪0.le
      _ = 𝔪 ^ 8 := by ring
      _ ≤ _ := hl2
  obtain ⟨hy, hν⟩ := cn_nfield hY1 hRe hsup
  have hcap : FieldCap (branchData (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p) ((l : ℝ) ^ 2) :=
    fun x => le_trans (hν x) (by linarith)
  obtain ⟨-, -, hrdet, hrinv⟩ := refQ_multiplier 𝔪 h𝔪0 l E m cg Cg hcg hm hgap p.2 hs0
  have hQinv := cn_inv_perturb (by positivity) (by positivity)
    (show 2 / min 1 cg * (min 1 cg / 8) < 1 by field_simp; norm_num) hrdet hrinv hQm
  have hQinv' : OpNormLe (1 - analyticQ (clData E (1 / 𝔪) m.im p ν₀).G
      (clData E (1 / 𝔪) m.im p ν₀).β)⁻¹ (4 / min 1 cg) := by
    have e : 2 / min 1 cg / (1 - 2 / min 1 cg * (min 1 cg / 8)) = 8 / 3 / min 1 cg := by
      field_simp; ring
    rw [e] at hQinv
    refine cn_op_mono (by positivity) ?_ hQinv.2
    rw [div_le_div_iff_of_pos_right hc0]; norm_num
  obtain ⟨hinvd, hinvb⟩ := cn_ninv (one_div_pos.mpr h𝔪0) hY0 hroot hQinv.1 hQinv'
  have hps := cn_npoly h𝔪3 hCL hCT hlC hY1 hY3' hY𝔪 hs0 hsT hy
  obtain ⟨-, hLT, hLP⟩ := cn_lap (E := E) (one_div_pos.mpr h𝔪0) hY0 hroot
  obtain ⟨hUT, hU0, hUP, hUdet⟩ := refU_facts 𝔪 h𝔪0 l E m cg Cg hcg hm hgap p.2 hs0
  obtain ⟨hLdet, hK0, hKlo, hKhi⟩ := cn_nlap hUT hU0 hUP hUdet hLT hLP hLlo hLhi
  exact ⟨hY1, hY𝔪, hl2, hβ1, hβinv, hroot, hinvb, hcap, hinvd, hps, hy, hLT, hLP, hLdet, hK0,
    hKlo, hKhi, hUhi⟩

/-- `0 < V^{−a_ρ} ≤ V^{−18}/(1000C_a)` for `C_a = 4/c`, `V ≥ 4000/c`, `V ≥ 1`, `a_ρ ≥ 19`. -/
private theorem cn_rho {V c aρ : ℝ} (hV : 1 ≤ V) (hc : 0 < c) (haρ : 19 ≤ aρ) (hVc : 4000 / c ≤ V) :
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

/-- At a state of the prefix `0 ≤ s ≤ C_T log 𝔪` where the node conditions hold, the
continuation step from `ν₀` is a branch on its step ball with the hypotheses of `cl_row`,
`cl_forms`, `cl_analytic` (inverse cap `C_a = 4/c`, size `𝔪`, `a = 2C_L + 10`) and the
provisional `1/2 ≤ y ≤ 2`, `U_s/2 ≼ 𝒦 ≼ 2U_s` of `cl_inverse` (§13.2). -/
theorem comparisonNode_branch (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ → ∃ 𝔪₁ : ℝ, 0 < 𝔪₁ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ CT * Real.log 𝔪 →
    comparisonNode_margin E 𝔪 cg m p ν₀ →
    let V := (l : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    let Ca := 4 / min 1 cg
    let U : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| <
      1 / (1000 * Ca) * V ^ (-18 : ℝ) * ρ}
    let ν : (Site l → ℝ) × ℝ → Site l → ℂ := fun q => (contStep E (1 / 𝔪) ρ q ν₀).getD 0
    let d := clData E (1 / 𝔪) m.im p ν₀
    let d0 := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    BranchState E (1 / 𝔪) m.im (2 * CL + 10) Ca 𝔪 ν U p ∧ ν p = ν₀ ∧
      (∀ q ∈ U, (contStep E (1 / 𝔪) ρ q ν₀).isSome) ∧
      (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) ∧
      LoewnerLe ((1 / 2 : ℝ) • refU d0.Lap c₀ p.2) (offConstInv d.Lap) ∧
      LoewnerLe (offConstInv d.Lap) ((2 : ℝ) • refU d0.Lap c₀ p.2) := by
  intro haE hcg hCL hCT haρ
  obtain ⟨𝔪N, hN3, hNc, hN⟩ := cn_node aE cg Cg CL CT haE hcg hCL hCT
  have hc0 : 0 < min 1 cg := lt_min one_pos hcg
  have hCa : 1 ≤ 4 / min 1 cg := by
    rw [le_div_iff₀ hc0]; linarith [min_le_left 1 cg]
  obtain ⟨Cd, A, -, -, hbr⟩ := contStep_branch (4 / min 1 cg) hCa
  refine ⟨𝔪N, by linarith, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg V ρ Ca U ν d d0 c₀
  obtain ⟨hY1, -, hl2, -, hβinv, hroot, hinvb, hcap, hinvd, hps, hy, -, -, -, -, hKlo, hKhi, -⟩ :=
    hN 𝔪 h𝔪 l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hρ0, hρle⟩ := cn_rho (V := V) (le_trans (one_le_pow₀ (by linarith)) hl2) hc0 haρ
    (le_trans (h𝔪.trans' hNc) (le_trans (le_self_pow₀ (by linarith) (by norm_num)) hl2))
  obtain ⟨hbranch, hpU, hνp, hstep, -, -⟩ := hbr l E (1 / 𝔪) V ρ p ν₀ (one_div_pos.mpr h𝔪0)
    le_rfl hβinv hroot hinvb hcap hρ0 hρle
  have hcl : branchCl E (1 / 𝔪) m.im ν p = d := congrArg (clData E (1 / 𝔪) m.im p) hνp
  refine ⟨⟨one_div_pos.mpr h𝔪0, by linarith, by linarith, hbranch, hpU, by rw [hcl]; exact hinvd,
    by rw [hcl]; exact hps⟩, hνp, fun q hq => ?_, fun x => ⟨by linarith [(hy x).1],
    by linarith [(hy x).2]⟩, hKlo, hKhi⟩
  rw [(hstep q hq).1]
  rfl

/-! ### Derivative caps on the step ball -/

/-- The step ball `{‖Z' − Z‖_∞ + |s' − s| < r}` is open and convex, and contains the norm
ball of the same radius. -/
private theorem cn_W (p : (Site l → ℝ) × ℝ) (r : ℝ) :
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

/-- Entrywise perturbation of `(F + Π)⁻¹` along a convex open set by the mean value
inequality. -/
private theorem cn_Kpert {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℝ}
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

/-- A real `C³` function with caps on its derivatives, cast to `ℂ`, has the same caps. -/
private theorem cn_cast {g : (Site l → ℝ) × ℝ → ℝ} {W : Set ((Site l → ℝ) × ℝ)}
    (hWo : IsOpen W) (hg : ContDiffOn ℝ 3 g W) {B : ℝ}
    (hB : ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j g q‖ ≤ B) :
    ContDiffOn ℝ 3 (fun q => (g q : ℂ)) W ∧
      ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j (fun q => (g q : ℂ)) q‖ ≤ B := by
  have e : (fun q => (g q : ℂ)) = Complex.ofRealLI ∘ g := rfl
  refine ⟨Complex.ofRealCLM.contDiff.comp_contDiffOn hg, fun q hq j hj => ?_⟩
  rw [e, LinearIsometry.norm_iteratedFDeriv_comp_left Complex.ofRealLI
    (hg.contDiffAt (hWo.mem_nhds hq)) (by exact_mod_cast (Finset.mem_Icc.mp hj).2)]
  exact hB q hq j hj

/-- The entries of `diag(ν/Y)` along a `C³` field with caps `B`, `Y ≥ 1`. -/
private theorem cn_diag {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {W : Set ((Site l → ℝ) × ℝ)}
    (hWo : IsOpen W) (hν : ContDiffOn ℝ 3 ν W) {Y B : ℝ} (hY : 1 ≤ Y) (hB0 : 0 ≤ B)
    (hB : ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j ν q‖ ≤ B) (a b : Site l) :
    ContDiffOn ℝ 3 (fun q => diagonal (fun x => ν q x / (Y : ℂ)) a b) W ∧
      ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3,
        ‖iteratedFDeriv ℝ j (fun q => diagonal (fun x => ν q x / (Y : ℂ)) a b) q‖ ≤ B := by
  by_cases hab : a = b
  · subst hab
    set L : (Site l → ℂ) →L[ℝ] ℂ := (Y⁻¹ : ℝ) • ContinuousLinearMap.proj a with hL
    have e : (fun q => diagonal (fun x => ν q x / (Y : ℂ)) a a) = L ∘ ν := by
      funext q
      simp only [diagonal_apply_eq, Function.comp_apply, hL, smul_apply,
        ContinuousLinearMap.proj_apply, Complex.real_smul, Complex.ofReal_inv]
      rw [div_eq_inv_mul]
    have hY0 : 0 < Y := by linarith
    have hLn : ‖L‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      rw [hL, smul_apply, ContinuousLinearMap.proj_apply, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr hY0).le, one_mul]
      calc Y⁻¹ * ‖v a‖ ≤ 1 * ‖v a‖ :=
            mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hY) (norm_nonneg _)
        _ ≤ ‖v‖ := by rw [one_mul]; exact norm_le_pi_norm v a
    rw [e]
    refine ⟨L.contDiff.comp_contDiffOn hν, fun q hq j hj => ?_⟩
    refine (L.norm_iteratedFDeriv_comp_left (hν.contDiffAt (hWo.mem_nhds hq))
      (by exact_mod_cast (Finset.mem_Icc.mp hj).2)).trans ?_
    calc ‖L‖ * ‖iteratedFDeriv ℝ j ν q‖ ≤ 1 * B :=
          mul_le_mul hLn (hB q hq j hj) (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  · have e : (fun q => diagonal (fun x => ν q x / (Y : ℂ)) a b) = fun _ => (0 : ℂ) := by
      funext q
      exact diagonal_apply_ne _ hab
    rw [e]
    refine ⟨contDiffOn_const, fun q _ j hj => ?_⟩
    rw [iteratedFDeriv_const_of_ne (by have := (Finset.mem_Icc.mp hj).1; omega), Pi.zero_apply,
      norm_zero]
    exact hB0

/-- The derivative caps on the step ball `‖Z' − Z‖_∞ + |s' − s| < V^{−A₁}/C₁`, `V = l²`: at a
state of the prefix where the node conditions hold, the continuation step from `ν₀` succeeds
on the ball, and the entries of the field `ν/Y`, of `Q` and of `𝒦` along it are `C³` there
with derivatives of order `1` to `3` at most `C₁V^{A₁}`. -/
theorem comparisonNode_caps (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ →
    ∃ C₁ A₁ 𝔪₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ CT * Real.log 𝔪 →
    comparisonNode_margin E 𝔪 cg m p ν₀ →
    let V := (l : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    let W : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C₁ * V ^ (-A₁)}
    (∀ q ∈ W, (contStep E (1 / 𝔪) ρ q ν₀).isSome) ∧
      ∀ X ∈ comparisonNode_obs, ∀ a b : Site l,
        ContDiffOn ℝ 3 (fun q => comparisonNode_fn E (1 / 𝔪) m.im ρ X ν₀ q a b) W ∧
        ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3,
          ‖iteratedFDeriv ℝ j (fun q' => comparisonNode_fn E (1 / 𝔪) m.im ρ X ν₀ q' a b) q‖ ≤
            C₁ * V ^ A₁ := by
  intro haE hcg hCL hCT haρ
  obtain ⟨𝔪N, hN3, hNc, hN⟩ := cn_node aE cg Cg CL CT haE hcg hCL hCT
  have hc0 : 0 < min 1 cg := lt_min one_pos hcg
  have hCa : 1 ≤ 4 / min 1 cg := by
    rw [le_div_iff₀ hc0]; linarith [min_le_left 1 cg]
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := contStep_branch (4 / min 1 cg) hCa
  obtain ⟨Cd', A', hCd', hA', hcaps⟩ := branch_caps (4 / min 1 cg) hCa
  obtain ⟨Ck, hCk, hkcaps⟩ := offConstInv_caps
  set Ca := 4 / min 1 cg with hCadef
  set M := max 1 Cd' with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMd : Cd' ≤ M := le_max_right _ _
  set C₁ := 1000 * Ca + 8 * M + Cd + Cd' + 1296 * Ck * M ^ 3 + 1 with hC₁
  set A₁ := 22 + aρ + A + 3 * A' with hA₁
  have hC₁0 : 0 < C₁ := by positivity
  have hM3 : 0 < M ^ 3 := pow_pos (by linarith) 3
  have hCa0 : 0 < Ca := by positivity
  have hb1 : 1000 * Ca ≤ C₁ := by rw [hC₁]; nlinarith
  have hb2 : 8 * M ≤ C₁ := by rw [hC₁]; nlinarith
  have hb3 : Cd ≤ C₁ := by rw [hC₁]; nlinarith
  have hb4 : Cd' ≤ C₁ := by rw [hC₁]; nlinarith
  have hb5 : 1296 * Ck * M ^ 3 ≤ C₁ := by rw [hC₁]; nlinarith
  refine ⟨C₁, A₁, 𝔪N, by rw [hC₁]; nlinarith, by rw [hA₁]; linarith, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg V ρ W
  obtain ⟨hY1, hY𝔪, hl2, hβ1, hβinv, hroot, hinvb, hcap, -, -, -, hLT, hLP, hLdet, hK0, -, hKhi,
    hUhi⟩ := hN 𝔪 h𝔪 l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hV1 : 1 ≤ V := le_trans (one_le_pow₀ h𝔪1) hl2
  have hV0 : 0 < V := by linarith
  have h𝔪V : 𝔪 ≤ V := le_trans (le_self_pow₀ h𝔪1 (by norm_num)) hl2
  obtain ⟨hρ0, hρle⟩ := cn_rho (V := V) hV1 hc0 haρ (le_trans (h𝔪.trans' hNc) h𝔪V)
  have hγ : (0 : ℝ) < 1 / 𝔪 := one_div_pos.mpr h𝔪0
  have hγ1 : 1 / 𝔪 ≤ V := le_trans (by rw [div_le_one h𝔪0]; exact h𝔪1) hV1
  obtain ⟨⟨hUo, hνc, -⟩, hpU, -, hstep, -, hder⟩ := hbr l E (1 / 𝔪) V ρ p ν₀ hγ le_rfl hβinv
    hroot hinvb hcap hρ0 hρle
  have hcp := hcaps l E (1 / 𝔪) m.im V ρ p ν₀ hγ le_rfl hβinv hγ1 (hβ1.trans hV1)
    (by linarith) (hY𝔪.trans h𝔪V) hroot hinvb hcap hρ0 hρle
  set U : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| <
      1 / (1000 * Ca) * V ^ (-18 : ℝ) * ρ} with hUdef
  set ν : (Site l → ℝ) × ℝ → Site l → ℂ := fun q => (contStep E (1 / 𝔪) ρ q ν₀).getD 0 with hνdef
  -- the radius
  set r := 1 / C₁ * V ^ (-A₁) with hr
  have hVA : ∀ a b : ℝ, a ≤ b → V ^ a ≤ V ^ b := fun a b h => Real.rpow_le_rpow_of_exponent_le hV1 h
  have hr0 : 0 < r := by positivity
  have hrU : r ≤ 1 / (1000 * Ca) * V ^ (-18 : ℝ) * ρ := by
    change r ≤ 1 / (1000 * Ca) * V ^ (-18 : ℝ) * V ^ (-aρ)
    rw [mul_assoc, ← Real.rpow_add hV0]
    exact mul_le_mul (one_div_le_one_div_of_le (by positivity) hb1)
      (hVA _ _ (by rw [hA₁]; linarith)) (by positivity) (by positivity)
  obtain ⟨hWo, hWc, hWn⟩ := cn_W p r
  have hWU : W ⊆ U := fun q hq => lt_of_lt_of_le hq hrU
  have hpW : p ∈ W := by
    change ‖p.1 - p.1‖ + |p.2 - p.2| < r
    simp [hr0]
  -- the caps of `𝓛` and of `(𝓛 + Π)⁻¹` on `W`
  set F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℝ :=
    fun q => (branchCl E (1 / 𝔪) m.im ν q).Lap
    with hF
  have hFp : F p = (clData E (1 / 𝔪) m.im p ν₀).Lap := by
    change (clData E (1 / 𝔪) m.im p (ν p)).Lap = _
    obtain ⟨-, -, hνp, -⟩ := hbr l E (1 / 𝔪) V ρ p ν₀ hγ le_rfl hβinv hroot hinvb hcap hρ0 hρle
    rw [show ν p = ν₀ from hνp]
  have hK₁ : ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3, ∀ a b,
      ‖iteratedFDeriv ℝ j (fun q' => F q' a b) q‖ ≤ M * V ^ A' := fun q hq j hj a b =>
    ((hcp a b).2.2 q (hWU hq) j hj).2.trans
      (mul_le_mul_of_nonneg_right hMd (Real.rpow_nonneg hV0.le _))
  obtain ⟨hKP0, -, -, -, -, -⟩ := cn_K hLT hLP hLdet
  have hcard : (Fintype.card (Site l) : ℝ) = V := cn_card
  have hKp : ∀ a b, |(F p + (constProj : Matrix (Site l) (Site l) ℝ))⁻¹ a b| ≤ 3 * V ^ 2 := by
    intro a b
    rw [hFp, hKP0, Matrix.add_apply]
    have h1 := cn_entry (by obtain ⟨-, -, -, -, -, h⟩ := cn_K hLT hLP hLdet; exact h) hK0
      (cn_le_trans hKhi (by
        have := cn_smul_le hUhi (show (0 : ℝ) ≤ 2 by norm_num)
        rwa [smul_smul] at this)) a b
    have h2 : |(constProj : Matrix (Site l) (Site l) ℝ) a b| ≤ 1 := by
      simp only [constProj, of_apply, abs_inv, Nat.abs_cast]
      exact inv_le_one_of_one_le₀ (by rw [hcard]; exact hV1)
    have h3 : 1 ≤ V ^ 2 := one_le_pow₀ hV1
    calc _ ≤ |offConstInv (clData E (1 / 𝔪) m.im p ν₀).Lap a b| + |(constProj : Matrix (Site l)
          (Site l) ℝ) a b| := abs_add_le _ _
      _ ≤ 2 * V ^ 2 + 1 := add_le_add h1 h2
      _ ≤ 3 * V ^ 2 := by linarith
  have hsmall : (Fintype.card (Site l) : ℝ) ^ 2 * (3 * V ^ 2) * (M * V ^ A' * r) ≤ 1 / 2 := by
    have e : M * V ^ A' * r ≤ (V ^ 4)⁻¹ / 8 := by
      have h1 : r ≤ 1 / (8 * M) * V ^ (-(4 + A')) := by
        exact mul_le_mul (one_div_le_one_div_of_le (by positivity) hb2)
          (hVA _ _ (by rw [hA₁]; linarith)) (by positivity) (by positivity)
      have h2 : V ^ A' * V ^ (-(4 + A')) = (V ^ 4)⁻¹ := by
        rw [← Real.rpow_add hV0, show A' + -(4 + A') = -((4 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_neg hV0.le, Real.rpow_natCast]
      calc M * V ^ A' * r ≤ M * V ^ A' * (1 / (8 * M) * V ^ (-(4 + A'))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (V ^ A' * V ^ (-(4 + A'))) / 8 := by field_simp
        _ = _ := by rw [h2]
    rw [hcard]
    calc V ^ 2 * (3 * V ^ 2) * (M * V ^ A' * r) ≤ V ^ 2 * (3 * V ^ 2) * ((V ^ 4)⁻¹ / 8) :=
          mul_le_mul_of_nonneg_left e (by positivity)
      _ = 3 / 8 := by field_simp
      _ ≤ 1 / 2 := by norm_num
  have hFc : ∀ a b, ContDiffOn ℝ 3 (fun q => F q a b) W := fun a b => (hcp a b).2.1.mono hWU
  have hinvW := cn_Kpert hWo hWc hpW hFc
    (fun q hq a b => hK₁ q hq 1 (by simp) a b) (fun q hq => (hWn q).trans hq.le)
    (by rw [hFp]; exact hLdet) hKp hsmall
  have hK₂ : ∀ q ∈ W, ∀ a b, |(F q + (constProj : Matrix (Site l) (Site l) ℝ))⁻¹ a b| ≤
      6 * V ^ 3 := fun q hq a b => by
    refine ((hinvW q hq).2 a b).trans (le_of_eq ?_)
    rw [hcard]; ring
  have hkc := hkcaps l F W (M * V ^ A') (6 * V ^ 3) hWo hFc (fun q hq => (hinvW q hq).1)
    (one_le_mul_of_one_le_of_one_le hM1 (Real.one_le_rpow hV1 hA'))
    (by nlinarith [one_le_pow₀ (n := 3) hV1]) hK₁ hK₂
  -- the three bounds against `C₁V^{A₁}`
  have hcapK : Ck * (Fintype.card (Site l) : ℝ) ^ 6 * (M * V ^ A') ^ 3 * (6 * V ^ 3) ^ 4 ≤
      C₁ * V ^ A₁ := by
    have e : Ck * (Fintype.card (Site l) : ℝ) ^ 6 * (M * V ^ A') ^ 3 * (6 * V ^ 3) ^ 4 =
        (1296 * Ck * M ^ 3) * V ^ (18 + 3 * A') := by
      rw [hcard, Real.rpow_add hV0, show (18 : ℝ) = ((18 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, show 3 * A' = A' * ((3 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_mul hV0.le, Real.rpow_natCast]
      ring
    rw [e]
    exact mul_le_mul hb5 (hVA _ _ (by rw [hA₁]; linarith)) (by positivity) hC₁0.le
  have hcapν : Cd * V ^ A ≤ C₁ * V ^ A₁ :=
    mul_le_mul hb3 (hVA _ _ (by rw [hA₁]; linarith)) (by positivity) hC₁0.le
  have hcapQ : Cd' * V ^ A' ≤ C₁ * V ^ A₁ :=
    mul_le_mul hb4 (hVA _ _ (by rw [hA₁]; linarith)) (by positivity) hC₁0.le
  refine ⟨fun q hq => by rw [(hstep q (hWU hq)).1]; rfl, fun X hX a b => ?_⟩
  simp only [comparisonNode_obs, Set.mem_insert_iff, Set.mem_singleton_iff] at hX
  rcases hX with rfl | rfl | rfl
  · obtain ⟨h1, h2⟩ := cn_diag hWo (hνc.mono hWU) (Y := m.im) hY1 (by positivity)
      (fun q hq j hj => ((hder q (hWU hq) j hj).1).trans hcapν) a b
    exact ⟨h1, h2⟩
  · exact ⟨(hcp a b).1.mono hWU, fun q hq j hj => ((hcp a b).2.2 q (hWU hq) j hj).1.trans hcapQ⟩
  · obtain ⟨h1, h2⟩ := hkc a b
    obtain ⟨h3, h4⟩ := cn_cast hWo h1 (fun q hq j hj => (h2 q hq j hj).trans hcapK)
    exact ⟨h3, h4⟩

/-! ### Noise and generator calculus -/

open Filter Topology in
/-- A `C²` function of the state is `C²` in `Z` at fixed `s`. -/
private theorem cn_sZ {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- A `C²` function of the state is differentiable in `s` at fixed `Z`. -/
private theorem cn_sS {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : DifferentiableAt ℝ (fun s => F (p.1, s)) p.2 :=
  (hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)

/-- The noise commutes with a real-linear map. -/
private theorem cn_nz_clm (γ : ℝ) (L : ℂ →L[ℝ] ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) (j : Site l) :
    noiseCoef γ (fun p' => L (F p')) p j = L (noiseCoef γ F p j) := by
  simp only [noiseCoef]
  have hd := (cn_sZ hF).differentiableAt (by norm_num)
  have h := (L.hasFDerivAt.comp p.1 hd.hasFDerivAt).fderiv
  simp only [Function.comp_def] at h
  rw [h, ContinuousLinearMap.comp_apply, ← Complex.real_smul, ← Complex.real_smul, L.map_smul]

/-- The generator commutes with a real-linear map. -/
private theorem cn_gen_clm (γ : ℝ) (L : ℂ →L[ℝ] ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    gen γ (fun p' => L (F p')) p = L (gen γ F p) := by
  simp only [gen]
  have h1 := (L.hasFDerivAt.comp_hasDerivAt p.2 (cn_sS hF).hasDerivAt).deriv
  simp only [Function.comp_def] at h1
  have h2 := L.iteratedFDeriv_comp_left (cn_sZ hF) (i := 2) le_rfl
  simp only [Function.comp_def] at h2
  rw [h1, h2]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
  rw [map_add, ← Complex.real_smul, ← Complex.real_smul, L.map_smul, map_sum]

omit [NeZero l] in
open Filter Topology in
/-- The noise only depends on the germ at `p`. -/
private theorem cn_nz_congr (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (h : F =ᶠ[𝓝 p] G) (j : Site l) : noiseCoef γ F p j = noiseCoef γ G p j := by
  have ht : Tendsto (fun Z : Site l → ℝ => (Z, p.2)) (𝓝 p.1) (𝓝 p) := by
    have : Continuous (fun Z : Site l → ℝ => (Z, p.2)) := by fun_prop
    simpa using this.tendsto p.1
  have hZ : (fun Z => F (Z, p.2)) =ᶠ[𝓝 p.1] fun Z => G (Z, p.2) := h.comp_tendsto ht
  simp only [noiseCoef, hZ.fderiv_eq]

/-- The noise of a real multiple. -/
private theorem cn_nz_rsmul (γ r : ℝ) {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (j : Site l) :
    noiseCoef γ (fun p' => (r : ℂ) * F p') p j = (r : ℂ) * noiseCoef γ F p j := by
  have h := cn_nz_clm γ (r • ContinuousLinearMap.id ℝ ℂ) hF j
  simpa [Complex.real_smul] using h

/-- The generator of a real multiple. -/
private theorem cn_gen_rsmul (γ r : ℝ) {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) :
    gen γ (fun p' => (r : ℂ) * F p') p = (r : ℂ) * gen γ F p := by
  have h := cn_gen_clm γ (r • ContinuousLinearMap.id ℝ ℂ) hF
  simpa [Complex.real_smul] using h

open Filter Topology in
/-- The noise of a real symmetric `C²` matrix family is real and symmetric. -/
private theorem cn_Nreal {γ : ℝ} {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℝ}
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
    have h := cn_nz_clm γ (Complex.ofRealCLM.comp Complex.imCLM) (hC a b) y
    have e : (fun p' => (Complex.ofRealCLM.comp Complex.imCLM) ((F p' a b : ℝ) : ℂ)) =
        fun _ => (0 : ℂ) := by
      funext p'; simp
    rw [e] at h
    have h0 : noiseCoef γ (fun _ => (0 : ℂ)) p y = 0 := by simp [noiseCoef]
    rw [h0] at h
    simp only [ContinuousLinearMap.comp_apply, Complex.imCLM_apply, Complex.ofRealCLM_apply]
      at h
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
    exact congrArg Complex.re (cn_nz_congr γ hev y)

/-- A real quadratic form of the real part: `f·(Re M)f = Re(f·Mf)`. -/
private theorem cn_reform (M : Matrix (Site l) (Site l) ℂ) (f : Site l → ℝ) :
    f ⬝ᵥ (M.map Complex.re *ᵥ f) = ((fun i => (f i : ℂ)) ⬝ᵥ (M *ᵥ fun i => (f i : ℂ))).re := by
  simp only [dotProduct, mulVec, Matrix.map_apply, Complex.re_sum, Complex.re_ofReal_mul,
    Complex.re_mul_ofReal]

/-- The real part of a sandwich between real matrices. -/
private theorem cn_re_sand (A B : Matrix (Site l) (Site l) ℝ) (G : Matrix (Site l) (Site l) ℂ) :
    ((A.map fun r => (r : ℂ)) * G * (B.map fun r => (r : ℂ))).map Complex.re =
      A * G.map Complex.re * B := by
  ext a b
  simp only [Matrix.map_apply, Matrix.mul_apply, Complex.re_sum, Complex.re_mul_ofReal,
    Complex.re_ofReal_mul, Finset.sum_mul]

/-- Real matrices cast to `ℂ` multiply as real matrices. -/
private theorem cn_cast_mul (A B : Matrix (Site l) (Site l) ℝ) :
    (A.map fun r => (r : ℂ)) * (B.map fun r => (r : ℂ)) = (A * B).map fun r => (r : ℂ) :=
  (Matrix.map_mul (f := Complex.ofRealHom)).symm

omit [NeZero l] in
/-- The real part of a real matrix cast to `ℂ`. -/
private theorem cn_re_cast (A : Matrix (Site l) (Site l) ℝ) :
    (A.map fun r => (r : ℂ)).map Complex.re = A := by
  ext a b; simp

/-- The form of a finite sum. -/
private theorem cn_form_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix (Site l) (Site l) ℝ)
    (f : Site l → ℝ) : f ⬝ᵥ ((∑ y ∈ s, A y) *ᵥ f) = ∑ y ∈ s, f ⬝ᵥ (A y *ᵥ f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, cn_form_add, ih]

omit [NeZero l] in
/-- The real part of a finite sum. -/
private theorem cn_re_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix (Site l) (Site l) ℂ) :
    (∑ y ∈ s, A y).map Complex.re = ∑ y ∈ s, (A y).map Complex.re := by
  ext a b
  simp [Matrix.sum_apply, Complex.re_sum]

/-- The forms of the inverse rule: for `𝒦 = 𝓛⁻¹` on the range of `Π₀` with `0 ≼ 𝒦 ≼ 2U`,
`|g·(G + 𝓛D𝓛)g| ≤ a₁ g·𝓛g` and `∑_y N_yUN_y ≼ a₂𝓛`, the drift `−𝒦G𝒦 + ∑_y 𝒦N_y𝒦N_y𝒦` is
`Π₀DΠ₀ ± eU` for `e ≥ 2a₁ + 4a₂`. -/
private theorem cn_Kforms {K L U D Gr : Matrix (Site l) (Site l) ℝ}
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
      have := hKU h; rwa [cn_form_smul] at this
    have hKKf : f ⬝ᵥ ((K * Gr * K) *ᵥ f) = g ⬝ᵥ (Gr *ᵥ g) := by
      have := cn_dot_conj K Gr f; rwa [hKT] at this
    have hgLg : g ⬝ᵥ (L *ᵥ g) = f ⬝ᵥ (K *ᵥ f) := by
      have := cn_dot_conj K L f
      rw [hKT, Matrix.mul_assoc, hLK, hKP] at this
      exact this.symm
    have hLg : L *ᵥ g = offConst *ᵥ f := by rw [hg, mulVec_mulVec, hLK]
    have hLDL : g ⬝ᵥ ((L * D * L) *ᵥ g) = f ⬝ᵥ ((offConst * D * offConst) *ᵥ f) := by
      have h1 := cn_dot_conj L D g
      have h2 := cn_dot_conj offConst D f
      rw [hLT] at h1
      rw [cn_offT] at h2
      rw [h1, h2, hLg]
    have hT : ∀ y, f ⬝ᵥ ((K * Nr y * K * Nr y * K) *ᵥ f) =
        (Nr y *ᵥ g) ⬝ᵥ (K *ᵥ (Nr y *ᵥ g)) := fun y => by
      have h1 := cn_dot_conj K (Nr y * K * Nr y) f
      have h2 := cn_dot_conj (Nr y) K g
      rw [hKT] at h1
      rw [hNT] at h2
      rw [show K * Nr y * K * Nr y * K = K * (Nr y * K * Nr y) * K by simp only [Matrix.mul_assoc],
        h1, h2]
    have hT2 : ∀ y, (Nr y *ᵥ g) ⬝ᵥ (K *ᵥ (Nr y *ᵥ g)) ≤
        2 * (g ⬝ᵥ ((Nr y * U * Nr y) *ᵥ g)) := fun y => by
      have h2 := cn_dot_conj (Nr y) U g
      rw [hNT] at h2
      rw [h2]
      exact hKU' _
    have hsum : f ⬝ᵥ ((-(K * Gr * K) + ∑ y, K * Nr y * K * Nr y * K) *ᵥ f) =
        -(g ⬝ᵥ (Gr *ᵥ g)) + ∑ y, (Nr y *ᵥ g) ⬝ᵥ (K *ᵥ (Nr y *ᵥ g)) := by
      rw [cn_form_add, cn_form_sum, ← hKKf, Matrix.neg_mulVec, dotProduct_neg]
      exact congrArg _ (Finset.sum_congr rfl fun y _ => hT y)
    have hfm := hforms g
    rw [cn_form_add, hLDL, hgLg] at hfm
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
        _ = 2 * (g ⬝ᵥ ((∑ y, Nr y * U * Nr y) *ᵥ g)) := by rw [cn_form_sum, Finset.mul_sum]
        _ ≤ 2 * (a₂ * (g ⬝ᵥ (L *ᵥ g))) := by
            have := hinv g; rw [cn_form_smul] at this; linarith
        _ ≤ 4 * a₂ * (f ⬝ᵥ (U *ᵥ f)) := by rw [hgLg]; nlinarith
  refine ⟨fun f => ?_, fun f => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := key f
    have hU := hU0 f
    rw [Matrix.zero_mulVec, dotProduct_zero] at hU
    rw [cn_form_sub, cn_form_smul]
    rw [abs_le] at h1
    nlinarith
  · obtain ⟨h1, h2, h3⟩ := key f
    have hU := hU0 f
    rw [Matrix.zero_mulVec, dotProduct_zero] at hU
    rw [cn_form_add (offConst * D * offConst), cn_form_smul]
    rw [abs_le] at h1
    nlinarith

/-- A symmetric square root `W` of `𝓛̄_r = U_r⁻¹` has `WU_rW = Π₀`. -/
private theorem cn_WUW {U W : Matrix (Site l) (Site l) ℝ} (hUT : Uᵀ = U)
    (hUP : U * constProj = 0) (hUdet : IsUnit (U + constProj).det) (hWT : Wᵀ = W)
    (hWW : W * W = offConstInv U) : W * U * W = offConst := by
  obtain ⟨hinvU, hBP, hPB, hUB, hBU, hBT⟩ := cn_K hUT hUP hUdet
  obtain ⟨hBB, hBdet⟩ := cn_offInv_offInv hUT hUP hUdet
  set B := offConstInv U with hBdef
  have hB0 : LoewnerLe 0 B := by
    rw [← hWW]
    intro f
    rw [Matrix.zero_mulVec, dotProduct_zero]
    have := cn_dot_conj W 1 f
    rw [hWT, Matrix.mul_one, Matrix.one_mulVec] at this
    rw [this]
    exact cn_dot_self_nonneg _
  -- `W` kills constants
  have hW1 : W *ᵥ (fun _ => (1 : ℝ)) = 0 := by
    have hB1 : B *ᵥ (fun _ => (1 : ℝ)) = 0 := by
      have h := congrArg (fun M : Matrix (Site l) (Site l) ℝ => M *ᵥ (fun _ => (1 : ℝ))) hBP
      simp only [Matrix.zero_mulVec, ← mulVec_mulVec] at h
      have hP1 : (constProj : Matrix (Site l) (Site l) ℝ) *ᵥ (fun _ => (1 : ℝ)) =
          fun _ => (1 : ℝ) := by
        ext i
        simp only [mulVec, dotProduct, constProj, of_apply, mul_one, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        exact mul_inv_cancel₀ (cn_card_ne (l := l))
      rwa [hP1] at h
    have h0 : (W *ᵥ (fun _ => (1 : ℝ))) ⬝ᵥ (W *ᵥ (fun _ => (1 : ℝ))) = 0 := by
      have := cn_dot_conj W 1 (fun _ => (1 : ℝ))
      rw [hWT, Matrix.mul_one, Matrix.one_mulVec, hWW, hB1, dotProduct_zero] at this
      exact this.symm
    exact dotProduct_self_eq_zero.mp h0
  have hWP : W * constProj = 0 := by
    ext a b
    have h := congrFun hW1 a
    simp only [mulVec, dotProduct, mul_one, Pi.zero_apply] at h
    simp only [Matrix.mul_apply, constProj, of_apply, Matrix.zero_apply, ← Finset.sum_mul, h,
      zero_mul]
  have hPW : constProj * W = 0 := cn_PX hWT hWP
  -- `W` commutes with `B + Π`, hence with `U + Π = (B + Π)⁻¹`
  have hc : W * (B + constProj) = (B + constProj) * W := by
    rw [Matrix.mul_add, Matrix.add_mul, hWP, hPW, ← hWW, Matrix.mul_assoc]
  have hinvB : (B + constProj)⁻¹ = U + constProj := by
    have := (cn_K hBT hBP hBdet).1
    rw [hBB] at this
    exact this
  have hc' : W * (U + constProj) = (U + constProj) * W := by
    rw [← hinvB]
    have h1 : (B + constProj)⁻¹ * (B + constProj) = 1 := nonsing_inv_mul _ hBdet
    have h2 : (B + constProj) * (B + constProj)⁻¹ = 1 := mul_nonsing_inv _ hBdet
    calc W * (B + constProj)⁻¹ = (B + constProj)⁻¹ * (B + constProj) * W * (B + constProj)⁻¹ := by
          rw [h1, Matrix.one_mul]
      _ = (B + constProj)⁻¹ * (W * (B + constProj)) * (B + constProj)⁻¹ := by
          rw [hc]; simp only [Matrix.mul_assoc]
      _ = (B + constProj)⁻¹ * W := by rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
  have hUc : W * U = U * W := by
    have := hc'
    rw [Matrix.mul_add, Matrix.add_mul, hWP, hPW, add_zero, add_zero] at this
    exact this
  rw [hUc, Matrix.mul_assoc, hWW, hUB]

/-- Drifts and noise brackets at a state of the prefix where the node conditions hold, along
the continuation step from `ν₀`, `γ = 1/𝔪`, `ε = J₀/K`, `b₂ = ε^{2/3} + ε`:
the field `|𝓛(ν_x/Y)| ≤ 2‖v‖_∞` with bracket `≤ C₂ε`; `𝓛Q = −Q + Q² + O(C₂(‖v‖_∞ + √ε + ε))`
with both brackets `≤ C₂b₂` ((13.12) [cl:analytic]); `Re 𝓛𝒦 = Π₀Γ⁻¹Π₀ ± eU_s` with
`e = C₂(‖v‖_∞ + √ε + b₂ + 𝔪^{−1/2})` (the inverse rule, (13.11) [cl:forms], (13.13)
[cl:inverse]), and for `r ≥ s` and a symmetric `W` with `W² = 𝓛̄_r` the bracket
`∑_y(W N_y W)² ≼ C₂(b₂ + 𝔪^{−1/2})Π₀` of (13.14) [cl:primitive]. -/
theorem comparisonNode_drift (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ →
    ∃ C₂ 𝔪₁ : ℝ, 0 < C₂ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ CT * Real.log 𝔪 →
    comparisonNode_margin E 𝔪 cg m p ν₀ →
    let γ := 1 / 𝔪
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let d := clData E γ m.im p ν₀
    let d0 := clData E γ m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    let ε := d.J 0 / d.m
    let b₂ := ε ^ (2 / 3 : ℝ) + ε
    let Fν := comparisonNode_fn E γ m.im ρ (fun d => diagonal d.ν) ν₀
    let FQ := comparisonNode_fn E γ m.im ρ (fun d => analyticQ d.G d.β) ν₀
    let FK := comparisonNode_fn E γ m.im ρ (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) ν₀
    let e := C₂ * (supNorm d.v + Real.sqrt ε + b₂ + 𝔪 ^ (-(1 / 2 : ℝ)))
    let Γi := offConst * diagonal (fun x => (d.mass x)⁻¹) * offConst
    (∀ x, ‖genM γ Fν p x x‖ ≤ 2 * supNorm d.v) ∧
      (∀ x, ∑ y, ‖noiseM γ Fν p y x x‖ ^ 2 ≤ C₂ * ε) ∧
      OpNormLe (genM γ FQ p - (-FQ p + FQ p * FQ p)) (C₂ * (supNorm d.v + Real.sqrt ε + ε)) ∧
      OpNormLe (∑ y, (noiseM γ FQ p y)ᴴ * noiseM γ FQ p y) (C₂ * b₂) ∧
      OpNormLe (∑ y, noiseM γ FQ p y * (noiseM γ FQ p y)ᴴ) (C₂ * b₂) ∧
      LoewnerLe (Γi - e • refU d0.Lap c₀ p.2) ((genM γ FK p).map Complex.re) ∧
      LoewnerLe ((genM γ FK p).map Complex.re) (Γi + e • refU d0.Lap c₀ p.2) ∧
      ∀ r : ℝ, p.2 ≤ r → ∀ W : Matrix (Site l) (Site l) ℝ, Wᵀ = W →
        W * W = refL d0.Lap c₀ r →
        LoewnerLe (∑ y, (W * (noiseM γ FK p y).map Complex.re * W) *
            (W * (noiseM γ FK p y).map Complex.re * W))
          ((C₂ * (b₂ + 𝔪 ^ (-(1 / 2 : ℝ)))) • offConst) := by
  intro haE hcg hCL hCT haρ
  obtain ⟨𝔪N, hN3, hNc, hN⟩ := cn_node aE cg Cg CL CT haE hcg hCL hCT
  have hc0 : 0 < min 1 cg := lt_min one_pos hcg
  have hCa : 1 ≤ 4 / min 1 cg := by
    rw [le_div_iff₀ hc0]; linarith [min_le_left 1 cg]
  have ha : (0 : ℝ) < 2 * CL + 10 := by linarith
  obtain ⟨Cd, A, -, -, hbr⟩ := contStep_branch (4 / min 1 cg) hCa
  obtain ⟨Cd', A', -, -, hcaps⟩ := branch_caps (4 / min 1 cg) hCa
  obtain ⟨Cw, hCw, hwarm⟩ := warm_inverse (4 / min 1 cg) (2 * CL + 10) hCa ha
  obtain ⟨Cf, hCf, hforms⟩ := cl_forms (4 / min 1 cg) (2 * CL + 10) hCa ha
  obtain ⟨Can, hCan, hanal⟩ := cl_analytic (4 / min 1 cg) (2 * CL + 10) hCa ha
  obtain ⟨Ci, 𝔪i, hCi, hinv⟩ := cl_inverse (4 / min 1 cg) (2 * CL + 10) cg Cg aE CL hCa ha hcg haE
  set C₂ := 2 * Cw + Can + 2 * Cf + 4 * Ci + 2 with hC₂
  refine ⟨C₂, max 𝔪N 𝔪i, by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg γ ρ d d0 c₀ ε b₂ Fν FQ FK e Γi
  obtain ⟨hY1, hY𝔪, hl2, hβ1, hβinv, hroot, hinvb, hcap, hinvd, hps, hy, hLT, hLP, hLdet, hK0,
    hKlo, hKhi, -⟩ := hN 𝔪 ((le_max_left _ _).trans h𝔪) l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  have h𝔪N := (le_max_left _ _).trans h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY0 : 0 < m.im := by linarith
  set V := (l : ℝ) ^ 2 with hV
  have hV1 : 1 ≤ V := le_trans (one_le_pow₀ h𝔪1) hl2
  have h𝔪V : 𝔪 ≤ V := le_trans (le_self_pow₀ h𝔪1 (by norm_num)) hl2
  obtain ⟨hρ0, hρle⟩ := cn_rho (V := V) hV1 hc0 haρ (le_trans (h𝔪N.trans' hNc) h𝔪V)
  have hγ : (0 : ℝ) < γ := one_div_pos.mpr h𝔪0
  have hγ1 : γ ≤ V := le_trans (by rw [div_le_one h𝔪0]; exact h𝔪1) hV1
  obtain ⟨hbranch, hpU, hνp, -, -, -⟩ := hbr l E γ V ρ p ν₀ hγ le_rfl hβinv hroot hinvb hcap
    hρ0 hρle
  have hcp := hcaps l E γ m.im V ρ p ν₀ hγ le_rfl hβinv hγ1 (hβ1.trans hV1)
    hY0 (hY𝔪.trans h𝔪V) hroot hinvb hcap hρ0 hρle
  set U : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| <
      1 / (1000 * (4 / min 1 cg)) * V ^ (-18 : ℝ) * ρ} with hUdef
  set ν : (Site l → ℝ) × ℝ → Site l → ℂ := fun q => (contStep E γ ρ q ν₀).getD 0 with hνdef
  have hUo : IsOpen U := hbranch.1
  have hcl : branchCl E γ m.im ν p = d := congrArg (clData E γ m.im p) hνp
  have hst : BranchState E γ m.im (2 * CL + 10) (4 / min 1 cg) 𝔪 ν U p :=
    ⟨hγ, hY0, by linarith, hbranch, hpU, by rw [hcl]; exact hinvd, by rw [hcl]; exact hps⟩
  -- common facts
  obtain ⟨hmass, -, -⟩ := cn_lap (E := E) hγ hY0 hroot
  have hdm : 0 < d.m := by change 0 < 1 / (γ * m.im); positivity
  have hε0 : 0 ≤ ε := by
    refine div_nonneg (Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ => ?_) hdm.le
    simp only [mul_zero, pow_zero, mul_one]
    exact mul_nonneg (hmass b).le (sq_nonneg _)
  have hsv : 0 ≤ supNorm d.v := Real.iSup_nonneg fun x => norm_nonneg _
  have hm12 : 0 ≤ 𝔪 ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg h𝔪0.le _
  have hb₂ : ε ≤ b₂ := le_add_of_nonneg_left (Real.rpow_nonneg hε0 _)
  have hb₂0 : 0 ≤ b₂ := hε0.trans hb₂
  have hsqε : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg _
  -- the field
  have hbd : branchData (1 / γ) E γ ν p = branchData (1 / γ) E γ (fun _ => ν₀) p := by
    simp only [branchData, hνp]
  have hdetb : IsUnit (1 - (branchData (1 / γ) E γ ν p).Qd).det := by rw [hbd]; exact hinvb.1
  obtain ⟨-, -, -, hyb, -⟩ := branchCl_scale (E := E) hγ hY0 ν p
  obtain ⟨-, -, hub, -, -, -, hvb, -⟩ := branchCl_unitFree (E := E) hγ hY0 ν p
  rw [hcl] at hyb hub hvb
  have hν2 : ContDiffAt ℝ 2 ν p :=
    (hbranch.2.1.contDiffAt (hUo.mem_nhds hpU)).of_le (by norm_num)
  have hνx : ∀ x, ContDiffAt ℝ 2 (fun q => ν q x) p := fun x =>
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Site l => ℂ) (n := 2) x).contDiffAt.comp p hν2
  have hFν : ∀ x, (fun q => Fν q x x) = fun q => ((m.im⁻¹ : ℝ) : ℂ) * ν q x := fun x => by
    funext q
    simp only [Fν, comparisonNode_fn, diagonal_apply_eq, clData]
    rw [div_eq_inv_mul, Complex.ofReal_inv]
  have hgenν : ∀ x, genM γ Fν p x x = ((d.y x : ℝ) : ℂ) * d.v x := fun x => by
    have h := (branch_response hγ hbranch hpU hdetb x x x).2.1
    simp only [genM, of_apply]
    rw [hFν x, cn_gen_rsmul γ _ (hνx x), h, hyb, hvb]
    push_cast
    field_simp
  have hnzν : ∀ j x, noiseM γ Fν p j x x = ((d.y x : ℝ) : ℂ) * d.u j x := fun j x => by
    have h := (branch_response hγ hbranch hpU hdetb j x x).1
    simp only [noiseM, of_apply]
    rw [hFν x, cn_nz_rsmul γ _ (hνx x), h, hyb, hub]
    push_cast
    field_simp
  obtain ⟨hH, hHr, hroot', hG'⟩ := cn_root (E := E) (γ := γ) hY0 hroot
  have hdβ : 0 < d.β := by
    change 0 < m.im ^ 2 * remVar γ p.2
    exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
  have hw := (hwarm l _ _ 𝔪 d hH hHr hdβ hdm (by linarith) hroot' hG' hinvd hps).1
  refine ⟨fun x => ?_, fun x => ?_, ?_⟩
  · rw [hgenν, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hy x).1])]
    have h1 : ‖d.v x‖ ≤ supNorm d.v :=
      le_ciSup (f := fun x => ‖d.v x‖) (Set.finite_range _).bddAbove x
    nlinarith [(hy x).2, norm_nonneg (d.v x)]
  · simp only [hnzν, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (show 0 ≤ d.y x by linarith [(hy x).1]), mul_pow, ← Finset.mul_sum]
    have h1 := hw x
    have h2 : d.y x ^ 2 ≤ 2 := by nlinarith [(hy x).1, (hy x).2]
    have h3 : 0 ≤ ∑ j, ‖d.u j x‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    calc d.y x ^ 2 * ∑ j, ‖d.u j x‖ ^ 2 ≤ 2 * (Cw * ε) :=
          mul_le_mul h2 h1 h3 (by norm_num)
      _ ≤ C₂ * ε := by rw [hC₂]; nlinarith
  -- `Q`
  obtain ⟨hQ1, hQ2, hQ3⟩ := hanal l E γ m.im 𝔪 ν U p hst FQ (Or.inl rfl)
  rw [hcl] at hQ1 hQ2 hQ3
  have hC₂an : Can ≤ C₂ := by rw [hC₂]; linarith
  refine ⟨cn_op_mono (by positivity) (mul_le_mul_of_nonneg_right hC₂an (by positivity)) hQ1,
    cn_op_mono (by positivity) (mul_le_mul_of_nonneg_right hC₂an hb₂0) hQ2,
    cn_op_mono (by positivity) (mul_le_mul_of_nonneg_right hC₂an hb₂0) hQ3, ?_⟩
  -- `𝒦`: the inverse rule
  set F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℝ := fun q => (branchCl E γ m.im ν q).Lap
    with hFdef
  have hF2 : ∀ a b, ContDiffOn ℝ 2 (fun q => F q a b) U := fun a b =>
    (hcp a b).2.1.of_le (by norm_num)
  have hFsym : ∀ q ∈ U, (F q)ᵀ = F q := fun q hq => (cn_lap (E := E) hγ hY0 (hbranch.2.2 q hq)).2.1
  have hFP : ∀ q ∈ U, F q * constProj = 0 := fun q hq =>
    (cn_lap (E := E) hγ hY0 (hbranch.2.2 q hq)).2.2
  have hFp : F p = d.Lap := congrArg RespData.Lap hcl
  obtain ⟨hnz, hgen⟩ := offConstInv_rule hγ.le hUo hpU hF2 hFsym hFP (by rw [hFp]; exact hLdet)
  set K := offConstInv d.Lap with hKdef
  set Nr : Site l → Matrix (Site l) (Site l) ℝ := fun y =>
    (noiseM γ (fun q => (F q).map fun r => (r : ℂ)) p y).map Complex.re with hNrdef
  have hNre := fun y => cn_Nreal (γ := γ) hUo hpU hF2 hFsym y
  have hKc : (offConstInv (F p)).map (fun r => (r : ℂ)) = K.map (fun r => (r : ℂ)) := by rw [hFp]
  have hFK : FK = fun q => (offConstInv (F q)).map fun r => (r : ℂ) := rfl
  have hNK : ∀ y, (noiseM γ FK p y).map Complex.re = -(K * Nr y * K) := fun y => by
    rw [hFK, hnz y]
    beta_reduce
    rw [hKc, (hNre y).1, cn_cast_mul, cn_cast_mul, Matrix.map_neg _ (fun a => by simp),
      cn_re_cast]
  set Gr := (genM γ (fun q => (F q).map fun r => (r : ℂ)) p).map Complex.re with hGr
  have hGK : (genM γ FK p).map Complex.re = -(K * Gr * K) + ∑ y, K * Nr y * K * Nr y * K := by
    rw [hFK, hgen]
    beta_reduce
    rw [hKc, Matrix.map_add _ (fun a b => by simp), Matrix.map_neg _ (fun a => by simp),
      cn_re_sand, cn_re_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [(hNre y).1, cn_cast_mul, cn_cast_mul, cn_cast_mul, cn_cast_mul, cn_re_cast]
  -- `𝒦`: the drift
  obtain ⟨-, hKP0, -, hLK, -, hKT⟩ := cn_K hLT hLP hLdet
  have hKP : K * offConst = K := by rw [offConst, Matrix.mul_sub, Matrix.mul_one, hKP0, sub_zero]
  obtain ⟨hUT, hU0, hUP, hUdet⟩ := refU_facts 𝔪 h𝔪0 l E m cg Cg hcg hm hgap p.2 hs0
  have hLc : branchLap E γ m.im ν p = d.Lap.map (fun r => (r : ℂ)) := by
    change (branchCl E γ m.im ν p).Lap.map _ = _
    rw [hcl]
  have hforms' : ∀ g : Site l → ℝ,
      |g ⬝ᵥ ((Gr + d.Lap * diagonal (fun x => (d.mass x)⁻¹) * d.Lap) *ᵥ g)| ≤
        Cf * (supNorm d.v + Real.sqrt ε + ε) * (g ⬝ᵥ (d.Lap *ᵥ g)) := fun g => by
    have h := hforms l E γ m.im 𝔪 ν U p hst g
    rw [hLc, hcl] at h
    refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans h)
    rw [← cn_reform, Matrix.map_add _ (fun a b => by simp),
      show (diagonal fun x => (((d.mass x)⁻¹ : ℝ) : ℂ)) =
        (diagonal fun x => (d.mass x)⁻¹).map (fun r => (r : ℂ)) from
        (Matrix.diagonal_map (by simp)).symm,
      cn_cast_mul, cn_cast_mul, cn_re_cast]
    rfl
  have hci := hinv 𝔪 ((le_max_right _ _).trans h𝔪) l hl hlC E hE m hm hgap ν U p hst hs0
  obtain ⟨hci1, hci2⟩ := hci
    (by rw [hcl]; exact fun x => ⟨by linarith [(hy x).1], by linarith [(hy x).2]⟩)
    (by rw [hcl]; exact hKlo) (by rw [hcl]; exact hKhi)
  have hci1' : LoewnerLe (∑ j, Nr j * refU d0.Lap c₀ p.2 * Nr j)
      ((Ci * (ε ^ (2 / 3 : ℝ) + ε + 𝔪 ^ (-(1 / 2 : ℝ)))) • d.Lap) := by
    have h := hci1
    rw [hcl] at h
    exact h
  have hci2' : ∀ r : ℝ, p.2 ≤ r → LoewnerLe (K * refL d0.Lap c₀ r * K) ((2 : ℝ) • K) →
      LoewnerLe (∑ j, (K * Nr j * K) * refL d0.Lap c₀ r * (K * Nr j * K))
        ((Ci * (ε ^ (2 / 3 : ℝ) + ε + 𝔪 ^ (-(1 / 2 : ℝ)))) • refU d0.Lap c₀ r) := by
    have h := hci2
    rw [hcl] at h
    exact h
  have hX1 : supNorm d.v + Real.sqrt ε + ε ≤
      supNorm d.v + Real.sqrt ε + b₂ + 𝔪 ^ (-(1 / 2 : ℝ)) := by linarith
  have hX2 : ε ^ (2 / 3 : ℝ) + ε + 𝔪 ^ (-(1 / 2 : ℝ)) ≤
      supNorm d.v + Real.sqrt ε + b₂ + 𝔪 ^ (-(1 / 2 : ℝ)) := by
    change b₂ + 𝔪 ^ (-(1 / 2 : ℝ)) ≤ _; linarith
  have he : 2 * (Cf * (supNorm d.v + Real.sqrt ε + ε)) +
      4 * (Ci * (ε ^ (2 / 3 : ℝ) + ε + 𝔪 ^ (-(1 / 2 : ℝ)))) ≤ e := by
    change _ ≤ C₂ * (supNorm d.v + Real.sqrt ε + b₂ + 𝔪 ^ (-(1 / 2 : ℝ)))
    have h0 : 0 ≤ supNorm d.v + Real.sqrt ε + b₂ + 𝔪 ^ (-(1 / 2 : ℝ)) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hX1 hCf.le
    have h2 := mul_le_mul_of_nonneg_left hX2 hCi.le
    have h3 : (2 * Cf + 4 * Ci) * (supNorm d.v + Real.sqrt ε + b₂ + 𝔪 ^ (-(1 / 2 : ℝ))) ≤
        C₂ * (supNorm d.v + Real.sqrt ε + b₂ + 𝔪 ^ (-(1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_right (by rw [hC₂]; linarith) h0
    linarith
  obtain ⟨hlo, hhi⟩ := cn_Kforms (Gr := Gr) (Nr := Nr) hKT hLT hLK hKP hK0 hKhi hU0
    (fun y => (hNre y).2) hforms' hci1' (by positivity) (by positivity) he
  rw [← hGK] at hlo hhi
  refine ⟨hlo, hhi, fun r hr W hWT hWW => ?_⟩
  -- the bracket
  obtain ⟨hUrT, -, hUrP, hUrdet⟩ := refU_facts 𝔪 h𝔪0 l E m cg Cg hcg hm hgap r (hs0.trans hr)
  have hc₀ : 0 < c₀ := div_pos
    (by change 0 < m.im ^ 2 * remVar γ 0; rw [remVar]; positivity)
    (by change 0 < 1 / (γ * m.im); positivity)
  have hUsr : LoewnerLe (refU d0.Lap c₀ p.2) (refU d0.Lap c₀ r) := fun f => by
    rw [refU, refU, cn_form_add, cn_form_add, cn_form_smul, cn_form_smul]
    have h0 := cn_off_nonneg f
    rw [Matrix.zero_mulVec, dotProduct_zero] at h0
    have h1 : c₀⁻¹ * (Real.exp p.2 - 1) ≤ c₀⁻¹ * (Real.exp r - 1) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.exp_le_exp.mpr hr]) (inv_pos.mpr hc₀).le
    have := mul_le_mul_of_nonneg_right h1 h0
    linarith
  have hKr : LoewnerLe K ((2 : ℝ) • refU d0.Lap c₀ r) :=
    cn_le_trans hKhi (cn_smul_le hUsr (by norm_num))
  have hsand := loewner_sandwich (by norm_num : (0 : ℝ) ≤ 2) hKT hUrT hK0 hKP0 hUrP hUrdet hKr
  have hb := loewner_conj W (hci2' r hr hsand)
  have eL : ∑ y, W * (noiseM γ FK p y).map Complex.re * W *
      (W * (noiseM γ FK p y).map Complex.re * W) =
      Wᵀ * (∑ j, K * Nr j * K * refL d0.Lap c₀ r * (K * Nr j * K)) * W := by
    rw [hWT, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hNK y, ← hWW]
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  have eR : Wᵀ * ((Ci * (ε ^ (2 / 3 : ℝ) + ε + 𝔪 ^ (-(1 / 2 : ℝ)))) • refU d0.Lap c₀ r) * W =
      (Ci * (ε ^ (2 / 3 : ℝ) + ε + 𝔪 ^ (-(1 / 2 : ℝ)))) • offConst := by
    rw [hWT, Matrix.mul_smul, Matrix.smul_mul, cn_WUW hUrT hUrP hUrdet hWT hWW]
  rw [← eL, eR] at hb
  refine cn_le_trans hb (cn_smul_mono cn_off_nonneg ?_)
  change Ci * (b₂ + 𝔪 ^ (-(1 / 2 : ℝ))) ≤ C₂ * (b₂ + 𝔪 ^ (-(1 / 2 : ℝ)))
  exact mul_le_mul_of_nonneg_right (by rw [hC₂]; linarith) (by positivity)

/-- The leading coefficient of the drift of `𝒦` (§13.2, after (13.13) [cl:inverse]): with
`c₀ = γ²Y³` the constant of (13.1) [cl:reference] and `|y − 1| ≤ δ ≤ 1/8`,
`(1 − 3δ)(e^s/c₀)Π₀ ≼ Π₀Γ⁻¹Π₀ ≼ (1 + 3δ)(e^s/c₀)Π₀`. -/
theorem clData_massInv {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) (m : ℂ)
    (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) {δ : ℝ} (hδ : δ ≤ 1 / 8)
    (hy : ∀ x, |(clData E γ Y p ν).y x - 1| ≤ δ) :
    let d := clData E γ Y p ν
    let d0 := clData E γ Y ((0 : Site l → ℝ), 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    LoewnerLe (((1 - 3 * δ) * (Real.exp p.2 / c₀)) • offConst)
        (offConst * diagonal (fun x => (d.mass x)⁻¹) * offConst) ∧
      LoewnerLe (offConst * diagonal (fun x => (d.mass x)⁻¹) * offConst)
        (((1 + 3 * δ) * (Real.exp p.2 / c₀)) • offConst) := by
  intro d d0 c₀
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hy (Classical.arbitrary _))
  have hc₀ : c₀ = γ ^ 2 * Y ^ 3 := by
    simp only [c₀, d0, clData, remVar, neg_zero, Real.exp_zero, mul_one]
    field_simp
  have hc0 : 0 < c₀ := by rw [hc₀]; positivity
  have hmass : ∀ x, (d.mass x)⁻¹ = (Real.exp p.2 / c₀) * (d.y x ^ 2)⁻¹ := fun x => by
    have e : d.mass x = c₀ * Real.exp (-p.2) * d.y x ^ 2 := by
      rw [hc₀]
      simp only [d, RespData.mass, RespData.h, clData, remVar]
      field_simp
    rw [e, Real.exp_neg]
    field_simp
  set Ex : ℝ := Real.exp p.2 / c₀ with hEx
  have hE0 : 0 < Ex := div_pos (Real.exp_pos _) hc0
  have hb : ∀ x, (1 - 3 * δ) * Ex ≤ (d.mass x)⁻¹ ∧ (d.mass x)⁻¹ ≤ (1 + 3 * δ) * Ex := fun x => by
    have h1 := hy x
    rw [abs_le] at h1
    set y := d.y x
    have hy0 : 0 < y := by linarith
    have hy2 : 0 < y ^ 2 := by positivity
    have hl : 1 - 3 * δ ≤ 1 / y ^ 2 := by
      rw [le_div_iff₀ hy2]
      nlinarith [mul_nonneg hδ0 hδ0, mul_nonneg (mul_nonneg hδ0 hδ0) hδ0]
    have hu : 1 / y ^ 2 ≤ 1 + 3 * δ := by
      rw [div_le_iff₀ hy2]
      nlinarith [mul_nonneg hδ0 hδ0, mul_nonneg (mul_nonneg hδ0 hδ0) hδ0]
    rw [hmass x, ← one_div]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hl hE0.le,
      mul_le_mul_of_nonneg_left hu hE0.le]
  have hform : ∀ f : Site l → ℝ,
      f ⬝ᵥ ((offConst * diagonal (fun x => (d.mass x)⁻¹) * offConst) *ᵥ f) =
        ∑ x, (d.mass x)⁻¹ * ((offConst *ᵥ f) x * (offConst *ᵥ f) x) := fun f => by
    have h := cn_dot_conj offConst (diagonal (fun x => (d.mass x)⁻¹)) f
    rw [cn_offT] at h
    rw [h]
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hform0 : ∀ (t : ℝ) (f : Site l → ℝ), f ⬝ᵥ ((t • offConst) *ᵥ f) =
      ∑ x, t * ((offConst *ᵥ f) x * (offConst *ᵥ f) x) := fun t f => by
    rw [cn_form_smul, cn_off_form, dotProduct, Finset.mul_sum]
  refine ⟨fun f => ?_, fun f => ?_⟩
  · rw [hform0, hform]
    exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_right (hb x).1 (mul_self_nonneg _)
  · rw [hform0, hform]
    exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_right (hb x).2 (mul_self_nonneg _)

end Anderson2D.Evol
