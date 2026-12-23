module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Weighted resolvent bounds and three lines

Bounds for `W(z) λ(L − iλ)⁻¹ W(−z)` under exponential weights when the width `λ` changes, the
gain `a^{−.45}` on columns, the three-lines interpolation for conjugation by a positive diagonal,
and the moving weight of Section 8.4.
-/

@[expose] public section

open Matrix

noncomputable section

namespace Anderson2D.Warm

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `C_t = (L − itI)⁻¹` for a real symmetric `L` (§8.3.1: `C_λ = (L − iλ)⁻¹`). -/
def Cw (L : Matrix κ κ ℝ) (t : ℝ) : Matrix κ κ ℂ :=
  (L.map (fun r => (r : ℂ)) - (Complex.I * t) • (1 : Matrix κ κ ℂ))⁻¹

/-- `W(z) = diag(e^{zφ})`. -/
def Wz (φ : κ → ℝ) (z : ℂ) : Matrix κ κ ℂ := diagonal fun x => Complex.exp (z * φ x)

/-- The positive diagonal `W^r = diag(w^r)`. -/
def Dg (w : κ → ℝ) (r : ℝ) : Matrix κ κ ℂ := diagonal fun x => ((w x ^ r : ℝ) : ℂ)

/-- `‖M‖_{2→2} ≤ t` on `ℂ^κ`. -/
def OpLe (M : Matrix κ κ ℂ) (t : ℝ) : Prop :=
  ∀ x, ∑ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ t ^ 2 * ∑ a, ‖x a‖ ^ 2

/-! ### Operator norms, weights and resolvents -/

section Aux

open scoped Matrix.Norms.L2Operator

open Complex (I)

omit [DecidableEq κ] in
private lemma sum_sq_eq (x : κ → ℂ) : ∑ a, ‖x a‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]

private lemma opLe_of_norm_le {M : Matrix κ κ ℂ} {t : ℝ} (h : ‖M‖ ≤ t) : OpLe M t := by
  intro x
  rw [sum_sq_eq, sum_sq_eq]
  have h1 : ‖WithLp.toLp 2 (M *ᵥ x)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 x‖ := by
    rw [← toEuclideanCLM_toLp, cstar_norm_def]
    exact ContinuousLinearMap.le_opNorm _ _
  have h0 : 0 ≤ ‖M‖ := norm_nonneg _
  calc ‖WithLp.toLp 2 (M *ᵥ x)‖ ^ 2 ≤ (‖M‖ * ‖WithLp.toLp 2 x‖) ^ 2 := by gcongr
    _ ≤ (t * ‖WithLp.toLp 2 x‖) ^ 2 := by gcongr
    _ = t ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 := by ring

private lemma norm_le_of_opLe {M : Matrix κ κ ℂ} {t : ℝ} (ht : 0 ≤ t) (h : OpLe M t) :
    ‖M‖ ≤ t := by
  rw [cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ ht fun x => ?_
  have hx := h (WithLp.ofLp x)
  rw [sum_sq_eq, sum_sq_eq] at hx
  have e : toEuclideanCLM (n := κ) (𝕜 := ℂ) M x = WithLp.toLp 2 (M *ᵥ WithLp.ofLp x) := rfl
  rw [e]
  have hx' : ‖WithLp.toLp 2 (M *ᵥ WithLp.ofLp x)‖ ^ 2 ≤ (t * ‖x‖) ^ 2 := by
    simpa [mul_pow] using hx
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hx'

omit [DecidableEq κ] in
private lemma opLe_mono {M : Matrix κ κ ℂ} {s t : ℝ} (h : OpLe M s) (hs : 0 ≤ s) (hst : s ≤ t) :
    OpLe M t := fun x => (h x).trans (by gcongr)

private lemma norm_one_le : ‖(1 : Matrix κ κ ℂ)‖ ≤ 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp

omit [Fintype κ] [DecidableEq κ] in
private lemma real_smul_eq (r : ℝ) (M : Matrix κ κ ℂ) : r • M = (r : ℂ) • M := by
  ext i j
  simp [Complex.real_smul]

omit [DecidableEq κ] in
/-- Column version of `OpLe`. -/
private lemma col_opLe {P Q : Matrix κ κ ℂ} {t : ℝ} (hP : OpLe P t) (x : κ) :
    ∑ y, ‖(P * Q) y x‖ ^ 2 ≤ t ^ 2 * ∑ y, ‖Q y x‖ ^ 2 := by
  simpa [Matrix.mul_apply, mulVec, dotProduct] using hP (fun z => Q z x)

/-! #### Exponential weights -/

private lemma Wz_mul (φ : κ → ℝ) (z w : ℂ) : Wz φ z * Wz φ w = Wz φ (z + w) := by
  simp only [Wz, diagonal_mul_diagonal, ← Complex.exp_add, add_mul]

omit [Fintype κ] in
private lemma Wz_zero (φ : κ → ℝ) : Wz φ 0 = 1 := by
  simp [Wz]

private lemma Wz_neg_mul (φ : κ → ℝ) (z : ℂ) : Wz φ (-z) * Wz φ z = 1 := by
  rw [Wz_mul, neg_add_cancel, Wz_zero]

private lemma norm_Wz_le (φ : κ → ℝ) (z : ℂ) {R : ℝ} (hz : |z.re| ≤ R) :
    ‖Wz φ z‖ ≤ Real.exp (R * ∑ y, |φ y|) := by
  rw [Wz, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => ?_
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  have hre : (z * (φ x : ℂ)).re = z.re * φ x := by simp
  rw [hre]
  have h1 : |φ x| ≤ ∑ y, |φ y| :=
    Finset.single_le_sum (f := fun y => |φ y|) (fun y _ => abs_nonneg _) (Finset.mem_univ x)
  calc z.re * φ x ≤ |z.re * φ x| := le_abs_self _
    _ = |z.re| * |φ x| := abs_mul _ _
    _ ≤ R * ∑ y, |φ y| := mul_le_mul hz h1 (abs_nonneg _) ((abs_nonneg _).trans hz)

private lemma norm_Wz_I_le (φ : κ → ℝ) (t : ℝ) : ‖Wz φ (I * t)‖ ≤ 1 := by
  simpa using norm_Wz_le φ (I * t) (R := 0) (by simp)

private lemma Wz_eq_sum (φ : κ → ℝ) (z : ℂ) :
    Wz φ z = ∑ x, Complex.exp (z * φ x) • Matrix.single x x (1 : ℂ) := by
  ext i j
  rw [Matrix.sum_apply]
  by_cases hij : i = j
  · subst hij
    simp [Wz, Matrix.single_apply]
  · simp only [Wz, Matrix.single_apply, diagonal_apply_ne _ hij, Matrix.smul_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    refine (Finset.sum_eq_zero fun c _ => ?_).symm
    rw [ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩
    exact absurd rfl hij

private lemma differentiable_conj (φ : κ → ℝ) (T : Matrix κ κ ℂ) :
    Differentiable ℂ (fun z : ℂ => Wz φ z * T * Wz φ (-z)) := by
  have e : (fun z : ℂ => Wz φ z) =
      fun z => ∑ x, Complex.exp (z * φ x) • Matrix.single x x (1 : ℂ) := by
    funext z
    exact Wz_eq_sum φ z
  have hW : Differentiable ℂ (fun z : ℂ => Wz φ z) := by
    rw [e]
    exact Differentiable.fun_sum fun x _ =>
      ((differentiable_id.mul_const _).cexp).smul_const _
  exact (hW.mul_const T).mul (hW.comp differentiable_neg)

private lemma conj_line (φ : κ → ℝ) (T : Matrix κ κ ℂ) (s t : ℝ) :
    ‖Wz φ (s + I * t) * T * Wz φ (-(s + I * t))‖ ≤ ‖Wz φ s * T * Wz φ (-s)‖ := by
  have e1 : Wz φ (s + I * t) = Wz φ (I * t) * Wz φ s := by rw [Wz_mul, add_comm]
  have e2 : Wz φ (-(s + I * t)) = Wz φ (-s) * Wz φ (I * ((-t : ℝ) : ℂ)) := by
    rw [Wz_mul]; congr 1; push_cast; ring
  rw [e1, e2]
  have e3 : Wz φ (I * t) * Wz φ s * T * (Wz φ (-s) * Wz φ (I * ((-t : ℝ) : ℂ))) =
      Wz φ (I * t) * (Wz φ s * T * Wz φ (-s)) * Wz φ (I * ((-t : ℝ) : ℂ)) := by
    simp only [mul_assoc]
  rw [e3]
  calc _ ≤ ‖Wz φ (I * t)‖ * ‖Wz φ s * T * Wz φ (-s)‖ * ‖Wz φ (I * ((-t : ℝ) : ℂ))‖ :=
        norm_mul₃_le
    _ ≤ 1 * ‖Wz φ s * T * Wz φ (-s)‖ * 1 := by
        gcongr
        · exact norm_Wz_I_le φ t
        · exact norm_Wz_I_le φ (-t)
    _ = _ := by ring

/-- Hadamard's three lines for `z ↦ W(z)TW(−z)` on the strip `l ≤ Re z ≤ u`. -/
private lemma strip_bound (φ : κ → ℝ) (T : Matrix κ κ ℂ) {l u a b : ℝ} (hlu : l < u)
    (ha : ‖Wz φ l * T * Wz φ (-l)‖ ≤ a) (hb : ‖Wz φ u * T * Wz φ (-u)‖ ≤ b) {z : ℂ}
    (hz : z.re ∈ Set.Icc l u) :
    ‖Wz φ z * T * Wz φ (-z)‖ ≤
      a ^ (1 - (z.re - l) / (u - l)) * b ^ ((z.re - l) / (u - l)) := by
  refine Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := fun z : ℂ => Wz φ z * T * Wz φ (-z)) hlu hz (differentiable_conj φ T).diffContOnCl
    ?_ ?_ ?_
  · set R := |l| + |u|
    refine ⟨Real.exp (R * ∑ y, |φ y|) * ‖T‖ * Real.exp (R * ∑ y, |φ y|), ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hw' : l ≤ w.re ∧ w.re ≤ u := hw
    have hre : |w.re| ≤ R := by
      rw [abs_le]
      constructor <;> cases abs_cases l <;> cases abs_cases u <;> linarith [hw'.1, hw'.2]
    have hre' : |(-w).re| ≤ R := by simpa using hre
    calc (norm ∘ fun z : ℂ => Wz φ z * T * Wz φ (-z)) w
        ≤ ‖Wz φ w‖ * ‖T‖ * ‖Wz φ (-w)‖ := norm_mul₃_le
      _ ≤ _ := by
        gcongr
        · exact norm_Wz_le φ w hre
        · exact norm_Wz_le φ (-w) hre'
  · intro w hw
    have hw' : w.re = l := hw
    have e : w = (l : ℂ) + I * (w.im : ℂ) := by
      apply Complex.ext <;> simp [hw']
    change ‖Wz φ w * T * Wz φ (-w)‖ ≤ a
    rw [e]
    exact (conj_line φ T l w.im).trans ha
  · intro w hw
    have hw' : w.re = u := hw
    have e : w = (u : ℂ) + I * (w.im : ℂ) := by
      apply Complex.ext <;> simp [hw']
    change ‖Wz φ w * T * Wz φ (-w)‖ ≤ b
    rw [e]
    exact (conj_line φ T u w.im).trans hb

/-! #### Resolvents of a real symmetric matrix -/

/-- The complexification `L ↦ L.map ofReal`. -/
local notation "Lc" L => Matrix.map L (fun r : ℝ => (r : ℂ))

omit [Fintype κ] [DecidableEq κ] in
private lemma herm_of_symm {L : Matrix κ κ ℝ} (hL : L.IsSymm) : (Lc L)ᴴ = Lc L := by
  ext i j
  simp [conjTranspose_apply, hL.apply i j]

/-- `‖(L − it)y‖² = ‖Ly‖² + t²‖y‖²` for real symmetric `L`. -/
private lemma res_norm_sq {L : Matrix κ κ ℝ} (hL : L.IsSymm) (t : ℝ) (y : κ → ℂ) :
    ∑ a, ‖(((Lc L) - (I * t) • (1 : Matrix κ κ ℂ)) *ᵥ y) a‖ ^ 2 =
      (∑ a, ‖((Lc L) *ᵥ y) a‖ ^ 2) + t ^ 2 * ∑ a, ‖y a‖ ^ 2 := by
  have hH : (Lc L).IsHermitian := herm_of_symm hL
  have hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  rw [sum_sq_eq, sum_sq_eq, sum_sq_eq]
  set Y : EuclideanSpace ℂ κ := WithLp.toLp 2 y
  set AY : EuclideanSpace ℂ κ := WithLp.toLp 2 ((Lc L) *ᵥ y)
  have hAY : toEuclideanLin (Lc L) Y = AY := rfl
  have e : WithLp.toLp 2 (((Lc L) - (I * t) • (1 : Matrix κ κ ℂ)) *ᵥ y) =
      AY - (I * t) • Y := by
    rw [sub_mulVec, smul_mulVec, one_mulVec]
    rfl
  rw [e, @norm_sub_sq ℂ, inner_smul_right, norm_smul]
  have hreal : (inner ℂ AY Y).im = 0 := by
    have h1 : inner ℂ AY Y = inner ℂ Y AY := by rw [← hAY]; exact hS Y Y
    have h2 : (starRingEnd ℂ) (inner ℂ AY Y) = inner ℂ AY Y := by
      rw [inner_conj_symm, h1]
    exact Complex.conj_eq_iff_im.1 h2
  have hre : RCLike.re (I * (t : ℂ) * inner ℂ AY Y) = 0 := by
    simp [hreal]
  rw [hre]
  simp only [mul_zero, sub_zero, Complex.norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, one_mul, add_right_inj]
  rw [mul_pow, sq_abs]

private lemma isUnit_res {L : Matrix κ κ ℝ} (hL : L.IsSymm) {t : ℝ} (ht : t ≠ 0) :
    IsUnit ((Lc L) - (I * t) • (1 : Matrix κ κ ℂ)) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have h0 : ((Lc L) - (I * t) • (1 : Matrix κ κ ℂ)) *ᵥ (u - v) = 0 := by
    rw [mulVec_sub, huv, sub_self]
  have h1 := res_norm_sq hL t (u - v)
  rw [h0] at h1
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero] at h1
  have h2 : ∑ a, ‖(u - v) a‖ ^ 2 = 0 := by
    have hp : 0 < t ^ 2 := by positivity
    have hA : 0 ≤ ∑ a, ‖((Lc L) *ᵥ (u - v)) a‖ ^ 2 := by positivity
    have hB : 0 ≤ ∑ a, ‖(u - v) a‖ ^ 2 := by positivity
    nlinarith
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at h2
  funext a
  have := h2 a (Finset.mem_univ a)
  simpa [sub_eq_zero] using this

private lemma res_mul_Cw {L : Matrix κ κ ℝ} (hL : L.IsSymm) {t : ℝ} (ht : t ≠ 0) :
    ((Lc L) - (I * t) • (1 : Matrix κ κ ℂ)) * Cw L t = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_res hL ht))

private lemma Cw_mul_res {L : Matrix κ κ ℝ} (hL : L.IsSymm) {t : ℝ} (ht : t ≠ 0) :
    Cw L t * ((Lc L) - (I * t) • (1 : Matrix κ κ ℂ)) = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_res hL ht))

/-- The resolvent identity `C_s − C_t = i(s − t)C_sC_t`. -/
private lemma Cw_sub {L : Matrix κ κ ℝ} (hL : L.IsSymm) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    Cw L s - Cw L t = (I * ((s - t : ℝ) : ℂ)) • (Cw L s * Cw L t) := by
  have hd : ((Lc L) - (I * t) • (1 : Matrix κ κ ℂ)) - ((Lc L) - (I * s) • (1 : Matrix κ κ ℂ)) =
      (I * ((s - t : ℝ) : ℂ)) • (1 : Matrix κ κ ℂ) := by
    rw [sub_sub_sub_cancel_left, ← sub_smul]
    congr 1
    push_cast
    ring
  calc Cw L s - Cw L t
      = Cw L s * ((Lc L) - (I * t) • (1 : Matrix κ κ ℂ)) * Cw L t -
          Cw L s * ((Lc L) - (I * s) • (1 : Matrix κ κ ℂ)) * Cw L t := by
        rw [mul_assoc, res_mul_Cw hL ht, mul_one, Cw_mul_res hL hs, one_mul]
    _ = Cw L s * (((Lc L) - (I * t) • (1 : Matrix κ κ ℂ)) -
          ((Lc L) - (I * s) • (1 : Matrix κ κ ℂ))) * Cw L t := by
        simp only [Matrix.mul_sub, Matrix.sub_mul]
    _ = _ := by
        rw [hd, mul_smul_comm, mul_one, smul_mul_assoc]

/-- The same identity with the factors in the other order: `C_s − C_t = i(s − t)C_tC_s`. -/
private lemma Cw_sub' {L : Matrix κ κ ℝ} (hL : L.IsSymm) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    Cw L s - Cw L t = (I * ((s - t : ℝ) : ℂ)) • (Cw L t * Cw L s) := by
  have h := Cw_sub hL ht hs
  have e : ((t - s : ℝ) : ℂ) = -((s - t : ℝ) : ℂ) := by push_cast; ring
  rw [e, mul_neg, neg_smul] at h
  rw [← neg_sub, h, neg_neg]

/-- `|t|‖C_t x‖ ≤ ‖x‖`. -/
private lemma Cw_contract {L : Matrix κ κ ℝ} (hL : L.IsSymm) {t : ℝ} (ht : t ≠ 0) (x : κ → ℂ) :
    t ^ 2 * ∑ a, ‖(Cw L t *ᵥ x) a‖ ^ 2 ≤ ∑ a, ‖x a‖ ^ 2 := by
  have h := res_norm_sq hL t (Cw L t *ᵥ x)
  rw [mulVec_mulVec, res_mul_Cw hL ht, one_mulVec] at h
  rw [h]
  have : 0 ≤ ∑ a, ‖((Lc L) *ᵥ (Cw L t *ᵥ x)) a‖ ^ 2 := by positivity
  linarith

/-- `‖tC_t‖ ≤ 1` for `t > 0`. -/
private lemma opLe_smul_Cw {L : Matrix κ κ ℝ} (hL : L.IsSymm) {t : ℝ} (ht : 0 < t) :
    OpLe (t • Cw L t) 1 := by
  intro x
  have h := Cw_contract hL ht.ne' x
  have e : ∀ a, ‖((t • Cw L t) *ᵥ x) a‖ ^ 2 = t ^ 2 * ‖(Cw L t *ᵥ x) a‖ ^ 2 := by
    intro a
    rw [smul_mulVec, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp only [e, ← Finset.mul_sum, one_pow, one_mul]
  exact h

private lemma norm_smul_Cw_le {L : Matrix κ κ ℝ} (hL : L.IsSymm) {t : ℝ} (ht : 0 < t) :
    ‖t • Cw L t‖ ≤ 1 :=
  norm_le_of_opLe zero_le_one (opLe_smul_Cw hL ht)

/-- `D = 1 + i(λ − a)C_λ = (L − ia)C_λ` has norm at most one for `0 < a ≤ λ`. -/
private lemma norm_D_le {L : Matrix κ κ ℝ} (hL : L.IsSymm) {a lam : ℝ} (ha : 0 < a)
    (hal : a ≤ lam) : ‖1 + (I * ((lam - a : ℝ) : ℂ)) • Cw L lam‖ ≤ 1 := by
  have hlam : lam ≠ 0 := (ha.trans_le hal).ne'
  have e : 1 + (I * ((lam - a : ℝ) : ℂ)) • Cw L lam =
      ((Lc L) - (I * a) • (1 : Matrix κ κ ℂ)) * Cw L lam := by
    have : (Lc L) - (I * a) • (1 : Matrix κ κ ℂ) =
        ((Lc L) - (I * lam) • (1 : Matrix κ κ ℂ)) + (I * ((lam - a : ℝ) : ℂ)) • 1 := by
      rw [sub_add, ← sub_smul]
      congr 2
      push_cast
      ring
    rw [this, add_mul, res_mul_Cw hL hlam, smul_mul_assoc, one_mul]
  rw [e]
  refine norm_le_of_opLe zero_le_one fun x => ?_
  rw [← mulVec_mulVec, res_norm_sq hL a, one_pow, one_mul]
  have h := res_norm_sq hL lam (Cw L lam *ᵥ x)
  rw [mulVec_mulVec, res_mul_Cw hL hlam, one_mulVec] at h
  rw [h]
  have h1 : a ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ ha.le hal 2
  have h2 : 0 ≤ ∑ i, ‖(Cw L lam *ᵥ x) i‖ ^ 2 := by positivity
  nlinarith

private lemma diff_identity {M C : Matrix κ κ ℂ} (hMC : M * C = 1) (hCh : Cᴴ * Mᴴ = 1) {c : ℂ}
    (hMh : Mᴴ - M = c • (1 : Matrix κ κ ℂ)) : C - Cᴴ = c • (Cᴴ * C) := by
  calc C - Cᴴ = Cᴴ * Mᴴ * C - Cᴴ * (M * C) := by rw [hCh, one_mul, hMC, mul_one]
    _ = Cᴴ * (Mᴴ - M) * C := by rw [Matrix.mul_sub Cᴴ, Matrix.sub_mul, Matrix.mul_assoc Cᴴ M]
    _ = _ := by rw [hMh, mul_smul_comm, mul_one, smul_mul_assoc]

omit [DecidableEq κ] in
private lemma im_diag_of_identity {C : Matrix κ κ ℂ} {t : ℝ}
    (key : C - Cᴴ = (2 * I * t) • (Cᴴ * C)) (x : κ) :
    (C x x).im = t * ∑ y, ‖C y x‖ ^ 2 := by
  have h := congrFun (congrFun key x) x
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply] at h
  simp only [conjTranspose_apply, smul_eq_mul] at h
  have hsum : ∑ y, star (C y x) * C y x = ((∑ y, ‖C y x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun y _ => Complex.conj_mul' _
  rw [hsum] at h
  generalize (∑ y, ‖C y x‖ ^ 2) = S at h ⊢
  have h2 := congrArg Complex.im h
  simp [Complex.mul_im] at h2
  linarith

/-- `Im (C_t)_xx = t ∑_y |(C_t)_yx|²`. -/
private lemma im_Cw_diag {L : Matrix κ κ ℝ} (hL : L.IsSymm) {t : ℝ} (ht : t ≠ 0) (x : κ) :
    (Cw L t x x).im = t * ∑ y, ‖Cw L t y x‖ ^ 2 := by
  have hMh : ((Lc L) - (I * t) • (1 : Matrix κ κ ℂ))ᴴ - ((Lc L) - (I * t) • (1 : Matrix κ κ ℂ)) =
      (2 * I * t) • (1 : Matrix κ κ ℂ) := by
    simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, herm_of_symm hL]
    rw [sub_sub_sub_cancel_left, ← sub_smul]
    congr 1
    simp [Complex.conj_ofReal]
    ring
  have hCh : (Cw L t)ᴴ * ((Lc L) - (I * t) • (1 : Matrix κ κ ℂ))ᴴ = 1 := by
    rw [← conjTranspose_mul, res_mul_Cw hL ht, conjTranspose_one]
  exact im_diag_of_identity (diff_identity (res_mul_Cw hL ht) hCh hMh) x

/-! #### Positive diagonal weights -/

omit [Fintype κ] in
private lemma Dg_eq_Wz {w : κ → ℝ} (hw : ∀ x, 0 < w x) (r : ℝ) :
    Dg w r = Wz (fun x => Real.log (w x)) r := by
  unfold Dg Wz
  congr 1
  funext x
  rw [Real.rpow_def_of_pos (hw x), Complex.ofReal_exp]
  push_cast
  ring_nf

private lemma Dg_neg_mul {w : κ → ℝ} (hw : ∀ x, 0 < w x) (r : ℝ) : Dg w (-r) * Dg w r = 1 := by
  rw [Dg_eq_Wz hw, Dg_eq_Wz hw, Complex.ofReal_neg, Wz_neg_mul]

private lemma Dg_conj_entry {w : κ → ℝ} (hw : ∀ x, 0 < w x) (r : ℝ) (M : Matrix κ κ ℂ)
    (y x : κ) : ‖(Dg w r * M * Dg w (-r)) y x‖ = w y ^ r * ‖M y x‖ * w x ^ (-r) := by
  simp only [Dg, diagonal_mul, mul_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_pos (Real.rpow_pos_of_pos (hw y) r), abs_of_pos (Real.rpow_pos_of_pos (hw x) _)]

/-! #### Algebraic identities -/

private lemma conj_mul {W W' X Y : Matrix κ κ ℂ} (h : W' * W = 1) :
    (W * X * W') * (W * Y * W') = W * (X * Y) * W' := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc W' W, h, Matrix.one_mul]

private lemma width_algebra {G S T Tz D0 : Matrix κ κ ℂ} {u k : ℂ}
    (h1 : G - k • (G * Tz) = u • Tz) (h2 : u • (T * D0) = S) (h3 : D0 - k • (T * D0) = 1) :
    G = S + u • ((Tz - T) * D0) + k • (G * ((Tz - T) * D0)) := by
  have e1 : k • (G * (Tz * D0)) = G * D0 - u • (Tz * D0) := by
    rw [← Matrix.mul_assoc, ← smul_mul_assoc,
      (show k • (G * Tz) = G - u • Tz by rw [← h1]; abel), Matrix.sub_mul, smul_mul_assoc]
  have e2 : k • (G * (T * D0)) = G * D0 - G := by
    rw [← mul_smul_comm, (show k • (T * D0) = D0 - 1 by rw [← h3]; abel), Matrix.mul_sub,
      Matrix.mul_one]
  rw [Matrix.sub_mul, Matrix.mul_sub, smul_sub, smul_sub, e1, e2, ← h2]
  abel

private lemma col_algebra {V V' Ct Cs : Matrix κ κ ℂ} {c d τ : ℂ} (hV : V' * V = 1)
    (hres : Ct = Cs + d • (Ct * Cs)) (hcd : c * τ = d) :
    V * Ct * V' = (1 + c • (V * (τ • Ct) * V')) * (V * Cs * V') := by
  rw [Matrix.add_mul, Matrix.one_mul, smul_mul_assoc, conj_mul hV, smul_mul_assoc,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, hcd]
  conv_lhs => rw [hres]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-! #### The three cores -/

/-- Core of (8.18). -/
private lemma widthRatio_core {L' Λ0 : ℝ} (hL' : 1 ≤ L') (hΛ0 : 1 ≤ Λ0)
    {L : Matrix κ κ ℝ} {φ : κ → ℝ} {A a lam : ℝ} {z : ℂ} (hL : L.IsSymm) (hA : 0 < A)
    (ha : 0 < a) (hal : a ≤ lam) (hlu : lam ≤ Λ0 * a)
    (hplus : OpLe (Wz φ A * (a • Cw L a) * Wz φ (-A)) L')
    (hminus : OpLe (Wz φ (-A) * (a • Cw L a) * Wz φ A) L') (hz : ‖z‖ ≤ 1 / (8 * Λ0 * L') * A) :
    OpLe (Wz φ z * (lam • Cw L lam) * Wz φ (-z)) 2 := by
  have hlam : 0 < lam := ha.trans_le hal
  have hL'0 : 0 ≤ L' := by linarith
  rw [real_smul_eq] at hplus hminus ⊢
  have hp := norm_le_of_opLe hL'0 hplus
  have hm := norm_le_of_opLe hL'0 hminus
  generalize hT : (a : ℂ) • Cw L a = T at hp hm
  have hT0 : ‖T‖ ≤ 1 := by rw [← hT, ← real_smul_eq]; exact norm_smul_Cw_le hL ha
  -- three lines on `−A ≤ Re w ≤ A`
  have hm' : ‖Wz φ ((-A : ℝ) : ℂ) * T * Wz φ (-((-A : ℝ) : ℂ))‖ ≤ L' := by
    simpa using hm
  have hstrip : ∀ w : ℂ, w.re ∈ Set.Icc (-A) A → ‖Wz φ w * T * Wz φ (-w)‖ ≤ L' := by
    intro w hw
    have h := strip_bound φ T (by linarith : -A < A) hm' hp hw
    rwa [← Real.rpow_add (by linarith), sub_add_cancel, Real.rpow_one] at h
  -- Schwarz on the disc `|w| < A`
  have hf0 : Wz φ 0 * T * Wz φ (-0) = T := by simp [Wz_zero]
  have hmaps : Set.MapsTo (fun w : ℂ => Wz φ w * T * Wz φ (-w)) (Metric.ball 0 A)
      (Metric.closedBall (Wz φ 0 * T * Wz φ (-0)) (2 * L')) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hre : w.re ∈ Set.Icc (-A) A := by
      have h := (Complex.abs_re_le_norm w).trans hw.le
      exact ⟨by linarith [neg_abs_le w.re], by linarith [le_abs_self w.re]⟩
    rw [Metric.mem_closedBall, dist_eq_norm, hf0]
    calc ‖Wz φ w * T * Wz φ (-w) - T‖ ≤ ‖Wz φ w * T * Wz φ (-w)‖ + ‖T‖ := norm_sub_le _ _
      _ ≤ L' + L' := add_le_add (hstrip w hre) (hT0.trans hL')
      _ = 2 * L' := by ring
  have hzA : ‖z‖ < A := by
    have h8 : 1 / (8 * Λ0 * L') < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    calc ‖z‖ ≤ 1 / (8 * Λ0 * L') * A := hz
      _ < 1 * A := by gcongr
      _ = A := one_mul A
  have hschw := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (differentiable_conj φ T).differentiableOn hmaps
    (by rwa [Metric.mem_ball, dist_zero_right] : z ∈ Metric.ball (0 : ℂ) A)
  rw [dist_eq_norm, dist_zero_right, hf0] at hschw
  generalize hTz : Wz φ z * T * Wz φ (-z) = Tz at hschw
  have hE : ‖Tz - T‖ ≤ 1 / (4 * Λ0) := by
    calc ‖Tz - T‖ ≤ 2 * L' / A * ‖z‖ := hschw
      _ ≤ 2 * L' / A * (1 / (8 * Λ0 * L') * A) := by gcongr
      _ = 1 / (4 * Λ0) := by field_simp; ring
  -- the algebra
  set u : ℝ := lam / a with hu
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ ha]; linarith
  have huΛ : u ≤ Λ0 := by rw [hu, div_le_iff₀ ha]; linarith
  set k : ℂ := I * ((u - 1 : ℝ) : ℂ) with hk
  set D0 : Matrix κ κ ℂ := 1 + (I * ((lam - a : ℝ) : ℂ)) • Cw L lam with hD0
  have hD0n : ‖D0‖ ≤ 1 := norm_D_le hL ha hal
  have hres' := Cw_sub' hL hlam.ne' ha.ne'
  have hres := Cw_sub hL hlam.ne' ha.ne'
  have hTD : T * D0 = (a : ℂ) • Cw L lam := by
    rw [← hT, hD0, Matrix.mul_add, Matrix.mul_one, smul_mul_assoc, Matrix.mul_smul, ← hres',
      ← smul_add, add_sub_cancel]
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hua : ((u : ℝ) : ℂ) * (a : ℂ) = (lam : ℂ) := by
    rw [hu]; push_cast; field_simp
  have hka : k * (a : ℂ) = I * ((lam - a : ℝ) : ℂ) := by
    rw [hk, hu]; push_cast; field_simp
  have h2 : ((u : ℝ) : ℂ) • (T * D0) = (lam : ℂ) • Cw L lam := by
    rw [hTD, smul_smul, hua]
  have h3 : D0 - k • (T * D0) = 1 := by
    rw [hTD, smul_smul, hka, hD0, add_sub_cancel_right]
  have hST : (lam : ℂ) • Cw L lam - k • ((lam : ℂ) • Cw L lam * T) = ((u : ℝ) : ℂ) • T := by
    rw [← hT, smul_mul_assoc, Matrix.mul_smul, smul_smul, smul_smul, mul_comm k, mul_assoc,
      hka, ← smul_smul, ← hres, ← smul_sub, sub_sub_cancel, smul_smul, hua]
  have h1 : Wz φ z * ((lam : ℂ) • Cw L lam) * Wz φ (-z) -
      k • ((Wz φ z * ((lam : ℂ) • Cw L lam) * Wz φ (-z)) * Tz) = ((u : ℝ) : ℂ) • Tz := by
    have e : k • (Wz φ z * ((lam : ℂ) • Cw L lam * T) * Wz φ (-z)) =
        Wz φ z * (k • ((lam : ℂ) • Cw L lam * T)) * Wz φ (-z) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [← hTz, conj_mul (Wz_neg_mul φ z), e, ← Matrix.sub_mul, ← Matrix.mul_sub, hST,
      Matrix.mul_smul, Matrix.smul_mul]
  have key := width_algebra h1 h2 h3
  apply opLe_of_norm_le
  generalize Wz φ z * ((lam : ℂ) • Cw L lam) * Wz φ (-z) = G at key ⊢
  have hS : ‖(lam : ℂ) • Cw L lam‖ ≤ 1 := by rw [← real_smul_eq]; exact norm_smul_Cw_le hL hlam
  have hun : ‖((u : ℝ) : ℂ)‖ = u := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos]; linarith
  have hkn : ‖k‖ = u - 1 := by
    rw [hk, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    linarith
  have hED : ‖(Tz - T) * D0‖ ≤ 1 / (4 * Λ0) :=
    (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (Tz - T), norm_nonneg D0])
  have hG : ‖G‖ ≤ 1 + u * (1 / (4 * Λ0)) + (u - 1) * (‖G‖ * (1 / (4 * Λ0))) := by
    calc ‖G‖ = ‖(lam : ℂ) • Cw L lam + ((u : ℝ) : ℂ) • ((Tz - T) * D0) +
          k • (G * ((Tz - T) * D0))‖ := by rw [← key]
      _ ≤ ‖(lam : ℂ) • Cw L lam‖ + ‖((u : ℝ) : ℂ)‖ * ‖(Tz - T) * D0‖ +
          ‖k‖ * (‖G‖ * ‖(Tz - T) * D0‖) := by
        refine (norm_add₃_le).trans ?_
        rw [norm_smul ((u : ℝ) : ℂ), norm_smul k]
        gcongr
        exact norm_mul_le _ _
      _ ≤ _ := by
        rw [hun, hkn]
        gcongr
  have hq1 : u * (1 / (4 * Λ0)) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hq2 : (u - 1) * (1 / (4 * Λ0)) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  nlinarith [norm_nonneg G]

/-- One step of the column bound of (8.19): `‖W^rC_tW^{−r}e_x‖ ≤ (1 + L')‖W^rC_sW^{−r}e_x‖`
for `0 < s ≤ t` when `‖W^r tC_t W^{−r}‖ ≤ L'`. -/
private lemma col_step {L : Matrix κ κ ℝ} (hL : L.IsSymm) {w : κ → ℝ} (hw : ∀ x, 0 < w x)
    {s t r L' : ℝ} (hs : 0 < s) (hst : s ≤ t) (hL' : 0 ≤ L')
    (h : OpLe (Dg w r * (t • Cw L t) * Dg w (-r)) L') (x : κ) :
    ∑ y, ‖(Dg w r * Cw L t * Dg w (-r)) y x‖ ^ 2 ≤
      (1 + L') ^ 2 * ∑ y, ‖(Dg w r * Cw L s * Dg w (-r)) y x‖ ^ 2 := by
  have ht : 0 < t := hs.trans_le hst
  have hres : Cw L t = Cw L s + (I * ((t - s : ℝ) : ℂ)) • (Cw L t * Cw L s) := by
    rw [← Cw_sub hL ht.ne' hs.ne', add_sub_cancel]
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hcd : (I * (((t - s) / t : ℝ) : ℂ)) * (t : ℂ) = I * ((t - s : ℝ) : ℂ) := by
    push_cast; field_simp
  rw [real_smul_eq] at h
  rw [col_algebra (Dg_neg_mul hw r) hres hcd]
  apply col_opLe
  apply opLe_of_norm_le
  have hc : ‖I * (((t - s) / t : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (by linarith) ht.le), div_le_one ht]
    linarith
  calc ‖1 + (I * (((t - s) / t : ℝ) : ℂ)) • (Dg w r * ((t : ℂ) • Cw L t) * Dg w (-r))‖
      ≤ ‖(1 : Matrix κ κ ℂ)‖ + ‖I * (((t - s) / t : ℝ) : ℂ)‖ *
          ‖Dg w r * ((t : ℂ) • Cw L t) * Dg w (-r)‖ := by
        rw [← norm_smul]; exact norm_add_le _ _
    _ ≤ 1 + 1 * L' := by
        gcongr
        · exact norm_one_le
        · exact norm_le_of_opLe hL' h
    _ = 1 + L' := by ring

omit [DecidableEq κ] in
/-- `∑ ρ²f ≤ (∑ f)^{.9}(∑ ρ²⁰f)^{.1}` (Hölder with exponents `1/.9`, `1/.1`). -/
private lemma holder_09 (f ρ : κ → ℝ) (hf : ∀ y, 0 ≤ f y) (hρ : ∀ y, 0 ≤ ρ y) :
    ∑ y, ρ y ^ 2 * f y ≤ (∑ y, f y) ^ (0.9 : ℝ) * (∑ y, ρ y ^ 20 * f y) ^ (0.1 : ℝ) := by
  have hpq := Real.holderConjugate_one_div (a := 0.9) (b := 0.1) (by norm_num) (by norm_num)
    (by norm_num)
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (f := fun y => f y ^ (0.9 : ℝ)) (g := fun y => (ρ y ^ 20 * f y) ^ (0.1 : ℝ))
    (fun y _ => Real.rpow_nonneg (hf y) _)
    (fun y _ => Real.rpow_nonneg (mul_nonneg (pow_nonneg (hρ y) _) (hf y)) _)
  have e1 : ∀ y, (f y ^ (0.9 : ℝ)) ^ (1 / 0.9 : ℝ) = f y := by
    intro y
    rw [← Real.rpow_mul (hf y)]
    norm_num
  have e2 : ∀ y, ((ρ y ^ 20 * f y) ^ (0.1 : ℝ)) ^ (1 / 0.1 : ℝ) = ρ y ^ 20 * f y := by
    intro y
    rw [← Real.rpow_mul (mul_nonneg (pow_nonneg (hρ y) _) (hf y))]
    norm_num
  have e3 : ∀ y, f y ^ (0.9 : ℝ) * (ρ y ^ 20 * f y) ^ (0.1 : ℝ) = ρ y ^ 2 * f y := by
    intro y
    rw [Real.mul_rpow (pow_nonneg (hρ y) _) (hf y), ← Real.rpow_natCast (ρ y),
      ← Real.rpow_mul (hρ y)]
    have : f y ^ (0.9 : ℝ) * f y ^ (0.1 : ℝ) = f y := by
      rw [← Real.rpow_add' (hf y) (by norm_num)]
      norm_num
    calc f y ^ (0.9 : ℝ) * (ρ y ^ ((20 : ℕ) * 0.1 : ℝ) * f y ^ (0.1 : ℝ))
        = ρ y ^ ((20 : ℕ) * 0.1 : ℝ) * (f y ^ (0.9 : ℝ) * f y ^ (0.1 : ℝ)) := by ring
      _ = ρ y ^ 2 * f y := by
        rw [this]
        norm_num
  simp only [e1, e2, e3] at h
  norm_num at h ⊢
  exact h

/-- Core of (8.19). -/
private lemma columnGain_core {L' A0 C0 : ℝ} (hL' : 1 ≤ L') (hA0 : 1 ≤ A0) (hC0 : 1 ≤ C0)
    {L : Matrix κ κ ℝ} {w : κ → ℝ} {a lam σ : ℝ} (hL : L.IsSymm) (hw : ∀ x, 0 < w x)
    (ha : 1 ≤ a) (hal : a ≤ lam)
    (h1 : OpLe (Dg w σ * (lam • Cw L lam) * Dg w (-σ)) L')
    (h2 : OpLe (Dg w (10 * σ) * (a • Cw L a) * Dg w (-(10 * σ))) L')
    (h3 : ∀ x, Real.sqrt (∑ y, ‖(Dg w (10 * σ) * Cw L 1 * Dg w (-(10 * σ))) y x‖ ^ 2) ≤
      A0 * Real.sqrt (Cw L 1 x x).im)
    (h4 : ∀ x, (Cw L a x x).im ≤ C0 * (Cw L 1 x x).im) (x : κ) :
    Real.sqrt (∑ y, ‖(Dg w σ * Cw L lam * Dg w (-σ)) y x‖ ^ 2) ≤
      ((1 + L') * C0 ^ (0.45 : ℝ) * ((1 + L') * A0) ^ (0.1 : ℝ)) * a ^ (-(0.45 : ℝ)) *
        Real.sqrt (Cw L 1 x x).im := by
  have ha0 : 0 < a := lt_of_lt_of_le one_pos ha
  have hL'0 : 0 ≤ L' := by linarith
  set I0 := (Cw L 1 x x).im with hI0
  have hI0n : 0 ≤ I0 := by
    rw [hI0, im_Cw_diag hL one_ne_zero x, one_mul]; positivity
  set B := (1 + L') * A0 with hB
  have hBn : 0 ≤ B := by positivity
  -- the two steps in the width
  have SA := col_step hL hw ha0 hal hL'0 h1 x
  have SB := col_step hL hw one_pos ha hL'0 h2 x
  have h3x : ∑ y, ‖(Dg w (10 * σ) * Cw L 1 * Dg w (-(10 * σ))) y x‖ ^ 2 ≤ A0 ^ 2 * I0 := by
    have h := h3 x
    have hs := Real.sq_sqrt (show 0 ≤ ∑ y, ‖(Dg w (10 * σ) * Cw L 1 * Dg w (-(10 * σ))) y x‖ ^ 2
      by positivity)
    rw [← hs]
    calc _ ≤ (A0 * Real.sqrt I0) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      _ = A0 ^ 2 * I0 := by rw [mul_pow, Real.sq_sqrt hI0n]
  -- rate zero
  have SC : ∑ y, ‖Cw L a y x‖ ^ 2 ≤ C0 * I0 / a := by
    rw [le_div_iff₀ ha0]
    have := im_Cw_diag hL ha0.ne' x
    have h4x := h4 x
    nlinarith
  -- entries
  set ρ : κ → ℝ := fun y => w y ^ σ * w x ^ (-σ) with hρ
  have hρn : ∀ y, 0 ≤ ρ y := fun y =>
    mul_nonneg (Real.rpow_nonneg (hw y).le _) (Real.rpow_nonneg (hw x).le _)
  have E1 : ∀ y, ‖(Dg w σ * Cw L a * Dg w (-σ)) y x‖ ^ 2 = ρ y ^ 2 * ‖Cw L a y x‖ ^ 2 := by
    intro y
    rw [Dg_conj_entry hw, hρ]
    ring
  have E10 : ∀ y, ‖(Dg w (10 * σ) * Cw L a * Dg w (-(10 * σ))) y x‖ ^ 2 =
      ρ y ^ 20 * ‖Cw L a y x‖ ^ 2 := by
    intro y
    rw [Dg_conj_entry hw, hρ]
    have e1 : w y ^ (10 * σ) = (w y ^ σ) ^ 10 := by
      rw [mul_comm, Real.rpow_mul (hw y).le]; norm_cast
    have e2 : w x ^ (-(10 * σ)) = (w x ^ (-σ)) ^ 10 := by
      rw [show -(10 * σ) = -σ * 10 by ring, Real.rpow_mul (hw x).le]; norm_cast
    rw [e1, e2]
    ring
  have hH := holder_09 (fun y => ‖Cw L a y x‖ ^ 2) ρ (fun y => by positivity) hρn
  simp only [← E1, ← E10] at hH
  have hR : ∑ y, ‖(Dg w (10 * σ) * Cw L a * Dg w (-(10 * σ))) y x‖ ^ 2 ≤ B ^ 2 * I0 := by
    calc _ ≤ (1 + L') ^ 2 * (A0 ^ 2 * I0) := by
          refine SB.trans ?_
          gcongr
      _ = B ^ 2 * I0 := by rw [hB]; ring
  have hHol : ∑ y, ‖(Dg w σ * Cw L a * Dg w (-σ)) y x‖ ^ 2 ≤
      (C0 * I0 / a) ^ (0.9 : ℝ) * (B ^ 2 * I0) ^ (0.1 : ℝ) := by
    refine hH.trans ?_
    gcongr
  have hfin : ∑ y, ‖(Dg w σ * Cw L lam * Dg w (-σ)) y x‖ ^ 2 ≤
      (1 + L') ^ 2 * ((C0 * I0 / a) ^ (0.9 : ℝ) * (B ^ 2 * I0) ^ (0.1 : ℝ)) := by
    refine SA.trans ?_
    gcongr
  -- the exponents
  have hC0n : 0 ≤ C0 := by linarith
  have eI : I0 ^ (0.9 : ℝ) * I0 ^ (0.1 : ℝ) = I0 := by
    rw [← Real.rpow_add' hI0n (by norm_num)]; norm_num
  have eB : (B ^ 2) ^ (0.1 : ℝ) = B ^ (0.2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hBn]; norm_num
  have eB' : (B ^ (0.1 : ℝ)) ^ 2 = B ^ (0.2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hBn]; norm_num
  have eC : (C0 ^ (0.45 : ℝ)) ^ 2 = C0 ^ (0.9 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hC0n]; norm_num
  have eA : (a ^ (-(0.45 : ℝ))) ^ 2 = (a ^ (0.9 : ℝ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha0.le, ← Real.rpow_neg ha0.le]; norm_num
  have ha9 : 0 < a ^ (0.9 : ℝ) := Real.rpow_pos_of_pos ha0 _
  have hRHS : (1 + L') ^ 2 * ((C0 * I0 / a) ^ (0.9 : ℝ) * (B ^ 2 * I0) ^ (0.1 : ℝ)) =
      ((1 + L') * C0 ^ (0.45 : ℝ) * B ^ (0.1 : ℝ) * a ^ (-(0.45 : ℝ)) * Real.sqrt I0) ^ 2 := by
    rw [Real.div_rpow (mul_nonneg hC0n hI0n) ha0.le, Real.mul_rpow hC0n hI0n,
      Real.mul_rpow (pow_nonneg hBn 2) hI0n, eB]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, eC, eB', eA, Real.sq_sqrt hI0n]
    generalize I0 ^ (0.9 : ℝ) = p at eI ⊢
    generalize I0 ^ (0.1 : ℝ) = q at eI ⊢
    rw [← eI]
    ring
  have hpos : 0 ≤ (1 + L') * C0 ^ (0.45 : ℝ) * B ^ (0.1 : ℝ) * a ^ (-(0.45 : ℝ)) *
      Real.sqrt I0 := by positivity
  calc Real.sqrt (∑ y, ‖(Dg w σ * Cw L lam * Dg w (-σ)) y x‖ ^ 2)
      ≤ Real.sqrt (((1 + L') * C0 ^ (0.45 : ℝ) * B ^ (0.1 : ℝ) * a ^ (-(0.45 : ℝ)) *
          Real.sqrt I0) ^ 2) := Real.sqrt_le_sqrt (hfin.trans hRHS.le)
    _ = _ := Real.sqrt_sq hpos

/-- Core of the three-lines interpolation. -/
private lemma threeLines_core (T : Matrix κ κ ℂ) {w : κ → ℝ} {θ t₀ t₁ : ℝ}
    (hw : ∀ x, 0 < w x) (hθ : 0 ≤ θ ∧ θ ≤ 1) (ht₀ : 0 ≤ t₀) (ht₁ : 0 ≤ t₁)
    (h₀ : OpLe T t₀) (h₁ : OpLe (Dg w 1 * T * Dg w (-1)) t₁) :
    OpLe (Dg w θ * T * Dg w (-θ)) (t₀ ^ (1 - θ) * t₁ ^ θ) := by
  set φ : κ → ℝ := fun x => Real.log (w x)
  have e0 : ‖Wz φ ((0 : ℝ) : ℂ) * T * Wz φ (-((0 : ℝ) : ℂ))‖ ≤ t₀ := by
    simp only [Complex.ofReal_zero, neg_zero, Wz_zero, Matrix.one_mul, Matrix.mul_one]
    exact norm_le_of_opLe ht₀ h₀
  have e1 : ‖Wz φ ((1 : ℝ) : ℂ) * T * Wz φ (-((1 : ℝ) : ℂ))‖ ≤ t₁ := by
    have h := norm_le_of_opLe ht₁ h₁
    rwa [Dg_eq_Wz hw, Dg_eq_Wz hw, Complex.ofReal_neg] at h
  have h := strip_bound φ T zero_lt_one e0 e1 (z := (θ : ℂ)) (by simpa using hθ)
  simp only [Complex.ofReal_re, sub_zero, div_one] at h
  rw [Dg_eq_Wz hw, Dg_eq_Wz hw, Complex.ofReal_neg]
  exact opLe_of_norm_le h

end Aux

/-! ### The statements of §8.4.3 -/

/-- (8.18): if `‖W(±A)aC_aW(∓A)‖ ≤ L'`, then
`‖W(z)λC_λW(−z)‖ ≤ 2` for `1 ≤ λ/a ≤ Λ₀` and `|z| ≤ c(L', Λ₀)A`. -/
theorem warm_widthRatio (L' Λ0 : ℝ) (hL' : 1 ≤ L') (hΛ0 : 1 ≤ Λ0) :
    ∃ c : ℝ, 0 < c ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (L : Matrix κ κ ℝ) (φ : κ → ℝ)
      (A a lam : ℝ) (z : ℂ), L.IsSymm → 0 < A → 0 < a → a ≤ lam → lam ≤ Λ0 * a →
      OpLe (Wz φ A * (a • Cw L a) * Wz φ (-A)) L' →
      OpLe (Wz φ (-A) * (a • Cw L a) * Wz φ A) L' → ‖z‖ ≤ c * A →
      OpLe (Wz φ z * (lam • Cw L lam) * Wz φ (-z)) 2 := by
  refine ⟨1 / (8 * Λ0 * L'), by positivity, ?_⟩
  intro κ _ _ L φ A a lam z hL hA ha hal hlu hplus hminus hz
  exact widthRatio_core hL' hΛ0 hL hA ha hal hlu hplus hminus hz

/-- (8.19): with `1 ≤ a ≤ λ`, `‖W^{±1}λC_λW^{∓1}‖, ‖W^{±10}aC_aW^{∓10}‖ ≤ L'`,
`‖W^{±10}CW^{∓10}e_x‖ ≤ A₀√(Nc_x)` and `p_{a,x} ≤ C₀` (`Nc_x = Im C_xx`, `C = C₁`):
`‖W^{±1}C_λW^{∓1}e_x‖ ≤ C(L', A₀, C₀)a^{−.45}√(Nc_x)`. -/
theorem warm_columnGain (L' A0 C0 : ℝ) (hL' : 1 ≤ L') (hA0 : 1 ≤ A0) (hC0 : 1 ≤ C0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (L : Matrix κ κ ℝ) (w : κ → ℝ)
      (a lam : ℝ), L.IsSymm → (∀ x, 0 < w x) → 1 ≤ a → a ≤ lam →
      (∀ σ ∈ ({1, -1} : Set ℝ),
        OpLe (Dg w σ * (lam • Cw L lam) * Dg w (-σ)) L' ∧
        OpLe (Dg w (10 * σ) * (a • Cw L a) * Dg w (-(10 * σ))) L' ∧
        ∀ x, Real.sqrt (∑ y, ‖(Dg w (10 * σ) * Cw L 1 * Dg w (-(10 * σ))) y x‖ ^ 2) ≤
          A0 * Real.sqrt (Cw L 1 x x).im) →
      (∀ x, (Cw L a x x).im ≤ C0 * (Cw L 1 x x).im) →
      ∀ σ ∈ ({1, -1} : Set ℝ), ∀ x,
        Real.sqrt (∑ y, ‖(Dg w σ * Cw L lam * Dg w (-σ)) y x‖ ^ 2) ≤
          C * a ^ (-(0.45 : ℝ)) * Real.sqrt (Cw L 1 x x).im := by
  refine ⟨(1 + L') * C0 ^ (0.45 : ℝ) * ((1 + L') * A0) ^ (0.1 : ℝ), by positivity, ?_⟩
  intro κ _ _ L w a lam hL hw ha hal hyp h4 σ hσ x
  obtain ⟨h1, h2, h3⟩ := hyp σ hσ
  exact columnGain_core hL' hA0 hC0 hL hw ha hal h1 h2 h3 h4 x

/-- The three-lines interpolation of §8.4.3: for a positive diagonal `W` and
`0 ≤ θ ≤ 1`, `‖W^θTW^{−θ}‖ ≤ ‖T‖^{1−θ}‖WTW⁻¹‖^θ`. -/
theorem threeLines_conj (T : Matrix κ κ ℂ) (w : κ → ℝ) (θ t₀ t₁ : ℝ) (hw : ∀ x, 0 < w x)
    (hθ : 0 ≤ θ ∧ θ ≤ 1) (ht₀ : 0 ≤ t₀) (ht₁ : 0 ≤ t₁) (h₀ : OpLe T t₀)
    (h₁ : OpLe (Dg w 1 * T * Dg w (-1)) t₁) :
    OpLe (Dg w θ * T * Dg w (-θ)) (t₀ ^ (1 - θ) * t₁ ^ θ) :=
  threeLines_core T hw hθ ht₀ ht₁ h₀ h₁

/-- (8.20): for `H₀ ≥ 0` and `γ > 0` there is `L₀` with
`(8L₁e^{2H₀})^{e^{−γ}} ≤ L₁/2` for `L₁ ≥ L₀`; then a running weight `W^θ`,
`0 ≤ θ ≤ e^{−γ}`, with frozen bound `8L₁e^{2H₀}` and the contraction `‖λC_λ‖ ≤ 1` has
`‖W^θλC_λW^{−θ}‖ ≤ L₁/2`. -/
theorem warm_movingWeight (H0 γ : ℝ) (hH0 : 0 ≤ H0) (hγ : 0 < γ) :
    ∃ L0 : ℝ, 1 ≤ L0 ∧ ∀ L1 : ℝ, L0 ≤ L1 →
      (8 * L1 * Real.exp (2 * H0)) ^ Real.exp (-γ) ≤ L1 / 2 ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (L : Matrix κ κ ℝ) (w : κ → ℝ) (lam θ : ℝ),
        L.IsSymm → (∀ x, 0 < w x) → 0 < lam → 0 ≤ θ → θ ≤ Real.exp (-γ) →
        OpLe (Dg w 1 * (lam • Cw L lam) * Dg w (-1)) (8 * L1 * Real.exp (2 * H0)) →
        OpLe (Dg w θ * (lam • Cw L lam) * Dg w (-θ)) (L1 / 2) := by
  have hε0 : 0 < Real.exp (-γ) := Real.exp_pos _
  have hε1 : Real.exp (-γ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set ε := Real.exp (-γ) with hε
  set K := (8 * Real.exp (2 * H0)) ^ ε with hK
  have hK0 : 0 < K := by positivity
  refine ⟨max 1 ((2 * K) ^ (1 - ε)⁻¹), le_max_left _ _, fun L1 hL1 => ?_⟩
  have hL1pos : 0 < L1 := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hL1)
  have hfirst : (8 * L1 * Real.exp (2 * H0)) ^ ε ≤ L1 / 2 := by
    have e1 : 8 * L1 * Real.exp (2 * H0) = 8 * Real.exp (2 * H0) * L1 := by ring
    rw [e1, Real.mul_rpow (by positivity) hL1pos.le]
    have h2 : 2 * K ≤ L1 ^ (1 - ε) := by
      calc 2 * K = ((2 * K) ^ (1 - ε)⁻¹) ^ (1 - ε) :=
            (Real.rpow_inv_rpow (by positivity) (by linarith)).symm
        _ ≤ L1 ^ (1 - ε) :=
            Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hL1) (by linarith)
    have h3 : L1 ^ ε * L1 ^ (1 - ε) = L1 := by
      rw [← Real.rpow_add hL1pos, add_sub_cancel, Real.rpow_one]
    have h4 : 0 ≤ L1 ^ ε := by positivity
    rw [← hK]
    nlinarith
  refine ⟨hfirst, ?_⟩
  intro κ _ _ L w lam θ hL hw hlam hθ0 hθ hB
  have hB1 : 1 ≤ 8 * L1 * Real.exp (2 * H0) := by
    have := Real.one_le_exp (by positivity : 0 ≤ 2 * H0)
    have hL1' : 1 ≤ L1 := (le_max_left _ _).trans hL1
    nlinarith
  have h := threeLines_conj (lam • Cw L lam) w θ 1 (8 * L1 * Real.exp (2 * H0)) hw
    ⟨hθ0, hθ.trans hε1.le⟩ zero_le_one (by linarith) (opLe_smul_Cw hL hlam) hB
  rw [Real.one_rpow, one_mul] at h
  exact opLe_mono h (by positivity) ((Real.rpow_le_rpow_of_exponent_le hB1 hθ).trans hfirst)


end Anderson2D.Warm
