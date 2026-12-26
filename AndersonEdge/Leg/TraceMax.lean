module

public import Anderson2D.Grid.Dilation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The matrix martingale with the trace of its bracket

§15.4 [sub:continuation-4]: the exponential inequality for self-adjoint martingales in which the
trace of the bracket replaces the dimension, for predictable Gaussian sums on a grid.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Grid

noncomputable section

namespace AndersonEdge

/-! ### Trace exponentials of Hermitian matrices -/

section Spectral

open scoped ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Spectral decomposition `X = U diag(x) U*` of a Hermitian matrix. -/
private theorem traceMax_spectral {X : Matrix d d ℂ} (hX : X.IsHermitian) :
    X = hX.eigenvectorUnitary.val * diagonal (fun p => ((hX.eigenvalues p : ℝ) : ℂ)) *
      star hX.eigenvectorUnitary.val := by
  have h := hX.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

/-- `e^{cX} = U diag(e^{cx}) U*` for a Hermitian matrix `X` and a real number `c`. -/
private theorem traceMax_exp {X : Matrix d d ℂ} (hX : X.IsHermitian) (c : ℝ) :
    NormedSpace.exp ((c : ℂ) • X) = hX.eigenvectorUnitary.val *
      diagonal (fun p => ((Real.exp (c * hX.eigenvalues p) : ℝ) : ℂ)) *
        star hX.eigenvectorUnitary.val := by
  set U : Matrix d d ℂ := hX.eigenvectorUnitary.val with hU
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hX.eigenvectorUnitary.property
  have hinv : U⁻¹ = star U := Matrix.inv_eq_left_inv hUU
  have hunit : IsUnit U :=
    (Matrix.isUnit_iff_isUnit_det U).2 (Matrix.isUnit_det_of_left_inverse hUU)
  have h : (c : ℂ) • X = U * diagonal (fun p => ((c * hX.eigenvalues p : ℝ) : ℂ)) * U⁻¹ := by
    have hd : diagonal (fun p => ((c * hX.eigenvalues p : ℝ) : ℂ)) =
        (c : ℂ) • diagonal (fun p => ((hX.eigenvalues p : ℝ) : ℂ)) := by
      rw [← diagonal_smul]
      congr 1
      funext p
      simp
    rw [hd, Matrix.mul_smul, Matrix.smul_mul, hinv, hU, ← traceMax_spectral hX]
  rw [h, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal, hinv]
  congr 3
  funext p
  simp only [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  rw [← Complex.ofReal_exp]

/-- `Re Tr e^{cX} = ∑_p e^{cx_p}` for a Hermitian matrix `X`. -/
private theorem traceMax_trace_exp {X : Matrix d d ℂ} (hX : X.IsHermitian) (c : ℝ) :
    (Matrix.trace (NormedSpace.exp ((c : ℂ) • X))).re =
      ∑ p, Real.exp (c * hX.eigenvalues p) := by
  have hUU : star hX.eigenvectorUnitary.val * hX.eigenvectorUnitary.val = 1 :=
    Unitary.star_mul_self_of_mem hX.eigenvectorUnitary.property
  rw [traceMax_exp hX c, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
    Matrix.trace_diagonal, Complex.re_sum]
  exact Finset.sum_congr rfl fun p _ => Complex.ofReal_re _

/-- `Re Tr e^X = ∑_p e^{x_p}` for a Hermitian matrix `X`. -/
private theorem traceMax_trace_exp_one {X : Matrix d d ℂ} (hX : X.IsHermitian) :
    (Matrix.trace (NormedSpace.exp X)).re = ∑ p, Real.exp (hX.eigenvalues p) := by
  have h := traceMax_trace_exp hX 1
  simpa using h

set_option backward.isDefEq.respectTransparency false in
/-- `M ↦ Re Tr e^M` is continuous. -/
private theorem traceMax_continuous :
    Continuous (fun X : Matrix d d ℂ => (Matrix.trace (NormedSpace.exp X)).re) := by
  open scoped Matrix.Norms.Operator in
  exact Complex.continuous_re.comp (continuous_id.matrix_trace.comp NormedSpace.exp_continuous)

omit [DecidableEq d] in
/-- `⟨w, w⟩ = ∑_p |w_p|²`. -/
private theorem traceMax_star_dot (w : d → ℂ) :
    star w ⬝ᵥ w = ((∑ p, ‖w p‖ ^ 2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.conj_mul']

omit [DecidableEq d] in
/-- The diagonal entries of `M* M` and of `M M*` are the squared norms of the columns and rows. -/
private theorem traceMax_diag (M : Matrix d d ℂ) (p : d) :
    (star M * M) p p = ((∑ q, ‖M q p‖ ^ 2 : ℝ) : ℂ) ∧
      (M * star M) p p = ((∑ q, ‖M p q‖ ^ 2 : ℝ) : ℂ) := by
  constructor
  · rw [Matrix.mul_apply]
    push_cast
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.star_apply, Complex.star_def, Complex.conj_mul']
  · rw [Matrix.mul_apply]
    push_cast
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.star_apply, Complex.star_def, Complex.mul_conj']

/-- Peierls bound: `∑_p exp Re (W* H W)_{pp} ≤ Re Tr e^H` for `H` Hermitian and `W` unitary. -/
private theorem traceMax_peierls {H : Matrix d d ℂ} (hH : H.IsHermitian) (W : Matrix d d ℂ)
    (hW : star W * W = 1) :
    ∑ p, Real.exp ((star W * H * W) p p).re ≤ (Matrix.trace (NormedSpace.exp H)).re := by
  set U : Matrix d d ℂ := hH.eigenvectorUnitary.val with hU
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.property
  have hUU' : U * star U = 1 := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.property
  have hW' : W * star W = 1 := mul_eq_one_comm.1 hW
  set M : Matrix d d ℂ := star U * W with hM
  have hM1 : star M * M = 1 := by
    rw [hM, star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc U, hUU', Matrix.one_mul, hW]
  have hM2 : M * star M = 1 := by
    rw [hM, star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc W, hW', Matrix.one_mul, hUU]
  have hcol : ∀ p, ∑ q, ‖M q p‖ ^ 2 = 1 := by
    intro p
    have h := (traceMax_diag M p).1
    rw [hM1, Matrix.one_apply_eq] at h
    exact_mod_cast h.symm
  have hrow : ∀ q, ∑ p, ‖M q p‖ ^ 2 = 1 := by
    intro q
    have h := (traceMax_diag M q).2
    rw [hM2, Matrix.one_apply_eq] at h
    exact_mod_cast h.symm
  have hdiag : ∀ p, ((star W * H * W) p p).re = ∑ q, ‖M q p‖ ^ 2 * hH.eigenvalues q := by
    intro p
    have he : star W * H * W = star M * diagonal (fun q => ((hH.eigenvalues q : ℝ) : ℂ)) * M := by
      conv_lhs => rw [traceMax_spectral hH]
      rw [hM, star_mul, star_star]
      simp only [← hU, Matrix.mul_assoc]
    rw [he, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply, Complex.star_def, mul_right_comm,
      Complex.conj_mul']
    norm_cast
  rw [traceMax_trace_exp_one hH]
  calc ∑ p, Real.exp ((star W * H * W) p p).re
      ≤ ∑ p, ∑ q, ‖M q p‖ ^ 2 * Real.exp (hH.eigenvalues q) := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [hdiag p]
        have hJ := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun q => ‖M q p‖ ^ 2)
          (p := fun q => hH.eigenvalues q) (fun q _ => by positivity) (hcol p)
          (fun q _ => Set.mem_univ _)
        simpa only [smul_eq_mul] using hJ
    _ = ∑ q, Real.exp (hH.eigenvalues q) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.sum_mul, hrow q, one_mul]

/-- The tangent bound `Re Tr e^X + Re Tr(e^X Z) ≤ Re Tr e^{X+Z}` for Hermitian `X` and `Z`. -/
private theorem traceMax_tangent {X Z : Matrix d d ℂ} (hX : X.IsHermitian) (hZ : Z.IsHermitian) :
    (Matrix.trace (NormedSpace.exp X)).re + (Matrix.trace (NormedSpace.exp X * Z)).re ≤
      (Matrix.trace (NormedSpace.exp (X + Z))).re := by
  have hE := traceMax_exp hX 1
  simp only [Complex.ofReal_one, one_smul, one_mul] at hE
  have hS := traceMax_spectral hX
  set U : Matrix d d ℂ := hX.eigenvectorUnitary.val with hU
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hX.eigenvectorUnitary.property
  have h1 : (Matrix.trace (NormedSpace.exp X * Z)).re =
      ∑ p, Real.exp (hX.eigenvalues p) * ((star U * Z * U) p p).re := by
    rw [hE, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
      Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_ofReal_mul]
  have h2 : ∀ p, ((star U * (X + Z) * U) p p).re =
      hX.eigenvalues p + ((star U * Z * U) p p).re := by
    intro p
    have h3 : star U * X * U = diagonal (fun q => ((hX.eigenvalues q : ℝ) : ℂ)) := by
      conv_lhs => rw [hS]
      simp only [← Matrix.mul_assoc, hUU, Matrix.one_mul]
      rw [Matrix.mul_assoc, hUU, Matrix.mul_one]
    rw [Matrix.mul_add, Matrix.add_mul, h3, Matrix.add_apply, diagonal_apply_eq, Complex.add_re,
      Complex.ofReal_re]
  rw [traceMax_trace_exp_one hX, h1, ← Finset.sum_add_distrib]
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) (traceMax_peierls (hX.add hZ) U hUU)
  rw [h2 p, Real.exp_add]
  nlinarith [Real.exp_pos (hX.eigenvalues p), Real.add_one_le_exp ((star U * Z * U) p p).re]

/-- `e^X − I − X` is positive semidefinite for a Hermitian matrix `X`. -/
private theorem traceMax_exp_psd {X : Matrix d d ℂ} (hX : X.IsHermitian) :
    (NormedSpace.exp X - 1 - X).PosSemidef := by
  have hE := traceMax_exp hX 1
  simp only [Complex.ofReal_one, one_smul, one_mul] at hE
  have hS := traceMax_spectral hX
  set U : Matrix d d ℂ := hX.eigenvectorUnitary.val with hU
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hX.eigenvectorUnitary.property
  have hD : (diagonal fun p => ((Real.exp (hX.eigenvalues p) - 1 - hX.eigenvalues p : ℝ) : ℂ)
      : Matrix d d ℂ).PosSemidef := by
    refine PosSemidef.diagonal fun p => ?_
    have := Real.add_one_le_exp (hX.eigenvalues p)
    exact Complex.zero_le_real.2 (by linarith)
  have h := hD.mul_mul_conjTranspose_same U
  have he : NormedSpace.exp X - 1 - X = U * (diagonal fun p =>
      ((Real.exp (hX.eigenvalues p) - 1 - hX.eigenvalues p : ℝ) : ℂ)) * Uᴴ := by
    have hd : (diagonal fun p => ((Real.exp (hX.eigenvalues p) - 1 - hX.eigenvalues p : ℝ) : ℂ)) =
        diagonal (fun p => ((Real.exp (hX.eigenvalues p) : ℝ) : ℂ)) - 1 -
          diagonal (fun p => ((hX.eigenvalues p : ℝ) : ℂ)) := by
      rw [← diagonal_one, diagonal_sub, diagonal_sub]
      congr 1
      funext p
      push_cast
      rfl
    rw [hd, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one,
      ← Matrix.star_eq_conjTranspose, hUU, ← hE, ← hS]
  rw [he]
  exact h

omit [DecidableEq d] in
/-- `B²` is positive semidefinite for a Hermitian matrix `B`. -/
private theorem traceMax_sq_psd {B : Matrix d d ℂ} (hB : B.IsHermitian) :
    (B * B).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self B
  rwa [hB.eq] at h

omit [DecidableEq d] in
/-- `Re Tr B² = ∑_{pq} |B_{pq}|²` for a Hermitian matrix `B`. -/
private theorem traceMax_trace_sq {B : Matrix d d ℂ} (hB : B.IsHermitian) :
    (Matrix.trace (B * B)).re = ∑ p, ∑ q, ‖B p q‖ ^ 2 := by
  have h : B * B = B * star B := by rw [Matrix.star_eq_conjTranspose, hB.eq]
  rw [h, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.diag_apply, (traceMax_diag B p).2, Complex.ofReal_re]

omit [DecidableEq d] in
/-- `Re Tr((∑_i B_i²) P) ≤ b Re Tr P` for `P` positive semidefinite, if `∑_i B_i² ≤ b`. -/
private theorem traceMax_trace_mul_le {m : ℕ} (B : Fin m → Matrix d d ℂ)
    (hB : ∀ i, (B i).IsHermitian) {b : ℝ}
    (hb : ∀ v : d → ℂ, ∑ i, ∑ p, ‖(B i *ᵥ v) p‖ ^ 2 ≤ b * ∑ p, ‖v p‖ ^ 2)
    {P : Matrix d d ℂ} (hP : P.PosSemidef) :
    (Matrix.trace ((∑ i, B i * B i) * P)).re ≤ b * (Matrix.trace P).re := by
  obtain ⟨r, v, rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.1 hP
  have h1 : ∀ k, (Matrix.trace ((∑ i, B i * B i) * vecMulVec (v k) (star (v k)))).re =
      ∑ i, ∑ p, ‖(B i *ᵥ v k) p‖ ^ 2 := by
    intro k
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : star (v k) ᵥ* B i = star (B i *ᵥ v k) := by rw [star_mulVec, (hB i).eq]
    rw [Matrix.mul_vecMulVec, trace_vecMulVec, dotProduct_comm, ← mulVec_mulVec,
      dotProduct_mulVec, h2, traceMax_star_dot, Complex.ofReal_re]
  have h3 : ∀ k, (Matrix.trace (vecMulVec (v k) (star (v k)))).re = ∑ p, ‖v k p‖ ^ 2 := by
    intro k
    rw [trace_vecMulVec, dotProduct_comm, traceMax_star_dot, Complex.ofReal_re]
  rw [Finset.mul_sum, Matrix.trace_sum, Matrix.trace_sum, Complex.re_sum, Complex.re_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [h1, h3]
  exact hb (v k)

end Spectral

/-- A function on `[0, 1]` with `f(s') − f(s) ≤ (s' − s)(af(s') + t)` satisfies
`f(1) ≤ e^a(f(0) + t)`. -/
private theorem traceMax_gronwall (f : ℝ → ℝ) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (h : ∀ s s', 0 ≤ s → s ≤ s' → f s' - f s ≤ (s' - s) * (a * f s' + t)) :
    f 1 ≤ Real.exp a * (f 0 + t) := by
  have key : ∀ N : ℕ, a < N → (1 + -a / N) ^ N * f 1 ≤ f 0 + t := by
    intro N hN
    have hN0 : (0 : ℝ) < N := lt_of_le_of_lt ha hN
    have hq0 : 0 ≤ 1 + -a / N := by
      rw [neg_div, ← sub_eq_add_neg, sub_nonneg, div_le_one hN0]; exact hN.le
    have hq1 : 1 + -a / N ≤ 1 := by
      have : 0 ≤ a / N := by positivity
      rw [neg_div]; linarith
    have ind : ∀ k : ℕ, (1 + -a / N) ^ k * f (k / N) ≤ f 0 + k / N * t := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hs := h (k / N) ((k + 1 : ℕ) / N) (by positivity)
          (by gcongr; exact_mod_cast Nat.le_succ k)
        have hd : (((k + 1 : ℕ) : ℝ) / N - k / N) = 1 / N := by push_cast; ring
        rw [hd] at hs
        have h1 : (1 + -a / N) * f ((k + 1 : ℕ) / N) ≤ f (k / N) + 1 / N * t := by
          have : (1 + -a / N) * f ((k + 1 : ℕ) / N) =
            f ((k + 1 : ℕ) / N) - 1 / N * (a * f ((k + 1 : ℕ) / N)) := by ring
          rw [this]; linarith
        have hp0 : 0 ≤ (1 + -a / N) ^ k := pow_nonneg hq0 k
        have hp1 : (1 + -a / N) ^ k ≤ 1 := pow_le_one₀ hq0 hq1
        have ht' : 0 ≤ 1 / N * t := by positivity
        calc (1 + -a / N) ^ (k + 1) * f ((k + 1 : ℕ) / N)
            = (1 + -a / N) ^ k * ((1 + -a / N) * f ((k + 1 : ℕ) / N)) := by ring
          _ ≤ (1 + -a / N) ^ k * (f (k / N) + 1 / N * t) := mul_le_mul_of_nonneg_left h1 hp0
          _ = (1 + -a / N) ^ k * f (k / N) + (1 + -a / N) ^ k * (1 / N * t) := by ring
          _ ≤ (f 0 + k / N * t) + 1 * (1 / N * t) :=
              add_le_add ih (mul_le_mul_of_nonneg_right hp1 ht')
          _ = f 0 + ((k + 1 : ℕ) : ℝ) / N * t := by push_cast; ring
    have := ind N
    rwa [div_self hN0.ne', one_mul] at this
  have hlim := (Real.tendsto_one_add_div_pow_exp (-a)).mul_const (f 1)
  obtain ⟨N0, hN0⟩ := exists_nat_gt a
  have hle : Real.exp (-a) * f 1 ≤ f 0 + t :=
    le_of_tendsto hlim (Filter.eventually_atTop.2 ⟨N0, fun N hN =>
      key N (hN0.trans_le (by exact_mod_cast hN))⟩)
  have := mul_le_mul_of_nonneg_left hle (Real.exp_pos a).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this

/-! ### One Gaussian step -/

/-- The functional `Tr(cosh(λM) − I)` of §15.4 [sub:continuation-4], written with exponentials. -/
def traceMax_cosh {d : Type*} [Fintype d] [DecidableEq d] (lam : ℝ) (M : Matrix d d ℂ) : ℝ :=
  (Matrix.trace (NormedSpace.exp ((lam : ℂ) • M) + NormedSpace.exp (-((lam : ℂ) • M)))).re / 2 -
    Fintype.card d

section Step

open scoped ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- `Tr(cosh(λM) − I)` with the two traces separated. -/
private theorem traceMax_cosh_eq (lam : ℝ) (M : Matrix d d ℂ) :
    traceMax_cosh lam M = ((Matrix.trace (NormedSpace.exp ((lam : ℂ) • M))).re +
      (Matrix.trace (NormedSpace.exp (((-lam : ℝ) : ℂ) • M))).re) / 2 - Fintype.card d := by
  unfold traceMax_cosh
  rw [Matrix.trace_add, Complex.add_re, Complex.ofReal_neg, neg_smul]

/-- With `S = ∑_i B_i² ≤ b` and `Tr S ≤ h`, the mean of the traces of `e^{±λY + λ²S/2}`, less the
dimension, is at most `e^{λ²b/2}(Tr(cosh(λY) − I) + λ²h/2)`. -/
private theorem traceMax_shift {m : ℕ} {Y : Matrix d d ℂ} (B : Fin m → Matrix d d ℂ)
    (hY : Y.IsHermitian) (hB : ∀ i, (B i).IsHermitian) {lam b h : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ v : d → ℂ, ∑ i, ∑ p, ‖(B i *ᵥ v) p‖ ^ 2 ≤ b * ∑ p, ‖v p‖ ^ 2)
    (hh : ∑ i, ∑ p, ∑ q, ‖B i p q‖ ^ 2 ≤ h) :
    ((Matrix.trace (NormedSpace.exp ((lam : ℂ) • Y +
        ((lam ^ 2 / 2 : ℝ) : ℂ) • ∑ i, B i * B i))).re +
      (Matrix.trace (NormedSpace.exp (((-lam : ℝ) : ℂ) • Y +
        ((lam ^ 2 / 2 : ℝ) : ℂ) • ∑ i, B i * B i))).re) / 2 - Fintype.card d ≤
      Real.exp (lam ^ 2 * b / 2) * (traceMax_cosh lam Y + lam ^ 2 * h / 2) := by
  have hsa : ∀ t : ℝ, IsSelfAdjoint (t : ℂ) := fun t => Complex.conj_ofReal t
  have hh0 : 0 ≤ h := le_trans (by positivity) hh
  set S : Matrix d d ℂ := ∑ i, B i * B i with hSdef
  have hSpsd : S.PosSemidef := posSemidef_sum _ fun i _ => traceMax_sq_psd (hB i)
  have hS : S.IsHermitian := hSpsd.isHermitian
  have hStr : (Matrix.trace S).re ≤ h := by
    rw [hSdef, Matrix.trace_sum, Complex.re_sum]
    exact le_of_eq_of_le (Finset.sum_congr rfl fun i _ => traceMax_trace_sq (hB i)) hh
  -- the interpolation
  let E : ℝ → ℝ → Matrix d d ℂ := fun σ s =>
    NormedSpace.exp ((σ : ℂ) • Y + ((s * (lam ^ 2 / 2) : ℝ) : ℂ) • S)
  let f : ℝ → ℝ := fun s =>
    ((Matrix.trace (E lam s)).re + (Matrix.trace (E (-lam) s)).re) / 2 - Fintype.card d
  have hXh : ∀ σ s : ℝ, ((σ : ℂ) • Y + ((s * (lam ^ 2 / 2) : ℝ) : ℂ) • S).IsHermitian :=
    fun σ s => (hY.smul (hsa σ)).add (hS.smul (hsa _))
  have htan : ∀ σ s s' : ℝ, (Matrix.trace (E σ s')).re -
      (s' - s) * (lam ^ 2 / 2) * (Matrix.trace (S * E σ s')).re ≤ (Matrix.trace (E σ s)).re := by
    intro σ s s'
    have h1 := traceMax_tangent (hXh σ s') (hS.smul (hsa (-((s' - s) * (lam ^ 2 / 2)))))
    have h2 : ((σ : ℂ) • Y + ((s' * (lam ^ 2 / 2) : ℝ) : ℂ) • S) +
        ((-((s' - s) * (lam ^ 2 / 2)) : ℝ) : ℂ) • S =
        (σ : ℂ) • Y + ((s * (lam ^ 2 / 2) : ℝ) : ℂ) • S := by
      push_cast
      module
    rw [h2, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      Matrix.trace_mul_comm] at h1
    simp only [E]
    linarith
  have hstep : ∀ s s', 0 ≤ s → s ≤ s' →
      f s' - f s ≤ (s' - s) * (lam ^ 2 * b / 2 * f s' + lam ^ 2 * h / 2) := by
    intro s s' hs hss
    have hs' : 0 ≤ s' := hs.trans hss
    set P : Matrix d d ℂ := (E lam s' + E (-lam) s') - (2 : ℂ) • 1 with hP
    have hPpsd : P.PosSemidef := by
      have h1 := traceMax_exp_psd (hXh lam s')
      have h2 := traceMax_exp_psd (hXh (-lam) s')
      have h3 : (((2 * (s' * (lam ^ 2 / 2)) : ℝ) : ℂ) • S).PosSemidef :=
        hSpsd.smul (Complex.zero_le_real.2 (by positivity))
      have h4 := (h1.add h2).add h3
      have h5 : P = (E lam s' - 1 - ((lam : ℂ) • Y + ((s' * (lam ^ 2 / 2) : ℝ) : ℂ) • S)) +
          (E (-lam) s' - 1 - (((-lam : ℝ) : ℂ) • Y + ((s' * (lam ^ 2 / 2) : ℝ) : ℂ) • S)) +
          ((2 * (s' * (lam ^ 2 / 2)) : ℝ) : ℂ) • S := by
        rw [hP]
        push_cast
        module
      rw [h5]
      exact h4
    have hPtr : (Matrix.trace P).re = 2 * f s' := by
      rw [hP, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one]
      simp only [f, Complex.sub_re, Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, Complex.natCast_re, Complex.natCast_im]
      ring
    have hSP : (Matrix.trace (S * P)).re = (Matrix.trace (S * E lam s')).re +
        (Matrix.trace (S * E (-lam) s')).re - 2 * (Matrix.trace S).re := by
      rw [hP, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
        Matrix.trace_add, Matrix.trace_smul]
      simp
    have hle := traceMax_trace_mul_le B hB hb hPpsd
    rw [← hSdef, hSP, hPtr] at hle
    have h1 := htan lam s s'
    have h2 := htan (-lam) s s'
    have hc : 0 ≤ (s' - s) * (lam ^ 2 / 2) := mul_nonneg (sub_nonneg.2 hss) (by positivity)
    have h3 : (Matrix.trace (S * E lam s')).re + (Matrix.trace (S * E (-lam) s')).re ≤
        2 * (b * f s' + h) := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hc
    have h5 : f s' - f s ≤ (s' - s) * (lam ^ 2 / 2) *
        ((Matrix.trace (S * E lam s')).re + (Matrix.trace (S * E (-lam) s')).re) / 2 := by
      simp only [f]
      linarith
    refine h5.trans (le_of_le_of_eq (div_le_div_of_nonneg_right h4 zero_le_two) (by ring))
  have hg := traceMax_gronwall f (a := lam ^ 2 * b / 2) (t := lam ^ 2 * h / 2) (by positivity)
    (by positivity) hstep
  have hf1 : f 1 = ((Matrix.trace (NormedSpace.exp ((lam : ℂ) • Y +
        ((lam ^ 2 / 2 : ℝ) : ℂ) • S))).re +
      (Matrix.trace (NormedSpace.exp (((-lam : ℝ) : ℂ) • Y +
        ((lam ^ 2 / 2 : ℝ) : ℂ) • S))).re) / 2 - Fintype.card d := by
    simp only [f, E, one_mul]
  have hf0 : f 0 = traceMax_cosh lam Y := by
    rw [traceMax_cosh_eq]
    simp only [f, E, zero_mul, Complex.ofReal_zero, zero_smul, add_zero]
  rw [← hf1, ← hf0]
  exact hg

/-- One Gaussian step for `Re Tr e^{σM}` with `σ² = λ²`. -/
private theorem traceMax_gauss {m : ℕ} {Y : Matrix d d ℂ} (B : Fin m → Matrix d d ℂ)
    (hY : Y.IsHermitian) (hB : ∀ i, (B i).IsHermitian) {lam σ : ℝ} (hσ : σ ^ 2 = lam ^ 2) :
    Integrable (fun g : Fin m → ℝ => (Matrix.trace (NormedSpace.exp
        ((σ : ℂ) • (Y + ∑ i, (g i : ℂ) • B i)))).re)
        (Measure.pi fun _ : Fin m => gaussianReal 0 1) ∧
      ∫ g, (Matrix.trace (NormedSpace.exp ((σ : ℂ) • (Y + ∑ i, (g i : ℂ) • B i)))).re
        ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) ≤
      (Matrix.trace (NormedSpace.exp ((σ : ℂ) • Y +
        ((lam ^ 2 / 2 : ℝ) : ℂ) • ∑ i, B i * B i))).re := by
  have hsa : ∀ t : ℝ, IsSelfAdjoint (t : ℂ) := fun t => Complex.conj_ofReal t
  have hS : (∑ i, B i * B i).IsHermitian :=
    (posSemidef_sum _ fun i _ => traceMax_sq_psd (hB i)).isHermitian
  have h := gauss_trExp_step ((σ : ℂ) • Y + ((lam ^ 2 / 2 : ℝ) : ℂ) • ∑ i, B i * B i)
    (fun i => (σ : ℂ) • B i) ((hY.smul (hsa σ)).add (hS.smul (hsa _)))
    fun i => (hB i).smul (hsa σ)
  have he : ∀ g : Fin m → ℝ, ((σ : ℂ) • Y + ((lam ^ 2 / 2 : ℝ) : ℂ) • ∑ i, B i * B i) +
      (∑ i, (g i : ℂ) • (σ : ℂ) • B i) - (1 / 2 : ℂ) • ∑ i, ((σ : ℂ) • B i) * ((σ : ℂ) • B i) =
      (σ : ℂ) • (Y + ∑ i, (g i : ℂ) • B i) := by
    intro g
    have h1 : ∑ i, ((σ : ℂ) • B i) * ((σ : ℂ) • B i) =
        ((lam ^ 2 : ℝ) : ℂ) • ∑ i, B i * B i := by
      rw [← hσ, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      push_cast
      rw [pow_two]
    have h2 : ∑ i, (g i : ℂ) • (σ : ℂ) • B i = (σ : ℂ) • ∑ i, (g i : ℂ) • B i := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    rw [h1, h2]
    push_cast
    module
  simp only [he] at h
  exact h

/-- The mean of `(u₁ + u₂)/2 − c` under a probability measure. -/
private theorem traceMax_mean {Ω : Type*} {_ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u₁ u₂ : Ω → ℝ} {a₁ a₂ : ℝ} (h₁ : Integrable u₁ μ)
    (h₂ : Integrable u₂ μ) (h₁' : ∫ ω, u₁ ω ∂μ ≤ a₁) (h₂' : ∫ ω, u₂ ω ∂μ ≤ a₂) (c : ℝ) :
    ∫ ω, ((u₁ ω + u₂ ω) / 2 - c) ∂μ ≤ (a₁ + a₂) / 2 - c := by
  have hadd : Integrable (fun ω => u₁ ω + u₂ ω) μ := h₁.add h₂
  rw [integral_sub (hadd.div_const 2) (integrable_const _), integral_div,
    integral_add h₁ h₂, integral_const, probReal_univ, one_smul]
  linarith

end Step

/-- §15.4 [sub:continuation-4], one Gaussian step: if `∑_iB_i² ≤ b` and `Tr ∑_iB_i² ≤ h`, the
expectation of `Tr(cosh(λY) − I)` grows at most from `F` to `e^{λ²b/2}(F + λ²h/2)`. The trace is
written with `(e^{λY} + e^{−λY})/2`. -/
theorem trace_cosh_step {d : Type*} [Fintype d] [DecidableEq d] {m : ℕ} (Y : Matrix d d ℂ)
    (B : Fin m → Matrix d d ℂ) (hY : Y.IsHermitian) (hB : ∀ i, (B i).IsHermitian) {lam b h : ℝ}
    (hb : ∀ v : d → ℂ, ∑ i, ∑ p, ‖(B i *ᵥ v) p‖ ^ 2 ≤ b * ∑ p, ‖v p‖ ^ 2)
    (hh : ∑ i, ∑ p, ∑ q, ‖B i p q‖ ^ 2 ≤ h) :
    let F : Matrix d d ℂ → ℝ := fun M => (Matrix.trace (NormedSpace.exp ((lam : ℂ) • M) +
      NormedSpace.exp (-((lam : ℂ) • M)))).re / 2 - Fintype.card d
    Integrable (fun g : Fin m → ℝ => F (Y + ∑ i, (g i : ℂ) • B i))
        (Measure.pi fun _ : Fin m => gaussianReal 0 1) ∧
      ∫ g, F (Y + ∑ i, (g i : ℂ) • B i) ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) ≤
        Real.exp (lam ^ 2 * b / 2) * (F Y + lam ^ 2 * h / 2) := by
  have hF : ∀ M : Matrix d d ℂ, (Matrix.trace (NormedSpace.exp ((lam : ℂ) • M) +
      NormedSpace.exp (-((lam : ℂ) • M)))).re / 2 - Fintype.card d = traceMax_cosh lam M :=
    fun M => by rw [traceMax_cosh]
  simp only [hF]
  obtain ⟨hi1, hE1⟩ := traceMax_gauss B hY hB (σ := lam) (lam := lam) rfl
  obtain ⟨hi2, hE2⟩ := traceMax_gauss B hY hB (σ := -lam) (lam := lam) (neg_sq lam)
  have hint := ((hi1.add hi2).div_const 2).sub (integrable_const (Fintype.card d : ℝ))
  have heq : (fun g : Fin m → ℝ => traceMax_cosh lam (Y + ∑ i, (g i : ℂ) • B i)) = fun g =>
      ((Matrix.trace (NormedSpace.exp ((lam : ℂ) • (Y + ∑ i, (g i : ℂ) • B i)))).re +
        (Matrix.trace (NormedSpace.exp (((-lam : ℝ) : ℂ) • (Y + ∑ i, (g i : ℂ) • B i)))).re) / 2 -
          Fintype.card d := by
    funext g
    rw [traceMax_cosh_eq]
  have hint' : Integrable (fun g : Fin m → ℝ => traceMax_cosh lam (Y + ∑ i, (g i : ℂ) • B i))
      (Measure.pi fun _ : Fin m => gaussianReal 0 1) := by
    rw [heq]
    exact hint
  refine ⟨hint', ?_⟩
  rcases isEmpty_or_nonempty d with hd | hd
  · have h0 : ∀ M : Matrix d d ℂ, traceMax_cosh lam M = 0 := fun M => by
      simp [traceMax_cosh, Matrix.trace]
    have hh0 : 0 ≤ h := le_trans (by positivity) hh
    simp only [h0, integral_zero]
    positivity
  · have hb0 : 0 ≤ b := by
      obtain ⟨p⟩ := hd
      have h1 := hb (Pi.single p 1)
      have h2 : ∑ q, ‖(Pi.single p 1 : d → ℂ) q‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single p] <;> simp +contextual
      rw [h2, mul_one] at h1
      exact le_trans (by positivity) h1
    refine le_trans ?_ (traceMax_shift B hY hB hb0 hb hh)
    rw [heq]
    exact traceMax_mean hi1 hi2 hE1 hE2 _

/-! ### Convexity and the crossing of a level -/

section Functional

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- `Re Tr e^{aX + bY} ≤ a Re Tr e^X + b Re Tr e^Y` for Hermitian `X`, `Y`, if `a, b ≥ 0` and
`a + b = 1`. -/
private theorem traceMax_convex {X Y : Matrix d d ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (Matrix.trace (NormedSpace.exp ((a : ℂ) • X + (b : ℂ) • Y))).re ≤
      a * (Matrix.trace (NormedSpace.exp X)).re + b * (Matrix.trace (NormedSpace.exp Y)).re := by
  have hsa : ∀ t : ℝ, IsSelfAdjoint (t : ℂ) := fun t => Complex.conj_ofReal t
  have hZ : ((a : ℂ) • X + (b : ℂ) • Y).IsHermitian := (hX.smul (hsa a)).add (hY.smul (hsa b))
  set Z : Matrix d d ℂ := (a : ℂ) • X + (b : ℂ) • Y with hZdef
  have h1 := traceMax_tangent hZ (hX.sub hZ)
  have h2 := traceMax_tangent hZ (hY.sub hZ)
  rw [add_sub_cancel] at h1 h2
  have hb' : (b : ℂ) = 1 - a := by
    rw [eq_sub_iff_add_eq', ← Complex.ofReal_add, hab, Complex.ofReal_one]
  have h3 : (a : ℂ) • (X - Z) + (b : ℂ) • (Y - Z) = 0 := by
    rw [hZdef, hb']
    module
  have h4 : a * (Matrix.trace (NormedSpace.exp Z * (X - Z))).re +
      b * (Matrix.trace (NormedSpace.exp Z * (Y - Z))).re = 0 := by
    have h5 := congrArg (fun M => (Matrix.trace (NormedSpace.exp Z * M)).re) h3
    simpa only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      Complex.add_re, Complex.re_ofReal_mul, Matrix.mul_zero, Matrix.trace_zero,
      Complex.zero_re] using h5
  have h6 : a * (Matrix.trace (NormedSpace.exp Z)).re + b * (Matrix.trace (NormedSpace.exp Z)).re =
      (Matrix.trace (NormedSpace.exp Z)).re := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- `Tr(cosh(λM) − I) = ∑_p(cosh(λx_p) − 1)` over the eigenvalues `x_p` of `M`. -/
private theorem traceMax_cosh_sum {M : Matrix d d ℂ} (hM : M.IsHermitian) (lam : ℝ) :
    traceMax_cosh lam M = ∑ p, (Real.cosh (lam * hM.eigenvalues p) - 1) := by
  rw [traceMax_cosh_eq, traceMax_trace_exp hM, traceMax_trace_exp hM, ← Finset.sum_add_distrib,
    Finset.sum_div, Finset.sum_sub_distrib]
  simp [Real.cosh_eq]

/-- `Tr(cosh(λM) − I) ≥ 0`. -/
private theorem traceMax_cosh_nonneg {M : Matrix d d ℂ} (hM : M.IsHermitian) (lam : ℝ) :
    0 ≤ traceMax_cosh lam M := by
  rw [traceMax_cosh_sum hM]
  exact Finset.sum_nonneg fun p _ => sub_nonneg.2 (Real.one_le_cosh _)

/-- `M ↦ Tr(cosh(λM) − I)` is continuous. -/
private theorem traceMax_cosh_continuous (lam : ℝ) :
    Continuous (traceMax_cosh lam : Matrix d d ℂ → ℝ) := by
  have h : ∀ σ : ℝ, Continuous fun M : Matrix d d ℂ =>
      (Matrix.trace (NormedSpace.exp ((σ : ℂ) • M))).re := fun σ =>
    traceMax_continuous.comp (continuous_const_smul (σ : ℂ))
  have he : (traceMax_cosh lam : Matrix d d ℂ → ℝ) = fun M : Matrix d d ℂ =>
      ((Matrix.trace (NormedSpace.exp ((lam : ℂ) • M))).re +
        (Matrix.trace (NormedSpace.exp (((-lam : ℝ) : ℂ) • M))).re) / 2 - Fintype.card d :=
    funext fun M => traceMax_cosh_eq lam M
  rw [he]
  exact (((h lam).add (h (-lam))).div_const 2).sub continuous_const

/-- `Tr(cosh(λM) − I)` is convex on Hermitian matrices. -/
private theorem traceMax_cosh_convex {X Y : Matrix d d ℂ} (hX : X.IsHermitian)
    (hY : Y.IsHermitian) (lam : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    traceMax_cosh lam ((a : ℂ) • X + (b : ℂ) • Y) ≤
      a * traceMax_cosh lam X + b * traceMax_cosh lam Y := by
  have hsa : ∀ t : ℝ, IsSelfAdjoint (t : ℂ) := fun t => Complex.conj_ofReal t
  have h : ∀ σ : ℝ, (Matrix.trace (NormedSpace.exp ((σ : ℂ) • ((a : ℂ) • X + (b : ℂ) • Y)))).re ≤
      a * (Matrix.trace (NormedSpace.exp ((σ : ℂ) • X))).re +
        b * (Matrix.trace (NormedSpace.exp ((σ : ℂ) • Y))).re := by
    intro σ
    rw [smul_add, smul_comm (σ : ℂ) (a : ℂ), smul_comm (σ : ℂ) (b : ℂ)]
    exact traceMax_convex (hX.smul (hsa σ)) (hY.smul (hsa σ)) ha hb hab
  have h1 := h lam
  have h2 := h (-lam)
  have h3 : a * (Fintype.card d : ℝ) + b * Fintype.card d = Fintype.card d := by
    rw [← add_mul, hab, one_mul]
  rw [traceMax_cosh_eq, traceMax_cosh_eq, traceMax_cosh_eq]
  linarith

/-- If all eigenvalues of `M` have modulus at most `r`, then `‖Mv‖ ≤ r‖v‖`. -/
private theorem traceMax_norm_le {M : Matrix d d ℂ} (hM : M.IsHermitian) {r : ℝ}
    (hr : ∀ p, |hM.eigenvalues p| ≤ r) (v : d → ℂ) :
    ∑ p, ‖(M *ᵥ v) p‖ ^ 2 ≤ r ^ 2 * ∑ p, ‖v p‖ ^ 2 := by
  have hS := traceMax_spectral hM
  set U : Matrix d d ℂ := hM.eigenvectorUnitary.val with hU
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hM.eigenvectorUnitary.property
  have hUU' : U * star U = 1 := Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.property
  -- a unitary matrix keeps the norm
  have hiso : ∀ (V : Matrix d d ℂ), star V * V = 1 → ∀ z : d → ℂ,
      ∑ p, ‖(V *ᵥ z) p‖ ^ 2 = ∑ p, ‖z p‖ ^ 2 := by
    intro V hV z
    have h : star (V *ᵥ z) ⬝ᵥ (V *ᵥ z) = star z ⬝ᵥ z := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.star_eq_conjTranspose, hV,
        one_mulVec]
    rw [traceMax_star_dot, traceMax_star_dot] at h
    exact_mod_cast h
  have hv : ∑ p, ‖(star U *ᵥ v) p‖ ^ 2 = ∑ p, ‖v p‖ ^ 2 :=
    hiso (star U) (by rw [star_star, hUU']) v
  have hMv : M *ᵥ v =
      U *ᵥ (diagonal (fun p => ((hM.eigenvalues p : ℝ) : ℂ)) *ᵥ (star U *ᵥ v)) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← hS]
  rw [hMv, hiso U hUU, ← hv, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [mulVec_diagonal, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hr p) 2) (sq_nonneg _)

/-- If `‖Mv‖ > r‖v‖` for some `v`, then `Tr(cosh(λM) − I) ≥ cosh(λr) − 1`. -/
private theorem traceMax_cross {M : Matrix d d ℂ} (hM : M.IsHermitian) {r lam : ℝ} (hr : 0 < r)
    (hlam : 0 < lam)
    (h : ¬ ∀ v : d → ℂ, ∑ p, ‖(M *ᵥ v) p‖ ^ 2 ≤ r ^ 2 * ∑ p, ‖v p‖ ^ 2) :
    Real.cosh (lam * r) - 1 ≤ traceMax_cosh lam M := by
  obtain ⟨p, hp⟩ : ∃ p, r < |hM.eigenvalues p| := by
    by_contra hcon
    push Not at hcon
    exact h fun v => traceMax_norm_le hM hcon v
  rw [traceMax_cosh_sum hM]
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun q => Real.cosh (lam * hM.eigenvalues q) - 1)
    (fun q _ => sub_nonneg.2 (Real.one_le_cosh _)) (Finset.mem_univ p))
  refine sub_le_sub_right (Real.cosh_le_cosh.2 ?_) 1
  rw [abs_mul, abs_mul, abs_of_pos hlam, abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left hp.le hlam.le

end Functional

/-! ### Tools on the grid -/

section Tools

/-- The maximal inequality on a past event: a nonnegative adapted process that does not increase in
mean on past events from the time `k` to `K` satisfies
`L·μ(A ∩ {∃ i ∈ [k, K], L ≤ M_i}) ≤ ∫_A M_k`. -/
private theorem traceMax_ville {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {𝓕 : Filtration ℕ mΩ} {M : ℕ → Ω → ENNReal} {L : ENNReal} {K k₀ : ℕ}
    (hM : ∀ k, Measurable[𝓕 k] (M k))
    (hstep : ∀ k, k₀ ≤ k → k < K → ∀ A : Set Ω, MeasurableSet[𝓕 k] A →
      ∫⁻ ω in A, M (k + 1) ω ∂μ ≤ ∫⁻ ω in A, M k ω ∂μ) (j : ℕ) :
    ∀ k, k₀ ≤ k → k + j = K → ∀ A : Set Ω, MeasurableSet[𝓕 k] A →
      L * μ (A ∩ {ω | ∃ i, k ≤ i ∧ i ≤ K ∧ L ≤ M i ω}) ≤ ∫⁻ ω in A, M k ω ∂μ := by
  -- Markov's inequality on a past event
  have hmarkov : ∀ k, ∀ A : Set Ω, MeasurableSet[𝓕 k] A → (∀ ω ∈ A, L ≤ M k ω) →
      L * μ A ≤ ∫⁻ ω in A, M k ω ∂μ := by
    intro k A hA hL
    rw [← setLIntegral_const]
    exact setLIntegral_mono' (𝓕.le k _ hA) hL
  have hlev : ∀ k, MeasurableSet[𝓕 k] {ω | L ≤ M k ω} := fun k => (hM k) measurableSet_Ici
  induction j with
  | zero =>
    intro k _ hkK A hA
    have hk : k = K := by omega
    refine le_trans (mul_le_mul_right (measure_mono ?_) L) ((hmarkov k (A ∩ {ω | L ≤ M k ω})
      (hA.inter (hlev k)) fun ω hω => hω.2).trans (lintegral_mono_set Set.inter_subset_left))
    rintro ω ⟨hωA, i, hki, hiK, hi⟩
    have : i = k := by omega
    exact ⟨hωA, this ▸ hi⟩
  | succ j ih =>
    intro k hk hkK A hA
    set A1 : Set Ω := A ∩ {ω | L ≤ M k ω} with hA1
    set A2 : Set Ω := A \ {ω | L ≤ M k ω} with hA2
    have hA1m : MeasurableSet[𝓕 k] A1 := hA.inter (hlev k)
    have hA2m : MeasurableSet[𝓕 k] A2 := hA.diff (hlev k)
    have h2 := (ih (k + 1) (by omega) (by omega) A2 (𝓕.mono (Nat.le_succ k) _ hA2m)).trans
      (hstep k hk (by omega) A2 hA2m)
    have h1 := hmarkov k A1 hA1m fun ω hω => hω.2
    have hsub : A ∩ {ω | ∃ i, k ≤ i ∧ i ≤ K ∧ L ≤ M i ω} ⊆
        A1 ∪ (A2 ∩ {ω | ∃ i, k + 1 ≤ i ∧ i ≤ K ∧ L ≤ M i ω}) := by
      rintro ω ⟨hωA, i, hki, hiK, hi⟩
      by_cases hL : L ≤ M k ω
      · exact Or.inl ⟨hωA, hL⟩
      · refine Or.inr ⟨⟨hωA, hL⟩, i, ?_, hiK, hi⟩
        rcases hki.eq_or_lt with rfl | hlt
        · exact absurd hi hL
        · exact hlt
    calc L * μ (A ∩ {ω | ∃ i, k ≤ i ∧ i ≤ K ∧ L ≤ M i ω})
        ≤ L * (μ A1 + μ (A2 ∩ {ω | ∃ i, k + 1 ≤ i ∧ i ≤ K ∧ L ≤ M i ω})) :=
          mul_le_mul_right ((measure_mono hsub).trans (measure_union_le _ _)) L
      _ ≤ ∫⁻ ω in A1, M k ω ∂μ + ∫⁻ ω in A2, M k ω ∂μ := by
          rw [mul_add]
          exact add_le_add h1 h2
      _ = ∫⁻ ω in A, M k ω ∂μ := lintegral_inter_add_sdiff _ _ (𝓕.le k _ (hlev k))

/-- From `L·m ≤ c·a` with `L > 0`: `m ≤ (c/L)·a`. -/
private theorem traceMax_le_div {m a : ENNReal} {L c : ℝ} (hL : 0 < L)
    (h : ENNReal.ofReal L * m ≤ ENNReal.ofReal c * a) : m ≤ ENNReal.ofReal (c / L) * a := by
  have hL0 : ENNReal.ofReal L ≠ 0 := (ENNReal.ofReal_pos.2 hL).ne'
  rw [ENNReal.ofReal_div_of_pos hL, ENNReal.div_eq_inv_mul, mul_assoc]
  calc m = (ENNReal.ofReal L)⁻¹ * (ENNReal.ofReal L * m) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hL0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ _ := mul_le_mul_right h _

variable {ι : Type*} [Fintype ι]

/-- The box indicator is Borel. -/
private theorem traceMax_boxInd_measurable (x : ℝ) : Measurable (boxInd (ι := ι) x) := by
  have hS : MeasurableSet {w : ι → ℝ | ∀ y, |w y| ≤ x} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
  unfold boxInd
  exact Measurable.ite hS measurable_const measurable_const

/-- Integrating out an independent coordinate, lower-integral form. -/
private theorem traceMax_indep_lintegral {Ω β γ : Type*} {mΩ : MeasurableSpace Ω}
    {mβ : MeasurableSpace β} {mγ : MeasurableSpace γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : Ω → β) (g : Ω → γ) (hZ : Measurable Z) (hg : Measurable g) (hind : IndepFun Z g P)
    (H : β × γ → ENNReal) (hH : Measurable H) :
    ∫⁻ ω, H (Z ω, g ω) ∂P = ∫⁻ ω, ∫⁻ y, H (Z ω, y) ∂(P.map g) ∂P := by
  have hmap : P.map (fun ω => (Z ω, g ω)) = (P.map Z).prod (P.map g) :=
    (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hg.aemeasurable).mp hind
  have hpair : Measurable (fun ω => (Z ω, g ω)) := hZ.prodMk hg
  rw [← lintegral_map hH hpair, hmap, lintegral_prod _ hH.aemeasurable]
  exact lintegral_map (hH.lintegral_prod_right' (ν := P.map g)) hZ

/-- The standard Gaussian law on `ℝ^ι` is a probability measure. -/
private theorem traceMax_stdGauss_prob : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss; infer_instance

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- Every step variance is nonnegative for `γ > 0`. -/
private theorem traceMax_stepVarN_nonneg (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (j : ℕ) :
    0 ≤ g.stepVarN γ j := by
  unfold GridNodes.stepVarN
  split_ifs with h
  · unfold GridNodes.stepVar remVar
    have h1 : g.time (Fin.castSucc ⟨j, h⟩) ≤ g.time (Fin.succ ⟨j, h⟩) :=
      g.strictMono.monotone Fin.castSucc_lt_succ.le
    have h2 := Real.exp_le_exp.2 (neg_le_neg h1)
    nlinarith
  · exact le_rfl

omit [Fintype ι] in
/-- The draw of a step before node `k` is measurable for the past at `k`. -/
private theorem traceMax_measurable_drawAt {j k : ℕ} (hjk : j < k) :
    Measurable[gridPast k] fun ω : GridSpace ι n Ωs => drawAt ω j := by
  by_cases h : j < n
  · have he : (fun ω : GridSpace ι n Ωs => drawAt ω j) = fun ω => ω.2.1 ⟨j, h⟩ := by
      funext ω; simp [drawAt, h]
    rw [he, measurable_iff_comap_le]
    exact le_sup_of_le_right (le_iSup₂_of_le (⟨j, h⟩ : Fin n) hjk le_rfl)
  · have he : (fun ω : GridSpace ι n Ωs => drawAt ω j) = fun _ => 0 := by
      funext ω; simp [drawAt, h]
    rw [he]; exact measurable_const

/-- Reindexing `ℝ^ι` by `Fin |ι|`: integrability and an upper bound for the Gaussian mean transfer
from the reindexed function. -/
private theorem traceMax_reindex (F : (ι → ℝ) → ℝ) {G : ℝ}
    (h : Integrable (fun x : Fin (Fintype.card ι) → ℝ => F fun c => x (Fintype.equivFin ι c))
        (Measure.pi fun _ : Fin (Fintype.card ι) => gaussianReal 0 1) ∧
      ∫ x, F (fun c => x (Fintype.equivFin ι c))
        ∂(Measure.pi fun _ : Fin (Fintype.card ι) => gaussianReal 0 1) ≤ G) :
    Integrable F (stdGauss ι) ∧ ∫ w, F w ∂stdGauss ι ≤ G := by
  set e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp := measurePreserving_piCongrLeft (fun _ : ι => gaussianReal 0 1) e
  have hfun : ⇑(MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e) =
      fun x c => x (Fintype.equivFin ι c) := by
    funext x c
    obtain ⟨i, rfl⟩ := e.surjective c
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    simp [e]
  refine ⟨?_, ?_⟩
  · unfold stdGauss
    refine (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).1 ?_
    rw [hfun]
    exact h.1
  · unfold stdGauss
    rw [← hmp.integral_comp' F]
    simp only [hfun]
    exact h.2

/-- Freezing one step of the grid, lower-integral form on an event of the past. -/
private theorem traceMax_lfreeze (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k : Fin n) (F : GridSpace ι n Ωs → (ι → ℝ) → ENNReal)
    (hF : Measurable[MeasurableSpace.comap Prod.fst (gridPast k) ⊔
      MeasurableSpace.comap Prod.snd inferInstance] (Function.uncurry F))
    (A : Set (GridSpace ι n Ωs)) (hA : MeasurableSet[gridPast k] A) :
    ∫⁻ ω in A, F ω (ω.2.1 k) ∂gridMeasure P =
      ∫⁻ ω in A, ∫⁻ w, F ω w ∂stdGauss ι ∂gridMeasure P := by
  have : IsProbabilityMeasure (stdGauss ι) := traceMax_stdGauss_prob
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  have hm := gridPast_le (ι := ι) (n := n) (Ωs := Ωs) k
  set G : GridSpace ι n Ωs → ι → ℝ := fun ω => ω.2.1 k with hGdef
  have hG : Measurable G :=
    (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  have hlaw : (gridMeasure P).map G = stdGauss ι :=
    ((measurePreserving_eval (fun _ : Fin n => stdGauss ι) k).comp
      (measurePreserving_fst.comp measurePreserving_snd)).map_eq
  have hfut : MeasurableSpace.comap G inferInstance ≤ gridFuture k :=
    le_sup_of_le_left (le_sup_of_le_right (le_iSup₂_of_le k le_rfl le_rfl))
  have hind : Indep (gridPast k) (MeasurableSpace.comap G inferInstance) (gridMeasure P) :=
    indep_of_indep_of_le_right (gridFuture_indep P k) hfut
  let mβ : MeasurableSpace (GridSpace ι n Ωs × ENNReal) :=
    @Prod.instMeasurableSpace _ _ (gridPast k) _
  set Z : GridSpace ι n Ωs → GridSpace ι n Ωs × ENNReal :=
    fun ω => (ω, A.indicator (fun _ => 1) ω) with hZdef
  have hZp : Measurable[gridPast k, mβ] Z := by
    let : MeasurableSpace (GridSpace ι n Ωs) := gridPast k
    exact measurable_id.prodMk (measurable_const.indicator hA)
  have hZ : Measurable[inferInstance, mβ] Z := hZp.mono hm le_rfl
  have hindZ : IndepFun Z G (gridMeasure P) := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hind hZp.comap_le
  set H : (GridSpace ι n Ωs × ENNReal) × (ι → ℝ) → ENNReal := fun p => p.1.2 * F p.1.1 p.2 with hH
  have hHm : Measurable[@Prod.instMeasurableSpace _ _ mβ _] H := by
    let : MeasurableSpace (GridSpace ι n Ωs) := gridPast k
    exact (measurable_snd.comp measurable_fst).mul
      (hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have key := traceMax_indep_lintegral (mβ := mβ) Z G hZ hG hindZ H hHm
  rw [hlaw] at key
  rw [← lintegral_indicator (hm _ hA), ← lintegral_indicator (hm _ hA)]
  convert key using 2
  · funext ω
    by_cases h : ω ∈ A <;> simp [hH, hZdef, hGdef, h]
  · funext ω
    simp only [hH, hZdef]
    rw [lintegral_const_mul' _ _ (by by_cases h : ω ∈ A <;> simp [h])]
    by_cases h : ω ∈ A <;> simp [h]

/-- One truncated Gaussian step: for `α, β ≥ 0`, a Hermitian base point `Y` and Hermitian
directions `K_c` with `∑_cK_c² ≤ b` and `Tr ∑_cK_c² ≤ h`, the lower integral of
`α·Tr(cosh(λ(Y + 1_{|w| ≤ x}∑_c w_cK_c)) − I) + β` is at most
`α·e^{λ²b/2}(Tr(cosh(λY) − I) + λ²h/2) + β`. -/
private theorem traceMax_truncStep {d : Type*} [Fintype d] [DecidableEq d] {Y : Matrix d d ℂ}
    (K : ι → Matrix d d ℂ) (hY : Y.IsHermitian) (hK : ∀ c, (K c).IsHermitian) (x : ℝ)
    {lam b h α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hb : ∀ v : d → ℂ, ∑ c, ∑ p, ‖(K c *ᵥ v) p‖ ^ 2 ≤ b * ∑ p, ‖v p‖ ^ 2)
    (hh : ∑ c, ∑ p, ∑ q, ‖K c p q‖ ^ 2 ≤ h) :
    ∫⁻ w, ENNReal.ofReal (α * traceMax_cosh lam (Y + ∑ c, ((boxInd x w * w c : ℝ) : ℂ) • K c) + β)
        ∂stdGauss ι ≤
      ENNReal.ofReal (α * (Real.exp (lam ^ 2 * b / 2) * (traceMax_cosh lam Y + lam ^ 2 * h / 2)) +
        β) := by
  have : IsProbabilityMeasure (stdGauss ι) := traceMax_stdGauss_prob
  have hsa : ∀ t : ℝ, IsSelfAdjoint (t : ℂ) := fun t => Complex.conj_ofReal t
  let M : (ι → ℝ) → Matrix d d ℂ := fun z => Y + ∑ c, ((z c : ℝ) : ℂ) • K c
  let φ : (ι → ℝ) → ℝ := fun z => α * traceMax_cosh lam (M z) + β
  have hMh : ∀ z, (M z).IsHermitian := fun z => hY.add
    (Finset.sum_induction _ (fun N : Matrix d d ℂ => N.IsHermitian) (fun _ _ ha hb => ha.add hb)
      isHermitian_zero fun c _ => (hK c).smul (hsa (z c)))
  have hMc : Continuous M := continuous_const.add (continuous_finsetSum _ fun c _ =>
    (Complex.continuous_ofReal.comp (continuous_apply c)).smul continuous_const)
  have hφc : Continuous φ :=
    (((traceMax_cosh_continuous lam).comp hMc).const_mul α).add continuous_const
  have hφ0 : ∀ z, 0 ≤ φ z := fun z =>
    add_nonneg (mul_nonneg hα (traceMax_cosh_nonneg (hMh z) lam)) hβ
  have hφconv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun z _ z' _ s t hs ht hst => ?_⟩
    have hsum : M (s • z + t • z') = (s : ℂ) • M z + (t : ℂ) • M z' := by
      have ht' : (t : ℂ) = 1 - s := by
        rw [eq_sub_iff_add_eq', ← Complex.ofReal_add, hst, Complex.ofReal_one]
      have h1 : ∑ c, (((s • z + t • z') c : ℝ) : ℂ) • K c =
          (s : ℂ) • (∑ c, ((z c : ℝ) : ℂ) • K c) + (t : ℂ) • (∑ c, ((z' c : ℝ) : ℂ) • K c) := by
        rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_smul]
        push_cast
        rw [add_smul]
      simp only [M]
      rw [h1, ht']
      module
    have h2 := traceMax_cosh_convex (hMh z) (hMh z') lam hs ht hst
    rw [← hsum] at h2
    have h3 : s * β + t * β = β := by rw [← add_mul, hst, one_mul]
    simp only [φ, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left h2 hα]
  -- the step without truncation
  set e := Fintype.equivFin ι with he
  have hstep := trace_cosh_step Y (fun i => K (e.symm i)) hY (fun i => hK _) (lam := lam) (b := b)
    (h := h) (fun v => le_of_eq_of_le (Equiv.sum_comp e.symm
      fun c => ∑ p, ‖(K c *ᵥ v) p‖ ^ 2) (hb v))
    (le_of_eq_of_le (Equiv.sum_comp e.symm fun c => ∑ p, ∑ q, ‖K c p q‖ ^ 2) hh)
  have hF : ∀ N : Matrix d d ℂ, (Matrix.trace (NormedSpace.exp ((lam : ℂ) • N) +
      NormedSpace.exp (-((lam : ℂ) • N)))).re / 2 - Fintype.card d = traceMax_cosh lam N :=
    fun N => by rw [traceMax_cosh]
  simp only [hF] at hstep
  have hMe : ∀ g : Fin (Fintype.card ι) → ℝ,
      Y + ∑ i, ((g i : ℝ) : ℂ) • K (e.symm i) = M fun c => g (e c) := by
    intro g
    simp only [M]
    refine congrArg (Y + ·) ?_
    rw [← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun c _ => by rw [Equiv.symm_apply_apply]
  simp only [hMe] at hstep
  obtain ⟨hint, hle⟩ := traceMax_reindex (fun z => traceMax_cosh lam (M z)) hstep
  have hintφ : Integrable φ (stdGauss ι) := (hint.const_mul α).add (integrable_const β)
  have hleφ : ∫ w, φ w ∂stdGauss ι ≤
      α * (Real.exp (lam ^ 2 * b / 2) * (traceMax_cosh lam Y + lam ^ 2 * h / 2)) + β := by
    simp only [φ]
    rw [integral_add (hint.const_mul α) (integrable_const β), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    linarith [mul_le_mul_of_nonneg_left hle hα]
  -- the truncation is even
  set S : Set (ι → ℝ) := {w | ∀ y, |w y| ≤ x} with hSdef
  have hbox : ∀ w : ι → ℝ, boxInd x w = S.indicator (fun _ => 1) w := by
    intro w
    unfold boxInd
    by_cases hw : ∀ y, |w y| ≤ x
    · rw [ite_eq_left hw, Set.indicator_of_mem (by exact hw)]
    · rw [ite_eq_right hw, Set.indicator_of_notMem (by exact hw)]
  have hS : MeasurableSet S := by
    have h1 : S = boxInd x ⁻¹' {1} := by
      ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hbox]
      by_cases hw : w ∈ S <;> simp [hw]
    rw [h1]
    exact traceMax_boxInd_measurable x (measurableSet_singleton 1)
  have hSs : ∀ w : ι → ℝ, -w ∈ S ↔ w ∈ S := fun w => by simp [hSdef]
  have hfr := gauss_symm_freeze_le φ hφconv hφc 0 id measurable_id (fun w => by simp) S hS hSs
    (by simpa using hintφ)
  simp only [zero_add, id] at hfr
  have hind : ∀ w : ι → ℝ, (fun c => boxInd x w * w c) = S.indicator id w := by
    intro w
    funext c
    rw [hbox]
    by_cases hw : w ∈ S <;> simp [hw]
  have hφS : ∀ w, φ (S.indicator id w) =
      α * traceMax_cosh lam (Y + ∑ c, ((boxInd x w * w c : ℝ) : ℂ) • K c) + β := by
    intro w
    rw [← hind w]
  have hintS : Integrable (fun w => φ (S.indicator id w)) (stdGauss ι) := by
    refine (hintφ.add (integrable_const (φ 0))).mono'
      (hφc.measurable.comp (measurable_id.indicator hS)).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (hφ0 _), Pi.add_apply]
    by_cases hw : w ∈ S
    · rw [Set.indicator_of_mem hw]
      linarith [hφ0 0, le_refl (φ w), show φ (id w) = φ w from congrArg φ (id_eq w)]
    · rw [Set.indicator_of_notMem hw]
      linarith [hφ0 w]
  simp only [← hφS]
  rw [← ofReal_integral_eq_lintegral_ofReal hintS (ae_of_all _ fun w => hφ0 _)]
  exact ENNReal.ofReal_le_ofReal (le_trans hfr hleφ)

end Tools

section Grid

variable {ι : Type} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The truncated Gaussian sum `∑_{k₀ ≤ j < k} 1_{|g| ≤ x}√v_j ∑_y g_yB_{j,y}` on a grid. -/
def gaussSum {d : Type} (g : GridNodes n) (γ x : ℝ) (B : ℕ → ι → GridSpace ι n Ωs → Matrix d d ℂ)
    (k₀ k : ℕ) (ω : GridSpace ι n Ωs) : Matrix d d ℂ :=
  ∑ j ∈ Finset.Ico k₀ k, ((boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
    ∑ y, ((drawAt ω j y : ℝ) : ℂ) • B j y ω

/-- §15.4 [sub:continuation-4]: for a self-adjoint sum with bracket at most `bw_j` and trace of the
bracket at most `Hw_j` at the step `j`, and `∑_jw_j ≤ ℓ`,
`P(A ∩ {sup‖Y‖ ≥ r}) ≤ (λ²/2)Hℓe^{λ²bℓ/2}/(cosh(λr) − 1)·P(A)` for every `λ > 0`. -/
theorem trace_maximal (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ x : ℝ} (hγ : 0 < γ) {d : Type} [Fintype d] [DecidableEq d]
    (B : ℕ → ι → GridSpace ι n Ωs → Matrix d d ℂ) (hBm : ∀ j y, Measurable[gridPast j] (B j y))
    (hBh : ∀ j y ω, (B j y ω).IsHermitian) {k₀ : ℕ} {A : Set (GridSpace ι n Ωs)}
    (hA : MeasurableSet[gridPast k₀] A) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) {b H ℓ r lam : ℝ}
    (hb0 : 0 ≤ b) (hH0 : 0 ≤ H) (hr : 0 < r) (hlam : 0 < lam)
    (hb : ∀ j ω (v : d → ℂ), k₀ ≤ j → g.stepVarN γ j * ∑ y, ∑ p, ‖(B j y ω *ᵥ v) p‖ ^ 2 ≤
      b * w j * ∑ p, ‖v p‖ ^ 2)
    (hH : ∀ j ω, k₀ ≤ j → g.stepVarN γ j * ∑ y, ∑ p, ∑ q, ‖B j y ω p q‖ ^ 2 ≤ H * w j)
    (hℓ : ∑ j ∈ Finset.Ico k₀ n, w j ≤ ℓ) :
    gridMeasure P (A ∩ {ω | ∃ k ≤ n, ¬ ∀ v : d → ℂ,
        ∑ p, ‖(gaussSum g γ x B k₀ k ω *ᵥ v) p‖ ^ 2 ≤ r ^ 2 * ∑ p, ‖v p‖ ^ 2}) ≤
      ENNReal.ofReal (lam ^ 2 / 2 * H * ℓ * Real.exp (lam ^ 2 * b * ℓ / 2) /
        (Real.cosh (lam * r) - 1)) * gridMeasure P A := by
  have : IsProbabilityMeasure (stdGauss ι) := traceMax_stdGauss_prob
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  have : SecondCountableTopology (Matrix d d ℂ) :=
    inferInstanceAs (SecondCountableTopology (d → d → ℂ))
  have hsa : ∀ t : ℝ, IsSelfAdjoint (t : ℂ) := fun t => Complex.conj_ofReal t
  have hv0 : ∀ j, 0 ≤ g.stepVarN γ j := traceMax_stepVarN_nonneg g hγ
  have hcosh : 0 < Real.cosh (lam * r) - 1 :=
    sub_pos.2 (Real.one_lt_cosh.2 (mul_pos hlam hr).ne')
  have hzero : ∀ k ≤ k₀, ∀ ω : GridSpace ι n Ωs, gaussSum g γ x B k₀ k ω = 0 := fun k hk ω => by
    rw [gaussSum, Finset.Ico_eq_empty_of_le hk, Finset.sum_empty]
  have hsmall : ∀ k ≤ k₀, ∀ (ω : GridSpace ι n Ωs) (v : d → ℂ),
      ∑ p, ‖(gaussSum g γ x B k₀ k ω *ᵥ v) p‖ ^ 2 ≤ r ^ 2 * ∑ p, ‖v p‖ ^ 2 := by
    intro k hk ω v
    have h0 : ∑ p, ‖(gaussSum g γ x B k₀ k ω *ᵥ v) p‖ ^ 2 = 0 := by simp [hzero k hk ω]
    rw [h0]
    positivity
  -- the clock and the process
  let W : ℕ → ℝ := fun k => ∑ j ∈ Finset.Ico k₀ k, w j
  have hW0 : ∀ k, 0 ≤ W k := fun k => Finset.sum_nonneg fun j _ => hw j
  have hWℓ : ∀ k ≤ n, W k ≤ ℓ := fun k hk =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hk)
      fun j _ _ => hw j).trans hℓ
  let Y : ℕ → GridSpace ι n Ωs → Matrix d d ℂ := gaussSum g γ x B k₀
  let K : ℕ → ι → GridSpace ι n Ωs → Matrix d d ℂ := fun j c ω =>
    ((Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) • B j c ω
  let Z : ℕ → GridSpace ι n Ωs → ℝ := fun k ω =>
    Real.exp (-(lam ^ 2 * b / 2 * W k)) * traceMax_cosh lam (Y k ω) + lam ^ 2 * H / 2 * (ℓ - W k)
  have hYh : ∀ k ω, (Y k ω).IsHermitian := fun k ω =>
    Finset.sum_induction _ (fun N : Matrix d d ℂ => N.IsHermitian) (fun _ _ ha hb => ha.add hb)
      isHermitian_zero fun j _ => (Finset.sum_induction _ (fun N : Matrix d d ℂ => N.IsHermitian)
        (fun _ _ ha hb => ha.add hb) isHermitian_zero
          fun c _ => (hBh j c ω).smul (hsa _)).smul (hsa _)
  have hKh : ∀ j c ω, (K j c ω).IsHermitian := fun j c ω => (hBh j c ω).smul (hsa _)
  -- measurability
  have hYm : ∀ k, Measurable[gridPast k] (Y k) := by
    intro k
    refine Finset.measurable_sum _ fun j hj => ?_
    have hjk : j < k := (Finset.mem_Ico.1 hj).2
    have hdraw : Measurable[gridPast k] fun ω : GridSpace ι n Ωs => drawAt ω j :=
      traceMax_measurable_drawAt hjk
    refine (Complex.measurable_ofReal.comp
      (((traceMax_boxInd_measurable x).comp hdraw).mul_const _)).smul
        (Finset.measurable_sum _ fun c _ => ?_)
    exact (Complex.measurable_ofReal.comp ((measurable_pi_apply c).comp hdraw)).smul
      ((hBm j c).mono (gridPast_mono hjk.le) le_rfl)
  have hZm : ∀ k, Measurable[gridPast k] (Z k) := fun k =>
    (((traceMax_cosh_continuous lam).measurable.comp (hYm k)).const_mul _).add_const _
  -- the step
  have hnext : ∀ k, k₀ ≤ k → ∀ ω, Y (k + 1) ω =
      Y k ω + ∑ c, ((boxInd x (drawAt ω k) * drawAt ω k c : ℝ) : ℂ) • K k c ω := by
    intro k hk ω
    simp only [Y, gaussSum]
    rw [Finset.sum_Ico_succ_top hk, Finset.smul_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun c _ => ?_)
    simp only [K, smul_smul]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    refine congrArg (fun t : ℝ => (t : ℂ) • B k c ω) (by ring)
  have hsq : ∀ (k : ℕ) (z : ℂ), ‖((Real.sqrt (g.stepVarN γ k) : ℝ) : ℂ) * z‖ ^ 2 =
      g.stepVarN γ k * ‖z‖ ^ 2 := by
    intro k z
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hv0 k)]
  have hKb : ∀ k, k₀ ≤ k → ∀ ω (v : d → ℂ),
      ∑ c, ∑ p, ‖(K k c ω *ᵥ v) p‖ ^ 2 ≤ b * w k * ∑ p, ‖v p‖ ^ 2 := by
    intro k hk ω v
    refine le_of_eq_of_le ?_ (hb k ω v hk)
    simp only [K, smul_mulVec, Pi.smul_apply, smul_eq_mul, hsq, Finset.mul_sum]
  have hKh' : ∀ k, k₀ ≤ k → ∀ ω, ∑ c, ∑ p, ∑ q, ‖K k c ω p q‖ ^ 2 ≤ H * w k := by
    intro k hk ω
    refine le_of_eq_of_le ?_ (hH k ω hk)
    simp only [K, Matrix.smul_apply, smul_eq_mul, hsq, Finset.mul_sum]
  have hstep : ∀ k, k₀ ≤ k → k < n → ∀ A' : Set (GridSpace ι n Ωs), MeasurableSet[gridPast k] A' →
      ∫⁻ ω in A', ENNReal.ofReal (Z (k + 1) ω) ∂gridMeasure P ≤
        ∫⁻ ω in A', ENNReal.ofReal (Z k ω) ∂gridMeasure P := by
    intro k hk hkn A' hA'
    have hWs : W (k + 1) = W k + w k := Finset.sum_Ico_succ_top hk w
    let F : GridSpace ι n Ωs → (ι → ℝ) → ENNReal := fun ω z => ENNReal.ofReal
      (Real.exp (-(lam ^ 2 * b / 2 * W (k + 1))) *
        traceMax_cosh lam (Y k ω + ∑ c, ((boxInd x z * z c : ℝ) : ℂ) • K k c ω) +
          lam ^ 2 * H / 2 * (ℓ - W (k + 1)))
    have hF : Measurable[MeasurableSpace.comap Prod.fst (gridPast k) ⊔
        MeasurableSpace.comap Prod.snd inferInstance] (Function.uncurry F) := by
      let : MeasurableSpace (GridSpace ι n Ωs) := gridPast k
      have hKm : ∀ c, Measurable (K k c) := fun c =>
        (hBm k c).const_smul ((Real.sqrt (g.stepVarN γ k) : ℝ) : ℂ)
      have hsum : Measurable fun p : GridSpace ι n Ωs × (ι → ℝ) =>
          ∑ c, ((boxInd x p.2 * p.2 c : ℝ) : ℂ) • K k c p.1 :=
        Finset.measurable_sum _ fun c _ =>
          (Complex.measurable_ofReal.comp
            (((traceMax_boxInd_measurable x).comp measurable_snd).mul
              ((measurable_pi_apply c).comp measurable_snd))).smul ((hKm c).comp measurable_fst)
      exact ENNReal.measurable_ofReal.comp
        ((((traceMax_cosh_continuous lam).measurable.comp
          (((hYm k).comp measurable_fst).add hsum)).const_mul _).add_const _)
    have heq : ∀ ω, ENNReal.ofReal (Z (k + 1) ω) = F ω (ω.2.1 ⟨k, hkn⟩) := by
      intro ω
      have hd : drawAt ω k = ω.2.1 ⟨k, hkn⟩ := by simp [drawAt, hkn]
      simp only [Z, F, hnext k hk ω, hd]
    rw [lintegral_congr heq, traceMax_lfreeze P ⟨k, hkn⟩ F hF A' hA']
    refine lintegral_mono fun ω => ?_
    refine (traceMax_truncStep (fun c => K k c ω) (hYh k ω) (fun c => hKh k c ω) x
      (Real.exp_pos _).le (mul_nonneg (by positivity) (sub_nonneg.2 (hWℓ (k + 1) hkn)))
      (hKb k hk ω) (hKh' k hk ω)).trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [Z]
    rw [← mul_assoc, ← Real.exp_add, hWs]
    have h1 : -(lam ^ 2 * b / 2 * (W k + w k)) + lam ^ 2 * (b * w k) / 2 =
        -(lam ^ 2 * b / 2 * W k) := by ring
    rw [h1]
    have h2 : Real.exp (-(lam ^ 2 * b / 2 * W k)) ≤ 1 := by
      refine Real.exp_le_one_iff.2 (neg_nonpos.2 ?_)
      have := hW0 k
      positivity
    have h3 : 0 ≤ lam ^ 2 * (H * w k) / 2 := by
      have := hw k
      positivity
    nlinarith [mul_le_mul_of_nonneg_right h2 h3]
  -- the maximal inequality
  let L : ℝ := Real.exp (-(lam ^ 2 * b / 2 * ℓ)) * (Real.cosh (lam * r) - 1)
  have hL : 0 < L := mul_pos (Real.exp_pos _) hcosh
  rcases lt_or_ge n k₀ with hnk | hnk
  · have hempty : A ∩ {ω | ∃ k ≤ n, ¬ ∀ v : d → ℂ,
        ∑ p, ‖(gaussSum g γ x B k₀ k ω *ᵥ v) p‖ ^ 2 ≤ r ^ 2 * ∑ p, ‖v p‖ ^ 2} = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro ω ⟨-, k, hk, hcon⟩
      refine hcon fun v => ?_
      exact hsmall k (by omega) ω v
    rw [hempty, measure_empty]
    exact zero_le
  · have hville := traceMax_ville (𝓕 := gridFiltration) (μ := gridMeasure P)
      (M := fun k ω => ENNReal.ofReal (Z k ω)) (L := ENNReal.ofReal L) (K := n) (k₀ := k₀)
      (fun k => ENNReal.measurable_ofReal.comp (hZm k)) hstep (n - k₀) k₀ le_rfl (by omega) A hA
    have hstart : ∫⁻ ω in A, ENNReal.ofReal (Z k₀ ω) ∂gridMeasure P =
        ENNReal.ofReal (lam ^ 2 * H / 2 * ℓ) * gridMeasure P A := by
      have h1 : ∀ ω, Z k₀ ω = lam ^ 2 * H / 2 * ℓ := by
        intro ω
        have h2 : traceMax_cosh lam (0 : Matrix d d ℂ) = 0 := by simp [traceMax_cosh]
        simp only [Z, Y, W, hzero k₀ le_rfl ω, h2, Finset.Ico_self, Finset.sum_empty, mul_zero,
          sub_zero, zero_add]
      simp only [h1]
      rw [setLIntegral_const]
    rw [hstart] at hville
    refine le_trans (measure_mono ?_) ((traceMax_le_div hL hville).trans_eq ?_)
    · rintro ω ⟨hωA, k, hk, hcon⟩
      have hk₀ : k₀ ≤ k := by
        by_contra hlt
        refine hcon fun v => ?_
        exact hsmall k (by omega) ω v
      refine ⟨hωA, k, hk₀, hk, ENNReal.ofReal_le_ofReal ?_⟩
      have h1 := traceMax_cross (hYh k ω) hr hlam hcon
      have h2 : Real.exp (-(lam ^ 2 * b / 2 * ℓ)) ≤ Real.exp (-(lam ^ 2 * b / 2 * W k)) := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        exact mul_le_mul_of_nonneg_left (hWℓ k hk) (by positivity)
      have h3 : 0 ≤ lam ^ 2 * H / 2 * (ℓ - W k) :=
        mul_nonneg (by positivity) (sub_nonneg.2 (hWℓ k hk))
      calc L ≤ Real.exp (-(lam ^ 2 * b / 2 * W k)) * traceMax_cosh lam (Y k ω) :=
            mul_le_mul h2 h1 hcosh.le (Real.exp_pos _).le
        _ ≤ Z k ω := le_add_of_nonneg_right h3
    · have h1 : lam ^ 2 * H / 2 * ℓ / L = lam ^ 2 / 2 * H * ℓ * Real.exp (lam ^ 2 * b * ℓ / 2) /
          (Real.cosh (lam * r) - 1) := by
        simp only [L]
        rw [Real.exp_neg, show lam ^ 2 * b / 2 * ℓ = lam ^ 2 * b * ℓ / 2 by ring]
        have := (Real.exp_pos (lam ^ 2 * b * ℓ / 2)).ne'
        have := hcosh.ne'
        field_simp
      rw [h1]

/-! ### The self-adjoint dilation -/

section Dilation

variable {d : Type}

/-- The dilation of a measurable matrix-valued map is measurable. -/
private theorem traceMax_dil_measurable {Ω : Type*} {m : MeasurableSpace Ω}
    {f : Ω → Matrix d d ℂ} (hf : Measurable f) :
    Measurable fun ω => (fromBlocks 0 (f ω) (f ω)ᴴ 0 : Matrix (d ⊕ d) (d ⊕ d) ℂ) := by
  refine Matrix.measurable_iff.2 ?_
  rintro (i | i) (j | j)
  · exact measurable_const
  · exact hf.eval_matrix
  · exact Complex.continuous_conj.measurable.comp hf.eval_matrix
  · exact measurable_const

/-- The squared norm of the dilation of `A` applied to `(a, b)` is `‖Ab‖² + ‖A*a‖²`. -/
private theorem traceMax_dil_normSq [Fintype d] (A : Matrix d d ℂ) (u : d ⊕ d → ℂ) :
    ∑ p, ‖((fromBlocks 0 A Aᴴ 0 : Matrix (d ⊕ d) (d ⊕ d) ℂ) *ᵥ u) p‖ ^ 2 =
      (∑ p, ‖(A *ᵥ (u ∘ Sum.inr)) p‖ ^ 2) + ∑ p, ‖(Aᴴ *ᵥ (u ∘ Sum.inl)) p‖ ^ 2 := by
  rw [fromBlocks_mulVec, Fintype.sum_sum_type]
  simp

/-- The sum of the squared entries of the dilation of `A` is twice that of `A`. -/
private theorem traceMax_dil_entries [Fintype d] (A : Matrix d d ℂ) :
    ∑ p, ∑ q, ‖(fromBlocks 0 A Aᴴ 0 : Matrix (d ⊕ d) (d ⊕ d) ℂ) p q‖ ^ 2 =
      2 * ∑ p, ∑ q, ‖A p q‖ ^ 2 := by
  have h : ∑ p, ∑ q, ‖Aᴴ p q‖ ^ 2 = ∑ p, ∑ q, ‖A p q‖ ^ 2 := by
    rw [Finset.sum_comm]
    simp only [conjTranspose_apply, norm_star]
  simp only [Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, zero_add, add_zero, h]
  ring

/-- A sum with real coefficients of dilations is the dilation of the sum. -/
private theorem traceMax_dil_sum {κ : Type*} (s : Finset κ) (a : κ → ℝ) (A : κ → Matrix d d ℂ) :
    ∑ i ∈ s, ((a i : ℝ) : ℂ) • (fromBlocks 0 (A i) (A i)ᴴ 0 : Matrix (d ⊕ d) (d ⊕ d) ℂ) =
      fromBlocks 0 (∑ i ∈ s, ((a i : ℝ) : ℂ) • A i) (∑ i ∈ s, ((a i : ℝ) : ℂ) • A i)ᴴ 0 := by
  ext (i | i) (j | j) <;> simp [Matrix.sum_apply, Complex.conj_ofReal]

end Dilation

/-- §15.4 [sub:continuation-4]: the exponential inequality with the trace of the bracket for the
primitives of a sum of arbitrary matrices on `I` consecutive windows, through the self-adjoint
dilation. The caps are asked of `B` and of `B*`. -/
theorem trace_maximal_windows (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ x : ℝ} (hγ : 0 < γ) {d : Type} [Fintype d] [DecidableEq d]
    (B : ℕ → ι → GridSpace ι n Ωs → Matrix d d ℂ) (hBm : ∀ j y, Measurable[gridPast j] (B j y))
    (I : ℕ) (u : ℕ → ℕ) (hu : Monotone u) (hun : u I ≤ n) {A : Set (GridSpace ι n Ωs)}
    (hA : MeasurableSet[gridPast (u 0)] A) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) {b H ℓ r lam : ℝ}
    (hb0 : 0 ≤ b) (hH0 : 0 ≤ H) (hr : 0 < r) (hlam : 0 < lam)
    (hb : ∀ j ω (v : d → ℂ), u 0 ≤ j → g.stepVarN γ j * ∑ y, ∑ p, ‖(B j y ω *ᵥ v) p‖ ^ 2 ≤
      b * w j * ∑ p, ‖v p‖ ^ 2)
    (hb' : ∀ j ω (v : d → ℂ), u 0 ≤ j →
      g.stepVarN γ j * ∑ y, ∑ p, ‖((B j y ω)ᴴ *ᵥ v) p‖ ^ 2 ≤ b * w j * ∑ p, ‖v p‖ ^ 2)
    (hH : ∀ j ω, u 0 ≤ j → g.stepVarN γ j * ∑ y, ∑ p, ∑ q, ‖B j y ω p q‖ ^ 2 ≤ H * w j)
    (hℓ : ∀ i < I, ∑ j ∈ Finset.Ico (u i) (u (i + 1)), w j ≤ ℓ) :
    gridMeasure P (A ∩ {ω | ∃ i < I, ∃ k, u i ≤ k ∧ k ≤ u (i + 1) ∧ ¬ ∀ v : d → ℂ,
        ∑ p, ‖(gaussSum g γ x B (u i) k ω *ᵥ v) p‖ ^ 2 ≤ r ^ 2 * ∑ p, ‖v p‖ ^ 2}) ≤
      ENNReal.ofReal (I * (lam ^ 2 * H * ℓ * Real.exp (lam ^ 2 * b * ℓ / 2) /
        (Real.cosh (lam * r) - 1))) * gridMeasure P A := by
  classical
  -- in the window `i` the matrices and the weights are cut off after its end
  let C : ℕ → ℕ → ι → GridSpace ι n Ωs → Matrix d d ℂ := fun i j y ω =>
    if j < u (i + 1) then B j y ω else 0
  let D : ℕ → ℕ → ι → GridSpace ι n Ωs → Matrix (d ⊕ d) (d ⊕ d) ℂ := fun i j y ω =>
    fromBlocks 0 (C i j y ω) (C i j y ω)ᴴ 0
  let w' : ℕ → ℕ → ℝ := fun i j => if j < u (i + 1) then w j else 0
  have hwin : ∀ i < I, gridMeasure P (A ∩ {ω | ∃ k ≤ n, ¬ ∀ v : d ⊕ d → ℂ,
        ∑ p, ‖(gaussSum g γ x (D i) (u i) k ω *ᵥ v) p‖ ^ 2 ≤ r ^ 2 * ∑ p, ‖v p‖ ^ 2}) ≤
      ENNReal.ofReal (lam ^ 2 / 2 * (2 * H) * ℓ * Real.exp (lam ^ 2 * b * ℓ / 2) /
        (Real.cosh (lam * r) - 1)) * gridMeasure P A := by
    intro i hi
    have hui : u i ≤ u (i + 1) := hu (Nat.le_succ i)
    have huin : u (i + 1) ≤ n := (hu (Nat.succ_le_of_lt hi)).trans hun
    refine trace_maximal P g hγ (D i) (fun j y => ?_) (fun j y ω => ?_)
      (gridPast_mono (hu (Nat.zero_le i)) _ hA) (w' i) (fun j => ?_) hb0
      (mul_nonneg zero_le_two hH0) hr hlam (fun j ω v hj => ?_) (fun j ω hj => ?_) ?_
    · refine @traceMax_dil_measurable _ _ (gridPast j) _ ?_
      by_cases hju : j < u (i + 1)
      · simp only [C, hju, ite_true]
        exact hBm j y
      · simp only [C, hju, ite_false]
        exact measurable_const
    · exact IsHermitian.fromBlocks isHermitian_zero rfl isHermitian_zero
    · simp only [w']
      split_ifs
      exacts [hw j, le_rfl]
    · have h0j : u 0 ≤ j := (hu (Nat.zero_le i)).trans hj
      have h1 := hb j ω (v ∘ Sum.inr) h0j
      have h2 := hb' j ω (v ∘ Sum.inl) h0j
      simp only [D, traceMax_dil_normSq, Finset.sum_add_distrib, mul_add]
      rw [Fintype.sum_sum_type]
      simp only [Function.comp_apply] at h1 h2
      by_cases hju : j < u (i + 1)
      · simp only [C, w', hju, ite_true]
        linarith
      · simp [C, w', hju]
    · have h1 := hH j ω ((hu (Nat.zero_le i)).trans hj)
      simp only [D, traceMax_dil_entries]
      rw [← Finset.mul_sum]
      by_cases hju : j < u (i + 1)
      · simp only [C, w', hju, ite_true]
        linarith
      · simp [C, w', hju]
    · refine le_of_eq_of_le ?_ (hℓ i hi)
      rw [← Finset.sum_Ico_consecutive (w' i) hui huin]
      have h1 : ∑ j ∈ Finset.Ico (u (i + 1)) n, w' i j = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have : ¬ j < u (i + 1) := not_lt.2 (Finset.mem_Ico.1 hj).1
          simp only [w', this, ite_false]
      rw [h1, add_zero]
      exact Finset.sum_congr rfl fun j hj => by
        have : j < u (i + 1) := (Finset.mem_Ico.1 hj).2
        simp only [w', this, ite_true]
  -- the sum of the dilations is the dilation of the sum
  have hsum : ∀ i k, k ≤ u (i + 1) → ∀ ω, gaussSum g γ x (D i) (u i) k ω =
      fromBlocks 0 (gaussSum g γ x B (u i) k ω) (gaussSum g γ x B (u i) k ω)ᴴ 0 := by
    intro i k hk ω
    unfold gaussSum
    simp only [D, traceMax_dil_sum]
    have h1 : ∑ j ∈ Finset.Ico (u i) k,
        ((boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω j y : ℝ) : ℂ) • C i j y ω = ∑ j ∈ Finset.Ico (u i) k,
        ((boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω j y : ℝ) : ℂ) • B j y ω := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hju : j < u (i + 1) := lt_of_lt_of_le (Finset.mem_Ico.1 hj).2 hk
      simp only [C, hju, ite_true]
    rw [h1]
  have hsub : A ∩ {ω | ∃ i < I, ∃ k, u i ≤ k ∧ k ≤ u (i + 1) ∧ ¬ ∀ v : d → ℂ,
        ∑ p, ‖(gaussSum g γ x B (u i) k ω *ᵥ v) p‖ ^ 2 ≤ r ^ 2 * ∑ p, ‖v p‖ ^ 2} ⊆
      ⋃ i ∈ Finset.range I, A ∩ {ω | ∃ k ≤ n, ¬ ∀ v : d ⊕ d → ℂ,
        ∑ p, ‖(gaussSum g γ x (D i) (u i) k ω *ᵥ v) p‖ ^ 2 ≤ r ^ 2 * ∑ p, ‖v p‖ ^ 2} := by
    rintro ω ⟨hωA, i, hi, k, -, hk, hcon⟩
    refine Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hi)) ⟨hωA, k,
      hk.trans ((hu (Nat.succ_le_of_lt hi)).trans hun), fun hall => hcon fun v => ?_⟩
    have h1 := hall (Sum.elim 0 v)
    rw [hsum i k hk ω, traceMax_dil_normSq, Fintype.sum_sum_type] at h1
    simpa using h1
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun i hi => hwin i (Finset.mem_range.1 hi)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    ENNReal.ofReal_mul (Nat.cast_nonneg I), ENNReal.ofReal_natCast]
  refine congrArg (fun t => (I : ENNReal) * ENNReal.ofReal t * gridMeasure P A) ?_
  ring

end Grid

/-- §15.4 [sub:continuation-4], the choice of `λ` and `K`: with `b = C/u`, `r = K√(p/u)`,
`λ = r/(2b)`, windows of length at most `2`, at most `p + 2` windows and a trace rate at most
`Ce^{C_tr p}`, the exponential inequality is at most `e^{−Dp}` for `K` large and then `p/u` and
`log u/p` small. -/
theorem trace_exponent {C Ctr D : ℝ} (hC : 0 < C) (hCtr : 0 ≤ Ctr) (hD : 0 < D) :
    ∃ K ε : ℝ, 0 < K ∧ 0 < ε ∧ ∀ u p : ℝ, 1 ≤ p → p ≤ ε * u → Real.log u ≤ ε * p →
      let r := K * Real.sqrt (p / u)
      let lam := r / (2 * (C / u))
      (p + 2) * (lam ^ 2 * (C * Real.exp (Ctr * p)) * 2 * Real.exp (lam ^ 2 * (C / u) * 2 / 2) /
        (Real.cosh (lam * r) - 1)) ≤ Real.exp (-(D * p)) := by
  set κ : ℝ := 2 * (D + Ctr + 8) with hκ
  have hκ16 : 16 ≤ κ := by rw [hκ]; linarith
  have hκ0 : 0 < κ := by linarith
  refine ⟨Real.sqrt (4 * C * κ), 1, Real.sqrt_pos.2 (by positivity), one_pos, ?_⟩
  intro u p hp hpu hlog
  rw [one_mul] at hpu hlog
  have hp0 : 0 < p := by linarith
  have hu0 : 0 < u := by linarith
  -- the exact values
  have hr2 : (Real.sqrt (4 * C * κ) * Real.sqrt (p / u)) ^ 2 = 4 * C * κ * (p / u) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  intro r lam
  have hr2' : r ^ 2 = 4 * C * κ * (p / u) := hr2
  have hlr : lam * r = 2 * κ * p := by
    have h1 : lam * r = r ^ 2 / (2 * (C / u)) := by simp only [lam]; ring
    rw [h1, hr2']
    field_simp
    ring
  have hl2 : lam ^ 2 = κ * p * u / C := by
    have h1 : lam ^ 2 = r ^ 2 / (2 * (C / u)) ^ 2 := by simp only [lam]; rw [div_pow]
    rw [h1, hr2']
    field_simp
    ring
  have he : lam ^ 2 * (C / u) * 2 / 2 = κ * p := by
    rw [hl2]
    field_simp
  rw [he, hlr, hl2]
  -- the denominator
  have hden : Real.exp (2 * κ * p) / 4 ≤ Real.cosh (2 * κ * p) - 1 := by
    have h1 : 4 ≤ Real.exp (2 * κ * p) := by
      have h2 := Real.add_one_le_exp (2 * κ * p)
      nlinarith
    have h3 := Real.exp_pos (-(2 * κ * p))
    rw [Real.cosh_eq]
    linarith
  -- the prefactor
  have hu1 : u ≤ Real.exp p := (Real.log_le_iff_le_exp hu0).1 hlog
  have hp2 : (p + 2) * p ≤ 6 * Real.exp p := by
    have h1 := Real.quadratic_le_exp_of_nonneg hp0.le
    nlinarith
  have hpre : (p + 2) * p * u ≤ 6 * Real.exp (2 * p) := by
    calc (p + 2) * p * u ≤ 6 * Real.exp p * Real.exp p :=
          mul_le_mul hp2 hu1 hu0.le (by positivity)
      _ = 6 * Real.exp (2 * p) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  have hκe : 48 * κ ≤ Real.exp ((κ / 2 + 6) * p) := by
    have h1 : (2 : ℝ) ^ 14 ≤ Real.exp 14 := by
      have h2 : Real.exp 14 = Real.exp 1 ^ 14 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h2]
      exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) 14
    have h3 : Real.exp (κ / 2 + 6) = Real.exp 14 * Real.exp (κ / 2 - 8) := by
      rw [← Real.exp_add]; ring_nf
    have h4 : κ / 2 - 7 ≤ Real.exp (κ / 2 - 8) := by
      linarith [Real.add_one_le_exp (κ / 2 - 8)]
    have h5 : (2 : ℝ) ^ 14 * (κ / 2 - 7) ≤ Real.exp 14 * Real.exp (κ / 2 - 8) :=
      mul_le_mul h1 h4 (by linarith) (Real.exp_pos _).le
    have h6 : Real.exp (κ / 2 + 6) ≤ Real.exp ((κ / 2 + 6) * p) :=
      Real.exp_le_exp.2 (le_mul_of_one_le_right (by linarith) hp)
    refine le_trans ?_ h6
    rw [h3]
    linarith
  have hnum : (p + 2) * (κ * p * u / C * (C * Real.exp (Ctr * p)) * 2 * Real.exp (κ * p)) ≤
      Real.exp (-(D * p)) * (Real.exp (2 * κ * p) / 4) := by
    have hE : 0 < Real.exp ((Ctr + κ) * p) := Real.exp_pos _
    calc (p + 2) * (κ * p * u / C * (C * Real.exp (Ctr * p)) * 2 * Real.exp (κ * p))
        = 2 * κ * ((p + 2) * p * u) * Real.exp ((Ctr + κ) * p) := by
          rw [add_mul Ctr κ p, Real.exp_add]
          field_simp
      _ ≤ 2 * κ * (6 * Real.exp (2 * p)) * Real.exp ((Ctr + κ) * p) := by gcongr
      _ = 48 * κ * Real.exp ((2 + Ctr + κ) * p) / 4 := by
          rw [show (2 + Ctr + κ) * p = 2 * p + (Ctr + κ) * p by ring, Real.exp_add]
          ring
      _ ≤ Real.exp ((κ / 2 + 6) * p) * Real.exp ((2 + Ctr + κ) * p) / 4 := by gcongr
      _ = Real.exp (-(D * p)) * (Real.exp (2 * κ * p) / 4) := by
          rw [← Real.exp_add, ← mul_div_assoc, ← Real.exp_add]
          have h1 : (κ / 2 + 6) * p + (2 + Ctr + κ) * p = -(D * p) + 2 * κ * p := by
            rw [hκ]; ring
          rw [h1]
  have hden0 : 0 < Real.exp (2 * κ * p) / 4 := by positivity
  rw [mul_div_assoc', div_le_iff₀ (hden0.trans_le hden)]
  exact hnum.trans (mul_le_mul_of_nonneg_left hden (Real.exp_pos _).le)

end AndersonEdge
