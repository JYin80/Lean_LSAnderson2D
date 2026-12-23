module

public import Anderson2D.Growth.Schedule
public import Anderson2D.Growth.Noise
public import Anderson2D.Growth.TraceCalc
public import Anderson2D.Growth.SmoothTraceLeg

/-!
# The trace at the second return

(32.7) [growth:trace].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Probe Anderson2D.TwoGauss
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace Anderson2D.Growth

/-! ### The value at the warm start -/

section Start

variable {l : ℕ} [NeZero l]

open scoped MatrixOrder in
/-- A positive semidefinite square root is unique. -/
private theorem trace_root_unique {P Q : Matrix (Site l) (Site l) ℂ} (hP : P.PosSemidef)
    (hQ : Q.PosSemidef) (h : P * P = Q * Q) : P = Q := by
  rw [← CFC.sqrt_mul_self P hP.nonneg, h, CFC.sqrt_mul_self Q hQ.nonneg]

/-- The start bound from (27.11) [low:C:11]: with `C = RGR` and the modulus `P = |C|`,
`|∑B_xzσ_xG_xzσ_z| ≤ ∑σ_x²P_xx/(βy_x)` for a contraction `B`. -/
private theorem trace_start {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) {E : ℝ}
    (d : RespData l) (hβ : 0 < d.β) (hν : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) {P : Matrix (Site l) (Site l) ℂ}
    (hP : P.PosSemidef) (hPP : P * P = (Rmat d * d.G * Rmat d)ᴴ * (Rmat d * d.G * Rmat d))
    {B : Matrix (Site l) (Site l) ℂ} (hB : smoothTraceLeg_contr B) (σ : Site l → ℝ) :
    ‖∑ x, ∑ z, B x z * (σ x : ℂ) * (σ z : ℂ) * d.G x z‖ ≤
      ∑ x, σ x ^ 2 / (d.β * d.y x) * (P x x).re := by
  have hy : ∀ a, 0 < d.y a := hν.2.2
  have hβy : ∀ a, 0 < d.β * d.y a := fun a => mul_pos hβ (hy a)
  set r : Site l → ℝ := fun a => √(d.β * d.y a) with hr
  have hr0 : ∀ a, 0 < r a := fun a => Real.sqrt_pos.2 (hβy a)
  have hrC : ∀ a, (r a : ℂ) ≠ 0 := fun a => by exact_mod_cast (hr0 a).ne'
  have hr2 : ∀ a, (r a : ℂ) * r a = (d.β : ℂ) * d.y a := fun a => by
    exact_mod_cast Real.mul_self_sqrt (hβy a).le
  set C := Rmat d * d.G * Rmat d with hC
  have hCe : ∀ x z, C x z = r x * d.G x z * r z := fun x z => by
    rw [hC, Rmat, mul_diagonal, diagonal_mul]
  -- the Hermitian matrix `A` with `C⁻¹ = A - i`
  set Pc := fieldPencil H E d.β d.ν with hPc
  have hPG : Pc * d.G = 1 := by rw [hG]; exact Matrix.mul_nonsing_inv _ hν.1
  set A : Matrix (Site l) (Site l) ℂ :=
    of fun x z => (r x : ℂ)⁻¹ * Pc x z * (r z : ℂ)⁻¹ + if x = z then Complex.I else 0 with hA
  have hAC : (A - Complex.I • (1 : Matrix (Site l) (Site l) ℂ)) * C = 1 := by
    ext x z
    have h1 := congrFun (congrFun hPG x) z
    rw [Matrix.mul_apply] at h1 ⊢
    have e : ∀ a, (A - Complex.I • (1 : Matrix (Site l) (Site l) ℂ)) x a * C a z =
        (r x : ℂ)⁻¹ * (Pc x a * d.G a z) * r z := fun a => by
      have := hrC a
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hA, of_apply, hCe]
      by_cases h : x = a
      · subst h
        simp only [↓reduceIte, smul_eq_mul, mul_one, add_sub_cancel_right]
        field_simp
      · simp only [h, ↓reduceIte, smul_eq_mul, mul_zero, add_zero, sub_zero]
        field_simp
    rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.sum_mul, ← Finset.mul_sum, h1,
      Matrix.one_apply]
    by_cases h : x = z
    · subst h
      simp [hrC x]
    · simp [h]
  have hAh : A.IsHermitian := by
    ext x z
    have hHx : star (H z x) = H x z := by
      have := congrFun (congrFun hH x) z
      rwa [conjTranspose_apply] at this
    rw [conjTranspose_apply, hA, of_apply, of_apply]
    by_cases h : x = z
    · subst h
      have hν' : d.ν x = (d.ν x).re + (d.y x : ℂ) * Complex.I := (Complex.re_add_im _).symm
      have h2 : (r x : ℂ)⁻¹ * ((d.β : ℂ) * d.y x) * (r x : ℂ)⁻¹ = 1 := by
        rw [← hr2]
        have := hrC x
        field_simp
      have h3 : (r x : ℂ)⁻¹ * Pc x x * (r x : ℂ)⁻¹ + Complex.I =
          (r x : ℂ)⁻¹ * (H x x - E - d.β * ((d.ν x).re : ℂ)) * (r x : ℂ)⁻¹ := by
        have h4 : Pc x x = H x x - E - d.β * ((d.ν x).re : ℂ) -
            ((d.β : ℂ) * d.y x) * Complex.I := by
          rw [hPc, fieldPencil, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.smul_apply, Matrix.one_apply_eq, diagonal_apply_eq, smul_eq_mul, smul_eq_mul]
          nth_rewrite 1 [hν']
          ring
        rw [h4, mul_sub, sub_mul]
        have h5 : (r x : ℂ)⁻¹ * ((d.β : ℂ) * d.y x * Complex.I) * (r x : ℂ)⁻¹ = Complex.I := by
          calc _ = (r x : ℂ)⁻¹ * ((d.β : ℂ) * d.y x) * (r x : ℂ)⁻¹ * Complex.I := by ring
            _ = Complex.I := by rw [h2, one_mul]
        rw [h5]
        ring
      simp only [↓reduceIte]
      rw [h3]
      simp only [star_mul', star_sub, star_inv₀, hHx, Complex.star_def, Complex.conj_ofReal]
    · have h1 : Pc x z = H x z := by simp [hPc, fieldPencil, h]
      have h2 : Pc z x = H z x := by simp [hPc, fieldPencil, Ne.symm h]
      simp only [h, Ne.symm h, ↓reduceIte, add_zero, h1, h2]
      simp only [star_mul', star_inv₀, hHx, Complex.star_def, Complex.conj_ofReal]
      ring
  -- the spectral form of `C` and of `P`
  set U : Matrix (Site l) (Site l) ℂ := (hAh.eigenvectorUnitary : Matrix (Site l) (Site l) ℂ)
    with hU
  have hUU : Uᴴ * U = 1 := by
    have := Unitary.star_mul_self_of_mem hAh.eigenvectorUnitary.property
    exact this
  have hUU' : U * Uᴴ = 1 := by
    have := Unitary.mul_star_self_of_mem hAh.eigenvectorUnitary.property
    exact this
  set lam := hAh.eigenvalues with hlam
  have hAs : A = U * diagonal (fun k => (lam k : ℂ)) * Uᴴ := by
    have := hAh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  set g : Site l → ℂ := fun k => ((lam k : ℂ) - Complex.I)⁻¹ with hg
  have hne : ∀ k, (lam k : ℂ) - Complex.I ≠ 0 := fun k h => by
    have := congrArg Complex.im h
    simp at this
  have hCs : C = U * diagonal g * Uᴴ := by
    have h1 : (A - Complex.I • (1 : Matrix (Site l) (Site l) ℂ)) * (U * diagonal g * Uᴴ) = 1 := by
      have e : A - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) =
          U * diagonal (fun k => (lam k : ℂ) - Complex.I) * Uᴴ := by
        have : diagonal (fun k => (lam k : ℂ) - Complex.I) =
            diagonal (fun k => (lam k : ℂ)) - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) := by
          rw [← diagonal_one, ← diagonal_smul, diagonal_sub]
          congr 1
          funext k
          simp
        rw [this, mul_sub, sub_mul, ← hAs, mul_smul_comm, mul_one, smul_mul_assoc, hUU']
      calc _ = U * diagonal (fun k => (lam k : ℂ) - Complex.I) * (Uᴴ * U) * diagonal g * Uᴴ := by
            rw [e]; simp only [mul_assoc]
        _ = U * (diagonal (fun k => (lam k : ℂ) - Complex.I) * diagonal g) * Uᴴ := by
            rw [hUU, mul_one]; simp only [mul_assoc]
        _ = 1 := by
            rw [diagonal_mul_diagonal]
            have : (fun k => ((lam k : ℂ) - Complex.I) * g k) = fun _ => 1 := funext fun k =>
              mul_inv_cancel₀ (hne k)
            rw [this, diagonal_one, mul_one, hUU']
    have h2 := mul_eq_one_comm.1 hAC
    calc C = C * ((A - Complex.I • (1 : Matrix (Site l) (Site l) ℂ)) * (U * diagonal g * Uᴴ)) := by
          rw [h1, mul_one]
      _ = _ := by rw [← mul_assoc, h2, one_mul]
  have hPs : P = U * diagonal (fun k => ((‖g k‖ : ℝ) : ℂ)) * Uᴴ := by
    refine trace_root_unique hP ?_ ?_
    · exact (Matrix.PosSemidef.diagonal fun k =>
        Complex.zero_le_real.2 (norm_nonneg _)).mul_mul_conjTranspose_same U
    · rw [hPP, hCs]
      calc (U * diagonal g * Uᴴ)ᴴ * (U * diagonal g * Uᴴ)
          = U * (diagonal (star g) * (Uᴴ * U) * diagonal g) * Uᴴ := by
            simp only [conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
              mul_assoc]
        _ = U * (diagonal (fun k => ((‖g k‖ : ℝ) : ℂ)) * (Uᴴ * U) *
              diagonal (fun k => ((‖g k‖ : ℝ) : ℂ))) * Uᴴ := by
            rw [hUU, mul_one, mul_one, diagonal_mul_diagonal, diagonal_mul_diagonal]
            congr 3
            funext k
            rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
            ring
        _ = _ := by simp only [mul_assoc]
  have hent : ∀ (f : Site l → ℂ) x z, (U * diagonal f * Uᴴ) x z =
      ∑ k, U x k * f k * star (U z k) := fun f x z => by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_diagonal, conjTranspose_apply]
  have hgp : ∀ k, 0 < ‖g k‖ := fun k => norm_pos_iff.2 (inv_ne_zero (hne k))
  -- the bilinear form as a sum over the eigenvectors
  set p : Site l → Site l → ℂ := fun k x =>
    ((σ x / r x : ℝ) : ℂ) * U x k * (g k / (√‖g k‖ : ℝ)) with hp
  set q : Site l → Site l → ℂ := fun k z =>
    ((σ z / r z : ℝ) : ℂ) * star (U z k) * (√‖g k‖ : ℝ) with hq
  have e1 : ∑ x, ∑ z, B x z * (σ x : ℂ) * (σ z : ℂ) * d.G x z =
      ∑ k, ∑ x, ∑ z, B x z * p k x * q k z := by
    have h1 : ∀ x z, (σ x : ℂ) * (σ z : ℂ) * d.G x z = ∑ k, p k x * q k z := fun x z => by
      have h2 : d.G x z = (r x : ℂ)⁻¹ * C x z * (r z : ℂ)⁻¹ := by
        rw [hCe]
        have := hrC x
        have := hrC z
        field_simp
      rw [h2, hCs, hent, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h3 : ((√‖g k‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (hgp k)).ne'
      rw [hp, hq]
      push_cast
      field_simp
    have h2 : ∀ x z, B x z * (σ x : ℂ) * (σ z : ℂ) * d.G x z =
        ∑ k, B x z * p k x * q k z := fun x z => by
      rw [mul_assoc, mul_assoc, ← mul_assoc (σ x : ℂ), h1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [h2]
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
  have hPre : ∀ x, (P x x).re = ∑ k, ‖U x k‖ ^ 2 * ‖g k‖ := fun x => by
    rw [hPs, hent, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : U x k * ((‖g k‖ : ℝ) : ℂ) * star (U x k) = ((‖U x k‖ ^ 2 * ‖g k‖ : ℝ) : ℂ) := by
      rw [mul_right_comm, Complex.star_def, Complex.mul_conj']
      push_cast
      ring
    rw [this, Complex.ofReal_re]
  have hσ : ∀ x, (σ x / r x) ^ 2 = σ x ^ 2 / (d.β * d.y x) := fun x => by
    rw [div_pow, hr, Real.sq_sqrt (hβy x).le]
  have hs : ∀ k, √‖g k‖ ^ 2 = ‖g k‖ := fun k => Real.sq_sqrt (norm_nonneg _)
  have hSS : ∀ f : Site l → Site l → ℝ,
      (∀ k x, f k x = (σ x / r x) ^ 2 * (‖U x k‖ ^ 2 * ‖g k‖)) →
      ∑ k, ∑ x, f k x = ∑ x, σ x ^ 2 / (d.β * d.y x) * (P x x).re := fun f hf => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hPre, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hf, hσ]
  rw [e1]
  refine (smoothTraceLeg_contr_sum hB p q).trans (le_of_eq ?_)
  rw [hSS _ fun k x => ?_, hSS _ fun k x => ?_]
  · refine Real.mul_self_sqrt (Finset.sum_nonneg fun x _ => mul_nonneg
      (div_nonneg (sq_nonneg _) (hβy x).le) ?_)
    rw [hPre]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)
  · have := (hgp k).ne'
    simp only [hq, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hs]
    ring
  · have := (hgp k).ne'
    simp only [hp, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, mul_pow, div_pow,
      sq_abs, hs]
    field_simp

end Start

/-! ### The smooth trace and the rotated trace -/

section Functionals

variable {l : ℕ} [NeZero l]

/-- The functionals of the weighted resolvent followed along the legs: the one-step class,
measurability, and domination by a contraction pairing. -/
def smoothTrace_Fn (f : Matrix (Site l) (Site l) ℂ → ℝ) : Prop :=
  smoothTraceLeg_StepF f ∧ Measurable f ∧
    ∀ Z, ∃ B : Matrix (Site l) (Site l) ℂ, smoothTraceLeg_contr B ∧
      f Z ≤ (∑ x, ∑ z, B x z * Z x z).re

/-- The rotated trace `Re(ζ tr Z)`. -/
def smoothTrace_diag (ζ : ℂ) (Z : Matrix (Site l) (Site l) ℂ) : ℝ := (ζ * ∑ x, Z x x).re

/-- The rotated trace belongs to the class. -/
private theorem trace_diag_fn {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) : smoothTrace_Fn (l := l)
    (smoothTrace_diag ζ) := by
  have e : ∀ g : Site l → Site l → ℂ,
      ∑ x, ∑ z, (ζ • (1 : Matrix (Site l) (Site l) ℂ)) x z * g x z = ζ * ∑ x, g x x := fun g => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb
      simp [Matrix.one_apply_ne hb.symm]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  refine ⟨fun Z => ⟨_, smoothTraceLeg_contr_scalar hζ, fun Z' => ?_⟩, ?_, fun Z =>
    ⟨_, smoothTraceLeg_contr_scalar hζ, le_of_eq ?_⟩⟩
  · rw [e fun x z => Z' x z - Z x z, smoothTrace_diag, smoothTrace_diag, ← Complex.sub_re,
      ← mul_sub, ← Finset.sum_sub_distrib]
    have : 0 ≤ 1 / 2 * ∑ x, ∑ z, ‖Z' x z - Z x z‖ ^ 2 := by positivity
    linarith
  · unfold smoothTrace_diag
    refine Complex.measurable_re.comp (measurable_const.mul
      (Finset.measurable_sum _ fun x _ => ?_))
    exact measurable_id.eval_matrix
  · rw [e Z]
    rfl

/-- The smooth trace is continuous. -/
private theorem trace_phi_continuous (N : ℕ) : Continuous (smoothTrace (N := N)) := by
  obtain ⟨B, -, -, hstep⟩ := smoothTrace_step N
  refine continuous_iff_continuousAt.2 fun Z => ?_
  have h1 : Filter.Tendsto (fun Z' : Matrix (Fin N) (Fin N) ℂ =>
      smoothTrace Z + ((B Z)ᴴ * (Z' - Z)).trace.re) (nhds Z) (nhds (smoothTrace Z)) := by
    have hc : Continuous fun Z' : Matrix (Fin N) (Fin N) ℂ =>
        smoothTrace Z + ((B Z)ᴴ * (Z' - Z)).trace.re :=
      continuous_const.add (Complex.continuous_re.comp
        ((continuous_const.matrix_mul (continuous_id.sub continuous_const)).matrix_trace))
    have h := hc.tendsto Z
    simpa using h
  have h2 : Filter.Tendsto (fun Z' : Matrix (Fin N) (Fin N) ℂ =>
      smoothTrace Z + ((B Z)ᴴ * (Z' - Z)).trace.re + 1 / 2 * ∑ i, ∑ j, ‖(Z' - Z) i j‖ ^ 2)
      (nhds Z) (nhds (smoothTrace Z)) := by
    have hc : Continuous fun Z' : Matrix (Fin N) (Fin N) ℂ =>
        1 / 2 * ∑ i, ∑ j, ‖(Z' - Z) i j‖ ^ 2 := by
      refine continuous_const.mul (continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j _ => ?_)
      exact (((continuous_id.sub continuous_const).matrix_elem i j).norm).pow 2
    have h := h1.add (hc.tendsto Z)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun Z' => ?_) fun Z' => ?_
  · have := (hstep Z Z').1
    simp only
    linarith
  · have := (hstep Z Z').2
    simp only
    linarith

/-- The smooth trace of a matrix indexed by the sites. -/
def smoothTrace_phi (Z : Matrix (Site l) (Site l) ℂ) : ℝ :=
  smoothTrace (Z.submatrix (Fintype.equivFin (Site l)).symm (Fintype.equivFin (Site l)).symm)

/-- The smooth trace of zero. -/
private theorem trace_phi_zero (N : ℕ) : smoothTrace (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  have h0 : ∀ i, sv (0 : Matrix (Fin N) (Fin N) ℂ) i = 0 := fun i => by
    simp [sv]
  simp [smoothTrace, h0]

/-- The smooth trace belongs to the class. -/
private theorem trace_phi_fn : smoothTrace_Fn (l := l) smoothTrace_phi := by
  set e := (Fintype.equivFin (Site l)).symm with he
  obtain ⟨B, -, hB, hstep⟩ := smoothTrace_step (Fintype.card (Site l))
  have hpair : ∀ (B : Matrix (Fin (Fintype.card (Site l))) (Fin (Fintype.card (Site l))) ℂ)
      (D : Matrix (Site l) (Site l) ℂ), (Bᴴ * D.submatrix e e).trace =
      ∑ x, ∑ z, (of fun x z : Site l => star (B (e.symm x) (e.symm z))) x z * D x z := by
    intro B D
    have h1 : (Bᴴ * D.submatrix e e).trace = ∑ i, ∑ k, star (B k i) * D (e k) (e i) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
        submatrix_apply]
    have h2 : ∑ x, ∑ z, (of fun x z : Site l => star (B (e.symm x) (e.symm z))) x z * D x z =
        ∑ k, ∑ i, star (B k i) * D (e k) (e i) := by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [of_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rw [h1, h2, Finset.sum_comm]
  refine ⟨fun Z => ⟨_, smoothTraceLeg_contr_of_norm e _ (hB (Z.submatrix e e)), fun Z' => ?_⟩, ?_,
    fun Z => ⟨_, smoothTraceLeg_contr_of_norm e _ (hB (Z.submatrix e e)), ?_⟩⟩
  · have h := (hstep (Z.submatrix e e) (Z'.submatrix e e)).2
    have e1 : Z'.submatrix e e - Z.submatrix e e = (Z' - Z).submatrix e e := rfl
    rw [e1, hpair] at h
    have e2 : ∑ i, ∑ j, ‖(Z' - Z).submatrix e e i j‖ ^ 2 = ∑ x, ∑ z, ‖Z' x z - Z x z‖ ^ 2 := by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Equiv.sum_comp e]
      rfl
    rw [e2] at h
    unfold smoothTrace_phi
    rw [← he]
    have e3 : ∀ x z, (Z' - Z) x z = Z' x z - Z x z := fun _ _ => rfl
    simp only [e3] at h
    linarith
  · refine (trace_phi_continuous _).measurable.comp ?_
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
    exact measurable_id.eval_matrix
  · have h := (hstep (Z.submatrix e e) 0).1
    rw [trace_phi_zero, zero_sub, zero_sub, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re,
      hpair] at h
    unfold smoothTrace_phi
    rw [← he]
    linarith

omit [NeZero l] in
/-- A selection of distinct columns with coefficients in `[0, 1]` is a contraction. -/
private theorem trace_select_norm {N V : ℕ} (k : Fin N → Fin V) (hk : Function.Injective k)
    (a : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    ‖(of fun i j => if k i = j then (a i : ℂ) else 0 : Matrix (Fin N) (Fin V) ℂ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have h1 : ∀ i, ((of fun i j => if k i = j then (a i : ℂ) else 0 :
      Matrix (Fin N) (Fin V) ℂ) *ᵥ v.ofLp) i = a i * v (k i) := fun i => by
    simp [mulVec, dotProduct]
  have h2 : ∑ i, ‖(a i : ℂ) * v (k i)‖ ^ 2 ≤ ∑ i, ‖v (k i)‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha i).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha i).2
  have h3 : ∑ i, ‖v (k i)‖ ^ 2 ≤ ∑ j, ‖v j‖ ^ 2 := by
    rw [← Finset.sum_image (s := Finset.univ) (g := k) (f := fun j => ‖v j‖ ^ 2)
      fun x _ y _ h => hk h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
  refine le_trans (le_of_eq ?_) (h2.trans h3)
  exact Finset.sum_congr rfl fun i _ => by rw [← h1]; rfl

/-- The restriction of the smooth trace to a sub-patch with smaller weights. -/
private theorem trace_restrict (d : RespData l) {F : Finset (Site l)} {w : Site l → ℝ} {N : ℕ}
    {e : Fin N → Site l} {w' : Fin N → ℝ} (h : SubPatch F w e w') {W : Site l → ℝ}
    (hW : ∀ x ∈ F, W x = w x) :
    smoothTrace (weightA w' (patchC d e)) ≤
      smoothTrace_phi (smoothTraceLeg_wt (fun x => √(W x)) d.G) := by
  classical
  set e₀ := Fintype.equivFin (Site l) with he₀
  set a : Fin N → ℝ := fun i => √(w' i / w (e i)) with ha
  have hw0 : ∀ i, 0 ≤ w (e i) := fun i => (h.2 i).2.1.trans (h.2 i).2.2
  have ha1 : ∀ i, 0 ≤ a i ∧ a i ≤ 1 := fun i => by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [ha, Real.sqrt_le_one]
    exact div_le_one_of_le₀ (h.2 i).2.2 (hw0 i)
  have haw : ∀ i, a i * √(W (e i)) = √(w' i) := fun i => by
    rw [hW _ (h.2 i).1, ha, ← Real.sqrt_mul (div_nonneg (h.2 i).2.1 (hw0 i))]
    congr 1
    rcases (hw0 i).eq_or_lt with h0 | h0
    · have : w' i = 0 := le_antisymm (h0 ▸ (h.2 i).2.2) (h.2 i).2.1
      rw [this, zero_div, zero_mul]
    · exact div_mul_cancel₀ _ h0.ne'
  set X : Matrix (Fin N) (Fin (Fintype.card (Site l))) ℂ :=
    of fun i j => if e₀ (e i) = j then (a i : ℂ) else 0 with hX
  have hX1 : ‖X‖ ≤ 1 := trace_select_norm (fun i => e₀ (e i)) (e₀.injective.comp h.1) a ha1
  set Z := (smoothTraceLeg_wt (fun x => √(W x)) d.G).submatrix e₀.symm e₀.symm with hZ
  have hfac : weightA w' (patchC d e) = X * Z * Xᴴ := by
    ext i j
    have h1 : ∀ m, (X * Z) i m = a i * Z (e₀ (e i)) m := fun m => by
      rw [Matrix.mul_apply, Finset.sum_eq_single (e₀ (e i))]
      · simp [hX]
      · intro b _ hb
        simp [hX, hb.symm]
      · intro hb
        exact absurd (Finset.mem_univ _) hb
    rw [Matrix.mul_apply, Finset.sum_eq_single (e₀ (e j))]
    · rw [h1, conjTranspose_apply]
      simp only [hX, of_apply, ↓reduceIte, hZ, submatrix_apply, Equiv.symm_apply_apply,
        smoothTraceLeg_wt, weightA, rdiag, mul_diagonal, diagonal_mul, patchC, Complex.star_def,
        Complex.conj_ofReal]
      rw [← haw i, ← haw j]
      push_cast
      ring
    · intro b _ hb
      simp [hX, hb.symm]
    · intro hb
      exact absurd (Finset.mem_univ _) hb
  rw [hfac]
  exact (smoothTrace_bounds Z Z X Xᴴ hX1 (by rw [Matrix.l2_opNorm_conjTranspose]; exact hX1)).2

/-- The diagonal of a sub-patch with smaller weights. -/
private theorem trace_restrict_diag (d : RespData l) {F : Finset (Site l)} {w : Site l → ℝ} {N : ℕ}
    {e : Fin N → Site l} {w' : Fin N → ℝ} (h : SubPatch F w e w') (hw : ∀ x, 0 ≤ w x) {b : ℝ}
    (hb0 : 0 ≤ b) (hb : ∀ x ∈ F, ‖d.G x x‖ ≤ b) :
    ∑ i, ‖weightA w' (patchC d e) i i‖ ≤ (∑ x ∈ F, w x) * b := by
  have h1 : ∀ i, ‖weightA w' (patchC d e) i i‖ ≤ w (e i) * b := fun i => by
    simp only [weightA, rdiag, mul_diagonal, diagonal_mul, patchC, of_apply, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc √(w' i) * ‖d.G (e i) (e i)‖ * √(w' i) = (√(w' i) * √(w' i)) * ‖d.G (e i) (e i)‖ := by ring
      _ = w' i * ‖d.G (e i) (e i)‖ := by rw [Real.mul_self_sqrt (h.2 i).2.1]
      _ ≤ w (e i) * b := mul_le_mul (h.2 i).2.2 (hb _ (h.2 i).1) (norm_nonneg _) (hw _)
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hb0
  classical
  rw [← Finset.sum_image (s := Finset.univ) (g := e) (f := w) fun x _ y _ hxy => h.1 hxy]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => hw x
  intro x hx
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  exact (h.2 i).1

end Functionals

/-! ### The first return, two legs, and the sizes -/

section Pieces

variable {l : ℕ} [NeZero l]

/-- The start value from (27.11) [low:C:11]: `f(√wG√w) ≤ C log 𝔪 ∑w_x`. -/
private theorem trace_start_value {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) {E C27 : ℝ}
    (d : RespData l) (hβ : 0 < d.β) (hν : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (hL : LowC11 C27 d)
    {f : Matrix (Site l) (Site l) ℂ → ℝ} (hf : smoothTrace_Fn f) {W : Site l → ℝ}
    (hW : ∀ x, 0 ≤ W x) :
    f (smoothTraceLeg_wt (fun x => √(W x)) d.G) ≤ C27 * Real.log d.m * ∑ x, W x := by
  obtain ⟨P, hP, hPP, hPx⟩ := hL
  obtain ⟨B, hB, hfB⟩ := hf.2.2 (smoothTraceLeg_wt (fun x => √(W x)) d.G)
  have h := trace_start hH d hβ hν hG hP hPP hB fun x => √(W x)
  refine hfB.trans ((Complex.re_le_norm _).trans (le_trans (le_of_eq ?_) (h.trans ?_)))
  · congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    rw [smoothTraceLeg_wt, of_apply]
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hby : 0 < d.β * d.y x := mul_pos hβ (hν.2.2 x)
    rw [Real.sq_sqrt (hW x), div_mul_eq_mul_div, div_le_iff₀ hby]
    calc W x * (P x x).re ≤ W x * (C27 * Real.log d.m * d.β * d.y x) :=
          mul_le_mul_of_nonneg_left (hPx x) (hW x)
      _ = _ := by ring

/-- The change of the functional at a return whose restoration is far from the patch. -/
private theorem trace_jump {f : Matrix (Site l) (Site l) ℂ → ℝ} (hf : smoothTraceLeg_StepF f)
    {G₀ G' : Matrix (Site l) (Site l) ℂ} {F : Finset (Site l)} {δ S : ℝ} (hδ : 0 ≤ δ)
    (hO : OpNormLe ((G' - G₀) * projOn F) δ) {W : Site l → ℝ} (hW : ∀ x, 0 ≤ W x)
    (hWF : ∀ x, x ∉ F → W x = 0) (hS : ∑ x, W x ≤ S) (hSδ : S * δ ≤ 1 / 2) :
    f (smoothTraceLeg_wt (fun x => √(W x)) G') - f (smoothTraceLeg_wt (fun x => √(W x)) G₀) ≤
      1 := by
  classical
  set σ : Site l → ℝ := fun x => √(W x) with hσ
  have hσ2 : ∀ x, σ x ^ 2 = W x := fun x => Real.sq_sqrt (hW x)
  have hS0 : 0 ≤ ∑ x, W x := Finset.sum_nonneg fun x _ => hW x
  set M := (G' - G₀) * projOn F with hM
  have hent : ∀ x z, (σ z : ℂ) * M x z = σ z * (G' x z - G₀ x z) := fun x z => by
    by_cases hz : z ∈ F
    · simp [hM, projOn, mul_diagonal, hz]
    · have : σ z = 0 := by rw [hσ]; simp [hWF z hz]
      rw [this]
      simp
  have hcol : ∑ a, ∑ z, ‖(σ z : ℂ) * M a z‖ ^ 2 ≤ δ ^ 2 * S := by
    have h := smoothTraceLeg_op_cols hO 1 σ
    rw [mul_one] at h
    refine h.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hS) (sq_nonneg _))
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [Matrix.one_apply_eq, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, hσ2]
    · intro z _ hz
      simp [Matrix.one_apply_ne hz.symm]
    · intro ha
      exact absurd (Finset.mem_univ _) ha
  have hS1 : 0 ≤ S := hS0.trans hS
  obtain ⟨B, hB, hfB⟩ := hf (smoothTraceLeg_wt σ G₀)
  refine (hfB _).trans ?_
  -- the pairing
  set p : Site l → Site l → ℂ := fun k x => if x = k then (σ x : ℂ) else 0 with hp
  have h1 := smoothTraceLeg_contr_sum hB p fun k z => (σ z : ℂ) * M k z
  have hpS : ∑ k, ∑ x, ‖p k x‖ ^ 2 ≤ S := by
    refine le_trans (le_of_eq ?_) hS
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp only [hp, ↓reduceIte]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hσ2]
    · intro x _ hx
      simp [hp, hx]
    · intro ha
      exact absurd (Finset.mem_univ _) ha
  have h2 : ∑ k, ∑ x, ∑ z, B x z * p k x * ((σ z : ℂ) * M k z) =
      ∑ x, ∑ z, B x z * (smoothTraceLeg_wt σ G' x z - smoothTraceLeg_wt σ G₀ x z) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single x]
    · rw [hent]
      simp only [hp, ↓reduceIte, smoothTraceLeg_wt, of_apply]
      ring
    · intro k _ hk
      simp [hp, hk.symm]
    · intro ha
      exact absurd (Finset.mem_univ _) ha
  rw [h2] at h1
  have h3 : √(∑ k, ∑ x, ‖p k x‖ ^ 2) * √(∑ k, ∑ z, ‖(σ z : ℂ) * M k z‖ ^ 2) ≤ S * δ := by
    calc _ ≤ √S * √(δ ^ 2 * S) :=
          mul_le_mul (Real.sqrt_le_sqrt hpS) (Real.sqrt_le_sqrt hcol) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = (√S * √S) * δ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδ]; ring
      _ = S * δ := by rw [Real.mul_self_sqrt hS1]
  have h4 : ∑ x, ∑ z, ‖smoothTraceLeg_wt σ G' x z - smoothTraceLeg_wt σ G₀ x z‖ ^ 2 ≤
      S * (δ ^ 2 * S) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hcol hS1)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have e : smoothTraceLeg_wt σ G' x z - smoothTraceLeg_wt σ G₀ x z =
        σ x * ((σ z : ℂ) * M x z) := by
      rw [hent]
      simp only [smoothTraceLeg_wt, of_apply]
      ring
    rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hσ2]
    exact mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun y _ => hW y)
      (Finset.mem_univ x)).trans hS) (sq_nonneg _)
  have h5 := (Complex.re_le_norm _).trans (h1.trans h3)
  have h6 : S * (δ ^ 2 * S) = (S * δ) ^ 2 := by ring
  rw [h6] at h4
  have h7 : 0 ≤ S * δ := mul_nonneg hS1 hδ
  nlinarith

end Pieces

section Chain

/-- The event of one weight and one functional: good nodes on the first two legs, a small change at
the first return, a start value at most `s₀`, and a final value above `2λ + 1 + s₀`. -/
def smoothTrace_bad {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    (R : LegRun l n Ωs) (f : Matrix (Site l) (Site l) ℂ → ℝ)
    (W : GridSpace (Site l) n Ωs → Site l → ℝ) (ā lam s₀ : ℝ) : Set (GridSpace (Site l) n Ωs) :=
  {ω | (∀ j < R.ret 1 - R.ret 0, ω ∈ smoothTraceLeg_good (R.leg 0) W ā j) ∧
    (∀ j < R.ret 2 - R.ret 1, ω ∈ smoothTraceLeg_good (R.leg 1) W ā j) ∧
    f (smoothTraceLeg_mat (R.leg 1) W 0 ω) -
      f (smoothTraceLeg_mat (R.leg 0) W (R.ret 1 - R.ret 0) ω) ≤ 1 ∧
    f (smoothTraceLeg_mat (R.leg 0) W 0 ω) ≤ s₀ ∧
    2 * lam + 1 + s₀ < f (smoothTraceLeg_mat (R.leg 1) W (R.ret 2 - R.ret 1) ω)}

/-- The node times increase. -/
private theorem trace_gridTime_mono {n : ℕ} (g : GridNodes n) {i j : ℕ} (h : i ≤ j) :
    gridTime g i ≤ gridTime g j :=
  g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n h))

/-- The two legs before the second return, for one weight and one functional. -/
private theorem trace_chain (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (aH : ℝ) :
    ∃ CV : ℝ, 0 < CV ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (R : LegRun l n Ωs) (Ng D : ℝ) (f : Matrix (Site l) (Site l) ℂ → ℝ)
      (W : GridSpace (Site l) n Ωs → Site l → ℝ) (ā t lam s₀ τ X : ℝ),
      R.OK → (∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) → R.ret 2 ≤ n → smoothTrace_Fn f →
      Measurable[gridPast (R.ret 0)] W → (∀ ω x, 0 ≤ W ω x) → 0 ≤ ā → 0 ≤ t →
      t ≤ (l : ℝ) ^ 2 → gridTime (R.leg 0).g (R.ret 2) ≤ τ →
      -(t * lam) + smoothTraceLeg_rate CV gp.q gp.J (R.leg 0).γ ā t * τ ≤ -X →
      gridMeasure P (smoothTrace_bad R f W ā lam s₀) ≤ ENNReal.ofReal (2 * Real.exp (-X)) := by
  obtain ⟨CV, hCV, AF0, H⟩ := smoothTraceLeg_bound gp hgp aH
  refine ⟨CV, hCV, AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, H⟩ := H AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ R Ng D f W ā t lam s₀ τ X hOK hRH hn hf hW hW0 hā ht htV hτ hX
  obtain ⟨hmono, hk, hcom, -, -, -⟩ := hOK
  have h01 : R.ret 0 < R.ret 1 := hmono (by norm_num)
  have h12 : R.ret 1 < R.ret 2 := hmono (by norm_num)
  have hγ : 0 < (R.leg 0).γ := (hRH 0).2.2.2.2.1.1
  set ρ := smoothTraceLeg_rate CV gp.q gp.J (R.leg 0).γ ā t with hρ
  have hρ0 : 0 ≤ ρ := by
    have := hgp.2.2.1
    rw [hρ, smoothTraceLeg_rate]
    positivity
  have hW1 : Measurable[gridPast (R.leg 0).k₀] W := by rw [hk 0]; exact hW
  have hW2 : Measurable[gridPast (R.leg 1).k₀] W := by
    rw [hk 1]
    exact hW.mono (gridPast_mono h01.le) le_rfl
  have hE0 := H l n Ωs P (R.leg 0) Ng D f W ā t lam (R.ret 1 - R.ret 0) (hRH 0) hf.1 hf.2.1 hW1 hW0
    ht htV (by rw [hk 0]; omega)
  have hE1 := H l n Ωs P (R.leg 1) Ng D f W ā t lam (R.ret 2 - R.ret 1) (hRH 1) hf.1 hf.2.1 hW2 hW0
    ht htV (by rw [hk 1]; omega)
  have hclock : ∀ (r : Run l n Ωs) (L : ℕ), r.g = (R.leg 0).g → r.k₀ + L ≤ R.ret 2 →
      r.t L - r.t 0 ≤ τ := fun r L hg hL => by
    have h0 : 0 ≤ r.t 0 := chain_time_nonneg _ _
    have h1 : r.t L ≤ gridTime (R.leg 0).g (R.ret 2) := by
      unfold Run.t
      rw [hg]
      exact trace_gridTime_mono _ hL
    linarith
  have hbd : ∀ (r : Run l n Ωs) (L : ℕ), r.g = (R.leg 0).g → r.γ = (R.leg 0).γ →
      r.k₀ + L ≤ R.ret 2 → Real.exp (-(t * lam) +
        smoothTraceLeg_rate CV gp.q gp.J r.γ ā t * (r.t L - r.t 0)) ≤ Real.exp (-X) :=
    fun r L hg hγ' hL => by
      rw [hγ', ← hρ]
      refine Real.exp_le_exp.2 (le_trans ?_ hX)
      linarith [mul_le_mul_of_nonneg_left (hclock r L hg hL) hρ0]
  refine (measure_mono (t := _ ∪ _) fun ω hω => ?_).trans ((measure_union_le _ _).trans
    (le_trans (add_le_add (hE0.trans (ENNReal.ofReal_le_ofReal
      (hbd (R.leg 0) _ rfl rfl (by rw [hk 0]; omega))))
      (hE1.trans (ENNReal.ofReal_le_ofReal (hbd (R.leg 1) _ (hcom 1).2.2.2.1 (hcom 1).2.1
        (by rw [hk 1]; omega))))) (le_of_eq ?_)))
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hω
    by_cases hc : lam ≤ f (smoothTraceLeg_mat (R.leg 0) W (R.ret 1 - R.ret 0) ω) -
        f (smoothTraceLeg_mat (R.leg 0) W 0 ω)
    · exact Or.inl ⟨h1, hc⟩
    · refine Or.inr ⟨h2, ?_⟩
      rw [not_le] at hc
      linarith
  · rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

end Chain

section Large

/-- The sizes of `K`: every logarithmic factor is below `K^{.001}`. -/
private theorem trace_large {cK C27 Cbar C0 D Cst : ℝ} (hcK : 1 ≤ cK) (hC27 : 1 ≤ C27)
    (hCb : 0 ≤ Cbar)
    (hC0 : 1 ≤ C0) (hD : 0 < D) (hCst : 1 ≤ Cst) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K L : ℝ, K₀ ≤ K → 1 ≤ L → Real.exp L / L ≤ cK * K →
      Cst * (1 + Cbar * L) * Real.exp (C0 * (1 + √(Cbar * L))) ^ 2 ≤ K ^ (0.001 : ℝ) ∧
      C27 * Real.log K ≤ K ^ (0.001 : ℝ) ∧ 16 * (D + 2) ≤ K ^ (0.001 : ℝ) ∧ 40 * cK ^ 2 ≤ K := by
  set b := Real.log (2 * Cst) + 2 * C0 + (2 * C0 + 1) ^ 2 * (1000 * (Cbar + 1)) +
    Real.log cK / 2000 with hb
  have hb0 : 0 ≤ b := by
    have h1 : 0 ≤ Real.log (2 * Cst) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log cK := Real.log_nonneg hcK
    positivity
  set U := 2000 * b + 2000000 * C27 + 16000 * (D + 2) + 40 * cK ^ 2 with hU
  have hU0 : 0 ≤ U := by positivity
  refine ⟨Real.exp U, Real.one_le_exp hU0, fun K L hK hL hKL => ?_⟩
  have hK0 : 0 < K := (Real.exp_pos _).trans_le hK
  set u := Real.log K with hu
  have hKu : K = Real.exp u := (Real.exp_log hK0).symm
  have hUu : U ≤ u := (Real.le_log_iff_exp_le hK0).2 hK
  have hcK2 : 0 ≤ cK ^ 2 := sq_nonneg _
  have hpow : K ^ (0.001 : ℝ) = Real.exp (u / 1000) := by
    rw [Real.rpow_def_of_pos hK0, ← hu]
    congr 1
    ring
  have hu1 : 2000 * b ≤ u := by linarith
  have hu2 : 2000000 * C27 ≤ u := by linarith
  have hu3 : 16000 * (D + 2) ≤ u := by linarith
  have hu4 : 40 * cK ^ 2 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hL2 : L ≤ 2 * (Real.log cK + u) := by
      have h1 : Real.exp (L / 2) ≤ Real.exp L / L := by
        rw [le_div_iff₀ (by linarith)]
        have h2 : L ≤ Real.exp (L / 2) := by
          have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ L / 2 by linarith)
          nlinarith [sq_nonneg (L / 2 - 1)]
        calc Real.exp (L / 2) * L ≤ Real.exp (L / 2) * Real.exp (L / 2) :=
              mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
          _ = Real.exp L := by rw [← Real.exp_add]; congr 1; ring
      have h3 := (Real.le_log_iff_exp_le (by positivity)).2 (h1.trans hKL)
      rw [Real.log_mul (by linarith) hK0.ne', ← hu] at h3
      linarith
    set s := √(Cbar * L) with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = Cbar * L := Real.sq_sqrt (by positivity)
    have h1 : 1 + Cbar * L ≤ 2 * Real.exp s := by
      have := Real.quadratic_le_exp_of_nonneg hs0
      nlinarith
    have h2 : (2 * C0 + 1) * s ≤ (Real.log cK + u) / 2000 +
        (2 * C0 + 1) ^ 2 * (1000 * (Cbar + 1)) := by
      have hB : 0 < Cbar + 1 := by linarith
      have h3 : s ^ 2 / (4000 * (Cbar + 1)) ≤ L / 4000 := by
        rw [hs2, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have h4 : (2 * C0 + 1) * s ≤ s ^ 2 / (4000 * (Cbar + 1)) +
          (2 * C0 + 1) ^ 2 * (1000 * (Cbar + 1)) := by
        have h5 := sq_nonneg (s - (2 * C0 + 1) * (2000 * (Cbar + 1)))
        rw [← sub_nonneg]
        have : s ^ 2 / (4000 * (Cbar + 1)) + (2 * C0 + 1) ^ 2 * (1000 * (Cbar + 1)) -
            (2 * C0 + 1) * s = (s - (2 * C0 + 1) * (2000 * (Cbar + 1))) ^ 2 /
              (4000 * (Cbar + 1)) := by
          field_simp
          ring
        rw [this]
        positivity
      linarith
    rw [hpow]
    calc Cst * (1 + Cbar * L) * Real.exp (C0 * (1 + s)) ^ 2
        ≤ Cst * (2 * Real.exp s) * Real.exp (C0 * (1 + s)) ^ 2 := by gcongr
      _ = Real.exp (Real.log (2 * Cst) + (2 * C0 + (2 * C0 + 1) * s)) := by
          rw [Real.exp_add, Real.exp_log (by linarith), sq, ← Real.exp_add]
          calc _ = 2 * Cst * (Real.exp s * Real.exp (C0 * (1 + s) + C0 * (1 + s))) := by ring
            _ = _ := by rw [← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (u / 1000) := Real.exp_le_exp.2 (by linarith)
  · rw [hpow]
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ u / 1000 by linarith)
    nlinarith
  · rw [hpow]
    linarith [Real.add_one_le_exp (u / 1000)]
  · rw [hKu]
    linarith [Real.add_one_le_exp u]

end Large

/-! ### The assembly -/

section Assembly

/-- The exponents of the two families of functionals and the final thresholds. -/
private theorem trace_exponents {K a D J q CV Cst τ Y p : ℝ} (hK : 1 ≤ K) (ha : a = K ^ (0.001 : ℝ))
    (hD : 0 < D) (haD : 16 * (D + 2) ≤ a) (hJ : 1 ≤ J) (hq : 0 ≤ q ∧ q < 1) (hCV : 0 < CV)
    (hCst : Cst = CV * J + 32 * J / (1 - q) ^ 2 + 1) (hτ : 0 ≤ τ) (hY : 1 ≤ Y)
    (hQ : Cst * (1 + τ) * Y ^ 2 ≤ a) (hp : p ≤ K) :
    -(1 * (K ^ (1.3 : ℝ) / 4)) + smoothTraceLeg_rate CV q J (1 / K) (K ^ (1.1 : ℝ) * Y) 1 * τ ≤
      -((D + 2) * p) ∧
    -(K * (K ^ (0.01 : ℝ) / 8)) + smoothTraceLeg_rate CV q J (1 / K) Y K * τ ≤ -((D + 2) * p) ∧
    2 * (K ^ (1.3 : ℝ) / 4) + 1 + a * K ^ (1.1 : ℝ) ≤ K ^ (1.3 : ℝ) ∧
    2 * (2 * (K ^ (0.01 : ℝ) / 8) + 1 + a) ≤ K ^ (0.01 : ℝ) ∧
    K ^ (1.1 : ℝ) * K ^ (0.01 : ℝ) = K ^ (1.11 : ℝ) := by
  have hK0 : 0 < K := by linarith
  have ha32 : 32 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hadd : ∀ x y : ℝ, K ^ x * K ^ y = K ^ (x + y) := fun x y => (Real.rpow_add hK0 x y).symm
  have hage : ∀ x : ℝ, 0.001 ≤ x → a ≤ K ^ x := fun x hx => by
    rw [ha]
    exact Real.rpow_le_rpow_of_exponent_le hK hx
  have hpos : ∀ x : ℝ, 0 < K ^ x := fun x => Real.rpow_pos_of_pos hK0 x
  have h1q : 0 < (1 - q) ^ 2 := by have := sub_pos.2 hq.2; positivity
  have hg0 : 0 < 1 / K := by positivity
  have hg1 : √(1 / K) ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact (div_le_one hK0).2 hK
  have hY2 : Y ≤ Y ^ 2 := by nlinarith
  have hY21 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
  have hCV0 : 0 ≤ CV * J := by positivity
  have hJq : 0 ≤ 32 * J / (1 - q) ^ 2 := by positivity
  have hCst0 : 0 < Cst := by rw [hCst]; linarith
  have hQτ : Cst * Y ^ 2 * τ ≤ a := by
    refine le_trans ?_ hQ
    have : 0 ≤ Cst * Y ^ 2 := by positivity
    nlinarith
  have hDp : (D + 2) * p ≤ (D + 2) * K := mul_le_mul_of_nonneg_left hp (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hrate : smoothTraceLeg_rate CV q J (1 / K) (K ^ (1.1 : ℝ) * Y) 1 ≤
        Cst * Y ^ 2 * K ^ (1.2 : ℝ) := by
      have h12 : 1 ≤ K ^ (1.2 : ℝ) := Real.one_le_rpow hK (by norm_num)
      have h1 : CV * J * √(1 / K) * (K ^ (1.1 : ℝ) * Y) ≤ CV * J * Y ^ 2 * K ^ (1.2 : ℝ) := by
        have h3 : K ^ (1.1 : ℝ) ≤ K ^ (1.2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hK (by norm_num)
        calc CV * J * √(1 / K) * (K ^ (1.1 : ℝ) * Y) ≤ CV * J * 1 * (K ^ (1.2 : ℝ) * Y ^ 2) := by
              gcongr
          _ = _ := by ring
      have h2 : 1 / K * J * (K ^ (1.1 : ℝ) * Y) ^ 2 / (1 - q) ^ 2 =
          J / (1 - q) ^ 2 * Y ^ 2 * K ^ (1.2 : ℝ) := by
        have h4 : K ^ (1.1 : ℝ) * K ^ (1.1 : ℝ) = K * K ^ (1.2 : ℝ) := by
          rw [hadd]
          nth_rewrite 2 [← Real.rpow_one K]
          rw [hadd]
          norm_num
        calc _ = 1 / K * J * (K ^ (1.1 : ℝ) * K ^ (1.1 : ℝ)) * Y ^ 2 / (1 - q) ^ 2 := by ring
          _ = _ := by rw [h4]; field_simp
      have h3 : 1 ≤ Y ^ 2 * K ^ (1.2 : ℝ) := one_le_mul_of_one_le_of_one_le hY21 h12
      rw [smoothTraceLeg_rate, h2, hCst]
      calc _ ≤ CV * J * Y ^ 2 * K ^ (1.2 : ℝ) +
            32 * (J / (1 - q) ^ 2 * Y ^ 2 * K ^ (1.2 : ℝ)) + Y ^ 2 * K ^ (1.2 : ℝ) := by linarith
        _ = _ := by ring
    have h1 : smoothTraceLeg_rate CV q J (1 / K) (K ^ (1.1 : ℝ) * Y) 1 * τ ≤ a * K ^ (1.2 : ℝ) := by
      calc _ ≤ Cst * Y ^ 2 * K ^ (1.2 : ℝ) * τ := mul_le_mul_of_nonneg_right hrate hτ
        _ = Cst * Y ^ 2 * τ * K ^ (1.2 : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hQτ (hpos _).le
    have h2 : a * (a * K ^ (1.2 : ℝ)) ≤ K ^ (1.3 : ℝ) := by
      calc a * (a * K ^ (1.2 : ℝ)) ≤ K ^ (0.05 : ℝ) * (K ^ (0.05 : ℝ) * K ^ (1.2 : ℝ)) := by
            have := hage 0.05 (by norm_num)
            gcongr
        _ = _ := by rw [hadd, hadd]; norm_num
    have h3 : a * K ≤ a * K ^ (1.2 : ℝ) := by
      refine mul_le_mul_of_nonneg_left ?_ ha0.le
      calc K = K ^ (1 : ℝ) := (Real.rpow_one K).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hK (by norm_num)
    have h4 : (D + 2) * K ≤ a * K := mul_le_mul_of_nonneg_right (by linarith) hK0.le
    have h5 : 32 * (a * K ^ (1.2 : ℝ)) ≤ K ^ (1.3 : ℝ) :=
      (mul_le_mul_of_nonneg_right ha32 (by have := hpos 1.2; positivity)).trans h2
    have h6 : 0 ≤ a * K ^ (1.2 : ℝ) := mul_nonneg ha0.le (hpos _).le
    linarith
  · have hrate : smoothTraceLeg_rate CV q J (1 / K) Y K ≤ Cst * Y ^ 2 * K := by
      have h1 : K * (CV * J * √(1 / K) * Y) ≤ CV * J * Y ^ 2 * K := by
        calc K * (CV * J * √(1 / K) * Y) ≤ K * (CV * J * 1 * Y ^ 2) := by gcongr
          _ = _ := by ring
      have h2 : 16 * (K ^ 2 + K) * (1 / K * J * Y ^ 2 / (1 - q) ^ 2) ≤
          32 * J / (1 - q) ^ 2 * Y ^ 2 * K := by
        calc _ = 16 * (K + 1) * (J * Y ^ 2 / (1 - q) ^ 2) := by field_simp
          _ ≤ 16 * (K + K) * (J * Y ^ 2 / (1 - q) ^ 2) := by gcongr
          _ = _ := by ring
      have h3 : 1 ≤ Y ^ 2 * K := one_le_mul_of_one_le_of_one_le hY21 hK
      rw [smoothTraceLeg_rate, hCst]
      calc _ ≤ CV * J * Y ^ 2 * K + 32 * J / (1 - q) ^ 2 * Y ^ 2 * K + Y ^ 2 * K := by linarith
        _ = _ := by ring
    have h1 : smoothTraceLeg_rate CV q J (1 / K) Y K * τ ≤ a * K := by
      calc _ ≤ Cst * Y ^ 2 * K * τ := mul_le_mul_of_nonneg_right hrate hτ
        _ = Cst * Y ^ 2 * τ * K := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hQτ hK0.le
    have h2 : a * a ≤ K ^ (0.01 : ℝ) := by
      calc a * a ≤ K ^ (0.005 : ℝ) * K ^ (0.005 : ℝ) := by
            have := hage 0.005 (by norm_num)
            gcongr
        _ = _ := by rw [hadd]; norm_num
    have h3 : K * (32 * a) ≤ K * K ^ (0.01 : ℝ) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right ha32 ha0.le).trans h2) hK0.le
    have h4 : (D + 2) * K ≤ a * K := mul_le_mul_of_nonneg_right (by linarith) hK0.le
    have h6 : 0 ≤ a * K := mul_nonneg ha0.le hK0.le
    linarith
  · have h1 : a * (a * K ^ (1.1 : ℝ)) ≤ K ^ (1.3 : ℝ) := by
      calc a * (a * K ^ (1.1 : ℝ)) ≤ K ^ (0.1 : ℝ) * (K ^ (0.1 : ℝ) * K ^ (1.1 : ℝ)) := by
            have := hage 0.1 (by norm_num)
            gcongr
        _ = _ := by rw [hadd, hadd]; norm_num
    have h2 : 32 * (a * K ^ (1.1 : ℝ)) ≤ K ^ (1.3 : ℝ) :=
      (mul_le_mul_of_nonneg_right ha32 (by have := hpos 1.1; positivity)).trans h1
    have h3 := hage 1.3 (by norm_num)
    linarith
  · have h2 : a * a ≤ K ^ (0.01 : ℝ) := by
      calc a * a ≤ K ^ (0.005 : ℝ) * K ^ (0.005 : ℝ) := by
            have := hage 0.005 (by norm_num)
            gcongr
        _ = _ := by rw [hadd]; norm_num
    nlinarith
  · rw [hadd]
    norm_num

/-- The union bound over the smooth trace and the `4V` rotated diagonal entries. -/
private theorem trace_union {V p D : ℝ} (hV : V = Real.exp (p - 1)) (hp : 800 ≤ p) (hD : 0 < D) :
    2 * Real.exp (-((D + 2) * p)) + V * (4 * (2 * Real.exp (-((D + 2) * p)))) ≤ V ^ (-D) := by
  have hV0 : 0 < V := by rw [hV]; exact Real.exp_pos _
  have h1 : V ^ (-D) = Real.exp (-(D * (p - 1))) := by
    rw [hV, ← Real.exp_mul]
    congr 1
    ring
  have h2 : Real.exp (-((D + 2) * p)) ≤ Real.exp (-(D * (p - 1))) * Real.exp (-(2 * p)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h3 : Real.exp (-(2 * p)) ≤ 1 / 100 := by
    have h4 : (100 : ℝ) ≤ Real.exp (2 * p) := by linarith [Real.add_one_le_exp (2 * p)]
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h4
  have h5 : V * Real.exp (-(2 * p)) ≤ 1 / 100 := by
    rw [hV, ← Real.exp_add]
    have h4 : (100 : ℝ) ≤ Real.exp (p + 1) := by linarith [Real.add_one_le_exp (p + 1)]
    rw [show p - 1 + -(2 * p) = -(p + 1) by ring, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h4
  have hE := Real.exp_pos (-(D * (p - 1)))
  rw [h1]
  have h6 : V * Real.exp (-((D + 2) * p)) ≤ Real.exp (-(D * (p - 1))) * (1 / 100) := by
    calc V * Real.exp (-((D + 2) * p))
        ≤ V * (Real.exp (-(D * (p - 1))) * Real.exp (-(2 * p))) :=
          mul_le_mul_of_nonneg_left h2 hV0.le
      _ = Real.exp (-(D * (p - 1))) * (V * Real.exp (-(2 * p))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 hE.le
  have h7 := h2.trans (mul_le_mul_of_nonneg_left h3 hE.le)
  linarith

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- On the good event a weight supported on the patch satisfies the first four clauses of the
event of one functional. -/
private theorem trace_good_mem {pr : GrowPar} {R : LegRun l n Ωs} {ω : GridSpace (Site l) n Ωs}
    {aH Ng N0 AF D : ℝ} {T : ℕ → ℝ} {Lam Lam' C0 : ℝ} {sc : ℕ → Schedule}
    {Gs : ℕ → ℕ → Spatial.CellGrid l} {ell : ℕ} {F : Finset (Site l)} (hOK : R.OK)
    (hRH : ∀ i, RunHyps (R.leg i) pr.gp aH Ng N0 AF D) (hell : 3 ≤ ell)
    (hgood : GrowthGood pr R ω T Lam sc Gs ell) (hsurv : Survives R ω T ell F)
    (hloc : LocalFact C0 Lam' R ω T ell F) (hC0 : 0 ≤ C0) {τ : ℝ} (hT0 : 0 ≤ T 1) (hT1 : T 1 ≤ τ)
    (hT2 : T 2 ≤ τ) {f : Matrix (Site l) (Site l) ℂ → ℝ} (hf : smoothTrace_Fn f)
    {W : GridSpace (Site l) n Ωs → Site l → ℝ} (hW : ∀ x, 0 ≤ W ω x)
    (hWF : ∀ x, x ∉ F → W ω x = 0) {S ā : ℝ} (hS : ∑ x, W ω x ≤ S)
    (hSV : S ≤ ((l : ℝ) ^ 2) ^ 2) (hā : S * Real.exp (C0 * (1 + √τ)) ≤ ā)
    (hSδ : S * Real.exp (-(Real.exp (T 1) / 10)) ≤ 1 / 2) :
    (∀ j < R.ret 1 - R.ret 0, ω ∈ smoothTraceLeg_good (R.leg 0) W ā j) ∧
    (∀ j < R.ret 2 - R.ret 1, ω ∈ smoothTraceLeg_good (R.leg 1) W ā j) ∧
    f (smoothTraceLeg_mat (R.leg 1) W 0 ω) -
      f (smoothTraceLeg_mat (R.leg 0) W (R.ret 1 - R.ret 0) ω) ≤ 1 ∧
    f (smoothTraceLeg_mat (R.leg 0) W 0 ω) ≤
      pr.C27 * Real.log (1 / (R.leg 0).γ) * ∑ x, W ω x := by
  obtain ⟨hmono, hk, hcom, -, -, -⟩ := hOK
  obtain ⟨hleg, -, hjl, -, hlow⟩ := hgood
  have hstate : ∀ h < ell, ∀ j ≤ R.ret (h + 1) - R.ret h,
      IsPositiveRoot (respHam' ((R.leg h).H0 ω) ((R.leg h).st ω j).2) (R.leg h).E
        ((R.leg h).dat ω j).β ((R.leg h).dat ω j).ν ∧ 0 < ((R.leg h).dat ω j).β ∧
      ((R.leg h).dat ω j).G = (fieldPencil (respHam' ((R.leg h).H0 ω) ((R.leg h).st ω j).2)
        (R.leg h).E ((R.leg h).dat ω j).β ((R.leg h).dat ω j).ν)⁻¹ := fun h hh j hj => by
    have hg := (hleg h hh j hj).2.1
    obtain ⟨-, h2, h3, h4, -⟩ := dynGenR_state ((R.leg h).H0 ω) (R.leg h).E (R.leg h).γ
      ((R.leg h).st ω j).2 ((R.leg h).t j) ((hRH h).2.1.2 ω) (hRH h).2.2.2.2.1.1 hg.1
    exact ⟨h3, h2, h4⟩
  have hnode : ∀ h < ell, T (h + 1) ≤ τ → ∀ j ≤ R.ret (h + 1) - R.ret h,
      ω ∈ smoothTraceLeg_good (R.leg h) W ā j := fun h hh hT j hj => by
    have hg := hleg h hh j hj
    refine ⟨⟨hg.1, hg.2.1⟩, ?_, fun x => ((Finset.single_le_sum (fun y _ => hW y)
      (Finset.mem_univ x)).trans hS).trans hSV⟩
    refine le_trans ?_ hā
    have hy : ∀ x ∈ F, ((R.leg h).dat ω j).y x ≤ Real.exp (C0 * (1 + √τ)) := fun x hx => by
      have h1 := (hloc h hh (R.ret h + j) (Nat.le_add_right _ _)
        (by have := (hmono (Nat.lt_add_one h)).le; omega) x hx).1
      rw [LegRun.datAt, Nat.add_sub_cancel_left] at h1
      have hy0 : 0 < ((R.leg h).dat ω j).y x := (hstate h hh j hj).1.2.2 x
      refine (Real.log_le_iff_le_exp hy0).1 ((le_abs_self _).trans (h1.trans ?_))
      exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_le_sqrt hT]) hC0
    calc ∑ x, W ω x * ((R.leg h).dat ω j).y x ≤ ∑ x, W ω x * Real.exp (C0 * (1 + √τ)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hx : x ∈ F
          · exact mul_le_mul_of_nonneg_left (hy x hx) (hW x)
          · rw [hWF x hx, zero_mul, zero_mul]
      _ = (∑ x, W ω x) * Real.exp (C0 * (1 + √τ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hS (Real.exp_pos _).le
  refine ⟨fun j hj => hnode 0 (by omega) hT1 j hj.le, fun j hj => hnode 1 (by omega) hT2 j hj.le,
    ?_, ?_⟩
  · have h1 := hjl 1 le_rfl (by omega) F fun x z u hxz hu => ?_
    · have e : gOut R ω 1 = (R.leg 1).dat ω 0 := by
        rw [gOut, LegRun.datAt, Nat.sub_self]
      rw [e] at h1
      exact trace_jump hf.1 (Real.exp_pos _).le h1 hW hWF hS hSδ
    · refine le_trans (Real.exp_le_exp.2 ?_) (hsurv 1 le_rfl (by omega) x z u hxz hu)
      linarith
  · have e : gOut R ω 0 = (R.leg 0).dat ω 0 := by
      rw [gOut, LegRun.datAt, Nat.sub_self]
    rw [e] at hlow
    obtain ⟨h1, h2, h3⟩ := hstate 0 (by omega) 0 (Nat.zero_le _)
    exact trace_start_value (dynGenR_ham _ ((hRH 0).2.1.2 ω) _).1 _ h2 h1 h3 hlow hf hW

/-- A complex number is at most twice the largest of its four rotated real parts. -/
private theorem trace_four {z : ℂ} {b : ℝ}
    (h : ∀ k : Fin 4, ((![1, -1, Complex.I, -Complex.I] : Fin 4 → ℂ) k * z).re ≤ b) :
    ‖z‖ ≤ 2 * b := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [Fin.isValue, cons_val_zero, cons_val_one, cons_val, one_mul, neg_mul, Complex.neg_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, zero_sub, neg_neg] at h0 h1 h2 h3
  have h4 : |z.re| ≤ b := abs_le.2 ⟨by linarith, h0⟩
  have h5 : |z.im| ≤ b := abs_le.2 ⟨by linarith, by linarith⟩
  linarith [Complex.norm_le_abs_re_add_abs_im z]

/-- The weight of the patch, cut to nonnegative values. -/
def smoothTrace_wF (F : GridSpace (Site l) n Ωs → Finset (Site l))
    (w : GridSpace (Site l) n Ωs → Site l → ℝ) (ω : GridSpace (Site l) n Ωs) (x : Site l) : ℝ := by
  classical
  exact if x ∈ F ω then max (w ω x) 0 else 0

/-- The unit weight of one site of the patch. -/
def smoothTrace_wS (F : GridSpace (Site l) n Ωs → Finset (Site l)) (x₀ : Site l)
    (ω : GridSpace (Site l) n Ωs) (x : Site l) : ℝ := by
  classical
  exact if x₀ ∈ F ω then (if x = x₀ then 1 else 0) else 0

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The two weights are nonnegative. -/
private theorem trace_weight_nonneg (F : GridSpace (Site l) n Ωs → Finset (Site l))
    (w : GridSpace (Site l) n Ωs → Site l → ℝ) (ω : GridSpace (Site l) n Ωs) (x : Site l) :
    0 ≤ smoothTrace_wF F w ω x ∧ ∀ x₀, 0 ≤ smoothTrace_wS F x₀ ω x := by
  constructor
  · unfold smoothTrace_wF
    split_ifs <;> simp
  · intro x₀
    unfold smoothTrace_wS
    split_ifs <;> simp

/-- The two weights are functions of the warm history. -/
private theorem trace_weight_measurable {R : LegRun l n Ωs}
    {F : GridSpace (Site l) n Ωs → Finset (Site l)} {w : GridSpace (Site l) n Ωs → Site l → ℝ}
    (h : WarmMeas R F w) : Measurable[gridPast (R.ret 0)] (smoothTrace_wF F w) ∧
      ∀ x₀, Measurable[gridPast (R.ret 0)] (smoothTrace_wS F x₀) := by
  classical
  obtain ⟨hF, hw⟩ := h
  have hx : ∀ x, MeasurableSet[gridPast (R.ret 0)] {ω | x ∈ F ω} := fun x => by
    have e : {ω | x ∈ F ω} = ⋃ S : Finset (Site l), ⋃ (_ : x ∈ S), {ω | F ω = S} := by
      ext ω
      simp
    rw [e]
    exact MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun _ => hF S
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (R.ret 0)
  refine ⟨measurable_pi_iff.2 fun x => ?_, fun x₀ => measurable_pi_iff.2 fun x => ?_⟩
  · unfold smoothTrace_wF
    exact Measurable.ite (hx x) (((measurable_pi_apply x).comp hw).max measurable_const)
      measurable_const
  · unfold smoothTrace_wS
    exact Measurable.ite (hx x₀) measurable_const measurable_const

/-- The change at the first return is negligible against the squared weight. -/
private theorem trace_delta {K L t cK : ℝ} (hcK : 1 ≤ cK) (hK : 0 < K) (hKM : K ≤ cK * Real.exp L)
    (hL : 2 * L ≤ t) (hK40 : 40 * cK ^ 2 ≤ K) :
    K ^ 2 * Real.exp (-(Real.exp t / 10)) ≤ 1 / 2 := by
  have h1 : K ^ 2 ≤ cK ^ 2 * Real.exp t := by
    calc K ^ 2 ≤ (cK * Real.exp L) ^ 2 := pow_le_pow_left₀ hK.le hKM 2
      _ = cK ^ 2 * Real.exp (2 * L) := by
          rw [mul_pow, ← Real.exp_natCast_mul]
          norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hL) (sq_nonneg _)
  set y := Real.exp t / 10 with hy
  have hy0 : 0 < y := by positivity
  have h2 : K ^ 2 ≤ 10 * cK ^ 2 * y := by
    refine h1.trans (le_of_eq ?_)
    rw [hy]
    ring
  have h3 : 1 + y + y ^ 2 / 2 ≤ Real.exp y := Real.quadratic_le_exp_of_nonneg hy0.le
  have h4 : 2 * K ^ 2 ≤ Real.exp y := by
    have h6 : 40 * cK ^ 2 ≤ y := by
      have h7 : 40 * cK ^ 2 * (40 * cK ^ 2) ≤ 10 * cK ^ 2 * y := by
        refine le_trans ?_ h2
        rw [sq K]
        exact mul_le_mul hK40 hK40 (by positivity) hK.le
      have h8 : 1 ≤ cK ^ 2 := one_le_pow₀ hcK
      nlinarith
    nlinarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

/-- Off the events of the smooth trace and of the rotated diagonal entries, (32.7) holds for
every restricted patch. -/
private theorem trace_fact {pr : GrowPar} {R : LegRun l n Ωs} {ω : GridSpace (Site l) n Ωs}
    {aH Ng N0 AF D A Adiam M : ℝ} {T : ℕ → ℝ} {Lam Lam' C0 : ℝ} {sc : ℕ → Schedule}
    {Gs : ℕ → ℕ → Spatial.CellGrid l} {ell : ℕ} {m : ℕ → ℕ}
    {F : GridSpace (Site l) n Ωs → Finset (Site l)} {w : GridSpace (Site l) n Ωs → Site l → ℝ}
    {K a τ Y : ℝ} (hOK : R.OK)
    (hRH : ∀ i, RunHyps (R.leg i) pr.gp aH Ng N0 AF D) (hell : 3 ≤ ell)
    (hgood : GrowthGood pr R ω T Lam sc Gs ell) (hcand : CandOK A Adiam K M T m ell (F ω) (w ω))
    (hsurv : Survives R ω T ell (F ω)) (hloc : LocalFact C0 Lam' R ω T ell (F ω)) (hC0 : 0 ≤ C0)
    (hT0 : 0 ≤ T 1) (hT1 : T 1 ≤ τ) (hT2 : T 2 ≤ τ) (hY : Y = Real.exp (C0 * (1 + √τ)))
    (hK1 : 1 ≤ K) (hK11 : K ^ (1.1 : ℝ) ≤ ((l : ℝ) ^ 2) ^ 2)
    (hδ11 : K ^ (1.1 : ℝ) * Real.exp (-(Real.exp (T 1) / 10)) ≤ 1 / 2)
    (h1V : (1 : ℝ) ≤ ((l : ℝ) ^ 2) ^ 2)
    (hδ1 : 1 * Real.exp (-(Real.exp (T 1) / 10)) ≤ 1 / 2) (ha0 : 0 ≤ a)
    (hlogK : pr.C27 * Real.log (1 / (R.leg 0).γ) ≤ a)
    (hζ : ∀ k : Fin 4, ‖(![1, -1, Complex.I, -Complex.I] : Fin 4 → ℂ) k‖ ≤ 1)
    (hthΦ : 2 * (K ^ (1.3 : ℝ) / 4) + 1 + a * K ^ (1.1 : ℝ) ≤ K ^ (1.3 : ℝ))
    (hthd : 2 * (2 * (K ^ (0.01 : ℝ) / 8) + 1 + a) ≤ K ^ (0.01 : ℝ))
    (hpw : K ^ (1.1 : ℝ) * K ^ (0.01 : ℝ) = K ^ (1.11 : ℝ))
    (hn1 : ω ∉ smoothTrace_bad R smoothTrace_phi (smoothTrace_wF F w) (K ^ (1.1 : ℝ) * Y)
      (K ^ (1.3 : ℝ) / 4) (a * K ^ (1.1 : ℝ)))
    (hn2 : ∀ x₀ k, ω ∉ smoothTrace_bad R
      (smoothTrace_diag ((![1, -1, Complex.I, -Complex.I] : Fin 4 → ℂ) k)) (smoothTrace_wS F x₀) Y
      (K ^ (0.01 : ℝ) / 8) a) :
    TraceFact K R ω (F ω) (w ω) := by
  classical
  have hKpos : 0 < K := by linarith
  obtain ⟨-, hw0, hwS, -⟩ := hcand
  intro N e w' hsub
  have eIn : gIn R ω 2 = (R.leg 1).dat ω (R.ret 2 - R.ret 1) := rfl
  constructor
  · have hWe : ∀ x ∈ F ω, smoothTrace_wF F w ω x = w ω x := fun x hx => by
      simp [smoothTrace_wF, hx, hw0 x]
    have hWn : ∀ x, x ∉ F ω → smoothTrace_wF F w ω x = 0 := fun x hx => by
      simp [smoothTrace_wF, hx]
    have hW0 : ∀ x, 0 ≤ smoothTrace_wF F w ω x := fun x => (trace_weight_nonneg F w ω x).1
    have hsum : ∑ x, smoothTrace_wF F w ω x = ∑ x ∈ F ω, w ω x := by
      rw [← Finset.sum_subset (Finset.subset_univ (F ω)) fun x _ hx => hWn x hx]
      exact Finset.sum_congr rfl hWe
    have hSle : ∑ x, smoothTrace_wF F w ω x ≤ K ^ (1.1 : ℝ) := by rw [hsum]; exact hwS
    obtain ⟨c1, c2, c3, c4⟩ := trace_good_mem (ā := K ^ (1.1 : ℝ) * Y) hOK hRH hell hgood
      hsurv hloc hC0 hT0 hT1 hT2 (trace_phi_fn (l := l)) hW0 hWn hSle
      hK11 (le_of_eq (by rw [hY])) hδ11
    have c5 : smoothTrace_phi (smoothTraceLeg_mat (R.leg 0) (smoothTrace_wF F w) 0 ω) ≤
        a * K ^ (1.1 : ℝ) := c4.trans (mul_le_mul hlogK hSle
          (Finset.sum_nonneg fun x _ => hW0 x) (by linarith))
    have c6 : ¬ 2 * (K ^ (1.3 : ℝ) / 4) + 1 + a * K ^ (1.1 : ℝ) <
        smoothTrace_phi (smoothTraceLeg_mat (R.leg 1) (smoothTrace_wF F w)
          (R.ret 2 - R.ret 1) ω) := fun h => hn1 ⟨c1, c2, c3, c5, h⟩
    rw [not_lt] at c6
    rw [eIn]
    exact (trace_restrict _ hsub hWe).trans (c6.trans hthΦ)
  · rw [eIn]
    have hdiag : ∀ x ∈ F ω, ‖((R.leg 1).dat ω (R.ret 2 - R.ret 1)).G x x‖ ≤ K ^ (0.01 : ℝ) := by
      intro x₀ hx₀
      refine le_trans (trace_four fun k => ?_) hthd
      have hW0 : ∀ x, 0 ≤ smoothTrace_wS F x₀ ω x := fun x => (trace_weight_nonneg F w ω x).2 x₀
      have hWx : ∀ x, smoothTrace_wS F x₀ ω x = if x = x₀ then 1 else 0 := fun x => by
        simp [smoothTrace_wS, hx₀]
      have hWn : ∀ x, x ∉ F ω → smoothTrace_wS F x₀ ω x = 0 := fun x hx => by
        rw [hWx, ite_eq_right]
        rintro rfl
        exact hx hx₀
      have hsum : ∑ x, smoothTrace_wS F x₀ ω x = 1 := by
        simp [hWx]
      obtain ⟨c1, c2, c3, c4⟩ := trace_good_mem (ā := Y) hOK hRH hell hgood hsurv
        hloc hC0 hT0 hT1 hT2 (trace_diag_fn (l := l) (hζ k)) hW0
        hWn hsum.le h1V (le_of_eq (by rw [hY, one_mul])) hδ1
      rw [hsum, mul_one] at c4
      have c5 := fun h => hn2 x₀ k ⟨c1, c2, c3, c4.trans hlogK, h⟩
      rw [imp_false, not_lt] at c5
      refine le_trans (le_of_eq ?_) c5
      rw [smoothTrace_diag, smoothTraceLeg_mat]
      congr 2
      rw [Finset.sum_eq_single x₀]
      · simp [smoothTraceLeg_wt, hWx]
      · intro x _ hx
        simp [smoothTraceLeg_wt, hWx, hx]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have h1 := trace_restrict_diag ((R.leg 1).dat ω (R.ret 2 - R.ret 1)) hsub hw0
      (Real.rpow_nonneg hKpos.le _) hdiag
    refine h1.trans ((mul_le_mul_of_nonneg_right hwS (Real.rpow_nonneg hKpos.le _)).trans
      (le_of_eq hpw))

end Assembly

/-- (32.7): the smooth trace at the second return. -/
theorem growth_trace (pr : GrowPar) (hpr : pr.OK) (C1 Rs Cbar A Adiam C0 : ℝ) (hC1 : 2 ≤ C1)
    (hRs : 2 ≤ Rs) (hA : 0 ≤ A) (hC0 : 1 ≤ C0) (D : ℝ) (hD : 0 < D) :
    ∃ ε cvol : ℝ, 0 < ε ∧ 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
      (Ng M : ℝ) (T : ℕ → ℝ) (sc : ℕ → Schedule) (Gs : ℕ → ℕ → Spatial.CellGrid l) (ell : ℕ)
      (m : ℕ → ℕ) (F : GridSpace (Site l) n Ωs → Finset (Site l))
      (w : GridSpace (Site l) n Ωs → Site l → ℝ),
      GrowthRun pr C1 Rs Cbar ε cvol AF N0 D R Ng M T sc ell → WarmMeas R F w →
      gridMeasure P {ω | GrowthGood pr R ω T (Real.log M) sc Gs ell ∧
        CandOK A Adiam (1 / (R.leg 0).γ) M T m ell (F ω) (w ω) ∧ Survives R ω T ell (F ω) ∧
        LocalFact C0 (Real.log M) R ω T ell (F ω) ∧
        ¬ TraceFact (1 / (R.leg 0).γ) R ω (F ω) (w ω)} ≤
        ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D)) := by
  classical
  obtain ⟨hq, hJ1, hAc, -, -, -, -, -, -, -, -, hC27, hcK⟩ := hpr
  have hgp : 0 < pr.gp.q ∧ pr.gp.q < 1 ∧ 1 ≤ pr.gp.J ∧ 1 ≤ pr.gp.Ac := by
    rw [hq]
    exact ⟨by norm_num, by norm_num, hJ1, hAc⟩
  obtain ⟨CV, hCV, AF0, H⟩ := trace_chain pr.gp hgp pr.aH
  obtain ⟨Cst, hCst⟩ : ∃ Cst, Cst = CV * pr.gp.J + 32 * pr.gp.J / (1 - pr.gp.q) ^ 2 + 1 :=
    ⟨_, rfl⟩
  have hCst1 : 1 ≤ Cst := by
    have h1 : 0 ≤ CV * pr.gp.J := by positivity
    have h2 : 0 ≤ 32 * pr.gp.J / (1 - pr.gp.q) ^ 2 := by positivity
    linarith
  obtain ⟨K₀, hK₀, hlarge⟩ := trace_large (Cbar := max Cbar 0) hcK hC27 (le_max_right _ _) hC0 hD
    hCst1
  refine ⟨1, min 1 (800 / K₀), one_pos, lt_min one_pos (by positivity), AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, H⟩ := H AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ R Ng M T sc Gs ell m F w hrun hwarm
  obtain ⟨⟨hOK, hRH, hTg, hrn, -, hmass⟩, hell, hs1, hs2, hsr, -, -, -, hTp, hpK⟩ := hrun
  obtain ⟨hL1, hML, hKM⟩ := hmass
  have hOK' := hOK
  obtain ⟨hmono, hk, hcom, -, -, -⟩ := hOK'
  have hγ0 : 0 < (R.leg 0).γ := (hRH 0).2.2.2.2.1.1
  have hKV : 1 / (R.leg 0).γ ≤ (l : ℝ) ^ 2 := (hRH 0).2.2.2.2.1.2.2.1
  obtain ⟨K, hKdef⟩ : ∃ K, K = 1 / (R.leg 0).γ := ⟨_, rfl⟩
  have hγK : (R.leg 0).γ = 1 / K := by rw [hKdef, one_div_one_div]
  rw [← hKdef] at hML hKM hpK hKV ⊢
  have hKpos : 0 < K := by rw [hKdef]; positivity
  set L := Real.log M with hL
  have hMpos : 0 < M := by
    by_contra hM
    rw [not_lt] at hM
    nlinarith
  have hML' : M = Real.exp L := (Real.exp_log hMpos).symm
  -- the times
  have hT1 : 2 ≤ T 1 := by nlinarith
  have hT1L : 2 * L ≤ T 1 := by nlinarith
  have hT12 : T 1 ≤ T 2 := by
    have := hsr 1 le_rfl (by omega)
    norm_num at this
    nlinarith
  have hT8 : ∀ j, 3 ≤ j → j ≤ ell → 8 ≤ T j := by
    intro j h3
    induction j, h3 using Nat.le_induction with
    | base =>
      intro _
      have h1 := hsr 1 le_rfl (by omega)
      have h2 := hsr 2 (by norm_num) (by omega)
      norm_num at h1 h2
      have h4 : 4 ≤ T 2 := by nlinarith
      nlinarith
    | succ j hj ih =>
      intro hj'
      have h1 := ih (by omega)
      have h2 := hsr j (by omega) (by omega)
      nlinarith
  have hp800 : 800 ≤ pVol l := by
    have := hT8 ell hell le_rfl
    linarith
  have hpK' : pVol l ≤ K := hpK.trans (mul_le_of_le_one_left hKpos.le (min_le_left _ _))
  have hKK₀ : K₀ ≤ K := by
    have h1 : 800 ≤ 800 / K₀ * K :=
      hp800.trans (hpK.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hKpos.le))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at h1
    linarith
  have hK1 : 1 ≤ K := hK₀.trans hKK₀
  rw [hML'] at hML
  obtain ⟨hQ, hC27K, haD, hcK40⟩ := hlarge K L hKK₀ hL1 hML
  obtain ⟨a, ha⟩ : ∃ a, a = K ^ (0.001 : ℝ) := ⟨_, rfl⟩
  rw [← ha] at hQ hC27K haD
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = max Cbar 0 * L := ⟨_, rfl⟩
  have hT2τ : T 2 ≤ τ := by
    rw [hτ]
    exact hs2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have hτ0 : 0 ≤ τ := by linarith
  rw [← hτ] at hQ
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Real.exp (C0 * (1 + √τ)) := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := by
    rw [hY]
    exact Real.one_le_exp (by positivity)
  rw [← hY] at hQ
  obtain ⟨hXΦ, hXd, hthΦ, hthd, hpw⟩ := trace_exponents hK1 ha hD haD hJ1 ⟨hgp.1.le, hgp.2.1⟩ hCV
    hCst hτ0 hY1 hQ hpK'
  have hl2 : 0 < (l : ℝ) ^ 2 := by linarith
  have hVp : (l : ℝ) ^ 2 = Real.exp (pVol l - 1) := by
    rw [pVol, add_sub_cancel_left, Real.exp_log hl2]
  have hret2 : R.ret 2 ≤ n := (hmono.monotone (by omega : 2 ≤ ell)).trans hrn
  have hg2 : gridTime (R.leg 0).g (R.ret 2) ≤ τ := by rw [← hTg 2]; exact hT2τ
  -- the sizes of the weights
  have hK11 : K ^ (1.1 : ℝ) ≤ K ^ 2 := by
    rw [← Real.rpow_natCast K 2]
    exact Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)
  have hK2V : K ^ 2 ≤ ((l : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ hKpos.le hKV 2
  have hδ := trace_delta hcK hKpos (by rw [← hML']; exact hKM) hT1L hcK40
  have hKδ : ∀ S : ℝ, S ≤ K ^ 2 → S * Real.exp (-(Real.exp (T 1) / 10)) ≤ 1 / 2 := fun S hS =>
    (mul_le_mul_of_nonneg_right hS (Real.exp_pos _).le).trans hδ
  -- the two families of events
  obtain ⟨hWF, hWS⟩ := trace_weight_measurable hwarm
  have hζ : ∀ k : Fin 4, ‖(![1, -1, Complex.I, -Complex.I] : Fin 4 → ℂ) k‖ ≤ 1 := fun k => by
    fin_cases k <;> simp
  have hEΦ := H l n Ωs P R Ng D smoothTrace_phi (smoothTrace_wF F w) (K ^ (1.1 : ℝ) * Y) 1
    (K ^ (1.3 : ℝ) / 4) (a * K ^ (1.1 : ℝ)) τ ((D + 2) * pVol l) hOK hRH
    hret2 trace_phi_fn hWF
    (fun ω x => (trace_weight_nonneg F w ω x).1) (by positivity) zero_le_one
    (hK1.trans hKV) hg2 (by rw [hγK]; exact hXΦ)
  have hEd := fun (x₀ : Site l) (k : Fin 4) => H l n Ωs P R Ng D
    (smoothTrace_diag ((![1, -1, Complex.I, -Complex.I] : Fin 4 → ℂ) k)) (smoothTrace_wS F x₀) Y K
    (K ^ (0.01 : ℝ) / 8) a τ ((D + 2) * pVol l) hOK hRH hret2
    (trace_diag_fn (hζ k)) (hWS x₀)
    (fun ω x => (trace_weight_nonneg F w ω x).2 x₀) (by linarith) hKpos.le hKV hg2
    (by rw [hγK]; exact hXd)
  refine (measure_mono (t := _ ∪ ⋃ x₀ : Site l, ⋃ k : Fin 4, _) fun ω hω => ?_).trans
    ((measure_union_le _ _).trans ((add_le_add hEΦ ((measure_iUnion_fintype_le _ _).trans
      (Finset.sum_le_sum fun x₀ _ => (measure_iUnion_fintype_le _ _).trans
        (Finset.sum_le_sum fun k _ => hEd x₀ k)))).trans ?_))
  swap
  · have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
      simp [Site, ZMod.card, Fintype.card_prod, sq]
    have hE0 := (Real.exp_pos (-((D + 2) * pVol l))).le
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_nsmul, ← ENNReal.ofReal_nsmul, ← ENNReal.ofReal_add (by positivity)
        (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (trace_union hVp hp800 hD))
    rw [nsmul_eq_mul, nsmul_eq_mul, hcard]
    push_cast
    ring
  -- off the events the trace bounds hold
  obtain ⟨hgood, hcand, hsurv, hloc, hbad⟩ := hω
  by_contra hno
  rw [Set.mem_union, not_or] at hno
  refine hbad (trace_fact (Y := Y) (K := K) (a := a) hOK hRH hell hgood hcand hsurv hloc
    (by linarith) (by linarith) (hT12.trans hT2τ) hT2τ hY hK1
    (hK11.trans hK2V) (hKδ _ hK11) ((one_le_pow₀ hK1).trans hK2V) (hKδ _ ?_)
    (by linarith) ?_ hζ hthΦ hthd hpw hno.1 fun x₀ k h => ?_)
  · exact one_le_pow₀ hK1
  · rw [← hKdef]
    exact hC27K
  · exact hno.2 (Set.mem_iUnion.2 ⟨x₀, Set.mem_iUnion.2 ⟨k, h⟩⟩)

end Anderson2D.Growth
