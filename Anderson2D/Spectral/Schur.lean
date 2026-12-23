module

public import Anderson2D.Statement.Plane
public import Anderson2D.Statement.Fractional
public import Anderson2D.Spectral.Measurable
public import Anderson2D.Count.LargeState
public import Anderson2D.Count.Fraction
public import Anderson2D.Count.SmallState
public import Anderson2D.Native.Interval1
public import Anderson2D.PathWarm.Defs

/-!
# The Schur function at one site

The Schur vector and function of one site through the adjugate, §3 [sec:spectral].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal
open Anderson2D.Native Anderson2D.Sharp Anderson2D.Flow Anderson2D.Spatial Anderson2D.Boundary

noncomputable section

namespace Anderson2D

variable {l : ℕ} [NeZero l]

/-- The vector `T` of §3 [sec:spectral] at the site `x`: `T_x = 1`, `T_y = -((H^{(x)} -
e)⁻¹h_x)_y`, written with the adjugate column of the pencil, which does not contain the potential
at `x`. -/
def schurVec (M : ℝ) (x : Site l) (ω : Site l → ℝ) (e : ℝ) (y : Site l) : ℂ :=
  (pencil M e ω).adjugate y x / (pencil M e ω).adjugate x x

/-- The function `k_x(e)` of §3 [sec:spectral] at real `e`: `1/G_xx(e) = t_x - k_x(e)`. -/
def schurRoot (M : ℝ) (x : Site l) (ω : Site l → ℝ) (e : ℝ) : ℝ :=
  ω x / Real.sqrt M - ((pencil M e ω).det / (pencil M e ω).adjugate x x).re

/-! ### Algebra of the pencil -/

/-- The pencil `H - e` of §3 [sec:spectral] is Hermitian at real `e`. -/
private theorem schur_pencil_isHermitian (M e : ℝ) (ω : Site l → ℝ) :
    (pencil M e ω).IsHermitian :=
  (hamiltonian_isHermitian M ω).sub (Matrix.isHermitian_one.smul (Complex.conj_ofReal e))

/-- The ratio `det (H - e) / adj (H - e)_xx` is real. -/
private theorem schur_ratio_re (M e : ℝ) (x : Site l) (ω : Site l → ℝ) :
    ((((pencil M e ω).det / (pencil M e ω).adjugate x x).re : ℝ) : ℂ) =
      (pencil M e ω).det / (pencil M e ω).adjugate x x := by
  have hA := schur_pencil_isHermitian M e ω
  have hdet : star (pencil M e ω).det = (pencil M e ω).det := by
    rw [← Matrix.det_conjTranspose, hA.eq]
  have hadj : (pencil M e ω).adjugate.IsHermitian :=
    (Matrix.adjugate_conjTranspose (pencil M e ω)).trans (by rw [hA.eq])
  refine Complex.conj_eq_iff_re.mp ?_
  change star ((pencil M e ω).det / (pencil M e ω).adjugate x x) = _
  rw [star_div₀, hdet, hadj.apply x x]

/-- `(H - e) T = (det (H - e) / adj (H - e)_xx) δ_x`; both sides vanish if the adjugate entry
does. -/
private theorem schur_pencil_mulVec (M e : ℝ) (x : Site l) (ω : Site l → ℝ) :
    pencil M e ω *ᵥ schurVec M x ω e =
      Pi.single x ((pencil M e ω).det / (pencil M e ω).adjugate x x) := by
  have hT : schurVec M x ω e =
      ((pencil M e ω).adjugate x x)⁻¹ • fun y => (pencil M e ω).adjugate y x := by
    funext y
    simp [schurVec, div_eq_inv_mul]
  have hcol : pencil M e ω *ᵥ (fun y => (pencil M e ω).adjugate y x) =
      Pi.single x (pencil M e ω).det := by
    funext i
    have h := congrFun (congrFun (Matrix.mul_adjugate (pencil M e ω)) i) x
    rw [Matrix.mul_apply] at h
    simp only [Matrix.mulVec, dotProduct]
    rw [h]
    simp [Matrix.smul_apply, Matrix.one_apply, Pi.single_apply]
  rw [hT, Matrix.mulVec_smul, hcol]
  funext i
  simp [Pi.single_apply, div_eq_inv_mul]

/-- `T_x = 1` off the deleted spectrum. -/
private theorem schur_vec_self {M e : ℝ} {x : Site l} {ω : Site l → ℝ}
    (hd : (pencil M e ω).adjugate x x ≠ 0) : schurVec M x ω e x = 1 :=
  div_self hd

/-! ### The statements of one site -/

/-- `T` and the determinant of the deletion do not depend on the potential at `x`; off the deleted
spectrum the same holds for `k_x`. -/
theorem schurVec_update (M : ℝ) (x : Site l) (ω : Site l → ℝ) (e s : ℝ) :
    (∀ y, schurVec M x (Function.update ω x s) e y = schurVec M x ω e y) ∧
      ((pencil M e ω).adjugate x x ≠ 0 →
        schurRoot M x (Function.update ω x s) e = schurRoot M x ω e) ∧
      (pencil M e (Function.update ω x s)).adjugate x x = (pencil M e ω).adjugate x x := by
  have hne : ∀ i k, i ≠ x → pencil M e (Function.update ω x s) i k = pencil M e ω i k := by
    intro i k hi
    simp [pencil, hamiltonian, Matrix.diagonal_apply, Function.update_of_ne hi]
  have hrow : ∀ r : Site l → ℂ,
      (pencil M e (Function.update ω x s)).updateRow x r = (pencil M e ω).updateRow x r := by
    intro r
    ext i k
    rcases eq_or_ne i x with rfl | hi
    · simp
    · rw [Matrix.updateRow_ne hi, Matrix.updateRow_ne hi, hne i k hi]
  have hadj : ∀ y, (pencil M e (Function.update ω x s)).adjugate y x =
      (pencil M e ω).adjugate y x := fun y => by
    rw [Matrix.adjugate_apply, Matrix.adjugate_apply, hrow]
  refine ⟨fun y => by simp only [schurVec, hadj], fun hd => ?_, hadj x⟩
  set c : ℝ := s / Real.sqrt M - ω x / Real.sqrt M with hc
  have hA : pencil M e (Function.update ω x s) =
      (pencil M e ω).updateRow x (pencil M e ω x + (c : ℂ) • Pi.single x 1) := by
    ext i k
    rcases eq_or_ne i x with rfl | hi
    · rw [Matrix.updateRow_self]
      rcases eq_or_ne k i with rfl | hk
      · simp [pencil, hamiltonian, hc]
        ring
      · simp [pencil, hamiltonian, hk.symm]
    · rw [Matrix.updateRow_ne hi, hne i k hi]
  have hdet : (pencil M e (Function.update ω x s)).det =
      (pencil M e ω).det + (c : ℂ) * (pencil M e ω).adjugate x x := by
    rw [hA, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self,
      ← Matrix.adjugate_apply]
  have hratio : (pencil M e (Function.update ω x s)).det /
        (pencil M e (Function.update ω x s)).adjugate x x =
      (pencil M e ω).det / (pencil M e ω).adjugate x x + (c : ℂ) := by
    rw [hdet, hadj x, add_div, mul_div_cancel_right₀ _ hd]
  simp only [schurRoot, hratio, Function.update_self, Complex.add_re, Complex.ofReal_re, hc]
  ring

/-- `G_yx = T_y G_xx` with `G_xx = 1/(t_x - k_x)`, off the deleted spectrum. -/
theorem schurVec_green (M : ℝ) (x y : Site l) (ω : Site l → ℝ) (e : ℝ)
    (hd : (pencil M e ω).adjugate x x ≠ 0) (hk : ω x / Real.sqrt M ≠ schurRoot M x ω e) :
    IsUnit (pencil M e ω).det ∧ (pencil M e ω)⁻¹ y x =
      schurVec M x ω e y / ((ω x / Real.sqrt M - schurRoot M x ω e : ℝ) : ℂ) := by
  have hdet : (pencil M e ω).det ≠ 0 := by
    intro h
    exact hk (by simp [schurRoot, h])
  have hsub : ω x / Real.sqrt M - schurRoot M x ω e =
      ((pencil M e ω).det / (pencil M e ω).adjugate x x).re := by
    simp [schurRoot]
  refine ⟨isUnit_iff_ne_zero.mpr hdet, ?_⟩
  rw [hsub, schur_ratio_re, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
    schurVec]
  field_simp

/-- `k_x' = ‖T‖²` off the deleted spectrum. -/
theorem schurRoot_hasDerivAt (M : ℝ) (x : Site l) (ω : Site l → ℝ) (e : ℝ)
    (hd : (pencil M e ω).adjugate x x ≠ 0) :
    HasDerivAt (schurRoot M x ω) (∑ y, ‖schurVec M x ω e y‖ ^ 2) e := by
  have hP : Continuous fun e' : ℝ => pencil M e' ω :=
    continuous_const.sub (Complex.continuous_ofReal.smul continuous_const)
  have hadj : ∀ i j, Continuous fun e' : ℝ => (pencil M e' ω).adjugate i j :=
    fun i j => hP.matrix_adjugate.matrix_elem i j
  have hne : ∀ᶠ e' in nhds e, (pencil M e' ω).adjugate x x ≠ 0 :=
    (hadj x x).continuousAt.eventually_ne hd
  -- the pairing of the two vectors at `e` and `e'`
  set S : ℝ → ℂ := fun e' => star (schurVec M x ω e) ⬝ᵥ schurVec M x ω e' with hS
  have hlim : Tendsto (fun e' => (S e').re) (nhds e) (nhds (∑ y, ‖schurVec M x ω e y‖ ^ 2)) := by
    have hval : (S e).re = ∑ y, ‖schurVec M x ω e y‖ ^ 2 := by
      simp only [hS, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Pi.star_apply, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [← hval]
    refine (Complex.continuous_re.tendsto _).comp ?_
    simp only [hS, dotProduct]
    refine tendsto_finsetSum _ fun y _ => Tendsto.const_mul _ ?_
    exact (hadj y x).continuousAt.div (hadj x x).continuousAt hd
  -- the ratio `det / adj_xx` at `e'` through the pairing
  have hg : ∀ e', (pencil M e' ω).adjugate x x ≠ 0 →
      (pencil M e' ω).det / (pencil M e' ω).adjugate x x =
        (pencil M e ω).det / (pencil M e ω).adjugate x x - ((e' - e : ℝ) : ℂ) * S e' := by
    intro e' he'
    have hsplit : pencil M e' ω = pencil M e ω - ((e' - e : ℝ) : ℂ) • 1 := by
      simp only [pencil, Complex.ofReal_sub, sub_smul]
      abel
    have h1 : star (schurVec M x ω e) ⬝ᵥ (pencil M e' ω *ᵥ schurVec M x ω e') =
        (pencil M e' ω).det / (pencil M e' ω).adjugate x x := by
      rw [schur_pencil_mulVec, dotProduct_single, Pi.star_apply, schur_vec_self hd, star_one,
        one_mul]
    have h2 : star (schurVec M x ω e) ⬝ᵥ (pencil M e ω *ᵥ schurVec M x ω e') =
        (pencil M e ω).det / (pencil M e ω).adjugate x x := by
      have hvec : star (schurVec M x ω e) ᵥ* pencil M e ω =
          star (pencil M e ω *ᵥ schurVec M x ω e) := by
        rw [Matrix.star_mulVec, (schur_pencil_isHermitian M e ω).eq]
      rw [Matrix.dotProduct_mulVec, hvec, schur_pencil_mulVec, ← Pi.single_star,
        single_dotProduct, schur_vec_self he', mul_one, ← schur_ratio_re]
      exact Complex.conj_ofReal _
    rw [← h1, ← h2, hsplit, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds hne, self_mem_nhdsWithin] with e' he' hee'
  have h0 : e' - e ≠ 0 := sub_ne_zero.mpr hee'
  have hroot : schurRoot M x ω e' - schurRoot M x ω e = (e' - e) * (S e').re := by
    simp only [schurRoot, hg e' he', Complex.sub_re, Complex.re_ofReal_mul]
    ring
  rw [slope_def_field, hroot, mul_div_cancel_left₀ _ h0]

/-! ### Simple frames -/

/-- A column of a simple frame is an eigenvector: `(H - v_j) U_{·j} = 0`. -/
private theorem schur_pencil_mulVec_col {M : ℝ} {ω v : Site l → ℝ}
    {U : Matrix (Site l) (Site l) ℂ} (hU : simpleFrame M ω v U) (j : Site l) :
    (pencil M (v j) ω *ᵥ fun y => U y j) = 0 := by
  funext y
  have h : ∑ i, hamiltonian M ω y i * U i j = U y j * (v j : ℂ) := by
    have h0 := congrFun (congrFun hU.2.2 y) j
    rwa [Matrix.mul_diagonal, Matrix.mul_apply] at h0
  change (∑ i, pencil M (v j) ω y i * U i j) = 0
  simp only [pencil, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, sub_mul,
    Finset.sum_sub_distrib, h]
  simp [mul_comm]

/-- The eigenspace at `v_j` of a simple frame is the line of the column `j`. -/
private theorem schur_kernel_eq_smul {M : ℝ} {ω v : Site l → ℝ}
    {U : Matrix (Site l) (Site l) ℂ} (hU : simpleFrame M ω v U) (j : Site l)
    {w : Site l → ℂ} (hw : pencil M (v j) ω *ᵥ w = 0) :
    ∃ c : ℂ, w = c • fun y => U y j := by
  have hUU : U * U.conjTranspose = 1 := mul_eq_one_comm.mp hU.2.1
  set a : Site l → ℂ := U.conjTranspose *ᵥ w with ha
  have hwa : w = U *ᵥ a := by rw [ha, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  have hHw : hamiltonian M ω *ᵥ w = (v j : ℂ) • w := by
    rwa [pencil, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw
  have hD : Matrix.diagonal (fun k => (v k : ℂ)) *ᵥ a = (v j : ℂ) • a := by
    have h1 : U *ᵥ (Matrix.diagonal (fun k => (v k : ℂ)) *ᵥ a) = U *ᵥ ((v j : ℂ) • a) := by
      rw [Matrix.mulVec_mulVec, ← hU.2.2, ← Matrix.mulVec_mulVec, ← hwa, hHw, Matrix.mulVec_smul,
        ← hwa]
    have h2 := congrArg (U.conjTranspose *ᵥ ·) h1
    simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hU.2.1, Matrix.one_mul,
      Matrix.one_mulVec] using h2
  have ha0 : ∀ k, k ≠ j → a k = 0 := by
    intro k hk
    have h := congrFun hD k
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h
    have h' : ((v k : ℂ) - (v j : ℂ)) * a k = 0 := by rw [sub_mul, h, sub_self]
    refine (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr fun hc => hk (hU.1 ?_))
    exact_mod_cast hc
  have haj : a = Pi.single j (a j) := by
    funext k
    rcases eq_or_ne k j with rfl | hk
    · simp
    · rw [Pi.single_eq_of_ne hk, ha0 k hk]
  refine ⟨a j, ?_⟩
  funext y
  conv_lhs => rw [hwa, haj]
  rw [Matrix.mulVec_single, Pi.smul_apply, Pi.smul_apply, op_smul_eq_smul, Matrix.col_apply]

/-- A column of a simple frame has unit square norm. -/
private theorem schur_col_normSq {M : ℝ} {ω v : Site l → ℝ} {U : Matrix (Site l) (Site l) ℂ}
    (hU : simpleFrame M ω v U) (j : Site l) : ∑ y, ‖U y j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun hU.2.1 j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h' : ((∑ y, ‖U y j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]
    push_cast
    exact Finset.sum_congr rfl fun y _ => (Complex.conj_mul' _).symm
  exact_mod_cast h'

/-- An eigenvalue off the deleted spectrum is a root of `t_x = k_x`, with eigenvector `T/‖T‖`. -/
theorem schurVec_atom {M : ℝ} {ω v : Site l → ℝ} {U : Matrix (Site l) (Site l) ℂ}
    (hU : simpleFrame M ω v U) (x y j : Site l) (hd : (pencil M (v j) ω).adjugate x x ≠ 0) :
    ω x / Real.sqrt M = schurRoot M x ω (v j) ∧
      ‖atomEntry U x y j‖ =
        ‖schurVec M x ω (v j) y‖ / ∑ y', ‖schurVec M x ω (v j) y'‖ ^ 2 := by
  have hcol0 : (fun y => U y j) ≠ 0 := by
    intro h
    have h1 := schur_col_normSq hU j
    simp [fun y => show U y j = 0 from congrFun h y] at h1
  have hdet : (pencil M (v j) ω).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hcol0, schur_pencil_mulVec_col hU j⟩
  refine ⟨by simp [schurRoot, hdet], ?_⟩
  have hker : pencil M (v j) ω *ᵥ schurVec M x ω (v j) = 0 := by
    rw [schur_pencil_mulVec, hdet, zero_div, Pi.single_zero]
  obtain ⟨c, hc⟩ := schur_kernel_eq_smul hU j hker
  have hcx : c * U x j = 1 := by
    rw [← schur_vec_self hd, hc, Pi.smul_apply, smul_eq_mul]
  have hnx : ‖c‖ * ‖U x j‖ = 1 := by rw [← norm_mul, hcx, norm_one]
  have hc0 : ‖c‖ ≠ 0 := left_ne_zero_of_mul_eq_one hnx
  have hT : ∀ y', ‖schurVec M x ω (v j) y'‖ = ‖c‖ * ‖U y' j‖ := by
    intro y'
    rw [hc, Pi.smul_apply, smul_eq_mul, norm_mul]
  have hsum : ∑ y', ‖schurVec M x ω (v j) y'‖ ^ 2 = ‖c‖ ^ 2 := by
    simp only [hT, mul_pow, ← Finset.mul_sum, schur_col_normSq hU j, mul_one]
  rw [atomEntry, norm_mul, norm_star, hsum, hT]
  field_simp
  linear_combination ‖U y j‖ * hnx

/-- For a simple frame an eigenvalue visible at `x` does not belong to the deleted spectrum. -/
theorem schurVec_visible {M : ℝ} {ω v : Site l → ℝ} {U : Matrix (Site l) (Site l) ℂ}
    (hU : simpleFrame M ω v U) {x j : Site l} (hx : U x j ≠ 0) :
    (pencil M (v j) ω).adjugate x x ≠ 0 := by
  intro hd
  rw [Matrix.adjugate_apply] at hd
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hwx : w x = 0 := by
    have h := congrFun hw x
    change (pencil M (v j) ω).updateRow x (Pi.single x 1) x ⬝ᵥ w = 0 at h
    rwa [Matrix.updateRow_self, single_dotProduct, one_mul] at h
  -- `w` solves the equation off `x`, so `(H - v_j) w` is supported at `x`
  set c : ℂ := (pencil M (v j) ω *ᵥ w) x with hc
  have hPw : pencil M (v j) ω *ᵥ w = Pi.single x c := by
    funext i
    rcases eq_or_ne i x with rfl | hi
    · simp [hc]
    · have h := congrFun hw i
      change (pencil M (v j) ω).updateRow x (Pi.single x 1) i ⬝ᵥ w = 0 at h
      rw [Matrix.updateRow_ne hi] at h
      rw [Pi.single_eq_of_ne hi]
      exact h
  have hc0 : c = 0 := by
    have hvec : (star fun y => U y j) ᵥ* pencil M (v j) ω =
        star (pencil M (v j) ω *ᵥ fun y => U y j) := by
      rw [Matrix.star_mulVec, (schur_pencil_isHermitian M (v j) ω).eq]
    have h : (star fun y => U y j) ⬝ᵥ (pencil M (v j) ω *ᵥ w) = 0 := by
      rw [Matrix.dotProduct_mulVec, hvec, schur_pencil_mulVec_col hU j, star_zero,
        zero_dotProduct]
    rw [hPw, dotProduct_single] at h
    exact (mul_eq_zero.mp h).resolve_left (star_ne_zero.mpr hx)
  rw [hc0, Pi.single_zero] at hPw
  obtain ⟨a, ha⟩ := schur_kernel_eq_smul hU j hPw
  have ha0 : a = 0 := by
    have h := congrFun ha x
    rw [hwx, Pi.smul_apply, smul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_right hx
  exact hw0 (by rw [ha, ha0, zero_smul])

end Anderson2D
