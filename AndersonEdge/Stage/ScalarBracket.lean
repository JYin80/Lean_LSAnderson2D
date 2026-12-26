module

public import AndersonEdge.Warm.CleanDrift
public import Anderson2D.Stage.PassDiagNode
public import Anderson2D.Stage.StepTestBound

/-!
# The bracket of the form test at the edge (§17.3)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.CommonJump Anderson2D.Stage Anderson2D.Fourier

noncomputable section

namespace AndersonEdge

/-! ### Forms of a state -/

section Helpers

variable {l : ℕ} [NeZero l]

/-- `f·((tX)f) = t f·Xf`. -/
private theorem scalarBracket_smul (t : ℝ) (X : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ) :
    f ⬝ᵥ ((t • X) *ᵥ f) = t * (f ⬝ᵥ (X *ᵥ f)) := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- `f·(SAS)f = (Sf)·A(Sf)` for symmetric `S`. -/
private theorem scalarBracket_sandwich (S A : Matrix (Site l) (Site l) ℝ) (hS : Sᵀ = S)
    (f : Site l → ℝ) : f ⬝ᵥ ((S * A * S) *ᵥ f) = (S *ᵥ f) ⬝ᵥ (A *ᵥ (S *ᵥ f)) := by
  have h := stb_dot_conj S A f
  rwa [hS] at h

/-- `f·(∑_j S_jAS_j)f = ∑_j (S_jf)·A(S_jf)` for symmetric `S_j`. -/
private theorem scalarBracket_sum (S : Site l → Matrix (Site l) (Site l) ℝ)
    (A : Matrix (Site l) (Site l) ℝ) (hS : ∀ j, (S j)ᵀ = S j) (f : Site l → ℝ) :
    f ⬝ᵥ ((∑ j, S j * A * S j) *ᵥ f) = ∑ j, (S j *ᵥ f) ⬝ᵥ (A *ᵥ (S j *ᵥ f)) := by
  rw [sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun j _ => scalarBracket_sandwich _ _ (hS j) f

private theorem scalarBracket_re_sq (z : ℂ) : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm z) 2

/-- The variance of a real test at `x` as a sum of real squares. -/
private theorem scalarBracket_var (d : RespData l) (f : Site l → ℝ) (x : Site l) :
    d.varAt (fun i => (f i : ℂ)) x = ∑ a, d.P x a * (f a - f x) ^ 2 := by
  simp only [RespData.varAt]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `V_x(f) ≥ 0` at a positive solution. -/
private theorem scalarBracket_var_nonneg {d : RespData l} (hd : RootState d) (f : Site l → ℝ)
    (x : Site l) : 0 ≤ d.varAt (fun i => (f i : ℂ)) x := by
  rw [scalarBracket_var]
  exact Finset.sum_nonneg fun a _ => mul_nonneg ((field_markov d hd).1 x a) (sq_nonneg _)

/-- `V_x(v) ≤ 4` for a test `|v| ≤ 1` at a positive solution. -/
private theorem scalarBracket_var_le {d : RespData l} (hd : RootState d) (v : Site l → ℝ)
    (hv : ∀ x, |v x| ≤ 1) (x : Site l) : d.varAt (fun i => (v i : ℂ)) x ≤ 4 := by
  obtain ⟨hP, hP1, -⟩ := field_markov d hd
  rw [scalarBracket_var]
  calc ∑ a, d.P x a * (v a - v x) ^ 2 ≤ ∑ a, d.P x a * 4 := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hP x a)
        have h1 := abs_le.mp (hv a)
        have h2 := abs_le.mp (hv x)
        nlinarith
    _ = 4 := by rw [← Finset.sum_mul, hP1, one_mul]

/-- `T_xz = c_xP_xz` at positive masses. -/
private theorem scalarBracket_T {d : RespData l} (hd : RootState d) (x z : Site l) :
    d.T0 x z = d.mass x * d.P x z := by
  obtain ⟨-, -, -, -, hc, -⟩ := field_markov d hd
  have h0 := hd.2.1.ne'
  have h1 := (hc x).ne'
  have h2 := (hc z).ne'
  simp only [RespData.T0, RespData.P, RespData.D]
  field_simp

/-- At a positive solution `𝓛` is symmetric and vanishes on constants. -/
private theorem scalarBracket_lap {d : RespData l} (hd : RootState d) :
    d.Lapᵀ = d.Lap ∧ d.Lap * constProj = 0 := by
  obtain ⟨-, hrow, hrev, -⟩ := field_markov d hd
  have hTs : ∀ x z, d.T0 z x = d.T0 x z := fun x z => by
    rw [scalarBracket_T hd, scalarBracket_T hd, hrev x z]
  have hTr : ∀ x, ∑ z, d.T0 x z = d.mass x := fun x => by
    simp only [scalarBracket_T hd, ← Finset.mul_sum, hrow, mul_one]
  refine ⟨?_, ?_⟩
  · ext x z
    by_cases h : x = z
    · rw [h, transpose_apply]
    · simp [RespData.Lap, hTs x z, h, Ne.symm h]
  · ext x z
    simp only [Matrix.mul_apply, constProj, of_apply, ← Finset.sum_mul, Matrix.zero_apply,
      RespData.Lap, Matrix.sub_apply, Finset.sum_sub_distrib, diagonal_apply, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, hTr, sub_self, zero_mul]

/-- `∑_x c_xV_x(f) = 2 f·𝓛f` at a positive solution. -/
private theorem scalarBracket_varsum {d : RespData l} (hd : RootState d) (f : Site l → ℝ) :
    ∑ x, d.mass x * d.varAt (fun i => (f i : ℂ)) x = 2 * (f ⬝ᵥ (d.Lap *ᵥ f)) := by
  obtain ⟨-, hrow, hrev, -⟩ := field_markov d hd
  have hTs : ∀ x z, d.T0 z x = d.T0 x z := fun x z => by
    rw [scalarBracket_T hd, scalarBracket_T hd, hrev x z]
  have hTr : ∀ x, ∑ z, d.T0 x z = d.mass x := fun x => by
    simp only [scalarBracket_T hd, ← Finset.mul_sum, hrow, mul_one]
  have hL : f ⬝ᵥ (d.Lap *ᵥ f) = (∑ x, d.mass x * f x ^ 2) - ∑ x, ∑ a, d.T0 x a * f x * f a := by
    have e1 : f ⬝ᵥ (diagonal d.mass *ᵥ f) = ∑ x, d.mass x * f x ^ 2 :=
      Finset.sum_congr rfl fun x _ => by rw [mulVec_diagonal]; ring
    have e2 : f ⬝ᵥ ((of fun x z => d.T0 x z) *ᵥ f) = ∑ x, ∑ a, d.T0 x a * f x * f a := by
      simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => by ring
    rw [← e1, ← e2, ← dotProduct_sub, ← sub_mulVec]
    rfl
  have e0 : ∑ x, d.mass x * d.varAt (fun i => (f i : ℂ)) x =
      ∑ x, ∑ a, (d.T0 x a * f a ^ 2 + d.T0 x a * f x ^ 2 - 2 * (d.T0 x a * f x * f a)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [scalarBracket_var, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [scalarBracket_T hd]; ring
  have e2 : ∑ x, ∑ a, d.T0 x a * f a ^ 2 = ∑ x, d.mass x * f x ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hTr a, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [hTs]
  have e3 : ∑ x, ∑ a, d.T0 x a * f x ^ 2 = ∑ x, d.mass x * f x ^ 2 :=
    Finset.sum_congr rfl fun x _ => by rw [← hTr x, Finset.sum_mul]
  rw [e0, hL]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, e2, e3]
  ring

/-- The two clauses of the row estimate for the noise `N_j` at a positive solution with masses
`≤ M`: `∑_j‖N_jf‖² ≤ 2MK₁ f·𝓛f`, and `∑_j|(N_jf)^(ξ)|² ≤ 16K₂ f·𝓛f` at every frequency. -/
private theorem scalarBracket_clauses {d : RespData l} (hd : RootState d)
    (N : Site l → Matrix (Site l) (Site l) ℂ) (M K₁ K₂ : ℝ) (hM : ∀ x, d.mass x ≤ M)
    (hK₂ : 0 ≤ K₂)
    (h1 : ∀ (f : Site l → ℝ) (x : Site l),
      ∑ j, ‖(N j *ᵥ fun i => (f i : ℂ)) x / (d.mass x : ℂ)‖ ^ 2 ≤
        K₁ * d.varAt (fun i => (f i : ℂ)) x)
    (h2 : ∀ f h : Site l → ℝ,
      ∑ j, ‖(fun i => (f i : ℂ)) ⬝ᵥ (N j *ᵥ fun i => (h i : ℂ))‖ ^ 2 ≤
        K₂ * ∑ x, d.mass x * d.varAt (fun i => (f i : ℂ)) x * d.varAt (fun i => (h i : ℂ)) x)
    (f : Site l → ℝ) :
    (∑ j, ∑ x, ((N j).map Complex.re *ᵥ f) x ^ 2) ≤ 2 * M * K₁ * (f ⬝ᵥ (d.Lap *ᵥ f)) ∧
      ∀ k : Site l, (∑ j, ‖∑ x, (((N j).map Complex.re *ᵥ f) x : ℂ) * phase l k x‖ ^ 2) ≤
        16 * K₂ * (f ⬝ᵥ (d.Lap *ᵥ f)) := by
  obtain ⟨-, -, -, -, hc, -⟩ := field_markov d hd
  have hvs := scalarBracket_varsum hd f
  have hgre : ∀ j x, ((N j).map Complex.re *ᵥ f) x = ((N j *ᵥ fun i => (f i : ℂ)) x).re :=
    fun j x => by
      simp only [mulVec, dotProduct, Matrix.map_apply, Complex.re_sum, Complex.re_mul_ofReal]
  refine ⟨?_, fun k => ?_⟩
  · have hx : ∀ x, ∑ j, ((N j).map Complex.re *ᵥ f) x ^ 2 ≤
        M * K₁ * (d.mass x * d.varAt (fun i => (f i : ℂ)) x) := fun x => by
      have hcx := hc x
      have hK := h1 f x
      have hKV : 0 ≤ K₁ * d.varAt (fun i => (f i : ℂ)) x :=
        (Finset.sum_nonneg fun j _ => sq_nonneg _).trans hK
      calc ∑ j, ((N j).map Complex.re *ᵥ f) x ^ 2 ≤
            ∑ j, d.mass x ^ 2 * ‖(N j *ᵥ fun i => (f i : ℂ)) x / (d.mass x : ℂ)‖ ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [hgre]
            refine (scalarBracket_re_sq _).trans (le_of_eq ?_)
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hcx.le, div_pow]
            field_simp
        _ ≤ d.mass x ^ 2 * (K₁ * d.varAt (fun i => (f i : ℂ)) x) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left hK (sq_nonneg _)
        _ = d.mass x * (d.mass x * (K₁ * d.varAt (fun i => (f i : ℂ)) x)) := by ring
        _ ≤ M * (d.mass x * (K₁ * d.varAt (fun i => (f i : ℂ)) x)) :=
            mul_le_mul_of_nonneg_right (hM x) (mul_nonneg hcx.le hKV)
        _ = _ := by ring
    calc _ = ∑ x, ∑ j, ((N j).map Complex.re *ᵥ f) x ^ 2 := Finset.sum_comm
      _ ≤ ∑ x, M * K₁ * (d.mass x * d.varAt (fun i => (f i : ℂ)) x) :=
          Finset.sum_le_sum fun x _ => hx x
      _ = _ := by rw [← Finset.mul_sum, hvs]; ring
  · have hpair : ∀ v : Site l → ℝ, (∀ x, |v x| ≤ 1) →
        ∑ j, (∑ x, ((N j).map Complex.re *ᵥ f) x * v x) ^ 2 ≤
          8 * K₂ * (f ⬝ᵥ (d.Lap *ᵥ f)) := fun v hv => by
      have e : ∀ j, ∑ x, ((N j).map Complex.re *ᵥ f) x * v x =
          ((fun i => (v i : ℂ)) ⬝ᵥ (N j *ᵥ fun i => (f i : ℂ))).re := fun j => by
        simp only [dotProduct, Complex.re_sum, Complex.re_ofReal_mul, hgre]
        exact Finset.sum_congr rfl fun x _ => mul_comm _ _
      calc ∑ j, (∑ x, ((N j).map Complex.re *ᵥ f) x * v x) ^ 2 ≤
            ∑ j, ‖(fun i => (v i : ℂ)) ⬝ᵥ (N j *ᵥ fun i => (f i : ℂ))‖ ^ 2 :=
            Finset.sum_le_sum fun j _ => by rw [e]; exact scalarBracket_re_sq _
        _ ≤ K₂ * ∑ x, d.mass x * d.varAt (fun i => (v i : ℂ)) x *
            d.varAt (fun i => (f i : ℂ)) x := h2 v f
        _ ≤ K₂ * ∑ x, 4 * (d.mass x * d.varAt (fun i => (f i : ℂ)) x) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) hK₂
            have h3 := scalarBracket_var_le hd v hv x
            have h4 := mul_nonneg (hc x).le (scalarBracket_var_nonneg hd f x)
            have h5 := mul_le_mul_of_nonneg_right h3 h4
            linarith
        _ = _ := by rw [← Finset.mul_sum, hvs]; ring
    have hph : ∀ x, ‖phase l k x‖ = 1 := fun x => by simp [phase, ZMod.stdAddChar_apply]
    have hR := hpair (fun x => (phase l k x).re) fun x =>
      (Complex.abs_re_le_norm _).trans (hph x).le
    have hI := hpair (fun x => (phase l k x).im) fun x =>
      (Complex.abs_im_le_norm _).trans (hph x).le
    have e : ∀ j, ‖∑ x, (((N j).map Complex.re *ᵥ f) x : ℂ) * phase l k x‖ ^ 2 =
        (∑ x, ((N j).map Complex.re *ᵥ f) x * (phase l k x).re) ^ 2 +
        (∑ x, ((N j).map Complex.re *ᵥ f) x * (phase l k x).im) ^ 2 := fun j => by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      ring
    simp only [e, Finset.sum_add_distrib]
    linarith

/-- For symmetric `L` with `LΠ = 0`: `K = L⁻¹` on `Π₀` is symmetric, and `f·(KLK)f` is `f·Kf` or
`0`. -/
private theorem scalarBracket_KLK {L : Matrix (Site l) (Site l) ℝ} (hT : Lᵀ = L)
    (hLP : L * constProj = 0) :
    (offConstInv L)ᵀ = offConstInv L ∧
      (offConstInv L * L * offConstInv L = offConstInv L ∨
        offConstInv L * L * offConstInv L = 0) := by
  have hPT := (stb_proj (l := l)).2.1
  by_cases h : IsUnit (L + constProj).det
  · obtain ⟨hKP, -, hKL, hKT⟩ := stb_K hT hLP h
    exact ⟨hKT, Or.inl (by rw [hKL, offConst, Matrix.sub_mul, Matrix.one_mul, stb_PX hKT hKP,
      sub_zero])⟩
  · have e : offConstInv L = -constProj := by
      rw [offConstInv, nonsing_inv_apply_not_isUnit _ h, zero_sub]
    refine ⟨by rw [e, transpose_neg, hPT], Or.inr ?_⟩
    rw [e, Matrix.neg_mul, stb_PX hT hLP, neg_zero, Matrix.zero_mul]

/-- `J₀ ≥ 0` at a positive solution. -/
private theorem scalarBracket_J_nonneg {d : RespData l} (hd : RootState d) : 0 ≤ d.J 0 := by
  obtain ⟨-, -, -, -, hc, -⟩ := field_markov d hd
  have h0 : 0 ≤ ∑ z, d.mass z * d.rho 0 z ^ (2 * 0) * d.D 0 z ^ 2 :=
    Finset.sum_nonneg fun z _ => by
      rw [mul_zero, pow_zero, mul_one]
      exact mul_nonneg (hc z).le (sq_nonneg _)
  exact h0.trans (le_ciSup (f := fun x => ∑ z, d.mass z * d.rho x z ^ (2 * 0) * d.D x z ^ 2)
    (Set.finite_range _).bddAbove 0)

/-- `γe^{−s}` is the remaining variance of the variance `1/u` at the time `s + log(1/(uγ))`. -/
private theorem scalarBracket_remVar {u γ : ℝ} (hu : 0 < u) (hγ : 0 < γ) (s : ℝ) :
    remVar (1 / u) (s + Real.log (1 / (u * γ))) = γ * Real.exp (-s) := by
  have h : 0 < 1 / (u * γ) := by positivity
  rw [remVar, neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log h]
  field_simp

/-- The state of a base branch at the variance `1/u` and the time `s + log(1/(uγ))` is a positive
solution with `β = Y²γe^{−s}` and `K = u/Y`. -/
private theorem scalarBracket_state {H0 : Matrix (Site l) (Site l) ℂ} {E u γ Y a C₀ s : ℝ}
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} {Z : Site l → ℝ}
    (hu : 0 < u) (hγ : 0 < γ)
    (hst : BranchState' H0 E (1 / u) Y a C₀ u ν U (Z, s + Real.log (1 / (u * γ)))) :
    let d := baseBranch H0 E (1 / u) Y ν (Z, s + Real.log (1 / (u * γ)))
    RootState d ∧ d.β = Y ^ 2 * (γ * Real.exp (-s)) ∧ d.m = u / Y := by
  obtain ⟨hH, hv, hY, -, hbr, hp, -⟩ := hst
  refine ⟨passDiagNode_baseRoot hH hv hY _ _ (hbr.2.2 _ hp), ?_, ?_⟩
  · simp only [baseBranch, baseData, scalarBracket_remVar hu hγ]
  · simp only [baseBranch, baseData]
    field_simp

/-- The real part of the noise of `𝓛` along a base branch is a symmetric matrix. -/
private theorem scalarBracket_noise_symm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (E v Y : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p : (Site l → ℝ) × ℝ) (j : Site l) :
    ((noiseM v (baseLap H0 E v Y ν) p j).map Complex.re)ᵀ =
      (noiseM v (baseLap H0 E v Y ν) p j).map Complex.re := by
  have hHT : ∀ (Z : Site l → ℝ) (x z : Site l), respHam' H0 Z z x = respHam' H0 Z x z := by
    intro Z x z
    have h0 : H0 z x = H0 x z := by
      have h := hH.1.apply x z
      rw [← h, Complex.star_def, Complex.conj_eq_iff_im.2 (hH.2 z x)]
    by_cases h : x = z
    · rw [h]
    · simp only [respHam', Matrix.add_apply, diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h),
        h0]
  have hG : ∀ (q : (Site l → ℝ) × ℝ) (x z : Site l),
      (baseBranch H0 E v Y ν q).G z x = (baseBranch H0 E v Y ν q).G x z := by
    intro q x z
    have hT : (fieldPencil (respHam' H0 q.1) E (remVar v q.2) (ν q))ᵀ =
        fieldPencil (respHam' H0 q.1) E (remVar v q.2) (ν q) := by
      ext x z
      by_cases h : x = z
      · rw [h, transpose_apply]
      · simp [fieldPencil, h, Ne.symm h, hHT q.1 x z]
    have hi := congrFun (congrFun (transpose_nonsing_inv
      (fieldPencil (respHam' H0 q.1) E (remVar v q.2) (ν q))) x) z
    rw [hT, transpose_apply] at hi
    simp only [baseBranch, baseData, Matrix.smul_apply, hi]
  have hL : ∀ (q : (Site l → ℝ) × ℝ) (x z : Site l),
      (baseBranch H0 E v Y ν q).Lap z x = (baseBranch H0 E v Y ν q).Lap x z := by
    intro q x z
    have hC : (baseBranch H0 E v Y ν q).C z x = (baseBranch H0 E v Y ν q).C x z := by
      simp only [RespData.C, of_apply, hG q x z]
      ring
    by_cases h : x = z
    · rw [h]
    · simp [RespData.Lap, RespData.T0, hC, h, Ne.symm h]
  ext x z
  have e : (fun q => baseLap H0 E v Y ν q z x) = fun q => baseLap H0 E v Y ν q x z := by
    funext q
    simp only [baseLap, Matrix.map_apply, hL q x z]
  simp only [transpose_apply, Matrix.map_apply, noiseM, of_apply, e]

/-- `U_s ≼ U_r` for `s ≤ r`, and `U_r ≽ 0` for `r ≥ 0`, as forms at `f`. -/
private theorem scalarBracket_refU {E u γ : ℝ} {m : ℂ} (hu : 0 < u) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hm : FreeRoot l E γ m) {c₀ s r : ℝ} (hc₀ : 0 < c₀) (hs : 0 ≤ s) (hr : s ≤ r)
    (f : Site l → ℝ) :
    let L := (clData (l := l) E u γ m.im (0, 0) (fun _ => m)).Lap
    f ⬝ᵥ (refU L c₀ s *ᵥ f) ≤ f ⬝ᵥ (refU L c₀ r *ᵥ f) ∧ 0 ≤ f ⬝ᵥ (refU L c₀ r *ᵥ f) := by
  intro L
  have h0 := (edgeDefs_lap_zero (l := l) (E := E) hu hγ hγ1 hm).2.2 f
  rw [zero_mulVec, dotProduct_zero] at h0
  have h1 := (stb_off_form f).1
  have e : ∀ t, f ⬝ᵥ (refU L c₀ t *ᵥ f) = f ⬝ᵥ (offConstInv L *ᵥ f) +
      c₀⁻¹ * (Real.exp t - 1) * (f ⬝ᵥ (offConst *ᵥ f)) := fun t => by
    rw [refU, add_mulVec, dotProduct_add, scalarBracket_smul]
  have h2 : Real.exp s ≤ Real.exp r := Real.exp_le_exp.2 hr
  have h3 : 1 ≤ Real.exp r := Real.one_le_exp (hs.trans hr)
  rw [e, e]
  refine ⟨?_, add_nonneg h0 (mul_nonneg (mul_nonneg (inv_pos.2 hc₀).le (by linarith)) h1)⟩
  have h4 := mul_le_mul_of_nonneg_left (sub_le_sub_right h2 1) (inv_pos.2 hc₀).le
  have h5 := mul_le_mul_of_nonneg_right h4 h1
  linarith

omit [NeZero l] in
/-- The logarithm of the split: `1 + log(1 + lr) ≤ u^{1/2}` for `l ≤ u^{C_L}`, `r ≤ C` and large
`u`. -/
private theorem scalarBracket_log (C CL : ℝ) (hC : 0 < C) : ∀ᶠ u : ℝ in atTop,
    ∀ (l : ℕ) (r : ℝ), (l : ℝ) ≤ u ^ CL → 0 ≤ r → r ≤ C →
      1 + Real.log (1 + l * r) ≤ u ^ (1 / 2 : ℝ) := by
  have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).def
    (show (0 : ℝ) < 1 / (2 * (|CL| + 1)) by positivity)
  have h2 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually_ge_atTop
    (2 * (1 + Real.log (1 + C)))
  filter_upwards [h1, h2, eventually_ge_atTop 1] with u h1 h2 hu l r hl hr0 hr
  have hu0 : 0 < u := by linarith
  have hlog : 0 ≤ Real.log u := Real.log_nonneg hu
  have hp : 0 < u ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hu0 _
  rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg hp.le] at h1
  have h3 : |CL| * Real.log u ≤ u ^ (1 / 2 : ℝ) / 2 := by
    calc |CL| * Real.log u ≤ (|CL| + 1) * (1 / (2 * (|CL| + 1)) * u ^ (1 / 2 : ℝ)) := by
          gcongr
          linarith
      _ = u ^ (1 / 2 : ℝ) / 2 := by
          have : |CL| + 1 ≠ 0 := by positivity
          field_simp
  have h4 : (1 : ℝ) ≤ u ^ |CL| := Real.one_le_rpow hu (abs_nonneg _)
  have h5 : 1 + (l : ℝ) * r ≤ (1 + C) * u ^ |CL| := by
    have h6 : (l : ℝ) ≤ u ^ |CL| := hl.trans (Real.rpow_le_rpow_of_exponent_le hu (le_abs_self _))
    have h7 : (l : ℝ) * r ≤ u ^ |CL| * C := by gcongr
    linarith
  have h8 : Real.log (1 + l * r) ≤ Real.log (1 + C) + |CL| * Real.log u := by
    rw [← Real.log_rpow hu0, ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) h5
  linarith

end Helpers


/-- The reference `U_s` of §17.3 between symmetric matrices `N_j`, by the split of the frequencies
at `(h₀/Y)^{1/2}`, for a matrix `L` with a nonnegative form:
if `∑_j‖N_jf‖²` is at most `A₁` times the form of `L` at `f`, and
`∑_j|(N_jf)^(ξ)|²` is at most `A₂` times it for `0 < |ξ| ≤ (h₀/Y)^{1/2}`, then `∑_j N_jU_sN_j ≼
C'(A₁e^s/h₀ + A₂(1 + log(1 + l(h₀/Y)^{1/2})))L`. -/
theorem scalarBracket_split (c C : ℝ) (hc : 0 < c) (hC : 0 < C) : ∃ C' : ℝ, 0 < C' ∧
    ∀ (Ab B₀ u γ 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ), 1 ≤ u →
    EdgeClean Ab B₀ c C u γ 𝔟 l E m → ∀ s : ℝ, 0 ≤ s →
    ∀ (Nr : Site l → Matrix (Site l) (Site l) ℝ) (Lf : Matrix (Site l) (Site l) ℝ) (A₁ A₂ : ℝ),
    (∀ j, (Nr j).IsSymm) → 0 ≤ A₁ → 0 ≤ A₂ → (∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (Lf *ᵥ f)) →
    (∀ f : Site l → ℝ, (∑ j, ∑ x, (Nr j *ᵥ f) x ^ 2) ≤ A₁ * (f ⬝ᵥ (Lf *ᵥ f))) →
    (∀ (f : Site l → ℝ) (k : Site l), k ≠ 0 →
      freqNorm l k ≤ Real.sqrt (symScale u γ m / m.im) →
      (∑ j, ‖∑ x, ((Nr j *ᵥ f) x : ℂ) * phase l k x‖ ^ 2) ≤ A₂ * (f ⬝ᵥ (Lf *ᵥ f))) →
    let d0 := clData E u γ m.im (0, 0) (fun _ => m)
    LoewnerLe (∑ j, Nr j * refU d0.Lap (d0.β / d0.m) s * Nr j)
      ((C' * (A₁ * (symScale u γ m * Real.exp (-s))⁻¹ +
        A₂ * (1 + Real.log (1 + l * Real.sqrt (symScale u γ m / m.im))))) • Lf) := by
  obtain ⟨C₁, hC₁, href⟩ := edgeRef_low c C hc hC
  obtain ⟨C₂, hC₂, hsum⟩ := edge_lowSum
  refine ⟨C₁ * max 1 C₂, by positivity, ?_⟩
  intro Ab B₀ u γ 𝔟 l _ E m hu hE s hs Nr Lf A₁ A₂ hNs hA₁ hA₂ hq0 h1 h2 d0 f
  have hγ : 0 < γ := hE.base.1
  have hY : 0 < m.im := hc.trans_le hE.free.im_ge
  have hu0 : 0 < u := by linarith
  have hh₀ : 0 < symScale u γ m := by simp only [symScale]; positivity
  obtain ⟨q, hq⟩ : ∃ q, q = f ⬝ᵥ (Lf *ᵥ f) := ⟨_, rfl⟩
  have hq1 : 0 ≤ q := hq ▸ hq0 f
  obtain ⟨T, hT⟩ : ∃ T, T = (symScale u γ m * Real.exp (-s))⁻¹ := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  obtain ⟨P, hP⟩ : ∃ P, P = ((l : ℝ) ^ 2)⁻¹ := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  obtain ⟨F, hF⟩ : ∃ F : Finset (Site l), F = Finset.univ.filter
    (fun k : Site l => k ≠ 0 ∧ freqNorm l k ≤ Real.sqrt (symScale u γ m / m.im)) := ⟨_, rfl⟩
  obtain ⟨Lg, hLg⟩ : ∃ Lg, Lg = 1 + Real.log (1 + l * Real.sqrt (symScale u γ m / m.im)) :=
    ⟨_, rfl⟩
  have hS : P * ∑ k ∈ F, (freqNorm l k ^ 2)⁻¹ ≤ C₂ * Lg := by
    rw [hP, hF, hLg]
    exact hsum l _ (Real.sqrt_nonneg _)
  have hLg0 : 0 ≤ Lg := by
    have h3 : 0 ≤ (l : ℝ) * Real.sqrt (symScale u γ m / m.im) := by positivity
    have h4 := Real.log_nonneg (show 1 ≤ 1 + (l : ℝ) * Real.sqrt (symScale u γ m / m.im) by
      linarith)
    rw [hLg]
    linarith
  rw [scalarBracket_smul, scalarBracket_sum Nr _ hNs, ← hq, ← hT, ← hLg]
  calc ∑ j, (Nr j *ᵥ f) ⬝ᵥ (refU d0.Lap (d0.β / d0.m) s *ᵥ (Nr j *ᵥ f)) ≤
        ∑ j, C₁ * (T * (∑ x, (Nr j *ᵥ f) x ^ 2) + P * ∑ k ∈ F, (freqNorm l k ^ 2)⁻¹ *
          ‖∑ x, ((Nr j *ᵥ f) x : ℂ) * phase l k x‖ ^ 2) := by
        rw [hT, hP, hF]
        exact Finset.sum_le_sum fun j _ => href Ab B₀ u γ 𝔟 l E m hu hE s hs (Nr j *ᵥ f)
    _ = C₁ * (T * (∑ j, ∑ x, (Nr j *ᵥ f) x ^ 2) + P * ∑ k ∈ F, (freqNorm l k ^ 2)⁻¹ *
          ∑ j, ‖∑ x, ((Nr j *ᵥ f) x : ℂ) * phase l k x‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_comm (t := F)]
        simp only [Finset.mul_sum]
    _ ≤ C₁ * (T * (A₁ * q) + P * ∑ k ∈ F, (freqNorm l k ^ 2)⁻¹ * (A₂ * q)) := by
        have h3 : (∑ j, ∑ x, (Nr j *ᵥ f) x ^ 2) ≤ A₁ * q := hq ▸ h1 f
        have h4 : ∀ k ∈ F, (freqNorm l k ^ 2)⁻¹ *
            ∑ j, ‖∑ x, ((Nr j *ᵥ f) x : ℂ) * phase l k x‖ ^ 2 ≤
              (freqNorm l k ^ 2)⁻¹ * (A₂ * q) := fun k hk => by
          rw [hF, Finset.mem_filter] at hk
          exact mul_le_mul_of_nonneg_left (hq ▸ h2 f k hk.2.1 hk.2.2) (by positivity)
        have h5 := Finset.sum_le_sum h4
        gcongr
    _ = C₁ * (A₁ * T * q + A₂ * q * (P * ∑ k ∈ F, (freqNorm l k ^ 2)⁻¹)) := by
        rw [← Finset.sum_mul]; ring
    _ ≤ C₁ * (max 1 C₂ * (A₁ * T * q) + A₂ * q * (max 1 C₂ * Lg)) := by
        have h6 : 0 ≤ A₁ * T * q := by positivity
        have h7 : 0 ≤ A₂ * q := by positivity
        have h8 := le_mul_of_one_le_left h6 (le_max_left 1 C₂)
        have h9 := hS.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C₂) hLg0)
        gcongr
    _ = C₁ * max 1 C₂ * (A₁ * T + A₂ * Lg) * q := by ring

/-- The bracket of the form test of §17.3 at a node of a real symmetric base, of time `s ≥ 0`: for
the noise `N_j` of `𝓛`, `∑_j N_jU_sN_j ≼ D(ε^{2/3} + ε + u^{−1/2})𝓛`, `ε = J₀/K`. The branch is
written at the variance `1/u` and the time `s + log(1/(uγ))` of the same state. -/
theorem scalarBracket_noise (C₀ a c C CL : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) (hc : 0 < c)
    (hC : 0 < C) : ∃ D : ℝ, 0 < D ∧ ∀ Ab B₀ : ℝ, B₀ + 1 ≤ CL → ∃ u₀ : ℝ, ∀ u γ 𝔟 : ℝ, u₀ ≤ u →
    ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ), EdgeClean Ab B₀ c C u γ 𝔟 l E m →
    ∀ (H0 : Matrix (Site l) (Site l) ℂ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
      (U : Set ((Site l → ℝ) × ℝ)) (Z : Site l → ℝ) (s : ℝ), 0 ≤ s →
    let p : (Site l → ℝ) × ℝ := (Z, s + Real.log (1 / (u * γ)))
    BranchState' H0 E (1 / u) m.im a C₀ u ν U p →
    let d := baseBranch H0 E (1 / u) m.im ν p
    let d0 := clData E u γ m.im (0, 0) (fun _ => m)
    let ε := d.J 0 / d.m
    (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) →
    LoewnerLe (∑ j, (noiseM (1 / u) (baseLap H0 E (1 / u) m.im ν) p j).map Complex.re *
        refU d0.Lap (d0.β / d0.m) s * (noiseM (1 / u) (baseLap H0 E (1 / u) m.im ν) p j).map
          Complex.re)
      ((D * (ε ^ (2 / 3 : ℝ) + ε + u ^ (-(1 / 2 : ℝ)))) • d.Lap) := by
  obtain ⟨Cr, hCr, hrow⟩ := cl_row' C₀ a hC₀ ha
  obtain ⟨C', hC', hsplit⟩ := scalarBracket_split c C hc hC
  refine ⟨C' * (8 * Cr + 16 * Cr * C), by positivity, fun Ab B₀ hB => ?_⟩
  obtain ⟨u₁, hu₁⟩ := eventually_atTop.mp (scalarBracket_log C CL hC)
  refine ⟨max 1 u₁, ?_⟩
  intro u γ 𝔟 hu l _ E m hE H0 ν U Z s hs p hst d d0 ε hy
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hu0 : 0 < u := by linarith
  obtain ⟨hγ, hγu, -, -, -, -, -, hlB, -⟩ := hE.base
  have hY : 0 < m.im := hc.trans_le hE.free.im_ge
  have hYC : m.im ≤ C := hE.free.im_le
  obtain ⟨hRS, hβ, hK⟩ := scalarBracket_state hu0 hγ hst
  have hh : d.h = symScale u γ m * Real.exp (-s) := by
    rw [RespData.h, hβ, hK, symScale]
    field_simp
  have hh₀ : 0 < symScale u γ m := by simp only [symScale]; positivity
  have hhs : 0 < symScale u γ m * Real.exp (-s) := by positivity
  have hM : ∀ x, d.mass x ≤ 4 * (symScale u γ m * Real.exp (-s)) := fun x => by
    have h1 : d.y x ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by linarith [(hy x).1]) (hy x).2 2
    rw [RespData.mass, hh]
    nlinarith
  obtain ⟨hr1, hr2⟩ := hrow l H0 E (1 / u) m.im u ν U p hst
  have hJ : 0 ≤ d.J 0 := scalarBracket_J_nonneg hRS
  have hε : 0 ≤ ε := div_nonneg hJ hRS.2.1.le
  obtain ⟨b, hb⟩ : ∃ b, b = ε ^ (2 / 3 : ℝ) + ε := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hcl := scalarBracket_clauses hRS (noiseM (1 / u) (baseLap H0 E (1 / u) m.im ν) p)
    (4 * (symScale u γ m * Real.exp (-s))) (Cr * b) (Cr / d.m) hM
    (div_nonneg hCr.le hRS.2.1.le) (by rw [hb]; exact hr1) hr2
  have hLpos : ∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (d.Lap *ᵥ f) := fun f => by
    have h1 := (field_markov d hRS).2.2.2.2.2.1 f
    rwa [zero_mulVec, dotProduct_zero] at h1
  have hmain := hsplit Ab B₀ u γ 𝔟 l E m hu1 hE s hs
    (fun j => (noiseM (1 / u) (baseLap H0 E (1 / u) m.im ν) p j).map Complex.re) d.Lap
    (2 * (4 * (symScale u γ m * Real.exp (-s))) * (Cr * b)) (16 * (Cr / d.m))
    (scalarBracket_noise_symm hst.1 _ _ _ _ _) (by positivity)
    (mul_nonneg (by norm_num) (div_nonneg hCr.le hRS.2.1.le)) hLpos (fun f => (hcl f).1)
    (fun f k _ _ => (hcl f).2 k)
  refine fun f => (hmain f).trans ?_
  rw [scalarBracket_smul, scalarBracket_smul]
  refine mul_le_mul_of_nonneg_right ?_ (hLpos f)
  -- the logarithm
  obtain ⟨w, hw⟩ : ∃ w, w = u ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  obtain ⟨Lg, hLg⟩ : ∃ Lg, Lg = 1 + Real.log (1 + l * Real.sqrt (symScale u γ m / m.im)) :=
    ⟨_, rfl⟩
  have hsq : Real.sqrt (symScale u γ m / m.im) ≤ C := by
    refine Real.sqrt_le_iff.2 ⟨hC.le, ?_⟩
    have e : symScale u γ m / m.im = m.im ^ 2 * (γ / u) := by
      rw [symScale]; field_simp
    have h2 : γ ≤ 1 := (le_mul_of_one_le_right hγ.le hu1).trans hγu
    have h3 : γ / u ≤ 1 := (div_le_one hu0).2 (h2.trans hu1)
    rw [e]
    calc m.im ^ 2 * (γ / u) ≤ C ^ 2 * 1 := by gcongr
      _ = C ^ 2 := mul_one _
  have hLgu : Lg ≤ u * w := by
    have h1 := hu₁ u ((le_max_right _ _).trans hu) l _ (hlB.trans
      (Real.rpow_le_rpow_of_exponent_le hu1 hB)) (Real.sqrt_nonneg _) hsq
    have h2 : u * w = u ^ (1 / 2 : ℝ) := by
      rw [hw, ← Real.rpow_one_add' hu0.le (by norm_num)]
      norm_num
    rw [hLg, h2]
    exact h1
  have hA2 : 16 * (Cr / d.m) * Lg ≤ 16 * Cr * C * w := by
    rw [hK]
    calc 16 * (Cr / (u / m.im)) * Lg ≤ 16 * (Cr / (u / m.im)) * (u * w) := by gcongr
      _ = 16 * Cr * m.im * w := by field_simp
      _ ≤ 16 * Cr * C * w := by gcongr
  have hA1 : 2 * (4 * (symScale u γ m * Real.exp (-s))) * (Cr * b) *
      (symScale u γ m * Real.exp (-s))⁻¹ = 8 * Cr * b := by
    field_simp
    ring
  rw [← hLg, ← hb, ← hw, hA1, mul_assoc C']
  refine mul_le_mul_of_nonneg_left ?_ hC'.le
  have h3 : 0 ≤ 16 * Cr * C * b := by positivity
  have h4 : 0 ≤ 8 * Cr * w := by positivity
  linarith

/-- The bracket of the inverse test of §17.3 for the noise `𝒦N_j𝒦` of `𝒦 = 𝓛⁻¹` against the
reference at every later time `r ≥ s`, when `U_s/2 ≼ 𝒦 ≼ 2U_s`: its form is at most
`D(ε^{2/3} + ε + u^{−1/2})U_r`. -/
theorem scalarBracket_inverse (C₀ a c C CL : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) (hc : 0 < c)
    (hC : 0 < C) : ∃ D : ℝ, 0 < D ∧ ∀ Ab B₀ : ℝ, B₀ + 1 ≤ CL → ∃ u₀ : ℝ, ∀ u γ 𝔟 : ℝ, u₀ ≤ u →
    ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ), EdgeClean Ab B₀ c C u γ 𝔟 l E m →
    ∀ (H0 : Matrix (Site l) (Site l) ℂ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
      (U : Set ((Site l → ℝ) × ℝ)) (Z : Site l → ℝ) (s : ℝ), 0 ≤ s →
    let p : (Site l → ℝ) × ℝ := (Z, s + Real.log (1 / (u * γ)))
    BranchState' H0 E (1 / u) m.im a C₀ u ν U p →
    let d := baseBranch H0 E (1 / u) m.im ν p
    let d0 := clData E u γ m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    let ε := d.J 0 / d.m
    let Kd := offConstInv d.Lap
    let Nr : Site l → Matrix (Site l) (Site l) ℝ := fun j =>
      (noiseM (1 / u) (baseLap H0 E (1 / u) m.im ν) p j).map Complex.re
    (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) →
    LoewnerLe ((1 / 2 : ℝ) • refU d0.Lap c₀ s) Kd → LoewnerLe Kd ((2 : ℝ) • refU d0.Lap c₀ s) →
    ∀ r : ℝ, s ≤ r → LoewnerLe (Kd * refL d0.Lap c₀ r * Kd) ((2 : ℝ) • Kd) →
      LoewnerLe (∑ j, (Kd * Nr j * Kd) * refL d0.Lap c₀ r * (Kd * Nr j * Kd))
        ((D * (ε ^ (2 / 3 : ℝ) + ε + u ^ (-(1 / 2 : ℝ)))) • refU d0.Lap c₀ r) := by
  obtain ⟨D₂, hD₂, hnoise⟩ := scalarBracket_noise C₀ a c C CL hC₀ ha hc hC
  refine ⟨8 * D₂, by positivity, fun Ab B₀ hB => ?_⟩
  obtain ⟨u₀, hnoise⟩ := hnoise Ab B₀ hB
  refine ⟨max 1 u₀, ?_⟩
  intro u γ 𝔟 hu l _ E m hE H0 ν U Z s hs p hst d d0 c₀ ε Kd Nr hy _ hK2 r hr hKL f
  have hu0 : 0 < u := one_pos.trans_le ((le_max_left _ _).trans hu)
  have hγ : 0 < γ := hE.base.1
  have hγ1 : γ ≤ 1 :=
    (le_mul_of_one_le_right hγ.le ((le_max_left _ _).trans hu)).trans hE.base.2.1
  have hY : 0 < m.im := hc.trans_le hE.free.im_ge
  obtain ⟨hRS, -, -⟩ := scalarBracket_state hu0 hγ hst
  have hNs := scalarBracket_noise_symm hst.1 E (1 / u) m.im ν p
  obtain ⟨hLT, hLP⟩ := scalarBracket_lap hRS
  obtain ⟨hKT, hKLK⟩ := scalarBracket_KLK hLT hLP
  have h1 := hnoise u γ 𝔟 ((le_max_right _ _).trans hu) l E m hE H0 ν U Z s hs hst hy (Kd *ᵥ f)
  obtain ⟨b, hb⟩ : ∃ b, b = ε ^ (2 / 3 : ℝ) + ε + u ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by
    have h2 : 0 ≤ ε := div_nonneg (scalarBracket_J_nonneg hRS) hRS.2.1.le
    rw [hb]
    positivity
  rw [scalarBracket_smul, ← hb, scalarBracket_sum _ _ hNs] at h1
  have hc₀ : 0 < c₀ := by
    have h2 : 0 < remVar γ 0 := mul_pos hγ (Real.exp_pos _)
    have h3 : c₀ = m.im ^ 2 * remVar γ 0 / (u / m.im) := by simp only [c₀, d0, clData]
    rw [h3]
    positivity
  obtain ⟨hUsr, hUr0⟩ := scalarBracket_refU hu0 hγ hγ1 hE.base.2.2.2.2.2.2.2.2 hc₀ hs hr f
  have hKU : f ⬝ᵥ ((Kd * d.Lap * Kd) *ᵥ f) ≤ 2 * (f ⬝ᵥ (refU d0.Lap c₀ r *ᵥ f)) := by
    rcases hKLK with h | h
    · have h2 := hK2 f
      rw [scalarBracket_smul] at h2
      rw [h]
      linarith
    · rw [h, zero_mulVec, dotProduct_zero]
      linarith
  have hj : ∀ j, ((Kd * Nr j * Kd) *ᵥ f) ⬝ᵥ (refL d0.Lap c₀ r *ᵥ ((Kd * Nr j * Kd) *ᵥ f)) ≤
      4 * ((Nr j *ᵥ (Kd *ᵥ f)) ⬝ᵥ (refU d0.Lap c₀ s *ᵥ (Nr j *ᵥ (Kd *ᵥ f)))) := fun j => by
    have e : (Kd * Nr j * Kd) *ᵥ f = Kd *ᵥ (Nr j *ᵥ (Kd *ᵥ f)) := by
      rw [mulVec_mulVec, mulVec_mulVec]
    rw [e, ← scalarBracket_sandwich Kd _ hKT]
    have h2 := hKL (Nr j *ᵥ (Kd *ᵥ f))
    have h3 := hK2 (Nr j *ᵥ (Kd *ᵥ f))
    rw [scalarBracket_smul] at h2 h3
    linarith
  have hMs : ∀ j, (Kd * Nr j * Kd)ᵀ = Kd * Nr j * Kd := fun j => by
    rw [transpose_mul, transpose_mul, hKT, hNs j, Matrix.mul_assoc]
  rw [scalarBracket_smul, scalarBracket_sum _ _ hMs, ← hb]
  calc _ ≤ ∑ j, 4 * ((Nr j *ᵥ (Kd *ᵥ f)) ⬝ᵥ (refU d0.Lap c₀ s *ᵥ (Nr j *ᵥ (Kd *ᵥ f)))) :=
        Finset.sum_le_sum fun j _ => hj j
    _ ≤ 4 * (D₂ * b * ((Kd *ᵥ f) ⬝ᵥ (d.Lap *ᵥ (Kd *ᵥ f)))) := by
        rw [← Finset.mul_sum]
        linarith
    _ = 4 * (D₂ * b * (f ⬝ᵥ ((Kd * d.Lap * Kd) *ᵥ f))) := by
        rw [scalarBracket_sandwich Kd _ hKT]
    _ ≤ 4 * (D₂ * b * (2 * (f ⬝ᵥ (refU d0.Lap c₀ r *ᵥ f)))) := by gcongr
    _ = _ := by ring

end AndersonEdge
