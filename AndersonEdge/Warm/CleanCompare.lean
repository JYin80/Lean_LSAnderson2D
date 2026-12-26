module

public import AndersonEdge.Warm.CleanForm
public import AndersonEdge.Warm.CleanMeas

/-!
# The comparison with the free data on `[0, s₀]` (§17.3)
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

/-! ### Operator bounds -/

open scoped Matrix.Norms.L2Operator in
/-- One-step expansions summed up to node `k`: the increment of `U` is bounded by the drift, the
noise and the remainders. -/
private theorem cleanCompare_tel {U D N : ℕ → Matrix (Site l) (Site l) ℂ} {Δ R dr : ℕ → ℝ}
    {lam : ℝ} {k : ℕ} (hΔ : ∀ j, 0 ≤ Δ j) (hdr : ∀ j < k, 0 ≤ dr j) (hR : ∀ j, 0 ≤ R j)
    (hN0 : N 0 = 0) (hlam : 0 ≤ lam) (hN : OpNormLe (N k) lam)
    (hD : ∀ j < k, OpNormLe (D j) (dr j))
    (hstep : ∀ j < k,
      OpNormLe (U (j + 1) - U j - ((Δ j : ℝ) : ℂ) • D j - (N (j + 1) - N j)) (R j)) :
    OpNormLe (U k - U 0)
      ((∑ j ∈ Finset.range k, Δ j * dr j) + lam + ∑ j ∈ Finset.range k, R j) := by
  have hA : 0 ≤ ∑ j ∈ Finset.range k, Δ j * dr j :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hΔ j) (hdr j (Finset.mem_range.1 hj))
  have hB : 0 ≤ ∑ j ∈ Finset.range k, R j := Finset.sum_nonneg fun j _ => hR j
  rw [lateSmoothSteps_opNormLe_iff (add_nonneg (add_nonneg hA hlam) hB)]
  have e : U k - U 0 =
      (∑ j ∈ Finset.range k, (U (j + 1) - U j - ((Δ j : ℝ) : ℂ) • D j - (N (j + 1) - N j))) +
        (∑ j ∈ Finset.range k, ((Δ j : ℝ) : ℂ) • D j) + N k := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_range_sub U,
      Finset.sum_range_sub N, hN0]
    abel
  have h1 : ‖∑ j ∈ Finset.range k,
      (U (j + 1) - U j - ((Δ j : ℝ) : ℂ) • D j - (N (j + 1) - N j))‖ ≤
        ∑ j ∈ Finset.range k, R j :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj =>
      lateSmoothSteps_norm_le (hR j) (hstep j (Finset.mem_range.1 hj)))
  have h2 : ‖∑ j ∈ Finset.range k, ((Δ j : ℝ) : ℂ) • D j‖ ≤
      ∑ j ∈ Finset.range k, Δ j * dr j := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hj' := Finset.mem_range.1 hj
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hΔ j)]
    exact mul_le_mul_of_nonneg_left (lateSmoothSteps_norm_le (hdr j hj') (hD j hj')) (hΔ j)
  have h3 : ‖N k‖ ≤ lam := lateSmoothSteps_norm_le hlam hN
  rw [e]
  refine norm_add₃_le.trans ?_
  linarith

/-- An entry is bounded by an operator norm bound. -/
private theorem cleanCompare_entry {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (a b : Site l) : ‖M a b‖ ≤ t :=
  (lateSmoothSteps_entry_le M a b).trans (lateSmoothSteps_norm_le ht h)

open scoped Matrix.Norms.L2Operator in
/-- If `1 − A` has an inverse of norm `≤ a`, and `‖B − A‖ ≤ t` with `at < 1`, then `1 − B` has an
inverse of norm `≤ a/(1 − at)`. -/
private theorem cleanCompare_perturb {A B : Matrix (Site l) (Site l) ℂ} {a t : ℝ} (ha0 : 0 ≤ a)
    (ht0 : 0 ≤ t) (hat : a * t < 1) (hA : IsUnit (1 - A).det) (ha : OpNormLe (1 - A)⁻¹ a)
    (ht : OpNormLe (B - A) t) :
    IsUnit (1 - B).det ∧ OpNormLe (1 - B)⁻¹ (a / (1 - a * t)) := by
  have h1a : 0 < 1 - a * t := by linarith
  set A' : Matrix (Site l) (Site l) ℂ := 1 - A with hA'
  set X : Matrix (Site l) (Site l) ℂ := A'⁻¹ * (B - A) with hX
  have hinv : ‖A'⁻¹‖ ≤ a := lateSmoothSteps_norm_le ha0 ha
  have hXn : ‖X‖ ≤ a * t :=
    (norm_mul_le _ _).trans
      (mul_le_mul hinv (lateSmoothSteps_norm_le ht0 ht) (norm_nonneg _) ha0)
  have hB : 1 - B = A' * (1 - X) := by
    rw [Matrix.mul_sub, Matrix.mul_one, hX, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hA, Matrix.one_mul, hA']
    abel
  have hu : IsUnit (1 - X) := isUnit_one_sub_of_norm_lt_one (hXn.trans_lt hat)
  have hud : IsUnit (1 - X).det := (Matrix.isUnit_iff_isUnit_det _).1 hu
  have hdet : IsUnit (1 - B).det := by
    rw [hB, Matrix.det_mul]
    exact hA.mul hud
  refine ⟨hdet, ?_⟩
  rw [lateSmoothSteps_opNormLe_iff (div_nonneg ha0 h1a.le), hB, Matrix.mul_inv_rev]
  set Y : Matrix (Site l) (Site l) ℂ := (1 - X)⁻¹ with hY
  have hYe : Y = 1 + X * Y := by
    have h := Matrix.mul_nonsing_inv _ hud
    rw [← hY, Matrix.sub_mul, Matrix.one_mul] at h
    rw [← h]
    abel
  have hYn : ‖Y‖ ≤ 1 / (1 - a * t) := by
    have h1 : ‖Y‖ ≤ 1 + a * t * ‖Y‖ := by
      calc ‖Y‖ = ‖1 + X * Y‖ := by rw [← hYe]
        _ ≤ ‖(1 : Matrix (Site l) (Site l) ℂ)‖ + ‖X * Y‖ := norm_add_le _ _
        _ ≤ 1 + a * t * ‖Y‖ := by
          refine add_le_add (le_of_eq norm_one) ((norm_mul_le _ _).trans ?_)
          exact mul_le_mul_of_nonneg_right hXn (norm_nonneg _)
    rw [le_div_iff₀ h1a]
    linarith
  refine (norm_mul_le _ _).trans ?_
  calc ‖Y‖ * ‖A'⁻¹‖ ≤ 1 / (1 - a * t) * a :=
        mul_le_mul hYn hinv (norm_nonneg _) (div_nonneg zero_le_one h1a.le)
    _ = a / (1 - a * t) := by ring

/-! ### The noise coefficients -/

omit [NeZero l] in
/-- The noise coefficient `n_y F` is `√β ∂_{Z_y}F`. -/
private theorem cleanCompare_noiseM (γ : ℝ) (F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ)
    (p : (Site l → ℝ) × ℝ) (y : Site l) :
    noiseM γ F p y = ((Real.sqrt (remVar γ p.2) : ℝ) : ℂ) • comparisonStep_lin F p y := by
  ext a b
  simp only [noiseM, noiseCoef, comparisonStep_lin, of_apply, Matrix.smul_apply, smul_eq_mul]

/-- `∑_y|(n_yF)_{ab}|² = β ∑_y|(∂_{Z_y}F)_{ab}|²`. -/
private theorem cleanCompare_noise_sq {γ : ℝ} (hγ : 0 ≤ γ)
    (F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ) (p : (Site l → ℝ) × ℝ) (a b : Site l) :
    ∑ y, ‖noiseM γ F p y a b‖ ^ 2 =
      remVar γ p.2 * ∑ y, ‖comparisonStep_lin F p y a b‖ ^ 2 := by
  have hβ : 0 ≤ remVar γ p.2 := mul_nonneg hγ (Real.exp_pos _).le
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [cleanCompare_noiseM, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hβ]

/-- A bracket of the noise coefficients `n_yF`, of size `K`, bounds the one-step bracket of the
first-order coefficients by `KΔ`. -/
private theorem cleanCompare_br {γ : ℝ} (hγ : 0 < γ)
    (F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ) (p : (Site l → ℝ) × ℝ) {v Δ K : ℝ}
    (hv0 : 0 ≤ v) (hv : v ≤ remVar γ p.2 * Δ) (hK : 0 ≤ K)
    (h1 : OpNormLe (∑ y, (noiseM γ F p y)ᴴ * noiseM γ F p y) K)
    (h2 : OpNormLe (∑ y, noiseM γ F p y * (noiseM γ F p y)ᴴ) K) :
    OpNormLe ((v : ℂ) • ∑ y, (comparisonStep_lin F p y)ᴴ * comparisonStep_lin F p y) (K * Δ) ∧
      OpNormLe ((v : ℂ) • ∑ y, comparisonStep_lin F p y * (comparisonStep_lin F p y)ᴴ)
        (K * Δ) := by
  set β := remVar γ p.2 with hβdef
  have hβ : 0 < β := mul_pos hγ (Real.exp_pos _)
  have hsq : ((Real.sqrt β : ℝ) : ℂ) * ((Real.sqrt β : ℝ) : ℂ) = (β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  have e1 : ∑ y, (noiseM γ F p y)ᴴ * noiseM γ F p y =
      (β : ℂ) • ∑ y, (comparisonStep_lin F p y)ᴴ * comparisonStep_lin F p y := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [cleanCompare_noiseM, ← hβdef, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, RCLike.star_def, Complex.conj_ofReal, hsq]
  have e2 : ∑ y, noiseM γ F p y * (noiseM γ F p y)ᴴ =
      (β : ℂ) • ∑ y, comparisonStep_lin F p y * (comparisonStep_lin F p y)ᴴ := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [cleanCompare_noiseM, ← hβdef, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, RCLike.star_def, Complex.conj_ofReal, hsq]
  have key : ∀ M : Matrix (Site l) (Site l) ℂ, OpNormLe ((β : ℂ) • M) K →
      OpNormLe ((v : ℂ) • M) (K * Δ) := fun M hM => by
    have e : (v : ℂ) • M = (((v / β : ℝ)) : ℂ) • ((β : ℂ) • M) := by
      rw [smul_smul, ← Complex.ofReal_mul, div_mul_cancel₀ _ hβ.ne']
    have hq : 0 ≤ v / β := div_nonneg hv0 hβ.le
    rw [e]
    refine tsEvent_op_mono (mul_nonneg hq hK) ?_ (tsEvent_op_smul hM hq)
    have h3 : v / β ≤ Δ := by
      rw [div_le_iff₀ hβ, mul_comm]
      exact hv
    rw [mul_comm K]
    exact mul_le_mul_of_nonneg_right h3 hK
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨key _ h1, key _ h2⟩

/-- For a diagonal matrix function `F` with `β∑_y|(∂_{Z_y}F)_{xx}|² ≤ K`, the one-step bracket is
at most `KΔ`. -/
private theorem cleanCompare_diagBr {γ : ℝ} (hγ : 0 < γ)
    {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ} (hoff : ∀ q a b, a ≠ b → F q a b = 0)
    (p : (Site l → ℝ) × ℝ) {v Δ K : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ remVar γ p.2 * Δ)
    (h : ∀ x, remVar γ p.2 * ∑ y, ‖comparisonStep_lin F p y x x‖ ^ 2 ≤ K) :
    OpNormLe ((v : ℂ) • ∑ y, (comparisonStep_lin F p y)ᴴ * comparisonStep_lin F p y) (K * Δ) ∧
      OpNormLe ((v : ℂ) • ∑ y, comparisonStep_lin F p y * (comparisonStep_lin F p y)ᴴ)
        (K * Δ) := by
  have hlin : ∀ y a b, a ≠ b → comparisonStep_lin F p y a b = 0 := fun y a b hab => by
    have e : (fun Z => F (Z, p.2) a b) = fun _ => (0 : ℂ) := funext fun Z => hoff _ _ _ hab
    simp only [comparisonStep_lin, of_apply, e, fderiv_fun_const, Pi.zero_apply,
      _root_.zero_apply]
  have hnoise : ∀ y a b, a ≠ b → noiseM γ F p y a b = 0 := fun y a b hab => by
    rw [cleanCompare_noiseM, Matrix.smul_apply, hlin y a b hab, smul_zero]
  have hdiag : ∀ y, noiseM γ F p y = diagonal fun a => noiseM γ F p y a a := fun y => by
    ext a b
    by_cases hab : a = b
    · subst hab
      rw [diagonal_apply_eq]
    · rw [diagonal_apply_ne _ hab, hnoise y a b hab]
  have hK : 0 ≤ K :=
    le_trans (mul_nonneg (mul_pos hγ (Real.exp_pos _)).le
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (h 0)
  have h1 : OpNormLe (∑ y, (noiseM γ F p y)ᴴ * noiseM γ F p y) K :=
    tsEvent_diag_bracket hnoise fun x => by
      rw [cleanCompare_noise_sq hγ.le]
      exact h x
  have h2 : ∑ y, noiseM γ F p y * (noiseM γ F p y)ᴴ =
      ∑ y, (noiseM γ F p y)ᴴ * noiseM γ F p y := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hdiag y, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun a => mul_comm _ _)
  exact cleanCompare_br hγ F p hv0 hv hK h1 (h2 ▸ h1)

/-! ### The barrier and the measurability of the coefficients -/

/-- The barrier `a(e^{7s} + 1/10)` of §17.3: smooth, at least `1/10`, with `|B^{(j)}| ≤ 343B` for
`j = 1, 2, 3`, above `ae^{7s}`, and at most `(11/10)ae^{7s}` for `s ≥ 0`. -/
private theorem cleanCompare_barrier {a : ℝ} (ha : 1 ≤ a) :
    ContDiff ℝ 3 (tsCompareSteps_barrier a) ∧ (∀ s, 1 / 10 ≤ tsCompareSteps_barrier a s) ∧
      (∀ s, ∀ j ∈ Finset.Icc 1 3, |iteratedDeriv j (tsCompareSteps_barrier a) s| ≤
        343 * tsCompareSteps_barrier a s) ∧
      (∀ s, a * Real.exp (7 * s) ≤ tsCompareSteps_barrier a s) ∧
      ∀ s, 0 ≤ s → tsCompareSteps_barrier a s ≤ 11 / 10 * (a * Real.exp (7 * s)) := by
  have hlow : ∀ s, 1 / 10 ≤ tsCompareSteps_barrier a s := fun s => by
    have := Real.exp_pos (7 * s)
    simp only [tsCompareSteps_barrier]
    nlinarith
  have hd : ∀ (c s : ℝ), HasDerivAt (fun s => c * Real.exp (7 * s)) (7 * c * Real.exp (7 * s)) s :=
    fun c s => by
      have h := (((hasDerivAt_id s).const_mul 7).exp).const_mul c
      simp only [id] at h
      convert h using 1
      ring
  have h1 : deriv (tsCompareSteps_barrier a) = fun s => 7 * a * Real.exp (7 * s) := by
    funext s
    have e : tsCompareSteps_barrier a = fun s => a * Real.exp (7 * s) + a * (1 / 10) := by
      funext s
      simp only [tsCompareSteps_barrier]
      ring
    rw [e]
    exact ((hd a s).add_const _).deriv
  have h2 : deriv (fun s => 7 * a * Real.exp (7 * s)) = fun s => 49 * a * Real.exp (7 * s) := by
    funext s
    rw [(hd (7 * a) s).deriv]
    ring
  have h3 : deriv (fun s => 49 * a * Real.exp (7 * s)) = fun s => 343 * a * Real.exp (7 * s) := by
    funext s
    rw [(hd (49 * a) s).deriv]
    ring
  have hbase : ∀ s, a * Real.exp (7 * s) ≤ tsCompareSteps_barrier a s := fun s => by
    simp only [tsCompareSteps_barrier]
    linarith
  refine ⟨?_, hlow, fun s j hj => ?_, hbase, fun s hs => ?_⟩
  · unfold tsCompareSteps_barrier
    fun_prop
  · have hp : 0 < a * Real.exp (7 * s) := mul_pos (by linarith) (Real.exp_pos _)
    have hb := hbase s
    obtain ⟨hj1, hj3⟩ := Finset.mem_Icc.1 hj
    interval_cases j
    · rw [iteratedDeriv_one, h1, abs_of_nonneg (by linarith)]
      linarith
    · rw [iteratedDeriv_succ, iteratedDeriv_one, h1, h2, abs_of_nonneg (by linarith)]
      linarith
    · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h1, h2, h3,
        abs_of_nonneg (by linarith)]
      linarith
  · have he : 1 ≤ Real.exp (7 * s) := Real.one_le_exp (by linarith)
    simp only [tsCompareSteps_barrier]
    nlinarith

/-- The data of §17.2 and the data of §13 with `K = 1/(γY)` have the same resolvent, width and
field. -/
private theorem cleanCompare_data (E u γ Y : ℝ) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    (clData E u γ Y p ν).G = (Anderson2D.Evol.clData E γ Y p ν).G ∧
      (clData E u γ Y p ν).β = (Anderson2D.Evol.clData E γ Y p ν).β ∧
      (clData E u γ Y p ν).ν = (Anderson2D.Evol.clData E γ Y p ν).ν := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [clData, Anderson2D.Evol.clData]

/-- `ν/Y` and `Q` along the continuation step do not depend on the mass scale. -/
private theorem cleanCompare_fn (E u γ Y ρ : ℝ) (ν₀ : Site l → ℂ) (q : (Site l → ℝ) × ℝ) :
    comparisonNode_fn E u γ Y ρ (fun d => diagonal d.ν) ν₀ q =
        Anderson2D.Evol.comparisonNode_fn E γ Y ρ (fun d => diagonal d.ν) ν₀ q ∧
      comparisonNode_fn E u γ Y ρ (fun d => analyticQ d.G d.β) ν₀ q =
        Anderson2D.Evol.comparisonNode_fn E γ Y ρ (fun d => analyticQ d.G d.β) ν₀ q := by
  obtain ⟨hG, hβ, hν⟩ := cleanCompare_data E u γ Y q ((contStep E γ ρ q ν₀).getD 0)
  constructor
  · simp only [comparisonNode_fn, Anderson2D.Evol.comparisonNode_fn, hν]
  · simp only [comparisonNode_fn, Anderson2D.Evol.comparisonNode_fn, hG, hβ]

/-- `ν/Y` and `Q` along the continuation step are Borel functions of the diagonal and of the
previous root. -/
private theorem cleanCompare_meas (E u γ Y ρ s : ℝ) (a b : Site l) :
    (Measurable fun r : (Site l → ℝ) × (Site l → ℂ) =>
        comparisonNode_fn E u γ Y ρ (fun d => diagonal d.ν) r.2 (r.1, s) a b) ∧
      Measurable fun r : (Site l → ℝ) × (Site l → ℂ) =>
        comparisonNode_fn E u γ Y ρ (fun d => analyticQ d.G d.β) r.2 (r.1, s) a b := by
  have hp : Measurable fun r : (Site l → ℝ) × (Site l → ℂ) =>
      (((r.1, s), r.2) : ((Site l → ℝ) × ℝ) × (Site l → ℂ)) :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have h1 := ((tsEvent_fn_measurable (l := l) E γ Y ρ (X := fun d => diagonal d.ν)
    (by simp [Anderson2D.Evol.comparisonNode_obs])).comp hp).eval_matrix (i := a) (j := b)
  have h2 := ((tsEvent_fn_measurable (l := l) E γ Y ρ (X := fun d => analyticQ d.G d.β)
    (by simp [Anderson2D.Evol.comparisonNode_obs])).comp hp).eval_matrix (i := a) (j := b)
  refine ⟨?_, ?_⟩
  · have e : (fun r : (Site l → ℝ) × (Site l → ℂ) =>
        comparisonNode_fn E u γ Y ρ (fun d => diagonal d.ν) r.2 (r.1, s) a b) =
        fun r => Anderson2D.Evol.comparisonNode_fn E γ Y ρ (fun d => diagonal d.ν) r.2 (r.1, s)
          a b :=
      funext fun r => by rw [(cleanCompare_fn E u γ Y ρ r.2 (r.1, s)).1]
    rw [e]
    exact h1
  · have e : (fun r : (Site l → ℝ) × (Site l → ℂ) =>
        comparisonNode_fn E u γ Y ρ (fun d => analyticQ d.G d.β) r.2 (r.1, s) a b) =
        fun r => Anderson2D.Evol.comparisonNode_fn E γ Y ρ (fun d => analyticQ d.G d.β) r.2
          (r.1, s) a b :=
      funext fun r => by rw [(cleanCompare_fn E u γ Y ρ r.2 (r.1, s)).2]
    rw [e]
    exact h2

/-- The fourth-moment ratio at `p` depends on the branch only through its value at `p`. -/
private theorem cleanCompare_fourthX {E γ Y : ℝ} {ν ν' : (Site l → ℝ) × ℝ → Site l → ℂ}
    {B : ℝ → ℝ} {x : Site l} {p : (Site l → ℝ) × ℝ} (h : ν p = ν' p) :
    fourthX E γ Y ν B x p = fourthX E γ Y ν' B x p := by
  simp only [fourthX, branchCl, h]

/-- The ratio matrix at a fixed time is a Borel function of the diagonal and of the previous
root. -/
private theorem cleanCompare_ratio_meas {E γ Y ρ : ℝ} (hγ : 0 < γ) (hY : 0 < Y) (B : ℝ → ℝ)
    (s : ℝ) (a b : Site l) : Measurable fun r : (Site l → ℝ) × (Site l → ℂ) =>
      tsCompareSteps_ratio E γ Y ρ B r.2 (r.1, s) a b := by
  by_cases hab : a = b
  · subst hab
    have hp : Measurable fun r : (Site l → ℝ) × (Site l → ℂ) =>
        (((r.1, s), r.2) : ((Site l → ℝ) × ℝ) × (Site l → ℂ)) :=
      (measurable_fst.prodMk measurable_const).prodMk measurable_snd
    have hQ := fun j => (((tsEvent_fn_measurable (l := l) E γ Y ρ
      (X := fun d => analyticQ d.G d.β)
      (by simp [Anderson2D.Evol.comparisonNode_obs])).comp hp).eval_matrix (i := j) (j := a))
    have hν := (((tsEvent_fn_measurable (l := l) E γ Y ρ (X := fun d => diagonal d.ν)
      (by simp [Anderson2D.Evol.comparisonNode_obs])).comp hp).eval_matrix (i := a) (j := a))
    have heq : ∀ (ν₀ : Site l → ℂ) (q : (Site l → ℝ) × ℝ),
        fourthX E γ Y (fun q' => (contStep E γ ρ q' ν₀).getD 0) B a q =
          1 / (γ ^ 2 * Y ^ 3) * (Real.exp q.2 *
            (∑ j, ‖Anderson2D.Evol.comparisonNode_fn E γ Y ρ (fun d => analyticQ d.G d.β) ν₀ q
              j a‖ ^ 2) /
            (B q.2 * (Anderson2D.Evol.comparisonNode_fn E γ Y ρ (fun d => diagonal d.ν) ν₀ q
              a a).im ^ 2)) := fun ν₀ q => by
      rw [fourthX_eq E γ Y hγ hY _ B a q]
      have e1 : ∀ j, analyticQ (branchCl E γ Y (fun q' => (contStep E γ ρ q' ν₀).getD 0) q).G
          (branchCl E γ Y (fun q' => (contStep E γ ρ q' ν₀).getD 0) q).β j a =
            Anderson2D.Evol.comparisonNode_fn E γ Y ρ (fun d => analyticQ d.G d.β) ν₀ q j a :=
        fun j => by simp only [Anderson2D.Evol.comparisonNode_fn, branchCl]
      have e2 : (branchCl E γ Y (fun q' => (contStep E γ ρ q' ν₀).getD 0) q).y a =
          (Anderson2D.Evol.comparisonNode_fn E γ Y ρ (fun d => diagonal d.ν) ν₀ q a a).im := by
        simp only [Anderson2D.Evol.comparisonNode_fn, branchCl, diagonal_apply_eq, RespData.y]
      simp only [e1, e2]
      ring
    simp only [tsCompareSteps_ratio, diagonal_apply_eq, heq]
    exact Complex.measurable_ofReal.comp (measurable_const.mul (Measurable.div
      (measurable_const.mul (Finset.measurable_sum _ fun j _ => ((hQ j).norm.pow_const 2)))
      (measurable_const.mul ((Complex.measurable_im.comp hν).pow_const 2))))
  · simp only [tsCompareSteps_ratio, diagonal_apply_ne _ hab]
    exact measurable_const

/-! ### The data at a positive root -/

/-- At a positive root the masses are positive, `D` is symmetric with `∑_i c_iD_{ix} = 1`, and
`c_bD_{ab}²` is `γu` times the same quantity of the data with `K = 1/(γY)`. -/
private theorem cleanCompare_scale {E u γ Y : ℝ} (hu : 0 < u) (hγ : 0 < γ) (hY : 0 < Y)
    {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (hr : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν) :
    (∀ a, 0 < (clData E u γ Y p ν).mass a) ∧
      (∀ a b, (clData E u γ Y p ν).D a b = (clData E u γ Y p ν).D b a) ∧
      (∀ x, ∑ i, (clData E u γ Y p ν).mass i * (clData E u γ Y p ν).D i x = 1) ∧
      ∀ a b, (clData E u γ Y p ν).mass b * (clData E u γ Y p ν).D a b ^ 2 =
        γ * u * ((Anderson2D.Evol.clData E γ Y p ν).mass b *
          (Anderson2D.Evol.clData E γ Y p ν).D a b ^ 2) := by
  obtain ⟨-, hmass, hDs, hcol, -⟩ := highRatioSteps_node hγ hY hr
  set d := clData E u γ Y p ν with hd
  set d' := Anderson2D.Evol.clData E γ Y p ν with hd'
  have hC : d.C = d'.C := by
    ext a b
    simp only [hd, hd', RespData.C, RespData.y, of_apply, clData, Anderson2D.Evol.clData]
  have hm : d.m = u / Y := by simp only [hd, clData]
  have hm' : d'.m = 1 / (γ * Y) := by simp only [hd', Anderson2D.Evol.clData]
  have hmr : ∀ a, d.mass a = d'.mass a / (γ * u) := fun a => by
    simp only [hd, hd', RespData.mass, RespData.h, RespData.y, clData, Anderson2D.Evol.clData]
    field_simp
  have hDr : ∀ a b, d.D a b = γ * u * d'.D a b := fun a b => by
    have h1 : 0 < d'.mass a := hmass a
    have h2 : 0 < d'.mass b := hmass b
    simp only [RespData.D, hC, hm, hm', hmr]
    field_simp
  refine ⟨fun a => ?_, fun a b => ?_, fun x => ?_, fun a b => ?_⟩
  · rw [hmr]
    exact div_pos (hmass a) (mul_pos hγ hu)
  · rw [hDr, hDr, hDs a b]
  · rw [← hcol x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hmr, hDr]
    field_simp
  · rw [hmr, hDr]
    field_simp

/-- The largest fourth moment `J₀` of the data of §17.2 and the ratios `X_x` of §17.3 with the
barrier `B/(γu)`: `0 ≤ X_x ≤ J₀/B`, and `J₀ ≤ B/2` if every `X_x ≤ 1/2`. -/
private theorem cleanCompare_J {E u γ Y : ℝ} (hu : 0 < u) (hγ : 0 < γ) (hY : 0 < Y)
    {q : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (hr : IsPositiveRoot (respHam q.1) E (remVar γ q.2) ν) (B : ℝ → ℝ) (hB : 0 < B q.2) :
    ((∀ x, fourthX E γ Y (fun _ => ν) (fun s => B s / (γ * u)) x q ≤ 1 / 2) →
        (clData E u γ Y q ν).J 0 ≤ B q.2 / 2) ∧
      ∀ x, 0 ≤ fourthX E γ Y (fun _ => ν) (fun s => B s / (γ * u)) x q ∧
        fourthX E γ Y (fun _ => ν) (fun s => B s / (γ * u)) x q ≤
          (clData E u γ Y q ν).J 0 / B q.2 := by
  obtain ⟨hmass, -, -, hsq⟩ := cleanCompare_scale (u := u) hu hγ hY hr
  obtain ⟨-, -, hDs', -, -, -, -, hB4, -⟩ := highRatioSteps_node hγ hY hr
  have hγu : 0 < γ * u := mul_pos hγ hu
  set X : Site l → ℝ := fun x => fourthX E γ Y (fun _ => ν) (fun s => B s / (γ * u)) x q with hX
  have hrow : ∀ a, ∑ b, (clData E u γ Y q ν).mass b * (clData E u γ Y q ν).rho a b ^ (2 * 0) *
      (clData E u γ Y q ν).D a b ^ 2 = B q.2 * X a := fun a => by
    simp only [mul_zero, pow_zero, mul_one]
    rw [Finset.sum_congr rfl fun b _ => hsq a b, ← Finset.mul_sum]
    have h1 : ∑ b, (Anderson2D.Evol.clData E γ Y q ν).mass b *
        (Anderson2D.Evol.clData E γ Y q ν).D a b ^ 2 = B q.2 / (γ * u) * X a := by
      rw [Finset.sum_congr rfl fun b _ => by rw [hDs' a b]]
      exact hB4 (fun s => B s / (γ * u)) a (div_pos hB hγu).ne'
    rw [h1]
    field_simp
  have hJ : (clData E u γ Y q ν).J 0 = ⨆ a, B q.2 * X a := by
    simp only [RespData.J, hrow]
  refine ⟨fun h => ?_, fun x => ?_⟩
  · rw [hJ]
    refine ciSup_le fun a => ?_
    have := mul_le_mul_of_nonneg_left (h a) hB.le
    linarith
  · have h0 : 0 ≤ B q.2 * X x := by
      rw [← hrow x]
      refine Finset.sum_nonneg fun b _ => ?_
      simp only [mul_zero, pow_zero, mul_one]
      exact mul_nonneg (hmass b).le (sq_nonneg _)
    refine ⟨nonneg_of_mul_nonneg_right h0 hB, ?_⟩
    change X x ≤ _
    rw [le_div_iff₀ hB, mul_comm, hJ]
    exact le_ciSup (Finite.bddAbove_range fun a => B q.2 * X a) x

/-- At a positive root `𝓛` of the data of §17.2 is symmetric and kills the constants. -/
private theorem cleanCompare_lap {E u γ Y : ℝ} (hu : 0 < u) (hγ : 0 < γ) (hY : 0 < Y)
    {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (hr : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν) :
    (clData E u γ Y p ν).Lapᵀ = (clData E u γ Y p ν).Lap ∧
      (clData E u γ Y p ν).Lap * constProj = 0 := by
  obtain ⟨hmass, hDs, hcol, -⟩ := cleanCompare_scale (u := u) hu hγ hY hr
  set d := clData E u γ Y p ν with hd
  have hm : d.m = u / Y := by simp only [hd, clData]
  have hm0 : 0 < d.m := by rw [hm]; positivity
  have hT : ∀ a b, d.T0 a b = d.mass a * d.mass b * d.D a b := fun a b => by
    have h1 := (hmass a).ne'
    have h2 := (hmass b).ne'
    simp only [RespData.T0, RespData.D]
    field_simp
  have hTs : ∀ a b, d.T0 a b = d.T0 b a := fun a b => by
    rw [hT, hT, hDs a b]
    ring
  have hrow : ∀ a, ∑ b, d.T0 a b = d.mass a := fun a => by
    have h1 : ∑ b, d.T0 a b = d.mass a * ∑ b, d.mass b * d.D b a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hT, hDs a b]
      ring
    rw [h1, hcol a, mul_one]
  have hsym : d.Lapᵀ = d.Lap := by
    rw [RespData.Lap, transpose_sub, diagonal_transpose]
    congr 1
    ext a b
    exact hTs b a
  refine ⟨hsym, ?_⟩
  ext a b
  simp only [RespData.Lap, Matrix.mul_apply, constProj, of_apply, Matrix.zero_apply,
    ← Finset.sum_mul, Matrix.sub_apply, Finset.sum_sub_distrib, diagonal_apply, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, hrow, sub_self, zero_mul]

/-! ### From the inverse forms to the forms -/

/-- A lower form bound `(1 − t)U ≼ 𝓛⁻¹` on the constants, with `UΠ = 0`, forces `𝓛 + Π` to be
invertible. -/
private theorem cleanCompare_det {U Lp : Matrix (Site l) (Site l) ℝ} (hUP : U * constProj = 0)
    {t : ℝ} (h : LoewnerLe ((1 - t) • U) (offConstInv Lp)) : IsUnit (Lp + constProj).det := by
  by_contra h0
  have hK : offConstInv Lp = -constProj := by
    rw [offConstInv, Matrix.nonsing_inv_apply_not_isUnit _ h0, zero_sub]
  set one : Site l → ℝ := fun _ => 1 with hone
  have hN : (0 : ℝ) < Fintype.card (Site l) := by exact_mod_cast Fintype.card_pos
  have hP : constProj *ᵥ one = one := by
    funext a
    have : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne l)
    simp [constProj, mulVec, dotProduct, hone]
    field_simp
  have hU1 : U *ᵥ one = 0 := by
    rw [← hP, mulVec_mulVec, hUP, zero_mulVec]
  have h1 := h one
  rw [hK, smul_mulVec, hU1, smul_zero, dotProduct_zero, neg_mulVec, hP, dotProduct_neg] at h1
  have h2 : one ⬝ᵥ one = Fintype.card (Site l) := by simp [dotProduct, hone]
  linarith

/-- The inversion of `(1 − t)U ≼ 𝒦 ≼ (1 + t)U`, `0 ≤ t ≤ 1/2`, on the range of `Π₀`, `𝒦` the
inverse of `𝓛` there; the inverse of `U` there is `≽ 0`. -/
private theorem cleanCompare_invert {U Lp : Matrix (Site l) (Site l) ℝ} (hUT : Uᵀ = U)
    (hUP : U * constProj = 0) (hUdet : IsUnit (U + constProj).det) (hU0 : LoewnerLe 0 U)
    (hLT : Lpᵀ = Lp) (hLP : Lp * constProj = 0) (hLdet : IsUnit (Lp + constProj).det)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 2)
    (h1 : LoewnerLe ((1 - t) • U) (offConstInv Lp))
    (h2 : LoewnerLe (offConstInv Lp) ((1 + t) • U)) :
    LoewnerLe 0 (offConstInv U) ∧ LoewnerLe ((1 - 2 * t) • offConstInv U) Lp ∧
      LoewnerLe Lp ((1 + 2 * t) • offConstInv U) := by
  obtain ⟨hKP, -, -, hKT⟩ := stb_K hLT hLP hLdet
  obtain ⟨-, -, hKK, hKdet⟩ := stb_offInv hLT hLP hLdet one_ne_zero
  obtain ⟨hRP, hUR, -, hRT⟩ := stb_K hUT hUP hUdet
  have hR0 : LoewnerLe 0 (offConstInv U) := fun f => by
    have h3 := stb_dot_conj (offConstInv U) U f
    rw [hRT, Matrix.mul_assoc, hUR, offConst, Matrix.mul_sub, Matrix.mul_one, hRP, sub_zero] at h3
    have h4 := hU0 (offConstInv U *ᵥ f)
    rw [zero_mulVec, dotProduct_zero] at h4 ⊢
    rw [h3]
    exact h4
  have hA0 : LoewnerLe 0 ((1 - t) • U) := fun f => by
    rw [zero_mulVec, dotProduct_zero, smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h := hU0 f
    rw [zero_mulVec, dotProduct_zero] at h
    exact mul_nonneg (by linarith) h
  have hAT : ((1 - t) • U)ᵀ = (1 - t) • U := by rw [transpose_smul, hUT]
  have hBT : ((1 + t) • U)ᵀ = (1 + t) • U := by rw [transpose_smul, hUT]
  have hAP : ((1 - t) • U) * constProj = 0 := by rw [Matrix.smul_mul, hUP, smul_zero]
  have hBP : ((1 + t) • U) * constProj = 0 := by rw [Matrix.smul_mul, hUP, smul_zero]
  have hK0 : LoewnerLe 0 (offConstInv Lp) := fun f => (hA0 f).trans (h1 f)
  obtain ⟨hs1, hd1, -, -⟩ := stb_offInv hUT hUP hUdet (show 1 - t ≠ 0 by linarith)
  obtain ⟨hs2, -⟩ := stb_offInv hUT hUP hUdet (show 1 + t ≠ 0 by linarith)
  have a1 := loewner_offConstInv_anti hKT hBT hK0 hKP hBP hKdet h2
  have a2 := loewner_offConstInv_anti hAT hKT hA0 hAP hKP hd1 h1
  rw [hKK, hs2] at a1
  rw [hKK, hs1] at a2
  refine ⟨hR0, fun f => (stb_smul_mono hR0 ?_ f).trans (a1 f),
    fun f => (a2 f).trans (stb_smul_mono hR0 ?_ f)⟩
  · rw [inv_eq_one_div, le_div_iff₀ (by linarith)]
    nlinarith
  · rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg ht (by linarith : (0 : ℝ) ≤ 1 - 2 * t)]

/-- For `s ≥ 0` the reference `U_s` of §17.3 is symmetric, kills the constants, is `≽ 0` and
`U_s + Π` is invertible. -/
private theorem cleanCompare_refU {c C Ab B₀ u γ 𝔟 : ℝ} {L : ℕ} [NeZero L] {E : ℝ} {m : ℂ}
    (hc : 0 < c) (hu : 1 ≤ u) (h : EdgeClean Ab B₀ c C u γ 𝔟 L E m) {s : ℝ} (hs : 0 ≤ s) :
    let d0 := clData (l := L) E u γ m.im (0, 0) (fun _ => m)
    let U := refU d0.Lap (d0.β / d0.m) s
    Uᵀ = U ∧ U * constProj = 0 ∧ LoewnerLe 0 U ∧ IsUnit (U + constProj).det := by
  intro d0 U
  have hu0 : 0 < u := by linarith
  have hγ : 0 < γ := h.base.1
  have hγ1 : γ ≤ 1 := (le_mul_of_one_le_right hγ.le hu).trans h.base.2.1
  have hm : FreeRoot L E γ m := h.base.2.2.2.2.2.2.2.2
  have hY := edgeDefs_root_im hγ hm
  obtain ⟨hL0, hRL, hK0⟩ := edgeDefs_lap_zero (l := L) (E := E) hu0 hγ hγ1 hm
  obtain ⟨hLT, hLP⟩ := cleanCompare_lap (u := u) hu0 hγ hY
    (p := ((0 : Site L → ℝ), (0 : ℝ))) (edgeDefs_root_zero hγ hm)
  have hRL' : refL d0.Lap (d0.β / d0.m) 0 = d0.Lap := hRL
  have hLdet : IsUnit (d0.Lap + constProj).det := by
    by_contra h0
    have hK : offConstInv d0.Lap = -constProj := by
      rw [offConstInv, Matrix.nonsing_inv_apply_not_isUnit _ h0, zero_sub]
    have e0 : refU d0.Lap (d0.β / d0.m) 0 = offConstInv d0.Lap := by simp [refU]
    have e : d0.Lap = -constProj := by
      rw [← hRL', refL, e0, hK, offConstInv, neg_add_cancel, Matrix.inv_zero, zero_sub]
    set one : Site L → ℝ := fun _ => 1 with hone
    have hN : (0 : ℝ) < Fintype.card (Site L) := by exact_mod_cast Fintype.card_pos
    have hP : constProj *ᵥ one = one := by
      funext a
      have : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
      simp [constProj, mulVec, dotProduct, hone]
      field_simp
    have h1 : LoewnerLe 0 d0.Lap := hL0
    have h2 := h1 one
    rw [zero_mulVec, dotProduct_zero, e, neg_mulVec, hP, dotProduct_neg] at h2
    have h3 : one ⬝ᵥ one = Fintype.card (Site L) := by simp [dotProduct, hone]
    linarith
  obtain ⟨hKP, -, -, hKT⟩ := stb_K hLT hLP hLdet
  have eU : U = offConstInv d0.Lap + ((d0.β / d0.m)⁻¹ * (Real.exp s - 1)) • offConst := by
    simp only [U, refU]
  have hc₀ : 0 < d0.β / d0.m := by
    have hβ : 0 < d0.β := by
      have e : d0.β = m.im ^ 2 * remVar γ 0 := by simp only [d0, clData]
      rw [e]
      exact mul_pos (pow_pos hY 2) (mul_pos hγ (Real.exp_pos _))
    have hm0 : 0 < d0.m := by
      have e : d0.m = u / m.im := by simp only [d0, clData]
      rw [e]
      exact div_pos hu0 hY
    exact div_pos hβ hm0
  have ha : 0 ≤ (d0.β / d0.m)⁻¹ * (Real.exp s - 1) :=
    mul_nonneg (inv_nonneg.2 hc₀.le) (by linarith [Real.one_le_exp hs])
  have hUT : Uᵀ = U := by
    rw [eU, transpose_add, hKT, transpose_smul, stb_proj.2.2.2.2.2]
  have hUP : U * constProj = 0 := by
    rw [eU, Matrix.add_mul, hKP, Matrix.smul_mul, stb_proj.2.2.1, smul_zero, add_zero]
  refine ⟨hUT, hUP, fun f => ?_, ?_⟩
  · have h1 : LoewnerLe 0 (offConstInv d0.Lap) := hK0
    have h2 := h1 f
    rw [eU, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [zero_mulVec, dotProduct_zero] at h2 ⊢
    exact add_nonneg h2 (mul_nonneg ha (stb_off_form f).1)
  · by_contra h0
    have hK : offConstInv U = -constProj := by
      rw [offConstInv, Matrix.nonsing_inv_apply_not_isUnit _ h0, zero_sub]
    have h1 : U * refL d0.Lap (d0.β / d0.m) s = offConst := (edgeForm_ref hc hu0 h hs le_rfl).1
    have e : refL d0.Lap (d0.β / d0.m) s = offConstInv U := by simp only [refL, U]
    rw [e, hK, Matrix.mul_neg, hUP, neg_zero] at h1
    have h2 : 2 ≤ L := by
      obtain ⟨k, hk⟩ := h.base.2.2.2.2.2.1
      have := NeZero.ne L
      omega
    have h3 := congrFun (congrFun h1 0) 0
    have h4 : (4 : ℝ) ≤ Fintype.card (Site L) := by
      have e : Fintype.card (Site L) = L * L := by
        rw [Fintype.card_prod, ZMod.card]
      have : 4 ≤ L * L := Nat.mul_le_mul h2 h2
      exact_mod_cast e ▸ this
    have h5 : (Fintype.card (Site L) : ℝ)⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) h4
    simp only [Matrix.zero_apply, offConst, Matrix.sub_apply, one_apply_eq, constProj,
      of_apply] at h3
    linarith

/-- At a positive root the forms of §17.3 follow from the forms of the inverse:
`(1 − t)U_s ≼ 𝓛⁻¹ ≼ (1 + t)U_s`, `0 ≤ t ≤ 1/2`, gives `(1 − 2t)𝓛̄_s ≼ 𝓛 ≼ (1 + 2t)𝓛̄_s`, and
`𝓛̄_s ≽ 0`. -/
private theorem cleanCompare_form {c C Ab B₀ u γ 𝔟 : ℝ} {L : ℕ} [NeZero L] {E : ℝ} {m : ℂ}
    (hc : 0 < c) (hu : 1 ≤ u) (h : EdgeClean Ab B₀ c C u γ 𝔟 L E m) {p : (Site L → ℝ) × ℝ}
    {ν : Site L → ℂ} (hr : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν) (hs : 0 ≤ p.2)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    let d := clData E u γ m.im p ν
    let d0 := clData (l := L) E u γ m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    LoewnerLe ((1 - t) • refU d0.Lap c₀ p.2) (offConstInv d.Lap) →
    LoewnerLe (offConstInv d.Lap) ((1 + t) • refU d0.Lap c₀ p.2) →
      LoewnerLe 0 (refL d0.Lap c₀ p.2) ∧ LoewnerLe ((1 - 2 * t) • refL d0.Lap c₀ p.2) d.Lap ∧
        LoewnerLe d.Lap ((1 + 2 * t) • refL d0.Lap c₀ p.2) := by
  intro d d0 c₀ h1 h2
  have hu0 : 0 < u := by linarith
  have hγ : 0 < γ := h.base.1
  have hm : FreeRoot L E γ m := h.base.2.2.2.2.2.2.2.2
  have hY := edgeDefs_root_im hγ hm
  obtain ⟨hUT, hUP, hU0, hUdet⟩ := cleanCompare_refU hc hu h hs
  obtain ⟨hLT, hLP⟩ := cleanCompare_lap (u := u) hu0 hγ hY hr
  have hLdet : IsUnit (d.Lap + constProj).det := cleanCompare_det hUP h1
  have e : refL d0.Lap c₀ p.2 = offConstInv (refU d0.Lap c₀ p.2) := by simp only [refL]
  rw [e]
  exact cleanCompare_invert hUT hUP hUdet hU0 hLT hLP hLdet ht ht' h1 h2

/-! ### The reference `Q̄` of the free data -/

/-- A matrix that multiplies every character by a nonzero number is invertible, and its inverse
multiplies every character by the inverse number. -/
private theorem cleanCompare_inv (A : Matrix (Site l) (Site l) ℂ) (μ : Site l → ℂ)
    (hA : ∀ ξ, A *ᵥ phase l ξ = μ ξ • phase l ξ) (hμ : ∀ ξ, μ ξ ≠ 0) :
    IsUnit A.det ∧ ∀ ξ, A⁻¹ *ᵥ phase l ξ = (μ ξ)⁻¹ • phase l ξ := by
  have hcomm : ∀ k x : Site l, phase l k x = phase l x k := fun k x => by
    simp only [phase, mul_comm]
  have hadd : ∀ k x y : Site l, phase l k (x + y) = phase l k x * phase l k y := fun k x y => by
    simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
    ring
  have hexp : ∀ (x : Site l → ℂ) (a : Site l),
      x a = ∑ k, (((l : ℂ) ^ 2)⁻¹ * ∑ b, x b * phase l k (-b)) * phase l k a := by
    intro x a
    have hsum : ∀ b, ∑ k, phase l k (-b) * phase l k a = if a = b then (l : ℂ) ^ 2 else 0 := by
      intro b
      have e : ∀ k, phase l k (-b) * phase l k a = phase l (a - b) k := fun k => by
        rw [← hadd, neg_add_eq_sub, hcomm]
      simp only [e, phase_sum, sub_eq_zero]
    have hl : (l : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne l
    have h1 : ∑ k, (((l : ℂ) ^ 2)⁻¹ * ∑ b, x b * phase l k (-b)) * phase l k a =
        ((l : ℂ) ^ 2)⁻¹ * ∑ b, x b * ∑ k, phase l k (-b) * phase l k a := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring
    rw [h1]
    simp only [hsum, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    field_simp
  have hsurj : Function.Surjective A.mulVec := by
    intro x
    refine ⟨∑ k, (((l : ℂ) ^ 2)⁻¹ * (∑ b, x b * phase l k (-b)) * (μ k)⁻¹) • phase l k, ?_⟩
    rw [Matrix.mulVec_sum]
    funext a
    rw [Finset.sum_apply, hexp x a]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, hA k, smul_smul, Pi.smul_apply, smul_eq_mul,
      inv_mul_cancel_right₀ (hμ k)]
  have hdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_surjective_iff_isUnit.mp hsurj)
  refine ⟨hdet, fun ξ => ?_⟩
  have h : A *ᵥ ((μ ξ)⁻¹ • phase l ξ) = phase l ξ := by
    rw [Matrix.mulVec_smul, hA, smul_smul, inv_mul_cancel₀ (hμ ξ), one_smul]
  rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, h]

/-- The references of §17.3 at the free data: `‖Q₀‖ ≤ 1`, and for `s ≥ 0` the matrix `1 − Q̄_s`
is invertible with `‖(1 − Q̄_s)⁻¹‖ ≤ 2/min(1, c)`. -/
private theorem cleanCompare_free {c C Ab B₀ u γ 𝔟 : ℝ} {L : ℕ} [NeZero L] {E : ℝ} {m : ℂ}
    (hc : 0 < c) (h : EdgeClean Ab B₀ c C u γ 𝔟 L E m) :
    let d0 := clData (l := L) E u γ m.im (0, 0) (fun _ => m)
    OpNormLe (analyticQ d0.G d0.β) 1 ∧
      ∀ s : ℝ, 0 ≤ s → IsUnit (1 - refQ (analyticQ d0.G d0.β) s).det ∧
        OpNormLe (1 - refQ (analyticQ d0.G d0.β) s)⁻¹ (2 / min 1 c) := by
  intro d0
  have hγ : 0 < γ := h.base.1
  have hFR : FreeRoot L E γ m := h.base.2.2.2.2.2.2.2.2
  have hY := edgeDefs_root_im hγ hFR
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = (E : ℂ) + (γ : ℂ) * m := ⟨_, rfl⟩
  have hG : (fieldPencil (respHam (0 : Site L → ℝ)) E (remVar γ 0) fun _ => m)⁻¹ =
      freeKernel L z := by
    rw [hz]
    exact (typicalImproveSteps_freePencil E γ hγ m hFR).1
  have hQ : analyticQ d0.G d0.β = of fun x y => (γ : ℂ) * freeKernel L z x y ^ 2 := by
    have hY' : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
    have e : remVar γ 0 = γ := by simp [remVar]
    ext x y
    simp only [d0, clData, analyticQ, of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hG, e]
    push_cast
    field_simp
  have hkt : ∀ a b : Site L, freeKernel L z a b = freeKernel L z 0 (b - a) := fun a b => by
    simp only [freeKernel, of_apply, zero_sub, neg_sub]
  have hadd : ∀ k x y : Site L, phase L k (x + y) = phase L k x * phase L k y := fun k x y => by
    simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
    ring
  set q : Site L → ℂ := fun ξ => freeQhat L γ z ξ with hq
  have heig : ∀ ξ, analyticQ d0.G d0.β *ᵥ phase L ξ = q ξ • phase L ξ := by
    intro ξ
    rw [hQ]
    funext a
    simp only [hq, mulVec, dotProduct, of_apply, Pi.smul_apply, smul_eq_mul, freeQhat,
      Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun y => ?_
    rw [Equiv.subRight_apply, hkt a y,
      show phase L ξ y = phase L ξ (y - a) * phase L ξ a by rw [← hadd, sub_add_cancel]]
    ring
  have hq1 : ∀ ξ, ‖q ξ‖ ≤ 1 := by
    intro ξ
    have hzim : z.im = γ * m.im := by simp [hz]
    have hward := freeKernel_ward (L := L) z 0
    have hdiag : freeKernel L z 0 0 = m := by
      rw [freeKernel_diag, hz]
      exact hFR.2.symm
    rw [hdiag, hzim] at hward
    have hsym : ∑ x : Site L, ‖freeKernel L z 0 x‖ ^ 2 =
        ∑ x : Site L, ‖freeKernel L z x 0‖ ^ 2 := by
      refine Fintype.sum_equiv (Equiv.neg (Site L)) _ _ fun x => ?_
      rw [Equiv.neg_apply, hkt (-x) 0, zero_sub, neg_neg]
    have hS : γ * ∑ x : Site L, ‖freeKernel L z 0 x‖ ^ 2 = 1 := by
      rw [hsym]
      have h2 : (γ * ∑ x : Site L, ‖freeKernel L z x 0‖ ^ 2) * m.im = 1 * m.im := by
        linarith
      exact mul_right_cancel₀ hY.ne' h2
    have hph : ∀ x : Site L, ‖phase L ξ x‖ = 1 := fun x => by
      simp [phase, ZMod.stdAddChar_apply]
    calc ‖q ξ‖ ≤ ∑ x : Site L, ‖(γ : ℂ) * freeKernel L z 0 x ^ 2 * phase L ξ x‖ :=
          norm_sum_le _ _
      _ = γ * ∑ x : Site L, ‖freeKernel L z 0 x‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [norm_mul, norm_mul, hph, norm_pow, Complex.norm_real, Real.norm_of_nonneg hγ.le,
            mul_one]
      _ = 1 := hS
  have hgap : ∀ ξ, c ≤ 1 - (q ξ).re := fun ξ => by
    have h1 : c ≤ 1 - (freeQhat L γ (freeZ γ E m) ξ).re := (h.free.symbol.1 ξ).1
    have e : freeZ γ E m = z := by rw [hz, freeZ]
    rwa [e] at h1
  refine ⟨opNormLe_of_phase_eigen _ q 1 heig hq1, fun s hs => ?_⟩
  set t : ℝ := 1 - Real.exp (-s) with ht
  have ht0 : 0 ≤ t := sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hs))
  have ht1 : t < 1 := by
    have := Real.exp_pos (-s)
    linarith
  have htq : ∀ ξ, ‖(t : ℂ) * q ξ‖ ≤ t := fun ξ => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
    exact mul_le_of_le_one_right ht0 (hq1 ξ)
  have h1 : ∀ ξ, 1 - (t : ℂ) * q ξ ≠ 0 := fun ξ h0 => by
    have h2 := htq ξ
    rw [← sub_eq_zero.1 h0, norm_one] at h2
    linarith
  have hA : ∀ ξ, (1 - (t : ℂ) • analyticQ d0.G d0.β) *ᵥ phase L ξ =
      (1 - (t : ℂ) * q ξ) • phase L ξ := fun ξ => by
    rw [sub_mulVec, one_mulVec, smul_mulVec, heig, smul_smul, sub_smul, one_smul]
  obtain ⟨-, hAi⟩ := cleanCompare_inv _ _ hA h1
  have hR : ∀ ξ, refQ (analyticQ d0.G d0.β) s *ᵥ phase L ξ =
      (((Real.exp (-s) : ℝ) : ℂ) * q ξ / (1 - (t : ℂ) * q ξ)) • phase L ξ := fun ξ => by
    rw [refQ, ← ht, ← mulVec_mulVec, hAi ξ, mulVec_smul, smul_mulVec, heig, smul_smul,
      smul_smul]
    congr 1
    field_simp
  have hB : ∀ ξ, (1 - refQ (analyticQ d0.G d0.β) s) *ᵥ phase L ξ =
      ((1 - q ξ) / (1 - (t : ℂ) * q ξ)) • phase L ξ := fun ξ => by
    rw [sub_mulVec, one_mulVec, hR]
    have e : ((Real.exp (-s) : ℝ) : ℂ) = 1 - (t : ℂ) := by
      rw [ht]
      push_cast
      ring
    have e2 : (1 - q ξ) / (1 - (t : ℂ) * q ξ) =
        1 - ((Real.exp (-s) : ℝ) : ℂ) * q ξ / (1 - (t : ℂ) * q ξ) := by
      rw [e, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq (h1 ξ)]
      ring
    rw [e2, sub_smul, one_smul]
  have h2 : ∀ ξ, (1 - q ξ) / (1 - (t : ℂ) * q ξ) ≠ 0 := fun ξ => by
    refine div_ne_zero (fun h0 => ?_) (h1 ξ)
    have h3 := hgap ξ
    rw [← sub_eq_zero.1 h0, Complex.one_re] at h3
    linarith
  obtain ⟨hBdet, hBi⟩ := cleanCompare_inv _ _ hB h2
  refine ⟨hBdet, opNormLe_of_phase_eigen _ _ _ hBi fun ξ => ?_⟩
  have hc1 : 0 < min 1 c := lt_min one_pos hc
  rw [inv_div, norm_div]
  refine div_le_div₀ zero_le_two ?_ hc1 ?_
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith [htq ξ]
  · refine (min_le_right _ _).trans ((hgap ξ).trans ?_)
    have := Complex.re_le_norm (1 - q ξ)
    rwa [Complex.sub_re, Complex.one_re] at this

/-! ### The run -/

/-- The stopped comparison of §17.3: outside probability `u^{−D_*}`, at every node all of whose
predecessors are before the stop, the positive solution continues, and the field, `Q` and `J₀` are
compared with the free data with the rate `b₀`. -/
theorem edgeCompare_run (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∀ Ab B₀ DS aρ : ℝ, 1 ≤ Ab → 40 < B₀ → 0 < DS → 19 ≤ aρ →
    ∃ C₃ Ag u₀ : ℝ, 0 < C₃ ∧ ∀ u γ 𝔟 : ℝ, u₀ ≤ u → ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 → g.MeshCond ((L : ℝ) ^ 2) Ag →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    let d0 := clData (l := L) E u γ m.im (0, 0) (fun _ => m)
    let b₀ := 2 * (𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟))) * (m.im / u)
    ∃ Bad : Set (GridSpace (Site L) n Ωs), (gridMeasure P).real Bad ≤ u ^ (-DS) ∧
      ∀ ω ∉ Bad, ∀ k ≤ n, (∀ j < k, EdgeNode E u γ 𝔟 c ρ m g ω j) →
        (rootPath E γ ρ m g ω k).isSome = true ∧
        IsPositiveRoot (respHam (gridX g γ k ω)) E (remVar γ (gridTime g k))
          ((rootPath E γ ρ m g ω k).getD 0) ∧
        supNorm (fun x => (edgeDk E u γ ρ m g ω k).ν x - m / (m.im : ℂ)) ≤
          C₃ * Real.log u ^ 2 * Real.sqrt b₀ ∧
        OpNormLe (analyticQ (edgeDk E u γ ρ m g ω k).G (edgeDk E u γ ρ m g ω k).β -
          refQ (analyticQ d0.G d0.β) (gridTime g k))
          (C₃ * Real.log u ^ 2 * b₀ ^ (1 / 3 : ℝ)) ∧
        (edgeDk E u γ ρ m g ω k).J 0 ≤
          0.55 * (𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * gridTime g k)) := by
  intro Ab B₀ DS aρ hAb hB₀ hDS haρ
  obtain ⟨uB, hbranch⟩ := edgeNode_branch c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨Ca, Aa, uC, hCa1, hAa0, hcaps⟩ := edgeNode_caps c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨C₂, uD, hC₂, hdrift⟩ := edgeNode_drift c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨Cr, Ar, uR, hCr1, hAr0, hratio⟩ := edgeNode_ratioCaps c C Ab B₀ aρ (1 / 10) 343
    hc hC hAb hB₀ haρ (by norm_num) (by norm_num)
  obtain ⟨C₄, δ, uF, hC₄, hδ, hfour⟩ := edgeStep_ratioNode c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨Cs, uS, hCs, hsn⟩ := edgeStep_node c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨uI, hstart⟩ := edgeStep_start C Ab hC hAb
  set cs : ℝ := min 1 c with hcs
  have hcs0 : 0 < cs := lt_min one_pos hc
  -- the constants
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = 2 * B₀ + DS + 3 := ⟨_, rfl⟩
  have hH0 : 0 < H := by linarith
  obtain ⟨Eg, hEg⟩ : ∃ Eg : ℝ, Eg = Real.exp (48 / (7 * cs)) := ⟨_, rfl⟩
  have hEg0 : 0 < Eg := hEg ▸ Real.exp_pos _
  obtain ⟨Cq, hCq⟩ : ∃ Cq : ℝ, Cq = (1 + 2 * (1 / cs)) * (1 / cs + (1 / cs) ^ 2) := ⟨_, rfl⟩
  have hCq0 : 0 ≤ Cq := by rw [hCq]; positivity
  have hCa0 : 0 < Ca := by linarith
  have hCr0 : 0 < Cr := by linarith
  obtain ⟨sν, hsν⟩ : ∃ x : ℝ, x = Real.sqrt (2 * C₂ * H) := ⟨_, rfl⟩
  obtain ⟨sQ, hsQ⟩ : ∃ x : ℝ, x = Real.sqrt (4 * C₂ * H) := ⟨_, rfl⟩
  have hsν0 : 0 ≤ sν := hsν ▸ Real.sqrt_nonneg _
  have hsQ0 : 0 ≤ sQ := hsQ ▸ Real.sqrt_nonneg _
  have hsν2 : sν ^ 2 = 2 * C₂ * H := by rw [hsν, Real.sq_sqrt (by positivity)]
  have hsQ2 : sQ ^ 2 = 4 * C₂ * H := by rw [hsQ, Real.sq_sqrt (by positivity)]
  obtain ⟨CQ, hCQ⟩ : ∃ x : ℝ,
      x = 8 / 7 * (2 * (sQ + 1) + (C₂ * (Cs + 2) + 1 + Cq)) * Eg := ⟨_, rfl⟩
  have hCQ0 : 0 < CQ := by rw [hCQ]; positivity
  obtain ⟨C₃, hC₃⟩ : ∃ x : ℝ, x = max (2 * Cs + sν + 2) CQ := ⟨_, rfl⟩
  have hC₃0 : 0 < C₃ := hC₃ ▸ lt_max_of_lt_right hCQ0
  have hC₃a : 2 * Cs + sν + 2 ≤ C₃ := hC₃ ▸ le_max_left _ _
  have hC₃b : CQ ≤ C₃ := hC₃ ▸ le_max_right _ _
  have hAb0 : 0 ≤ 10000 * Ab := by linarith
  have h10 : (10 : ℝ) ≤ (10 : ℝ) ^ (10000 * Ab) := by
    calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + 2 / δ + 512 * C₄ * H + 8 * CQ + 6 * Ca + 6 * Cr +
      (600 * Ca ^ 4 + 300 * Cr ^ 4 + 6) + 1 / c + (10 : ℝ) ^ (10000 * Ab) := ⟨_, rfl⟩
  have n1 : 0 ≤ 2 / δ := by positivity
  have n2 : 0 ≤ 512 * C₄ * H := by positivity
  have n3 : 0 ≤ 8 * CQ := by positivity
  have n4 : 0 ≤ 6 * Ca := by positivity
  have n5 : 0 ≤ 6 * Cr := by positivity
  have n6 : 0 ≤ 600 * Ca ^ 4 + 300 * Cr ^ 4 + 6 := by positivity
  have n7 : 0 ≤ 1 / c := by positivity
  have n8 : 0 ≤ (10 : ℝ) ^ (10000 * Ab) := by positivity
  have hK1 : 1 ≤ K := by linarith only [hK, n1, n2, n3, n4, n5, n6, n7, n8]
  have hKa : 2 / δ ≤ K := by linarith only [hK, n2, n3, n4, n5, n6, n7, n8]
  have hKb : 512 * C₄ * H ≤ K := by linarith only [hK, n1, n3, n4, n5, n6, n7, n8]
  have hKc : 8 * CQ ≤ K := by linarith only [hK, n1, n2, n4, n5, n6, n7, n8]
  have hKd : 6 * Ca ≤ K := by linarith only [hK, n1, n2, n3, n5, n6, n7, n8]
  have hKe : 6 * Cr ≤ K := by linarith only [hK, n1, n2, n3, n4, n6, n7, n8]
  have hKf : 600 * Ca ^ 4 + 300 * Cr ^ 4 + 6 ≤ K := by
    linarith only [hK, n1, n2, n3, n4, n5, n7, n8]
  have hKg : 1 / c ≤ K := by linarith only [hK, n1, n2, n3, n4, n5, n6, n8]
  have hKh : (10 : ℝ) ^ (10000 * Ab) ≤ K := by linarith only [hK, n1, n2, n3, n4, n5, n6, n7]
  obtain ⟨uL, hlarge⟩ := edgeStep_large C Ab K hC hAb (by linarith)
  refine ⟨C₃, 8 * (Aa + Ar) + 2 * DS + 40,
    max uL (max uB (max uC (max uD (max uR (max uF (max uS uI)))))), hC₃0, ?_⟩
  intro u γ 𝔟 hu L _ E m h n Ωs _ P _ g hT hmesh ρ d0 b₀
  simp only [max_le_iff] at hu
  obtain ⟨huL, huB, huC, huD, huR, huF, huS, huI⟩ := hu
  have h𝔟 : 0 < 𝔟 := h.base.2.2.1
  have h𝔟2 : 𝔟 ≤ 2 * u := h.base.2.2.2.1
  have hub : u ≤ 𝔟 ^ Ab := h.base.2.2.2.2.1
  obtain ⟨hKu, hΛ1, h𝔟1, hT0, hTΛ, hsm⟩ := hlarge u 𝔟 huL h𝔟 h𝔟2 hub
  set Λ : ℝ := Real.log u with hΛ
  have hu1 : 1 ≤ u := hK1.trans hKu
  have hu0 : 0 < u := by linarith
  have hγ : 0 < γ := h.base.1
  have hγ1 : γ ≤ 1 := (le_mul_of_one_le_right hγ.le hu1).trans h.base.2.1
  have hYc : c ≤ m.im := h.free.im_ge
  have hY0 : 0 < m.im := hc.trans_le hYc
  have hYC : m.im ≤ C := h.free.im_le
  have hFR : FreeRoot L E γ m := h.base.2.2.2.2.2.2.2.2
  set V : ℝ := (L : ℝ) ^ 2 with hVdef
  have hV64 : u ^ 64 ≤ V := by
    have h1 : u ^ 63 ≤ γ * V := h.base.2.2.2.2.2.2.1
    calc u ^ 64 = u * u ^ 63 := by ring
      _ ≤ u * (γ * V) := mul_le_mul_of_nonneg_left h1 hu0.le
      _ = (γ * u) * V := by ring
      _ ≤ 1 * V := mul_le_mul_of_nonneg_right h.base.2.1 (sq_nonneg _)
      _ = V := one_mul _
  have huV : u ≤ V := (le_self_pow₀ hu1 (by norm_num)).trans hV64
  have hV1 : 1 ≤ V := hu1.trans huV
  have hV0 : 0 < V := by linarith
  have hVC : V ≤ u ^ (2 * B₀ + 2) := by
    have h1 : (L : ℝ) ≤ u ^ (B₀ + 1) := h.base.2.2.2.2.2.2.2.1
    calc V ≤ (u ^ (B₀ + 1)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      _ = u ^ (2 * B₀ + 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
          ring_nf
  -- the rate `b₀`
  set a : ℝ := 𝔟 ^ (0.0032 : ℝ) with ha
  have ha1 : 1 ≤ a := Real.one_le_rpow h𝔟1 (by norm_num)
  have ha0 : 0 < a := by linarith
  set T : ℝ := dExp * Real.log 𝔟 with hTdef
  have heT : 1 ≤ Real.exp (7 * T) := Real.one_le_exp (by linarith)
  have hae : 1 ≤ a * Real.exp (7 * T) := one_le_mul_of_one_le_of_one_le ha1 heT
  have hb₀ : b₀ = 2 * (a * Real.exp (7 * T)) * (m.im / u) := rfl
  have hb0 : 0 < b₀ := by
    rw [hb₀]
    exact mul_pos (mul_pos two_pos (by linarith)) (div_pos hY0 hu0)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = b₀ ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have ht0 : 0 < t := ht ▸ Real.rpow_pos_of_pos hb0 _
  have hbt : b₀ = t ^ 3 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
    norm_num
  have hKt : K * (Λ ^ 2 * t) ≤ 1 := by
    rw [ht]
    exact hsm m.im hY0 hYC
  have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ1
  have hΛ0 : 0 < Λ := by linarith only [hΛ1]
  have hΛt0 : 0 < Λ ^ 2 * t := by positivity
  have hKsub : ∀ x : ℝ, x ≤ K → x * (Λ ^ 2 * t) ≤ 1 := fun x hx =>
    (mul_le_mul_of_nonneg_right hx hΛt0.le).trans hKt
  have htΛ : t ≤ Λ ^ 2 * t := le_mul_of_one_le_left ht0.le hΛ2
  have ht1 : t ≤ 1 := by
    have h1 := hKsub 1 hK1
    rw [one_mul] at h1
    exact htΛ.trans h1
  have hs0 : 0 < Real.sqrt b₀ := Real.sqrt_pos.2 hb0
  have hst : Real.sqrt b₀ ≤ t := by
    rw [Real.sqrt_le_iff]
    refine ⟨ht0.le, ?_⟩
    rw [hbt]
    exact pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
  have hb1 : b₀ ≤ 1 := hbt ▸ pow_le_one₀ ht0.le ht1
  have hbs : b₀ ≤ Real.sqrt b₀ := Real.le_sqrt_of_sq_le (by
    calc b₀ ^ 2 ≤ b₀ ^ 1 := pow_le_pow_of_le_one hb0.le hb1 one_le_two
      _ = b₀ := pow_one _)
  have hb23 : b₀ ^ (2 / 3 : ℝ) = t ^ 2 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
    norm_num
  have hV3 : V ^ (-3 : ℝ) ≤ b₀ := by
    have huc : 1 ≤ c * u := by
      have h1 := hKg.trans hKu
      rw [div_le_iff₀ hc] at h1
      linarith only [h1]
    have h1 : V ^ (-3 : ℝ) ≤ c / u := by
      rw [Real.rpow_neg hV0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h2 : u ^ 2 ≤ V ^ 3 := by
        calc u ^ 2 ≤ u ^ 64 := pow_le_pow_right₀ hu1 (by norm_num)
          _ ≤ V := hV64
          _ ≤ V ^ 3 := le_self_pow₀ hV1 (by norm_num)
      refine (inv_anti₀ (by positivity) h2).trans ?_
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hu0]
      nlinarith only [huc, hu0]
    refine h1.trans ?_
    have h3 : c / u ≤ m.im / u := div_le_div_of_nonneg_right hYc hu0.le
    have h4 : 0 ≤ m.im / u := (div_pos hY0 hu0).le
    have h5 : 1 ≤ 2 * (a * Real.exp (7 * T)) := by linarith only [hae]
    rw [hb₀]
    exact h3.trans (le_mul_of_one_le_left h4 h5)
  have hV32 : V ^ (-3 : ℝ) ≤ 1 / 1000 := by
    have h1 : (10 : ℝ) ≤ V := (h10.trans hKh).trans (hKu.trans huV)
    rw [Real.rpow_neg hV0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      one_div]
    refine inv_anti₀ (by norm_num) ?_
    calc (1000 : ℝ) = 10 ^ 3 := by norm_num
      _ ≤ V ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
  have h𝔟s : 𝔟 ^ (-(0.0001 : ℝ)) ≤ 1 / 10 := by
    have h1 : ((10 : ℝ) ^ (10000 : ℝ)) ^ Ab ≤ 𝔟 ^ Ab := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      exact hKh.trans (hKu.trans hub)
    have h2 : (10 : ℝ) ^ (10000 : ℝ) ≤ 𝔟 :=
      (Real.rpow_le_rpow_iff (Real.rpow_nonneg (by norm_num) _) h𝔟.le (by linarith)).1 h1
    have h3 : (10 : ℝ) ≤ 𝔟 ^ (0.0001 : ℝ) := by
      have e : ((10 : ℝ) ^ (10000 : ℝ)) ^ (0.0001 : ℝ) = 10 := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10),
          show (10000 : ℝ) * 0.0001 = 1 by norm_num, Real.rpow_one]
      exact e.symm.le.trans
        (Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h2 (by norm_num))
    rw [Real.rpow_neg h𝔟.le, one_div]
    exact inv_anti₀ (by norm_num) h3
  rw [← ht]
  -- the grid
  obtain ⟨hg0, -, hΔ0, hΔmesh, hssum, -, hsb⟩ := lateSteps_grid g
  have hsT : ∀ j, gridTime g j ≤ T := fun j => (hsb j).2.trans_eq hT
  have hsΛ : ∀ j, gridTime g j ≤ Λ := fun j => (hsT j).trans hTΛ
  have hTΛ' : g.time (Fin.last n) ≤ Λ := hT.trans_le hTΛ
  have hTV : g.time (Fin.last n) ≤ V := by
    have := Real.log_le_sub_one_of_pos hu0
    linarith only [this, hTΛ', huV, hΛ]
  have hv : ∀ j, 0 ≤ g.stepVarN γ j ∧
      g.stepVarN γ j ≤ remVar γ (gridTime g j) * (gridTime g (j + 1) - gridTime g j) := fun j =>
    ⟨(tsEvent_stepVar g hγ.le j).1, (tsEvent_stepVar g hγ.le j).2.1⟩
  -- the data at the nodes
  set νr : GridSpace (Site L) n Ωs → ℕ → Site L → ℂ := fun ω j =>
    (rootPath E γ ρ m g ω j).getD 0 with hνr
  set pt : GridSpace (Site L) n Ωs → ℕ → (Site L → ℝ) × ℝ := fun ω j =>
    (gridX g γ j ω, gridTime g j) with hpt
  set dd : GridSpace (Site L) n Ωs → ℕ → RespData L := fun ω j =>
    clData E u γ m.im (pt ω j) (νr ω j) with hdd
  have hddk : ∀ ω j, edgeDk E u γ ρ m g ω j = dd ω j := fun ω j => by
    simp only [edgeDk, hdd, hpt, hνr]
  set B : ℝ → ℝ := tsCompareSteps_barrier a with hB
  obtain ⟨hBc, hBlo, hBd, hBge, hBle⟩ := cleanCompare_barrier ha1
  set B' : ℝ → ℝ := fun s => B s / (γ * u) with hB'
  have hm : ∀ ω j, (dd ω j).m = u / m.im := fun ω j => by simp only [hdd, clData]
  have hum : 0 < u / m.im := div_pos hu0 hY0
  have hBpos : ∀ s, 0 < B s := fun s => lt_of_lt_of_le (by norm_num) (hBlo s)
  have hBb : ∀ j, B (gridTime g j) / (u / m.im) ≤ b₀ := fun j => by
    have h1 := hBle (gridTime g j) (hsb j).1
    have h2 : a * Real.exp (7 * gridTime g j) ≤ a * Real.exp (7 * T) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith only [hsT j])) ha0.le
    rw [hb₀, div_div_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (div_pos hY0 hu0).le
    linarith only [h1, h2, hae]
  have hBb0 : ∀ j, 0 ≤ B (gridTime g j) / (u / m.im) := fun j => (div_pos (hBpos _) hum).le
  have hBt : ∀ j, (B (gridTime g j) / (u / m.im)) ^ (1 / 3 : ℝ) ≤ t := fun j =>
    (Real.rpow_le_rpow (hBb0 j) (hBb j) (by norm_num)).trans_eq ht.symm
  -- the gate
  set G : ℕ → Set (GridSpace (Site L) n Ωs) := fun j =>
    {ω | EdgeNode E u γ 𝔟 c ρ m g ω j} with hG
  have hGm : ∀ j, MeasurableSet[gridPast j] (G j) := fun j =>
    edgeNode_measurable E u γ 𝔟 c ρ m g j
  have hmar : ∀ j, ∀ ω ∈ G j, comparisonNode_margin E u γ c m (pt ω j) (νr ω j) :=
    fun j ω hω => hω.1.2
  have hJB : ∀ j, ∀ ω ∈ G j, (dd ω j).J 0 ≤ B (gridTime g j) := fun j ω hω => by
    have h1 : (dd ω j).J 0 ≤ a * Real.exp (7 * gridTime g j) := by
      rw [← hddk]
      exact hω.2
    exact h1.trans (hBge _)
  have hbr := fun j ω (hω : ω ∈ G j) => hbranch u γ 𝔟 huB L E m h (pt ω j) (νr ω j)
    (hsb j).1 (hsΛ j) (hmar j ω hω)
  have hcp := fun j ω (hω : ω ∈ G j) => hcaps u γ 𝔟 huC L E m h (pt ω j) (νr ω j)
    (hsb j).1 (hsΛ j) (hmar j ω hω)
  have hdr := fun j ω (hω : ω ∈ G j) => hdrift u γ 𝔟 huD L E m h (pt ω j) (νr ω j)
    (hsb j).1 (hsΛ j) (hmar j ω hω)
  have hrt := fun j ω (hω : ω ∈ G j) => hratio u γ 𝔟 huR L E m h B hBc hBlo hBd
    (pt ω j) (νr ω j) (hsb j).1 (hsΛ j) (hmar j ω hω)
  have hfix : ∀ j, ∀ ω ∈ G j, (contStep E γ ρ (pt ω j) (νr ω j)).getD 0 = νr ω j :=
    fun j ω hω => (hbr j ω hω).2.1
  have hnode : ∀ j, ∀ ω ∈ G j, (dd ω j).J 0 / (dd ω j).m ≤ b₀ ∧
      bQty (dd ω j) ≤ Cs * Λ * Real.sqrt b₀ := fun j ω hω => by
    have h1 := hsn u γ 𝔟 huS L E m h n Ωs g hTΛ' ω j (hsT j) hω
    rw [hddk] at h1
    exact h1
  have hvb : ∀ j, ∀ ω ∈ G j, supNorm (dd ω j).v ≤ Cs * Λ * Real.sqrt b₀ := fun j ω hω => by
    refine le_trans ?_ (hnode j ω hω).2
    simp only [bQty]
    linarith only [Real.sqrt_nonneg ((dd ω j).J 0 / (dd ω j).m), tsEvent_opNorm_nonneg (dd ω j).Vc]
  have hε0 : ∀ j, ∀ ω ∈ G j, 0 ≤ (dd ω j).J 0 / (dd ω j).m := fun j ω hω => by
    have hmass := (cleanCompare_scale (u := u) hu0 hγ hY0 (hmar j ω hω).1).1
    refine div_nonneg (Real.iSup_nonneg fun x => Finset.sum_nonneg fun y _ => ?_) ?_
    · simp only [mul_zero, pow_zero, mul_one]
      exact mul_nonneg (hmass y).le (sq_nonneg _)
    · rw [hm]
      exact hum.le
  -- the brackets
  have hbrν : ∀ j, ∀ ω ∈ G j,
      OpNormLe ((g.stepVarN γ j : ℂ) • ∑ y, (comparisonStep_lin
          (comparisonNode_fn E u γ m.im ρ (fun d => diagonal d.ν) (νr ω j)) (pt ω j) y)ᴴ *
        comparisonStep_lin (comparisonNode_fn E u γ m.im ρ (fun d => diagonal d.ν) (νr ω j))
          (pt ω j) y) (C₂ * b₀ * (gridTime g (j + 1) - gridTime g j)) ∧
      OpNormLe ((g.stepVarN γ j : ℂ) • ∑ y, comparisonStep_lin
          (comparisonNode_fn E u γ m.im ρ (fun d => diagonal d.ν) (νr ω j)) (pt ω j) y *
        (comparisonStep_lin (comparisonNode_fn E u γ m.im ρ (fun d => diagonal d.ν) (νr ω j))
          (pt ω j) y)ᴴ) (C₂ * b₀ * (gridTime g (j + 1) - gridTime g j)) := fun j ω hω => by
    have h1 : ∀ x, ∑ y, ‖noiseM γ (comparisonNode_fn E u γ m.im ρ (fun d => diagonal d.ν)
        (νr ω j)) (pt ω j) y x x‖ ^ 2 ≤ C₂ * ((dd ω j).J 0 / (dd ω j).m) := (hdr j ω hω).2.1
    refine cleanCompare_diagBr hγ (F := comparisonNode_fn E u γ m.im ρ (fun d => diagonal d.ν)
      (νr ω j)) (fun q x y hxy => ?_) (pt ω j) (hv j).1 (hv j).2 fun x => ?_
    · simp only [comparisonNode_fn, diagonal_apply_ne _ hxy]
    · rw [← cleanCompare_noise_sq hγ.le]
      exact (h1 x).trans (mul_le_mul_of_nonneg_left (hnode j ω hω).1 hC₂.le)
  have hb₂ : ∀ j, ∀ ω ∈ G j, C₂ * (((dd ω j).J 0 / (dd ω j).m) ^ (2 / 3 : ℝ) +
      (dd ω j).J 0 / (dd ω j).m) ≤ 2 * C₂ * t ^ 2 := fun j ω hω => by
    have h1 : ((dd ω j).J 0 / (dd ω j).m) ^ (2 / 3 : ℝ) ≤ t ^ 2 := by
      rw [← hb23]
      exact Real.rpow_le_rpow (hε0 j ω hω) (hnode j ω hω).1 (by norm_num)
    have h2 : (dd ω j).J 0 / (dd ω j).m ≤ t ^ 2 := by
      refine (hnode j ω hω).1.trans ?_
      rw [hbt]
      exact pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
    calc _ ≤ C₂ * (t ^ 2 + t ^ 2) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC₂.le
      _ = _ := by ring
  have hbrQ : ∀ j, ∀ ω ∈ G j,
      OpNormLe ((g.stepVarN γ j : ℂ) • ∑ y, (comparisonStep_lin
          (comparisonNode_fn E u γ m.im ρ (fun d => analyticQ d.G d.β) (νr ω j)) (pt ω j) y)ᴴ *
        comparisonStep_lin (comparisonNode_fn E u γ m.im ρ (fun d => analyticQ d.G d.β)
          (νr ω j)) (pt ω j) y) (2 * C₂ * t ^ 2 * (gridTime g (j + 1) - gridTime g j)) ∧
      OpNormLe ((g.stepVarN γ j : ℂ) • ∑ y, comparisonStep_lin
          (comparisonNode_fn E u γ m.im ρ (fun d => analyticQ d.G d.β) (νr ω j)) (pt ω j) y *
        (comparisonStep_lin (comparisonNode_fn E u γ m.im ρ (fun d => analyticQ d.G d.β)
          (νr ω j)) (pt ω j) y)ᴴ) (2 * C₂ * t ^ 2 * (gridTime g (j + 1) - gridTime g j)) :=
    fun j ω hω => by
      have h0 : 0 ≤ C₂ * (((dd ω j).J 0 / (dd ω j).m) ^ (2 / 3 : ℝ) +
          (dd ω j).J 0 / (dd ω j).m) :=
        mul_nonneg hC₂.le (add_nonneg (Real.rpow_nonneg (hε0 j ω hω) _) (hε0 j ω hω))
      have h1 : OpNormLe (∑ y, (noiseM γ (comparisonNode_fn E u γ m.im ρ
          (fun d => analyticQ d.G d.β) (νr ω j)) (pt ω j) y)ᴴ *
            noiseM γ (comparisonNode_fn E u γ m.im ρ (fun d => analyticQ d.G d.β) (νr ω j))
              (pt ω j) y) (C₂ * (((dd ω j).J 0 / (dd ω j).m) ^ (2 / 3 : ℝ) +
                (dd ω j).J 0 / (dd ω j).m)) := (hdr j ω hω).2.2.2.1
      have h2 : OpNormLe (∑ y, noiseM γ (comparisonNode_fn E u γ m.im ρ
          (fun d => analyticQ d.G d.β) (νr ω j)) (pt ω j) y *
            (noiseM γ (comparisonNode_fn E u γ m.im ρ (fun d => analyticQ d.G d.β) (νr ω j))
              (pt ω j) y)ᴴ) (C₂ * (((dd ω j).J 0 / (dd ω j).m) ^ (2 / 3 : ℝ) +
                (dd ω j).J 0 / (dd ω j).m)) := (hdr j ω hω).2.2.2.2.1
      exact cleanCompare_br hγ _ (pt ω j) (hv j).1 (hv j).2 (by positivity)
        (tsEvent_op_mono h0 (hb₂ j ω hω) h1) (tsEvent_op_mono h0 (hb₂ j ω hω) h2)
  -- the ratio at the gated nodes
  have hnd : ∀ j, ∀ ω ∈ G j, ∀ x : Site L,
      tsCompareSteps_ratio E γ m.im ρ B' (νr ω j) (pt ω j) x x =
          (fourthX E γ m.im (fun _ => νr ω j) B' x (pt ω j) : ℂ) ∧
        (genM γ (tsCompareSteps_ratio E γ m.im ρ B' (νr ω j)) (pt ω j) x x).re ≤
          -(15 / 11) * fourthX E γ m.im (fun _ => νr ω j) B' x (pt ω j) + 1 / 8 ∧
        remVar γ (gridTime g j) * ∑ y, ‖comparisonStep_lin
          (tsCompareSteps_ratio E γ m.im ρ B' (νr ω j)) (pt ω j) y x x‖ ^ 2 ≤
            C₄ * (B (gridTime g j) / (dd ω j).m) ^ (1 / 3 : ℝ) := fun j ω hω x => by
    refine hfour u γ 𝔟 huF L E m h a ha1 (pt ω j) (νr ω j) (hsb j).1 (hsΛ j) (hmar j ω hω)
      (hJB j ω hω) ?_ x
    change (1 + Λ) * (B (gridTime g j) / (dd ω j).m) ^ (1 / 3 : ℝ) ≤ δ
    rw [hm]
    have h1 := hKsub (2 / δ) hKa
    rw [div_mul_eq_mul_div, div_le_one hδ] at h1
    have h2 : (1 + Λ) * (B (gridTime g j) / (u / m.im)) ^ (1 / 3 : ℝ) ≤ 2 * Λ ^ 2 * t :=
      mul_le_mul (by nlinarith only [hΛ1]) (hBt j) (Real.rpow_nonneg (hBb0 j) _) (by positivity)
    linarith only [h1, h2]
  have hoffX : ∀ ω j q x y, x ≠ y → tsCompareSteps_ratio E γ m.im ρ B' (νr ω j) q x y = 0 :=
    fun ω j q x y hxy => by simp only [tsCompareSteps_ratio, diagonal_apply_ne _ hxy]
  have hbrX : ∀ j, ∀ ω ∈ G j,
      OpNormLe ((g.stepVarN γ j : ℂ) • ∑ y, (comparisonStep_lin
          (tsCompareSteps_ratio E γ m.im ρ B' (νr ω j)) (pt ω j) y)ᴴ *
        comparisonStep_lin (tsCompareSteps_ratio E γ m.im ρ B' (νr ω j)) (pt ω j) y)
          (C₄ * t * (gridTime g (j + 1) - gridTime g j)) ∧
      OpNormLe ((g.stepVarN γ j : ℂ) • ∑ y, comparisonStep_lin
          (tsCompareSteps_ratio E γ m.im ρ B' (νr ω j)) (pt ω j) y *
        (comparisonStep_lin (tsCompareSteps_ratio E γ m.im ρ B' (νr ω j)) (pt ω j) y)ᴴ)
          (C₄ * t * (gridTime g (j + 1) - gridTime g j)) := fun j ω hω => by
    refine cleanCompare_diagBr hγ (hoffX ω j) (pt ω j) (hv j).1 (hv j).2 fun x => ?_
    refine (hnd j ω hω x).2.2.trans (mul_le_mul_of_nonneg_left ?_ hC₄.le)
    rw [hm]
    exact hBt j
  -- the three expansions
  have hmeshA : g.MeshCond V (8 * Aa + 2 * DS + 40) :=
    le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith only [hAr0]))
  have hmeshR : g.MeshCond V (8 * Ar + 2 * DS + 40) :=
    le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith only [hAa0]))
  have hsumΔ : ∀ x : ℝ, 0 ≤ x → ∑ j ∈ Finset.range n, x * (gridTime g (j + 1) - gridTime g j) ≤
      x * Λ := fun x hx => by
    rw [← Finset.mul_sum, hssum]
    exact mul_le_mul_of_nonneg_left (hsΛ n) hx
  have hσν : 0 < Real.sqrt (C₂ * b₀ * Λ) := Real.sqrt_pos.2 (by positivity)
  have hσQ : 0 < Real.sqrt (2 * C₂ * t ^ 2 * Λ) := Real.sqrt_pos.2 (by positivity)
  have hσX : 0 < Real.sqrt (C₄ * t * Λ) := Real.sqrt_pos.2 (by positivity)
  have hlν0 : 0 ≤ sν * (Λ * Real.sqrt b₀) := by positivity
  have hlQ0 : 0 ≤ sQ * (Λ * t) := by positivity
  have h6Ca : 6 * Ca ≤ V := hKd.trans (hKu.trans huV)
  have h6Cr : 6 * Cr ≤ V := hKe.trans (hKu.trans huV)
  obtain ⟨Bν, hPν, hBν⟩ := tsCompareSteps_observable P g E ρ m hγ hγ1 hCa1 hAa0 hDS.le
    h6Ca hmeshA hTV hσν hlν0 G hGm
    (Φ := comparisonNode_fn E u γ m.im ρ (fun d => diagonal d.ν))
    (fun s x y => (cleanCompare_meas E u γ m.im ρ s x y).1)
    (fun j ω hω x y => (hcp j ω hω).2 (fun d => diagonal d.ν)
      (Or.inl (by simp [Anderson2D.Evol.comparisonNode_obs])) x y)
    (fun j => C₂ * b₀ * (gridTime g (j + 1) - gridTime g j))
    (fun j => mul_nonneg (by positivity) (hΔ0 j))
    ((hsumΔ _ (by positivity)).trans_eq (Real.sq_sqrt (by positivity)).symm) hbrν
  obtain ⟨BQ, hPQ, hBQ⟩ := tsCompareSteps_observable P g E ρ m hγ hγ1 hCa1 hAa0 hDS.le
    h6Ca hmeshA hTV hσQ hlQ0 G hGm
    (Φ := comparisonNode_fn E u γ m.im ρ (fun d => analyticQ d.G d.β))
    (fun s x y => (cleanCompare_meas E u γ m.im ρ s x y).2)
    (fun j ω hω x y => (hcp j ω hω).2 (fun d => analyticQ d.G d.β)
      (Or.inl (by simp [Anderson2D.Evol.comparisonNode_obs])) x y)
    (fun j => 2 * C₂ * t ^ 2 * (gridTime g (j + 1) - gridTime g j))
    (fun j => mul_nonneg (by positivity) (hΔ0 j))
    ((hsumΔ _ (by positivity)).trans_eq (Real.sq_sqrt (by positivity)).symm) hbrQ
  obtain ⟨BX, hPX, hBX⟩ := tsCompareSteps_observable P g E ρ m hγ hγ1 hCr1 hAr0 hDS.le
    h6Cr hmeshR hTV hσX (show (0 : ℝ) ≤ 1 / 16 by norm_num) G hGm
    (Φ := tsCompareSteps_ratio E γ m.im ρ B') (cleanCompare_ratio_meas hγ hY0 B')
    (fun j ω hω => hrt j ω hω)
    (fun j => C₄ * t * (gridTime g (j + 1) - gridTime g j))
    (fun j => mul_nonneg (by positivity) (hΔ0 j))
    ((hsumΔ _ (by positivity)).trans_eq (Real.sq_sqrt (by positivity)).symm) hbrX
  refine ⟨Bν ∪ BQ ∪ BX, ?_, ?_⟩
  · -- the failure probability
    have hexp : ∀ x : ℝ, x ≤ -(H * Λ) → 2 * V * Real.exp x ≤ 2 * u ^ (-(DS + 1)) := fun x hx => by
      have h1 : Real.exp x ≤ u ^ (-H) := by
        rw [Real.rpow_def_of_pos hu0]
        exact Real.exp_le_exp.2 (by rw [← hΛ]; linarith only [hx])
      calc 2 * V * Real.exp x ≤ 2 * u ^ (2 * B₀ + 2) * u ^ (-H) := by gcongr
        _ = 2 * u ^ (-(DS + 1)) := by
            rw [mul_assoc, ← Real.rpow_add hu0, hH]
            ring_nf
    have hVD : V ^ (-(DS + 1)) ≤ u ^ (-(DS + 1)) :=
      Real.rpow_le_rpow_of_nonpos hu0 huV (by linarith only [hDS])
    have e1 := hexp (-(sν * (Λ * Real.sqrt b₀)) ^ 2 / (2 * Real.sqrt (C₂ * b₀ * Λ) ^ 2)) (by
      rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow, hsν2, Real.sq_sqrt hb0.le]
      refine le_of_eq ?_
      field_simp)
    have e2 := hexp (-(sQ * (Λ * t)) ^ 2 / (2 * Real.sqrt (2 * C₂ * t ^ 2 * Λ) ^ 2)) (by
      rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow, hsQ2]
      refine le_of_eq ?_
      field_simp
      ring)
    have e3 := hexp (-(1 / 16) ^ 2 / (2 * Real.sqrt (C₄ * t * Λ) ^ 2)) (by
      rw [Real.sq_sqrt (by positivity), neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      have h1 := hKsub (512 * C₄ * H) hKb
      nlinarith only [h1, hΛ1])
    have u1 : (gridMeasure P).real (Bν ∪ BQ ∪ BX) ≤
        (gridMeasure P).real (Bν ∪ BQ) + (gridMeasure P).real BX := measureReal_union_le _ _
    have u2 : (gridMeasure P).real (Bν ∪ BQ) ≤
        (gridMeasure P).real Bν + (gridMeasure P).real BQ := measureReal_union_le _ _
    have hCaV := mul_le_mul_of_nonneg_left hVD (show 0 ≤ 300 * Ca ^ 4 by positivity)
    have hCrV := mul_le_mul_of_nonneg_left hVD (show 0 ≤ 300 * Cr ^ 4 by positivity)
    have htot : (gridMeasure P).real (Bν ∪ BQ ∪ BX) ≤
        (600 * Ca ^ 4 + 300 * Cr ^ 4 + 6) * u ^ (-(DS + 1)) := by
      linarith only [u1, u2, hPν, hPQ, hPX, e1, e2, e3, hCaV, hCrV]
    refine htot.trans ?_
    calc (600 * Ca ^ 4 + 300 * Cr ^ 4 + 6) * u ^ (-(DS + 1)) ≤ u * u ^ (-(DS + 1)) :=
          mul_le_mul_of_nonneg_right (hKf.trans hKu) (Real.rpow_nonneg hu0.le _)
      _ = u ^ (1 + -(DS + 1)) := by rw [Real.rpow_add hu0, Real.rpow_one]
      _ = u ^ (-DS) := by ring_nf
  -- the comparison off the failure events
  intro ω hω k hk hnodes
  have hGk : ∀ j < k, ω ∈ G j := hnodes
  simp only [Set.mem_union, not_or] at hω
  obtain ⟨⟨hων, hωQ⟩, hωX⟩ := hω
  obtain ⟨hball, Nν, Rν, hNν0, hNν, hRν0, hRν, hsν'⟩ := hBν ω hων
  obtain ⟨-, NQ, RQ, hNQ0, hNQ, hRQ0, hRQ, hsQ'⟩ := hBQ ω hωQ
  obtain ⟨-, NX, RX, hNX0, hNX, hRX0, hRX, hsX⟩ := hBX ω hωX
  -- the root continues
  have hstep : ∀ j < k, rootPath E γ ρ m g ω (j + 1) =
      some ((contStep E γ ρ (pt ω (j + 1)) (νr ω j)).getD 0) := fun j hj => by
    have hG' : ω ∈ G j := hGk j hj
    have hroot : rootPath E γ ρ m g ω j = some (νr ω j) := by
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hG'.1.1
      simp only [hνr]
      rw [hw, Option.getD_some]
    refine rootPath_succ_eq E γ ρ m g ω j _ hroot ((hcp j ω hG').1 _ ?_)
    simp only [Set.mem_ofPred_eq, hpt]
    rw [abs_of_nonneg (hΔ0 j)]
    exact hball j (hj.trans_le hk)
  have hnext : ∀ j < k, (contStep E γ ρ (pt ω (j + 1)) (νr ω j)).getD 0 = νr ω (j + 1) :=
    fun j hj => by
      have e : νr ω (j + 1) = (rootPath E γ ρ m g ω (j + 1)).getD 0 := by simp only [hνr]
      rw [e, hstep j hj, Option.getD_some]
  obtain ⟨hZ0, -⟩ := lateSteps_node0 g γ ω
  have hpt0 : pt ω 0 = (0, 0) := by simp only [hpt, hZ0, hg0]
  have hr0 : rootPath E γ ρ m g ω 0 = contStep E γ ρ (0, 0) (fun _ => m) := by
    simp only [rootPath, hZ0, hg0]
  have hM0 : comparisonNode_margin E u γ c m ((0 : Site L → ℝ), 0) (fun _ => m) :=
    edgeDefs_margin_zero hu0 hγ hγ1 hFR
  have hsome0 : (rootPath E γ ρ m g ω 0).isSome = true := by
    rw [hr0]
    refine (hcaps u γ 𝔟 huC L E m h (0, 0) (fun _ => m) le_rfl hΛ0.le hM0).1 (0, 0) ?_
    simp only [Set.mem_ofPred_eq, sub_self, norm_zero, abs_zero, add_zero]
    positivity
  have hν0 : νr ω 0 = fun _ => m := by
    have e : νr ω 0 = (rootPath E γ ρ m g ω 0).getD 0 := by simp only [hνr]
    rw [e, hr0]
    exact (hbranch u γ 𝔟 huB L E m h (0, 0) (fun _ => m) le_rfl hΛ0.le hM0).2.1
  have hsomek : (rootPath E γ ρ m g ω k).isSome = true := by
    cases k with
    | zero => exact hsome0
    | succ j => rw [hstep j (Nat.lt_succ_self j), Option.isSome_some]
  have hrootk : IsPositiveRoot (respHam (gridX g γ k ω)) E (remVar γ (gridTime g k)) (νr ω k) := by
    have e : νr ω k = (rootPath E γ ρ m g ω k).getD 0 := by simp only [hνr]
    rw [e]
    exact tsEventMeas_root E γ ρ m g ω k hsomek
  have hd0 : dd ω 0 = d0 := by
    simp only [hdd, hpt0, hν0, d0]
  -- the observables at the two ends of a step
  have hXj : ∀ (X : RespData L → Matrix (Site L) (Site L) ℂ), ∀ j < k,
      comparisonNode_fn E u γ m.im ρ X (νr ω j) (pt ω j) = X (dd ω j) := fun X j hj => by
    simp only [comparisonNode_fn, hfix j ω (hGk j hj), hdd]
  have hXj1 : ∀ (X : RespData L → Matrix (Site L) (Site L) ℂ), ∀ j < k,
      comparisonNode_fn E u γ m.im ρ X (νr ω j) (pt ω (j + 1)) = X (dd ω (j + 1)) :=
    fun X j hj => by
      simp only [comparisonNode_fn, hnext j hj, hdd]
  have hsum_sub : ∀ R : ℕ → ℝ, (∀ j, 0 ≤ R j) →
      ∑ j ∈ Finset.range k, R j ≤ ∑ j ∈ Finset.range n, R j := fun R hR =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hk) fun j _ _ => hR j
  have hsumk : ∀ x : ℝ, 0 ≤ x → ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) * x ≤
      Λ * x := fun x hx => by
    rw [← Finset.sum_mul, hssum]
    exact mul_le_mul_of_nonneg_right (hsΛ k) hx
  have hek : edgeDk E u γ ρ m g ω k = dd ω k := hddk ω k
  refine ⟨hsomek, ?_, ?_, ?_, ?_⟩
  · have e : (rootPath E γ ρ m g ω k).getD 0 = νr ω k := by simp only [hνr]
    rw [e]
    exact hrootk
  · -- the field
    rw [hek]
    set wv : ℝ := 2 * (Cs * Λ * Real.sqrt b₀) with hwv
    have hwv0 : 0 ≤ wv := by positivity
    have hV30 : 0 ≤ V ^ (-3 : ℝ) := Real.rpow_nonneg hV0.le _
    have h := cleanCompare_tel (U := fun j => diagonal (dd ω j).ν) (N := Nν) (R := Rν)
      (dr := fun _ => wv) (Δ := fun j => gridTime g (j + 1) - gridTime g j)
      (D := fun j => genM γ (comparisonNode_fn E u γ m.im ρ (fun d => diagonal d.ν) (νr ω j))
        (pt ω j)) (k := k) hΔ0 (fun _ _ => hwv0) hRν0 hNν0 (add_nonneg hlν0 hV30) (hNν k hk)
      (fun j hj => by
        have h1 : ∀ x, ‖genM γ (comparisonNode_fn E u γ m.im ρ (fun d => diagonal d.ν) (νr ω j))
            (pt ω j) x x‖ ≤ 2 * supNorm (dd ω j).v := (hdr j ω (hGk j hj)).1
        refine tsEvent_op_diag (fun x y hxy => ?_) fun x => (h1 x).trans
          (mul_le_mul_of_nonneg_left (hvb j ω (hGk j hj)) zero_le_two)
        have e : ∀ q, comparisonNode_fn E u γ m.im ρ (fun d => diagonal d.ν) (νr ω j) q x y = 0 :=
          fun q => by simp only [comparisonNode_fn, diagonal_apply_ne _ hxy]
        simp [genM, gen, e, iteratedFDeriv_fun_zero])
      (fun j hj => by
        have h1 : OpNormLe (comparisonNode_fn E u γ m.im ρ (fun d => diagonal d.ν) (νr ω j)
              (pt ω (j + 1)) -
            comparisonNode_fn E u γ m.im ρ (fun d => diagonal d.ν) (νr ω j) (pt ω j) -
            ((gridTime g (j + 1) - gridTime g j : ℝ) : ℂ) •
              genM γ (comparisonNode_fn E u γ m.im ρ (fun d => diagonal d.ν) (νr ω j)) (pt ω j) -
            (Nν (j + 1) - Nν j)) (Rν j) := hsν' j (hj.trans_le hk) (hGk j hj)
        rw [hXj (fun d => diagonal d.ν) j hj, hXj1 (fun d => diagonal d.ν) j hj] at h1
        exact h1)
    have htot : (∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) * wv) +
        (sν * (Λ * Real.sqrt b₀) + V ^ (-3 : ℝ)) + ∑ j ∈ Finset.range k, Rν j ≤
          C₃ * Λ ^ 2 * Real.sqrt b₀ := by
      have h1 := hsumk wv hwv0
      have h2 := (hsum_sub Rν hRν0).trans hRν
      have h3 : V ^ (-3 : ℝ) ≤ Λ ^ 2 * Real.sqrt b₀ :=
        (hV3.trans hbs).trans (le_mul_of_one_le_left hs0.le hΛ2)
      have h4 : sν * (Λ * Real.sqrt b₀) ≤ sν * (Λ ^ 2 * Real.sqrt b₀) := by
        gcongr
        nlinarith only [hΛ1]
      have h5 := mul_le_mul_of_nonneg_right hC₃a (show 0 ≤ Λ ^ 2 * Real.sqrt b₀ by positivity)
      have h6 : Λ * wv = 2 * Cs * (Λ ^ 2 * Real.sqrt b₀) := by rw [hwv]; ring
      rw [h6] at h1
      linarith only [h1, h2, h3, h4, h5]
    refine ciSup_le fun x => ?_
    have h0 : 0 ≤ (∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) * wv) +
        (sν * (Λ * Real.sqrt b₀) + V ^ (-3 : ℝ)) + ∑ j ∈ Finset.range k, Rν j :=
      add_nonneg (add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hΔ0 j) hwv0)
        (add_nonneg hlν0 hV30)) (Finset.sum_nonneg fun j _ => hRν0 j)
    have hx := (cleanCompare_entry h0 h x x).trans htot
    have e : (diagonal (dd ω k).ν - diagonal (dd ω 0).ν) x x = (dd ω k).ν x - m / (m.im : ℂ) := by
      have e0 : (dd ω 0).ν x = m / (m.im : ℂ) := by
        rw [hd0]
        simp only [d0, clData]
      rw [Matrix.sub_apply, diagonal_apply_eq, diagonal_apply_eq, e0]
    rw [e] at hx
    exact hx
  · -- the analytic matrix
    rw [hek]
    have hfree := (cleanCompare_free hc h).1
    have hmult := fun s hs => edgeRefQ_le hc h s hs
    have hV30 : 0 ≤ V ^ (-3 : ℝ) := Real.rpow_nonneg hV0.le _
    set wQ : ℝ := C₂ * (Cs + 2) * (Λ * Real.sqrt b₀) with hwQ
    have hwQ0 : 0 ≤ wQ := by positivity
    have hQd : ∀ j < k, OpNormLe (genM γ (comparisonNode_fn E u γ m.im ρ
          (fun d => analyticQ d.G d.β) (νr ω j)) (pt ω j) -
        (-analyticQ (dd ω j).G (dd ω j).β +
          analyticQ (dd ω j).G (dd ω j).β * analyticQ (dd ω j).G (dd ω j).β)) wQ := fun j hj => by
      have h2 : OpNormLe (genM γ (comparisonNode_fn E u γ m.im ρ (fun d => analyticQ d.G d.β)
            (νr ω j)) (pt ω j) -
          (-comparisonNode_fn E u γ m.im ρ (fun d => analyticQ d.G d.β) (νr ω j) (pt ω j) +
            comparisonNode_fn E u γ m.im ρ (fun d => analyticQ d.G d.β) (νr ω j) (pt ω j) *
              comparisonNode_fn E u γ m.im ρ (fun d => analyticQ d.G d.β) (νr ω j) (pt ω j)))
          (C₂ * (supNorm (dd ω j).v + Real.sqrt ((dd ω j).J 0 / (dd ω j).m) +
            (dd ω j).J 0 / (dd ω j).m)) := (hdr j ω (hGk j hj)).2.2.1
      rw [hXj (fun d => analyticQ d.G d.β) j hj] at h2
      have hv0 := tsEvent_supNorm_nonneg (dd ω j).v
      refine tsEvent_op_mono (mul_nonneg hC₂.le (add_nonneg (add_nonneg hv0
        (Real.sqrt_nonneg _)) (hε0 j ω (hGk j hj)))) ?_ h2
      have e : wQ = C₂ * ((Cs + 2) * (Λ * Real.sqrt b₀)) := by rw [hwQ]; ring
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ hC₂.le
      have h3 := hvb j ω (hGk j hj)
      have h4 := Real.sqrt_le_sqrt (hnode j ω (hGk j hj)).1
      have h5 := (hnode j ω (hGk j hj)).1.trans hbs
      have h6 : Real.sqrt b₀ ≤ Λ * Real.sqrt b₀ := le_mul_of_one_le_left hs0.le hΛ1
      linarith only [h3, h4, h5, h6]
    set lamQ : ℝ := sQ * (Λ * t) + V ^ (-3 : ℝ) with hlamQ
    set εQ : ℝ := (C₂ * (Cs + 2) + 1 + Cq) * (Λ ^ 2 * t) with hεQ
    have hV3t : V ^ (-3 : ℝ) ≤ Λ ^ 2 * t := (hV3.trans (hbs.trans hst)).trans htΛ
    have hfin : 8 / 7 * (2 * lamQ + εQ) * Eg ≤ CQ * (Λ ^ 2 * t) := by
      have h1 : lamQ ≤ (sQ + 1) * (Λ ^ 2 * t) := by
        have : sQ * (Λ * t) ≤ sQ * (Λ ^ 2 * t) := by gcongr; nlinarith only [hΛ1]
        rw [hlamQ]
        linarith only [this, hV3t]
      calc 8 / 7 * (2 * lamQ + εQ) * Eg ≤
            8 / 7 * (2 * ((sQ + 1) * (Λ ^ 2 * t)) + εQ) * Eg := by gcongr
        _ = CQ * (Λ ^ 2 * t) := by rw [hεQ, hCQ]; ring
    have hsmall : CQ * (Λ ^ 2 * t) ≤ 1 / 8 := by
      have h1 := hKsub (8 * CQ) hKc
      linarith only [h1]
    have hmesh1 : g.mesh ≤ V ^ (-(40 : ℝ)) :=
      le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith only [hDS, hAa0, hAr0]))
    have h := tsCompareSteps_analytic g (Q₀ := analyticQ d0.G d0.β) (cs := cs) (lam := lamQ)
      (ε := εQ) hcs0 hfree hmult
      (hmesh1.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)))
      (add_nonneg hlQ0 hV30) (Q := fun j => analyticQ (dd ω j).G (dd ω j).β) (N := NQ)
      (e := fun j => (gridTime g (j + 1) - gridTime g j) * wQ + RQ j) (k := k)
      (by simp only [hd0]) hNQ0 (fun j hj => hNQ j (hj.trans hk))
      (fun j _ => add_nonneg (mul_nonneg (hΔ0 j) hwQ0) (hRQ0 j))
      (fun j hj => by
        have h1 : OpNormLe (comparisonNode_fn E u γ m.im ρ (fun d => analyticQ d.G d.β) (νr ω j)
              (pt ω (j + 1)) -
            comparisonNode_fn E u γ m.im ρ (fun d => analyticQ d.G d.β) (νr ω j) (pt ω j) -
            ((gridTime g (j + 1) - gridTime g j : ℝ) : ℂ) •
              genM γ (comparisonNode_fn E u γ m.im ρ (fun d => analyticQ d.G d.β) (νr ω j))
                (pt ω j) -
            (NQ (j + 1) - NQ j)) (RQ j) := hsQ' j (hj.trans_le hk) (hGk j hj)
        rw [hXj (fun d => analyticQ d.G d.β) j hj,
          hXj1 (fun d => analyticQ d.G d.β) j hj] at h1
        have h2 := tsEvent_op_smul (hQd j hj) (hΔ0 j)
        have h3 := cleanCompare_tel (l := L) (k := 2)
          (U := fun i => if i = 0 then 0 else if i = 1 then
            ((gridTime g (j + 1) - gridTime g j : ℝ) : ℂ) •
              (genM γ (comparisonNode_fn E u γ m.im ρ (fun d => analyticQ d.G d.β) (νr ω j))
                (pt ω j) - (-analyticQ (dd ω j).G (dd ω j).β +
                  analyticQ (dd ω j).G (dd ω j).β * analyticQ (dd ω j).G (dd ω j).β))
            else ((gridTime g (j + 1) - gridTime g j : ℝ) : ℂ) •
              (genM γ (comparisonNode_fn E u γ m.im ρ (fun d => analyticQ d.G d.β) (νr ω j))
                (pt ω j) - (-analyticQ (dd ω j).G (dd ω j).β +
                  analyticQ (dd ω j).G (dd ω j).β * analyticQ (dd ω j).G (dd ω j).β)) +
              (analyticQ (dd ω (j + 1)).G (dd ω (j + 1)).β - analyticQ (dd ω j).G (dd ω j).β -
                ((gridTime g (j + 1) - gridTime g j : ℝ) : ℂ) •
                  genM γ (comparisonNode_fn E u γ m.im ρ (fun d => analyticQ d.G d.β) (νr ω j))
                    (pt ω j) - (NQ (j + 1) - NQ j)))
          (D := fun _ => 0) (N := fun _ => 0) (Δ := fun _ => 0) (dr := fun _ => 0)
          (R := fun i => if i = 0 then (gridTime g (j + 1) - gridTime g j) * wQ else
            if i = 1 then RQ j else 0) (lam := 0) (fun _ => le_rfl) (fun _ _ => le_rfl)
          (fun i => by
            split_ifs
            exacts [mul_nonneg (hΔ0 j) hwQ0, hRQ0 j, le_rfl]) rfl le_rfl
          (fun x => by simp) (fun _ _ x => by simp)
          (fun i hi => by
            have hi' : i = 0 ∨ i = 1 := by omega
            rcases hi' with rfl | rfl
            · simpa using h2
            · simpa using h1)
        have h4 : (0 : ℕ) ≠ 2 := by norm_num
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_zero, zero_add, add_zero,
          OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, sub_zero, one_ne_zero] at h3
        have e : analyticQ (dd ω (j + 1)).G (dd ω (j + 1)).β - analyticQ (dd ω j).G (dd ω j).β -
            ((gridTime g (j + 1) - gridTime g j : ℝ) : ℂ) •
              (-analyticQ (dd ω j).G (dd ω j).β +
                analyticQ (dd ω j).G (dd ω j).β * analyticQ (dd ω j).G (dd ω j).β) -
            (NQ (j + 1) - NQ j) =
            ((gridTime g (j + 1) - gridTime g j : ℝ) : ℂ) •
              (genM γ (comparisonNode_fn E u γ m.im ρ (fun d => analyticQ d.G d.β) (νr ω j))
                (pt ω j) - (-analyticQ (dd ω j).G (dd ω j).β +
                  analyticQ (dd ω j).G (dd ω j).β * analyticQ (dd ω j).G (dd ω j).β)) +
            (analyticQ (dd ω (j + 1)).G (dd ω (j + 1)).β - analyticQ (dd ω j).G (dd ω j).β -
              ((gridTime g (j + 1) - gridTime g j : ℝ) : ℂ) •
                genM γ (comparisonNode_fn E u γ m.im ρ (fun d => analyticQ d.G d.β) (νr ω j))
                  (pt ω j) - (NQ (j + 1) - NQ j)) := by
          rw [smul_sub]
          abel
        rw [e]
        exact h3)
      (by
        have h1 := hsumk wQ hwQ0
        have h2 : ∑ j ∈ Finset.range k, RQ j ≤ V ^ (-3 : ℝ) := (hsum_sub RQ hRQ0).trans hRQ
        have h3 : V ^ 2 * Cq * (g.mesh * gridTime g k) ≤ Cq * V ^ (-3 : ℝ) := by
          have h4 : g.mesh * gridTime g k ≤ V ^ (-(40 : ℝ)) * V :=
            mul_le_mul hmesh1 ((hsb k).2.trans hTV) (hsb k).1 (Real.rpow_nonneg hV0.le _)
          have h5 : V ^ 2 * (V ^ (-(40 : ℝ)) * V) ≤ V ^ (-3 : ℝ) := by
            calc V ^ 2 * (V ^ (-(40 : ℝ)) * V) = V ^ ((2 : ℕ) : ℝ) * (V ^ (-(40 : ℝ)) *
                  V ^ (1 : ℝ)) := by rw [Real.rpow_natCast, Real.rpow_one]
              _ = V ^ (((2 : ℕ) : ℝ) + (-(40 : ℝ) + 1)) := by
                  rw [← Real.rpow_add hV0, ← Real.rpow_add hV0]
              _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
          calc _ ≤ V ^ 2 * Cq * (V ^ (-(40 : ℝ)) * V) := by gcongr
            _ = Cq * (V ^ 2 * (V ^ (-(40 : ℝ)) * V)) := by ring
            _ ≤ _ := by gcongr
        rw [Finset.sum_add_distrib]
        have h6 : Λ * wQ ≤ C₂ * (Cs + 2) * (Λ ^ 2 * t) := by
          have : Λ * wQ = C₂ * (Cs + 2) * (Λ ^ 2 * Real.sqrt b₀) := by rw [hwQ]; ring
          rw [this]
          gcongr
        have h7 := mul_le_mul_of_nonneg_left hV3t hCq0
        rw [hεQ, ← hCq]
        change _ + V ^ 2 * Cq * (g.mesh * gridTime g k) ≤ _
        linarith only [h1, h2, h3, h6, h7, hV3t])
      (by
        rw [← hEg]
        exact hfin.trans hsmall) k le_rfl
    rw [← hEg] at h
    refine tsEvent_op_mono ?_ (hfin.trans ?_) h
    · have h1 : 0 ≤ lamQ := add_nonneg hlQ0 hV30
      have h2 : 0 ≤ εQ := by rw [hεQ]; positivity
      positivity
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hC₃b hΛt0.le
  · -- the fourth moment
    rw [hek]
    have hJX := cleanCompare_J (u := u) hu0 hγ hY0 (q := pt ω k) hrootk B (hBpos _)
    have hX12 : ∀ x, fourthX E γ m.im (fun _ => νr ω k) B' x (pt ω k) ≤ 1 / 2 := by
      intro x
      set X : ℕ → ℝ := fun j => fourthX E γ m.im (fun _ => νr ω j) B' x (pt ω j) with hXdef
      have hX0 : |X 0| ≤ 1 / 10 := by
        have hroot0 : IsPositiveRoot (respHam ((0 : Site L → ℝ), (0 : ℝ)).1) E
            (remVar γ ((0 : Site L → ℝ), (0 : ℝ)).2) (fun _ => m) := edgeDefs_root_zero hγ hFR
        obtain ⟨h2, h1⟩ := (cleanCompare_J (u := u) hu0 hγ hY0 hroot0 B (hBpos _)).2 x
        have e : X 0 = fourthX E γ m.im (fun _ => fun _ => m) B' x (0, 0) := by
          simp only [hXdef, hν0, hpt0]
        rw [e, abs_of_nonneg h2]
        refine h1.trans ?_
        have h3 : (clData E u γ m.im ((0 : Site L → ℝ), 0) (fun _ => m)).J 0 ≤
            𝔟 ^ (0.0031 : ℝ) := h.free.fourth.trans (hstart u 𝔟 huI h𝔟 h𝔟2 hub)
        have h4 : a ≤ B ((0 : Site L → ℝ), (0 : ℝ)).2 := by
          refine le_trans ?_ (hBge _)
          simp
        calc _ ≤ 𝔟 ^ (0.0031 : ℝ) / a :=
              div_le_div₀ (Real.rpow_nonneg h𝔟.le _) h3 ha0 h4
          _ = 𝔟 ^ (-(0.0001 : ℝ)) := by
              rw [ha, ← Real.rpow_sub h𝔟]
              norm_num
          _ ≤ 1 / 10 := h𝔟s
      have hΔa : ∀ j, 15 / 11 * (gridTime g (j + 1) - gridTime g j) ≤ 1 := fun j => by
        have h1 : g.mesh ≤ V ^ (-(3 : ℝ)) :=
          le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith only [hDS, hAa0, hAr0]))
        have := hΔmesh j
        linarith only [h1, this, hV32]
      have hV30 : 0 ≤ V ^ (-3 : ℝ) := Real.rpow_nonneg hV0.le _
      have h := highRatioSteps_damp (a := 15 / 11) (b := 1 / 8) (cL := 1 / 16 + V ^ (-3 : ℝ))
        (cQ := 0) (by norm_num) (by norm_num) hΔ0 hΔa X (fun j => (NX j x x).re) (fun _ => 0) RX k
        (by simp [hNX0]) rfl
        (fun i hi => (Complex.abs_re_le_norm _).trans
          (cleanCompare_entry (by positivity) (hNX i (hi.trans hk)) x x))
        (fun _ _ => by simp) (fun j _ => hRX0 j) (fun j hj => by
          have h1 : ‖(tsCompareSteps_ratio E γ m.im ρ B' (νr ω j) (pt ω (j + 1)) -
              tsCompareSteps_ratio E γ m.im ρ B' (νr ω j) (pt ω j) -
              ((gridTime g (j + 1) - gridTime g j : ℝ) : ℂ) •
                genM γ (tsCompareSteps_ratio E γ m.im ρ B' (νr ω j)) (pt ω j) -
              (NX (j + 1) - NX j)) x x‖ ≤ RX j :=
            cleanCompare_entry (hRX0 j) (hsX j (hj.trans_le hk) (hGk j hj)) x x
          obtain ⟨n1, n2, -⟩ := hnd j ω (hGk j hj) x
          have e1 : tsCompareSteps_ratio E γ m.im ρ B' (νr ω j) (pt ω j) x x = (X j : ℂ) := n1
          have e2 : tsCompareSteps_ratio E γ m.im ρ B' (νr ω j) (pt ω (j + 1)) x x =
              (X (j + 1) : ℂ) := by
            have e3 : tsCompareSteps_ratio E γ m.im ρ B' (νr ω j) (pt ω (j + 1)) x x =
                (fourthX E γ m.im (fun q' => (contStep E γ ρ q' (νr ω j)).getD 0) B' x
                  (pt ω (j + 1)) : ℂ) := by
              simp only [tsCompareSteps_ratio, diagonal_apply_eq]
            rw [e3]
            exact congrArg Complex.ofReal
              (cleanCompare_fourthX (ν' := fun _ => νr ω (j + 1)) (hnext j hj))
          have h2 := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans h1)
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.sub_re,
            Complex.re_ofReal_mul, e1, e2, Complex.ofReal_re] at h2
          have n4 : (gridTime g (j + 1) - gridTime g j) *
              (genM γ (tsCompareSteps_ratio E γ m.im ρ B' (νr ω j)) (pt ω j) x x).re ≤
              (gridTime g (j + 1) - gridTime g j) * (-(15 / 11) * X j + 1 / 8) :=
            mul_le_mul_of_nonneg_left n2 (hΔ0 j)
          linarith only [h2, n4])
      have h1 : ∑ j ∈ Finset.range k, RX j ≤ V ^ (-3 : ℝ) := (hsum_sub RX hRX0).trans hRX
      have h2 : X k ≤ 1 / 2 := by
        rw [show (1 / 8 : ℝ) / (15 / 11) = 11 / 120 by norm_num] at h
        linarith only [h, h1, hV32, hX0]
      exact h2
    have h1 : (dd ω k).J 0 ≤ B (gridTime g k) / 2 := hJX.1 hX12
    have h2 := hBle (gridTime g k) (hsb k).1
    linarith only [h1, h2]

/-! ### Before the stop at every node -/

/-- Outside probability `u^{−D_*}` every node is before the stop, the field and `Q` are compared
with the free data with the rate `b₀`, and `(1 ∓ t)𝓛̄_s` bound `𝓛`, `t = C_f log²u b₀^{1/3}`. -/
private theorem cleanCompare_all (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∀ Ab B₀ DS aρ : ℝ, 1 ≤ Ab → 40 < B₀ → 0 < DS → 19 ≤ aρ →
    ∃ C₃ Cf Ag u₀ : ℝ, 0 < C₃ ∧ 0 < Cf ∧ ∀ u γ 𝔟 : ℝ, u₀ ≤ u →
    ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ), EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 → g.MeshCond ((L : ℝ) ^ 2) Ag →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    let d0 := clData (l := L) E u γ m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    let b₀ := 2 * (𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟))) * (m.im / u)
    C₃ * Real.log u ^ 2 * b₀ ^ (1 / 3 : ℝ) ≤ min 1 c / 8 ∧
    ∃ Bad : Set (GridSpace (Site L) n Ωs), (gridMeasure P).real Bad ≤ u ^ (-DS) ∧
      ∀ ω ∉ Bad, ∀ k ≤ n, EdgeNode E u γ 𝔟 c ρ m g ω k ∧
        supNorm (fun x => (edgeDk E u γ ρ m g ω k).ν x - m / (m.im : ℂ)) ≤
          C₃ * Real.log u ^ 2 * Real.sqrt b₀ ∧
        OpNormLe (analyticQ (edgeDk E u γ ρ m g ω k).G (edgeDk E u γ ρ m g ω k).β -
          refQ (analyticQ d0.G d0.β) (gridTime g k))
          (C₃ * Real.log u ^ 2 * b₀ ^ (1 / 3 : ℝ)) ∧
        LoewnerLe 0 (refL d0.Lap c₀ (gridTime g k)) ∧
        LoewnerLe ((1 - 2 * (Cf * Real.log u ^ 2 * b₀ ^ (1 / 3 : ℝ))) •
          refL d0.Lap c₀ (gridTime g k)) (edgeDk E u γ ρ m g ω k).Lap ∧
        LoewnerLe (edgeDk E u γ ρ m g ω k).Lap
          ((1 + 2 * (Cf * Real.log u ^ 2 * b₀ ^ (1 / 3 : ℝ))) •
            refL d0.Lap c₀ (gridTime g k)) := by
  intro Ab B₀ DS aρ hAb hB₀ hDS haρ
  obtain ⟨C₃, Ag₁, u₁, hC₃, hrun⟩ :=
    edgeCompare_run c C hc hC Ab B₀ (DS + 1) aρ hAb hB₀ (by linarith) haρ
  obtain ⟨Cf, Ag₂, u₂, hCf, hform⟩ :=
    edgeForm_run c C hc hC Ab B₀ (DS + 1) aρ hAb hB₀ (by linarith) haρ
  have hcs0 : 0 < min 1 c := lt_min one_pos hc
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 8 * C₃ / min 1 c + 8 * C₃ + 16 * Cf + 2 := ⟨_, rfl⟩
  have n1 : 0 ≤ 8 * C₃ / min 1 c := by positivity
  have hK2 : 2 ≤ K := by linarith only [hK, n1, hC₃, hCf]
  have hKa : 8 * C₃ / min 1 c ≤ K := by linarith only [hK, hC₃, hCf]
  have hKb : 8 * C₃ ≤ K := by linarith only [hK, n1, hCf]
  have hKc : 16 * Cf ≤ K := by linarith only [hK, n1, hC₃]
  obtain ⟨u₃, hlarge⟩ := edgeStep_large C Ab K hC hAb (by linarith)
  refine ⟨C₃, Cf, max Ag₁ Ag₂, max u₁ (max u₂ u₃), hC₃, hCf, ?_⟩
  intro u γ 𝔟 hu L _ E m h n Ωs _ P _ g hT hmesh ρ d0 c₀ b₀
  simp only [max_le_iff] at hu
  obtain ⟨hu1', hu2', hu3'⟩ := hu
  have h𝔟 : 0 < 𝔟 := h.base.2.2.1
  obtain ⟨hKu, hΛ1, h𝔟1, hT0, hTΛ, hsm⟩ :=
    hlarge u 𝔟 hu3' h𝔟 h.base.2.2.2.1 h.base.2.2.2.2.1
  have hu2 : 2 ≤ u := hK2.trans hKu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hY0 : 0 < m.im := hc.trans_le h.free.im_ge
  have hb0 : 0 < b₀ := by
    have h1 : 0 < 𝔟 ^ (0.0032 : ℝ) := Real.rpow_pos_of_pos h𝔟 _
    exact mul_pos (mul_pos two_pos (mul_pos h1 (Real.exp_pos _))) (div_pos hY0 hu0)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = b₀ ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have ht0 : 0 < t := ht ▸ Real.rpow_pos_of_pos hb0 _
  have hbt : b₀ = t ^ 3 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
    norm_num
  have hKt : K * (Real.log u ^ 2 * t) ≤ 1 := by
    rw [ht]
    exact hsm m.im hY0 h.free.im_le
  have hΛ2 : 1 ≤ Real.log u ^ 2 := one_le_pow₀ hΛ1
  have hΛt0 : 0 < Real.log u ^ 2 * t := mul_pos (by linarith) ht0
  have hKsub : ∀ x : ℝ, x ≤ K → x * (Real.log u ^ 2 * t) ≤ 1 := fun x hx =>
    (mul_le_mul_of_nonneg_right hx hΛt0.le).trans hKt
  have ht1 : t ≤ 1 := by
    have h1 := hKsub 1 (by linarith)
    rw [one_mul] at h1
    exact (le_mul_of_one_le_left ht0.le hΛ2).trans h1
  have hst : Real.sqrt b₀ ≤ t := by
    rw [Real.sqrt_le_iff]
    refine ⟨ht0.le, ?_⟩
    rw [hbt]
    exact pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
  have htolQ : C₃ * Real.log u ^ 2 * t ≤ min 1 c / 8 := by
    have h1 := hKsub _ hKa
    rw [div_mul_eq_mul_div, div_le_one hcs0] at h1
    linarith only [h1]
  have htolν : C₃ * Real.log u ^ 2 * Real.sqrt b₀ ≤ 1 / 8 := by
    have h1 : C₃ * Real.log u ^ 2 * Real.sqrt b₀ ≤ C₃ * Real.log u ^ 2 * t :=
      mul_le_mul_of_nonneg_left hst (mul_nonneg hC₃.le (sq_nonneg _))
    have h2 := hKsub _ hKb
    linarith only [h1, h2]
  have htolf : Cf * Real.log u ^ 2 * t ≤ 1 / 16 := by
    have h1 := hKsub _ hKc
    linarith only [h1]
  have htf0 : 0 ≤ Cf * Real.log u ^ 2 * t :=
    mul_nonneg (mul_nonneg hCf.le (sq_nonneg _)) ht0.le
  rw [← ht]
  have hV1 : 1 ≤ (L : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
    exact one_le_pow₀ this
  have hmesh₁ : g.MeshCond ((L : ℝ) ^ 2) Ag₁ :=
    le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_left _ _)))
  have hmesh₂ : g.MeshCond ((L : ℝ) ^ 2) Ag₂ :=
    le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_right _ _)))
  refine ⟨htolQ, ?_⟩
  obtain ⟨B₁, hB₁, hg₁⟩ := hrun u γ 𝔟 hu1' L E m h n Ωs P g hT hmesh₁
  obtain ⟨B₂, hB₂, hg₂⟩ := hform u γ 𝔟 hu2' L E m h n Ωs P g hT hmesh₂
  refine ⟨B₁ ∪ B₂, ?_, fun ω hω => ?_⟩
  · have h1 : (gridMeasure P).real (B₁ ∪ B₂) ≤
        (gridMeasure P).real B₁ + (gridMeasure P).real B₂ := measureReal_union_le _ _
    have h2 : u ^ (-(DS + 1)) * u = u ^ (-DS) := by
      rw [← Real.rpow_add_one hu0.ne']
      ring_nf
    have h3 : u ^ (-(DS + 1)) * 2 ≤ u ^ (-(DS + 1)) * u :=
      mul_le_mul_of_nonneg_left hu2 (Real.rpow_nonneg hu0.le _)
    linarith only [h1, h2, h3, hB₁, hB₂]
  simp only [Set.mem_union, not_or] at hω
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hprev : ∀ j < k, EdgeNode E u γ 𝔟 c ρ m g ω j := fun j hj =>
      (ih j hj (hj.le.trans hk)).1
    obtain ⟨hsome, hroot, hfield, hQ, hJ⟩ := hg₁ ω hω.1 k hk hprev
    obtain ⟨hlo, hhi⟩ := hg₂ ω hω.2 k hk hprev
    have hs : 0 ≤ gridTime g k := ((lateSteps_grid g).2.2.2.2.2.2 k).1
    have hfield' : supNorm (fun x => (edgeDk E u γ ρ m g ω k).ν x - m / (m.im : ℂ)) ≤
        C₃ * Real.log u ^ 2 * Real.sqrt b₀ := hfield
    have hQ' : OpNormLe (analyticQ (edgeDk E u γ ρ m g ω k).G (edgeDk E u γ ρ m g ω k).β -
        refQ (analyticQ d0.G d0.β) (gridTime g k)) (C₃ * Real.log u ^ 2 * t) := by
      rw [ht]
      exact hQ
    have hlo' : LoewnerLe ((1 - Cf * Real.log u ^ 2 * t) • refU d0.Lap c₀ (gridTime g k))
        (offConstInv (edgeDk E u γ ρ m g ω k).Lap) := by
      rw [ht]
      exact hlo
    have hhi' : LoewnerLe (offConstInv (edgeDk E u γ ρ m g ω k).Lap)
        ((1 + Cf * Real.log u ^ 2 * t) • refU d0.Lap c₀ (gridTime g k)) := by
      rw [ht]
      exact hhi
    have edk : edgeDk E u γ ρ m g ω k = clData E u γ m.im (gridX g γ k ω, gridTime g k)
        ((rootPath E γ ρ m g ω k).getD 0) := by simp only [edgeDk]
    rw [edk] at hfield' hQ' hlo' hhi'
    obtain ⟨h0, h3, h4⟩ := cleanCompare_form hc hu1 h
      (p := (gridX g γ k ω, gridTime g k)) hroot hs htf0 (htolf.trans (by norm_num)) hlo' hhi'
    have hmargin : comparisonNode_margin E u γ c m (gridX g γ k ω, gridTime g k)
        ((rootPath E γ ρ m g ω k).getD 0) := by
      refine ⟨hroot, hfield'.trans htolν, tsEvent_op_mono ?_ htolQ hQ', fun f => ?_, fun f => ?_⟩
      · exact mul_nonneg (mul_nonneg hC₃.le (sq_nonneg _)) ht0.le
      · exact (stb_smul_mono h0 (by linarith only [htolf]) f).trans (h3 f)
      · exact (h4 f).trans (stb_smul_mono h0 (by linarith only [htolf]) f)
    have hnode : EdgeNode E u γ 𝔟 c ρ m g ω k := by
      refine ⟨⟨hsome, hmargin⟩, hJ.trans ?_⟩
      have h1 : 0 ≤ 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * gridTime g k) :=
        mul_nonneg (Real.rpow_nonneg h𝔟.le _) (Real.exp_pos _).le
      linarith only [h1]
    rw [edk]
    exact ⟨hnode, hfield', hQ', h0, h3, h4⟩

/-! ### The bounds `TsFlowAt` -/

/-- The rate `b₀` of §17.3 is at most `4C u^{−0.9967}`. -/
private theorem cleanCompare_rate {u 𝔟 Y C : ℝ} (hu : 1 ≤ u) (h𝔟1 : 1 ≤ 𝔟) (h𝔟2 : 𝔟 ≤ 2 * u)
    (hY0 : 0 ≤ Y) (hY : Y ≤ C) :
    2 * (𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟))) * (Y / u) ≤
      4 * C * u ^ (-(0.9967 : ℝ)) := by
  have hu0 : 0 < u := by linarith
  have h𝔟 : 0 < 𝔟 := by linarith
  have hC : 0 ≤ C := hY0.trans hY
  have hd : dExp = 1e-10 := rfl
  have e1 : 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟)) =
      𝔟 ^ (0.0032 + 7 * dExp) := by
    rw [Real.rpow_add h𝔟, Real.rpow_def_of_pos h𝔟 (7 * dExp)]
    ring_nf
  have h1 : 𝔟 ^ (0.0032 + 7 * dExp) ≤ 2 * u ^ (0.0033 : ℝ) := by
    calc 𝔟 ^ (0.0032 + 7 * dExp) ≤ 𝔟 ^ (0.0033 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h𝔟1 (by rw [hd]; norm_num)
      _ ≤ (2 * u) ^ (0.0033 : ℝ) := Real.rpow_le_rpow h𝔟.le h𝔟2 (by norm_num)
      _ = 2 ^ (0.0033 : ℝ) * u ^ (0.0033 : ℝ) := Real.mul_rpow (by norm_num) hu0.le
      _ ≤ 2 * u ^ (0.0033 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hu0.le _)
          calc (2 : ℝ) ^ (0.0033 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one _
  have e2 : u ^ (0.0033 : ℝ) * (C / u) = C * u ^ (-(0.9967 : ℝ)) := by
    have e : u ^ (-(0.9967 : ℝ)) = u ^ (0.0033 : ℝ) / u := by
      rw [show (-(0.9967 : ℝ)) = 0.0033 - 1 by norm_num, Real.rpow_sub_one hu0.ne']
    rw [e]
    ring
  rw [e1]
  have h2 : 0 ≤ Y / u := div_nonneg hY0 hu0.le
  have h3 : Y / u ≤ C / u := div_le_div_of_nonneg_right hY hu0.le
  have h4 : 0 ≤ u ^ (0.0033 : ℝ) := Real.rpow_nonneg hu0.le _
  calc 2 * 𝔟 ^ (0.0032 + 7 * dExp) * (Y / u) ≤ 2 * (2 * u ^ (0.0033 : ℝ)) * (C / u) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two) h3 h2
          (mul_nonneg zero_le_two (mul_nonneg zero_le_two h4))
    _ = 4 * (u ^ (0.0033 : ℝ) * (C / u)) := by ring
    _ = 4 * C * u ^ (-(0.9967 : ℝ)) := by rw [e2]; ring

/-- For large `u`: `A log²u ≤ u^δ`. -/
private theorem cleanCompare_logs (A δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ u : ℝ in atTop, A * Real.log u ^ 2 ≤ u ^ δ := by
  filter_upwards [highRatioSteps_logPow A 2 δ 1 hδ one_pos, eventually_gt_atTop (0 : ℝ)]
    with u h hu
  have hp : 0 < u ^ δ := Real.rpow_pos_of_pos hu _
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← mul_div_assoc,
    div_le_one hp] at h
  exact h

/-- `u^δ u^a ≤ u^b` for `δ + a ≤ b` and `u ≥ 1`. -/
private theorem cleanCompare_pow {u x δ a b : ℝ} (hu : 1 ≤ u) (hx : x ≤ u ^ δ * u ^ a)
    (h : δ + a ≤ b) : x ≤ u ^ b := by
  refine hx.trans ?_
  rw [← Real.rpow_add (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hu h

/-- The comparison of §17.3 on `[0, s₀]`: outside probability `u^{−D_*}` the stop is not reached and
the bounds `TsFlowAt` hold at every node: `J₀/K ≤ u^{−.99}`, the field and the integrated errors
within `u^{−.45}`, `Q` within `u^{−.29}`, and the relative form error `u^{−.19}`. -/
theorem edge_compare (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ Ca₀ : ℝ, 0 < Ca₀ ∧
    ∀ Ab B₀ DS aρ : ℝ, 1 ≤ Ab → 40 < B₀ → 0 < DS → 19 ≤ aρ →
    ∃ Ag u₀ : ℝ, ∀ u γ 𝔟 : ℝ, u₀ ≤ u → ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 → g.MeshCond ((L : ℝ) ^ 2) Ag →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    ∀ Ca : ℝ, Ca₀ ≤ Ca →
    (gridMeasure P).real {ω : GridSpace (Site L) n Ωs | edgeStop E u γ 𝔟 c ρ m g ω ≤ n ∨
      ∃ k : ℕ, k ≤ n ∧ ¬ TsFlowAt (edgeDk E u γ ρ m g ω k)
        (clData E u γ m.im (0, 0) (fun _ => m)) m (gridTime g k) u 𝔟 Ca
        (bSum g (edgeDk E u γ ρ m g ω) k)} ≤ u ^ (-DS) := by
  have hcs0 : 0 < min 1 c := lt_min one_pos hc
  refine ⟨4 / min 1 c, by positivity, fun Ab B₀ DS aρ hAb hB₀ hDS haρ => ?_⟩
  obtain ⟨C₃, Cf, Ag, u₀, hC₃, hCf, hall⟩ :=
    cleanCompare_all c C hc hC Ab B₀ DS aρ hAb hB₀ hDS haρ
  obtain ⟨Cs, uS, hCs, hsn⟩ := edgeStep_node c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨uL, hlarge⟩ := edgeStep_large C Ab 1 hC hAb one_pos
  obtain ⟨U₁, hU₁⟩ := eventually_atTop.1
    ((highRatioSteps_logPow (4 * C) 0 0.0067 1 (by norm_num) one_pos).and
      ((cleanCompare_logs ((2 * Cs + C₃) * Real.sqrt (4 * C)) 0.048 (by norm_num)).and
        ((cleanCompare_logs (C₃ * (4 * C) ^ (1 / 3 : ℝ)) 0.042 (by norm_num)).and
          (cleanCompare_logs (2 * Cf * (4 * C) ^ (1 / 3 : ℝ)) 0.14 (by norm_num)))))
  refine ⟨Ag, max u₀ (max uS (max uL (max U₁ 1))), fun u γ 𝔟 hu L _ E m h n Ωs _ P _ g hT
    hmesh => ?_⟩
  intro ρ Ca hCa
  simp only [max_le_iff] at hu
  obtain ⟨hu0', huS, huL, hU, hu1⟩ := hu
  have hu0 : 0 < u := by linarith
  have h𝔟 : 0 < 𝔟 := h.base.2.2.1
  have h𝔟2 : 𝔟 ≤ 2 * u := h.base.2.2.2.1
  obtain ⟨-, hΛ1, h𝔟1, -, hTΛ, -⟩ := hlarge u 𝔟 huL h𝔟 h𝔟2 h.base.2.2.2.2.1
  have hY0 : 0 < m.im := hc.trans_le h.free.im_ge
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hU₁ u hU
  obtain ⟨htolQ, Bad, hBad, hgood⟩ := hall u γ 𝔟 hu0' L E m h n Ωs P g hT hmesh
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℝ, b₀ = 2 * (𝔟 ^ (0.0032 : ℝ) *
      Real.exp (7 * (dExp * Real.log 𝔟))) * (m.im / u) := ⟨_, rfl⟩
  rw [← hb₀] at htolQ hgood
  have hb0 : 0 < b₀ := by
    have h1 : 0 < 𝔟 ^ (0.0032 : ℝ) := Real.rpow_pos_of_pos h𝔟 _
    rw [hb₀]
    exact mul_pos (mul_pos two_pos (mul_pos h1 (Real.exp_pos _))) (div_pos hY0 hu0)
  have hbu : b₀ ≤ 4 * C * u ^ (-(0.9967 : ℝ)) := by
    rw [hb₀]
    exact cleanCompare_rate hu1 h𝔟1 h𝔟2 hY0.le h.free.im_le
  have h4C : 0 ≤ 4 * C := by linarith
  have hsqrt : Real.sqrt b₀ ≤ Real.sqrt (4 * C) * u ^ (-(0.49835 : ℝ)) := by
    have e : (u ^ (-(0.49835 : ℝ))) ^ 2 = u ^ (-(0.9967 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
      norm_num
    refine (Real.sqrt_le_sqrt hbu).trans_eq ?_
    rw [Real.sqrt_mul h4C, ← e, Real.sqrt_sq (Real.rpow_nonneg hu0.le _)]
  have hthird : b₀ ^ (1 / 3 : ℝ) ≤ (4 * C) ^ (1 / 3 : ℝ) * u ^ (-(0.3322 : ℝ)) := by
    have h1 : (u ^ (-(0.9967 : ℝ))) ^ (1 / 3 : ℝ) ≤ u ^ (-(0.3322 : ℝ)) := by
      rw [← Real.rpow_mul hu0.le]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
    refine (Real.rpow_le_rpow hb0.le hbu (by norm_num)).trans ?_
    rw [Real.mul_rpow h4C (Real.rpow_nonneg hu0.le _)]
    exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg h4C _)
  have hΛ2 : 0 ≤ Real.log u ^ 2 := sq_nonneg _
  have hthird0 : 0 ≤ b₀ ^ (1 / 3 : ℝ) := Real.rpow_nonneg hb0.le _
  -- the three rates in `u`
  have hr1 : b₀ ≤ u ^ (-(0.99 : ℝ)) := by
    have h1 : 4 * C ≤ u ^ (0.0067 : ℝ) := by
      rw [Real.rpow_zero, mul_one_div, div_le_one (Real.rpow_pos_of_pos hu0 _)] at hp1
      exact hp1
    refine cleanCompare_pow (δ := 0.0067) (a := -0.9967) hu1 (hbu.trans ?_) (by norm_num)
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hu0.le _)
  have hr2 : (2 * Cs + C₃) * Real.log u ^ 2 * Real.sqrt b₀ ≤ u ^ (-(0.45 : ℝ)) := by
    refine cleanCompare_pow (δ := 0.048) (a := -0.49835) hu1 ?_ (by norm_num)
    have h1 : 0 ≤ (2 * Cs + C₃) * Real.log u ^ 2 := mul_nonneg (by linarith) hΛ2
    refine (mul_le_mul_of_nonneg_left hsqrt h1).trans ?_
    have e : (2 * Cs + C₃) * Real.log u ^ 2 * (Real.sqrt (4 * C) * u ^ (-(0.49835 : ℝ))) =
        (2 * Cs + C₃) * Real.sqrt (4 * C) * Real.log u ^ 2 * u ^ (-(0.49835 : ℝ)) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hp2 (Real.rpow_nonneg hu0.le _)
  have hr3 : C₃ * Real.log u ^ 2 * b₀ ^ (1 / 3 : ℝ) ≤ u ^ (-(0.29 : ℝ)) := by
    refine cleanCompare_pow (δ := 0.042) (a := -0.3322) hu1 ?_ (by norm_num)
    have h1 : 0 ≤ C₃ * Real.log u ^ 2 := mul_nonneg hC₃.le hΛ2
    refine (mul_le_mul_of_nonneg_left hthird h1).trans ?_
    have e : C₃ * Real.log u ^ 2 * ((4 * C) ^ (1 / 3 : ℝ) * u ^ (-(0.3322 : ℝ))) =
        C₃ * (4 * C) ^ (1 / 3 : ℝ) * Real.log u ^ 2 * u ^ (-(0.3322 : ℝ)) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hp3 (Real.rpow_nonneg hu0.le _)
  have hr4 : 2 * (Cf * Real.log u ^ 2 * b₀ ^ (1 / 3 : ℝ)) ≤ u ^ (-(0.19 : ℝ)) := by
    refine cleanCompare_pow (δ := 0.14) (a := -0.3322) hu1 ?_ (by norm_num)
    have h1 : 0 ≤ 2 * Cf * Real.log u ^ 2 := mul_nonneg (by linarith) hΛ2
    have e0 : 2 * (Cf * Real.log u ^ 2 * b₀ ^ (1 / 3 : ℝ)) =
        2 * Cf * Real.log u ^ 2 * b₀ ^ (1 / 3 : ℝ) := by ring
    rw [e0]
    refine (mul_le_mul_of_nonneg_left hthird h1).trans ?_
    have e : 2 * Cf * Real.log u ^ 2 * ((4 * C) ^ (1 / 3 : ℝ) * u ^ (-(0.3322 : ℝ))) =
        2 * Cf * (4 * C) ^ (1 / 3 : ℝ) * Real.log u ^ 2 * u ^ (-(0.3322 : ℝ)) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hp4 (Real.rpow_nonneg hu0.le _)
  have : IsProbabilityMeasure (stdGauss (Site L)) := by
    unfold stdGauss
    infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := by
    unfold gridMeasure
    infer_instance
  refine le_trans (measureReal_mono fun ω hω => ?_) hBad
  by_contra h'
  have hall' := hgood ω h'
  rcases hω with hstop | ⟨k, hk, hflow⟩
  · have h1 := (edgeStop_lt_iff E u γ 𝔟 c ρ m g ω n le_rfl).2 fun i hi => (hall' i hi).1
    exact absurd hstop (not_le.2 h1)
  refine hflow ?_
  obtain ⟨hnode, hfield, hQ, h0, hlo, hhi⟩ := hall' k hk
  have hsb := (lateSteps_grid g).2.2.2.2.2.2
  have hsΛ : ∀ j, gridTime g j ≤ Real.log u := fun j => ((hsb j).2.trans_eq hT).trans hTΛ
  have hst : ∀ j, EdgeNode E u γ 𝔟 c ρ m g ω j →
      (edgeDk E u γ ρ m g ω j).J 0 / (edgeDk E u γ ρ m g ω j).m ≤ b₀ ∧
        bQty (edgeDk E u γ ρ m g ω j) ≤ Cs * Real.log u * Real.sqrt b₀ := fun j hj => by
    have h1 := hsn u γ 𝔟 huS L E m h n Ωs g (hT.trans_le hTΛ) ω j ((hsb j).2.trans_eq hT) hj
    rw [hb₀]
    exact h1
  have hfree := (cleanCompare_free hc h).2 (gridTime g k) (hsb k).1
  have ht0 : 0 ≤ C₃ * Real.log u ^ 2 * b₀ ^ (1 / 3 : ℝ) :=
    mul_nonneg (mul_nonneg hC₃.le hΛ2) hthird0
  have hat : 2 / min 1 c * (C₃ * Real.log u ^ 2 * b₀ ^ (1 / 3 : ℝ)) ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_left htolQ (div_nonneg zero_le_two hcs0.le)).trans_eq ?_
    field_simp
    ring
  have hinv := cleanCompare_perturb (B := analyticQ (edgeDk E u γ ρ m g ω k).G
    (edgeDk E u γ ρ m g ω k).β) (div_nonneg zero_le_two hcs0.le) ht0
    (hat.trans_lt (by norm_num)) hfree.1 hfree.2 hQ
  have hsqrt0 : 0 ≤ Real.sqrt b₀ := Real.sqrt_nonneg _
  have hbsum : bSum g (edgeDk E u γ ρ m g ω) k ≤ Cs * Real.log u ^ 2 * Real.sqrt b₀ := by
    have h1 : bSum g (edgeDk E u γ ρ m g ω) k ≤
        ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) *
          (Cs * Real.log u * Real.sqrt b₀) := by
      refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_
        ((lateSteps_grid g).2.2.1 j)
      have hjk := Finset.mem_range.1 hj
      exact (hst j (hall' j (hjk.le.trans hk)).1).2
    rw [← Finset.sum_mul, (lateSteps_grid g).2.2.2.2.1] at h1
    have h2 : gridTime g k * (Cs * Real.log u * Real.sqrt b₀) ≤
        Real.log u * (Cs * Real.log u * Real.sqrt b₀) :=
      mul_le_mul_of_nonneg_right (hsΛ k)
        (mul_nonneg (mul_nonneg hCs.le (by linarith)) hsqrt0)
    refine h1.trans (h2.trans_eq ?_)
    ring
  have hbq : bQty (edgeDk E u γ ρ m g ω k) ≤ Cs * Real.log u ^ 2 * Real.sqrt b₀ := by
    refine (hst k hnode).2.trans (mul_le_mul_of_nonneg_right ?_ hsqrt0)
    refine mul_le_mul_of_nonneg_left ?_ hCs.le
    nlinarith only [hΛ1]
  refine ⟨hnode.2, (hst k hnode).1.trans hr1, ?_, hinv.1, ?_, ?_, fun f => ?_, fun f => ?_⟩
  · refine le_trans ?_ hr2
    have e : (2 * Cs + C₃) * Real.log u ^ 2 * Real.sqrt b₀ =
        Cs * Real.log u ^ 2 * Real.sqrt b₀ + Cs * Real.log u ^ 2 * Real.sqrt b₀ +
          C₃ * Real.log u ^ 2 * Real.sqrt b₀ := by ring
    rw [e]
    exact add_le_add (add_le_add hbq hbsum) hfield
  · refine tsEvent_op_mono (div_nonneg (div_nonneg zero_le_two hcs0.le)
      (by linarith only [hat])) ?_ hinv.2
    refine le_trans ?_ hCa
    have h1 : (0 : ℝ) < 1 - 2 / min 1 c * (C₃ * Real.log u ^ 2 * b₀ ^ (1 / 3 : ℝ)) := by
      linarith only [hat]
    rw [div_le_iff₀ h1]
    have h2 : 0 ≤ 4 / min 1 c := div_nonneg (by norm_num) hcs0.le
    have h3 : 2 / min 1 c = 4 / min 1 c * (1 / 2) := by ring
    calc 2 / min 1 c = 4 / min 1 c * (1 / 2) := h3
      _ ≤ 4 / min 1 c * (1 - 2 / min 1 c * (C₃ * Real.log u ^ 2 * b₀ ^ (1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith only [hat]) h2
  · rw [lateSmoothSteps_opNorm_eq]
    exact (lateSmoothSteps_norm_le ht0 hQ).trans hr3
  · exact (stb_smul_mono h0 (by linarith only [hr4]) f).trans (hlo f)
  · exact (hhi f).trans (stb_smul_mono h0 (by linarith only [hr4]) f)

end AndersonEdge
