module

public import AndersonEdge.Removal.Start
public import AndersonEdge.Well.Crude
public import Mathlib.Analysis.Complex.MeanValue

/-!
# A local Poisson bound in site units

(65.1) [disp:last-scale:1] for a Gaussian square of one unit in an arbitrary real potential with
arbitrary passive contacts, and its two uses at the end of the clock: (65.3) [disp:last-scale:3]
with constant one, and the aperture of a weak probe (§65.3). The mesh `a` and the shifted energy `u`
are parameters with `log(1/a)` and `|u|` at most `A k`; §66 uses the statements at `k = u`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sampling

section Poisson

open Matrix Filter Topology

/-- `(y + i)/(y - i)` moved by the factor `r` inside the disc and mapped back to the half-plane. -/
private theorem pointBound_back {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (r * w - 1 : ℂ) ≠ 0 ∧ (Complex.I * (r * w + 1) / (r * w - 1)).im < 0 := by
  have h1 : ‖(r * w : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    nlinarith [norm_nonneg w]
  set z : ℂ := r * w with hz
  have h2 : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have h3 : z - 1 ≠ 0 := fun h => by
    rw [sub_eq_zero.1 h, norm_one] at h1
    exact lt_irrefl _ h1
  refine ⟨h3, ?_⟩
  have h4 : 0 < Complex.normSq (z - 1) := Complex.normSq_pos.2 h3
  rw [Complex.div_im, div_sub_div_same]
  refine div_neg_of_neg_of_pos ?_ h4
  rw [Complex.normSq_apply] at h2
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  nlinarith

/-- The Cauchy mean of a bounded holomorphic function on the lower half-plane is its value
at `-i`. -/
private theorem pointBound_cauchy_mean {f : ℂ → ℂ} {K : ℝ}
    (hd : DifferentiableOn ℂ f {z | z.im < 0}) (hb : ∀ z : ℂ, z.im < 0 → ‖f z‖ ≤ K)
    (hc : ∀ᵐ y ∂cauchyMeasure 0 1, ContinuousAt f (y : ℝ)) :
    ∫ y : ℝ, f y ∂cauchyMeasure 0 1 = f (-Complex.I) := by
  set g : ℝ → ℂ → ℂ := fun r w => f (Complex.I * (r * w + 1) / (r * w - 1)) with hg
  have hopen : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  have h1 : ∀ r : ℝ, 0 ≤ r → r < 1 →
      ∫ y, g r (closePhase 1 y) ∂cauchyMeasure 0 1 = f (-Complex.I) := by
    intro r h0 hr
    have e1 : (1 : ℝ).toNNReal = 1 := Real.toNNReal_one
    have h := haar_closePhase_integral (β := 1) one_pos (g r)
    rw [e1] at h
    rw [h]
    have hD : DiffContOnCl ℂ (g r) (Metric.ball 0 |1|) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [abs_one, closure_ball _ one_ne_zero]
      intro w hw
      have hw1 : ‖w‖ ≤ 1 := by simpa using hw
      obtain ⟨h2, h3⟩ := pointBound_back h0 hr hw1
      have h4 : DifferentiableAt ℂ f (Complex.I * (r * w + 1) / (r * w - 1)) :=
        (hd _ h3).differentiableAt (hopen.mem_nhds h3)
      refine DifferentiableAt.differentiableWithinAt ?_
      refine DifferentiableAt.comp w h4 ?_
      exact DifferentiableAt.div (by fun_prop) (by fun_prop) h2
    have h5 := hD.circleAverage
    rw [Real.circleAverage_def] at h5
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul] at h5
    rw [h5]
    simp [hg, div_neg]
  have hmem : ∀ y : ℝ, ‖closePhase 1 y‖ = 1 := fun y => by
    unfold closePhase
    have h2 : ((y : ℂ) - (1 : ℝ) * Complex.I) ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp at this
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 h2), ← Complex.norm_conj]
    simp [sub_eq_add_neg]
  have hback : ∀ y : ℝ, Complex.I * (closePhase 1 y + 1) / (closePhase 1 y - 1) = y ∧
      closePhase 1 y - 1 ≠ 0 := fun y => by
    unfold closePhase
    have h2 : ((y : ℂ) - (1 : ℝ) * Complex.I) ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp at this
    have h3 : ((y : ℂ) + (1 : ℝ) * Complex.I) / (y - (1 : ℝ) * Complex.I) - 1 =
        2 * Complex.I / (y - (1 : ℝ) * Complex.I) := by
      field_simp; push_cast; ring
    have h4 : ((y : ℂ) + (1 : ℝ) * Complex.I) / (y - (1 : ℝ) * Complex.I) + 1 =
        2 * y / (y - (1 : ℝ) * Complex.I) := by
      field_simp; push_cast; ring
    have h5 : (2 * Complex.I : ℂ) ≠ 0 := by simp
    rw [h3, h4]
    refine ⟨?_, div_ne_zero h5 h2⟩
    rw [← mul_div_assoc, div_div_div_cancel_right₀ h2, div_eq_iff h5]
    ring
  set r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 1) with hr
  have hr1 : ∀ n, 0 ≤ r n ∧ r n < 1 := fun n => by
    have h2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one h2]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have h4 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨by simp only [hr]; linarith, by simp only [hr]; linarith⟩
  have hrt : Tendsto r atTop (𝓝 1) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
    simpa [hr] using this
  have hmph : Measurable (closePhase 1) := by unfold closePhase; fun_prop
  have hlim := tendsto_integral_of_dominated_convergence (μ := cauchyMeasure 0 1)
    (F := fun n y => g (r n) (closePhase 1 y)) (f := fun y : ℝ => f y) (fun _ => K)
    (fun n => ?_) (integrable_const K) (fun n => ae_of_all _ fun y => ?_) ?_
  · have h6 : (fun n => ∫ y, g (r n) (closePhase 1 y) ∂cauchyMeasure 0 1) =
        fun _ => f (-Complex.I) := funext fun n => h1 _ (hr1 n).1 (hr1 n).2
    rw [h6] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds |>.symm ▸ rfl
  · have h7 : Continuous fun y : ℝ => g (r n) (closePhase 1 y) := by
      rw [continuous_iff_continuousAt]
      intro y
      obtain ⟨h2, h3⟩ := pointBound_back (hr1 n).1 (hr1 n).2 (hmem y).le
      have h4 : ContinuousAt f (Complex.I * (r n * closePhase 1 y + 1) /
          (r n * closePhase 1 y - 1)) :=
        ((hd _ h3).differentiableAt (hopen.mem_nhds h3)).continuousAt
      have h8 : ContinuousAt (closePhase 1) y := by
        unfold closePhase
        refine ContinuousAt.div (by fun_prop) (by fun_prop) fun h => ?_
        have := congrArg Complex.im h
        simp at this
      refine ContinuousAt.comp (f := fun y : ℝ => Complex.I * (r n * closePhase 1 y + 1) /
          (r n * closePhase 1 y - 1)) h4 ?_
      exact ContinuousAt.div (by fun_prop) (by fun_prop) h2
    exact h7.aestronglyMeasurable
  · obtain ⟨-, h3⟩ := pointBound_back (hr1 n).1 (hr1 n).2 (hmem y).le
    exact hb _ h3
  · refine hc.mono fun y hy => ?_
    obtain ⟨h2, h3⟩ := hback y
    have h4 : Tendsto (fun n => Complex.I * (r n * closePhase 1 y + 1) /
        (r n * closePhase 1 y - 1)) atTop (𝓝 (y : ℂ)) := by
      have h5 : Tendsto (fun n => ((r n : ℝ) : ℂ)) atTop (𝓝 1) := by
        have := (Complex.continuous_ofReal.tendsto 1).comp hrt
        rwa [Complex.ofReal_one] at this
      have h6 : Tendsto (fun n => (r n : ℂ) * closePhase 1 y) atTop (𝓝 (closePhase 1 y)) := by
        simpa using h5.mul_const (closePhase 1 y)
      have h7 := ((h6.add_const 1).const_mul Complex.I).div (h6.sub_const 1) h3
      rwa [h2] at h7
    exact Tendsto.comp hy h4

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix `H - i D + z P` with real diagonal matrices `D` and `P`. -/
def pointBound_T (H : Matrix ι ι ℝ) (D P : ι → ℝ) (z : ℂ) : Matrix ι ι ℂ :=
  H.map (fun t => (t : ℂ)) - Complex.I • diagonal (fun x => (D x : ℂ)) +
    z • diagonal (fun x => (P x : ℂ))

private theorem pointBound_T_mulVec (H : Matrix ι ι ℝ) (D P : ι → ℝ) (z : ℂ) (w : ι → ℂ) (i : ι) :
    (pointBound_T H D P z *ᵥ w) i =
      (∑ j, (H i j : ℂ) * w j) - Complex.I * (D i * w i) + z * (P i * w i) := by
  simp only [pointBound_T, add_mulVec, sub_mulVec, smul_mulVec, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, mulVec_diagonal, smul_eq_mul]
  rfl

/-- The dissipation of `H - i D + z P`. -/
private theorem pointBound_T_im {H : Matrix ι ι ℝ} (hH : Hᵀ = H) (D P : ι → ℝ) (z : ℂ)
    (w : ι → ℂ) : (∑ i, star (w i) * (pointBound_T H D P z *ᵥ w) i).im =
      z.im * (∑ i, P i * ‖w i‖ ^ 2) - ∑ i, D i * ‖w i‖ ^ 2 := by
  have h0 : (∑ i, star (w i) * ∑ j, (H i j : ℂ) * w j).im = 0 := by
    simp only [Finset.mul_sum]
    have h1 : star (∑ i, ∑ j, star (w i) * ((H i j : ℂ) * w j)) =
        ∑ i, ∑ j, star (w i) * ((H i j : ℂ) * w j) := by
      simp only [star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have h2 : H j i = H i j := congrFun (congrFun hH i) j
      rw [h2]
      simp only [Complex.star_def, Complex.conj_ofReal]
      ring
    exact Complex.conj_eq_iff_im.1 h1
  have h1 : ∀ i, star (w i) * (pointBound_T H D P z *ᵥ w) i =
      star (w i) * (∑ j, (H i j : ℂ) * w j) - Complex.I * ((D i * ‖w i‖ ^ 2 : ℝ) : ℂ) +
        z * ((P i * ‖w i‖ ^ 2 : ℝ) : ℂ) := fun i => by
    rw [pointBound_T_mulVec]
    have h2 : star (w i) * w i = ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, ← h2]
    ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Complex.add_im, Complex.sub_im,
    h0, ← Finset.mul_sum, ← Complex.ofReal_sum]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.ofReal_re]
  ring

/-- The column `w = (H - i D + z P)⁻¹ e_x`. -/
private theorem pointBound_col {H : Matrix ι ι ℝ} (hH : Hᵀ = H) (D P : ι → ℝ) {z : ℂ}
    (hu : (pointBound_T H D P z).det ≠ 0) (x : ι) :
    pointBound_T H D P z *ᵥ (fun i => (pointBound_T H D P z)⁻¹ i x) = Pi.single x 1 ∧
    ((pointBound_T H D P z)⁻¹ x x).im = (∑ i, D i * ‖(pointBound_T H D P z)⁻¹ i x‖ ^ 2) -
      z.im * ∑ i, P i * ‖(pointBound_T H D P z)⁻¹ i x‖ ^ 2 := by
  set M := pointBound_T H D P z with hM
  have h1 : M *ᵥ (fun i => M⁻¹ i x) = Pi.single x 1 := by
    have h2 : (fun i => M⁻¹ i x) = M⁻¹ *ᵥ Pi.single x 1 := by
      ext i; simp
    rw [h2, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hu), one_mulVec]
  refine ⟨h1, ?_⟩
  have h3 := pointBound_T_im hH D P z (fun i => M⁻¹ i x)
  rw [← hM, h1] at h3
  have h4 : ∑ i, star (M⁻¹ i x) * (Pi.single x 1 : ι → ℂ) i = star (M⁻¹ x x) := by
    simp [Pi.single_apply]
  rw [h4] at h3
  have h5 : (star (M⁻¹ x x)).im = -(M⁻¹ x x).im := by simp
  rw [h5] at h3
  linarith

/-- A singular point in the lower half-plane makes all the matrices singular. -/
private theorem pointBound_det {H : Matrix ι ι ℝ} (hH : Hᵀ = H) {D P : ι → ℝ} (hD : ∀ i, 0 ≤ D i)
    (hP : ∀ i, 0 ≤ P i) {z : ℂ} (hz : z.im < 0) (hu : (pointBound_T H D P z).det = 0) (z' : ℂ) :
    (pointBound_T H D P z').det = 0 := by
  obtain ⟨w, hw, h0⟩ := exists_mulVec_eq_zero_iff.2 hu
  refine exists_mulVec_eq_zero_iff.1 ⟨w, hw, ?_⟩
  have h1 := pointBound_T_im hH D P z w
  rw [h0] at h1
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, Complex.zero_im] at h1
  have h2 : ∀ i ∈ Finset.univ, 0 ≤ P i * ‖w i‖ ^ 2 := fun i _ => mul_nonneg (hP i) (sq_nonneg _)
  have h3 : 0 ≤ ∑ i, D i * ‖w i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hD i) (sq_nonneg _)
  have h4 : ∑ i, P i * ‖w i‖ ^ 2 = 0 := by nlinarith [Finset.sum_nonneg h2]
  have h5 : ∀ i, (P i : ℂ) * w i = 0 := fun i => by
    have h6 := (Finset.sum_eq_zero_iff_of_nonneg h2).1 h4 i (Finset.mem_univ i)
    rcases mul_eq_zero.1 h6 with h | h
    · rw [h]; simp
    · rw [norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h), mul_zero]
  funext i
  have h7 := congrFun h0 i
  rw [pointBound_T_mulVec, h5, mul_zero] at h7 ⊢
  exact h7

private theorem pointBound_det_entire (M : ℂ → Matrix ι ι ℂ)
    (hM : ∀ i j, Differentiable ℂ fun z => M z i j) : Differentiable ℂ fun z => (M z).det := by
  simp only [det_apply']
  refine Differentiable.fun_sum fun σ _ => (differentiable_const _).mul ?_
  exact Differentiable.fun_finsetProd fun i _ => hM _ _

private theorem pointBound_inv_diff (M : ℂ → Matrix ι ι ℂ)
    (hM : ∀ i j, Differentiable ℂ fun z => M z i j) {z : ℂ} (hz : (M z).det ≠ 0) (i j : ι) :
    DifferentiableAt ℂ (fun z => (M z)⁻¹ i j) z := by
  have h1 : Differentiable ℂ fun z => (M z).adjugate i j := by
    simp only [adjugate_apply]
    refine pointBound_det_entire _ fun a c => ?_
    by_cases h : a = j
    · simp [updateRow_apply, h]
    · simp only [updateRow_apply, h, ite_false]; exact hM a c
  simp only [inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact ((pointBound_det_entire M hM z).inv hz).mul (h1 z)

omit [Fintype ι] in
private theorem pointBound_T_entire (H : Matrix ι ι ℝ) (D P : ι → ℝ) (i j : ι) :
    Differentiable ℂ fun z => pointBound_T H D P z i j := by
  simp only [pointBound_T, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

/-- Except at finitely many real points the matrices are regular when one is. -/
private theorem pointBound_det_ae (H : Matrix ι ι ℝ) (D P : ι → ℝ) {z : ℂ}
    (hu : (pointBound_T H D P z).det ≠ 0) :
    ∀ᵐ y : ℝ ∂cauchyMeasure 0 1, (pointBound_T H D P y).det ≠ 0 := by
  set M0 := pointBound_T H D P 0
  set p : Polynomial ℂ := (M0.map Polynomial.C +
    (Polynomial.X : Polynomial ℂ) • (diagonal fun x => (P x : ℂ)).map Polynomial.C).det with hp
  have h1 : ∀ z, p.eval z = (pointBound_T H D P z).det := fun z => by
    rw [hp, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases h : i = j
    · subst h; simp [M0, pointBound_T]; ring
    · simp [M0, pointBound_T, h]
  have h2 : p ≠ 0 := fun h => hu (by rw [← h1, h, Polynomial.eval_zero])
  have hac : cauchyMeasure 0 1 ≪ volume := by
    rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]
    exact withDensity_absolutelyContinuous _ _
  refine hac.ae_le ?_
  have h3 : {y : ℝ | (pointBound_T H D P y).det = 0}.Finite := by
    refine Set.Finite.subset ((Polynomial.finite_setOfPred_isRoot h2).preimage
      (f := fun y : ℝ => (y : ℂ)) Complex.ofReal_injective.injOn) fun y hy => ?_
    change p.eval (y : ℂ) = 0
    rw [h1]; exact hy
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h3.measure_zero volume)] with y hy
  exact hy

/-- The diagonal entry at a site of strength `D x`: for `Im z ≤ 0` its imaginary part is
nonnegative and `D x` times its modulus is at most one. -/
private theorem pointBound_entry {H : Matrix ι ι ℝ} (hH : Hᵀ = H) {D P : ι → ℝ}
    (hD : ∀ i, 0 ≤ D i) (hP : ∀ i, 0 ≤ P i) {z : ℂ} (hz : z.im ≤ 0) (x : ι) :
    0 ≤ ((pointBound_T H D P z)⁻¹ x x).im ∧ D x * ‖(pointBound_T H D P z)⁻¹ x x‖ ≤ 1 := by
  by_cases hu : (pointBound_T H D P z).det = 0
  · rw [nonsing_inv_apply_not_isUnit _ (by simp [hu])]
    simp
  obtain ⟨-, h1⟩ := pointBound_col hH D P hu x
  set M := pointBound_T H D P z
  have h2 : 0 ≤ ∑ i, P i * ‖M⁻¹ i x‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hP i) (sq_nonneg _)
  have h3 : D x * ‖M⁻¹ x x‖ ^ 2 ≤ ∑ i, D i * ‖M⁻¹ i x‖ ^ 2 :=
    Finset.single_le_sum (f := fun i => D i * ‖M⁻¹ i x‖ ^ 2)
      (fun i _ => mul_nonneg (hD i) (sq_nonneg _)) (Finset.mem_univ x)
  have h4 : 0 ≤ D x * ‖M⁻¹ x x‖ ^ 2 := mul_nonneg (hD x) (sq_nonneg _)
  have h5 := Complex.im_le_norm (M⁻¹ x x)
  refine ⟨by nlinarith, ?_⟩
  have h6 : D x * ‖M⁻¹ x x‖ ^ 2 ≤ ‖M⁻¹ x x‖ := by nlinarith
  rcases (norm_nonneg (M⁻¹ x x)).eq_or_lt with h | h
  · rw [← h]; simp
  · refine le_of_mul_le_mul_right ?_ h
    nlinarith

/-- The Cauchy mean of `D x Im G_xx` is at most its modulus at `-i`. -/
private theorem pointBound_cauchy {H : Matrix ι ι ℝ} (hH : Hᵀ = H) {D P : ι → ℝ}
    (hD : ∀ i, 0 ≤ D i) (hP : ∀ i, 0 ≤ P i) (x : ι) :
    ∫ y : ℝ, D x * ((pointBound_T H D P y)⁻¹ x x).im ∂cauchyMeasure 0 1 ≤
      D x * ‖(pointBound_T H D P (-Complex.I))⁻¹ x x‖ := by
  have hi : (-Complex.I).im < 0 := by simp
  by_cases hu : (pointBound_T H D P (-Complex.I)).det = 0
  · have h1 : ∀ z, (pointBound_T H D P z)⁻¹ x x = 0 := fun z => by
      rw [nonsing_inv_apply_not_isUnit _ (by simp [pointBound_det hH hD hP hi hu z])]
      rfl
    simp [h1]
  have hreg : ∀ z : ℂ, z.im < 0 → (pointBound_T H D P z).det ≠ 0 := fun z hz h =>
    hu (pointBound_det hH hD hP hz h _)
  set f : ℂ → ℂ := fun z => D x * (pointBound_T H D P z)⁻¹ x x with hf
  have hfd : ∀ z, (pointBound_T H D P z).det ≠ 0 → DifferentiableAt ℂ f z := fun z hz =>
    (differentiableAt_const _).mul
      (pointBound_inv_diff _ (pointBound_T_entire H D P) hz x x)
  have hfn : ∀ z : ℂ, z.im ≤ 0 → ‖f z‖ ≤ 1 := fun z hz => by
    simp only [hf, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hD x)]
    exact (pointBound_entry hH hD hP hz x).2
  have hae := pointBound_det_ae H D P hu
  have hmean := pointBound_cauchy_mean (f := f) (K := 1)
    (fun z hz => (hfd z (hreg z hz)).differentiableWithinAt) (fun z hz => hfn z hz.le)
    (hae.mono fun y hy => (hfd y hy).continuousAt)
  have hint : Integrable (fun y : ℝ => f y) (cauchyMeasure 0 1) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun y => hfn y (by simp))
    have h2 : Measurable fun y : ℝ => f y := by
      have h3 : Continuous fun y : ℝ => (pointBound_T H D P y).det :=
        (pointBound_det_entire _ (pointBound_T_entire H D P)).continuous.comp
          Complex.continuous_ofReal
      have h4 : Continuous fun y : ℝ => (pointBound_T H D P y).adjugate x x := by
        simp only [adjugate_apply]
        refine (pointBound_det_entire (fun z => (pointBound_T H D P z).updateRow x
          (Pi.single x 1)) fun a c => ?_).continuous.comp Complex.continuous_ofReal
        by_cases h : a = x
        · simp [updateRow_apply, h]
        · simp only [updateRow_apply, h, ite_false]; exact pointBound_T_entire H D P a c
      simp only [hf, inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
      exact measurable_const.mul (h3.measurable.inv.mul h4.measurable)
    exact h2.aestronglyMeasurable
  have h5 : ∫ y : ℝ, D x * ((pointBound_T H D P y)⁻¹ x x).im ∂cauchyMeasure 0 1 =
      (∫ y : ℝ, f y ∂cauchyMeasure 0 1).im := by
    have h6 := integral_im (𝕜 := ℂ) hint
    refine Eq.trans ?_ h6
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp [hf]
  rw [h5, hmean]
  refine (Complex.im_le_norm _).trans (le_of_eq ?_)
  simp only [hf, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hD x)]

end Poisson

section Smear

open Matrix Filter Topology ENNReal

/-- The standard Gaussian law translated by `a`. -/
private theorem pointBound_gauss_shift (a : ℝ) : gaussianReal a 1 =
    (gaussianReal 0 1).withDensity fun u => ENNReal.ofReal (Real.exp (a * u - a ^ 2 / 2)) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  funext u
  simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal]
  rw [← ENNReal.ofReal_mul (by positivity), mul_assoc (_)⁻¹, ← Real.exp_add]
  congr 3
  simp
  ring

/-- The product standard Gaussian law translated by the vector `v`. -/
private theorem pointBound_gauss_translate {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun x => x + v) =
      (Measure.pi fun _ : ι => gaussianReal 0 1).withDensity
        fun x => ENNReal.ofReal (Real.exp (∑ i, (v i * x i - v i ^ 2 / 2))) := by
  have h1 : (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun x => x + v) =
      Measure.pi fun i : ι => gaussianReal (v i) 1 := by
    have := Measure.pi_map_pi (μ := fun _ : ι => gaussianReal 0 1)
      (f := fun i (u : ℝ) => u + v i) (fun i => by fun_prop)
    simp only [gaussianReal_map_add_const, zero_add] at this
    exact this
  rw [h1]
  refine Measure.pi_eq fun B hB => ?_
  set g : ι → ℝ → ℝ≥0∞ := fun i =>
    (B i).indicator fun u => ENNReal.ofReal (Real.exp (v i * u - v i ^ 2 / 2)) with hgdef
  have hg : ∀ i, Measurable (g i) := fun i => Measurable.indicator (by fun_prop) (hB i)
  have hrw : (Set.univ.pi B).indicator
      (fun x => ENNReal.ofReal (Real.exp (∑ i, (v i * x i - v i ^ 2 / 2)))) =
      fun x => ∏ i, g i (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi B
    · have hx' : ∀ i, x i ∈ B i := fun i => hx i (Set.mem_univ i)
      rw [Set.indicator_of_mem hx, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun i _ => Real.exp_nonneg _]
      exact Finset.prod_congr rfl fun i _ => by simp [hgdef, hx' i]
    · obtain ⟨i, hi⟩ : ∃ i, x i ∉ B i := by simpa [Set.mem_pi] using hx
      rw [Set.indicator_of_notMem hx, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hgdef, hi])]
  rw [withDensity_apply _ (MeasurableSet.univ_pi hB),
    ← lintegral_indicator (MeasurableSet.univ_pi hB), hrw]
  have := lintegral_prod_eq_prod_lintegral_of_indepFun
    (μ := Measure.pi fun _ : ι => gaussianReal 0 1) Finset.univ (fun i (x : ι → ℝ) => g i (x i))
    (iIndepFun_pi (X := g) fun i => (hg i).aemeasurable)
    (fun i => (hg i).comp (measurable_pi_apply i))
  rw [this]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [(measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).lintegral_comp (hg i), hgdef,
    lintegral_indicator (hB i), pointBound_gauss_shift (v i), withDensity_apply _ (hB i)]

/-- The centred Cauchy law is symmetric. -/
private theorem pointBound_cauchy_neg :
    MeasurePreserving (fun y : ℝ => -y) (cauchyMeasure 0 1) (cauchyMeasure 0 1) := by
  refine ⟨measurable_neg, Measure.ext_of_lintegral _ fun φ hφ => ?_⟩
  have h1 : cauchyMeasure 0 1 = volume.withDensity (cauchyPDF 0 1) :=
    cauchyMeasure_of_scale_ne_zero 0 one_ne_zero
  have h2 : ∀ y, cauchyPDF 0 1 (-y) = cauchyPDF 0 1 y := fun y => by
    simp [cauchyPDF_def, cauchyPDFReal_def]
  rw [lintegral_map hφ measurable_neg, h1,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_cauchyPDF 0 1) hφ,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_cauchyPDF 0 1)
      (show Measurable fun y => φ (-y) from hφ.comp measurable_neg)]
  rw [← lintegral_neg_eq_self (μ := (volume : Measure ℝ))]
  refine lintegral_congr fun y => ?_
  simp [h2]

/-- The constant of the comparison of the Gaussian law with its Cauchy translates. -/
def pointBound_c : ℝ := ∫ y : ℝ, Real.exp (-(25 / 2 * y ^ 2)) ∂cauchyMeasure 0 1

private theorem pointBound_c_pos : 0 < pointBound_c := by
  unfold pointBound_c
  refine integral_exp_pos (f := fun y : ℝ => -(25 / 2 * y ^ 2)) ?_
  refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  nlinarith [sq_nonneg y]

/-- The Gaussian mean of a function is at most a constant times the mean over its translates by a
Cauchy multiple of a vector of bounded length. -/
private theorem pointBound_smear {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : ∑ i, v i ^ 2 ≤ 25)
    {F : (ι → ℝ) → ℝ} (hF : Measurable F) (h0 : ∀ g, 0 ≤ F g) (h1 : ∀ g, F g ≤ 1) :
    pointBound_c * ∫ g, F g ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤
      ∫ g, ∫ y : ℝ, F (g + y • v) ∂cauchyMeasure 0 1
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  set γ := Measure.pi fun _ : ι => gaussianReal 0 1 with hγ
  set ρ := cauchyMeasure 0 1 with hρ
  set Φ : (ι → ℝ) → ℝ≥0∞ := fun g => ENNReal.ofReal (F g) with hΦ
  have mΦ : Measurable Φ := hF.ennreal_ofReal
  have mj : Measurable fun p : (ι → ℝ) × ℝ => F (p.1 + p.2 • v) := hF.comp (by fun_prop)
  set A : ℝ → ℝ≥0∞ := fun y => ∫⁻ g, Φ (g + y • v) ∂γ with hA
  have mA : Measurable A := by
    have : Measurable fun p : ℝ × (ι → ℝ) => Φ (p.2 + p.1 • v) := mΦ.comp (by fun_prop)
    exact this.lintegral_prod_right'
  have e1 : ∀ y, A y = ∫⁻ g, ENNReal.ofReal
      (Real.exp (y * (∑ i, v i * g i) - y ^ 2 * (∑ i, v i ^ 2) / 2)) * Φ g ∂γ := fun y => by
    have h2 : Measurable fun g : ι → ℝ => g + y • v := by fun_prop
    rw [hA]
    simp only
    rw [← lintegral_map mΦ h2, hγ, pointBound_gauss_translate,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) mΦ]
    refine lintegral_congr fun g => ?_
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.mul_sum,
      Finset.sum_div, mul_pow, mul_assoc]
  have e2 : ∀ y, 2 * ENNReal.ofReal (Real.exp (-(25 / 2 * y ^ 2))) * ∫⁻ g, Φ g ∂γ ≤
      A y + A (-y) := fun y => by
    rw [e1, e1, ← lintegral_add_left (by fun_prop), ← lintegral_const_mul _ mΦ]
    refine lintegral_mono fun g => ?_
    rw [← add_mul]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    set X := ∑ i, v i * g i
    set S := ∑ i, v i ^ 2
    have h3 : Real.exp (-(25 / 2 * y ^ 2)) ≤ Real.exp (-(y ^ 2 * S / 2)) :=
      Real.exp_le_exp.2 (by nlinarith [sq_nonneg y])
    have h4 : 2 ≤ Real.exp (y * X) + Real.exp (-(y * X)) := by
      linarith [Real.add_one_le_exp (y * X), Real.add_one_le_exp (-(y * X))]
    have h5 : Real.exp (y * X - y ^ 2 * S / 2) =
        Real.exp (y * X) * Real.exp (-(y ^ 2 * S / 2)) := by rw [← Real.exp_add]; ring_nf
    have h6 : Real.exp (-y * X - (-y) ^ 2 * S / 2) =
        Real.exp (-(y * X)) * Real.exp (-(y ^ 2 * S / 2)) := by rw [← Real.exp_add]; ring_nf
    rw [h5, h6, ← add_mul]
    exact mul_le_mul h4 h3 (Real.exp_pos _).le (by linarith)
  have e3 : ∫⁻ y, A (-y) ∂ρ = ∫⁻ y, A y ∂ρ := pointBound_cauchy_neg.lintegral_comp mA
  have e4 : ENNReal.ofReal pointBound_c * ∫⁻ g, Φ g ∂γ ≤ ∫⁻ y, A y ∂ρ := by
    have h2 : ENNReal.ofReal pointBound_c =
        ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(25 / 2 * y ^ 2))) ∂ρ := by
      refine ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun y => (Real.exp_pos _).le)
      refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      nlinarith [sq_nonneg y]
    have h3 := lintegral_mono (μ := ρ) e2
    rw [lintegral_add_left mA, e3, ← two_mul, lintegral_mul_const _ (by fun_prop),
      lintegral_const_mul _ (by fun_prop), ← h2, mul_assoc] at h3
    exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h3
  have e5 : ∫⁻ y, A y ∂ρ = ∫⁻ g, ∫⁻ y, Φ (g + y • v) ∂ρ ∂γ :=
    lintegral_lintegral_swap (f := fun y g => Φ (g + y • v)) (by
      have : Measurable fun p : ℝ × (ι → ℝ) => Φ (p.2 + p.1 • v) := mΦ.comp (by fun_prop)
      exact this.aemeasurable)
  have hi : ∀ g, Integrable (fun y : ℝ => F (g + y • v)) ρ := fun g =>
    Integrable.of_bound (hF.comp (by fun_prop)).aestronglyMeasurable 1
      (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (h0 _)]; exact h1 _)
  have mI : Measurable fun g => ∫ y : ℝ, F (g + y • v) ∂ρ :=
    mj.stronglyMeasurable.integral_prod_right'.measurable
  have hI : ∀ g, 0 ≤ ∫ y : ℝ, F (g + y • v) ∂ρ ∧ ∫ y : ℝ, F (g + y • v) ∂ρ ≤ 1 := fun g =>
    ⟨integral_nonneg fun y => h0 _, by
      refine (integral_mono (hi g) (integrable_const 1) fun y => h1 _).trans ?_
      simp⟩
  have e6 : ENNReal.ofReal (∫ g, ∫ y : ℝ, F (g + y • v) ∂ρ ∂γ) =
      ∫⁻ g, ∫⁻ y, Φ (g + y • v) ∂ρ ∂γ := by
    rw [ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound mI.aestronglyMeasurable 1
      (ae_of_all _ fun g => by rw [Real.norm_of_nonneg (hI g).1]; exact (hI g).2))
      (ae_of_all _ fun g => (hI g).1)]
    refine lintegral_congr fun g => ?_
    exact ofReal_integral_eq_lintegral_ofReal (hi g) (ae_of_all _ fun y => h0 _)
  have e7 : ENNReal.ofReal (∫ g, F g ∂γ) = ∫⁻ g, Φ g ∂γ :=
    ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound hF.aestronglyMeasurable 1
      (ae_of_all _ fun g => by rw [Real.norm_of_nonneg (h0 g)]; exact h1 g))
      (ae_of_all _ fun g => h0 g)
  rw [← e7, e5, ← e6, ← ENNReal.ofReal_mul pointBound_c_pos.le] at e4
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun g => (hI g).1)).1 e4

end Smear

section Local

open Matrix

variable {l : ℕ} [NeZero l]

private theorem pointBound_cyc_tri (a b c : ZMod l) : Anderson2D.cyclicDist a c ≤
    Anderson2D.cyclicDist a b + Anderson2D.cyclicDist b c := by
  have h1 : ∀ a b : ZMod l, Anderson2D.cyclicDist a b = (a - b).valMinAbs.natAbs := fun a b => by
    rw [Anderson2D.cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
    split_ifs with h
    · simp [h]
    · rfl
  rw [h1, h1, h1]
  have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
  rw [sub_add_sub_cancel] at h
  exact h.trans (Int.natAbs_add_le _ _)

private theorem pointBound_tri (x y z : Site l) : Anderson2D.torusDist x z ≤
    Anderson2D.torusDist x y + Anderson2D.torusDist y z := by
  have h1 := pointBound_cyc_tri x.1 y.1 z.1
  have h2 := pointBound_cyc_tri x.2 y.2 z.2
  unfold Anderson2D.torusDist
  omega

omit [NeZero l] in
private theorem pointBound_comm (x y : Site l) :
    Anderson2D.torusDist x y = Anderson2D.torusDist y x := by
  unfold Anderson2D.torusDist Anderson2D.cyclicDist
  rw [min_comm (x.1 - y.1).val, min_comm (x.2 - y.2).val]

omit [NeZero l] in
private theorem pointBound_self (x : Site l) : Anderson2D.torusDist x x = 0 := by
  simp [Anderson2D.torusDist, Anderson2D.cyclicDist]

private theorem pointBound_step (z : Site l) {e : Site l} (he : e = (1, 0) ∨ e = (0, 1)) :
    Anderson2D.torusDist z (z + e) ≤ 1 := by
  have h : (1 : ZMod l).val ≤ 1 := by
    rcases Nat.lt_or_ge 1 l with h | h
    · rw [ZMod.val_one'' h.ne']
    · have := ZMod.val_lt (1 : ZMod l); omega
  rcases he with rfl | rfl <;>
    simp [Anderson2D.torusDist, Anderson2D.cyclicDist, h]

/-- The square of radius `q` about `x` is a box of side `2 q + 1`. -/
private theorem pointBound_box {q : ℕ} {x z : Site l} (h : Anderson2D.torusDist x z ≤ q) :
    z ∈ Packet.latBox (x.1 - (q : ZMod l), x.2 - (q : ZMod l)) (2 * q + 1) (2 * q + 1) := by
  have h1 : ∀ a b : ZMod l, Anderson2D.cyclicDist a b ≤ q →
      ∃ i < 2 * q + 1, a - q + (i : ZMod l) = b := fun a b h => by
    unfold Anderson2D.cyclicDist at h
    rcases min_le_iff.1 h with h | h
    · refine ⟨q - (a - b).val, by omega, ?_⟩
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val]; ring
    · refine ⟨q + (b - a).val, by omega, ?_⟩
      rw [Nat.cast_add, ZMod.natCast_zmod_val]; ring
  obtain ⟨i, hi, e1⟩ := h1 x.1 z.1 ((le_max_left _ _).trans h)
  obtain ⟨j, hj, e2⟩ := h1 x.2 z.2 ((le_max_right _ _).trans h)
  unfold Packet.latBox
  rw [Finset.mem_image]
  exact ⟨(i, j), by simp [hi, hj], Prod.ext e1 e2⟩

/-- The action of the lattice operator. -/
private theorem pointBound_ham (V : Site l → ℝ) (E : ℝ) (u : Site l → ℂ) (z : Site l) :
    ∑ w, (((torusHam l V - E • 1 : Matrix (Site l) (Site l) ℝ) z w : ℝ) : ℂ) * u w =
      u (z + (1, 0)) + u (z - (1, 0)) + u (z + (0, 1)) + u (z - (0, 1)) + ((V z - E : ℝ) : ℂ) * u z
      := by
  have h1 : ∀ w, (((torusHam l V - E • 1 : Matrix (Site l) (Site l) ℝ) z w : ℝ) : ℂ) * u w =
      (if w = z + (1, 0) then u w else 0) + (if w = z - (1, 0) then u w else 0) +
      (if w = z + (0, 1) then u w else 0) + (if w = z - (0, 1) then u w else 0) +
      (if w = z then ((V z - E : ℝ) : ℂ) * u w else 0) := fun w => by
    have h2 : (torusHam l V - E • 1 : Matrix (Site l) (Site l) ℝ) z w =
        ((if w = z + (1, 0) then 1 else 0) + (if w = z - (1, 0) then 1 else 0) +
          (if w = z + (0, 1) then 1 else 0) + (if w = z - (0, 1) then 1 else 0)) +
          (if w = z then V z - E else 0) := by
      simp only [torusHam, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        Anderson2D.hopping, Matrix.of_apply, Matrix.one_apply, Matrix.diagonal_apply,
        eq_comm (a := z) (b := w), smul_eq_mul]
      have h3 : ∀ p : Prop, ∀ [Decidable p], (if p then (1 : ℂ) else 0).re = if p then 1 else 0 :=
        fun p _ => by split_ifs <;> simp
      simp only [Complex.add_re, h3]
      split_ifs <;> ring
    rw [h2]
    have h4 : ∀ p : Prop, ∀ [Decidable p], ∀ r : ℝ, ((if p then r else 0 : ℝ) : ℂ) =
        if p then (r : ℂ) else 0 := fun p _ r => by split_ifs <;> simp
    simp only [Complex.ofReal_add, h4, add_mul, ite_mul, zero_mul, one_mul, Complex.ofReal_one]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Summation by parts with a cutoff along one step. -/
private theorem pointBound_ims (c f : Site l → ℝ) (v : Site l) :
    ∑ z, c z ^ 2 * (f z * (2 * f z - f (z + v) - f (z - v))) =
      (∑ z, (c (z + v) * f (z + v) - c z * f z) ^ 2) -
        ∑ z, (c (z + v) - c z) ^ 2 * (f z * f (z + v)) := by
  have hs : ∀ F : Site l → ℝ, ∑ z, F (z + v) = ∑ z, F z := fun F =>
    Equiv.sum_comp (Equiv.addRight v) F
  have h1 : ∑ z, c z ^ 2 * (f z * (f z - f (z - v))) =
      ∑ z, c (z + v) ^ 2 * (f (z + v) * (f (z + v) - f z)) := by
    rw [← hs]; simp only [add_sub_cancel_right]
  have h2 : ∑ z, c z ^ 2 * (f z * (2 * f z - f (z + v) - f (z - v))) =
      (∑ z, c z ^ 2 * (f z * (f z - f (z + v)))) + ∑ z, c z ^ 2 * (f z * (f z - f (z - v))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [h2, h1, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- The cutoff `1 - d(x, z)/q` on the square of radius `q`. -/
def pointBound_cut (q : ℕ) (x z : Site l) : ℝ :=
  max 0 (1 - (Anderson2D.torusDist x z : ℝ) / q)

omit [NeZero l] in
private theorem pointBound_cut_mem {q : ℕ} (x z : Site l) :
    0 ≤ pointBound_cut q x z ∧ pointBound_cut q x z ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by
    have : (0 : ℝ) ≤ (Anderson2D.torusDist x z : ℝ) / q := by positivity
    linarith)⟩

omit [NeZero l] in
private theorem pointBound_cut_off {q : ℕ} (hq : 0 < q) {x z : Site l}
    (h : q ≤ Anderson2D.torusDist x z) : pointBound_cut q x z = 0 := by
  have h1 : (0 : ℝ) < q := by exact_mod_cast hq
  refine max_eq_left ?_
  rw [sub_nonpos, le_div_iff₀ h1, one_mul]
  exact_mod_cast h

/-- The error of the cutoff along one bond. -/
private theorem pointBound_cut_step {q : ℕ} (hq : 0 < q) {a : ℝ} (ha : 0 < a) (haq : 1 ≤ a * q)
    (x z : Site l) {e : Site l} (he : e = (1, 0) ∨ e = (0, 1)) (f : Site l → ℝ) :
    |(pointBound_cut q x (z + e) - pointBound_cut q x z) ^ 2 * (f z * f (z + e))| ≤
      a ^ 2 / 2 * ((if Anderson2D.torusDist x z ≤ q then f z ^ 2 else 0) +
        if Anderson2D.torusDist x (z + e) ≤ q then f (z + e) ^ 2 else 0) := by
  have h1 : (0 : ℝ) < q := by exact_mod_cast hq
  have d1 := pointBound_tri x z (z + e)
  have d2 := pointBound_tri x (z + e) z
  have d3 := pointBound_step z he
  rw [pointBound_comm (z + e) z] at d2
  set m := Anderson2D.torusDist x z with hm
  set n := Anderson2D.torusDist x (z + e) with hn
  have hf : |f z * f (z + e)| ≤ (f z ^ 2 + f (z + e) ^ 2) / 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (f z - f (z + e)), sq_nonneg (f z + f (z + e))]
  by_cases hin : m ≤ q ∧ n ≤ q
  · rw [ite_eq_left hin.1, ite_eq_left hin.2, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h2 : |pointBound_cut q x (z + e) - pointBound_cut q x z| ≤ a := by
      have h3 : |pointBound_cut q x (z + e) - pointBound_cut q x z| ≤ |(n : ℝ) - m| / q := by
        unfold pointBound_cut
        rw [← hm, ← hn]
        refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
        rw [sub_self, abs_zero, max_eq_right (abs_nonneg _),
          show (1 - (n : ℝ) / q - (1 - m / q)) = -((n - m) / q) by ring, abs_neg, abs_div,
          abs_of_pos h1]
      have h4 : |(n : ℝ) - m| ≤ 1 := by
        rw [abs_le]
        have e1 : (n : ℝ) ≤ m + 1 := by exact_mod_cast (by omega : n ≤ m + 1)
        have e2 : (m : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : m ≤ n + 1)
        constructor <;> linarith
      refine h3.trans ((div_le_iff₀ h1).2 (h4.trans haq))
    have h5 : (pointBound_cut q x (z + e) - pointBound_cut q x z) ^ 2 ≤ a ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    calc _ ≤ a ^ 2 * ((f z ^ 2 + f (z + e) ^ 2) / 2) :=
          mul_le_mul h5 hf (abs_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  · have h3 : q ≤ m ∧ q ≤ n := by omega
    rw [pointBound_cut_off hq h3.1, pointBound_cut_off hq h3.2]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      abs_zero]
    positivity

/-- The localized form of `4 - (sum over the neighbours)` against the Dirichlet sum. -/
private theorem pointBound_grad {q : ℕ} (hq : 0 < q) {a : ℝ} (ha : 0 < a) (haq : 1 ≤ a * q)
    (x : Site l) (f : Site l → ℝ) :
    Packet.latGrad (fun z => pointBound_cut q x z * f z) ≤
      (∑ z, pointBound_cut q x z ^ 2 * (f z * (4 * f z -
        (f (z + (1, 0)) + f (z - (1, 0)) + f (z + (0, 1)) + f (z - (0, 1)))))) +
      2 * a ^ 2 * ∑ z, if Anderson2D.torusDist x z ≤ q then f z ^ 2 else 0 := by
  set S := ∑ z, if Anderson2D.torusDist x z ≤ q then f z ^ 2 else 0 with hS
  have h1 : ∀ e : Site l, e = (1, 0) ∨ e = (0, 1) →
      ∑ z, (pointBound_cut q x (z + e) - pointBound_cut q x z) ^ 2 * (f z * f (z + e)) ≤
        a ^ 2 * S := fun e he => by
    calc _ ≤ ∑ z, a ^ 2 / 2 * ((if Anderson2D.torusDist x z ≤ q then f z ^ 2 else 0) +
        if Anderson2D.torusDist x (z + e) ≤ q then f (z + e) ^ 2 else 0) :=
          Finset.sum_le_sum fun z _ =>
            (le_abs_self _).trans (pointBound_cut_step hq ha haq x z he f)
      _ = a ^ 2 * S := by
          have h2 : ∑ z, (if Anderson2D.torusDist x (z + e) ≤ q then f (z + e) ^ 2 else 0) = S :=
            Equiv.sum_comp (Equiv.addRight e) fun z =>
              if Anderson2D.torusDist x z ≤ q then f z ^ 2 else 0
          rw [← Finset.mul_sum, Finset.sum_add_distrib, h2, ← hS]
          ring
  have h2 := pointBound_ims (pointBound_cut q x) f (1, 0)
  have h3 := pointBound_ims (pointBound_cut q x) f (0, 1)
  have h4 := h1 _ (Or.inl rfl)
  have h5 := h1 _ (Or.inr rfl)
  have h6 : ∑ z, pointBound_cut q x z ^ 2 * (f z * (4 * f z -
        (f (z + (1, 0)) + f (z - (1, 0)) + f (z + (0, 1)) + f (z - (0, 1))))) =
      (∑ z, pointBound_cut q x z ^ 2 * (f z * (2 * f z - f (z + (1, 0)) - f (z - (1, 0))))) +
      ∑ z, pointBound_cut q x z ^ 2 * (f z * (2 * f z - f (z + (0, 1)) - f (z - (0, 1)))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  unfold Packet.latGrad
  rw [Finset.sum_add_distrib, h6, h2, h3]
  linarith

/-- The value at `x` of the column `u` of the inverse at `-i`: the bound by the form constant `K₁`
and the constant `K₂` of the supremum bound. -/
private theorem pointBound_det_bound {q : ℕ} (hq : 0 < q) {a : ℝ} (ha : 0 < a) (haq : 1 ≤ a * q)
    (x : Site l) (V g D : Site l → ℝ) (hD : ∀ z, 0 ≤ D z) {y E K₁ K₂ K₃ δ : ℝ}
    (hV : ∀ z, Anderson2D.torusDist x z ≤ q → V z = a * g z + if z = x then y else 0)
    (hE : |E - 4| ≤ a ^ 2 * K₃) (hy : |y| ≤ δ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hform : ∀ f : Site l → ℝ, (∀ z, ¬ Anderson2D.torusDist x z ≤ q → f z = 0) →
      |Packet.latPair a f (fun z => g z / a * f z)| ≤
        1 / 4 * Packet.latGrad f + K₁ * Packet.latMass a f)
    (hsup : ∀ f : Site l → ℝ, f x ^ 2 ≤ K₂ * (Packet.latGrad f + Packet.latMass a f)) :
    let t := ‖(pointBound_T (torusHam l V - E • 1) D
      (fun z => if Anderson2D.torusDist x z ≤ q then a ^ 2 else 0) (-Complex.I))⁻¹ x x‖
    t ^ 2 ≤ K₂ * (4 / 3 * (t + (2 + K₃ + K₁) * t + δ * t ^ 2) + t) := by
  intro t
  set P : Site l → ℝ := fun z => if Anderson2D.torusDist x z ≤ q then a ^ 2 else 0 with hP
  have hP0 : ∀ z, 0 ≤ P z := fun z => by simp only [hP]; split_ifs <;> positivity
  have hδ : 0 ≤ δ := (abs_nonneg y).trans hy
  have ha2 : 0 < a ^ 2 := by positivity
  have hK₃ : 0 ≤ K₃ := by
    by_contra h
    have := (abs_nonneg _).trans hE
    nlinarith
  have hsymm : (torusHam l V - E • 1 : Matrix (Site l) (Site l) ℝ)ᵀ = torusHam l V - E • 1 := by
    have h1 : (torusHam l V)ᵀ = torusHam l V := by
      simpa [physHam] using physHam_symm (ncp := 0) (N := l) V (fun _ => 0) ∅ (fun _ => 0)
    rw [transpose_sub, transpose_smul, transpose_one, h1]
  by_cases hdet : (pointBound_T (torusHam l V - E • 1) D P (-Complex.I)).det = 0
  · have h0 : t = 0 := by
      simp only [t]
      rw [nonsing_inv_apply_not_isUnit _ (by rw [isUnit_iff_ne_zero, not_not]; exact hdet)]
      simp
    rw [h0]; simp
  obtain ⟨hcol, him⟩ := pointBound_col hsymm D P hdet x
  set u : Site l → ℂ := fun z => (pointBound_T (torusHam l V - E • 1) D P (-Complex.I))⁻¹ z x
    with hu
  have ht : t = ‖u x‖ := rfl
  have ht0 : 0 ≤ t := norm_nonneg _
  set M := ∑ z, P z * ‖u z‖ ^ 2 with hM
  have hMt : M ≤ t := by
    have h1 : 0 ≤ ∑ z, D z * ‖u z‖ ^ 2 :=
      Finset.sum_nonneg fun z _ => mul_nonneg (hD z) (sq_nonneg _)
    have h2 := Complex.im_le_norm (u x)
    change (u x).im = (∑ z, D z * ‖u z‖ ^ 2) - (-Complex.I).im * M at him
    rw [Complex.neg_im, Complex.I_im] at him
    linarith
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun z _ => mul_nonneg (hP0 z) (sq_nonneg _)
  set c := pointBound_cut q x with hc
  set f : Site l → ℝ := fun z => (u z).re with hf
  set k : Site l → ℝ := fun z => (u z).im with hk
  have hn : ∀ z, ‖u z‖ ^ 2 = f z ^ 2 + k z ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  -- the equation tested with `c² u`
  have heq : ∀ z, c z ^ 2 * (f z * (4 * f z -
        (f (z + (1, 0)) + f (z - (1, 0)) + f (z + (0, 1)) + f (z - (0, 1))))) +
      c z ^ 2 * (k z * (4 * k z -
        (k (z + (1, 0)) + k (z - (1, 0)) + k (z + (0, 1)) + k (z - (0, 1))))) =
      c z ^ 2 * ((V z + (4 - E)) * ‖u z‖ ^ 2) - if z = x then c x ^ 2 * f x else 0 := fun z => by
    have h1 := congrFun hcol z
    rw [pointBound_T_mulVec, pointBound_ham] at h1
    change u (z + (1, 0)) + u (z - (1, 0)) + u (z + (0, 1)) + u (z - (0, 1)) +
      ((V z - E : ℝ) : ℂ) * u z - Complex.I * (D z * u z) + -Complex.I * (P z * u z) = _ at h1
    have hr := congrArg Complex.re h1
    have hi := congrArg Complex.im h1
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im] at hr hi
    change _ = ((Pi.single x (1 : ℂ) : Site l → ℂ) z).re at hr
    change _ = ((Pi.single x (1 : ℂ) : Site l → ℂ) z).im at hi
    rw [hn]
    by_cases hz : z = x
    · subst hz
      rw [Pi.single_eq_same, Complex.one_re] at hr
      rw [Pi.single_eq_same, Complex.one_im] at hi
      rw [ite_eq_left rfl]
      simp only [hf, hk]
      linear_combination (-(c z ^ 2 * (u z).re)) * hr - (c z ^ 2 * (u z).im) * hi
    · rw [Pi.single_eq_of_ne hz, Complex.zero_re] at hr
      rw [Pi.single_eq_of_ne hz, Complex.zero_im] at hi
      rw [ite_eq_right hz]
      simp only [hf, hk]
      linear_combination (-(c z ^ 2 * (u z).re)) * hr - (c z ^ 2 * (u z).im) * hi
  have hcx : c x = 1 := by
    simp [hc, pointBound_cut, pointBound_self]
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Site l)) = Finset.univ)
    fun z _ => heq z
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ x,
    ite_eq_left (Finset.mem_univ x), hcx] at hsum
  have hgf := pointBound_grad hq ha haq x f
  have hgk := pointBound_grad hq ha haq x k
  rw [← hc] at hgf hgk
  have hMS : a ^ 2 * (∑ z, if Anderson2D.torusDist x z ≤ q then f z ^ 2 else 0) +
      a ^ 2 * (∑ z, if Anderson2D.torusDist x z ≤ q then k z ^ 2 else 0) = M := by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, hM]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [hP, hn]
    split_ifs <;> ring
  -- the mass of the localized functions
  have hcoff : ∀ z, ¬ Anderson2D.torusDist x z ≤ q → c z = 0 := fun z hz =>
    pointBound_cut_off hq (by omega)
  have hmass : Packet.latMass a (fun z => c z * f z) + Packet.latMass a (fun z => c z * k z) ≤
      M := by
    unfold Packet.latMass
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [hn]
    simp only [hP]
    split_ifs with hz
    · have h1 := pointBound_cut_mem (q := q) x z
      have h2 : c z ^ 2 ≤ 1 := pow_le_one₀ h1.1 h1.2
      have h3 : 0 ≤ f z ^ 2 + k z ^ 2 := by positivity
      refine mul_le_mul_of_nonneg_left ?_ ha2.le
      nlinarith
    · rw [hcoff z hz]; simp
  -- the potential
  have hpot : ∀ h : Site l → ℝ, ∑ z, c z ^ 2 * (V z * h z ^ 2) =
      Packet.latPair a (fun z => c z * h z) (fun z => g z / a * (c z * h z)) + y * h x ^ 2 := by
    intro h
    unfold Packet.latPair
    have h1 : ∑ z, (if z = x then y * h x ^ 2 else 0) = y * h x ^ 2 := by simp
    rw [← h1, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    beta_reduce
    by_cases hz : Anderson2D.torusDist x z ≤ q
    · rw [hV z hz]
      by_cases hzx : z = x
      · subst hzx
        rw [ite_eq_left rfl, ite_eq_left rfl, hcx]; field_simp
      · rw [ite_eq_right hzx, ite_eq_right hzx]; field_simp; ring
    · have hzx : z ≠ x := fun h => hz (by rw [h, pointBound_self]; exact Nat.zero_le _)
      rw [hcoff z hz, ite_eq_right hzx]; simp
  have hsplit : ∑ z, c z ^ 2 * ((V z + (4 - E)) * ‖u z‖ ^ 2) =
      (∑ z, c z ^ 2 * (V z * f z ^ 2)) + (∑ z, c z ^ 2 * (V z * k z ^ 2)) +
        (4 - E) * ∑ z, c z ^ 2 * ‖u z‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hn]; ring
  have hEterm : (4 - E) * ∑ z, c z ^ 2 * ‖u z‖ ^ 2 ≤ K₃ * M := by
    have h1 : 0 ≤ ∑ z, c z ^ 2 * ‖u z‖ ^ 2 := Finset.sum_nonneg fun z _ => by positivity
    have h2 : a ^ 2 * ∑ z, c z ^ 2 * ‖u z‖ ^ 2 ≤ M := by
      refine le_trans (le_of_eq ?_) hmass
      unfold Packet.latMass
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hn]; ring
    have h3 : 4 - E ≤ a ^ 2 * K₃ := by
      have := (abs_le.1 hE).1; linarith
    calc _ ≤ a ^ 2 * K₃ * ∑ z, c z ^ 2 * ‖u z‖ ^ 2 := mul_le_mul_of_nonneg_right h3 h1
      _ = K₃ * (a ^ 2 * ∑ z, c z ^ 2 * ‖u z‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hK₃
  have hff := (le_abs_self _).trans (hform (fun z => c z * f z) fun z hz => by
    simp only [hcoff z hz, zero_mul])
  have hfk := (le_abs_self _).trans (hform (fun z => c z * k z) fun z hz => by
    simp only [hcoff z hz, zero_mul])
  have hyt : y * f x ^ 2 + y * k x ^ 2 ≤ δ * t ^ 2 := by
    rw [ht, hn, ← mul_add]
    exact mul_le_mul_of_nonneg_right ((le_abs_self y).trans hy) (by positivity)
  have hre : -f x ≤ t := by
    have := (abs_le.1 (Complex.abs_re_le_norm (u x))).1
    rw [ht]; simp only [hf]; linarith
  set G := Packet.latGrad (fun z => c z * f z) + Packet.latGrad (fun z => c z * k z) with hG
  rw [hsplit, hpot f, hpot k] at hsum
  have hGle : G ≤ 4 / 3 * (t + (2 + K₃ + K₁) * t + δ * t ^ 2) := by
    have h1 : K₁ * Packet.latMass a (fun z => c z * f z) +
        K₁ * Packet.latMass a (fun z => c z * k z) ≤ K₁ * M := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left hmass hK₁
    have h2 : (2 + K₃ + K₁) * M ≤ (2 + K₃ + K₁) * t :=
      mul_le_mul_of_nonneg_left hMt (by positivity)
    have h3 : G ≤ t + 2 * M + K₃ * M + 1 / 4 * G + K₁ * M + δ * t ^ 2 := by
      rw [hG]
      linarith
    linarith
  have hsf := hsup fun z => c z * f z
  have hsk := hsup fun z => c z * k z
  simp only [hcx, one_mul] at hsf hsk
  have h1 : t ^ 2 = f x ^ 2 + k x ^ 2 := by rw [ht, hn]
  rw [h1]
  calc f x ^ 2 + k x ^ 2 ≤ K₂ * (G + (Packet.latMass a (fun z => c z * f z) +
        Packet.latMass a (fun z => c z * k z))) := by rw [hG]; linarith
    _ ≤ K₂ * (4 / 3 * (t + (2 + K₃ + K₁) * t + δ * t ^ 2) + t) :=
        mul_le_mul_of_nonneg_left (add_le_add hGle (hmass.trans hMt)) hK₂
    _ = _ := by rw [h1]

end Local

section LocalPoisson

open Matrix

variable {l : ℕ} [NeZero l]

private theorem pointBound_meas_det {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    (M : α → Matrix ι ι ℂ) (hM : ∀ i j, Measurable fun x => M x i j) :
    Measurable fun x => (M x).det := by
  simp only [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    measurable_const.mul (Finset.measurable_prod _ fun i _ => hM _ _)

private theorem pointBound_meas_inv {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    (M : α → Matrix ι ι ℂ) (hM : ∀ i j, Measurable fun x => M x i j) (i j : ι) :
    Measurable fun x => (M x)⁻¹ i j := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine (pointBound_meas_det M hM).inv.mul (pointBound_meas_det _ fun a c => ?_)
  by_cases h : a = j
  · simp [Matrix.updateRow_apply, h]
  · simp only [Matrix.updateRow_apply, h, ite_false]
    exact hM a c

/-- The entries of the inverse are measurable in the potential and the strengths. -/
private theorem pointBound_meas_res {α : Type*} [MeasurableSpace α] {V D : α → Site l → ℝ}
    (hV : ∀ z, Measurable fun w => V w z) (hD : ∀ z, Measurable fun w => D w z) (E : ℝ)
    (i j : Site l) : Measurable fun w => scatResolvent (torusHam l (V w)) (D w) E 0 i j := by
  simp only [scatResolvent_eq]
  refine pointBound_meas_inv _ (fun i j => ?_) i j
  simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  have h1 := hV i
  have h2 := hD i
  split_ifs
  · fun_prop
  · fun_prop

/-- The inverse of §65.1 in terms of the family `H - i D + z P`. -/
private theorem pointBound_res_eq (V D P : Site l → ℝ) (E y : ℝ) :
    scatResolvent (torusHam l fun z => V z + y * P z) D E 0 =
      (pointBound_T (torusHam l V - E • 1) D P y)⁻¹ := by
  rw [scatResolvent_eq]
  refine congrArg _ ?_
  ext i j
  simp only [scatArg, pointBound_T, torusHam, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Matrix.one_apply]
  split_ifs <;> push_cast <;> ring

/-- The choice of the constants in (65.1). -/
private theorem pointBound_numbers {A D₁ Cs Cf c₀ : ℝ} (hA : 1 ≤ A) (hCs : 0 < Cs) (hCf : 0 < Cf)
    (hc₀ : 0 < c₀) : ∃ C C₄ k₀ : ℝ, 0 < C ∧ 0 < C₄ ∧ 1 ≤ k₀ ∧ ∀ k : ℝ, k₀ ≤ k →
      (∀ t : ℝ, 0 ≤ t → t ^ 2 ≤ Cs * ((A + |D₁| + 4) * k) * (4 / 3 * (t + (2 + 2 * A * k +
        5 * Cf * ((A + |D₁| + 4) * k) ^ 2) * t + k ^ (-10 : ℝ) * t ^ 2) + t) → t ≤ C₄ * k ^ 3) ∧
      ∀ s I : ℝ, 0 ≤ s → c₀ * I ≤ Real.exp (-((|D₁| + 1) * k)) + s * (C₄ * k ^ 3) →
        I ≤ C * k ^ C * s + Real.exp (-(D₁ * k)) := by
  set c₁ := A + |D₁| + 4 with hc₁
  have hc1 : 5 ≤ c₁ := by have := abs_nonneg D₁; linarith
  set c₂ := 5 + 3 * A + 7 * Cf * c₁ ^ 2 with hc₂
  have hc2 : 0 < c₂ := by positivity
  set C₄ := 2 * Cs * c₁ * c₂ with hC₄
  have hC4 : 0 < C₄ := by positivity
  refine ⟨max (C₄ / c₀) 3, C₄, max 1 (max (3 * Cs * c₁) c₀⁻¹), lt_max_of_lt_right (by norm_num),
    hC4, le_max_left _ _, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
  have hk2 : 3 * Cs * c₁ ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hk3 : c₀⁻¹ ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  have hk0 : 0 < k := by linarith
  refine ⟨fun t ht hq => ?_, fun s I hs h5 => ?_⟩
  · have hkk : k * k ^ (-10 : ℝ) ≤ k⁻¹ := by
      have h1 : k * k ^ (-10 : ℝ) = k ^ (-9 : ℝ) := by
        nth_rewrite 1 [← Real.rpow_one k]
        rw [← Real.rpow_add hk0]; norm_num
      rw [h1, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
    have h1 : Cs * (c₁ * k) * (4 / 3 * (k ^ (-10 : ℝ) * t ^ 2)) ≤ t ^ 2 / 2 := by
      have h2 : Cs * c₁ * (k * k ^ (-10 : ℝ)) ≤ 1 / 3 := by
        calc _ ≤ Cs * c₁ * k⁻¹ := mul_le_mul_of_nonneg_left hkk (by positivity)
          _ ≤ 1 / 3 := by rw [← div_eq_mul_inv, div_le_iff₀ hk0]; linarith
      calc _ = Cs * c₁ * (k * k ^ (-10 : ℝ)) * (4 / 3 * t ^ 2) := by ring
        _ ≤ 1 / 3 * (4 / 3 * t ^ 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ ≤ _ := by nlinarith [sq_nonneg t]
    have hkk2 : k ≤ k ^ 2 := by nlinarith
    have hk21 : 1 ≤ k ^ 2 := by nlinarith
    have h3 : 4 / 3 * (1 + (2 + 2 * A * k + 5 * Cf * (c₁ * k) ^ 2)) + 1 ≤ c₂ * k ^ 2 := by
      have e1 : A * k ≤ A * k ^ 2 := mul_le_mul_of_nonneg_left hkk2 (by linarith)
      have e2 : 0 ≤ Cf * c₁ ^ 2 * k ^ 2 := by positivity
      have e3 : 0 ≤ A * k ^ 2 := by positivity
      rw [hc₂]
      nlinarith
    have h5 : t ^ 2 / 2 ≤ Cs * (c₁ * k) * (c₂ * k ^ 2) * t := by
      have h6 : Cs * (c₁ * k) * ((4 / 3 * (1 + (2 + 2 * A * k + 5 * Cf * (c₁ * k) ^ 2)) + 1) * t) ≤
          Cs * (c₁ * k) * (c₂ * k ^ 2 * t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 ht) (by positivity)
      nlinarith
    rcases ht.eq_or_lt with h | h
    · rw [← h]; positivity
    · have h7 : t * t ≤ C₄ * k ^ 3 * t := by rw [hC₄]; nlinarith
      exact le_of_mul_le_mul_right h7 h
  have h6 : I ≤ c₀⁻¹ * Real.exp (-((|D₁| + 1) * k)) + C₄ / c₀ * k ^ 3 * s := by
    rw [← mul_le_mul_iff_right₀ hc₀]
    refine h5.trans (le_of_eq ?_)
    field_simp
  have h7 : c₀⁻¹ * Real.exp (-((|D₁| + 1) * k)) ≤ Real.exp (-(D₁ * k)) := by
    have e1 : c₀⁻¹ ≤ Real.exp k := hk3.trans ((by linarith : k ≤ k + 1).trans
      (Real.add_one_le_exp k))
    calc _ ≤ Real.exp k * Real.exp (-((|D₁| + 1) * k)) :=
          mul_le_mul_of_nonneg_right e1 (Real.exp_pos _).le
      _ = Real.exp (-(|D₁| * k)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [le_abs_self D₁])
  have h8 : C₄ / c₀ * k ^ 3 ≤ max (C₄ / c₀) 3 * k ^ max (C₄ / c₀) 3 := by
    have e1 : k ^ 3 ≤ k ^ max (C₄ / c₀) 3 := by
      have := Real.rpow_le_rpow_of_exponent_le hk1 (le_max_right (C₄ / c₀) 3)
      refine le_trans (le_of_eq ?_) this
      rw [← Real.rpow_natCast]; norm_num
    exact mul_le_mul (le_max_left _ _) e1 (by positivity)
      ((div_nonneg hC4.le hc₀.le).trans (le_max_left _ _))
  linarith [mul_le_mul_of_nonneg_right h8 hs]

/-- The number of sites of the square. -/
private theorem pointBound_square (q : ℕ) (x : Site l) (a : ℝ) :
    ∑ z, (if Anderson2D.torusDist x z ≤ q then a else 0) ^ 2 ≤ (a * (2 * q + 1)) ^ 2 := by
  have h1 : ∑ z, (if Anderson2D.torusDist x z ≤ q then a else 0) ^ 2 =
      ((Finset.univ.filter fun z => Anderson2D.torusDist x z ≤ q).card : ℝ) * a ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
  have h2 : (Finset.univ.filter fun z => Anderson2D.torusDist x z ≤ q).card ≤ (2 * q + 1) ^ 2 := by
    refine (Finset.card_le_card (t := Packet.latBox (x.1 - (q : ZMod l), x.2 - (q : ZMod l))
      (2 * q + 1) (2 * q + 1)) fun z hz => pointBound_box (Finset.mem_filter.1 hz).2).trans ?_
    unfold Packet.latBox
    refine Finset.card_image_le.trans (le_of_eq ?_)
    rw [Finset.card_product, Finset.card_range]; ring
  have h3 : ((Finset.univ.filter fun z => Anderson2D.torusDist x z ≤ q).card : ℝ) ≤
      (2 * q + 1) ^ 2 := by exact_mod_cast h2
  rw [h1, mul_pow, mul_comm (a ^ 2)]
  exact mul_le_mul_of_nonneg_right h3 (sq_nonneg a)

end LocalPoisson

/-- (65.1) [disp:last-scale:1]: the field is standard Gaussian within `q = ⌈1/a⌉` sites of `x`, the
rest of the potential is fixed, the other strengths vanish on this square, and at `x` there is a
real term `y` and a strength at most one. -/
theorem local_poisson (A D₁ : ℝ) (hA : 1 ≤ A) : ∃ C k₀ : ℝ, 0 < C ∧ ∀ k a u : ℝ, k₀ ≤ k → 0 < a →
    a ≤ 1 → Real.log (1 / a) ≤ A * k → |u| ≤ A * k →
    ∀ (l : ℕ) [NeZero l] (x : Site l) (v str : Site l → ℝ) (y : ℝ), 4 * ⌈1 / a⌉₊ ≤ l →
      |y| ≤ k ^ (-10 : ℝ) → (∀ z, 0 ≤ str z) → str x ≤ 1 →
      (∀ z, z ≠ x → Anderson2D.torusDist x z ≤ ⌈1 / a⌉₊ → str z = 0) →
      ∫ g, str x * (scatResolvent (torusHam l fun z =>
          (if Anderson2D.torusDist x z ≤ ⌈1 / a⌉₊ then a * g z else v z) + if z = x then y else 0)
          str (meshEnergy a u) 0 x x).im ∂Anderson2D.noiseLaw l ≤
        C * k ^ C * str x + Real.exp (-(D₁ * k)) := by
  obtain ⟨Cf, hCf, Hf⟩ := Well.crude_form
  obtain ⟨Cs, hCs, Hs⟩ := Well.sup_le_side
  obtain ⟨C, C₄, k₀, hC, hC₄, hk₀, HC⟩ := pointBound_numbers (D₁ := D₁) hA hCs hCf pointBound_c_pos
  refine ⟨C, k₀, hC, fun k a u hk ha ha1 hlog hu l _ x v str y hl hy hstr _ _ => ?_⟩
  have hk1 : 1 ≤ k := hk₀.trans hk
  have hk0 : 0 < k := by linarith
  set q := ⌈1 / a⌉₊ with hq
  have hq0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  have haq : 1 ≤ a * q := by
    have := Nat.le_ceil (1 / a)
    rw [← hq, div_le_iff₀ ha] at this
    linarith
  have haq2 : a * (2 * q + 1) ≤ 5 := by
    have := Nat.ceil_lt_add_one (a := 1 / a) (by positivity)
    rw [← hq] at this
    have h1 : a * q ≤ a * (1 / a + 1) := mul_le_mul_of_nonneg_left this.le ha.le
    have h2 : a * (1 / a + 1) = 1 + a := by field_simp
    nlinarith
  set c₁ := A + |D₁| + 4 with hc₁
  set p := (|D₁| + 1) * k with hp
  have hp1 : 1 ≤ p := by nlinarith [abs_nonneg D₁]
  set m := 2 * q + 1 with hm
  have hm1 : 1 ≤ m := by omega
  have hml : m ≤ l := by omega
  have hmr : (m : ℝ) = 2 * q + 1 := by rw [hm]; push_cast; ring
  have ham : 1 ≤ a * m := by rw [hmr]; nlinarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hL0 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm1)
  have hL : 1 + Real.log m + p ≤ c₁ * k := by
    have h1 : (m : ℝ) ≤ 5 * (1 / a) := by
      rw [mul_one_div, le_div_iff₀ ha, hmr]; linarith
    have h2 : Real.log m ≤ Real.log 5 + Real.log (1 / a) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log hm0 h1
    have h3 : Real.log 5 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have := Real.add_one_le_exp (1 : ℝ)
      have h4 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h5 := Real.exp_one_gt_d9
      rw [h4]; nlinarith
    rw [hc₁, hp]
    nlinarith
  set E := meshEnergy a u with hE
  have hEb : |E - 4| ≤ a ^ 2 * (2 * A * k) := by
    have h1 : E - 4 = a ^ 2 * (Real.log (1 / a) / (2 * Real.pi) - u) := by
      rw [hE, meshEnergy]; ring
    rw [h1, abs_mul, abs_of_nonneg (sq_nonneg a)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg a)
    have h2 : 0 ≤ Real.log (1 / a) := Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)
    have h3 : Real.log (1 / a) / (2 * Real.pi) ≤ Real.log (1 / a) :=
      div_le_self h2 (by linarith [Real.pi_gt_three])
    have h4 : 0 ≤ Real.log (1 / a) / (2 * Real.pi) := by positivity
    have h5 := abs_le.1 hu
    rw [abs_le]; constructor <;> linarith
  -- the family in the variable of the common mean
  set V : (Site l → ℝ) → Site l → ℝ := fun g z =>
    (if Anderson2D.torusDist x z ≤ q then a * g z else v z) + if z = x then y else 0 with hV
  set P : Site l → ℝ := fun z => if Anderson2D.torusDist x z ≤ q then a ^ 2 else 0 with hP
  have hP0 : ∀ z, 0 ≤ P z := fun z => by simp only [hP]; split_ifs <;> positivity
  set w : Site l → ℝ := fun z => if Anderson2D.torusDist x z ≤ q then a else 0 with hw
  set F : (Site l → ℝ) → ℝ := fun g => str x * (scatResolvent (torusHam l (V g)) str E 0 x x).im
    with hF
  set T : (Site l → ℝ) → ℂ → Matrix (Site l) (Site l) ℂ := fun g z =>
    pointBound_T (torusHam l (V g) - E • 1) str P z with hT
  have hsymm : ∀ g, (torusHam l (V g) - E • 1 : Matrix (Site l) (Site l) ℝ).transpose =
      torusHam l (V g) - E • 1 := fun g => by
    have h1 : (torusHam l (V g)).transpose = torusHam l (V g) := by
      simpa [physHam] using physHam_symm (ncp := 0) (N := l) (V g) (fun _ => 0) ∅ (fun _ => 0)
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, h1]
  have hFT : ∀ g (r : ℝ), F (g + r • w) = str x * ((T g r)⁻¹ x x).im := fun g r => by
    have h1 : V (g + r • w) = fun z => V g z + r * P z := by
      funext z
      simp only [hV, hP, hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    simp only [hF, hT, h1, pointBound_res_eq]
  have hF0 : ∀ g, 0 ≤ F g ∧ F g ≤ 1 := fun g => by
    have h1 := hFT g 0
    rw [zero_smul, add_zero] at h1
    have h2 := pointBound_entry (hsymm g) hstr hP0 (z := ((0 : ℝ) : ℂ)) (by simp) x
    rw [h1]
    refine ⟨mul_nonneg (hstr x) h2.1, le_trans ?_ h2.2⟩
    exact mul_le_mul_of_nonneg_left (Complex.im_le_norm _) (hstr x)
  have hVm : ∀ z, Measurable fun g => V g z := fun z => by
    simp only [hV]
    split_ifs <;> fun_prop
  have hFm : Measurable F := measurable_const.mul (Complex.measurable_im.comp
    (pointBound_meas_res (D := fun _ => str) hVm (fun z => measurable_const) E x x))
  have hsm := pointBound_smear (v := w) (by
    refine (pointBound_square q x a).trans ?_
    have : 0 ≤ a * (2 * q + 1) := by positivity
    nlinarith) hFm (fun g => (hF0 g).1) fun g => (hF0 g).2
  -- the good field
  set S : Set (Site l → ℝ) := {g | ¬ ∀ (f : Site l → ℝ) (ε : ℝ), Packet.SuppIn
    (Packet.latBox (x.1 - (q : ZMod l), x.2 - (q : ZMod l)) m m : Set (Site l)) f → 0 < ε →
      |Packet.latPair a f (fun z => g z / a * f z)| ≤ ε * Packet.latGrad f +
        Cf * ((1 + Real.log m + p) ^ 2 / ε + (1 + Real.log m + p) / (a * m)) *
          Packet.latMass a f} with hS
  have hSb : Anderson2D.Grid.stdGauss (Site l) S ≤ ENNReal.ofReal (Real.exp (-p)) :=
    Hf l (x.1 - (q : ZMod l), x.2 - (q : ZMod l)) m a p hm1 hml ha hp1
  set γ : Measure (Site l → ℝ) := Measure.pi fun _ : Site l => gaussianReal 0 1 with hγ
  have hgood : ∀ g ∉ S, ‖(T g (-Complex.I))⁻¹ x x‖ ^ 2 ≤ Cs * (c₁ * k) * (4 / 3 *
      (‖(T g (-Complex.I))⁻¹ x x‖ + (2 + 2 * A * k + 5 * Cf * (c₁ * k) ^ 2) *
        ‖(T g (-Complex.I))⁻¹ x x‖ + k ^ (-10 : ℝ) * ‖(T g (-Complex.I))⁻¹ x x‖ ^ 2) +
          ‖(T g (-Complex.I))⁻¹ x x‖) := fun g hg => by
    simp only [hS, Set.mem_ofPred_eq, not_not] at hg
    refine pointBound_det_bound hq0 ha haq x (V g) g str hstr (y := y) (E := E)
      (K₁ := 5 * Cf * (c₁ * k) ^ 2) (K₂ := Cs * (c₁ * k)) (K₃ := 2 * A * k)
      (δ := k ^ (-10 : ℝ)) (fun z hz => ?_) hEb hy (by positivity) (by positivity)
      (fun f hf => ?_) fun f => ?_
    · simp only [hV]; rw [ite_eq_left hz]
    · refine (hg f (1 / 4) (fun z hz => hf z fun h => hz ?_) (by norm_num)).trans ?_
      · exact pointBound_box h
      · have h1 : 0 ≤ Packet.latMass a f := by unfold Packet.latMass; positivity
        refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ h1) _
        set R := 1 + Real.log m + p with hR
        have hR1 : 1 ≤ R := by linarith
        have h2 : R / (a * m) ≤ R := div_le_self (by linarith) ham
        have h3 : R ^ 2 ≤ (c₁ * k) ^ 2 := pow_le_pow_left₀ (by linarith) hL 2
        have h4 : R ^ 2 / (1 / 4) + R / (a * m) ≤ 5 * (c₁ * k) ^ 2 := by
          rw [div_div_eq_mul_div, div_one]; nlinarith
        calc _ ≤ Cf * (5 * (c₁ * k) ^ 2) := mul_le_mul_of_nonneg_left h4 hCf.le
          _ = _ := by ring
    · have h1 : 0 ≤ Packet.latMass a f := by unfold Packet.latMass; positivity
      have h2 : 0 ≤ Packet.latGrad f := Finset.sum_nonneg fun z _ => by positivity
      have h3 : ((a * m) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ham)
      refine (Hs l m a hm1 hml ha f x).trans ?_
      refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hCs.le) ?_ (by positivity)
        (by positivity)
      nlinarith
  have hS' := measure_toMeasurable (μ := γ) S
  have hSm : MeasurableSet (toMeasurable γ S) := measurableSet_toMeasurable _ _
  have hyb : ∀ g, ∫ r : ℝ, F (g + r • w) ∂cauchyMeasure 0 1 ≤
      (toMeasurable γ S).indicator (fun _ => (1 : ℝ)) g + str x * (C₄ * k ^ 3) := fun g => by
    by_cases hg : g ∈ toMeasurable γ S
    · rw [Set.indicator_of_mem hg]
      have h1 : ∫ r : ℝ, F (g + r • w) ∂cauchyMeasure 0 1 ≤ 1 := by
        have h2 : Integrable (fun r : ℝ => F (g + r • w)) (cauchyMeasure 0 1) :=
          Integrable.of_bound (hFm.comp (by fun_prop)).aestronglyMeasurable 1
            (ae_of_all _ fun r => by rw [Real.norm_of_nonneg (hF0 _).1]; exact (hF0 _).2)
        refine (integral_mono h2 (integrable_const 1) fun r => (hF0 _).2).trans ?_
        simp
      have h3 : 0 ≤ str x * (C₄ * k ^ 3) := mul_nonneg (hstr x) (by positivity)
      linarith
    · rw [Set.indicator_of_notMem hg, zero_add]
      have h1 : g ∉ S := fun h => hg (subset_toMeasurable _ _ h)
      simp only [hFT]
      refine (pointBound_cauchy (hsymm g) hstr hP0 x).trans ?_
      exact mul_le_mul_of_nonneg_left ((HC k hk).1 _ (norm_nonneg _) (hgood g h1)) (hstr x)
  refine (HC k hk).2 (str x) _ (hstr x) (hsm.trans ?_)
  have hint : Integrable (fun g => (toMeasurable γ S).indicator (fun _ => (1 : ℝ)) g +
      str x * (C₄ * k ^ 3)) γ :=
    ((integrable_const 1).indicator hSm).add (integrable_const _)
  refine (integral_mono_of_nonneg (ae_of_all _ fun g => integral_nonneg fun r => (hF0 _).1) hint
    (ae_of_all _ hyb)).trans ?_
  rw [integral_add ((integrable_const 1).indicator hSm) (integrable_const _),
    integral_indicator_const _ hSm]
  simp only [integral_const, smul_eq_mul, probReal_univ, one_mul, mul_one]
  refine add_le_add_left ?_ _
  rw [measureReal_def, hS']
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hSb

/-! ### Sites, tiles and laws -/

section Geometry

variable {m q : ℕ} [NeZero m] [NeZero q]

/-- A coordinate close to a coordinate near the middle of a tile lies in the same tile. -/
private theorem pointBound_coord {u v : ZMod (100 * m * q)} {r : ℕ} (hr : r ≤ 8 * q)
    (hd : Anderson2D.cyclicDist u v ≤ q)
    (hv : |((v.val % (100 * q) : ℕ) : ℤ) - (50 * q : ℕ)| ≤ r) :
    u.val / (100 * q) = v.val / (100 * q) ∧
      |((u.val % (100 * q) : ℕ) : ℤ) - (50 * q : ℕ)| ≤ r + q := by
  have hq : 0 < q := Nat.pos_of_neZero q
  have hP : 0 < 100 * q := by omega
  have hL : 100 * m * q = 100 * q * m := by ring
  set s := v.val / (100 * q) with hs
  set e := v.val % (100 * q) with he
  have hve : v.val = 100 * q * s + e := (Nat.div_add_mod _ _).symm
  have hsm : s < m := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt v) hL)
  have heb := abs_le.1 hv
  have hsL : 100 * q * s + 100 * q ≤ 100 * m * q := by
    rw [hL]
    calc 100 * q * s + 100 * q = 100 * q * (s + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hsm
  have key : ∀ e' : ℕ, u.val = 100 * q * s + e' → e' < 100 * q →
      |((e' : ℕ) : ℤ) - (50 * q : ℕ)| ≤ r + q → u.val / (100 * q) = s ∧
        |((u.val % (100 * q) : ℕ) : ℤ) - (50 * q : ℕ)| ≤ r + q := fun e' h1 h2 h3 => by
    rw [h1, Nat.mul_add_div hP, Nat.div_eq_of_lt h2, add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt h2]
    exact ⟨rfl, h3⟩
  unfold Anderson2D.cyclicDist at hd
  rcases min_le_iff.1 hd with h | h
  · set δ := (u - v).val with hδ
    have h1 : u.val = v.val + δ := by
      have h2 : u = v + (u - v) := by ring
      conv_lhs => rw [h2]
      exact ZMod.val_add_of_lt (by rw [← hδ]; omega)
    exact key (e + δ) (by omega) (by omega) (abs_le.2 (by omega))
  · set δ := (v - u).val with hδ
    have h1 : u.val = v.val - δ := by
      have h2 : u = v - (v - u) := by ring
      conv_lhs => rw [h2]
      exact ZMod.val_sub (by rw [← hδ]; omega)
    exact key (e - δ) (by omega) (by omega) (abs_le.2 (by omega))

private theorem pointBound_ctr : (tileCtr 100 q).1.val = 50 * q ∧
    (tileCtr 100 q).2.val = 50 * q := by
  have hq : 0 < q := Nat.pos_of_neZero q
  have h : 100 / 2 * q % (100 * q) = 50 * q := Nat.mod_eq_of_lt (by omega)
  exact ⟨h, h⟩

/-- A site within one unit of a site near the centre of a tile lies in that tile. -/
private theorem pointBound_near {x z : Site (100 * m * q)} {r : ℕ} (hr : r ≤ 8 * q)
    (hd : Anderson2D.torusDist x z ≤ q) (hz : tilePos 100 q m z ∈ tileSquare 100 q r) :
    tileOf 100 q m x = tileOf 100 q m z ∧ tilePos 100 q m x ∈ tileSquare 100 q (r + q) := by
  obtain ⟨hc1, hc2⟩ := pointBound_ctr (q := q)
  simp only [tileSquare, Set.mem_ofPred_eq, hc1, hc2, tilePos, Fin.val_ofNat] at hz ⊢
  obtain ⟨h1, h2⟩ := pointBound_coord hr ((le_max_left _ _).trans hd) hz.1
  obtain ⟨h3, h4⟩ := pointBound_coord hr ((le_max_right _ _).trans hd) hz.2
  refine ⟨?_, by push_cast at h2 ⊢; exact h2, by push_cast at h4 ⊢; exact h4⟩
  unfold tileOf
  rw [h1, h3]

omit [NeZero m] in
private theorem pointBound_ctr_mem (r : ℕ) : tileCtr 100 q ∈ tileSquare 100 q r := by
  simp only [tileSquare, Set.mem_ofPred_eq, sub_self, abs_zero]
  exact ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩

/-- A site is given by its tile and its position. -/
theorem pointBound_site_bij : Function.Bijective
    fun x : Site (100 * m * q) => (tileOf 100 q m x, tilePos 100 q m x) := by
  have hq : 0 < q := Nat.pos_of_neZero q
  have hP : 0 < 100 * q := by omega
  have key : ∀ u v : ZMod (100 * m * q),
      ((u.val / (100 * q) : ℕ) : ZMod m) = (v.val / (100 * q) : ℕ) →
      Fin.ofNat (100 * q) u.val = Fin.ofNat (100 * q) v.val → u = v := fun u v h1 h2 => by
    have hlt : ∀ u : ZMod (100 * m * q), u.val / (100 * q) < m := fun u =>
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt u) (by ring))
    have e1 := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt (hlt u), ZMod.val_natCast_of_lt (hlt v)] at e1
    have e2 := congrArg Fin.val h2
    simp only [Fin.val_ofNat] at e2
    apply ZMod.val_injective
    rw [← Nat.div_add_mod u.val (100 * q), ← Nat.div_add_mod v.val (100 * q), e1, e2]
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => ?_, ?_⟩
  · simp only [tileOf, tilePos, Prod.ext_iff] at h
    exact Prod.ext (key _ _ h.1.1 h.2.1) (key _ _ h.1.2 h.2.2)
  · simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
    ring

/-- The sites as pairs of a tile and a position. -/
def pointBound_site (m q : ℕ) [NeZero m] [NeZero q] :
    Site (100 * m * q) ≃ Site m × (Fin (100 * q) × Fin (100 * q)) :=
  Equiv.ofBijective _ pointBound_site_bij

private theorem pointBound_site_apply (x : Site (100 * m * q)) :
    pointBound_site m q x = (tileOf 100 q m x, tilePos 100 q m x) := rfl

private theorem pointBound_site_symm (c : Site m) (i : Fin (100 * q) × Fin (100 * q)) :
    tileOf 100 q m ((pointBound_site m q).symm (c, i)) = c ∧
      tilePos 100 q m ((pointBound_site m q).symm (c, i)) = i := by
  have h := (pointBound_site m q).apply_symm_apply (c, i)
  rw [pointBound_site_apply] at h
  exact Prod.mk.inj h

end Geometry

section Alpha

open Matrix

variable {L : ℕ} [NeZero L]

private theorem pointBound_symm (V : Site L → ℝ) : (torusHam L V)ᵀ = torusHam L V := by
  simpa [physHam] using physHam_symm (ncp := 0) (N := L) V (fun _ => 0) ∅ (fun _ => 0)

/-- The aperture of a contact is four times its strength times the imaginary part of the
inverse. -/
private theorem pointBound_alpha {H : Matrix (Site L) (Site L) ℝ} (hH : Hᵀ = H)
    {D : Site L → ℝ} (hD : ∀ z, 0 ≤ D z) (E : ℝ) (x : Site L) :
    scatAlpha (scatMatrix H D E 0) x = 4 * (D x * (scatResolvent H D E 0 x x).im) := by
  have h1 : scatMatrix H D E 0 ∈ unitaryGroup (Site L) ℂ := by
    by_cases hu : IsUnit (scatArg H D E 0).det
    · exact scatMatrix_mem_unitaryGroup hH hD E hu
    · have h2 : scatMatrix H D E 0 = 1 := by
        unfold scatMatrix
        rw [scatResolvent_eq, Matrix.nonsing_inv_apply_not_isUnit _ hu]
        simp
      rw [h2]; exact one_mem _
  rw [scatAlpha_eq h1]
  have h3 : (scatMatrix H D E 0 - 1) x x =
      2 * Complex.I * (D x * scatResolvent H D E 0 x x) := by
    unfold scatMatrix
    rw [add_sub_cancel_left]
    simp only [Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
    have h4 : ((Real.sqrt (D x) : ℝ) : ℂ) * (Real.sqrt (D x) : ℝ) = D x := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hD x)]
    linear_combination (2 * Complex.I * scatResolvent H D E 0 x x) * h4
  rw [h3]
  simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The strength times the imaginary part of the inverse lies in `[0, 1]`. -/
private theorem pointBound_mem {V D : Site L → ℝ} (hD : ∀ z, 0 ≤ D z) (E : ℝ) (x : Site L) :
    0 ≤ D x * (scatResolvent (torusHam L V) D E 0 x x).im ∧
      D x * (scatResolvent (torusHam L V) D E 0 x x).im ≤ 1 := by
  have hs : (torusHam L V - E • 1 : Matrix (Site L) (Site L) ℝ)ᵀ = torusHam L V - E • 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, pointBound_symm]
  have h1 := pointBound_res_eq V D (fun _ => 0) E 0
  simp only [mul_zero, add_zero] at h1
  have h2 := pointBound_entry hs hD (P := fun _ => 0) (fun _ => le_rfl) (z := ((0 : ℝ) : ℂ))
    (by simp) x
  rw [h1]
  exact ⟨mul_nonneg (hD x) h2.1,
    (mul_le_mul_of_nonneg_left (Complex.im_le_norm _) (hD x)).trans h2.2⟩

end Alpha

section Laws

open scoped ENNReal

/-- Independent Gaussian coordinates may be drawn again on any set of coordinates. -/
private theorem pointBound_redraw {κ ι : Type*} [Fintype κ] [Fintype ι] (f : κ → ι)
    (hf : Function.Injective f) (U : κ → Prop) [DecidablePred U] :
    MeasurePreserving (fun p : (κ → ℝ) × (ι → ℝ) => fun i => if U i then p.2 (f i) else p.1 i)
      ((Measure.pi fun _ : κ => gaussianReal 0 1).prod (Measure.pi fun _ : ι => gaussianReal 0 1))
      (Measure.pi fun _ : κ => gaussianReal 0 1) := by
  have h1 := (MeasurePreserving.id (Measure.pi fun _ : κ => gaussianReal 0 1)).prod
    (masked_pi_comp (fun _ : ι => gaussianReal 0 1) f hf)
  have hm : Measurable fun p : (κ → ℝ) × (κ → ℝ) => fun i => if U i then p.2 i else p.1 i :=
    Measurable.of_eval fun i => by split_ifs <;> fun_prop
  have h2 : MeasurePreserving (fun p : (κ → ℝ) × (κ → ℝ) => fun i => if U i then p.2 i else p.1 i)
      ((Measure.pi fun _ : κ => gaussianReal 0 1).prod (Measure.pi fun _ : κ => gaussianReal 0 1))
      (Measure.pi fun _ : κ => gaussianReal 0 1) := by
    refine ⟨hm, (Measure.pi_eq fun B hB => ?_).symm⟩
    rw [Measure.map_apply hm (.univ_pi hB)]
    have h3 : (fun p : (κ → ℝ) × (κ → ℝ) => fun i => if U i then p.2 i else p.1 i) ⁻¹'
        Set.univ.pi B = (Set.univ.pi fun i => if U i then Set.univ else B i) ×ˢ
          (Set.univ.pi fun i => if U i then B i else Set.univ) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
      constructor
      · intro h
        constructor <;> intro i <;> have := h i <;> split_ifs <;> simp_all
      · rintro ⟨h4, h5⟩ i
        have h6 := h4 i
        have h7 := h5 i
        split_ifs at h6 h7 ⊢ <;> assumption
    rw [h3, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  exact h2.comp h1

/-- One coordinate of a product of probability laws may be drawn again. -/
private theorem pointBound_update {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (c : ι) :
    MeasurePreserving (fun p : (ι → α) × α => Function.update p.1 c p.2)
      ((Measure.pi fun _ : ι => μ).prod μ) (Measure.pi fun _ : ι => μ) := by
  have hm : Measurable fun p : (ι → α) × α => Function.update p.1 c p.2 :=
    Measurable.of_eval fun i => by
      by_cases h : i = c
      · subst h; simpa using measurable_snd
      · simp only [Function.update_of_ne h]
        exact (measurable_pi_apply i).comp measurable_fst
  refine ⟨hm, (Measure.pi_eq fun B hB => ?_).symm⟩
  rw [Measure.map_apply hm (.univ_pi hB)]
  have h3 : (fun p : (ι → α) × α => Function.update p.1 c p.2) ⁻¹' Set.univ.pi B =
      (Set.univ.pi (Function.update B c Set.univ)) ×ˢ B c := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h c⟩
      by_cases hi : i = c
      · subst hi; simp
      · simpa [hi] using h i
    · rintro ⟨h4, h5⟩ i
      by_cases hi : i = c
      · subst hi; simpa using h5
      · simpa [hi] using h4 i
  rw [h3, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c),
    ← Finset.mul_prod_erase _ (fun i => μ (B i)) (Finset.mem_univ c)]
  rw [Function.update_self, measure_univ, one_mul, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- The marked alternative has mass `p` and density at most `p Λ`. -/
private theorem pointBound_marked {q : ℕ} [NeZero q] {s : TileScale} {t : Tile 100 q}
    {ν : Measure ℝ} (h : t.IsTileLaw s) {F : TileField (100 * q) → ℝ} (hF : Measurable F) {K : ℝ}
    (h0 : ∀ X, 0 ≤ F X) (h1 : ∀ X, F X ≤ K) :
    ∫ w, (if w.1 = 1 then F w.2.2 else 0) ∂t.law s ν ≤ s.p * s.Λ * ∫ X, F X ∂tileGauss (100 * q) ∧
      ∫ w, (if w.1 = 1 then F w.2.2 else 0) ∂t.law s ν ≤ s.p * K := by
  have hγ : IsProbabilityMeasure (tileGauss (100 * q)) := by unfold tileGauss; infer_instance
  have hpr : IsProbabilityMeasure t.present := ⟨h.mass⟩
  have := h.prior
  have hK : 0 ≤ K := (h0 0).trans (h1 0)
  have hp := h.p_pos.le
  have hΛ := h.dens_nonneg.1
  have hm : Measurable fun w : t.Sample => if w.1 = 1 then F w.2.2 else 0 :=
    Measurable.ite (measurable_fst (measurableSet_singleton 1))
      (hF.comp (measurable_snd.comp measurable_snd)) measurable_const
  have hnn : ∀ w : t.Sample, 0 ≤ if w.1 = 1 then F w.2.2 else 0 := fun w => by
    split_ifs
    · exact h0 _
    · exact le_rfl
  set φ : t.Sample → ℝ≥0∞ := fun w => ENNReal.ofReal (if w.1 = 1 then F w.2.2 else 0) with hφ
  have mφ : Measurable φ := hm.ennreal_ofReal
  have hdir : ∀ (i : Fin 3) (μ : Measure (t.Lab × TileField (100 * q))) [SFinite μ],
      ∫⁻ w, φ w ∂(Measure.dirac i).prod μ = ∫⁻ z, φ (i, z) ∂μ := fun i μ _ => by
    rw [Measure.dirac_prod, lintegral_map mφ measurable_prodMk_left]
  have hlaw : ∫⁻ w, φ w ∂t.law s ν = ENNReal.ofReal s.p *
      ∫⁻ z : t.Lab × TileField (100 * q), ENNReal.ofReal (F z.2) ∂t.present := by
    unfold Tile.law
    rw [lintegral_add_measure, lintegral_add_measure, hdir, hdir, hdir]
    simp [hφ]
  have hub1 : ∫⁻ z : t.Lab × TileField (100 * q), ENNReal.ofReal (F z.2) ∂t.present ≤
      ENNReal.ofReal K := by
    refine (lintegral_mono fun z : t.Lab × TileField (100 * q) =>
      ENNReal.ofReal_le_ofReal (h1 z.2)).trans ?_
    simp
  have hub2 : ∫⁻ z : t.Lab × TileField (100 * q), ENNReal.ofReal (F z.2) ∂t.present ≤
      ENNReal.ofReal s.Λ * ENNReal.ofReal (∫ X, F X ∂tileGauss (100 * q)) := by
    have hFi : Integrable F (tileGauss (100 * q)) := Integrable.of_bound hF.aestronglyMeasurable K
      (ae_of_all _ fun X => by rw [Real.norm_of_nonneg (h0 X)]; exact h1 X)
    rw [ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ h0)]
    have m2 : Measurable fun z : t.Lab × TileField (100 * q) => ENNReal.ofReal (F z.2) :=
      (hF.comp measurable_snd).ennreal_ofReal
    unfold Tile.present
    rw [lintegral_withDensity_eq_lintegral_mul _ h.meas_dens m2]
    calc _ ≤ ∫⁻ z, ENNReal.ofReal s.Λ * ENNReal.ofReal (F z.2)
          ∂t.prior.prod (tileGauss (100 * q)) :=
          lintegral_mono fun z => mul_le_mul_left (h.sup_dens z) _
      _ = _ := by
          rw [lintegral_const_mul _ m2, lintegral_prod _ m2.aemeasurable]
          simp
  have hint0 : 0 ≤ ∫ X, F X ∂tileGauss (100 * q) := integral_nonneg h0
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hm.aestronglyMeasurable]
  constructor
  · refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    change ∫⁻ w, φ w ∂t.law s ν ≤ _
    rw [hlaw, mul_assoc, ENNReal.ofReal_mul hp, ENNReal.ofReal_mul hΛ]
    exact mul_le_mul_right hub2 _
  · refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    change ∫⁻ w, φ w ∂t.law s ν ≤ _
    rw [hlaw, ENNReal.ofReal_mul hp]
    exact mul_le_mul_right hub1 _

end Laws

section Centre

variable {m q : ℕ} [NeZero m] [NeZero q]

/-- The site of the centre of a tile. -/
def pointBound_mid (m q : ℕ) [NeZero m] [NeZero q] (c : Site m) : Site (100 * m * q) :=
  (pointBound_site m q).symm (c, tileCtr 100 q)

private theorem pointBound_eq_site {z : Site (100 * m * q)} {c : Site m}
    (h : tileOf 100 q m z = c) :
    (pointBound_site m q).symm (c, tilePos 100 q m z) = z := by
  rw [Equiv.symm_apply_eq, pointBound_site_apply, h]

private theorem pointBound_mid_eq {z : Site (100 * m * q)} {c : Site m}
    (h : tileOf 100 q m z = c) (h' : tilePos 100 q m z = tileCtr 100 q) :
    z = pointBound_mid m q c := by
  rw [pointBound_mid, ← h', pointBound_eq_site h]

omit [NeZero m] in
private theorem pointBound_at_ctr (f : Site m → ℝ) {z : Site (100 * m * q)}
    (h : tilePos 100 q m z = tileCtr 100 q) : atCentres 100 q m f z = f (tileOf 100 q m z) := by
  unfold atCentres
  rw [ite_eq_left h]

omit [NeZero m] in
private theorem pointBound_at_off (f : Site m → ℝ) {z : Site (100 * m * q)}
    (h : tilePos 100 q m z ≠ tileCtr 100 q) : atCentres 100 q m f z = 0 := by
  unfold atCentres
  rw [ite_eq_right h]

private theorem pointBound_at_mid (f : Site m → ℝ) (c : Site m) :
    atCentres 100 q m f (pointBound_mid m q c) = f c := by
  unfold pointBound_mid
  rw [pointBound_at_ctr _ (pointBound_site_symm c _).2, (pointBound_site_symm c _).1]

/-- The potential with the statuses `st`, the fields `X` and the shifts `Y` of the marked
centres. -/
def pointBound_pot (s : TileScale) (st : Site m → Fin 3)
    (X : Site m → TileField (100 * q)) (Y : Site m → ℝ) : Site (100 * m * q) → ℝ :=
  gluePot 100 q m s.M X + atCentres 100 q m fun c => if st c = 1 then Y c else 0

/-- The strengths `p T` at the marked centres. -/
def pointBound_str (s : TileScale) (st : Site m → Fin 3) (T : Site m → ℝ) :
    Site (100 * m * q) → ℝ :=
  atCentres 100 q m fun c => if st c = 1 then s.p * T c else 0

/-- The strength times the imaginary part of the inverse at a site. -/
def pointBound_phi (s : TileScale) (st : Site m → Fin 3)
    (X : Site m → TileField (100 * q)) (Y T : Site m → ℝ) (x : Site (100 * m * q)) : ℝ :=
  pointBound_str s st T x * (scatResolvent (torusHam (100 * m * q) (pointBound_pot s st X Y))
    (pointBound_str s st T) s.E 0 x x).im

omit [NeZero m] in
private theorem pointBound_str_nonneg {s : TileScale} (hp : 0 ≤ s.p) (st : Site m → Fin 3)
    {T : Site m → ℝ} (hT : ∀ c, 0 ≤ T c) (z : Site (100 * m * q)) :
    0 ≤ pointBound_str s st T z := by
  unfold pointBound_str
  by_cases h : tilePos 100 q m z = tileCtr 100 q
  · rw [pointBound_at_ctr _ h]
    split_ifs
    · exact mul_nonneg hp (hT _)
    · exact le_rfl
  · rw [pointBound_at_off _ h]

private theorem pointBound_phi_mem {s : TileScale} (hp : 0 ≤ s.p) (st : Site m → Fin 3)
    (X : Site m → TileField (100 * q)) (Y : Site m → ℝ) {T : Site m → ℝ} (hT : ∀ c, 0 ≤ T c)
    (x : Site (100 * m * q)) :
    0 ≤ pointBound_phi s st X Y T x ∧ pointBound_phi s st X Y T x ≤ 1 :=
  pointBound_mem (pointBound_str_nonneg hp st hT) s.E x

private theorem pointBound_phi_meas {α : Type*} [MeasurableSpace α] (s : TileScale)
    {st : α → Site m → Fin 3} {X : α → Site m → TileField (100 * q)} {Y T : α → Site m → ℝ}
    (h1 : ∀ c, Measurable fun w => st w c) (h2 : ∀ c, Measurable fun w => X w c)
    (h3 : ∀ c, Measurable fun w => Y w c) (h4 : ∀ c, Measurable fun w => T w c)
    (x : Site (100 * m * q)) :
    Measurable fun w => pointBound_phi s (st w) (X w) (Y w) (T w) x := by
  have hs : ∀ c, MeasurableSet {w | st w c = 1} := fun c => h1 c (measurableSet_singleton 1)
  have hD : ∀ z, Measurable fun w => pointBound_str (q := q) s (st w) (T w) z := fun z => by
    unfold pointBound_str atCentres
    split_ifs
    · exact Measurable.ite (hs _) ((h4 _).const_mul _) measurable_const
    · exact measurable_const
  have hV : ∀ z, Measurable fun w => pointBound_pot s (st w) (X w) (Y w) z := fun z => by
    unfold pointBound_pot
    simp only [Pi.add_apply]
    refine Measurable.add ?_ ?_
    · unfold gluePot
      exact ((measurable_pi_apply _).comp (h2 _)).div_const _
    · unfold atCentres
      split_ifs
      · exact Measurable.ite (hs _) (h3 _) measurable_const
      · exact measurable_const
  exact (hD x).mul (Complex.measurable_im.comp (pointBound_meas_res hV hD s.E x x))

private theorem pointBound_phi_off (s : TileScale) {st : Site m → Fin 3}
    (X : Site m → TileField (100 * q)) (Y T : Site m → ℝ) {c : Site m} (h : st c ≠ 1) :
    pointBound_phi s st X Y T (pointBound_mid m q c) = 0 := by
  have h1 : pointBound_str (q := q) s st T (pointBound_mid m q c) = 0 := by
    rw [pointBound_str, pointBound_at_mid, ite_eq_right h]
  rw [pointBound_phi, h1, zero_mul]

/-- The bound (65.1) of the local Poisson lemma as a property of the constants. -/
def pointBound_LP (A D₁ C k₀ : ℝ) : Prop := ∀ k a u : ℝ, k₀ ≤ k → 0 < a →
    a ≤ 1 → Real.log (1 / a) ≤ A * k → |u| ≤ A * k →
    ∀ (l : ℕ) [NeZero l] (x : Site l) (v str : Site l → ℝ) (y : ℝ), 4 * ⌈1 / a⌉₊ ≤ l →
      |y| ≤ k ^ (-10 : ℝ) → (∀ z, 0 ≤ str z) → str x ≤ 1 →
      (∀ z, z ≠ x → Anderson2D.torusDist x z ≤ ⌈1 / a⌉₊ → str z = 0) →
      ∫ g, str x * (scatResolvent (torusHam l fun z =>
          (if Anderson2D.torusDist x z ≤ ⌈1 / a⌉₊ then a * g z else v z) + if z = x then y else 0)
          str (meshEnergy a u) 0 x x).im ∂Anderson2D.noiseLaw l ≤
        C * k ^ C * str x + Real.exp (-(D₁ * k))

private theorem pointBound_sqrt {a M : ℝ} (ha : 0 < a) (hM : M = (a ^ 2)⁻¹) (r : ℝ) :
    r / Real.sqrt M = a * r := by
  rw [hM, Real.sqrt_inv, Real.sqrt_sq ha.le, div_inv_eq_mul, mul_comm]

/-- The mean over the Gaussian field of the tile of a marked centre. -/
private theorem pointBound_field {A D₁ C k₀ : ℝ} (hLP : pointBound_LP A D₁ C k₀) {k a u : ℝ}
    (hk : k₀ ≤ k) (ha : 0 < a) (ha1 : a ≤ 1) (hlog : Real.log (1 / a) ≤ A * k) (hu : |u| ≤ A * k)
    {s : TileScale} (hq : q = ⌈1 / a⌉₊) (hM : s.M = (a ^ 2)⁻¹) (hE : s.E = meshEnergy a u)
    (hp : 0 ≤ s.p) (st : Site m → Fin 3) (X : Site m → TileField (100 * q)) (Y : Site m → ℝ)
    {T : Site m → ℝ} (hT : ∀ c, 0 ≤ T c) (c : Site m) (hst : st c = 1) (hpT : s.p * T c ≤ 1)
    (hY : |Y c| ≤ k ^ (-10 : ℝ)) :
    ∫ x, pointBound_phi s st (Function.update X c x) Y T (pointBound_mid m q c)
        ∂tileGauss (100 * q) ≤ C * k ^ C * (s.p * T c) + Real.exp (-(D₁ * k)) := by
  classical
  set o := pointBound_mid m q c with ho
  obtain ⟨ho1, ho2⟩ := pointBound_site_symm (m := m) (q := q) c (tileCtr 100 q)
  change tileOf 100 q m o = c at ho1
  change tilePos 100 q m o = tileCtr 100 q at ho2
  have hnear : ∀ z, Anderson2D.torusDist o z ≤ q → tileOf 100 q m z = c := fun z hz => by
    rw [pointBound_comm] at hz
    rw [(pointBound_near (r := 0) (Nat.zero_le _) hz (by rw [ho2]; exact pointBound_ctr_mem 0)).1,
      ho1]
  have hγ : IsProbabilityMeasure (tileGauss (100 * q)) := by unfold tileGauss; infer_instance
  have hγl : IsProbabilityMeasure (Anderson2D.noiseLaw (100 * m * q)) := by
    unfold Anderson2D.noiseLaw; infer_instance
  set f : Fin (100 * q) × Fin (100 * q) → Site (100 * m * q) := fun i =>
    (pointBound_site m q).symm (c, i) with hf
  have hfi : Function.Injective f := fun i j h =>
    (Prod.mk.inj ((pointBound_site m q).symm.injective h)).2
  set R : TileField (100 * q) × (Site (100 * m * q) → ℝ) → TileField (100 * q) := fun p i =>
    if Anderson2D.torusDist o (f i) ≤ q then p.2 (f i) else p.1 i with hR
  have hRmp : MeasurePreserving R ((tileGauss (100 * q)).prod (Anderson2D.noiseLaw (100 * m * q)))
      (tileGauss (100 * q)) :=
    pointBound_redraw f hfi fun i => Anderson2D.torusDist o (f i) ≤ q
  set F : TileField (100 * q) → ℝ := fun x =>
    pointBound_phi s st (Function.update X c x) Y T o with hF
  have hFm : Measurable F := pointBound_phi_meas s (st := fun _ => st)
    (X := fun x => Function.update X c x) (Y := fun _ => Y) (T := fun _ => T)
    (fun _ => measurable_const)
    (fun c' => by
      by_cases h : c' = c
      · subst h; simp only [Function.update_self]; exact measurable_id
      · simp only [Function.update_of_ne h]; exact measurable_const)
    (fun _ => measurable_const) (fun _ => measurable_const) o
  have hF0 := fun x => pointBound_phi_mem hp st (Function.update X c x) Y hT o
  have hFi : Integrable (fun p => F (R p))
      ((tileGauss (100 * q)).prod (Anderson2D.noiseLaw (100 * m * q))) :=
    Integrable.of_bound (hFm.comp hRmp.measurable).aestronglyMeasurable 1
      (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (hF0 _).1]; exact (hF0 _).2)
  have hstro : pointBound_str (q := q) s st T o = s.p * T c := by
    unfold pointBound_str
    rw [pointBound_at_ctr _ ho2, ho1, ite_eq_left hst]
  have hin : ∀ x, ∫ g, F (R (x, g)) ∂Anderson2D.noiseLaw (100 * m * q) ≤
      C * k ^ C * (s.p * T c) + Real.exp (-(D₁ * k)) := fun x => by
    have h1 := hLP k a u hk ha ha1 hlog hu (100 * m * q) o
      (fun z => gluePot 100 q m s.M (Function.update X c x) z +
        if z = o then 0 else atCentres 100 q m (fun c => if st c = 1 then Y c else 0) z)
      (pointBound_str s st T) (Y c) (by
        rw [← hq]
        have := Nat.pos_of_neZero m
        nlinarith [Nat.pos_of_neZero q]) hY
      (pointBound_str_nonneg hp st hT) (by rw [hstro]; exact hpT) (fun z hz hd => by
        rw [← hq] at hd
        unfold pointBound_str
        rw [pointBound_at_off _ fun h => hz (pointBound_mid_eq (hnear z hd) h)])
    rw [hstro] at h1
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun g => ?_))) h1
    simp only [hF, pointBound_phi]
    rw [hstro, ← hE]
    have h2 : pointBound_pot s st (Function.update X c (R (x, g))) Y = fun z =>
        (if Anderson2D.torusDist o z ≤ ⌈1 / a⌉₊ then a * g z else
          gluePot 100 q m s.M (Function.update X c x) z +
          if z = o then 0 else atCentres 100 q m (fun c => if st c = 1 then Y c else 0) z) +
        if z = o then Y c else 0 := by
      funext z
      rw [← hq]
      unfold pointBound_pot
      rw [Pi.add_apply]
      by_cases hz : Anderson2D.torusDist o z ≤ q
      · have h3 := hnear z hz
        have h4 : gluePot 100 q m s.M (Function.update X c (R (x, g))) z = a * g z := by
          unfold gluePot
          rw [h3, Function.update_self, pointBound_sqrt ha hM]
          simp only [hR, hf]
          rw [pointBound_eq_site h3, ite_eq_left hz]
        rw [h4, ite_eq_left hz]
        refine congrArg (a * g z + ·) ?_
        by_cases hzo : z = o
        · rw [ite_eq_left hzo, hzo]
          rw [pointBound_at_ctr _ ho2, ho1, ite_eq_left hst]
        · rw [ite_eq_right hzo]
          rw [pointBound_at_off _ fun h => hzo (pointBound_mid_eq h3 h)]
      · have hzo : z ≠ o := fun h => hz (by rw [h, pointBound_self]; exact Nat.zero_le _)
        rw [ite_eq_right hz, ite_eq_right hzo, ite_eq_right hzo, add_zero]
        refine congrArg (· + atCentres 100 q m (fun c => if st c = 1 then Y c else 0) z) ?_
        unfold gluePot
        by_cases h3 : tileOf 100 q m z = c
        · rw [h3, Function.update_self, Function.update_self]
          simp only [hR, hf]
          rw [pointBound_eq_site h3, ite_eq_right hz]
        · rw [Function.update_of_ne h3, Function.update_of_ne h3]
    rw [h2]
  change ∫ x, F x ∂tileGauss (100 * q) ≤ _
  rw [← hRmp.map_eq, integral_map hRmp.measurable.aemeasurable hFm.aestronglyMeasurable,
    integral_prod _ hFi]
  refine (integral_mono hFi.integral_prod_left (integrable_const _) hin).trans ?_
  simp

/-- Drawing one tile again changes one status and one field. -/
private theorem pointBound_phi_update (s : TileScale) (t : Tile 100 q) (Y T : Site m → ℝ)
    (c : Site m) (w : Site m → t.Sample) (x : t.Sample) :
    pointBound_phi s (fun c' => (Function.update w c x c').1)
        (fun c' => (Function.update w c x c').2.2) Y T (pointBound_mid m q c) =
      if x.1 = 1 then pointBound_phi s (Function.update (fun c => (w c).1) c 1)
        (Function.update (fun c => (w c).2.2) c x.2.2) Y T (pointBound_mid m q c) else 0 := by
  have e1 : (fun c' => (Function.update w c x c').1) =
      Function.update (fun c => (w c).1) c x.1 := by
    funext c'
    by_cases h : c' = c
    · subst h; simp only [Function.update_self]
    · simp only [Function.update_of_ne h]
  have e2 : (fun c' => (Function.update w c x c').2.2) =
      Function.update (fun c => (w c).2.2) c x.2.2 := by
    funext c'
    by_cases h : c' = c
    · subst h; simp only [Function.update_self]
    · simp only [Function.update_of_ne h]
  rw [e1, e2]
  split_ifs with hx
  · rw [hx]
  · exact pointBound_phi_off s _ Y T (by rw [Function.update_self]; exact hx)

/-- The mean of the aperture of one centre at fixed clocks and shifts. -/
private theorem pointBound_centre {A D₁ C k₀ : ℝ} (hC : 0 < C) (hLP : pointBound_LP A D₁ C k₀)
    {k a u : ℝ} (hk0 : 0 < k)
    (hk : k₀ ≤ k) (ha : 0 < a) (ha1 : a ≤ 1) (hlog : Real.log (1 / a) ≤ A * k) (hu : |u| ≤ A * k)
    {s : TileScale} {t : Tile 100 q} {ν : Measure ℝ} (h : t.IsTileLaw s)
    (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (hq : q = ⌈1 / a⌉₊)
    (hM : s.M = (a ^ 2)⁻¹) (hE : s.E = meshEnergy a u) (hp1 : s.p ≤ 1)
    (Y : Site m → ℝ) {T : Site m → ℝ} (hT : ∀ c, 0 ≤ T c ∧ T c ≤ 1) (c : Site m) :
    ∫ w, pointBound_phi s (fun c => (w c).1) (fun c => (w c).2.2) Y T (pointBound_mid m q c)
        ∂(Measure.pi fun _ : Site m => t.law s ν) ≤
      1 / 2 * (C * k ^ C * (s.p * T c) + Real.exp (-(D₁ * k))) +
        s.p * if k ^ (-10 : ℝ) < |Y c| then 1 else 0 := by
  have hl := Tile.law_isProbability h hν hR
  have hp := h.p_pos.le
  have hup := pointBound_update (ι := Site m) (t.law s ν) c
  set o := pointBound_mid m q c with ho
  set G : (Site m → t.Sample) → ℝ := fun w =>
    pointBound_phi s (fun c => (w c).1) (fun c => (w c).2.2) Y T o with hG
  have m1 : ∀ c, Measurable fun w : Site m → t.Sample => (w c).1 := fun c =>
    measurable_fst.comp (measurable_pi_apply c)
  have m2 : ∀ c, Measurable fun w : Site m → t.Sample => (w c).2.2 := fun c =>
    (measurable_snd.comp measurable_snd).comp (measurable_pi_apply c)
  have m3 : ∀ c, Measurable fun _ : Site m → t.Sample => Y c := fun c => measurable_const
  have m4 : ∀ c, Measurable fun _ : Site m → t.Sample => T c := fun c => measurable_const
  have hGm : Measurable G := pointBound_phi_meas s m1 m2 m3 m4 o
  have hG0 := fun w : Site m → t.Sample =>
    pointBound_phi_mem hp (fun c => (w c).1) (fun c => (w c).2.2) Y (fun c => (hT c).1) o
  have hGi : Integrable (fun p : (Site m → t.Sample) × t.Sample => G (Function.update p.1 c p.2))
      ((Measure.pi fun _ : Site m => t.law s ν).prod (t.law s ν)) :=
    Integrable.of_bound (hGm.comp hup.measurable).aestronglyMeasurable 1
      (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (hG0 _).1]; exact (hG0 _).2)
  have hK : 0 ≤ C * k ^ C * (s.p * T c) + Real.exp (-(D₁ * k)) := by
    have := (hT c).1
    positivity
  have hin : ∀ w, ∫ x, G (Function.update w c x) ∂t.law s ν ≤
      1 / 2 * (C * k ^ C * (s.p * T c) + Real.exp (-(D₁ * k))) +
        s.p * if k ^ (-10 : ℝ) < |Y c| then 1 else 0 := fun w => by
    set F : TileField (100 * q) → ℝ := fun X => pointBound_phi s
      (Function.update (fun c => (w c).1) c 1) (Function.update (fun c => (w c).2.2) c X) Y T o
      with hF
    have hGF : ∀ x : t.Sample, G (Function.update w c x) = if x.1 = 1 then F x.2.2 else 0 :=
      fun x => pointBound_phi_update s t Y T c w x
    have hFm : Measurable F := pointBound_phi_meas s
      (st := fun _ => Function.update (fun c => (w c).1) c 1)
      (X := fun X => Function.update (fun c => (w c).2.2) c X) (Y := fun _ => Y) (T := fun _ => T)
      (fun _ => measurable_const)
      (fun c' => by
        by_cases h : c' = c
        · subst h; simp only [Function.update_self]; exact measurable_id
        · simp only [Function.update_of_ne h]; exact measurable_const)
      (fun _ => measurable_const) (fun _ => measurable_const) o
    have hF0 := fun X => pointBound_phi_mem hp (Function.update (fun c => (w c).1) c 1)
      (Function.update (fun c => (w c).2.2) c X) Y (fun c => (hT c).1) o
    have h1 := pointBound_marked (ν := ν) h hFm (fun X => (hF0 X).1) fun X => (hF0 X).2
    simp only [hGF]
    split_ifs with hY
    · exact h1.2.trans (by linarith)
    · have h2 := pointBound_field hLP hk ha ha1 hlog hu hq hM hE hp
        (Function.update (fun c => (w c).1) c 1) (fun c => (w c).2.2) Y (fun c => (hT c).1) c
        (Function.update_self ..)
        ((mul_le_mul hp1 (hT c).2 (hT c).1 zero_le_one).trans_eq (one_mul 1)) (not_lt.1 hY)
      have h3 : s.p * s.Λ ≤ 1 / 2 := by
        have := mul_nonneg h.late_nonneg.1 h.dens_nonneg.2
        linarith [h.small]
      refine h1.1.trans ?_
      rw [mul_zero, add_zero]
      exact (mul_le_mul_of_nonneg_left h2 (mul_nonneg hp h.dens_nonneg.1)).trans
        (mul_le_mul_of_nonneg_right h3 hK)
  change ∫ w, G w ∂_ ≤ _
  rw [← hup.map_eq, integral_map hup.measurable.aemeasurable hGm.aestronglyMeasurable,
    integral_prod _ hGi]
  refine (integral_mono hGi.integral_prod_left (integrable_const _) hin).trans ?_
  simp

end Centre

/-! ### Shifts and clocks -/

section Shifts

open scoped ENNReal

private theorem pointBound_shift_support (χ : ℝ → ℝ) (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A)
    (b : ℝ≥0) : ∀ᵐ y ∂shiftLaw χ A b, |y| ≤ A := by
  have hs : MeasurableSet {y : ℝ | ¬ |y| ≤ A} := by
    simp only [not_le]; exact measurableSet_lt measurable_const measurable_norm
  unfold shiftLaw
  rw [ae_iff]
  dsimp only
  rw [smul_apply, withDensity_apply _ hs, setLIntegral_congr_fun hs (g := fun _ => 0)]
  · simp
  · intro y hy
    have h1 : 1 < |y / A| := by
      rw [abs_div, abs_of_pos hA, one_lt_div hA]; exact not_le.1 hy
    simp only [hχ.2.2.2.2 _ h1, ENNReal.ofReal_zero]

/-- The tail of the shift of one centre at a fixed set of closed pieces. -/
private theorem pointBound_shift_tail {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {Astar p β R : ℝ}
    (hA : 0 < Astar) (hp : 0 < p) (hpA : 4 * p ≤ Astar) (hβ : 0 < β) {n M : ℕ} (hn : n * β ≤ 1)
    (hprob : IsProbabilityMeasure (shiftLaw χ (Astar / p) β.toNNReal))
    (hR : Astar ≤ R) (B : Finset (Fin M)) (f : Fin n → Fin M) (hf : Function.Injective f) :
    (stateLaw (fun _ => shiftLaw χ (Astar / p) β.toNNReal) B).real
        {y | R < |∑ k, if f k ∈ B then p * y (f k) else 0|} ≤
      2 * Real.exp (-(R / Astar) + 1) := by
  classical
  set ν := shiftLaw χ (Astar / p) β.toNNReal with hν
  have hR0 : 0 < R := hA.trans_le hR
  set K := Finset.univ.filter fun k => f k ∈ B with hK
  have hsum : ∀ y : Fin M → ℝ, (∑ k, if f k ∈ B then p * y (f k) else 0) =
      ∑ k ∈ K, p * y (f k) := fun y => by rw [hK, Finset.sum_filter]
  simp only [hsum]
  have hmarg : ∀ {ι : Type} [Fintype ι] (g : ι → Fin n), Function.Injective g → (∀ i, g i ∈ K) →
      MeasurePreserving (fun (y : Fin M → ℝ) i => p * y (f (g i))) (stateLaw (fun _ => ν) B)
        (Measure.pi fun _ : ι => shiftLaw χ Astar (p * β).toNNReal) := fun {ι} _ g hg hgK => by
    have hpr : ∀ a, IsProbabilityMeasure (if a ∈ B then ν else Measure.dirac (0 : ℝ)) :=
      fun a => by split_ifs <;> infer_instance
    have h1 := masked_pi_comp (fun a => if a ∈ B then ν else Measure.dirac (0 : ℝ))
      (fun i => f (g i)) (hf.comp hg)
    have h2 : (fun i => if f (g i) ∈ B then ν else Measure.dirac (0 : ℝ)) = fun _ => ν := by
      funext i
      rw [ite_eq_left (Finset.mem_filter.1 (hgK i)).2]
    rw [h2] at h1
    have h3 : MeasurePreserving (fun y : ℝ => p * y) ν (shiftLaw χ Astar (p * β).toNNReal) :=
      ⟨measurable_const_mul p, shiftLaw_map_mul χ hχ.2.1.choose_spec.continuous.measurable hp
        hβ.le⟩
    have h4 : SigmaFinite (shiftLaw χ Astar (p * β).toNNReal) := by
      rw [← h3.map_eq]
      have := (Measure.isProbabilityMeasure_map_iff (μ := ν) h3.measurable.aemeasurable).2 hprob
      infer_instance
    exact (measurePreserving_pi (fun _ : ι => ν) (fun _ => _) fun _ => h3).comp h1
  rcases Nat.lt_or_ge K.card 2 with hr | hr
  · have hzero : ∀ᵐ y ∂stateLaw (fun _ => ν) B, |∑ k ∈ K, p * y (f k)| ≤ Astar := by
      rcases Nat.lt_or_ge K.card 1 with h0 | h1
      · have h2 : K = ∅ := Finset.card_eq_zero.1 (by omega)
        refine ae_of_all _ fun y => ?_
        rw [h2, Finset.sum_empty, abs_zero]; exact hA.le
      · obtain ⟨k, hk⟩ := Finset.card_eq_one.1 (show K.card = 1 by omega)
        have h2 := hmarg (ι := Unit) (fun _ => k) (fun _ _ _ => rfl) fun _ => by rw [hk]; simp
        have h3 : ∀ᵐ z ∂(Measure.pi fun _ : Unit => shiftLaw χ Astar (p * β).toNNReal),
            |z ()| ≤ Astar := by
          have h5 : IsProbabilityMeasure (Measure.pi fun _ : Unit =>
              shiftLaw χ Astar (p * β).toNNReal) := by
            rw [← h2.map_eq]
            exact (Measure.isProbabilityMeasure_map_iff h2.measurable.aemeasurable).2 inferInstance
          have h6 := (measurePreserving_funUnique (shiftLaw χ Astar (p * β).toNNReal) Unit)
          exact h6.quasiMeasurePreserving.ae (pointBound_shift_support χ hχ hA _)
        refine (h2.quasiMeasurePreserving.ae h3).mono fun y hy => ?_
        rw [hk, Finset.sum_singleton]; exact hy
    have h7 : (stateLaw (fun _ => ν) B) {y | R < |∑ k ∈ K, p * y (f k)|} = 0 := by
      refine measure_mono_null (fun y hy => ?_) (ae_iff.1 hzero)
      exact not_le.2 (hR.trans_lt hy)
    rw [measureReal_def, h7, ENNReal.toReal_zero]
    positivity
  · obtain ⟨j, hj⟩ : ∃ j, K.card = j + 1 := ⟨K.card - 1, by omega⟩
    have hj1 : 1 ≤ j := by omega
    let g : Option (Fin j) ≃ K := Fintype.equivOfCardEq (by simp [hj])
    have h1 := hmarg (fun i => (g i : Fin n)) (Subtype.val_injective.comp g.injective)
      fun i => (g i).property
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
    have hle : ((j : ℝ) + 1) * β ≤ 1 := by
      have h2 : j + 1 ≤ n := by rw [← hj]; simpa using K.card_le_univ
      have h3 : ((j : ℝ) + 1) ≤ n := by exact_mod_cast h2
      exact (mul_le_mul_of_nonneg_right h3 hβ.le).trans hn
    set σ' := ((j : ℝ) + 1) * (p * β) with hσ'
    have hσ0 : 0 < σ' := by positivity
    have hσp : σ' ≤ p := by
      calc σ' = p * (((j : ℝ) + 1) * β) := by rw [hσ']; ring
        _ ≤ p * 1 := mul_le_mul_of_nonneg_left hle hp.le
        _ = p := mul_one p
    have h2 := totalShift_tail (R := R) (τ := 1 / ((j : ℝ) + 1)) hχ hσ0 (A := Astar) (by linarith)
      (by positivity) (by rw [div_le_one (by positivity)]; linarith) hj1 hR0.le
    have hscale : (fun k : Option (Fin j) => shiftLaw χ Astar (k.elim (σ' * (1 / ((j : ℝ) + 1)))
        fun _ => σ' * copyBeta (1 / ((j : ℝ) + 1)) j).toNNReal) =
        fun _ => shiftLaw χ Astar (p * β).toNNReal := by
      funext k
      refine congrArg (fun b : ℝ => shiftLaw χ Astar b.toNNReal) ?_
      cases k with
      | none => simp only [Option.elim_none, hσ']; field_simp
      | some i => simp only [Option.elim_some, hσ', copyBeta]; field_simp; ring
    unfold totalShift at h2
    rw [hscale, ← h1.map_eq, Measure.map_map (by fun_prop) h1.measurable] at h2
    have hS : MeasurableSet {y : ℝ | R < |y|} := measurableSet_lt measurable_const measurable_norm
    rw [measureReal_def, Measure.map_apply (by fun_prop) hS] at h2
    have h3 : ((fun y : Option (Fin j) → ℝ => ∑ k, y k) ∘ fun (y : Fin M → ℝ) i =>
        p * y (f (g i))) ⁻¹' {y | R < |y|} = {y | R < |∑ k ∈ K, p * y (f k)|} := by
      ext y
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_ofPred_eq]
      rw [Equiv.sum_comp g fun k : K => p * y (f k), Finset.sum_coe_sort K fun k => p * y (f k)]
    rw [h3] at h2
    refine h2.trans ?_
    have h4 : 0.51 * σ' / Astar ≤ 1 := by rw [div_le_one hA]; linarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)

/-- The mean weight of the open pieces at the time `r`. -/
private theorem pointBound_open {M : ℕ} (r : ℝ) (a : Fin M) :
    ∑ B : Finset (Fin M), clockWeight M r B * (if a ∉ B then 1 else 0) = Real.exp (-r) ∧
      ∑ B : Finset (Fin M), clockWeight M r B = 1 := by
  classical
  have h0 : ∀ F : Fin M → ℝ, ∏ i, (F i + Real.exp (-r)) =
      ∑ B : Finset (Fin M), (∏ i ∈ B, F i) * Real.exp (-r) ^ (M - B.card) := fun F => by
    rw [Finset.prod_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.prod_const, ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
  constructor
  · have h1 := h0 fun i => if i = a then 0 else 1 - Real.exp (-r)
    have h2 : ∏ i, ((if i = a then 0 else 1 - Real.exp (-r)) + Real.exp (-r)) =
        Real.exp (-r) := by
      rw [Finset.prod_eq_single a (fun i _ hi => by simp [hi]) (by simp)]
      simp
    rw [← h2, h1]
    refine Finset.sum_congr rfl fun B _ => ?_
    unfold clockWeight
    by_cases hB : a ∈ B
    · have h3 : ∏ i ∈ B, (if i = a then 0 else 1 - Real.exp (-r)) = 0 :=
        Finset.prod_eq_zero hB (by simp)
      rw [h3, ite_eq_right (not_not.2 hB), mul_zero, zero_mul]
    · have h3 : ∏ i ∈ B, (if i = a then 0 else 1 - Real.exp (-r)) =
          ∏ _i ∈ B, (1 - Real.exp (-r)) := Finset.prod_congr rfl fun i hi =>
        ite_eq_right fun h : i = a => hB (by rw [← h]; exact hi)
      rw [h3, Finset.prod_const, ite_eq_left hB, mul_one]
  · have h1 := h0 fun _ => 1 - Real.exp (-r)
    simp only [sub_add_cancel, Finset.prod_const_one, Finset.prod_const] at h1
    exact h1.symm

private theorem pointBound_weight_nonneg (M : ℕ) {r : ℝ} (hr : 0 ≤ r) (B : Finset (Fin M)) :
    0 ≤ clockWeight M r B := by
  unfold clockWeight
  have : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (Real.exp_pos _).le _)

end Shifts

section Units

open Matrix

variable {m q : ℕ} [NeZero m] [NeZero q]

/-- The centre of a tile on the torus of units. -/
def pointBound_midc (m : ℕ) (c : Site m) : Site (100 * m) :=
  ((c.1.val * 100 + 50 : ℕ), (c.2.val * 100 + 50 : ℕ))

private theorem pointBound_unit_val (u : ZMod (100 * m)) :
    ((u.val * q : ℕ) : ZMod (100 * m * q)).val = u.val * q :=
  ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right (ZMod.val_lt u) (Nat.pos_of_neZero q))

private theorem pointBound_unit_inj : Function.Injective (contactSite (100 * m) q) := by
  have key : ∀ u v : ZMod (100 * m), ((u.val * q : ℕ) : ZMod (100 * m * q)) =
      ((v.val * q : ℕ) : ZMod (100 * m * q)) → u = v := fun u v h => by
    have h1 := congrArg ZMod.val h
    rw [pointBound_unit_val, pointBound_unit_val] at h1
    exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_neZero q) h1)
  intro x y h
  exact Prod.ext (key _ _ (congrArg Prod.fst h)) (key _ _ (congrArg Prod.snd h))

private theorem pointBound_midc_eq (c : Site m) :
    contactSite (100 * m) q (pointBound_midc m c) = pointBound_mid m q c := by
  have hq : 0 < q := Nat.pos_of_neZero q
  have key : ∀ u : ZMod m, ((((u.val * 100 + 50 : ℕ) : ZMod (100 * m)).val * q : ℕ) :
      ZMod (100 * m * q)).val = 100 * q * u.val + 50 * q := fun u => by
    rw [pointBound_unit_val, ZMod.val_natCast_of_lt (by have := ZMod.val_lt u; omega)]
    ring
  have hd : ∀ u : ZMod m, (100 * q * u.val + 50 * q) / (100 * q) = u.val := fun u => by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  have hr : ∀ u : ZMod m, (100 * q * u.val + 50 * q) % (100 * q) = 50 * q := fun u => by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  refine pointBound_mid_eq ?_ ?_
  · unfold tileOf contactSite pointBound_midc
    refine Prod.ext ?_ ?_ <;> dsimp only <;> rw [key, hd, ZMod.natCast_zmod_val]
  · obtain ⟨h1, h2⟩ := pointBound_ctr (q := q)
    unfold tilePos contactSite pointBound_midc
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp only <;> rw [Fin.val_ofNat, key, hr]
    · exact h1.symm
    · exact h2.symm

private theorem pointBound_midc_inj : Function.Injective (pointBound_midc m) := fun c c' h => by
  have h1 := congrArg (contactSite (100 * m) 1) h
  rw [pointBound_midc_eq, pointBound_midc_eq] at h1
  exact (Prod.mk.inj ((pointBound_site m 1).symm.injective h1)).1

private theorem pointBound_at_range (f : Site m → ℝ) (x : Site (100 * m * q))
    (hx : x ∉ Set.range (contactSite (100 * m) q)) : atCentres 100 q m f x = 0 :=
  pointBound_at_off f fun h => hx ⟨pointBound_midc m (tileOf 100 q m x), by
    rw [pointBound_midc_eq]; exact (pointBound_mid_eq rfl h).symm⟩

/-- A function at the centres on the torus of units. -/
private theorem pointBound_at_unit (f : Site m → ℝ) (z : Site (100 * m)) :
    (∃ c, z = pointBound_midc m c ∧ atCentres 100 q m f (contactSite (100 * m) q z) = f c) ∨
      ∀ g : Site m → ℝ, atCentres 100 q m g (contactSite (100 * m) q z) = 0 := by
  by_cases h : tilePos 100 q m (contactSite (100 * m) q z) = tileCtr 100 q
  · refine Or.inl ⟨tileOf 100 q m (contactSite (100 * m) q z), ?_, pointBound_at_ctr f h⟩
    refine pointBound_unit_inj (q := q) ?_
    rw [pointBound_midc_eq]
    exact pointBound_mid_eq rfl h
  · exact Or.inr fun g => pointBound_at_off g h

/-- The apertures of a state on the torus of units in terms of the inverses on the sites. -/
private theorem pointBound_state {n : ℕ} {s : TileScale} (hp : 0 ≤ s.p) (st : Site m → Fin 3)
    (X : Site m → TileField (100 * q)) (τ : ℝ) (Cl : Finset (Site (100 * m) × Fin n))
    (y : Site (100 * m) × Fin n → ℝ) (hT : ∀ z, 0 ≤ copyT τ Cl z)
    (hu : IsUnit (offBlock (contactSite (100 * m) q) s.E
      (torusHam (100 * m * q) (gluePot 100 q m s.M X))).det) :
    ∑ z, scatAlpha (physCopyState (contactHam (contactSite (100 * m) q) s.E
        (torusHam (100 * m * q) (gluePot 100 q m s.M X)))
        (fun z => atCentres 100 q m (fun c => if st c = 1 then s.p else 0)
          (contactSite (100 * m) q z)) τ Cl y s.E) z =
      ∑ c, 4 * pointBound_phi s st X
        (fun c => ∑ k, if (pointBound_midc m c, k) ∈ Cl then
          s.p * y (pointBound_midc m c, k) else 0)
        (fun c => copyT τ Cl (pointBound_midc m c)) (pointBound_mid m q c) := by
  classical
  set κ := contactSite (100 * m) q with hκ
  have hκi : Function.Injective κ := pointBound_unit_inj
  set H := torusHam (100 * m * q) (gluePot 100 q m s.M X) with hH
  set Y : Site m → ℝ := fun c => ∑ k, if (pointBound_midc m c, k) ∈ Cl then
    s.p * y (pointBound_midc m c, k) else 0 with hY
  set T : Site m → ℝ := fun c => copyT τ Cl (pointBound_midc m c) with hTd
  set v : Site (100 * m * q) → ℝ := atCentres 100 q m fun c => if st c = 1 then Y c else 0 with hv
  set σ : Site (100 * m) → ℝ := fun z =>
    atCentres 100 q m (fun c => if st c = 1 then s.p else 0) (κ z) with hσ
  have hHv : torusHam (100 * m * q) (pointBound_pot s st X Y) = H + diagonal v := by
    rw [hH, torusHam, torusHam, add_assoc, diagonal_add]
    rfl
  have h1 : physHam (contactHam κ s.E H) σ Cl y =
      contactHam κ s.E (torusHam (100 * m * q) (pointBound_pot s st X Y)) := by
    rw [hHv, contactHam_add_diagonal κ hκi s.E H v fun x hx => pointBound_at_range _ x hx]
    unfold physHam
    refine congrArg (fun d => contactHam κ s.E H + diagonal d) (funext fun z => ?_)
    rw [Function.comp_apply]
    rcases pointBound_at_unit (q := q) (fun c => if st c = 1 then Y c else 0) z with
      ⟨c, hc, h⟩ | h
    · rw [hv, h]
      have h2 : σ z = if st c = 1 then s.p else 0 := by
        simp only [hσ]
        rw [hc, hκ, pointBound_midc_eq, pointBound_at_mid]
      rw [h2, hc]
      split_ifs with hs
      · rfl
      · exact Finset.sum_eq_zero fun k _ => by split_ifs <;> simp
    · have h2 : σ z = 0 := h _
      rw [hv, h, h2]
      exact Finset.sum_eq_zero fun k _ => by split_ifs <;> simp
  have h2 : physAbsorb σ τ Cl = pointBound_str (q := q) s st T ∘ κ := by
    funext z
    rw [Function.comp_apply, physAbsorb, pointBound_str]
    rcases pointBound_at_unit (q := q) (fun c => if st c = 1 then s.p * T c else 0) z with
      ⟨c, hc, h⟩ | h
    · rw [h]
      have h2 : σ z = if st c = 1 then s.p else 0 := by
        simp only [hσ]
        rw [hc, hκ, pointBound_midc_eq, pointBound_at_mid]
      rw [h2, hc]
      split_ifs with hs
      · rfl
      · rw [zero_mul]
    · have h2 : σ z = 0 := h _
      rw [h, h2, zero_mul]
  have hoff : offBlock κ s.E (H + diagonal v) = offBlock κ s.E H := by
    ext x x'
    by_cases h : x = x'
    · subst h
      have h3 : v x = 0 := pointBound_at_range _ _ x.property
      simp [offBlock, h3]
    · have h3 : (x : Site (100 * m * q)) ≠ x' := fun h' => h (Subtype.ext h')
      simp [offBlock, Matrix.diagonal_apply_ne _ h3]
  have hsym := contactHam_transpose κ s.E (pointBound_symm (pointBound_pot s st X Y))
  have hstr : ∀ x, 0 ≤ pointBound_str (q := q) s st T x :=
    pointBound_str_nonneg hp st fun c => hT _
  have hres := fun z => (scatMatrix_contactHam κ hκi s.E
    (torusHam (100 * m * q) (pointBound_pot s st X Y)) (pointBound_str (q := q) s st T)
    (fun x hx => pointBound_at_range _ x hx) (by rw [hHv, hoff]; exact hu) z z).1
  have h3 : ∀ z, scatAlpha (physCopyState (contactHam κ s.E H) σ τ Cl y s.E) z =
      4 * pointBound_phi s st X Y T (κ z) := fun z => by
    unfold physCopyState
    rw [h1, h2, pointBound_alpha hsym (D := pointBound_str s st T ∘ κ) (fun z => hstr (κ z)),
      hres z]
    rfl
  rw [Finset.sum_congr rfl fun z _ => h3 z]
  refine (Fintype.sum_of_injective (pointBound_midc m) pointBound_midc_inj _ _ (fun z hz => ?_)
    fun c => ?_).symm
  · rcases pointBound_at_unit (q := q) (fun c => if st c = 1 then s.p * T c else 0) z with
      ⟨c, hc, h⟩ | h
    · exact absurd ⟨c, hc.symm⟩ hz
    · have h4 : pointBound_str (q := q) s st T (κ z) = 0 := h _
      rw [pointBound_phi, h4, zero_mul, mul_zero]
  · rw [hκ, pointBound_midc_eq]

end Units

section Terminal

variable {m q : ℕ} [NeZero m] [NeZero q]

/-- The choice of the threshold in (65.3). -/
private theorem pointBound_terminal_numbers (C CT : ℝ) : ∃ k₀ : ℝ, 1 ≤ k₀ ∧
    ∀ k : ℝ, k₀ ≤ k → C * k ^ C ≤ Real.exp k ∧ CT * k ≤ k ^ 3 ∧ k ^ (-10 : ℝ) ≤ 1 := by
  have h1 : Filter.Tendsto (fun x : ℝ => x ^ C * Real.exp (-x)) Filter.atTop (nhds 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero C 1 one_pos
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, x ^ C * Real.exp (-x) < 1 / (|C| + 1) :=
    h1.eventually_lt_const (by positivity)
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 h2
  refine ⟨max x₀ (max 1 CT), (le_max_left _ _).trans (le_max_right _ _), fun k hk => ?_⟩
  have hk1 : 1 ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hk2 : CT ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  refine ⟨?_, by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ k) (by linarith : 0 ≤ k - 1),
    mul_le_mul_of_nonneg_right hk2 (by linarith : (0 : ℝ) ≤ k), sq_nonneg k], ?_⟩
  · have h3 := hx₀ k ((le_max_left _ _).trans hk)
    rw [lt_div_iff₀ (by positivity), Real.exp_neg, ← div_eq_mul_inv, div_mul_eq_mul_div,
      div_lt_one (Real.exp_pos k)] at h3
    have h4 : 0 ≤ k ^ C := Real.rpow_nonneg (by linarith) _
    nlinarith [le_abs_self C]
  · exact Real.rpow_le_one_of_one_le_of_nonpos hk1 (by norm_num)

private theorem pointBound_terminal_final {m C p τ r k E₁ E₂ : ℝ} (hm : 0 < m) (hk : 0 ≤ k)
    (hC : C ≤ Real.exp k) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hτr : τ ≤ Real.exp (-r)) (h₁ : E₁ ≤ Real.exp (-r)) (h₂ : E₂ ≤ 3 * Real.exp (-r)) :
    (10000 * m ^ 2)⁻¹ * (m ^ 2 * (4 * (1 / 2 * (C * (p * (τ + (1 - τ) * Real.exp (-r)))) +
      (1 / 2 * E₁ + 2 * E₂)))) ≤ Real.exp (-r + 2 * k) := by
  have hx := Real.exp_pos (-r)
  have hk2 : 1 ≤ Real.exp k := Real.one_le_exp hk
  have hY1 : C * (p * (τ + (1 - τ) * Real.exp (-r))) ≤ Real.exp k * (2 * Real.exp (-r)) := by
    have h1 : 0 ≤ (1 - τ) * Real.exp (-r) := mul_nonneg (by linarith) hx.le
    have h2 : τ + (1 - τ) * Real.exp (-r) ≤ 2 * Real.exp (-r) := by nlinarith
    refine mul_le_mul hC ?_ (mul_nonneg hp (by linarith)) (Real.exp_pos _).le
    calc _ ≤ 1 * (τ + (1 - τ) * Real.exp (-r)) :=
          mul_le_mul_of_nonneg_right hp1 (by linarith)
      _ ≤ _ := by rw [one_mul]; exact h2
  have h1 : ∀ W : ℝ, (10000 * m ^ 2)⁻¹ * (m ^ 2 * (4 * W)) = 4 / 10000 * W := fun W => by
    field_simp
  rw [h1]
  have h2 : Real.exp (-r + 2 * k) = Real.exp (-r) * (Real.exp k * Real.exp k) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [h2]
  have h3 : Real.exp (-r) * Real.exp k ≤ Real.exp (-r) * (Real.exp k * Real.exp k) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hx.le
  nlinarith [mul_le_mul_of_nonneg_left hk2 hx.le]

private theorem pointBound_copyT {M n : ℕ} {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (hn : 1 ≤ n)
    (Cl : Finset (Site M × Fin n)) (z : Site M) : 0 ≤ copyT τ Cl z ∧ copyT τ Cl z ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (openCount Cl z : ℝ) ≤ n := by
    have : openCount Cl z ≤ n := by
      unfold openCount
      exact (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  have h3 : 0 ≤ copyBeta τ n := div_nonneg (by linarith) hn0.le
  have h4 : copyBeta τ n * n = 1 - τ := by unfold copyBeta; field_simp
  unfold copyT
  constructor
  · positivity
  · have := mul_le_mul_of_nonneg_left h2 h3
    linarith

private theorem pointBound_closed (e : Removal) (B : Finset (Fin e.m)) (x : e.Lab) :
    x ∈ e.closed B ↔ e.lab x ∈ B := by
  unfold Removal.closed
  rw [Finset.mem_map_equiv, Equiv.symm_symm]

/-- A mean at the time `r` as a sum over the sets of closed pieces. -/
private theorem pointBound_mean_sum (e : Removal)
    (G Φ : e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ) (r : ℝ)
    (h : ∀ᵐ w ∂e.law, ∀ B y, G w B y = Φ w B y)
    (hi : ∀ B, Integrable (fun w => ∫ y, Φ w B y ∂stateLaw (fun _ => e.shift) B) e.law) :
    e.mean G r =
      ∑ B, clockWeight e.m r B * ∫ w, ∫ y, Φ w B y ∂stateLaw (fun _ => e.shift) B ∂e.law := by
  have h1 : e.mean G r = e.mean Φ r := integral_congr_ae (h.mono fun w hw => by
    have h2 : G w = Φ w := funext fun B => funext fun y => hw B y
    simp only [h2])
  rw [h1]
  unfold Removal.mean clockMix
  rw [integral_finsetSum _ fun B _ => (hi B).const_mul _]
  exact Finset.sum_congr rfl fun B _ => integral_const_mul _ _

/-- The mean strength of a contact at the time `r`. -/
private theorem pointBound_mean_copyT {M n : ℕ} [NeZero M] {τ : ℝ} (hn : 1 ≤ n) (r : ℝ) {K : ℕ}
    (lab : Site M × Fin n ≃ Fin K) (z : Site M) :
    ∑ B : Finset (Fin K), clockWeight K r B *
      copyT τ (B.map lab.symm.toEmbedding) z = τ + (1 - τ) * Real.exp (-r) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∀ B : Finset (Fin K), (openCount (B.map lab.symm.toEmbedding) z : ℝ) =
      ∑ k : Fin n, if lab (z, k) ∉ B then (1 : ℝ) else 0 := fun B => by
    unfold openCount
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Finset.mem_map_equiv, Equiv.symm_symm]
  simp only [copyT, h1, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul]
  by_cases hK : Nonempty (Fin K)
  · have h2 : ∑ B : Finset (Fin K), clockWeight K r B * (copyBeta τ n *
        ∑ k : Fin n, if lab (z, k) ∉ B then (1 : ℝ) else 0) =
        copyBeta τ n * ∑ _k : Fin n, Real.exp (-r) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← (pointBound_open r (lab (z, k))).1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun B _ => by ring
    rw [h2, (pointBound_open r hK.some).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, copyBeta]
    field_simp
  · exact absurd ⟨lab (z, ⟨0, hn⟩)⟩ hK

/-- The bound at a fixed set of closed pieces. -/
private theorem pointBound_fixed {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {A D₁ C k₀ : ℝ} (hC : 0 < C)
    (hLP : pointBound_LP A D₁ C k₀)
    {k a u : ℝ} (hk0 : 0 < k)
    (hk : k₀ ≤ k) (ha : 0 < a) (ha1 : a ≤ 1) (hlog : Real.log (1 / a) ≤ A * k) (hu : |u| ≤ A * k)
    {s : TileScale} {t : Tile 100 q} {ν : Measure ℝ} (h : t.IsTileLaw s)
    (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (hq : q = ⌈1 / a⌉₊)
    (hM : s.M = (a ^ 2)⁻¹) (hE : s.E = meshEnergy a u) (hp1 : s.p ≤ 1)
    {Astar β : ℝ} (hA : 0 < Astar) (hpA : 4 * s.p ≤ Astar) (hAR : Astar ≤ s.R)
    (hRk : s.R ≤ k ^ (-10 : ℝ)) (hβ : 0 < β) {n K : ℕ} (hn : n * β ≤ 1)
    (hprob : IsProbabilityMeasure (shiftLaw χ (Astar / s.p) β.toNNReal))
    (B : Finset (Fin K)) (f : Site m → Fin n → Fin K) (hf : ∀ c, Function.Injective (f c))
    {T : Site m → ℝ} (hT : ∀ c, 0 ≤ T c ∧ T c ≤ 1) :
    Integrable (fun w => ∫ y, ∑ c, 4 * pointBound_phi s (fun c => (w c).1) (fun c => (w c).2.2)
        (fun c => ∑ j, if f c j ∈ B then s.p * y (f c j) else 0) T (pointBound_mid m q c)
        ∂stateLaw (fun _ => shiftLaw χ (Astar / s.p) β.toNNReal) B)
        (Measure.pi fun _ : Site m => t.law s ν) ∧
    ∫ w, ∫ y, ∑ c, 4 * pointBound_phi s (fun c => (w c).1) (fun c => (w c).2.2)
        (fun c => ∑ j, if f c j ∈ B then s.p * y (f c j) else 0) T (pointBound_mid m q c)
        ∂stateLaw (fun _ => shiftLaw χ (Astar / s.p) β.toNNReal) B
        ∂(Measure.pi fun _ : Site m => t.law s ν) ≤
      ∑ c, 4 * (1 / 2 * (C * k ^ C * (s.p * T c) + Real.exp (-(D₁ * k))) +
        2 * Real.exp (-(s.R / Astar) + 1)) := by
  have hl := Tile.law_isProbability h hν hR
  have hp := h.p_pos.le
  set P : Measure (Site m → t.Sample) := Measure.pi fun _ : Site m => t.law s ν with hP
  set Q := stateLaw (fun _ => shiftLaw χ (Astar / s.p) β.toNNReal) B with hQ
  set Y : (Fin K → ℝ) → Site m → ℝ := fun y c =>
    ∑ j, if f c j ∈ B then s.p * y (f c j) else 0 with hY
  have hYm : ∀ c, Measurable fun y => Y y c := fun c => by
    simp only [hY]
    refine Finset.measurable_sum _ fun j _ => ?_
    split_ifs <;> fun_prop
  set G : (Site m → t.Sample) → (Fin K → ℝ) → Site m → ℝ := fun w y c =>
    pointBound_phi s (fun c => (w c).1) (fun c => (w c).2.2) (Y y) T (pointBound_mid m q c) with hG
  have m1 : ∀ c, Measurable fun z : (Site m → t.Sample) × (Fin K → ℝ) => (z.1 c).1 := fun c =>
    measurable_fst.comp ((measurable_pi_apply c).comp measurable_fst)
  have m2 : ∀ c, Measurable fun z : (Site m → t.Sample) × (Fin K → ℝ) => (z.1 c).2.2 := fun c =>
    (measurable_snd.comp measurable_snd).comp ((measurable_pi_apply c).comp measurable_fst)
  have m3 : ∀ c, Measurable fun z : (Site m → t.Sample) × (Fin K → ℝ) => Y z.2 c := fun c =>
    (hYm c).comp measurable_snd
  have m4 : ∀ c, Measurable fun _ : (Site m → t.Sample) × (Fin K → ℝ) => T c :=
    fun c => measurable_const
  have hGm : ∀ c, Measurable fun z : (Site m → t.Sample) × (Fin K → ℝ) => G z.1 z.2 c :=
    fun c => pointBound_phi_meas s m1 m2 m3 m4 (pointBound_mid m q c)
  have hG0 : ∀ w y c, 0 ≤ G w y c ∧ G w y c ≤ 1 := fun w y c =>
    pointBound_phi_mem hp _ _ _ (fun c => (hT c).1) _
  have hGi : ∀ c, Integrable (fun z : (Site m → t.Sample) × (Fin K → ℝ) => G z.1 z.2 c)
      (P.prod Q) := fun c =>
    Integrable.of_bound (hGm c).aestronglyMeasurable 1
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hG0 _ _ _).1]; exact (hG0 _ _ _).2)
  have hsum : ∫ w, ∫ y, ∑ c, 4 * G w y c ∂Q ∂P = ∑ c, 4 * ∫ y, ∫ w, G w y c ∂P ∂Q := by
    rw [integral_integral (f := fun w y => ∑ c, 4 * G w y c)
      (integrable_finsetSum _ fun c _ => (hGi c).const_mul 4),
      integral_finsetSum _ fun c _ => (hGi c).const_mul 4]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_const_mul, integral_prod_symm _ (hGi c)]
  have hGs : Integrable (fun z : (Site m → t.Sample) × (Fin K → ℝ) => ∑ c, 4 * G z.1 z.2 c)
      (P.prod Q) := integrable_finsetSum _ fun c _ => (hGi c).const_mul 4
  refine ⟨hGs.integral_prod_left, ?_⟩
  change ∫ w, ∫ y, ∑ c, 4 * G w y c ∂Q ∂P ≤ _
  rw [hsum]
  refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hS : MeasurableSet {y | s.R < |Y y c|} :=
    measurableSet_lt measurable_const (hYm c).norm
  have hb : ∀ y, ∫ w, G w y c ∂P ≤ 1 / 2 * (C * k ^ C * (s.p * T c) + Real.exp (-(D₁ * k))) +
      {y | s.R < |Y y c|}.indicator (fun _ => (1 : ℝ)) y := fun y => by
    refine (pointBound_centre hC hLP hk0 hk ha ha1 hlog hu h hν hR hq hM hE hp1 (Y y) hT c).trans ?_
    refine add_le_add_right ?_ _
    split_ifs with hy
    · rw [Set.indicator_of_mem (show y ∈ {y | s.R < |Y y c|} from hRk.trans_lt hy), mul_one]
      exact hp1
    · rw [mul_zero]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hi2 : Integrable (fun y => {y | s.R < |Y y c|}.indicator (fun _ => (1 : ℝ)) y) Q :=
    (integrable_const 1).indicator hS
  refine (integral_mono (hGi c).integral_prod_right ((integrable_const _).add hi2) hb).trans ?_
  rw [integral_add' (integrable_const _) hi2, integral_indicator_const _ hS]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one]
  exact add_le_add_right (pointBound_shift_tail hχ hA h.p_pos hpA hβ hn hprob hAR B (f c) (hf c)) _

end Terminal

/-- (65.3) [disp:last-scale:3] with constant one, for every pure tile law at the mesh `a` with
central shifts at most `k^{-10}`, on every torus and at every number `n ≥ 1` of pieces. -/
theorem terminal_bound {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (A CT : ℝ) (hA : 1 ≤ A) (hCT : 1 ≤ CT) :
    ∃ k₀ : ℝ, ∀ k a u : ℝ, k₀ ≤ k → 0 < a → a ≤ 1 → Real.log (1 / a) ≤ A * k → |u| ≤ A * k →
    ∀ (q m n : ℕ) [NeZero q] [NeZero m] (s : TileScale) (Astar τ : ℝ) (t : Tile 100 q)
      (ν : Measure ℝ), q = ⌈1 / a⌉₊ → s.M = (a ^ 2)⁻¹ → s.E = meshEnergy a u → s.p' = 0 →
      s.rc ≤ 8 * q → s.R ≤ k ^ (-10 : ℝ) → k ^ 3 ≤ s.R / Astar → 0 < Astar → 4 * s.p ≤ Astar →
      0 < τ → τ ≤ Real.exp (-(2 * (CT * k))) → 1 ≤ n → t.IsTileLaw s → IsProbabilityMeasure ν →
      (∀ᵐ y ∂ν, |y| ≤ s.R) →
      let e := tileRemoval χ s Astar τ t ν m n
      ((e.N : ℝ) ^ 2)⁻¹ * e.mean (fun w B y => ∑ i, scatAlpha (e.state w B y) i) (CT * k) ≤
        Real.exp (-(CT * k) + 2 * k) := by
  obtain ⟨C, k₀, hC, hLP⟩ := local_poisson A (CT + 1) hA
  obtain ⟨k₁, hk₁, hnum⟩ := pointBound_terminal_numbers C CT
  refine ⟨max k₀ k₁, fun k a u hk ha ha1 hlog hu q m n _ _ s Astar τ t ν hq hM hE _ _ hRk hRA hA0
    hpA hτ hτe hn h hν hR => ?_⟩
  intro e
  have hkk : k₀ ≤ k := (le_max_left _ _).trans hk
  have hk1 : 1 ≤ k := hk₁.trans ((le_max_right _ _).trans hk)
  obtain ⟨n1, n2, n3⟩ := hnum k ((le_max_right _ _).trans hk)
  set r := CT * k with hr
  have hr0 : 0 < r := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hτr : τ ≤ Real.exp (-r) := hτe.trans (Real.exp_le_exp.2 (by linarith))
  have he1 : Real.exp (-r) < 1 := Real.exp_zero ▸ Real.exp_lt_exp.2 (by linarith)
  have hτ1 : τ < 1 := hτr.trans_lt he1
  have hAR : Astar ≤ s.R := by
    have h1 : 1 ≤ s.R / Astar := (one_le_pow₀ hk1).trans hRA
    rwa [one_le_div hA0] at h1
  have hp := h.p_pos
  have hp1 : s.p ≤ 1 := by linarith [hAR.trans (hRk.trans n3)]
  have hl := Tile.law_isProbability h hν hR
  have hβ : 0 < copyBeta τ n := div_pos (by linarith) hn0
  have hnβ : n * copyBeta τ n ≤ 1 := by
    have : n * copyBeta τ n = 1 - τ := by unfold copyBeta; field_simp
    linarith
  have hprob : IsProbabilityMeasure e.shift := e.shift_isProb hχ
  change IsProbabilityMeasure (shiftLaw χ (Astar / s.p) (copyBeta τ n).toNNReal) at hprob
  have hae : ∀ᵐ w ∂e.law, IsUnit (offBlock (contactSite (100 * m) q) s.E
      (torusHam (100 * m * q) (gluePot 100 q m s.M fun c => (w c).2.2))).det :=
    offBlock_isUnit (χ := χ) (A := Astar) (τ := τ) (t := t) (ν := ν) (m := m) (n := n) h hν hR
  set f : Site m → Fin n → Fin e.m := fun c j => e.lab (pointBound_midc m c, j) with hf
  have hfi : ∀ c, Function.Injective (f c) := fun c j j' hj =>
    (Prod.mk.inj (e.lab.injective hj)).2
  set T : Finset (Fin e.m) → Site m → ℝ := fun B c =>
    copyT τ (e.closed B) (pointBound_midc m c) with hT
  have hT0 : ∀ B c, 0 ≤ T B c ∧ T B c ≤ 1 := fun B c => pointBound_copyT hτ.le hτ1.le hn _ _
  set Φ : (Site m → t.Sample) → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ := fun w B y =>
    ∑ c, 4 * pointBound_phi s (fun c => (w c).1) (fun c => (w c).2.2)
        (fun c => ∑ j, if f c j ∈ B then s.p * y (f c j) else 0) (T B) (pointBound_mid m q c)
    with hΦ
  have hstate : ∀ᵐ w ∂e.law, ∀ B y, ∑ i, scatAlpha (e.state w B y) i = Φ w B y :=
    hae.mono fun w hw B y => by
      refine (pointBound_state hp.le (fun c => (w c).1) (fun c => (w c).2.2) τ (e.closed B)
        (y ∘ e.lab) (fun z => (pointBound_copyT hτ.le hτ1.le hn _ z).1) hw).trans ?_
      have h1 : ∀ c j, (pointBound_midc m c, j) ∈ e.closed B ↔ f c j ∈ B := fun c j =>
        pointBound_closed e B (pointBound_midc m c, j)
      have h2 : ∀ Cl : Finset (Site (100 * m) × Fin n), (∀ c j, (pointBound_midc m c, j) ∈ Cl ↔
          f c j ∈ B) → (fun c => ∑ j, if (pointBound_midc m c, j) ∈ Cl then
          s.p * y (e.lab (pointBound_midc m c, j)) else 0) =
          fun c => ∑ j, if f c j ∈ B then s.p * y (f c j) else 0 :=
        fun Cl h1 => funext fun c => Finset.sum_congr rfl fun j _ => if_congr (h1 c j) rfl rfl
      exact congrArg (fun Y => ∑ c, 4 * pointBound_phi s (fun c => (w c).1) (fun c => (w c).2.2) Y
        (T B) (pointBound_mid m q c)) (h2 (e.closed B) h1)
  have hfix := fun B => pointBound_fixed (n := n) (K := e.m) hχ hC hLP (by linarith) hkk ha ha1 hlog
    hu h hν hR hq hM hE hp1 hA0 hpA hAR hRk hβ hnβ hprob B f hfi (hT0 B)
  set Z : ℝ := 1 / 2 * Real.exp (-((CT + 1) * k)) + 2 * Real.exp (-(s.R / Astar) + 1) with hZ
  have hmean : e.mean (fun w B y => ∑ i, scatAlpha (e.state w B y) i) r ≤
      (m : ℝ) ^ 2 * (4 * (1 / 2 * (C * k ^ C * (s.p * (τ + (1 - τ) * Real.exp (-r)))) + Z)) := by
    have h1 : e.mean (fun w B y => ∑ i, scatAlpha (e.state w B y) i) r =
        ∑ B, clockWeight e.m r B * ∫ w, ∫ y, Φ w B y ∂stateLaw (fun _ => e.shift) B ∂e.law :=
      pointBound_mean_sum e _ Φ r hstate fun B => (hfix B).1
    rw [h1]
    refine (Finset.sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (hfix B).2
      (pointBound_weight_nonneg _ hr0.le B)).trans (le_of_eq ?_)
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcard : (m : ℝ) ^ 2 = ((Finset.univ : Finset (Site m)).card : ℝ) := by
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card]; push_cast; ring
    rw [hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h2 := pointBound_mean_copyT (τ := τ) hn r e.lab (pointBound_midc m c)
    have h3 := (pointBound_open r (f c ⟨0, hn⟩)).2
    calc _ = 4 * (1 / 2 * (C * k ^ C * (s.p * ∑ B, clockWeight e.m r B * T B c)) +
          Z * ∑ B, clockWeight e.m r B) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [hZ]; ring
      _ = _ := by
          rw [h3, mul_one]
          exact congrArg (fun x => 4 * (1 / 2 * (C * k ^ C * (s.p * x)) + Z)) h2
  have hN : ((e.N : ℝ) ^ 2)⁻¹ = (10000 * (m : ℝ) ^ 2)⁻¹ := by
    change (((100 * m : ℕ) : ℝ) ^ 2)⁻¹ = _
    push_cast; ring
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_neZero m
  rw [hN]
  refine (mul_le_mul_of_nonneg_left hmean (by positivity)).trans ?_
  refine pointBound_terminal_final hm0 (by linarith) n1 hp.le hp1 hτ.le hτ1.le hτr
    (Real.exp_le_exp.2 (by rw [hr]; linarith)) ?_
  calc Real.exp (-(s.R / Astar) + 1) ≤ Real.exp (-r + 1) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp 1 * Real.exp (-r) := by rw [← Real.exp_add, add_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.le.trans (by norm_num))
      (Real.exp_pos _).le

/-! ### The field near a site off the cores -/

section Aperture

variable {m q : ℕ} [NeZero m] [NeZero q]

/-- The sites within one unit of a site off the cores are off the cores. -/
private theorem pointBound_off {rc : ℕ} (hrc : rc ≤ 8 * q) {x z : Site (100 * m * q)}
    (hx : tilePos 100 q m x ∉ tileSquare 100 q (rc + 4 * q))
    (hz : Anderson2D.torusDist x z ≤ q) : tilePos 100 q m z ∉ tileSquare 100 q rc := fun h => by
  have h1 := (pointBound_near hrc hz h).2
  refine hx ?_
  simp only [tileSquare, Set.mem_ofPred_eq] at h1 ⊢
  exact ⟨h1.1.trans (by push_cast; omega), h1.2.trans (by push_cast; omega)⟩

/-- Off the core the field of a tile may be drawn again. -/
private theorem pointBound_tile_redraw {s : TileScale} {t : Tile 100 q} {ν : Measure ℝ}
    (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R)
    (U : Fin (100 * q) × Fin (100 * q) → Prop) [DecidablePred U]
    (hU : ∀ i, U i → i ∉ tileSquare 100 q s.rc) :
    MeasurePreserving (fun p : t.Sample × TileField (100 * q) =>
        ((p.1.1, p.1.2.1, fun i => if U i then p.2 i else p.1.2.2 i) : t.Sample))
      ((t.law s ν).prod (tileGauss (100 * q))) (t.law s ν) := by
  classical
  have hl := Tile.law_isProbability h hν hR
  have hγ : IsProbabilityMeasure (tileGauss (100 * q)) := by unfold tileGauss; infer_instance
  set S := tileSquare 100 q s.rc with hS
  set π₁ : t.Sample → Fin 3 × t.Lab × (S → ℝ) := fun w => (w.1, w.2.1, fun i : S => w.2.2 i)
    with hπ
  set π₂ : t.Sample → (↥Sᶜ → ℝ) := fun w i => w.2.2 i with hπ2
  have mπ₁ : Measurable π₁ := measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (Measurable.of_eval fun i : S => (measurable_pi_apply i.val).comp
      (measurable_snd.comp measurable_snd)))
  have mπ₂ : Measurable π₂ := Measurable.of_eval fun i : ↥Sᶜ =>
    (measurable_pi_apply i.val).comp (measurable_snd.comp measurable_snd)
  set κ := (t.law s ν).map π₁ with hκ
  have hκp : IsProbabilityMeasure κ :=
    (Measure.isProbabilityMeasure_map_iff mπ₁.aemeasurable).2 hl
  have hΨ : MeasurePreserving (fun w => (π₁ w, π₂ w)) (t.law s ν)
      (κ.prod (Measure.pi fun _ : ↥Sᶜ => gaussianReal 0 1)) :=
    ⟨mπ₁.prodMk mπ₂, Tile.law_strip h hν hR⟩
  set Θ : (Fin 3 × t.Lab × (S → ℝ)) × (↥Sᶜ → ℝ) → t.Sample := fun z =>
    (z.1.1, z.1.2.1, fun i => if hi : i ∈ S then z.1.2.2 ⟨i, hi⟩ else z.2 ⟨i, hi⟩) with hΘ
  have mΘ : Measurable Θ := by
    refine (measurable_fst.comp measurable_fst).prodMk ((measurable_fst.comp
      (measurable_snd.comp measurable_fst)).prodMk (Measurable.of_eval fun i => ?_))
    by_cases hi : i ∈ S
    · simp only [hi, dite_true]
      exact (measurable_pi_apply _).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
    · simp only [hi, dite_false]
      exact (measurable_pi_apply _).comp measurable_snd
  have hΘΨ : ∀ w, Θ (π₁ w, π₂ w) = w := fun w => by
    simp only [hΘ, hπ, hπ2]
    refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
    dsimp only
    split_ifs <;> rfl
  have hΘp : MeasurePreserving Θ (κ.prod (Measure.pi fun _ : ↥Sᶜ => gaussianReal 0 1))
      (t.law s ν) := by
    refine ⟨mΘ, ?_⟩
    rw [← hΨ.map_eq, Measure.map_map mΘ hΨ.measurable]
    have : (Θ ∘ fun w => (π₁ w, π₂ w)) = id := funext hΘΨ
    rw [this, Measure.map_id]
  have hred := pointBound_redraw (Subtype.val : ↥Sᶜ → Fin (100 * q) × Fin (100 * q))
    Subtype.val_injective fun i => U i
  have h1 := (hΘp.comp ((MeasurePreserving.id κ).prod hred)).comp
    ((measurePreserving_prodAssoc κ (Measure.pi fun _ : ↥Sᶜ => gaussianReal 0 1)
      (tileGauss (100 * q))).comp (hΨ.prod (MeasurePreserving.id (tileGauss (100 * q)))))
  refine Eq.mp (congrArg (fun f => MeasurePreserving f _ _) (funext fun p => ?_)) h1
  simp only [Function.comp_apply, hΘ, hπ, hπ2, Prod.map, MeasurableEquiv.prodAssoc,
    MeasurableEquiv.coe_mk, Equiv.prodAssoc_apply, id_eq]
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  dsimp only
  by_cases hi : i ∈ S
  · rw [dite_eq_left hi, ite_eq_right fun hu => hU i hu hi]
  · rw [dite_eq_right hi]

/-- The noise on the sites from independent fields on the tiles. -/
private theorem pointBound_noise : MeasurePreserving
    (fun (G : Site m → TileField (100 * q)) (z : Site (100 * m * q)) =>
      G (tileOf 100 q m z) (tilePos 100 q m z))
    (Measure.pi fun _ => tileGauss (100 * q)) (Anderson2D.noiseLaw (100 * m * q)) := by
  have hγ : IsProbabilityMeasure (tileGauss (100 * q)) := by unfold tileGauss; infer_instance
  have h1 : MeasurePreserving (fun (z : Site m → TileField (100 * q))
      (i : Site m × (Fin (100 * q) × Fin (100 * q))) => z i.1 i.2)
      (Measure.pi fun _ => tileGauss (100 * q)) (Measure.pi fun _ => gaussianReal 0 1) := by
    have hm : Measurable fun (z : Site m → TileField (100 * q))
        (i : Site m × (Fin (100 * q) × Fin (100 * q))) => z i.1 i.2 :=
      Measurable.of_eval fun i => (measurable_pi_apply i.2).comp (measurable_pi_apply i.1)
    refine ⟨hm, (Measure.pi_eq fun B hB => ?_).symm⟩
    rw [Measure.map_apply hm (.univ_pi hB)]
    have h2 : (fun (z : Site m → TileField (100 * q))
        (i : Site m × (Fin (100 * q) × Fin (100 * q))) => z i.1 i.2) ⁻¹' Set.univ.pi B =
        Set.univ.pi fun c => Set.univ.pi fun i => B (c, i) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_univ_pi, Prod.forall]
    rw [h2, Measure.pi_pi]
    refine Eq.trans ?_ (Fintype.prod_prod_type fun i => gaussianReal 0 1 (B i)).symm
    refine Finset.prod_congr rfl fun c _ => ?_
    unfold tileGauss
    rw [Measure.pi_pi]
  exact (masked_pi_comp (fun _ => gaussianReal 0 1) _ pointBound_site_bij.injective).comp h1

/-- The fields of all tiles near a site may be drawn again under the full law. -/
private theorem pointBound_full_redraw {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {s : TileScale}
    {t : Tile 100 q} {ν : Measure ℝ} (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (Astar τ : ℝ) (n : ℕ)
    (U : Site m → Fin (100 * q) × Fin (100 * q) → Prop) [∀ c, DecidablePred (U c)]
    (hU : ∀ c i, U c i → i ∉ tileSquare 100 q s.rc) :
    MeasurePreserving (fun (p : (Site m → FullSample t n) × (Site m → TileField (100 * q))) c =>
        ((((p.1 c).1.1, (p.1 c).1.2.1, fun i => if U c i then p.2 c i else (p.1 c).1.2.2 i),
          (p.1 c).2) : FullSample t n))
      ((fullLaw χ s Astar τ t ν m n).prod (Measure.pi fun _ => tileGauss (100 * q)))
      (fullLaw χ s Astar τ t ν m n) := by
  have hl := Tile.law_isProbability h hν hR
  have hγ : IsProbabilityMeasure (tileGauss (100 * q)) := by unfold tileGauss; infer_instance
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have := fun b => masked_shift_prob hχ Astar b
  set W : Measure ((Fin n → ℝ) × (Option (Fin n) → ℝ)) :=
    (Measure.pi fun _ => expMeasure 1).prod (Measure.pi fun k =>
      shiftLaw χ Astar (k.elim (s.p * τ) fun _ => s.p * copyBeta τ n).toNNReal) with hW
  have hft : IsProbabilityMeasure (fullTile χ s Astar τ t ν n) := by
    unfold fullTile; infer_instance
  have htile : ∀ c, MeasurePreserving (fun p : FullSample t n × TileField (100 * q) =>
      (((p.1.1.1, p.1.1.2.1, fun i => if U c i then p.2 i else p.1.1.2.2 i), p.1.2) :
        FullSample t n)) ((fullTile χ s Astar τ t ν n).prod (tileGauss (100 * q)))
      (fullTile χ s Astar τ t ν n) := fun c => by
    have h1 := (pointBound_tile_redraw h hν hR (U c) (hU c)).prod (MeasurePreserving.id W)
    have h2 : MeasurePreserving (fun p : (t.Sample × ((Fin n → ℝ) × (Option (Fin n) → ℝ))) ×
        TileField (100 * q) => ((p.1.1, p.2), p.1.2))
        (((t.law s ν).prod W).prod (tileGauss (100 * q)))
        (((t.law s ν).prod (tileGauss (100 * q))).prod W) := by
      have e1 := measurePreserving_prodAssoc (t.law s ν) W (tileGauss (100 * q))
      have e2 := (MeasurePreserving.id (t.law s ν)).prod
        (Measure.measurePreserving_swap (μ := W) (ν := tileGauss (100 * q)))
      have e3 := (measurePreserving_prodAssoc (t.law s ν) (tileGauss (100 * q)) W).symm
      exact e3.comp (e2.comp e1)
    exact h1.comp h2
  have h3 := measurePreserving_pi (fun _ : Site m => (fullTile χ s Astar τ t ν n).prod
    (tileGauss (100 * q))) (fun _ => fullTile χ s Astar τ t ν n) htile
  have h4 := (measurePreserving_arrowProdEquivProdArrow (FullSample t n) (TileField (100 * q))
    (Site m) (fun _ => fullTile χ s Astar τ t ν n) (fun _ => tileGauss (100 * q))).symm
  exact h3.comp h4

private theorem pointBound_fullStr {s : TileScale} {t : Tile 100 q} (h : t.IsTileLaw s) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) {n : ℕ} (b : Bool) (θ : ℝ) (ω : FullSample t n) :
    0 ≤ fullStr s τ b θ ω := by
  have h1 : 0 ≤ copyBeta τ n := div_nonneg (by linarith) (Nat.cast_nonneg n)
  have h2 := h.p_pos.le
  have h3 := h.late_nonneg.2
  unfold fullStr
  split_ifs <;> positivity

omit [NeZero q] in
/-- The strength and the shift at a centre do not depend on the field of its tile. -/
private theorem pointBound_field_free (s : TileScale) (τ : ℝ) {t : Tile 100 q} {n : ℕ} (b : Bool)
    (θ : ℝ) (ω : FullSample t n) (X : TileField (100 * q)) :
    fullStr s τ b θ (((ω.1.1, ω.1.2.1, X), ω.2) : FullSample t n) = fullStr s τ b θ ω ∧
      fullShift b θ (((ω.1.1, ω.1.2.1, X), ω.2) : FullSample t n) = fullShift b θ ω := by
  constructor
  · simp only [fullStr]
  · simp only [fullShift]

/-- The choice of the threshold in the aperture of a weak probe. -/
private theorem pointBound_aperture_numbers {C CN : ℝ} (hC : 0 < C) (hCN : 1 ≤ CN) :
    ∃ k₀ : ℝ, 1 ≤ k₀ ∧ ∀ k N : ℝ, k₀ ≤ k → Real.exp (CN * k) ≤ N → N ≤ 2 * Real.exp (CN * k) →
      4 * (C * k ^ C * N ^ (-2 : ℝ) + Real.exp (-((CN + 2) * k))) ≤ N ^ (-1 : ℝ) := by
  obtain ⟨k₁, hk₁, h1⟩ := pointBound_terminal_numbers (8 * C) 1
  refine ⟨max k₁ 8, hk₁.trans (le_max_left _ _), fun k N hk hN hN2 => ?_⟩
  have hk8 : 8 ≤ k := (le_max_right _ _).trans hk
  have h2 := (h1 k ((le_max_left _ _).trans hk)).1
  have hN0 : 0 < N := (Real.exp_pos _).trans_le hN
  have h3 : 8 * (C * k ^ C) ≤ N := by
    have e1 : k ^ C ≤ k ^ (8 * C) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have e2 : Real.exp k ≤ Real.exp (CN * k) := Real.exp_le_exp.2 (by nlinarith)
    have e3 : 8 * C * k ^ C ≤ 8 * C * k ^ (8 * C) := mul_le_mul_of_nonneg_left e1 (by positivity)
    linarith
  have h4 : N ^ (-2 : ℝ) = N⁻¹ * N⁻¹ := by
    rw [Real.rpow_neg hN0.le, ← mul_inv, ← sq]; norm_num
  have h5 : Real.exp (-((CN + 2) * k)) ≤ N⁻¹ / 8 := by
    have e1 : (16 : ℝ) ≤ Real.exp (2 * k) := by linarith [Real.add_one_le_exp (2 * k)]
    have e2 : Real.exp (-((CN + 2) * k)) * (Real.exp (CN * k) * Real.exp (2 * k)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]; ring
    have e3 : 8 * N ≤ Real.exp (CN * k) * Real.exp (2 * k) := by
      nlinarith [Real.exp_pos (CN * k)]
    rw [le_div_iff₀ (by norm_num), ← one_div, le_div_iff₀ hN0]
    nlinarith [mul_le_mul_of_nonneg_left e3 (Real.exp_pos (-((CN + 2) * k))).le]
  have h6 : C * k ^ C * (N⁻¹ * N⁻¹) ≤ N⁻¹ / 8 := by
    have e1 : N⁻¹ * N = 1 := inv_mul_cancel₀ hN0.ne'
    have e2 : 0 < N⁻¹ := inv_pos.2 hN0
    have e3 := mul_le_mul_of_nonneg_right h3 (mul_pos e2 e2).le
    have e4 : N * (N⁻¹ * N⁻¹) = N⁻¹ := by field_simp
    linarith
  rw [h4, Real.rpow_neg_one]
  linarith

end Aperture

/-- The aperture of a probe of strength `N⁻²` whose square of radius four units meets no core, with
a second probe at distance at least two units allowed (§65.3), for every mask and all times. -/
theorem aperture_unit {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (A CN : ℝ) (hA : 1 ≤ A) (hCN : 1 ≤ CN) :
    ∃ k₀ : ℝ, ∀ k a u : ℝ, k₀ ≤ k → 0 < a → a ≤ 1 → Real.log (1 / a) ≤ A * k → |u| ≤ A * k →
    ∀ (q m n : ℕ) [NeZero q] [NeZero m] (s : TileScale) (Astar τ : ℝ) (t : Tile 100 q)
      (ν : Measure ℝ), q = ⌈1 / a⌉₊ → s.M = (a ^ 2)⁻¹ → s.E = meshEnergy a u → s.rc ≤ 8 * q →
      0 < Astar → 0 ≤ τ → τ ≤ 1 → t.IsTileLaw s → IsProbabilityMeasure ν → (∀ᵐ y ∂ν, |y| ≤ s.R) →
      Real.exp (CN * k) ≤ (100 * m : ℕ) → ((100 * m : ℕ) : ℝ) ≤ 2 * Real.exp (CN * k) →
    ∀ (i j : Site (100 * m * q)), 2 ≤ unitDist i j →
      tilePos 100 q m i ∉ tileSquare 100 q (s.rc + 4 * q) →
      tilePos 100 q m j ∉ tileSquare 100 q (s.rc + 4 * q) →
    ∀ F : Finset (Site (100 * m * q)), F ⊆ {i, j} → ∀ x ∈ F, ∀ (Q : Finset (Site m))
      (θ : Site m → ℝ),
      ∫ ω, scatAlpha (maskState s τ t (probeStr (((100 * m : ℕ) : ℝ) ^ (-2 : ℝ)) F) Q θ ω) x
        ∂fullLaw χ s Astar τ t ν m n ≤ ((100 * m : ℕ) : ℝ) ^ (-1 : ℝ) := by
  classical
  obtain ⟨C, k₀, hC, hLP⟩ := local_poisson A (CN + 2) hA
  obtain ⟨k₁, hk₁, hnum⟩ := pointBound_aperture_numbers hC hCN
  refine ⟨max k₀ k₁, fun k a u hk ha ha1 hlog hu q m n _ _ s Astar τ t ν hq hM hE hrc _ hτ hτ1 h hν
    hR hN1 hN2 i j hij hi hj F hF x hxF Q θ => ?_⟩
  have hkk : k₀ ≤ k := (le_max_left _ _).trans hk
  have hk1 : k₁ ≤ k := (le_max_right _ _).trans hk
  have hk0 : 0 < k := by linarith
  have hq0 : 0 < q := Nat.pos_of_neZero q
  have hγt : IsProbabilityMeasure (tileGauss (100 * q)) := by unfold tileGauss; infer_instance
  have hγl : IsProbabilityMeasure (Anderson2D.noiseLaw (100 * m * q)) := by
    unfold Anderson2D.noiseLaw; infer_instance
  have hl := Tile.law_isProbability h hν hR
  have hfl : IsProbabilityMeasure (fullLaw χ s Astar τ t ν m n) := by
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    have := fun b => masked_shift_prob hχ Astar b
    unfold fullLaw fullTile; infer_instance
  refine le_trans ?_ (hnum k _ hk1 hN1 hN2)
  set γ : ℝ := ((100 * m : ℕ) : ℝ) ^ (-2 : ℝ) with hγ
  have hγ0 : 0 ≤ γ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hγ1 : γ ≤ 1 := by
    refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (by norm_num)
    exact (Real.one_le_exp (by positivity)).trans hN1
  -- the probe and its unit square
  have hij' : ¬ Anderson2D.torusDist i j ≤ q := fun hd => by
    have h1 : unitDist i j = (Anderson2D.torusDist i j : ℝ) / q := rfl
    rw [h1, le_div_iff₀ (by exact_mod_cast hq0)] at hij
    have h2 : (Anderson2D.torusDist i j : ℝ) ≤ q := by exact_mod_cast hd
    have h3 : (0 : ℝ) < q := by exact_mod_cast hq0
    linarith
  have hmem : ∀ z ∈ F, z = i ∨ z = j := fun z hz => by simpa using hF hz
  have hx : tilePos 100 q m x ∉ tileSquare 100 q (s.rc + 4 * q) := by
    rcases hmem x hxF with rfl | rfl <;> assumption
  have hoff := fun z (hz : Anderson2D.torusDist x z ≤ q) => pointBound_off hrc hx hz
  have hctr : ∀ z, Anderson2D.torusDist x z ≤ q → tilePos 100 q m z ≠ tileCtr 100 q :=
    fun z hz h' => hoff z hz (by rw [h']; exact pointBound_ctr_mem _)
  have hother : ∀ z, z ≠ x → Anderson2D.torusDist x z ≤ q → z ∉ F := fun z hzx hd hz => by
    rcases hmem x hxF with rfl | rfl <;> rcases hmem z hz with rfl | rfl
    · exact hzx rfl
    · exact hij' hd
    · exact hij' (by rw [pointBound_comm]; exact hd)
    · exact hzx rfl
  -- the state in terms of its potential and strengths
  set V : (Site m → FullSample t n) → Site (100 * m * q) → ℝ := fun ω =>
    gluePot 100 q m s.M (fun c => (ω c).1.2.2) +
      atCentres 100 q m fun c => fullShift (decide (c ∈ Q)) (θ c) (ω c) with hV
  set D : (Site m → FullSample t n) → Site (100 * m * q) → ℝ := fun ω =>
    atCentres 100 q m (fun c => fullStr s τ (decide (c ∈ Q)) (θ c) (ω c)) + probeStr γ F with hD
  have hD0 : ∀ ω z, 0 ≤ D ω z := fun ω z => by
    simp only [hD, Pi.add_apply]
    refine add_nonneg ?_ ?_
    · unfold atCentres
      split_ifs
      · exact pointBound_fullStr h hτ hτ1 _ _ _
      · exact le_rfl
    · unfold probeStr
      split_ifs
      · exact hγ0
      · exact le_rfl
  have hDx : ∀ ω, D ω x = γ := fun ω => by
    simp only [hD, Pi.add_apply]
    rw [pointBound_at_off _ (hctr x (by rw [pointBound_self]; exact Nat.zero_le _)), zero_add,
      probeStr, ite_eq_left hxF]
  have hDz : ∀ ω z, z ≠ x → Anderson2D.torusDist x z ≤ q → D ω z = 0 := fun ω z hzx hd => by
    simp only [hD, Pi.add_apply]
    rw [pointBound_at_off _ (hctr z hd), zero_add, probeStr, ite_eq_right (hother z hzx hd)]
  set f : (Site m → FullSample t n) → ℝ := fun ω => D ω x *
    (scatResolvent (torusHam (100 * m * q) (V ω)) (D ω) s.E 0 x x).im with hf
  have hαf : ∀ ω, scatAlpha (maskState s τ t (probeStr γ F) Q θ ω) x = 4 * f ω := fun ω =>
    pointBound_alpha (pointBound_symm (V ω)) (hD0 ω) s.E x
  simp only [hαf]
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  by_cases hfi : Integrable f (fullLaw χ s Astar τ t ν m n)
  swap
  · rw [integral_undef hfi]
    have : 0 ≤ k ^ C := Real.rpow_nonneg hk0.le _
    positivity
  -- the field near the probe is drawn again
  set U : Site m → Fin (100 * q) × Fin (100 * q) → Prop := fun c p =>
    Anderson2D.torusDist x ((pointBound_site m q).symm (c, p)) ≤ q with hU
  have hred := pointBound_full_redraw (m := m) hχ h hν hR Astar τ n U fun c p hp => by
    have h1 := hoff _ hp
    rwa [(pointBound_site_symm c p).2] at h1
  set R : (Site m → FullSample t n) × (Site m → TileField (100 * q)) → Site m → FullSample t n :=
    fun p c => ((((p.1 c).1.1, (p.1 c).1.2.1, fun i => if U c i then p.2 c i else
      (p.1 c).1.2.2 i), (p.1 c).2) : FullSample t n) with hRd
  have hfR : Integrable (fun p => f (R p)) ((fullLaw χ s Astar τ t ν m n).prod
      (Measure.pi fun _ => tileGauss (100 * q))) := hred.integrable_comp_of_integrable hfi
  have hstep : ∫ ω, f ω ∂fullLaw χ s Astar τ t ν m n = ∫ ω, ∫ G, f (R (ω, G))
      ∂(Measure.pi fun _ : Site m => tileGauss (100 * q)) ∂fullLaw χ s Astar τ t ν m n := by
    rw [← integral_prod _ hfR]
    have h1 := hred.map_eq
    have h2 : AEStronglyMeasurable f (Measure.map R ((fullLaw χ s Astar τ t ν m n).prod
        (Measure.pi fun _ => tileGauss (100 * q)))) := by
      rw [h1]; exact hfi.aestronglyMeasurable
    rw [← integral_map hred.measurable.aemeasurable h2, h1]
  rw [hstep]
  have hin : ∀ ω, ∫ G, f (R (ω, G)) ∂(Measure.pi fun _ : Site m => tileGauss (100 * q)) ≤
      C * k ^ C * γ + Real.exp (-((CN + 2) * k)) := fun ω => by
    set H : (Site (100 * m * q) → ℝ) → ℝ := fun g => D ω x * (scatResolvent
      (torusHam (100 * m * q) fun z => (if Anderson2D.torusDist x z ≤ q then a * g z else V ω z) +
        if z = x then 0 else 0) (D ω) s.E 0 x x).im with hH
    have hHm : Measurable H := measurable_const.mul (Complex.measurable_im.comp
      (pointBound_meas_res (D := fun _ => D ω) (fun z => by split_ifs <;> fun_prop)
        (fun _ => measurable_const) s.E x x))
    have hfH : ∀ G, f (R (ω, G)) =
        H fun z => G (tileOf 100 q m z) (tilePos 100 q m z) := fun G => by
      have e1 : D (R (ω, G)) = D ω := by
        simp only [hD, hRd, (pointBound_field_free _ _ _ _ _ _).1]
      have e2 : V (R (ω, G)) = fun z => (if Anderson2D.torusDist x z ≤ q then
          a * G (tileOf 100 q m z) (tilePos 100 q m z) else V ω z) + if z = x then 0 else 0 := by
        funext z
        have e3 : (if z = x then (0 : ℝ) else 0) = 0 := ite_self 0
        have e4 : U (tileOf 100 q m z) (tilePos 100 q m z) ↔ Anderson2D.torusDist x z ≤ q := by
          simp only [hU]
          rw [pointBound_eq_site rfl]
        rw [e3, add_zero]
        by_cases hz : Anderson2D.torusDist x z ≤ q
        · rw [ite_eq_left hz]
          simp only [hV, Pi.add_apply]
          rw [pointBound_at_off _ (hctr z hz), add_zero, gluePot, pointBound_sqrt ha hM]
          simp only [hRd]
          rw [ite_eq_left (e4.2 hz)]
        · rw [ite_eq_right hz]
          simp only [hV, Pi.add_apply, gluePot, hRd, (pointBound_field_free s τ _ _ _ _).2]
          rw [ite_eq_right fun h' => hz (e4.1 h')]
      simp only [hf, hH, e1, e2]
    simp only [hfH]
    have h1 := pointBound_noise (m := m) (q := q)
    rw [← integral_map (φ := fun (G : Site m → TileField (100 * q)) (z : Site (100 * m * q)) =>
      G (tileOf 100 q m z) (tilePos 100 q m z)) h1.measurable.aemeasurable
      hHm.aestronglyMeasurable, h1.map_eq]
    have h2 := hLP k a u hkk ha ha1 hlog hu (100 * m * q) x (V ω) (D ω) 0 (by
        rw [← hq]
        have := Nat.pos_of_neZero m
        nlinarith) (by rw [abs_zero]; exact Real.rpow_nonneg hk0.le _) (hD0 ω)
      (by rw [hDx]; exact hγ1) (by rw [← hq]; exact hDz ω)
    rw [← hq, ← hE, hDx] at h2
    simp only [hH, hDx]
    exact h2
  refine (integral_mono hfR.integral_prod_left (integrable_const _) hin).trans ?_
  simp

end AndersonEdge
