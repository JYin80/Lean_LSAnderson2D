module

public import Anderson2D.Statement.Plane
public import Anderson2D.Statement.Fractional
public import Anderson2D.Spectral.Measurable
public import Anderson2D.Count.LargeState
public import Anderson2D.Count.Fraction
public import Anderson2D.Count.SmallState
public import Anderson2D.Native.Interval1
public import Anderson2D.PathWarm.Defs
public import Anderson2D.Spectral.Schur

/-!
# Averaging over one potential

The spectral averaging bound (3.1) [sp:torus] on tori, §3 [sec:spectral].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal
open Anderson2D.Native Anderson2D.Sharp Anderson2D.Flow Anderson2D.Spatial Anderson2D.Boundary

noncomputable section

namespace Anderson2D

variable {l : ℕ} [NeZero l]

/-- The part of the variation carried by the states with `|ψ(y)| ≤ |ψ(x)|`. -/
def averagingHalf (M : ℝ) (J : Set ℝ) (x y : Site l) (ω : Site l → ℝ) : ℝ := by
  classical
  exact ∑ j : Site l, if (hamiltonian_isHermitian M ω).eigenvalues j ∈ J ∧
      ‖((hamiltonian_isHermitian M ω).eigenvectorUnitary : Matrix (Site l) (Site l) ℂ) y j‖ ≤
        ‖((hamiltonian_isHermitian M ω).eigenvectorUnitary : Matrix (Site l) (Site l) ℂ) x j‖
    then ‖atomEntry ((hamiltonian_isHermitian M ω).eigenvectorUnitary :
      Matrix (Site l) (Site l) ℂ) x y j‖ else 0

/-! ### Measurability -/

/-- The pencil `H - v` is continuous in the potential and the energy. -/
private theorem averaging_continuous_pencil (M : ℝ) :
    Continuous fun p : (Site l → ℝ) × ℝ => pencil M p.2 p.1 := by
  refine continuous_matrix fun i j => ?_
  simp only [pencil, hamiltonian, Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply,
    Matrix.smul_apply]
  split_ifs <;> fun_prop

/-- Joint measurability of `(ω, v) ↦ |G_yx(v)|^{1/2}`. -/
theorem averaging_measurable_greenHalf (M : ℝ) (x y : Site l) :
    Measurable fun p : (Site l → ℝ) × ℝ => greenHalf M p.2 x y p.1 := by
  have hP := averaging_continuous_pencil (l := l) M
  have hdet : Measurable fun p : (Site l → ℝ) × ℝ => (pencil M p.2 p.1).det :=
    hP.matrix_det.measurable
  have hadj : Measurable fun p : (Site l → ℝ) × ℝ => (pencil M p.2 p.1).adjugate y x :=
    (hP.matrix_adjugate.matrix_elem _ _).measurable
  unfold greenHalf
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact ((hdet.inv.mul hadj).norm).sqrt

open Classical in
/-- The sum of `|P_e(y,x)|` over the states of a frame with `e ∈ J` and `|ψ(y)| ≤ |ψ(x)|`. -/
def averaging_frame (J : Set ℝ) (x y : Site l)
    (p : (Site l → ℝ) × Matrix (Site l) (Site l) ℂ) : ℝ :=
  ∑ j : Site l, if p.1 j ∈ J ∧ ‖p.2 y j‖ ≤ ‖p.2 x j‖ then ‖atomEntry p.2 x y j‖ else 0

/-- `averagingHalf` is the restricted sum of the eigenframe chosen by Mathlib. -/
private theorem averagingHalf_eq (M : ℝ) (J : Set ℝ) (x y : Site l) (ω : Site l → ℝ) :
    averagingHalf M J x y ω = averaging_frame J x y ((hamiltonian_isHermitian M ω).eigenvalues,
      ((hamiltonian_isHermitian M ω).eigenvectorUnitary : Matrix (Site l) (Site l) ℂ)) := rfl

/-- The restricted sum does not depend on the simple frame. -/
private theorem averaging_frame_eq {M : ℝ} {J : Set ℝ} {ω v v' : Site l → ℝ}
    {U U' : Matrix (Site l) (Site l) ℂ} (h : simpleFrame M ω v U) (h' : simpleFrame M ω v' U')
    (x y : Site l) : averaging_frame J x y (v', U') = averaging_frame J x y (v, U) := by
  classical
  obtain ⟨σ, hσ⟩ := simpleFrame_unique h h'
  simp only [averaging_frame]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans (Equiv.sum_comp σ fun k =>
    if v k ∈ J ∧ ‖U y k‖ ≤ ‖U x k‖ then ‖atomEntry U x y k‖ else 0)
  obtain ⟨hv, c, hc, hU⟩ := hσ j
  simp only [hv, atomEntry, hU, norm_mul, norm_star, hc, one_mul]

/-- The part of the variation carried by these states is measurable in the sample. -/
theorem averagingHalf_aemeasurable {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    (x y : Site l) : AEMeasurable (averagingHalf M J x y) (noiseLaw l) := by
  classical
  have hF : Measurable (averaging_frame (l := l) J x y) := by
    refine Finset.measurable_sum _ fun j _ => Measurable.ite
      ((((measurable_pi_apply j).comp measurable_fst) hJ).inter
        (measurableSet_le measurable_snd.eval_matrix.norm measurable_snd.eval_matrix.norm))
      ?_ measurable_const
    exact (measurable_snd.eval_matrix.mul
      (continuous_star.measurable.comp measurable_snd.eval_matrix)).norm
  let κ : (Site l → ℝ) × (Site l × Site l → ℂ) → (Site l → ℝ) × Matrix (Site l) (Site l) ℂ :=
    fun y => (y.1, Matrix.of fun i j => y.2 (i, j))
  have hκ : Measurable κ :=
    measurable_fst.prodMk (Measurable.of_eval_matrix _ fun i j =>
      (measurable_pi_apply (i, j)).comp measurable_snd)
  have hframe : ∀ ω, MvPolynomial.eval ω (simple_discriminant l M) ≠ 0 →
      simpleFrame M ω (hamiltonian_isHermitian M ω).eigenvalues
        ((hamiltonian_isHermitian M ω).eigenvectorUnitary : Matrix (Site l) (Site l) ℂ) :=
    fun ω hω => ⟨(simple_discriminant_eval_ne_zero_iff M ω).1 hω,
      simple_frame_of_injective (hamiltonian_isHermitian M ω)⟩
  refine (aestronglyMeasurable_of_measurableSet_graph
    (R := {p : (Site l → ℝ) × ((Site l → ℝ) × (Site l × Site l → ℂ)) |
      simpleFrame M p.1 (κ p.2).1 (κ p.2).2})
    (G := {ω | MvPolynomial.eval ω (simple_discriminant l M) ≠ 0})
    (F := averaging_frame J x y ∘ κ)
    ((measurableSet_simpleFrame M).preimage (measurable_fst.prodMk (hκ.comp measurable_snd)))
    (isOpen_ne.preimage (MvPolynomial.continuous_eval _)).measurableSet (hF.comp hκ)
    (mvPolynomial_ae_eval_ne_zero (simple_discriminant_ne_zero hM)) (fun ω hω => ?_)
    (fun ω hω p hp => ?_)).aemeasurable
  · exact ⟨((hamiltonian_isHermitian M ω).eigenvalues, fun p =>
      ((hamiltonian_isHermitian M ω).eigenvectorUnitary : Matrix (Site l) (Site l) ℂ) p.1 p.2),
      hframe ω hω⟩
  · exact (averagingHalf_eq M J x y ω).trans (averaging_frame_eq hp (hframe ω hω) x y)

/-! ### Resampling one potential -/

/-- Replacing the potential at `x` by an independent one preserves the law. -/
private theorem averaging_measurePreserving_update (x : Site l) :
    MeasurePreserving (fun p : (Site l → ℝ) × ℝ => Function.update p.1 x p.2)
      ((noiseLaw l).prod (gaussianReal 0 1)) (noiseLaw l) := by
  have : IsProbabilityMeasure (noiseLaw l) := noiseLaw_isProbabilityMeasure
  have hm : Measurable fun p : (Site l → ℝ) × ℝ => Function.update p.1 x p.2 :=
    measurable_update'
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  have hF : Measurable (s.indicator (1 : (Site l → ℝ) → ℝ≥0∞)) := measurable_one.indicator hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs, lintegral_map hF hm]
  refine (lintegral_prod _ (hF.comp hm).aemeasurable).trans ?_
  set F := s.indicator (1 : (Site l → ℝ) → ℝ≥0∞) with hFdef
  set G : (Site l → ℝ) → ℝ≥0∞ := fun ω =>
    ∫⁻ g, F (Function.update ω x g) ∂gaussianReal 0 1 with hG
  have hGm : Measurable G := (hF.comp hm).lintegral_prod_right'
  have hGu : ∀ ω g, G (Function.update ω x g) = G ω := fun ω g => by
    simp only [hG, Function.update_idem]
  change ∫⁻ ω, G ω ∂noiseLaw l = ∫⁻ ω, F ω ∂noiseLaw l
  unfold noiseLaw
  rw [lintegral_eq_lmarginal_univ (0 : Site l → ℝ),
    lintegral_eq_lmarginal_univ (0 : Site l → ℝ), ← Finset.insert_erase (Finset.mem_univ x),
    lmarginal_insert' F hF (Finset.notMem_erase _ _),
    lmarginal_insert' G hGm (Finset.notMem_erase _ _)]
  simp only [hGu, lintegral_const, measure_univ, mul_one]
  rfl

/-- The mean of an a.e. measurable statistic is the mean of its average over one potential. -/
private theorem averaging_lintegral_update (x : Site l) {F : (Site l → ℝ) → ℝ≥0∞}
    (hF : AEMeasurable F (noiseLaw l)) :
    ∫⁻ ω, ∫⁻ s, F (Function.update ω x s) ∂gaussianReal 0 1 ∂noiseLaw l =
      ∫⁻ ω, F ω ∂noiseLaw l := by
  have hmp := averaging_measurePreserving_update x
  rw [← hmp.map_eq] at hF
  conv_rhs => rw [← hmp.map_eq]
  rw [lintegral_map' hF hmp.aemeasurable]
  exact (lintegral_prod _ (hF.comp_aemeasurable hmp.aemeasurable)).symm

/-! ### The scalar inequality -/

/-- The Gaussian density at `K` is at most the Gaussian mean of `|s - K|^{-1/2}`. -/
private theorem averaging_gaussianPDF_le (K : ℝ) :
    gaussianPDF 0 1 K ≤ ∫⁻ s, ENNReal.ofReal (Real.sqrt |s - K|)⁻¹ ∂gaussianReal 0 1 := by
  set c : ℝ := (Real.sqrt (2 * Real.pi * (1 : NNReal)))⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have hpdf : ∀ s, gaussianPDFReal 0 1 s = c * Real.exp (-s ^ 2 / 2) := by
    intro s
    simp [gaussianPDFReal, hc]
  set B : ℝ := c * Real.exp (-1 / 2) * (Real.sqrt (1 + |K|))⁻¹ with hB
  have hB0 : 0 ≤ B := by positivity
  have hlow : ENNReal.ofReal (2 * B) ≤
      ∫⁻ s, ENNReal.ofReal (Real.sqrt |s - K|)⁻¹ ∂gaussianReal 0 1 := by
    have hm : Measurable fun s : ℝ => ENNReal.ofReal (Real.sqrt |s - K|)⁻¹ := by fun_prop
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hm]
    calc ENNReal.ofReal (2 * B) = ∫⁻ _ in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal B := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hB0]
          congr 1
          ring
      _ ≤ ∫⁻ s in Set.Icc (-1 : ℝ) 1,
            (gaussianPDF 0 1 * fun s => ENNReal.ofReal (Real.sqrt |s - K|)⁻¹) s := by
          refine lintegral_mono_ae ?_
          have hne : ∀ᵐ s ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)), s ≠ K :=
            ae_restrict_of_ae (Measure.ae_ne volume K)
          filter_upwards [hne, ae_restrict_mem measurableSet_Icc] with s hs hI
          rw [Pi.mul_apply, gaussianPDF, hpdf, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : |s - K| ≤ 1 + |K| :=
            (abs_sub s K).trans (add_le_add (abs_le.2 hI) le_rfl)
          have h2 : 0 < Real.sqrt |s - K| := Real.sqrt_pos.2 (abs_pos.2 (sub_ne_zero.2 hs))
          have h3 : s ^ 2 ≤ 1 := by nlinarith [hI.1, hI.2]
          refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hc0)
            (inv_anti₀ h2 (Real.sqrt_le_sqrt h1)) (by positivity) (by positivity)
      _ ≤ _ := setLIntegral_le_lintegral _ _
  refine le_trans ?_ hlow
  rw [gaussianPDF, hpdf]
  refine ENNReal.ofReal_le_ofReal ?_
  have hK0 := abs_nonneg K
  have hs0 : 0 < Real.sqrt (1 + |K|) := Real.sqrt_pos.2 (by linarith)
  have hs1 : Real.sqrt (1 + |K|) ≤ Real.exp (|K| / 2) := by
    rw [Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    have := Real.add_one_le_exp |K|
    calc 1 + |K| ≤ Real.exp |K| := by linarith
      _ = _ := by congr 1; push_cast; ring
  have hexp : Real.exp (5 / 8) ≤ 2 := by
    rw [← Real.le_log_iff_exp_le two_pos]
    linarith [Real.log_two_gt_d9]
  have hmain : Real.exp (-K ^ 2 / 2) * Real.sqrt (1 + |K|) ≤ 2 * Real.exp (-1 / 2) := by
    calc Real.exp (-K ^ 2 / 2) * Real.sqrt (1 + |K|)
        ≤ Real.exp (-K ^ 2 / 2) * Real.exp (|K| / 2) :=
          mul_le_mul_of_nonneg_left hs1 (Real.exp_pos _).le
      _ = Real.exp (-K ^ 2 / 2 + |K| / 2) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (5 / 8 + -1 / 2) := by
          refine Real.exp_le_exp.2 ?_
          nlinarith [sq_nonneg (|K| - 1 / 2), sq_abs K]
      _ = Real.exp (5 / 8) * Real.exp (-1 / 2) := by rw [← Real.exp_add]
      _ ≤ _ := mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
  have h4 : Real.exp (-K ^ 2 / 2) ≤ 2 * Real.exp (-1 / 2) * (Real.sqrt (1 + |K|))⁻¹ := by
    rwa [← div_eq_mul_inv, le_div_iff₀ hs0]
  calc c * Real.exp (-K ^ 2 / 2)
      ≤ c * (2 * Real.exp (-1 / 2) * (Real.sqrt (1 + |K|))⁻¹) :=
        mul_le_mul_of_nonneg_left h4 hc0
    _ = 2 * B := by rw [hB]; ring

/-! ### The deleted spectrum -/

/-- The deleted spectrum at `x` is finite. -/
private theorem averaging_deleted_finite (M : ℝ) (x : Site l) (ω : Site l → ℝ) :
    {v : ℝ | (pencil M v ω).adjugate x x = 0}.Finite := by
  set H := hamiltonian M ω with hH
  set Q : Matrix (Site l) (Site l) (Polynomial ℂ) :=
    H.map Polynomial.C - (Polynomial.X : Polynomial ℂ) • 1 with hQ
  have hev : ∀ v : ℂ, (Q.adjugate x x).eval v = (H - v • 1).adjugate x x := by
    intro v
    have h := (Polynomial.evalRingHom v).map_adjugate Q
    have hQv : (Polynomial.evalRingHom v).mapMatrix Q = H - v • 1 := by
      ext i j
      simp [hQ, Matrix.one_apply]
      split_ifs <;> simp
    rw [hQv] at h
    exact congrFun (congrFun h x) x
  have hne : Q.adjugate x x ≠ 0 := by
    intro h0
    have hzero : ∀ t : ℝ, t ≠ 0 → (((t : ℂ) • H - 1).adjugate x x) = 0 := by
      intro t ht
      have hs : (t : ℂ) • H - 1 = (t : ℂ) • (H - ((t : ℂ)⁻¹) • 1) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ (by exact_mod_cast ht), one_smul]
      rw [hs, Matrix.adjugate_smul, Matrix.smul_apply, ← hev, h0]
      simp
    have hcont : Continuous fun t : ℝ => ((t : ℂ) • H - 1).adjugate x x :=
      ((Complex.continuous_ofReal.smul continuous_const).sub
        continuous_const).matrix_adjugate.matrix_elem x x
    have hall : (fun t : ℝ => ((t : ℂ) • H - 1).adjugate x x) = fun _ => 0 :=
      hcont.ext_on (dense_compl_singleton (0 : ℝ)) continuous_const fun t ht => hzero t ht
    have h1 := congrFun hall 0
    have h2 : ((0 : ℝ) : ℂ) • H - 1 = (-1 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) := by simp
    simp only [h2, Matrix.adjugate_smul, Matrix.adjugate_one] at h1
    simp at h1
  refine ((Polynomial.finite_setOfPred_isRoot hne).preimage
    Complex.ofReal_injective.injOn).subset fun v hv => ?_
  change (Q.adjugate x x).eval (v : ℂ) = 0
  rw [hev]
  exact hv

/-! ### The average over one potential -/

/-- The energies `v ∈ J` off the deleted spectrum at `x` with `|T_y(v)| ≤ 1`, the domain of the
one-site average before (3.1) [sp:torus]. -/
def averaging_set (M : ℝ) (J : Set ℝ) (x y : Site l) (ω : Site l → ℝ) : Set ℝ :=
  {v | v ∈ J ∧ (pencil M v ω).adjugate x x ≠ 0 ∧ ‖schurVec M x ω v y‖ ≤ 1}

/-- `‖T(v)‖²` of §3 [sec:spectral], the derivative of `k_x` off the deleted spectrum. -/
def averaging_norm (M : ℝ) (x : Site l) (ω : Site l → ℝ) (v : ℝ) : ℝ :=
  ∑ y, ‖schurVec M x ω v y‖ ^ 2

/-- `‖T‖² ≥ 1` off the deleted spectrum. -/
private theorem averaging_norm_ge {M v : ℝ} {x : Site l} {ω : Site l → ℝ}
    (hd : (pencil M v ω).adjugate x x ≠ 0) : 1 ≤ averaging_norm M x ω v := by
  have h1 : schurVec M x ω v x = 1 := div_self hd
  calc (1 : ℝ) = ‖schurVec M x ω v x‖ ^ 2 := by simp [h1]
    _ ≤ _ := Finset.single_le_sum (f := fun y => ‖schurVec M x ω v y‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ x)

/-- The Schur vector is measurable in the energy. -/
private theorem averaging_measurable_schurVec (M : ℝ) (x : Site l) (ω : Site l → ℝ) (y : Site l) :
    Measurable fun v => schurVec M x ω v y := by
  have hP : Continuous fun v : ℝ => pencil M v ω :=
    (averaging_continuous_pencil M).comp (by fun_prop : Continuous fun v : ℝ => (ω, v))
  exact (hP.matrix_adjugate.matrix_elem y x).measurable.div
    (hP.matrix_adjugate.matrix_elem x x).measurable

/-- The energies counted by the one-site average form a Borel set. -/
private theorem averaging_measurableSet {M : ℝ} {J : Set ℝ} (hJ : MeasurableSet J) (x y : Site l)
    (ω : Site l → ℝ) : MeasurableSet (averaging_set M J x y ω) := by
  have hP : Continuous fun v : ℝ => pencil M v ω :=
    (averaging_continuous_pencil M).comp (by fun_prop : Continuous fun v : ℝ => (ω, v))
  exact hJ.inter (((isOpen_ne.preimage (hP.matrix_adjugate.matrix_elem x x)).measurableSet).inter
    (measurableSet_le (averaging_measurable_schurVec M x ω y).norm measurable_const))

/-- `k_x` is injective on energies with no point of the deleted spectrum between them. -/
private theorem averaging_injOn {M : ℝ} (hM : 0 < M) {x : Site l} {ω : Site l → ℝ} {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ v ∈ Set.Icc a b, (pencil M v ω).adjugate x x ≠ 0) :
    Set.InjOn (fun v => Real.sqrt M * schurRoot M x ω v) S := by
  have hlt : ∀ a ∈ S, ∀ b ∈ S, a < b → schurRoot M x ω a < schurRoot M x ω b := by
    intro a ha b hb hab
    have hder := fun v (hv : v ∈ Set.Icc a b) => schurRoot_hasDerivAt M x ω v (hS a ha b hb v hv)
    refine strictMonoOn_of_deriv_pos (convex_Icc a b)
      (fun v hv => (hder v hv).continuousAt.continuousWithinAt) (fun v hv => ?_)
      (Set.left_mem_Icc.2 hab.le) (Set.right_mem_Icc.2 hab.le) hab
    have hv' := interior_subset hv
    rw [(hder v hv').deriv]
    exact zero_lt_one.trans_le (averaging_norm_ge (hS a ha b hb v hv'))
  intro a ha b hb hab
  have hab' : schurRoot M x ω a = schurRoot M x ω b :=
    mul_left_cancel₀ (Real.sqrt_pos.2 hM).ne' hab
  rcases lt_trichotomy a b with h | h | h
  · exact absurd hab' (hlt a ha b hb h).ne
  · exact h
  · exact absurd hab' (hlt b hb a ha h).ne'

/-- Change of variables on one branch: the weight `1/k_x'` cancels the Jacobian. -/
private theorem averaging_branch {M : ℝ} (hM : 0 < M) {x y : Site l} {ω : Site l → ℝ} {S : Set ℝ}
    (hSm : MeasurableSet S) (hSd : ∀ v ∈ S, (pencil M v ω).adjugate x x ≠ 0)
    (hSi : Set.InjOn (fun v => Real.sqrt M * schurRoot M x ω v) S) :
    ∃ g : ℝ → ℝ≥0∞, Measurable g ∧
      (∀ v ∈ S, g (Real.sqrt M * schurRoot M x ω v) =
        ENNReal.ofReal (‖schurVec M x ω v y‖ / averaging_norm M x ω v)) ∧
      ∫⁻ s, g s ∂gaussianReal 0 1 = ∫⁻ v in S, ENNReal.ofReal (Real.sqrt M * ‖schurVec M x ω v y‖) *
        gaussianPDF 0 1 (Real.sqrt M * schurRoot M x ω v) := by
  set K : ℝ → ℝ := fun v => Real.sqrt M * schurRoot M x ω v with hK
  have hder : ∀ v ∈ S, HasDerivAt K (Real.sqrt M * averaging_norm M x ω v) v :=
    fun v hv => (schurRoot_hasDerivAt M x ω v (hSd v hv)).const_mul _
  have hemb : MeasurableEmbedding (S.domRestrict K) :=
    ContinuousOn.measurableEmbedding hSm
      (fun v hv => (hder v hv).continuousAt.continuousWithinAt) hSi
  have hN : Measurable (averaging_norm M x ω) :=
    Finset.measurable_sum _ fun z _ => (averaging_measurable_schurVec M x ω z).norm.pow_const 2
  set h : S → ℝ≥0∞ := fun v => ENNReal.ofReal (‖schurVec M x ω v y‖ / averaging_norm M x ω v)
    with hh
  have hhm : Measurable h :=
    (((averaging_measurable_schurVec M x ω y).norm.div hN).ennreal_ofReal).comp
      measurable_subtypeVal
  refine ⟨Function.extend (S.domRestrict K) h 0, hemb.measurable_extend hhm measurable_zero,
    fun v hv => hemb.injective.extend_apply h 0 ⟨v, hv⟩, ?_⟩
  have hgm : Measurable (Function.extend (S.domRestrict K) h 0) :=
    hemb.measurable_extend hhm measurable_zero
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hgm]
  have himg : MeasurableSet (K '' S) := by
    have := hemb.measurableSet_range
    rwa [Set.range_domRestrict] at this
  have hsupp : ∫⁻ s, (gaussianPDF 0 1 * Function.extend (S.domRestrict K) h 0) s =
      ∫⁻ s in K '' S, (gaussianPDF 0 1 * Function.extend (S.domRestrict K) h 0) s := by
    rw [← lintegral_indicator himg]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ K '' S
    · rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs, Pi.mul_apply, Function.extend_apply', Pi.zero_apply,
        mul_zero]
      rintro ⟨⟨v, hv⟩, rfl⟩
      exact hs ⟨v, hv, rfl⟩
  rw [hsupp, lintegral_image_eq_lintegral_abs_deriv_mul hSm
    (fun v hv => (hder v hv).hasDerivWithinAt) hSi]
  refine setLIntegral_congr_fun hSm fun v hv => ?_
  have hN1 := averaging_norm_ge (hSd v hv)
  have hN0 : 0 < averaging_norm M x ω v := zero_lt_one.trans_le hN1
  have hval : Function.extend (S.domRestrict K) h 0 (K v) = h ⟨v, hv⟩ :=
    hemb.injective.extend_apply h 0 ⟨v, hv⟩
  rw [Pi.mul_apply, hval, hh]
  rw [mul_left_comm, mul_comm (gaussianPDF 0 1 (K v)), ← ENNReal.ofReal_mul (abs_nonneg _),
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hN0.le)]
  congr 2
  field_simp

/-- The right side of the one-site bound at a fixed energy off the deleted spectrum. -/
private theorem averaging_green_ge {M : ℝ} (hM : 0 < M) {x y : Site l} {ω : Site l → ℝ} {v : ℝ}
    (hd : (pencil M v ω).adjugate x x ≠ 0) (hT : ‖schurVec M x ω v y‖ ≤ 1) :
    ENNReal.ofReal (Real.sqrt M * ‖schurVec M x ω v y‖) *
        gaussianPDF 0 1 (Real.sqrt M * schurRoot M x ω v) ≤
      ENNReal.ofReal (Real.sqrt (Real.sqrt M)) *
        ∫⁻ s, ENNReal.ofReal (greenHalf M v x y (Function.update ω x s)) ∂gaussianReal 0 1 := by
  set T := ‖schurVec M x ω v y‖ with hTdef
  set k := schurRoot M x ω v with hk
  have hT0 : 0 ≤ T := norm_nonneg _
  have hm0 : 0 < Real.sqrt M := Real.sqrt_pos.2 hM
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hgreen : ∀ᵐ s ∂gaussianReal 0 1,
      ENNReal.ofReal (greenHalf M v x y (Function.update ω x s)) =
        ENNReal.ofReal (Real.sqrt (T * Real.sqrt M)) *
          ENNReal.ofReal (Real.sqrt |s - Real.sqrt M * k|)⁻¹ := by
    filter_upwards [Measure.ae_ne (gaussianReal 0 1) (Real.sqrt M * k)] with s hs
    obtain ⟨hu1, hu2, hu3⟩ := schurVec_update M x ω v s
    have hd' : (pencil M v (Function.update ω x s)).adjugate x x ≠ 0 := by rwa [hu3]
    have hne : Function.update ω x s x / Real.sqrt M ≠
        schurRoot M x (Function.update ω x s) v := by
      rw [hu2 hd, Function.update_self, Ne, div_eq_iff hm0.ne']
      exact fun h => hs (by rw [h, mul_comm])
    have hG := (schurVec_green M x y (Function.update ω x s) v hd' hne).2
    rw [greenHalf, hG, hu1, hu2 hd, Function.update_self, norm_div, Complex.norm_real,
      Real.norm_eq_abs, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_inv,
      ← Real.sqrt_mul (by positivity)]
    congr 2
    have h1 : s / Real.sqrt M - schurRoot M x ω v = (s - Real.sqrt M * k) / Real.sqrt M := by
      rw [hk]
      field_simp
    rw [h1, abs_div, abs_of_pos hm0, div_div_eq_mul_div, div_eq_mul_inv]
  rw [lintegral_congr_ae hgreen, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (averaging_gaussianPDF_le _)
  rw [Real.sqrt_mul hT0, mul_left_comm, Real.mul_self_sqrt hm0.le, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hm0.le
  exact Real.le_sqrt_of_sq_le (by nlinarith)

/-- A counted state of the resampled Hamiltonian is a root in `averaging_set`. -/
private theorem averaging_state {M : ℝ} (hM : 0 < M) {J : Set ℝ} {x y j : Site l}
    {ω v : Site l → ℝ} {s : ℝ} {U : Matrix (Site l) (Site l) ℂ}
    (hU : simpleFrame M (Function.update ω x s) v U) (hj : v j ∈ J) (hle : ‖U y j‖ ≤ ‖U x j‖)
    (h0 : ‖atomEntry U x y j‖ ≠ 0) :
    v j ∈ averaging_set M J x y ω ∧ Real.sqrt M * schurRoot M x ω (v j) = s ∧
      ‖atomEntry U x y j‖ = ‖schurVec M x ω (v j) y‖ / averaging_norm M x ω (v j) := by
  have hm0 : 0 < Real.sqrt M := Real.sqrt_pos.2 hM
  have hx : U x j ≠ 0 := by
    intro h
    exact h0 (by simp [atomEntry, h])
  have hd' := schurVec_visible hU hx
  obtain ⟨hu1, hu2, hu3⟩ := schurVec_update M x ω (v j) s
  have hd : (pencil M (v j) ω).adjugate x x ≠ 0 := by rwa [hu3] at hd'
  obtain ⟨hroot, hy⟩ := schurVec_atom hU x y j hd'
  have hxx := (schurVec_atom hU x x j hd').2
  simp only [hu1] at hy hxx
  rw [hu2 hd, Function.update_self, div_eq_iff hm0.ne'] at hroot
  have hN0 : 0 < averaging_norm M x ω (v j) := zero_lt_one.trans_le (averaging_norm_ge hd)
  have hTx : schurVec M x ω (v j) x = 1 := div_self hd
  refine ⟨⟨hj, hd, ?_⟩, by rw [hroot, mul_comm], hy⟩
  have h1 : ‖atomEntry U x y j‖ ≤ ‖atomEntry U x x j‖ := by
    simp only [atomEntry, norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  rw [hy, hxx, hTx, norm_one] at h1
  exact (div_le_div_iff_of_pos_right hN0).1 h1

/-- The average over the potential at `x` before (3.1) [sp:torus]. -/
theorem averaging_oneSite_le {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    (x y : Site l) :
    ∀ᵐ ω ∂noiseLaw l,
      ∫⁻ s, ENNReal.ofReal (averagingHalf M J x y (Function.update ω x s)) ∂gaussianReal 0 1 ≤
        ENNReal.ofReal (Real.sqrt (Real.sqrt M)) *
          ∫⁻ v in J, ∫⁻ s, ENNReal.ofReal (greenHalf M v x y (Function.update ω x s))
            ∂gaussianReal 0 1 := by
  classical
  have : IsProbabilityMeasure (noiseLaw l) := noiseLaw_isProbabilityMeasure
  have hframe : ∀ᵐ ω ∂noiseLaw l, simpleFrame M ω (hamiltonian_isHermitian M ω).eigenvalues
      ((hamiltonian_isHermitian M ω).eigenvectorUnitary : Matrix (Site l) (Site l) ℂ) := by
    filter_upwards [(mvPolynomial_ae_eval_ne_zero (simple_discriminant_ne_zero hM) :
      ∀ᵐ ω ∂noiseLaw l, MvPolynomial.eval ω (simple_discriminant l M) ≠ 0)] with ω hω
    exact ⟨(simple_discriminant_eval_ne_zero_iff M ω).1 hω,
      simple_frame_of_injective (hamiltonian_isHermitian M ω)⟩
  filter_upwards [Measure.ae_ae_of_ae_prod
    ((averaging_measurePreserving_update x).quasiMeasurePreserving.ae hframe)] with ω hω
  -- The classes of energies with the same part of the deleted spectrum below them.
  set Z : Finset ℝ := (averaging_deleted_finite M x ω).toFinset with hZ
  have hZmem : ∀ v, v ∈ Z ↔ (pencil M v ω).adjugate x x = 0 := fun v => by simp [hZ]
  set cl : ℝ → Finset ℝ := fun v => Z.filter (· < v) with hcl
  set A := averaging_set M J x y ω with hA
  set S : Finset ℝ → Set ℝ := fun c => A ∩ {v | cl v = c} with hS
  have hAm : MeasurableSet A := averaging_measurableSet hJ x y ω
  have hclm : ∀ c, MeasurableSet {v | cl v = c} := by
    intro c
    have h2 : {v | cl v = c} = {v | c ⊆ Z} ∩ ⋂ z ∈ Z, {v | z < v ↔ z ∈ c} := by
      ext v
      simp only [hcl, Finset.ext_iff, Finset.mem_filter, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Set.mem_iInter, Finset.subset_iff]
      constructor
      · exact fun h => ⟨fun z hz => ((h z).2 hz).1, fun z hz => by simpa [hz] using h z⟩
      · rintro ⟨h1, h2⟩ z
        by_cases hz : z ∈ Z
        · simpa [hz] using h2 z hz
        · simpa [hz] using fun h => hz (h1 h)
    rw [h2]
    refine (MeasurableSet.const _).inter (Finset.measurableSet_biInter _ fun z _ => ?_)
    by_cases hz : z ∈ c
    · simp only [hz, iff_true]
      exact measurableSet_Ioi
    · simp only [hz, iff_false, not_lt]
      exact measurableSet_Iic
  have hSm : ∀ c, MeasurableSet (S c) := fun c => hAm.inter (hclm c)
  have hSd : ∀ c, ∀ v ∈ S c, (pencil M v ω).adjugate x x ≠ 0 := fun c v hv => hv.1.2.1
  have hSi : ∀ c, Set.InjOn (fun v => Real.sqrt M * schurRoot M x ω v) (S c) := by
    refine fun c => averaging_injOn hM fun a ha b hb v hv h0 => ?_
    have hvZ : v ∈ Z := (hZmem v).2 h0
    have hvb : v < b := lt_of_le_of_ne hv.2 fun h => hSd c b hb (h ▸ h0)
    have h1 : v ∈ cl b := Finset.mem_filter.2 ⟨hvZ, hvb⟩
    rw [show cl b = cl a from hb.2.trans ha.2.symm] at h1
    exact absurd (Finset.mem_filter.1 h1).2 (not_lt.2 hv.1)
  choose g hgm hgv hgi using fun c => averaging_branch (y := y) hM (hSm c) (hSd c) (hSi c)
  -- The restricted sum is at most the sum over the branches.
  have hpt : ∀ᵐ s ∂gaussianReal 0 1,
      ENNReal.ofReal (averagingHalf M J x y (Function.update ω x s)) ≤
        ∑ c ∈ Z.powerset, g c s := by
    filter_upwards [hω] with s hs
    set v := (hamiltonian_isHermitian M (Function.update ω x s)).eigenvalues with hv
    set U := ((hamiltonian_isHermitian M (Function.update ω x s)).eigenvectorUnitary :
      Matrix (Site l) (Site l) ℂ) with hUdef
    rw [averagingHalf_eq, averaging_frame, ENNReal.ofReal_sum_of_nonneg fun j _ => by
      split_ifs <;> positivity]
    set G : Finset (Site l) := Finset.univ.filter fun j =>
      (v j ∈ J ∧ ‖U y j‖ ≤ ‖U x j‖) ∧ ‖atomEntry U x y j‖ ≠ 0 with hG
    have hst := fun j (hj : j ∈ G) =>
      averaging_state hM hs (Finset.mem_filter.1 hj).2.1.1 (Finset.mem_filter.1 hj).2.1.2
        (Finset.mem_filter.1 hj).2.2
    have hinj : Set.InjOn (fun j => cl (v j)) G := by
      intro i hi j hj hij
      refine hs.1 (hSi (cl (v j)) ⟨(hst i hi).1, hij⟩ ⟨(hst j hj).1, rfl⟩ ?_)
      exact (hst i hi).2.1.trans (hst j hj).2.1.symm
    calc ∑ j, ENNReal.ofReal
          (if v j ∈ J ∧ ‖U y j‖ ≤ ‖U x j‖ then ‖atomEntry U x y j‖ else 0)
        = ∑ j ∈ G, ENNReal.ofReal ‖atomEntry U x y j‖ := by
          rw [hG, Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h1 : v j ∈ J ∧ ‖U y j‖ ≤ ‖U x j‖
          · by_cases h2 : ‖atomEntry U x y j‖ = 0
            · simp [h2]
            · rw [ite_eq_left h1, ite_eq_left ⟨h1, h2⟩]
          · rw [ite_eq_right h1, ite_eq_right fun h => h1 h.1, ENNReal.ofReal_zero]
      _ = ∑ j ∈ G, g (cl (v j)) s := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have h := hgv (cl (v j)) (v j) ⟨(hst j hj).1, rfl⟩
          rw [(hst j hj).2.1] at h
          rw [h, (hst j hj).2.2]
      _ = ∑ c ∈ G.image fun j => cl (v j), g c s :=
          (Finset.sum_image (f := fun c => g c s) hinj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset fun c hc => by
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
          exact Finset.mem_powerset.2 (Finset.filter_subset _ _)
  have hdisj : Set.PairwiseDisjoint (↑Z.powerset : Set (Finset ℝ)) S := by
    intro c _ c' _ hcc
    exact Set.disjoint_left.2 fun v h h' => hcc (h.2.symm.trans h'.2)
  have hunion : ⋃ c ∈ Z.powerset, S c = A := by
    ext v
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨_, _, h⟩ => h.1,
      fun h => ⟨cl v, Finset.mem_powerset.2 (Finset.filter_subset _ _), h, rfl⟩⟩
  calc ∫⁻ s, ENNReal.ofReal (averagingHalf M J x y (Function.update ω x s)) ∂gaussianReal 0 1
      ≤ ∫⁻ s, ∑ c ∈ Z.powerset, g c s ∂gaussianReal 0 1 := lintegral_mono_ae hpt
    _ = ∑ c ∈ Z.powerset, ∫⁻ s, g c s ∂gaussianReal 0 1 :=
        lintegral_finsetSum _ fun c _ => hgm c
    _ = ∫⁻ v in A, ENNReal.ofReal (Real.sqrt M * ‖schurVec M x ω v y‖) *
          gaussianPDF 0 1 (Real.sqrt M * schurRoot M x ω v) := by
        rw [← hunion, lintegral_biUnion_finset hdisj fun c _ => hSm c]
        exact Finset.sum_congr rfl fun c _ => hgi c
    _ ≤ ∫⁻ v in A, ENNReal.ofReal (Real.sqrt (Real.sqrt M)) *
          ∫⁻ s, ENNReal.ofReal (greenHalf M v x y (Function.update ω x s)) ∂gaussianReal 0 1 :=
        setLIntegral_mono' hAm fun v hv => averaging_green_ge hM hv.2.1 hv.2.2
    _ ≤ ∫⁻ v in J, ENNReal.ofReal (Real.sqrt (Real.sqrt M)) *
          ∫⁻ s, ENNReal.ofReal (greenHalf M v x y (Function.update ω x s)) ∂gaussianReal 0 1 :=
        lintegral_mono_set fun v hv => hv.1
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-! ### The bound on the torus -/

/-- The mean of the restricted sum is bounded with constant `1`. -/
private theorem averaging_half_le {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    (x y : Site l) :
    ∫⁻ ω, ENNReal.ofReal (averagingHalf M J x y ω) ∂noiseLaw l ≤
      ENNReal.ofReal (Real.sqrt (Real.sqrt M)) *
        ∫⁻ v in J, ∫⁻ ω, ENNReal.ofReal (greenHalf M v x y ω) ∂noiseLaw l := by
  have : IsProbabilityMeasure (noiseLaw l) := noiseLaw_isProbabilityMeasure
  have hg := averaging_measurable_greenHalf (l := l) M x y
  have hjoint : Measurable fun q : ((Site l → ℝ) × ℝ) × ℝ =>
      ENNReal.ofReal (greenHalf M q.1.2 x y (Function.update q.1.1 x q.2)) := by
    have hu : Measurable fun q : ((Site l → ℝ) × ℝ) × ℝ => Function.update q.1.1 x q.2 :=
      measurable_update'.comp (measurable_fst.fst.prodMk measurable_snd)
    exact (hg.comp (hu.prodMk measurable_fst.snd)).ennreal_ofReal
  rw [← averaging_lintegral_update x (averagingHalf_aemeasurable hM hJ x y).ennreal_ofReal]
  refine (lintegral_mono_ae (averaging_oneSite_le hM hJ x y)).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap hjoint.lintegral_prod_right'.aemeasurable]
  congr 1
  refine lintegral_congr fun v => ?_
  exact averaging_lintegral_update x
    ((hg.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal).aemeasurable

/-- `|G_xy| = |G_yx|` at real energies. -/
private theorem averaging_greenHalf_symm (M v : ℝ) (x y : Site l) (ω : Site l → ℝ) :
    greenHalf M v y x ω = greenHalf M v x y ω := by
  have hP : (pencil M v ω).IsHermitian :=
    (hamiltonian_isHermitian M ω).sub (Matrix.isHermitian_one.smul (Complex.conj_ofReal v))
  rw [greenHalf, greenHalf, ← hP.inv.apply x y, norm_star]

/-- The variation is at most the two restricted sums. -/
private theorem averaging_variation_le (M : ℝ) (J : Set ℝ) (x y : Site l) (ω : Site l → ℝ) :
    torusVariation M J x y ω ≤ averagingHalf M J x y ω + averagingHalf M J y x ω := by
  classical
  rw [averagingHalf_eq, averagingHalf_eq, torusVariation, frameVariation, averaging_frame,
    averaging_frame, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  set v := (hamiltonian_isHermitian M ω).eigenvalues
  set U := ((hamiltonian_isHermitian M ω).eigenvectorUnitary : Matrix (Site l) (Site l) ℂ)
  have hsymm : ‖atomEntry U y x j‖ = ‖atomEntry U x y j‖ := by
    simp only [atomEntry, norm_mul, norm_star, mul_comm]
  have h0 := norm_nonneg (atomEntry U x y j)
  by_cases hj : v j ∈ J
  · rcases le_total ‖U y j‖ ‖U x j‖ with h | h
    · simp only [hj, h, true_and, ite_true, hsymm]
      split_ifs <;> linarith
    · simp only [hj, h, true_and, ite_true, hsymm]
      split_ifs <;> linarith
  · simp [hj]

/-- (3.1) [sp:torus] for every Borel set, with the constant `2`. -/
theorem averaging_torus_le {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    (x y : Site l) :
    ∫⁻ ω, ENNReal.ofReal (torusVariation M J x y ω) ∂noiseLaw l ≤
      ENNReal.ofReal (2 * Real.sqrt (Real.sqrt M)) *
        ∫⁻ v in J, ∫⁻ ω, ENNReal.ofReal (greenHalf M v x y ω) ∂noiseLaw l := by
  have h2 := averaging_half_le hM hJ y x
  simp only [averaging_greenHalf_symm M _ x y] at h2
  calc ∫⁻ ω, ENNReal.ofReal (torusVariation M J x y ω) ∂noiseLaw l
      ≤ ∫⁻ ω, (ENNReal.ofReal (averagingHalf M J x y ω) +
          ENNReal.ofReal (averagingHalf M J y x ω)) ∂noiseLaw l :=
        lintegral_mono fun ω => (ENNReal.ofReal_le_ofReal
          (averaging_variation_le M J x y ω)).trans ENNReal.ofReal_add_le
    _ = ∫⁻ ω, ENNReal.ofReal (averagingHalf M J x y ω) ∂noiseLaw l +
          ∫⁻ ω, ENNReal.ofReal (averagingHalf M J y x ω) ∂noiseLaw l :=
        lintegral_add_left' (averagingHalf_aemeasurable hM hJ x y).ennreal_ofReal _
    _ ≤ _ := add_le_add (averaging_half_le hM hJ x y) h2
    _ = _ := by
        rw [← two_mul, ← mul_assoc, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

end Anderson2D
