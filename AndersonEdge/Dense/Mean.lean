module

public import AndersonEdge.Dense.Resolvent
public import AndersonEdge.Dense.Gauss
public import AndersonEdge.Dense.FreeSum

/-!
# The mean of the resolvent

The mean `m = E G_xx` of §75 [dense], Gaussian integration by parts, the identity (75.4) [up:eq4]
and the bound (75.5) [up:eq5].
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

/-- The mean `m = E G_xx` of §75 [dense], taken at the origin. -/
def denseMean (l : ℕ) [NeZero l] (M E η : ℝ) : ℂ := ∫ ω, denseG M E η ω 0 0 ∂noiseLaw l

section Helpers

variable {l : ℕ} [NeZero l]

/-- The law of the sample of §75 [dense] is a probability measure. -/
private theorem denseMean_prob : IsProbabilityMeasure (noiseLaw l) := by
  unfold noiseLaw; infer_instance

/-- The entries of the resolvent of §75 [dense] are measurable. -/
private theorem denseMean_meas (M E : ℝ) {η : ℝ} (hη : 0 < η) (x y : Site l) :
    Measurable fun ω => denseG M E η ω x y := (denseG_deriv hη x y).1.continuous.measurable

/-- The entries of the resolvent of §75 [dense] are integrable. -/
private theorem denseMean_int (M E : ℝ) {η : ℝ} (hη : 0 < η) (x y : Site l) :
    Integrable (fun ω => denseG M E η ω x y) (noiseLaw l) := by
  have := denseMean_prob (l := l)
  exact Integrable.of_bound (denseMean_meas M E hη x y).aestronglyMeasurable (1 / η)
    (ae_of_all _ fun ω => (denseG_row hη ω).2.2.2.1 x y)

/-- Products of two entries of the resolvent of §75 [dense] are integrable. -/
private theorem denseMean_int_mul (M E : ℝ) {η : ℝ} (hη : 0 < η) (x y u v : Site l) :
    Integrable (fun ω => denseG M E η ω x y * denseG M E η ω u v) (noiseLaw l) :=
  (denseMean_int M E hη u v).bdd_mul (denseMean_meas M E hη x y).aestronglyMeasurable
    (ae_of_all _ fun ω => (denseG_row hη ω).2.2.2.1 x y)

/-- The trivial bound `|m| ≤ 1/η` and `Im m = E Y_x ≥ 0`, §75 [dense]. -/
private theorem denseMean_basic (M E : ℝ) {η : ℝ} (hη : 0 < η) :
    ‖denseMean l M E η‖ ≤ 1 / η ∧ 0 ≤ (denseMean l M E η).im ∧
      (denseMean l M E η).im = ∫ ω, (denseG M E η ω 0 0).im ∂noiseLaw l := by
  have := denseMean_prob (l := l)
  have h1 : (denseMean l M E η).im = ∫ ω, (denseG M E η ω 0 0).im ∂noiseLaw l :=
    (integral_im (denseMean_int M E hη 0 0)).symm
  refine ⟨?_, ?_, h1⟩
  · have h := norm_integral_le_of_norm_le_const (μ := noiseLaw l)
      (ae_of_all _ fun ω => (denseG_row (M := M) (E := E) hη ω).2.2.2.1 0 0)
    simpa [denseMean] using h
  · rw [h1]
    exact integral_nonneg fun ω => ((denseG_row hη ω).2.2.1 0).le

/-- `z - A` is invertible in the open lower half plane, so that `R` of (75.4) [up:eq4] is
defined. -/
private theorem denseMean_isUnit {z : ℂ} (hz : z.im < 0) :
    IsUnit (z • (1 : Matrix (Site l) (Site l) ℂ) - hopping l) := by
  have h : IsUnit (hamiltonian 1 (0 : Site l → ℝ) - z • (1 : Matrix (Site l) (Site l) ℂ)) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (Anderson2D.coupling_isUnit_det 1 0 hz.ne)
  have h0 : hamiltonian 1 (0 : Site l → ℝ) = hopping l := by simp [hamiltonian]
  have h' := h.neg
  rwa [neg_sub, h0] at h'

/-- The Cauchy-Schwarz inequality for the expectation of a product, before (75.5) [up:eq5]. -/
private theorem denseMean_cauchy {f g : (Site l → ℝ) → ℂ} (hf : Measurable f) (hg : Measurable g)
    {K : ℝ} (hfK : ∀ ω, ‖f ω‖ ≤ K) (hgK : ∀ ω, ‖g ω‖ ≤ K) :
    ‖∫ ω, f ω * g ω ∂noiseLaw l‖ ≤
      Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂noiseLaw l) * Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂noiseLaw l) := by
  have := denseMean_prob (l := l)
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := noiseLaw l) (f := f) (g := g)
    Real.HolderConjugate.two_two
    (MemLp.of_bound hf.aestronglyMeasurable K (ae_of_all _ hfK))
    (MemLp.of_bound hg.aestronglyMeasurable K (ae_of_all _ hgK))
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul]
  simpa [Real.sqrt_eq_rpow] using h

end Helpers

/-- The mean of `G_xx` and the second moment of `Z_x = G_xx - m` do not depend on the site,
§75 [dense]. -/
theorem denseMean_site {l : ℕ} [NeZero l] (M E η : ℝ) (x : Site l) :
    ∫ ω, denseG M E η ω x x ∂noiseLaw l = denseMean l M E η ∧
      ∫ ω, ‖denseG M E η ω x x - denseMean l M E η‖ ^ 2 ∂noiseLaw l =
        ∫ ω, ‖denseG M E η ω 0 0 - denseMean l M E η‖ ^ 2 ∂noiseLaw l := by
  have hmp := noiseLaw_shift x
  have hs : ∀ ω : Site l → ℝ,
      denseG M E η (fun z => ω (z + x)) 0 0 = denseG M E η ω x x := fun ω => by
    rw [denseG_shift, zero_add]
  have he : MeasurableEmbedding (fun (ω : Site l → ℝ) z => ω (z + x)) :=
    (MeasurableEquiv.arrowCongr' (Equiv.addRight x).symm
      (MeasurableEquiv.refl ℝ)).measurableEmbedding
  constructor
  · have h := hmp.integral_comp he fun ω => denseG M E η ω 0 0
    simp only [hs] at h
    exact h
  · have h := hmp.integral_comp he fun ω => ‖denseG M E η ω 0 0 - denseMean l M E η‖ ^ 2
    simpa only [hs] using h

/-- `E[V_x G_xy] = λ E[G_xx G_xy]`, before (75.4) [up:eq4]. -/
theorem dense_ibp {l : ℕ} [NeZero l] {M E η : ℝ} (hη : 0 < η) (x y : Site l) :
    ∫ ω, (ω x : ℂ) * denseG M E η ω x y ∂noiseLaw l =
      ((Real.sqrt M)⁻¹ : ℝ) * ∫ ω, denseG M E η ω x x * denseG M E η ω x y ∂noiseLaw l := by
  classical
  obtain ⟨hF, hd⟩ := denseG_deriv (M := M) (E := E) hη x y
  have hb : ∀ (ω : Site l → ℝ) (u v : Site l), ‖denseG M E η ω u v‖ ≤ 1 / η :=
    fun ω => (denseG_row hη ω).2.2.2.1
  set lam : ℝ := (Real.sqrt M)⁻¹ with hlam
  have hlam0 : 0 ≤ lam := inv_nonneg.2 (Real.sqrt_nonneg M)
  set B : ℝ := ∑ _u : Site l, lam * (1 / η) * (1 / η) with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => by positivity
  have hK' : ∀ ω : Site l → ℝ,
      ‖fderiv ℝ (fun ω : Site l → ℝ => denseG M E η ω x y) ω‖ ≤ 1 / η + B := by
    intro ω
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    have hh : fderiv ℝ (fun ω : Site l → ℝ => denseG M E η ω x y) ω h =
        ∑ u, h u • ((lam : ℂ) * denseG M E η ω x u * denseG M E η ω u y) := by
      conv_lhs => rw [← Finset.univ_sum_single h]
      rw [map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← hd ω u, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hh]
    calc ‖∑ u, h u • ((lam : ℂ) * denseG M E η ω x u * denseG M E η ω u y)‖
        ≤ ∑ _u : Site l, ‖h‖ * (lam * (1 / η) * (1 / η)) := by
          refine norm_sum_le_of_le _ fun u _ => ?_
          rw [norm_smul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0]
          gcongr
          · exact norm_le_pi_norm h u
          · exact hb ω x u
          · exact hb ω u y
      _ = B * ‖h‖ := by rw [hB, ← Finset.mul_sum, mul_comm]
      _ ≤ (1 / η + B) * ‖h‖ := by
          gcongr
          exact le_add_of_nonneg_left (by positivity)
  have h := gauss_ibp hF (K := 1 / η + B)
    (fun ω => (hb ω x y).trans (le_add_of_nonneg_right hB0)) hK' x
  refine h.trans ?_
  simp only [hd, mul_assoc]
  exact integral_const_mul _ _

/-- (75.4) [up:eq4]: `E G = R + λ² R E(diag(Z) G)` with `R = (E - iη - λ² m - A)⁻¹`,
together with the invertibility that defines `R`. -/
theorem dense_mean_eq {l : ℕ} [NeZero l] {M E η : ℝ} (hM : 0 < M) (hη : 0 < η) :
    let z : ℂ := (E : ℂ) - Complex.I * η - ((M⁻¹ : ℝ) : ℂ) * denseMean l M E η
    IsUnit (z • (1 : Matrix (Site l) (Site l) ℂ) - hopping l) ∧
      (Matrix.of fun x y => ∫ ω, denseG M E η ω x y ∂noiseLaw l) =
        freeR l z + ((M⁻¹ : ℝ) : ℂ) • (freeR l z * Matrix.of fun x y =>
          ∫ ω, (denseG M E η ω x x - denseMean l M E η) * denseG M E η ω x y ∂noiseLaw l) := by
  intro z
  have hm := denseMean_basic (l := l) M E hη
  have hzim : z.im < 0 := by
    have h1 : z.im = -(η + M⁻¹ * (denseMean l M E η).im) := by
      simp only [z, Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul]
      simp
      ring
    have h2 : 0 ≤ M⁻¹ * (denseMean l M E η).im := mul_nonneg (inv_nonneg.2 hM.le) hm.2.1
    rw [h1]
    linarith
  have hu := denseMean_isUnit (l := l) hzim
  refine ⟨hu, ?_⟩
  set lam : ℝ := (Real.sqrt M)⁻¹ with hlam
  have hlam2 : (lam : ℂ) * lam = ((M⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hlam, ← mul_inv, Real.mul_self_sqrt hM.le]
  set EG : Matrix (Site l) (Site l) ℂ := Matrix.of fun x y => ∫ ω, denseG M E η ω x y ∂noiseLaw l
    with hEG
  set W : Matrix (Site l) (Site l) ℂ := Matrix.of fun x y =>
    ∫ ω, (denseG M E η ω x x - denseMean l M E η) * denseG M E η ω x y ∂noiseLaw l with hW
  have hrow : ∀ (ω : Site l → ℝ) (x y : Site l), (lam : ℂ) * ((ω x : ℂ) * denseG M E η ω x y) =
      ((E : ℂ) - Complex.I * η) * denseG M E η ω x y -
        (∑ u, hopping l x u * denseG M E η ω u y) - (1 : Matrix (Site l) (Site l) ℂ) x y := by
    intro ω x y
    have h := congrFun (congrFun (denseG_inv (M := M) (E := E) hη ω).1 x) y
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hamiltonian, Matrix.add_mul,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul,
      Matrix.mul_apply, smul_eq_mul] at h
    have h3 : ((ω x / Real.sqrt M : ℝ) : ℂ) = lam * ω x := by
      rw [div_eq_inv_mul, Complex.ofReal_mul]
    rw [h3] at h
    linear_combination -h
  have hkey : (z • (1 : Matrix (Site l) (Site l) ℂ) - hopping l) * EG =
      1 + ((M⁻¹ : ℝ) : ℂ) • W := by
    have := denseMean_prob (l := l)
    ext x y
    have hi := denseMean_int (l := l) M E hη
    have h1 : (lam : ℂ) * ∫ ω, (ω x : ℂ) * denseG M E η ω x y ∂noiseLaw l =
        ((E : ℂ) - Complex.I * η) * EG x y - (∑ u, hopping l x u * EG u y) -
          (1 : Matrix (Site l) (Site l) ℂ) x y := by
      rw [← integral_const_mul]
      simp only [hrow]
      have hs : Integrable (fun ω => ∑ u, hopping l x u * denseG M E η ω u y) (noiseLaw l) :=
        integrable_finsetSum _ fun u _ => (hi u y).const_mul _
      have hs' : Integrable (fun ω => ((E : ℂ) - Complex.I * η) * denseG M E η ω x y -
          ∑ u, hopping l x u * denseG M E η ω u y) (noiseLaw l) := ((hi x y).const_mul _).sub hs
      rw [integral_sub hs' (integrable_const _), integral_sub ((hi x y).const_mul _) hs,
        integral_const_mul, integral_finsetSum _ fun u _ => (hi u y).const_mul _]
      simp only [integral_const_mul, integral_const, probReal_univ, one_smul, hEG, Matrix.of_apply]
    have h2 : W x y = ∫ ω, denseG M E η ω x x * denseG M E η ω x y ∂noiseLaw l -
        denseMean l M E η * EG x y := by
      simp only [hW, hEG, Matrix.of_apply, sub_mul]
      rw [integral_sub (denseMean_int_mul M E hη x x x y) ((hi x y).const_mul _),
        integral_const_mul]
    rw [dense_ibp hη x y, ← mul_assoc, hlam2] at h1
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, h2, smul_eq_mul, smul_eq_mul]
    simp only [z]
    linear_combination -h1
  have hR : freeR l z * (z • (1 : Matrix (Site l) (Site l) ℂ) - hopping l) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  calc EG = freeR l z * ((z • (1 : Matrix (Site l) (Site l) ℂ) - hopping l) * EG) := by
        rw [← Matrix.mul_assoc, hR, Matrix.one_mul]
    _ = _ := by rw [hkey, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]

/-- (75.5) [up:eq5]: `|m - R_xx| ≤ C (λ²/η) ‖Z_x‖₂ (Im m)^{1/2}` at `E = σ(4 + δ)`, together with
the bounds of `R_xx`. -/
theorem dense_mean_sub : ∃ C : ℝ, 1 ≤ C ∧ ∀ sg, IsEdgeSign sg → ∀ (l : ℕ) [NeZero l] (M δ η : ℝ),
    0 < M → -(1 / 4) ≤ δ → 0 < η → η ≤ 1 → 8 ≤ η * M → 1 ≤ (l : ℝ) * η →
    let m := denseMean l M (sg * (4 + δ)) η
    let R := freeR l (((sg * (4 + δ) : ℝ) : ℂ) - Complex.I * η - ((M⁻¹ : ℝ) : ℂ) * m)
    ∀ x : Site l, (R x x).im ≤ C ∧ ‖R x x‖ ≤ C * (1 + Real.log (1 / η)) ∧
      ‖m - R x x‖ ≤ C * (η * M)⁻¹ *
        Real.sqrt (∫ ω, ‖denseG M (sg * (4 + δ)) η ω 0 0 - m‖ ^ 2 ∂noiseLaw l) *
          Real.sqrt m.im := by
  obtain ⟨C, hC, hfree⟩ := freeR_bounds
  refine ⟨C, hC, fun sg hsg l _ M δ η hM hδ hη hη1 hηM hlη => ?_⟩
  intro m R x
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  obtain ⟨hm1, hm2, hm3⟩ := denseMean_basic (l := l) M (sg * (4 + δ)) hη
  have hMi : 0 < M⁻¹ := inv_pos.2 hM
  have hsg2 : sg * sg = 1 := by rcases hsg with h | h <;> simp [h]
  have hsga : |sg| = 1 := by rcases hsg with h | h <;> simp [h]
  have hsmall : M⁻¹ * ‖m‖ ≤ 1 / 8 := by
    calc M⁻¹ * ‖m‖ ≤ M⁻¹ * (1 / η) := mul_le_mul_of_nonneg_left hm1 hMi.le
      _ = 1 / (η * M) := by field_simp
      _ ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hηM
  set a : ℝ := sg * (M⁻¹ * m.re) - δ with ha
  set b : ℝ := η + M⁻¹ * m.im with hb
  have hre : sg * (M⁻¹ * m.re) ≤ 1 / 8 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, hsga, one_mul, abs_mul, abs_of_pos hMi]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm m) hMi.le).trans hsmall
  have him : M⁻¹ * m.im ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Complex.abs_im_le_norm m)) hMi.le).trans
      hsmall
  have him0 : 0 ≤ M⁻¹ * m.im := mul_nonneg hMi.le hm2
  have hηb : η ≤ b := le_add_of_nonneg_right him0
  have hb0 : 0 < b := hη.trans_le hηb
  have hz : ((sg * (4 + δ) : ℝ) : ℂ) - Complex.I * η - ((M⁻¹ : ℝ) : ℂ) * m =
      ((sg * (4 - a) : ℝ) : ℂ) - Complex.I * b := by
    apply Complex.ext
    · have h1 : (((M⁻¹ : ℝ) : ℂ) * m).re = M⁻¹ * m.re := Complex.re_ofReal_mul _ _
      rw [Complex.sub_re, Complex.sub_re, Complex.sub_re, h1]
      simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
        ha]
      linear_combination (M⁻¹ * m.re) * hsg2
    · have h1 : (((M⁻¹ : ℝ) : ℂ) * m).im = M⁻¹ * m.im := Complex.im_ofReal_mul _ _
      rw [Complex.sub_im, Complex.sub_im, Complex.sub_im, h1]
      simp only [Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im,
        hb]
      ring
  have hlb : 1 ≤ (l : ℝ) * b := hlη.trans (mul_le_mul_of_nonneg_left hηb (Nat.cast_nonneg l))
  obtain ⟨h1, h2, h3⟩ := (hfree sg hsg l a b (by linarith) hb0 (by linarith) hlb _ hz).2 x
  refine ⟨h1, h2.trans ?_, ?_⟩
  · have hlog : max (Real.log (1 / b)) 0 ≤ Real.log (1 / η) := by
      refine max_le (Real.log_le_log (by positivity) (one_div_le_one_div_of_le hη hηb))
        (Real.log_nonneg ?_)
      rwa [le_div_iff₀ hη, one_mul]
    gcongr
  · set S : ℝ := ∫ ω, ‖denseG M (sg * (4 + δ)) η ω 0 0 - m‖ ^ 2 ∂noiseLaw l with hS
    set t : Site l → ℝ := fun y =>
      Real.sqrt (∫ ω, ‖denseG M (sg * (4 + δ)) η ω y x‖ ^ 2 ∂noiseLaw l) with ht
    have hgb : ∀ (ω : Site l → ℝ) (u v : Site l), ‖denseG M (sg * (4 + δ)) η ω u v‖ ≤ 1 / η :=
      fun ω => (denseG_row hη ω).2.2.2.1
    have hη0 : 0 ≤ 1 / η := by positivity
    have hW : ∀ y : Site l, ‖∫ ω, (denseG M (sg * (4 + δ)) η ω y y - m) *
        denseG M (sg * (4 + δ)) η ω y x ∂noiseLaw l‖ ≤ Real.sqrt S * t y := by
      intro y
      have h := denseMean_cauchy (K := 1 / η + 1 / η)
        ((denseMean_meas M (sg * (4 + δ)) hη y y).sub_const m)
        (denseMean_meas M (sg * (4 + δ)) hη y x)
        (fun ω => (norm_sub_le _ _).trans (add_le_add (hgb ω y y) hm1))
        (fun ω => (hgb ω y x).trans (le_add_of_nonneg_left hη0))
      rwa [(denseMean_site M (sg * (4 + δ)) η y).2] at h
    have htsum : ∑ y, t y ^ 2 = m.im / η := by
      have h4 : ∀ y, t y ^ 2 = ∫ ω, ‖denseG M (sg * (4 + δ)) η ω y x‖ ^ 2 ∂noiseLaw l :=
        fun y => Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
      have := denseMean_prob (l := l)
      have h5 : ∀ y, Integrable (fun ω => ‖denseG M (sg * (4 + δ)) η ω y x‖ ^ 2) (noiseLaw l) :=
        fun y => Integrable.of_bound
          ((denseMean_meas M (sg * (4 + δ)) hη y x).norm.pow_const 2).aestronglyMeasurable
          ((1 / η) ^ 2) (ae_of_all _ fun ω => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hgb ω y x) 2)
      have h6 : ∀ ω : Site l → ℝ, ∑ y, ‖denseG M (sg * (4 + δ)) η ω y x‖ ^ 2 =
          (denseG M (sg * (4 + δ)) η ω x x).im / η := by
        intro ω
        obtain ⟨hs, hw, -⟩ := denseG_row (M := M) (E := sg * (4 + δ)) hη ω
        rw [← hw x]
        exact Finset.sum_congr rfl fun y _ => by rw [← congrFun (congrFun hs y) x]; rfl
      have h7 : m.im = ∫ ω, (denseG M (sg * (4 + δ)) η ω x x).im ∂noiseLaw l := by
        change (denseMean l M (sg * (4 + δ)) η).im = _
        rw [← (denseMean_site M (sg * (4 + δ)) η x).1]
        exact (integral_im (denseMean_int M (sg * (4 + δ)) hη x x)).symm
      simp only [h4]
      rw [← integral_finsetSum _ fun y _ => h5 y]
      simp only [h6]
      rw [integral_div, h7]
    have hmR : m - R x x = ((M⁻¹ : ℝ) : ℂ) * ∑ y, R x y *
        ∫ ω, (denseG M (sg * (4 + δ)) η ω y y - m) *
          denseG M (sg * (4 + δ)) η ω y x ∂noiseLaw l := by
      have h := congrFun (congrFun
        (dense_mean_eq (l := l) (M := M) (E := sg * (4 + δ)) (η := η) hM hη).2 x) x
      rw [Matrix.of_apply, (denseMean_site M (sg * (4 + δ)) η x).1, Matrix.add_apply,
        Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul] at h
      exact sub_eq_of_eq_add' h
    have hRsum : ∑ y, ‖R x y‖ ^ 2 ≤ C / η := by
      rw [h3]
      exact div_le_div₀ hC0 h1 hη hηb
    have hsum : ∑ y, ‖R x y‖ * t y ≤ Real.sqrt (C / η) * Real.sqrt (m.im / η) := by
      refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
      rw [htsum]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hRsum) (Real.sqrt_nonneg _)
    have hsq : Real.sqrt (C / η) * Real.sqrt (m.im / η) ≤ C * η⁻¹ * Real.sqrt m.im := by
      have h8 : Real.sqrt C ≤ C := Real.sqrt_le_iff.2 ⟨hC0, by nlinarith⟩
      rw [Real.sqrt_div hC0, Real.sqrt_div hm2, div_mul_div_comm, Real.mul_self_sqrt hη.le,
        div_eq_mul_inv, mul_right_comm]
      gcongr
    rw [hmR, norm_mul, Complex.norm_real, Real.norm_of_nonneg hMi.le]
    calc M⁻¹ * ‖∑ y, R x y * ∫ ω, (denseG M (sg * (4 + δ)) η ω y y - m) *
          denseG M (sg * (4 + δ)) η ω y x ∂noiseLaw l‖
        ≤ M⁻¹ * ∑ y, ‖R x y‖ * (Real.sqrt S * t y) := by
          gcongr
          refine norm_sum_le_of_le _ fun y _ => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hW y) (norm_nonneg _)
      _ = M⁻¹ * (Real.sqrt S * ∑ y, ‖R x y‖ * t y) := by
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ M⁻¹ * (Real.sqrt S * (C * η⁻¹ * Real.sqrt m.im)) := by
          gcongr
          exact hsum.trans hsq
      _ = C * (η * M)⁻¹ * Real.sqrt S * Real.sqrt m.im := by
          rw [mul_inv]
          ring

end AndersonEdge
