module

public import Anderson2D.Evol.TypicalAverage

/-!
# Steps of the mixture estimate (13.27) of §13.6

The deterministic ingredients of the proof of (13.27): the generator of a product, the
derivative caps of products, one Gaussian grid step of a `C³` function of the state, the
vector `ψ = (I − F₀/2Y)⁻¹φ`, and the one-step bounds at a good node for the coefficients `G̃`
and for `‖F₁ψ‖²_{2,μ}`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier
open Filter Topology

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-! ### Second derivatives along a direction -/

section Calculus

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The second derivative along `e` is the derivative along `e` of the derivative along `e`. -/
private theorem tms_iter2 {f : E' → ℂ} {x : E'} (hf : ContDiffAt ℝ 2 f x) (e : E') :
    iteratedFDeriv ℝ 2 f x (fun _ => e) = fderiv ℝ (fun y => fderiv ℝ f y e) x e := by
  rw [iteratedFDeriv_two_apply]
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply hd (differentiableAt_const e)]
  simp

/-- Near a point where `f` is `C²`, `f` is differentiable. -/
private theorem tms_ev_diff {f : E' → ℂ} {x : E'} (hf : ContDiffAt ℝ 2 f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  (hf.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by norm_num)

/-- The derivative along `e` of a `C²` function is differentiable. -/
private theorem tms_diff_dir {f : E' → ℂ} {x : E'} (hf : ContDiffAt ℝ 2 f x) (e : E') :
    DifferentiableAt ℝ (fun y => fderiv ℝ f y e) x :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const e)

/-- Leibniz rule for the second derivative along `e`. -/
private theorem tms_d2_mul {u v : E' → ℂ} {x : E'} (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x) (e : E') :
    fderiv ℝ (fun y => fderiv ℝ (fun y => u y * v y) y e) x e =
      u x * fderiv ℝ (fun y => fderiv ℝ v y e) x e + 2 * (fderiv ℝ u x e * fderiv ℝ v x e) +
        v x * fderiv ℝ (fun y => fderiv ℝ u y e) x e := by
  have heq : (fun y => fderiv ℝ (fun y => u y * v y) y e) =ᶠ[𝓝 x]
      fun y => u y * fderiv ℝ v y e + v y * fderiv ℝ u y e := by
    filter_upwards [tms_ev_diff hu, tms_ev_diff hv] with y h1 h2
    rw [fderiv_fun_mul h1 h2]
    simp [smul_eq_mul]
  rw [heq.fderiv_eq]
  have hu1 := hu.differentiableAt (by norm_num)
  have hv1 := hv.differentiableAt (by norm_num)
  have hdu := tms_diff_dir hu e
  have hdv := tms_diff_dir hv e
  rw [fderiv_fun_add (hu1.fun_mul hdv) (hv1.fun_mul hdu), fderiv_fun_mul hu1 hdv,
    fderiv_fun_mul hv1 hdu]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- The second derivative along `e` of `star ∘ f`. -/
private theorem tms_d2_star {f : E' → ℂ} {x : E'} (hf : ContDiffAt ℝ 2 f x) (e : E') :
    fderiv ℝ (fun y => fderiv ℝ (fun y => star (f y)) y e) x e =
      star (fderiv ℝ (fun y => fderiv ℝ f y e) x e) := by
  have hst : ∀ {g : E' → ℂ} {y : E'}, DifferentiableAt ℝ g y →
      fderiv ℝ (fun y => star (g y)) y = Complex.conjCLE.toContinuousLinearMap.comp
        (fderiv ℝ g y) := fun {g y} hg => by
    have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := g y)).comp y
      hg.hasFDerivAt
    have e : (fun y => star (g y)) = ⇑Complex.conjCLE.toContinuousLinearMap ∘ g := rfl
    rw [e]
    exact h.fderiv
  have heq : (fun y => fderiv ℝ (fun y => star (f y)) y e) =ᶠ[𝓝 x]
      fun y => star (fderiv ℝ f y e) := by
    filter_upwards [tms_ev_diff hf] with y h1
    rw [hst h1]
    rfl
  rw [heq.fderiv_eq, hst (tms_diff_dir hf e)]
  rfl

/-- The derivative of `star ∘ f`. -/
private theorem tms_d1_star {f : E' → ℂ} {x : E'} (hf : DifferentiableAt ℝ f x) (e : E') :
    fderiv ℝ (fun y => star (f y)) x e = star (fderiv ℝ f x e) := by
  have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := f x)).comp x
    hf.hasFDerivAt
  have e : (fun y => star (f y)) = ⇑Complex.conjCLE.toContinuousLinearMap ∘ f := rfl
  rw [e, h.fderiv]
  rfl

end Calculus

/-! ### The generator of products -/

section Generator

/-- A `C²` function of the state is `C²` in `Z` at fixed `s`. -/
private theorem tms_sliceZ {f : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hf : ContDiffAt ℝ 2 f p) : ContDiffAt ℝ 2 (fun Z => f (Z, p.2)) p.1 :=
  hf.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- A `C²` function of the state is differentiable in `s` at fixed `Z`. -/
private theorem tms_sliceS {f : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hf : ContDiffAt ℝ 2 f p) : DifferentiableAt ℝ (fun s => f (p.1, s)) p.2 :=
  ((hf.differentiableAt (by norm_num)).comp p.2
    ((differentiableAt_const p.1).prodMk differentiableAt_id))

/-- The generator and the noise of a product: `𝓛(uv) = u𝓛v + v𝓛u + ∑_j n_ju n_jv`. -/
private theorem tms_gen_mul {γ : ℝ} (hγ : 0 ≤ γ) {u v : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    gen γ (fun q => u q * v q) p = u p * gen γ v p + v p * gen γ u p +
        ∑ j, noiseCoef γ u p j * noiseCoef γ v p j ∧
      ∀ j, noiseCoef γ (fun q => u q * v q) p j =
        u p * noiseCoef γ v p j + v p * noiseCoef γ u p j := by
  have huZ := tms_sliceZ hu
  have hvZ := tms_sliceZ hv
  have huZ1 := huZ.differentiableAt (by norm_num)
  have hvZ1 := hvZ.differentiableAt (by norm_num)
  have hβ : 0 ≤ remVar γ p.2 := mul_nonneg hγ (Real.exp_pos _).le
  have hsq : (Real.sqrt (remVar γ p.2) : ℂ) * (Real.sqrt (remVar γ p.2) : ℂ) =
      (remVar γ p.2 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
  have hfd : ∀ j : Site l, fderiv ℝ (fun Z => u (Z, p.2) * v (Z, p.2)) p.1 (Pi.single j 1) =
      u p * fderiv ℝ (fun Z => v (Z, p.2)) p.1 (Pi.single j 1) +
        v p * fderiv ℝ (fun Z => u (Z, p.2)) p.1 (Pi.single j 1) := fun j => by
    rw [fderiv_fun_mul huZ1 hvZ1]
    simp [smul_eq_mul]
  refine ⟨?_, fun j => ?_⟩
  · simp only [gen, noiseCoef]
    rw [deriv_fun_mul (tms_sliceS hu) (tms_sliceS hv)]
    simp only [tms_iter2 (huZ.mul hvZ), tms_iter2 huZ, tms_iter2 hvZ, tms_d2_mul huZ hvZ]
    rw [show ((remVar γ p.2 / 2 : ℝ) : ℂ) = (remVar γ p.2 : ℂ) / 2 by push_cast; ring]
    rw [← hsq]
    simp only [Prod.mk.eta, Finset.sum_add_distrib,
      mul_mul_mul_comm _ _ (Real.sqrt (remVar γ p.2) : ℂ), ← Finset.mul_sum]
    ring
  · simp only [noiseCoef, hfd]
    ring

/-- `star ∘ f` is `C²` where `f` is. -/
private theorem tms_cda_star {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {f : E' → ℂ}
    {x : E'} (hf : ContDiffAt ℝ 2 f x) : ContDiffAt ℝ 2 (fun y => star (f y)) x :=
  Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp x hf

/-- The generator and the noise of `star ∘ u`. -/
private theorem tms_gen_star {γ : ℝ} {u : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hu : ContDiffAt ℝ 2 u p) :
    gen γ (fun q => star (u q)) p = star (gen γ u p) ∧
      ∀ j, noiseCoef γ (fun q => star (u q)) p j = star (noiseCoef γ u p j) := by
  have huZ := tms_sliceZ hu
  have hs : deriv (fun s => star (u (p.1, s))) p.2 = star (deriv (fun s => u (p.1, s)) p.2) := by
    have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
      (x := u (p.1, p.2))).comp_hasDerivAt p.2 (tms_sliceS hu).hasDerivAt
    exact h.deriv
  refine ⟨?_, fun j => ?_⟩
  · simp only [gen]
    rw [hs]
    simp only [tms_iter2 (tms_cda_star huZ), tms_iter2 huZ, tms_d2_star huZ]
    simp only [star_add, star_mul', star_sum, Complex.star_def, Complex.conj_ofReal]
  · simp only [noiseCoef]
    rw [tms_d1_star (huZ.differentiableAt (by norm_num))]
    simp

/-- The generator and the noise of a combination `∑ c_iu_i` with constant coefficients. -/
private theorem tms_gen_sum {γ : ℝ} {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    {u : ι → (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hu : ∀ i ∈ s, ContDiffAt ℝ 2 (u i) p) :
    gen γ (fun q => ∑ i ∈ s, c i * u i q) p = ∑ i ∈ s, c i * gen γ (u i) p ∧
      ∀ j, noiseCoef γ (fun q => ∑ i ∈ s, c i * u i q) p j =
        ∑ i ∈ s, c i * noiseCoef γ (u i) p j := by
  have hZ : ∀ i ∈ s, ContDiffAt ℝ 2 (fun Z => u i (Z, p.2)) p.1 := fun i hi => tms_sliceZ (hu i hi)
  have hfun : (fun Z => ∑ i ∈ s, c i * u i (Z, p.2)) =
      ∑ i ∈ s, (fun Z => c i • u i (Z, p.2)) := by
    funext Z
    simp [smul_eq_mul]
  have hd1 : fderiv ℝ (fun Z => ∑ i ∈ s, c i * u i (Z, p.2)) p.1 =
      ∑ i ∈ s, c i • fderiv ℝ (fun Z => u i (Z, p.2)) p.1 := by
    rw [fderiv_fun_sum fun i hi => ((hZ i hi).differentiableAt (by norm_num)).const_mul (c i)]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact fderiv_const_mul ((hZ i hi).differentiableAt (by norm_num)) (c i)
  refine ⟨?_, fun j => ?_⟩
  · simp only [gen]
    have hds : deriv (fun s' => ∑ i ∈ s, c i * u i (p.1, s')) p.2 =
        ∑ i ∈ s, c i * deriv (fun s' => u i (p.1, s')) p.2 := by
      rw [deriv_fun_sum fun i hi => (tms_sliceS (hu i hi)).const_mul (c i)]
      exact Finset.sum_congr rfl fun i hi => deriv_const_mul _ (tms_sliceS (hu i hi))
    have hit : ∀ y : Site l, iteratedFDeriv ℝ 2 (fun Z => ∑ i ∈ s, c i * u i (Z, p.2)) p.1
        (fun _ => Pi.single y 1) = ∑ i ∈ s, c i * iteratedFDeriv ℝ 2
          (fun Z => u i (Z, p.2)) p.1 (fun _ => Pi.single y 1) := fun y => by
      rw [hfun, iteratedFDeriv_sum_apply fun i hi => (hZ i hi).const_smul (c i)]
      simp only [ContinuousMultilinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [iteratedFDeriv_const_smul_apply' (hZ i hi)]
      simp [smul_eq_mul]
    rw [hds]
    simp only [hit, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => by ring
  · simp only [noiseCoef, hd1, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The generator and the noise are unchanged by a constant shift. -/
private theorem tms_gen_sub {γ : ℝ} {u : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ} (c : ℂ) :
    gen γ (fun q => u q - c) p = gen γ u p ∧
      ∀ j, noiseCoef γ (fun q => u q - c) p j = noiseCoef γ u p j := by
  refine ⟨?_, fun j => ?_⟩
  · simp only [gen]
    rw [deriv_sub_const]
    congr 2
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    have e : fderiv ℝ (fun Z => u (Z, p.2) - c) = fderiv ℝ (fun Z => u (Z, p.2)) :=
      funext fun Z => fderiv_sub_const c
    rw [e]
  · simp only [noiseCoef]
    rw [fderiv_sub_const]

end Generator


/-! ### Gaussian moments -/

section Gauss

/-- `E|g|^q = (1/2)^{-(q+1)/2} Γ((q+1)/2)/√(2π)` for a standard Gaussian `g` and `q > -1`. -/
private theorem tms_gauss_abs_rpow {q : ℝ} (hq : -1 < q) :
    ∫ x, |x| ^ q ∂(gaussianReal 0 1) =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        (2 * ((1 / 2 : ℝ) ^ (-(q + 1) / 2) * (1 / 2) * Real.Gamma ((q + 1) / 2))) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h1 : ∀ x : ℝ, gaussianPDFReal 0 1 x • |x| ^ q =
      (fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ *
        (y ^ q * Real.exp (-(1 / 2) * y ^ (2 : ℝ)))) |x| := by
    intro x
    simp only [gaussianPDFReal_def, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero,
      Real.rpow_two, sq_abs]
    rw [show -x ^ 2 / 2 = -(1 / 2) * x ^ 2 by ring]
    ring
  rw [integral_congr_ae (ae_of_all _ h1), integral_comp_abs (f := fun y : ℝ =>
    (Real.sqrt (2 * Real.pi))⁻¹ * (y ^ q * Real.exp (-(1 / 2) * y ^ (2 : ℝ))))]
  rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow two_pos hq (by norm_num)]
  ring

/-- The fourth moment of a standard Gaussian is `3`. -/
private theorem tms_gauss_four : ∫ x, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  have h := tms_gauss_abs_rpow (q := 4) (by norm_num)
  have he : ∀ x : ℝ, |x| ^ (4 : ℝ) = x ^ 4 := fun x => by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_abs,
      abs_of_nonneg (by positivity)]
  simp_rw [he] at h
  have hh : (1 / 2 : ℝ) ^ (-(5 / 2 : ℝ)) = 2 ^ (5 / 2 : ℝ) := by
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
  rw [h, show -((4 : ℝ) + 1) / 2 = -(5 / 2) by norm_num, hh,
    show ((4 : ℝ) + 1) / 2 = (1 / 2 + 1) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_two,
    ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  field_simp
  ring

/-- The standard Gaussian law on the sites is a probability measure. -/
private theorem tms_prob : IsProbabilityMeasure (stdGauss (Site l)) := by
  unfold stdGauss; infer_instance

/-- A coordinate of a standard Gaussian vector is standard Gaussian. -/
private theorem tms_eval (y : Site l) :
    MeasurePreserving (fun w : Site l → ℝ => w y) (stdGauss (Site l)) (gaussianReal 0 1) :=
  measurePreserving_eval (fun _ : Site l => gaussianReal 0 1) y

/-- The natural powers of a coordinate are integrable. -/
private theorem tms_int_pow (y : Site l) (p : ℕ) :
    Integrable (fun w : Site l → ℝ => w y ^ p) (stdGauss (Site l)) := by
  have hp : Integrable (fun x : ℝ => x ^ p) (gaussianReal 0 1) := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · subst h0; simp
    · have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) ((p : ℕ) : ENNReal)
        (by simp)).integrable_norm_pow h0.ne'
      refine h.mono' (continuous_pow p).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      simp [Real.norm_eq_abs]
  exact ((tms_eval y).integrable_comp (continuous_pow p).aestronglyMeasurable).2 hp

/-- The integral of a function of one coordinate. -/
private theorem tms_int_coord (y : Site l) (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ w : Site l → ℝ, f (w y) ∂(stdGauss (Site l)) = ∫ x, f x ∂(gaussianReal 0 1) := by
  have h := integral_map (μ := stdGauss (Site l)) (tms_eval y).measurable.aemeasurable
    (f := f) hf.aestronglyMeasurable
  rw [(tms_eval y).map_eq] at h
  exact h.symm

/-- `E w_y = 0` and `E w_yw_{y'} = δ_{yy'}`. -/
private theorem tms_mean (y y' : Site l) :
    ∫ w : Site l → ℝ, w y ∂(stdGauss (Site l)) = 0 ∧
      ∫ w : Site l → ℝ, w y * w y' ∂(stdGauss (Site l)) = if y = y' then 1 else 0 := by
  have := tms_prob (l := l)
  have h0 : ∀ i : Site l, ∫ w : Site l → ℝ, w i ∂(stdGauss (Site l)) = 0 := fun i => by
    have h := tms_int_coord i id continuous_id
    simp only [id] at h
    rw [h]
    exact integral_id_gaussianReal
  refine ⟨h0 y, ?_⟩
  split_ifs with h
  · subst h
    have h2 := tms_int_coord y (fun x => x ^ 2) (continuous_pow 2)
    simp only [← sq]
    rw [h2]
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop)] at hv
    simpa [integral_id_gaussianReal] using hv
  · have hind : iIndepFun (fun i (x : Site l → ℝ) => x i) (stdGauss (Site l)) :=
      iIndepFun_pi (μ := fun _ : Site l => gaussianReal 0 1) (X := fun _ x => x)
        fun _ => aemeasurable_id
    have h3 := IndepFun.integral_mul_eq_mul_integral (hind.indepFun h)
      (measurable_pi_apply y).aestronglyMeasurable (measurable_pi_apply y').aestronglyMeasurable
    simp only [Pi.mul_apply] at h3
    rw [h3, h0, zero_mul]

/-- `‖w‖^p ≤ ∑_y |w_y|^p` for the sup norm. -/
private theorem tms_norm_pow_le (f : Site l → ℝ) (p : ℕ) :
    ‖f‖ ^ p ≤ ∑ y, |f y| ^ p := by
  obtain ⟨y₀, hy₀⟩ := Finite.exists_max fun y => |f y|
  have hn : ‖f‖ ≤ |f y₀| :=
    (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun y => by
      rw [Real.norm_eq_abs]; exact hy₀ y
  calc ‖f‖ ^ p ≤ |f y₀| ^ p := pow_le_pow_left₀ (norm_nonneg _) hn p
    _ ≤ ∑ y, |f y| ^ p :=
      Finset.single_le_sum (f := fun y => |f y| ^ p) (fun y _ => by positivity)
        (Finset.mem_univ y₀)

/-- `1 + ‖w‖⁴` is integrable with integral at most `1 + 3N`. -/
private theorem tms_four (l : ℕ) [NeZero l] :
    Integrable (fun w : Site l → ℝ => 1 + ∑ y, w y ^ 4) (stdGauss (Site l)) ∧
      ∫ w : Site l → ℝ, (1 + ∑ y, w y ^ 4) ∂(stdGauss (Site l)) =
        1 + 3 * (Fintype.card (Site l) : ℝ) ∧
      ∀ w : Site l → ℝ, ‖w‖ ^ 4 ≤ ∑ y, w y ^ 4 := by
  have := tms_prob (l := l)
  have hi : Integrable (fun w : Site l → ℝ => ∑ y, w y ^ 4) (stdGauss (Site l)) :=
    integrable_finsetSum _ fun y _ => tms_int_pow y 4
  refine ⟨(integrable_const 1).add hi, ?_, fun w => ?_⟩
  · rw [integral_add (integrable_const 1) hi, integral_finsetSum _ fun y _ => tms_int_pow y 4]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl fun y _ => (tms_int_coord y (fun x => x ^ 4) (continuous_pow 4)).trans
      tms_gauss_four]
    simp [mul_comm]
  · refine (tms_norm_pow_le w 4).trans_eq (Finset.sum_congr rfl fun y _ => ?_)
    rw [pow_abs, abs_of_nonneg (by positivity)]

end Gauss

/-! ### One Gaussian grid step of a `C³` function -/

section Step

variable {F' G' H' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup G']
  [NormedSpace ℝ G'] [NormedAddCommGroup H'] [NormedSpace ℝ H']

/-- The step ball of radius `R` around `p` in the norm `‖Z‖ + |s|` is open and convex. -/
private theorem tms_W (p : (Site l → ℝ) × ℝ) (R : ℝ) :
    IsOpen {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < R} ∧
      Convex ℝ {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < R} := by
  refine ⟨isOpen_lt (by fun_prop) continuous_const, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  obtain rfl : b = 1 - a := by linarith
  have e1 : (a • x + (1 - a) • y).1 - p.1 = a • (x.1 - p.1) + (1 - a) • (y.1 - p.1) := by
    simp only [Prod.fst_add, Prod.smul_fst]; module
  have e2 : (a • x + (1 - a) • y).2 - p.2 = a * (x.2 - p.2) + (1 - a) * (y.2 - p.2) := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
  have n1 : ‖(a • x + (1 - a) • y).1 - p.1‖ ≤ a * ‖x.1 - p.1‖ + (1 - a) * ‖y.1 - p.1‖ := by
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have n2 : |(a • x + (1 - a) • y).2 - p.2| ≤ a * |x.2 - p.2| + (1 - a) * |y.2 - p.2| := by
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have : a * (‖x.1 - p.1‖ + |x.2 - p.2|) + (1 - a) * (‖y.1 - p.1‖ + |y.2 - p.2|) < R := by
    rcases ha.eq_or_lt with h | h
    · subst h; simpa using hy
    · nlinarith
  linarith

/-- The iterated derivative of `y ↦ X(Ly + c)` at a point where `X` is smooth on an open set. -/
private theorem tms_iFD_affine (L : F' →L[ℝ] G') (c : G') {X : G' → H'} {W : Set G'}
    (hW : IsOpen W) {n : WithTop ℕ∞} (hX : ContDiffOn ℝ n X W) {x : F'} (hx : L x + c ∈ W)
    {i : ℕ} (hi : (i : WithTop ℕ∞) ≤ n) :
    iteratedFDeriv ℝ i (fun y => X (L y + c)) x =
      (iteratedFDeriv ℝ i X (L x + c)).compContinuousLinearMap (fun _ => L) := by
  have hW' : IsOpen ((· + c) ⁻¹' W) := hW.preimage (continuous_id.add continuous_const)
  have hX' : ContDiffOn ℝ n (fun z => X (z + c)) ((· + c) ⁻¹' W) :=
    hX.comp (contDiff_id.add contDiff_const).contDiffOn (fun z hz => hz)
  have hpre : IsOpen (L ⁻¹' ((· + c) ⁻¹' W)) := hW'.preimage L.continuous
  have hx' : x ∈ L ⁻¹' ((· + c) ⁻¹' W) := hx
  have hx'' : L x ∈ (· + c) ⁻¹' W := hx
  have e : (fun y => X (L y + c)) = (fun z => X (z + c)) ∘ L := rfl
  rw [e, ← iteratedFDerivWithin_of_isOpen i hpre hx',
    L.iteratedFDerivWithin_comp_right hX' hW'.uniqueDiffOn hpre.uniqueDiffOn hx'' hi,
    iteratedFDerivWithin_of_isOpen i hW' hx'', iteratedFDeriv_comp_add_right]

/-- Composition with an affine map of linear part of norm at most `1` does not increase the
norms of the iterated derivatives. -/
private theorem tms_affine_norm (L : F' →L[ℝ] G') (hL : ‖L‖ ≤ 1) (c : G') {X : G' → H'}
    {W : Set G'} (hW : IsOpen W) (hX : ContDiffOn ℝ 3 X W) {x : F'} (hx : L x + c ∈ W)
    {i : ℕ} (hi : i ≤ 3) :
    ‖iteratedFDeriv ℝ i (fun y => X (L y + c)) x‖ ≤ ‖iteratedFDeriv ℝ i X (L x + c)‖ := by
  rw [tms_iFD_affine L c hW hX hx (by exact_mod_cast hi)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hL)

/-- The `Z`-slice of a function of the state has iterated derivatives at most those of the
function. -/
private theorem tms_sliceZ_norm {X : (Site l → ℝ) × ℝ → ℂ} {W : Set ((Site l → ℝ) × ℝ)}
    (hW : IsOpen W) (hX : ContDiffOn ℝ 3 X W) {p : (Site l → ℝ) × ℝ} (hp : p ∈ W) {i : ℕ}
    (hi : i ≤ 3) :
    ‖iteratedFDeriv ℝ i (fun Z => X (Z, p.2)) p.1‖ ≤ ‖iteratedFDeriv ℝ i X p‖ := by
  have e : (fun Z => X (Z, p.2)) = fun Z =>
      X (ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ Z + ((0 : Site l → ℝ), p.2)) := by
    funext Z; simp
  have hx : ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ p.1 + ((0 : Site l → ℝ), p.2) = p := by
    simp
  rw [e]
  have h := tms_affine_norm (ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ)
    (ContinuousLinearMap.norm_inl_le_one ℝ (Site l → ℝ) ℝ) ((0 : Site l → ℝ), p.2) hW hX (hx ▸ hp) hi
  rwa [hx] at h

/-- The `s`-slice of a function of the state has derivative at most that of the function. -/
private theorem tms_sliceS_norm {X : (Site l → ℝ) × ℝ → ℂ} {W : Set ((Site l → ℝ) × ℝ)}
    (hW : IsOpen W) (hX : ContDiffOn ℝ 3 X W) {p : (Site l → ℝ) × ℝ} (hp : p ∈ W) :
    ‖deriv (fun s => X (p.1, s)) p.2‖ ≤ ‖iteratedFDeriv ℝ 1 X p‖ := by
  have e : (fun s => X (p.1, s)) = fun s =>
      X (ContinuousLinearMap.inr ℝ (Site l → ℝ) ℝ s + (p.1, (0 : ℝ))) := by
    funext s; simp
  have hx : ContinuousLinearMap.inr ℝ (Site l → ℝ) ℝ p.2 + (p.1, (0 : ℝ)) = p := by
    simp
  have h := tms_affine_norm (ContinuousLinearMap.inr ℝ (Site l → ℝ) ℝ)
    (ContinuousLinearMap.norm_inr_le_one ℝ (Site l → ℝ) ℝ) (p.1, (0 : ℝ)) hW hX (hx ▸ hp) (i := 1)
    (by norm_num)
  rw [hx, ← e] at h
  rw [← fderiv_apply_one_eq_deriv]
  refine ((fderiv ℝ (fun s => X (p.1, s)) p.2).le_opNorm 1).trans ?_
  rw [norm_one, mul_one, ← norm_iteratedFDeriv_one]
  exact h

/-- A continuous bilinear form in coordinates:
`D[c, c] = ∑_{y,y′} c_y c_{y′} D[e_y, e_{y′}]`. -/
private theorem tms_bilin (D : (Site l → ℝ) →L[ℝ] (Site l → ℝ) →L[ℝ] ℂ) (c : Site l → ℝ) :
    D c c = ∑ y, ∑ y', (c y : ℂ) * (c y' : ℂ) * D (Pi.single y 1) (Pi.single y' 1) := by
  have hc : c = ∑ y, c y • (Pi.single y 1 : Site l → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single c]
    refine Finset.sum_congr rfl fun y _ => ?_
    ext x
    simp [Pi.single_apply]
  conv_lhs => rw [hc]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  ring

/-- A continuous linear form in coordinates: `L c = ∑_y c_y L e_y`. -/
private theorem tms_lin (L : (Site l → ℝ) →L[ℝ] ℂ) (c : Site l → ℝ) :
    L c = ∑ y, (c y : ℂ) * L (Pi.single y 1) := by
  have hc : c = ∑ y, c y • (Pi.single y 1 : Site l → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single c]
    refine Finset.sum_congr rfl fun y _ => ?_
    ext x
    simp [Pi.single_apply]
  conv_lhs => rw [hc]
  simp only [map_sum, map_smul, Complex.real_smul]


/-- `B(e_y, e_y)`-type values of a bilinear map at unit vectors are at most its norm. -/
private theorem tms_single_norm (y : Site l) : ‖(Pi.single y 1 : Site l → ℝ)‖ = 1 := by
  rw [Pi.norm_single, norm_one]

/-- The polynomial bounds of the one-step estimate. -/
private theorem tms_poly (a : ℝ) :
    8 * a ^ 3 + 1 ≤ 9 * (1 + a ^ 4) ∧
      2 * (1 + a + a ^ 2) * (2 * a + 1) ^ 2 ≤ 48 * (1 + a ^ 4) := by
  constructor
  · nlinarith [sq_nonneg (a ^ 2 - 1), sq_nonneg (a - 1), sq_nonneg a, sq_nonneg (a ^ 2 - a),
      sq_nonneg (a + 1)]
  · nlinarith [sq_nonneg (a ^ 2 - 1), sq_nonneg (a - 1), sq_nonneg a, sq_nonneg (a ^ 2 - a),
      sq_nonneg (a ^ 2 - a - 1), sq_nonneg (a + 1), sq_nonneg (a ^ 2 + a)]

set_option maxHeartbeats 1000000 in -- the Taylor step, the cut and the Gaussian means in one proof
/-- One Gaussian grid step of a function `X` of the state that is `C³` on the step ball of
radius `R` around `p`, with iterated derivatives of order `0` to `3` at most `K` there: for a
time step `Δs ∈ [0, 1]`, a variance `v` with `|v − β_sΔs| ≤ β_sΔs²/2`, `β_s ≤ 1`, and a cut
radius `0 < r ≤ min(R, 1)`, the Gaussian mean of the cut increment
`1_{‖√v w‖_∞ + Δs < r}(X(p + (√v w, Δs)) − X(p))` is `Δs·𝓛X(p)` up to
`200(N + 2)²KΔs^{3/2}/r²`, `N` the number of sites (the one-step expansion in the proof of
(13.27)). -/
theorem typicalMixtureSteps_step {X : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    {R r K γ v Δs : ℝ}
    (hX : ContDiffOn ℝ 3 X {q | ‖q.1 - p.1‖ + |q.2 - p.2| < R})
    (hK : ∀ q : (Site l → ℝ) × ℝ, ‖q.1 - p.1‖ + |q.2 - p.2| < R → ∀ j ≤ (3 : ℕ),
      ‖iteratedFDeriv ℝ j X q‖ ≤ K)
    (hr0 : 0 < r) (hrR : r ≤ R) (hr1 : r ≤ 1) (hγ : 0 ≤ γ) (hβ : remVar γ p.2 ≤ 1)
    (hΔ0 : 0 ≤ Δs) (hΔ1 : Δs ≤ 1)
    (hv : |v - remVar γ p.2 * Δs| ≤ remVar γ p.2 * Δs ^ 2 / 2) :
    Integrable (fun w : Site l → ℝ =>
      if ‖Real.sqrt v • w‖ + Δs < r then X (p.1 + Real.sqrt v • w, p.2 + Δs) - X p else 0)
      (stdGauss (Site l)) ∧
    ‖(∫ w, (if ‖Real.sqrt v • w‖ + Δs < r then X (p.1 + Real.sqrt v • w, p.2 + Δs) - X p
        else 0) ∂(stdGauss (Site l))) - (Δs : ℂ) * gen γ X p‖ ≤
      200 * ((Fintype.card (Site l) : ℝ) + 2) ^ 2 * K * Real.sqrt Δs ^ 3 / r ^ 2 := by
  have := tms_prob (l := l)
  set N : ℝ := (Fintype.card (Site l) : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set W := {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < R} with hWdef
  obtain ⟨hWo, hWc⟩ := tms_W p R
  have hpW : p ∈ W := by
    simp only [hWdef, Set.mem_ofPred_eq, sub_self, norm_zero, abs_zero, add_zero]
    linarith
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK p hpW 0 (by norm_num))
  set β := remVar γ p.2 with hβdef
  have hβ0 : 0 ≤ β := mul_nonneg hγ (Real.exp_pos _).le
  have hv0 : 0 ≤ v := by
    have h1 := (abs_le.mp hv).1
    nlinarith [mul_nonneg hβ0 hΔ0, mul_nonneg (mul_nonneg hβ0 hΔ0) (sub_nonneg.2 hΔ1)]
  have hv2 : v ≤ 2 * Δs := by
    have h1 := (abs_le.mp hv).2
    nlinarith [mul_nonneg hβ0 hΔ0, mul_nonneg (sub_nonneg.2 hβ) hΔ0,
      mul_nonneg (mul_nonneg hβ0 hΔ0) hΔ0, mul_nonneg (mul_nonneg (sub_nonneg.2 hβ) hΔ0) hΔ0]
  set σ := Real.sqrt Δs with hσ
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ2 : σ ^ 2 = Δs := Real.sq_sqrt hΔ0
  have hσ1 : σ ≤ 1 := by nlinarith
  have hsv0 : 0 ≤ Real.sqrt v := Real.sqrt_nonneg _
  have hsv2 : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv0
  have hsv : Real.sqrt v ≤ 2 * σ := by nlinarith
  -- the slices and their derivatives
  set L := fderiv ℝ (fun Z => X (Z, p.2)) p.1 with hLdef
  set B := fderiv ℝ (fderiv ℝ (fun Z => X (Z, p.2))) p.1 with hBdef
  have hD2 : ∀ h : Site l → ℝ,
      iteratedFDeriv ℝ 2 (fun Z => X (Z, p.2)) p.1 (fun _ => h) = B h h := fun h => by
    rw [iteratedFDeriv_two_apply]
  have hLn : ‖L‖ ≤ K := by
    rw [hLdef, ← norm_iteratedFDeriv_one]
    exact (tms_sliceZ_norm hWo hX hpW (by norm_num)).trans (hK p hpW 1 (by norm_num))
  have hBn : ‖B‖ ≤ K := by
    have e : ‖B‖ = ‖iteratedFDeriv ℝ 2 (fun Z => X (Z, p.2)) p.1‖ := by
      rw [hBdef, ← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv,
        norm_iteratedFDeriv_zero]
    rw [e]
    exact (tms_sliceZ_norm hWo hX hpW (by norm_num)).trans (hK p hpW 2 (by norm_num))
  have hBb : ∀ a b : Site l → ℝ, ‖B a b‖ ≤ K * ‖a‖ * ‖b‖ := fun a b =>
    (B.le_opNorm₂ a b).trans (by gcongr)
  have hLb : ∀ a : Site l → ℝ, ‖L a‖ ≤ K * ‖a‖ := fun a => (L.le_opNorm a).trans (by gcongr)
  set tr : ℂ := ∑ y, B (Pi.single y 1) (Pi.single y 1) with htr
  have htrn : ‖tr‖ ≤ N * K := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ y, ‖B (Pi.single y 1) (Pi.single y 1)‖ ≤ ∑ _y : Site l, K := Finset.sum_le_sum
          fun y _ => (hBb _ _).trans (by rw [tms_single_norm, mul_one, mul_one])
      _ = N * K := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hgen_eq : gen γ X p = deriv (fun s => X (p.1, s)) p.2 + ((β / 2 : ℝ) : ℂ) * tr := by
    simp only [gen, hD2, htr, hβdef]
  have hgen : ‖gen γ X p‖ ≤ (1 + N) * K := by
    rw [hgen_eq]
    have h1 : ‖deriv (fun s => X (p.1, s)) p.2‖ ≤ K :=
      (tms_sliceS_norm hWo hX hpW).trans (hK p hpW 1 (by norm_num))
    have h2 : ‖((β / 2 : ℝ) : ℂ) * tr‖ ≤ N * K := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc β / 2 * ‖tr‖ ≤ 1 * (N * K) := mul_le_mul (by linarith) htrn (norm_nonneg _)
            zero_le_one
        _ = N * K := one_mul _
    calc _ ≤ ‖deriv (fun s => X (p.1, s)) p.2‖ + ‖((β / 2 : ℝ) : ℂ) * tr‖ := norm_add_le _ _
      _ ≤ K + N * K := add_le_add h1 h2
      _ = (1 + N) * K := by ring
  have hDiag : ∑ y, iteratedFDeriv ℝ 2 (fun Z => X (Z, p.2)) p.1 (fun _ => Pi.single y 1) = tr := by
    simp only [hD2, htr]
  clear_value tr B L β σ N
  -- the second-order part of the step
  set T : (Site l → ℝ) → ℂ := fun w => (Δs : ℂ) * gen γ X p + L (Real.sqrt v • w) +
    (1 / 2 : ℂ) * (B (Real.sqrt v • w) (Real.sqrt v • w) - (v : ℂ) * tr) with hTdef
  have hTexp : ∀ w, T w = ((Δs : ℂ) * gen γ X p - (1 / 2 : ℂ) * (v : ℂ) * tr) +
      (∑ y, ((w y : ℝ) : ℂ) * ((Real.sqrt v : ℂ) * L (Pi.single y 1))) +
      ∑ y, ∑ y', ((w y * w y' : ℝ) : ℂ) *
        ((1 / 2 : ℂ) * (v : ℂ) * B (Pi.single y 1) (Pi.single y' 1)) := fun w => by
    have hsvc : (Real.sqrt v : ℂ) * (Real.sqrt v : ℂ) = (v : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, hsv2]
    simp only [hTdef]
    rw [tms_lin L, tms_bilin B]
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    have e1 : ∑ y, ∑ y', (Real.sqrt v : ℂ) * (w y : ℂ) * ((Real.sqrt v : ℂ) * (w y' : ℂ)) *
        B (Pi.single y 1) (Pi.single y' 1) = ∑ y, ∑ y', (w y : ℂ) * (w y' : ℂ) *
          ((v : ℂ) * B (Pi.single y 1) (Pi.single y' 1)) :=
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by
        rw [← hsvc]; ring
    rw [e1]
    simp only [Finset.mul_sum, mul_sub]
    have e2 : ∀ y y', (1 / 2 : ℂ) * ((w y : ℂ) * (w y' : ℂ) *
        ((v : ℂ) * B (Pi.single y 1) (Pi.single y' 1))) =
        (w y : ℂ) * (w y' : ℂ) * ((1 / 2 : ℂ) * (v : ℂ) * B (Pi.single y 1) (Pi.single y' 1)) :=
      fun y y' => by ring
    simp only [e2]
    have e3 : ∀ y, (Real.sqrt v : ℂ) * (w y : ℂ) * L (Pi.single y 1) =
        (w y : ℂ) * ((Real.sqrt v : ℂ) * L (Pi.single y 1)) := fun y => by ring
    simp only [e3]
    ring
  -- integrability of the polynomial part
  have hint1 : ∀ y : Site l, Integrable (fun w : Site l → ℝ => w y) (stdGauss (Site l)) :=
    fun y => by simpa using tms_int_pow y 1
  have hint2 : ∀ y y' : Site l, Integrable (fun w : Site l → ℝ => w y * w y')
      (stdGauss (Site l)) := fun y y' => by
    refine ((tms_int_pow y 2).add (tms_int_pow y' 2)).mono'
      ((measurable_pi_apply y).mul (measurable_pi_apply y')).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply]
    rw [abs_mul]
    nlinarith [sq_nonneg (|w y| - |w y'|), sq_abs (w y), sq_abs (w y')]
  set c0 : ℂ := (Δs : ℂ) * gen γ X p - (1 / 2 : ℂ) * (v : ℂ) * tr with hc0
  set a : Site l → ℂ := fun y => (Real.sqrt v : ℂ) * L (Pi.single y 1) with ha
  set b : Site l → Site l → ℂ := fun y y' =>
    (1 / 2 : ℂ) * (v : ℂ) * B (Pi.single y 1) (Pi.single y' 1) with hb
  have i1 : Integrable (fun w : Site l → ℝ => ∑ y, ((w y : ℝ) : ℂ) * a y) (stdGauss (Site l)) :=
    integrable_finsetSum (f := fun y (w : Site l → ℝ) => ((w y : ℝ) : ℂ) * a y) _
      fun y _ => (hint1 y).ofReal.mul_const _
  have i2y : ∀ y, Integrable (fun w : Site l → ℝ => ∑ y', ((w y * w y' : ℝ) : ℂ) * b y y')
      (stdGauss (Site l)) := fun y =>
    integrable_finsetSum (f := fun y' (w : Site l → ℝ) => ((w y * w y' : ℝ) : ℂ) * b y y') _
      fun y' _ => (hint2 y y').ofReal.mul_const _
  have i2 : Integrable (fun w : Site l → ℝ => ∑ y, ∑ y', ((w y * w y' : ℝ) : ℂ) * b y y')
      (stdGauss (Site l)) :=
    integrable_finsetSum (f := fun y (w : Site l → ℝ) => ∑ y', ((w y * w y' : ℝ) : ℂ) * b y y')
      _ fun y _ => i2y y
  have hTe : T = fun w => c0 + (∑ y, ((w y : ℝ) : ℂ) * a y) +
      ∑ y, ∑ y', ((w y * w y' : ℝ) : ℂ) * b y y' := funext hTexp
  have hTi : Integrable T (stdGauss (Site l)) := by
    rw [hTe]
    exact ((integrable_const _).add i1).add i2
  have hTint : ∫ w, T w ∂(stdGauss (Site l)) = (Δs : ℂ) * gen γ X p := by
    have i01 : Integrable (fun w : Site l → ℝ => c0 + ∑ y, ((w y : ℝ) : ℂ) * a y)
        (stdGauss (Site l)) := (integrable_const c0).add i1
    have s1 : ∫ w, (c0 + (∑ y, ((w y : ℝ) : ℂ) * a y) + ∑ y, ∑ y', ((w y * w y' : ℝ) : ℂ) * b y y')
        ∂(stdGauss (Site l)) = (∫ w, (c0 + ∑ y, ((w y : ℝ) : ℂ) * a y) ∂(stdGauss (Site l))) +
          ∫ w, (∑ y, ∑ y', ((w y * w y' : ℝ) : ℂ) * b y y') ∂(stdGauss (Site l)) :=
      integral_add i01 i2
    have s2 : ∫ w, (c0 + ∑ y, ((w y : ℝ) : ℂ) * a y) ∂(stdGauss (Site l)) =
        (∫ _w : Site l → ℝ, c0 ∂(stdGauss (Site l))) +
          ∫ w, (∑ y, ((w y : ℝ) : ℂ) * a y) ∂(stdGauss (Site l)) :=
      integral_add (integrable_const c0) i1
    have s3 : ∫ w, (∑ y, ((w y : ℝ) : ℂ) * a y) ∂(stdGauss (Site l)) =
        ∑ y, ∫ w : Site l → ℝ, ((w y : ℝ) : ℂ) * a y ∂(stdGauss (Site l)) :=
      integral_finsetSum _ fun y _ => (hint1 y).ofReal.mul_const _
    have s4 : ∫ w, (∑ y, ∑ y', ((w y * w y' : ℝ) : ℂ) * b y y') ∂(stdGauss (Site l)) =
        ∑ y, ∫ w : Site l → ℝ, (∑ y', ((w y * w y' : ℝ) : ℂ) * b y y') ∂(stdGauss (Site l)) :=
      integral_finsetSum _ fun y _ => i2y y
    rw [hTe]
    simp only []
    rw [s1, s2, s3, s4, integral_const]
    have e1 : ∀ y, ∫ w : Site l → ℝ, ((w y : ℝ) : ℂ) * a y ∂(stdGauss (Site l)) = 0 := fun y => by
      rw [integral_mul_const, integral_complex_ofReal, (tms_mean y y).1, Complex.ofReal_zero, zero_mul]
    have e2 : ∀ y, ∫ w : Site l → ℝ, ∑ y', ((w y * w y' : ℝ) : ℂ) * b y y' ∂(stdGauss (Site l)) =
        b y y := fun y => by
      rw [integral_finsetSum _ fun y' _ => (hint2 y y').ofReal.mul_const _]
      have e3 : ∀ y', ∫ w : Site l → ℝ, ((w y * w y' : ℝ) : ℂ) * b y y' ∂(stdGauss (Site l)) =
          if y = y' then b y y' else 0 := fun y' => by
        rw [integral_mul_const, integral_complex_ofReal, (tms_mean y y').2]
        split_ifs <;> simp
      simp only [e3, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_congr rfl fun y _ => e1 y, Finset.sum_congr rfl fun y _ => e2 y]
    simp only [Finset.sum_const_zero, add_zero, probReal_univ, one_smul, hc0, hb, htr]
    rw [Finset.mul_sum]
    ring
  -- the step set
  set S := {w : Site l → ℝ | ‖Real.sqrt v • w‖ + Δs < r} with hSdef
  have hSo : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  have hSm : MeasurableSet S := hSo.measurableSet
  have hnorm : ∀ w : Site l → ℝ, ‖Real.sqrt v • w‖ = Real.sqrt v * ‖w‖ := fun w => by
    rw [norm_smul, Real.norm_of_nonneg hsv0]
  have hqW : ∀ w ∈ S, (p.1 + Real.sqrt v • w, p.2 + Δs) ∈ W := fun w hw => by
    simp only [hWdef, Set.mem_ofPred_eq, add_sub_cancel_left, abs_of_nonneg hΔ0]
    exact lt_of_lt_of_le hw hrR
  set f : (Site l → ℝ) → ℂ := fun w =>
    if ‖Real.sqrt v • w‖ + Δs < r then X (p.1 + Real.sqrt v • w, p.2 + Δs) - X p else 0
    with hfdef
  have hfpw : f = S.piecewise (fun w => X (p.1 + Real.sqrt v • w, p.2 + Δs) - X p)
      (fun _ => 0) := by
    funext w
    simp only [hfdef, Set.piecewise, hSdef, Set.mem_ofPred_eq]
  have hfm : Measurable f := by
    rw [hfpw]
    refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hSm
    refine ContinuousOn.sub ?_ continuousOn_const
    refine (hX.continuousOn).comp (Continuous.continuousOn (by fun_prop)) fun w hw => hqW w hw
  have hfb : ∀ w, ‖f w‖ ≤ 2 * K := fun w => by
    simp only [hfdef]
    split_ifs with h
    · have h1 : ‖X (p.1 + Real.sqrt v • w, p.2 + Δs)‖ ≤ K := by
        have := hK _ (hqW w h) 0 (by norm_num)
        rwa [norm_iteratedFDeriv_zero] at this
      have h2 : ‖X p‖ ≤ K := by
        have := hK p hpW 0 (by norm_num)
        rwa [norm_iteratedFDeriv_zero] at this
      calc _ ≤ ‖X (p.1 + Real.sqrt v • w, p.2 + Δs)‖ + ‖X p‖ := norm_sub_le _ _
        _ ≤ 2 * K := by linarith
    · rw [norm_zero]; linarith
  have hfi : Integrable f (stdGauss (Site l)) :=
    Integrable.of_bound hfm.aestronglyMeasurable (2 * K) (ae_of_all _ hfb)
  refine ⟨hfi, ?_⟩
  -- the decomposition `f = E₁ + T − E₂`
  set E2 : (Site l → ℝ) → ℂ := Sᶜ.indicator T with hE2
  have hE2i : Integrable E2 (stdGauss (Site l)) := hTi.indicator hSm.compl
  set E1 : (Site l → ℝ) → ℂ := fun w => f w - (T w - E2 w) with hE1
  have hE1i : Integrable E1 (stdGauss (Site l)) := hfi.sub (hTi.sub hE2i)
  have hdec : ∫ w, f w ∂(stdGauss (Site l)) - (Δs : ℂ) * gen γ X p =
      ∫ w, E1 w ∂(stdGauss (Site l)) - ∫ w, E2 w ∂(stdGauss (Site l)) := by
    have hfe : f = fun w => E1 w + (T w - E2 w) := funext fun w => by simp only [hE1]; ring
    have s1 : ∫ w, (E1 w + (T w - E2 w)) ∂(stdGauss (Site l)) =
        (∫ w, E1 w ∂(stdGauss (Site l))) + ∫ w, (T w - E2 w) ∂(stdGauss (Site l)) :=
      integral_add hE1i (hTi.sub hE2i)
    have s2 : ∫ w, (T w - E2 w) ∂(stdGauss (Site l)) =
        (∫ w, T w ∂(stdGauss (Site l))) - ∫ w, E2 w ∂(stdGauss (Site l)) :=
      integral_sub hTi hE2i
    rw [hfe, s1, s2, hTint]
    ring
  -- pointwise bounds
  set M : (Site l → ℝ) → ℝ := fun w => 1 + ∑ y, w y ^ 4 with hMdef
  obtain ⟨hMi, hMint, hM4⟩ := tms_four l
  have hM1 : ∀ w, 1 + ‖w‖ ^ 4 ≤ M w := fun w => by simp only [hMdef]; linarith [hM4 w]
  have hb1 : ∀ w, ‖E1 w‖ ≤ 9 * (2 + N) * K * σ ^ 3 * M w := fun w => by
    have ha := norm_nonneg w
    by_cases hw : w ∈ S
    · have hE : E1 w = X (p.1 + Real.sqrt v • w, p.2 + Δs) - X p - T w := by
        have h1 : E2 w = 0 := Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hw) _
        have h2 : f w = X (p.1 + Real.sqrt v • w, p.2 + Δs) - X p := ite_eq_left_iff.mpr
          fun h => absurd hw h
        simp only [hE1, h1, h2, sub_zero]
      have htay := branch_step_taylor (X := X) (W := W) (p := p)
        (q := (p.1 + Real.sqrt v • w, p.2 + Δs)) (K := K) (v := v) hWo hWc hX hpW (hqW w hw)
        (fun q hq => ⟨hK q hq 2 (by norm_num), hK q hq 3 (by norm_num)⟩) hγ
        (by simp [hΔ0]) (by simp [hΔ1]) (by rw [← hβdef]; simpa using hv)
      simp only [add_sub_cancel_left] at htay
      rw [← hN, ← hβdef, ← hLdef, hD2, hDiag] at htay
      have e3 : Δs ^ (3 / 2 : ℝ) = σ ^ 3 := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hΔ0 (by norm_num),
          Real.rpow_one, ← Real.sqrt_eq_rpow, ← hσ2, Real.sqrt_sq hσ0]
        ring
      rw [hE]
      have hsub : ‖X (p.1 + Real.sqrt v • w, p.2 + Δs) - X p - T w‖ ≤
          (2 + N * β) * K * (‖Real.sqrt v • w‖ ^ 3 + σ ^ 3) := by
        rw [← e3]
        convert htay using 2
        simp only [hTdef]
        ring
      refine hsub.trans ?_
      have hh : ‖Real.sqrt v • w‖ ≤ 2 * σ * ‖w‖ := by
        rw [hnorm]; exact mul_le_mul_of_nonneg_right hsv ha
      have hh3 : ‖Real.sqrt v • w‖ ^ 3 ≤ 8 * σ ^ 3 * ‖w‖ ^ 3 := by
        calc _ ≤ (2 * σ * ‖w‖) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hh 3
          _ = 8 * σ ^ 3 * ‖w‖ ^ 3 := by ring
      have hp1 := (tms_poly ‖w‖).1
      have hNβ : 2 + N * β ≤ 2 + N := by
        have := mul_le_mul_of_nonneg_left hβ hN0
        linarith
      calc (2 + N * β) * K * (‖Real.sqrt v • w‖ ^ 3 + σ ^ 3)
          ≤ (2 + N) * K * (σ ^ 3 * (8 * ‖w‖ ^ 3 + 1)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hNβ hK0) ?_
              (by positivity) (by positivity)
            linarith
        _ ≤ (2 + N) * K * (σ ^ 3 * (9 * M w)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
              (by positivity)
            linarith [hM1 w]
        _ = 9 * (2 + N) * K * σ ^ 3 * M w := by ring
    · have h1 : E2 w = T w := Set.indicator_of_mem hw _
      have h2 : f w = 0 := ite_eq_right_iff.mpr fun h => absurd h hw
      simp only [hE1, h1, h2, sub_self, norm_zero]
      have := (hM1 w)
      positivity
  have hb2 : ∀ w, ‖E2 w‖ ≤ 48 * (1 + N) * K * σ ^ 3 * M w / r ^ 2 := fun w => by
    have ha := norm_nonneg w
    by_cases hw : w ∈ S
    · have h1 : E2 w = 0 := Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hw) _
      rw [h1, norm_zero]
      have := hM1 w
      positivity
    · have h1 : E2 w = T w := Set.indicator_of_mem hw _
      rw [h1]
      have hbig : r ≤ σ * (2 * ‖w‖ + 1) := by
        have : r ≤ ‖Real.sqrt v • w‖ + Δs := not_lt.mp hw
        rw [hnorm] at this
        nlinarith [mul_le_mul_of_nonneg_right hsv ha]
      have hTb : ‖T w‖ ≤ (1 + N) * K * σ * (2 * (1 + ‖w‖ + ‖w‖ ^ 2)) := by
        simp only [hTdef]
        have hh : ‖Real.sqrt v • w‖ ≤ 2 * σ * ‖w‖ := by
          rw [hnorm]; exact mul_le_mul_of_nonneg_right hsv ha
        have t1 : ‖(Δs : ℂ) * gen γ X p‖ ≤ σ ^ 2 * ((1 + N) * K) := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔ0, ← hσ2]
          exact mul_le_mul_of_nonneg_left hgen (by positivity)
        have t2 : ‖L (Real.sqrt v • w)‖ ≤ K * (2 * σ * ‖w‖) :=
          (hLb _).trans (mul_le_mul_of_nonneg_left hh hK0)
        have t3 : ‖B (Real.sqrt v • w) (Real.sqrt v • w)‖ ≤ K * (2 * σ * ‖w‖) ^ 2 := by
          refine (hBb _ _).trans ?_
          rw [mul_assoc, ← sq]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 2) hK0
        have t4 : ‖(v : ℂ) * tr‖ ≤ 2 * σ ^ 2 * (N * K) := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hv0]
          exact mul_le_mul (by rw [hσ2]; exact hv2) htrn (norm_nonneg _) (by positivity)
        have t5 : ‖(1 / 2 : ℂ) * (B (Real.sqrt v • w) (Real.sqrt v • w) - (v : ℂ) * tr)‖ ≤
            (1 / 2) * (K * (2 * σ * ‖w‖) ^ 2 + 2 * σ ^ 2 * (N * K)) := by
          rw [norm_mul]
          have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
          rw [this]
          exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add t3 t4))
            (by norm_num)
        calc _ ≤ ‖(Δs : ℂ) * gen γ X p + L (Real.sqrt v • w)‖ + ‖(1 / 2 : ℂ) *
              (B (Real.sqrt v • w) (Real.sqrt v • w) - (v : ℂ) * tr)‖ := norm_add_le _ _
          _ ≤ σ ^ 2 * ((1 + N) * K) + K * (2 * σ * ‖w‖) +
              (1 / 2) * (K * (2 * σ * ‖w‖) ^ 2 + 2 * σ ^ 2 * (N * K)) :=
            add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t5
          _ ≤ (1 + N) * K * σ * (2 * (1 + ‖w‖ + ‖w‖ ^ 2)) := by
            have hKσ : 0 ≤ K * σ := mul_nonneg hK0 hσ0
            have e : σ ^ 2 * ((1 + N) * K) + K * (2 * σ * ‖w‖) +
                (1 / 2) * (K * (2 * σ * ‖w‖) ^ 2 + 2 * σ ^ 2 * (N * K)) =
                K * σ * (σ * (1 + N) + 2 * ‖w‖ + 2 * σ * ‖w‖ ^ 2 + σ * N) := by ring
            rw [e]
            have e2 : (1 + N) * K * σ * (2 * (1 + ‖w‖ + ‖w‖ ^ 2)) =
                K * σ * ((1 + N) * (2 * (1 + ‖w‖ + ‖w‖ ^ 2))) := by ring
            rw [e2]
            refine mul_le_mul_of_nonneg_left ?_ hKσ
            have h1σ : 0 ≤ 1 - σ := by linarith
            linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + N) h1σ, mul_nonneg hN0 h1σ,
              mul_nonneg hN0 ha, mul_nonneg (sq_nonneg ‖w‖) (by linarith : (0 : ℝ) ≤ 1 + N - σ)]
      have hr2 : 0 < r ^ 2 := by positivity
      have hone : 1 ≤ σ ^ 2 * (2 * ‖w‖ + 1) ^ 2 / r ^ 2 := by
        rw [le_div_iff₀ hr2, one_mul]
        calc r ^ 2 ≤ (σ * (2 * ‖w‖ + 1)) ^ 2 := pow_le_pow_left₀ hr0.le hbig 2
          _ = σ ^ 2 * (2 * ‖w‖ + 1) ^ 2 := by ring
      have hp2 := (tms_poly ‖w‖).2
      calc ‖T w‖ ≤ (1 + N) * K * σ * (2 * (1 + ‖w‖ + ‖w‖ ^ 2)) * 1 := by rw [mul_one]; exact hTb
        _ ≤ (1 + N) * K * σ * (2 * (1 + ‖w‖ + ‖w‖ ^ 2)) *
              (σ ^ 2 * (2 * ‖w‖ + 1) ^ 2 / r ^ 2) :=
            mul_le_mul_of_nonneg_left hone (by positivity)
        _ = (1 + N) * K * σ ^ 3 * (2 * (1 + ‖w‖ + ‖w‖ ^ 2) * (2 * ‖w‖ + 1) ^ 2) / r ^ 2 := by
            ring
        _ ≤ (1 + N) * K * σ ^ 3 * (48 * M w) / r ^ 2 := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
              hr2.le
            linarith [hM1 w]
        _ = 48 * (1 + N) * K * σ ^ 3 * M w / r ^ 2 := by ring
  -- integration
  have hMint' : ∫ w, M w ∂(stdGauss (Site l)) = 1 + 3 * N := by rw [hN]; exact hMint
  have hI1 : ‖∫ w, E1 w ∂(stdGauss (Site l))‖ ≤ 9 * (2 + N) * K * σ ^ 3 * (1 + 3 * N) := by
    refine (norm_integral_le_of_norm_le (hMi.const_mul (9 * (2 + N) * K * σ ^ 3))
      (ae_of_all _ hb1)).trans ?_
    rw [integral_const_mul, hMint']
  have hI2 : ‖∫ w, E2 w ∂(stdGauss (Site l))‖ ≤ 48 * (1 + N) * K * σ ^ 3 * (1 + 3 * N) / r ^ 2 := by
    refine (norm_integral_le_of_norm_le ((hMi.const_mul (48 * (1 + N) * K * σ ^ 3)).div_const
      (r ^ 2)) (ae_of_all _ hb2)).trans ?_
    rw [integral_div, integral_const_mul, hMint']
  have hr2 : 0 < r ^ 2 := by positivity
  have hr21 : r ^ 2 ≤ 1 := by nlinarith
  rw [show (∫ w, (if ‖Real.sqrt v • w‖ + Δs < r then X (p.1 + Real.sqrt v • w, p.2 + Δs) - X p
      else 0) ∂(stdGauss (Site l))) = ∫ w, f w ∂(stdGauss (Site l)) from rfl, hdec]
  refine (norm_sub_le _ _).trans ((add_le_add hI1 hI2).trans ?_)
  have hKσ : 0 ≤ K * σ ^ 3 := by positivity
  rw [le_div_iff₀ hr2]
  have e : (9 * (2 + N) * K * σ ^ 3 * (1 + 3 * N) +
      48 * (1 + N) * K * σ ^ 3 * (1 + 3 * N) / r ^ 2) * r ^ 2 =
      K * σ ^ 3 * (9 * (2 + N) * (1 + 3 * N) * r ^ 2 + 48 * (1 + N) * (1 + 3 * N)) := by
    field_simp
  rw [e, show 200 * (N + 2) ^ 2 * K * σ ^ 3 = K * σ ^ 3 * (200 * (N + 2) ^ 2) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hKσ
  nlinarith [mul_le_mul_of_nonneg_left hr21 (by positivity : (0 : ℝ) ≤ 9 * (2 + N) * (1 + 3 * N))]

end Step


/-! ### Derivative caps of products, sums and conjugates -/

section Caps

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Caps of a product on an open set: if `f, g` are `C³` there with iterated derivatives of
order `0` to `3` at most `B_f, B_g`, then so is `fg` with cap `8B_fB_g`. -/
private theorem tms_cap_mul {W : Set E'} (hW : IsOpen W) {f g : E' → ℂ} {Bf Bg : ℝ}
    (hf : ContDiffOn ℝ 3 f W) (hfB : ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j f q‖ ≤ Bf)
    (hg : ContDiffOn ℝ 3 g W) (hgB : ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j g q‖ ≤ Bg) :
    ContDiffOn ℝ 3 (fun q => f q * g q) W ∧
      ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j (fun q => f q * g q) q‖ ≤ 8 * Bf * Bg := by
  refine ⟨hf.mul hg, fun q hq j hj => ?_⟩
  have hBf : 0 ≤ Bf := (norm_nonneg _).trans (hfB q hq 0 (by norm_num))
  have hBg : 0 ≤ Bg := (norm_nonneg _).trans (hgB q hq 0 (by norm_num))
  rw [← iteratedFDerivWithin_of_isOpen j hW hq]
  refine (norm_iteratedFDerivWithin_mul_le hf hg hW.uniqueDiffOn hq
    (by exact_mod_cast hj)).trans ?_
  have hterm : ∀ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f W q‖ *
      ‖iteratedFDerivWithin ℝ (j - i) g W q‖ ≤ (j.choose i : ℝ) * (Bf * Bg) := fun i hi => by
    have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedFDerivWithin_of_isOpen i hW hq, iteratedFDerivWithin_of_isOpen (j - i) hW hq,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hfB q hq i (hi'.trans hj))
      (hgB q hq (j - i) ((Nat.sub_le j i).trans hj)) (norm_nonneg _) hBf) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hsum : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = 2 ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  rw [hsum]
  have h2 : (2 : ℝ) ^ j ≤ 8 := by
    calc (2 : ℝ) ^ j ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hj
      _ = 8 := by norm_num
  nlinarith [mul_nonneg hBf hBg]

/-- Caps of a conjugate: `star ∘ f` has the caps of `f`. -/
private theorem tms_cap_star {W : Set E'} {f : E' → ℂ} {B : ℝ} (hf : ContDiffOn ℝ 3 f W)
    (hfB : ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j f q‖ ≤ B) :
    ContDiffOn ℝ 3 (fun q => star (f q)) W ∧
      ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j (fun q => star (f q)) q‖ ≤ B := by
  refine ⟨Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hf, fun q hq j hj => ?_⟩
  have e : (fun q => star (f q)) = Complex.conjLIE ∘ f := by
    funext q; simp [Complex.conjLIE_apply]
  rw [e, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]
  exact hfB q hq j hj

/-- Caps of a constant: `‖c‖`. -/
private theorem tms_cap_const {W : Set E'} (c : ℂ) :
    ContDiffOn ℝ 3 (fun _ : E' => c) W ∧
      ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j (fun _ : E' => c) q‖ ≤ ‖c‖ := by
  refine ⟨contDiffOn_const, fun q _ j _ => ?_⟩
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0; rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne h0.ne' c]; simp

/-- Caps of a sum on an open set: the sum of the caps. -/
private theorem tms_cap_add {W : Set E'} (hW : IsOpen W) {f g : E' → ℂ} {Bf Bg : ℝ}
    (hf : ContDiffOn ℝ 3 f W) (hfB : ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j f q‖ ≤ Bf)
    (hg : ContDiffOn ℝ 3 g W) (hgB : ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j g q‖ ≤ Bg) :
    ContDiffOn ℝ 3 (fun q => f q + g q) W ∧
      ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j (fun q => f q + g q) q‖ ≤ Bf + Bg := by
  refine ⟨hf.add hg, fun q hq j hj => ?_⟩
  have hfa : ContDiffAt ℝ j f q :=
    ((hf.contDiffAt (hW.mem_nhds hq)).of_le (by exact_mod_cast hj))
  have hga : ContDiffAt ℝ j g q :=
    ((hg.contDiffAt (hW.mem_nhds hq)).of_le (by exact_mod_cast hj))
  have e := iteratedFDeriv_add_apply hfa hga
  change ‖iteratedFDeriv ℝ j (f + g) q‖ ≤ _
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (hfB q hq j hj) (hgB q hq j hj))

/-- Caps of a finite combination `∑ c_i f_i` with constant coefficients on an open set:
`∑ ‖c_i‖ B_i`. -/
private theorem tms_cap_sum {W : Set E'} (hW : IsOpen W) {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) {f : ι → E' → ℂ} {B : ι → ℝ} (hf : ∀ i ∈ s, ContDiffOn ℝ 3 (f i) W)
    (hfB : ∀ i ∈ s, ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j (f i) q‖ ≤ B i) :
    ContDiffOn ℝ 3 (fun q => ∑ i ∈ s, c i * f i q) W ∧
      ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j (fun q => ∑ i ∈ s, c i * f i q) q‖ ≤
        ∑ i ∈ s, ‖c i‖ * B i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨contDiffOn_const, fun q _ j _ => by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0; simp
      · rw [iteratedFDeriv_const_of_ne h0.ne' (0 : ℂ)]; simp⟩
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfBa := hfB a (Finset.mem_insert_self a s)
    obtain ⟨ih1, ih2⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfB i (Finset.mem_insert_of_mem hi))
    obtain ⟨hc1, hc2⟩ := tms_cap_mul hW (tms_cap_const (W := W) (c a)).1
      (tms_cap_const (W := W) (c a)).2 hfa hfBa
    have h := tms_cap_add hW hc1 hc2 ih1 ih2
    simp only [Finset.sum_insert ha]
    refine ⟨h.1, fun q hq j hj => ?_⟩
    have hca : ContDiffAt ℝ j (fun x => c a * f a x) q :=
      ((contDiffAt_const.mul (hfa.contDiffAt (hW.mem_nhds hq))).of_le (by exact_mod_cast hj))
    have hcs : ‖iteratedFDeriv ℝ j (fun x => c a * f a x) q‖ ≤ ‖c a‖ * B a := by
      have e : (fun x => c a * f a x) = c a • f a := by funext x; simp
      rw [e, iteratedFDeriv_const_smul_apply ((hfa.contDiffAt (hW.mem_nhds hq)).of_le
        (by exact_mod_cast hj)), norm_smul]
      exact mul_le_mul_of_nonneg_left (hfBa q hq j hj) (norm_nonneg _)
    have hrest : ContDiffAt ℝ j (fun x => ∑ i ∈ s, c i * f i x) q :=
      ((ih1.contDiffAt (hW.mem_nhds hq)).of_le (by exact_mod_cast hj))
    have e := iteratedFDeriv_add_apply hca hrest
    change ‖iteratedFDeriv ℝ j ((fun x => c a * f a x) + fun x => ∑ i ∈ s, c i * f i x) q‖ ≤ _
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add hcs (ih2 q hq j hj))

end Caps


/-! ### The vector `ψ = (I − F₀/2Y)⁻¹φ` -/

section Psi

/-- `x = y + Tx` with `‖Tv‖² ≤ ‖v‖²/4` gives `‖x‖² ≤ 4‖y‖²` in `L²(μ)`. -/
private theorem tms_fix {η : ℝ} (hη : 0 ≤ η) {x y t : Site l → ℝ} (h : ∀ i, x i = y i + t i)
    (ht : η * ∑ i, t i ^ 2 ≤ (η * ∑ i, x i ^ 2) / 4) :
    η * ∑ i, x i ^ 2 ≤ 4 * (η * ∑ i, y i ^ 2) := by
  have h2 : η * ∑ i, x i ^ 2 ≤ 2 * (η * ∑ i, y i ^ 2) + 2 * (η * ∑ i, t i ^ 2) := by
    rw [← mul_assoc, ← mul_assoc, mul_comm 2 η, mul_assoc, mul_assoc, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hη
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by rw [h i]; nlinarith [sq_nonneg (y i - t i)]
  linarith

/-- The vector `ψ = (I − F₀/2Y)⁻¹φ` of the proof of (13.27): for a symmetric nonnegative
kernel `K` with `μ`-row sums `η∑_jK_ij = Y > 0` and `φ ≥ 0`, writing `(Kv)_i = η∑_jK_ijv_j`,
there is `ψ ≥ φ` with `Kψ = 2Y(ψ − φ)`, `‖ψ‖² ≤ 4‖φ‖²`, `‖Kψ‖² ≤ 4‖Kφ‖²` and
`‖K²ψ‖² ≤ 4‖K²φ‖²` in `L²(μ)`. -/
theorem typicalMixtureSteps_psi {η Y : ℝ} (hη : 0 < η) (hY : 0 < Y)
    (K : Site l → Site l → ℝ) (hK0 : ∀ i j, 0 ≤ K i j) (hKs : ∀ i j, K j i = K i j)
    (hKr : ∀ i, η * ∑ j, K i j = Y) (φ : Site l → ℝ) (hφ : ∀ i, 0 ≤ φ i) :
    ∃ ψ : Site l → ℝ, (∀ i, φ i ≤ ψ i) ∧
      (∀ i, η * ∑ j, K i j * ψ j = 2 * Y * (ψ i - φ i)) ∧
      η * ∑ i, ψ i ^ 2 ≤ 4 * (η * ∑ i, φ i ^ 2) ∧
      η * ∑ i, (η * ∑ j, K i j * ψ j) ^ 2 ≤ 4 * (η * ∑ i, (η * ∑ j, K i j * φ j) ^ 2) ∧
      η * ∑ i, (η * ∑ j, K i j * (η * ∑ k, K j k * ψ k)) ^ 2 ≤
        4 * (η * ∑ i, (η * ∑ j, K i j * (η * ∑ k, K j k * φ k)) ^ 2) := by
  classical
  set A : (Site l → ℝ) → Site l → ℝ := fun v i => η * ∑ j, K i j * v j with hA
  have hAlin : ∀ (v w : Site l → ℝ) (c : ℝ) (i : Site l),
      A (fun j => v j + c * w j) i = A v i + c * A w i := fun v w c i => by
    simp only [hA, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => by ring)
  -- Schur
  have hSchur : ∀ v : Site l → ℝ, η * ∑ i, A v i ^ 2 ≤ Y ^ 2 * (η * ∑ i, v i ^ 2) := fun v => by
    have hrow : ∀ i, A v i ^ 2 ≤ η * Y * ∑ j, K i j * v j ^ 2 := fun i => by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Real.sqrt (K i j))
        (fun j => Real.sqrt (K i j) * v j)
      have e1 : ∀ j, Real.sqrt (K i j) * (Real.sqrt (K i j) * v j) = K i j * v j := fun j => by
        rw [← mul_assoc, Real.mul_self_sqrt (hK0 i j)]
      have e2 : ∀ j, Real.sqrt (K i j) ^ 2 = K i j := fun j => Real.sq_sqrt (hK0 i j)
      have e3 : ∀ j, (Real.sqrt (K i j) * v j) ^ 2 = K i j * v j ^ 2 := fun j => by
        rw [mul_pow, e2]
      simp only [e1, e2, e3] at h
      simp only [hA]
      calc (η * ∑ j, K i j * v j) ^ 2 = η ^ 2 * (∑ j, K i j * v j) ^ 2 := by ring
        _ ≤ η ^ 2 * ((∑ j, K i j) * ∑ j, K i j * v j ^ 2) :=
            mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ = η * (η * ∑ j, K i j) * ∑ j, K i j * v j ^ 2 := by ring
        _ = η * Y * ∑ j, K i j * v j ^ 2 := by rw [hKr i]
    calc η * ∑ i, A v i ^ 2 ≤ η * ∑ i, η * Y * ∑ j, K i j * v j ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hrow i) hη.le
      _ = Y * (η * ∑ j, v j ^ 2 * (η * ∑ i, K i j)) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = Y * (η * ∑ j, v j ^ 2 * Y) := by
          congr 2
          exact Finset.sum_congr rfl fun j _ => by
            rw [show η * ∑ i, K i j = η * ∑ i, K j i from by simp only [hKs], hKr j]
      _ = Y ^ 2 * (η * ∑ i, v i ^ 2) := by rw [← Finset.sum_mul]; ring
  have hT : ∀ v : Site l → ℝ,
      η * ∑ i, ((2 * Y)⁻¹ * A v i) ^ 2 ≤ (η * ∑ i, v i ^ 2) / 4 := fun v => by
    have e : η * ∑ i, ((2 * Y)⁻¹ * A v i) ^ 2 = (η * ∑ i, A v i ^ 2) / (4 * Y ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hSchur v]
  -- existence of the fixed point
  set M : Matrix (Site l) (Site l) ℝ := 1 - Matrix.of fun i j => (2 * Y)⁻¹ * (η * K i j) with hM
  have hMv : ∀ v i, (M *ᵥ v) i = v i - (2 * Y)⁻¹ * A v i := fun v i => by
    simp only [hM, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
      Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, hA, Finset.mul_sum]
    exact congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => by ring)
  have hdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => |v i|
    have hfix : ∀ i, v i = (2 * Y)⁻¹ * A v i := fun i => by
      have := congrFun hv i
      rw [hMv] at this
      simpa using sub_eq_zero.mp this
    have hle : |v i₀| ≤ |v i₀| / 2 := by
      have e : |v i₀| = (2 * Y)⁻¹ * |A v i₀| := by
        conv_lhs => rw [hfix i₀]
        rw [abs_mul, abs_of_pos (by positivity)]
      have h1 : |A v i₀| ≤ η * ∑ j, K i₀ j * |v i₀| := by
        simp only [hA]
        rw [abs_mul, abs_of_pos hη]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => ?_)) hη.le
        rw [abs_mul, abs_of_nonneg (hK0 i₀ j)]
        exact mul_le_mul_of_nonneg_left (hi₀ j) (hK0 i₀ j)
      have h2 : η * ∑ j, K i₀ j * |v i₀| = Y * |v i₀| := by
        rw [← Finset.sum_mul, ← mul_assoc, hKr i₀]
      rw [h2] at h1
      calc |v i₀| = (2 * Y)⁻¹ * |A v i₀| := e
        _ ≤ (2 * Y)⁻¹ * (Y * |v i₀|) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = |v i₀| / 2 := by field_simp
    have h0' : |v i₀| = 0 := by linarith [abs_nonneg (v i₀)]
    apply hv0
    funext i
    have := hi₀ i
    rw [h0'] at this
    simpa using abs_nonpos_iff.mp this
  set ψ := M⁻¹ *ᵥ φ with hψ
  have hMψ : M *ᵥ ψ = φ := by
    rw [hψ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have hψeq : ∀ i, ψ i = φ i + (2 * Y)⁻¹ * A ψ i := fun i => by
    have := congrFun hMψ i
    rw [hMv] at this
    linarith
  -- nonnegativity by the minimum principle
  have hψ0 : ∀ i, 0 ≤ ψ i := by
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min ψ
    have hge : ψ i₀ / 2 ≤ ψ i₀ := by
      have h1 : Y * ψ i₀ ≤ A ψ i₀ := by
        simp only [hA]
        rw [← hKr i₀, mul_assoc, Finset.sum_mul]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hi₀ j) (hK0 i₀ j)) hη.le
      rw [hψeq i₀]
      have h2 : (2 * Y)⁻¹ * (Y * ψ i₀) ≤ (2 * Y)⁻¹ * A ψ i₀ :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (2 * Y)⁻¹ * (Y * ψ i₀) = ψ i₀ / 2 := by field_simp
      rw [h3] at h2
      have := hφ i₀
      have h4 := hψeq i₀
      linarith
    intro i
    have : 0 ≤ ψ i₀ := by linarith
    exact this.trans (hi₀ i)
  have hAψ0 : ∀ i, 0 ≤ A ψ i := fun i =>
    mul_nonneg hη.le (Finset.sum_nonneg fun j _ => mul_nonneg (hK0 i j) (hψ0 j))
  refine ⟨ψ, fun i => ?_, fun i => ?_, ?_, ?_, ?_⟩
  · rw [hψeq i]
    have := hAψ0 i
    have : 0 ≤ (2 * Y)⁻¹ * A ψ i := mul_nonneg (by positivity) this
    linarith
  · change A ψ i = _
    rw [hψeq i]
    field_simp
    ring
  · exact tms_fix hη.le hψeq (hT ψ)
  · have h1 : ∀ i, A ψ i = A φ i + (2 * Y)⁻¹ * A (A ψ) i := fun i => by
      rw [← hAlin]
      exact congrArg (fun v => A v i) (funext hψeq)
    exact tms_fix hη.le h1 (hT (A ψ))
  · have h1 : ∀ i, A ψ i = A φ i + (2 * Y)⁻¹ * A (A ψ) i := fun i => by
      rw [← hAlin]
      exact congrArg (fun v => A v i) (funext hψeq)
    have h2 : ∀ i, A (A ψ) i = A (A φ) i + (2 * Y)⁻¹ * A (A (A ψ)) i := fun i => by
      rw [← hAlin]
      exact congrArg (fun v => A v i) (funext h1)
    exact tms_fix hη.le h2 (hT (A (A ψ)))

end Psi


/-! ### The drift of `‖F₁ψ‖²_{2,μ}` at a node -/

section GenBound

/-- Weighted Cauchy–Schwarz: `(∑ w a b)² ≤ (∑ w a²)(∑ w b²)` for `w ≥ 0`. -/
private theorem tms_wcs2 {ι : Type*} (s : Finset ι) (w a b : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ s, w i * a i * b i) ^ 2 ≤ (∑ i ∈ s, w i * a i ^ 2) * ∑ i ∈ s, w i * b i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i) * a i)
    (fun i => Real.sqrt (w i) * b i)
  have e1 : ∀ i, Real.sqrt (w i) * a i * (Real.sqrt (w i) * b i) = w i * a i * b i := fun i => by
    have := Real.mul_self_sqrt (hw i)
    calc _ = (Real.sqrt (w i) * Real.sqrt (w i)) * a i * b i := by ring
      _ = _ := by rw [this]
  have e2 : ∀ (c : ι → ℝ) i, (Real.sqrt (w i) * c i) ^ 2 = w i * c i ^ 2 := fun c i => by
    rw [mul_pow, Real.sq_sqrt (hw i)]
  simp only [e1, e2] at h
  exact h

/-- `4mX ≤ 3m² + d²` for `m, d, X ≥ 0` with `X² ≤ md`. -/
private theorem tms_young {m d X : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d) (hX : 0 ≤ X)
    (h : X ^ 2 ≤ m * d) : 4 * m * X ≤ 3 * m ^ 2 + d ^ 2 := by
  rcases hm.eq_or_lt with h0 | h0
  · subst h0; nlinarith
  · have h1 : X ^ 4 ≤ m ^ 2 * d ^ 2 := by
      have := pow_le_pow_left₀ (sq_nonneg X) h 2
      nlinarith [this]
    have h2 : 0 ≤ (m - X) ^ 2 * (3 * m ^ 2 + 2 * m * X + X ^ 2) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    have h3 : m ^ 2 * (4 * m * X) ≤ m ^ 2 * (3 * m ^ 2 + d ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left h3 (by positivity)

/-- Schur for a symmetric nonnegative kernel with `μ`-row sums at most `ρ`:
`η∑_iη∑_c K_ic m_i m_c ≤ ρ η∑_i m_i²`. -/
private theorem tms_schur2 {η ρ : ℝ} (hη : 0 ≤ η) (K : Site l → Site l → ℝ)
    (hK0 : ∀ i c, 0 ≤ K i c) (hKs : ∀ i c, K c i = K i c) (hKr : ∀ i, η * ∑ c, K i c ≤ ρ)
    (m : Site l → ℝ) :
    η * ∑ i, m i * (η * ∑ c, K i c * m c) ≤ ρ * (η * ∑ i, m i ^ 2) := by
  have e1 : η * ∑ i, m i * (η * ∑ c, K i c * m c) = ∑ i, ∑ c, η * η * K i c * (m i * m c) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  have e2 : ∑ i, ∑ c, η * η * K i c * m c ^ 2 = ∑ i, ∑ c, η * η * K i c * m i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by rw [hKs]
  have e3 : ∑ i, ∑ c, η * η * K i c * m i ^ 2 = η * ∑ i, m i ^ 2 * (η * ∑ c, K i c) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  have h1 : 2 * ∑ i, ∑ c, η * η * K i c * (m i * m c) ≤
      (∑ i, ∑ c, η * η * K i c * m i ^ 2) + ∑ i, ∑ c, η * η * K i c * m c ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    have := mul_nonneg (mul_nonneg (mul_nonneg hη hη) (hK0 i c)) (sq_nonneg (m i - m c))
    nlinarith
  have h4 : η * ∑ i, m i ^ 2 * (η * ∑ c, K i c) ≤ ρ * (η * ∑ i, m i ^ 2) := by
    calc _ ≤ η * ∑ i, m i ^ 2 * ρ := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hKr i) (sq_nonneg _)) hη
      _ = ρ * (η * ∑ i, m i ^ 2) := by rw [← Finset.sum_mul]; ring
  rw [e1]
  rw [e2, e3] at h1
  linarith

/-- The drift inequality of the proof of (13.27) at one node, algebraic form: with
`u = G − F`, `m_i = η∑_jψ_j|u_ij|²`, `d_i = η∑_jψ_j|D_ij|²` and noises `n_k` of `G` with
`∑_k|n_k(i,j)|² ≤ βc_S²∑_c|G_ic|²|G_cj|²`, `β = ηa/Y`, Ward `β∑_j|G_ij|² ≤ 4`,
`η∑_j|F_ij|² = Y`, `F₀ψ ≤ 2Yψ`, `G, F` symmetric, the generator of
`Φ = η∑_i m_i²`, namely `η∑_i(2m_i𝓛m_i + ∑_k(n_km_i)²)`, is at most
`(3 + 324c_S²)Φ + ‖D₂ψ‖² + 12c_S²‖F₀²ψ‖²/Y²`. -/
private theorem tms_gen_bound (G F D : Matrix (Site l) (Site l) ℂ)
    (n : Site l → Site l → Site l → ℂ) (ψ : Site l → ℝ) {η Y a cS : ℝ}
    (hη : 0 < η) (hY : 0 < Y) (ha0 : 0 < a) (ha1 : a ≤ 1) (hψ : ∀ j, 0 ≤ ψ j)
    (hW : ∀ i, η * a / Y * ∑ j, ‖G i j‖ ^ 2 ≤ 4) (hGs : ∀ i j, G j i = G i j)
    (hF : ∀ i, η * ∑ j, ‖F i j‖ ^ 2 = Y) (hFs : ∀ i j, F j i = F i j)
    (hn : ∀ i j, ∑ k, ‖n k i j‖ ^ 2 ≤ η * a / Y * cS ^ 2 * ∑ c, ‖G i c‖ ^ 2 * ‖G c j‖ ^ 2)
    (hFψ : ∀ i, η * ∑ j, ‖F i j‖ ^ 2 * ψ j ≤ 2 * Y * ψ i) :
    η * ∑ i, (2 * (η * ∑ j, ψ j * ‖G i j - F i j‖ ^ 2) *
        (η * ∑ j, ψ j * (2 * (star (G i j - F i j) * D i j).re + ∑ k, ‖n k i j‖ ^ 2)) +
      ∑ k, (η * ∑ j, ψ j * (2 * (star (G i j - F i j) * n k i j).re)) ^ 2) ≤
    (3 + 324 * cS ^ 2) * (η * ∑ i, (η * ∑ j, ψ j * ‖G i j - F i j‖ ^ 2) ^ 2) +
      η * (∑ i, (η * ∑ j, ψ j * ‖D i j‖ ^ 2) ^ 2) +
      12 * cS ^ 2 * (η * ∑ i, (η * ∑ j, ‖F i j‖ ^ 2 * (η * ∑ k, ‖F j k‖ ^ 2 * ψ k)) ^ 2) /
        Y ^ 2 := by
  -- abbreviations
  obtain ⟨w, hw⟩ : ∃ w : Site l → Site l → ℝ, w = fun i j => ‖G i j - F i j‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Site l → Site l → ℝ, f = fun i j => ‖F i j‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Site l → Site l → ℝ, g = fun i j => ‖G i j‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : Site l → ℝ, m = fun i => η * ∑ j, ψ j * w i j := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Site l → ℝ, d = fun i => η * ∑ j, ψ j * ‖D i j‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Site l → ℝ, V = fun i => η * ∑ j, ψ j * ∑ k, ‖n k i j‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨Fψ, hFψd⟩ : ∃ Fψ : Site l → ℝ, Fψ = fun c => η * ∑ j, f c j * ψ j := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Site l → ℝ, q = fun i => η * ∑ c, f i c * Fψ c := ⟨_, rfl⟩
  have hw0 : ∀ i j, 0 ≤ w i j := fun i j => by rw [hw]; positivity
  have hf0 : ∀ i j, 0 ≤ f i j := fun i j => by rw [hf]; positivity
  have hm0 : ∀ i, 0 ≤ m i := fun i => by
    rw [hm]; exact mul_nonneg hη.le (Finset.sum_nonneg fun j _ => mul_nonneg (hψ j) (hw0 i j))
  have hd0 : ∀ i, 0 ≤ d i := fun i => by
    rw [hd]; exact mul_nonneg hη.le (Finset.sum_nonneg fun j _ => mul_nonneg (hψ j) (by positivity))
  have hFψ0 : ∀ c, 0 ≤ Fψ c := fun c => by
    rw [hFψd]; exact mul_nonneg hη.le (Finset.sum_nonneg fun j _ => mul_nonneg (hf0 c j) (hψ j))
  have hq0 : ∀ i, 0 ≤ q i := fun i => by
    rw [hq]; exact mul_nonneg hη.le (Finset.sum_nonneg fun c _ => mul_nonneg (hf0 i c) (hFψ0 c))
  have hwg : ∀ i j, g i j ≤ 2 * f i j + 2 * w i j := fun i j => by
    rw [hg, hf, hw]
    have h := norm_add_le (G i j - F i j) (F i j)
    rw [sub_add_cancel] at h
    nlinarith [norm_nonneg (G i j - F i j), norm_nonneg (F i j), norm_nonneg (G i j),
      sq_nonneg (‖G i j - F i j‖ - ‖F i j‖)]
  have hwg2 : ∀ i j, w i j ≤ 2 * g i j + 2 * f i j := fun i j => by
    rw [hg, hf, hw]
    have h := norm_sub_le (G i j) (F i j)
    nlinarith [norm_nonneg (G i j - F i j), norm_nonneg (F i j), norm_nonneg (G i j),
      sq_nonneg (‖G i j‖ - ‖F i j‖)]
  have hws : ∀ i j, w j i = w i j := fun i j => by rw [hw]; simp only [hGs, hFs]
  have hfs : ∀ i j, f j i = f i j := fun i j => by rw [hf]; simp only [hFs]
  -- (i) the drift term of `m_i`
  have hdrift : ∀ i, 2 * m i * (η * ∑ j, ψ j * (2 * (star (G i j - F i j) * D i j).re)) ≤
      3 * m i ^ 2 + d i ^ 2 := fun i => by
    set X := η * ∑ j, ψ j * (‖G i j - F i j‖ * ‖D i j‖) with hX
    have hX0 : 0 ≤ X := mul_nonneg hη.le (Finset.sum_nonneg fun j _ =>
      mul_nonneg (hψ j) (by positivity))
    have hre : η * ∑ j, ψ j * (2 * (star (G i j - F i j) * D i j).re) ≤ 2 * X := by
      have h1 : ∀ j, (star (G i j - F i j) * D i j).re ≤ ‖G i j - F i j‖ * ‖D i j‖ := fun j => by
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, norm_star]
      calc η * ∑ j, ψ j * (2 * (star (G i j - F i j) * D i j).re)
          ≤ η * ∑ j, ψ j * (2 * (‖G i j - F i j‖ * ‖D i j‖)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (by linarith [h1 j]) (hψ j)) hη.le
        _ = 2 * X := by
            rw [hX, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
    have hX2 : X ^ 2 ≤ m i * d i := by
      have h := tms_wcs2 Finset.univ (fun j => η * ψ j) (fun j => ‖G i j - F i j‖)
        (fun j => ‖D i j‖) fun j => mul_nonneg hη.le (hψ j)
      have e1 : X = ∑ j, η * ψ j * ‖G i j - F i j‖ * ‖D i j‖ := by
        rw [hX, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      have e2 : m i = ∑ j, η * ψ j * ‖G i j - F i j‖ ^ 2 := by
        rw [hm, hw]; simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      have e3 : d i = ∑ j, η * ψ j * ‖D i j‖ ^ 2 := by
        rw [hd]; simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [e1, e2, e3]
      exact h
    have hy := tms_young (hm0 i) (hd0 i) hX0 hX2
    nlinarith [hm0 i]
  -- (ii) the bracket of `m_i`
  have hbr : ∀ i, ∑ k, (η * ∑ j, ψ j * (2 * (star (G i j - F i j) * n k i j).re)) ^ 2 ≤
      4 * m i * V i := fun i => by
    have hk : ∀ k, (η * ∑ j, ψ j * (2 * (star (G i j - F i j) * n k i j).re)) ^ 2 ≤
        4 * m i * (η * ∑ j, ψ j * ‖n k i j‖ ^ 2) := fun k => by
      have hab : |η * ∑ j, ψ j * (2 * (star (G i j - F i j) * n k i j).re)| ≤
          2 * ∑ j, η * ψ j * ‖G i j - F i j‖ * ‖n k i j‖ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hη, abs_of_nonneg (hψ j), abs_two]
        have h1 : |(star (G i j - F i j) * n k i j).re| ≤ ‖G i j - F i j‖ * ‖n k i j‖ := by
          refine (Complex.abs_re_le_norm _).trans ?_
          rw [norm_mul, norm_star]
        have := mul_nonneg hη.le (hψ j)
        nlinarith
      have h := tms_wcs2 Finset.univ (fun j => η * ψ j) (fun j => ‖G i j - F i j‖)
        (fun j => ‖n k i j‖) fun j => mul_nonneg hη.le (hψ j)
      have e2 : m i = ∑ j, η * ψ j * ‖G i j - F i j‖ ^ 2 := by
        rw [hm, hw]; simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      have e3 : η * ∑ j, ψ j * ‖n k i j‖ ^ 2 = ∑ j, η * ψ j * ‖n k i j‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [e2, e3]
      have hS0 : 0 ≤ ∑ j, η * ψ j * ‖G i j - F i j‖ * ‖n k i j‖ :=
        Finset.sum_nonneg fun j _ => by have := mul_nonneg hη.le (hψ j); positivity
      calc _ = |η * ∑ j, ψ j * (2 * (star (G i j - F i j) * n k i j).re)| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * ∑ j, η * ψ j * ‖G i j - F i j‖ * ‖n k i j‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hab 2
        _ ≤ _ := by nlinarith [h]
    calc _ ≤ ∑ k, 4 * m i * (η * ∑ j, ψ j * ‖n k i j‖ ^ 2) := Finset.sum_le_sum fun k _ => hk k
      _ = 4 * m i * V i := by
          rw [← Finset.mul_sum, hV]
          congr 1
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
  -- (iii) the noise variance
  have hrowG : ∀ i, η * ∑ c, g i c ≤ 4 * Y / a := fun i => by
    have h := hW i
    rw [hg]
    rw [le_div_iff₀ ha0]
    have e : η * a / Y * ∑ j, ‖G i j‖ ^ 2 = (η * ∑ j, ‖G i j‖ ^ 2) * a / Y := by ring
    rw [e, div_le_iff₀ hY] at h
    linarith
  have hVb : ∀ i, V i ≤ 4 * cS ^ 2 * (a / Y) *
      (q i + η * (∑ c, f i c * m c) + 2 * Y * m i + η * ∑ c, w i c * m c) := fun i => by
    have h1 : V i ≤ η * a / Y * cS ^ 2 * ∑ c, g i c * (η * ∑ j, g c j * ψ j) := by
      rw [hV]
      calc η * ∑ j, ψ j * ∑ k, ‖n k i j‖ ^ 2
          ≤ η * ∑ j, ψ j * (η * a / Y * cS ^ 2 * ∑ c, ‖G i c‖ ^ 2 * ‖G c j‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hn i j) (hψ j)) hη.le
        _ = η * a / Y * cS ^ 2 * ∑ c, g i c * (η * ∑ j, g c j * ψ j) := by
            rw [hg]
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∀ c, η * ∑ j, g c j * ψ j ≤ 2 * Fψ c + 2 * m c := fun c => by
      rw [hFψd, hm]
      have e : 2 * (η * ∑ j, f c j * ψ j) + 2 * (η * ∑ j, ψ j * w c j) =
          η * ∑ j, (2 * f c j + 2 * w c j) * ψ j := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hwg c j) (hψ j)) hη.le
    have h3 : ∑ c, g i c * (η * ∑ j, g c j * ψ j) ≤
        ∑ c, (2 * f i c + 2 * w i c) * (2 * Fψ c + 2 * m c) :=
      Finset.sum_le_sum fun c _ => mul_le_mul (hwg i c) (h2 c)
        (mul_nonneg hη.le (Finset.sum_nonneg fun j _ => mul_nonneg (by rw [hg]; positivity)
          (hψ j))) (by linarith [hf0 i c, hw0 i c])
    have h4 : η * ∑ c, w i c * Fψ c ≤ 2 * Y * m i := by
      rw [hm]
      calc η * ∑ c, w i c * Fψ c ≤ η * ∑ c, w i c * (2 * Y * ψ c) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
              (by rw [hFψd]; simp only [hf]; exact hFψ c) (hw0 i c)) hη.le
        _ = 2 * Y * (η * ∑ j, ψ j * w i j) := by
            simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    have e5 : η * a / Y * cS ^ 2 * ∑ c, (2 * f i c + 2 * w i c) * (2 * Fψ c + 2 * m c) =
        4 * cS ^ 2 * (a / Y) * (q i + η * (∑ c, f i c * m c) + η * (∑ c, w i c * Fψ c) +
          η * ∑ c, w i c * m c) := by
      rw [hq]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    have hc : 0 ≤ η * a / Y * cS ^ 2 := by positivity
    calc V i ≤ η * a / Y * cS ^ 2 * ∑ c, g i c * (η * ∑ j, g c j * ψ j) := h1
      _ ≤ η * a / Y * cS ^ 2 * ∑ c, (2 * f i c + 2 * w i c) * (2 * Fψ c + 2 * m c) :=
          mul_le_mul_of_nonneg_left h3 hc
      _ = _ := e5
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith
  -- (iv) summing
  set Φ := η * ∑ i, m i ^ 2 with hΦ
  set Q := η * ∑ i, q i ^ 2 with hQ
  have hΦ0 : 0 ≤ Φ := mul_nonneg hη.le (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hQ0 : 0 ≤ Q := mul_nonneg hη.le (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have s1 : η * ∑ i, m i * q i ≤ Y * Φ / 2 + Q / (2 * Y) := by
    have hpt : ∀ i, m i * q i ≤ Y * m i ^ 2 / 2 + q i ^ 2 / (2 * Y) := fun i => by
      rw [div_add_div _ _ (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (Y * m i - q i)]
    calc _ ≤ η * ∑ i, (Y * m i ^ 2 / 2 + q i ^ 2 / (2 * Y)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hpt i) hη.le
      _ = _ := by
          rw [hΦ, hQ, Finset.sum_add_distrib, mul_add, ← Finset.sum_div, ← Finset.sum_div,
            ← Finset.mul_sum]
          ring
  have s2 : η * ∑ i, m i * (η * ∑ c, f i c * m c) ≤ Y * Φ :=
    tms_schur2 hη.le f hf0 hfs (fun i => by rw [hf]; exact (hF i).le) m
  have s3 : η * ∑ i, m i * (η * ∑ c, w i c * m c) ≤ (10 * Y / a) * Φ := by
    refine tms_schur2 hη.le w hw0 hws (fun i => ?_) m
    have e : η * ∑ c, w i c ≤ 2 * (η * ∑ c, g i c) + 2 * (η * ∑ c, f i c) := by
      have h := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) =>
        hwg2 i c) hη.le
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
      linarith
    have hfY : η * ∑ c, f i c = Y := by rw [hf]; exact hF i
    have h4 : 4 * Y / a * 2 + 2 * Y ≤ 10 * Y / a := by
      rw [show 4 * Y / a * 2 + 2 * Y = (8 * Y + 2 * Y * a) / a by field_simp; ring]
      exact div_le_div_of_nonneg_right (by nlinarith) ha0.le
    linarith [hrowG i]
  have s4 : η * ∑ i, m i * (2 * Y * m i) = 2 * Y * Φ := by
    rw [hΦ, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsumV : η * ∑ i, 6 * m i * V i ≤ 324 * cS ^ 2 * Φ + 12 * cS ^ 2 * Q / Y ^ 2 := by
    have h1 : η * ∑ i, 6 * m i * V i ≤ η * ∑ i, 6 * m i * (4 * cS ^ 2 * (a / Y) *
        (q i + η * (∑ c, f i c * m c) + 2 * Y * m i + η * ∑ c, w i c * m c)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hVb i) (by linarith [hm0 i])) hη.le
    have e : η * ∑ i, 6 * m i * (4 * cS ^ 2 * (a / Y) *
        (q i + η * (∑ c, f i c * m c) + 2 * Y * m i + η * ∑ c, w i c * m c)) =
        24 * cS ^ 2 / Y * (a * (η * ∑ i, m i * q i) + a * (η * ∑ i, m i * (η * ∑ c, f i c * m c)) +
          a * (η * ∑ i, m i * (2 * Y * m i)) + a * (η * ∑ i, m i * (η * ∑ c, w i c * m c))) := by
      obtain ⟨P, hP⟩ : ∃ P : Site l → ℝ, P = fun i => η * ∑ c, f i c * m c := ⟨_, rfl⟩
      obtain ⟨R, hR⟩ : ∃ R : Site l → ℝ, R = fun i => η * ∑ c, w i c * m c := ⟨_, rfl⟩
      have eP : ∀ i, η * ∑ c, f i c * m c = P i := fun i => by rw [hP]
      have eR : ∀ i, η * ∑ c, w i c * m c = R i := fun i => by rw [hR]
      simp only [eP, eR]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by field_simp; ring
    have hm1 : 0 ≤ η * ∑ i, m i * q i :=
      mul_nonneg hη.le (Finset.sum_nonneg fun i _ => mul_nonneg (hm0 i) (hq0 i))
    have hm2 : 0 ≤ η * ∑ i, m i * (η * ∑ c, f i c * m c) :=
      mul_nonneg hη.le (Finset.sum_nonneg fun i _ => mul_nonneg (hm0 i) (mul_nonneg hη.le
        (Finset.sum_nonneg fun c _ => mul_nonneg (hf0 i c) (hm0 c))))
    have t1 : a * (η * ∑ i, m i * q i) ≤ Y * Φ / 2 + Q / (2 * Y) :=
      (mul_le_of_le_one_left hm1 ha1).trans s1
    have t2 : a * (η * ∑ i, m i * (η * ∑ c, f i c * m c)) ≤ Y * Φ :=
      (mul_le_of_le_one_left hm2 ha1).trans s2
    have t3 : a * (η * ∑ i, m i * (2 * Y * m i)) ≤ 2 * Y * Φ := by
      rw [s4]; exact mul_le_of_le_one_left (by positivity) ha1
    have t4 : a * (η * ∑ i, m i * (η * ∑ c, w i c * m c)) ≤ 10 * Y * Φ := by
      calc _ ≤ a * (10 * Y / a * Φ) := mul_le_mul_of_nonneg_left s3 ha0.le
        _ = 10 * Y * Φ := by field_simp
    rw [e] at h1
    refine h1.trans ?_
    have hsum := add_le_add (add_le_add (add_le_add t1 t2) t3) t4
    calc 24 * cS ^ 2 / Y * (a * (η * ∑ i, m i * q i) +
          a * (η * ∑ i, m i * (η * ∑ c, f i c * m c)) + a * (η * ∑ i, m i * (2 * Y * m i)) +
          a * (η * ∑ i, m i * (η * ∑ c, w i c * m c)))
        ≤ 24 * cS ^ 2 / Y * (Y * Φ / 2 + Q / (2 * Y) + Y * Φ + 2 * Y * Φ + 10 * Y * Φ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 324 * cS ^ 2 * Φ + 12 * cS ^ 2 * Q / Y ^ 2 := by field_simp; ring
  -- (v) assembling
  have hpt : ∀ i, 2 * m i * (η * ∑ j, ψ j * (2 * (star (G i j - F i j) * D i j).re +
      ∑ k, ‖n k i j‖ ^ 2)) + ∑ k, (η * ∑ j, ψ j * (2 * (star (G i j - F i j) *
        n k i j).re)) ^ 2 ≤ 3 * m i ^ 2 + d i ^ 2 + 6 * m i * V i := fun i => by
    have e : η * ∑ j, ψ j * (2 * (star (G i j - F i j) * D i j).re + ∑ k, ‖n k i j‖ ^ 2) =
        η * (∑ j, ψ j * (2 * (star (G i j - F i j) * D i j).re)) + V i := by
      rw [hV, ← mul_add, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)
    rw [e]
    have := hdrift i
    have := hbr i
    nlinarith [hm0 i]
  have hmeq : ∀ i, η * ∑ j, ψ j * ‖G i j - F i j‖ ^ 2 = m i := fun i => by rw [hm, hw]
  have hdeq : ∀ i, η * ∑ j, ψ j * ‖D i j‖ ^ 2 = d i := fun i => by rw [hd]
  have hqeq : ∀ i, η * ∑ j, ‖F i j‖ ^ 2 * (η * ∑ k, ‖F j k‖ ^ 2 * ψ k) = q i := fun i => by
    rw [hq, hFψd, hf]
  simp only [hmeq, hdeq, hqeq]
  calc η * ∑ i, (2 * m i * (η * ∑ j, ψ j * (2 * (star (G i j - F i j) * D i j).re +
        ∑ k, ‖n k i j‖ ^ 2)) + ∑ k, (η * ∑ j, ψ j * (2 * (star (G i j - F i j) *
          n k i j).re)) ^ 2)
      ≤ η * ∑ i, (3 * m i ^ 2 + d i ^ 2 + 6 * m i * V i) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hpt i) hη.le
    _ = 3 * Φ + η * (∑ i, d i ^ 2) + η * ∑ i, 6 * m i * V i := by
        rw [hΦ, Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, mul_add,
          ← Finset.mul_sum]
        ring
    _ ≤ _ := by linarith [hsumV]

end GenBound


/-! ### The observables `m_i = η∑_jψ_j|(G̃ − F)_ij|²` and `η∑_im_i²` -/

section Obs

/-- Caps of `f − c`: the cap of `f` plus `‖c‖`. -/
private theorem tms_cap_subc {W : Set ((Site l → ℝ) × ℝ)} (hW : IsOpen W)
    {f : (Site l → ℝ) × ℝ → ℂ} {B : ℝ} (hf : ContDiffOn ℝ 3 f W)
    (hfB : ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j f q‖ ≤ B) (c : ℂ) :
    ContDiffOn ℝ 3 (fun q => f q - c) W ∧
      ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j (fun q => f q - c) q‖ ≤ B + ‖c‖ := by
  have e : (fun q => f q - c) = fun q => f q + (fun _ => -c) q := by
    funext q; simp [sub_eq_add_neg]
  obtain ⟨h1, h2⟩ := tms_cap_const (W := W) (-c)
  rw [norm_neg] at h2
  rw [e]
  exact tms_cap_add hW hf hfB h1 h2

/-- The row observable `X = ∑_j w_j|G_ij − F_ij|²` of a `C³` matrix function `G` with entry
caps `B` on an open set: `X` is `C³` with cap `8(B + B_F)²∑_j|w_j|`, and its generator and
noise at `p` in terms of those of the entries. -/
private theorem tms_row {γ : ℝ} (hγ : 0 ≤ γ) {W : Set ((Site l → ℝ) × ℝ)} (hW : IsOpen W)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ W) (Gf : (Site l → ℝ) × ℝ → Site l → Site l → ℂ)
    {B BF : ℝ} (hG : ∀ a b, ContDiffOn ℝ 3 (fun q => Gf q a b) W)
    (hGB : ∀ a b, ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j (fun q => Gf q a b) q‖ ≤ B)
    (F : Matrix (Site l) (Site l) ℂ) (hF : ∀ a b, ‖F a b‖ ≤ BF) (w : Site l → ℝ) (i : Site l) :
    ContDiffOn ℝ 3 (fun q => ∑ j, ((w j : ℝ) : ℂ) *
        ((Gf q i j - F i j) * star (Gf q i j - F i j))) W ∧
      (∀ q ∈ W, ∀ k ≤ (3 : ℕ), ‖iteratedFDeriv ℝ k (fun q => ∑ j, ((w j : ℝ) : ℂ) *
        ((Gf q i j - F i j) * star (Gf q i j - F i j))) q‖ ≤
          ∑ j, |w j| * (8 * (B + BF) * (B + BF))) ∧
      gen γ (fun q => ∑ j, ((w j : ℝ) : ℂ) * ((Gf q i j - F i j) * star (Gf q i j - F i j))) p =
        ∑ j, ((w j : ℝ) : ℂ) * ((Gf p i j - F i j) * star (gen γ (fun q => Gf q i j) p) +
          star (Gf p i j - F i j) * gen γ (fun q => Gf q i j) p +
          ∑ k, noiseCoef γ (fun q => Gf q i j) p k *
            star (noiseCoef γ (fun q => Gf q i j) p k)) ∧
      ∀ k, noiseCoef γ (fun q => ∑ j, ((w j : ℝ) : ℂ) *
          ((Gf q i j - F i j) * star (Gf q i j - F i j))) p k =
        ∑ j, ((w j : ℝ) : ℂ) * ((Gf p i j - F i j) * star (noiseCoef γ (fun q => Gf q i j) p k) +
          star (Gf p i j - F i j) * noiseCoef γ (fun q => Gf q i j) p k) := by
  have hU : ∀ j, ContDiffOn ℝ 3 (fun q => Gf q i j - F i j) W ∧
      ∀ q ∈ W, ∀ k ≤ (3 : ℕ), ‖iteratedFDeriv ℝ k (fun q => Gf q i j - F i j) q‖ ≤ B + BF := fun j => by
    obtain ⟨h1, h2⟩ := tms_cap_subc hW (hG i j) (hGB i j) (F i j)
    exact ⟨h1, fun q hq k hk => (h2 q hq k hk).trans (by linarith [hF i j])⟩
  have hUs : ∀ j, ContDiffOn ℝ 3 (fun q => star (Gf q i j - F i j)) W ∧
      ∀ q ∈ W, ∀ k ≤ (3 : ℕ), ‖iteratedFDeriv ℝ k (fun q => star (Gf q i j - F i j)) q‖ ≤ B + BF :=
    fun j => tms_cap_star (hU j).1 (hU j).2
  have hP : ∀ j, ContDiffOn ℝ 3 (fun q => (Gf q i j - F i j) * star (Gf q i j - F i j)) W ∧
      ∀ q ∈ W, ∀ k ≤ (3 : ℕ), ‖iteratedFDeriv ℝ k
        (fun q => (Gf q i j - F i j) * star (Gf q i j - F i j)) q‖ ≤
          8 * (B + BF) * (B + BF) := fun j =>
    tms_cap_mul hW (hU j).1 (hU j).2 (hUs j).1 (hUs j).2
  obtain ⟨hX1, hX2⟩ := tms_cap_sum hW Finset.univ (fun j => ((w j : ℝ) : ℂ))
    (f := fun j q => (Gf q i j - F i j) * star (Gf q i j - F i j))
    (fun j _ => (hP j).1) (fun j _ => (hP j).2)
  have hat : ∀ {f : (Site l → ℝ) × ℝ → ℂ}, ContDiffOn ℝ 3 f W → ContDiffAt ℝ 2 f p :=
    fun hf => (hf.contDiffAt (hW.mem_nhds hp)).of_le (by norm_num)
  have hUa : ∀ j, ContDiffAt ℝ 2 (fun q => Gf q i j - F i j) p := fun j => hat (hU j).1
  have hUsa : ∀ j, ContDiffAt ℝ 2 (fun q => star (Gf q i j - F i j)) p := fun j => hat (hUs j).1
  have hPa : ∀ j ∈ Finset.univ, ContDiffAt ℝ 2
      (fun q => (Gf q i j - F i j) * star (Gf q i j - F i j)) p := fun j _ => hat (hP j).1
  obtain ⟨hgs, hns⟩ := tms_gen_sum (γ := γ) Finset.univ (fun j => ((w j : ℝ) : ℂ)) hPa
  have hm : ∀ j, _ := fun j => tms_gen_mul hγ (hUa j) (hUsa j)
  have hst : ∀ j, _ := fun j => tms_gen_star (γ := γ) (hUa j)
  have hsub : ∀ j, _ := fun j => tms_gen_sub (γ := γ) (u := fun q => Gf q i j) (p := p) (F i j)
  refine ⟨hX1, fun q hq k hk => (hX2 q hq k hk).trans (le_of_eq (Finset.sum_congr rfl fun j _ => by
    rw [Complex.norm_real, Real.norm_eq_abs])), ?_, fun k => ?_⟩
  · rw [hgs]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hm j).1, (hst j).1, (hsub j).1]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hst j).2 k, (hsub j).2 k]
  · rw [hns k]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hm j).2 k, (hst j).2 k, (hsub j).2 k]

/-- The square observable `Φ = ∑_i η X_i²` of `C³` functions `X_i` with caps `B_X` on an open
set: `Φ` is `C³` with cap `∑_i|η|·8B_X²`, and
`𝓛Φ = ∑_iη(2X_i𝓛X_i + ∑_k(n_kX_i)²)`. -/
private theorem tms_sq {γ : ℝ} (hγ : 0 ≤ γ) {W : Set ((Site l → ℝ) × ℝ)} (hW : IsOpen W)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ W) (X : Site l → (Site l → ℝ) × ℝ → ℂ) {BX : ℝ}
    (hX : ∀ i, ContDiffOn ℝ 3 (X i) W)
    (hXB : ∀ i, ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j (X i) q‖ ≤ BX) (η : ℝ) :
    ContDiffOn ℝ 3 (fun q => ∑ i, ((η : ℝ) : ℂ) * (X i q * X i q)) W ∧
      (∀ q ∈ W, ∀ k ≤ (3 : ℕ), ‖iteratedFDeriv ℝ k (fun q => ∑ i, ((η : ℝ) : ℂ) * (X i q * X i q)) q‖ ≤
        ∑ _i : Site l, |η| * (8 * BX * BX)) ∧
      gen γ (fun q => ∑ i, ((η : ℝ) : ℂ) * (X i q * X i q)) p =
        ∑ i, ((η : ℝ) : ℂ) * (X i p * gen γ (X i) p + X i p * gen γ (X i) p +
          ∑ k, noiseCoef γ (X i) p k * noiseCoef γ (X i) p k) := by
  have hP : ∀ i, ContDiffOn ℝ 3 (fun q => X i q * X i q) W ∧
      ∀ q ∈ W, ∀ k ≤ (3 : ℕ), ‖iteratedFDeriv ℝ k (fun q => X i q * X i q) q‖ ≤ 8 * BX * BX :=
    fun i => tms_cap_mul hW (hX i) (hXB i) (hX i) (hXB i)
  obtain ⟨h1, h2⟩ := tms_cap_sum hW Finset.univ (fun _ => ((η : ℝ) : ℂ))
    (f := fun i q => X i q * X i q) (fun i _ => (hP i).1) (fun i _ => (hP i).2)
  have hat : ∀ {f : (Site l → ℝ) × ℝ → ℂ}, ContDiffOn ℝ 3 f W → ContDiffAt ℝ 2 f p :=
    fun hf => (hf.contDiffAt (hW.mem_nhds hp)).of_le (by norm_num)
  obtain ⟨hgs, -⟩ := tms_gen_sum (γ := γ) Finset.univ (fun _ => ((η : ℝ) : ℂ))
    (u := fun i q => X i q * X i q) (p := p) fun i _ => hat (hP i).1
  refine ⟨h1, fun q hq k hk => (h2 q hq k hk).trans (le_of_eq (Finset.sum_congr rfl fun j _ => by
    rw [Complex.norm_real, Real.norm_eq_abs])), ?_⟩
  rw [hgs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(tms_gen_mul hγ (hat (hX i)) (hat (hX i))).1]

end Obs


/-! ### The coefficients `G̃` at a good node -/

section Smooth

open scoped Matrix.Norms.L2Operator

/-- The entries of `(H − E − β[ν])⁻¹` as functions of the state are `C³` at a state where `ν` is
`C³` and the pencil is invertible. -/
private theorem tms_G_contDiffAt {E γ : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {q : (Site l → ℝ) × ℝ} (hν : ContDiffAt ℝ 3 ν q)
    (hr : IsUnit (fieldPencil (respHam q.1) E (remVar γ q.2) (ν q)).det) (a b : Site l) :
    ContDiffAt ℝ 3 (fun q' => (fieldPencil (respHam q'.1) E (remVar γ q'.2) (ν q'))⁻¹ a b) q := by
  have hU : IsUnit (fieldPencil (respHam q.1) E (remVar γ q.2) (ν q)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hr
  have hb : ContDiff ℝ 3 (fun q' : (Site l → ℝ) × ℝ => remVar γ q'.2) :=
    contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg)
  have e : (fun q' => fieldPencil (respHam q'.1) E (remVar γ q'.2) (ν q')) = fun q' =>
      (hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
        rootBranch_dg ((rootBranch_incl.comp (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ)) q' -
          remVar γ q'.2 • ν q') := by
    have hdg : ∀ v : Site l → ℂ, rootBranch_dg (l := l) v = diagonal v := fun _ => rfl
    have hincl : ∀ (k : Site l → ℝ) (z : Site l), rootBranch_incl (l := l) k z = (k z : ℂ) :=
      fun _ _ => rfl
    funext q'
    rw [hdg]
    ext i k
    simp only [fieldPencil, respHam, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      diagonal_apply]
    split_ifs with hik
    · subst hik
      simp [hincl, Complex.real_smul]
      ring
    · simp
  have hP : ContDiffAt ℝ 3 (fun q' => fieldPencil (respHam q'.1) E (remVar γ q'.2) (ν q')) q := by
    rw [e]
    have h1 : ContDiffAt ℝ 3 (fun q' : (Site l → ℝ) × ℝ =>
        (rootBranch_incl.comp (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ)) q') q :=
      (ContinuousLinearMap.contDiff _).contDiffAt
    have h2 : ContDiffAt ℝ 3 (fun q' : (Site l → ℝ) × ℝ => remVar γ q'.2 • ν q') q :=
      hb.contDiffAt.smul hν
    have h3 := ((rootBranch_dg (l := l)).contDiff (n := 3)).contDiffAt.comp q (h1.sub h2)
    exact contDiffAt_const.add h3
  have hinv : ContDiffAt ℝ 3 (fun q' => Ring.inverse
      (fieldPencil (respHam q'.1) E (remVar γ q'.2) (ν q'))) q := by
    have h4 := contDiffAt_ringInverse ℝ (n := 3) hU.unit
    rw [IsUnit.unit_spec] at h4
    exact h4.comp q hP
  refine ((rootBranch_entry a b).contDiff.contDiffAt.comp q hinv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q' => ?_)
  exact congrArg (fun M : Matrix (Site l) (Site l) ℂ => M a b)
    (Matrix.nonsing_inv_eq_ringInverse (fieldPencil (respHam q'.1) E (remVar γ q'.2) (ν q')))

end Smooth

section Node

/-- In the window `Y = Im m ≥ 1`. -/
private theorem tms_Y1 (aE : ℝ) (haE : 0 < aE) : ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) →
    ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → 1 ≤ m.im := by
  obtain ⟨Cw, hCw, hW⟩ := freeRoot_window aE haE
  obtain ⟨𝔪₁, h𝔪₁⟩ := hW 1 one_pos
  refine ⟨max 𝔪₁ (Real.exp Cw), fun 𝔪 h𝔪 l _ hl E hE m hm => ?_⟩
  obtain ⟨hz, -, -, hlog⟩ := h𝔪₁ 𝔪 ((le_max_left _ _).trans h𝔪) l hl E hE m hm
  have he : Real.exp Cw ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔪0 : 0 < 𝔪 := (Real.exp_pos _).trans_le he
  have hlog𝔪 : Cw ≤ Real.log 𝔪 := by
    rw [← Real.log_exp Cw]
    exact Real.log_le_log (Real.exp_pos _) he
  have hzim : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im = m.im / 𝔪 := by
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
    ring
  rw [hzim] at hz hlog
  have hY : 0 < m.im := by
    have := mul_pos hz h𝔪0
    rwa [div_mul_cancel₀ _ h𝔪0.ne'] at this
  by_contra hlt
  push Not at hlt
  have hlY : Real.log m.im < 0 := Real.log_neg hY hlt
  have h1 : Real.log 𝔪 - Real.log m.im ≤ |Real.log (m.im / 𝔪)| := by
    rw [Real.log_div hY.ne' h𝔪0.ne']
    rw [abs_sub_comm]
    exact le_abs_self _
  nlinarith

/-- Ward at a positive root with `Im ν ∈ [Y/2, 2Y]`: `β̃ ∑_j |G̃_ji|² ≤ 4` for `β̃ ≥ 0`. -/
private theorem tms_ward_col (Z : Site l → ℝ) {E β Y : ℝ} (hβ : 0 ≤ β) (hY : 0 < Y)
    {ν : Site l → ℂ} (hν : IsPositiveRoot (respHam Z) E β ν)
    (hy : ∀ x, Y / 2 ≤ (ν x).im ∧ (ν x).im ≤ 2 * Y) (i : Site l) :
    β * ∑ j, ‖(fieldPencil (respHam Z) E β ν)⁻¹ j i‖ ^ 2 ≤ 4 := by
  set G := (fieldPencil (respHam Z) E β ν)⁻¹ with hG
  have hHs : (respHam Z - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian :=
    (gen_herm Z).sub (isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
  have hGK : (respHam Z - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
      diagonal (fun z => (β : ℂ) * ν z)) * G = 1 := by
    have e : fieldPencil (respHam Z) E β ν =
        respHam Z - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
        diagonal (fun z => (β : ℂ) * ν z) := by
      rw [fieldPencil, ← diagonal_smul]
      rfl
    rw [← e, hG]
    exact mul_nonsing_inv _ hν.1
  have hw := Ward.weighted_column hHs hGK i
  have hGi : G i i = ν i := (hν.2.1 i).symm
  rw [hGi] at hw
  have hsum : β * (Y / 2) * ∑ j, ‖G j i‖ ^ 2 ≤ (ν i).im := by
    rw [hw, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Complex.im_ofReal_mul]
    have := (hy j).1
    have h0 : 0 ≤ ‖G j i‖ ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left this hβ]
  have h2 := (hy i).2
  have hS : 0 ≤ ∑ j, ‖G j i‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  nlinarith

/-- Order-zero bound of an entry at a positive root: `β Im ν_z |G_zx|² ≤ Im ν_x`. -/
private theorem tms_entry0 (Z : Site l → ℝ) {E β : ℝ} (hβ : 0 ≤ β) {ν : Site l → ℂ}
    (hν : IsPositiveRoot (respHam Z) E β ν) (z x : Site l) :
    β * (ν z).im * ‖(fieldPencil (respHam Z) E β ν)⁻¹ z x‖ ^ 2 ≤ (ν x).im := by
  set G := (fieldPencil (respHam Z) E β ν)⁻¹ with hG
  have hHs : (respHam Z - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian :=
    (gen_herm Z).sub (isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
  have hGK : (respHam Z - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
      diagonal (fun z => (β : ℂ) * ν z)) * G = 1 := by
    have e : fieldPencil (respHam Z) E β ν =
        respHam Z - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
        diagonal (fun z => (β : ℂ) * ν z) := by
      rw [fieldPencil, ← diagonal_smul]
      rfl
    rw [← e, hG]
    exact mul_nonsing_inv _ hν.1
  have hw := Ward.weighted_column hHs hGK x
  have hGi : G x x = ν x := (hν.2.1 x).symm
  rw [hGi] at hw
  rw [hw]
  have hterm : ∀ y ∈ (Finset.univ : Finset (Site l)),
      0 ≤ ((β : ℂ) * ν y).im * ‖G y x‖ ^ 2 := fun y _ => by
    rw [Complex.im_ofReal_mul]
    exact mul_nonneg (mul_nonneg hβ (hν.2.2 y).le) (sq_nonneg _)
  have h1 := Finset.single_le_sum hterm (Finset.mem_univ z)
  rw [Complex.im_ofReal_mul] at h1
  exact h1

/-- The noise of `G̃_ab` from (13.21): for `S` symmetric with `‖S‖ ≤ c`,
`∑_k|√β(G diag(Se_k) G)_ab|² ≤ βc²∑_x|G_ax|²|G_xb|²`. -/
private theorem tms_noise (G S : Matrix (Site l) (Site l) ℂ) {β c : ℝ} (hβ : 0 ≤ β)
    (hS : OpNormLe S c) (hSs : ∀ a b, S b a = S a b) (a b : Site l) :
    ∑ k, ‖(-((Real.sqrt β : ℂ) • (G * diagonal (fun x => S x k) * G))) a b‖ ^ 2 ≤
      β * c ^ 2 * ∑ x, ‖G a x‖ ^ 2 * ‖G x b‖ ^ 2 := by
  set t : Site l → ℂ := fun x => G a x * G x b with ht
  have e : ∀ k, (-((Real.sqrt β : ℂ) • (G * diagonal (fun x => S x k) * G))) a b =
      -(Real.sqrt β : ℂ) * (S *ᵥ t) k := by
    intro k
    rw [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, neg_mul]
    simp only [mul_diagonal, mulVec, dotProduct, ht]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    rw [hSs]
    ring
  simp only [e, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg β), mul_pow, Real.sq_sqrt hβ]
  rw [← Finset.mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  refine (hS t).trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ht, norm_mul, mul_pow]

/-- `exp(s) ≤ 𝔪⁷` for `s ≤ C_T log 𝔪`, `C_T ≤ 7`, `𝔪 ≥ 1`. -/
private theorem tms_exp {𝔪 CT s : ℝ} (h𝔪 : 1 ≤ 𝔪) (hCT : CT ≤ 7) (hs : s ≤ CT * Real.log 𝔪) :
    Real.exp s ≤ 𝔪 ^ 7 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hlog0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪
  have h7 := mul_le_mul_of_nonneg_right hCT hlog0
  have : s ≤ (7 : ℕ) * Real.log 𝔪 := by push_cast; linarith
  calc Real.exp s ≤ Real.exp ((7 : ℕ) * Real.log 𝔪) := Real.exp_le_exp.mpr this
    _ = 𝔪 ^ 7 := by rw [Real.exp_natCast_mul, Real.exp_log h𝔪0]


set_option maxHeartbeats 1000000 in -- the window facts, the branch and the caps in one proof
/-- The coefficients `G̃` along the continuation step from a good node of §13 in the window:
`G̃` is `C³` on the step ball of radius `V^{−A₁}/C₁` with iterated derivatives of order `0` to
`3` at most `C₁V^{A₁}`, the step continues there, and at the node `G̃` is symmetric, satisfies
the Ward bound `β̃∑_b|G̃_ab|² ≤ 4`, has the drift `a_sηG̃𝒵G̃` and the noise
`−√β̃G̃diag(Se_k)G̃` of (13.21) with `∑_k|noise|² ≤ β̃C₁²∑_x|G̃_ax|²|G̃_xb|²`. -/
theorem typicalMixtureSteps_node (aE cg Cg CL CT aρ : ℝ) (haE : 0 < aE) (hcg : 0 < cg)
    (hCL : 4 ≤ CL) (hCT : CT ≤ 7) (haρ : 19 ≤ aρ) :
    ∃ C₁ A₁ 𝔪₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ 2 ≤ 𝔪₁ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ CT * Real.log 𝔪 →
    comparisonNode_margin E 𝔪 cg m p ν₀ →
    let V := (l : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    let W : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C₁ * V ^ (-A₁)}
    let Gf : (Site l → ℝ) × ℝ → Site l → Site l → ℂ := fun q =>
      (branchData 𝔪 E (1 / 𝔪) (fun q' => (contStep E (1 / 𝔪) ρ q' ν₀).getD 0) q).G
    let d := branchData 𝔪 E (1 / 𝔪) (fun _ => ν₀) p
    1 ≤ m.im ∧ m.im ≤ 𝔪 ∧ remVar (1 / 𝔪) p.2 ≤ 1 ∧ 𝔪 ^ 8 ≤ V ∧
      (∀ q ∈ W, (contStep E (1 / 𝔪) ρ q ν₀).isSome) ∧
      (∀ a b, ContDiffOn ℝ 3 (fun q => Gf q a b) W) ∧
      (∀ a b, ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j (fun q => Gf q a b) q‖ ≤ C₁ * V ^ A₁) ∧
      Gf p = d.G ∧
      (∀ a b, gen (1 / 𝔪) (fun q => Gf q a b) p =
        (((Real.exp (-p.2) * (1 / 𝔪 * m.im) : ℝ) : ℂ) • (d.G * physZ d m.im * d.G)) a b) ∧
      (∀ a b, ∑ k, ‖noiseCoef (1 / 𝔪) (fun q => Gf q a b) p k‖ ^ 2 ≤
        remVar (1 / 𝔪) p.2 * C₁ ^ 2 * ∑ x, ‖d.G a x‖ ^ 2 * ‖d.G x b‖ ^ 2) ∧
      (∀ a b, d.G b a = d.G a b) ∧
      (∀ a, remVar (1 / 𝔪) p.2 * ∑ b, ‖d.G a b‖ ^ 2 ≤ 4) := by
  obtain ⟨𝔪b, -, hbr⟩ := comparisonNode_branch aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  have hc0 : 0 < min 1 cg := lt_min one_pos hcg
  set Ca := 4 / min 1 cg with hCadef
  have hCa : 1 ≤ Ca := by
    rw [hCadef, le_div_iff₀ hc0]; linarith [min_le_left 1 cg]
  obtain ⟨Cd, A, hCd, hA, hcs⟩ := contStep_branch Ca hCa
  obtain ⟨𝔪y, hY1⟩ := tms_Y1 aE haE
  obtain ⟨Cw, -, hWin⟩ := freeRoot_window aE haE
  obtain ⟨𝔪w, hwin⟩ := hWin 1 one_pos
  set C₁ := 1000 * Ca + Cd + 4 with hC₁
  set A₁ := 20 + aρ + A with hA₁
  refine ⟨C₁, A₁, max (max 𝔪b 𝔪y) (max 𝔪w (1000 * Ca + 2)), by linarith, by linarith,
    (by linarith : (2 : ℝ) ≤ 1000 * Ca + 2).trans ((le_max_right _ _).trans (le_max_right _ _)),
    ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg V ρ W Gf d
  have h𝔪b : 𝔪b ≤ 𝔪 := (le_max_left _ _).trans ((le_max_left _ _).trans h𝔪)
  have h𝔪y : 𝔪y ≤ 𝔪 := (le_max_right _ _).trans ((le_max_left _ _).trans h𝔪)
  have h𝔪w : 𝔪w ≤ 𝔪 := (le_max_left _ _).trans ((le_max_right _ _).trans h𝔪)
  have h𝔪C : 1000 * Ca + 2 ≤ 𝔪 := (le_max_right _ _).trans ((le_max_right _ _).trans h𝔪)
  have h𝔪2 : 2 ≤ 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY : 1 ≤ m.im := hY1 𝔪 h𝔪y l hl E hE m hm
  have hY0 : 0 < m.im := by linarith
  -- window facts
  obtain ⟨-, hzr, -, -⟩ := hwin 𝔪 h𝔪w l hl E hE m hm
  have hzre : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).re = E + m.re / 𝔪 := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    ring
  have hzim : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im = m.im / 𝔪 := by
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
    ring
  rw [hzre, hzim] at hzr
  have hE1 : |E| ≤ 1 := hE.trans (Real.rpow_le_one_of_one_le_of_nonpos h𝔪1 (by linarith))
  have hY𝔪 : m.im ≤ 𝔪 := by
    have h1 : m.im / 𝔪 ≤ 1 := by linarith [abs_nonneg (E + m.re / 𝔪)]
    rwa [div_le_one h𝔪0] at h1
  have hRe : |m.re| ≤ 2 * 𝔪 := by
    have h1 : |E + m.re / 𝔪| ≤ 1 := by linarith [div_pos hY0 h𝔪0]
    have h2 : |m.re / 𝔪| ≤ 2 := by
      have := abs_sub (E + m.re / 𝔪) E
      rw [add_sub_cancel_left] at this
      linarith
    rw [abs_div, abs_of_pos h𝔪0, div_le_iff₀ h𝔪0] at h2
    linarith
  have hl2 : 𝔪 ^ 8 ≤ V := by
    calc 𝔪 ^ 8 = (𝔪 ^ 4) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hl 2
  have h𝔪8 : 𝔪 ≤ 𝔪 ^ 8 := le_self_pow₀ h𝔪1 (by norm_num)
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 < V := by linarith
  have hβ0 : 0 < remVar (1 / 𝔪) p.2 := mul_pos (by positivity) (Real.exp_pos _)
  have hβ1 : remVar (1 / 𝔪) p.2 ≤ 1 := by
    rw [remVar, Real.exp_neg]
    have h1 : (Real.exp p.2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_exp hs0)
    have h2 : 1 / 𝔪 ≤ 1 := by rw [div_le_one h𝔪0]; exact h𝔪1
    calc 1 / 𝔪 * (Real.exp p.2)⁻¹ ≤ 1 * 1 :=
          mul_le_mul h2 h1 (inv_pos.mpr (Real.exp_pos _)).le zero_le_one
      _ = 1 := one_mul 1
  have hβinv : (remVar (1 / 𝔪) p.2)⁻¹ ≤ (l : ℝ) ^ 2 := by
    rw [remVar, Real.exp_neg, mul_inv, inv_inv, one_div, inv_inv]
    calc 𝔪 * Real.exp p.2 ≤ 𝔪 * 𝔪 ^ 7 := mul_le_mul_of_nonneg_left (tms_exp h𝔪1 hCT hsT) h𝔪0.le
      _ = 𝔪 ^ 8 := by ring
      _ ≤ _ := hl2
  -- the branch of the comparison
  obtain ⟨hst, hνp, -, hyd, -, -⟩ := hbr 𝔪 h𝔪b l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  have hroot : IsPositiveRoot (respHam p.1) E (remVar (1 / 𝔪) p.2) ν₀ := hmarg.1
  have hy : ∀ x, m.im / 2 ≤ (ν₀ x).im ∧ (ν₀ x).im ≤ 2 * m.im := fun x => by
    have h := hyd x
    change 1 / 2 ≤ (ν₀ x / (m.im : ℂ)).im ∧ (ν₀ x / (m.im : ℂ)).im ≤ 2 at h
    rw [Complex.div_ofReal_im, le_div_iff₀ hY0, div_le_iff₀ hY0] at h
    constructor <;> linarith [h.1, h.2]
  -- the inverse cap of the branch data at the node
  have hinvcl : InvBound (clData E (1 / 𝔪) m.im p ν₀) Ca := by
    have h := hst.2.2.2.2.2.1
    have e : branchCl E (1 / 𝔪) m.im
        (fun q => (contStep E (1 / 𝔪) ρ q ν₀).getD 0) p = clData E (1 / 𝔪) m.im p ν₀ := by
      simp only [branchCl]
      exact congrArg (clData E (1 / 𝔪) m.im p) hνp
    rw [e] at h
    exact h
  have hQeq : analyticQ (clData E (1 / 𝔪) m.im p ν₀).G (clData E (1 / 𝔪) m.im p ν₀).β =
      analyticQ (branchData (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p).G
        (branchData (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p).β := by
    ext a b
    have hYc : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY0.ne'
    simp only [analyticQ, of_apply, clData, branchData, Matrix.smul_apply, smul_eq_mul]
    push_cast
    field_simp
  have hinvb : InvBound (branchData (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p) Ca := by
    have hh1 : 0 < (clData E (1 / 𝔪) m.im p ν₀).h := by
      change 0 < m.im ^ 2 * remVar (1 / 𝔪) p.2 / (1 / (1 / 𝔪 * m.im))
      positivity
    have hy1 : ∀ x, 0 < (clData E (1 / 𝔪) m.im p ν₀).y x := fun x => by
      change 0 < (ν₀ x / (m.im : ℂ)).im
      rw [Complex.div_ofReal_im]
      exact div_pos (hroot.2.2 x) hY0
    have hh2 : 0 < (branchData (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p).h := by
      change 0 < remVar (1 / 𝔪) p.2 / (1 / (1 / 𝔪))
      positivity
    have hy2 : ∀ x, 0 < (branchData (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p).y x :=
      fun x => hroot.2.2 x
    rw [invBound_iff_opNormLe _ _ hh1 hy1] at hinvcl
    rw [invBound_iff_opNormLe _ _ hh2 hy2, ← hQeq]
    exact hinvcl
  -- the field cap
  have hcap : FieldCap (branchData (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p) ((l : ℝ) ^ 2) := by
    intro x
    change ‖ν₀ x‖ + 1 / (ν₀ x).im ≤ (l : ℝ) ^ 2
    have hsup := hmarg.2.1
    have hpt : ‖ν₀ x / (m.im : ℂ) - m / (m.im : ℂ)‖ ≤ 1 / 8 :=
      le_trans (le_ciSup (f := fun x => ‖(clData E (1 / 𝔪) m.im p ν₀).ν x - m / (m.im : ℂ)‖)
        (Set.finite_range _).bddAbove x) hsup
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY0,
      div_le_iff₀ hY0] at hpt
    have hm1 : ‖m‖ ≤ 3 * 𝔪 := by
      calc ‖m‖ ≤ |m.re| + |m.im| := Complex.norm_le_abs_re_add_abs_im m
        _ ≤ 2 * 𝔪 + 𝔪 := by rw [abs_of_pos hY0]; linarith
        _ = 3 * 𝔪 := by ring
    have hn : ‖ν₀ x‖ ≤ ‖m‖ + ‖ν₀ x - m‖ := by
      calc ‖ν₀ x‖ = ‖m + (ν₀ x - m)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    have hi : 1 / (ν₀ x).im ≤ 2 := by
      rw [div_le_iff₀ (hroot.2.2 x)]
      linarith [(hy x).1]
    have h7 : (2 : ℝ) ^ 7 ≤ 𝔪 ^ 7 := pow_le_pow_left₀ (by norm_num) h𝔪2 7
    have h8 : 6 * 𝔪 ≤ 𝔪 ^ 8 := by
      have : 𝔪 ^ 8 = 𝔪 * 𝔪 ^ 7 := by ring
      rw [this]; nlinarith
    have hpt' : ‖ν₀ x - m‖ ≤ 𝔪 := by linarith
    linarith
  -- the step radius
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hV0 _
  have hρV : ρ ≤ V ^ (-1 : ℝ) * V ^ (-18 : ℝ) := by
    rw [← Real.rpow_add hV0]
    exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
  have hρle : ρ ≤ 1 / (1000 * Ca) * V ^ (-18 : ℝ) := by
    refine hρV.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hV0.le _))
    rw [Real.rpow_neg_one, one_div]
    exact inv_anti₀ (by positivity) (by linarith)
  obtain ⟨hIB, -, hνp', hstep, hinv2, hder⟩ := hcs l E (1 / 𝔪) V ρ p ν₀ (by positivity) le_rfl
    hβinv hroot hinvb hcap hρ0 hρle
  set ν : (Site l → ℝ) × ℝ → Site l → ℂ := fun q => (contStep E (1 / 𝔪) ρ q ν₀).getD 0 with hνdef
  have hWU : ∀ q ∈ W, ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / (1000 * Ca) * V ^ (-18 : ℝ) * ρ := by
    intro q hq
    have hq' : ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C₁ * V ^ (-A₁) := hq
    refine hq'.trans_le ?_
    have h1 : 1 / C₁ ≤ 1 / (1000 * Ca) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : V ^ (-A₁) ≤ V ^ (-18 : ℝ) * ρ := by
      rw [← Real.rpow_add hV0]
      exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    calc 1 / C₁ * V ^ (-A₁) ≤ 1 / (1000 * Ca) * (V ^ (-18 : ℝ) * ρ) :=
          mul_le_mul h1 h2 (Real.rpow_nonneg hV0.le _) (by positivity)
      _ = _ := by ring
  have hrad1 : 1 / (1000 * Ca) * V ^ (-18 : ℝ) * ρ ≤ 1 / 2 := by
    have h1 : 1 / (1000 * Ca) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : V ^ (-18 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
    have h3 : ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith)
    calc _ ≤ 1 / 2 * 1 * 1 := mul_le_mul (mul_le_mul h1 h2 (Real.rpow_nonneg hV0.le _)
          (by norm_num)) h3 hρ0.le (by norm_num)
      _ = 1 / 2 := by norm_num
  have hWo : IsOpen W := (tms_W p (1 / C₁ * V ^ (-A₁))).1
  have hpW : p ∈ W := by
    show ‖p.1 - p.1‖ + |p.2 - p.2| < 1 / C₁ * V ^ (-A₁)
    simp only [sub_self, norm_zero, abs_zero, add_zero]
    have : 0 < V ^ (-A₁) := Real.rpow_pos_of_pos hV0 _
    positivity
  -- order-zero bounds on the step ball
  have hρV1 : ρ ≤ V⁻¹ := by
    refine hρV.trans ?_
    rw [Real.rpow_neg_one]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hV0.le)
      (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num))
  have hβq : ∀ q ∈ W, (3 * V)⁻¹ ≤ remVar (1 / 𝔪) q.2 := by
    intro q hq
    have hd : |p.2 - q.2| < 1 / 2 := by
      rw [abs_sub_comm]
      have := hWU q hq
      have := norm_nonneg (q.1 - p.1)
      linarith
    obtain ⟨hd1, -⟩ := abs_lt.mp hd
    have he : 1 / 3 ≤ Real.exp (p.2 - q.2) := by
      have h1 := Real.add_one_le_exp (p.2 - q.2)
      linarith
    have e : remVar (1 / 𝔪) q.2 = remVar (1 / 𝔪) p.2 * Real.exp (p.2 - q.2) := by
      simp only [remVar]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have hβp1 : V⁻¹ ≤ remVar (1 / 𝔪) p.2 := (inv_le_comm₀ hβ0 hV0).mp hβinv
    rw [e, mul_inv]
    have := mul_le_mul hβp1 he (by norm_num) hβ0.le
    linarith
  have hν0 : ∀ x, ‖ν₀ x‖ ≤ V ∧ V⁻¹ ≤ (ν₀ x).im := by
    intro x
    have hc : ‖ν₀ x‖ + 1 / (ν₀ x).im ≤ V := hcap x
    have hy0 : 0 < (ν₀ x).im := hroot.2.2 x
    have h1 : 0 < 1 / (ν₀ x).im := by positivity
    refine ⟨by linarith, (inv_le_comm₀ hy0 hV0).mp ?_⟩
    rw [inv_eq_one_div]
    linarith [norm_nonneg (ν₀ x)]
  have hνq : ∀ q ∈ W, ∀ x, ‖ν q x‖ ≤ 2 * V ∧ (2 * V)⁻¹ ≤ (ν q x).im := by
    intro q hq x
    have hd : ‖ν q x - ν₀ x‖ ≤ ρ / 2 := (hstep q (hWU q hq)).2 x
    obtain ⟨h1, h2⟩ := hν0 x
    refine ⟨?_, ?_⟩
    · calc ‖ν q x‖ = ‖ν₀ x + (ν q x - ν₀ x)‖ := by rw [add_sub_cancel]
        _ ≤ ‖ν₀ x‖ + ‖ν q x - ν₀ x‖ := norm_add_le _ _
        _ ≤ 2 * V := by linarith [inv_le_one_of_one_le₀ hV1]
    · have h3 := Complex.abs_im_le_norm (ν q x - ν₀ x)
      rw [Complex.sub_im] at h3
      have h4 := (abs_le.mp h3).1
      rw [mul_inv]
      linarith
  have hGq : ∀ a b, ∀ q ∈ W, ‖Gf q a b‖ ≤ 4 * V ^ 2 := by
    intro a b q hq
    have hβ1q := hβq q hq
    have hβ0q : 0 < remVar (1 / 𝔪) q.2 := mul_pos (by positivity) (Real.exp_pos _)
    have hr := hIB.2.2 q (hWU q hq)
    have hw := tms_entry0 q.1 hβ0q.le hr a b
    obtain ⟨-, ha1⟩ := hνq q hq a
    obtain ⟨hb1, -⟩ := hνq q hq b
    have hib : (ν q b).im ≤ 2 * V := (Complex.im_le_norm _).trans hb1
    set g := ‖Gf q a b‖ with hg
    change remVar (1 / 𝔪) q.2 * (ν q a).im * g ^ 2 ≤ (ν q b).im at hw
    have hprod : (3 * V)⁻¹ * (2 * V)⁻¹ ≤ remVar (1 / 𝔪) q.2 * (ν q a).im :=
      mul_le_mul hβ1q ha1 (by positivity) hβ0q.le
    have e : (3 * V)⁻¹ * (2 * V)⁻¹ = (6 * V ^ 2)⁻¹ := by
      field_simp
      ring
    have h1 : (6 * V ^ 2)⁻¹ * g ^ 2 ≤ 2 * V := by
      rw [← e]
      have := mul_le_mul_of_nonneg_right hprod (sq_nonneg g)
      linarith
    have h6 : 0 < 6 * V ^ 2 := by positivity
    rw [inv_mul_le_iff₀ h6] at h1
    have h2 : g ^ 2 ≤ (4 * V ^ 2) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2
  -- the caps
  have hVA : V ^ A ≤ V ^ A₁ := Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
  have hV2A : V ^ 2 ≤ V ^ A₁ := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
  have hVA1 : 1 ≤ V ^ A₁ := Real.one_le_rpow hV1 (by linarith)
  have hcont : ∀ a b, ContDiffOn ℝ 3 (fun q => Gf q a b) W := fun a b q hq =>
    (tms_G_contDiffAt (hIB.2.1.contDiffAt (hIB.1.mem_nhds (hWU q hq))) (hIB.2.2 q (hWU q hq)).1
      a b).contDiffWithinAt
  have hcapG : ∀ a b, ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j (fun q => Gf q a b) q‖ ≤
      C₁ * V ^ A₁ := by
    intro a b q hq j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [norm_iteratedFDeriv_zero]
      refine (hGq a b q hq).trans ?_
      have : 4 ≤ C₁ := by linarith
      nlinarith
    · have h := (hder q (hWU q hq) j (Finset.mem_Icc.mpr ⟨hj0, hj⟩)).2 a b
      refine h.trans ?_
      have : Cd ≤ C₁ := by linarith
      have hVA0 : 0 ≤ V ^ A := Real.rpow_nonneg hV0.le _
      nlinarith
  -- the node
  have hGp : Gf p = d.G := by
    change (fieldPencil (respHam p.1) E (remVar (1 / 𝔪) p.2) (ν p))⁻¹ =
      (fieldPencil (respHam p.1) E (remVar (1 / 𝔪) p.2) ν₀)⁻¹
    rw [hνp']
  have hdd : branchData (1 / (1 / 𝔪)) E (1 / 𝔪) ν p = d := by
    simp only [one_div_one_div, d, branchData, hνp']
  have hsym : ∀ a b, d.G b a = d.G a b := fun a b =>
    root_resolvent_symm (gen_herm p.1) (gen_real p.1) hroot.1 a b
  have hphys := cl_physical (by positivity : (0 : ℝ) < 1 / 𝔪) hIB (p := p)
    (by show ‖p.1 - p.1‖ + |p.2 - p.2| < _; simp only [sub_self, norm_zero, abs_zero,
      add_zero]; exact (hWU p hpW).trans_le' (by simp)) (hinv2 p (hWU p hpW)).1
  simp only [hdd] at hphys
  obtain ⟨hnoise, -, hdrift⟩ := hphys
  have hS : OpNormLe (physS d) Ca := by
    have hh2 : 0 < d.h := by
      change 0 < remVar (1 / 𝔪) p.2 / 𝔪
      positivity
    have hy2 : ∀ x, 0 < d.y x := fun x => hroot.2.2 x
    have h := hinvb
    have e : branchData (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p = d := by
      simp only [one_div_one_div, d]
    rw [e, invBound_iff_opNormLe _ _ hh2 hy2] at h
    exact h.2
  have hSs : ∀ a b, physS d b a = physS d a b := by
    intro a b
    have hQ : (1 - analyticQ d.G d.β)ᵀ = 1 - analyticQ d.G d.β := by
      ext x z
      simp only [transpose_apply, Matrix.sub_apply, analyticQ, of_apply, hsym]
      by_cases h : x = z
      · subst h
        rfl
      · rw [one_apply_ne h, one_apply_ne (Ne.symm h)]
    have h := Matrix.transpose_nonsing_inv (1 - analyticQ d.G d.β)
    rw [hQ] at h
    have := congrFun (congrFun h a) b
    simpa [physS] using this
  refine ⟨hY, hY𝔪, hβ1, hl2, fun q hq => ?_, hcont, hcapG, hGp, fun a b => ?_, fun a b => ?_, hsym,
    fun a => ?_⟩
  · rw [(hstep q (hWU q hq)).1]
    rfl
  · have h := congrFun (congrFun (hdrift m.im hY0) a) b
    simp only [genM, of_apply] at h
    exact h
  · have h := tms_noise d.G (physS d) hβ0.le hS hSs a b
    have e : ∀ k, noiseCoef (1 / 𝔪) (fun q => Gf q a b) p k =
        (-((Real.sqrt d.β : ℂ) • (d.G * diagonal (fun x => physS d x k) * d.G))) a b := by
      intro k
      have := congrFun (congrFun (hnoise k) a) b
      simp only [noiseM, of_apply] at this
      exact this
    simp only [e]
    refine h.trans ?_
    have hS0 : 0 ≤ ∑ x, ‖d.G a x‖ ^ 2 * ‖d.G x b‖ ^ 2 :=
      Finset.sum_nonneg fun x _ => by positivity
    have : Ca ^ 2 ≤ C₁ ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    change remVar (1 / 𝔪) p.2 * Ca ^ 2 * _ ≤ _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hβ0.le) hS0
  · have h := tms_ward_col p.1 hβ0.le hY0 hroot hy a
    change remVar (1 / 𝔪) p.2 * ∑ b, ‖(fieldPencil (respHam p.1) E (remVar (1 / 𝔪) p.2) ν₀)⁻¹ a b‖ ^ 2 ≤ 4
    have e : ∀ b, (fieldPencil (respHam p.1) E (remVar (1 / 𝔪) p.2) ν₀)⁻¹ a b =
        (fieldPencil (respHam p.1) E (remVar (1 / 𝔪) p.2) ν₀)⁻¹ b a := fun b => (hsym a b).symm
    simp only [e]
    exact h

end Node


/-! ### One grid step of `m_i` and `η∑_im_i²` from a good node -/

section StepBounds

/-- The free root is a positive root of (4.2) at the state `(0, 0)`, where `G̃ = F`. -/
private theorem tms_root0 (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
    IsPositiveRoot (respHam (0 : Site l → ℝ)) E (remVar γ 0) (fun _ => m) ∧
      (fieldPencil (respHam (0 : Site l → ℝ)) E (remVar γ 0) (fun _ => m))⁻¹ =
        freeKernel l ((E : ℂ) + (γ : ℂ) * m) := by
  obtain ⟨hz, hroot⟩ := hm
  set z : ℂ := E + γ * m with hzdef
  have hpen : fieldPencil (respHam (0 : Site l → ℝ)) E (remVar γ 0) (fun _ => m) =
      hopping l - z • (1 : Matrix (Site l) (Site l) ℂ) := by
    simp only [fieldPencil, respHam, remVar, neg_zero, Real.exp_zero, mul_one]
    ext a b
    by_cases h : a = b
    · subst h
      simp [hzdef]
      ring
    · simp [h]
  have hK := hopping_sub_smul_mul_freeKernel (L := l) z hz.ne'
  have hinv : (fieldPencil (respHam (0 : Site l → ℝ)) E (remVar γ 0) (fun _ => m))⁻¹ =
      freeKernel l z := by
    rw [hpen]
    exact Matrix.inv_eq_right_inv hK
  refine ⟨⟨?_, fun x => ?_, fun x => ?_⟩, hinv⟩
  · rw [hpen]
    exact Matrix.isUnit_det_of_right_inverse hK
  · rw [hinv, freeKernel_diag]
    exact hroot
  · have h1 : z.im = γ * m.im := by simp [hzdef]
    rw [h1] at hz
    exact pos_of_mul_pos_right hz hγ.le

/-- The free kernel `F = (H − z)⁻¹` at the free root is symmetric with `μ`-row sums
`η∑_j|F_ij|² = Y` and entries `|F_ab| ≤ 𝔪`, in the window. -/
private theorem tms_free (aE : ℝ) (haE : 0 < aE) : ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) →
    ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    (∀ a b, freeKernel l z b a = freeKernel l z a b) ∧
      (∀ i, z.im * ∑ j, ‖freeKernel l z i j‖ ^ 2 = m.im) ∧
      (∀ a b, ‖freeKernel l z a b‖ ^ 2 ≤ 𝔪) := by
  obtain ⟨CM, 𝔪M, -, hmom⟩ := freeKernel_moments aE haE
  refine ⟨max 𝔪M 1, fun 𝔪 h𝔪 l _ hl E hE m hm => ?_⟩
  intro z
  have h𝔪0 : 0 < 𝔪 := by linarith [le_max_right 𝔪M 1]
  obtain ⟨hroot, hinv⟩ := tms_root0 (l := l) E (1 / 𝔪) (by positivity) m hm
  have hs : ∀ a b, freeKernel l z b a = freeKernel l z a b := fun a b => by
    have h := root_resolvent_symm (gen_herm (0 : Site l → ℝ)) (gen_real 0) hroot.1 a b
    have e : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m) = z := rfl
    rw [hinv, e] at h
    exact h
  have hcol : ∀ u, z.im * ∑ x, ‖freeKernel l z x u‖ ^ 2 = m.im := fun u =>
    (hmom 𝔪 ((le_max_left _ _).trans h𝔪) l hl E hE m hm u).1
  have hrow : ∀ i, z.im * ∑ j, ‖freeKernel l z i j‖ ^ 2 = m.im := fun i => by
    rw [← hcol i]
    simp only [hs i]
  refine ⟨hs, hrow, fun a b => ?_⟩
  have hzim : z.im = m.im / 𝔪 := by
    simp only [z, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
    ring
  have hz : 0 < z.im := hm.1
  have h1 : ‖freeKernel l z a b‖ ^ 2 ≤ ∑ j, ‖freeKernel l z a j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖freeKernel l z a j‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ b)
  have h2 : ∑ j, ‖freeKernel l z a j‖ ^ 2 = 𝔪 := by
    have := hrow a
    rw [hzim] at this hz
    have hY : 0 < m.im := by
      have := mul_pos hz h𝔪0
      rwa [div_mul_cancel₀ _ h𝔪0.ne'] at this
    field_simp at this
    nlinarith
  linarith


/-- `u ū = |u|²`. -/
private theorem tms_mulstar (u : ℂ) : u * star u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj']
  push_cast
  ring

/-- `u n̄ + ū n = 2Re(ū n)`. -/
private theorem tms_pair (u n : ℂ) : u * star n + star u * n = ((2 * (star u * n).re : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring

/-- The generator of a `C³` function with caps `K` and `β ≤ 1` is at most `(1 + N/2)K`. -/
private theorem tms_gen_norm {γ : ℝ} (hγ : 0 ≤ γ) {X : (Site l → ℝ) × ℝ → ℂ}
    {W : Set ((Site l → ℝ) × ℝ)} (hW : IsOpen W) (hX : ContDiffOn ℝ 3 X W)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ W) {K : ℝ}
    (hK : ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j X q‖ ≤ K) (hβ : remVar γ p.2 ≤ 1) :
    ‖gen γ X p‖ ≤ (1 + (Fintype.card (Site l) : ℝ) / 2) * K := by
  have hβ0 : 0 ≤ remVar γ p.2 := mul_nonneg hγ (Real.exp_pos _).le
  have h1 : ‖deriv (fun s => X (p.1, s)) p.2‖ ≤ K :=
    (tms_sliceS_norm hW hX hp).trans (hK p hp 1 (by norm_num))
  have h2 : ∀ j, ‖iteratedFDeriv ℝ 2 (fun Z => X (Z, p.2)) p.1 (fun _ => Pi.single j 1)‖ ≤ K :=
    fun j => by
      refine ((iteratedFDeriv ℝ 2 (fun Z => X (Z, p.2)) p.1).le_opNorm _).trans ?_
      simp only [tms_single_norm, Finset.prod_const_one, mul_one]
      exact (tms_sliceZ_norm hW hX hp (by norm_num)).trans (hK p hp 2 (by norm_num))
  have h3 : ‖∑ j, iteratedFDeriv ℝ 2 (fun Z => X (Z, p.2)) p.1 (fun _ => Pi.single j 1)‖ ≤
      (Fintype.card (Site l) : ℝ) * K := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j, ‖iteratedFDeriv ℝ 2 (fun Z => X (Z, p.2)) p.1 (fun _ => Pi.single j 1)‖
        ≤ ∑ _j : Site l, K := Finset.sum_le_sum fun j _ => h2 j
      _ = _ := by simp
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK p hp 0 (by norm_num))
  unfold gen
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hc : 0 ≤ (Fintype.card (Site l) : ℝ) * K := by positivity
  have : remVar γ p.2 / 2 * ‖∑ j, iteratedFDeriv ℝ 2 (fun Z => X (Z, p.2)) p.1
      (fun _ => Pi.single j 1)‖ ≤ 1 / 2 * ((Fintype.card (Site l) : ℝ) * K) :=
    mul_le_mul (by linarith) h3 (norm_nonneg _) (by norm_num)
  nlinarith

/-- A real-valued integrand of the grid step: integrability and the integral pass to `ℂ`. -/
private theorem tms_real_int (h : (Site l → ℝ) × ℝ → ℝ) (p : (Site l → ℝ) × ℝ) (v Δs r : ℝ)
    (hi : Integrable (fun w : Site l → ℝ => if ‖Real.sqrt v • w‖ + Δs < r then
      ((h (p.1 + Real.sqrt v • w, p.2 + Δs) : ℝ) : ℂ) - ((h p : ℝ) : ℂ) else 0)
      (stdGauss (Site l))) :
    Integrable (fun w : Site l → ℝ => if ‖Real.sqrt v • w‖ + Δs < r then
      h (p.1 + Real.sqrt v • w, p.2 + Δs) - h p else 0) (stdGauss (Site l)) ∧
    (∫ w, (if ‖Real.sqrt v • w‖ + Δs < r then
      ((h (p.1 + Real.sqrt v • w, p.2 + Δs) : ℝ) : ℂ) - ((h p : ℝ) : ℂ) else 0)
        ∂(stdGauss (Site l))) =
      (((∫ w, (if ‖Real.sqrt v • w‖ + Δs < r then
        h (p.1 + Real.sqrt v • w, p.2 + Δs) - h p else 0) ∂(stdGauss (Site l))) : ℝ) : ℂ) := by
  have e : (fun w : Site l → ℝ => if ‖Real.sqrt v • w‖ + Δs < r then
      ((h (p.1 + Real.sqrt v • w, p.2 + Δs) : ℝ) : ℂ) - ((h p : ℝ) : ℂ) else 0) =
      fun w => (((if ‖Real.sqrt v • w‖ + Δs < r then
        h (p.1 + Real.sqrt v • w, p.2 + Δs) - h p else 0 : ℝ)) : ℂ) := by
    funext w
    split_ifs <;> push_cast <;> rfl
  rw [e] at hi ⊢
  refine ⟨?_, integral_complex_ofReal⟩
  have := hi.re
  simpa using this


set_option maxHeartbeats 1000000 in -- the observables, their generators and the Taylor step
/-- One grid step from a good node of §13 in the window, for `ψ ≥ 0` with `ψ ≤ B_ψ` and
`F₀ψ ≤ 2Yψ`: with `m_i = η∑_jψ_j|(G̃ − F)_ij|²`, `d_i = η∑_jψ_j|(D₁)_ij|²` for the drift
`D₁ = a_sηG̃𝒵G̃` of (13.21), the cut increment of `m_i` over a step `(√v w, Δs)` has mean at
least `−2Δs√(m_id_i)` and that of `η∑_im_i²` has mean at most
`Δs((3 + 324C₁²)η∑m_i² + η∑d_i² + 12C₁²‖F₀²ψ‖²/Y²)`, up to
`200(V + 2)²K_xΔs^{3/2}/r²` (the drift bounds in the proof of (13.27)); the step continues on
the step ball, where `|G̃_ab| ≤ C₁V^{A₁}`. -/
theorem typicalMixtureSteps_stepBounds (aE cg Cg CL CT aρ : ℝ) (haE : 0 < aE) (hcg : 0 < cg)
    (hCL : 4 ≤ CL) (hCT : CT ≤ 7) (haρ : 19 ≤ aρ) :
    ∃ C₁ A₁ 𝔪₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ 2 ≤ 𝔪₁ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ CT * Real.log 𝔪 →
    comparisonNode_margin E 𝔪 cg m p ν₀ →
    ∀ (ψ : Site l → ℝ) (Bψ : ℝ), (∀ j, 0 ≤ ψ j) → (∀ j, ψ j ≤ Bψ) →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    let η := z.im
    let F := freeKernel l z
    (∀ i, η * ∑ j, ‖F i j‖ ^ 2 * ψ j ≤ 2 * m.im * ψ i) →
    let V := (l : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    let B := C₁ * V ^ A₁
    let Gf : (Site l → ℝ) × ℝ → Site l → Site l → ℂ := fun q =>
      (branchData 𝔪 E (1 / 𝔪) (fun q' => (contStep E (1 / 𝔪) ρ q' ν₀).getD 0) q).G
    let d := branchData 𝔪 E (1 / 𝔪) (fun _ => ν₀) p
    let Dm := ((Real.exp (-p.2) * (1 / 𝔪 * m.im) : ℝ) : ℂ) • (d.G * physZ d m.im * d.G)
    let hm : Site l → (Site l → ℝ) × ℝ → ℝ := fun i q => η * ∑ j, ψ j * ‖Gf q i j - F i j‖ ^ 2
    let hΦ : (Site l → ℝ) × ℝ → ℝ := fun q => η * ∑ i, hm i q ^ 2
    let mi : Site l → ℝ := fun i => η * ∑ j, ψ j * ‖d.G i j - F i j‖ ^ 2
    let di : Site l → ℝ := fun i => η * ∑ j, ψ j * ‖Dm i j‖ ^ 2
    let Kr := 8 * (B + V) ^ 2 * (V * η * Bψ)
    let Kx := Kr + V * η * (8 * Kr ^ 2)
    1 ≤ m.im ∧ remVar (1 / 𝔪) p.2 ≤ 1 ∧ 𝔪 ^ 8 ≤ V ∧
    (∀ q : (Site l → ℝ) × ℝ, ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C₁ * V ^ (-A₁) →
      (contStep E (1 / 𝔪) ρ q ν₀).isSome ∧ ∀ a b, ‖Gf q a b‖ ≤ B) ∧
    Gf p = d.G ∧ (∀ a b, ‖Dm a b‖ ≤ (1 + V) * B) ∧ (∀ a b, ‖F a b‖ ≤ V) ∧
    ∀ Δs v r : ℝ, 0 < Δs → Δs ≤ 1 →
      |v - remVar (1 / 𝔪) p.2 * Δs| ≤ remVar (1 / 𝔪) p.2 * Δs ^ 2 / 2 →
      0 < r → r ≤ 1 / C₁ * V ^ (-A₁) → r ≤ 1 →
      (∀ i, Integrable (fun w : Site l → ℝ => if ‖Real.sqrt v • w‖ + Δs < r then
          hm i (p.1 + Real.sqrt v • w, p.2 + Δs) - hm i p else 0) (stdGauss (Site l)) ∧
        -(Δs * (2 * Real.sqrt (mi i * di i))) -
            200 * (V + 2) ^ 2 * Kx * Real.sqrt Δs ^ 3 / r ^ 2 ≤
          ∫ w, (if ‖Real.sqrt v • w‖ + Δs < r then
            hm i (p.1 + Real.sqrt v • w, p.2 + Δs) - hm i p else 0) ∂(stdGauss (Site l))) ∧
      Integrable (fun w : Site l → ℝ => if ‖Real.sqrt v • w‖ + Δs < r then
          hΦ (p.1 + Real.sqrt v • w, p.2 + Δs) - hΦ p else 0) (stdGauss (Site l)) ∧
      ∫ w, (if ‖Real.sqrt v • w‖ + Δs < r then
          hΦ (p.1 + Real.sqrt v • w, p.2 + Δs) - hΦ p else 0) ∂(stdGauss (Site l)) ≤
        Δs * ((3 + 324 * C₁ ^ 2) * (η * ∑ i, mi i ^ 2) + η * (∑ i, di i ^ 2) +
          12 * C₁ ^ 2 * (η * ∑ i, (η * ∑ j, ‖F i j‖ ^ 2 * (η * ∑ k, ‖F j k‖ ^ 2 * ψ k)) ^ 2) /
            m.im ^ 2) + 200 * (V + 2) ^ 2 * Kx * Real.sqrt Δs ^ 3 / r ^ 2 := by
  obtain ⟨C₁, A₁, 𝔪₁, hC₁, hA₁, h𝔪₁, hnode⟩ :=
    typicalMixtureSteps_node aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪F, hfree⟩ := tms_free aE haE
  refine ⟨C₁, A₁, max 𝔪₁ 𝔪F, hC₁, hA₁, h𝔪₁.trans (le_max_left _ _), ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg ψ Bψ hψ hψB z η F hFψ V ρ B Gf d Dm
    hmf hΦ mi di Kr Kx
  obtain ⟨hY, hY𝔪, hβ1, hl2, hsome, hcont, hcapG, hGp, hgen, hnoise, hsym, hward⟩ :=
    hnode 𝔪 ((le_max_left _ _).trans h𝔪) l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  obtain ⟨hFs, hFrow, hFle⟩ := hfree 𝔪 ((le_max_right _ _).trans h𝔪) l hl E hE m hm
  have hGp' : ∀ i j, Gf p i j = d.G i j := fun i j => congrFun (congrFun hGp i) j
  have hgen' : ∀ i j, gen (1 / 𝔪) (fun q => Gf q i j) p = Dm i j := hgen
  have h𝔪1 : 1 ≤ 𝔪 := by linarith [h𝔪₁.trans ((le_max_left 𝔪₁ 𝔪F).trans h𝔪)]
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < m.im := by linarith
  have hη : 0 < η := hm.1
  have hγ : (0 : ℝ) ≤ 1 / 𝔪 := by positivity
  have hcard : (Fintype.card (Site l) : ℝ) = V := by
    simp only [Fintype.card_prod, ZMod.card, V]
    push_cast
    ring
  have hV1 : 1 ≤ V := (one_le_pow₀ h𝔪1).trans hl2
  have hV0 : 0 < V := by linarith
  have hB0 : 0 ≤ B := by positivity
  have hBψ : 0 ≤ Bψ := (hψ (0 : Site l)).trans (hψB 0)
  have hFV : ∀ a b, ‖F a b‖ ≤ V := fun a b => by
    have h1 := hFle a b
    have h2 : 𝔪 ≤ 𝔪 ^ 2 := le_self_pow₀ h𝔪1 two_ne_zero
    have h3 : ‖F a b‖ ≤ 𝔪 := by nlinarith [norm_nonneg (F a b)]
    have h4 : 𝔪 ≤ 𝔪 ^ 8 := le_self_pow₀ h𝔪1 (by norm_num)
    linarith
  set R := 1 / C₁ * V ^ (-A₁) with hR
  set W : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < R} with hW
  have hWo : IsOpen W := (tms_W p R).1
  have hpW : p ∈ W := by
    show ‖p.1 - p.1‖ + |p.2 - p.2| < R
    simp only [sub_self, norm_zero, abs_zero, add_zero, hR]
    have : 0 < V ^ (-A₁) := Real.rpow_pos_of_pos hV0 _
    have : 0 < 1 / C₁ := by positivity
    positivity
  -- the observables over `ℂ`
  set Xr : Site l → (Site l → ℝ) × ℝ → ℂ := fun i q => ∑ j, ((η * ψ j : ℝ) : ℂ) *
    ((Gf q i j - F i j) * star (Gf q i j - F i j)) with hXr
  set XΦ : (Site l → ℝ) × ℝ → ℂ := fun q => ∑ i, ((η : ℝ) : ℂ) * (Xr i q * Xr i q) with hXΦ
  have hXrv : ∀ i q, Xr i q = ((hmf i q : ℝ) : ℂ) := fun i q => by
    simp only [hXr, hmf, tms_mulstar]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hXΦv : ∀ q, XΦ q = ((hΦ q : ℝ) : ℂ) := fun q => by
    simp only [hXΦ, hΦ, hXrv]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hrow := fun i => tms_row hγ hWo hpW Gf hcont hcapG F hFV (fun j => η * ψ j) i
  have hKr : ∀ i, ∀ q ∈ W, ∀ k ≤ (3 : ℕ), ‖iteratedFDeriv ℝ k (Xr i) q‖ ≤ Kr := by
    intro i q hq k hk
    refine ((hrow i).2.1 q hq k hk).trans ?_
    have h1 : ∀ j, |η * ψ j| * (8 * (B + V) * (B + V)) ≤ η * Bψ * (8 * (B + V) * (B + V)) :=
      fun j => by
        rw [abs_of_nonneg (mul_nonneg hη.le (hψ j))]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hψB j) hη.le)
          (by positivity)
    calc _ ≤ ∑ _j : Site l, η * Bψ * (8 * (B + V) * (B + V)) := Finset.sum_le_sum fun j _ => h1 j
      _ = Kr := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Kr]
        ring
  have hKr0 : 0 ≤ Kr := by positivity
  have hsq := tms_sq hγ hWo hpW Xr (fun i => (hrow i).1) hKr η
  have hKΦ : ∀ q ∈ W, ∀ k ≤ (3 : ℕ), ‖iteratedFDeriv ℝ k XΦ q‖ ≤ Kx := by
    intro q hq k hk
    refine (hsq.2.1 q hq k hk).trans ?_
    have e : ∑ _i : Site l, |η| * (8 * Kr * Kr) = V * η * (8 * Kr ^ 2) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, abs_of_pos hη]
      ring
    rw [e]
    simp only [Kx]
    linarith
  have hKrx : ∀ i, ∀ q ∈ W, ∀ k ≤ (3 : ℕ), ‖iteratedFDeriv ℝ k (Xr i) q‖ ≤ Kx := fun i q hq k hk =>
    (hKr i q hq k hk).trans (by
      have : 0 ≤ V * η * (8 * Kr ^ 2) := by positivity
      simp only [Kx]; linarith)
  -- the generators at the node
  set n : Site l → Site l → Site l → ℂ := fun k i j => noiseCoef (1 / 𝔪) (fun q => Gf q i j) p k
    with hn
  have hgr : ∀ i, gen (1 / 𝔪) (Xr i) p = ((η * ∑ j, ψ j * (2 * (star (d.G i j - F i j) *
      Dm i j).re + ∑ k, ‖n k i j‖ ^ 2) : ℝ) : ℂ) := by
    intro i
    rw [(hrow i).2.2.1]
    simp only [hGp']
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hgen' i j, tms_pair]
    simp only [tms_mulstar, hn]
    push_cast
    ring
  have hnr : ∀ i k, noiseCoef (1 / 𝔪) (Xr i) p k =
      ((η * ∑ j, ψ j * (2 * (star (d.G i j - F i j) * n k i j).re) : ℝ) : ℂ) := by
    intro i k
    rw [(hrow i).2.2.2 k]
    simp only [hGp']
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tms_pair]
    push_cast
    ring
  have hXp : ∀ i, Xr i p = ((mi i : ℝ) : ℂ) := fun i => by
    rw [hXrv]
    simp only [hmf, mi, hGp']
  have hgΦ : gen (1 / 𝔪) XΦ p = ((η * ∑ i, (2 * mi i * (η * ∑ j, ψ j *
      (2 * (star (d.G i j - F i j) * Dm i j).re + ∑ k, ‖n k i j‖ ^ 2)) +
      ∑ k, (η * ∑ j, ψ j * (2 * (star (d.G i j - F i j) * n k i j).re)) ^ 2) : ℝ) : ℂ) := by
    rw [hsq.2.2]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hXp, hgr]
    simp only [hnr]
    push_cast
    ring
  -- the generator bound
  have ha0 : 0 < Real.exp (-p.2) := Real.exp_pos _
  have ha1 : Real.exp (-p.2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hzim : η = m.im / 𝔪 := by
    simp only [η, z, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
    ring
  have hβe : η * Real.exp (-p.2) / m.im = remVar (1 / 𝔪) p.2 := by
    rw [hzim, remVar]
    field_simp
  have hGB := tms_gen_bound d.G F Dm n ψ hη hY0 ha0 ha1 hψ
    (fun i => by rw [hβe]; exact hward i) hsym hFrow hFs
    (fun i j => by rw [hβe]; exact hnoise i j) hFψ
  -- the lower bound of the drift of `m_i`
  have hlow : ∀ i, -(2 * Real.sqrt (mi i * di i)) ≤ (gen (1 / 𝔪) (Xr i) p).re := by
    intro i
    rw [hgr, Complex.ofReal_re]
    set X := ∑ j, η * ψ j * ‖d.G i j - F i j‖ * ‖Dm i j‖ with hX
    have hX0 : 0 ≤ X := Finset.sum_nonneg fun j _ => by
      have := mul_nonneg hη.le (hψ j); positivity
    have hCS := tms_wcs2 Finset.univ (fun j => η * ψ j) (fun j => ‖d.G i j - F i j‖)
      (fun j => ‖Dm i j‖) fun j => mul_nonneg hη.le (hψ j)
    have e2 : mi i = ∑ j, η * ψ j * ‖d.G i j - F i j‖ ^ 2 := by
      simp only [mi, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have e3 : di i = ∑ j, η * ψ j * ‖Dm i j‖ ^ 2 := by
      simp only [di, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have hXs : X ≤ Real.sqrt (mi i * di i) := by
      rw [e2, e3]
      exact Real.le_sqrt_of_sq_le hCS
    have h1 : -(2 * X) ≤ η * ∑ j, ψ j * (2 * (star (d.G i j - F i j) * Dm i j).re +
        ∑ k, ‖n k i j‖ ^ 2) := by
      rw [hX, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hre : -(‖d.G i j - F i j‖ * ‖Dm i j‖) ≤ (star (d.G i j - F i j) * Dm i j).re := by
        have := Complex.abs_re_le_norm (star (d.G i j - F i j) * Dm i j)
        rw [norm_mul, norm_star] at this
        linarith [neg_abs_le (star (d.G i j - F i j) * Dm i j).re]
      have hk : 0 ≤ ∑ k, ‖n k i j‖ ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
      have := mul_nonneg hη.le (hψ j)
      nlinarith
    linarith
  -- the outputs
  have hDm : ∀ a b, ‖Dm a b‖ ≤ (1 + V) * B := fun a b => by
    rw [← hgen' a b]
    refine (tms_gen_norm hγ hWo (hcont a b) hpW (hcapG a b) hβ1).trans ?_
    rw [hcard]
    exact mul_le_mul_of_nonneg_right (by linarith) hB0
  refine ⟨hY, hβ1, hl2, fun q hq => ⟨hsome q hq, fun a b => ?_⟩, hGp, hDm, hFV,
    fun Δs v r hΔ0 hΔ1 hv hr0 hrR hr1 => ?_⟩
  · have h := hcapG a b q hq 0 (by norm_num)
    rwa [norm_iteratedFDeriv_zero] at h
  have hcardε : (Fintype.card (Site l) : ℝ) + 2 = V + 2 := by rw [hcard]
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨hint, hb⟩ := typicalMixtureSteps_step (X := Xr i) (p := p) ((hrow i).1)
      (fun q hq j hj => hKrx i q hq j hj) hr0 hrR hr1 hγ hβ1 hΔ0.le hΔ1 hv
    have e : Xr i = fun q => ((hmf i q : ℝ) : ℂ) := funext (hXrv i)
    rw [e] at hint hb
    obtain ⟨hint', hI⟩ := tms_real_int (hmf i) p v Δs r hint
    rw [hI, hcardε] at hb
    refine ⟨hint', ?_⟩
    have hre := (Complex.abs_re_le_norm _).trans hb
    rw [Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul] at hre
    have h2 : (gen (1 / 𝔪) (fun q => ((hmf i q : ℝ) : ℂ)) p).re =
        (gen (1 / 𝔪) (Xr i) p).re := by rw [e]
    rw [h2] at hre
    have := hlow i
    have hm' := mul_le_mul_of_nonneg_left this hΔ0.le
    have := (abs_le.mp hre).1
    nlinarith
  · obtain ⟨hint, hb⟩ := typicalMixtureSteps_step (X := XΦ) (p := p) hsq.1
      (fun q hq j hj => hKΦ q hq j hj) hr0 hrR hr1 hγ hβ1 hΔ0.le hΔ1 hv
    have e : XΦ = fun q => ((hΦ q : ℝ) : ℂ) := funext hXΦv
    rw [e] at hint hb
    obtain ⟨hint', hI⟩ := tms_real_int hΦ p v Δs r hint
    rw [hI, hcardε] at hb
    refine ⟨hint', ?_⟩
    have hre := (Complex.abs_re_le_norm _).trans hb
    rw [Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul] at hre
    have h2 : (gen (1 / 𝔪) (fun q => ((hΦ q : ℝ) : ℂ)) p).re = (gen (1 / 𝔪) XΦ p).re := by
      rw [e]
    rw [h2, hgΦ, Complex.ofReal_re] at hre
    have := (abs_le.mp hre).2
    have hm' := mul_le_mul_of_nonneg_left hGB hΔ0.le
    linarith

end StepBounds


/-! ### Doob's inequality for a nonnegative submartingale -/

section Doob

/-- The product of two functions with integrable squares is integrable. -/
private theorem tms_integrable_mul {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun ω => f ω ^ 2) μ) (hg2 : Integrable (fun ω => g ω ^ 2) μ) :
    Integrable (fun ω => f ω * g ω) μ := by
  refine Integrable.mono' ((hf2.add hg2).div_const 2) (hf.mul hg) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
  nlinarith [sq_abs (f ω), sq_abs (g ω), sq_nonneg (|f ω| - |g ω|)]

/-- One step of the running maximum of `|Y_i|` over the first `j` indices (`0` for `j = 0`). -/
private theorem tms_runMax_succ {Ω : Type*} (Y : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) :
    (Finset.range (j + 1)).fold max 0 (fun i => |Y i ω|) =
      max |Y j ω| ((Finset.range j).fold max 0 (fun i => |Y i ω|)) := by
  rw [Finset.range_add_one, Finset.fold_insert Finset.notMem_range_self]

/-- Doob's `L²` maximal inequality for a nonnegative square-integrable submartingale on a
filtered probability space: the expected maximum of the squares up to time `K` is at most
`4 E Y_K²`. -/
theorem typicalMixtureSteps_doob {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0) (Y : ℕ → Ω → ℝ)
    (hY : ∀ j, Measurable[ℱ j] (Y j)) (hint : ∀ j, Integrable (fun ω => Y j ω ^ 2) μ)
    (hnn : ∀ j ω, 0 ≤ Y j ω)
    (hsub : ∀ j, (0 : Ω → ℝ) ≤ᵐ[μ] μ[fun ω => Y (j + 1) ω - Y j ω | ℱ j]) (K : ℕ) :
    ∫ ω, (⨆ j : Fin (K + 1), Y j ω ^ 2) ∂μ ≤ 4 * ∫ ω, Y K ω ^ 2 ∂μ := by
  -- basic regularity of `Y`
  have hYm : ∀ j, Measurable (Y j) := fun j => (hY j).mono (ℱ.le j) le_rfl
  have hYi : ∀ j, Integrable (Y j) μ := fun j =>
    ((memLp_two_iff_integrable_sq (hYm j).aestronglyMeasurable).2 (hint j)).integrable
      one_le_two
  have hmg : Submartingale Y ℱ μ :=
    submartingale_of_condExp_sub_nonneg_nat (fun j => (hY j).stronglyMeasurable) hYi hsub
  -- the running maximum
  set Mx : ℕ → Ω → ℝ := fun j ω => (Finset.range j).fold max 0 (fun i => |Y i ω|) with hMx
  have hMx0 : ∀ ω, Mx 0 ω = 0 := fun ω => by simp [hMx]
  have hMxs : ∀ j ω, Mx (j + 1) ω = max |Y j ω| (Mx j ω) := fun j ω =>
    tms_runMax_succ Y j ω
  have hMxnn : ∀ j ω, 0 ≤ Mx j ω := fun j ω => by
    induction j with
    | zero => rw [hMx0]
    | succ j ih => rw [hMxs]; exact le_max_of_le_right ih
  have hMxmono : ∀ j ω, Mx j ω ≤ Mx (j + 1) ω := fun j ω => by
    rw [hMxs]; exact le_max_right _ _
  have hMxge : ∀ j i ω, i < j → |Y i ω| ≤ Mx j ω := fun j => by
    induction j with
    | zero => intro i ω h; omega
    | succ j ih =>
      intro i ω h
      rw [hMxs]
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
      · exact le_max_of_le_right (ih i ω h)
      · subst h; exact le_max_left _ _
  have hMxsq : ∀ j ω, Mx j ω ^ 2 ≤ ∑ i ∈ Finset.range j, Y i ω ^ 2 := fun j ω => by
    induction j with
    | zero => simp [hMx0]
    | succ j ih =>
      rw [hMxs, Finset.sum_range_succ]
      have hs : 0 ≤ ∑ i ∈ Finset.range j, Y i ω ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      rcases max_cases |Y j ω| (Mx j ω) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h, sq_abs]; linarith
      · rw [h]; linarith [sq_nonneg (Y j ω)]
  -- measurability of the running maximum
  have hMxF : ∀ j, Measurable[ℱ j] (Mx j) ∧ Measurable[ℱ j] (Mx (j + 1)) := by
    intro j
    induction j with
    | zero =>
      have h0 : Measurable[ℱ 0] (Mx 0) := by
        have : Mx 0 = fun _ => 0 := funext hMx0
        rw [this]; exact measurable_const
      refine ⟨h0, ?_⟩
      have : Mx 1 = fun ω => max |Y 0 ω| (Mx 0 ω) := funext (hMxs 0)
      rw [this]
      let _ : MeasurableSpace Ω := ℱ 0
      exact (continuous_abs.measurable.comp (hY 0)).max h0
    | succ j ih =>
      have h1 : Measurable[ℱ (j + 1)] (Mx (j + 1)) := ih.2.mono (ℱ.mono (Nat.le_succ j)) le_rfl
      refine ⟨h1, ?_⟩
      have : Mx (j + 2) = fun ω => max |Y (j + 1) ω| (Mx (j + 1) ω) := funext (hMxs (j + 1))
      rw [this]
      let _ : MeasurableSpace Ω := ℱ (j + 1)
      exact (continuous_abs.measurable.comp (hY (j + 1))).max h1
  have hMxm : ∀ j, Measurable (Mx j) := fun j => (hMxF j).1.mono (ℱ.le j) le_rfl
  have hMxi : ∀ j, Integrable (fun ω => Mx j ω ^ 2) μ := fun j =>
    Integrable.mono' (integrable_finsetSum _ fun i _ => hint i)
      ((hMxm j).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hMxsq j ω)
  -- the pathwise telescoping bound
  have hpath : ∀ J ω, Mx J ω ^ 2 ≤
      2 * ∑ j ∈ Finset.range J, |Y j ω| * (Mx (j + 1) ω - Mx j ω) := fun J ω => by
    induction J with
    | zero => simp [hMx0]
    | succ J ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hb := hMxnn J ω
      have ha := abs_nonneg (Y J ω)
      have hstep : Mx (J + 1) ω ^ 2 ≤ Mx J ω ^ 2 + 2 * (|Y J ω| * (Mx (J + 1) ω - Mx J ω)) := by
        rw [hMxs]
        rcases max_cases |Y J ω| (Mx J ω) with ⟨h, h'⟩ | ⟨h, h'⟩
        · rw [h]; nlinarith [sq_nonneg (|Y J ω| - Mx J ω)]
        · rw [h]; nlinarith
      linarith
  -- the increments of the running maximum
  have hΔm : ∀ j, Measurable[ℱ j] (fun ω => Mx (j + 1) ω - Mx j ω) := fun j => by
    let _ : MeasurableSpace Ω := ℱ j
    exact (hMxF j).2.sub (hMxF j).1
  have hΔnn : ∀ j ω, 0 ≤ Mx (j + 1) ω - Mx j ω := fun j ω => sub_nonneg.2 (hMxmono j ω)
  have hMxmono' : ∀ ω, Monotone (fun j => Mx j ω) := fun ω =>
    monotone_nat_of_le_succ fun j => hMxmono j ω
  have hΔle : ∀ j ω, j ≤ K → Mx (j + 1) ω - Mx j ω ≤ Mx (K + 1) ω := fun j ω hj => by
    have h1 : Mx (j + 1) ω ≤ Mx (K + 1) ω := hMxmono' ω (Nat.succ_le_succ hj)
    have h2 := hMxnn j ω
    linarith
  have hΔae : ∀ j, AEStronglyMeasurable (fun ω => Mx (j + 1) ω - Mx j ω) μ := fun j =>
    ((hMxm (j + 1)).sub (hMxm j)).aestronglyMeasurable
  have hΔi : ∀ j, j ≤ K → Integrable (fun ω => (Mx (j + 1) ω - Mx j ω) ^ 2) μ := fun j hj =>
    Integrable.mono' (hMxi (K + 1))
      ((((hMxm (j + 1)).sub (hMxm j)).pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hΔnn j ω) (hΔle j ω hj) 2)
  have habsm : ∀ j, AEStronglyMeasurable (fun ω => |Y j ω|) μ := fun j =>
    (continuous_abs.measurable.comp (hYm j)).aestronglyMeasurable
  have habsi : ∀ j, Integrable (fun ω => |Y j ω| ^ 2) μ := fun j => by
    simpa only [sq_abs] using hint j
  have hI1 : ∀ j, j ≤ K →
      Integrable (fun ω => |Y j ω| * (Mx (j + 1) ω - Mx j ω)) μ := fun j hj =>
    tms_integrable_mul (habsm j) (hΔae j) (habsi j) (hΔi j hj)
  have hI2 : ∀ j, j ≤ K →
      Integrable (fun ω => |Y K ω| * (Mx (j + 1) ω - Mx j ω)) μ := fun j hj =>
    tms_integrable_mul (habsm K) (hΔae j) (habsi K) (hΔi j hj)
  -- the submartingale step: `E[Y_j Δ_j] ≤ E[Y_K Δ_j]`
  have hkey : ∀ j, j ≤ K → ∫ ω, |Y j ω| * (Mx (j + 1) ω - Mx j ω) ∂μ ≤
      ∫ ω, |Y K ω| * (Mx (j + 1) ω - Mx j ω) ∂μ := by
    intro j hj
    set Δ : Ω → ℝ := fun ω => Mx (j + 1) ω - Mx j ω with hΔdef
    have hΔm' : Measurable Δ := (hΔm j).mono (ℱ.le j) le_rfl
    have hYKZ : Integrable (fun ω => Y K ω * Δ ω) μ :=
      tms_integrable_mul (hYm K).aestronglyMeasurable hΔm'.aestronglyMeasurable (hint K)
        (hΔi j hj)
    have h1 : μ[fun ω => Y K ω * Δ ω | ℱ j] =ᵐ[μ] μ[Y K | ℱ j] * Δ :=
      condExp_mul_of_stronglyMeasurable_right (μ := μ) (m := ℱ j) (f := Y K) (g := Δ)
        (hΔm j).stronglyMeasurable hYKZ (hYi K)
    have h2 := hmg.ae_le_condExp hj
    have hci : Integrable (μ[Y K | ℱ j] * Δ) μ :=
      (integrable_condExp (m := ℱ j) (μ := μ) (f := fun ω => Y K ω * Δ ω)).congr h1
    have heq : ∫ ω, (μ[Y K | ℱ j] * Δ) ω ∂μ = ∫ ω, Y K ω * Δ ω ∂μ := by
      rw [← integral_condExp (ℱ.le j) (f := fun ω => Y K ω * Δ ω) (μ := μ)]
      exact (integral_congr_ae h1).symm
    have hYj : Integrable (fun ω => Y j ω * Δ ω) μ :=
      tms_integrable_mul (hYm j).aestronglyMeasurable hΔm'.aestronglyMeasurable (hint j)
        (hΔi j hj)
    calc ∫ ω, |Y j ω| * Δ ω ∂μ = ∫ ω, Y j ω * Δ ω ∂μ :=
          integral_congr_ae (ae_of_all _ fun ω => by simp only [abs_of_nonneg (hnn j ω)])
      _ ≤ ∫ ω, (μ[Y K | ℱ j] * Δ) ω ∂μ := by
          refine integral_mono_ae hYj hci ?_
          filter_upwards [h2] with ω h2
          simp only [Pi.mul_apply]
          exact mul_le_mul_of_nonneg_right h2 (hΔnn j ω)
      _ = ∫ ω, Y K ω * Δ ω ∂μ := heq
      _ = ∫ ω, |Y K ω| * Δ ω ∂μ :=
          integral_congr_ae (ae_of_all _ fun ω => by simp only [abs_of_nonneg (hnn K ω)])
  have hrange : ∀ j ∈ Finset.range (K + 1), j ≤ K := fun j hj =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hA : ∫ ω, Mx (K + 1) ω ^ 2 ∂μ ≤ 2 * ∫ ω, |Y K ω| * Mx (K + 1) ω ∂μ := by
    calc ∫ ω, Mx (K + 1) ω ^ 2 ∂μ
        ≤ ∫ ω, 2 * ∑ j ∈ Finset.range (K + 1), |Y j ω| * (Mx (j + 1) ω - Mx j ω) ∂μ :=
          integral_mono (hMxi _)
            ((integrable_finsetSum _ fun j hj => hI1 j (hrange j hj)).const_mul 2)
            (fun ω => hpath _ ω)
      _ = 2 * ∑ j ∈ Finset.range (K + 1), ∫ ω, |Y j ω| * (Mx (j + 1) ω - Mx j ω) ∂μ := by
          rw [integral_const_mul, integral_finsetSum _ fun j hj => hI1 j (hrange j hj)]
      _ ≤ 2 * ∑ j ∈ Finset.range (K + 1), ∫ ω, |Y K ω| * (Mx (j + 1) ω - Mx j ω) ∂μ := by
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j hj => hkey j (hrange j hj)) (by norm_num)
      _ = 2 * ∫ ω, |Y K ω| * Mx (K + 1) ω ∂μ := by
          rw [← integral_finsetSum _ fun j hj => hI2 j (hrange j hj)]
          congr 1
          refine integral_congr_ae (ae_of_all _ fun ω => ?_)
          simp only
          rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => Mx j ω), hMx0, sub_zero]
  have hB : Integrable (fun ω => |Y K ω| * Mx (K + 1) ω) μ :=
    tms_integrable_mul (habsm K) (hMxm _).aestronglyMeasurable (habsi K) (hMxi _)
  have hC : ∫ ω, 2 * (|Y K ω| * Mx (K + 1) ω) ∂μ ≤
      ∫ ω, ((1 / 2) * Mx (K + 1) ω ^ 2 + 2 * Y K ω ^ 2) ∂μ :=
    integral_mono (hB.const_mul 2) (((hMxi _).const_mul _).add ((hint K).const_mul _))
      (fun ω => by nlinarith [sq_nonneg (Mx (K + 1) ω - 2 * |Y K ω|), sq_abs (Y K ω)])
  rw [integral_const_mul, integral_add ((hMxi _).const_mul _) ((hint K).const_mul _),
    integral_const_mul, integral_const_mul] at hC
  -- the supremum of squares is the square of the running maximum
  have hsup : ∀ ω, (⨆ j : Fin (K + 1), Y j ω ^ 2) = Mx (K + 1) ω ^ 2 := fun ω => by
    apply le_antisymm
    · refine ciSup_le fun j => ?_
      rw [← sq_abs (Y j ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hMxge (K + 1) j ω j.isLt) 2
    · have hbdd : BddAbove (Set.range fun j : Fin (K + 1) => Y j ω ^ 2) :=
        (Set.finite_range _).bddAbove
      have hle : ∀ i : Fin (K + 1), Y i ω ^ 2 ≤ ⨆ j : Fin (K + 1), Y j ω ^ 2 := fun i =>
        le_ciSup hbdd i
      set S := ⨆ j : Fin (K + 1), Y j ω ^ 2
      have hS : 0 ≤ S := (sq_nonneg _).trans (hle 0)
      have hJ : ∀ J, J ≤ K + 1 → Mx J ω ≤ Real.sqrt S := fun J => by
        induction J with
        | zero => intro _; rw [hMx0]; exact Real.sqrt_nonneg _
        | succ J ih =>
          intro hJ
          rw [hMxs]
          exact max_le (Real.abs_le_sqrt (hle ⟨J, by omega⟩)) (ih (by omega))
      calc Mx (K + 1) ω ^ 2 ≤ Real.sqrt S ^ 2 :=
            pow_le_pow_left₀ (hMxnn _ _) (hJ _ le_rfl) 2
        _ = S := Real.sq_sqrt hS
  rw [show (fun ω => ⨆ j : Fin (K + 1), Y j ω ^ 2) = fun ω => Mx (K + 1) ω ^ 2 from funext hsup]
  linarith


end Doob

/-! ### The maximal estimate from the one-step bounds -/

section Core

/-- The row frozen at the last reached node: with `R₀` everything, `R_{t+1} = J_t ⊆ L_t ⊆ R_t`
and `a₀ = 0`, `fr_k = ∑_{t < min(k, k₀)} 1_{J_t}(a_{t+1} − a_t)` equals `a_k` on `R_k`
(`k ≤ k₀`), and lies in `[0, M]` when `0 ≤ a ≤ M` on the reached sets. -/
private theorem tms_frozen {Ω : Type*} (k₀ : ℕ) (L J R : ℕ → Set Ω) (hJL : ∀ t, J t ⊆ L t)
    (hR0 : R 0 = Set.univ) (hRs : ∀ t, R (t + 1) = J t) (hLR : ∀ t, L t ⊆ R t)
    (a : ℕ → Ω → ℝ) (ha0 : ∀ ω, a 0 ω = 0) (hpos : ∀ t ω, 0 ≤ a t ω) {M : ℝ}
    (hB : ∀ t, ∀ ω ∈ R t, a t ω ≤ M) (k : ℕ) (ω : Ω) :
    (k ≤ k₀ → ω ∈ R k → ∑ t ∈ Finset.range (min k k₀),
        (J t).indicator (fun ω => a (t + 1) ω - a t ω) ω = a k ω) ∧
      0 ≤ ∑ t ∈ Finset.range (min k k₀), (J t).indicator (fun ω => a (t + 1) ω - a t ω) ω ∧
      ∑ t ∈ Finset.range (min k k₀), (J t).indicator (fun ω => a (t + 1) ω - a t ω) ω ≤ M := by
  have key : ∀ k, k ≤ k₀ → (ω ∈ R k → ∑ t ∈ Finset.range k,
      (J t).indicator (fun ω => a (t + 1) ω - a t ω) ω = a k ω) ∧
      ∃ j, ω ∈ R j ∧ ∑ t ∈ Finset.range k,
        (J t).indicator (fun ω => a (t + 1) ω - a t ω) ω = a j ω := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Finset.range_zero, Finset.sum_empty]
      exact ⟨fun _ => (ha0 ω).symm, 0, by rw [hR0]; trivial, (ha0 ω).symm⟩
    | succ k ih =>
      intro hk
      obtain ⟨ih1, j, hj, ih2⟩ := ih (by omega)
      rw [Finset.sum_range_succ]
      by_cases hJ : ω ∈ J k
      · have hRk : ω ∈ R k := hLR k (hJL k hJ)
        rw [Set.indicator_of_mem hJ, ih1 hRk]
        exact ⟨fun _ => by ring, k + 1, by rw [hRs]; exact hJ, by ring⟩
      · rw [Set.indicator_of_notMem hJ, add_zero]
        exact ⟨fun h => absurd (hRs k ▸ h) hJ, j, hj, ih2⟩
  have hk : min k k₀ ≤ k₀ := min_le_right _ _
  obtain ⟨-, j, hj, h2⟩ := key (min k k₀) hk
  refine ⟨fun hkk hR => ?_, by rw [h2]; exact hpos j ω, by rw [h2]; exact hB j ω hj⟩
  rw [min_eq_left hkk]
  exact (key k hkk).1 hR

/-- Weighted Cauchy–Schwarz in time: `(∑_t Δs_t c_t)² ≤ (∑_t Δs_t)(∑_t Δs_t c_t²)`. -/
private theorem tms_time_cs (s : Finset ℕ) (Δs c : ℕ → ℝ) (hΔ : ∀ t, 0 ≤ Δs t) :
    (∑ t ∈ s, Δs t * c t) ^ 2 ≤ (∑ t ∈ s, Δs t) * ∑ t ∈ s, Δs t * c t ^ 2 := by
  have h := tms_wcs2 s Δs (fun _ => 1) c hΔ
  simp only [mul_one, one_pow] at h
  exact h

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

set_option maxHeartbeats 1000000 in -- the frozen rows, Gronwall and Doob in one proof
/-- The maximal estimate of the proof of (13.27), abstract form: rows `m_i(t) ≥ 0` vanishing at
`t = 0`, adapted, frozen at the reached sets `R_{t+1} = J_t ⊆ L_t ⊆ R_t`; if the frozen
increment of `m_i` has conditional mean at least `−1_{L_t}(2Δs_t√(m_id_i) + e_t)` and that of
`Φ = η∑_im_i²` has mean at most `E1_{L_t}(Δs_t(K₁Φ + 𝒟 + q) + e_t)` with `E1_{L_t}𝒟 ≤ B_D`,
`𝒟 = η∑_id_i²`, then with `A = T(B_D + q) + ∑e_t` the maximum of `Φ` over the reached nodes
`k ≤ k₀` has expectation at most `8Ae^{K₁T} + 32T²(Ae^{K₁T} + B_D) + 16ηN(∑e_t)²`
(Gronwall and Doob's inequality for the rows). -/
theorem typicalMixtureSteps_core (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k₀ : ℕ) (L J R : ℕ → Set (GridSpace (Site l) n Ωs))
    (hL : ∀ t, MeasurableSet[gridPast t] (L t))
    (hJ : ∀ t, MeasurableSet[gridPast (t + 1)] (J t)) (hJL : ∀ t, J t ⊆ L t)
    (hR0 : R 0 = Set.univ) (hRs : ∀ t, R (t + 1) = J t) (hLR : ∀ t, L t ⊆ R t)
    (mr dr : Site l → ℕ → GridSpace (Site l) n Ωs → ℝ)
    (hmr : ∀ i t, Measurable[gridPast t] (mr i t)) (hdr : ∀ i t, Measurable[gridPast t] (dr i t))
    (hmr0 : ∀ i t ω, 0 ≤ mr i t ω) (hdr0 : ∀ i t ω, 0 ≤ dr i t ω) (hm00 : ∀ i ω, mr i 0 ω = 0)
    {M : ℝ} (hM : 0 ≤ M) (hmB : ∀ i t, ∀ ω ∈ R t, mr i t ω ≤ M)
    (hdB : ∀ i t, ∀ ω ∈ L t, dr i t ω ≤ M)
    (Δs e : ℕ → ℝ) (hΔ : ∀ t, 0 ≤ Δs t) (he : ∀ t, 0 ≤ e t) {η T K₁ q BD : ℝ} (hη : 0 < η)
    (hT : ∑ t ∈ Finset.range k₀, Δs t ≤ T) (hK₁ : 0 ≤ K₁) (hq : 0 ≤ q) (hBD : 0 ≤ BD)
    (hI1 : ∀ t < k₀, ∀ i, (fun ω => -((L t).indicator (fun ω =>
        2 * Δs t * Real.sqrt (mr i t ω * dr i t ω) + e t) ω)) ≤ᵐ[gridMeasure P]
      (gridMeasure P)[(J t).indicator (fun ω => mr i (t + 1) ω - mr i t ω) | gridPast t])
    (hI2 : ∀ t < k₀, ∫ ω, (J t).indicator (fun ω => η * (∑ i, mr i (t + 1) ω ^ 2) -
        η * ∑ i, mr i t ω ^ 2) ω ∂(gridMeasure P) ≤
      ∫ ω, (L t).indicator (fun ω => Δs t * (K₁ * (η * ∑ i, mr i t ω ^ 2) +
        η * (∑ i, dr i t ω ^ 2) + q) + e t) ω ∂(gridMeasure P))
    (hI3 : ∀ t < k₀, ∫ ω, (L t).indicator (fun ω => η * ∑ i, dr i t ω ^ 2) ω ∂(gridMeasure P) ≤
      BD) :
    Integrable (fun ω => ⨆ k : Fin (k₀ + 1),
        (R k).indicator (fun ω => η * ∑ i, mr i k ω ^ 2) ω) (gridMeasure P) ∧
      ∫ ω, (⨆ k : Fin (k₀ + 1), (R k).indicator (fun ω => η * ∑ i, mr i k ω ^ 2) ω)
          ∂(gridMeasure P) ≤
        8 * (T * (BD + q) + ∑ t ∈ Finset.range k₀, e t) * Real.exp (K₁ * T) +
          32 * T ^ 2 * ((T * (BD + q) + ∑ t ∈ Finset.range k₀, e t) * Real.exp (K₁ * T) + BD) +
          16 * η * (Fintype.card (Site l) : ℝ) * (∑ t ∈ Finset.range k₀, e t) ^ 2 := by
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) (n := n) P) := by
    unfold gridMeasure; infer_instance
  set μ := gridMeasure (ι := Site l) (n := n) P with hμ
  have hT0 : 0 ≤ T := (Finset.sum_nonneg fun t _ => hΔ t).trans hT
  -- measurability in the ambient space
  have hmrm : ∀ i t, Measurable (mr i t) := fun i t => (hmr i t).mono (gridPast_le t) le_rfl
  have hdrm : ∀ i t, Measurable (dr i t) := fun i t => (hdr i t).mono (gridPast_le t) le_rfl
  have hLm : ∀ t, MeasurableSet (L t) := fun t => gridPast_le t _ (hL t)
  have hJm : ∀ t, MeasurableSet (J t) := fun t => gridPast_le (t + 1) _ (hJ t)
  have hbdd : ∀ {f : GridSpace (Site l) n Ωs → ℝ}, Measurable f → ∀ C : ℝ, (∀ ω, |f ω| ≤ C) →
      Integrable f μ := fun hf C hC =>
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hC ω)
  -- the frozen rows
  set mf : Site l → ℕ → GridSpace (Site l) n Ωs → ℝ := fun i k ω =>
    ∑ t ∈ Finset.range (min k k₀), (J t).indicator (fun ω => mr i (t + 1) ω - mr i t ω) ω
    with hmf
  have hfr := fun i => tms_frozen k₀ L J R hJL hR0 hRs hLR (mr i) (hm00 i) (hmr0 i) (hmB i)
  have hmfR : ∀ i k ω, k ≤ k₀ → ω ∈ R k → mf i k ω = mr i k ω := fun i k ω hk hR =>
    (hfr i k ω).1 hk hR
  have hmf0 : ∀ i k ω, 0 ≤ mf i k ω := fun i k ω => (hfr i k ω).2.1
  have hmfM : ∀ i k ω, mf i k ω ≤ M := fun i k ω => (hfr i k ω).2.2
  have hincm : ∀ i t, Measurable[gridPast (t + 1)]
      ((J t).indicator (fun ω => mr i (t + 1) ω - mr i t ω)) := fun i t => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (t + 1)
    exact (((hmr i (t + 1))).sub ((hmr i t).mono (gridPast_mono (Nat.le_succ t)) le_rfl)).indicator
      (hJ t)
  have hmfm : ∀ i k, Measurable[gridPast k] (mf i k) := fun i k => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
    refine Finset.measurable_sum _ fun t ht => ?_
    have htk : t + 1 ≤ k := by
      have := Finset.mem_range.1 ht
      omega
    exact (hincm i t).mono (gridPast_mono htk) le_rfl
  have hmfm' : ∀ i k, Measurable (mf i k) := fun i k => (hmfm i k).mono (gridPast_le k) le_rfl
  set Φf : ℕ → GridSpace (Site l) n Ωs → ℝ := fun k ω => η * ∑ i, mf i k ω ^ 2 with hΦf
  set Φ : ℕ → GridSpace (Site l) n Ωs → ℝ := fun k ω => η * ∑ i, mr i k ω ^ 2 with hΦ
  set Dd : ℕ → GridSpace (Site l) n Ωs → ℝ := fun k ω => η * ∑ i, dr i k ω ^ 2 with hDd
  have hcard0 : (0 : ℝ) ≤ Fintype.card (Site l) := Nat.cast_nonneg _
  have hΦfm : ∀ k, Measurable (Φf k) := fun k =>
    measurable_const.mul (Finset.measurable_sum _ fun i _ => (hmfm' i k).pow_const 2)
  have hΦfB : ∀ k ω, |Φf k ω| ≤ η * ((Fintype.card (Site l) : ℝ) * M ^ 2) := fun k ω => by
    have h0 : 0 ≤ Φf k ω := mul_nonneg hη.le (Finset.sum_nonneg fun i _ => sq_nonneg _)
    rw [abs_of_nonneg h0]
    refine mul_le_mul_of_nonneg_left ?_ hη.le
    calc ∑ i, mf i k ω ^ 2 ≤ ∑ _i : Site l, M ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hmf0 i k ω) (hmfM i k ω) 2
      _ = _ := by simp
  have hΦfi : ∀ k, Integrable (Φf k) μ := fun k => hbdd (hΦfm k) _ (hΦfB k)
  have hΦf0 : ∀ k ω, 0 ≤ Φf k ω := fun k ω =>
    mul_nonneg hη.le (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hΦm : ∀ t, Measurable (Φ t) := fun t =>
    measurable_const.mul (Finset.measurable_sum _ fun i _ => (hmrm i t).pow_const 2)
  have hDm : ∀ t, Measurable (Dd t) := fun t =>
    measurable_const.mul (Finset.measurable_sum _ fun i _ => (hdrm i t).pow_const 2)
  have hΦR : ∀ k ω, k ≤ k₀ → ω ∈ R k → Φf k ω = Φ k ω := fun k ω hk hR => by
    simp only [hΦf, hΦ, hmfR _ k ω hk hR]
  -- the increments of `Φ_f`
  have hΦinc : ∀ t < k₀, ∀ ω, Φf (t + 1) ω - Φf t ω =
      (J t).indicator (fun ω => Φ (t + 1) ω - Φ t ω) ω := by
    intro t ht ω
    by_cases hJω : ω ∈ J t
    · rw [Set.indicator_of_mem hJω, hΦR (t + 1) ω (by omega) (by rw [hRs]; exact hJω),
        hΦR t ω ht.le (hLR t (hJL t hJω))]
    · rw [Set.indicator_of_notMem hJω]
      have e : ∀ i, mf i (t + 1) ω = mf i t ω := fun i => by
        simp only [hmf, min_eq_left (show t + 1 ≤ k₀ by omega), min_eq_left ht.le,
          Finset.sum_range_succ, Set.indicator_of_notMem hJω, add_zero]
      simp only [hΦf, e, sub_self]
  -- Gronwall
  set Fk : ℕ → ℝ := fun k => ∫ ω, Φf k ω ∂μ with hFk
  have hF0 : Fk 0 = 0 := by
    have : ∀ ω, Φf 0 ω = 0 := fun ω => by simp [hΦf, hmf]
    simp only [hFk, this, integral_zero]
  have hFk0 : ∀ k, 0 ≤ Fk k := fun k => integral_nonneg (hΦf0 k)
  have hstep : ∀ t < k₀, Fk (t + 1) ≤ Fk t + K₁ * Δs t * Fk t + (Δs t * (BD + q) + e t) := by
    intro t ht
    have h1 : Fk (t + 1) - Fk t = ∫ ω, (J t).indicator (fun ω => Φ (t + 1) ω - Φ t ω) ω ∂μ := by
      rw [hFk, ← integral_sub (hΦfi _) (hΦfi _)]
      exact integral_congr_ae (ae_of_all _ fun ω => hΦinc t ht ω)
    have h2 := hI2 t ht
    have hpt : ∀ ω, (L t).indicator (fun ω => Δs t * (K₁ * Φ t ω + Dd t ω + q) + e t) ω ≤
        K₁ * Δs t * Φf t ω + Δs t * (L t).indicator (Dd t) ω + (Δs t * q + e t) := by
      intro ω
      have hD0 : 0 ≤ (L t).indicator (Dd t) ω := Set.indicator_nonneg (fun ω _ =>
        mul_nonneg hη.le (Finset.sum_nonneg fun i _ => sq_nonneg _)) ω
      have hc : 0 ≤ K₁ * Δs t * Φf t ω := mul_nonneg (mul_nonneg hK₁ (hΔ t)) (hΦf0 t ω)
      by_cases hω : ω ∈ L t
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, hΦR t ω ht.le (hLR t hω)]
        linarith
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
        have := mul_nonneg (hΔ t) hq
        linarith [he t]
    have hDi : Integrable ((L t).indicator (Dd t)) μ := by
      refine hbdd ((hDm t).indicator (hLm t)) (η * ((Fintype.card (Site l) : ℝ) * M ^ 2))
        fun ω => ?_
      by_cases hω : ω ∈ L t
      · rw [Set.indicator_of_mem hω]
        have h0 : 0 ≤ Dd t ω := mul_nonneg hη.le (Finset.sum_nonneg fun i _ => sq_nonneg _)
        rw [abs_of_nonneg h0]
        refine mul_le_mul_of_nonneg_left ?_ hη.le
        calc ∑ i, dr i t ω ^ 2 ≤ ∑ _i : Site l, M ^ 2 :=
              Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hdr0 i t ω) (hdB i t ω hω) 2
          _ = _ := by simp
      · rw [Set.indicator_of_notMem hω, abs_zero]
        positivity
    have hLi : Integrable ((L t).indicator (fun ω => Δs t * (K₁ * Φ t ω + Dd t ω + q) + e t)) μ := by
      refine hbdd (Measurable.indicator ?_ (hLm t)) (Δs t * (K₁ * (η * ((Fintype.card (Site l) : ℝ) *
        M ^ 2)) + η * ((Fintype.card (Site l) : ℝ) * M ^ 2) + q) + e t) fun ω => ?_
      · exact (measurable_const.mul (((measurable_const.mul (hΦm t)).add (hDm t)).add
          measurable_const)).add measurable_const
      · by_cases hω : ω ∈ L t
        · rw [Set.indicator_of_mem hω]
          have hΦ0 : 0 ≤ Φ t ω := mul_nonneg hη.le (Finset.sum_nonneg fun i _ => sq_nonneg _)
          have hD0 : 0 ≤ Dd t ω := mul_nonneg hη.le (Finset.sum_nonneg fun i _ => sq_nonneg _)
          have hΦM : Φ t ω ≤ η * ((Fintype.card (Site l) : ℝ) * M ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hη.le
            calc ∑ i, mr i t ω ^ 2 ≤ ∑ _i : Site l, M ^ 2 :=
                  Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hmr0 i t ω)
                    (hmB i t ω (hLR t hω)) 2
              _ = _ := by simp
          have hDM : Dd t ω ≤ η * ((Fintype.card (Site l) : ℝ) * M ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hη.le
            calc ∑ i, dr i t ω ^ 2 ≤ ∑ _i : Site l, M ^ 2 :=
                  Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hdr0 i t ω) (hdB i t ω hω) 2
              _ = _ := by simp
          have hv0 : 0 ≤ Δs t * (K₁ * Φ t ω + Dd t ω + q) + e t :=
            add_nonneg (mul_nonneg (hΔ t) (by positivity)) (he t)
          rw [abs_of_nonneg hv0]
          have := mul_le_mul_of_nonneg_left hΦM hK₁
          have h3 : K₁ * Φ t ω + Dd t ω + q ≤ K₁ * (η * ((Fintype.card (Site l) : ℝ) * M ^ 2)) +
              η * ((Fintype.card (Site l) : ℝ) * M ^ 2) + q := by linarith
          have := mul_le_mul_of_nonneg_left h3 (hΔ t)
          linarith
        · rw [Set.indicator_of_notMem hω, abs_zero]
          have : 0 ≤ η * ((Fintype.card (Site l) : ℝ) * M ^ 2) := by positivity
          have := mul_nonneg (hΔ t) (add_nonneg (add_nonneg (mul_nonneg hK₁ this) this) hq)
          linarith [he t]
    have h3 : ∫ ω, (L t).indicator (fun ω => Δs t * (K₁ * Φ t ω + Dd t ω + q) + e t) ω ∂μ ≤
        K₁ * Δs t * Fk t + Δs t * BD + (Δs t * q + e t) := by
      have hR : Integrable (fun ω => K₁ * Δs t * Φf t ω + Δs t * (L t).indicator (Dd t) ω +
          (Δs t * q + e t)) μ :=
        (((hΦfi t).const_mul _).add (hDi.const_mul _)).add (integrable_const _)
      refine (integral_mono hLi hR hpt).trans (le_of_eq_of_le (b := K₁ * Δs t * Fk t +
        Δs t * ∫ ω, (L t).indicator (Dd t) ω ∂μ + (Δs t * q + e t)) ?_ ?_)
      · have s1 : ∫ ω, (K₁ * Δs t * Φf t ω + Δs t * (L t).indicator (Dd t) ω +
            (Δs t * q + e t)) ∂μ = ∫ ω, (K₁ * Δs t * Φf t ω + Δs t * (L t).indicator (Dd t) ω) ∂μ +
            ∫ _ω, (Δs t * q + e t) ∂μ :=
          integral_add (((hΦfi t).const_mul _).add (hDi.const_mul _)) (integrable_const _)
        have s2 : ∫ ω, (K₁ * Δs t * Φf t ω + Δs t * (L t).indicator (Dd t) ω) ∂μ =
            ∫ ω, K₁ * Δs t * Φf t ω ∂μ + ∫ ω, Δs t * (L t).indicator (Dd t) ω ∂μ :=
          integral_add ((hΦfi t).const_mul _) (hDi.const_mul _)
        rw [s1, s2, integral_const_mul (K₁ * Δs t), integral_const_mul (Δs t), integral_const,
          probReal_univ, one_smul]
      · have := mul_le_mul_of_nonneg_left (hI3 t ht) (hΔ t)
        linarith
    have : ∫ ω, (J t).indicator (fun ω => Φ (t + 1) ω - Φ t ω) ω ∂μ ≤
        ∫ ω, (L t).indicator (fun ω => Δs t * (K₁ * Φ t ω + Dd t ω + q) + e t) ω ∂μ := h2
    linarith
  set b : ℕ → ℝ := fun j => if j < k₀ then K₁ * Δs j else 0 with hb
  set A := T * (BD + q) + ∑ t ∈ Finset.range k₀, e t with hA
  have hA0 : 0 ≤ A := add_nonneg (mul_nonneg hT0 (add_nonneg hBD hq))
    (Finset.sum_nonneg fun t _ => he t)
  have hrec : ∀ k, k ≤ k₀ → Fk k ≤ (∑ t ∈ Finset.range k, (Δs t * (BD + q) + e t)) +
      ∑ j ∈ Finset.range k, b j * Fk j := by
    intro k
    induction k with
    | zero => intro _; simp [hF0]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep k (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hbk : b k = K₁ * Δs k := by simp only [hb, if_pos (show k < k₀ by omega)]
      rw [hbk]
      linarith
  have hsumA : ∀ k, k ≤ k₀ → ∑ t ∈ Finset.range k, (Δs t * (BD + q) + e t) ≤ A := by
    intro k hk
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have h1 : ∑ t ∈ Finset.range k, Δs t ≤ T :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun t _ _ => hΔ t).trans hT
    have h2 : ∑ t ∈ Finset.range k, e t ≤ ∑ t ∈ Finset.range k₀, e t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun t _ _ => he t
    have := mul_le_mul_of_nonneg_right h1 (add_nonneg hBD hq)
    linarith
  have hFfrz : ∀ k, k₀ ≤ k → Fk k = Fk k₀ := fun k hk => by
    simp only [hFk, hΦf, hmf, min_eq_right hk, min_self]
  have hGr : ∀ k, Fk k ≤ A * Real.exp (∑ j ∈ Finset.range k, b j) := by
    refine gronwall_discrete Fk b A hA0 (fun j => ?_) (fun k => ?_)
    · simp only [hb]; split_ifs
      · exact mul_nonneg hK₁ (hΔ j)
      · exact le_rfl
    · by_cases hk : k ≤ k₀
      · exact (hrec k hk).trans (by linarith [hsumA k hk])
      · push Not at hk
        rw [hFfrz k hk.le]
        have h1 : Fk k₀ ≤ A + ∑ j ∈ Finset.range k₀, b j * Fk j := by
          linarith [hrec k₀ le_rfl, hsumA k₀ le_rfl]
        refine h1.trans (le_of_eq (congrArg (A + ·) ?_))
        rw [← Finset.sum_range_add_sum_Ico _ hk.le]
        have : ∑ j ∈ Finset.Ico k₀ k, b j * Fk j = 0 :=
          Finset.sum_eq_zero fun j hj => by
            simp only [hb, if_neg (show ¬ j < k₀ by have := (Finset.mem_Ico.1 hj).1; omega),
              zero_mul]
        rw [this, add_zero]
  have hb0 : ∀ j, 0 ≤ b j := fun j => by
    simp only [hb]; split_ifs
    · exact mul_nonneg hK₁ (hΔ j)
    · exact le_rfl
  have hbsum : ∀ k, ∑ j ∈ Finset.range k, b j ≤ K₁ * T := fun k => by
    have h1 : ∑ j ∈ Finset.range k, b j ≤ ∑ j ∈ Finset.range (max k₀ k), b j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_right _ _))
        fun j _ _ => hb0 j
    have h2 : ∑ j ∈ Finset.range (max k₀ k), b j = ∑ j ∈ Finset.range k₀, K₁ * Δs j := by
      rw [← Finset.sum_range_add_sum_Ico _ (le_max_left k₀ k)]
      rw [Finset.sum_eq_zero (s := Finset.Ico k₀ (max k₀ k)) fun j hj => by
        simp only [hb, ite_eq_right_iff]
        intro h
        have := (Finset.mem_Ico.1 hj).1
        omega, add_zero]
      exact Finset.sum_congr rfl fun j hj => by
        simp only [hb, ite_eq_left_iff]
        intro h
        exact absurd (Finset.mem_range.1 hj) h
    rw [h2, ← Finset.mul_sum] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hT hK₁)
  have hFb : ∀ k, Fk k ≤ A * Real.exp (K₁ * T) := fun k =>
    (hGr k).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hbsum k)) hA0)
  -- the compensated rows and Doob's inequality
  set c : Site l → ℕ → GridSpace (Site l) n Ωs → ℝ := fun i t ω =>
    2 * Δs t * Real.sqrt (mr i t ω * dr i t ω) + e t with hc
  have hc0 : ∀ i t ω, 0 ≤ c i t ω := fun i t ω =>
    add_nonneg (mul_nonneg (mul_nonneg zero_le_two (hΔ t)) (Real.sqrt_nonneg _)) (he t)
  have hcM : ∀ i t, ∀ ω ∈ L t, c i t ω ≤ 2 * Δs t * M + e t := fun i t ω hω => by
    have h1 : Real.sqrt (mr i t ω * dr i t ω) ≤ M :=
      calc Real.sqrt (mr i t ω * dr i t ω) ≤ Real.sqrt (M * M) :=
            Real.sqrt_le_sqrt (mul_le_mul (hmB i t ω (hLR t hω)) (hdB i t ω hω) (hdr0 i t ω) hM)
        _ = M := Real.sqrt_mul_self hM
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two (hΔ t))
    simp only [hc]
    linarith
  have hcm : ∀ i t, Measurable[gridPast t] ((L t).indicator (c i t)) := fun i t => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast t
    exact ((measurable_const.mul (((hmr i t).mul (hdr i t)).sqrt)).add measurable_const).indicator
      (hL t)
  set Bc := ∑ t ∈ Finset.range k₀, (2 * Δs t * M + e t) with hBc
  set S : Site l → ℕ → GridSpace (Site l) n Ωs → ℝ := fun i j ω =>
    mf i j ω + ∑ t ∈ Finset.range (min j k₀), (L t).indicator (c i t) ω with hS
  have hX0 : ∀ i j ω, 0 ≤ ∑ t ∈ Finset.range (min j k₀), (L t).indicator (c i t) ω :=
    fun i j ω => Finset.sum_nonneg fun t _ => Set.indicator_nonneg (fun ω _ => hc0 i t ω) ω
  have hXB : ∀ i j ω, ∑ t ∈ Finset.range (min j k₀), (L t).indicator (c i t) ω ≤ Bc := by
    intro i j ω
    calc ∑ t ∈ Finset.range (min j k₀), (L t).indicator (c i t) ω
        ≤ ∑ t ∈ Finset.range (min j k₀), (2 * Δs t * M + e t) :=
          Finset.sum_le_sum fun t _ => by
            by_cases hω : ω ∈ L t
            · rw [Set.indicator_of_mem hω]; exact hcM i t ω hω
            · rw [Set.indicator_of_notMem hω]
              exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two (hΔ t)) hM) (he t)
      _ ≤ Bc := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_right _ _))
          fun t _ _ => add_nonneg (mul_nonneg (mul_nonneg zero_le_two (hΔ t)) hM) (he t)
  have hS0 : ∀ i j ω, 0 ≤ S i j ω := fun i j ω => add_nonneg (hmf0 i j ω) (hX0 i j ω)
  have hSB : ∀ i j ω, S i j ω ≤ M + Bc := fun i j ω => add_le_add (hmfM i j ω) (hXB i j ω)
  have hSm : ∀ i j, Measurable[gridPast j] (S i j) := fun i j => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
    refine (hmfm i j).add (Finset.measurable_sum _ fun t ht => ?_)
    have htj : t ≤ j := by
      have := Finset.mem_range.1 ht
      omega
    exact (hcm i t).mono (gridPast_mono htj) le_rfl
  have hSm' : ∀ i j, Measurable (S i j) := fun i j => (hSm i j).mono (gridPast_le j) le_rfl
  have hSsq : ∀ i j, Integrable (fun ω => S i j ω ^ 2) μ := fun i j =>
    hbdd ((hSm' i j).pow_const 2) ((M + Bc) ^ 2) fun ω => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hS0 i j ω) (hSB i j ω) 2
  have hdoob : ∀ i, ∫ ω, (⨆ j : Fin (k₀ + 1), S i j ω ^ 2) ∂μ ≤ 4 * ∫ ω, S i k₀ ω ^ 2 ∂μ := by
    intro i
    refine typicalMixtureSteps_doob
      (⟨fun j => gridPast j, fun i j h => gridPast_mono h, fun j => gridPast_le _⟩ :
        Filtration ℕ (inferInstance : MeasurableSpace (GridSpace (Site l) n Ωs)))
      (S i) (hSm i) (hSsq i) (hS0 i) (fun j => ?_) k₀
    change (0 : GridSpace (Site l) n Ωs → ℝ) ≤ᵐ[μ] μ[fun ω => S i (j + 1) ω - S i j ω | gridPast j]
    by_cases hj : j < k₀
    · have he1 : (fun ω => S i (j + 1) ω - S i j ω) =
          (J j).indicator (fun ω => mr i (j + 1) ω - mr i j ω) + (L j).indicator (c i j) := by
        funext ω
        simp only [hS, hmf, Pi.add_apply, min_eq_left (show j + 1 ≤ k₀ by omega),
          min_eq_left hj.le, Finset.sum_range_succ]
        ring
      rw [he1]
      have hfi : Integrable ((J j).indicator (fun ω => mr i (j + 1) ω - mr i j ω)) μ := by
        refine hbdd ((hincm i j).mono (gridPast_le (j + 1)) le_rfl) (2 * M) fun ω => ?_
        by_cases hω : ω ∈ J j
        · rw [Set.indicator_of_mem hω]
          have h1 := hmB i (j + 1) ω (by rw [hRs]; exact hω)
          have h2 := hmB i j ω (hLR j (hJL j hω))
          have h3 := hmr0 i (j + 1) ω
          have h4 := hmr0 i j ω
          rw [abs_le]
          constructor <;> linarith
        · rw [Set.indicator_of_notMem hω, abs_zero]
          linarith
      have hgi : Integrable ((L j).indicator (c i j)) μ := by
        refine hbdd ((hcm i j).mono (gridPast_le j) le_rfl) (2 * Δs j * M + e j) fun ω => ?_
        by_cases hω : ω ∈ L j
        · rw [Set.indicator_of_mem hω, abs_of_nonneg (hc0 i j ω)]
          exact hcM i j ω hω
        · rw [Set.indicator_of_notMem hω, abs_zero]
          exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two (hΔ j)) hM) (he j)
      have hadd := condExp_add hfi hgi (gridPast j) (μ := μ)
      have hg : μ[(L j).indicator (c i j) | gridPast j] = (L j).indicator (c i j) :=
        condExp_of_stronglyMeasurable (gridPast_le j) (hcm i j).stronglyMeasurable hgi
      filter_upwards [hadd, hI1 j hj i] with ω h1 h2
      rw [h1, Pi.add_apply, hg]
      have e2 : (L j).indicator (fun ω => 2 * Δs j * Real.sqrt (mr i j ω * dr i j ω) + e j) ω =
          (L j).indicator (c i j) ω := rfl
      rw [e2] at h2
      simp only [Pi.zero_apply]
      linarith
    · have he1 : (fun ω => S i (j + 1) ω - S i j ω) = 0 := by
        funext ω
        simp only [hS, hmf, Pi.zero_apply, min_eq_right (show k₀ ≤ j + 1 by omega),
          min_eq_right (show k₀ ≤ j by omega), sub_self]
      rw [he1, condExp_zero]
  -- the maximum is bounded by the rows
  have hsupR : ∀ ω, (⨆ k : Fin (k₀ + 1), (R k).indicator (Φ k) ω) ≤
      η * ∑ i, ⨆ j : Fin (k₀ + 1), S i j ω ^ 2 := by
    intro ω
    refine ciSup_le fun k => ?_
    have hr : 0 ≤ η * ∑ i, ⨆ j : Fin (k₀ + 1), S i j ω ^ 2 :=
      mul_nonneg hη.le (Finset.sum_nonneg fun i _ =>
        (sq_nonneg _).trans (le_ciSup (f := fun j : Fin (k₀ + 1) => S i j ω ^ 2)
          (Set.finite_range _).bddAbove (0 : Fin (k₀ + 1))))
    by_cases hω : ω ∈ R k
    · rw [Set.indicator_of_mem hω, ← hΦR k ω (Nat.lt_succ_iff.1 k.isLt) hω]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hη.le
      calc mf i k ω ^ 2 ≤ S i k ω ^ 2 :=
            pow_le_pow_left₀ (hmf0 i k ω) (le_add_of_nonneg_right (hX0 i k ω)) 2
        _ ≤ ⨆ j : Fin (k₀ + 1), S i j ω ^ 2 :=
            le_ciSup (f := fun j : Fin (k₀ + 1) => S i j ω ^ 2) (Set.finite_range _).bddAbove k
    · rw [Set.indicator_of_notMem hω]
      exact hr
  -- the pointwise bound of `η∑_iS_i(k₀)²`
  set Es := ∑ t ∈ Finset.range k₀, e t with hEs
  have hEs0 : 0 ≤ Es := Finset.sum_nonneg fun t _ => he t
  have hSk : ∀ ω, η * ∑ i, S i k₀ ω ^ 2 ≤ 2 * Φf k₀ ω +
      8 * T * (∑ t ∈ Finset.range k₀, Δs t * (L t).indicator (fun ω => Φ t ω + Dd t ω) ω) +
      4 * η * (Fintype.card (Site l) : ℝ) * Es ^ 2 := by
    intro ω
    have hrow : ∀ i, S i k₀ ω ^ 2 ≤ 2 * mf i k₀ ω ^ 2 +
        16 * T * (∑ t ∈ Finset.range k₀, Δs t * (L t).indicator (fun ω => mr i t ω * dr i t ω) ω) +
        4 * Es ^ 2 := by
      intro i
      set X₁ := ∑ t ∈ Finset.range k₀, Δs t *
        (L t).indicator (fun ω => 2 * Real.sqrt (mr i t ω * dr i t ω)) ω with hX₁
      set X₂ := ∑ t ∈ Finset.range k₀, (L t).indicator (fun _ => e t) ω with hX₂
      have hsplit : ∑ t ∈ Finset.range (min k₀ k₀), (L t).indicator (c i t) ω = X₁ + X₂ := by
        rw [min_self, hX₁, hX₂, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hω : ω ∈ L t
        · simp only [Set.indicator_of_mem hω, hc]
          ring
        · simp only [Set.indicator_of_notMem hω, mul_zero, add_zero]
      have hX₁0 : 0 ≤ X₁ := Finset.sum_nonneg fun t _ => mul_nonneg (hΔ t)
        (Set.indicator_nonneg (fun ω _ => mul_nonneg zero_le_two (Real.sqrt_nonneg _)) ω)
      have hX₂0 : 0 ≤ X₂ := Finset.sum_nonneg fun t _ =>
        Set.indicator_nonneg (fun ω _ => he t) ω
      have hX₂E : X₂ ≤ Es := Finset.sum_le_sum fun t _ => by
        by_cases hω : ω ∈ L t
        · rw [Set.indicator_of_mem hω]
        · rw [Set.indicator_of_notMem hω]; exact he t
      have hX₁sq : X₁ ^ 2 ≤ T * ∑ t ∈ Finset.range k₀,
          Δs t * (4 * (L t).indicator (fun ω => mr i t ω * dr i t ω) ω) := by
        have h := tms_time_cs (Finset.range k₀) Δs
          (fun t => (L t).indicator (fun ω => 2 * Real.sqrt (mr i t ω * dr i t ω)) ω) hΔ
        have hsq : ∀ t, ((L t).indicator (fun ω => 2 * Real.sqrt (mr i t ω * dr i t ω)) ω) ^ 2 =
            4 * (L t).indicator (fun ω => mr i t ω * dr i t ω) ω := fun t => by
          by_cases hω : ω ∈ L t
          · simp only [Set.indicator_of_mem hω]
            rw [mul_pow, Real.sq_sqrt (mul_nonneg (hmr0 i t ω) (hdr0 i t ω))]
            ring
          · simp only [Set.indicator_of_notMem hω]
            ring
        simp only [hsq] at h
        have h0 : 0 ≤ ∑ t ∈ Finset.range k₀,
            Δs t * (4 * (L t).indicator (fun ω => mr i t ω * dr i t ω) ω) :=
          Finset.sum_nonneg fun t _ => mul_nonneg (hΔ t) (mul_nonneg (by norm_num)
            (Set.indicator_nonneg (fun ω _ => mul_nonneg (hmr0 i t ω) (hdr0 i t ω)) ω))
        exact h.trans (mul_le_mul_of_nonneg_right hT h0)
      have e4 : ∑ t ∈ Finset.range k₀, Δs t * (4 * (L t).indicator
          (fun ω => mr i t ω * dr i t ω) ω) = 4 * ∑ t ∈ Finset.range k₀,
            Δs t * (L t).indicator (fun ω => mr i t ω * dr i t ω) ω := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
      rw [e4] at hX₁sq
      have hSe : S i k₀ ω = mf i k₀ ω + (X₁ + X₂) := by
        simp only [hS]
        rw [hsplit]
      rw [hSe]
      have h1 : X₂ ^ 2 ≤ Es ^ 2 := pow_le_pow_left₀ hX₂0 hX₂E 2
      nlinarith [sq_nonneg (mf i k₀ ω - (X₁ + X₂)), sq_nonneg (X₁ - X₂)]
    have hmd : ∀ t, η * ∑ i, (L t).indicator (fun ω => mr i t ω * dr i t ω) ω ≤
        (L t).indicator (fun ω => Φ t ω + Dd t ω) ω / 2 := fun t => by
      by_cases hω : ω ∈ L t
      · simp only [Set.indicator_of_mem hω, hΦ, hDd]
        rw [← mul_add, ← Finset.sum_add_distrib, mul_div_assoc, Finset.sum_div]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hη.le
        nlinarith [sq_nonneg (mr i t ω - dr i t ω)]
      · simp only [Set.indicator_of_notMem hω, Finset.sum_const_zero, mul_zero, zero_div,
          le_refl]
    calc η * ∑ i, S i k₀ ω ^ 2 ≤ η * ∑ i, (2 * mf i k₀ ω ^ 2 +
          16 * T * (∑ t ∈ Finset.range k₀, Δs t *
            (L t).indicator (fun ω => mr i t ω * dr i t ω) ω) + 4 * Es ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hrow i) hη.le
      _ = 2 * Φf k₀ ω + 16 * T * (∑ t ∈ Finset.range k₀, Δs t *
            (η * ∑ i, (L t).indicator (fun ω => mr i t ω * dr i t ω) ω)) +
          4 * η * (Fintype.card (Site l) : ℝ) * Es ^ 2 := by
          simp only [hΦf, Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          have e5 : η * ∑ i, ∑ t ∈ Finset.range k₀, Δs t *
              (L t).indicator (fun ω => mr i t ω * dr i t ω) ω =
              ∑ t ∈ Finset.range k₀, Δs t *
                (η * ∑ i, (L t).indicator (fun ω => mr i t ω * dr i t ω) ω) := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => by ring
          rw [← mul_assoc η (16 * T), mul_comm η (16 * T), mul_assoc, e5]
          ring
      _ ≤ 2 * Φf k₀ ω + 16 * T * (∑ t ∈ Finset.range k₀, Δs t *
            ((L t).indicator (fun ω => Φ t ω + Dd t ω) ω / 2)) +
          4 * η * (Fintype.card (Site l) : ℝ) * Es ^ 2 := by
          gcongr with t ht
          · exact hΔ t
          · exact hmd t
      _ = _ := by
          rw [show 16 * T * ∑ t ∈ Finset.range k₀, Δs t *
              ((L t).indicator (fun ω => Φ t ω + Dd t ω) ω / 2) =
              8 * T * ∑ t ∈ Finset.range k₀, Δs t * (L t).indicator (fun ω => Φ t ω + Dd t ω) ω by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ => by ring]
  -- integrability
  set CB := η * ((Fintype.card (Site l) : ℝ) * M ^ 2) with hCB
  have hCB0 : 0 ≤ CB := by positivity
  have hΦB : ∀ t, ∀ ω ∈ R t, Φ t ω ≤ CB := fun t ω hω => by
    refine mul_le_mul_of_nonneg_left ?_ hη.le
    calc ∑ i, mr i t ω ^ 2 ≤ ∑ _i : Site l, M ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hmr0 i t ω) (hmB i t ω hω) 2
      _ = _ := by simp
  have hΦ0 : ∀ t ω, 0 ≤ Φ t ω := fun t ω =>
    mul_nonneg hη.le (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hDd0 : ∀ t ω, 0 ≤ Dd t ω := fun t ω =>
    mul_nonneg hη.le (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hDB : ∀ t, ∀ ω ∈ L t, Dd t ω ≤ CB := fun t ω hω => by
    refine mul_le_mul_of_nonneg_left ?_ hη.le
    calc ∑ i, dr i t ω ^ 2 ≤ ∑ _i : Site l, M ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hdr0 i t ω) (hdB i t ω hω) 2
      _ = _ := by simp
  have hRm : ∀ k, k ≤ k₀ → MeasurableSet (R k) := by
    intro k hk
    rcases k with _ | k
    · rw [hR0]; exact MeasurableSet.univ
    · rw [hRs]; exact hJm k
  have hsupm : Measurable (fun ω => ⨆ k : Fin (k₀ + 1), (R k).indicator (Φ k) ω) :=
    Measurable.iSup fun k => (hΦm k).indicator (hRm k (Nat.lt_succ_iff.1 k.isLt))
  have hind0 : ∀ ω (k : Fin (k₀ + 1)), 0 ≤ (R k).indicator (Φ k) ω := fun ω k =>
    Set.indicator_nonneg (fun ω _ => hΦ0 k ω) ω
  have hsupB : ∀ ω, |⨆ k : Fin (k₀ + 1), (R k).indicator (Φ k) ω| ≤ CB := by
    intro ω
    have h0 : 0 ≤ ⨆ k : Fin (k₀ + 1), (R k).indicator (Φ k) ω :=
      (hind0 ω 0).trans (le_ciSup (f := fun k : Fin (k₀ + 1) => (R k).indicator (Φ k) ω)
        (Set.finite_range _).bddAbove 0)
    rw [abs_of_nonneg h0]
    refine ciSup_le fun k => ?_
    by_cases hω : ω ∈ R k
    · rw [Set.indicator_of_mem hω]; exact hΦB k ω hω
    · rw [Set.indicator_of_notMem hω]; exact hCB0
  have hsupI : Integrable (fun ω => ⨆ k : Fin (k₀ + 1), (R k).indicator (Φ k) ω) μ :=
    hbdd hsupm CB hsupB
  refine ⟨hsupI, ?_⟩
  -- the expectation
  have hSsupI : ∀ i, Integrable (fun ω => ⨆ j : Fin (k₀ + 1), S i j ω ^ 2) μ := fun i =>
    hbdd (Measurable.iSup fun j => (hSm' i j).pow_const 2) ((M + Bc) ^ 2) fun ω => by
      have h0 : 0 ≤ ⨆ j : Fin (k₀ + 1), S i j ω ^ 2 :=
        (sq_nonneg _).trans (le_ciSup (f := fun j : Fin (k₀ + 1) => S i j ω ^ 2)
          (Set.finite_range _).bddAbove 0)
      rw [abs_of_nonneg h0]
      exact ciSup_le fun j => pow_le_pow_left₀ (hS0 i j ω) (hSB i j ω) 2
  have hLΦDi : ∀ t, Integrable ((L t).indicator (fun ω => Φ t ω + Dd t ω)) μ := fun t =>
    hbdd (((hΦm t).add (hDm t)).indicator (hLm t)) (CB + CB) fun ω => by
      by_cases hω : ω ∈ L t
      · rw [Set.indicator_of_mem hω, abs_of_nonneg (add_nonneg (hΦ0 t ω) (hDd0 t ω))]
        exact add_le_add (hΦB t ω (hLR t hω)) (hDB t ω hω)
      · rw [Set.indicator_of_notMem hω, abs_zero]; linarith
  have hLDi : ∀ t, Integrable ((L t).indicator (Dd t)) μ := fun t =>
    hbdd ((hDm t).indicator (hLm t)) CB fun ω => by
      by_cases hω : ω ∈ L t
      · rw [Set.indicator_of_mem hω, abs_of_nonneg (hDd0 t ω)]; exact hDB t ω hω
      · rw [Set.indicator_of_notMem hω, abs_zero]; exact hCB0
  have hLΦD : ∀ t < k₀, ∫ ω, (L t).indicator (fun ω => Φ t ω + Dd t ω) ω ∂μ ≤ Fk t + BD := by
    intro t ht
    have hpt : ∀ ω, (L t).indicator (fun ω => Φ t ω + Dd t ω) ω ≤
        Φf t ω + (L t).indicator (Dd t) ω := fun ω => by
      by_cases hω : ω ∈ L t
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, hΦR t ω ht.le (hLR t hω)]
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
        linarith [hΦf0 t ω]
    calc _ ≤ ∫ ω, (Φf t ω + (L t).indicator (Dd t) ω) ∂μ :=
          integral_mono (hLΦDi t) ((hΦfi t).add (hLDi t)) hpt
      _ = Fk t + ∫ ω, (L t).indicator (Dd t) ω ∂μ := integral_add (hΦfi t) (hLDi t)
      _ ≤ Fk t + BD := by linarith [hI3 t ht]
  set G := A * Real.exp (K₁ * T) with hG
  have hG0 : 0 ≤ G := mul_nonneg hA0 (Real.exp_pos _).le
  have hRHSi : Integrable (fun ω => 2 * Φf k₀ ω + 8 * T * (∑ t ∈ Finset.range k₀,
      Δs t * (L t).indicator (fun ω => Φ t ω + Dd t ω) ω) +
      4 * η * (Fintype.card (Site l) : ℝ) * Es ^ 2) μ :=
    ((((hΦfi k₀).const_mul 2)).add ((integrable_finsetSum _ fun t _ =>
      (hLΦDi t).const_mul (Δs t)).const_mul (8 * T))).add (integrable_const _)
  have hSk0I : Integrable (fun ω => η * ∑ i, S i k₀ ω ^ 2) μ :=
    (integrable_finsetSum _ fun i _ => hSsq i k₀).const_mul η
  calc ∫ ω, (⨆ k : Fin (k₀ + 1), (R k).indicator (Φ k) ω) ∂μ
      ≤ ∫ ω, η * ∑ i, ⨆ j : Fin (k₀ + 1), S i j ω ^ 2 ∂μ :=
        integral_mono hsupI ((integrable_finsetSum _ fun i _ => hSsupI i).const_mul η) hsupR
    _ = η * ∑ i, ∫ ω, (⨆ j : Fin (k₀ + 1), S i j ω ^ 2) ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => hSsupI i]
    _ ≤ η * ∑ i, 4 * ∫ ω, S i k₀ ω ^ 2 ∂μ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hdoob i) hη.le
    _ = 4 * ∫ ω, η * ∑ i, S i k₀ ω ^ 2 ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => hSsq i k₀, ← Finset.mul_sum]
        ring
    _ ≤ 4 * ∫ ω, (2 * Φf k₀ ω + 8 * T * (∑ t ∈ Finset.range k₀,
          Δs t * (L t).indicator (fun ω => Φ t ω + Dd t ω) ω) +
          4 * η * (Fintype.card (Site l) : ℝ) * Es ^ 2) ∂μ :=
        mul_le_mul_of_nonneg_left (integral_mono hSk0I hRHSi hSk) (by norm_num)
    _ = 4 * (2 * Fk k₀ + 8 * T * ∑ t ∈ Finset.range k₀,
          Δs t * ∫ ω, (L t).indicator (fun ω => Φ t ω + Dd t ω) ω ∂μ +
          4 * η * (Fintype.card (Site l) : ℝ) * Es ^ 2) := by
        have s1 : ∫ ω, (2 * Φf k₀ ω + 8 * T * (∑ t ∈ Finset.range k₀,
            Δs t * (L t).indicator (fun ω => Φ t ω + Dd t ω) ω) +
            4 * η * (Fintype.card (Site l) : ℝ) * Es ^ 2) ∂μ =
            ∫ ω, (2 * Φf k₀ ω + 8 * T * ∑ t ∈ Finset.range k₀,
              Δs t * (L t).indicator (fun ω => Φ t ω + Dd t ω) ω) ∂μ +
            ∫ _ω, 4 * η * (Fintype.card (Site l) : ℝ) * Es ^ 2 ∂μ :=
          integral_add ((((hΦfi k₀).const_mul 2)).add ((integrable_finsetSum _ fun t _ =>
            (hLΦDi t).const_mul (Δs t)).const_mul (8 * T))) (integrable_const _)
        have s2 : ∫ ω, (2 * Φf k₀ ω + 8 * T * ∑ t ∈ Finset.range k₀,
              Δs t * (L t).indicator (fun ω => Φ t ω + Dd t ω) ω) ∂μ =
            ∫ ω, 2 * Φf k₀ ω ∂μ + ∫ ω, 8 * T * ∑ t ∈ Finset.range k₀,
              Δs t * (L t).indicator (fun ω => Φ t ω + Dd t ω) ω ∂μ :=
          integral_add ((hΦfi k₀).const_mul 2) ((integrable_finsetSum _ fun t _ =>
            (hLΦDi t).const_mul (Δs t)).const_mul (8 * T))
        have s3 : ∫ ω, 8 * T * ∑ t ∈ Finset.range k₀,
            Δs t * (L t).indicator (fun ω => Φ t ω + Dd t ω) ω ∂μ = 8 * T * ∑ t ∈ Finset.range k₀,
              Δs t * ∫ ω, (L t).indicator (fun ω => Φ t ω + Dd t ω) ω ∂μ := by
          rw [integral_const_mul, integral_finsetSum _ fun t _ => (hLΦDi t).const_mul (Δs t)]
          simp only [integral_const_mul]
        rw [s1, s2, s3, integral_const_mul (2 : ℝ), integral_const, probReal_univ, one_smul]
    _ ≤ 4 * (2 * G + 8 * T * (T * (G + BD)) + 4 * η * (Fintype.card (Site l) : ℝ) * Es ^ 2) := by
        have h1 : ∑ t ∈ Finset.range k₀, Δs t * ∫ ω, (L t).indicator
            (fun ω => Φ t ω + Dd t ω) ω ∂μ ≤ T * (G + BD) := by
          calc _ ≤ ∑ t ∈ Finset.range k₀, Δs t * (G + BD) :=
                Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
                  ((hLΦD t (Finset.mem_range.1 ht)).trans (by linarith [hFb t])) (hΔ t)
            _ = (∑ t ∈ Finset.range k₀, Δs t) * (G + BD) := (Finset.sum_mul _ _ _).symm
            _ ≤ T * (G + BD) := mul_le_mul_of_nonneg_right hT (by linarith)
        have h2 := hFb k₀
        have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * T)
        linarith
    _ = _ := by rw [hG, hA]; ring

end Core

end Anderson2D.Evol
