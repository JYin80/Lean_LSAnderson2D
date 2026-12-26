module

public import AndersonEdge.Chart.Form
public import Anderson2D.Grid.Space
public import Mathlib.Probability.ConditionalProbability

/-!
# A Gaussian field with adaptive controls

The field `X + d + Σ_j c_j(X) b_j + U₀` of (45.9) [eq:P50] with controls that depend on the field
and on independent labels, and the bound of its density relative to the prior.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Anderson2D.Grid
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Packet

open Chart

variable {ι κ Υ : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace Υ]

/-- The uniform law on the Euclidean ball of radius `δ` (§45.5). -/
def ballLaw (κ : Type*) [Fintype κ] (δ : ℝ) : Measure (κ → ℝ) :=
  volume[|{θ | ∑ j, θ j ^ 2 ≤ δ ^ 2}]

/-- The output (45.9) [eq:P50]: the label is unchanged and the field is
`X + d + Σ_j (c_j + θ_j / |b_j|) b_j`. -/
def adaptOut (d : ι → ℝ) (b : κ → ι → ℝ) (c : (ι → ℝ) × Υ → κ → ℝ)
    (w : ((ι → ℝ) × Υ) × (κ → ℝ)) : (ι → ℝ) × Υ :=
  (fun i => w.1.1 i + d i + ∑ j, (c w.1 j + w.2 j / vlen (b j)) * b j i, w.1.2)

/-- The density bound of §45.5: the prior is restricted to a set `𝒢` of probability at least one
half on which the projection of the field to the span of the controls and of the translation is at
most `ρ` and the adaptive term is at most `r`. The controls are arbitrary measurable functions. -/
def adaptBound (J : ℕ) (D ρ r δ : ℝ) : ℝ :=
  2 * (Real.sqrt (2 * Real.pi) * Real.sqrt J / (2 * δ)) ^ J *
    Real.exp ((ρ + D + r + δ) ^ 2 / 2 + ρ * D + D ^ 2 / 2)

/-- The standard Gaussian law is a probability measure. -/
private theorem isProbabilityMeasure_std (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss
  infer_instance

/-- The density `(2π)^{-n/2} e^{-|x|²/2}` of the standard Gaussian law. -/
private theorem stdGauss_eq_density (ι : Type*) [Fintype ι] :
    stdGauss ι = volume.withDensity fun x : ι → ℝ => ENNReal.ofReal
      ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι * Real.exp (-(∑ i, x i ^ 2) / 2)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hpdf : ∀ x : ι → ℝ, (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι *
      Real.exp (-(∑ i, x i ^ 2) / 2) = ∏ i, gaussianPDFReal 0 1 (x i) := fun x => by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  simp only [hpdf]
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← ofReal_integral_eq_lintegral_ofReal,
    volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun _ : ι => gaussianPDFReal 0 1),
    ENNReal.ofReal_prod_of_nonneg]
  · exact Finset.prod_congr rfl fun i _ =>
      (gaussianReal_apply_eq_integral 0 one_ne_zero (s i)).symm
  · exact fun i _ => integral_nonneg (gaussianPDFReal_nonneg 0 1)
  · exact (Integrable.fintype_prod fun _ => integrable_gaussianPDFReal 0 1).integrableOn
  · exact Filter.Eventually.of_forall fun x =>
      Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 (x i)

/-- The integral `∫ e^{-|a - θ|²/2} dθ` over `ℝ^J` is `(2π)^{J/2}`. -/
private theorem lintegral_exp_neg_sq_sub (a : κ → ℝ) :
    ∫⁻ θ : κ → ℝ, ENNReal.ofReal (Real.exp (-(∑ j, (a j - θ j) ^ 2) / 2)) =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi) ^ Fintype.card κ) := by
  have := isProbabilityMeasure_std κ
  set s := Real.sqrt (2 * Real.pi) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have h1 : ∫⁻ θ : κ → ℝ, ENNReal.ofReal (s⁻¹ ^ Fintype.card κ *
      Real.exp (-(∑ j, θ j ^ 2) / 2)) = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hs,
      ← stdGauss_eq_density κ, measure_univ]
  refine (lintegral_sub_left_eq_self
    (fun θ : κ → ℝ => ENNReal.ofReal (Real.exp (-(∑ j, θ j ^ 2) / 2))) a).trans ?_
  have h2 : ∀ θ : κ → ℝ, ENNReal.ofReal (Real.exp (-(∑ j, θ j ^ 2) / 2)) =
      ENNReal.ofReal (s ^ Fintype.card κ) *
        ENNReal.ofReal (s⁻¹ ^ Fintype.card κ * Real.exp (-(∑ j, θ j ^ 2) / 2)) := fun θ => by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hs0.ne',
      one_pow, one_mul]
  rw [lintegral_congr h2, lintegral_const_mul _ (by fun_prop), h1, mul_one]

/-- The Euclidean triangle inequality for sums of squares. -/
private theorem sum_add_sq_le {a p : κ → ℝ} {A P : ℝ} (hA : 0 ≤ A) (hP : 0 ≤ P)
    (ha : ∑ j, a j ^ 2 ≤ A ^ 2) (hp : ∑ j, p j ^ 2 ≤ P ^ 2) :
    ∑ j, (a j + p j) ^ 2 ≤ (A + P) ^ 2 := by
  have h : ∀ v : κ → ℝ, ∑ j, v j ^ 2 = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ κ)‖ ^ 2 :=
    fun v => (EuclideanSpace.real_norm_sq_eq _).symm
  rw [h] at ha hp
  rw [h (fun j => a j + p j)]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact (norm_add_le (WithLp.toLp 2 a) (WithLp.toLp 2 p)).trans
    (add_le_add ((pow_le_pow_iff_left₀ (norm_nonneg _) hA two_ne_zero).1 ha)
      ((pow_le_pow_iff_left₀ (norm_nonneg _) hP two_ne_zero).1 hp))

/-- For orthonormal `e_j` and `v` orthogonal to them, the Gaussian exponent at `x` is bounded by the
exponent at `x + v + Σ θ_j e_j`, up to the constant of §45.5 and the Gaussian weight of the
coordinates of `x` along `e_j`. -/
private theorem neg_norm_sq_le_shift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : κ → E} (he : Orthonormal ℝ e) {x v : E} {θ : κ → ℝ} {R ρ D : ℝ}
    (hv : ∀ j, inner ℝ (e j) v = 0) (hxv : inner ℝ x v ≤ ρ * D) (hvD : ‖v‖ ≤ D)
    (hθ : ∑ j, (inner ℝ (e j) x + θ j) ^ 2 ≤ R ^ 2) :
    -‖x‖ ^ 2 / 2 ≤ -‖x + (v + ∑ j, θ j • e j)‖ ^ 2 / 2 + (R ^ 2 / 2 + ρ * D + D ^ 2 / 2) +
      -(∑ j, inner ℝ (e j) x ^ 2) / 2 := by
  have hxP : inner ℝ x (∑ j, θ j • e j) = ∑ j, θ j * inner ℝ (e j) x := by
    rw [inner_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_right, real_inner_comm]
  have hvP : inner ℝ v (∑ j, θ j • e j) = 0 := by
    rw [inner_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [real_inner_smul_right, real_inner_comm, hv, mul_zero]
  have hPP : ‖∑ j, θ j • e j‖ ^ 2 = ∑ j, θ j ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, he.inner_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [conj_trivial, sq]
  have hexp : ∑ j, (inner ℝ (e j) x + θ j) ^ 2 = (∑ j, inner ℝ (e j) x ^ 2) +
      (2 * ∑ j, θ j * inner ℝ (e j) x) + ∑ j, θ j ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hv2 : ‖v‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvD 2
  rw [norm_add_sq_real x, norm_add_sq_real v, inner_add_right, hxP, hvP, hPP]
  linarith

/-- The bound of §45.5 at one value of the label: the Gaussian integral over the retained set of the
average over the ball. -/
private theorem lintegral_retained_le (d : ι → ℝ) (b : κ → ι → ℝ) (hb : ∀ j, b j ≠ 0)
    (hdis : ∀ j k, j ≠ k → ∀ i, b j i * b k i = 0) (c : (ι → ℝ) → κ → ℝ) {𝒢 : Set (ι → ℝ)}
    {ρ r δ : ℝ} (hρ : 0 ≤ ρ) (hr : 0 ≤ r) (hδ : 0 < δ)
    (hproj : ∀ x ∈ 𝒢, ∀ v ∈ Submodule.span ℝ (insert d (Set.range b)),
      |∑ i, v i * x i| ≤ ρ * vlen v)
    (hctl : ∀ x ∈ 𝒢, vlen (fun i => ∑ j, c x j * b j i) ≤ r)
    {f : (ι → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, 𝒢.indicator (fun x => ∫⁻ θ in {θ : κ → ℝ | ∑ j, θ j ^ 2 ≤ δ ^ 2},
        f (fun i => x i + d i + ∑ j, (c x j + θ j / vlen (b j)) * b j i)) x ∂stdGauss ι ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.pi) ^ Fintype.card κ *
          Real.exp ((ρ + vlen d + r + δ) ^ 2 / 2 + ρ * vlen d + vlen d ^ 2 / 2)) *
        ∫⁻ x, f x ∂stdGauss ι := by
  classical
  have hvlen : ∀ v : ι → ℝ, vlen v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ :=
    fun v => (EuclideanSpace.norm_eq (WithLp.toLp 2 v : EuclideanSpace ℝ ι)).symm
  have hinner : ∀ v x : ι → ℝ, inner ℝ (WithLp.toLp 2 v : EuclideanSpace ℝ ι)
      (WithLp.toLp 2 x) = ∑ i, v i * x i := fun v x => by
    simp [PiLp.inner_apply, mul_comm]
  set B : κ → EuclideanSpace ℝ ι := fun j => WithLp.toLp 2 (b j) with hBdef
  have hB : ∀ j, 0 < ‖B j‖ := fun j =>
    norm_pos_iff.2 fun h => hb j (by simpa [hBdef] using congrArg WithLp.ofLp h)
  set e : κ → EuclideanSpace ℝ ι := fun j => ‖B j‖⁻¹ • B j with hedef
  have he : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro j k
    simp only [hedef, real_inner_smul_left, real_inner_smul_right]
    split_ifs with h
    · subst h
      have := (hB j).ne'
      rw [real_inner_self_eq_norm_sq]
      field_simp
    · have h0 : inner ℝ (B j) (B k) = 0 := by
        rw [hBdef]
        exact (hinner _ _).trans (Finset.sum_eq_zero fun i _ => hdis j k h i)
      rw [h0, mul_zero, mul_zero]
  have hspan : ∀ t : κ → ℝ, WithLp.ofLp (∑ j, t j • e j) ∈
      Submodule.span ℝ (insert d (Set.range b)) := fun t => by
    rw [WithLp.ofLp_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    simp only [hedef, hBdef, WithLp.ofLp_smul]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self j))))
  set D : EuclideanSpace ℝ ι := WithLp.toLp 2 d with hDdef
  set p : κ → ℝ := fun j => inner ℝ (e j) D with hpdef
  set v : EuclideanSpace ℝ ι := D - ∑ j, p j • e j with hvdef
  have hv : ∀ j, inner ℝ (e j) v = 0 := fun j => by
    rw [hvdef, inner_sub_right, he.inner_right_fintype]
    exact sub_self _
  have hnorm : ∀ t : κ → ℝ, ‖∑ j, t j • e j‖ ^ 2 = ∑ j, t j ^ 2 := fun t => by
    rw [← real_inner_self_eq_norm_sq, he.inner_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [conj_trivial, sq]
  have hvD : ‖v‖ ≤ vlen d := by
    rw [hvlen]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    have h0 : inner ℝ v (∑ j, p j • e j) = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun j _ => by
        rw [real_inner_smul_right, real_inner_comm, hv, mul_zero]
    have h1 : D = v + ∑ j, p j • e j := by rw [hvdef, sub_add_cancel]
    rw [← hDdef]
    conv_rhs => rw [h1, norm_add_sq_real, h0]
    nlinarith [sq_nonneg ‖∑ j, p j • e j‖]
  have hvspan : WithLp.ofLp v ∈ Submodule.span ℝ (insert d (Set.range b)) := by
    rw [hvdef, WithLp.ofLp_sub]
    exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_insert _ _)) (hspan p)
  have hpD : ∑ j, p j ^ 2 ≤ vlen d ^ 2 := by
    rw [hvlen]
    simpa [hpdef, Real.norm_eq_abs, sq_abs] using he.sum_inner_products_le D (s := Finset.univ)
  set a : (ι → ℝ) → κ → ℝ := fun x j => inner ℝ (e j) (WithLp.toLp 2 x : EuclideanSpace ℝ ι)
    with hadef
  set m : (ι → ℝ) → κ → ℝ := fun x j => p j + c x j * ‖B j‖ with hmdef
  set S : (κ → ℝ) → ι → ℝ := fun t => WithLp.ofLp (v + ∑ j, t j • e j) with hSdef
  have hout : ∀ (x : ι → ℝ) (θ : κ → ℝ),
      (fun i => x i + d i + ∑ j, (c x j + θ j / vlen (b j)) * b j i) = x + S (θ + m x) := by
    intro x θ
    have hterm : ∀ j, (θ + m x) j • e j = p j • e j + (c x j + θ j / vlen (b j)) • B j := by
      intro j
      have hb' : vlen (b j) = ‖B j‖ := hvlen _
      have := (hB j).ne'
      simp only [hedef, hmdef, Pi.add_apply, smul_smul, hb', ← add_smul]
      congr 1
      field_simp
      ring
    have hS : v + ∑ j, (θ + m x) j • e j = D + ∑ j, (c x j + θ j / vlen (b j)) • B j := by
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, hvdef]
      abel
    simp only [hSdef]
    rw [hS]
    funext i
    simp only [Pi.add_apply, WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, hDdef, hBdef, add_assoc]
  have haρ : ∀ x ∈ 𝒢, ∑ j, a x j ^ 2 ≤ ρ ^ 2 := by
    intro x hx
    set w := ∑ j, a x j • e j with hw
    have h1 : inner ℝ w (WithLp.toLp 2 x : EuclideanSpace ℝ ι) = ∑ j, a x j ^ 2 := by
      rw [hw, sum_inner]
      exact Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_left, sq]
    have h2 := (le_abs_self _).trans (hproj x hx _ (hspan (a x)))
    rw [← hinner, hvlen, WithLp.toLp_ofLp, ← hw, h1, ← hnorm (a x), ← hw] at h2
    rw [← hnorm (a x), ← hw]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    nlinarith [norm_nonneg w]
  have hqr : ∀ x ∈ 𝒢, ∑ j, (c x j * ‖B j‖) ^ 2 ≤ r ^ 2 := by
    intro x hx
    have h1 : WithLp.toLp 2 (fun i => ∑ j, c x j * b j i) = ∑ j, (c x j * ‖B j‖) • e j := by
      have h2 : ∀ j, (c x j * ‖B j‖) • e j = c x j • B j := fun j => by
        have := (hB j).ne'
        simp only [hedef, smul_smul]
        congr 1
        field_simp
      rw [Finset.sum_congr rfl fun j _ => h2 j]
      apply WithLp.ofLp_injective 2
      funext i
      simp [hBdef, Finset.sum_apply]
    have h3 := hctl x hx
    rw [hvlen, h1] at h3
    rw [← hnorm]
    exact pow_le_pow_left₀ (norm_nonneg _) h3 2
  have hvx : ∀ x ∈ 𝒢, inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ ι) v ≤ ρ * vlen d := by
    intro x hx
    rw [real_inner_comm]
    have h2 := (le_abs_self _).trans (hproj x hx _ hvspan)
    rw [← hinner, hvlen, WithLp.toLp_ofLp] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hvD hρ)
  set s := Real.sqrt (2 * Real.pi) with hsdef
  set γ : (ι → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal
    (s⁻¹ ^ Fintype.card ι * Real.exp (-(∑ i, x i ^ 2) / 2)) with hγdef
  set R := ρ + vlen d + r + δ with hRdef
  set K := R ^ 2 / 2 + ρ * vlen d + vlen d ^ 2 / 2 with hKdef
  have hγm : Measurable γ := by fun_prop
  have hγint : ∀ g : (ι → ℝ) → ℝ≥0∞, ∫⁻ x, g x ∂stdGauss ι = ∫⁻ x, γ x * g x := fun g => by
    rw [stdGauss_eq_density ι]
    exact lintegral_withDensity_eq_lintegral_mul_non_measurable _ hγm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g
  have ham : Measurable a := by
    refine Measurable.of_eval fun j => ?_
    exact (Continuous.inner continuous_const (PiLp.continuous_toLp 2 _)).measurable
  have hSm : Measurable S := by
    have : Continuous S := (PiLp.continuous_ofLp 2 _).comp (by fun_prop)
    exact this.measurable
  have haS : ∀ x t j, a (x + S t) j = a x j + t j := by
    intro x t j
    simp only [hadef, hSdef, WithLp.toLp_add, WithLp.toLp_ofLp, inner_add_right, hv, zero_add,
      he.inner_right_fintype]
  have hpt : ∀ x ∈ 𝒢, ∀ t : κ → ℝ, ∑ j, (t j - m x j) ^ 2 ≤ δ ^ 2 →
      γ x ≤ ENNReal.ofReal (Real.exp K) *
        ENNReal.ofReal (Real.exp (-(∑ j, a x j ^ 2) / 2)) * γ (x + S t) := by
    intro x hx t ht
    have hsq : ∀ z : ι → ℝ, ∑ i, z i ^ 2 = ‖(WithLp.toLp 2 z : EuclideanSpace ℝ ι)‖ ^ 2 :=
      fun z => (EuclideanSpace.real_norm_sq_eq _).symm
    have hR : ∑ j, (a x j + t j) ^ 2 ≤ R ^ 2 := by
      have hd0 : 0 ≤ vlen d := (norm_nonneg v).trans hvD
      have h1 := sum_add_sq_le hρ hd0 (haρ x hx) hpD
      have h2 := sum_add_sq_le (add_nonneg hρ hd0) hr h1 (hqr x hx)
      have h3 := sum_add_sq_le (add_nonneg (add_nonneg hρ hd0) hr) hδ.le h2 ht
      refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) h3
      simp only [hmdef]
      ring
    have h := neg_norm_sq_le_shift he hv (hvx x hx) hvD hR
    rw [show v + ∑ j, t j • e j = WithLp.toLp 2 (S t) from (WithLp.toLp_ofLp _ _).symm,
      ← WithLp.toLp_add] at h
    simp only [← hsq] at h
    simp only [hγdef]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ← Real.exp_add, mul_left_comm (Real.exp _), ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
    simp only [hKdef, hadef]
    linarith
  set h : (ι → ℝ) → ℝ≥0∞ := fun x => γ x * f x with hhdef
  have hhm : Measurable h := hγm.mul hf
  set G : (ι → ℝ) → (κ → ℝ) → ℝ≥0∞ := fun x t => ENNReal.ofReal (Real.exp K) *
    ENNReal.ofReal (Real.exp (-(∑ j, a x j ^ 2) / 2)) * h (x + S t) with hGdef
  have hfirst : ∀ x, γ x * 𝒢.indicator (fun x => ∫⁻ θ in {θ : κ → ℝ | ∑ j, θ j ^ 2 ≤ δ ^ 2},
      f (fun i => x i + d i + ∑ j, (c x j + θ j / vlen (b j)) * b j i)) x ≤
      ∫⁻ t, G x t := by
    intro x
    by_cases hx : x ∈ 𝒢
    swap
    · rw [Set.indicator_of_notMem hx, mul_zero]
      exact zero_le
    have hBm : MeasurableSet {θ : κ → ℝ | ∑ j, θ j ^ 2 ≤ δ ^ 2} :=
      measurableSet_le (by fun_prop) measurable_const
    rw [Set.indicator_of_mem hx, ← lintegral_indicator hBm,
      ← lintegral_sub_right_eq_self _ (m x), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun t => ?_
    by_cases ht : t - m x ∈ {θ : κ → ℝ | ∑ j, θ j ^ 2 ≤ δ ^ 2}
    swap
    · rw [Set.indicator_of_notMem ht, mul_zero]
      exact zero_le
    rw [Set.indicator_of_mem ht, hout, sub_add_cancel]
    simp only [hGdef, hhdef]
    rw [← mul_assoc]
    exact mul_le_mul' (hpt x hx t ht) le_rfl
  have hGm : Measurable (Function.uncurry G) := by
    simp only [hGdef, Function.uncurry_def]
    fun_prop
  have htrans : ∀ t : κ → ℝ, ∫⁻ x, G x t = ∫⁻ x, ENNReal.ofReal (Real.exp K) *
      ENNReal.ofReal (Real.exp (-(∑ j, (a x j - t j) ^ 2) / 2)) * h x := by
    intro t
    rw [← lintegral_add_right_eq_self (fun x => ENNReal.ofReal (Real.exp K) *
      ENNReal.ofReal (Real.exp (-(∑ j, (a x j - t j) ^ 2) / 2)) * h x) (S t)]
    simp only [hGdef, haS, add_sub_cancel_right]
  rw [hγint, hγint f]
  refine (lintegral_mono hfirst).trans (le_of_eq ?_)
  rw [lintegral_lintegral_swap hGm.aemeasurable, lintegral_congr htrans,
    lintegral_lintegral_swap (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun x => ?_
  rw [lintegral_mul_const _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
    lintegral_exp_neg_sq_sub, ← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm (Real.exp K)]

/-- (45.1) [eq:P41] in abstract form: the law of the output is at most `adaptBound` times the
prior. -/
theorem adaptive_density (π : Measure Υ) [IsProbabilityMeasure π] (d : ι → ℝ) (b : κ → ι → ℝ)
    (hb : ∀ j, b j ≠ 0) (hdis : ∀ j k, j ≠ k → ∀ i, b j i * b k i = 0)
    (c : (ι → ℝ) × Υ → κ → ℝ) (hc : Measurable c) {𝒢 : Set ((ι → ℝ) × Υ)}
    (h𝒢 : MeasurableSet 𝒢) (hP : 1 / 2 ≤ ((stdGauss ι).prod π) 𝒢) {ρ r δ : ℝ} (hρ : 0 ≤ ρ)
    (hr : 0 ≤ r) (hδ : 0 < δ)
    (hproj : ∀ w ∈ 𝒢, ∀ v ∈ Submodule.span ℝ (insert d (Set.range b)),
      |∑ i, v i * w.1 i| ≤ ρ * vlen v)
    (hctl : ∀ w ∈ 𝒢, vlen (fun i => ∑ j, c w j * b j i) ≤ r) :
    ((((stdGauss ι).prod π)[|𝒢]).prod (ballLaw κ δ)).map (adaptOut d b c) ≤
      ENNReal.ofReal (adaptBound (Fintype.card κ) (vlen d) ρ r δ) • (stdGauss ι).prod π := by
  have := isProbabilityMeasure_std ι
  refine Measure.le_iff.2 fun A hA => ?_
  set μ := (stdGauss ι).prod π with hμ
  set Bs : Set (κ → ℝ) := {θ | ∑ j, θ j ^ 2 ≤ δ ^ 2} with hBs
  have hout : Measurable (adaptOut d b c) := by
    unfold adaptOut
    fun_prop
  set F : (ι → ℝ) × Υ → ℝ≥0∞ := A.indicator 1 with hFdef
  have hF : Measurable F := measurable_const.indicator hA
  set Φ : (ι → ℝ) × Υ → ℝ≥0∞ := fun w => ∫⁻ θ in Bs, F (adaptOut d b c (w, θ)) with hΦdef
  have hFo : Measurable fun q : ((ι → ℝ) × Υ) × (κ → ℝ) => F (adaptOut d b c q) := hF.comp hout
  have hΦ : Measurable Φ := hFo.lintegral_prod_right'
  have hLHS : (((μ[|𝒢]).prod (ballLaw κ δ)).map (adaptOut d b c)) A =
      (μ 𝒢)⁻¹ * (volume Bs)⁻¹ * ∫⁻ w in 𝒢, Φ w ∂μ := by
    rw [Measure.map_apply hout hA, ← lintegral_indicator_one (hout hA)]
    change ∫⁻ q, F (adaptOut d b c q) ∂(μ[|𝒢]).prod (ballLaw κ δ) = _
    have hball : ∀ w, ∫⁻ θ, F (adaptOut d b c (w, θ)) ∂ballLaw κ δ = (volume Bs)⁻¹ * Φ w :=
      fun w => lintegral_smul_measure _ _
    unfold ballLaw at hball ⊢
    rw [lintegral_prod _ hFo.aemeasurable, lintegral_congr hball, lintegral_const_mul _ hΦ,
      ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    ring
  have hfib : ∫⁻ w in 𝒢, Φ w ∂μ ≤ ENNReal.ofReal (Real.sqrt (2 * Real.pi) ^ Fintype.card κ *
      Real.exp ((ρ + vlen d + r + δ) ^ 2 / 2 + ρ * vlen d + vlen d ^ 2 / 2)) * μ A := by
    rw [← lintegral_indicator h𝒢, hμ, lintegral_prod_symm _ (hΦ.indicator h𝒢).aemeasurable,
      ← lintegral_indicator_one hA, ← hFdef, lintegral_prod_symm _ hF.aemeasurable,
      ← lintegral_const_mul _ hF.lintegral_prod_left']
    refine lintegral_mono fun y => ?_
    exact lintegral_retained_le d b hb hdis (fun x => c (x, y)) (𝒢 := {x | (x, y) ∈ 𝒢}) hρ hr hδ
      (fun x hx => hproj (x, y) hx) (fun x hx => hctl (x, y) hx)
      (f := fun x => F (x, y)) (hF.comp measurable_prodMk_right)
  have h2 : (μ 𝒢)⁻¹ ≤ 2 := by
    rw [ENNReal.inv_le_iff_inv_le, ← one_div]
    exact hP
  have hvol : (volume Bs)⁻¹ ≤
      ENNReal.ofReal ((Real.sqrt (Fintype.card κ) / (2 * δ)) ^ Fintype.card κ) := by
    set t := δ / Real.sqrt (Fintype.card κ) with ht
    have hsub : (Set.univ.pi fun _ : κ => Set.Icc (-t) t) ⊆ Bs := by
      intro θ hθ
      have h1 : ∀ j, θ j ^ 2 ≤ t ^ 2 := fun j =>
        sq_le_sq' (hθ j trivial).1 (hθ j trivial).2
      calc ∑ j, θ j ^ 2 ≤ ∑ _j : κ, t ^ 2 := Finset.sum_le_sum fun j _ => h1 j
        _ = Fintype.card κ * t ^ 2 := by simp
        _ ≤ δ ^ 2 := by
          rw [ht, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | h0
          · simpa [h0] using sq_nonneg δ
          · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 h0.ne')]
    have hcube : volume (Set.univ.pi fun _ : κ => Set.Icc (-t) t) =
        ENNReal.ofReal (2 * t) ^ Fintype.card κ := by
      rw [volume_pi_pi]
      simp [Real.volume_Icc, two_mul]
    refine (ENNReal.inv_le_inv.2 (hcube ▸ measure_mono hsub)).trans (le_of_eq ?_)
    rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | h0
    · simp [h0]
    have hsq : 0 < Real.sqrt (Fintype.card κ) := Real.sqrt_pos.2 (Nat.cast_pos.2 h0)
    have ht0 : 0 < 2 * t := mul_pos two_pos (div_pos hδ hsq)
    rw [ENNReal.inv_pow, ← ENNReal.ofReal_inv_of_pos ht0,
      ← ENNReal.ofReal_pow (inv_nonneg.2 ht0.le), ht, mul_div_assoc', inv_div]
  rw [hLHS, smul_apply, smul_eq_mul]
  refine (mul_le_mul' (mul_le_mul' h2 hvol) hfib).trans_eq ?_
  rw [← mul_assoc, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  unfold adaptBound
  rw [mul_div_assoc, mul_pow]
  ring

/-- The second moment of a linear functional of the standard Gaussian vector. -/
private theorem lintegral_sq_linear (a : ι → ℝ) :
    ∫⁻ X, ENNReal.ofReal ((∑ i, a i * X i) ^ 2) ∂stdGauss ι = ENNReal.ofReal (∑ i, a i ^ 2) := by
  have hm : ∀ i, MemLp (fun t : ℝ => a i * t) 2 (gaussianReal 0 1) := fun i =>
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).const_mul (a i)
  have hmp : ∀ i, MeasurePreserving (fun X : ι → ℝ => X i) (stdGauss ι) (gaussianReal 0 1) :=
    fun i => measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i
  have hi : ∀ i, MemLp (fun X : ι → ℝ => a i * X i) 2 (stdGauss ι) := fun i =>
    (hm i).comp_measurePreserving (hmp i)
  have := isProbabilityMeasure_std ι
  have hS : MemLp (fun X : ι → ℝ => ∑ i, a i * X i) 2 (stdGauss ι) :=
    memLp_finsetSum _ fun i _ => hi i
  have h0 : ∫ X, ∑ i, a i * X i ∂stdGauss ι = 0 := by
    rw [integral_finsetSum _ fun i _ => (hi i).integrable one_le_two]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : ∫ X, X i ∂stdGauss ι = 0 := by
      rw [← integral_id_gaussianReal (μ := 0) (v := 1), ← (hmp i).map_eq]
      exact (integral_map (hmp i).aemeasurable aestronglyMeasurable_id).symm
    rw [integral_const_mul, h1, mul_zero]
  have hvar : Var[fun X => ∑ i, a i * X i; stdGauss ι] = ∑ i, a i ^ 2 := by
    have h := variance_sum_pi (μ := fun _ : ι => gaussianReal 0 1) (X := fun i t => a i * t) hm
    rw [show (∑ i, fun ω : ι → ℝ => a i * ω i) = fun X => ∑ i, a i * X i by
      funext X
      rw [Finset.sum_apply]] at h
    refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [variance_const_mul]
    change a i ^ 2 * Var[id; gaussianReal 0 1] = _
    rw [variance_id_gaussianReal, NNReal.coe_one, mul_one]
  rw [variance_of_integral_eq_zero hS.aemeasurable h0] at hvar
  rw [← hvar, ofReal_integral_eq_lintegral_ofReal hS.integrable_sq]
  exact Filter.Eventually.of_forall fun _ => sq_nonneg _

/-- The projection of a standard Gaussian vector to the span of `k` vectors exceeds `ρ` with
probability at most `k / ρ²` (§45.5). -/
theorem projection_tail {k : ℕ} (v : Fin k → ι → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    stdGauss ι {X | ¬ ∀ w ∈ Submodule.span ℝ (Set.range v), |∑ i, w i * X i| ≤ ρ * vlen w} ≤
      ENNReal.ofReal (k / ρ ^ 2) := by
  set T : (ι → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ ι := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm with hT
  set V : Submodule ℝ (EuclideanSpace ℝ ι) :=
    (Submodule.span ℝ (Set.range v)).map (T : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι) with hVdef
  have hV : Module.finrank ℝ V ≤ k := by
    rw [hVdef, LinearEquiv.finrank_map_eq]
    exact (finrank_range_le_card v).trans (Fintype.card_fin k).le
  set u := stdOrthonormalBasis ℝ V with hu
  set S : (ι → ℝ) → ℝ := fun X => ∑ l, (∑ i, (u l : EuclideanSpace ℝ ι) i * X i) ^ 2 with hSdef
  have hsub : {X : ι → ℝ | ¬ ∀ w ∈ Submodule.span ℝ (Set.range v),
      |∑ i, w i * X i| ≤ ρ * vlen w} ⊆
      {X | ENNReal.ofReal (ρ ^ 2) ≤ ENNReal.ofReal (S X)} := by
    intro X hX
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hX
    obtain ⟨w, hw, hlt⟩ := hX
    refine ENNReal.ofReal_le_ofReal ?_
    set W : V := ⟨T w, Submodule.mem_map_of_mem hw⟩ with hW
    have hrep : ∀ i, w i = ∑ l, inner ℝ (u l) W * (u l : EuclideanSpace ℝ ι) i := fun i => by
      have h := congrArg (fun z : V => WithLp.ofLp (z : EuclideanSpace ℝ ι) i) (u.sum_repr' W)
      simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
      exact h.symm
    have hsum : ∑ i, w i * X i =
        ∑ l, inner ℝ (u l) W * ∑ i, (u l : EuclideanSpace ℝ ι) i * X i := by
      simp only [hrep, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    have hlen : ∑ l, inner ℝ (u l) W ^ 2 = vlen w ^ 2 := by
      have hwn : vlen w = ‖W‖ :=
        (EuclideanSpace.norm_eq (WithLp.toLp 2 w : EuclideanSpace ℝ ι)).symm
      rw [u.sum_sq_inner_right, hwn]
    have hCS : (∑ i, w i * X i) ^ 2 ≤ vlen w ^ 2 * S X := by
      rw [hsum, ← hlen]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have h0 : 0 ≤ ρ * vlen w := mul_nonneg hρ.le (Real.sqrt_nonneg _)
    have h1 : (ρ * vlen w) ^ 2 < (∑ i, w i * X i) ^ 2 := by
      rw [← sq_abs (∑ i, w i * X i)]
      exact pow_lt_pow_left₀ hlt h0 two_ne_zero
    have h2 : ρ ^ 2 * vlen w ^ 2 < S X * vlen w ^ 2 := by
      rw [← mul_pow, mul_comm (S X)]
      exact h1.trans_le hCS
    exact (lt_of_mul_lt_mul_right h2 (sq_nonneg _)).le
  have hS : Measurable S := by fun_prop
  have hint : ∫⁻ X, ENNReal.ofReal (S X) ∂stdGauss ι = Module.finrank ℝ V := by
    have h1 : ∀ l, ∑ i, (u l : EuclideanSpace ℝ ι) i ^ 2 = 1 := fun l => by
      rw [← EuclideanSpace.real_norm_sq_eq,
        show ‖(u l : EuclideanSpace ℝ ι)‖ = 1 from u.orthonormal.1 l, one_pow]
    simp only [hSdef, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    rw [lintegral_finsetSum _ fun l _ => by fun_prop]
    simp only [lintegral_sq_linear, h1, ENNReal.ofReal_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hM := mul_meas_ge_le_lintegral (μ := stdGauss ι) hS.ennreal_ofReal (ENNReal.ofReal (ρ ^ 2))
  rw [hint] at hM
  refine (measure_mono hsub).trans ?_
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.le_div_iff_mul_le (Or.inl (by simp [hρ.ne'])) (Or.inl ENNReal.ofReal_ne_top),
    mul_comm]
  exact hM.trans (by exact_mod_cast hV)

/-- The rotation `e^{-r} X + √(1 - e^{-2r}) U` by an independent standard normal vector (§45.5). -/
def rotField (r : ℝ) (X U : ι → ℝ) : ι → ℝ := fun i =>
  Real.exp (-r) * X i + Real.sqrt (1 - Real.exp (-(2 * r))) * U i

/-- The exponents of (45.1) [eq:P41]: `J = O(u^{0.75})` controls, a translation of squared norm
`O(u^{0.816})`, an adaptive term of squared norm `O(u^{0.81})`, `ρ = C √(J+1) log u` and
`δ = e^{-u^{0.005}}`. -/
theorem adaptBound_le (C : ℝ) (hC : 0 < C) : ∃ C' u₀ : ℝ, 0 < C' ∧ ∀ (u D r : ℝ) (J : ℕ), u₀ ≤ u →
    0 ≤ D → 0 ≤ r → (J : ℝ) ≤ C * u ^ (0.75 : ℝ) → D ^ 2 ≤ C * u ^ (0.816 : ℝ) →
    r ^ 2 ≤ C * u ^ (0.81 : ℝ) →
    adaptBound J D (C * Real.sqrt (J + 1) * Real.log u) r (Real.exp (-u ^ (0.005 : ℝ))) ≤
      Real.exp (C' * (1 + u ^ (0.816 : ℝ) + u ^ (0.75 : ℝ) * (Real.log u + u ^ (0.005 : ℝ)))) := by
  set K := 1000 * C ^ 2 * (C + 1) + 2 * C with hK
  set L := 2 + |Real.log C| with hL
  refine ⟨3 + C * L + 3 * K, Real.exp 1, by positivity, ?_⟩
  intro u D r J hu hD hr hJ hD2 hr2
  have hu1 : 1 ≤ u := (Real.one_le_exp zero_le_one).trans hu
  have hu0 : 0 < u := zero_lt_one.trans_le hu1
  have hlog : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 hu
  set U1 := u ^ (0.005 : ℝ) with hU1
  set U2 := u ^ (0.75 : ℝ) with hU2
  set U3 := u ^ (0.816 : ℝ) with hU3
  have h1 : 1 ≤ U1 := Real.one_le_rpow hu1 (by norm_num)
  have h2 : 1 ≤ U2 := Real.one_le_rpow hu1 (by norm_num)
  have h3 : 1 ≤ U3 := Real.one_le_rpow hu1 (by norm_num)
  set δ := Real.exp (-U1) with hδ
  have hδ1 : δ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set ρ := C * Real.sqrt (J + 1) * Real.log u with hρ
  have hbase : Real.sqrt (2 * Real.pi) * Real.sqrt J / (2 * δ) ≤
      Real.exp (L * (Real.log u + U1)) := by
    have hpi : Real.sqrt (2 * Real.pi) ≤ 4 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith [Real.pi_le_four]
    have hsJ : Real.sqrt J ≤ Real.exp ((Real.log C + 0.75 * Real.log u) / 2) := by
      have h : Real.exp (Real.log C + 0.75 * Real.log u) = C * U2 := by
        rw [Real.exp_add, Real.exp_log hC, hU2, Real.rpow_def_of_pos hu0, mul_comm (0.75 : ℝ)]
      rw [Real.exp_half, h]
      exact Real.sqrt_le_sqrt hJ
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    calc Real.sqrt (2 * Real.pi) * Real.sqrt J / (2 * δ)
        ≤ 4 * Real.exp ((Real.log C + 0.75 * Real.log u) / 2) / (2 * δ) := by
          gcongr
      _ = 2 * Real.exp ((Real.log C + 0.75 * Real.log u) / 2 + U1) := by
          rw [hδ, Real.exp_neg, Real.exp_add]
          field_simp
          ring
      _ ≤ Real.exp 1 * Real.exp ((Real.log C + 0.75 * Real.log u) / 2 + U1) := by gcongr
      _ ≤ Real.exp (L * (Real.log u + U1)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have hc := le_abs_self (Real.log C)
          have hc0 := abs_nonneg (Real.log C)
          have hcl : |Real.log C| ≤ |Real.log C| * Real.log u := le_mul_of_one_le_right hc0 hlog
          have hcU : 0 ≤ |Real.log C| * U1 := mul_nonneg hc0 (by linarith)
          rw [hL]
          nlinarith
  have hpow : (Real.sqrt (2 * Real.pi) * Real.sqrt J / (2 * δ)) ^ J ≤
      Real.exp (C * L * (U2 * (Real.log u + U1))) := by
    have hδ0 : 0 < δ := Real.exp_pos _
    refine (pow_le_pow_left₀ (by positivity) hbase J).trans ?_
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ L * (Real.log u + U1) := mul_nonneg (by positivity) (by linarith)
    calc (J : ℝ) * (L * (Real.log u + U1)) ≤ C * U2 * (L * (Real.log u + U1)) := by gcongr
      _ = _ := by ring
  have hρ2 : ρ ^ 2 ≤ 1000 * C ^ 2 * (C + 1) * U3 := by
    have hl : Real.log u ≤ u ^ (0.033 : ℝ) / 0.033 := Real.log_le_rpow_div hu0.le (by norm_num)
    have hl2 : Real.log u ^ 2 ≤ 1000 * u ^ (0.066 : ℝ) := by
      have h := pow_le_pow_left₀ (by linarith) hl 2
      have e : (u ^ (0.033 : ℝ)) ^ 2 = u ^ (0.066 : ℝ) := by
        rw [← Real.rpow_natCast (u ^ (0.033 : ℝ)), ← Real.rpow_mul hu0.le]
        norm_num
      rw [div_pow, e] at h
      have := Real.rpow_nonneg hu0.le (0.066 : ℝ)
      refine h.trans ?_
      rw [div_le_iff₀ (by norm_num)]
      nlinarith
    have hJ1 : (J : ℝ) + 1 ≤ (C + 1) * U2 := by nlinarith
    have he : U2 * u ^ (0.066 : ℝ) = U3 := by
      rw [hU2, hU3, ← Real.rpow_add hu0]
      norm_num
    calc ρ ^ 2 = C ^ 2 * ((J : ℝ) + 1) * Real.log u ^ 2 := by
          rw [hρ, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ C ^ 2 * ((C + 1) * U2) * (1000 * u ^ (0.066 : ℝ)) := by gcongr
      _ = 1000 * C ^ 2 * (C + 1) * U3 := by rw [← he]; ring
  have hr2' : r ^ 2 ≤ C * U3 :=
    hr2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)) hC.le)
  have hexp : (ρ + D + r + δ) ^ 2 / 2 + ρ * D + D ^ 2 / 2 ≤ 3 * K * U3 + 2 := by
    have hδ0 : 0 ≤ δ := (Real.exp_pos _).le
    have hδ2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ0 hδ1
    have hsum : (ρ + D + r + δ) ^ 2 ≤ 4 * (ρ ^ 2 + D ^ 2 + r ^ 2 + δ ^ 2) := by
      nlinarith [sq_nonneg (ρ - D), sq_nonneg (ρ - r), sq_nonneg (ρ - δ), sq_nonneg (D - r),
        sq_nonneg (D - δ), sq_nonneg (r - δ)]
    have hρD : ρ * D ≤ (ρ ^ 2 + D ^ 2) / 2 := by nlinarith [sq_nonneg (ρ - D)]
    have hK3 : ρ ^ 2 + D ^ 2 + r ^ 2 ≤ K * U3 := by
      rw [hK]
      linarith
    linarith [sq_nonneg ρ, sq_nonneg r, sq_nonneg D]
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  unfold adaptBound
  calc 2 * (Real.sqrt (2 * Real.pi) * Real.sqrt J / (2 * δ)) ^ J *
        Real.exp ((ρ + D + r + δ) ^ 2 / 2 + ρ * D + D ^ 2 / 2)
      ≤ Real.exp 1 * Real.exp (C * L * (U2 * (Real.log u + U1))) *
          Real.exp (3 * K * U3 + 2) := by
        have hδ0 : 0 < δ := Real.exp_pos _
        gcongr
    _ = Real.exp (1 + C * L * (U2 * (Real.log u + U1)) + (3 * K * U3 + 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp ((3 + C * L + 3 * K) * (1 + U3 + U2 * (Real.log u + U1))) := by
        refine Real.exp_le_exp.2 ?_
        have hK0 : 0 ≤ K := by positivity
        have hCL : 0 ≤ C * L := by positivity
        have hX : 0 ≤ U2 * (Real.log u + U1) := mul_nonneg (by linarith) (by linarith)
        nlinarith [mul_nonneg hCL (by linarith : (0 : ℝ) ≤ 1 + U3),
          mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ 1 + U2 * (Real.log u + U1))]

end AndersonEdge.Packet
