module

public import Anderson2D.Flow.Generator
public import Anderson2D.Flow.NoiseRows

/-!
# The spatial equation of the response

The drift error `ℛ = 𝓛ℒ + ℒΓ⁻¹ℒ` and the noise coefficients `d𝒩(j) = n_j ℒ` of the Markov
generator `ℒ` at a frozen state, their symmetry, zero row sums and weighted row bound (5.22), and
the bracket rates (5.23).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory

noncomputable section

namespace Anderson2D.Flow

variable {l : ℕ} [NeZero l]

/-- The drift error `ℛ = 𝓛ℒ + ℒΓ⁻¹ℒ` of (5.22) at the state `p`. -/
def stateRes (E γ : ℝ) (p : (Site l → ℝ) × ℝ) (a b : Site l) : ℝ :=
  (gen γ (fun p' => (((stateData E γ p').Lap a b : ℝ) : ℂ)) p).re +
    ((stateData E γ p).Lap * diagonal (fun x => 1 / (stateData E γ p).mass x) *
      (stateData E γ p).Lap) a b

/-- The noise coefficients `d𝒩(j) = n_j ℒ` of (5.22) at the state `p`. -/
def stateDN (E γ : ℝ) (p : (Site l → ℝ) × ℝ) (j a b : Site l) : ℝ :=
  (noiseCoef γ (fun p' => (((stateData E γ p').Lap a b : ℝ) : ℂ)) p j).re

open Filter Topology ComplexConjugate Anderson2D.Grid

/-- `g` has derivative `d₁` at `0`, and its derivative near `0` has derivative `d₂` at `0`. -/
local macro "Jet2 " g:term:max ppSpace d₁:term:max ppSpace d₂:term:max : term =>
  `(∃ g' : ℝ → _, (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt $g (g' t) t) ∧ g' 0 = $d₁ ∧
    HasDerivAt g' $d₂ 0)

/-! ### Jets along a line -/

section Jet

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]

/-- The two derivatives of a jet are the first and second derivatives at `0`. -/
private theorem spat_jet_deriv {g : ℝ → 𝕂} {d₁ d₂ : 𝕂} (h : Jet2 g d₁ d₂) :
    deriv g 0 = d₁ ∧ deriv (deriv g) 0 = d₂ := by
  obtain ⟨g', hev, h0, h2⟩ := h
  have he : deriv g =ᶠ[𝓝 0] g' := hev.mono fun t ht => ht.deriv
  refine ⟨by rw [he.eq_of_nhds, h0], ?_⟩
  rw [he.deriv_eq]
  exact h2.deriv

/-- A jet determines its two derivatives. -/
private theorem spat_jet_unique {g : ℝ → 𝕂} {d₁ d₂ e₁ e₂ : 𝕂} (h : Jet2 g d₁ d₂)
    (h' : Jet2 g e₁ e₂) : d₁ = e₁ ∧ d₂ = e₂ := by
  obtain ⟨a1, a2⟩ := spat_jet_deriv h
  obtain ⟨b1, b2⟩ := spat_jet_deriv h'
  exact ⟨a1.symm.trans b1, a2.symm.trans b2⟩

/-- The jet of a constant. -/
private theorem spat_jet_const (c : 𝕂) : Jet2 (fun _ : ℝ => c) 0 0 :=
  ⟨fun _ => 0, Eventually.of_forall fun _ => hasDerivAt_const _ _, rfl, hasDerivAt_const _ _⟩

/-- The jet of a sum. -/
private theorem spat_jet_add {f g : ℝ → 𝕂} {f₁ f₂ g₁ g₂ : 𝕂} (hf : Jet2 f f₁ f₂)
    (hg : Jet2 g g₁ g₂) : Jet2 (fun t => f t + g t) (f₁ + g₁) (f₂ + g₂) := by
  obtain ⟨f', hfe, hf0, hf2⟩ := hf
  obtain ⟨g', hge, hg0, hg2⟩ := hg
  refine ⟨fun t => f' t + g' t, ?_, by beta_reduce; rw [hf0, hg0], hf2.add hg2⟩
  filter_upwards [hfe, hge] with t h1 h2
  exact h1.add h2

/-- The jet of a finite sum. -/
private theorem spat_jet_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → 𝕂} {f₁ f₂ : ι → 𝕂}
    (hf : ∀ i, Jet2 (f i) (f₁ i) (f₂ i)) :
    Jet2 (fun t => ∑ i ∈ s, f i t) (s.sum f₁) (s.sum f₂) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using spat_jet_const (0 : 𝕂)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact spat_jet_add (hf i) ih

/-- The jet of a product. -/
private theorem spat_jet_mul {f g : ℝ → 𝕂} {f₁ f₂ g₁ g₂ : 𝕂} (hf : Jet2 f f₁ f₂)
    (hg : Jet2 g g₁ g₂) :
    Jet2 (fun t => f t * g t) (f₁ * g 0 + f 0 * g₁) (f₂ * g 0 + 2 * (f₁ * g₁) + f 0 * g₂) := by
  obtain ⟨f', hfe, hf0, hf2⟩ := hf
  obtain ⟨g', hge, hg0, hg2⟩ := hg
  have hfd : HasDerivAt f (f' 0) 0 := hfe.self_of_nhds
  have hgd : HasDerivAt g (g' 0) 0 := hge.self_of_nhds
  refine ⟨fun t => f' t * g t + f t * g' t, ?_, by beta_reduce; rw [hf0, hg0], ?_⟩
  · filter_upwards [hfe, hge] with t h1 h2
    exact h1.mul h2
  · have := (hf2.mul hgd).add (hfd.mul hg2)
    convert this using 1
    rw [hf0, hg0]
    ring

/-- The jet of a product, with the values at `0` named. -/
private theorem spat_jet_mul' {f g : ℝ → 𝕂} {f₀ g₀ f₁ f₂ g₁ g₂ : 𝕂} (hf : Jet2 f f₁ f₂)
    (hg : Jet2 g g₁ g₂) (hf0 : f 0 = f₀) (hg0 : g 0 = g₀) :
    Jet2 (fun t => f t * g t) (f₁ * g₀ + f₀ * g₁) (f₂ * g₀ + 2 * (f₁ * g₁) + f₀ * g₂) := by
  subst hf0 hg0
  exact spat_jet_mul hf hg

/-- Along a line, a `C²` function has the jet given by its first two directional derivatives. -/
private theorem spat_jet_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → 𝕂}
    {x : E} (hF : ContDiffAt ℝ 2 F x) (v : E) :
    Jet2 (fun t : ℝ => F (x + t • v)) (fderiv ℝ F x v) (iteratedFDeriv ℝ 2 F x (fun _ => v)) := by
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F y :=
    (hF.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hev' : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ F (x + t • v) := by
    have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
      have := (hline 0).continuousAt.tendsto
      simpa using this
    exact ht.eventually hev
  refine ⟨fun t => fderiv ℝ F (x + t • v) v, ?_, by simp, ?_⟩
  · filter_upwards [hev'] with t ht
    exact ht.hasFDerivAt.comp_hasDerivAt t (hline t)
  · have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
      (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h1 := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
    have h2 := h1.comp_hasDerivAt_of_eq 0 (hline 0) (by simp)
    rw [iteratedFDeriv_two_apply]
    convert h2 using 1
    all_goals first | rfl | simp

end Jet

/-- The derivative of the complex conjugate. -/
private theorem spat_hasDeriv_conj {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun t => conj (f t)) (conj f') t := by
  have := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
  exact this

/-- The jet of the complex conjugate. -/
private theorem spat_jet_conj {f : ℝ → ℂ} {f₁ f₂ : ℂ} (hf : Jet2 f f₁ f₂) :
    Jet2 (fun t => conj (f t)) (conj f₁) (conj f₂) := by
  obtain ⟨f', hfe, hf0, hf2⟩ := hf
  refine ⟨fun t => conj (f' t), ?_, by beta_reduce; rw [hf0], spat_hasDeriv_conj hf2⟩
  filter_upwards [hfe] with t h1
  exact spat_hasDeriv_conj h1

/-! ### Rules for the noise coefficients and the generator -/

omit [NeZero l] in
/-- Along `Z_j` from `p`, the state at `t = 0` is `p`. -/
private theorem spat_line0 (p : (Site l → ℝ) × ℝ) (v : Site l → ℝ) :
    (p.1 + (0 : ℝ) • v, p.2) = p := by
  simp

/-- A smooth function of the state is smooth in `Z` at fixed `s`. -/
private theorem spat_slice {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- The directional derivatives of a smooth function of the state, read off a jet along `Z_j`. -/
private theorem spat_jet_vals {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (j : Site l) {d₁ d₂ : ℂ}
    (h : Jet2 (fun t : ℝ => F (p.1 + t • Pi.single j (1 : ℝ), p.2)) d₁ d₂) :
    fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single j 1) = d₁ ∧
      iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 (fun _ => Pi.single j 1) = d₂ :=
  spat_jet_unique (spat_jet_line (spat_slice hF) _) h

/-- The derivative in `s` of a smooth function of the state. -/
private theorem spat_hasDeriv_s {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) :
    HasDerivAt (fun s => F (p.1, s)) (deriv (fun s => F (p.1, s)) p.2) p.2 :=
  ((hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
    (by norm_num)).hasDerivAt

/-- The product rule: `n_j(FG) = n_j F·G + F·n_j G` and
`𝓛(FG) = 𝓛F·G + F·𝓛G + ∑_j n_j F·n_j G`. -/
private theorem spat_mul_rule {γ : ℝ} (hγ : 0 < γ) {F G : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) :
    (∀ j, noiseCoef γ (fun p' => F p' * G p') p j =
      noiseCoef γ F p j * G p + F p * noiseCoef γ G p j) ∧
    gen γ (fun p' => F p' * G p') p =
      gen γ F p * G p + F p * gen γ G p + ∑ j, noiseCoef γ F p j * noiseCoef γ G p j := by
  have hFG : ContDiffAt ℝ 2 (fun p' => F p' * G p') p := hF.mul hG
  have hv := fun j => spat_jet_vals hFG j (spat_jet_mul'
    (spat_jet_line (spat_slice hF) (Pi.single j 1))
    (spat_jet_line (spat_slice hG) (Pi.single j 1)) (by rw [spat_line0]) (by rw [spat_line0]))
  have hs := (spat_hasDeriv_s hF).fun_mul (spat_hasDeriv_s hG)
  have hβ : 0 ≤ remVar γ p.2 := (mul_pos hγ (Real.exp_pos _)).le
  have hsq : (Real.sqrt (remVar γ p.2) : ℂ) * (Real.sqrt (remVar γ p.2) : ℂ) =
      (remVar γ p.2 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
  refine ⟨fun j => ?_, ?_⟩
  · simp only [noiseCoef]
    rw [(hv j).1]
    ring
  · simp only [gen, noiseCoef]
    rw [hs.deriv]
    simp only [fun j => (hv j).2, Prod.mk.eta]
    have e : ∑ j, (Real.sqrt (remVar γ p.2) : ℂ) *
        fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single j 1) *
        ((Real.sqrt (remVar γ p.2) : ℂ) * fderiv ℝ (fun Z => G (Z, p.2)) p.1 (Pi.single j 1)) =
        (remVar γ p.2 : ℂ) * ∑ j, fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single j 1) *
          fderiv ℝ (fun Z => G (Z, p.2)) p.1 (Pi.single j 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [← hsq]; ring
    rw [e, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      ← Finset.mul_sum]
    push_cast
    ring

/-- The sum rule for the noise coefficient and the generator. -/
private theorem spat_sum_rule {γ : ℝ} {ι : Type*} (s : Finset ι)
    {F : ι → (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ} (hF : ∀ i, ContDiffAt ℝ 2 (F i) p) :
    (∀ j, noiseCoef γ (fun p' => ∑ i ∈ s, F i p') p j = ∑ i ∈ s, noiseCoef γ (F i) p j) ∧
    gen γ (fun p' => ∑ i ∈ s, F i p') p = ∑ i ∈ s, gen γ (F i) p := by
  have hS : ContDiffAt ℝ 2 (fun p' => ∑ i ∈ s, F i p') p := ContDiffAt.sum fun i _ => hF i
  have hv := fun j => spat_jet_vals hS j (spat_jet_sum s fun i =>
    spat_jet_line (spat_slice (hF i)) (Pi.single j 1))
  have hs : HasDerivAt (fun s' => ∑ i ∈ s, F i (p.1, s'))
      (∑ i ∈ s, deriv (fun s' => F i (p.1, s')) p.2) p.2 :=
    HasDerivAt.fun_sum fun i _ => spat_hasDeriv_s (hF i)
  refine ⟨fun j => ?_, ?_⟩
  · simp only [noiseCoef]
    rw [(hv j).1, Finset.mul_sum]
  · simp only [gen]
    rw [hs.deriv]
    simp only [fun j => (hv j).2]
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- The noise coefficient and the generator of a constant vanish. -/
private theorem spat_const_rule (γ : ℝ) (c : ℂ) (p : (Site l → ℝ) × ℝ) :
    (∀ j, noiseCoef γ (fun _ => c) p j = 0) ∧ gen γ (fun _ => c) p = 0 := by
  refine ⟨fun j => by simp [noiseCoef], ?_⟩
  simp [gen, iteratedFDeriv_const_of_ne two_ne_zero]

/-- The noise coefficient and the generator depend only on the germ at the state. -/
private theorem spat_congr (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (h : F =ᶠ[𝓝 p] G) :
    (∀ j, noiseCoef γ F p j = noiseCoef γ G p j) ∧ gen γ F p = gen γ G p := by
  have hZ : (fun Z => F (Z, p.2)) =ᶠ[𝓝 p.1] fun Z => G (Z, p.2) := by
    have ht : Tendsto (fun Z : Site l → ℝ => (Z, p.2)) (𝓝 p.1) (𝓝 p) := by
      have := (continuous_id.prodMk (continuous_const (y := p.2))).continuousAt
        (x := p.1)
      simpa using this.tendsto
    exact ht.eventually h
  have hs : (fun s => F (p.1, s)) =ᶠ[𝓝 p.2] fun s => G (p.1, s) := by
    have ht : Tendsto (fun s : ℝ => (p.1, s)) (𝓝 p.2) (𝓝 p) := by
      have := ((continuous_const (y := p.1)).prodMk continuous_id).continuousAt (x := p.2)
      simpa using this.tendsto
    exact ht.eventually h
  refine ⟨fun j => by simp only [noiseCoef, hZ.fderiv_eq], ?_⟩
  simp only [gen, hs.deriv_eq, (hZ.iteratedFDeriv ℝ 2).eq_of_nhds]

/-- The noise coefficient and the generator commute with complex conjugation. -/
private theorem spat_conj_rule (γ : ℝ) {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) :
    (∀ j, noiseCoef γ (fun p' => conj (F p')) p j = conj (noiseCoef γ F p j)) ∧
    gen γ (fun p' => conj (F p')) p = conj (gen γ F p) := by
  have hc : ContDiffAt ℝ 2 (fun p' => conj (F p')) p :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp p hF
  have hv := fun j => spat_jet_vals hc j (spat_jet_conj (spat_jet_line (spat_slice hF)
    (Pi.single j 1)))
  have hs : HasDerivAt (fun s => conj (F (p.1, s))) (conj (deriv (fun s => F (p.1, s)) p.2))
      p.2 := spat_hasDeriv_conj (spat_hasDeriv_s hF)
  refine ⟨fun j => ?_, ?_⟩
  · simp only [noiseCoef, (hv j).1, map_mul, Complex.conj_ofReal]
  · simp only [gen, hs.deriv, fun j => (hv j).2, map_add, map_mul, map_sum, Complex.conj_ofReal]

/-! ### The frozen state as a function of the state -/

/-- The hopping matrix is symmetric. -/
private theorem spat_hopping_transpose : (hopping l)ᵀ = hopping l := by
  ext x y
  have h₁ : ∀ e : Site l, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site l, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [transpose_apply, hopping, Matrix.of_apply, h₁, h₂]
  ring

/-- The hopping matrix is Hermitian. -/
private theorem spat_hopping_herm : (hopping l).IsHermitian := by
  refine Matrix.IsHermitian.ext fun x y => ?_
  have h₁ : ∀ e : Site l, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site l, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [hopping, Matrix.of_apply, star_add, apply_ite star, star_one, star_zero, h₁, h₂]
  ring

/-- `A + diag Z` is Hermitian. -/
private theorem spat_herm (Z : Site l → ℝ) : (respHam Z).IsHermitian :=
  spat_hopping_herm.add
    (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

/-- `A + diag Z` has real entries. -/
private theorem spat_real (Z : Site l → ℝ) : ∀ x z, (respHam Z x z).im = 0 := by
  intro x z
  rw [respHam, Matrix.add_apply, Complex.add_im]
  have h1 : (hopping l x z).im = 0 := by
    simp only [hopping, Matrix.of_apply]
    split_ifs <;> simp
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [h1, h2, add_zero]

/-- At a state of `𝒰` the root field is a gapped positive root. -/
private theorem spat_root {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) :
    IsPositiveRoot (respHam p.1) E (remVar γ p.2) (rootField E γ p) ∧
      ∃ q, 0 ≤ q ∧ q < 1 ∧ AnalyticGap (analyticQ (stateG E γ p) (remVar γ p.2)) q := by
  obtain ⟨ν, q, hν⟩ := hp
  have he := (rootField_eq hν hγ).2
  refine ⟨he ▸ hν.1, q, hν.2.1, hν.2.2.1, ?_⟩
  unfold stateG
  rw [he]
  exact hν.2.2.2

/-- The pencil of a state is the hopping part plus a diagonal. -/
private theorem spat_pencil (Z : Site l → ℝ) (E β : ℝ) (ν : Site l → ℂ) :
    fieldPencil (respHam Z) E β ν = (hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((Z x : ℝ) : ℂ) - (β : ℂ) * ν x) := by
  ext x z
  by_cases h : x = z
  · subst h
    simp [fieldPencil, respHam]
    ring
  · simp [fieldPencil, respHam, h, one_apply_ne h]

/-- The resolvent of a state through the pencil. -/
private theorem spat_stateG (E γ : ℝ) (p : (Site l → ℝ) × ℝ) :
    stateG E γ p = ((hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((p.1 x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * rootField E γ p x))⁻¹ := by
  rw [stateG, spat_pencil]

/-- The resolvent of every state is symmetric. -/
private theorem spat_G_symm (E γ : ℝ) (p : (Site l → ℝ) × ℝ) (a b : Site l) :
    stateG E γ p b a = stateG E γ p a b := by
  rw [spat_stateG]
  set M := (hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((p.1 x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * rootField E γ p x) with hM
  have hT : Mᵀ = M := by
    rw [hM, transpose_add, transpose_sub, transpose_smul, transpose_one, diagonal_transpose,
      spat_hopping_transpose]
  have h := congrFun (congrFun (transpose_nonsing_inv M) a) b
  rw [hT, transpose_apply] at h
  exact h

/-- The matrix `C` of every state is symmetric. -/
private theorem spat_C_symm (E γ : ℝ) (p : (Site l → ℝ) × ℝ) (a b : Site l) :
    (stateData E γ p).C b a = (stateData E γ p).C a b := by
  simp only [RespData.C, of_apply]
  have h : (stateData E γ p).G b a = (stateData E γ p).G a b := spat_G_symm E γ p a b
  rw [h]
  ring

/-- The generator `ℒ` of every state is symmetric. -/
private theorem spat_Lap_symm (E γ : ℝ) (p : (Site l → ℝ) × ℝ) (a b : Site l) :
    (stateData E γ p).Lap b a = (stateData E γ p).Lap a b := by
  simp only [RespData.Lap, Matrix.sub_apply, diagonal_apply, of_apply, RespData.T0,
    spat_C_symm E γ p a b]
  by_cases h : a = b
  · subst h
    rfl
  · simp [h, Ne.symm h]

/-- The data of a state of `𝒰` satisfy the hypotheses of the frozen-state lemmas. -/
private theorem spat_data {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) :
    0 < (stateData E γ p).m ∧ 0 < (stateData E γ p).β ∧
      IsPositiveRoot (respHam p.1) E (stateData E γ p).β (stateData E γ p).ν ∧
      (stateData E γ p).G =
        (fieldPencil (respHam p.1) E (stateData E γ p).β (stateData E γ p).ν)⁻¹ ∧
      ∃ q, 0 ≤ q ∧ q < 1 ∧
        AnalyticGap (analyticQ (stateData E γ p).G (stateData E γ p).β) q :=
  ⟨one_div_pos.mpr hγ, mul_pos hγ (Real.exp_pos _), (spat_root hγ hp).1, rfl,
    (spat_root hγ hp).2⟩

/-- On `𝒰` the rows of `ℒ` sum to zero. -/
private theorem spat_Lap_rowsum {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (a : Site l) : ∑ b, (stateData E γ p).Lap a b = 0 := by
  obtain ⟨hm, hβ, hν, hG, q, hq0, hq1, hgap⟩ := spat_data hγ hp
  obtain ⟨-, -, -, -, -, hsum, hmass, -⟩ :=
    resp_markov (spat_herm p.1) (spat_real p.1) _ hm hβ hν hG ⟨hq0, hq1⟩ hgap
  set d := stateData E γ p
  have ha := (hmass a).1.ne'
  have e : ∀ b, d.mass b * d.D a b = d.T0 a b / d.mass a := fun b => by
    have hb := (hmass b).1.ne'
    simp only [RespData.D, RespData.T0]
    field_simp
  have h1 : ∑ b, d.T0 a b = d.mass a := by
    have := hsum a
    simp only [e, ← Finset.sum_div] at this
    rw [div_eq_one_iff_eq ha] at this
    exact this
  simp only [RespData.Lap, Matrix.sub_apply, diagonal_apply, of_apply, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, h1, sub_self]

/-! ### Smoothness at a state of `𝒰` -/

section InverseSmooth

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The entries of the resolvent are smooth at a state of `𝒰`. -/
private theorem spat_stateG_smooth {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (a b : Site l) :
    ContDiffAt ℝ 2 (fun p' => stateG E γ p' a b) p := by
  set D : (Site l → ℂ) →L[ℝ] Matrix (Site l) (Site l) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Site l) ℝ ℂ)
  set A := hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)
  set w : (Site l → ℝ) × ℝ → Site l → ℂ := fun p' x => ((p'.1 x : ℝ) : ℂ) -
    (remVar γ p'.2 : ℂ) * rootField E γ p' x with hw
  obtain ⟨ho, hs, -⟩ := rootField_smooth (l := l) E γ hγ
  have hν : ContDiffAt ℝ 2 (rootField E γ) p :=
    (hs.contDiffAt (ho.mem_nhds hp)).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hwc : ContDiffAt ℝ 2 w p := by
    refine contDiffAt_pi' fun x => ?_
    have h0 : ContDiff ℝ 2 (fun p' : (Site l → ℝ) × ℝ => p'.1 x) := by fun_prop
    have h1 : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((p'.1 x : ℝ) : ℂ)) p :=
      (Complex.ofRealCLM.contDiff.comp h0).contDiffAt
    have h2 : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p :=
      (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))).contDiffAt
    exact h1.sub (h2.mul (contDiffAt_pi.1 hν x))
  have hK : ContDiffAt ℝ 2 (fun p' => A + D (w p')) p :=
    contDiffAt_const.add (D.contDiff.contDiffAt.comp p hwc)
  have hU : IsUnit (A + D (w p)) := by
    have := (spat_root hγ hp).1.1
    rw [spat_pencil] at this
    exact (Matrix.isUnit_iff_isUnit_det _).mpr this
  have hinv : ContDiffAt ℝ 2 Ring.inverse (A + D (w p)) := by
    have := contDiffAt_ringInverse ℝ (n := 2) hU.unit
    rwa [hU.unit_spec] at this
  have hc :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)).contDiff.contDiffAt.comp
      p (hinv.comp p hK)
  have hfun : (fun p' => stateG E γ p' a b) =
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)) ∘
        (Ring.inverse ∘ fun p' => A + D (w p')) := by
    funext p'
    simp [D, w, A, spat_stateG, nonsing_inv_eq_ringInverse]
  rw [hfun]
  exact hc

end InverseSmooth

/-- Near a positive point the square root is `exp (log x / 2)`. -/
private theorem spat_sqrt_eq {x : ℝ} (hx : 0 < x) : Real.sqrt x = Real.exp (Real.log x / 2) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  ring_nf

/-- The square root is smooth at a positive point. -/
private theorem spat_sqrt_smooth {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 2 Real.sqrt x := by
  have h : ContDiffAt ℝ 2 (fun y => Real.exp (Real.log y / 2)) x :=
    Real.contDiff_exp.contDiffAt.comp x ((Real.contDiffAt_log.2 hx.ne').div_const 2)
  exact h.congr_of_eventuallyEq ((lt_mem_nhds hx).mono fun y hy => spat_sqrt_eq hy)

/-- `y_a` is smooth at a state of `𝒰`. -/
private theorem spat_y_smooth {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (a : Site l) :
    ContDiffAt ℝ 2 (fun p' => (rootField E γ p' a).im) p := by
  obtain ⟨ho, hs, -⟩ := rootField_smooth (l := l) E γ hγ
  have h : ContDiffAt ℝ 2 (fun p' => rootField E γ p' a) p :=
    (contDiffAt_pi.1 (hs.contDiffAt (ho.mem_nhds hp)) a).of_le
      (by exact WithTop.coe_le_coe.mpr le_top)
  exact Complex.imCLM.contDiff.contDiffAt.comp p h

/-- The entries of `C` are smooth at a state of `𝒰`. -/
private theorem spat_C_smooth {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (a b : Site l) :
    ContDiffAt ℝ 2 (fun p' => (stateData E γ p').C a b) p := by
  have hy : ∀ x, 0 < (rootField E γ p x).im := (spat_root hγ hp).1.2.2
  have hBs : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p :=
    (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))).contDiffAt
  have hSs : ∀ x, ContDiffAt ℝ 2 (fun p' => ((Real.sqrt (rootField E γ p' x).im : ℝ) : ℂ)) p :=
    fun x => Complex.ofRealCLM.contDiff.contDiffAt.comp p
      ((spat_sqrt_smooth (hy x)).comp p (spat_y_smooth hγ hp x))
  exact ((hBs.mul (hSs a)).mul (spat_stateG_smooth hγ hp a b)).mul (hSs b)

/-- The entries of `ℒ` are smooth at a state of `𝒰`. -/
private theorem spat_Lap_smooth {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (a b : Site l) :
    ContDiffAt ℝ 2 (fun p' => (((stateData E γ p').Lap a b : ℝ) : ℂ)) p := by
  have hfun : (fun p' => (stateData E γ p').Lap a b) = fun p' =>
      (if a = b then remVar γ p'.2 / (1 / γ) * (rootField E γ p' a).im ^ 2 else 0) -
        ‖(stateData E γ p').C a b‖ ^ 2 / (1 / γ) := by
    funext p'
    simp only [RespData.Lap, Matrix.sub_apply, diagonal_apply, of_apply, RespData.T0]
    split_ifs with h
    · subst h
      rfl
    · rfl
  have hr : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => remVar γ p'.2 / (1 / γ)) p :=
    ((contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg)).div_const _).contDiffAt
  have hN : ContDiffAt ℝ 2 (fun p' => ‖(stateData E γ p').C a b‖ ^ 2 / (1 / γ)) p := by
    have hC := spat_C_smooth hγ hp a b
    have h0 : ContDiffAt ℝ 2 (fun p' => ((stateData E γ p').C a b *
        conj ((stateData E γ p').C a b)).re) p :=
      Complex.reCLM.contDiff.contDiffAt.comp p
        (hC.mul (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp p hC))
    have he : (fun p' => ((stateData E γ p').C a b * conj ((stateData E γ p').C a b)).re) =
        fun p' => ‖(stateData E γ p').C a b‖ ^ 2 := funext fun p' => by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact (he ▸ h0).div_const _
  have hR : ContDiffAt ℝ 2 (fun p' => (stateData E γ p').Lap a b) p := by
    rw [hfun]
    split_ifs
    · exact (hr.mul ((spat_y_smooth hγ hp a).pow 2)).sub hN
    · exact contDiffAt_const.sub hN
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp p hR

/-! ### Symmetry and zero row sums -/

/-- The rule for a constant multiple. -/
private theorem spat_smul_rule {γ : ℝ} (hγ : 0 < γ) (c : ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    (∀ j, noiseCoef γ (fun p' => c * F p') p j = c * noiseCoef γ F p j) ∧
    gen γ (fun p' => c * F p') p = c * gen γ F p := by
  have h := spat_mul_rule hγ (contDiffAt_const (c := c)) hF
  have h0 := spat_const_rule γ c p
  refine ⟨fun j => ?_, ?_⟩
  · rw [h.1 j, h0.1 j]
    ring
  · rw [h.2, h0.2]
    simp [h0.1]

/-- The rule for `|F|² = F F̄`. -/
private theorem spat_normSq_rule {γ : ℝ} (hγ : 0 < γ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    (∀ j, noiseCoef γ (fun p' => F p' * conj (F p')) p j =
      noiseCoef γ F p j * conj (F p) + F p * conj (noiseCoef γ F p j)) ∧
    gen γ (fun p' => F p' * conj (F p')) p =
      gen γ F p * conj (F p) + F p * conj (gen γ F p) +
        ∑ j, noiseCoef γ F p j * conj (noiseCoef γ F p j) := by
  have hc : ContDiffAt ℝ 2 (fun p' => conj (F p')) p :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp p hF
  have h := spat_mul_rule hγ hF hc
  have hk := spat_conj_rule γ hF
  refine ⟨fun j => by rw [h.1 j, hk.1 j], ?_⟩
  rw [h.2, hk.2]
  simp only [hk.1]

/-- `ℛ` is symmetric. -/
private theorem spat_Res_symm (E γ : ℝ) (p : (Site l → ℝ) × ℝ) (a b : Site l) :
    stateRes E γ p a b = stateRes E γ p b a := by
  have hf : (fun p' => (((stateData E γ p').Lap a b : ℝ) : ℂ)) =
      fun p' => (((stateData E γ p').Lap b a : ℝ) : ℂ) :=
    funext fun p' => by rw [spat_Lap_symm]
  have hL : (stateData E γ p).Lapᵀ = (stateData E γ p).Lap := by
    ext x z
    rw [transpose_apply, spat_Lap_symm]
  have hM : ((stateData E γ p).Lap * diagonal (fun x => 1 / (stateData E γ p).mass x) *
      (stateData E γ p).Lap)ᵀ = (stateData E γ p).Lap *
        diagonal (fun x => 1 / (stateData E γ p).mass x) * (stateData E γ p).Lap := by
    rw [transpose_mul, transpose_mul, hL, diagonal_transpose, Matrix.mul_assoc]
  have h2 := congrFun (congrFun hM b) a
  rw [transpose_apply] at h2
  rw [stateRes, stateRes, hf, h2]

/-- `d𝒩` is symmetric. -/
private theorem spat_DN_symm (E γ : ℝ) (p : (Site l → ℝ) × ℝ) (j a b : Site l) :
    stateDN E γ p j a b = stateDN E γ p j b a := by
  have hf : (fun p' => (((stateData E γ p').Lap a b : ℝ) : ℂ)) =
      fun p' => (((stateData E γ p').Lap b a : ℝ) : ℂ) :=
    funext fun p' => by rw [spat_Lap_symm]
  rw [stateDN, stateDN, hf]

/-- Near a state of `𝒰` the rows of `ℒ` sum to zero. -/
private theorem spat_rowsum_ev {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (a : Site l) :
    (fun p' => ∑ b, (((stateData E γ p').Lap a b : ℝ) : ℂ)) =ᶠ[𝓝 p] fun _ => 0 := by
  have ho := (rootField_smooth (l := l) E γ hγ).1
  filter_upwards [ho.mem_nhds hp] with p' hp'
  rw [← Complex.ofReal_sum, spat_Lap_rowsum hγ hp' a, Complex.ofReal_zero]

/-- `d𝒩` has zero row sums. -/
private theorem spat_DN_rowsum {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (j a : Site l) : ∑ b, stateDN E γ p j a b = 0 := by
  have hs := (spat_sum_rule (γ := γ) Finset.univ fun b => spat_Lap_smooth hγ hp a b).1 j
  have hc := (spat_congr γ (spat_rowsum_ev hγ hp a)).1 j
  have h0 := (spat_const_rule γ (0 : ℂ) p).1 j
  simp only [stateDN, ← Complex.re_sum]
  rw [← hs, hc, h0, Complex.zero_re]

/-- `ℛ` has zero row sums. -/
private theorem spat_Res_rowsum {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (a : Site l) : ∑ b, stateRes E γ p a b = 0 := by
  have hs := (spat_sum_rule (γ := γ) Finset.univ fun b => spat_Lap_smooth hγ hp a b).2
  have hc := (spat_congr γ (spat_rowsum_ev hγ hp a)).2
  have h0 := (spat_const_rule γ (0 : ℂ) p).2
  have hM : ∑ b, ((stateData E γ p).Lap * diagonal (fun x => 1 / (stateData E γ p).mass x) *
      (stateData E γ p).Lap) a b = 0 := by
    simp only [Matrix.mul_apply (M := (stateData E γ p).Lap *
      diagonal (fun x => 1 / (stateData E γ p).mass x))]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, spat_Lap_rowsum hγ hp, mul_zero, Finset.sum_const_zero]
  simp only [stateRes, Finset.sum_add_distrib, ← Complex.re_sum]
  rw [← hs, hc, h0, Complex.zero_re, hM, add_zero]

/-! ### The entries of `d𝒩` and `ℛ` off the diagonal -/

/-- Off the diagonal, `ℒ_ab = −γ |C_ab|²` as a function of the state. -/
private theorem spat_Lap_off (E γ : ℝ) {a b : Site l} (hab : a ≠ b) :
    (fun p' => (((stateData E γ p').Lap a b : ℝ) : ℂ)) = fun p' =>
      -(γ : ℂ) * ((stateData E γ p').C a b * conj ((stateData E γ p').C a b)) := by
  funext p'
  rw [Complex.mul_conj']
  simp only [RespData.Lap, Matrix.sub_apply, diagonal_apply_ne _ hab, of_apply, RespData.T0,
    stateData]
  push_cast
  rw [show ∀ x : ℂ, x / (1 / (γ : ℂ)) = x * γ from fun x => by rw [one_div, div_inv_eq_mul]]
  ring

/-- (5.24), first line, off the diagonal:
`d𝒩(j)_ab = −γ(2 Re(C̄_ab N(j)_ab) + (r_a + r_b)|C_ab|²)`. -/
private theorem spat_DN_off {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (j : Site l) {a b : Site l} (hab : a ≠ b) :
    stateDN E γ p j a b = -γ * (2 * (conj ((stateData E γ p).C a b) *
      (stateData E γ p).Nxi j a b).re + (((stateData E γ p).u j a).im +
        ((stateData E γ p).u j b).im) * ‖(stateData E γ p).C a b‖ ^ 2) := by
  have hC := spat_C_smooth hγ hp a b
  have hq := spat_normSq_rule hγ hC
  have hCC : ContDiffAt ℝ 2 (fun p' => (stateData E γ p').C a b *
      conj ((stateData E γ p').C a b)) p :=
    hC.mul (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp p hC)
  have hk := spat_smul_rule hγ (-(γ : ℂ)) hCC
  rw [stateDN, spat_Lap_off E γ hab, hk.1 j, hq.1 j, (C_response hγ hp j a b).1]
  set c := (stateData E γ p).C a b
  set N := (stateData E γ p).Nxi j a b
  set t := ((stateData E γ p).u j a).im + ((stateData E γ p).u j b).im
  have hc : ‖c‖ ^ 2 = c.re * c.re + c.im * c.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, hc]
  ring

/-- The entry `(T⁰Γ⁻¹T⁰)_ab = γ ∑_j |N⁰(j)_ab|²`. -/
private theorem spat_TWT (d : RespData l) (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    (a b : Site l) :
    ∑ x, d.T0 a x * (1 / d.mass x) * d.T0 x b = (1 / d.m) * ∑ j, ‖d.N0 j a b‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : d.N0 j a b = -(d.C a j * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) * d.C j b) := by
    rw [RespData.N0, Matrix.neg_apply, Matrix.mul_apply, Finset.sum_eq_single j]
    · simp [RespData.Zdir, Matrix.mul_diagonal]
    · intro x _ hx
      simp [RespData.Zdir, Matrix.mul_diagonal, hx]
    · simp
  have hj := (hmass j).ne'
  have hm0 := hm.ne'
  rw [e, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, div_pow, one_pow, Real.sq_sqrt (mul_pos hm (hmass j)).le, RespData.T0, RespData.T0]
  field_simp

/-- (5.24), second line, off the diagonal:
`ℛ_ab = −γ(2 Re(C̄_ab Y_ab) + ∑_j (|n_j C_ab|² − |N⁰(j)_ab|²))`, `Y = 𝓛C + C`. -/
private theorem spat_Res_off {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) {a b : Site l} (hab : a ≠ b) :
    stateRes E γ p a b = -γ * (2 * (conj ((stateData E γ p).C a b) *
      (gen γ (fun p' => (stateData E γ p').C a b) p + (stateData E γ p).C a b)).re +
      ∑ j, (‖noiseCoef γ (fun p' => (stateData E γ p').C a b) p j‖ ^ 2 -
        ‖(stateData E γ p).N0 j a b‖ ^ 2)) := by
  obtain ⟨hm, hβ, hν, hG, q, hq0, hq1, hgap⟩ := spat_data hγ hp
  obtain ⟨-, -, -, -, -, -, hmass', -⟩ :=
    resp_markov (spat_herm p.1) (spat_real p.1) _ hm hβ hν hG ⟨hq0, hq1⟩ hgap
  have hmass : ∀ x, 0 < (stateData E γ p).mass x := fun x => (hmass' x).1
  have hC := spat_C_smooth hγ hp a b
  have hq := spat_normSq_rule hγ hC
  have hCC : ContDiffAt ℝ 2 (fun p' => (stateData E γ p').C a b *
      conj ((stateData E γ p').C a b)) p :=
    hC.mul (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp p hC)
  have hk := spat_smul_rule hγ (-(γ : ℂ)) hCC
  set d := stateData E γ p with hd
  -- the projection `ℒΓ⁻¹ℒ`
  have hDW : diagonal d.mass * diagonal (fun x => 1 / d.mass x) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun x => by field_simp [(hmass x).ne'])
  have hWD : diagonal (fun x => 1 / d.mass x) * diagonal d.mass = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun x => by field_simp [(hmass x).ne'])
  have hLWL : d.Lap * diagonal (fun x => 1 / d.mass x) * d.Lap = diagonal d.mass - of d.T0 -
      of d.T0 + of d.T0 * diagonal (fun x => 1 / d.mass x) * of d.T0 := by
    simp only [RespData.Lap]
    calc (diagonal d.mass - of d.T0) * diagonal (fun x => 1 / d.mass x) *
          (diagonal d.mass - of d.T0)
        = diagonal d.mass * diagonal (fun x => 1 / d.mass x) * diagonal d.mass -
          diagonal d.mass * diagonal (fun x => 1 / d.mass x) * of d.T0 -
          of d.T0 * (diagonal (fun x => 1 / d.mass x) * diagonal d.mass) +
          of d.T0 * diagonal (fun x => 1 / d.mass x) * of d.T0 := by noncomm_ring
      _ = _ := by rw [hDW, hWD, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  have hLab : (d.Lap * diagonal (fun x => 1 / d.mass x) * d.Lap) a b =
      -2 * (1 / d.m * ‖d.C a b‖ ^ 2) + 1 / d.m * ∑ j, ‖d.N0 j a b‖ ^ 2 := by
    rw [hLWL, Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply, diagonal_apply_ne _ hab,
      Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, of_apply]
    rw [spat_TWT d hm hmass a b, RespData.T0]
    ring
  have hmγ : 1 / d.m = γ := by
    rw [hd]
    simp only [stateData]
    field_simp
  rw [stateRes, spat_Lap_off E γ hab, hk.2, hq.2, ← hd, hLab, hmγ]
  set c := d.C a b
  set g := gen γ (fun p' => (stateData E γ p').C a b) p
  have hn : ∀ z : ℂ, (z * conj z).re = ‖z‖ ^ 2 := fun z => by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hc : ‖c‖ ^ 2 = c.re * c.re + c.im * c.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
    Complex.neg_im, Complex.ofReal_im, Complex.re_sum, Complex.mul_im, Complex.add_im]
  simp only [← Complex.mul_re, hn, Finset.sum_sub_distrib]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, hc]
  ring

/-! ### Finite-sum inequalities -/

/-- Cauchy–Schwarz for complex vectors. -/
private theorem spat_cs {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ‖∑ a, u a * v a‖ ≤ Real.sqrt (∑ a, ‖u a‖ ^ 2) * Real.sqrt (∑ a, ‖v a‖ ^ 2) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- The entrywise conjugate of a contraction is a contraction. -/
private theorem spat_conj_op {C : Matrix (Site l) (Site l) ℂ} (hC1 : OpNormLe C 1)
    (w : Site l → ℂ) : ∑ a, ‖∑ b, conj (C a b) * w b‖ ^ 2 ≤ ∑ b, ‖w b‖ ^ 2 := by
  have h := hC1 (fun b => conj (w b))
  simp only [one_pow, one_mul, Complex.norm_conj] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) h
  rw [← Complex.norm_conj, map_sum]
  simp [mulVec, dotProduct]

/-- The two-test bound behind (5.25): for `‖C‖ ≤ 1` symmetric with `|(CC*)_xa| ≤ |C_xa|`,
`|∑_{ab}(f_a − f_b)(g_a − g_b) C̄_ab C_ax C_xb| ≤ 4 (∑_a |f_a − f_x|²|C_xa|²)^{1/2}
(∑_a |g_a − g_x|²|C_xa|²)^{1/2}`. -/
private theorem spat_W_bound {C : Matrix (Site l) (Site l) ℂ} (hsym : ∀ a b, C b a = C a b)
    (hC1 : OpNormLe C 1) (hCC : ∀ x a, ‖∑ b, C x b * conj (C a b)‖ ≤ ‖C x a‖)
    (f g : Site l → ℂ) (x : Site l) :
    ‖∑ a, ∑ b, (f a - f b) * (g a - g b) * (conj (C a b) * C a x * C x b)‖ ≤
      4 * (Real.sqrt (∑ a, ‖f a - f x‖ ^ 2 * ‖C x a‖ ^ 2) *
        Real.sqrt (∑ a, ‖g a - g x‖ ^ 2 * ‖C x a‖ ^ 2)) := by
  set φ : Site l → ℂ := fun a => f a - f x with hφ
  set ψ : Site l → ℂ := fun a => g a - g x with hψ
  set A := Real.sqrt (∑ a, ‖f a - f x‖ ^ 2 * ‖C x a‖ ^ 2) with hA
  set B := Real.sqrt (∑ a, ‖g a - g x‖ ^ 2 * ‖C x a‖ ^ 2) with hB
  have hA' : A = Real.sqrt (∑ a, ‖φ a * C x a‖ ^ 2) := by
    simp only [hA, hφ, norm_mul, mul_pow]
  have hB' : B = Real.sqrt (∑ a, ‖ψ a * C x a‖ ^ 2) := by
    simp only [hB, hψ, norm_mul, mul_pow]
  have hsplit : ∑ a, ∑ b, (f a - f b) * (g a - g b) * (conj (C a b) * C a x * C x b) =
      (∑ a, φ a * ψ a * C x a * (∑ b, C x b * conj (C a b))) -
      (∑ a, (φ a * C x a) * ∑ b, conj (C a b) * (ψ b * C x b)) -
      (∑ a, (ψ a * C x a) * ∑ b, conj (C a b) * (φ b * C x b)) +
      ∑ b, φ b * ψ b * C x b * (∑ a, C x a * conj (C b a)) := by
    have e : ∀ a b, (f a - f b) * (g a - g b) * (conj (C a b) * C a x * C x b) =
        φ a * ψ a * C x a * (C x b * conj (C a b)) -
        (φ a * C x a) * (conj (C a b) * (ψ b * C x b)) -
        (ψ a * C x a) * (conj (C a b) * (φ b * C x b)) +
        φ b * ψ b * C x b * (C x a * conj (C b a)) := fun a b => by
      rw [hsym x a, hsym a b, hφ, hψ]
      ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun a b => φ b * ψ b * C x b * (C x a * conj (C b a)))]
  have hdiag : ∀ (u v : Site l → ℂ), ‖∑ a, u a * v a * C x a * (∑ b, C x b * conj (C a b))‖ ≤
      Real.sqrt (∑ a, ‖u a * C x a‖ ^ 2) * Real.sqrt (∑ a, ‖v a * C x a‖ ^ 2) := fun u v => by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun a _ => ?_) (Real.sum_mul_le_sqrt_mul_sqrt _
      (fun a => ‖u a * C x a‖) fun a => ‖v a * C x a‖)
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
    have h1 := hCC x a
    have h2 : 0 ≤ ‖u a‖ * ‖v a‖ * ‖C x a‖ := by positivity
    calc ‖u a‖ * ‖v a‖ * ‖C x a‖ * ‖∑ b, C x b * conj (C a b)‖
        ≤ ‖u a‖ * ‖v a‖ * ‖C x a‖ * ‖C x a‖ := mul_le_mul_of_nonneg_left h1 h2
      _ = _ := by ring
  have hoff : ∀ (u v : Site l → ℂ), ‖∑ a, (u a * C x a) * ∑ b, conj (C a b) * (v b * C x b)‖ ≤
      Real.sqrt (∑ a, ‖u a * C x a‖ ^ 2) * Real.sqrt (∑ a, ‖v a * C x a‖ ^ 2) := fun u v => by
    refine (spat_cs _ _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    exact Real.sqrt_le_sqrt (spat_conj_op hC1 _)
  have h4 : ‖∑ b, φ b * ψ b * C x b * (∑ a, C x a * conj (C b a))‖ ≤ A * B := by
    rw [hA', hB']
    exact hdiag φ ψ
  rw [hsplit]
  have h1 := hdiag φ ψ
  have h2 := hoff φ ψ
  have h3 := hoff ψ φ
  rw [← hA', ← hB'] at h1 h2
  rw [← hA', ← hB', mul_comm B A] at h3
  calc _ ≤ ‖∑ a, φ a * ψ a * C x a * (∑ b, C x b * conj (C a b))‖ +
        ‖∑ a, (φ a * C x a) * ∑ b, conj (C a b) * (ψ b * C x b)‖ +
        ‖∑ a, (ψ a * C x a) * ∑ b, conj (C a b) * (φ b * C x b)‖ +
        ‖∑ b, φ b * ψ b * C x b * (∑ a, C x a * conj (C b a))‖ := by
          refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
          refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
          exact norm_sub_le _ _
    _ ≤ A * B + A * B + A * B + A * B := by gcongr
    _ = 4 * (A * B) := by ring

/-- `|∑_b (f_x − f_b)(g_x − g_b)|C_xb|²|
≤ (∑_b |f_b − f_x|²|C_xb|²)^{1/2}(∑_b |g_b − g_x|²|C_xb|²)^{1/2}`. -/
private theorem spat_S_bound (C : Matrix (Site l) (Site l) ℂ) (f g : Site l → ℂ) (x : Site l) :
    ‖∑ b, (f x - f b) * (g x - g b) * ((‖C x b‖ ^ 2 : ℝ) : ℂ)‖ ≤
      Real.sqrt (∑ a, ‖f a - f x‖ ^ 2 * ‖C x a‖ ^ 2) *
        Real.sqrt (∑ a, ‖g a - g x‖ ^ 2 * ‖C x a‖ ^ 2) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun b => ‖f b - f x‖ * ‖C x b‖) fun b => ‖g b - g x‖ * ‖C x b‖
  simp only [mul_pow] at hcs
  refine (norm_sum_le _ _).trans (le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)) hcs)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    norm_sub_rev (f x), norm_sub_rev (g x)]
  ring

/-- For a real symmetric matrix with zero row sums,
`fᵀMg = −½ ∑_{ab} M_ab (f_a − f_b)(g_a − g_b)`. -/
private theorem spat_quad {M : Site l → Site l → ℝ} (hsym : ∀ a b, M a b = M b a)
    (hrow : ∀ a, ∑ b, M a b = 0) (f g : Site l → ℂ) :
    ∑ a, ∑ b, f a * (M a b : ℂ) * g b =
      -(1 / 2) * ∑ a, ∑ b, (M a b : ℂ) * ((f a - f b) * (g a - g b)) := by
  have hrow' : ∀ a, ∑ b, (M a b : ℂ) = 0 := fun a => by
    rw [← Complex.ofReal_sum, hrow a, Complex.ofReal_zero]
  have h1 : ∑ a, ∑ b, (M a b : ℂ) * (f a * g a) = 0 := by
    simp only [← Finset.sum_mul, hrow', zero_mul, Finset.sum_const_zero]
  have h2 : ∑ a, ∑ b, (M a b : ℂ) * (f b * g b) = 0 := by
    rw [Finset.sum_comm]
    simp only [fun a b => hsym b a, ← Finset.sum_mul, hrow', zero_mul, Finset.sum_const_zero]
  have h3 : ∑ a, ∑ b, (M a b : ℂ) * (f b * g a) = ∑ a, ∑ b, f a * (M a b : ℂ) * g b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hsym b a]
    ring
  have e : ∀ a b, (M a b : ℂ) * ((f a - f b) * (g a - g b)) =
      (M a b : ℂ) * (f a * g a) - f a * (M a b : ℂ) * g b - (M a b : ℂ) * (f b * g a) +
        (M a b : ℂ) * (f b * g b) := fun a b => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2, h3]
  ring

/-- `‖x + y + z‖² ≤ 3(‖x‖² + ‖y‖² + ‖z‖²)`. -/
private theorem spat_norm3 (x y z : ℂ) : ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have h := (norm_add_le (x + y) z).trans (add_le_add_left (norm_add_le x y) _)
  have h0 : 0 ≤ ‖x + y + z‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖x‖ - ‖z‖),
    norm_nonneg x, norm_nonneg y, norm_nonneg z]

/-- Weighted Cauchy–Schwarz: `|∑_b P_b t_b h_b|² ≤ (∑_b P_b t_b²)(∑_b P_b |h_b|²)` for `P ≥ 0`. -/
private theorem spat_wcs {ι : Type*} [Fintype ι] (P t : ι → ℝ) (hP : ∀ b, 0 ≤ P b)
    (h : ι → ℂ) : ‖∑ b, ((P b * t b : ℝ) : ℂ) * h b‖ ^ 2 ≤
      (∑ b, P b * t b ^ 2) * ∑ b, P b * ‖h b‖ ^ 2 := by
  have h1 : ‖∑ b, ((P b * t b : ℝ) : ℂ) * h b‖ ≤
      ∑ b, (Real.sqrt (P b) * |t b|) * (Real.sqrt (P b) * ‖h b‖) := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP b)]
    have := Real.mul_self_sqrt (hP b)
    linear_combination (-(|t b| * ‖h b‖)) * this
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => Real.sqrt (P b) * |t b|)
    fun b => Real.sqrt (P b) * ‖h b‖
  simp only [mul_pow, Real.sq_sqrt (hP _), sq_abs] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- `ξ(j) = Z(j) − u(j)`. -/
private theorem spat_xi (d : RespData l) (hdet : IsUnit (1 - d.Qd).det) (j : Site l) :
    d.ξ j = d.Zdir j - d.u j := by
  have hSQ : d.S * (1 - d.Qd) = 1 := nonsing_inv_mul _ hdet
  have hZ : d.Zdir j = (1 - d.Qd) *ᵥ d.Zdir j + d.Qd *ᵥ d.Zdir j := by
    rw [sub_mulVec, one_mulVec, sub_add_cancel]
  simp only [RespData.ξ, RespData.u]
  conv_lhs => rw [hZ]
  rw [mulVec_add, mulVec_mulVec, hSQ, one_mulVec, mulVec_mulVec, sub_neg_eq_add]

/-- The data of a state of `𝒰` with a gap `q` and `J₀ ≤ J`: positivity, the Markov structure
(5.11), the pointwise bound (5.14) on `r(j) = Im u(j)`, and `Im ξ(j) = −r(j)`. -/
private theorem spat_setup {q E γ J : ℝ} (hq : 0 ≤ q ∧ q < 1) (hγ : 0 < γ)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain E γ)
    (hgap : AnalyticGap (analyticQ (stateData E γ p).G (stateData E γ p).β) q)
    (hJ : (stateData E γ p).J 0 ≤ J) :
    0 < (stateData E γ p).m ∧ (∀ x, 0 < (stateData E γ p).mass x) ∧
      (∀ a b, (stateData E γ p).C b a = (stateData E γ p).C a b) ∧
      OpNormLe (stateData E γ p).C 1 ∧
      (∀ x a, ‖∑ b, (stateData E γ p).C x b * conj ((stateData E γ p).C a b)‖ ≤
        ‖(stateData E γ p).C x a‖) ∧
      (∀ x a, ‖(stateData E γ p).C x a‖ ^ 2 =
        (stateData E γ p).m * (stateData E γ p).mass x * (stateData E γ p).P x a) ∧
      (∀ x a, 0 ≤ (stateData E γ p).P x a) ∧ (∀ x, ∑ a, (stateData E γ p).P x a = 1) ∧
      0 ≤ J ∧
      (∀ x, ∑ j, ((stateData E γ p).u j x).im ^ 2 ≤ J / ((stateData E γ p).m * (1 - q) ^ 2)) ∧
      ∀ j x, ((stateData E γ p).ξ j x).im = -((stateData E γ p).u j x).im := by
  obtain ⟨hm, hβ, hν, hG, -⟩ := spat_data hγ hp
  obtain ⟨-, hskew, -, hC1, -, hsum, hmass', -, hdet, -⟩ :=
    resp_markov (spat_herm p.1) (spat_real p.1) _ hm hβ hν hG hq hgap
  obtain ⟨-, -, hu, -⟩ := resp_white (spat_herm p.1) (spat_real p.1) _ hm hβ hν hG hq hgap
  set d := stateData E γ p with hd
  have hmass : ∀ x, 0 < d.mass x := fun x => (hmass' x).1
  have hsym : ∀ a b, d.C b a = d.C a b := spat_C_symm E γ p
  have hD : ∀ a b, 0 ≤ d.D a b := fun a b =>
    div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hm.le (hmass a).le) (hmass b).le)
  have hJ0 : ∀ x, ∑ b, d.mass b * d.D x b ^ 2 ≤ J := fun x => by
    refine le_trans ?_ hJ
    refine le_ciSup_of_le (Finite.bddAbove_range _) x (le_of_eq ?_)
    simp
  have h1q : 0 < 1 - q := by linarith [hq.2]
  refine ⟨hm, hmass, hsym, hC1, fun x a => ?_, fun x a => ?_, fun x a => ?_, hsum, ?_,
    fun x => ?_, fun j x => ?_⟩
  · have e : ∑ b, d.C x b * conj (d.C a b) = (d.C * d.Cᴴ) x a := by
      rw [Matrix.mul_apply]
      rfl
    have h2 := congrFun (congrFun hskew x) a
    rw [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, smul_eq_mul] at h2
    rw [e]
    have h3 : (d.C * d.Cᴴ) x a = (d.C x a - star (d.C a x)) / (2 * Complex.I) := by
      rw [h2]
      field_simp
    rw [h3, norm_div, norm_mul, Complex.norm_I, Complex.norm_two, mul_one, hsym a x]
    refine (div_le_iff₀ two_pos).mpr ((norm_sub_le _ _).trans (le_of_eq ?_))
    rw [norm_star]
    ring
  · have hx := (hmass x).ne'
    have ha := (hmass a).ne'
    simp only [RespData.P, RespData.D]
    field_simp
  · exact mul_nonneg (hmass a).le (hD x a)
  · exact (Finset.sum_nonneg fun b _ => mul_nonneg (hmass b).le (sq_nonneg _)).trans (hJ0 0)
  · refine le_trans (Finset.sum_le_sum fun j _ => ?_) ((hu x).trans
      (div_le_div_of_nonneg_right (hJ0 x) (mul_nonneg hm.le (sq_nonneg _))))
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
  · have hdet' : IsUnit (1 - d.Qd).det := hdet
    rw [spat_xi d hdet' j, Pi.sub_apply, Complex.sub_im]
    have : (d.Zdir j x).im = 0 := by
      simp only [RespData.Zdir]
      split_ifs <;> simp
    rw [this, zero_sub]

/-- One term of a row of `Γ⁻¹d𝒩(j)`, split into the two tested parts of (5.21) and the
`r`-part. -/
private theorem spat_term1 (C N h : ℂ) {m ca cb γ : ℝ} (t : ℝ) (hm : 0 < m) (hca : 0 < ca)
    (hcb : 0 < cb) (hγ : γ = 1 / m) :
    ((-(-γ * (2 * (conj C * N).re + t * ‖C‖ ^ 2) / ca) : ℝ) : ℂ) * h =
      (cb : ℂ) * h * star (C / ((Real.sqrt (m * ca * cb) : ℝ) : ℂ)) * N /
          ((Real.sqrt (m * ca * cb) : ℝ) : ℂ) +
        conj ((cb : ℂ) * conj h * star (C / ((Real.sqrt (m * ca * cb) : ℝ) : ℂ)) * N /
          ((Real.sqrt (m * ca * cb) : ℝ) : ℂ)) +
        ((‖C‖ ^ 2 / (m * ca) * t : ℝ) : ℂ) * h := by
  have hs : ((Real.sqrt (m * ca * cb) : ℝ) : ℂ) * ((Real.sqrt (m * ca * cb) : ℝ) : ℂ) =
      (m : ℂ) * ca * cb := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    ring
  have hc := Complex.add_conj (conj C * N)
  simp only [map_mul, Complex.conj_conj] at hc
  push_cast at hc
  have hn : (‖C‖ : ℂ) ^ 2 = C * conj C := (Complex.mul_conj' C).symm
  set s := ((Real.sqrt (m * ca * cb) : ℝ) : ℂ) with hsdef
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hs
    have : (m : ℂ) * ca * cb ≠ 0 := by
      have := mul_pos (mul_pos hm hca) hcb
      exact_mod_cast this.ne'
    exact this hs.symm
  have hconj : conj s = s := by rw [hsdef, Complex.conj_ofReal]
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hca0 : (ca : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hca.ne'
  have hcb0 : (cb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcb.ne'
  subst hγ
  simp only [star_div₀, Complex.star_def, map_div₀, map_mul, Complex.conj_conj, hconj,
    Complex.conj_ofReal]
  push_cast
  rw [hn, ← hc]
  field_simp
  rw [sq, hs]
  ring

/-- (5.23), first line, at one row. -/
private theorem spat_line1 {q E γ J Ac : ℝ} (hq : 0 ≤ q ∧ q < 1) (hγ : 0 < γ)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain E γ)
    (hgap : AnalyticGap (analyticQ (stateData E γ p).G (stateData E γ p).β) q)
    (hJ : (stateData E γ p).J 0 ≤ J)
    (hA : ∀ x, wNorm 4 (stateData E γ p).mass ((stateData E γ p).C *ᵥ x) ≤
        Ac ^ 2 * wNorm (4 / 3) (stateData E γ p).mass x) (f : Site l → ℂ) (a : Site l) :
    ∑ j, ‖∑ b, ((stateDN E γ p j a b / (stateData E γ p).mass a : ℝ) : ℂ) * f b‖ ^ 2 ≤
      30 / (1 - q) ^ 2 * γ * (Real.sqrt J * Ac ^ 2 + J) * (stateData E γ p).varAt f a := by
  obtain ⟨hm, hβ, hν, hG, -⟩ := spat_data hγ hp
  have hT := resp_noiseTest (spat_herm p.1) (spat_real p.1) _ hm hβ hν hG hq hgap hJ hA
  obtain ⟨-, hmass, -, -, -, -, hP0, hP1, hJ0, hr, -⟩ := spat_setup hq hγ hp hgap hJ
  set d := stateData E γ p with hd
  have hmγ : d.m = 1 / γ := rfl
  have h1q : 0 < 1 - q := by linarith [hq.2]
  set h : Site l → ℂ := fun b => f a - f b with hh
  -- the three parts of a row of `Γ⁻¹d𝒩(j)`
  have hsplit : ∀ j, ∑ b, ((stateDN E γ p j a b / d.mass a : ℝ) : ℂ) * f b =
      (∑ b, (d.mass b : ℂ) * h b * star (d.Phi a b) * d.Nxi j a b /
        ((Real.sqrt (d.m * d.mass a * d.mass b) : ℝ) : ℂ)) +
      conj (∑ b, (d.mass b : ℂ) * conj (h b) * star (d.Phi a b) * d.Nxi j a b /
        ((Real.sqrt (d.m * d.mass a * d.mass b) : ℝ) : ℂ)) +
      ∑ b, ((d.P a b * ((d.u j a).im + (d.u j b).im) : ℝ) : ℂ) * h b := fun j => by
    have h0 : ∑ b, ((stateDN E γ p j a b / d.mass a : ℝ) : ℂ) * f a = 0 := by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.sum_div, spat_DN_rowsum hγ hp j a,
        zero_div, Complex.ofReal_zero, zero_mul]
    have e1 : ∑ b, ((stateDN E γ p j a b / d.mass a : ℝ) : ℂ) * f b =
        ∑ b, ((-(stateDN E γ p j a b / d.mass a) : ℝ) : ℂ) * h b := by
      rw [← sub_zero (∑ b, _ * f b), ← h0, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hh]
      push_cast
      ring
    rw [e1, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a = b
    · subst hab
      simp [hh]
    rw [spat_DN_off hγ hp j hab, ← hd]
    have hPab : d.P a b = ‖d.C a b‖ ^ 2 / (d.m * d.mass a) := by
      have := (hmass b).ne'
      simp only [RespData.P, RespData.D]
      field_simp
    rw [hPab]
    simp only [RespData.Phi]
    exact spat_term1 _ _ _ _ hm (hmass a) (hmass b) (by rw [hmγ, one_div_one_div])
  -- the three bounds
  have hV : ∑ b, d.P a b * ‖h b‖ ^ 2 = d.varAt f a := by
    simp only [RespData.varAt, hh, norm_sub_rev (f a)]
  have hV' : ∑ b, d.P a b * ‖(fun b => conj (h b)) b‖ ^ 2 = d.varAt f a := by
    simp only [Complex.norm_conj, hV]
  have hV0 : 0 ≤ d.varAt f a := by
    rw [← hV]
    exact Finset.sum_nonneg fun b _ => mul_nonneg (hP0 a b) (sq_nonneg _)
  set R := J / (d.m * (1 - q) ^ 2) with hR
  set K1 := Real.sqrt J * Ac ^ 2 / (d.m * (1 - q) ^ 2) with hK1
  have hX1 := (hT h a).1
  have hX2 := (hT (fun b => conj (h b)) a).1
  rw [hV] at hX1
  rw [hV'] at hX2
  have hX3s : ∑ j, ∑ b, d.P a b * ((d.u j a).im + (d.u j b).im) ^ 2 ≤ 4 * R := by
    rw [Finset.sum_comm]
    calc ∑ b, ∑ j, d.P a b * ((d.u j a).im + (d.u j b).im) ^ 2 ≤ ∑ b, d.P a b * (4 * R) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (hP0 a b)
          have e : ∀ j, ((d.u j a).im + (d.u j b).im) ^ 2 ≤
              2 * (d.u j a).im ^ 2 + 2 * (d.u j b).im ^ 2 := fun j => by
            nlinarith [sq_nonneg ((d.u j a).im - (d.u j b).im)]
          calc _ ≤ ∑ j, (2 * (d.u j a).im ^ 2 + 2 * (d.u j b).im ^ 2) :=
                Finset.sum_le_sum fun j _ => e j
            _ = 2 * (∑ j, (d.u j a).im ^ 2) + 2 * ∑ j, (d.u j b).im ^ 2 := by
                rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
            _ ≤ 2 * R + 2 * R := by linarith [hr a, hr b]
            _ = 4 * R := by ring
      _ = 4 * R := by rw [← Finset.sum_mul, hP1 a, one_mul]
  have hX3 : ∑ j, ‖∑ b, ((d.P a b * ((d.u j a).im + (d.u j b).im) : ℝ) : ℂ) * h b‖ ^ 2 ≤
      4 * R * d.varAt f a := by
    calc _ ≤ ∑ j, (∑ b, d.P a b * ((d.u j a).im + (d.u j b).im) ^ 2) * d.varAt f a :=
          Finset.sum_le_sum fun j _ => by rw [← hV]; exact spat_wcs _ _ (hP0 a) h
      _ = (∑ j, ∑ b, d.P a b * ((d.u j a).im + (d.u j b).im) ^ 2) * d.varAt f a := by
          rw [Finset.sum_mul]
      _ ≤ 4 * R * d.varAt f a := mul_le_mul_of_nonneg_right hX3s hV0
  have hj : ∀ j, ‖∑ b, ((stateDN E γ p j a b / d.mass a : ℝ) : ℂ) * f b‖ ^ 2 ≤
      3 * (‖∑ b, (d.mass b : ℂ) * h b * star (d.Phi a b) * d.Nxi j a b /
        ((Real.sqrt (d.m * d.mass a * d.mass b) : ℝ) : ℂ)‖ ^ 2 +
      ‖∑ b, (d.mass b : ℂ) * (fun b => conj (h b)) b * star (d.Phi a b) * d.Nxi j a b /
        ((Real.sqrt (d.m * d.mass a * d.mass b) : ℝ) : ℂ)‖ ^ 2 +
      ‖∑ b, ((d.P a b * ((d.u j a).im + (d.u j b).im) : ℝ) : ℂ) * h b‖ ^ 2) := fun j => by
    rw [hsplit j]
    have := spat_norm3 (∑ b, (d.mass b : ℂ) * h b * star (d.Phi a b) * d.Nxi j a b /
        ((Real.sqrt (d.m * d.mass a * d.mass b) : ℝ) : ℂ))
      (conj (∑ b, (d.mass b : ℂ) * conj (h b) * star (d.Phi a b) * d.Nxi j a b /
        ((Real.sqrt (d.m * d.mass a * d.mass b) : ℝ) : ℂ)))
      (∑ b, ((d.P a b * ((d.u j a).im + (d.u j b).im) : ℝ) : ℂ) * h b)
    rwa [Complex.norm_conj] at this
  have hK0 : 0 ≤ Real.sqrt J * Ac ^ 2 := by positivity
  have hfin : 3 * (K1 * d.varAt f a + K1 * d.varAt f a + 4 * R * d.varAt f a) =
      (6 * (Real.sqrt J * Ac ^ 2) + 12 * J) * (γ / (1 - q) ^ 2) * d.varAt f a := by
    rw [hK1, hR, hmγ]
    field_simp
    ring
  calc _ ≤ ∑ j, 3 * (‖∑ b, (d.mass b : ℂ) * h b * star (d.Phi a b) * d.Nxi j a b /
        ((Real.sqrt (d.m * d.mass a * d.mass b) : ℝ) : ℂ)‖ ^ 2 +
      ‖∑ b, (d.mass b : ℂ) * (fun b => conj (h b)) b * star (d.Phi a b) * d.Nxi j a b /
        ((Real.sqrt (d.m * d.mass a * d.mass b) : ℝ) : ℂ)‖ ^ 2 +
      ‖∑ b, ((d.P a b * ((d.u j a).im + (d.u j b).im) : ℝ) : ℂ) * h b‖ ^ 2) :=
        Finset.sum_le_sum fun j _ => hj j
    _ = 3 * ((∑ j, ‖∑ b, (d.mass b : ℂ) * h b * star (d.Phi a b) * d.Nxi j a b /
        ((Real.sqrt (d.m * d.mass a * d.mass b) : ℝ) : ℂ)‖ ^ 2) +
      (∑ j, ‖∑ b, (d.mass b : ℂ) * (fun b => conj (h b)) b * star (d.Phi a b) * d.Nxi j a b /
        ((Real.sqrt (d.m * d.mass a * d.mass b) : ℝ) : ℂ)‖ ^ 2) +
      ∑ j, ‖∑ b, ((d.P a b * ((d.u j a).im + (d.u j b).im) : ℝ) : ℂ) * h b‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ 3 * (K1 * d.varAt f a + K1 * d.varAt f a + 4 * R * d.varAt f a) := by
        gcongr
    _ = (6 * (Real.sqrt J * Ac ^ 2) + 12 * J) * (γ / (1 - q) ^ 2) * d.varAt f a := hfin
    _ ≤ (30 * (Real.sqrt J * Ac ^ 2 + J)) * (γ / (1 - q) ^ 2) * d.varAt f a := by
        gcongr
        linarith
    _ = 30 / (1 - q) ^ 2 * γ * (Real.sqrt J * Ac ^ 2 + J) * d.varAt f a := by ring

/-- `‖x + y‖² ≤ 2(‖x‖² + ‖y‖²)`. -/
private theorem spat_norm2 (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h := norm_add_le x y
  have h0 : 0 ≤ ‖x + y‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg x, norm_nonneg y]

/-- The entry `N(j)_ab = −∑_x C_ax ξ(j)_x C_xb`. -/
private theorem spat_Nxi_apply (d : RespData l) (j a b : Site l) :
    d.Nxi j a b = -∑ x, d.C a x * d.ξ j x * d.C x b := by
  rw [RespData.Nxi, Matrix.neg_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

/-- Exchange of a triple sum. -/
private theorem spat_sum3 (φ : Site l → Site l → Site l → ℂ) :
    ∑ a, ∑ b, ∑ x, φ a b x = ∑ x, ∑ a, ∑ b, φ a b x := by
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
  exact Finset.sum_comm

/-- Collecting the three parts of (5.25). -/
private theorem spat_comb (P Q R S U : Site l → ℂ) (c : ℂ)
    (h : ∀ x, S x + U x = -P x + -Q x + R x) :
    -(1 / 2) * (-c * (-(∑ x, P x) + -(∑ x, Q x) + ∑ x, R x)) =
      c / 2 * ((∑ x, S x) + ∑ x, U x) := by
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun x _ => h x]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

/-- (5.25) in the form used for (5.23): `fᵀd𝒩(j)g = (γ/2)(∑_x ξ(j)_x α_x + ∑_x ξ̄(j)_x β_x)`
with `α, β` free of `j`. -/
private theorem spat_two_test {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ)
    (hxi : ∀ j x, ((stateData E γ p).ξ j x).im = -((stateData E γ p).u j x).im)
    (f g : Site l → ℂ) (j : Site l) :
    ∑ a, ∑ b, f a * (stateDN E γ p j a b : ℂ) * g b =
      (γ / 2 : ℂ) * ((∑ x, (stateData E γ p).ξ j x *
        (-(∑ a, ∑ b, (f a - f b) * (g a - g b) * (conj ((stateData E γ p).C a b) *
          (stateData E γ p).C a x * (stateData E γ p).C x b)) +
          Complex.I / 2 * ((∑ b, (f x - f b) * (g x - g b) *
            ((‖(stateData E γ p).C x b‖ ^ 2 : ℝ) : ℂ)) +
            ∑ a, (f a - f x) * (g a - g x) * ((‖(stateData E γ p).C a x‖ ^ 2 : ℝ) : ℂ)))) +
      ∑ x, conj ((stateData E γ p).ξ j x) *
        (-(∑ a, ∑ b, (f a - f b) * (g a - g b) * ((stateData E γ p).C a b *
          conj ((stateData E γ p).C a x) * conj ((stateData E γ p).C x b))) -
          Complex.I / 2 * ((∑ b, (f x - f b) * (g x - g b) *
            ((‖(stateData E γ p).C x b‖ ^ 2 : ℝ) : ℂ)) +
            ∑ a, (f a - f x) * (g a - g x) * ((‖(stateData E γ p).C a x‖ ^ 2 : ℝ) : ℂ)))) := by
  set d := stateData E γ p with hd
  set r : Site l → ℝ := fun x => (d.u j x).im with hr
  have hq := spat_quad (M := fun a b => stateDN E γ p j a b)
    (fun a b => spat_DN_symm E γ p j a b) (spat_DN_rowsum hγ hp j) f g
  rw [hq]
  -- the entries off the diagonal
  have hK : ∀ a b, (stateDN E γ p j a b : ℂ) * ((f a - f b) * (g a - g b)) =
      -(γ : ℂ) * ((conj (d.C a b) * d.Nxi j a b + d.C a b * conj (d.Nxi j a b) +
        (((r a + r b) * ‖d.C a b‖ ^ 2 : ℝ) : ℂ)) * ((f a - f b) * (g a - g b))) := fun a b => by
    by_cases hab : a = b
    · subst hab
      simp
    rw [spat_DN_off hγ hp j hab, ← hd]
    have hc := Complex.add_conj (conj (d.C a b) * d.Nxi j a b)
    simp only [map_mul, Complex.conj_conj] at hc
    rw [hc, hr]
    push_cast
    ring
  simp only [hK]
  -- the three parts
  have h1 : ∑ a, ∑ b, conj (d.C a b) * d.Nxi j a b * ((f a - f b) * (g a - g b)) =
      -∑ x, d.ξ j x * ∑ a, ∑ b, (f a - f b) * (g a - g b) *
        (conj (d.C a b) * d.C a x * d.C x b) := by
    have e : ∀ a b, conj (d.C a b) * d.Nxi j a b * ((f a - f b) * (g a - g b)) =
        ∑ x, -(d.ξ j x * ((f a - f b) * (g a - g b) * (conj (d.C a b) * d.C a x * d.C x b))) :=
      fun a b => by
        rw [spat_Nxi_apply, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
    simp only [e]
    rw [spat_sum3, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.sum_neg_distrib, Finset.mul_sum]
  have h2 : ∑ a, ∑ b, d.C a b * conj (d.Nxi j a b) * ((f a - f b) * (g a - g b)) =
      -∑ x, conj (d.ξ j x) * ∑ a, ∑ b, (f a - f b) * (g a - g b) *
        (d.C a b * conj (d.C a x) * conj (d.C x b)) := by
    have e : ∀ a b, d.C a b * conj (d.Nxi j a b) * ((f a - f b) * (g a - g b)) =
        ∑ x, -(conj (d.ξ j x) * ((f a - f b) * (g a - g b) *
          (d.C a b * conj (d.C a x) * conj (d.C x b)))) := fun a b => by
      rw [spat_Nxi_apply, map_neg, map_sum, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [map_mul]
      ring
    simp only [e]
    rw [spat_sum3, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.sum_neg_distrib, Finset.mul_sum]
  have h3 : ∑ a, ∑ b, (((r a + r b) * ‖d.C a b‖ ^ 2 : ℝ) : ℂ) * ((f a - f b) * (g a - g b)) =
      ∑ x, (r x : ℂ) * ((∑ b, (f x - f b) * (g x - g b) * ((‖d.C x b‖ ^ 2 : ℝ) : ℂ)) +
        ∑ a, (f a - f x) * (g a - g x) * ((‖d.C a x‖ ^ 2 : ℝ) : ℂ)) := by
    have e : ∀ a b, (((r a + r b) * ‖d.C a b‖ ^ 2 : ℝ) : ℂ) * ((f a - f b) * (g a - g b)) =
        (r a : ℂ) * ((f a - f b) * (g a - g b) * ((‖d.C a b‖ ^ 2 : ℝ) : ℂ)) +
          (r b : ℂ) * ((f a - f b) * (g a - g b) * ((‖d.C a b‖ ^ 2 : ℝ) : ℂ)) := fun a b => by
      push_cast
      ring
    simp only [e, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
  have hrx : ∀ x, (r x : ℂ) = d.ξ j x * (Complex.I / 2) + conj (d.ξ j x) * (-(Complex.I / 2)) :=
    fun x => by
      have := hxi j x
      apply Complex.ext <;> simp [hr, Complex.mul_re, Complex.mul_im]; linarith
  have hsplit : ∀ a b, -(γ : ℂ) * ((conj (d.C a b) * d.Nxi j a b + d.C a b * conj (d.Nxi j a b) +
        (((r a + r b) * ‖d.C a b‖ ^ 2 : ℝ) : ℂ)) * ((f a - f b) * (g a - g b))) =
      -(γ : ℂ) * (conj (d.C a b) * d.Nxi j a b * ((f a - f b) * (g a - g b)) +
        d.C a b * conj (d.Nxi j a b) * ((f a - f b) * (g a - g b)) +
        (((r a + r b) * ‖d.C a b‖ ^ 2 : ℝ) : ℂ) * ((f a - f b) * (g a - g b))) := fun a b => by
    ring
  simp only [hsplit]
  rw [← Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _, ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib]
  rw [h1, h2, h3]
  refine spat_comb _ _ _ _ _ _ fun x => ?_
  rw [hrx x]
  ring

/-- The white-noise bound (5.14) applied to `∑_x ξ(j)_x α_x + ∑_x ξ̄(j)_x β_x`. -/
private theorem spat_white_pair (d : RespData l) (hm : 0 < d.m) (hmass : ∀ x, 0 < d.mass x)
    {q : ℝ} (hwhite : ∀ f : Site l → ℂ, ∑ j, ‖∑ a, (d.mass a : ℂ) * f a * d.ξ j a‖ ^ 2 ≤
      (∑ a, d.mass a * ‖f a‖ ^ 2) / (d.m * (1 - q) ^ 2))
    (c : ℂ) (α β : Site l → ℂ) (Bd : Site l → ℝ) (hα : ∀ x, ‖α x‖ ≤ Bd x)
    (hβ : ∀ x, ‖β x‖ ≤ Bd x) :
    ∑ j, ‖c * ((∑ x, d.ξ j x * α x) + ∑ x, conj (d.ξ j x) * β x)‖ ^ 2 ≤
      4 * ‖c‖ ^ 2 * ((∑ x, Bd x ^ 2 / d.mass x) / (d.m * (1 - q) ^ 2)) := by
  have hden : 0 ≤ d.m * (1 - q) ^ 2 := mul_nonneg hm.le (sq_nonneg _)
  have hw : ∀ φ : Site l → ℂ, (∀ x, ‖φ x‖ ≤ Bd x) → ∑ j, ‖∑ x, d.ξ j x * φ x‖ ^ 2 ≤
      (∑ x, Bd x ^ 2 / d.mass x) / (d.m * (1 - q) ^ 2) := fun φ hφ => by
    have h := hwhite (fun x => φ x / d.mass x)
    have e : ∀ j, ∑ a, (d.mass a : ℂ) * (φ a / d.mass a) * d.ξ j a = ∑ x, d.ξ j x * φ x :=
      fun j => Finset.sum_congr rfl fun a _ => by
        have := Complex.ofReal_ne_zero.mpr (hmass a).ne'
        field_simp
    simp only [e] at h
    refine h.trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) hden)
    have hx := hmass x
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, div_pow]
    have h2 : ‖φ x‖ ^ 2 ≤ Bd x ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hφ x) 2
    calc d.mass x * (‖φ x‖ ^ 2 / d.mass x ^ 2) = ‖φ x‖ ^ 2 / d.mass x := by
          field_simp
      _ ≤ Bd x ^ 2 / d.mass x := div_le_div_of_nonneg_right h2 hx.le
  have hY : ∀ j, ‖∑ x, conj (d.ξ j x) * β x‖ = ‖∑ x, d.ξ j x * conj (β x)‖ := fun j => by
    rw [← Complex.norm_conj, map_sum]
    simp only [map_mul, Complex.conj_conj]
  have h1 := hw α hα
  have h2 := hw (fun x => conj (β x)) fun x => by rw [Complex.norm_conj]; exact hβ x
  calc ∑ j, ‖c * ((∑ x, d.ξ j x * α x) + ∑ x, conj (d.ξ j x) * β x)‖ ^ 2
      ≤ ∑ j, ‖c‖ ^ 2 * (2 * (‖∑ x, d.ξ j x * α x‖ ^ 2 +
          ‖∑ x, d.ξ j x * conj (β x)‖ ^ 2)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, mul_pow, ← hY]
        exact mul_le_mul_of_nonneg_left (spat_norm2 _ _) (sq_nonneg _)
    _ = 2 * ‖c‖ ^ 2 * ((∑ j, ‖∑ x, d.ξ j x * α x‖ ^ 2) +
          ∑ j, ‖∑ x, d.ξ j x * conj (β x)‖ ^ 2) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ ≤ 2 * ‖c‖ ^ 2 * ((∑ x, Bd x ^ 2 / d.mass x) / (d.m * (1 - q) ^ 2) +
          (∑ x, Bd x ^ 2 / d.mass x) / (d.m * (1 - q) ^ 2)) := by gcongr
    _ = _ := by ring

/-- (5.23), second line. -/
private theorem spat_line2 {q E γ J : ℝ} (hq : 0 ≤ q ∧ q < 1) (hγ : 0 < γ)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain E γ)
    (hgap : AnalyticGap (analyticQ (stateData E γ p).G (stateData E γ p).β) q)
    (hJ : (stateData E γ p).J 0 ≤ J) (f g : Site l → ℂ) :
    ∑ j, ‖∑ a, ∑ b, f a * (stateDN E γ p j a b : ℂ) * g b‖ ^ 2 ≤
      30 / (1 - q) ^ 2 * γ * ∑ x, (stateData E γ p).mass x * (stateData E γ p).varAt f x *
        (stateData E γ p).varAt g x := by
  obtain ⟨hm, hβ, hν, hG, -⟩ := spat_data hγ hp
  obtain ⟨hwhite, -⟩ := resp_white (spat_herm p.1) (spat_real p.1) _ hm hβ hν hG hq hgap
  obtain ⟨-, hmass, hsym, hC1, hCC, hCP, hP0, -, -, -, hxi⟩ := spat_setup hq hγ hp hgap hJ
  have hid := spat_two_test hγ hp hxi f g
  set d := stateData E γ p with hd
  have hmγ : d.m = 1 / γ := rfl
  have h1q : 0 < 1 - q := by linarith [hq.2]
  set A : Site l → ℝ := fun x => Real.sqrt (∑ a, ‖f a - f x‖ ^ 2 * ‖d.C x a‖ ^ 2) with hA
  set B : Site l → ℝ := fun x => Real.sqrt (∑ a, ‖g a - g x‖ ^ 2 * ‖d.C x a‖ ^ 2) with hB
  have hV : ∀ (h : Site l → ℂ) (x : Site l),
      ∑ a, ‖h a - h x‖ ^ 2 * ‖d.C x a‖ ^ 2 = d.m * d.mass x * d.varAt h x := fun h x => by
    rw [RespData.varAt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hCP x a]
    ring
  have hV0 : ∀ (h : Site l → ℂ) (x : Site l), 0 ≤ d.varAt h x := fun h x =>
    Finset.sum_nonneg fun a _ => mul_nonneg (hP0 x a) (sq_nonneg _)
  -- the bounds on the coefficients
  have hS : ∀ x, ‖(∑ b, (f x - f b) * (g x - g b) * ((‖d.C x b‖ ^ 2 : ℝ) : ℂ)) +
      ∑ a, (f a - f x) * (g a - g x) * ((‖d.C a x‖ ^ 2 : ℝ) : ℂ)‖ ≤ 2 * (A x * B x) := fun x => by
    have e : ∑ a, (f a - f x) * (g a - g x) * ((‖d.C a x‖ ^ 2 : ℝ) : ℂ) =
        ∑ b, (f x - f b) * (g x - g b) * ((‖d.C x b‖ ^ 2 : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun a _ => by rw [hsym x a]; ring
    rw [e, ← two_mul, norm_mul, Complex.norm_two]
    exact mul_le_mul_of_nonneg_left (spat_S_bound d.C f g x) zero_le_two
  have hW : ∀ x, ‖∑ a, ∑ b, (f a - f b) * (g a - g b) * (conj (d.C a b) * d.C a x * d.C x b)‖ ≤
      4 * (A x * B x) := fun x => spat_W_bound hsym hC1 hCC f g x
  have hW' : ∀ x, ‖∑ a, ∑ b, (f a - f b) * (g a - g b) *
      (d.C a b * conj (d.C a x) * conj (d.C x b))‖ ≤ 4 * (A x * B x) := fun x => by
    have h := spat_W_bound hsym hC1 hCC (fun a => conj (f a)) (fun a => conj (g a)) x
    have e : ∀ (h : Site l → ℂ) a, ‖conj (h a) - conj (h x)‖ = ‖h a - h x‖ := fun h a => by
      rw [← map_sub, Complex.norm_conj]
    simp only [e] at h
    refine le_trans (le_of_eq ?_) h
    rw [← Complex.norm_conj, map_sum]
    simp only [map_sum, map_mul, map_sub, Complex.conj_conj]
  have hI : ‖Complex.I / 2‖ = 1 / 2 := by
    rw [norm_div, Complex.norm_I, Complex.norm_two]
  set Bd : Site l → ℝ := fun x => 5 * (A x * B x) with hBd
  have hb := spat_white_pair d hm hmass hwhite ((γ : ℂ) / 2)
    (fun x => -(∑ a, ∑ b, (f a - f b) * (g a - g b) * (conj (d.C a b) * d.C a x * d.C x b)) +
      Complex.I / 2 * ((∑ b, (f x - f b) * (g x - g b) * ((‖d.C x b‖ ^ 2 : ℝ) : ℂ)) +
        ∑ a, (f a - f x) * (g a - g x) * ((‖d.C a x‖ ^ 2 : ℝ) : ℂ)))
    (fun x => -(∑ a, ∑ b, (f a - f b) * (g a - g b) *
        (d.C a b * conj (d.C a x) * conj (d.C x b))) -
      Complex.I / 2 * ((∑ b, (f x - f b) * (g x - g b) * ((‖d.C x b‖ ^ 2 : ℝ) : ℂ)) +
        ∑ a, (f a - f x) * (g a - g x) * ((‖d.C a x‖ ^ 2 : ℝ) : ℂ))) Bd
    (fun x => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_mul, hI, hBd]
      linarith [hW x, hS x])
    (fun x => by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_neg, norm_mul, hI, hBd]
      linarith [hW' x, hS x])
  simp only [hid]
  refine hb.trans ?_
  have hc : ‖(γ : ℂ) / 2‖ = γ / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hγ, Complex.norm_two]
  have hsum : ∑ x, Bd x ^ 2 / d.mass x =
      25 * d.m ^ 2 * ∑ x, d.mass x * d.varAt f x * d.varAt g x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx := (hmass x).ne'
    have hA2 : A x ^ 2 = d.m * d.mass x * d.varAt f x := by
      rw [hA]
      dsimp only
      rw [Real.sq_sqrt (Finset.sum_nonneg fun a _ => by positivity), hV]
    have hB2 : B x ^ 2 = d.m * d.mass x * d.varAt g x := by
      rw [hB]
      dsimp only
      rw [Real.sq_sqrt (Finset.sum_nonneg fun a _ => by positivity), hV]
    rw [hBd]
    dsimp only
    rw [mul_pow, mul_pow, hA2, hB2]
    field_simp
    ring
  have hS0 : 0 ≤ ∑ x, d.mass x * d.varAt f x * d.varAt g x :=
    Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (hmass x).le (hV0 f x)) (hV0 g x)
  rw [hc, hsum, hmγ]
  have h30 : 25 / (1 - q) ^ 2 * γ * ∑ x, d.mass x * d.varAt f x * d.varAt g x ≤
      30 / (1 - q) ^ 2 * γ * ∑ x, d.mass x * d.varAt f x * d.varAt g x := by
    gcongr
    norm_num
  refine le_trans (le_of_eq ?_) h30
  field_simp
  ring

/-! ### The weighted row bound of `ℛ` -/

/-- `|‖x‖² − ‖y‖²| ≤ ‖x − y‖(‖x‖ + ‖y‖)`. -/
private theorem spat_sq_diff (x y : ℂ) : |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ ‖x - y‖ * (‖x‖ + ‖y‖) := by
  have e : ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) := by ring
  rw [e, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le x y)
    (add_nonneg (norm_nonneg x) (norm_nonneg y))

/-- Off the diagonal, `|ℛ_ab| ≤ γ(2|C_ab||Y_ab| + ∑_j |A₁(j)_ab|(|(A₀ + A₁)(j)_ab| + |A₀(j)_ab|))`
with `A₀ = N⁰`, `A₀ + A₁ = n_j C` and `Y = C𝒱C + s C + X` as in (5.13), (5.24). -/
private theorem spat_Res_le {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) {a b : Site l} (hab : a ≠ b) :
    |stateRes E γ p a b| ≤ γ * (2 * ‖(stateData E γ p).C a b‖ *
      ‖((stateData E γ p).C * (stateData E γ p).Vc * (stateData E γ p).C) a b +
        ((((stateData E γ p).v a).im + ((stateData E γ p).v b).im) / 2 -
          (∑ i, (((stateData E γ p).u i a).im - ((stateData E γ p).u i b).im) ^ 2) / 8 : ℝ) *
          (stateData E γ p).C a b +
        (∑ i, ((((stateData E γ p).u i a).im + ((stateData E γ p).u i b).im : ℝ) : ℂ) *
          (stateData E γ p).Nxi i a b) / 2‖ +
      ∑ j, ‖(stateData E γ p).Nxi j a b + ((((stateData E γ p).u j a).im +
          ((stateData E γ p).u j b).im) / 2 : ℝ) * (stateData E γ p).C a b -
          (stateData E γ p).N0 j a b‖ *
        (‖(stateData E γ p).Nxi j a b + ((((stateData E γ p).u j a).im +
          ((stateData E γ p).u j b).im) / 2 : ℝ) * (stateData E γ p).C a b‖ +
          ‖(stateData E γ p).N0 j a b‖)) := by
  rw [spat_Res_off hγ hp hab]
  simp only [fun j => (C_response hγ hp j a b).1, (C_response hγ hp a a b).2]
  set d := stateData E γ p
  rw [abs_mul, abs_neg, abs_of_pos hγ]
  refine mul_le_mul_of_nonneg_left ?_ hγ.le
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_mul, abs_two]
    refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _)
      (by norm_num : (0 : ℝ) ≤ 2)).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_conj, ← mul_assoc]
    congr 2
    ring
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact spat_sq_diff _ _

/-- `√X √Y ≤ M √(ab) σ` from `X ≤ M a` and `Y ≤ M b σ²`. -/
private theorem spat_sqrt_prod {X Y M a b σ : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hM : 0 ≤ M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hσ : 0 ≤ σ) (hXa : X ≤ M * a) (hYb : Y ≤ M * b * σ ^ 2) :
    Real.sqrt X * Real.sqrt Y ≤ M * Real.sqrt (a * b) * σ := by
  have h0 : 0 ≤ M * Real.sqrt (a * b) * σ := by positivity
  rw [← pow_le_pow_iff_left₀ (by positivity) h0 two_ne_zero, mul_pow, Real.sq_sqrt hX,
    Real.sq_sqrt hY, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg ha hb)]
  calc X * Y ≤ (M * a) * (M * b * σ ^ 2) := mul_le_mul hXa hYb hY (by positivity)
    _ = M ^ 2 * (a * b) * σ ^ 2 := by ring

/-- Cauchy–Schwarz for a double sum. -/
private theorem spat_cs2 (α β : Site l → Site l → ℝ) :
    ∑ b, ∑ j, α b j * β b j ≤
      Real.sqrt (∑ b, ∑ j, α b j ^ 2) * Real.sqrt (∑ b, ∑ j, β b j ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ ×ˢ Finset.univ)
    (fun x : Site l × Site l => α x.1 x.2) (fun x => β x.1 x.2)
  simp only [Finset.sum_product] at h
  exact h

/-- The weighted row sum `∑_b W_b(2|C_ab||Y_ab| + ∑_j |A₁(j)_ab| n(j)_ab)` from the row bounds
of its factors. -/
private theorem spat_row_core (W cC y : Site l → ℝ) (a1 nn : Site l → Site l → ℝ)
    {M σ Cn KY K1 K2 : ℝ} (hM : 0 ≤ M) (hσ : 0 ≤ σ) (hCn : 0 ≤ Cn) (hKY : 0 ≤ KY)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hC : ∑ b, (W b * cC b) ^ 2 ≤ M * Cn) (hy : ∑ b, y b ^ 2 ≤ M * KY * σ ^ 2)
    (h1 : ∑ b, ∑ j, a1 b j ^ 2 ≤ M * K1 * σ ^ 2)
    (h2 : ∑ b, ∑ j, (W b * nn b j) ^ 2 ≤ M * K2) :
    ∑ b, W b * (2 * cC b * y b + ∑ j, a1 b j * nn b j) ≤
      M * (2 * Real.sqrt (Cn * KY) + Real.sqrt (K1 * K2)) * σ := by
  have e : ∑ b, W b * (2 * cC b * y b + ∑ j, a1 b j * nn b j) =
      2 * (∑ b, (W b * cC b) * y b) + ∑ b, ∑ j, (W b * nn b j) * a1 b j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  have t1 := (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun b => W b * cC b) y).trans
    (spat_sqrt_prod (Finset.sum_nonneg fun b _ => sq_nonneg _)
      (Finset.sum_nonneg fun b _ => sq_nonneg _) hM hCn hKY hσ hC hy)
  have t2 := (spat_cs2 (fun b j => W b * nn b j) a1).trans
    (spat_sqrt_prod (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
      (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun j _ => sq_nonneg _) hM hK2 hK1 hσ h2 h1)
  rw [mul_comm K2] at t2
  nlinarith

/-- The row sums `∑_b R_ab^{2k}|X_ab|² = 𝔪c_a h_{a,k}(X)²`. -/
private theorem spat_rowW_eq (d : RespData l) (hm : 0 < d.m) {a : Site l} (ha : 0 < d.mass a)
    (k : ℕ) (X : Matrix (Site l) (Site l) ℂ) :
    ∑ b, (1 + d.rho a b) ^ (2 * k) * ‖X a b‖ ^ 2 = d.m * d.mass a * d.rowW k X a := by
  rw [RespData.rowW, mul_div_cancel₀]
  exact (mul_pos hm ha).ne'

private theorem spat_rowW_nonneg (d : RespData l) (hm : 0 < d.m) {a : Site l}
    (ha : 0 < d.mass a) (k : ℕ) (X : Matrix (Site l) (Site l) ℂ) : 0 ≤ d.rowW k X a := by
  rw [RespData.rowW]
  refine div_nonneg (Finset.sum_nonneg fun b _ => mul_nonneg (pow_nonneg ?_ _) (sq_nonneg _))
    (mul_pos hm ha).le
  have : 0 ≤ d.rho a b := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  linarith

/-- `‖∑_i t_i X_i‖² ≤ (∑_i t_i²)(∑_i ‖X_i‖²)` for real `t`. -/
private theorem spat_rcs (t : Site l → ℝ) (X : Site l → ℂ) :
    ‖∑ i, (t i : ℂ) * X i‖ ^ 2 ≤ (∑ i, t i ^ 2) * ∑ i, ‖X i‖ ^ 2 := by
  have h := spat_cs (fun i => (t i : ℂ)) X
  have h0 : 0 ≤ ‖∑ i, (t i : ℂ) * X i‖ := norm_nonneg _
  have h1 := pow_le_pow_left₀ h0 h 2
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h1
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h1

/-- The weighted row bound of the off-diagonal entry bound of `ℛ`, from (5.14), (5.18), (5.20):
`∑_b R_ab⁶ F_ab ≤ 𝔪c_a K σ` with `σ² = J/𝔪`. -/
private theorem spat_row_bound (d : RespData l) (a : Site l) {Cn CL ε σ t1 : ℝ}
    (hm : 0 < d.m) (ha : 0 < d.mass a) (hCn : 0 ≤ Cn) (hε : 0 ≤ ε)
    (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hrows : d.rowW 6 d.C a + ∑ j, (d.rowW 6 (d.N0 j) a + d.rowW 6 (d.Nxi j) a) ≤ Cn)
    (hN1 : (∑ j, d.rowW 0 (d.N1 j) a) + d.rowW 0 (d.C * d.Vc * d.C) a ≤ Cn * σ ^ 2)
    (hsplit : ∀ j b, d.Nxi j a b = d.N0 j a b + d.N1 j a b)
    (hr : ∀ x, ∑ j, (d.u j x).im ^ 2 ≤ ε * σ ^ 2)
    (hv : ∀ x, ‖d.v x‖ ≤ t1) (ht1 : t1 ≤ CL * σ) :
    ∑ b, (1 + d.rho a b) ^ 6 * (2 * ‖d.C a b‖ *
      ‖(d.C * d.Vc * d.C) a b +
        (((d.v a).im + (d.v b).im) / 2 - (∑ i, ((d.u i a).im - (d.u i b).im) ^ 2) / 8 : ℝ) *
          d.C a b +
        (∑ i, (((d.u i a).im + (d.u i b).im : ℝ) : ℂ) * d.Nxi i a b) / 2‖ +
      ∑ j, ‖d.Nxi j a b + (((d.u j a).im + (d.u j b).im) / 2 : ℝ) * d.C a b - d.N0 j a b‖ *
        (‖d.Nxi j a b + (((d.u j a).im + (d.u j b).im) / 2 : ℝ) * d.C a b‖ +
          ‖d.N0 j a b‖)) ≤
      d.m * d.mass a * (2 * Real.sqrt (Cn * (3 * Cn * (1 + (CL + ε / 2) ^ 2 + ε))) +
        Real.sqrt (2 * Cn * (1 + ε) * (Cn * (6 + 4 * ε)))) * σ := by
  set M := d.m * d.mass a with hM
  have hM0 : 0 < M := mul_pos hm ha
  set W : Site l → ℝ := fun b => (1 + d.rho a b) ^ 6 with hW
  have hW1 : ∀ b, 1 ≤ W b := fun b => by
    have : 0 ≤ d.rho a b := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    exact one_le_pow₀ (by linarith)
  have hrow6 : ∀ X : Matrix (Site l) (Site l) ℂ, ∑ b, (W b * ‖X a b‖) ^ 2 = M * d.rowW 6 X a :=
    fun X => by
      rw [← spat_rowW_eq d hm ha]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hW]
      ring
  have hrow0 : ∀ X : Matrix (Site l) (Site l) ℂ, ∑ b, ‖X a b‖ ^ 2 = M * d.rowW 0 X a :=
    fun X => by
      rw [← spat_rowW_eq d hm ha]
      simp
  have h06 : ∀ X : Matrix (Site l) (Site l) ℂ, ∑ b, ‖X a b‖ ^ 2 ≤ M * d.rowW 6 X a := fun X => by
    rw [← hrow6]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [mul_pow]
    have : 1 ≤ W b ^ 2 := one_le_pow₀ (hW1 b)
    nlinarith [sq_nonneg ‖X a b‖]
  have hnn := spat_rowW_nonneg d hm ha
  have hsN0 : 0 ≤ ∑ j, d.rowW 6 (d.N0 j) a := Finset.sum_nonneg fun j _ => hnn _ _
  have hsNxi : 0 ≤ ∑ j, d.rowW 6 (d.Nxi j) a := Finset.sum_nonneg fun j _ => hnn _ _
  have hsN1 : 0 ≤ ∑ j, d.rowW 0 (d.N1 j) a := Finset.sum_nonneg fun j _ => hnn _ _
  rw [Finset.sum_add_distrib] at hrows
  have rC : d.rowW 6 d.C a ≤ Cn := by linarith
  have rN0 : ∑ j, d.rowW 6 (d.N0 j) a ≤ Cn := by linarith [hnn 6 d.C]
  have rNxi : ∑ j, d.rowW 6 (d.Nxi j) a ≤ Cn := by linarith [hnn 6 d.C]
  have rN1 : ∑ j, d.rowW 0 (d.N1 j) a ≤ Cn * σ ^ 2 := by linarith [hnn 0 (d.C * d.Vc * d.C)]
  have rV : d.rowW 0 (d.C * d.Vc * d.C) a ≤ Cn * σ ^ 2 := by linarith
  have hσ2 : σ ^ 2 ≤ σ := by nlinarith
  have hσ21 : σ ^ 2 ≤ 1 := by nlinarith
  set r : Site l → Site l → ℝ := fun j x => (d.u j x).im with hrdef
  have hR : ∀ b, ∑ j, ((r j a + r j b) / 2) ^ 2 ≤ ε * σ ^ 2 := fun b => by
    have e : ∀ j, ((r j a + r j b) / 2) ^ 2 ≤ (r j a ^ 2 + r j b ^ 2) / 2 := fun j => by
      nlinarith [sq_nonneg (r j a - r j b)]
    calc _ ≤ ∑ j, (r j a ^ 2 + r j b ^ 2) / 2 := Finset.sum_le_sum fun j _ => e j
      _ = ((∑ j, r j a ^ 2) + ∑ j, r j b ^ 2) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
      _ ≤ (ε * σ ^ 2 + ε * σ ^ 2) / 2 := by linarith [hr a, hr b]
      _ = ε * σ ^ 2 := by ring
  have hs : ∀ b, |((d.v a).im + (d.v b).im) / 2 - (∑ i, (r i a - r i b) ^ 2) / 8| ≤
      (CL + ε / 2) * σ := fun b => by
    have e1 : |((d.v a).im + (d.v b).im) / 2| ≤ t1 := by
      rw [abs_div, abs_two]
      have := (abs_add_le (d.v a).im (d.v b).im).trans (add_le_add
        ((Complex.abs_im_le_norm _).trans (hv a)) ((Complex.abs_im_le_norm _).trans (hv b)))
      linarith
    have e2 : ∑ i, (r i a - r i b) ^ 2 ≤ 4 * (ε * σ ^ 2) := by
      calc _ ≤ ∑ i, (2 * r i a ^ 2 + 2 * r i b ^ 2) :=
            Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (r i a + r i b)]
        _ = 2 * (∑ i, r i a ^ 2) + 2 * ∑ i, r i b ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ 4 * (ε * σ ^ 2) := by linarith [hr a, hr b]
    have e3 : 0 ≤ ∑ i, (r i a - r i b) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have e4 : ε * σ ^ 2 ≤ ε * σ := mul_le_mul_of_nonneg_left hσ2 hε
    have e5 : |(∑ i, (r i a - r i b) ^ 2) / 8| = (∑ i, (r i a - r i b) ^ 2) / 8 :=
      abs_of_nonneg (by positivity)
    refine (abs_sub _ _).trans ?_
    rw [e5]
    linarith
  -- the four row bounds of `spat_row_core`
  have hY : ∑ b, ‖(d.C * d.Vc * d.C) a b +
        (((d.v a).im + (d.v b).im) / 2 - (∑ i, ((d.u i a).im - (d.u i b).im) ^ 2) / 8 : ℝ) *
          d.C a b +
        (∑ i, (((d.u i a).im + (d.u i b).im : ℝ) : ℂ) * d.Nxi i a b) / 2‖ ^ 2 ≤
      M * (3 * Cn * (1 + (CL + ε / 2) ^ 2 + ε)) * σ ^ 2 := by
    have eX : ∀ b, (∑ i, (((d.u i a).im + (d.u i b).im : ℝ) : ℂ) * d.Nxi i a b) / 2 =
        ∑ i, (((r i a + r i b) / 2 : ℝ) : ℂ) * d.Nxi i a b := fun b => by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring
    have eb : ∀ b, ‖(d.C * d.Vc * d.C) a b +
        (((d.v a).im + (d.v b).im) / 2 - (∑ i, ((d.u i a).im - (d.u i b).im) ^ 2) / 8 : ℝ) *
          d.C a b +
        (∑ i, (((d.u i a).im + (d.u i b).im : ℝ) : ℂ) * d.Nxi i a b) / 2‖ ^ 2 ≤
        3 * (‖(d.C * d.Vc * d.C) a b‖ ^ 2 + ((CL + ε / 2) * σ) ^ 2 * ‖d.C a b‖ ^ 2 +
          ε * σ ^ 2 * ∑ i, ‖d.Nxi i a b‖ ^ 2) := fun b => by
      refine (spat_norm3 _ _ _).trans ?_
      refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ?_) ?_) (by norm_num)
      · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have := hs b
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
      · rw [eX]
        exact (spat_rcs _ _).trans (mul_le_mul_of_nonneg_right (hR b)
          (Finset.sum_nonneg fun i _ => sq_nonneg _))
    calc _ ≤ ∑ b, 3 * (‖(d.C * d.Vc * d.C) a b‖ ^ 2 + ((CL + ε / 2) * σ) ^ 2 * ‖d.C a b‖ ^ 2 +
          ε * σ ^ 2 * ∑ i, ‖d.Nxi i a b‖ ^ 2) := Finset.sum_le_sum fun b _ => eb b
      _ = 3 * ((∑ b, ‖(d.C * d.Vc * d.C) a b‖ ^ 2) +
          ((CL + ε / 2) * σ) ^ 2 * (∑ b, ‖d.C a b‖ ^ 2) +
          ε * σ ^ 2 * ∑ b, ∑ i, ‖d.Nxi i a b‖ ^ 2) := by
        simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 3 * (M * (Cn * σ ^ 2) + ((CL + ε / 2) * σ) ^ 2 * (M * Cn) + ε * σ ^ 2 * (M * Cn)) := by
        have hNs : ∑ b, ∑ i, ‖d.Nxi i a b‖ ^ 2 ≤ M * Cn := by
          rw [Finset.sum_comm]
          calc _ ≤ ∑ i, M * d.rowW 6 (d.Nxi i) a := Finset.sum_le_sum fun i _ => h06 _
            _ = M * ∑ i, d.rowW 6 (d.Nxi i) a := by rw [Finset.mul_sum]
            _ ≤ M * Cn := mul_le_mul_of_nonneg_left rNxi hM0.le
        have hCs : ∑ b, ‖d.C a b‖ ^ 2 ≤ M * Cn :=
          (h06 _).trans (mul_le_mul_of_nonneg_left rC hM0.le)
        have hVs : ∑ b, ‖(d.C * d.Vc * d.C) a b‖ ^ 2 ≤ M * (Cn * σ ^ 2) := by
          rw [hrow0]
          exact mul_le_mul_of_nonneg_left rV hM0.le
        gcongr
      _ = M * (3 * Cn * (1 + (CL + ε / 2) ^ 2 + ε)) * σ ^ 2 := by ring
  have hrr : ∀ j b, (((d.u j a).im + (d.u j b).im) / 2 : ℝ) = (r j a + r j b) / 2 :=
    fun j b => rfl
  have hCsum : ∀ b, ∑ j, ((r j a + r j b) / 2) ^ 2 * ‖d.C a b‖ ^ 2 ≤
      ε * σ ^ 2 * ‖d.C a b‖ ^ 2 := fun b => by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hR b) (sq_nonneg _)
  have h1 : ∑ b, ∑ j, ‖d.Nxi j a b + (((d.u j a).im + (d.u j b).im) / 2 : ℝ) * d.C a b -
      d.N0 j a b‖ ^ 2 ≤ M * (2 * Cn * (1 + ε)) * σ ^ 2 := by
    have e : ∀ b j, ‖d.Nxi j a b + (((d.u j a).im + (d.u j b).im) / 2 : ℝ) * d.C a b -
        d.N0 j a b‖ ^ 2 ≤ 2 * ‖d.N1 j a b‖ ^ 2 +
          2 * (((r j a + r j b) / 2) ^ 2 * ‖d.C a b‖ ^ 2) := fun b j => by
      rw [hsplit, hrr]
      have := spat_norm2 (d.N1 j a b) ((((r j a + r j b) / 2 : ℝ) : ℂ) * d.C a b)
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
      calc _ = ‖d.N1 j a b + (((r j a + r j b) / 2 : ℝ) : ℂ) * d.C a b‖ ^ 2 := by
            congr 2
            ring
        _ ≤ _ := by linarith
    calc _ ≤ ∑ b, ∑ j, (2 * ‖d.N1 j a b‖ ^ 2 +
          2 * (((r j a + r j b) / 2) ^ 2 * ‖d.C a b‖ ^ 2)) :=
          Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun j _ => e b j
      _ = 2 * (∑ j, ∑ b, ‖d.N1 j a b‖ ^ 2) +
          2 * ∑ b, ∑ j, ((r j a + r j b) / 2) ^ 2 * ‖d.C a b‖ ^ 2 := by
        rw [Finset.sum_comm (f := fun j b => ‖d.N1 j a b‖ ^ 2)]
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2 * (M * (Cn * σ ^ 2)) + 2 * (ε * σ ^ 2 * (M * Cn)) := by
        have hA : ∑ j, ∑ b, ‖d.N1 j a b‖ ^ 2 ≤ M * (Cn * σ ^ 2) := by
          simp only [hrow0, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left rN1 hM0.le
        have hB : ∑ b, ∑ j, ((r j a + r j b) / 2) ^ 2 * ‖d.C a b‖ ^ 2 ≤ ε * σ ^ 2 * (M * Cn) := by
          refine (Finset.sum_le_sum fun b _ => hCsum b).trans ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left ((h06 _).trans
            (mul_le_mul_of_nonneg_left rC hM0.le)) (by positivity)
        linarith
      _ = M * (2 * Cn * (1 + ε)) * σ ^ 2 := by ring
  have h2 : ∑ b, ∑ j, (W b * (‖d.Nxi j a b + (((d.u j a).im + (d.u j b).im) / 2 : ℝ) *
      d.C a b‖ + ‖d.N0 j a b‖)) ^ 2 ≤ M * (Cn * (6 + 4 * ε)) := by
    have e : ∀ b j, (W b * (‖d.Nxi j a b + (((d.u j a).im + (d.u j b).im) / 2 : ℝ) *
        d.C a b‖ + ‖d.N0 j a b‖)) ^ 2 ≤ 4 * (W b * ‖d.Nxi j a b‖) ^ 2 +
          4 * (((r j a + r j b) / 2) ^ 2 * (W b * ‖d.C a b‖) ^ 2) +
          2 * (W b * ‖d.N0 j a b‖) ^ 2 := fun b j => by
      rw [hrr]
      have h := spat_norm2 (d.Nxi j a b) ((((r j a + r j b) / 2 : ℝ) : ℂ) * d.C a b)
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
      set x := ‖d.Nxi j a b + (((r j a + r j b) / 2 : ℝ) : ℂ) * d.C a b‖
      have hW0 : 0 ≤ W b ^ 2 := sq_nonneg _
      have h' : (x + ‖d.N0 j a b‖) ^ 2 ≤ 2 * x ^ 2 + 2 * ‖d.N0 j a b‖ ^ 2 := by
        nlinarith [sq_nonneg (x - ‖d.N0 j a b‖)]
      have h'' := mul_le_mul_of_nonneg_left (h'.trans (add_le_add
        (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)) le_rfl)) hW0
      calc _ = W b ^ 2 * (x + ‖d.N0 j a b‖) ^ 2 := by ring
        _ ≤ _ := h''
        _ = _ := by ring
    calc _ ≤ ∑ b, ∑ j, (4 * (W b * ‖d.Nxi j a b‖) ^ 2 +
          4 * (((r j a + r j b) / 2) ^ 2 * (W b * ‖d.C a b‖) ^ 2) +
          2 * (W b * ‖d.N0 j a b‖) ^ 2) :=
          Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun j _ => e b j
      _ = 4 * (∑ j, ∑ b, (W b * ‖d.Nxi j a b‖) ^ 2) +
          4 * (∑ b, (∑ j, ((r j a + r j b) / 2) ^ 2) * (W b * ‖d.C a b‖) ^ 2) +
          2 * ∑ j, ∑ b, (W b * ‖d.N0 j a b‖) ^ 2 := by
        rw [Finset.sum_comm (f := fun j b => (W b * ‖d.Nxi j a b‖) ^ 2),
          Finset.sum_comm (f := fun j b => (W b * ‖d.N0 j a b‖) ^ 2)]
        simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      _ ≤ 4 * (M * Cn) + 4 * (ε * (M * Cn)) + 2 * (M * Cn) := by
        have hA : ∑ j, ∑ b, (W b * ‖d.Nxi j a b‖) ^ 2 ≤ M * Cn := by
          simp only [hrow6, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left rNxi hM0.le
        have hB : ∑ j, ∑ b, (W b * ‖d.N0 j a b‖) ^ 2 ≤ M * Cn := by
          simp only [hrow6, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left rN0 hM0.le
        have hC : ∑ b, (∑ j, ((r j a + r j b) / 2) ^ 2) * (W b * ‖d.C a b‖) ^ 2 ≤
            ε * (M * Cn) := by
          calc _ ≤ ∑ b, ε * (W b * ‖d.C a b‖) ^ 2 :=
                Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right
                  ((hR b).trans (by nlinarith)) (sq_nonneg _)
            _ = ε * (M * d.rowW 6 d.C a) := by rw [← Finset.mul_sum, hrow6]
            _ ≤ ε * (M * Cn) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left rC hM0.le) hε
        linarith
      _ = M * (Cn * (6 + 4 * ε)) := by ring
  have hC : ∑ b, (W b * ‖d.C a b‖) ^ 2 ≤ M * Cn := by
    rw [hrow6]
    exact mul_le_mul_of_nonneg_left rC hM0.le
  have core := spat_row_core W (fun b => ‖d.C a b‖) (fun b => ‖(d.C * d.Vc * d.C) a b +
        (((d.v a).im + (d.v b).im) / 2 - (∑ i, ((d.u i a).im - (d.u i b).im) ^ 2) / 8 : ℝ) *
          d.C a b +
        (∑ i, (((d.u i a).im + (d.u i b).im : ℝ) : ℂ) * d.Nxi i a b) / 2‖)
    (fun b j => ‖d.Nxi j a b + (((d.u j a).im + (d.u j b).im) / 2 : ℝ) * d.C a b -
      d.N0 j a b‖)
    (fun b j => ‖d.Nxi j a b + (((d.u j a).im + (d.u j b).im) / 2 : ℝ) * d.C a b‖ +
      ‖d.N0 j a b‖) hM0.le hσ hCn (by positivity) (by positivity) (by positivity) hC hY h1 h2
  exact core

/-- `N(j) = N⁰(j) + N¹(j)`, from `ξ(j) = Z(j) − u(j)`. -/
private theorem spat_Nxi_split (d : RespData l) (hdet : IsUnit (1 - d.Qd).det) (j a b : Site l) :
    d.Nxi j a b = d.N0 j a b + d.N1 j a b := by
  have e : d.Nxi j = d.N0 j + d.N1 j := by
    simp only [RespData.Nxi, RespData.N0, RespData.N1, spat_xi d hdet j]
    have hdg : diagonal (d.Zdir j - d.u j) = diagonal (d.Zdir j) - diagonal (d.u j) :=
      (diagonal_sub _ _).symm
    rw [hdg, Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [e, Matrix.add_apply]

/-- `ρ_aa = 0`. -/
private theorem spat_rho_self (d : RespData l) (a : Site l) : d.rho a a = 0 := by
  simp [RespData.rho, torusDist, cyclicDist]

/-- (5.22): `ℛ`, `d𝒩` real symmetric and annihilating constants; row bound. -/
theorem resp_spatialEq (q J Ac KV KI : ℝ) (hq : 0 ≤ q ∧ q < 1) (hJ : 1 ≤ J) (hA : 1 ≤ Ac) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∃ m₀ : ℝ, ∀ (l : ℕ) [NeZero l] (E γ : ℝ) (p : (Site l → ℝ) × ℝ),
      0 < γ → p ∈ rootDomain E γ → m₀ ≤ 1 / γ →
      RespGuard (stateData E γ p) q J Ac KV KI 40 →
      (∀ a b, stateRes E γ p a b = stateRes E γ p b a) ∧
      (∀ a, ∑ b, stateRes E γ p a b = 0) ∧
      (∀ j a b, stateDN E γ p j a b = stateDN E γ p j b a) ∧
      (∀ j a, ∑ b, stateDN E γ p j a b = 0) ∧
      ∀ a, ∑ b, (1 + (stateData E γ p).rho a b) ^ 6 * |stateRes E γ p a b| ≤
        Cs * Real.sqrt (J * γ) * (stateData E γ p).mass a := by
  obtain ⟨Cn, hCn, mn, hn⟩ := resp_noiseRows q J Ac KV KI hq hJ hA
  obtain ⟨CL, hCL, mL, hL⟩ := resp_localDrift q J Ac KV KI hq hJ hA
  have h1q : 0 < 1 - q := by linarith [hq.2]
  set ε := 1 / (1 - q) ^ 2 with hε
  have hε0 : 0 ≤ ε := by positivity
  set K := 2 * Real.sqrt (Cn * (3 * Cn * (1 + (CL + ε / 2) ^ 2 + ε))) +
    Real.sqrt (2 * Cn * (1 + ε) * (Cn * (6 + 4 * ε))) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨2 * K + 1, by positivity, max J (max mn mL), ?_⟩
  intro l _ E γ p hγ hp hm₀ hguard
  obtain ⟨hm, hβ, hν, hG, -⟩ := spat_data hγ hp
  have hmγ : (stateData E γ p).m = 1 / γ := rfl
  have hJm : J ≤ (stateData E γ p).m := (le_max_left _ _).trans hm₀
  have hmn : mn ≤ (stateData E γ p).m :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hm₀
  have hmL : mL ≤ (stateData E γ p).m :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hm₀
  obtain ⟨-, -, hrows, hN1⟩ :=
    hn l (respHam p.1) E _ (spat_herm p.1) (spat_real p.1) hβ hmn hν hG hguard
  obtain ⟨-, t1, t2, ht2, ht, hv, -⟩ :=
    hL l (respHam p.1) E _ (spat_herm p.1) (spat_real p.1) hβ hmL hν hG hguard
  have hgap : AnalyticGap (analyticQ (stateData E γ p).G (stateData E γ p).β) q := hguard.1
  obtain ⟨-, -, -, -, -, -, -, -, hdet, -⟩ :=
    resp_markov (spat_herm p.1) (spat_real p.1) _ hm hβ hν hG hq hgap
  obtain ⟨-, hmass, -, -, -, -, -, -, -, hr, -⟩ := spat_setup hq hγ hp hgap hguard.2.1
  refine ⟨spat_Res_symm E γ p, spat_Res_rowsum hγ hp, spat_DN_symm E γ p,
    spat_DN_rowsum hγ hp, fun a => ?_⟩
  set d := stateData E γ p with hd
  set σ := Real.sqrt (J * γ) with hσ
  have hJγ : J / d.m = J * γ := by rw [hmγ]; field_simp
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ2 : σ ^ 2 = J * γ := Real.sq_sqrt (by positivity)
  have hσ1 : σ ≤ 1 := by
    rw [hσ, Real.sqrt_le_one]
    have : J * γ ≤ 1 := by
      rw [← hJγ, div_le_one hm]
      exact hJm
    exact this
  have hdet' : IsUnit (1 - d.Qd).det := hdet
  have hrow := spat_row_bound d a (Cn := Cn) (CL := CL) (ε := ε) (σ := σ) (t1 := t1) hm
    (hmass a) hCn.le hε0 hσ0 hσ1 (hrows a)
    (by rw [hσ2, ← hJγ, ← mul_div_assoc]; exact hN1 a)
    (fun j b => spat_Nxi_split d hdet' j a b)
    (fun x => by
      refine (hr x).trans (le_of_eq ?_)
      rw [hσ2, ← hJγ, hε]
      field_simp)
    hv (by rw [hσ, ← hJγ]; linarith)
  rw [← hK] at hrow
  -- the off-diagonal entries
  set W : Site l → ℝ := fun b => (1 + d.rho a b) ^ 6 with hW
  set F : Site l → ℝ := fun b => 2 * ‖d.C a b‖ *
      ‖(d.C * d.Vc * d.C) a b +
        (((d.v a).im + (d.v b).im) / 2 - (∑ i, ((d.u i a).im - (d.u i b).im) ^ 2) / 8 : ℝ) *
          d.C a b +
        (∑ i, (((d.u i a).im + (d.u i b).im : ℝ) : ℂ) * d.Nxi i a b) / 2‖ +
      ∑ j, ‖d.Nxi j a b + (((d.u j a).im + (d.u j b).im) / 2 : ℝ) * d.C a b - d.N0 j a b‖ *
        (‖d.Nxi j a b + (((d.u j a).im + (d.u j b).im) / 2 : ℝ) * d.C a b‖ +
          ‖d.N0 j a b‖) with hF
  have hW1 : ∀ b, 1 ≤ W b := fun b => by
    have : 0 ≤ d.rho a b := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    exact one_le_pow₀ (by linarith)
  have hWa : W a = 1 := by rw [hW]; dsimp only; rw [spat_rho_self, add_zero, one_pow]
  have hF0 : ∀ b, 0 ≤ F b := fun b => by positivity
  have hoff : ∀ b ∈ Finset.univ.erase a, W b * |stateRes E γ p a b| ≤ W b * (γ * F b) :=
    fun b hb => mul_le_mul_of_nonneg_left (spat_Res_le hγ hp (Finset.ne_of_mem_erase hb).symm)
      (by linarith [hW1 b])
  have hS : ∑ b ∈ Finset.univ.erase a, W b * |stateRes E γ p a b| ≤
      γ * (d.m * d.mass a * K * σ) := by
    calc _ ≤ ∑ b ∈ Finset.univ.erase a, W b * (γ * F b) := Finset.sum_le_sum hoff
      _ ≤ ∑ b, W b * (γ * F b) := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset _ _) fun b _ _ => mul_nonneg (by linarith [hW1 b])
            (mul_nonneg hγ.le (hF0 b))
      _ = γ * ∑ b, W b * F b := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
      _ ≤ γ * (d.m * d.mass a * K * σ) := mul_le_mul_of_nonneg_left hrow hγ.le
  have hdiag : |stateRes E γ p a a| ≤ ∑ b ∈ Finset.univ.erase a, W b * |stateRes E γ p a b| := by
    have h0 := spat_Res_rowsum hγ hp a
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h0
    have e : stateRes E γ p a a = -∑ b ∈ Finset.univ.erase a, stateRes E γ p a b := by
      linarith
    rw [e, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    nlinarith [hW1 b, abs_nonneg (stateRes E γ p a b)]
  have hγm : γ * d.m = 1 := by rw [hmγ]; field_simp
  have htot : ∑ b, W b * |stateRes E γ p a b| ≤ 2 * (K * σ * d.mass a) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hWa, one_mul]
    have e : γ * (d.m * d.mass a * K * σ) = K * σ * d.mass a := by
      calc _ = (γ * d.m) * (K * σ * d.mass a) := by ring
        _ = _ := by rw [hγm, one_mul]
    linarith
  have hpos : 0 ≤ σ * d.mass a := mul_nonneg hσ0 (hmass a).le
  calc ∑ b, (1 + d.rho a b) ^ 6 * |stateRes E γ p a b| ≤ 2 * (K * σ * d.mass a) := htot
    _ ≤ (2 * K + 1) * σ * d.mass a := by nlinarith

/-- (5.23): bracket rates of `d𝒩` for one test and for two tests. -/
theorem resp_bracketRates (q : ℝ) (hq : 0 ≤ q ∧ q < 1) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ (l : ℕ) [NeZero l] (E γ J Ac : ℝ) (p : (Site l → ℝ) × ℝ),
      0 < γ → p ∈ rootDomain E γ →
      AnalyticGap (analyticQ (stateData E γ p).G (stateData E γ p).β) q →
      (stateData E γ p).J 0 ≤ J →
      (∀ x, wNorm 4 (stateData E γ p).mass ((stateData E γ p).C *ᵥ x) ≤
        Ac ^ 2 * wNorm (4 / 3) (stateData E γ p).mass x) →
      ∀ f g : Site l → ℂ,
      (∀ a, ∑ j, ‖∑ b, ((stateDN E γ p j a b / (stateData E γ p).mass a : ℝ) : ℂ) * f b‖ ^ 2 ≤
        Cq * γ * (Real.sqrt J * Ac ^ 2 + J) * (stateData E γ p).varAt f a) ∧
      ∑ j, ‖∑ a, ∑ b, f a * (stateDN E γ p j a b : ℂ) * g b‖ ^ 2 ≤
        Cq * γ * ∑ x, (stateData E γ p).mass x * (stateData E γ p).varAt f x *
          (stateData E γ p).varAt g x := by
  have h1q : 0 < 1 - q := by linarith [hq.2]
  refine ⟨30 / (1 - q) ^ 2, by positivity, ?_⟩
  intro l _ E γ J Ac p hγ hp hgap hJ hA f g
  exact ⟨fun a => spat_line1 hq hγ hp hgap hJ hA f a, spat_line2 hq hγ hp hgap hJ f g⟩

end Anderson2D.Flow
