module

public import Anderson2D.Flow.BaseGenerator
public import Anderson2D.Flow.SmoothTests
public import Anderson2D.Flow.Spatial

/-!
# Spatial response for a general base matrix

The drift error and the noise coefficients of `ℒ` for `H₀ + diag Z`, the spatial equation (5.22),
the bracket rates (5.23) and the two smooth tests (5.26).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace Anderson2D.Flow

variable {l : ℕ} [NeZero l]

/-- The drift error `ℛ = 𝓛ℒ + ℒΓ⁻¹ℒ` of (5.22) at the state `p` for `H₀ + diag Z`. -/
def stateRes' (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (p : (Site l → ℝ) × ℝ) (a b : Site l) :
    ℝ :=
  (gen γ (fun p' => (((stateData' H0 E γ p').Lap a b : ℝ) : ℂ)) p).re +
    ((stateData' H0 E γ p).Lap * diagonal (fun x => 1 / (stateData' H0 E γ p).mass x) *
      (stateData' H0 E γ p).Lap) a b

/-- The noise coefficients `d𝒩(j) = n_j ℒ` of (5.22) at the state `p` for `H₀ + diag Z`. -/
def stateDN' (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (p : (Site l → ℝ) × ℝ)
    (j a b : Site l) : ℝ :=
  (noiseCoef γ (fun p' => (((stateData' H0 E γ p').Lap a b : ℝ) : ℂ)) p j).re

open Filter Topology ComplexConjugate



/-- `g` has derivative `d₁` at `0`, and its derivative near `0` has derivative `d₂` at `0`. -/
local macro "Jet2 " g:term:max ppSpace d₁:term:max ppSpace d₂:term:max : term =>
  `(∃ g' : ℝ → _, (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt $g (g' t) t) ∧ g' 0 = $d₁ ∧
    HasDerivAt g' $d₂ 0)

/-! ### Jets along a line -/

section Jet

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]

/-- The two derivatives of a jet are the first and second derivatives at `0`. -/
private theorem bsp_jet_deriv {g : ℝ → 𝕂} {d₁ d₂ : 𝕂} (h : Jet2 g d₁ d₂) :
    deriv g 0 = d₁ ∧ deriv (deriv g) 0 = d₂ := by
  obtain ⟨g', hev, h0, h2⟩ := h
  have he : deriv g =ᶠ[𝓝 0] g' := hev.mono fun t ht => ht.deriv
  refine ⟨by rw [he.eq_of_nhds, h0], ?_⟩
  rw [he.deriv_eq]
  exact h2.deriv

/-- A jet determines its two derivatives. -/
private theorem bsp_jet_unique {g : ℝ → 𝕂} {d₁ d₂ e₁ e₂ : 𝕂} (h : Jet2 g d₁ d₂)
    (h' : Jet2 g e₁ e₂) : d₁ = e₁ ∧ d₂ = e₂ := by
  obtain ⟨a1, a2⟩ := bsp_jet_deriv h
  obtain ⟨b1, b2⟩ := bsp_jet_deriv h'
  exact ⟨a1.symm.trans b1, a2.symm.trans b2⟩

/-- The jet of a constant. -/
private theorem bsp_jet_const (c : 𝕂) : Jet2 (fun _ : ℝ => c) 0 0 :=
  ⟨fun _ => 0, Eventually.of_forall fun _ => hasDerivAt_const _ _, rfl, hasDerivAt_const _ _⟩

/-- The jet of a sum. -/
private theorem bsp_jet_add {f g : ℝ → 𝕂} {f₁ f₂ g₁ g₂ : 𝕂} (hf : Jet2 f f₁ f₂)
    (hg : Jet2 g g₁ g₂) : Jet2 (fun t => f t + g t) (f₁ + g₁) (f₂ + g₂) := by
  obtain ⟨f', hfe, hf0, hf2⟩ := hf
  obtain ⟨g', hge, hg0, hg2⟩ := hg
  refine ⟨fun t => f' t + g' t, ?_, by beta_reduce; rw [hf0, hg0], hf2.add hg2⟩
  filter_upwards [hfe, hge] with t h1 h2
  exact h1.add h2

/-- The jet of a finite sum. -/
private theorem bsp_jet_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → 𝕂} {f₁ f₂ : ι → 𝕂}
    (hf : ∀ i, Jet2 (f i) (f₁ i) (f₂ i)) :
    Jet2 (fun t => ∑ i ∈ s, f i t) (s.sum f₁) (s.sum f₂) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bsp_jet_const (0 : 𝕂)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact bsp_jet_add (hf i) ih

/-- The jet of a product. -/
private theorem bsp_jet_mul {f g : ℝ → 𝕂} {f₁ f₂ g₁ g₂ : 𝕂} (hf : Jet2 f f₁ f₂)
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
private theorem bsp_jet_mul' {f g : ℝ → 𝕂} {f₀ g₀ f₁ f₂ g₁ g₂ : 𝕂} (hf : Jet2 f f₁ f₂)
    (hg : Jet2 g g₁ g₂) (hf0 : f 0 = f₀) (hg0 : g 0 = g₀) :
    Jet2 (fun t => f t * g t) (f₁ * g₀ + f₀ * g₁) (f₂ * g₀ + 2 * (f₁ * g₁) + f₀ * g₂) := by
  subst hf0 hg0
  exact bsp_jet_mul hf hg

/-- Along a line, a `C²` function has the jet given by its first two directional derivatives. -/
private theorem bsp_jet_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → 𝕂}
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
private theorem bsp_hasDeriv_conj {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun t => conj (f t)) (conj f') t := by
  have := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
  exact this

/-- The jet of the complex conjugate. -/
private theorem bsp_jet_conj {f : ℝ → ℂ} {f₁ f₂ : ℂ} (hf : Jet2 f f₁ f₂) :
    Jet2 (fun t => conj (f t)) (conj f₁) (conj f₂) := by
  obtain ⟨f', hfe, hf0, hf2⟩ := hf
  refine ⟨fun t => conj (f' t), ?_, by beta_reduce; rw [hf0], bsp_hasDeriv_conj hf2⟩
  filter_upwards [hfe] with t h1
  exact bsp_hasDeriv_conj h1

/-! ### Rules for the noise coefficients and the generator -/

omit [NeZero l] in
/-- Along `Z_j` from `p`, the state at `t = 0` is `p`. -/
private theorem bsp_line0 (p : (Site l → ℝ) × ℝ) (v : Site l → ℝ) :
    (p.1 + (0 : ℝ) • v, p.2) = p := by
  simp

/-- A smooth function of the state is smooth in `Z` at fixed `s`. -/
private theorem bsp_slice {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- The directional derivatives of a smooth function of the state, read off a jet along `Z_j`. -/
private theorem bsp_jet_vals {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (j : Site l) {d₁ d₂ : ℂ}
    (h : Jet2 (fun t : ℝ => F (p.1 + t • Pi.single j (1 : ℝ), p.2)) d₁ d₂) :
    fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single j 1) = d₁ ∧
      iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 (fun _ => Pi.single j 1) = d₂ :=
  bsp_jet_unique (bsp_jet_line (bsp_slice hF) _) h

/-- The derivative in `s` of a smooth function of the state. -/
private theorem bsp_hasDeriv_s {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) :
    HasDerivAt (fun s => F (p.1, s)) (deriv (fun s => F (p.1, s)) p.2) p.2 :=
  ((hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
    (by norm_num)).hasDerivAt

/-- The product rule: `n_j(FG) = n_j F·G + F·n_j G` and
`𝓛(FG) = 𝓛F·G + F·𝓛G + ∑_j n_j F·n_j G`. -/
private theorem bsp_mul_rule {γ : ℝ} (hγ : 0 < γ) {F G : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) :
    (∀ j, noiseCoef γ (fun p' => F p' * G p') p j =
      noiseCoef γ F p j * G p + F p * noiseCoef γ G p j) ∧
    gen γ (fun p' => F p' * G p') p =
      gen γ F p * G p + F p * gen γ G p + ∑ j, noiseCoef γ F p j * noiseCoef γ G p j := by
  have hFG : ContDiffAt ℝ 2 (fun p' => F p' * G p') p := hF.mul hG
  have hv := fun j => bsp_jet_vals hFG j (bsp_jet_mul'
    (bsp_jet_line (bsp_slice hF) (Pi.single j 1))
    (bsp_jet_line (bsp_slice hG) (Pi.single j 1)) (by rw [bsp_line0]) (by rw [bsp_line0]))
  have hs := (bsp_hasDeriv_s hF).fun_mul (bsp_hasDeriv_s hG)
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
private theorem bsp_sum_rule {γ : ℝ} {ι : Type*} (s : Finset ι)
    {F : ι → (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ} (hF : ∀ i, ContDiffAt ℝ 2 (F i) p) :
    (∀ j, noiseCoef γ (fun p' => ∑ i ∈ s, F i p') p j = ∑ i ∈ s, noiseCoef γ (F i) p j) ∧
    gen γ (fun p' => ∑ i ∈ s, F i p') p = ∑ i ∈ s, gen γ (F i) p := by
  have hS : ContDiffAt ℝ 2 (fun p' => ∑ i ∈ s, F i p') p := ContDiffAt.sum fun i _ => hF i
  have hv := fun j => bsp_jet_vals hS j (bsp_jet_sum s fun i =>
    bsp_jet_line (bsp_slice (hF i)) (Pi.single j 1))
  have hs : HasDerivAt (fun s' => ∑ i ∈ s, F i (p.1, s'))
      (∑ i ∈ s, deriv (fun s' => F i (p.1, s')) p.2) p.2 :=
    HasDerivAt.fun_sum fun i _ => bsp_hasDeriv_s (hF i)
  refine ⟨fun j => ?_, ?_⟩
  · simp only [noiseCoef]
    rw [(hv j).1, Finset.mul_sum]
  · simp only [gen]
    rw [hs.deriv]
    simp only [fun j => (hv j).2]
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- The noise coefficient and the generator of a constant vanish. -/
private theorem bsp_const_rule (γ : ℝ) (c : ℂ) (p : (Site l → ℝ) × ℝ) :
    (∀ j, noiseCoef γ (fun _ => c) p j = 0) ∧ gen γ (fun _ => c) p = 0 := by
  refine ⟨fun j => by simp [noiseCoef], ?_⟩
  simp [gen, iteratedFDeriv_const_of_ne two_ne_zero]

/-- The noise coefficient and the generator depend only on the germ at the state. -/
private theorem bsp_congr (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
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
private theorem bsp_conj_rule (γ : ℝ) {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) :
    (∀ j, noiseCoef γ (fun p' => conj (F p')) p j = conj (noiseCoef γ F p j)) ∧
    gen γ (fun p' => conj (F p')) p = conj (gen γ F p) := by
  have hc : ContDiffAt ℝ 2 (fun p' => conj (F p')) p :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp p hF
  have hv := fun j => bsp_jet_vals hc j (bsp_jet_conj (bsp_jet_line (bsp_slice hF)
    (Pi.single j 1)))
  have hs : HasDerivAt (fun s => conj (F (p.1, s))) (conj (deriv (fun s => F (p.1, s)) p.2))
      p.2 := bsp_hasDeriv_conj (bsp_hasDeriv_s hF)
  refine ⟨fun j => ?_, ?_⟩
  · simp only [noiseCoef, (hv j).1, map_mul, Complex.conj_ofReal]
  · simp only [gen, hs.deriv, fun j => (hv j).2, map_add, map_mul, map_sum, Complex.conj_ofReal]

/-! ### The frozen state as a function of the state -/

omit [NeZero l] in
/-- A real symmetric matrix is symmetric. -/
private theorem bsp_transpose {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) :
    H0ᵀ = H0 := by
  ext x y
  rw [transpose_apply]
  have h := hH.1.apply x y
  apply Complex.ext
  · rw [← h]
    simp
  · rw [hH.2 y x, hH.2 x y]

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal is Hermitian. -/
private theorem bsp_herm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : (respHam' H0 Z).IsHermitian :=
  hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal has real entries. -/
private theorem bsp_real {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : ∀ x z, (respHam' H0 Z x z).im = 0 := by
  intro x z
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [hH.2 x z, h2, add_zero]

/-! ### The domain of states and the root field -/

/-- The row bound `∑_x |(M v)_x|² ≤ (∑_{x,z} |M_xz|²) ∑_z |v_z|²` (Frobenius). -/
private theorem bsp_frob (M : Matrix (Site l) (Site l) ℂ) (v : Site l → ℂ) :
    ∑ x, ‖(M *ᵥ v) x‖ ^ 2 ≤ (∑ x, ∑ z, ‖M x z‖ ^ 2) * ∑ z, ‖v z‖ ^ 2 := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  have h1 : ‖(M *ᵥ v) x‖ ≤ ∑ z, ‖M x z‖ * ‖v z‖ := by
    simp only [mulVec, dotProduct]
    refine (norm_sum_le _ _).trans_eq ?_
    exact Finset.sum_congr rfl fun z _ => norm_mul _ _
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- A perturbation of small Frobenius norm keeps an analytic gap below `1`. -/
private theorem bsp_gap_perturb {Q Q' : Matrix (Site l) (Site l) ℂ} {q₀ t ε : ℝ}
    (hgap : AnalyticGap Q q₀) (ht : 0 < t) (hε : 0 ≤ ε)
    (hF : ∑ x, ∑ z, ‖Q' x z - Q x z‖ ^ 2 ≤ ε) :
    AnalyticGap Q' (Real.sqrt ((1 + t) * q₀ ^ 2 + (1 + 1 / t) * ε)) := by
  intro v
  have hu : t * (1 / t) = 1 := mul_one_div_cancel ht.ne'
  have hu0 : 0 < 1 / t := one_div_pos.mpr ht
  have hpt : ∀ x, ‖(Q' *ᵥ v) x‖ ^ 2 ≤
      (1 + t) * ‖(Q *ᵥ v) x‖ ^ 2 + (1 + 1 / t) * ‖((Q' - Q) *ᵥ v) x‖ ^ 2 := fun x => by
    have he : (Q' *ᵥ v) x = (Q *ᵥ v) x + ((Q' - Q) *ᵥ v) x := by
      rw [sub_mulVec, Pi.sub_apply]
      ring
    have htri := norm_add_le ((Q *ᵥ v) x) (((Q' - Q) *ᵥ v) x)
    rw [← he] at htri
    set a := ‖(Q *ᵥ v) x‖
    set b := ‖((Q' - Q) *ᵥ v) x‖
    have h0 : 0 ≤ ‖(Q' *ᵥ v) x‖ := norm_nonneg _
    have hsq := pow_le_pow_left₀ h0 htri 2
    nlinarith [mul_nonneg hu0.le (sq_nonneg (t * a - b))]
  have hS : 0 ≤ ∑ x, ‖v x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hfro := bsp_frob (Q' - Q) v
  simp only [Matrix.sub_apply] at hfro
  have h2 : ∑ x, ‖((Q' - Q) *ᵥ v) x‖ ^ 2 ≤ ε * ∑ x, ‖v x‖ ^ 2 :=
    hfro.trans (mul_le_mul_of_nonneg_right hF hS)
  rw [Real.sq_sqrt (by positivity)]
  calc ∑ x, ‖(Q' *ᵥ v) x‖ ^ 2
      ≤ ∑ x, ((1 + t) * ‖(Q *ᵥ v) x‖ ^ 2 + (1 + 1 / t) * ‖((Q' - Q) *ᵥ v) x‖ ^ 2) :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = (1 + t) * (∑ x, ‖(Q *ᵥ v) x‖ ^ 2) + (1 + 1 / t) * ∑ x, ‖((Q' - Q) *ᵥ v) x‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (1 + t) * (q₀ ^ 2 * ∑ x, ‖v x‖ ^ 2) + (1 + 1 / t) * (ε * ∑ x, ‖v x‖ ^ 2) := by
        gcongr
        exact hgap v
    _ = ((1 + t) * q₀ ^ 2 + (1 + 1 / t) * ε) * ∑ x, ‖v x‖ ^ 2 := by ring

/-- Near a state of `𝒰` the root field is a smooth map and the state stays in `𝒰`. -/
private theorem bsp_local {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) {p₀ : (Site l → ℝ) × ℝ}
    (hp₀ : p₀ ∈ rootDomain' H0 E γ) :
    ∃ g : (Site l → ℝ) × ℝ → (Site l → ℂ), ContDiffAt ℝ (⊤ : ℕ∞) g p₀ ∧
      ∀ᶠ p in nhds p₀, p ∈ rootDomain' H0 E γ ∧ rootField' H0 E γ p = g p := by
  obtain ⟨ν₀, q₀, hr, hq0, hq1, hgap⟩ := hp₀
  set Z₀ := p₀.1
  set β₀ := remVar γ p₀.2
  have hβ₀ : 0 < β₀ := mul_pos hγ (Real.exp_pos _)
  obtain ⟨U, hU, f, hf, hf0, hfr⟩ :=
    positiveRoot_localBranch (bsp_herm hH Z₀) (bsp_real hH Z₀) hβ₀ ⟨hq0, hq1⟩ hr hgap
  set Ψ : (Site l → ℝ) × ℝ → (Site l → ℝ) × ℝ := fun p => (p.1 - Z₀, remVar γ p.2) with hΨdef
  have hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ :=
    (contDiff_fst.sub contDiff_const).prodMk
      (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))
  have hΨ0 : Ψ p₀ = (0, β₀) := by simp [hΨdef, β₀, Z₀]
  have hU' : U ∈ nhds (Ψ p₀) := by rwa [hΨ0]
  have hUΨ : ∀ᶠ p in nhds p₀, Ψ p ∈ U := hΨ.continuous.continuousAt.preimage_mem_nhds hU'
  have hHp : ∀ p : (Site l → ℝ) × ℝ,
      respHam' H0 Z₀ + diagonal (fun x => (((Ψ p).1 x : ℝ) : ℂ)) = respHam' H0 p.1 := fun p => by
    ext x z
    by_cases h : x = z
    · subst h
      simp [respHam', hΨdef]
    · simp [respHam', hΨdef, diagonal_apply_ne _ h]
  have hroot : ∀ᶠ p in nhds p₀, IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (f (Ψ p)) :=
    hUΨ.mono fun p hp => by
      have := hfr _ hp
      rwa [hHp] at this
  -- continuity of `Q` along the branch
  set K : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ :=
    fun p => fieldPencil (respHam' H0 p.1) E (remVar γ p.2) (f (Ψ p)) with hKdef
  set Qp : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ :=
    fun p => analyticQ (K p)⁻¹ (remVar γ p.2) with hQdef
  have hfΨ : f (Ψ p₀) = ν₀ := by rw [hΨ0, hf0]
  have hK0 : K p₀ = fieldPencil (respHam' H0 Z₀) E β₀ ν₀ := by simp only [hKdef, hfΨ, Z₀, β₀]
  have hQ0 : Qp p₀ = analyticQ (fieldPencil (respHam' H0 Z₀) E β₀ ν₀)⁻¹ β₀ := by
    simp only [hQdef, hK0, β₀]
  have hfc : ContinuousAt (fun p => f (Ψ p)) p₀ :=
    ((hf.contDiffAt hU').continuousAt).comp hΨ.continuous.continuousAt
  have hβc : Continuous fun p : (Site l → ℝ) × ℝ => remVar γ p.2 :=
    continuous_const.mul (Real.continuous_exp.comp continuous_snd.neg)
  have hHc : Continuous fun p : (Site l → ℝ) × ℝ => respHam' H0 p.1 :=
    continuous_const.add (Continuous.matrix_diagonal
      (continuous_pi fun x => Complex.continuous_ofReal.comp
        ((continuous_apply x).comp continuous_fst)))
  have hKc : ContinuousAt K p₀ := by
    have hd : ContinuousAt (fun p => diagonal (f (Ψ p))) p₀ := by
      have hdc : Continuous fun w : Site l → ℂ => diagonal w :=
        Continuous.matrix_diagonal continuous_id
      exact hdc.continuousAt.comp hfc
    exact ((hHc.continuousAt.sub continuous_const.continuousAt).sub
      ((Complex.continuous_ofReal.comp hβc).continuousAt.smul hd))
  have hdet : (K p₀).det ≠ 0 := by
    rw [hK0]
    exact isUnit_iff_ne_zero.mp hr.1
  have hinvc : ContinuousAt (fun p => (K p)⁻¹) p₀ := by
    refine (continuousAt_matrix_inv _ ?_).comp hKc
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  have hQc : ∀ x z, ContinuousAt (fun p => Qp p x z) p₀ := fun x z => by
    have hentry : Continuous fun M : Matrix (Site l) (Site l) ℂ => M x z :=
      (continuous_apply z).comp (continuous_apply x)
    have he : ContinuousAt (fun p => (K p)⁻¹ x z) p₀ := hentry.continuousAt.comp hinvc
    exact (Complex.continuous_ofReal.comp hβc).continuousAt.mul (he.pow 2)
  set Fp : (Site l → ℝ) × ℝ → ℝ := fun p => ∑ x, ∑ z, ‖Qp p x z - Qp p₀ x z‖ ^ 2 with hFdef
  have hFc : ContinuousAt Fp p₀ := by
    have : ∀ x z, ContinuousAt (fun p => ‖Qp p x z - Qp p₀ x z‖ ^ 2) p₀ :=
      fun x z => ((hQc x z).sub continuousAt_const).norm.pow 2
    exact tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun z _ => this x z
  have hF0 : Fp p₀ = 0 := by simp [hFdef]
  have hq2 : q₀ ^ 2 < 1 := by nlinarith
  set t : ℝ := (1 - q₀ ^ 2) / 2 with htdef
  have ht : 0 < t := by rw [htdef]; linarith
  set ε : ℝ := (1 - q₀ ^ 2) / 4 / (1 + 1 / t) with hεdef
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have hFε : ∀ᶠ p in nhds p₀, Fp p < ε := hFc.eventually (gt_mem_nhds (by rw [hF0]; exact hε))
  set q' := Real.sqrt ((1 + t) * q₀ ^ 2 + (1 + 1 / t) * ε) with hq'def
  have hq'0 : 0 ≤ q' := Real.sqrt_nonneg _
  have hq'1 : q' < 1 := by
    rw [hq'def, Real.sqrt_lt' one_pos, one_pow]
    have he : (1 + 1 / t) * ε = (1 - q₀ ^ 2) / 4 := by
      rw [hεdef]
      field_simp
    rw [he, htdef]
    nlinarith [sq_nonneg q₀]
  refine ⟨fun p => f (Ψ p), (hf.contDiffAt hU').comp p₀ hΨ.contDiffAt, ?_⟩
  filter_upwards [hroot, hFε] with p h1 h2
  have hg : AnalyticGap (Qp p) q' :=
    bsp_gap_perturb (by rw [hQ0]; exact hgap) ht hε.le h2.le
  exact rootField_eq' hH ⟨h1, hq'0, hq'1, hg⟩ hγ

/-- `𝒰` is a neighbourhood of each of its states. -/
private theorem bsp_nhds {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    ∀ᶠ p' in nhds p, p' ∈ rootDomain' H0 E γ := by
  obtain ⟨g, -, hg⟩ := bsp_local hH hγ hp
  exact hg.mono fun p' hp' => hp'.1

/-- The root field is smooth at a state of `𝒰`. -/
private theorem bsp_smooth_fun {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    ContDiffAt ℝ 2 (rootField' H0 E γ) p := by
  obtain ⟨g, hgc, hg⟩ := bsp_local hH hγ hp
  exact (hgc.congr_of_eventuallyEq (hg.mono fun p hp => hp.2)).of_le
    (by exact WithTop.coe_le_coe.mpr le_top)

/-- At a state of `𝒰` the root field is a gapped positive root. -/
private theorem bsp_root {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p) ∧
      ∃ q, 0 ≤ q ∧ q < 1 ∧ AnalyticGap (analyticQ (stateG' H0 E γ p) (remVar γ p.2)) q := by
  obtain ⟨ν, q, hν⟩ := hp
  have he := (rootField_eq' hH hν hγ).2
  refine ⟨he ▸ hν.1, q, hν.2.1, hν.2.2.1, ?_⟩
  unfold stateG'
  rw [he]
  exact hν.2.2.2

omit [NeZero l] in
/-- The pencil of a state is the base part plus a diagonal. -/
private theorem bsp_pencil (H0 : Matrix (Site l) (Site l) ℂ) (Z : Site l → ℝ) (E β : ℝ)
    (ν : Site l → ℂ) :
    fieldPencil (respHam' H0 Z) E β ν = (H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((Z x : ℝ) : ℂ) - (β : ℂ) * ν x) := by
  ext x z
  by_cases h : x = z
  · subst h
    simp [fieldPencil, respHam']
    ring
  · simp [fieldPencil, respHam', h, one_apply_ne h]

/-- The resolvent of a state through the pencil. -/
private theorem bsp_stateG (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) :
    stateG' H0 E γ p = ((H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((p.1 x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * rootField' H0 E γ p x))⁻¹ := by
  rw [stateG', bsp_pencil]

/-- The resolvent of every state is symmetric. -/
private theorem bsp_G_symm (H0 : Matrix (Site l) (Site l) ℂ) (hH : RealSym H0) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) (a b : Site l) :
    stateG' H0 E γ p b a = stateG' H0 E γ p a b := by
  rw [bsp_stateG]
  set M := (H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((p.1 x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * rootField' H0 E γ p x) with hM
  have hT : Mᵀ = M := by
    rw [hM, transpose_add, transpose_sub, transpose_smul, transpose_one, diagonal_transpose,
      bsp_transpose hH]
  have h := congrFun (congrFun (transpose_nonsing_inv M) a) b
  rw [hT, transpose_apply] at h
  exact h

/-- The matrix `C` of every state is symmetric. -/
private theorem bsp_C_symm (H0 : Matrix (Site l) (Site l) ℂ) (hH : RealSym H0) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) (a b : Site l) :
    (stateData' H0 E γ p).C b a = (stateData' H0 E γ p).C a b := by
  simp only [RespData.C, of_apply]
  have h : (stateData' H0 E γ p).G b a = (stateData' H0 E γ p).G a b := bsp_G_symm H0 hH E γ p a b
  rw [h]
  ring

/-- The generator `ℒ` of every state is symmetric. -/
private theorem bsp_Lap_symm (H0 : Matrix (Site l) (Site l) ℂ) (hH : RealSym H0) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) (a b : Site l) :
    (stateData' H0 E γ p).Lap b a = (stateData' H0 E γ p).Lap a b := by
  simp only [RespData.Lap, Matrix.sub_apply, diagonal_apply, of_apply, RespData.T0,
    bsp_C_symm H0 hH E γ p a b]
  by_cases h : a = b
  · subst h
    rfl
  · simp [h, Ne.symm h]

/-- The data of a state of `𝒰` satisfy the hypotheses of the frozen-state lemmas. -/
private theorem bsp_data {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) :
    0 < (stateData' H0 E γ p).m ∧ 0 < (stateData' H0 E γ p).β ∧
      IsPositiveRoot (respHam' H0 p.1) E (stateData' H0 E γ p).β (stateData' H0 E γ p).ν ∧
      (stateData' H0 E γ p).G =
        (fieldPencil (respHam' H0 p.1) E (stateData' H0 E γ p).β (stateData' H0 E γ p).ν)⁻¹ ∧
      ∃ q, 0 ≤ q ∧ q < 1 ∧
        AnalyticGap (analyticQ (stateData' H0 E γ p).G (stateData' H0 E γ p).β) q :=
  ⟨one_div_pos.mpr hγ, mul_pos hγ (Real.exp_pos _), (bsp_root hH hγ hp).1, rfl,
    (bsp_root hH hγ hp).2⟩

/-- On `𝒰` the rows of `ℒ` sum to zero. -/
private theorem bsp_Lap_rowsum {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (a : Site l) : ∑ b, (stateData' H0 E γ p).Lap a b = 0 := by
  obtain ⟨hm, hβ, hν, hG, q, hq0, hq1, hgap⟩ := bsp_data hH hγ hp
  obtain ⟨-, -, -, -, -, hsum, hmass, -⟩ :=
    resp_markov (bsp_herm hH p.1) (bsp_real hH p.1) _ hm hβ hν hG ⟨hq0, hq1⟩ hgap
  set d := stateData' H0 E γ p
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
private theorem bsp_stateG_smooth {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (a b : Site l) :
    ContDiffAt ℝ 2 (fun p' => stateG' H0 E γ p' a b) p := by
  set D : (Site l → ℂ) →L[ℝ] Matrix (Site l) (Site l) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Site l) ℝ ℂ)
  set A := H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)
  set w : (Site l → ℝ) × ℝ → Site l → ℂ := fun p' x => ((p'.1 x : ℝ) : ℂ) -
    (remVar γ p'.2 : ℂ) * rootField' H0 E γ p' x with hw
  have hν : ContDiffAt ℝ 2 (rootField' H0 E γ) p := bsp_smooth_fun hH hγ hp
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
    have := (bsp_root hH hγ hp).1.1
    rw [bsp_pencil] at this
    exact (Matrix.isUnit_iff_isUnit_det _).mpr this
  have hinv : ContDiffAt ℝ 2 Ring.inverse (A + D (w p)) := by
    have := contDiffAt_ringInverse ℝ (n := 2) hU.unit
    rwa [hU.unit_spec] at this
  have hc :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)).contDiff.contDiffAt.comp
      p (hinv.comp p hK)
  have hfun : (fun p' => stateG' H0 E γ p' a b) =
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)) ∘
        (Ring.inverse ∘ fun p' => A + D (w p')) := by
    funext p'
    simp [D, w, A, bsp_stateG, nonsing_inv_eq_ringInverse]
  rw [hfun]
  exact hc

end InverseSmooth

/-- Near a positive point the square root is `exp (log x / 2)`. -/
private theorem bsp_sqrt_eq {x : ℝ} (hx : 0 < x) : Real.sqrt x = Real.exp (Real.log x / 2) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  ring_nf

/-- The square root is smooth at a positive point. -/
private theorem bsp_sqrt_smooth {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 2 Real.sqrt x := by
  have h : ContDiffAt ℝ 2 (fun y => Real.exp (Real.log y / 2)) x :=
    Real.contDiff_exp.contDiffAt.comp x ((Real.contDiffAt_log.2 hx.ne').div_const 2)
  exact h.congr_of_eventuallyEq ((lt_mem_nhds hx).mono fun y hy => bsp_sqrt_eq hy)

/-- `y_a` is smooth at a state of `𝒰`. -/
private theorem bsp_y_smooth {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (a : Site l) :
    ContDiffAt ℝ 2 (fun p' => (rootField' H0 E γ p' a).im) p := by
  have h : ContDiffAt ℝ 2 (fun p' => rootField' H0 E γ p' a) p :=
    contDiffAt_pi.1 (bsp_smooth_fun hH hγ hp) a
  exact Complex.imCLM.contDiff.contDiffAt.comp p h

/-- The entries of `C` are smooth at a state of `𝒰`. -/
private theorem bsp_C_smooth {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (a b : Site l) :
    ContDiffAt ℝ 2 (fun p' => (stateData' H0 E γ p').C a b) p := by
  have hy : ∀ x, 0 < (rootField' H0 E γ p x).im := (bsp_root hH hγ hp).1.2.2
  have hBs : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p :=
    (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))).contDiffAt
  have hSs : ∀ x, ContDiffAt ℝ 2 (fun p' => ((Real.sqrt (rootField' H0 E γ p' x).im : ℝ) : ℂ)) p :=
    fun x => Complex.ofRealCLM.contDiff.contDiffAt.comp p
      ((bsp_sqrt_smooth (hy x)).comp p (bsp_y_smooth hH hγ hp x))
  exact ((hBs.mul (hSs a)).mul (bsp_stateG_smooth hH hγ hp a b)).mul (hSs b)

/-- The entries of `ℒ` are smooth at a state of `𝒰`. -/
private theorem bsp_Lap_smooth {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (a b : Site l) :
    ContDiffAt ℝ 2 (fun p' => (((stateData' H0 E γ p').Lap a b : ℝ) : ℂ)) p := by
  have hfun : (fun p' => (stateData' H0 E γ p').Lap a b) = fun p' =>
      (if a = b then remVar γ p'.2 / (1 / γ) * (rootField' H0 E γ p' a).im ^ 2 else 0) -
        ‖(stateData' H0 E γ p').C a b‖ ^ 2 / (1 / γ) := by
    funext p'
    simp only [RespData.Lap, Matrix.sub_apply, diagonal_apply, of_apply, RespData.T0]
    split_ifs with h
    · subst h
      rfl
    · rfl
  have hr : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => remVar γ p'.2 / (1 / γ)) p :=
    ((contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg)).div_const _).contDiffAt
  have hN : ContDiffAt ℝ 2 (fun p' => ‖(stateData' H0 E γ p').C a b‖ ^ 2 / (1 / γ)) p := by
    have hC := bsp_C_smooth hH hγ hp a b
    have h0 : ContDiffAt ℝ 2 (fun p' => ((stateData' H0 E γ p').C a b *
        conj ((stateData' H0 E γ p').C a b)).re) p :=
      Complex.reCLM.contDiff.contDiffAt.comp p
        (hC.mul (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp p hC))
    have he : (fun p' => ((stateData' H0 E γ p').C a b * conj ((stateData' H0 E γ p').C a b)).re) =
        fun p' => ‖(stateData' H0 E γ p').C a b‖ ^ 2 := funext fun p' => by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact (he ▸ h0).div_const _
  have hR : ContDiffAt ℝ 2 (fun p' => (stateData' H0 E γ p').Lap a b) p := by
    rw [hfun]
    split_ifs
    · exact (hr.mul ((bsp_y_smooth hH hγ hp a).pow 2)).sub hN
    · exact contDiffAt_const.sub hN
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp p hR

/-! ### Symmetry and zero row sums -/

/-- The rule for a constant multiple. -/
private theorem bsp_smul_rule {γ : ℝ} (hγ : 0 < γ) (c : ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    (∀ j, noiseCoef γ (fun p' => c * F p') p j = c * noiseCoef γ F p j) ∧
    gen γ (fun p' => c * F p') p = c * gen γ F p := by
  have h := bsp_mul_rule hγ (contDiffAt_const (c := c)) hF
  have h0 := bsp_const_rule γ c p
  refine ⟨fun j => ?_, ?_⟩
  · rw [h.1 j, h0.1 j]
    ring
  · rw [h.2, h0.2]
    simp [h0.1]

/-- The rule for `|F|² = F F̄`. -/
private theorem bsp_normSq_rule {γ : ℝ} (hγ : 0 < γ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    (∀ j, noiseCoef γ (fun p' => F p' * conj (F p')) p j =
      noiseCoef γ F p j * conj (F p) + F p * conj (noiseCoef γ F p j)) ∧
    gen γ (fun p' => F p' * conj (F p')) p =
      gen γ F p * conj (F p) + F p * conj (gen γ F p) +
        ∑ j, noiseCoef γ F p j * conj (noiseCoef γ F p j) := by
  have hc : ContDiffAt ℝ 2 (fun p' => conj (F p')) p :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp p hF
  have h := bsp_mul_rule hγ hF hc
  have hk := bsp_conj_rule γ hF
  refine ⟨fun j => by rw [h.1 j, hk.1 j], ?_⟩
  rw [h.2, hk.2]
  simp only [hk.1]

/-- `ℛ` is symmetric. -/
private theorem bsp_Res_symm (H0 : Matrix (Site l) (Site l) ℂ) (hH : RealSym H0) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) (a b : Site l) :
    stateRes' H0 E γ p a b = stateRes' H0 E γ p b a := by
  have hf : (fun p' => (((stateData' H0 E γ p').Lap a b : ℝ) : ℂ)) =
      fun p' => (((stateData' H0 E γ p').Lap b a : ℝ) : ℂ) :=
    funext fun p' => by rw [bsp_Lap_symm H0 hH]
  have hL : (stateData' H0 E γ p).Lapᵀ = (stateData' H0 E γ p).Lap := by
    ext x z
    rw [transpose_apply, bsp_Lap_symm H0 hH]
  have hM : ((stateData' H0 E γ p).Lap * diagonal (fun x => 1 / (stateData' H0 E γ p).mass x) *
      (stateData' H0 E γ p).Lap)ᵀ = (stateData' H0 E γ p).Lap *
        diagonal (fun x => 1 / (stateData' H0 E γ p).mass x) * (stateData' H0 E γ p).Lap := by
    rw [transpose_mul, transpose_mul, hL, diagonal_transpose, Matrix.mul_assoc]
  have h2 := congrFun (congrFun hM b) a
  rw [transpose_apply] at h2
  rw [stateRes', stateRes', hf, h2]

/-- Near a state of `𝒰` the rows of `ℒ` sum to zero. -/
private theorem bsp_rowsum_ev {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (a : Site l) :
    (fun p' => ∑ b, (((stateData' H0 E γ p').Lap a b : ℝ) : ℂ)) =ᶠ[𝓝 p] fun _ => 0 := by
  filter_upwards [bsp_nhds hH hγ hp] with p' hp'
  rw [← Complex.ofReal_sum, bsp_Lap_rowsum hH hγ hp' a, Complex.ofReal_zero]

/-- `ℛ` has zero row sums. -/
private theorem bsp_Res_rowsum {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (a : Site l) : ∑ b, stateRes' H0 E γ p a b = 0 := by
  have hs := (bsp_sum_rule (γ := γ) Finset.univ fun b => bsp_Lap_smooth hH hγ hp a b).2
  have hc := (bsp_congr γ (bsp_rowsum_ev hH hγ hp a)).2
  have h0 := (bsp_const_rule γ (0 : ℂ) p).2
  have hM : ∑ b, ((stateData' H0 E γ p).Lap * diagonal (fun x => 1 / (stateData' H0 E γ p).mass x) *
      (stateData' H0 E γ p).Lap) a b = 0 := by
    simp only [Matrix.mul_apply (M := (stateData' H0 E γ p).Lap *
      diagonal (fun x => 1 / (stateData' H0 E γ p).mass x))]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, bsp_Lap_rowsum hH hγ hp, mul_zero, Finset.sum_const_zero]
  simp only [stateRes', Finset.sum_add_distrib, ← Complex.re_sum]
  rw [← hs, hc, h0, Complex.zero_re, hM, add_zero]

/-! ### The entries of `d𝒩` and `ℛ` off the diagonal -/

/-- Off the diagonal, `ℒ_ab = −γ |C_ab|²` as a function of the state. -/
private theorem bsp_Lap_off (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    {a b : Site l} (hab : a ≠ b) :
    (fun p' => (((stateData' H0 E γ p').Lap a b : ℝ) : ℂ)) = fun p' =>
      -(γ : ℂ) * ((stateData' H0 E γ p').C a b * conj ((stateData' H0 E γ p').C a b)) := by
  funext p'
  rw [Complex.mul_conj']
  simp only [RespData.Lap, Matrix.sub_apply, diagonal_apply_ne _ hab, of_apply, RespData.T0,
    stateData']
  push_cast
  rw [show ∀ x : ℂ, x / (1 / (γ : ℂ)) = x * γ from fun x => by rw [one_div, div_inv_eq_mul]]
  ring

/-- The entry `(T⁰Γ⁻¹T⁰)_ab = γ ∑_j |N⁰(j)_ab|²`. -/
private theorem bsp_TWT (d : RespData l) (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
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
private theorem bsp_Res_off {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) {a b : Site l} (hab : a ≠ b) :
    stateRes' H0 E γ p a b = -γ * (2 * (conj ((stateData' H0 E γ p).C a b) *
      (gen γ (fun p' => (stateData' H0 E γ p').C a b) p + (stateData' H0 E γ p).C a b)).re +
      ∑ j, (‖noiseCoef γ (fun p' => (stateData' H0 E γ p').C a b) p j‖ ^ 2 -
        ‖(stateData' H0 E γ p).N0 j a b‖ ^ 2)) := by
  obtain ⟨hm, hβ, hν, hG, q, hq0, hq1, hgap⟩ := bsp_data hH hγ hp
  obtain ⟨-, -, -, -, -, -, hmass', -⟩ :=
    resp_markov (bsp_herm hH p.1) (bsp_real hH p.1) _ hm hβ hν hG ⟨hq0, hq1⟩ hgap
  have hmass : ∀ x, 0 < (stateData' H0 E γ p).mass x := fun x => (hmass' x).1
  have hC := bsp_C_smooth hH hγ hp a b
  have hq := bsp_normSq_rule hγ hC
  have hCC : ContDiffAt ℝ 2 (fun p' => (stateData' H0 E γ p').C a b *
      conj ((stateData' H0 E γ p').C a b)) p :=
    hC.mul (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp p hC)
  have hk := bsp_smul_rule hγ (-(γ : ℂ)) hCC
  set d := stateData' H0 E γ p with hd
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
    rw [bsp_TWT d hm hmass a b, RespData.T0]
    ring
  have hmγ : 1 / d.m = γ := by
    rw [hd]
    simp only [stateData']
    field_simp
  rw [stateRes', bsp_Lap_off H0 E γ hab, hk.2, hq.2, ← hd, hLab, hmγ]
  set c := d.C a b
  set g := gen γ (fun p' => (stateData' H0 E γ p').C a b) p
  have hn : ∀ z : ℂ, (z * conj z).re = ‖z‖ ^ 2 := fun z => by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hc : ‖c‖ ^ 2 = c.re * c.re + c.im * c.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
    Complex.neg_im, Complex.ofReal_im, Complex.re_sum, Complex.mul_im, Complex.add_im]
  simp only [← Complex.mul_re, hn, Finset.sum_sub_distrib]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, hc]
  ring

/-- `d𝒩` is symmetric. -/
private theorem bsp_DN_symm (H0 : Matrix (Site l) (Site l) ℂ) (hH : RealSym H0) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) (j a b : Site l) :
    stateDN' H0 E γ p j a b = stateDN' H0 E γ p j b a := by
  have hf : (fun p' => (((stateData' H0 E γ p').Lap a b : ℝ) : ℂ)) =
      fun p' => (((stateData' H0 E γ p').Lap b a : ℝ) : ℂ) :=
    funext fun p' => by rw [bsp_Lap_symm H0 hH]
  rw [stateDN', stateDN', hf]

/-- `d𝒩` has zero row sums. -/
private theorem bsp_DN_rowsum {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (j a : Site l) : ∑ b, stateDN' H0 E γ p j a b = 0 := by
  have hs := (bsp_sum_rule (γ := γ) Finset.univ fun b => bsp_Lap_smooth hH hγ hp a b).1 j
  have hc := (bsp_congr γ (bsp_rowsum_ev hH hγ hp a)).1 j
  have h0 := (bsp_const_rule γ (0 : ℂ) p).1 j
  simp only [stateDN', ← Complex.re_sum]
  rw [← hs, hc, h0, Complex.zero_re]

/-- (5.24), first line, off the diagonal:
`d𝒩(j)_ab = −γ(2 Re(C̄_ab N(j)_ab) + (r_a + r_b)|C_ab|²)`. -/
private theorem bsp_DN_off {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (j : Site l) {a b : Site l} (hab : a ≠ b) :
    stateDN' H0 E γ p j a b = -γ * (2 * (conj ((stateData' H0 E γ p).C a b) *
      (stateData' H0 E γ p).Nxi j a b).re + (((stateData' H0 E γ p).u j a).im +
        ((stateData' H0 E γ p).u j b).im) * ‖(stateData' H0 E γ p).C a b‖ ^ 2) := by
  have hC := bsp_C_smooth hH hγ hp a b
  have hq := bsp_normSq_rule hγ hC
  have hCC : ContDiffAt ℝ 2 (fun p' => (stateData' H0 E γ p').C a b *
      conj ((stateData' H0 E γ p').C a b)) p :=
    hC.mul (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp p hC)
  have hk := bsp_smul_rule hγ (-(γ : ℂ)) hCC
  rw [stateDN', bsp_Lap_off H0 E γ hab, hk.1 j, hq.1 j, (C_response' hH hγ hp j a b).1]
  set c := (stateData' H0 E γ p).C a b
  set N := (stateData' H0 E γ p).Nxi j a b
  set t := ((stateData' H0 E γ p).u j a).im + ((stateData' H0 E γ p).u j b).im
  have hc : ‖c‖ ^ 2 = c.re * c.re + c.im * c.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, hc]
  ring

/-! ### The state -/

/-- Cauchy–Schwarz for complex vectors. -/
private theorem bsp_cs {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ‖∑ a, u a * v a‖ ≤ Real.sqrt (∑ a, ‖u a‖ ^ 2) * Real.sqrt (∑ a, ‖v a‖ ^ 2) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- The entrywise conjugate of a contraction is a contraction. -/
private theorem bsp_conj_op {C : Matrix (Site l) (Site l) ℂ} (hC1 : OpNormLe C 1)
    (w : Site l → ℂ) : ∑ a, ‖∑ b, conj (C a b) * w b‖ ^ 2 ≤ ∑ b, ‖w b‖ ^ 2 := by
  have h := hC1 (fun b => conj (w b))
  simp only [one_pow, one_mul, Complex.norm_conj] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) h
  rw [← Complex.norm_conj, map_sum]
  simp [mulVec, dotProduct]

/-- The two-test bound behind (5.25): for `‖C‖ ≤ 1` symmetric with `|(CC*)_xa| ≤ |C_xa|`,
`|∑_{ab}(f_a − f_b)(g_a − g_b) C̄_ab C_ax C_xb| ≤ 4 (∑_a |f_a − f_x|²|C_xa|²)^{1/2}
(∑_a |g_a − g_x|²|C_xa|²)^{1/2}`. -/
private theorem bsp_W_bound {C : Matrix (Site l) (Site l) ℂ} (hsym : ∀ a b, C b a = C a b)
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
    refine (bsp_cs _ _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    exact Real.sqrt_le_sqrt (bsp_conj_op hC1 _)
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

/-- For a real symmetric matrix with zero row sums,
`fᵀMg = −½ ∑_{ab} M_ab (f_a − f_b)(g_a − g_b)`. -/
private theorem bsp_quad {M : Site l → Site l → ℝ} (hsym : ∀ a b, M a b = M b a)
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

/-- `ξ(j) = Z(j) − u(j)`. -/
private theorem bsp_xi (d : RespData l) (hdet : IsUnit (1 - d.Qd).det) (j : Site l) :
    d.ξ j = d.Zdir j - d.u j := by
  have hSQ : d.S * (1 - d.Qd) = 1 := nonsing_inv_mul _ hdet
  have hZ : d.Zdir j = (1 - d.Qd) *ᵥ d.Zdir j + d.Qd *ᵥ d.Zdir j := by
    rw [sub_mulVec, one_mulVec, sub_add_cancel]
  simp only [RespData.ξ, RespData.u]
  conv_lhs => rw [hZ]
  rw [mulVec_add, mulVec_mulVec, hSQ, one_mulVec, mulVec_mulVec, sub_neg_eq_add]

/-- The data of a state of `𝒰` with a gap `q` and `J₀ ≤ J`: positivity, the Markov structure
(5.11), the pointwise bound (5.14) on `r(j) = Im u(j)`, and `Im ξ(j) = −r(j)`. -/
private theorem bsp_setup {H0 : Matrix (Site l) (Site l) ℂ} {q E γ J : ℝ} (hq : 0 ≤ q ∧ q < 1)
    (hH : RealSym H0) (hγ : 0 < γ)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ)
    (hgap : AnalyticGap (analyticQ (stateData' H0 E γ p).G (stateData' H0 E γ p).β) q)
    (hJ : (stateData' H0 E γ p).J 0 ≤ J) :
    0 < (stateData' H0 E γ p).m ∧ (∀ x, 0 < (stateData' H0 E γ p).mass x) ∧
      (∀ a b, (stateData' H0 E γ p).C b a = (stateData' H0 E γ p).C a b) ∧
      OpNormLe (stateData' H0 E γ p).C 1 ∧
      (∀ x a, ‖∑ b, (stateData' H0 E γ p).C x b * conj ((stateData' H0 E γ p).C a b)‖ ≤
        ‖(stateData' H0 E γ p).C x a‖) ∧
      (∀ x a, ‖(stateData' H0 E γ p).C x a‖ ^ 2 =
        (stateData' H0 E γ p).m * (stateData' H0 E γ p).mass x * (stateData' H0 E γ p).P x a) ∧
      (∀ x a, 0 ≤ (stateData' H0 E γ p).P x a) ∧ (∀ x, ∑ a, (stateData' H0 E γ p).P x a = 1) ∧
      0 ≤ J ∧
      (∀ x, ∑ j, ((stateData' H0 E γ p).u j x).im ^ 2 ≤
        J / ((stateData' H0 E γ p).m * (1 - q) ^ 2)) ∧
      ∀ j x, ((stateData' H0 E γ p).ξ j x).im = -((stateData' H0 E γ p).u j x).im := by
  obtain ⟨hm, hβ, hν, hG, -⟩ := bsp_data hH hγ hp
  obtain ⟨-, hskew, -, hC1, -, hsum, hmass', -, hdet, -⟩ :=
    resp_markov (bsp_herm hH p.1) (bsp_real hH p.1) _ hm hβ hν hG hq hgap
  obtain ⟨-, -, hu, -⟩ := resp_white (bsp_herm hH p.1) (bsp_real hH p.1) _ hm hβ hν hG hq hgap
  set d := stateData' H0 E γ p with hd
  have hmass : ∀ x, 0 < d.mass x := fun x => (hmass' x).1
  have hsym : ∀ a b, d.C b a = d.C a b := bsp_C_symm H0 hH E γ p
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
    rw [bsp_xi d hdet' j, Pi.sub_apply, Complex.sub_im]
    have : (d.Zdir j x).im = 0 := by
      simp only [RespData.Zdir]
      split_ifs <;> simp
    rw [this, zero_sub]


/-- `N(j) = N⁰(j) + N¹(j)`, from `ξ(j) = Z(j) − u(j)`. -/
private theorem bsp_Nxi_split (d : RespData l) (hdet : IsUnit (1 - d.Qd).det) (j a b : Site l) :
    d.Nxi j a b = d.N0 j a b + d.N1 j a b := by
  have e : d.Nxi j = d.N0 j + d.N1 j := by
    simp only [RespData.Nxi, RespData.N0, RespData.N1, bsp_xi d hdet j]
    have hdg : diagonal (d.Zdir j - d.u j) = diagonal (d.Zdir j) - diagonal (d.u j) :=
      (diagonal_sub _ _).symm
    rw [hdg, Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [e, Matrix.add_apply]

/-! ### Finite-sum inequalities -/

/-- A pointwise bound on the weight: `|∑_x W_x A_x B_x| ≤ ω ‖A‖ ‖B‖`. -/
private theorem bsp_uu {ι : Type*} [Fintype ι] (W A B : ι → ℂ) {ω : ℝ} (hω : 0 ≤ ω)
    (hW : ∀ x, ‖W x‖ ≤ ω) :
    ‖∑ x, W x * A x * B x‖ ≤
      ω * (Real.sqrt (∑ x, ‖A x‖ ^ 2) * Real.sqrt (∑ x, ‖B x‖ ^ 2)) := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ x, ‖W x * A x * B x‖ ≤ ∑ x, ω * (‖A x‖ * ‖B x‖) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [norm_mul, norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hW x) (by positivity)
    _ = ω * ∑ x, ‖A x‖ * ‖B x‖ := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hω

/-- The weighted bound:
`|∑_x W_x A_x B_x| ≤ (∑_x c_x |W_x|²)^{1/2} (∑_x |A_x|²|B_x|²/c_x)^{1/2}`. -/
private theorem bsp_mix {ι : Type*} [Fintype ι] (c : ι → ℝ) (hc : ∀ x, 0 < c x)
    (W A B : ι → ℂ) :
    ‖∑ x, W x * A x * B x‖ ≤ Real.sqrt (∑ x, c x * ‖W x‖ ^ 2) *
      Real.sqrt (∑ x, ‖A x‖ ^ 2 * ‖B x‖ ^ 2 / c x) := by
  refine (norm_sum_le _ _).trans ?_
  have e : ∀ x, ‖W x * A x * B x‖ =
      (Real.sqrt (c x) * ‖W x‖) * (‖A x‖ * ‖B x‖ / Real.sqrt (c x)) := fun x => by
    have h := Real.sqrt_pos.mpr (hc x)
    rw [norm_mul, norm_mul]
    field_simp
  rw [Finset.sum_congr rfl fun x _ => e x]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_)
  congr 2
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_pow, Real.sq_sqrt (hc x).le]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [div_pow, mul_pow, Real.sq_sqrt (hc x).le]

/-- `∑_x |A_x|²|B_x|²/c_x ≤ (∑ |A|⁴/c)^{1/2} (∑ |B|⁴/c)^{1/2}`. -/
private theorem bsp_four {ι : Type*} [Fintype ι] (c : ι → ℝ) (hc : ∀ x, 0 < c x)
    (A B : ι → ℂ) :
    ∑ x, ‖A x‖ ^ 2 * ‖B x‖ ^ 2 / c x ≤ Real.sqrt (∑ x, ‖A x‖ ^ 4 / c x) *
      Real.sqrt (∑ x, ‖B x‖ ^ 4 / c x) := by
  have e : ∀ x, ‖A x‖ ^ 2 * ‖B x‖ ^ 2 / c x =
      (‖A x‖ ^ 2 / Real.sqrt (c x)) * (‖B x‖ ^ 2 / Real.sqrt (c x)) := fun x => by
    have h := Real.sqrt_pos.mpr (hc x)
    rw [div_mul_div_comm, Real.mul_self_sqrt (hc x).le]
  rw [Finset.sum_congr rfl fun x _ => e x]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_)
  congr 2
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [div_pow, Real.sq_sqrt (hc x).le, ← pow_mul]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [div_pow, Real.sq_sqrt (hc x).le, ← pow_mul]

/-- The smoothing bound (5.17) as `(∑ |Tx|⁴/c)^{1/2} ≤ 𝒜² ∑ |x|²`. -/
private theorem bsp_q4 {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {T : Matrix (Site l) (Site l) ℂ}
    {Ac : ℝ} (h : ∀ x, wNorm 4 c (T *ᵥ x) ≤ Ac * wNorm 2 c x) (x : Site l → ℂ) :
    Real.sqrt (∑ a, ‖(T *ᵥ x) a‖ ^ 4 / c a) ≤ Ac ^ 2 * ∑ a, ‖x a‖ ^ 2 := by
  have h4 : wNorm 4 c (T *ᵥ x) = (∑ a, ‖(T *ᵥ x) a‖ ^ 4 / c a) ^ (1 / 4 : ℝ) := by
    unfold wNorm
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (1 - 4 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_ofNat,
      div_eq_inv_mul]
  have h2 : wNorm 2 c x = Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
    unfold wNorm
    rw [Real.sqrt_eq_rpow]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (1 - 2 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero, one_mul, Real.rpow_two]
  have hw := h x
  rw [h4, h2] at hw
  set S4 := ∑ a, ‖(T *ᵥ x) a‖ ^ 4 / c a with hS4
  have hS40 : 0 ≤ S4 := Finset.sum_nonneg fun b _ =>
    div_nonneg (pow_nonneg (norm_nonneg _) 4) (hc b).le
  have e : (S4 ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt S4 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hS40]
    norm_num
  have := pow_le_pow_left₀ (Real.rpow_nonneg hS40 _) hw 2
  rwa [e, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun b _ => sq_nonneg _)] at this

/-! ### Distances on the torus -/

private theorem bsp_cyc_add (u v : ZMod l) :
    min (u + v).val (-(u + v)).val ≤ min u.val (-u).val + min v.val (-v).val := by
  rcases le_total u.val (-u).val with hu | hu <;> rcases le_total v.val (-v).val with hv | hv
  · rw [min_eq_left hu, min_eq_left hv]
    exact (min_le_left _ _).trans (ZMod.val_add_le u v)
  · rw [min_eq_left hu, min_eq_right hv]
    rcases le_total (-v).val u.val with h | h
    · have : (u + v).val = u.val - (-v).val := by rw [← ZMod.val_sub h, sub_neg_eq_add]
      exact (min_le_left _ _).trans (by omega)
    · have : (-(u + v)).val = (-v).val - u.val := by
        rw [← ZMod.val_sub h]
        congr 1
        ring
      exact (min_le_right _ _).trans (by omega)
  · rw [min_eq_right hu, min_eq_left hv]
    rcases le_total v.val (-u).val with h | h
    · have : (-(u + v)).val = (-u).val - v.val := by
        rw [← ZMod.val_sub h]
        congr 1
        ring
      exact (min_le_right _ _).trans (by omega)
    · have : (u + v).val = v.val - (-u).val := by
        rw [← ZMod.val_sub h]
        congr 1
        ring
      exact (min_le_left _ _).trans (by omega)
  · rw [min_eq_right hu, min_eq_right hv]
    have : -(u + v) = -u + -v := by ring
    rw [this]
    exact (min_le_right _ _).trans (ZMod.val_add_le _ _)

private theorem bsp_cyclicDist_triangle (x y z : ZMod l) :
    cyclicDist x z ≤ cyclicDist x y + cyclicDist y z := by
  have e : ∀ u w : ZMod l, cyclicDist u w = min (u - w).val (-(u - w)).val := fun u w => by
    rw [cyclicDist, neg_sub]
  rw [e, e, e]
  have : x - z = (x - y) + (y - z) := by ring
  rw [this]
  exact bsp_cyc_add _ _

private theorem bsp_dist_triangle (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  simp only [torusDist]
  have h1 := bsp_cyclicDist_triangle x.1 y.1 z.1
  have h2 := bsp_cyclicDist_triangle x.2 y.2 z.2
  exact max_le (h1.trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    (h2.trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

omit [NeZero l] in
private theorem bsp_dist_comm (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

private theorem bsp_rho_nonneg (d : RespData l) (x y : Site l) : 0 ≤ d.rho x y :=
  mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

private theorem bsp_rho_triangle (d : RespData l) (x y z : Site l) :
    d.rho x z ≤ d.rho x y + d.rho y z := by
  simp only [RespData.rho]
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast bsp_dist_triangle x y z)
    (Real.sqrt_nonneg _)

private theorem bsp_rho_comm (d : RespData l) (x y : Site l) : d.rho x y = d.rho y x := by
  simp only [RespData.rho, bsp_dist_comm x y]

private theorem bsp_rho_self (d : RespData l) (a : Site l) : d.rho a a = 0 := by
  simp [RespData.rho, torusDist, cyclicDist]

/-- `R_ac ≤ R_ab R_bc` for `R = 1 + ρ`. -/
private theorem bsp_R_tri (d : RespData l) (a b c : Site l) :
    1 + d.rho a c ≤ (1 + d.rho a b) * (1 + d.rho b c) := by
  have h := bsp_rho_triangle d a b c
  have h1 := bsp_rho_nonneg d a b
  have h2 := bsp_rho_nonneg d b c
  nlinarith [mul_nonneg h1 h2]

/-- The dyadic shell of `y` around `o`: `2^s ≤ R_yo < 2^{s+1}`. -/
private theorem bsp_shell (d : RespData l) (o y : Site l) :
    (2 : ℝ) ^ Nat.log 2 ⌊1 + d.rho y o⌋₊ ≤ 1 + d.rho y o ∧
      1 + d.rho y o < 2 ^ (Nat.log 2 ⌊1 + d.rho y o⌋₊ + 1) := by
  have h0 := bsp_rho_nonneg d y o
  have hR : (0 : ℝ) ≤ 1 + d.rho y o := by linarith
  have hf1 : 1 ≤ ⌊1 + d.rho y o⌋₊ := Nat.le_floor (by simp; linarith)
  have hne : ⌊1 + d.rho y o⌋₊ ≠ 0 := by omega
  have h1 := Nat.pow_log_le_self 2 hne
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊1 + d.rho y o⌋₊
  constructor
  · calc (2 : ℝ) ^ Nat.log 2 ⌊1 + d.rho y o⌋₊ = ((2 ^ Nat.log 2 ⌊1 + d.rho y o⌋₊ : ℕ) : ℝ) := by
          push_cast; ring
      _ ≤ (⌊1 + d.rho y o⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ 1 + d.rho y o := Nat.floor_le hR
  · have h3 : ⌊1 + d.rho y o⌋₊ + 1 ≤ 2 ^ (Nat.log 2 ⌊1 + d.rho y o⌋₊ + 1) := h2
    calc 1 + d.rho y o < (⌊1 + d.rho y o⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      _ ≤ ((2 ^ (Nat.log 2 ⌊1 + d.rho y o⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast h3
      _ = 2 ^ (Nat.log 2 ⌊1 + d.rho y o⌋₊ + 1) := by push_cast; ring

/-- A finite sum of `2^{−s}` is at most `2`. -/
private theorem bsp_geom (S : Finset ℕ) : ∑ s ∈ S, (1 / 2 : ℝ) ^ s ≤ 2 := by
  have h := Summable.sum_le_tsum S (fun s _ => by positivity) (summable_geometric_two)
  rw [tsum_geometric_two] at h
  exact h

/-! ### Two tests separated by a resolvent, (5.29) [eq:two-separated] -/

/-- The weighted column moment `∑_z R_zx^{40} |C_zx|² ≤ 𝔪 c_x K_I`. -/
private theorem bsp_col40 (d : RespData l) {KI : ℝ}
    (hCP : ∀ x a, ‖d.C x a‖ ^ 2 = d.m * d.mass x * d.P x a)
    (hsym : ∀ a b, d.C b a = d.C a b) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hI : ∀ x, ∑ a, d.P x a * (1 + d.rho x a) ^ 40 ≤ KI) (x : Site l) :
    ∑ z, (1 + d.rho z x) ^ 40 * ‖d.C z x‖ ^ 2 ≤ d.m * d.mass x * KI := by
  have e : ∀ z, (1 + d.rho z x) ^ 40 * ‖d.C z x‖ ^ 2 =
      d.m * d.mass x * (d.P x z * (1 + d.rho x z) ^ 40) := fun z => by
    rw [hsym, hCP, bsp_rho_comm d z x]
    ring
  rw [Finset.sum_congr rfl fun z _ => e z, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hI x) (mul_nonneg hm.le (hc x).le)

/-- The numerical bound of one shell. -/
private theorem bsp_shell_num {u t : ℝ} (hu : 1 ≤ u) (ht : 1 ≤ t) (htu : u / 2 ≤ t) :
    (2 * u) ^ 6 * (8 * (3 / t) ^ 34 + 4 * ((t ^ 6 + 729) / t ^ 38)) ≤
      (8 * 2 ^ 6 * 6 ^ 34 + 4 * 2 ^ 38 * 730) / u := by
  have hu0 : 0 < u := by linarith
  have ht0 : 0 < t := by linarith
  have h1 : (3 / t) ^ 34 ≤ 6 ^ 34 / u ^ 34 := by
    rw [← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 34
    rw [div_le_div_iff₀ ht0 hu0]
    linarith
  have h2 : (t ^ 6 + 729) / t ^ 38 ≤ 730 * 2 ^ 32 / u ^ 32 := by
    have ht6 : 1 ≤ t ^ 6 := one_le_pow₀ ht
    have e1 : (t ^ 6 + 729) / t ^ 38 ≤ 730 / t ^ 32 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : t ^ 38 = t ^ 6 * t ^ 32 := by ring
      rw [this]
      nlinarith [pow_pos ht0 32]
    have e2 : 730 / t ^ 32 ≤ 730 * 2 ^ 32 / u ^ 32 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : u ^ 32 ≤ (2 * t) ^ 32 := pow_le_pow_left₀ hu0.le (by linarith) 32
      rw [mul_pow] at this
      nlinarith
    exact e1.trans e2
  have hu28 : u ≤ u ^ 28 := le_self_pow₀ hu (by norm_num)
  have hu26 : u ≤ u ^ 26 := le_self_pow₀ hu (by norm_num)
  calc (2 * u) ^ 6 * (8 * (3 / t) ^ 34 + 4 * ((t ^ 6 + 729) / t ^ 38))
      ≤ (2 * u) ^ 6 * (8 * (6 ^ 34 / u ^ 34) + 4 * (730 * 2 ^ 32 / u ^ 32)) := by
        gcongr
    _ = 8 * 2 ^ 6 * 6 ^ 34 / u ^ 28 + 4 * 2 ^ 38 * 730 / u ^ 26 := by
        field_simp
    _ ≤ 8 * 2 ^ 6 * 6 ^ 34 / u + 4 * 2 ^ 38 * 730 / u := by
        gcongr
    _ = _ := by ring

/-- The outer part of one column: the sites `z` with `R_zo ≥ t` cost `(3/t)^{34}`. -/
private theorem bsp_out_x (d : RespData l) {KI α t : ℝ}
    (hCP : ∀ x a, ‖d.C x a‖ ^ 2 = d.m * d.mass x * d.P x a)
    (hsym : ∀ a b, d.C b a = d.C a b) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hI : ∀ x, ∑ a, d.P x a * (1 + d.rho x a) ^ 40 ≤ KI) (ht : 0 < t)
    (T' : Matrix (Site l) (Site l) ℂ) (hT'n : ∀ z x, ‖T' z x‖ ≤ ‖d.C z x‖)
    (g : Site l → ℝ) (o x : Site l) (hxo : d.rho x o ≤ 2)
    (hg : ∀ z, |g z - g x| ≤ α * (1 + d.rho z x) ^ 3) :
    ∑ z, ‖if 1 + d.rho z o < t then 0 else ((g z - g x : ℝ) : ℂ) * T' z x‖ ^ 2 ≤
      α ^ 2 * (3 / t) ^ 34 * (d.m * d.mass x * KI) := by
  have hcol := bsp_col40 d hCP hsym hm hc hI x
  have hterm : ∀ z, ‖if 1 + d.rho z o < t then 0 else ((g z - g x : ℝ) : ℂ) * T' z x‖ ^ 2 ≤
      α ^ 2 * (3 / t) ^ 34 * ((1 + d.rho z x) ^ 40 * ‖d.C z x‖ ^ 2) := fun z => by
    have hR := bsp_rho_nonneg d z x
    split_ifs with h
    · rw [norm_zero]
      have : (0 : ℝ) ≤ α ^ 2 * (3 / t) ^ 34 * ((1 + d.rho z x) ^ 40 * ‖d.C z x‖ ^ 2) := by
        positivity
      simpa using this
    · push Not at h
      have htri := bsp_R_tri d z x o
      have hR3 : 1 + d.rho z o ≤ 3 * (1 + d.rho z x) := by nlinarith
      have hge : 1 ≤ 3 * (1 + d.rho z x) / t := by
        rw [le_div_iff₀ ht]
        linarith
      have h6 : (1 + d.rho z x) ^ 6 ≤ (3 / t) ^ 34 * (1 + d.rho z x) ^ 40 := by
        have : (1 + d.rho z x) ^ 6 * 1 ≤ (1 + d.rho z x) ^ 6 * (3 * (1 + d.rho z x) / t) ^ 34 :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hge) (by positivity)
        calc (1 + d.rho z x) ^ 6 = (1 + d.rho z x) ^ 6 * 1 := (mul_one _).symm
          _ ≤ _ := this
          _ = (3 / t) ^ 34 * (1 + d.rho z x) ^ 40 := by
            rw [div_pow, mul_pow, div_pow]
            ring
      have hgz : |g z - g x| ^ 2 ≤ (α * (1 + d.rho z x) ^ 3) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hg z) 2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have hT2 : ‖T' z x‖ ^ 2 ≤ ‖d.C z x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hT'n z x) 2
      calc |g z - g x| ^ 2 * ‖T' z x‖ ^ 2 ≤ (α * (1 + d.rho z x) ^ 3) ^ 2 * ‖d.C z x‖ ^ 2 :=
            mul_le_mul hgz hT2 (sq_nonneg _) (sq_nonneg _)
        _ = α ^ 2 * ((1 + d.rho z x) ^ 6 * ‖d.C z x‖ ^ 2) := by ring
        _ ≤ α ^ 2 * (((3 / t) ^ 34 * (1 + d.rho z x) ^ 40) * ‖d.C z x‖ ^ 2) := by gcongr
        _ = _ := by ring
  refine (Finset.sum_le_sum fun z _ => hterm z).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hcol (by positivity)

/-- The inner part at one output site `y`: the sites `z` with `R_zo < t`, summed over the
columns `x` of the cell. -/
private theorem bsp_in_y (d : RespData l) {α t : ℝ} (hα : 0 ≤ α)
    (T T' : Matrix (Site l) (Site l) ℂ) (hTn : ∀ y z, ‖T y z‖ ≤ ‖d.C y z‖)
    (hT' : ∀ w : Site l → ℂ, ∑ x, ‖∑ z, T' x z * w z‖ ^ 2 ≤ ∑ z, ‖w z‖ ^ 2)
    (hT's : ∀ z x, T' z x = T' x z)
    (I : Finset (Site l)) (o : Site l) (ho : o ∈ I) (hIo : ∀ x ∈ I, d.rho x o ≤ 2)
    (g : Site l → ℝ) (hg : ∀ x ∈ I, ∀ z, |g z - g x| ≤ α * (1 + d.rho z x) ^ 3) (y : Site l) :
    ∑ x ∈ I, ‖∑ z, T y z * (if 1 + d.rho z o < t then ((g z - g x : ℝ) : ℂ) * T' z x else 0)‖ ^ 2
      ≤ 2 * α ^ 2 * (t ^ 6 + 729) *
        ∑ z, (if 1 + d.rho z o < t then ‖d.C y z‖ ^ 2 else 0) := by
  set a : Site l → ℂ := fun z =>
    if 1 + d.rho z o < t then ((g z - g o : ℝ) : ℂ) * T y z else 0 with ha
  set b : Site l → ℂ := fun z => if 1 + d.rho z o < t then T y z else 0 with hb
  have hsplit : ∀ x, ∑ z, T y z * (if 1 + d.rho z o < t then ((g z - g x : ℝ) : ℂ) * T' z x
      else 0) = (∑ z, T' x z * a z) - ((g x - g o : ℝ) : ℂ) * ∑ z, T' x z * b z := fun x => by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [ha, hb]
    split_ifs
    · rw [hT's z x]
      push_cast
      ring
    · ring
  have hgo : ∀ x ∈ I, |g x - g o| ≤ 27 * α := fun x hx => by
    have h1 := hg o ho x
    have h2 := hIo x hx
    have h3 := bsp_rho_nonneg d x o
    have : (1 + d.rho x o) ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    nlinarith
  have hx : ∀ x ∈ I, ‖(∑ z, T' x z * a z) - ((g x - g o : ℝ) : ℂ) * ∑ z, T' x z * b z‖ ^ 2 ≤
      2 * ‖∑ z, T' x z * a z‖ ^ 2 + 2 * (729 * α ^ 2) * ‖∑ z, T' x z * b z‖ ^ 2 := fun x hxI => by
    have h1 := norm_sub_le (∑ z, T' x z * a z) (((g x - g o : ℝ) : ℂ) * ∑ z, T' x z * b z)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 : |g x - g o| ^ 2 ≤ 729 * α ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hgo x hxI) 2
      nlinarith
    have h3 : (‖∑ z, T' x z * a z‖ + |g x - g o| * ‖∑ z, T' x z * b z‖) ^ 2 ≤
        2 * ‖∑ z, T' x z * a z‖ ^ 2 + 2 * (|g x - g o| ^ 2 * ‖∑ z, T' x z * b z‖ ^ 2) := by
      nlinarith [sq_nonneg (‖∑ z, T' x z * a z‖ - |g x - g o| * ‖∑ z, T' x z * b z‖)]
    have h4 : |g x - g o| ^ 2 * ‖∑ z, T' x z * b z‖ ^ 2 ≤
        729 * α ^ 2 * ‖∑ z, T' x z * b z‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    calc _ ≤ (‖∑ z, T' x z * a z‖ + |g x - g o| * ‖∑ z, T' x z * b z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := by nlinarith
  have hA : ∑ x, ‖∑ z, T' x z * a z‖ ^ 2 ≤
      α ^ 2 * t ^ 6 * ∑ z, (if 1 + d.rho z o < t then ‖d.C y z‖ ^ 2 else 0) := by
    refine (hT' a).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    simp only [ha]
    split_ifs with h
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have h1 := hg o ho z
      have hR := bsp_rho_nonneg d z o
      have h3 : (1 + d.rho z o) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by linarith) h.le 3
      have h4 : |g z - g o| ≤ α * t ^ 3 := h1.trans (mul_le_mul_of_nonneg_left h3 hα)
      have h5 : |g z - g o| ^ 2 ≤ α ^ 2 * t ^ 6 := by
        have := pow_le_pow_left₀ (abs_nonneg _) h4 2
        nlinarith
      have hT2 : ‖T y z‖ ^ 2 ≤ ‖d.C y z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hTn y z) 2
      exact mul_le_mul h5 hT2 (sq_nonneg _) (by positivity)
    · simp
  have hB : ∑ x, ‖∑ z, T' x z * b z‖ ^ 2 ≤
      ∑ z, (if 1 + d.rho z o < t then ‖d.C y z‖ ^ 2 else 0) := by
    refine (hT' b).trans (Finset.sum_le_sum fun z _ => ?_)
    simp only [hb]
    split_ifs
    · exact pow_le_pow_left₀ (norm_nonneg _) (hTn y z) 2
    · simp
  have hsub : ∀ (F : Site l → ℝ), (∀ x, 0 ≤ F x) → ∑ x ∈ I, F x ≤ ∑ x, F x := fun F hF =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hF x
  set S := ∑ z, (if 1 + d.rho z o < t then ‖d.C y z‖ ^ 2 else 0)
  calc _ = ∑ x ∈ I, ‖(∑ z, T' x z * a z) - ((g x - g o : ℝ) : ℂ) * ∑ z, T' x z * b z‖ ^ 2 :=
        Finset.sum_congr rfl fun x _ => by rw [hsplit x]
    _ ≤ ∑ x ∈ I, (2 * ‖∑ z, T' x z * a z‖ ^ 2 + 2 * (729 * α ^ 2) * ‖∑ z, T' x z * b z‖ ^ 2) :=
        Finset.sum_le_sum hx
    _ = 2 * (∑ x ∈ I, ‖∑ z, T' x z * a z‖ ^ 2) + 2 * (729 * α ^ 2) *
          ∑ x ∈ I, ‖∑ z, T' x z * b z‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * (∑ x, ‖∑ z, T' x z * a z‖ ^ 2) + 2 * (729 * α ^ 2) *
          ∑ x, ‖∑ z, T' x z * b z‖ ^ 2 := by
        · exact add_le_add (mul_le_mul_of_nonneg_left (hsub _ fun x => sq_nonneg _) (by norm_num))
            (mul_le_mul_of_nonneg_left (hsub _ fun x => sq_nonneg _) (by positivity))
    _ ≤ 2 * (α ^ 2 * t ^ 6 * S) + 2 * (729 * α ^ 2) * S := by gcongr
    _ = _ := by ring

/-- The inner parts of one shell, summed over its output sites: `R_yz ≥ t` there. -/
private theorem bsp_in_sum (d : RespData l) {KI KV t u : ℝ}
    (hCP : ∀ x a, ‖d.C x a‖ ^ 2 = d.m * d.mass x * d.P x a)
    (hsym : ∀ a b, d.C b a = d.C a b) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hI : ∀ x, ∑ a, d.P x a * (1 + d.rho x a) ^ 40 ≤ KI) (hKI : 0 ≤ KI)
    (hvol : ∀ a (R : ℝ), 1 ≤ R → ∑ b, (if d.rho a b ≤ R then d.mass b else 0) ≤ KV * R ^ 2)
    (ht1 : 1 ≤ t) (htu : 2 * t ≤ u + 1) (o : Site l) (Y : Finset (Site l))
    (hY : ∀ y ∈ Y, u ≤ 1 + d.rho y o) :
    ∑ y ∈ Y, ∑ z, (if 1 + d.rho z o < t then ‖d.C y z‖ ^ 2 else 0) ≤
      d.m * KI * KV * t ^ 2 / t ^ 40 := by
  have ht0 : 0 < t := by linarith
  have hfar : ∀ y ∈ Y, ∀ z, 1 + d.rho z o < t → ‖d.C y z‖ ^ 2 ≤
      (1 + d.rho y z) ^ 40 * ‖d.C y z‖ ^ 2 / t ^ 40 := fun y hy z hz => by
    have h1 := bsp_rho_triangle d y z o
    have h2 := hY y hy
    have hge : t ≤ 1 + d.rho y z := by linarith
    have h3 : t ^ 40 ≤ (1 + d.rho y z) ^ 40 := pow_le_pow_left₀ ht0.le hge 40
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖d.C y z‖]
  rw [Finset.sum_comm]
  calc ∑ z, ∑ y ∈ Y, (if 1 + d.rho z o < t then ‖d.C y z‖ ^ 2 else 0)
      ≤ ∑ z, (if d.rho o z ≤ t then d.mass z else 0) * (d.m * KI / t ^ 40) := by
        refine Finset.sum_le_sum fun z _ => ?_
        by_cases hz : 1 + d.rho z o < t
        · have hoz : d.rho o z ≤ t := by rw [bsp_rho_comm]; linarith
          simp only [hz, hoz, ite_true]
          calc ∑ y ∈ Y, ‖d.C y z‖ ^ 2 ≤ ∑ y ∈ Y, (1 + d.rho y z) ^ 40 * ‖d.C y z‖ ^ 2 / t ^ 40 :=
                Finset.sum_le_sum fun y hy => hfar y hy z hz
            _ ≤ ∑ y, (1 + d.rho y z) ^ 40 * ‖d.C y z‖ ^ 2 / t ^ 40 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  fun y _ _ => by positivity
            _ = (∑ y, (1 + d.rho y z) ^ 40 * ‖d.C y z‖ ^ 2) / t ^ 40 := by
                rw [Finset.sum_div]
            _ ≤ (d.m * d.mass z * KI) / t ^ 40 := by
                gcongr
                exact bsp_col40 d hCP hsym hm hc hI z
            _ = _ := by ring
        · simp only [hz, ite_false, Finset.sum_const_zero]
          split_ifs
          · have : 0 ≤ d.mass z * (d.m * KI / t ^ 40) :=
              mul_nonneg (hc z).le (by positivity)
            exact this
          · simp
    _ = (∑ z, (if d.rho o z ≤ t then d.mass z else 0)) * (d.m * KI / t ^ 40) := by
        rw [Finset.sum_mul]
    _ ≤ (KV * t ^ 2) * (d.m * KI / t ^ 40) := by
        gcongr
        exact hvol o t ht1
    _ = _ := by ring

/-- (5.29) [eq:two-separated], in the form used below: for a cell `I` of scaled diameter at most
`2` and tests whose oscillations on `I` are `α R³` (inner) and `σ R³` (outer),
`∑_{x∈I} ‖F_x T G_x T' e_x‖² ≤ K 𝔪 α² σ²` with `K` depending on `K_I`, `K_V` only. -/
private theorem bsp_sep (d : RespData l) {KI KV α σ : ℝ}
    (hCP : ∀ x a, ‖d.C x a‖ ^ 2 = d.m * d.mass x * d.P x a)
    (hsym : ∀ a b, d.C b a = d.C a b) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hI : ∀ x, ∑ a, d.P x a * (1 + d.rho x a) ^ 40 ≤ KI) (hKI : 0 ≤ KI) (hKV : 0 ≤ KV)
    (hvol : ∀ a (R : ℝ), 1 ≤ R → ∑ b, (if d.rho a b ≤ R then d.mass b else 0) ≤ KV * R ^ 2)
    (T T' : Matrix (Site l) (Site l) ℂ)
    (hT : ∀ w : Site l → ℂ, ∑ y, ‖∑ z, T y z * w z‖ ^ 2 ≤ ∑ z, ‖w z‖ ^ 2)
    (hTn : ∀ y z, ‖T y z‖ ≤ ‖d.C y z‖)
    (hT' : ∀ w : Site l → ℂ, ∑ x, ‖∑ z, T' x z * w z‖ ^ 2 ≤ ∑ z, ‖w z‖ ^ 2)
    (hT's : ∀ z x, T' z x = T' x z) (hT'n : ∀ z x, ‖T' z x‖ ≤ ‖d.C z x‖)
    (I : Finset (Site l)) (o : Site l) (ho : o ∈ I) (hIo : ∀ x ∈ I, d.rho x o ≤ 2)
    (g : Site l → ℝ) (hg : ∀ x ∈ I, ∀ z, |g z - g x| ≤ α * (1 + d.rho z x) ^ 3)
    (φ : Site l → Site l → ℝ) (hφ : ∀ x ∈ I, ∀ y, |φ x y| ≤ σ * (1 + d.rho y x) ^ 3) :
    ∑ x ∈ I, ∑ y, φ x y ^ 2 * ‖∑ z, T y z * (((g z - g x : ℝ) : ℂ) * T' z x)‖ ^ 2 ≤
      729 * (2 * (8 * 2 ^ 6 * 6 ^ 34 + 4 * 2 ^ 38 * 730)) * (KI * KV) * d.m * α ^ 2 *
        σ ^ 2 := by
  have hα : 0 ≤ α := by
    have := (abs_nonneg _).trans (hg o ho o)
    simpa [bsp_rho_self] using this
  have hσ : 0 ≤ σ := by
    have := (abs_nonneg _).trans (hφ o ho o)
    simpa [bsp_rho_self] using this
  set Kb : ℝ := 8 * 2 ^ 6 * 6 ^ 34 + 4 * 2 ^ 38 * 730 with hKb
  have hRo : ∀ x ∈ I, 1 + d.rho o x ≤ 3 := fun x hx => by
    rw [bsp_rho_comm]; linarith [hIo x hx]
  have hmassI : ∑ x ∈ I, d.mass x ≤ 4 * KV := by
    calc ∑ x ∈ I, d.mass x = ∑ x ∈ I, (if d.rho o x ≤ 2 then d.mass x else 0) :=
          Finset.sum_congr rfl fun x hx => by
            rw [ite_eq_left_iff.mpr fun h => absurd (by rw [bsp_rho_comm]; exact hIo x hx) h]
      _ ≤ ∑ x, (if d.rho o x ≤ 2 then d.mass x else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => by
            split_ifs
            · exact (hc x).le
            · exact le_refl 0
      _ ≤ KV * 2 ^ 2 := hvol o 2 (by norm_num)
      _ = 4 * KV := by ring
  set V : Site l → Site l → ℂ := fun x y => ∑ z, T y z * (((g z - g x : ℝ) : ℂ) * T' z x)
    with hV
  -- step A: the outer test costs `729 σ² R_yo⁶`
  have hφ' : ∀ x ∈ I, ∀ y, φ x y ^ 2 ≤ 729 * σ ^ 2 * (1 + d.rho y o) ^ 6 := fun x hx y => by
    have h1 := hφ x hx y
    have h2 := bsp_R_tri d y o x
    have h3 := hRo x hx
    have hy0 := bsp_rho_nonneg d y o
    have hyx0 := bsp_rho_nonneg d y x
    have h4 : 1 + d.rho y x ≤ 3 * (1 + d.rho y o) := by nlinarith
    have h5 : (1 + d.rho y x) ^ 3 ≤ (3 * (1 + d.rho y o)) ^ 3 :=
      pow_le_pow_left₀ (by linarith) h4 3
    have h6 : |φ x y| ≤ 27 * σ * (1 + d.rho y o) ^ 3 := by
      calc |φ x y| ≤ σ * (1 + d.rho y x) ^ 3 := h1
        _ ≤ σ * (3 * (1 + d.rho y o)) ^ 3 := mul_le_mul_of_nonneg_left h5 hσ
        _ = 27 * σ * (1 + d.rho y o) ^ 3 := by ring
    have h7 := pow_le_pow_left₀ (abs_nonneg _) h6 2
    rw [sq_abs] at h7
    calc φ x y ^ 2 ≤ (27 * σ * (1 + d.rho y o) ^ 3) ^ 2 := h7
      _ = 729 * σ ^ 2 * (1 + d.rho y o) ^ 6 := by ring
  -- step B: the shells
  set sh : Site l → ℕ := fun y => Nat.log 2 ⌊1 + d.rho y o⌋₊ with hsh
  set S := Finset.univ.image sh with hS
  have hshell : ∀ s ∈ S, ∑ x ∈ I, ∑ y ∈ Finset.univ.filter (fun y => sh y = s),
      (1 + d.rho y o) ^ 6 * ‖V x y‖ ^ 2 ≤ Kb * (KI * KV) * d.m * α ^ 2 * (1 / 2) ^ s := by
    intro s _
    set u : ℝ := 2 ^ s with hu
    set t : ℝ := max 1 (u / 2) with ht
    have hu1 : 1 ≤ u := one_le_pow₀ (by norm_num)
    have ht1 : 1 ≤ t := le_max_left _ _
    have htu : u / 2 ≤ t := le_max_right _ _
    have htu' : 2 * t ≤ u + 1 := by
      rcases le_total 1 (u / 2) with h | h
      · rw [ht, max_eq_right h]; linarith
      · rw [ht, max_eq_left h]; linarith
    have ht0 : 0 < t := by linarith
    set Y := Finset.univ.filter (fun y => sh y = s) with hY
    have hYb : ∀ y ∈ Y, u ≤ 1 + d.rho y o ∧ 1 + d.rho y o < 2 * u := fun y hy => by
      rw [hY, Finset.mem_filter] at hy
      have h := bsp_shell d o y
      have hs : Nat.log 2 ⌊1 + d.rho y o⌋₊ = s := hy.2
      rw [hs] at h
      refine ⟨h.1, ?_⟩
      have := h.2
      rw [pow_succ] at this
      linarith
    set Vin : Site l → Site l → ℂ := fun x y => ∑ z, T y z *
      (if 1 + d.rho z o < t then ((g z - g x : ℝ) : ℂ) * T' z x else 0) with hVin
    set Vout : Site l → Site l → ℂ := fun x y => ∑ z, T y z *
      (if 1 + d.rho z o < t then 0 else ((g z - g x : ℝ) : ℂ) * T' z x) with hVout
    have hVs : ∀ x y, V x y = Vin x y + Vout x y := fun x y => by
      simp only [hV, hVin, hVout, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> ring
    have hpt : ∀ x, ∀ y ∈ Y, (1 + d.rho y o) ^ 6 * ‖V x y‖ ^ 2 ≤
        (2 * u) ^ 6 * (2 * ‖Vin x y‖ ^ 2 + 2 * ‖Vout x y‖ ^ 2) := fun x y hy => by
      have h1 : (1 + d.rho y o) ^ 6 ≤ (2 * u) ^ 6 :=
        pow_le_pow_left₀ (by linarith [bsp_rho_nonneg d y o]) (hYb y hy).2.le 6
      have h2 : ‖V x y‖ ^ 2 ≤ 2 * ‖Vin x y‖ ^ 2 + 2 * ‖Vout x y‖ ^ 2 := by
        rw [hVs]
        have := norm_add_le (Vin x y) (Vout x y)
        nlinarith [norm_nonneg (Vin x y + Vout x y), sq_nonneg (‖Vin x y‖ - ‖Vout x y‖)]
      exact mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
    have hout : ∑ x ∈ I, ∑ y ∈ Y, ‖Vout x y‖ ^ 2 ≤
        α ^ 2 * (3 / t) ^ 34 * (d.m * KI) * (4 * KV) := by
      calc ∑ x ∈ I, ∑ y ∈ Y, ‖Vout x y‖ ^ 2
          ≤ ∑ x ∈ I, α ^ 2 * (3 / t) ^ 34 * (d.m * d.mass x * KI) := by
            refine Finset.sum_le_sum fun x hx => ?_
            calc ∑ y ∈ Y, ‖Vout x y‖ ^ 2 ≤ ∑ y, ‖Vout x y‖ ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    fun y _ _ => sq_nonneg _
              _ ≤ _ := hT _
              _ ≤ _ := bsp_out_x d hCP hsym hm hc hI ht0 T' hT'n g o x (hIo x hx) (hg x hx)
        _ = α ^ 2 * (3 / t) ^ 34 * (d.m * KI) * ∑ x ∈ I, d.mass x := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by ring
        _ ≤ _ := by gcongr
    have hin : ∑ x ∈ I, ∑ y ∈ Y, ‖Vin x y‖ ^ 2 ≤
        2 * α ^ 2 * (t ^ 6 + 729) * (d.m * KI * KV * t ^ 2 / t ^ 40) := by
      rw [Finset.sum_comm]
      calc ∑ y ∈ Y, ∑ x ∈ I, ‖Vin x y‖ ^ 2
          ≤ ∑ y ∈ Y, 2 * α ^ 2 * (t ^ 6 + 729) *
              ∑ z, (if 1 + d.rho z o < t then ‖d.C y z‖ ^ 2 else 0) :=
            Finset.sum_le_sum fun y _ =>
              bsp_in_y d hα T T' hTn hT' hT's I o ho hIo g hg y
        _ = 2 * α ^ 2 * (t ^ 6 + 729) *
              ∑ y ∈ Y, ∑ z, (if 1 + d.rho z o < t then ‖d.C y z‖ ^ 2 else 0) := by
            rw [Finset.mul_sum]
        _ ≤ _ := by
            gcongr
            exact bsp_in_sum d hCP hsym hm hc hI hKI hvol ht1 htu' o Y fun y hy => (hYb y hy).1
    have hnum := bsp_shell_num hu1 ht1 htu
    have hu' : (1 / 2 : ℝ) ^ s = 1 / u := by rw [hu, _root_.one_div_pow]
    calc ∑ x ∈ I, ∑ y ∈ Y, (1 + d.rho y o) ^ 6 * ‖V x y‖ ^ 2
        ≤ ∑ x ∈ I, ∑ y ∈ Y, (2 * u) ^ 6 * (2 * ‖Vin x y‖ ^ 2 + 2 * ‖Vout x y‖ ^ 2) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y hy => hpt x y hy
      _ = (2 * u) ^ 6 * (2 * (∑ x ∈ I, ∑ y ∈ Y, ‖Vin x y‖ ^ 2) +
            2 * ∑ x ∈ I, ∑ y ∈ Y, ‖Vout x y‖ ^ 2) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      _ ≤ (2 * u) ^ 6 * (2 * (2 * α ^ 2 * (t ^ 6 + 729) * (d.m * KI * KV * t ^ 2 / t ^ 40)) +
            2 * (α ^ 2 * (3 / t) ^ 34 * (d.m * KI) * (4 * KV))) := by gcongr
      _ = (KI * KV) * d.m * α ^ 2 *
            ((2 * u) ^ 6 * (8 * (3 / t) ^ 34 + 4 * ((t ^ 6 + 729) / t ^ 38))) := by
          field_simp
          ring
      _ ≤ (KI * KV) * d.m * α ^ 2 * (Kb / u) := by gcongr
      _ = _ := by rw [hu']; ring
  have hP : ∑ x ∈ I, ∑ y, (1 + d.rho y o) ^ 6 * ‖V x y‖ ^ 2 ≤
      2 * Kb * (KI * KV) * d.m * α ^ 2 := by
    have hfib : ∀ x, ∑ y, (1 + d.rho y o) ^ 6 * ‖V x y‖ ^ 2 =
        ∑ s ∈ S, ∑ y ∈ Finset.univ.filter (fun y => sh y = s),
          (1 + d.rho y o) ^ 6 * ‖V x y‖ ^ 2 := fun x =>
      (Finset.sum_fiberwise_of_maps_to (fun y _ => Finset.mem_image_of_mem sh
        (Finset.mem_univ y)) _).symm
    simp only [hfib]
    rw [Finset.sum_comm]
    calc ∑ s ∈ S, ∑ x ∈ I, ∑ y ∈ Finset.univ.filter (fun y => sh y = s),
          (1 + d.rho y o) ^ 6 * ‖V x y‖ ^ 2
        ≤ ∑ s ∈ S, Kb * (KI * KV) * d.m * α ^ 2 * (1 / 2) ^ s := Finset.sum_le_sum hshell
      _ = Kb * (KI * KV) * d.m * α ^ 2 * ∑ s ∈ S, (1 / 2 : ℝ) ^ s := by rw [Finset.mul_sum]
      _ ≤ Kb * (KI * KV) * d.m * α ^ 2 * 2 := by
          gcongr
          exact bsp_geom S
      _ = _ := by ring
  calc ∑ x ∈ I, ∑ y, φ x y ^ 2 * ‖V x y‖ ^ 2
      ≤ ∑ x ∈ I, ∑ y, 729 * σ ^ 2 * ((1 + d.rho y o) ^ 6 * ‖V x y‖ ^ 2) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y _ => by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hφ' x hx y) (sq_nonneg _)
    _ = 729 * σ ^ 2 * ∑ x ∈ I, ∑ y, (1 + d.rho y o) ^ 6 * ‖V x y‖ ^ 2 := by
        simp only [Finset.mul_sum]
    _ ≤ 729 * σ ^ 2 * (2 * Kb * (KI * KV) * d.m * α ^ 2) := by gcongr
    _ = _ := by ring

/-! ### Rearrangements of the tested insertions -/

/-- Exchange of a triple sum. -/
private theorem bsp_sum3 (φ : Site l → Site l → Site l → ℂ) :
    ∑ b, ∑ j, ∑ x, φ b j x = ∑ x, ∑ j, ∑ b, φ b j x := by
  calc ∑ b, ∑ j, ∑ x, φ b j x = ∑ j, ∑ b, ∑ x, φ b j x := Finset.sum_comm
    _ = ∑ j, ∑ x, ∑ b, φ b j x := Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- A source at the row index: `∑_{ab} Δ_ab X_ab ∑_j ρ(j)_a (Y[q(j)]Y')_ab
= ∑_a ∑_x W_xa Y_ax (Y' w_a)_x` with `W_xa = ∑_j q(j)_x ρ(j)_a` and
`w_a(b) = (f_b − f_a)(g_b − g_a) X_ab`. -/
private theorem bsp_id_a (X Y Y' : Matrix (Site l) (Site l) ℂ) (ρ q : Site l → Site l → ℂ)
    (f g : Site l → ℝ) :
    ∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
        (X a b * ∑ j, ρ j a * ∑ x, Y a x * q j x * Y' x b) =
      ∑ a, ∑ x, (∑ j, q j x * ρ j a) * Y a x *
        ∑ b, Y' x b * ((((f b - f a) * (g b - g a) : ℝ) : ℂ) * X a b) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [bsp_sum3]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- Two separate insertions: `∑_{ab} Δ_ab ∑_j (Y[p(j)]Y')_ab (X[q(j)]X')_ab
= ∑_y ∑_x W_xy (A₁B₁ + A₂B₂ − A₃B₃ − A₄B₄)(x)`, with the tests centred at `y`. -/
private theorem bsp_id_sep (X X' Y Y' : Matrix (Site l) (Site l) ℂ) (p q : Site l → Site l → ℂ)
    (f g : Site l → ℝ)
    (hY : ∀ a x, Y x a = Y a x) (hX' : ∀ y b, X' b y = X' y b) :
    ∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
        ∑ j, (∑ x, Y a x * p j x * Y' x b) * (∑ y, X a y * q j y * X' y b) =
      ∑ y, ∑ x, (∑ j, p j x * q j y) *
        ((∑ a, Y x a * ((((f a - f y) * (g a - g y) : ℝ) : ℂ) * X a y)) *
            (∑ b, Y' x b * X' b y) +
          (∑ a, Y x a * X a y) *
            (∑ b, Y' x b * ((((f b - f y) * (g b - g y) : ℝ) : ℂ) * X' b y)) -
          (∑ a, Y x a * (((f a - f y : ℝ) : ℂ) * X a y)) *
            (∑ b, Y' x b * (((g b - g y : ℝ) : ℂ) * X' b y)) -
          (∑ a, Y x a * (((g a - g y : ℝ) : ℂ) * X a y)) *
            (∑ b, Y' x b * (((f b - f y : ℝ) : ℂ) * X' b y))) := by
  -- both sides are `∑_{a b x y j}` of the same terms
  have hL : ∀ a b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
      ∑ j, (∑ x, Y a x * p j x * Y' x b) * (∑ y, X a y * q j y * X' y b) =
      ∑ y, ∑ x, ∑ j, p j x * q j y * (Y a x * X a y * Y' x b * X' y b *
        (((f a - f b) * (g a - g b) : ℝ) : ℂ)) := fun a b => by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [bsp_sum3]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [hL]
  have hR : ∀ y x, (∑ j, p j x * q j y) *
        ((∑ a, Y x a * ((((f a - f y) * (g a - g y) : ℝ) : ℂ) * X a y)) *
            (∑ b, Y' x b * X' b y) +
          (∑ a, Y x a * X a y) *
            (∑ b, Y' x b * ((((f b - f y) * (g b - g y) : ℝ) : ℂ) * X' b y)) -
          (∑ a, Y x a * (((f a - f y : ℝ) : ℂ) * X a y)) *
            (∑ b, Y' x b * (((g b - g y : ℝ) : ℂ) * X' b y)) -
          (∑ a, Y x a * (((g a - g y : ℝ) : ℂ) * X a y)) *
            (∑ b, Y' x b * (((f b - f y : ℝ) : ℂ) * X' b y))) =
      ∑ a, ∑ b, ∑ j, p j x * q j y * (Y a x * X a y * Y' x b * X' y b *
        (((f a - f b) * (g a - g b) : ℝ) : ℂ)) := fun y x => by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun j _ => ?_
    rw [hY a x, hX' y b]
    push_cast
    ring
  simp only [hR]
  -- reorder `∑_a ∑_b ∑_y ∑_x` into `∑_y ∑_x ∑_a ∑_b`
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
  exact Finset.sum_comm

/-! ### The integrand of (5.27) -/

/-- `|z|² − |w|² = Re(2w̄(z − w) + |z − w|²)`. -/
private theorem bsp_norm_diff (z w : ℂ) :
    ‖z‖ ^ 2 - ‖w‖ ^ 2 = (2 * conj w * (z - w) + conj (z - w) * (z - w)).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- The algebra behind (5.27): inserting the noise and drift of `C_ab` of (5.13)
into the off-diagonal entry (5.24), the bracket is the real part of the sum of the ten terms
`2C̄(C[v]C) + 2C̄(CBC) + (Im v_a + Im v_b)|C|² + ∑_j (r_a r_b |C|² + C̄(r_a + r_b)(N⁰ + N¹)
+ (r_a + r_b)N̄⁰C + 2N̄⁰N¹ + |N¹|² + ½(r_a + r_b)(N̄¹C + C̄N¹))`. -/
private theorem bsp_kap_alg (c P1 P2 : ℂ) (va vb : ℝ) (ra rb : Site l → ℝ)
    (N0 N1 : Site l → ℂ) :
    2 * (conj c * ((-c + (P1 + P2) + (((va + vb) / 2 - (∑ i, (ra i - rb i) ^ 2) / 8 : ℝ) : ℂ) * c +
      (∑ i, ((ra i + rb i : ℝ) : ℂ) * (N0 i + N1 i)) / 2) + c)).re +
      ∑ j, (‖N0 j + N1 j + (((ra j + rb j) / 2 : ℝ) : ℂ) * c‖ ^ 2 - ‖N0 j‖ ^ 2) =
    (2 * (conj c * P1) + 2 * (conj c * P2) + ((va + vb : ℝ) : ℂ) * (conj c * c) +
      ∑ j, (((ra j * rb j : ℝ) : ℂ) * (conj c * c) +
        ((ra j + rb j : ℝ) : ℂ) * (conj c * N0 j) + ((ra j + rb j : ℝ) : ℂ) * (conj c * N1 j) +
        ((ra j + rb j : ℝ) : ℂ) * (conj (N0 j) * c) + 2 * (conj (N0 j) * N1 j) +
        conj (N1 j) * N1 j +
        (((ra j + rb j) / 2 : ℝ) : ℂ) * (conj (N1 j) * c + conj c * N1 j))).re := by
  set t : Site l → ℝ := fun j => (ra j + rb j) / 2 with ht
  have h1 : ∀ j, ‖N0 j + N1 j + ((t j : ℝ) : ℂ) * c‖ ^ 2 - ‖N0 j‖ ^ 2 =
      (2 * conj (N0 j) * (N1 j + (t j : ℂ) * c) +
        conj (N1 j + (t j : ℂ) * c) * (N1 j + (t j : ℂ) * c)).re := fun j => by
    rw [bsp_norm_diff, show N0 j + N1 j + (t j : ℂ) * c - N0 j = N1 j + (t j : ℂ) * c by ring]
  rw [Finset.sum_congr rfl fun j _ => h1 j, ← Complex.re_sum,
    show ∀ z : ℂ, 2 * z.re = (2 * z).re from fun z => by simp, ← Complex.add_re]
  congr 1
  have hs : ((∑ j, (-(ra j - rb j) ^ 2 / 4 : ℝ)) : ℝ) = -(∑ i, (ra i - rb i) ^ 2) / 4 := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
  have hE : ∀ j, (((ra j * rb j : ℝ) : ℂ) * (conj c * c) +
        ((ra j + rb j : ℝ) : ℂ) * (conj c * N0 j) + ((ra j + rb j : ℝ) : ℂ) * (conj c * N1 j) +
        ((ra j + rb j : ℝ) : ℂ) * (conj (N0 j) * c) + 2 * (conj (N0 j) * N1 j) +
        conj (N1 j) * N1 j +
        (((ra j + rb j) / 2 : ℝ) : ℂ) * (conj (N1 j) * c + conj c * N1 j)) =
      ((-(ra j - rb j) ^ 2 / 4 : ℝ) : ℂ) * (conj c * c) +
        conj c * (((ra j + rb j : ℝ) : ℂ) * (N0 j + N1 j)) +
        (2 * conj (N0 j) * (N1 j + (t j : ℂ) * c) +
          conj (N1 j + (t j : ℂ) * c) * (N1 j + (t j : ℂ) * c)) := fun j => by
    simp only [ht, map_add, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have hA : ∑ j, ((-(ra j - rb j) ^ 2 / 4 : ℝ) : ℂ) * (conj c * c) =
      ((-(∑ i, (ra i - rb i) ^ 2) / 4 : ℝ) : ℂ) * (conj c * c) := by
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hs]
  have hB : ∑ j, conj c * (((ra j + rb j : ℝ) : ℂ) * (N0 j + N1 j)) =
      conj c * ∑ j, ((ra j + rb j : ℝ) : ℂ) * (N0 j + N1 j) := by
    rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun j _ => hE j]
  simp only [Finset.sum_add_distrib, hA, hB]
  push_cast
  ring

/-- (5.27) in integrand form: off the diagonal, `ℛ_ab = −γ Re κ_ab` with `κ_ab` the
ten terms of the algebraic identity above, at the state `p`. -/
private theorem bsp_res_kap {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (d : RespData l) (hd : stateData' H0 E γ p = d) {a b : Site l}
    (hab : a ≠ b) :
    stateRes' H0 E γ p a b = -γ * (2 * (conj (d.C a b) * (d.C * diagonal d.v * d.C) a b) +
      2 * (conj (d.C a b) * (d.C * d.B * d.C) a b) +
      (((d.v a).im + (d.v b).im : ℝ) : ℂ) * (conj (d.C a b) * d.C a b) +
      ∑ j, ((((d.u j a).im * (d.u j b).im : ℝ) : ℂ) * (conj (d.C a b) * d.C a b) +
        (((d.u j a).im + (d.u j b).im : ℝ) : ℂ) * (conj (d.C a b) * d.N0 j a b) +
        (((d.u j a).im + (d.u j b).im : ℝ) : ℂ) * (conj (d.C a b) * d.N1 j a b) +
        (((d.u j a).im + (d.u j b).im : ℝ) : ℂ) * (conj (d.N0 j a b) * d.C a b) +
        2 * (conj (d.N0 j a b) * d.N1 j a b) + conj (d.N1 j a b) * d.N1 j a b +
        ((((d.u j a).im + (d.u j b).im) / 2 : ℝ) : ℂ) *
          (conj (d.N1 j a b) * d.C a b + conj (d.C a b) * d.N1 j a b))).re := by
  obtain ⟨hm, hβ, hν, hG, q, hq0, hq1, hgap⟩ := bsp_data hH hγ hp
  obtain ⟨-, -, -, -, -, -, -, -, hdet, -⟩ :=
    resp_markov (bsp_herm hH p.1) (bsp_real hH p.1) _ hm hβ hν hG ⟨hq0, hq1⟩ hgap
  have hCr := C_response' hH hγ hp
  rw [hd] at hdet hCr
  have hn : ∀ j, noiseCoef γ (fun p' => (stateData' H0 E γ p').C a b) p j =
      d.N0 j a b + d.N1 j a b + ((((d.u j a).im + (d.u j b).im) / 2 : ℝ) : ℂ) * d.C a b :=
    fun j => by rw [(hCr j a b).1, bsp_Nxi_split d hdet]
  have hg : gen γ (fun p' => (stateData' H0 E γ p').C a b) p =
      -d.C a b + ((d.C * diagonal d.v * d.C) a b + (d.C * d.B * d.C) a b) +
        ((((d.v a).im + (d.v b).im) / 2 -
          (∑ i, ((d.u i a).im - (d.u i b).im) ^ 2) / 8 : ℝ) : ℂ) * d.C a b +
        (∑ i, (((d.u i a).im + (d.u i b).im : ℝ) : ℂ) * (d.N0 i a b + d.N1 i a b)) / 2 := by
    rw [(hCr a a b).2]
    simp only [bsp_Nxi_split d hdet, RespData.Vc, Matrix.mul_add, Matrix.add_mul,
      Matrix.add_apply]
  rw [bsp_Res_off hH hγ hp hab, hd, hg]
  simp only [hn]
  rw [bsp_kap_alg (d.C a b) ((d.C * diagonal d.v * d.C) a b) ((d.C * d.B * d.C) a b) (d.v a).im
    (d.v b).im (fun i => (d.u i a).im) (fun i => (d.u i b).im) (fun j => d.N0 j a b)
    (fun j => d.N1 j a b)]

/-- For a real symmetric matrix with zero row sums,
`fᵀMg = −½ ∑_{ab} M_ab (f_a − f_b)(g_a − g_b)`. -/
private theorem bsp_quadR {M : Site l → Site l → ℝ} (hsym : ∀ a b, M a b = M b a)
    (hrow : ∀ a, ∑ b, M a b = 0) (f g : Site l → ℝ) :
    ∑ a, ∑ b, f a * M a b * g b = -(1 / 2) * ∑ a, ∑ b, M a b * ((f a - f b) * (g a - g b)) := by
  have h1 : ∑ a, ∑ b, M a b * (f a * g a) = 0 := by
    simp only [← Finset.sum_mul, hrow, zero_mul, Finset.sum_const_zero]
  have h2 : ∑ a, ∑ b, M a b * (f b * g b) = 0 := by
    rw [Finset.sum_comm]
    simp only [fun a b => hsym b a, ← Finset.sum_mul, hrow, zero_mul, Finset.sum_const_zero]
  have h3 : ∑ a, ∑ b, M a b * (f b * g a) = ∑ a, ∑ b, f a * M a b * g b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hsym b a]
    ring
  have e : ∀ a b, M a b * ((f a - f b) * (g a - g b)) =
      M a b * (f a * g a) - f a * M a b * g b - M a b * (f b * g a) +
        M a b * (f b * g b) := fun a b => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2, h3]
  ring

/-! ### Entries and covariances -/

/-- `(C[w]C)_ab = ∑_x C_ax w_x C_xb`. -/
private theorem bsp_CwC (M : Matrix (Site l) (Site l) ℂ) (w : Site l → ℂ) (a b : Site l) :
    (M * diagonal w * M) a b = ∑ x, M a x * w x * M x b := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

/-- `(CBC)_ab = ∑_x ∑_y C_ax (C_xy W_xy) C_yb` with
`W_xy = ∑_j (u(j)_x u(j)_y − Z(j)_x u(j)_y − u(j)_x Z(j)_y)`. -/
private theorem bsp_CBC (d : RespData l) (a b : Site l) :
    (d.C * d.B * d.C) a b = ∑ x, ∑ y, d.C a x * (d.C x y * ∑ j, (d.u j x * d.u j y -
      d.Zdir j x * d.u j y - d.u j x * d.Zdir j y)) * d.C y b := by
  have hB : ∀ x y, d.B x y = d.C x y * ∑ j, (d.u j x * d.u j y -
      d.Zdir j x * d.u j y - d.u j x * d.Zdir j y) := fun x y => by
    simp only [RespData.B, Matrix.sum_apply, Matrix.sub_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [Matrix.mul_apply, hB, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The mixed covariance: `∑_x c_x |∑_j Z(j)_x q(j)_y|² = 𝔪⁻¹ ∑_j |q(j)_y|²`. -/
private theorem bsp_Zcov (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (q : Site l → Site l → ℂ) (y : Site l) :
    ∑ x, d.mass x * ‖∑ j, d.Zdir j x * q j y‖ ^ 2 = (∑ j, ‖q j y‖ ^ 2) / d.m := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · have hZ : d.Zdir x x = ((1 / Real.sqrt (d.m * d.mass x) : ℝ) : ℂ) := by
      simp [RespData.Zdir]
    rw [hZ, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, one_pow,
      Real.sq_sqrt (mul_pos hm (hc x)).le]
    field_simp [(hc x).ne']
  · intro j _ hj
    simp [RespData.Zdir, Ne.symm hj]
  · simp

/-- The pointwise covariance: `|∑_j p(j)_x q(j)_y| ≤ ω` when both have `∑_j |·|² ≤ ω`. -/
private theorem bsp_pcov {ω : ℝ} (p q : Site l → ℂ) (hp : ∑ j, ‖p j‖ ^ 2 ≤ ω)
    (hq : ∑ j, ‖q j‖ ^ 2 ≤ ω) : ‖∑ j, p j * q j‖ ≤ ω := by
  refine (bsp_cs p q).trans ?_
  have h0 : 0 ≤ ω := (Finset.sum_nonneg fun j _ => sq_nonneg ‖p j‖).trans hp
  calc Real.sqrt (∑ j, ‖p j‖ ^ 2) * Real.sqrt (∑ j, ‖q j‖ ^ 2)
      ≤ Real.sqrt ω * Real.sqrt ω := mul_le_mul (Real.sqrt_le_sqrt hp) (Real.sqrt_le_sqrt hq)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = ω := Real.mul_self_sqrt h0

/-- A tested column: `∑_a |φ_a X_a|² ≤ β² 𝔪 c_y K_I` for `|X_a| ≤ |C_ay|`, `|φ_a| ≤ β R_ay⁶`. -/
private theorem bsp_leg (d : RespData l) {KI β : ℝ}
    (hCP : ∀ x a, ‖d.C x a‖ ^ 2 = d.m * d.mass x * d.P x a)
    (hsym : ∀ a b, d.C b a = d.C a b) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hI : ∀ x, ∑ a, d.P x a * (1 + d.rho x a) ^ 40 ≤ KI) (y : Site l) (X : Site l → ℂ)
    (hX : ∀ a, ‖X a‖ ≤ ‖d.C a y‖) (φ : Site l → ℝ) (hφ : ∀ a, |φ a| ≤ β * (1 + d.rho a y) ^ 6) :
    ∑ a, ‖(φ a : ℂ) * X a‖ ^ 2 ≤ β ^ 2 * (d.m * d.mass y * KI) := by
  have hβ : 0 ≤ β := by
    have := (abs_nonneg _).trans (hφ y)
    simpa [bsp_rho_self] using this
  have hcol := bsp_col40 d hCP hsym hm hc hI y
  calc ∑ a, ‖(φ a : ℂ) * X a‖ ^ 2 ≤ ∑ a, β ^ 2 * ((1 + d.rho a y) ^ 40 * ‖d.C a y‖ ^ 2) :=
        Finset.sum_le_sum fun a _ => by
          have hR : 1 ≤ 1 + d.rho a y := by linarith [bsp_rho_nonneg d a y]
          have h1 : φ a ^ 2 ≤ (β * (1 + d.rho a y) ^ 6) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hφ a) 2
          have h2 : (1 + d.rho a y) ^ 12 ≤ (1 + d.rho a y) ^ 40 :=
            pow_le_pow_right₀ hR (by norm_num)
          have h3 : ‖X a‖ ^ 2 ≤ ‖d.C a y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hX a) 2
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
          calc φ a ^ 2 * ‖X a‖ ^ 2 ≤ (β * (1 + d.rho a y) ^ 6) ^ 2 * ‖d.C a y‖ ^ 2 :=
                mul_le_mul h1 h3 (sq_nonneg _) (sq_nonneg _)
            _ = β ^ 2 * ((1 + d.rho a y) ^ 12 * ‖d.C a y‖ ^ 2) := by ring
            _ ≤ _ := by gcongr
    _ = β ^ 2 * ∑ a, (1 + d.rho a y) ^ 40 * ‖d.C a y‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcol (sq_nonneg β)

/-- The tests at the centre `y`: `|f_a − f_y| ≤ α_y R_ay⁶`, `|(f_a − f_y)(g_a − g_y)| ≤
α_y σ_y R_ay⁶`. -/
private theorem bsp_test6 (d : RespData l) (f : Site l → ℝ) (α : Site l → ℝ)
    (hα : ∀ x, 0 ≤ α x) (hf : ∀ a x, |f a - f x| ≤ α x * (1 + d.rho a x) ^ 3) (a y : Site l) :
    |f a - f y| ≤ α y * (1 + d.rho a y) ^ 6 := by
  have hR : 1 ≤ 1 + d.rho a y := by linarith [bsp_rho_nonneg d a y]
  refine (hf a y).trans (mul_le_mul_of_nonneg_left ?_ (hα y))
  exact pow_le_pow_right₀ hR (by norm_num)

/-- The product of two tests at the centre `y`. -/
private theorem bsp_test66 (d : RespData l) (f g : Site l → ℝ) (α σ : Site l → ℝ)
    (hf : ∀ a x, |f a - f x| ≤ α x * (1 + d.rho a x) ^ 3)
    (hg : ∀ a x, |g a - g x| ≤ σ x * (1 + d.rho a x) ^ 3) (a y : Site l) :
    |(f a - f y) * (g a - g y)| ≤ α y * σ y * (1 + d.rho a y) ^ 6 := by
  rw [abs_mul]
  calc |f a - f y| * |g a - g y| ≤ (α y * (1 + d.rho a y) ^ 3) * (σ y * (1 + d.rho a y) ^ 3) :=
        mul_le_mul (hf a y) (hg a y) (abs_nonneg _)
          ((abs_nonneg _).trans (hf a y))
    _ = α y * σ y * (1 + d.rho a y) ^ 6 := by ring

/-! ### The terms with a source at an endpoint -/

/-- The tested row `w_a(b) = (f_b − f_a)(g_b − g_a) X_ab` has
`∑_b |w_a(b)|² ≤ (α_a σ_a)² 𝔪 c_a K_I`. -/
private theorem bsp_row (d : RespData l) {KI : ℝ}
    (hCP : ∀ x a, ‖d.C x a‖ ^ 2 = d.m * d.mass x * d.P x a)
    (hsym : ∀ a b, d.C b a = d.C a b) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hI : ∀ x, ∑ a, d.P x a * (1 + d.rho x a) ^ 40 ≤ KI) (X : Matrix (Site l) (Site l) ℂ)
    (hX : ∀ a b, ‖X a b‖ ≤ ‖d.C a b‖) (f g α σ : Site l → ℝ)
    (hf : ∀ a x, |f a - f x| ≤ α x * (1 + d.rho a x) ^ 3)
    (hg : ∀ a x, |g a - g x| ≤ σ x * (1 + d.rho a x) ^ 3) (a : Site l) :
    ∑ b, ‖(((f b - f a) * (g b - g a) : ℝ) : ℂ) * X a b‖ ^ 2 ≤
      (α a * σ a) ^ 2 * (d.m * d.mass a * KI) :=
  bsp_leg d hCP hsym hm hc hI a (fun b => X a b) (fun b => (hX a b).trans (le_of_eq (by
    rw [hsym]))) _ fun b => bsp_test66 d f g α σ hf hg b a

/-- `∑_x |Y_ax|² ≤ 𝔪 c_a K_I` for `|Y_ax| ≤ |C_ax|`. -/
private theorem bsp_rowY (d : RespData l) {KI : ℝ}
    (hCP : ∀ x a, ‖d.C x a‖ ^ 2 = d.m * d.mass x * d.P x a)
    (hsym : ∀ a b, d.C b a = d.C a b) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hI : ∀ x, ∑ a, d.P x a * (1 + d.rho x a) ^ 40 ≤ KI) (Y : Matrix (Site l) (Site l) ℂ)
    (hY : ∀ a b, ‖Y a b‖ ≤ ‖d.C a b‖) (a : Site l) :
    ∑ x, ‖Y a x‖ ^ 2 ≤ d.m * d.mass a * KI := by
  have h := bsp_leg d (β := 1) hCP hsym hm hc hI a (fun x => Y a x)
    (fun x => (hY a x).trans (le_of_eq (by rw [hsym]))) (fun _ => 1) fun x => by
      have : 1 ≤ (1 + d.rho x a) ^ 6 :=
        one_le_pow₀ (by linarith [bsp_rho_nonneg d x a])
      simpa using this
  simpa using h

/-- A source at the row endpoint with the pointwise covariance (the `u`-insertions of (5.27)):
`|∑_{ab} Δ_ab X_ab ∑_j ρ(j)_a (Y[q(j)]Y')_ab| ≤ ω K_I 𝔪 ∑_a c_a α_a σ_a`. -/
private theorem bsp_src_uu (d : RespData l) {KI ω : ℝ}
    (hCP : ∀ x a, ‖d.C x a‖ ^ 2 = d.m * d.mass x * d.P x a)
    (hsym : ∀ a b, d.C b a = d.C a b) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hI : ∀ x, ∑ a, d.P x a * (1 + d.rho x a) ^ 40 ≤ KI) (hKI : 0 ≤ KI)
    (X Y Y' : Matrix (Site l) (Site l) ℂ) (hX : ∀ a b, ‖X a b‖ ≤ ‖d.C a b‖)
    (hY : ∀ a b, ‖Y a b‖ ≤ ‖d.C a b‖)
    (hY' : ∀ w : Site l → ℂ, ∑ x, ‖∑ b, Y' x b * w b‖ ^ 2 ≤ ∑ b, ‖w b‖ ^ 2)
    (ρ q : Site l → Site l → ℂ) (hω : 0 ≤ ω) (hW : ∀ x a, ‖∑ j, q j x * ρ j a‖ ≤ ω)
    (f g α σ : Site l → ℝ) (hα : ∀ x, 0 ≤ α x) (hσ : ∀ x, 0 ≤ σ x)
    (hf : ∀ a x, |f a - f x| ≤ α x * (1 + d.rho a x) ^ 3)
    (hg : ∀ a x, |g a - g x| ≤ σ x * (1 + d.rho a x) ^ 3) :
    ‖∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
        (X a b * ∑ j, ρ j a * ∑ x, Y a x * q j x * Y' x b)‖ ≤
      ω * KI * d.m * ∑ a, d.mass a * (α a * σ a) := by
  rw [bsp_id_a]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  set w : Site l → ℂ := fun b => (((f b - f a) * (g b - g a) : ℝ) : ℂ) * X a b with hw
  have h1 := bsp_uu (fun x => ∑ j, q j x * ρ j a) (fun x => Y a x)
    (fun x => ∑ b, Y' x b * w b) hω fun x => hW x a
  have hA := bsp_rowY d hCP hsym hm hc hI Y hY a
  have hB : ∑ x, ‖∑ b, Y' x b * w b‖ ^ 2 ≤ (α a * σ a) ^ 2 * (d.m * d.mass a * KI) :=
    (hY' w).trans (bsp_row d hCP hsym hm hc hI X hX f g α σ hf hg a)
  have hs : 0 ≤ d.m * d.mass a * KI := mul_nonneg (mul_nonneg hm.le (hc a).le) hKI
  have hασ : 0 ≤ α a * σ a := mul_nonneg (hα a) (hσ a)
  refine h1.trans ?_
  calc ω * (Real.sqrt (∑ x, ‖Y a x‖ ^ 2) * Real.sqrt (∑ x, ‖∑ b, Y' x b * w b‖ ^ 2))
      ≤ ω * (Real.sqrt (d.m * d.mass a * KI) *
          Real.sqrt ((α a * σ a) ^ 2 * (d.m * d.mass a * KI))) := by
        gcongr
    _ = ω * KI * d.m * (d.mass a * (α a * σ a)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hασ]
        linear_combination (ω * (α a * σ a)) * Real.mul_self_sqrt hs

/-- `|C_ax|²/c_x = 𝔪 c_a D_ax`. -/
private theorem bsp_CD (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x) (a x : Site l) :
    ‖d.C a x‖ ^ 2 / d.mass x = d.m * d.mass a * d.D a x := by
  have h1 := (hc a).ne'
  have h2 := (hc x).ne'
  have h3 := hm.ne'
  simp only [RespData.D]
  field_simp

/-- A source at the row endpoint with the mixed covariance (the `Z`-insertions of (5.27)):
`|∑_{ab} Δ_ab X_ab ∑_j ρ(j)_a (Y[q(j)]Y')_ab| ≤ μ (θ K_I)^{1/2} 𝔪 ∑_a c_a α_a σ_a` when
`∑_x c_x |∑_j q(j)_x ρ(j)_a|² ≤ μ²` and `Y'` smooths with constant `θ`. -/
private theorem bsp_src_mix (d : RespData l) {KI μ θ : ℝ}
    (hCP : ∀ x a, ‖d.C x a‖ ^ 2 = d.m * d.mass x * d.P x a)
    (hsym : ∀ a b, d.C b a = d.C a b) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hI : ∀ x, ∑ a, d.P x a * (1 + d.rho x a) ^ 40 ≤ KI) (hKI : 0 ≤ KI) (hθ : 0 ≤ θ)
    (X Y Y' : Matrix (Site l) (Site l) ℂ) (hX : ∀ a b, ‖X a b‖ ≤ ‖d.C a b‖)
    (hY : ∀ a b, ‖Y a b‖ ≤ ‖d.C a b‖)
    (hY' : ∀ (a : Site l) (w : Site l → ℂ), ∑ x, d.D a x * ‖(Y' *ᵥ w) x‖ ^ 2 ≤
      θ * ∑ b, ‖w b‖ ^ 2)
    (ρ q : Site l → Site l → ℂ) (hμ : 0 ≤ μ)
    (hW : ∀ a, ∑ x, d.mass x * ‖∑ j, q j x * ρ j a‖ ^ 2 ≤ μ ^ 2)
    (f g α σ : Site l → ℝ) (hα : ∀ x, 0 ≤ α x) (hσ : ∀ x, 0 ≤ σ x)
    (hf : ∀ a x, |f a - f x| ≤ α x * (1 + d.rho a x) ^ 3)
    (hg : ∀ a x, |g a - g x| ≤ σ x * (1 + d.rho a x) ^ 3) :
    ‖∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
        (X a b * ∑ j, ρ j a * ∑ x, Y a x * q j x * Y' x b)‖ ≤
      μ * Real.sqrt (θ * KI) * d.m * ∑ a, d.mass a * (α a * σ a) := by
  rw [bsp_id_a]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  set w : Site l → ℂ := fun b => (((f b - f a) * (g b - g a) : ℝ) : ℂ) * X a b with hw
  have h1 := bsp_mix d.mass hc (fun x => ∑ j, q j x * ρ j a) (fun x => Y a x)
    (fun x => ∑ b, Y' x b * w b)
  have hB : ∑ x, ‖Y a x‖ ^ 2 * ‖∑ b, Y' x b * w b‖ ^ 2 / d.mass x ≤
      d.m * d.mass a * (θ * ((α a * σ a) ^ 2 * (d.m * d.mass a * KI))) := by
    calc ∑ x, ‖Y a x‖ ^ 2 * ‖∑ b, Y' x b * w b‖ ^ 2 / d.mass x
        ≤ ∑ x, d.m * d.mass a * (d.D a x * ‖(Y' *ᵥ w) x‖ ^ 2) :=
          Finset.sum_le_sum fun x _ => by
            rw [mul_div_right_comm, ← mul_assoc, ← bsp_CD d hm hc a x]
            have : ‖Y a x‖ ^ 2 / d.mass x ≤ ‖d.C a x‖ ^ 2 / d.mass x :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hY a x) 2)
                (hc x).le
            exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
      _ = d.m * d.mass a * ∑ x, d.D a x * ‖(Y' *ᵥ w) x‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ((hY' a w).trans ?_)
            (mul_nonneg hm.le (hc a).le)
          exact mul_le_mul_of_nonneg_left (bsp_row d hCP hsym hm hc hI X hX f g α σ hf hg a) hθ
  have hs : 0 ≤ d.m * d.mass a := mul_nonneg hm.le (hc a).le
  have hασ : 0 ≤ α a * σ a := mul_nonneg (hα a) (hσ a)
  refine h1.trans ?_
  calc Real.sqrt (∑ x, d.mass x * ‖∑ j, q j x * ρ j a‖ ^ 2) *
        Real.sqrt (∑ x, ‖Y a x‖ ^ 2 * ‖∑ b, Y' x b * w b‖ ^ 2 / d.mass x)
      ≤ Real.sqrt (μ ^ 2) *
          Real.sqrt (d.m * d.mass a * (θ * ((α a * σ a) ^ 2 * (d.m * d.mass a * KI)))) := by
        gcongr
        exact hW a
    _ = μ * Real.sqrt (θ * KI) * d.m * (d.mass a * (α a * σ a)) := by
        have e : d.m * d.mass a * (θ * ((α a * σ a) ^ 2 * (d.m * d.mass a * KI))) =
            (θ * KI) * ((α a * σ a) * (d.m * d.mass a)) ^ 2 := by ring
        rw [Real.sqrt_sq hμ, e, Real.sqrt_mul (mul_nonneg hθ hKI),
          Real.sqrt_sq (mul_nonneg hασ hs)]
        ring

/-! ### The separable terms -/

/-- `∑_a |X_a|² ≤ 𝔪 c_y K_I` for `|X_a| ≤ |C_ay|`. -/
private theorem bsp_col1 (d : RespData l) {KI : ℝ}
    (hCP : ∀ x a, ‖d.C x a‖ ^ 2 = d.m * d.mass x * d.P x a)
    (hsym : ∀ a b, d.C b a = d.C a b) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hI : ∀ x, ∑ a, d.P x a * (1 + d.rho x a) ^ 40 ≤ KI) (y : Site l) (X : Site l → ℂ)
    (hX : ∀ a, ‖X a‖ ≤ ‖d.C a y‖) :
    ∑ a, ‖X a‖ ^ 2 ≤ d.m * d.mass y * KI := by
  have h := bsp_leg d (β := 1) hCP hsym hm hc hI y X hX (fun _ => 1) fun a => by
    have : 1 ≤ (1 + d.rho a y) ^ 6 := one_le_pow₀ (by linarith [bsp_rho_nonneg d a y])
    simpa using this
  simpa using h

/-- A pair of legs under a pointwise weight: `|∑_x W_x (Ya)_x (Y'b)_x| ≤ ω ‖a‖ ‖b‖`. -/
private theorem bsp_pair_uu {ω Sa Sb : ℝ} (Y Y' : Matrix (Site l) (Site l) ℂ)
    (hY : ∀ w : Site l → ℂ, ∑ x, ‖∑ b, Y x b * w b‖ ^ 2 ≤ ∑ b, ‖w b‖ ^ 2)
    (hY' : ∀ w : Site l → ℂ, ∑ x, ‖∑ b, Y' x b * w b‖ ^ 2 ≤ ∑ b, ‖w b‖ ^ 2)
    (W : Site l → ℂ) (hω : 0 ≤ ω) (hW : ∀ x, ‖W x‖ ≤ ω) (a b : Site l → ℂ)
    (ha : ∑ z, ‖a z‖ ^ 2 ≤ Sa) (hb : ∑ z, ‖b z‖ ^ 2 ≤ Sb) :
    ‖∑ x, W x * (∑ z, Y x z * a z) * (∑ z, Y' x z * b z)‖ ≤
      ω * (Real.sqrt Sa * Real.sqrt Sb) := by
  refine (bsp_uu W _ _ hω hW).trans ?_
  gcongr
  · exact (hY a).trans ha
  · exact (hY' b).trans hb

/-- A pair of legs under a weight with `∑_x c_x |W_x|² ≤ μ²`, both legs smoothed by (5.17):
`|∑_x W_x (Ya)_x (Y'b)_x| ≤ μ 𝒜² ‖a‖ ‖b‖`. -/
private theorem bsp_pair_mix {c : Site l → ℝ} (hc : ∀ x, 0 < c x) {μ Ac Sa Sb : ℝ}
    (Y Y' : Matrix (Site l) (Site l) ℂ)
    (hY : ∀ w, wNorm 4 c (Y *ᵥ w) ≤ Ac * wNorm 2 c w)
    (hY' : ∀ w, wNorm 4 c (Y' *ᵥ w) ≤ Ac * wNorm 2 c w)
    (W : Site l → ℂ) (hμ : 0 ≤ μ) (hW : ∑ x, c x * ‖W x‖ ^ 2 ≤ μ ^ 2) (a b : Site l → ℂ)
    (ha : ∑ z, ‖a z‖ ^ 2 ≤ Sa) (hb : ∑ z, ‖b z‖ ^ 2 ≤ Sb) :
    ‖∑ x, W x * (∑ z, Y x z * a z) * (∑ z, Y' x z * b z)‖ ≤
      μ * Ac ^ 2 * (Real.sqrt Sa * Real.sqrt Sb) := by
  refine (bsp_mix c hc W _ _).trans ?_
  have h4 := bsp_four c hc (fun x => ∑ z, Y x z * a z) (fun x => ∑ z, Y' x z * b z)
  have q1 := bsp_q4 hc hY a
  have q2 := bsp_q4 hc hY' b
  simp only [mulVec, dotProduct] at q1 q2
  have hA0 : 0 ≤ Ac ^ 2 := sq_nonneg Ac
  have e1 : Real.sqrt (∑ x, c x * ‖W x‖ ^ 2) ≤ μ := by
    rw [← Real.sqrt_sq hμ]
    exact Real.sqrt_le_sqrt hW
  have e2 : ∑ x, ‖∑ z, Y x z * a z‖ ^ 2 * ‖∑ z, Y' x z * b z‖ ^ 2 / c x ≤
      (Ac ^ 2 * Sa) * (Ac ^ 2 * Sb) := by
    refine h4.trans (mul_le_mul (q1.trans ?_) (q2.trans ?_) (Real.sqrt_nonneg _) ?_)
    · exact mul_le_mul_of_nonneg_left ha hA0
    · exact mul_le_mul_of_nonneg_left hb hA0
    · exact mul_nonneg hA0 ((Finset.sum_nonneg fun z _ => sq_nonneg _).trans ha)
  have hSa : 0 ≤ Sa := (Finset.sum_nonneg fun z _ => sq_nonneg ‖a z‖).trans ha
  have hSb : 0 ≤ Sb := (Finset.sum_nonneg fun z _ => sq_nonneg ‖b z‖).trans hb
  calc Real.sqrt (∑ x, c x * ‖W x‖ ^ 2) *
        Real.sqrt (∑ x, ‖∑ z, Y x z * a z‖ ^ 2 * ‖∑ z, Y' x z * b z‖ ^ 2 / c x)
      ≤ μ * Real.sqrt ((Ac ^ 2 * Sa) * (Ac ^ 2 * Sb)) :=
        mul_le_mul e1 (Real.sqrt_le_sqrt e2) (Real.sqrt_nonneg _) hμ
    _ = μ * Ac ^ 2 * (Real.sqrt Sa * Real.sqrt Sb) := by
        rw [show (Ac ^ 2 * Sa) * (Ac ^ 2 * Sb) = (Ac ^ 2) ^ 2 * (Sa * Sb) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA0, Real.sqrt_mul hSa]
        ring

/-- `√(x²s) √(y²s) = xys` for `x, y, s ≥ 0`. -/
private theorem bsp_sqrt_pair {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) :
    Real.sqrt (x ^ 2 * s) * Real.sqrt (y ^ 2 * s) = x * y * s := by
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx,
    Real.sqrt_sq hy]
  linear_combination (x * y) * Real.mul_self_sqrt hs

/-- The four legs of a separable term at the centre `y`: for a pair bound
`‖Φ(a, b)‖ ≤ κ ‖a‖ ‖b‖`, the four products `(FG, 1)`, `(1, FG)`, `(F, G)`, `(G, F)` give
`4κ α_y σ_y 𝔪 c_y K_I`. -/
private theorem bsp_legs4 (d : RespData l) {KI κ : ℝ}
    (hCP : ∀ x a, ‖d.C x a‖ ^ 2 = d.m * d.mass x * d.P x a)
    (hsym : ∀ a b, d.C b a = d.C a b) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hI : ∀ x, ∑ a, d.P x a * (1 + d.rho x a) ^ 40 ≤ KI) (hKI : 0 ≤ KI)
    (X X' : Matrix (Site l) (Site l) ℂ) (hX : ∀ a b, ‖X a b‖ ≤ ‖d.C a b‖)
    (hX' : ∀ a b, ‖X' a b‖ ≤ ‖d.C a b‖) (f g α σ : Site l → ℝ) (hα : ∀ x, 0 ≤ α x)
    (hσ : ∀ x, 0 ≤ σ x) (hf : ∀ a x, |f a - f x| ≤ α x * (1 + d.rho a x) ^ 3)
    (hg : ∀ a x, |g a - g x| ≤ σ x * (1 + d.rho a x) ^ 3) (y : Site l)
    (Φ : (Site l → ℂ) → (Site l → ℂ) → ℂ)
    (hP : ∀ (Sa Sb : ℝ) (a b : Site l → ℂ), ∑ z, ‖a z‖ ^ 2 ≤ Sa →
      ∑ z, ‖b z‖ ^ 2 ≤ Sb → ‖Φ a b‖ ≤ κ * (Real.sqrt Sa * Real.sqrt Sb)) :
    ‖Φ (fun a => (((f a - f y) * (g a - g y) : ℝ) : ℂ) * X a y) (fun b => X' b y) +
      Φ (fun a => X a y) (fun b => (((f b - f y) * (g b - g y) : ℝ) : ℂ) * X' b y) -
      Φ (fun a => ((f a - f y : ℝ) : ℂ) * X a y) (fun b => ((g b - g y : ℝ) : ℂ) * X' b y) -
      Φ (fun a => ((g a - g y : ℝ) : ℂ) * X a y) (fun b => ((f b - f y : ℝ) : ℂ) * X' b y)‖ ≤
      4 * κ * KI * d.m * (d.mass y * (α y * σ y)) := by
  set s := d.m * d.mass y * KI with hs
  have hs0 : 0 ≤ s := mul_nonneg (mul_nonneg hm.le (hc y).le) hKI
  have L : ∀ (Z : Matrix (Site l) (Site l) ℂ), (∀ a b, ‖Z a b‖ ≤ ‖d.C a b‖) →
      ∀ (φ : Site l → ℝ) (β : ℝ), (∀ a, |φ a| ≤ β * (1 + d.rho a y) ^ 6) →
        ∑ a, ‖(φ a : ℂ) * Z a y‖ ^ 2 ≤ β ^ 2 * s := fun Z hZ φ β hφ =>
    bsp_leg d hCP hsym hm hc hI y (fun a => Z a y) (fun a => hZ a y) φ hφ
  have L1 : ∀ (Z : Matrix (Site l) (Site l) ℂ), (∀ a b, ‖Z a b‖ ≤ ‖d.C a b‖) →
      ∑ a, ‖Z a y‖ ^ 2 ≤ 1 ^ 2 * s := fun Z hZ => by
    rw [one_pow, one_mul]
    exact bsp_col1 d hCP hsym hm hc hI y (fun a => Z a y) fun a => hZ a y
  have h66 := bsp_test66 d f g α σ hf hg
  have h6f := bsp_test6 d f α hα hf
  have h6g := bsp_test6 d g σ hσ hg
  have hασ := mul_nonneg (hα y) (hσ y)
  have p1 := hP _ _ _ _ (L X hX _ _ fun a => h66 a y) (L1 X' hX')
  have p2 := hP _ _ _ _ (L1 X hX) (L X' hX' _ _ fun a => h66 a y)
  have p3 := hP _ _ _ _ (L X hX _ _ fun a => h6f a y) (L X' hX' _ _ fun a => h6g a y)
  have p4 := hP _ _ _ _ (L X hX _ _ fun a => h6g a y) (L X' hX' _ _ fun a => h6f a y)
  rw [bsp_sqrt_pair hασ zero_le_one hs0] at p1
  rw [bsp_sqrt_pair zero_le_one hασ hs0] at p2
  rw [bsp_sqrt_pair (hα y) (hσ y) hs0] at p3
  rw [bsp_sqrt_pair (hσ y) (hα y) hs0] at p4
  calc _ ≤ ‖Φ (fun a => (((f a - f y) * (g a - g y) : ℝ) : ℂ) * X a y) (fun b => X' b y)‖ +
        ‖Φ (fun a => X a y) (fun b => (((f b - f y) * (g b - g y) : ℝ) : ℂ) * X' b y)‖ +
        ‖Φ (fun a => ((f a - f y : ℝ) : ℂ) * X a y) (fun b => ((g b - g y : ℝ) : ℂ) * X' b y)‖ +
        ‖Φ (fun a => ((g a - g y : ℝ) : ℂ) * X a y) (fun b => ((f b - f y : ℝ) : ℂ) * X' b y)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans
          (add_le_add_left (norm_add_le _ _) _)) _)
    _ ≤ κ * (α y * σ y * 1 * s) + κ * (1 * (α y * σ y) * s) + κ * (α y * σ y * s) +
        κ * (σ y * α y * s) := by gcongr
    _ = _ := by rw [hs]; ring

/-- The separable terms with the pointwise covariance (`∑_j |N¹(j)|²` of (5.27)):
`|∑_{ab} Δ_ab ∑_j (Y[p(j)]Y')_ab (X[q(j)]X')_ab| ≤ 4ω K_I 𝔪 ∑_y c_y α_y σ_y`. -/
private theorem bsp_sep_uu (d : RespData l) {KI ω : ℝ}
    (hCP : ∀ x a, ‖d.C x a‖ ^ 2 = d.m * d.mass x * d.P x a)
    (hsym : ∀ a b, d.C b a = d.C a b) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hI : ∀ x, ∑ a, d.P x a * (1 + d.rho x a) ^ 40 ≤ KI) (hKI : 0 ≤ KI)
    (X X' Y Y' : Matrix (Site l) (Site l) ℂ) (hX : ∀ a b, ‖X a b‖ ≤ ‖d.C a b‖)
    (hX' : ∀ a b, ‖X' a b‖ ≤ ‖d.C a b‖) (hXs : ∀ a b, X' b a = X' a b)
    (hYs : ∀ a b, Y b a = Y a b)
    (hY : ∀ w : Site l → ℂ, ∑ x, ‖∑ b, Y x b * w b‖ ^ 2 ≤ ∑ b, ‖w b‖ ^ 2)
    (hY' : ∀ w : Site l → ℂ, ∑ x, ‖∑ b, Y' x b * w b‖ ^ 2 ≤ ∑ b, ‖w b‖ ^ 2)
    (p q : Site l → Site l → ℂ) (hω : 0 ≤ ω) (hW : ∀ x y, ‖∑ j, p j x * q j y‖ ≤ ω)
    (f g α σ : Site l → ℝ) (hα : ∀ x, 0 ≤ α x) (hσ : ∀ x, 0 ≤ σ x)
    (hf : ∀ a x, |f a - f x| ≤ α x * (1 + d.rho a x) ^ 3)
    (hg : ∀ a x, |g a - g x| ≤ σ x * (1 + d.rho a x) ^ 3) :
    ‖∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
        ∑ j, (∑ x, Y a x * p j x * Y' x b) * (∑ y, X a y * q j y * X' y b)‖ ≤
      4 * ω * KI * d.m * ∑ y, d.mass y * (α y * σ y) := by
  rw [bsp_id_sep X X' Y Y' p q f g (fun a x => hYs a x) (fun y b => hXs y b)]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  set Φ : (Site l → ℂ) → (Site l → ℂ) → ℂ := fun a b =>
    ∑ x, (∑ j, p j x * q j y) * (∑ z, Y x z * a z) * (∑ z, Y' x z * b z) with hΦ
  have hP : ∀ (Sa Sb : ℝ) (a b : Site l → ℂ), ∑ z, ‖a z‖ ^ 2 ≤ Sa →
      ∑ z, ‖b z‖ ^ 2 ≤ Sb → ‖Φ a b‖ ≤ ω * (Real.sqrt Sa * Real.sqrt Sb) :=
    fun Sa Sb a b ha hb => bsp_pair_uu Y Y' hY hY' _ hω (fun x => hW x y) a b ha hb
  refine le_of_eq_of_le ?_ (bsp_legs4 d hCP hsym hm hc hI hKI X X' hX hX' f g α σ hα hσ hf hg
    y Φ hP)
  congr 1
  simp only [hΦ, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- The separable terms with the mixed covariance (`2∑_j N̄⁰(j)N¹(j)` of (5.27)):
`|∑_{ab} Δ_ab ∑_j (Y[p(j)]Y')_ab (X[q(j)]X')_ab| ≤ 4μ𝒜² K_I 𝔪 ∑_y c_y α_y σ_y`. -/
private theorem bsp_sep_mix (d : RespData l) {KI μ Ac : ℝ}
    (hCP : ∀ x a, ‖d.C x a‖ ^ 2 = d.m * d.mass x * d.P x a)
    (hsym : ∀ a b, d.C b a = d.C a b) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hI : ∀ x, ∑ a, d.P x a * (1 + d.rho x a) ^ 40 ≤ KI) (hKI : 0 ≤ KI)
    (X X' Y Y' : Matrix (Site l) (Site l) ℂ) (hX : ∀ a b, ‖X a b‖ ≤ ‖d.C a b‖)
    (hX' : ∀ a b, ‖X' a b‖ ≤ ‖d.C a b‖) (hXs : ∀ a b, X' b a = X' a b)
    (hYs : ∀ a b, Y b a = Y a b)
    (hY : ∀ w, wNorm 4 d.mass (Y *ᵥ w) ≤ Ac * wNorm 2 d.mass w)
    (hY' : ∀ w, wNorm 4 d.mass (Y' *ᵥ w) ≤ Ac * wNorm 2 d.mass w)
    (p q : Site l → Site l → ℂ) (hμ : 0 ≤ μ)
    (hW : ∀ y, ∑ x, d.mass x * ‖∑ j, p j x * q j y‖ ^ 2 ≤ μ ^ 2)
    (f g α σ : Site l → ℝ) (hα : ∀ x, 0 ≤ α x) (hσ : ∀ x, 0 ≤ σ x)
    (hf : ∀ a x, |f a - f x| ≤ α x * (1 + d.rho a x) ^ 3)
    (hg : ∀ a x, |g a - g x| ≤ σ x * (1 + d.rho a x) ^ 3) :
    ‖∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
        ∑ j, (∑ x, Y a x * p j x * Y' x b) * (∑ y, X a y * q j y * X' y b)‖ ≤
      4 * (μ * Ac ^ 2) * KI * d.m * ∑ y, d.mass y * (α y * σ y) := by
  rw [bsp_id_sep X X' Y Y' p q f g (fun a x => hYs a x) (fun y b => hXs y b)]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  set Φ : (Site l → ℂ) → (Site l → ℂ) → ℂ := fun a b =>
    ∑ x, (∑ j, p j x * q j y) * (∑ z, Y x z * a z) * (∑ z, Y' x z * b z) with hΦ
  have hP : ∀ (Sa Sb : ℝ) (a b : Site l → ℂ), ∑ z, ‖a z‖ ^ 2 ≤ Sa →
      ∑ z, ‖b z‖ ^ 2 ≤ Sb → ‖Φ a b‖ ≤ (μ * Ac ^ 2) * (Real.sqrt Sa * Real.sqrt Sb) :=
    fun Sa Sb a b ha hb => bsp_pair_mix hc Y Y' hY hY' _ hμ (hW y) a b ha hb
  refine le_of_eq_of_le ?_ (bsp_legs4 d hCP hsym hm hc hI hKI X X' hX hX' f g α σ
    hα hσ hf hg y Φ hP)
  congr 1
  simp only [hΦ, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-! ### The three-site chain -/

/-- Exchange of a fourfold sum. -/
private theorem bsp_sum4 (φ : Site l → Site l → Site l → Site l → ℂ) :
    ∑ a, ∑ b, ∑ x, ∑ y, φ a b x y = ∑ y, ∑ x, ∑ a, ∑ b, φ a b x y := by
  calc ∑ a, ∑ b, ∑ x, ∑ y, φ a b x y = ∑ a, ∑ x, ∑ y, ∑ b, φ a b x y := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ a, ∑ b, φ a b x y := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The chain of (5.27), centred at the far endpoint `y`:
`∑_{ab} Δ_ab N_ab (M V M)_ab = ∑_y ∑_x V_xy (A₁ − A₂ − A₃ + A₄)_x` with
`A₁ = M[FG](NM)e_y`, `A₂ = M[F]N[G]Me_y`, `A₃ = M[G]N[F]Me_y`, `A₄ = MN[FG]Me_y`,
`F = f − f_y`, `G = g − g_y`. -/
private theorem bsp_id_chain (M N V : Matrix (Site l) (Site l) ℂ) (hM : ∀ a b, M b a = M a b)
    (f g : Site l → ℝ) :
    ∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
        (N a b * ∑ x, ∑ y, M a x * V x y * M y b) =
      ∑ y, ∑ x, V x y *
        ((∑ a, M x a * ((((f a - f y) * (g a - g y) : ℝ) : ℂ) * ∑ b, N a b * M b y)) -
          (∑ a, M x a * (((f a - f y : ℝ) : ℂ) * ∑ b, N a b * (((g b - g y : ℝ) : ℂ) * M b y))) -
          (∑ a, M x a * (((g a - g y : ℝ) : ℂ) * ∑ b, N a b * (((f b - f y : ℝ) : ℂ) * M b y))) +
          ∑ a, M x a * ∑ b, N a b * ((((f b - f y) * (g b - g y) : ℝ) : ℂ) * M b y)) := by
  have hL : ∀ a b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
      (N a b * ∑ x, ∑ y, M a x * V x y * M y b) =
      ∑ x, ∑ y, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * (N a b * (M a x * V x y * M y b)) :=
    fun a b => by simp only [Finset.mul_sum]
  simp only [hL]
  rw [bsp_sum4]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hM a x, hM y b]
  push_cast
  ring

/-- The chain at the centre `y`, for a functional `Φ(a) = ∑_x V_xy (Ma)_x` with `‖Φ(a)‖ ≤ κ ‖a‖`:
`‖Φ(a₁) − Φ(a₂) − Φ(a₃) + Φ(a₄)‖ ≤ κ (2 α_y σ_y (𝔪 c_y K_I)^{1/2} + N₁(y) + N₂(y))`. -/
private theorem bsp_chain_y (d : RespData l) {KI κ : ℝ}
    (hCP : ∀ x a, ‖d.C x a‖ ^ 2 = d.m * d.mass x * d.P x a)
    (hsym : ∀ a b, d.C b a = d.C a b) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hI : ∀ x, ∑ a, d.P x a * (1 + d.rho x a) ^ 40 ≤ KI) (hKI : 0 ≤ KI) (hκ : 0 ≤ κ)
    (hCc : ∀ w : Site l → ℂ, ∑ a, ‖∑ b, conj (d.C a b) * w b‖ ^ 2 ≤ ∑ b, ‖w b‖ ^ 2)
    (hCC : ∀ x a, ‖∑ b, d.C x b * conj (d.C a b)‖ ≤ ‖d.C x a‖)
    (f g α σ : Site l → ℝ) (hα : ∀ x, 0 ≤ α x) (hσ : ∀ x, 0 ≤ σ x)
    (hf : ∀ a x, |f a - f x| ≤ α x * (1 + d.rho a x) ^ 3)
    (hg : ∀ a x, |g a - g x| ≤ σ x * (1 + d.rho a x) ^ 3) (y : Site l)
    (Φ : (Site l → ℂ) → ℂ) (hΦ : ∀ a : Site l → ℂ, ‖Φ a‖ ≤ κ * Real.sqrt (∑ z, ‖a z‖ ^ 2)) :
    ‖Φ (fun a => (((f a - f y) * (g a - g y) : ℝ) : ℂ) * ∑ b, conj (d.C a b) * d.C b y) -
      Φ (fun a => ((f a - f y : ℝ) : ℂ) * ∑ b, conj (d.C a b) * (((g b - g y : ℝ) : ℂ) * d.C b y)) -
      Φ (fun a => ((g a - g y : ℝ) : ℂ) * ∑ b, conj (d.C a b) * (((f b - f y : ℝ) : ℂ) * d.C b y)) +
      Φ (fun a => ∑ b, conj (d.C a b) * ((((f b - f y) * (g b - g y) : ℝ) : ℂ) * d.C b y))‖ ≤
      κ * (2 * (α y * σ y) * Real.sqrt (d.m * d.mass y * KI) +
        Real.sqrt (∑ a, ‖((f a - f y : ℝ) : ℂ) *
          ∑ b, conj (d.C a b) * (((g b - g y : ℝ) : ℂ) * d.C b y)‖ ^ 2) +
        Real.sqrt (∑ a, ‖((g a - g y : ℝ) : ℂ) *
          ∑ b, conj (d.C a b) * (((f b - f y : ℝ) : ℂ) * d.C b y)‖ ^ 2)) := by
  set s := d.m * d.mass y * KI with hs
  have hs0 : 0 ≤ s := mul_nonneg (mul_nonneg hm.le (hc y).le) hKI
  have hασ := mul_nonneg (hα y) (hσ y)
  have h66 := bsp_test66 d f g α σ hf hg
  -- the first leg: `|∑_b C̄_ab C_by| ≤ |C_ay|`
  have hh : ∀ a, ‖∑ b, conj (d.C a b) * d.C b y‖ ≤ ‖d.C a y‖ := fun a => by
    have e : ∑ b, conj (d.C a b) * d.C b y = ∑ b, d.C y b * conj (d.C a b) :=
      Finset.sum_congr rfl fun b _ => by rw [hsym b y]; ring
    rw [e, ← hsym a y]
    exact hCC y a
  have l1 : ∑ a, ‖(((f a - f y) * (g a - g y) : ℝ) : ℂ) * ∑ b, conj (d.C a b) * d.C b y‖ ^ 2 ≤
      (α y * σ y) ^ 2 * s :=
    bsp_leg d hCP hsym hm hc hI y _ hh _ fun a => h66 a y
  have l4 : ∑ a, ‖∑ b, conj (d.C a b) * ((((f b - f y) * (g b - g y) : ℝ) : ℂ) * d.C b y)‖ ^ 2 ≤
      (α y * σ y) ^ 2 * s :=
    (hCc _).trans (bsp_leg d hCP hsym hm hc hI y (fun b => d.C b y) (fun b => le_refl _) _
      fun a => h66 a y)
  have e1 := (hΦ _).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt l1) hκ)
  have e4 := (hΦ _).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt l4) hκ)
  have e2 := hΦ (fun a => ((f a - f y : ℝ) : ℂ) *
    ∑ b, conj (d.C a b) * (((g b - g y : ℝ) : ℂ) * d.C b y))
  have e3 := hΦ (fun a => ((g a - g y : ℝ) : ℂ) *
    ∑ b, conj (d.C a b) * (((f b - f y : ℝ) : ℂ) * d.C b y))
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hασ] at e1 e4
  set A1 := Φ (fun a => (((f a - f y) * (g a - g y) : ℝ) : ℂ) * ∑ b, conj (d.C a b) * d.C b y)
  set A2 := Φ (fun a => ((f a - f y : ℝ) : ℂ) *
    ∑ b, conj (d.C a b) * (((g b - g y : ℝ) : ℂ) * d.C b y))
  set A3 := Φ (fun a => ((g a - g y : ℝ) : ℂ) *
    ∑ b, conj (d.C a b) * (((f b - f y : ℝ) : ℂ) * d.C b y))
  set A4 := Φ (fun a => ∑ b, conj (d.C a b) * ((((f b - f y) * (g b - g y) : ℝ) : ℂ) * d.C b y))
  have t1 := norm_add_le (A1 - A2 - A3) A4
  have t2 := norm_sub_le (A1 - A2) A3
  have t3 := norm_sub_le A1 A2
  nlinarith

/-- The chain of `2C̄(CBC)` in (5.27) with the pointwise covariance:
`|∑_{ab} Δ_ab C̄_ab (C V C)_ab| ≤ ω ∑_y (2 K_I 𝔪 c_y α_y σ_y + (𝔪 c_y K_I)^{1/2}(N₁ + N₂)(y))`
for `V_xy = C_xy W_xy`, `|W| ≤ ω`. -/
private theorem bsp_chain_uu (d : RespData l) {KI ω : ℝ}
    (hCP : ∀ x a, ‖d.C x a‖ ^ 2 = d.m * d.mass x * d.P x a)
    (hsym : ∀ a b, d.C b a = d.C a b) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hI : ∀ x, ∑ a, d.P x a * (1 + d.rho x a) ^ 40 ≤ KI) (hKI : 0 ≤ KI)
    (hC : ∀ w : Site l → ℂ, ∑ x, ‖∑ b, d.C x b * w b‖ ^ 2 ≤ ∑ b, ‖w b‖ ^ 2)
    (hCc : ∀ w : Site l → ℂ, ∑ a, ‖∑ b, conj (d.C a b) * w b‖ ^ 2 ≤ ∑ b, ‖w b‖ ^ 2)
    (hCC : ∀ x a, ‖∑ b, d.C x b * conj (d.C a b)‖ ≤ ‖d.C x a‖)
    (W : Site l → Site l → ℂ) (hω : 0 ≤ ω) (hW : ∀ x y, ‖W x y‖ ≤ ω)
    (f g α σ : Site l → ℝ) (hα : ∀ x, 0 ≤ α x) (hσ : ∀ x, 0 ≤ σ x)
    (hf : ∀ a x, |f a - f x| ≤ α x * (1 + d.rho a x) ^ 3)
    (hg : ∀ a x, |g a - g x| ≤ σ x * (1 + d.rho a x) ^ 3) :
    ‖∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
        (conj (d.C a b) * ∑ x, ∑ y, d.C a x * (d.C x y * W x y) * d.C y b)‖ ≤
      ∑ y, ω * (2 * (α y * σ y) * Real.sqrt (d.m * d.mass y * KI) +
        Real.sqrt (∑ a, ‖((f a - f y : ℝ) : ℂ) *
          ∑ b, conj (d.C a b) * (((g b - g y : ℝ) : ℂ) * d.C b y)‖ ^ 2) +
        Real.sqrt (∑ a, ‖((g a - g y : ℝ) : ℂ) *
          ∑ b, conj (d.C a b) * (((f b - f y : ℝ) : ℂ) * d.C b y)‖ ^ 2)) *
        Real.sqrt (d.m * d.mass y * KI) := by
  have hid := bsp_id_chain d.C (of fun a b => conj (d.C a b)) (of fun x y => d.C x y * W x y)
    hsym f g
  simp only [of_apply] at hid
  rw [hid]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  set Φ : (Site l → ℂ) → ℂ := fun a => ∑ x, W x y * d.C x y * ∑ z, d.C x z * a z with hΦdef
  have hΦ : ∀ a : Site l → ℂ, ‖Φ a‖ ≤ (ω * Real.sqrt (d.m * d.mass y * KI)) *
      Real.sqrt (∑ z, ‖a z‖ ^ 2) := fun a => by
    refine (bsp_uu (fun x => W x y) (fun x => d.C x y) _ hω fun x => hW x y).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt
      (bsp_col1 d hCP hsym hm hc hI y (fun x => d.C x y) fun x => le_refl _))
      (Real.sqrt_le_sqrt (hC a)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hω
  have h := bsp_chain_y d hCP hsym hm hc hI hKI (by positivity) hCc hCC f g α σ hα hσ hf hg y
    Φ hΦ
  refine le_of_eq_of_le ?_ (h.trans (le_of_eq (by ring)))
  congr 1
  rw [Finset.sum_congr rfl fun x _ => mul_add (d.C x y * W x y) _ _,
    Finset.sum_congr rfl fun x _ => congrArg (· + _) (mul_sub (d.C x y * W x y) _ _),
    Finset.sum_congr rfl fun x _ => congrArg (· + _) (congrArg (· - _)
      (mul_sub (d.C x y * W x y) _ _))]
  simp only [hΦdef, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_comm (d.C _ y) (W _ y)]

/-- The chain of `2C̄(CBC)` in (5.27) with the mixed covariance:
`|∑_{ab} Δ_ab C̄_ab (C V C)_ab|
≤ μ θ^{1/2} ∑_y (2 K_I^{1/2} 𝔪 c_y α_y σ_y + (𝔪 c_y)^{1/2}(N₁ + N₂)(y))`
for `V_xy = C_xy W_xy`, `∑_x c_x |W_xy|² ≤ μ²`. -/
private theorem bsp_chain_mix (d : RespData l) {KI μ θ : ℝ}
    (hCP : ∀ x a, ‖d.C x a‖ ^ 2 = d.m * d.mass x * d.P x a)
    (hsym : ∀ a b, d.C b a = d.C a b) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hI : ∀ x, ∑ a, d.P x a * (1 + d.rho x a) ^ 40 ≤ KI) (hKI : 0 ≤ KI) (hθ : 0 ≤ θ)
    (hCD : ∀ (a : Site l) (w : Site l → ℂ), ∑ x, d.D a x * ‖(d.C *ᵥ w) x‖ ^ 2 ≤
      θ * ∑ b, ‖w b‖ ^ 2)
    (hCc : ∀ w : Site l → ℂ, ∑ a, ‖∑ b, conj (d.C a b) * w b‖ ^ 2 ≤ ∑ b, ‖w b‖ ^ 2)
    (hCC : ∀ x a, ‖∑ b, d.C x b * conj (d.C a b)‖ ≤ ‖d.C x a‖)
    (W : Site l → Site l → ℂ) (hμ : 0 ≤ μ) (hW : ∀ y, ∑ x, d.mass x * ‖W x y‖ ^ 2 ≤ μ ^ 2)
    (f g α σ : Site l → ℝ) (hα : ∀ x, 0 ≤ α x) (hσ : ∀ x, 0 ≤ σ x)
    (hf : ∀ a x, |f a - f x| ≤ α x * (1 + d.rho a x) ^ 3)
    (hg : ∀ a x, |g a - g x| ≤ σ x * (1 + d.rho a x) ^ 3) :
    ‖∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
        (conj (d.C a b) * ∑ x, ∑ y, d.C a x * (d.C x y * W x y) * d.C y b)‖ ≤
      ∑ y, μ * (2 * (α y * σ y) * Real.sqrt (d.m * d.mass y * KI) +
        Real.sqrt (∑ a, ‖((f a - f y : ℝ) : ℂ) *
          ∑ b, conj (d.C a b) * (((g b - g y : ℝ) : ℂ) * d.C b y)‖ ^ 2) +
        Real.sqrt (∑ a, ‖((g a - g y : ℝ) : ℂ) *
          ∑ b, conj (d.C a b) * (((f b - f y : ℝ) : ℂ) * d.C b y)‖ ^ 2)) *
        Real.sqrt (d.m * d.mass y * θ) := by
  have hid := bsp_id_chain d.C (of fun a b => conj (d.C a b)) (of fun x y => d.C x y * W x y)
    hsym f g
  simp only [of_apply] at hid
  rw [hid]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  set Φ : (Site l → ℂ) → ℂ := fun a => ∑ x, W x y * d.C x y * ∑ z, d.C x z * a z with hΦdef
  have hΦ : ∀ a : Site l → ℂ, ‖Φ a‖ ≤ (μ * Real.sqrt (d.m * d.mass y * θ)) *
      Real.sqrt (∑ z, ‖a z‖ ^ 2) := fun a => by
    refine (bsp_mix d.mass hc (fun x => W x y) (fun x => d.C x y) _).trans ?_
    have e1 : Real.sqrt (∑ x, d.mass x * ‖W x y‖ ^ 2) ≤ μ := by
      rw [← Real.sqrt_sq hμ]
      exact Real.sqrt_le_sqrt (hW y)
    have e2 : ∑ x, ‖d.C x y‖ ^ 2 * ‖∑ z, d.C x z * a z‖ ^ 2 / d.mass x ≤
        d.m * d.mass y * θ * ∑ z, ‖a z‖ ^ 2 := by
      calc ∑ x, ‖d.C x y‖ ^ 2 * ‖∑ z, d.C x z * a z‖ ^ 2 / d.mass x
          = d.m * d.mass y * ∑ x, d.D y x * ‖(d.C *ᵥ a) x‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [mul_div_right_comm, ← hsym x y, bsp_CD d hm hc y x]
            simp only [mulVec, dotProduct]
            ring
        _ ≤ d.m * d.mass y * (θ * ∑ z, ‖a z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hCD y a) (mul_nonneg hm.le (hc y).le)
        _ = _ := by ring
    calc Real.sqrt (∑ x, d.mass x * ‖W x y‖ ^ 2) *
          Real.sqrt (∑ x, ‖d.C x y‖ ^ 2 * ‖∑ z, d.C x z * a z‖ ^ 2 / d.mass x)
        ≤ μ * Real.sqrt (d.m * d.mass y * θ * ∑ z, ‖a z‖ ^ 2) :=
          mul_le_mul e1 (Real.sqrt_le_sqrt e2) (Real.sqrt_nonneg _) hμ
      _ = _ := by
          rw [Real.sqrt_mul (mul_nonneg (mul_nonneg hm.le (hc y).le) hθ)]
          ring
  have h := bsp_chain_y d hCP hsym hm hc hI hKI (by positivity) hCc hCC f g α σ hα hσ hf hg y
    Φ hΦ
  refine le_of_eq_of_le ?_ (h.trans (le_of_eq (by ring)))
  congr 1
  rw [Finset.sum_congr rfl fun x _ => mul_add (d.C x y * W x y) _ _,
    Finset.sum_congr rfl fun x _ => congrArg (· + _) (mul_sub (d.C x y * W x y) _ _),
    Finset.sum_congr rfl fun x _ => congrArg (· + _) (congrArg (· - _)
      (mul_sub (d.C x y * W x y) _ _))]
  simp only [hΦdef, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_comm (d.C _ y) (W _ y)]

/-! ### The drift terms and the products of sources -/

/-- `∑_b |Δ_ab| |C_ab|² ≤ α_a σ_a 𝔪 c_a K_I`. -/
private theorem bsp_absrow (d : RespData l) {KI : ℝ}
    (hCP : ∀ x a, ‖d.C x a‖ ^ 2 = d.m * d.mass x * d.P x a)
    (hsym : ∀ a b, d.C b a = d.C a b) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hI : ∀ x, ∑ a, d.P x a * (1 + d.rho x a) ^ 40 ≤ KI) (f g α σ : Site l → ℝ)
    (hα : ∀ x, 0 ≤ α x) (hσ : ∀ x, 0 ≤ σ x)
    (hf : ∀ a x, |f a - f x| ≤ α x * (1 + d.rho a x) ^ 3)
    (hg : ∀ a x, |g a - g x| ≤ σ x * (1 + d.rho a x) ^ 3) (a : Site l) :
    ∑ b, |(f a - f b) * (g a - g b)| * ‖d.C a b‖ ^ 2 ≤ α a * σ a * (d.m * d.mass a * KI) := by
  have hcol := bsp_col40 d hCP hsym hm hc hI a
  have hασ := mul_nonneg (hα a) (hσ a)
  calc ∑ b, |(f a - f b) * (g a - g b)| * ‖d.C a b‖ ^ 2
      ≤ ∑ b, α a * σ a * ((1 + d.rho b a) ^ 40 * ‖d.C b a‖ ^ 2) :=
        Finset.sum_le_sum fun b _ => by
          have h1 := bsp_test66 d f g α σ hf hg b a
          rw [show (f a - f b) * (g a - g b) = (f b - f a) * (g b - g a) by ring, hsym a b]
          have hR : 1 ≤ 1 + d.rho b a := by linarith [bsp_rho_nonneg d b a]
          have h2 : (1 + d.rho b a) ^ 6 ≤ (1 + d.rho b a) ^ 40 :=
            pow_le_pow_right₀ hR (by norm_num)
          calc |(f b - f a) * (g b - g a)| * ‖d.C a b‖ ^ 2
              ≤ (α a * σ a * (1 + d.rho b a) ^ 6) * ‖d.C a b‖ ^ 2 :=
                mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
            _ ≤ (α a * σ a * (1 + d.rho b a) ^ 40) * ‖d.C a b‖ ^ 2 := by gcongr
            _ = _ := by ring
    _ = α a * σ a * ∑ b, (1 + d.rho b a) ^ 40 * ‖d.C b a‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcol hασ

/-- The term `2C̄(C[v]C)` of (5.27): `≤ 8 K_I ∑_x 𝔪 c_x |v_x| α_x σ_x`. -/
private theorem bsp_T1 (d : RespData l) {KI : ℝ}
    (hCP : ∀ x a, ‖d.C x a‖ ^ 2 = d.m * d.mass x * d.P x a)
    (hsym : ∀ a b, d.C b a = d.C a b) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hI : ∀ x, ∑ a, d.P x a * (1 + d.rho x a) ^ 40 ≤ KI) (hKI : 0 ≤ KI)
    (hC1 : OpNormLe d.C 1) (hCC : ∀ x a, ‖∑ b, d.C x b * conj (d.C a b)‖ ≤ ‖d.C x a‖)
    (f g α σ : Site l → ℝ) (hα : ∀ x, 0 ≤ α x) (hσ : ∀ x, 0 ≤ σ x)
    (hf : ∀ a x, |f a - f x| ≤ α x * (1 + d.rho a x) ^ 3)
    (hg : ∀ a x, |g a - g x| ≤ σ x * (1 + d.rho a x) ^ 3) :
    ‖∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
        (2 * (conj (d.C a b) * (d.C * diagonal d.v * d.C) a b))‖ ≤
      8 * KI * ∑ x, d.m * d.mass x * ‖d.v x‖ * (α x * σ x) := by
  have e : ∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
      (2 * (conj (d.C a b) * (d.C * diagonal d.v * d.C) a b)) =
      ∑ x, 2 * d.v x * ∑ a, ∑ b, ((f a : ℂ) - f b) * ((g a : ℂ) - g b) *
        (conj (d.C a b) * d.C a x * d.C x b) := by
    simp only [bsp_CwC, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    push_cast
    ring
  rw [e, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_ofNat]
  have hW := bsp_W_bound hsym hC1 hCC (fun a => (f a : ℂ)) (fun a => (g a : ℂ)) x
  have hL : ∀ (h : Site l → ℝ) (β : Site l → ℝ), (∀ x, 0 ≤ β x) →
      (∀ a x, |h a - h x| ≤ β x * (1 + d.rho a x) ^ 3) →
      Real.sqrt (∑ a, ‖(h a : ℂ) - h x‖ ^ 2 * ‖d.C x a‖ ^ 2) ≤
        β x * Real.sqrt (d.m * d.mass x * KI) := fun h β hβ hh => by
    have := bsp_leg d hCP hsym hm hc hI x (fun a => d.C x a) (fun a => le_of_eq (by
      rw [hsym])) (fun a => h a - h x) fun a => bsp_test6 d h β hβ hh a x
    rw [← Real.sqrt_sq (hβ x), ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt (le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) this)
    rw [norm_mul, mul_pow, ← Complex.ofReal_sub, Complex.norm_real]
  have h1 := hL f α hα hf
  have h2 := hL g σ hσ hg
  have hs : 0 ≤ d.m * d.mass x * KI := mul_nonneg (mul_nonneg hm.le (hc x).le) hKI
  calc 2 * ‖d.v x‖ * ‖∑ a, ∑ b, ((f a : ℂ) - f b) * ((g a : ℂ) - g b) *
        (conj (d.C a b) * d.C a x * d.C x b)‖
      ≤ 2 * ‖d.v x‖ * (4 * ((α x * Real.sqrt (d.m * d.mass x * KI)) *
          (σ x * Real.sqrt (d.m * d.mass x * KI)))) := by
        gcongr
        refine hW.trans ?_
        have := mul_nonneg (hα x) (Real.sqrt_nonneg (d.m * d.mass x * KI))
        gcongr
    _ = 8 * KI * (d.m * d.mass x * ‖d.v x‖ * (α x * σ x)) := by
        have := Real.mul_self_sqrt hs
        linear_combination (8 * ‖d.v x‖ * α x * σ x) * this

/-- The term `(Im v_a + Im v_b)|C_ab|²` of (5.27): `≤ 2 K_I ∑_x 𝔪 c_x |v_x| α_x σ_x`. -/
private theorem bsp_T3 (d : RespData l) {KI : ℝ}
    (hCP : ∀ x a, ‖d.C x a‖ ^ 2 = d.m * d.mass x * d.P x a)
    (hsym : ∀ a b, d.C b a = d.C a b) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hI : ∀ x, ∑ a, d.P x a * (1 + d.rho x a) ^ 40 ≤ KI)
    (f g α σ : Site l → ℝ) (hα : ∀ x, 0 ≤ α x) (hσ : ∀ x, 0 ≤ σ x)
    (hf : ∀ a x, |f a - f x| ≤ α x * (1 + d.rho a x) ^ 3)
    (hg : ∀ a x, |g a - g x| ≤ σ x * (1 + d.rho a x) ^ 3) :
    ‖∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
        ((((d.v a).im + (d.v b).im : ℝ) : ℂ) * (conj (d.C a b) * d.C a b))‖ ≤
      2 * KI * ∑ x, d.m * d.mass x * ‖d.v x‖ * (α x * σ x) := by
  have hrow := bsp_absrow d hCP hsym hm hc hI f g α σ hα hσ hf hg
  have hn : ∀ a b, ‖(((f a - f b) * (g a - g b) : ℝ) : ℂ) *
      ((((d.v a).im + (d.v b).im : ℝ) : ℂ) * (conj (d.C a b) * d.C a b))‖ ≤
      ‖d.v a‖ * (|(f a - f b) * (g a - g b)| * ‖d.C a b‖ ^ 2) +
        ‖d.v b‖ * (|(f b - f a) * (g b - g a)| * ‖d.C b a‖ ^ 2) := fun a b => by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, hsym a b,
      show (f b - f a) * (g b - g a) = (f a - f b) * (g a - g b) by ring]
    have h1 := (abs_add_le (d.v a).im (d.v b).im).trans
      (add_le_add (Complex.abs_im_le_norm _) (Complex.abs_im_le_norm _))
    have h0 : 0 ≤ |(f a - f b) * (g a - g b)| * ‖d.C a b‖ ^ 2 := by positivity
    nlinarith
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun b _ => hn a b)).trans ?_
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => ‖d.v b‖ * (|(f b - f a) * (g b - g a)| * ‖d.C b a‖ ^ 2))]
  simp only [← Finset.mul_sum]
  have hb : ∀ a, ‖d.v a‖ * ∑ b, |(f a - f b) * (g a - g b)| * ‖d.C a b‖ ^ 2 ≤
      KI * (d.m * d.mass a * ‖d.v a‖ * (α a * σ a)) := fun a => by
    have := mul_le_mul_of_nonneg_left (hrow a) (norm_nonneg (d.v a))
    linarith
  calc _ ≤ (∑ a, KI * (d.m * d.mass a * ‖d.v a‖ * (α a * σ a))) +
        ∑ a, KI * (d.m * d.mass a * ‖d.v a‖ * (α a * σ a)) :=
        add_le_add (Finset.sum_le_sum fun a _ => hb a) (Finset.sum_le_sum fun a _ => hb a)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- The term `∑_j r(j)_a r(j)_b |C_ab|²` of (5.27): `≤ ω K_I 𝔪 ∑_a c_a α_a σ_a` when
`|∑_j r(j)_a r(j)_b| ≤ ω`. -/
private theorem bsp_T4 (d : RespData l) {KI ω : ℝ}
    (hCP : ∀ x a, ‖d.C x a‖ ^ 2 = d.m * d.mass x * d.P x a)
    (hsym : ∀ a b, d.C b a = d.C a b) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hI : ∀ x, ∑ a, d.P x a * (1 + d.rho x a) ^ 40 ≤ KI) (r : Site l → Site l → ℝ)
    (hω : 0 ≤ ω) (hr : ∀ a b, |∑ j, r j a * r j b| ≤ ω)
    (f g α σ : Site l → ℝ) (hα : ∀ x, 0 ≤ α x) (hσ : ∀ x, 0 ≤ σ x)
    (hf : ∀ a x, |f a - f x| ≤ α x * (1 + d.rho a x) ^ 3)
    (hg : ∀ a x, |g a - g x| ≤ σ x * (1 + d.rho a x) ^ 3) :
    ‖∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
        ∑ j, (((r j a * r j b : ℝ) : ℂ) * (conj (d.C a b) * d.C a b))‖ ≤
      ω * KI * d.m * ∑ a, d.mass a * (α a * σ a) := by
  have hrow := bsp_absrow d hCP hsym hm hc hI f g α σ hα hσ hf hg
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans ?_
  calc ∑ b, ‖(((f a - f b) * (g a - g b) : ℝ) : ℂ) *
        ∑ j, (((r j a * r j b : ℝ) : ℂ) * (conj (d.C a b) * d.C a b))‖
      ≤ ∑ b, ω * (|(f a - f b) * (g a - g b)| * ‖d.C a b‖ ^ 2) :=
        Finset.sum_le_sum fun b _ => by
          rw [← Finset.sum_mul, ← Complex.ofReal_sum, norm_mul, norm_mul, norm_mul,
            Complex.norm_conj, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs]
          have h0 : 0 ≤ |(f a - f b) * (g a - g b)| := abs_nonneg _
          have h1 := hr a b
          have h2 : 0 ≤ ‖d.C a b‖ := norm_nonneg _
          calc |(f a - f b) * (g a - g b)| * (|∑ j, r j a * r j b| * (‖d.C a b‖ * ‖d.C a b‖))
              ≤ |(f a - f b) * (g a - g b)| * (ω * (‖d.C a b‖ * ‖d.C a b‖)) := by gcongr
            _ = _ := by ring
    _ = ω * ∑ b, |(f a - f b) * (g a - g b)| * ‖d.C a b‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ ω * (α a * σ a * (d.m * d.mass a * KI)) := mul_le_mul_of_nonneg_left (hrow a) hω
    _ = _ := by ring

/-! ### Rearrangements for the assembly -/

/-- A symmetric kernel tested against `r_a + r_b` is twice the kernel tested against `r_a`. -/
private theorem bsp_symm_src (K : Site l → Site l → Site l → ℂ) (hK : ∀ j a b, K j b a = K j a b)
    (r : Site l → Site l → ℝ) (f g : Site l → ℝ) :
    ∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, ((r j a + r j b : ℝ) : ℂ) * K j a b =
      2 * ∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, (r j a : ℂ) * K j a b := by
  have e : ∀ a b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, ((r j a + r j b : ℝ) : ℂ) * K j a b =
      (((f a - f b) * (g a - g b) : ℝ) : ℂ) * (∑ j, (r j a : ℂ) * K j a b) +
        (((f b - f a) * (g b - g a) : ℝ) : ℂ) * ∑ j, (r j b : ℂ) * K j b a := fun a b => by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hK j b a]
    push_cast
    ring
  simp only [e, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => (((f b - f a) * (g b - g a) : ℝ) : ℂ) *
    ∑ j, (r j b : ℂ) * K j b a)]
  ring

/-- The chain is unchanged when its weight is transposed. -/
private theorem bsp_chain_T (C : Matrix (Site l) (Site l) ℂ) (hsym : ∀ a b, C b a = C a b)
    (W : Site l → Site l → ℂ) (f g : Site l → ℝ) :
    ∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
        (conj (C a b) * ∑ x, ∑ y, C a x * (C x y * W y x) * C y b) =
      ∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
        (conj (C a b) * ∑ x, ∑ y, C a x * (C x y * W x y) * C y b) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hsym a b, Finset.sum_comm]
  congr 1
  · push_cast
    ring
  · congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hsym y b, hsym x y, hsym a x]
    ring

/-- `N⁰(j)_ab = ∑_x C_ax (−Z(j)_x) C_xb`. -/
private theorem bsp_N0 (d : RespData l) (j a b : Site l) :
    d.N0 j a b = ∑ x, d.C a x * -d.Zdir j x * d.C x b := by
  rw [RespData.N0, Matrix.neg_apply, bsp_CwC, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- `N¹(j)_ab = ∑_x C_ax u(j)_x C_xb`. -/
private theorem bsp_N1 (d : RespData l) (j a b : Site l) :
    d.N1 j a b = ∑ x, d.C a x * d.u j x * d.C x b := by
  rw [RespData.N1, bsp_CwC]

/-- `Z(j)` is real. -/
private theorem bsp_Zconj (d : RespData l) (j x : Site l) : conj (d.Zdir j x) = d.Zdir j x := by
  simp only [RespData.Zdir]
  split_ifs <;> simp

omit [NeZero l] in
/-- `C* = C̄` entrywise for symmetric `C`. -/
private theorem bsp_CH (C : Matrix (Site l) (Site l) ℂ) (hsym : ∀ a b, C b a = C a b)
    (a b : Site l) : Cᴴ a b = conj (C a b) := by
  rw [conjTranspose_apply, hsym]
  rfl

/-- `N̄⁰(j)_ab = ∑_x C*_ax (−Z(j)_x) C*_xb`. -/
private theorem bsp_N0c (d : RespData l) (hsym : ∀ a b, d.C b a = d.C a b) (j a b : Site l) :
    conj (d.N0 j a b) = ∑ x, d.Cᴴ a x * -d.Zdir j x * d.Cᴴ x b := by
  rw [bsp_N0, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [map_mul, map_neg, bsp_Zconj, bsp_CH d.C hsym]

/-- `N̄¹(j)_ab = ∑_x C*_ax ū(j)_x C*_xb`. -/
private theorem bsp_N1c (d : RespData l) (hsym : ∀ a b, d.C b a = d.C a b) (j a b : Site l) :
    conj (d.N1 j a b) = ∑ x, d.Cᴴ a x * conj (d.u j x) * d.Cᴴ x b := by
  rw [bsp_N1, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [map_mul, bsp_CH d.C hsym]

/-- `N⁰(j)` is symmetric. -/
private theorem bsp_N0_symm (d : RespData l) (hsym : ∀ a b, d.C b a = d.C a b) (j a b : Site l) :
    d.N0 j b a = d.N0 j a b := by
  rw [bsp_N0, bsp_N0]
  exact Finset.sum_congr rfl fun x _ => by rw [hsym b x, hsym x a]; ring

/-- `N¹(j)` is symmetric. -/
private theorem bsp_N1_symm (d : RespData l) (hsym : ∀ a b, d.C b a = d.C a b) (j a b : Site l) :
    d.N1 j b a = d.N1 j a b := by
  rw [bsp_N1, bsp_N1]
  exact Finset.sum_congr rfl fun x _ => by rw [hsym b x, hsym x a]; ring

/-- Pulling a factor out of a source sum. -/
private theorem bsp_pull (X : ℂ) (ρ S : Site l → ℂ) :
    ∑ j, ρ j * (X * S j) = X * ∑ j, ρ j * S j := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Pulling a factor out of a source sum, on the right. -/
private theorem bsp_pull' (X : ℂ) (ρ S : Site l → ℂ) :
    ∑ j, ρ j * (S j * X) = X * ∑ j, ρ j * S j := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The chain constant with the pointwise covariance, per site. -/
private theorem bsp_conv_uu {m c KI Ω A N : ℝ} (hm : 0 < m) (hc : 0 < c) (hKI : 0 ≤ KI) :
    Ω / m * (2 * A * Real.sqrt (m * c * KI) + N) * Real.sqrt (m * c * KI) =
      2 * Ω * KI * (c * A) + Ω * Real.sqrt KI * (Real.sqrt (m * c) * N / m) := by
  have hmc : 0 ≤ m * c := by positivity
  rw [Real.sqrt_mul hmc]
  have ht := Real.mul_self_sqrt hmc
  have hs := Real.mul_self_sqrt hKI
  field_simp
  linear_combination (2 * Ω * A * Real.sqrt KI ^ 2) * ht + (2 * Ω * A * m * c) * hs

/-- The chain constant with the mixed covariance, per site. -/
private theorem bsp_conv_mix {m c KI θ Ω A N : ℝ} (hm : 0 < m) (hc : 0 < c) :
    Real.sqrt Ω / m * (2 * A * Real.sqrt (m * c * KI) + N) * Real.sqrt (m * c * θ) =
      2 * Real.sqrt Ω * Real.sqrt KI * Real.sqrt θ * (c * A) +
        Real.sqrt Ω * Real.sqrt θ * (Real.sqrt (m * c) * N / m) := by
  have hmc : 0 ≤ m * c := by positivity
  rw [Real.sqrt_mul hmc, Real.sqrt_mul hmc]
  have ht := Real.mul_self_sqrt hmc
  field_simp
  linear_combination (2 * Real.sqrt Ω * A * Real.sqrt KI * Real.sqrt θ) * ht

/-! ### The tested integrand -/

/-- (5.27) tested against two real tests: the ten terms of `κ` summed with
`Δ_ab = (f_a − f_b)(g_a − g_b)` are at most `K ∑_y M_y`, with
`M_y ≥ c_y α_y σ_y + (𝔪 c_y)^{1/2}(N₁ + N₂)(y)/𝔪 + 𝔪 c_y |v_y| α_y σ_y` and `K` depending on
`Ω = 𝔪 sup_a ∑_j |u(j)_a|²`, `K_I`, the smoothing constants `θ`, `𝒜` only. -/
private theorem bsp_core (d : RespData l) {KI Ω θ Ac : ℝ}
    (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x) (hsym : ∀ a b, d.C b a = d.C a b)
    (hC1 : OpNormLe d.C 1) (hCC : ∀ x a, ‖∑ b, d.C x b * conj (d.C a b)‖ ≤ ‖d.C x a‖)
    (hCP : ∀ x a, ‖d.C x a‖ ^ 2 = d.m * d.mass x * d.P x a)
    (hI : ∀ x, ∑ a, d.P x a * (1 + d.rho x a) ^ 40 ≤ KI) (hKI : 0 ≤ KI) (hΩ : 0 ≤ Ω)
    (hu : ∀ a, ∑ j, ‖d.u j a‖ ^ 2 ≤ Ω / d.m) (hθ : 0 ≤ θ)
    (hsm : ∀ T ∈ ({d.C, d.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      (∀ x, wNorm 4 d.mass (T *ᵥ x) ≤ Ac * wNorm 2 d.mass x) ∧
      ∀ a x, ∑ b, d.D a b * ‖(T *ᵥ x) b‖ ^ 2 ≤ θ * ∑ b, ‖x b‖ ^ 2)
    (f g α σ : Site l → ℝ) (hα : ∀ x, 0 ≤ α x) (hσ : ∀ x, 0 ≤ σ x)
    (hf : ∀ a x, |f a - f x| ≤ α x * (1 + d.rho a x) ^ 3)
    (hg : ∀ a x, |g a - g x| ≤ σ x * (1 + d.rho a x) ^ 3) (M : Site l → ℝ)
    (hM : ∀ y, d.mass y * (α y * σ y) + Real.sqrt (d.m * d.mass y) *
      (Real.sqrt (∑ a, ‖((f a - f y : ℝ) : ℂ) *
          ∑ b, conj (d.C a b) * (((g b - g y : ℝ) : ℂ) * d.C b y)‖ ^ 2) +
        Real.sqrt (∑ a, ‖((g a - g y : ℝ) : ℂ) *
          ∑ b, conj (d.C a b) * (((f b - f y : ℝ) : ℂ) * d.C b y)‖ ^ 2)) / d.m +
      d.m * d.mass y * ‖d.v y‖ * (α y * σ y) ≤ M y) :
    ‖∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
      (2 * (conj (d.C a b) * (d.C * diagonal d.v * d.C) a b) +
      2 * (conj (d.C a b) * (d.C * d.B * d.C) a b) +
      (((d.v a).im + (d.v b).im : ℝ) : ℂ) * (conj (d.C a b) * d.C a b) +
      ∑ j, ((((d.u j a).im * (d.u j b).im : ℝ) : ℂ) * (conj (d.C a b) * d.C a b) +
        (((d.u j a).im + (d.u j b).im : ℝ) : ℂ) * (conj (d.C a b) * d.N0 j a b) +
        (((d.u j a).im + (d.u j b).im : ℝ) : ℂ) * (conj (d.C a b) * d.N1 j a b) +
        (((d.u j a).im + (d.u j b).im : ℝ) : ℂ) * (conj (d.N0 j a b) * d.C a b) +
        2 * (conj (d.N0 j a b) * d.N1 j a b) + conj (d.N1 j a b) * d.N1 j a b +
        ((((d.u j a).im + (d.u j b).im) / 2 : ℝ) : ℂ) *
          (conj (d.N1 j a b) * d.C a b + conj (d.C a b) * d.N1 j a b)))‖ ≤
      (10 * KI + 13 * Ω * KI + 4 * Real.sqrt Ω * Real.sqrt (θ * KI) +
        8 * Real.sqrt Ω * Ac ^ 2 * KI + 2 * Ω * Real.sqrt KI +
        8 * Real.sqrt Ω * Real.sqrt KI * Real.sqrt θ + 4 * Real.sqrt Ω * Real.sqrt θ) *
        ∑ y, M y := by
  -- notation
  set H := d.Cᴴ with hHdef
  have hH : ∀ a b, H a b = conj (d.C a b) := bsp_CH d.C hsym
  have hHs : ∀ a b, H b a = H a b := fun a b => by rw [hH, hH, hsym]
  have hHn : ∀ a b, ‖H a b‖ ≤ ‖d.C a b‖ := fun a b => by rw [hH, Complex.norm_conj]
  have hCn : ∀ a b, ‖d.C a b‖ ≤ ‖d.C a b‖ := fun a b => le_refl _
  have hCc : ∀ w : Site l → ℂ, ∑ a, ‖∑ b, conj (d.C a b) * w b‖ ^ 2 ≤ ∑ b, ‖w b‖ ^ 2 :=
    bsp_conj_op hC1
  have hCo : ∀ w : Site l → ℂ, ∑ x, ‖∑ b, d.C x b * w b‖ ^ 2 ≤ ∑ b, ‖w b‖ ^ 2 := fun w => by
    have := hC1 w
    simpa [mulVec, dotProduct] using this
  have hHo : ∀ w : Site l → ℂ, ∑ x, ‖∑ b, H x b * w b‖ ^ 2 ≤ ∑ b, ‖w b‖ ^ 2 := fun w => by
    simp only [hH]
    exact hCc w
  obtain ⟨hC4, hCD⟩ := hsm d.C (by simp)
  obtain ⟨hH4, hHD⟩ := hsm H (by simp [hHdef])
  set ω := Ω / d.m with hωdef
  have hω : 0 ≤ ω := div_nonneg hΩ hm.le
  set μ := Real.sqrt Ω / d.m with hμdef
  have hμ : 0 ≤ μ := div_nonneg (Real.sqrt_nonneg _) hm.le
  have hμ2 : Ω / d.m / d.m = μ ^ 2 := by
    rw [hμdef, div_pow, Real.sq_sqrt hΩ]
    ring
  set r : Site l → Site l → ℝ := fun j a => (d.u j a).im with hr
  have hrr : ∀ a, ∑ j, ‖((r j a : ℝ) : ℂ)‖ ^ 2 ≤ ω := fun a => by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (hu a)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
  have huc : ∀ a, ∑ j, ‖conj (d.u j a)‖ ^ 2 ≤ ω := fun a => by
    simpa only [Complex.norm_conj] using hu a
  -- the covariances
  have cov_uu : ∀ x y, ‖∑ j, d.u j x * d.u j y‖ ≤ ω := fun x y =>
    bsp_pcov (fun j => d.u j x) (fun j => d.u j y) (hu x) (hu y)
  have cov_ur : ∀ x a, ‖∑ j, d.u j x * ((r j a : ℝ) : ℂ)‖ ≤ ω := fun x a =>
    bsp_pcov (fun j => d.u j x) (fun j => ((r j a : ℝ) : ℂ)) (hu x) (hrr a)
  have cov_cr : ∀ x a, ‖∑ j, conj (d.u j x) * ((r j a : ℝ) : ℂ)‖ ≤ ω := fun x a =>
    bsp_pcov (fun j => conj (d.u j x)) (fun j => ((r j a : ℝ) : ℂ)) (huc x) (hrr a)
  have cov_cu : ∀ x y, ‖∑ j, conj (d.u j x) * d.u j y‖ ≤ ω := fun x y =>
    bsp_pcov (fun j => conj (d.u j x)) (fun j => d.u j y) (huc x) (hu y)
  have cov_rr : ∀ a b, |∑ j, r j a * r j b| ≤ ω := fun a b => by
    have := bsp_pcov (fun j => ((r j a : ℝ) : ℂ)) (fun j => ((r j b : ℝ) : ℂ)) (hrr a) (hrr b)
    have e : ∑ j, ((r j a : ℝ) : ℂ) * ((r j b : ℝ) : ℂ) = ((∑ j, r j a * r j b : ℝ) : ℂ) := by
      push_cast
      rfl
    rwa [e, Complex.norm_real, Real.norm_eq_abs] at this
  have mix : ∀ (q : Site l → Site l → ℂ), (∀ y, ∑ j, ‖q j y‖ ^ 2 ≤ ω) → ∀ y,
      ∑ x, d.mass x * ‖∑ j, -d.Zdir j x * q j y‖ ^ 2 ≤ μ ^ 2 := fun q hq y => by
    have e : ∀ x, ‖∑ j, -d.Zdir j x * q j y‖ = ‖∑ j, d.Zdir j x * q j y‖ := fun x => by
      rw [← norm_neg, ← Finset.sum_neg_distrib]
      simp only [neg_mul, neg_neg]
    simp only [e]
    rw [bsp_Zcov d hm hc q y, ← hμ2]
    exact div_le_div_of_nonneg_right (hq y) hm.le
  -- the three parts of `M`
  have hωm : ω * d.m = Ω := by rw [hωdef]; field_simp
  have hNn : ∀ y, 0 ≤ Real.sqrt (d.m * d.mass y) *
      (Real.sqrt (∑ a, ‖((f a - f y : ℝ) : ℂ) *
          ∑ b, conj (d.C a b) * (((g b - g y : ℝ) : ℂ) * d.C b y)‖ ^ 2) +
        Real.sqrt (∑ a, ‖((g a - g y : ℝ) : ℂ) *
          ∑ b, conj (d.C a b) * (((f b - f y : ℝ) : ℂ) * d.C b y)‖ ^ 2)) / d.m := fun y => by
    positivity
  have hQ0 : ∀ y, 0 ≤ d.mass y * (α y * σ y) := fun y =>
    mul_nonneg (hc y).le (mul_nonneg (hα y) (hσ y))
  have hV0 : ∀ y, 0 ≤ d.m * d.mass y * ‖d.v y‖ * (α y * σ y) := fun y =>
    mul_nonneg (mul_nonneg (mul_nonneg hm.le (hc y).le) (norm_nonneg _))
      (mul_nonneg (hα y) (hσ y))
  have hMQ : ∀ y, d.mass y * (α y * σ y) ≤ M y := fun y => by
    linarith [hM y, hNn y, hV0 y]
  have hMV : ∀ y, d.m * d.mass y * ‖d.v y‖ * (α y * σ y) ≤ M y := fun y => by
    linarith [hM y, hNn y, hQ0 y]
  have hSQ : ∀ K : ℝ, 0 ≤ K → K * ∑ y, d.mass y * (α y * σ y) ≤ K * ∑ y, M y := fun K hK =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hMQ y) hK
  have hSV : ∀ K : ℝ, 0 ≤ K → K * ∑ y, d.m * d.mass y * ‖d.v y‖ * (α y * σ y) ≤
      K * ∑ y, M y := fun K hK =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hMV y) hK
  -- the ten pieces
  have b1 : ‖∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
      (2 * (conj (d.C a b) * (d.C * diagonal d.v * d.C) a b))‖ ≤ 8 * KI * ∑ y, M y :=
    (bsp_T1 d hCP hsym hm hc hI hKI hC1 hCC f g α σ hα hσ hf hg).trans
      (hSV _ (by positivity))
  have b3 : ‖∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
      ((((d.v a).im + (d.v b).im : ℝ) : ℂ) * (conj (d.C a b) * d.C a b))‖ ≤ 2 * KI * ∑ y, M y :=
    (bsp_T3 d hCP hsym hm hc hI f g α σ hα hσ hf hg).trans (hSV _ (by positivity))
  have b4 : ‖∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
      ∑ j, ((((d.u j a).im * (d.u j b).im : ℝ) : ℂ) * (conj (d.C a b) * d.C a b))‖ ≤
      Ω * KI * ∑ y, M y := by
    refine (bsp_T4 d hCP hsym hm hc hI r hω cov_rr f g α σ hα hσ hf hg).trans ?_
    rw [show ω * KI * d.m = Ω * KI by rw [← hωm]; ring]
    exact hSQ _ (by positivity)
  -- a source against `r_a + r_b`
  have src : ∀ (K : Site l → Site l → Site l → ℂ), (∀ j a b, K j b a = K j a b) →
      ‖∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, (((d.u j a).im +
          (d.u j b).im : ℝ) : ℂ) * K j a b‖ =
        2 * ‖∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, ((r j a : ℝ) : ℂ) *
            K j a b‖ := fun K hK => by
    rw [bsp_symm_src K hK r f g, norm_mul, Complex.norm_ofNat]
  have b5 : ‖∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, (((d.u j a).im +
      (d.u j b).im : ℝ) : ℂ) * (conj (d.C a b) * d.N0 j a b)‖ ≤
      2 * (Real.sqrt Ω * Real.sqrt (θ * KI)) * ∑ y, M y := by
    rw [src _ fun j a b => by rw [bsp_N0_symm d hsym, hsym]]
    have e : ∀ a b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, ((r j a : ℝ) : ℂ) *
        (conj (d.C a b) * d.N0 j a b) =
        (((f a - f b) * (g a - g b) : ℝ) : ℂ) * (H a b * ∑ j, ((r j a : ℝ) : ℂ) * ∑ x, d.C a x *
            -d.Zdir j x * d.C x b) :=
      fun a b => by rw [bsp_pull, hH]; simp only [bsp_N0]
    simp only [e]
    have h := bsp_src_mix d hCP hsym hm hc hI hKI hθ H d.C d.C hHn hCn hCD
      (fun j a => ((r j a : ℝ) : ℂ)) (fun j x => -d.Zdir j x) hμ
      (fun a => mix (fun j a => ((r j a : ℝ) : ℂ)) hrr a) f g α σ hα hσ hf hg
    rw [show μ * Real.sqrt (θ * KI) * d.m = Real.sqrt Ω * Real.sqrt (θ * KI) by
      rw [hμdef]; field_simp] at h
    have h2 := hSQ (Real.sqrt Ω * Real.sqrt (θ * KI)) (by positivity)
    linarith
  have b6 : ‖∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, (((d.u j a).im +
      (d.u j b).im : ℝ) : ℂ) * (conj (d.C a b) * d.N1 j a b)‖ ≤
      2 * (Ω * KI) * ∑ y, M y := by
    rw [src _ fun j a b => by rw [bsp_N1_symm d hsym, hsym]]
    have e : ∀ a b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, ((r j a : ℝ) : ℂ) *
        (conj (d.C a b) * d.N1 j a b) =
        (((f a - f b) * (g a - g b) : ℝ) : ℂ) * (H a b * ∑ j, ((r j a : ℝ) : ℂ) * ∑ x, d.C a x *
            d.u j x * d.C x b) :=
      fun a b => by rw [bsp_pull, hH]; simp only [bsp_N1]
    simp only [e]
    have h := bsp_src_uu d hCP hsym hm hc hI hKI H d.C d.C hHn hCn hCo
      (fun j a => ((r j a : ℝ) : ℂ)) d.u hω cov_ur f g α σ hα hσ hf hg
    rw [show ω * KI * d.m = Ω * KI by rw [← hωm]; ring] at h
    have h2 := hSQ (Ω * KI) (by positivity)
    linarith
  have b7 : ‖∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, (((d.u j a).im +
      (d.u j b).im : ℝ) : ℂ) * (conj (d.N0 j a b) * d.C a b)‖ ≤
      2 * (Real.sqrt Ω * Real.sqrt (θ * KI)) * ∑ y, M y := by
    rw [src _ fun j a b => by rw [bsp_N0_symm d hsym, hsym]]
    have e : ∀ a b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, ((r j a : ℝ) : ℂ) *
        (conj (d.N0 j a b) * d.C a b) =
        (((f a - f b) * (g a - g b) : ℝ) : ℂ) * (d.C a b * ∑ j, ((r j a : ℝ) : ℂ) * ∑ x, H a x *
            -d.Zdir j x * H x b) :=
      fun a b => by rw [bsp_pull']; simp only [bsp_N0c d hsym]; rfl
    simp only [e]
    have h := bsp_src_mix d hCP hsym hm hc hI hKI hθ d.C H H hCn hHn hHD
      (fun j a => ((r j a : ℝ) : ℂ)) (fun j x => -d.Zdir j x) hμ
      (fun a => mix (fun j a => ((r j a : ℝ) : ℂ)) hrr a) f g α σ hα hσ hf hg
    rw [show μ * Real.sqrt (θ * KI) * d.m = Real.sqrt Ω * Real.sqrt (θ * KI) by
      rw [hμdef]; field_simp] at h
    have h2 := hSQ (Real.sqrt Ω * Real.sqrt (θ * KI)) (by positivity)
    linarith
  have b8 : ‖∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, 2 * (conj (d.N0 j a b) *
      d.N1 j a b)‖ ≤
      8 * Real.sqrt Ω * Ac ^ 2 * KI * ∑ y, M y := by
    have e : ∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, 2 * (conj (d.N0 j a b) *
        d.N1 j a b) =
        2 * ∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, (∑ x, H a x * -d.Zdir j x *
            H x b) *
          (∑ y, d.C a y * d.u j y * d.C y b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have e1 : ∀ j, 2 * (conj (d.N0 j a b) * d.N1 j a b) = 2 * ((∑ x, H a x * -d.Zdir j x *
          H x b) * (∑ y, d.C a y * d.u j y * d.C y b)) := fun j => by
        rw [bsp_N0c d hsym, bsp_N1]
      rw [Finset.sum_congr rfl fun j _ => e1 j, ← Finset.mul_sum]
      ring
    rw [e, norm_mul, Complex.norm_ofNat]
    have h := bsp_sep_mix d hCP hsym hm hc hI hKI d.C d.C H H hCn hCn hsym hHs hH4 hH4
      (fun j x => -d.Zdir j x) d.u hμ (mix d.u hu) f g α σ hα hσ hf hg
    refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans ?_
    rw [show 4 * (μ * Ac ^ 2) * KI * d.m = 4 * (Real.sqrt Ω * Ac ^ 2 * KI) by
      rw [hμdef]; field_simp]
    have := hSQ (Real.sqrt Ω * Ac ^ 2 * KI) (by positivity)
    nlinarith
  have b9 : ‖∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, conj (d.N1 j a b) *
      d.N1 j a b‖ ≤
      4 * (Ω * KI) * ∑ y, M y := by
    have e : ∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, conj (d.N1 j a b) * d.N1 j a b =
        ∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, (∑ x, H a x * conj (d.u j x) *
            H x b) *
          (∑ y, d.C a y * d.u j y * d.C y b) := by
      simp only [bsp_N1c d hsym]
      simp only [bsp_N1]
      rfl
    rw [e]
    have h := bsp_sep_uu d hCP hsym hm hc hI hKI d.C d.C H H hCn hCn hsym hHs hHo hHo
      (fun j x => conj (d.u j x)) d.u hω cov_cu f g α σ hα hσ hf hg
    refine h.trans ?_
    rw [show 4 * ω * KI * d.m = 4 * (Ω * KI) by rw [← hωm]; ring]
    exact hSQ _ (by positivity)
  have b10 : ‖∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, ((((d.u j a).im +
      (d.u j b).im) / 2 : ℝ) : ℂ) * (conj (d.N1 j a b) * d.C a b)‖ ≤
      Ω * KI * ∑ y, M y := by
    have e : ∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, ((((d.u j a).im +
        (d.u j b).im) / 2 : ℝ) : ℂ) * (conj (d.N1 j a b) * d.C a b) =
        (1 / 2 : ℂ) * ∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, (((d.u j a).im +
            (d.u j b).im : ℝ) : ℂ) * (conj (d.N1 j a b) * d.C a b) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [e, norm_mul, src _ fun j a b => by rw [bsp_N1_symm d hsym, hsym]]
    have e2 : ∀ a b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, ((r j a : ℝ) : ℂ) *
        (conj (d.N1 j a b) * d.C a b) =
        (((f a - f b) * (g a - g b) : ℝ) : ℂ) * (d.C a b * ∑ j, ((r j a : ℝ) : ℂ) * ∑ x, H a x *
            conj (d.u j x) * H x b) :=
      fun a b => by rw [bsp_pull']; simp only [bsp_N1c d hsym]; rfl
    simp only [e2]
    have h := bsp_src_uu d hCP hsym hm hc hI hKI d.C H H hCn hHn hHo
      (fun j a => ((r j a : ℝ) : ℂ)) (fun j x => conj (d.u j x)) hω cov_cr f g α σ hα hσ hf hg
    rw [show ω * KI * d.m = Ω * KI by rw [← hωm]; ring] at h
    have h2 := hSQ (Ω * KI) (by positivity)
    rw [norm_div, norm_one, Complex.norm_ofNat]
    linarith
  have b11 : ‖∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, ((((d.u j a).im +
      (d.u j b).im) / 2 : ℝ) : ℂ) * (conj (d.C a b) * d.N1 j a b)‖ ≤
      Ω * KI * ∑ y, M y := by
    have e : ∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, ((((d.u j a).im +
        (d.u j b).im) / 2 : ℝ) : ℂ) * (conj (d.C a b) * d.N1 j a b) =
        (1 / 2 : ℂ) * ∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, (((d.u j a).im +
            (d.u j b).im : ℝ) : ℂ) * (conj (d.C a b) * d.N1 j a b) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [e, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
    linarith [b6]
  -- the chain
  set W1 : Site l → Site l → ℂ := fun x y => ∑ j, d.u j x * d.u j y with hW1
  set W2 : Site l → Site l → ℂ := fun x y => ∑ j, d.Zdir j x * d.u j y with hW2
  have hMy : ∀ y, d.mass y * (α y * σ y) + Real.sqrt (d.m * d.mass y) *
      (Real.sqrt (∑ a, ‖((f a - f y : ℝ) : ℂ) *
          ∑ b, conj (d.C a b) * (((g b - g y : ℝ) : ℂ) * d.C b y)‖ ^ 2) +
        Real.sqrt (∑ a, ‖((g a - g y : ℝ) : ℂ) *
          ∑ b, conj (d.C a b) * (((f b - f y : ℝ) : ℂ) * d.C b y)‖ ^ 2)) / d.m ≤ M y := fun y => by
    linarith [hM y, hV0 y]
  have ch1 : ‖∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
      (conj (d.C a b) * ∑ x, ∑ y, d.C a x * (d.C x y * W1 x y) * d.C y b)‖ ≤
      (2 * Ω * KI + Ω * Real.sqrt KI) * ∑ y, M y := by
    refine (bsp_chain_uu d hCP hsym hm hc hI hKI hCo hCc hCC W1 hω cov_uu f g α σ hα hσ hf
      hg).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [hωdef, add_assoc (2 * (α y * σ y) * _), bsp_conv_uu hm (hc y) hKI]
    have := hMy y
    have h0 := hNn y
    have h1 := hQ0 y
    have hk1 : 0 ≤ 2 * Ω * KI := by positivity
    have hk2 : 0 ≤ Ω * Real.sqrt KI := by positivity
    nlinarith
  have ch2 : ‖∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
      (conj (d.C a b) * ∑ x, ∑ y, d.C a x * (d.C x y * W2 x y) * d.C y b)‖ ≤
      (2 * Real.sqrt Ω * Real.sqrt KI * Real.sqrt θ + Real.sqrt Ω * Real.sqrt θ) * ∑ y, M y := by
    have hW : ∀ y, ∑ x, d.mass x * ‖W2 x y‖ ^ 2 ≤ μ ^ 2 := fun y => by
      rw [hW2, bsp_Zcov d hm hc d.u y, ← hμ2]
      exact div_le_div_of_nonneg_right (hu y) hm.le
    refine (bsp_chain_mix d hCP hsym hm hc hI hKI hθ hCD hCc hCC W2 hμ hW f g α σ hα hσ hf
      hg).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [hμdef, add_assoc (2 * (α y * σ y) * _), bsp_conv_mix hm (hc y)]
    have := hMy y
    have h0 := hNn y
    have h1 := hQ0 y
    have hk1 : 0 ≤ 2 * Real.sqrt Ω * Real.sqrt KI * Real.sqrt θ := by positivity
    have hk2 : 0 ≤ Real.sqrt Ω * Real.sqrt θ := by positivity
    nlinarith
  have b2 : ‖∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * (2 * (conj (d.C a b) * (d.C * d.B *
      d.C) a b))‖ ≤
      (2 * (2 * Ω * KI + Ω * Real.sqrt KI) +
        4 * (2 * Real.sqrt Ω * Real.sqrt KI * Real.sqrt θ + Real.sqrt Ω * Real.sqrt θ)) *
        ∑ y, M y := by
    have hT := bsp_chain_T d.C hsym W2 f g
    have e : ∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * (2 * (conj (d.C a b) * (d.C * d.B *
        d.C) a b)) =
        2 * (∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
          (conj (d.C a b) * ∑ x, ∑ y, d.C a x * (d.C x y * W1 x y) * d.C y b)) -
        2 * (∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
          (conj (d.C a b) * ∑ x, ∑ y, d.C a x * (d.C x y * W2 x y) * d.C y b)) -
        2 * ∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
          (conj (d.C a b) * ∑ x, ∑ y, d.C a x * (d.C x y * W2 y x) * d.C y b) := by
      have hxy : ∀ a b x y, d.C a x * (d.C x y * ∑ j, (d.u j x * d.u j y -
          d.Zdir j x * d.u j y - d.u j x * d.Zdir j y)) * d.C y b =
          d.C a x * (d.C x y * W1 x y) * d.C y b - d.C a x * (d.C x y * W2 x y) * d.C y b -
            d.C a x * (d.C x y * W2 y x) * d.C y b := fun a b x y => by
        simp only [hW1, hW2, Finset.sum_sub_distrib]
        rw [show ∑ j, d.u j x * d.Zdir j y = ∑ j, d.Zdir j y * d.u j x from
          Finset.sum_congr rfl fun j _ => mul_comm _ _]
        ring
      have key : ∀ a b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * (2 * (conj (d.C a b) * (d.C * d.B *
          d.C) a b)) =
          2 * ((((f a - f b) * (g a - g b) : ℝ) : ℂ) *
            (conj (d.C a b) * ∑ x, ∑ y, d.C a x * (d.C x y * W1 x y) * d.C y b)) -
          2 * ((((f a - f b) * (g a - g b) : ℝ) : ℂ) *
            (conj (d.C a b) * ∑ x, ∑ y, d.C a x * (d.C x y * W2 x y) * d.C y b)) -
          2 * ((((f a - f b) * (g a - g b) : ℝ) : ℂ) *
            (conj (d.C a b) * ∑ x, ∑ y, d.C a x * (d.C x y * W2 y x) * d.C y b)) := fun a b => by
        rw [bsp_CBC]
        simp only [hxy]
        simp only [Finset.sum_sub_distrib]
        ring
      simp only [key, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [e, hT]
    have t1 := norm_sub_le (2 * (∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
          (conj (d.C a b) * ∑ x, ∑ y, d.C a x * (d.C x y * W1 x y) * d.C y b)) -
        2 * ∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
          (conj (d.C a b) * ∑ x, ∑ y, d.C a x * (d.C x y * W2 x y) * d.C y b))
      (2 * ∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
          (conj (d.C a b) * ∑ x, ∑ y, d.C a x * (d.C x y * W2 x y) * d.C y b))
    have t2 := norm_sub_le (2 * ∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
          (conj (d.C a b) * ∑ x, ∑ y, d.C a x * (d.C x y * W1 x y) * d.C y b))
      (2 * ∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
          (conj (d.C a b) * ∑ x, ∑ y, d.C a x * (d.C x y * W2 x y) * d.C y b))
    simp only [norm_mul, Complex.norm_ofNat] at t1 t2
    linarith
  -- the split into the ten terms
  have hsplit : ∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
      (2 * (conj (d.C a b) * (d.C * diagonal d.v * d.C) a b) +
      2 * (conj (d.C a b) * (d.C * d.B * d.C) a b) +
      (((d.v a).im + (d.v b).im : ℝ) : ℂ) * (conj (d.C a b) * d.C a b) +
      ∑ j, ((((d.u j a).im * (d.u j b).im : ℝ) : ℂ) * (conj (d.C a b) * d.C a b) +
        (((d.u j a).im + (d.u j b).im : ℝ) : ℂ) * (conj (d.C a b) * d.N0 j a b) +
        (((d.u j a).im + (d.u j b).im : ℝ) : ℂ) * (conj (d.C a b) * d.N1 j a b) +
        (((d.u j a).im + (d.u j b).im : ℝ) : ℂ) * (conj (d.N0 j a b) * d.C a b) +
        2 * (conj (d.N0 j a b) * d.N1 j a b) + conj (d.N1 j a b) * d.N1 j a b +
        ((((d.u j a).im + (d.u j b).im) / 2 : ℝ) : ℂ) *
          (conj (d.N1 j a b) * d.C a b + conj (d.C a b) * d.N1 j a b))) =
      (∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * (2 * (conj (d.C a b) * (d.C *
          diagonal d.v * d.C) a b)))
        + (∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * (2 * (conj (d.C a b) * (d.C * d.B *
            d.C) a b)))
        + (∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
          ((((d.v a).im + (d.v b).im : ℝ) : ℂ) * (conj (d.C a b) * d.C a b)))
        + (∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
          ∑ j, ((((d.u j a).im * (d.u j b).im : ℝ) : ℂ) * (conj (d.C a b) * d.C a b)))
        + (∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, (((d.u j a).im +
            (d.u j b).im : ℝ) : ℂ) * (conj (d.C a b) * d.N0 j a b))
        + (∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, (((d.u j a).im +
            (d.u j b).im : ℝ) : ℂ) * (conj (d.C a b) * d.N1 j a b))
        + (∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, (((d.u j a).im +
            (d.u j b).im : ℝ) : ℂ) * (conj (d.N0 j a b) * d.C a b))
        + (∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, 2 * (conj (d.N0 j a b) *
            d.N1 j a b))
        + (∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, conj (d.N1 j a b) * d.N1 j a b)
        + (∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, ((((d.u j a).im +
            (d.u j b).im) / 2 : ℝ) : ℂ) * (conj (d.N1 j a b) * d.C a b))
        + (∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) * ∑ j, ((((d.u j a).im +
            (d.u j b).im) / 2 : ℝ) : ℂ) * (conj (d.C a b) * d.N1 j a b)) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  rw [hsplit]
  have hMn : 0 ≤ ∑ y, M y := Finset.sum_nonneg fun y _ => (hQ0 y).trans (hMQ y)
  have na : ∀ x y : ℂ, ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le
  have tri : ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : ℂ, ‖x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 +
      x9 + x10 + x11‖ ≤
      ‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖ + ‖x5‖ + ‖x6‖ + ‖x7‖ + ‖x8‖ + ‖x9‖ + ‖x10‖ + ‖x11‖ := by
    intro x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    have := na (x1) x2
    have := na (x1 + x2) x3
    have := na (x1 + x2 + x3) x4
    have := na (x1 + x2 + x3 + x4) x5
    have := na (x1 + x2 + x3 + x4 + x5) x6
    have := na (x1 + x2 + x3 + x4 + x5 + x6) x7
    have := na (x1 + x2 + x3 + x4 + x5 + x6 + x7) x8
    have := na (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8) x9
    have := na (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9) x10
    have := na (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10) x11
    linarith
  refine (tri _ _ _ _ _ _ _ _ _ _ _).trans ?_
  linarith [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11]

/-! ### The cells -/

/-- Two numbers in one interval `{t : il ≤ tk < (i + 1)l}` differ by less than `l/k`. -/
private theorem bsp_div_eq {a b k L : ℕ} (hL : 0 < L) (h : a * k / L = b * k / L) (hba : b ≤ a) :
    (a - b) * k < L := by
  have h1 := Nat.lt_div_mul_add (a := a * k) hL
  have h2 := Nat.div_mul_le_self (b * k) L
  have h3 : b * k ≤ a * k := Nat.mul_le_mul_right k hba
  rw [h] at h1
  rw [Nat.sub_mul]
  generalize b * k / L * L = t at h1 h2
  omega

/-- Two points of one circle in one interval have `cyclicDist · k < l`. -/
private theorem bsp_cyc_cell {k : ℕ} (x y : ZMod l) (h : x.val * k / l = y.val * k / l) :
    cyclicDist x y * k < l := by
  have hl : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
  rcases le_total y.val x.val with hyx | hxy
  · have e : (x - y).val = x.val - y.val := ZMod.val_sub hyx
    calc cyclicDist x y * k ≤ (x - y).val * k :=
          Nat.mul_le_mul_right k (min_le_left _ _)
      _ < l := by rw [e]; exact bsp_div_eq hl h hyx
  · have e : (y - x).val = y.val - x.val := ZMod.val_sub hxy
    calc cyclicDist x y * k ≤ (y - x).val * k :=
          Nat.mul_le_mul_right k (min_le_right _ _)
      _ < l := by rw [e]; exact bsp_div_eq hl h.symm hxy

/-- Section 5.2.7 [sc-A4-7]: two sites of one cell at `k = ⌊l√h⌋₊`, `l√h ≥ 1`, have scaled
distance `ρ < 2`. -/
private theorem bsp_cell_rho (d : RespData l) (hl : 1 ≤ (l : ℝ) * Real.sqrt d.h)
    (x y : Site l) (hxy : respCell ⌊(l : ℝ) * Real.sqrt d.h⌋₊ x =
      respCell ⌊(l : ℝ) * Real.sqrt d.h⌋₊ y) : d.rho x y ≤ 2 := by
  set k := ⌊(l : ℝ) * Real.sqrt d.h⌋₊ with hk
  have hk1 : 1 ≤ k := Nat.floor_pos.mpr hl
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hfl := Nat.lt_floor_add_one ((l : ℝ) * Real.sqrt d.h)
  rw [← hk] at hfl
  simp only [respCell, Prod.mk.injEq] at hxy
  have h1 := bsp_cyc_cell x.1 y.1 hxy.1
  have h2 := bsp_cyc_cell x.2 y.2 hxy.2
  have ht : torusDist x y * k < l := by
    unfold torusDist
    rcases le_total (cyclicDist x.1 y.1) (cyclicDist x.2 y.2) with h | h
    · rw [max_eq_right h]; exact h2
    · rw [max_eq_left h]; exact h1
  have ht' : (torusDist x y : ℝ) * k ≤ l := by exact_mod_cast ht.le
  have hs : 0 ≤ Real.sqrt d.h := Real.sqrt_nonneg _
  have hk0 : (0 : ℝ) < k := by linarith
  -- `ρ k ≤ l√h < k + 1 ≤ 2k`
  have e1 : d.rho x y * k ≤ (l : ℝ) * Real.sqrt d.h := by
    simp only [RespData.rho]
    calc (torusDist x y : ℝ) * Real.sqrt d.h * k = ((torusDist x y : ℝ) * k) * Real.sqrt d.h := by
          ring
      _ ≤ l * Real.sqrt d.h := mul_le_mul_of_nonneg_right ht' hs
  have e2 : d.rho x y * k ≤ 2 * k := by linarith
  exact le_of_mul_le_mul_right e2 hk0

/-- (5.29) [eq:two-separated] for the tested chains `N₁, N₂` of a cell:
`∑_{y∈I} ∑_a |(F_a − F_y)(C̄[G − G_y]C)_ay|² ≤ K 𝔪 a_G² a_F²`. -/
private theorem bsp_Nsq (d : RespData l) {KI KV aF aG : ℝ}
    (hCP : ∀ x a, ‖d.C x a‖ ^ 2 = d.m * d.mass x * d.P x a)
    (hsym : ∀ a b, d.C b a = d.C a b) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hI : ∀ x, ∑ a, d.P x a * (1 + d.rho x a) ^ 40 ≤ KI) (hKI : 0 ≤ KI) (hKV : 0 ≤ KV)
    (hvol : ∀ a (R : ℝ), 1 ≤ R → ∑ b, (if d.rho a b ≤ R then d.mass b else 0) ≤ KV * R ^ 2)
    (hC1 : OpNormLe d.C 1)
    (I : Finset (Site l)) (o : Site l) (ho : o ∈ I) (hIo : ∀ x ∈ I, d.rho x o ≤ 2)
    (F G : Site l → ℝ) (hF : ∀ x ∈ I, ∀ y, |F y - F x| ≤ aF * (1 + d.rho y x) ^ 3)
    (hG : ∀ x ∈ I, ∀ z, |G z - G x| ≤ aG * (1 + d.rho z x) ^ 3) :
    ∑ y ∈ I, ∑ a, ‖((F a - F y : ℝ) : ℂ) *
        ∑ b, conj (d.C a b) * (((G b - G y : ℝ) : ℂ) * d.C b y)‖ ^ 2 ≤
      729 * (2 * (8 * 2 ^ 6 * 6 ^ 34 + 4 * 2 ^ 38 * 730)) * (KI * KV) * d.m * aG ^ 2 *
        aF ^ 2 := by
  have hH : ∀ a b, d.Cᴴ a b = conj (d.C a b) := bsp_CH d.C hsym
  have hT : ∀ w : Site l → ℂ, ∑ y, ‖∑ z, d.Cᴴ y z * w z‖ ^ 2 ≤ ∑ z, ‖w z‖ ^ 2 := fun w => by
    simp only [hH]
    exact bsp_conj_op hC1 w
  have hT' : ∀ w : Site l → ℂ, ∑ x, ‖∑ z, d.C x z * w z‖ ^ 2 ≤ ∑ z, ‖w z‖ ^ 2 := fun w => by
    have := hC1 w
    simpa [mulVec, dotProduct] using this
  have h := bsp_sep d hCP hsym hm hc hI hKI hKV hvol d.Cᴴ d.C hT
    (fun y z => by rw [hH, Complex.norm_conj]) hT' (fun z x => hsym x z) (fun z x => le_refl _)
    I o ho hIo G hG (fun x y => F y - F x) hF
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => ?_
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [hH]

/-- The weight of one cell `I ∋ o` of scaled diameter `≤ 2` on which `α = a₀`, `σ = s₀`:
`∑_{y∈I} (c_y α_y σ_y + (𝔪 c_y)^{1/2}(N₁ + N₂)(y)/𝔪 + 𝔪 c_y |v_y| α_y σ_y)
≤ (4K_V + 4(K_V K)^{1/2} + 2K_V^{1/2} V) a₀ s₀` when `∑_{y∈I} c_y |v_y|² ≤ (V/𝔪)²`. -/
private theorem bsp_cellsum (d : RespData l) {KI KV Vb a0 s0 : ℝ}
    (hCP : ∀ x a, ‖d.C x a‖ ^ 2 = d.m * d.mass x * d.P x a)
    (hsym : ∀ a b, d.C b a = d.C a b) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hI : ∀ x, ∑ a, d.P x a * (1 + d.rho x a) ^ 40 ≤ KI) (hKI : 0 ≤ KI) (hKV : 0 ≤ KV)
    (hvol : ∀ a (R : ℝ), 1 ≤ R → ∑ b, (if d.rho a b ≤ R then d.mass b else 0) ≤ KV * R ^ 2)
    (hC1 : OpNormLe d.C 1)
    (I : Finset (Site l)) (o : Site l) (ho : o ∈ I) (hIo : ∀ x ∈ I, d.rho x o ≤ 2)
    (f g α σ : Site l → ℝ) (ha0 : 0 ≤ a0) (hs0 : 0 ≤ s0) (hαI : ∀ y ∈ I, α y = a0)
    (hσI : ∀ y ∈ I, σ y = s0)
    (hf : ∀ a x, |f a - f x| ≤ α x * (1 + d.rho a x) ^ 3)
    (hg : ∀ a x, |g a - g x| ≤ σ x * (1 + d.rho a x) ^ 3) (hVb : 0 ≤ Vb)
    (hv : ∑ y ∈ I, d.mass y * ‖d.v y‖ ^ 2 ≤ (Vb / d.m) ^ 2) :
    ∑ y ∈ I, (d.mass y * (α y * σ y) + Real.sqrt (d.m * d.mass y) *
      (Real.sqrt (∑ a, ‖((f a - f y : ℝ) : ℂ) *
          ∑ b, conj (d.C a b) * (((g b - g y : ℝ) : ℂ) * d.C b y)‖ ^ 2) +
        Real.sqrt (∑ a, ‖((g a - g y : ℝ) : ℂ) *
          ∑ b, conj (d.C a b) * (((f b - f y : ℝ) : ℂ) * d.C b y)‖ ^ 2)) / d.m +
      d.m * d.mass y * ‖d.v y‖ * (α y * σ y)) ≤
      (4 * KV + 4 * Real.sqrt (KV * (729 * (2 * (8 * 2 ^ 6 * 6 ^ 34 + 4 * 2 ^ 38 * 730)) *
        (KI * KV))) + 2 * Real.sqrt KV * Vb) * (a0 * s0) := by
  set Ks := 729 * (2 * (8 * 2 ^ 6 * 6 ^ 34 + 4 * 2 ^ 38 * 730)) * (KI * KV) with hKs
  have hKs : 0 ≤ Ks := by positivity
  -- the mass of the cell
  have hmass : ∑ y ∈ I, d.mass y ≤ 4 * KV := by
    calc ∑ y ∈ I, d.mass y = ∑ y ∈ I, (if d.rho o y ≤ 2 then d.mass y else 0) :=
          Finset.sum_congr rfl fun y hy => by
            rw [ite_eq_left_iff.mpr fun h => absurd (by rw [bsp_rho_comm]; exact hIo y hy) h]
      _ ≤ ∑ y, (if d.rho o y ≤ 2 then d.mass y else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => by
            split_ifs
            · exact (hc y).le
            · exact le_refl 0
      _ ≤ KV * 2 ^ 2 := hvol o 2 (by norm_num)
      _ = 4 * KV := by ring
  have hm0 : 0 ≤ ∑ y ∈ I, d.mass y := Finset.sum_nonneg fun y _ => (hc y).le
  -- the chains
  have hN : ∀ (F G : Site l → ℝ) (aF aG : ℝ), 0 ≤ aF → 0 ≤ aG →
      (∀ x ∈ I, ∀ y, |F y - F x| ≤ aF * (1 + d.rho y x) ^ 3) →
      (∀ x ∈ I, ∀ z, |G z - G x| ≤ aG * (1 + d.rho z x) ^ 3) →
      ∑ y ∈ I, Real.sqrt (d.m * d.mass y) * Real.sqrt (∑ a, ‖((F a - F y : ℝ) : ℂ) *
          ∑ b, conj (d.C a b) * (((G b - G y : ℝ) : ℂ) * d.C b y)‖ ^ 2) ≤
        d.m * (2 * Real.sqrt (KV * Ks) * (aF * aG)) := fun F G aF aG haF haG hF hG => by
    have h := bsp_Nsq d hCP hsym hm hc hI hKI hKV hvol hC1 I o ho hIo F G hF hG
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    have e1 : ∑ y ∈ I, Real.sqrt (d.m * d.mass y) ^ 2 = d.m * ∑ y ∈ I, d.mass y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ =>
        Real.sq_sqrt (mul_nonneg hm.le (hc y).le)
    have e2 : ∑ y ∈ I, Real.sqrt (∑ a, ‖((F a - F y : ℝ) : ℂ) *
          ∑ b, conj (d.C a b) * (((G b - G y : ℝ) : ℂ) * d.C b y)‖ ^ 2) ^ 2 =
        ∑ y ∈ I, ∑ a, ‖((F a - F y : ℝ) : ℂ) *
          ∑ b, conj (d.C a b) * (((G b - G y : ℝ) : ℂ) * d.C b y)‖ ^ 2 :=
      Finset.sum_congr rfl fun y _ => Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)
    rw [e1, e2]
    calc Real.sqrt (d.m * ∑ y ∈ I, d.mass y) * Real.sqrt (∑ y ∈ I, ∑ a, ‖((F a - F y : ℝ) : ℂ) *
          ∑ b, conj (d.C a b) * (((G b - G y : ℝ) : ℂ) * d.C b y)‖ ^ 2)
        ≤ Real.sqrt (d.m * (4 * KV)) * Real.sqrt (Ks * d.m * aG ^ 2 * aF ^ 2) := by
          gcongr
      _ = d.m * (2 * Real.sqrt (KV * Ks) * (aF * aG)) := by
          rw [show Ks * d.m * aG ^ 2 * aF ^ 2 = (Ks * d.m) * (aF * aG) ^ 2 by ring,
            Real.sqrt_mul (by positivity) ((aF * aG) ^ 2), Real.sqrt_sq (by positivity),
            show d.m * (4 * KV) = 2 ^ 2 * (KV * d.m) by ring,
            Real.sqrt_mul (by positivity) (KV * d.m), Real.sqrt_sq (by norm_num),
            show Ks * d.m = d.m * Ks by ring]
          rw [Real.sqrt_mul hKV d.m, Real.sqrt_mul hm.le Ks, Real.sqrt_mul hKV Ks]
          have := Real.mul_self_sqrt hm.le
          linear_combination (2 * Real.sqrt KV * Real.sqrt Ks * (aF * aG)) * this
  have hN1 := hN f g a0 s0 ha0 hs0 (fun x hx y => by rw [← hαI x hx]; exact hf y x)
    (fun x hx z => by rw [← hσI x hx]; exact hg z x)
  have hN2 := hN g f s0 a0 hs0 ha0 (fun x hx y => by rw [← hσI x hx]; exact hg y x)
    (fun x hx z => by rw [← hαI x hx]; exact hf z x)
  -- the drift
  have hV : ∑ y ∈ I, d.mass y * ‖d.v y‖ ≤ Real.sqrt (4 * KV) * (Vb / d.m) := by
    have e : ∀ y, d.mass y * ‖d.v y‖ = Real.sqrt (d.mass y) * (Real.sqrt (d.mass y) * ‖d.v y‖) :=
      fun y => by rw [← mul_assoc, Real.mul_self_sqrt (hc y).le]
    rw [Finset.sum_congr rfl fun y _ => e y]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    have e1 : ∑ y ∈ I, Real.sqrt (d.mass y) ^ 2 = ∑ y ∈ I, d.mass y :=
      Finset.sum_congr rfl fun y _ => Real.sq_sqrt (hc y).le
    have e2 : ∑ y ∈ I, (Real.sqrt (d.mass y) * ‖d.v y‖) ^ 2 = ∑ y ∈ I, d.mass y * ‖d.v y‖ ^ 2 :=
      Finset.sum_congr rfl fun y _ => by rw [mul_pow, Real.sq_sqrt (hc y).le]
    rw [e1, e2]
    refine mul_le_mul (Real.sqrt_le_sqrt hmass) ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq (div_nonneg hVb hm.le)]
    exact Real.sqrt_le_sqrt hv
  -- assembling
  have hsplit : ∑ y ∈ I, (d.mass y * (α y * σ y) + Real.sqrt (d.m * d.mass y) *
      (Real.sqrt (∑ a, ‖((f a - f y : ℝ) : ℂ) *
          ∑ b, conj (d.C a b) * (((g b - g y : ℝ) : ℂ) * d.C b y)‖ ^ 2) +
        Real.sqrt (∑ a, ‖((g a - g y : ℝ) : ℂ) *
          ∑ b, conj (d.C a b) * (((f b - f y : ℝ) : ℂ) * d.C b y)‖ ^ 2)) / d.m +
      d.m * d.mass y * ‖d.v y‖ * (α y * σ y)) =
      (a0 * s0) * (∑ y ∈ I, d.mass y) +
        ((∑ y ∈ I, Real.sqrt (d.m * d.mass y) * Real.sqrt (∑ a, ‖((f a - f y : ℝ) : ℂ) *
          ∑ b, conj (d.C a b) * (((g b - g y : ℝ) : ℂ) * d.C b y)‖ ^ 2)) +
        (∑ y ∈ I, Real.sqrt (d.m * d.mass y) * Real.sqrt (∑ a, ‖((g a - g y : ℝ) : ℂ) *
          ∑ b, conj (d.C a b) * (((f b - f y : ℝ) : ℂ) * d.C b y)‖ ^ 2))) / d.m +
        d.m * (a0 * s0) * ∑ y ∈ I, d.mass y * ‖d.v y‖ := by
    symm
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [hαI y hy, hσI y hy]
    ring
  rw [hsplit]
  have hsq : Real.sqrt (4 * KV) = 2 * Real.sqrt KV := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq] at hV
  have hp : 0 ≤ a0 * s0 := mul_nonneg ha0 hs0
  have t1 := mul_le_mul_of_nonneg_left hmass hp
  have t2 : ((∑ y ∈ I, Real.sqrt (d.m * d.mass y) * Real.sqrt (∑ a, ‖((f a - f y : ℝ) : ℂ) *
          ∑ b, conj (d.C a b) * (((g b - g y : ℝ) : ℂ) * d.C b y)‖ ^ 2)) +
        (∑ y ∈ I, Real.sqrt (d.m * d.mass y) * Real.sqrt (∑ a, ‖((g a - g y : ℝ) : ℂ) *
          ∑ b, conj (d.C a b) * (((f b - f y : ℝ) : ℂ) * d.C b y)‖ ^ 2))) / d.m ≤
      4 * Real.sqrt (KV * Ks) * (a0 * s0) := by
    rw [div_le_iff₀ hm]
    nlinarith
  have t3 : d.m * (a0 * s0) * ∑ y ∈ I, d.mass y * ‖d.v y‖ ≤ 2 * Real.sqrt KV * Vb * (a0 * s0) := by
    have := mul_le_mul_of_nonneg_left hV (mul_nonneg hm.le hp)
    calc d.m * (a0 * s0) * ∑ y ∈ I, d.mass y * ‖d.v y‖
        ≤ d.m * (a0 * s0) * (2 * Real.sqrt KV * (Vb / d.m)) := this
      _ = 2 * Real.sqrt KV * Vb * (a0 * s0) := by field_simp
  nlinarith

/-! ### The bilinear form -/

/-- The bilinear form of `ℛ` on two real tests is `(γ/2) Re ∑_{ab} Δ_ab κ_ab`, from the zero row
sums and the symmetry of `ℛ` and (5.27) off the diagonal. -/
private theorem bsp_form {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (d : RespData l) (hd : stateData' H0 E γ p = d)
    (f g : Site l → ℝ) :
    ∑ a, ∑ b, f a * stateRes' H0 E γ p a b * g b = γ / 2 *
      (∑ a, ∑ b, (((f a - f b) * (g a - g b) : ℝ) : ℂ) *
      (2 * (conj (d.C a b) * (d.C * diagonal d.v * d.C) a b) +
      2 * (conj (d.C a b) * (d.C * d.B * d.C) a b) +
      (((d.v a).im + (d.v b).im : ℝ) : ℂ) * (conj (d.C a b) * d.C a b) +
      ∑ j, ((((d.u j a).im * (d.u j b).im : ℝ) : ℂ) * (conj (d.C a b) * d.C a b) +
        (((d.u j a).im + (d.u j b).im : ℝ) : ℂ) * (conj (d.C a b) * d.N0 j a b) +
        (((d.u j a).im + (d.u j b).im : ℝ) : ℂ) * (conj (d.C a b) * d.N1 j a b) +
        (((d.u j a).im + (d.u j b).im : ℝ) : ℂ) * (conj (d.N0 j a b) * d.C a b) +
        2 * (conj (d.N0 j a b) * d.N1 j a b) + conj (d.N1 j a b) * d.N1 j a b +
        ((((d.u j a).im + (d.u j b).im) / 2 : ℝ) : ℂ) *
          (conj (d.N1 j a b) * d.C a b + conj (d.C a b) * d.N1 j a b)))).re := by
  rw [bsp_quadR (bsp_Res_symm H0 hH E γ p) (bsp_Res_rowsum hH hγ hp) f g, Complex.re_sum]
  simp only [Complex.re_sum, Complex.re_ofReal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a = b
  · subst hab
    simp
  · rw [bsp_res_kap hH hγ hp d hd hab]
    ring

/-! ### The guard -/

/-- The moment bound `I_40 ≤ K_I` row by row. -/
private theorem bsp_I40 (d : RespData l) {KI : ℝ} (h : d.I 40 ≤ KI) (x : Site l) :
    ∑ a, d.P x a * (1 + d.rho x a) ^ 40 ≤ KI := by
  refine le_trans (le_of_eq ?_) ((le_ciSup (Finite.bddAbove_range _) x).trans h)
  exact Finset.sum_congr rfl fun a _ => by simp only [RespData.P]; ring

/-- `I_8 ≤ I_40`. -/
private theorem bsp_I8 (d : RespData l) (hc : ∀ x, 0 < d.mass x) (hm : 0 < d.m) :
    d.I 8 ≤ d.I 40 := by
  refine ciSup_mono (Finite.bddAbove_range _) fun a => Finset.sum_le_sum fun b _ => ?_
  have hR : 1 ≤ 1 + d.rho a b := by linarith [bsp_rho_nonneg d a b]
  have hD : 0 ≤ d.D a b :=
    div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hm.le (hc a).le) (hc b).le)
  have := pow_le_pow_right₀ hR (show 8 ≤ 40 by norm_num)
  have h0 := (hc b).le
  gcongr

/-- `|∑_b (f_x − f_b)(g_x − g_b)|C_xb|²|
≤ (∑_b |f_b − f_x|²|C_xb|²)^{1/2}(∑_b |g_b − g_x|²|C_xb|²)^{1/2}`. -/
private theorem bsp_S_bound (C : Matrix (Site l) (Site l) ℂ) (f g : Site l → ℂ) (x : Site l) :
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

/-- `‖x + y + z‖² ≤ 3(‖x‖² + ‖y‖² + ‖z‖²)`. -/
private theorem bsp_norm3 (x y z : ℂ) : ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have h := (norm_add_le (x + y) z).trans (add_le_add_left (norm_add_le x y) _)
  have h0 : 0 ≤ ‖x + y + z‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖x‖ - ‖z‖),
    norm_nonneg x, norm_nonneg y, norm_nonneg z]

/-- Weighted Cauchy–Schwarz: `|∑_b P_b t_b h_b|² ≤ (∑_b P_b t_b²)(∑_b P_b |h_b|²)` for `P ≥ 0`. -/
private theorem bsp_wcs {ι : Type*} [Fintype ι] (P t : ι → ℝ) (hP : ∀ b, 0 ≤ P b)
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

/-- One term of a row of `Γ⁻¹d𝒩(j)`, split into the two tested parts of (5.21) and the
`r`-part. -/
private theorem bsp_term1 (C N h : ℂ) {m ca cb γ : ℝ} (t : ℝ) (hm : 0 < m) (hca : 0 < ca)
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
private theorem bsp_line1 {H0 : Matrix (Site l) (Site l) ℂ} {q E γ J Ac : ℝ} (hq : 0 ≤ q ∧ q < 1)
    (hH : RealSym H0) (hγ : 0 < γ)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ)
    (hgap : AnalyticGap (analyticQ (stateData' H0 E γ p).G (stateData' H0 E γ p).β) q)
    (hJ : (stateData' H0 E γ p).J 0 ≤ J)
    (hA : ∀ x, wNorm 4 (stateData' H0 E γ p).mass ((stateData' H0 E γ p).C *ᵥ x) ≤
        Ac ^ 2 * wNorm (4 / 3) (stateData' H0 E γ p).mass x) (f : Site l → ℂ) (a : Site l) :
    ∑ j, ‖∑ b, ((stateDN' H0 E γ p j a b / (stateData' H0 E γ p).mass a : ℝ) : ℂ) * f b‖ ^ 2 ≤
      30 / (1 - q) ^ 2 * γ * (Real.sqrt J * Ac ^ 2 + J) * (stateData' H0 E γ p).varAt f a := by
  obtain ⟨hm, hβ, hν, hG, -⟩ := bsp_data hH hγ hp
  have hT := resp_noiseTest (bsp_herm hH p.1) (bsp_real hH p.1) _ hm hβ hν hG hq hgap hJ hA
  obtain ⟨-, hmass, -, -, -, -, hP0, hP1, hJ0, hr, -⟩ := bsp_setup hq hH hγ hp hgap hJ
  set d := stateData' H0 E γ p with hd
  have hmγ : d.m = 1 / γ := rfl
  have h1q : 0 < 1 - q := by linarith [hq.2]
  set h : Site l → ℂ := fun b => f a - f b with hh
  -- the three parts of a row of `Γ⁻¹d𝒩(j)`
  have hsplit : ∀ j, ∑ b, ((stateDN' H0 E γ p j a b / d.mass a : ℝ) : ℂ) * f b =
      (∑ b, (d.mass b : ℂ) * h b * star (d.Phi a b) * d.Nxi j a b /
        ((Real.sqrt (d.m * d.mass a * d.mass b) : ℝ) : ℂ)) +
      conj (∑ b, (d.mass b : ℂ) * conj (h b) * star (d.Phi a b) * d.Nxi j a b /
        ((Real.sqrt (d.m * d.mass a * d.mass b) : ℝ) : ℂ)) +
      ∑ b, ((d.P a b * ((d.u j a).im + (d.u j b).im) : ℝ) : ℂ) * h b := fun j => by
    have h0 : ∑ b, ((stateDN' H0 E γ p j a b / d.mass a : ℝ) : ℂ) * f a = 0 := by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.sum_div, bsp_DN_rowsum hH hγ hp j a,
        zero_div, Complex.ofReal_zero, zero_mul]
    have e1 : ∑ b, ((stateDN' H0 E γ p j a b / d.mass a : ℝ) : ℂ) * f b =
        ∑ b, ((-(stateDN' H0 E γ p j a b / d.mass a) : ℝ) : ℂ) * h b := by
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
    rw [bsp_DN_off hH hγ hp j hab, ← hd]
    have hPab : d.P a b = ‖d.C a b‖ ^ 2 / (d.m * d.mass a) := by
      have := (hmass b).ne'
      simp only [RespData.P, RespData.D]
      field_simp
    rw [hPab]
    simp only [RespData.Phi]
    exact bsp_term1 _ _ _ _ hm (hmass a) (hmass b) (by rw [hmγ, one_div_one_div])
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
          Finset.sum_le_sum fun j _ => by rw [← hV]; exact bsp_wcs _ _ (hP0 a) h
      _ = (∑ j, ∑ b, d.P a b * ((d.u j a).im + (d.u j b).im) ^ 2) * d.varAt f a := by
          rw [Finset.sum_mul]
      _ ≤ 4 * R * d.varAt f a := mul_le_mul_of_nonneg_right hX3s hV0
  have hj : ∀ j, ‖∑ b, ((stateDN' H0 E γ p j a b / d.mass a : ℝ) : ℂ) * f b‖ ^ 2 ≤
      3 * (‖∑ b, (d.mass b : ℂ) * h b * star (d.Phi a b) * d.Nxi j a b /
        ((Real.sqrt (d.m * d.mass a * d.mass b) : ℝ) : ℂ)‖ ^ 2 +
      ‖∑ b, (d.mass b : ℂ) * (fun b => conj (h b)) b * star (d.Phi a b) * d.Nxi j a b /
        ((Real.sqrt (d.m * d.mass a * d.mass b) : ℝ) : ℂ)‖ ^ 2 +
      ‖∑ b, ((d.P a b * ((d.u j a).im + (d.u j b).im) : ℝ) : ℂ) * h b‖ ^ 2) := fun j => by
    rw [hsplit j]
    have := bsp_norm3 (∑ b, (d.mass b : ℂ) * h b * star (d.Phi a b) * d.Nxi j a b /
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
private theorem bsp_norm2 (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h := norm_add_le x y
  have h0 : 0 ≤ ‖x + y‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg x, norm_nonneg y]

/-- The entry `N(j)_ab = −∑_x C_ax ξ(j)_x C_xb`. -/
private theorem bsp_Nxi_apply (d : RespData l) (j a b : Site l) :
    d.Nxi j a b = -∑ x, d.C a x * d.ξ j x * d.C x b := by
  rw [RespData.Nxi, Matrix.neg_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

/-- Exchange of a triple sum. -/
private theorem bsp_sum3s (φ : Site l → Site l → Site l → ℂ) :
    ∑ a, ∑ b, ∑ x, φ a b x = ∑ x, ∑ a, ∑ b, φ a b x := by
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
  exact Finset.sum_comm

/-- Collecting the three parts of (5.25). -/
private theorem bsp_comb (P Q R S U : Site l → ℂ) (c : ℂ)
    (h : ∀ x, S x + U x = -P x + -Q x + R x) :
    -(1 / 2) * (-c * (-(∑ x, P x) + -(∑ x, Q x) + ∑ x, R x)) =
      c / 2 * ((∑ x, S x) + ∑ x, U x) := by
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun x _ => h x]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

/-- (5.25) in the form used for (5.23): `fᵀd𝒩(j)g = (γ/2)(∑_x ξ(j)_x α_x + ∑_x ξ̄(j)_x β_x)`
with `α, β` free of `j`. -/
private theorem bsp_two_test {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ)
    (hxi : ∀ j x, ((stateData' H0 E γ p).ξ j x).im = -((stateData' H0 E γ p).u j x).im)
    (f g : Site l → ℂ) (j : Site l) :
    ∑ a, ∑ b, f a * (stateDN' H0 E γ p j a b : ℂ) * g b =
      (γ / 2 : ℂ) * ((∑ x, (stateData' H0 E γ p).ξ j x *
        (-(∑ a, ∑ b, (f a - f b) * (g a - g b) * (conj ((stateData' H0 E γ p).C a b) *
          (stateData' H0 E γ p).C a x * (stateData' H0 E γ p).C x b)) +
          Complex.I / 2 * ((∑ b, (f x - f b) * (g x - g b) *
            ((‖(stateData' H0 E γ p).C x b‖ ^ 2 : ℝ) : ℂ)) +
            ∑ a, (f a - f x) * (g a - g x) * ((‖(stateData' H0 E γ p).C a x‖ ^ 2 : ℝ) : ℂ)))) +
      ∑ x, conj ((stateData' H0 E γ p).ξ j x) *
        (-(∑ a, ∑ b, (f a - f b) * (g a - g b) * ((stateData' H0 E γ p).C a b *
          conj ((stateData' H0 E γ p).C a x) * conj ((stateData' H0 E γ p).C x b))) -
          Complex.I / 2 * ((∑ b, (f x - f b) * (g x - g b) *
            ((‖(stateData' H0 E γ p).C x b‖ ^ 2 : ℝ) : ℂ)) +
            ∑ a, (f a - f x) * (g a - g x) * ((‖(stateData' H0 E γ p).C a x‖ ^ 2 : ℝ) : ℂ)))) := by
  set d := stateData' H0 E γ p with hd
  set r : Site l → ℝ := fun x => (d.u j x).im with hr
  have hq := bsp_quad (M := fun a b => stateDN' H0 E γ p j a b)
    (fun a b => bsp_DN_symm H0 hH E γ p j a b) (bsp_DN_rowsum hH hγ hp j) f g
  rw [hq]
  -- the entries off the diagonal
  have hK : ∀ a b, (stateDN' H0 E γ p j a b : ℂ) * ((f a - f b) * (g a - g b)) =
      -(γ : ℂ) * ((conj (d.C a b) * d.Nxi j a b + d.C a b * conj (d.Nxi j a b) +
        (((r a + r b) * ‖d.C a b‖ ^ 2 : ℝ) : ℂ)) * ((f a - f b) * (g a - g b))) := fun a b => by
    by_cases hab : a = b
    · subst hab
      simp
    rw [bsp_DN_off hH hγ hp j hab, ← hd]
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
        rw [bsp_Nxi_apply, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
    simp only [e]
    rw [bsp_sum3s, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.sum_neg_distrib, Finset.mul_sum]
  have h2 : ∑ a, ∑ b, d.C a b * conj (d.Nxi j a b) * ((f a - f b) * (g a - g b)) =
      -∑ x, conj (d.ξ j x) * ∑ a, ∑ b, (f a - f b) * (g a - g b) *
        (d.C a b * conj (d.C a x) * conj (d.C x b)) := by
    have e : ∀ a b, d.C a b * conj (d.Nxi j a b) * ((f a - f b) * (g a - g b)) =
        ∑ x, -(conj (d.ξ j x) * ((f a - f b) * (g a - g b) *
          (d.C a b * conj (d.C a x) * conj (d.C x b)))) := fun a b => by
      rw [bsp_Nxi_apply, map_neg, map_sum, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [map_mul]
      ring
    simp only [e]
    rw [bsp_sum3s, ← Finset.sum_neg_distrib]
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
  refine bsp_comb _ _ _ _ _ _ fun x => ?_
  rw [hrx x]
  ring

/-- The white-noise bound (5.14) applied to `∑_x ξ(j)_x α_x + ∑_x ξ̄(j)_x β_x`. -/
private theorem bsp_white_pair (d : RespData l) (hm : 0 < d.m) (hmass : ∀ x, 0 < d.mass x)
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
        exact mul_le_mul_of_nonneg_left (bsp_norm2 _ _) (sq_nonneg _)
    _ = 2 * ‖c‖ ^ 2 * ((∑ j, ‖∑ x, d.ξ j x * α x‖ ^ 2) +
          ∑ j, ‖∑ x, d.ξ j x * conj (β x)‖ ^ 2) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ ≤ 2 * ‖c‖ ^ 2 * ((∑ x, Bd x ^ 2 / d.mass x) / (d.m * (1 - q) ^ 2) +
          (∑ x, Bd x ^ 2 / d.mass x) / (d.m * (1 - q) ^ 2)) := by gcongr
    _ = _ := by ring

/-- (5.23), second line. -/
private theorem bsp_line2 {H0 : Matrix (Site l) (Site l) ℂ} {q E γ J : ℝ} (hq : 0 ≤ q ∧ q < 1)
    (hH : RealSym H0) (hγ : 0 < γ)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ)
    (hgap : AnalyticGap (analyticQ (stateData' H0 E γ p).G (stateData' H0 E γ p).β) q)
    (hJ : (stateData' H0 E γ p).J 0 ≤ J) (f g : Site l → ℂ) :
    ∑ j, ‖∑ a, ∑ b, f a * (stateDN' H0 E γ p j a b : ℂ) * g b‖ ^ 2 ≤
      30 / (1 - q) ^ 2 * γ * ∑ x, (stateData' H0 E γ p).mass x * (stateData' H0 E γ p).varAt f x *
        (stateData' H0 E γ p).varAt g x := by
  obtain ⟨hm, hβ, hν, hG, -⟩ := bsp_data hH hγ hp
  obtain ⟨hwhite, -⟩ := resp_white (bsp_herm hH p.1) (bsp_real hH p.1) _ hm hβ hν hG hq hgap
  obtain ⟨-, hmass, hsym, hC1, hCC, hCP, hP0, -, -, -, hxi⟩ := bsp_setup hq hH hγ hp hgap hJ
  have hid := bsp_two_test hH hγ hp hxi f g
  set d := stateData' H0 E γ p with hd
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
    exact mul_le_mul_of_nonneg_left (bsp_S_bound d.C f g x) zero_le_two
  have hW : ∀ x, ‖∑ a, ∑ b, (f a - f b) * (g a - g b) * (conj (d.C a b) * d.C a x * d.C x b)‖ ≤
      4 * (A x * B x) := fun x => bsp_W_bound hsym hC1 hCC f g x
  have hW' : ∀ x, ‖∑ a, ∑ b, (f a - f b) * (g a - g b) *
      (d.C a b * conj (d.C a x) * conj (d.C x b))‖ ≤ 4 * (A x * B x) := fun x => by
    have h := bsp_W_bound hsym hC1 hCC (fun a => conj (f a)) (fun a => conj (g a)) x
    have e : ∀ (h : Site l → ℂ) a, ‖conj (h a) - conj (h x)‖ = ‖h a - h x‖ := fun h a => by
      rw [← map_sub, Complex.norm_conj]
    simp only [e] at h
    refine le_trans (le_of_eq ?_) h
    rw [← Complex.norm_conj, map_sum]
    simp only [map_sum, map_mul, map_sub, Complex.conj_conj]
  have hI : ‖Complex.I / 2‖ = 1 / 2 := by
    rw [norm_div, Complex.norm_I, Complex.norm_two]
  set Bd : Site l → ℝ := fun x => 5 * (A x * B x) with hBd
  have hb := bsp_white_pair d hm hmass hwhite ((γ : ℂ) / 2)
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

/-- `|‖x‖² − ‖y‖²| ≤ ‖x − y‖(‖x‖ + ‖y‖)`. -/
private theorem bsp_sq_diff (x y : ℂ) : |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ ‖x - y‖ * (‖x‖ + ‖y‖) := by
  have e : ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) := by ring
  rw [e, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le x y)
    (add_nonneg (norm_nonneg x) (norm_nonneg y))

/-- Off the diagonal, `|ℛ_ab| ≤ γ(2|C_ab||Y_ab| + ∑_j |A₁(j)_ab|(|(A₀ + A₁)(j)_ab| + |A₀(j)_ab|))`
with `A₀ = N⁰`, `A₀ + A₁ = n_j C` and `Y = C𝒱C + s C + X` as in (5.13), (5.24). -/
private theorem bsp_Res_le {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) {a b : Site l} (hab : a ≠ b) :
    |stateRes' H0 E γ p a b| ≤ γ * (2 * ‖(stateData' H0 E γ p).C a b‖ *
      ‖((stateData' H0 E γ p).C * (stateData' H0 E γ p).Vc * (stateData' H0 E γ p).C) a b +
        ((((stateData' H0 E γ p).v a).im + ((stateData' H0 E γ p).v b).im) / 2 -
          (∑ i, (((stateData' H0 E γ p).u i a).im - ((stateData' H0 E γ p).u i b).im) ^ 2) /
            8 : ℝ) *
          (stateData' H0 E γ p).C a b +
        (∑ i, ((((stateData' H0 E γ p).u i a).im + ((stateData' H0 E γ p).u i b).im : ℝ) : ℂ) *
          (stateData' H0 E γ p).Nxi i a b) / 2‖ +
      ∑ j, ‖(stateData' H0 E γ p).Nxi j a b + ((((stateData' H0 E γ p).u j a).im +
          ((stateData' H0 E γ p).u j b).im) / 2 : ℝ) * (stateData' H0 E γ p).C a b -
          (stateData' H0 E γ p).N0 j a b‖ *
        (‖(stateData' H0 E γ p).Nxi j a b + ((((stateData' H0 E γ p).u j a).im +
          ((stateData' H0 E γ p).u j b).im) / 2 : ℝ) * (stateData' H0 E γ p).C a b‖ +
          ‖(stateData' H0 E γ p).N0 j a b‖)) := by
  rw [bsp_Res_off hH hγ hp hab]
  simp only [fun j => (C_response' hH hγ hp j a b).1, (C_response' hH hγ hp a a b).2]
  set d := stateData' H0 E γ p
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
    exact bsp_sq_diff _ _

/-- `√X √Y ≤ M √(ab) σ` from `X ≤ M a` and `Y ≤ M b σ²`. -/
private theorem bsp_sqrt_prod {X Y M a b σ : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hM : 0 ≤ M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hσ : 0 ≤ σ) (hXa : X ≤ M * a) (hYb : Y ≤ M * b * σ ^ 2) :
    Real.sqrt X * Real.sqrt Y ≤ M * Real.sqrt (a * b) * σ := by
  have h0 : 0 ≤ M * Real.sqrt (a * b) * σ := by positivity
  rw [← pow_le_pow_iff_left₀ (by positivity) h0 two_ne_zero, mul_pow, Real.sq_sqrt hX,
    Real.sq_sqrt hY, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg ha hb)]
  calc X * Y ≤ (M * a) * (M * b * σ ^ 2) := mul_le_mul hXa hYb hY (by positivity)
    _ = M ^ 2 * (a * b) * σ ^ 2 := by ring

/-- Cauchy–Schwarz for a double sum. -/
private theorem bsp_cs2 (α β : Site l → Site l → ℝ) :
    ∑ b, ∑ j, α b j * β b j ≤
      Real.sqrt (∑ b, ∑ j, α b j ^ 2) * Real.sqrt (∑ b, ∑ j, β b j ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ ×ˢ Finset.univ)
    (fun x : Site l × Site l => α x.1 x.2) (fun x => β x.1 x.2)
  simp only [Finset.sum_product] at h
  exact h

/-- The weighted row sum `∑_b W_b(2|C_ab||Y_ab| + ∑_j |A₁(j)_ab| n(j)_ab)` from the row bounds
of its factors. -/
private theorem bsp_row_core (W cC y : Site l → ℝ) (a1 nn : Site l → Site l → ℝ)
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
    (bsp_sqrt_prod (Finset.sum_nonneg fun b _ => sq_nonneg _)
      (Finset.sum_nonneg fun b _ => sq_nonneg _) hM hCn hKY hσ hC hy)
  have t2 := (bsp_cs2 (fun b j => W b * nn b j) a1).trans
    (bsp_sqrt_prod (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
      (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun j _ => sq_nonneg _) hM hK2 hK1 hσ h2 h1)
  rw [mul_comm K2] at t2
  nlinarith

/-- The row sums `∑_b R_ab^{2k}|X_ab|² = 𝔪c_a h_{a,k}(X)²`. -/
private theorem bsp_rowW_eq (d : RespData l) (hm : 0 < d.m) {a : Site l} (ha : 0 < d.mass a)
    (k : ℕ) (X : Matrix (Site l) (Site l) ℂ) :
    ∑ b, (1 + d.rho a b) ^ (2 * k) * ‖X a b‖ ^ 2 = d.m * d.mass a * d.rowW k X a := by
  rw [RespData.rowW, mul_div_cancel₀]
  exact (mul_pos hm ha).ne'

private theorem bsp_rowW_nonneg (d : RespData l) (hm : 0 < d.m) {a : Site l}
    (ha : 0 < d.mass a) (k : ℕ) (X : Matrix (Site l) (Site l) ℂ) : 0 ≤ d.rowW k X a := by
  rw [RespData.rowW]
  refine div_nonneg (Finset.sum_nonneg fun b _ => mul_nonneg (pow_nonneg ?_ _) (sq_nonneg _))
    (mul_pos hm ha).le
  have : 0 ≤ d.rho a b := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  linarith

/-- `‖∑_i t_i X_i‖² ≤ (∑_i t_i²)(∑_i ‖X_i‖²)` for real `t`. -/
private theorem bsp_rcs (t : Site l → ℝ) (X : Site l → ℂ) :
    ‖∑ i, (t i : ℂ) * X i‖ ^ 2 ≤ (∑ i, t i ^ 2) * ∑ i, ‖X i‖ ^ 2 := by
  have h := bsp_cs (fun i => (t i : ℂ)) X
  have h0 : 0 ≤ ‖∑ i, (t i : ℂ) * X i‖ := norm_nonneg _
  have h1 := pow_le_pow_left₀ h0 h 2
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h1
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h1

/-- The weighted row bound of the off-diagonal entry bound of `ℛ`, from (5.14), (5.18), (5.20):
`∑_b R_ab⁶ F_ab ≤ 𝔪c_a K σ` with `σ² = J/𝔪`. -/
private theorem bsp_row_bound (d : RespData l) (a : Site l) {Cn CL ε σ t1 : ℝ}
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
      rw [← bsp_rowW_eq d hm ha]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hW]
      ring
  have hrow0 : ∀ X : Matrix (Site l) (Site l) ℂ, ∑ b, ‖X a b‖ ^ 2 = M * d.rowW 0 X a :=
    fun X => by
      rw [← bsp_rowW_eq d hm ha]
      simp
  have h06 : ∀ X : Matrix (Site l) (Site l) ℂ, ∑ b, ‖X a b‖ ^ 2 ≤ M * d.rowW 6 X a := fun X => by
    rw [← hrow6]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [mul_pow]
    have : 1 ≤ W b ^ 2 := one_le_pow₀ (hW1 b)
    nlinarith [sq_nonneg ‖X a b‖]
  have hnn := bsp_rowW_nonneg d hm ha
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
  -- the four row bounds of `bsp_row_core`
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
      refine (bsp_norm3 _ _ _).trans ?_
      refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ?_) ?_) (by norm_num)
      · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have := hs b
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
      · rw [eX]
        exact (bsp_rcs _ _).trans (mul_le_mul_of_nonneg_right (hR b)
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
      have := bsp_norm2 (d.N1 j a b) ((((r j a + r j b) / 2 : ℝ) : ℂ) * d.C a b)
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
      have h := bsp_norm2 (d.Nxi j a b) ((((r j a + r j b) / 2 : ℝ) : ℂ) * d.C a b)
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
  have core := bsp_row_core W (fun b => ‖d.C a b‖) (fun b => ‖(d.C * d.Vc * d.C) a b +
        (((d.v a).im + (d.v b).im) / 2 - (∑ i, ((d.u i a).im - (d.u i b).im) ^ 2) / 8 : ℝ) *
          d.C a b +
        (∑ i, (((d.u i a).im + (d.u i b).im : ℝ) : ℂ) * d.Nxi i a b) / 2‖)
    (fun b j => ‖d.Nxi j a b + (((d.u j a).im + (d.u j b).im) / 2 : ℝ) * d.C a b -
      d.N0 j a b‖)
    (fun b j => ‖d.Nxi j a b + (((d.u j a).im + (d.u j b).im) / 2 : ℝ) * d.C a b‖ +
      ‖d.N0 j a b‖) hM0.le hσ hCn (by positivity) (by positivity) (by positivity) hC hY h1 h2
  exact core

/-- (5.22) for `H₀ + diag Z`: `ℛ`, `d𝒩` real symmetric and annihilating constants; row bound. -/
theorem resp_spatialEq' (q J Ac KV KI : ℝ) (hq : 0 ≤ q ∧ q < 1) (hJ : 1 ≤ J) (hA : 1 ≤ Ac) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∃ m₀ : ℝ, ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
      (E γ : ℝ) (p : (Site l → ℝ) × ℝ),
      RealSym H0 → 0 < γ → p ∈ rootDomain' H0 E γ → m₀ ≤ 1 / γ →
      RespGuard (stateData' H0 E γ p) q J Ac KV KI 40 →
      (∀ a b, stateRes' H0 E γ p a b = stateRes' H0 E γ p b a) ∧
      (∀ a, ∑ b, stateRes' H0 E γ p a b = 0) ∧
      (∀ j a b, stateDN' H0 E γ p j a b = stateDN' H0 E γ p j b a) ∧
      (∀ j a, ∑ b, stateDN' H0 E γ p j a b = 0) ∧
      ∀ a, ∑ b, (1 + (stateData' H0 E γ p).rho a b) ^ 6 * |stateRes' H0 E γ p a b| ≤
        Cs * Real.sqrt (J * γ) * (stateData' H0 E γ p).mass a := by
  obtain ⟨Cn, hCn, mn, hn⟩ := resp_noiseRows q J Ac KV KI hq hJ hA
  obtain ⟨CL, hCL, mL, hL⟩ := resp_localDrift q J Ac KV KI hq hJ hA
  have h1q : 0 < 1 - q := by linarith [hq.2]
  set ε := 1 / (1 - q) ^ 2 with hε
  have hε0 : 0 ≤ ε := by positivity
  set K := 2 * Real.sqrt (Cn * (3 * Cn * (1 + (CL + ε / 2) ^ 2 + ε))) +
    Real.sqrt (2 * Cn * (1 + ε) * (Cn * (6 + 4 * ε))) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨2 * K + 1, by positivity, max J (max mn mL), ?_⟩
  intro l _ H0 E γ p hH hγ hp hm₀ hguard
  obtain ⟨hm, hβ, hν, hG, -⟩ := bsp_data hH hγ hp
  have hmγ : (stateData' H0 E γ p).m = 1 / γ := rfl
  have hJm : J ≤ (stateData' H0 E γ p).m := (le_max_left _ _).trans hm₀
  have hmn : mn ≤ (stateData' H0 E γ p).m :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hm₀
  have hmL : mL ≤ (stateData' H0 E γ p).m :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hm₀
  obtain ⟨-, -, hrows, hN1⟩ :=
    hn l (respHam' H0 p.1) E _ (bsp_herm hH p.1) (bsp_real hH p.1) hβ hmn hν hG hguard
  obtain ⟨-, t1, t2, ht2, ht, hv, -⟩ :=
    hL l (respHam' H0 p.1) E _ (bsp_herm hH p.1) (bsp_real hH p.1) hβ hmL hν hG hguard
  have hgap : AnalyticGap (analyticQ (stateData' H0 E γ p).G (stateData' H0 E γ p).β) q := hguard.1
  obtain ⟨-, -, -, -, -, -, -, -, hdet, -⟩ :=
    resp_markov (bsp_herm hH p.1) (bsp_real hH p.1) _ hm hβ hν hG hq hgap
  obtain ⟨-, hmass, -, -, -, -, -, -, -, hr, -⟩ := bsp_setup hq hH hγ hp hgap hguard.2.1
  refine ⟨bsp_Res_symm H0 hH E γ p, bsp_Res_rowsum hH hγ hp, bsp_DN_symm H0 hH E γ p,
    bsp_DN_rowsum hH hγ hp, fun a => ?_⟩
  set d := stateData' H0 E γ p with hd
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
  have hrow := bsp_row_bound d a (Cn := Cn) (CL := CL) (ε := ε) (σ := σ) (t1 := t1) hm
    (hmass a) hCn.le hε0 hσ0 hσ1 (hrows a)
    (by rw [hσ2, ← hJγ, ← mul_div_assoc]; exact hN1 a)
    (fun j b => bsp_Nxi_split d hdet' j a b)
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
  have hWa : W a = 1 := by rw [hW]; dsimp only; rw [bsp_rho_self, add_zero, one_pow]
  have hF0 : ∀ b, 0 ≤ F b := fun b => by positivity
  have hoff : ∀ b ∈ Finset.univ.erase a, W b * |stateRes' H0 E γ p a b| ≤ W b * (γ * F b) :=
    fun b hb => mul_le_mul_of_nonneg_left (bsp_Res_le hH hγ hp (Finset.ne_of_mem_erase hb).symm)
      (by linarith [hW1 b])
  have hS : ∑ b ∈ Finset.univ.erase a, W b * |stateRes' H0 E γ p a b| ≤
      γ * (d.m * d.mass a * K * σ) := by
    calc _ ≤ ∑ b ∈ Finset.univ.erase a, W b * (γ * F b) := Finset.sum_le_sum hoff
      _ ≤ ∑ b, W b * (γ * F b) := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset _ _) fun b _ _ => mul_nonneg (by linarith [hW1 b])
            (mul_nonneg hγ.le (hF0 b))
      _ = γ * ∑ b, W b * F b := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
      _ ≤ γ * (d.m * d.mass a * K * σ) := mul_le_mul_of_nonneg_left hrow hγ.le
  have hdiag : |stateRes' H0 E γ p a a| ≤
      ∑ b ∈ Finset.univ.erase a, W b * |stateRes' H0 E γ p a b| := by
    have h0 := bsp_Res_rowsum hH hγ hp a
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h0
    have e : stateRes' H0 E γ p a a = -∑ b ∈ Finset.univ.erase a, stateRes' H0 E γ p a b := by
      linarith
    rw [e, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    nlinarith [hW1 b, abs_nonneg (stateRes' H0 E γ p a b)]
  have hγm : γ * d.m = 1 := by rw [hmγ]; field_simp
  have htot : ∑ b, W b * |stateRes' H0 E γ p a b| ≤ 2 * (K * σ * d.mass a) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hWa, one_mul]
    have e : γ * (d.m * d.mass a * K * σ) = K * σ * d.mass a := by
      calc _ = (γ * d.m) * (K * σ * d.mass a) := by ring
        _ = _ := by rw [hγm, one_mul]
    linarith
  have hpos : 0 ≤ σ * d.mass a := mul_nonneg hσ0 (hmass a).le
  calc ∑ b, (1 + d.rho a b) ^ 6 * |stateRes' H0 E γ p a b| ≤ 2 * (K * σ * d.mass a) := htot
    _ ≤ (2 * K + 1) * σ * d.mass a := by nlinarith

/-- (5.23) for `H₀ + diag Z`: bracket rates of `d𝒩` for one test and for two tests. -/
theorem resp_bracketRates' (q : ℝ) (hq : 0 ≤ q ∧ q < 1) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
      (E γ J Ac : ℝ) (p : (Site l → ℝ) × ℝ),
      RealSym H0 → 0 < γ → p ∈ rootDomain' H0 E γ →
      AnalyticGap (analyticQ (stateData' H0 E γ p).G (stateData' H0 E γ p).β) q →
      (stateData' H0 E γ p).J 0 ≤ J →
      (∀ x, wNorm 4 (stateData' H0 E γ p).mass ((stateData' H0 E γ p).C *ᵥ x) ≤
        Ac ^ 2 * wNorm (4 / 3) (stateData' H0 E γ p).mass x) →
      ∀ f g : Site l → ℂ,
      (∀ a, ∑ j, ‖∑ b, ((stateDN' H0 E γ p j a b / (stateData' H0 E γ p).mass a : ℝ) : ℂ) *
          f b‖ ^ 2 ≤
        Cq * γ * (Real.sqrt J * Ac ^ 2 + J) * (stateData' H0 E γ p).varAt f a) ∧
      ∑ j, ‖∑ a, ∑ b, f a * (stateDN' H0 E γ p j a b : ℂ) * g b‖ ^ 2 ≤
        Cq * γ * ∑ x, (stateData' H0 E γ p).mass x * (stateData' H0 E γ p).varAt f x *
          (stateData' H0 E γ p).varAt g x := by
  have h1q : 0 < 1 - q := by linarith [hq.2]
  refine ⟨30 / (1 - q) ^ 2, by positivity, ?_⟩
  intro l _ H0 E γ J Ac p hH hγ hp hgap hJ hA f g
  exact ⟨fun a => bsp_line1 hq hH hγ hp hgap hJ hA f a, bsp_line2 hq hH hγ hp hgap hJ f g⟩

/-- (5.26) for `H₀ + diag Z`: two smooth tests, with cell numbers `α_i`, `σ_i`. -/
theorem resp_smoothTests' (q J Ac KV KI : ℝ) (hq : 0 ≤ q ∧ q < 1) (hJ : 1 ≤ J) (hA : 1 ≤ Ac) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∃ m₀ : ℝ, ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
      (E γ : ℝ) (p : (Site l → ℝ) × ℝ),
      RealSym H0 → 0 < γ → p ∈ rootDomain' H0 E γ → m₀ ≤ 1 / γ →
      RespGuard (stateData' H0 E γ p) q J Ac KV KI 40 →
      ∀ (f g : Site l → ℝ) (α σ : ℕ × ℕ → ℝ), (∀ i, 0 ≤ α i) → (∀ i, 0 ≤ σ i) →
      (∀ a x, |f a - f x| ≤
        α (respCell ⌊(l : ℝ) * Real.sqrt (stateData' H0 E γ p).h⌋₊ x) *
          (1 + (stateData' H0 E γ p).rho a x) ^ 3) →
      (∀ a x, |g a - g x| ≤
        σ (respCell ⌊(l : ℝ) * Real.sqrt (stateData' H0 E γ p).h⌋₊ x) *
          (1 + (stateData' H0 E γ p).rho a x) ^ 3) →
      |∑ a, ∑ b, f a * stateRes' H0 E γ p a b * g b| ≤
        Cs * J ^ 2 * Ac ^ 2 * γ *
          Real.sqrt (∑ i ∈ Finset.univ.image
            (respCell (l := l) ⌊(l : ℝ) * Real.sqrt (stateData' H0 E γ p).h⌋₊), α i ^ 2) *
          Real.sqrt (∑ i ∈ Finset.univ.image
            (respCell (l := l) ⌊(l : ℝ) * Real.sqrt (stateData' H0 E γ p).h⌋₊), σ i ^ 2) := by
  obtain ⟨Cd, hCd, hdrift⟩ := resp_squareDrift q J Ac KV KI 4 hq hJ hA (by norm_num)
  have h1q : 0 < 1 - q := by linarith [hq.2]
  set Ω := J / (1 - q) ^ 2 with hΩdef
  set θ := Real.sqrt J * Ac ^ 2 with hθdef
  set Ktot := 10 * KI + 13 * Ω * KI + 4 * Real.sqrt Ω * Real.sqrt (θ * KI) +
    8 * Real.sqrt Ω * Ac ^ 2 * KI + 2 * Ω * Real.sqrt KI +
    8 * Real.sqrt Ω * Real.sqrt KI * Real.sqrt θ + 4 * Real.sqrt Ω * Real.sqrt θ with hKtot
  set Vb := 4 * Cd * J ^ (3 / 4 : ℝ) * Ac with hVb
  set Kc := 4 * KV + 4 * Real.sqrt (KV * (729 * (2 * (8 * 2 ^ 6 * 6 ^ 34 + 4 * 2 ^ 38 * 730)) *
    (KI * KV))) + 2 * Real.sqrt KV * Vb with hKc
  refine ⟨|Ktot * Kc| / 2 + 1, by positivity, 0, ?_⟩
  intro l _ H0 E γ p hH hγ hp _ hguard f g α σ hα hσ hf hg
  obtain ⟨hm, hβ, hν, hG, -⟩ := bsp_data hH hγ hp
  have hgap : AnalyticGap (analyticQ (stateData' H0 E γ p).G (stateData' H0 E γ p).β) q := hguard.1
  obtain ⟨-, hc, hsym, hC1, hCC, hCP, -, -, hJ0, -, -⟩ := bsp_setup hq hH hγ hp hgap hguard.2.1
  obtain ⟨-, -, hu', -⟩ := resp_white (bsp_herm hH p.1) (bsp_real hH p.1) _ hm hβ hν hG hq hgap
  have hsm := resp_smoothing (bsp_herm hH p.1) (bsp_real hH p.1) _ hm hβ hν hG hguard.2.1
    (by linarith) hguard.2.2.1
  set d := stateData' H0 E γ p with hd
  obtain ⟨-, hJd, hA4, hId, hvol, hLh⟩ := hguard
  have hI := bsp_I40 d hId
  have hKI : 0 ≤ KI := by
    obtain ⟨x⟩ : Nonempty (Site l) := inferInstance
    refine le_trans (Finset.sum_nonneg fun a _ => ?_) (hI x)
    exact mul_nonneg (mul_nonneg (hc a).le (div_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg hm.le (hc x).le) (hc a).le))) (pow_nonneg (by
        linarith [bsp_rho_nonneg d x a]) _)
  have hKV : 0 ≤ KV := by
    obtain ⟨x⟩ : Nonempty (Site l) := inferInstance
    have h1 := hvol x 1 le_rfl
    have h2 : d.mass x ≤ ∑ b, (if d.rho x b ≤ 1 then d.mass b else 0) := by
      have := Finset.single_le_sum (f := fun b => if d.rho x b ≤ 1 then d.mass b else 0)
        (fun b _ => by split_ifs; exacts [(hc b).le, le_rfl]) (Finset.mem_univ x)
      simpa [bsp_rho_self] using this
    nlinarith [hc x]
  have hh : 0 < d.h := div_pos hβ hm
  have hl : 1 ≤ (l : ℝ) * Real.sqrt d.h := by
    have h1 : 1 ≤ (l : ℝ) ^ 2 * d.h := by
      rw [div_le_iff₀ hh] at hLh
      linarith
    have h2 : ((l : ℝ) * Real.sqrt d.h) ^ 2 = (l : ℝ) ^ 2 * d.h := by
      rw [mul_pow, Real.sq_sqrt hh.le]
    have hX : 0 ≤ (l : ℝ) * Real.sqrt d.h := by positivity
    by_contra hcon
    push Not at hcon
    have : ((l : ℝ) * Real.sqrt d.h) ^ 2 < 1 := by nlinarith
    linarith
  have hu : ∀ a, ∑ j, ‖d.u j a‖ ^ 2 ≤ Ω / d.m := fun a => by
    refine (hu' a).trans ?_
    have hJa : ∑ b, d.mass b * d.D a b ^ 2 ≤ J := by
      refine le_trans ?_ hJd
      refine le_ciSup_of_le (Finite.bddAbove_range _) a (le_of_eq ?_)
      simp
    rw [hΩdef, div_div, mul_comm d.m]
    exact div_le_div_of_nonneg_right hJa (by positivity)
  have hθ : 0 ≤ θ := by positivity
  have hΩ : 0 ≤ Ω := by positivity
  set k := ⌊(l : ℝ) * Real.sqrt d.h⌋₊ with hk
  -- the integrand
  set M : Site l → ℝ := fun y => d.mass y * (α (respCell k y) * σ (respCell k y)) +
      Real.sqrt (d.m * d.mass y) *
      (Real.sqrt (∑ a, ‖((f a - f y : ℝ) : ℂ) *
          ∑ b, conj (d.C a b) * (((g b - g y : ℝ) : ℂ) * d.C b y)‖ ^ 2) +
        Real.sqrt (∑ a, ‖((g a - g y : ℝ) : ℂ) *
          ∑ b, conj (d.C a b) * (((f b - f y : ℝ) : ℂ) * d.C b y)‖ ^ 2)) / d.m +
      d.m * d.mass y * ‖d.v y‖ * (α (respCell k y) * σ (respCell k y)) with hMdef
  have hcore := bsp_core d hm hc hsym hC1 hCC hCP hI hKI hΩ hu hθ hsm f g
    (fun y => α (respCell k y)) (fun y => σ (respCell k y)) (fun x => hα _) (fun x => hσ _)
    hf hg M fun y => le_refl _
  have hform := bsp_form hH hγ hp d hd.symm f g
  -- the cells
  set S := Finset.univ.image (respCell (l := l) k) with hS
  have hVb0 : 0 ≤ Vb := by positivity
  have hsh : 0 < Real.sqrt d.h := Real.sqrt_pos.mpr hh
  have hcell : ∀ i ∈ S, ∑ y ∈ Finset.univ.filter (fun y : Site l => respCell k y = i), M y ≤
      Kc * (α i * σ i) := by
    intro i hi
    obtain ⟨o, -, hoi⟩ := Finset.mem_image.mp hi
    set I := Finset.univ.filter (fun y : Site l => respCell k y = i) with hIdef
    have ho : o ∈ I := by simp [hIdef, hoi]
    have hIo : ∀ y ∈ I, d.rho y o ≤ 2 := fun y hy => by
      have : respCell k y = i := (Finset.mem_filter.mp hy).2
      exact bsp_cell_rho d hl y o (by rw [← hk, this, hoi])
    have g8 : RespGuard d q J Ac KV KI 8 :=
      ⟨hgap, hJd, hA4, (bsp_I8 d hc hm).trans hId, hvol, hLh⟩
    have hR : (4 : ℝ) ≤ 4 / Real.sqrt d.h * Real.sqrt d.h := by
      rw [div_mul_cancel₀ _ hsh.ne']
    have hdr := hdrift l (respHam' H0 p.1) E d (bsp_herm hH p.1) (bsp_real hH p.1) hβ hm hν hG g8 o
      (4 / Real.sqrt d.h) hR
    have e : Cd * Real.sqrt d.h * (4 / Real.sqrt d.h) * J ^ (3 / 4 : ℝ) * Ac / d.m = Vb / d.m := by
      rw [hVb]
      field_simp
    rw [e] at hdr
    have hv : ∑ y ∈ I, d.mass y * ‖d.v y‖ ^ 2 ≤ (Vb / d.m) ^ 2 := by
      refine le_trans ?_ hdr
      calc ∑ y ∈ I, d.mass y * ‖d.v y‖ ^ 2 = ∑ y ∈ I, (if (torusDist o y : ℝ) ≤
            4 / Real.sqrt d.h / 2 then d.mass y * ‖d.v y‖ ^ 2 else 0) :=
            Finset.sum_congr rfl fun y hy => by
              have h1 : d.rho o y ≤ 2 := by rw [bsp_rho_comm]; exact hIo y hy
              have h2 : (torusDist o y : ℝ) ≤ 4 / Real.sqrt d.h / 2 := by
                rw [div_div, le_div_iff₀ (by positivity)]
                simp only [RespData.rho] at h1
                linarith
              simp only [h2, ite_true]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun y _ _ => by
              split_ifs
              · exact mul_nonneg (hc y).le (sq_nonneg _)
              · exact le_rfl
    have h := bsp_cellsum d hCP hsym hm hc hI hKI hKV hvol hC1 I o ho hIo f g
      (fun y => α (respCell k y)) (fun y => σ (respCell k y)) (hα i) (hσ i)
      (fun y hy => by rw [(Finset.mem_filter.mp hy).2]) (fun y hy => by
        rw [(Finset.mem_filter.mp hy).2]) hf hg hVb0 hv
    exact h
  have hsumM : ∑ y, M y ≤ Kc * (Real.sqrt (∑ i ∈ S, α i ^ 2) * Real.sqrt (∑ i ∈ S, σ i ^ 2)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S) (g := respCell k)
      (fun y _ => Finset.mem_image_of_mem _ (Finset.mem_univ y)) M]
    refine (Finset.sum_le_sum hcell).trans ?_
    rw [← Finset.mul_sum]
    have hKc : 0 ≤ Kc := by positivity
    exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hKc
  -- the bound
  have hKtot : 0 ≤ Ktot := by positivity
  have hKc : 0 ≤ Kc := by positivity
  set P := Real.sqrt (∑ i ∈ S, α i ^ 2) * Real.sqrt (∑ i ∈ S, σ i ^ 2) with hP
  have hP0 : 0 ≤ P := by positivity
  rw [hform, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < γ / 2)]
  have h1 := (Complex.abs_re_le_norm _).trans (hcore.trans
    (mul_le_mul_of_nonneg_left hsumM hKtot))
  have hJA : 1 ≤ J ^ 2 * Ac ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hJ) (one_le_pow₀ hA)
  have habs : Ktot * Kc ≤ |Ktot * Kc| := le_abs_self _
  calc γ / 2 * |_| ≤ γ / 2 * (Ktot * (Kc * P)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ (|Ktot * Kc| / 2 + 1) * J ^ 2 * Ac ^ 2 * γ * P := by
      have hγP : 0 ≤ γ * P := mul_nonneg hγ.le hP0
      have e1 : γ / 2 * (Ktot * (Kc * P)) ≤ (|Ktot * Kc| / 2 + 1) * γ * P := by
        calc γ / 2 * (Ktot * (Kc * P)) = Ktot * Kc / 2 * (γ * P) := by ring
          _ ≤ (|Ktot * Kc| / 2 + 1) * (γ * P) :=
            mul_le_mul_of_nonneg_right (by linarith) hγP
          _ = (|Ktot * Kc| / 2 + 1) * γ * P := by ring
      have e2 : (|Ktot * Kc| / 2 + 1) * γ * P ≤ (|Ktot * Kc| / 2 + 1) * γ * P * (J ^ 2 * Ac ^ 2) :=
        le_mul_of_one_le_right (by positivity) hJA
      linarith
    _ = _ := by rw [hP]; ring


end Anderson2D.Flow
