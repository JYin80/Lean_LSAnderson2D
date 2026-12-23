module

public import Anderson2D.Evol.ComparisonClaim
public import Anderson2D.Evol.ComparisonNode
public import Anderson2D.Evol.Inverse
public import Anderson2D.Grid.Scalar
public import Anderson2D.Free.Central
public import Anderson2D.Free.Plane
public import Anderson2D.Free.Moments

/-!
# The fourth test of the high ratio

The fourth-moment ratio `X` of a column of the Green function with a barrier `B(s)`, and its
drift and noise bounds (13.17) at a branch without gap.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-- The fourth-moment ratio `X = (βK/(By_x²))∑_j|G_jx|⁴` of §13.3 with barrier `B(s)`. -/
def fourthX (E γ Y : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (B : ℝ → ℝ) (x : Site l)
    (p : (Site l → ℝ) × ℝ) : ℝ :=
  let d := branchCl E γ Y ν p
  d.β * d.m / (B p.2 * d.y x ^ 2) * ∑ j, ‖d.G j x‖ ^ 4

open Filter Topology

/-! ### Calculus of the noise coefficient and the generator -/

/-- `n_j F` and `𝓛F` depend only on the germ of `F` at the state. -/
private theorem fo_congr {γ : ℝ} {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (h : F =ᶠ[𝓝 p] G) :
    gen γ F p = gen γ G p ∧ ∀ j, noiseCoef γ F p j = noiseCoef γ G p j := by
  have tZ : Tendsto (fun Z : Site l → ℝ => (Z, p.2)) (𝓝 p.1) (𝓝 p) := by
    have h1 := (continuous_id.prodMk continuous_const :
      Continuous fun Z : Site l → ℝ => (Z, p.2)).tendsto p.1
    simpa using h1
  have ts : Tendsto (fun s : ℝ => (p.1, s)) (𝓝 p.2) (𝓝 p) := by
    have h1 := (continuous_const.prodMk continuous_id :
      Continuous fun s : ℝ => (p.1, s)).tendsto p.2
    simpa using h1
  have hZ : (fun Z => F (Z, p.2)) =ᶠ[𝓝 p.1] fun Z => G (Z, p.2) := h.comp_tendsto tZ
  have hs : (fun s => F (p.1, s)) =ᶠ[𝓝 p.2] fun s => G (p.1, s) := h.comp_tendsto ts
  refine ⟨?_, fun j => ?_⟩
  · simp only [gen, hs.deriv_eq, (hZ.iteratedFDeriv ℝ 2).eq_of_nhds]
  · simp only [noiseCoef, hZ.fderiv_eq]

/-- A smooth function of the state is smooth in `Z` at fixed `s` and differentiable in `s`. -/
private theorem fo_slices {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) :
    ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 ∧ DifferentiableAt ℝ (fun s => F (p.1, s)) p.2 :=
  ⟨hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const),
    (hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)⟩

/-- `n_j` and `𝓛` commute with a real-linear map `L : ℂ → ℂ`. -/
private theorem fo_clm {γ : ℝ} (L : ℂ →L[ℝ] ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    gen γ (fun p' => L (F p')) p = L (gen γ F p) ∧
      ∀ j, noiseCoef γ (fun p' => L (F p')) p j = L (noiseCoef γ F p j) := by
  obtain ⟨hZ, hs⟩ := fo_slices hF
  have hR : ∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = (r : ℂ) * L z := fun r z => by
    rw [← Complex.real_smul, L.map_smul, Complex.real_smul]
  have e1 : deriv (fun s => L (F (p.1, s))) p.2 = L (deriv (fun s => F (p.1, s)) p.2) :=
    (L.hasFDerivAt.comp_hasDerivAt p.2 hs.hasDerivAt).deriv
  have e2 : ∀ j : Site l, iteratedFDeriv ℝ 2 (fun Z => L (F (Z, p.2))) p.1
      (fun _ => Pi.single j 1) =
      L (iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 (fun _ => Pi.single j 1)) := fun j => by
    have h := L.iteratedFDeriv_comp_left hZ (i := 2) le_rfl
    rw [show (fun Z => L (F (Z, p.2))) = L ∘ fun Z => F (Z, p.2) from rfl, h]
    simp
  have e3 : ∀ j : Site l, fderiv ℝ (fun Z => L (F (Z, p.2))) p.1 (Pi.single j 1) =
      L (fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single j 1)) := fun j => by
    rw [show (fun Z => L (F (Z, p.2))) = L ∘ fun Z => F (Z, p.2) from rfl,
      fderiv_comp _ L.differentiableAt (hZ.differentiableAt (by norm_num))]
    simp
  refine ⟨?_, fun j => ?_⟩
  · simp only [gen, e1, e2, map_add, hR, map_sum]
  · simp only [noiseCoef, e3, hR]

/-- `n_j` and `𝓛` of a finite sum. -/
private theorem fo_sum {γ : ℝ} {ι : Type*} (s : Finset ι) {F : ι → (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ∀ i ∈ s, ContDiffAt ℝ 2 (F i) p) :
    gen γ (fun p' => ∑ i ∈ s, F i p') p = ∑ i ∈ s, gen γ (F i) p ∧
      ∀ j, noiseCoef γ (fun p' => ∑ i ∈ s, F i p') p j = ∑ i ∈ s, noiseCoef γ (F i) p j := by
  have hZ := fun i hi => (fo_slices (hF i hi)).1
  have hs := fun i hi => (fo_slices (hF i hi)).2
  have e1 : deriv (fun t => ∑ i ∈ s, F i (p.1, t)) p.2 =
      ∑ i ∈ s, deriv (fun t => F i (p.1, t)) p.2 := deriv_fun_sum hs
  have e2 : ∀ j : Site l, iteratedFDeriv ℝ 2 (fun Z => ∑ i ∈ s, F i (Z, p.2)) p.1
      (fun _ => Pi.single j 1) =
      ∑ i ∈ s, iteratedFDeriv ℝ 2 (fun Z => F i (Z, p.2)) p.1 (fun _ => Pi.single j 1) :=
    fun j => by
      rw [iteratedFDeriv_fun_sum_apply hZ]
      simp
  have e3 : ∀ j : Site l, fderiv ℝ (fun Z => ∑ i ∈ s, F i (Z, p.2)) p.1 (Pi.single j 1) =
      ∑ i ∈ s, fderiv ℝ (fun Z => F i (Z, p.2)) p.1 (Pi.single j 1) := fun j => by
    rw [fderiv_fun_sum fun i hi => (hZ i hi).differentiableAt (by norm_num)]
    simp
  refine ⟨?_, fun j => ?_⟩
  · simp only [gen, e1, e2]
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  · simp only [noiseCoef, e3, Finset.mul_sum]

/-- `n_j` and `𝓛` of a constant vanish. -/
private theorem fo_const {γ : ℝ} (c : ℂ) (p : (Site l → ℝ) × ℝ) :
    gen γ (fun _ => c) p = 0 ∧ ∀ j, noiseCoef γ (fun _ => c) p j = 0 := by
  refine ⟨?_, fun j => ?_⟩
  · simp [gen, iteratedFDeriv_const_of_ne two_ne_zero]
  · simp [noiseCoef]

/-- `n_j` and `𝓛` of `b(s)F` for a function `b` of the time alone. -/
private theorem fo_time {γ : ℝ} {b : ℝ → ℝ} {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} {b' : ℝ} (hb : HasDerivAt b b' p.2) (hF : ContDiffAt ℝ 2 F p) :
    gen γ (fun p' => (b p'.2 : ℂ) * F p') p = (b p.2 : ℂ) * gen γ F p + (b' : ℂ) * F p ∧
      ∀ j, noiseCoef γ (fun p' => (b p'.2 : ℂ) * F p') p j = (b p.2 : ℂ) * noiseCoef γ F p j := by
  obtain ⟨hZ, hs⟩ := fo_slices hF
  have e0 : (fun Z => (b (Z, p.2).2 : ℂ) * F (Z, p.2)) = fun Z => b p.2 • F (Z, p.2) := by
    funext Z
    rw [Complex.real_smul]
  have e1 : deriv (fun t => (b (p.1, t).2 : ℂ) * F (p.1, t)) p.2 =
      (b' : ℂ) * F p + (b p.2 : ℂ) * deriv (fun t => F (p.1, t)) p.2 :=
    (hb.ofReal_comp.mul hs.hasDerivAt).deriv
  have e2 : ∀ j : Site l, iteratedFDeriv ℝ 2 (fun Z => (b (Z, p.2).2 : ℂ) * F (Z, p.2)) p.1
      (fun _ => Pi.single j 1) =
      (b p.2 : ℂ) * iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 (fun _ => Pi.single j 1) :=
    fun j => by
      rw [e0, iteratedFDeriv_const_smul_apply' hZ]
      simp [Complex.real_smul]
  have e3 : ∀ j : Site l, fderiv ℝ (fun Z => (b (Z, p.2).2 : ℂ) * F (Z, p.2)) p.1
      (Pi.single j 1) = (b p.2 : ℂ) * fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single j 1) :=
    fun j => by
      rw [e0, fderiv_fun_const_smul (hZ.differentiableAt (by norm_num))]
      simp [Complex.real_smul]
  refine ⟨?_, fun j => ?_⟩
  · simp only [gen, e1, e2]
    rw [← Finset.mul_sum]
    ring
  · simp only [noiseCoef, e3]
    ring

/-- The product rule of `n_j` and `𝓛` for functions with real values at the state. -/
private theorem fo_mul {γ : ℝ} (hγ : 0 < γ) {F G : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p)
    {f g lf lg : ℝ} {nf ng : Site l → ℝ} (hf : F p = f) (hg : G p = g)
    (hnf : ∀ i, noiseCoef γ F p i = nf i) (hng : ∀ i, noiseCoef γ G p i = ng i)
    (hlf : gen γ F p = lf) (hlg : gen γ G p = lg) :
    (∀ i, noiseCoef γ (fun p' => F p' * G p') p i = ((nf i * g + f * ng i : ℝ) : ℂ)) ∧
      gen γ (fun p' => F p' * G p') p = ((lf * g + f * lg + ∑ i, nf i * ng i : ℝ) : ℂ) := by
  obtain ⟨hn, hl⟩ := gen_prod_rule hγ hF hG
  refine ⟨fun i => ?_, ?_⟩
  · rw [hn i, hnf, hng, hf, hg]
    push_cast
    ring
  · rw [hl, hlf, hlg, hf, hg]
    simp only [hnf, hng]
    push_cast
    ring

/-! ### The resolvent, the root and `C` along a branch -/

/-- The pencil of a state is the hopping part plus a diagonal. -/
private theorem fo_pencil (Z : Site l → ℝ) (E β : ℝ) (ν : Site l → ℂ) :
    fieldPencil (respHam Z) E β ν = (hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((Z x : ℝ) : ℂ) - (β : ℂ) * ν x) := by
  ext x z
  by_cases h : x = z
  · subst h
    simp [fieldPencil, respHam]
    ring
  · simp [fieldPencil, respHam, h, one_apply_ne h]

section InverseSmooth

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The entries of the resolvent of a branch are `C²` at a state of `U`. -/
private theorem fo_G_smooth {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) (hp : p ∈ U) (a b : Site l) :
    ContDiffAt ℝ 2 (fun p' => (branchData (1 / γ) E γ ν p').G a b) p := by
  set D : (Site l → ℂ) →L[ℝ] Matrix (Site l) (Site l) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Site l) ℝ ℂ)
  set A := hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)
  set w : (Site l → ℝ) × ℝ → Site l → ℂ := fun p' x => ((p'.1 x : ℝ) : ℂ) -
    (remVar γ p'.2 : ℂ) * ν p' x with hw
  have hν' : ContDiffAt ℝ 2 ν p := (hν.2.1.contDiffAt (hν.1.mem_nhds hp)).of_le (by norm_num)
  have hwc : ContDiffAt ℝ 2 w p := by
    refine contDiffAt_pi' fun x => ?_
    have h0 : ContDiff ℝ 2 (fun p' : (Site l → ℝ) × ℝ => p'.1 x) := by fun_prop
    have h1 : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((p'.1 x : ℝ) : ℂ)) p :=
      (Complex.ofRealCLM.contDiff.comp h0).contDiffAt
    have h2 : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p :=
      (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))).contDiffAt
    exact h1.sub (h2.mul (contDiffAt_pi.1 hν' x))
  have hK : ContDiffAt ℝ 2 (fun p' => A + D (w p')) p :=
    contDiffAt_const.add (D.contDiff.contDiffAt.comp p hwc)
  have hdet : IsUnit (A + diagonal (w p)).det := by
    have h := (hν.2.2 p hp).1
    rwa [fo_pencil] at h
  have hU : IsUnit (A + D (w p)) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  have hinv : ContDiffAt ℝ 2 Ring.inverse (A + D (w p)) := by
    have h := contDiffAt_ringInverse ℝ (n := 2) hU.unit
    rwa [hU.unit_spec] at h
  have hc :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)).contDiff.contDiffAt.comp
      p (hinv.comp p hK)
  have hfun : (fun p' => (branchData (1 / γ) E γ ν p').G a b) =
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)) ∘
        (Ring.inverse ∘ fun p' => A + D (w p')) := by
    funext p'
    change (fieldPencil (respHam p'.1) E (remVar γ p'.2) (ν p'))⁻¹ a b = _
    rw [fo_pencil]
    simp [D, w, A, nonsing_inv_eq_ringInverse]
  rw [hfun]
  exact hc

end InverseSmooth

/-- The entries of a branch are `C²` at a state of `U`. -/
private theorem fo_nu_smooth {E γ : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (x : Site l) : ContDiffAt ℝ 2 (fun p' => ν p' x) p :=
  (contDiffAt_pi.1 (hν.2.1.contDiffAt (hν.1.mem_nhds hp)) x).of_le (by norm_num)

/-- `y_a = Im ν_a` is `C²` and positive at a state of `U`. -/
private theorem fo_y_smooth {E γ : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (x : Site l) : ContDiffAt ℝ 2 (fun p' => (ν p' x).im) p ∧ 0 < (ν p x).im :=
  ⟨Complex.imCLM.contDiff.contDiffAt.comp p (fo_nu_smooth hν hp x), (hν.2.2 p hp).2.2 x⟩

/-- The entries of `C = β[√y]G[√y]` of a branch are `C²` at a state of `U`. -/
private theorem fo_C_smooth {E γ : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (a b : Site l) : ContDiffAt ℝ 2 (fun p' => (branchData (1 / γ) E γ ν p').C a b) p := by
  have hB : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p :=
    (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))).contDiffAt
  have hS : ∀ x, ContDiffAt ℝ 2 (fun p' => ((Real.sqrt (ν p' x).im : ℝ) : ℂ)) p := fun x =>
    Complex.ofRealCLM.contDiff.contDiffAt.comp p
      ((fo_y_smooth hν hp x).1.sqrt (fo_y_smooth hν hp x).2.ne')
  exact ((hB.mul (hS a)).mul (fo_G_smooth hν hp a b)).mul (hS b)

/-- The noise and drift of `y_a = Im ν_a` along a branch: `y_a Im u_a(i)` and `y_a Im v_a`. -/
private theorem fo_y {E γ : ℝ} (hγ : 0 < γ) {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (hinv : IsUnit (1 - (branchData (1 / γ) E γ ν p).Qd).det) (a : Site l) :
    (∀ i, noiseCoef γ (fun p' => (((ν p' a).im : ℝ) : ℂ)) p i =
      (((branchData (1 / γ) E γ ν p).y a * ((branchData (1 / γ) E γ ν p).u i a).im : ℝ) : ℂ)) ∧
    gen γ (fun p' => (((ν p' a).im : ℝ) : ℂ)) p =
      (((branchData (1 / γ) E γ ν p).y a * ((branchData (1 / γ) E γ ν p).v a).im : ℝ) : ℂ) := by
  set L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.imCLM with hL
  have hLa : ∀ z : ℂ, L z = ((z.im : ℝ) : ℂ) := fun z => rfl
  obtain ⟨hg, hn⟩ := fo_clm (γ := γ) L (fo_nu_smooth hν hp a)
  have hr := fun i => branch_response hγ hν hp hinv i a a
  refine ⟨fun i => ?_, ?_⟩
  · have h := hn i
    simp only [hLa] at h
    rw [h, (hr i).1, Complex.im_ofReal_mul]
  · simp only [hLa] at hg
    rw [hg, (hr a).2.1, Complex.im_ofReal_mul]

/-- The noise and drift of `r_a = 1/y_a` along a branch: `−Im u_a(i)·r_a` and
`r_a(−Im v_a + ∑_i (Im u_a(i))²)`. -/
private theorem fo_r {E γ : ℝ} (hγ : 0 < γ) {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (hinv : IsUnit (1 - (branchData (1 / γ) E γ ν p).Qd).det) (a : Site l) :
    ContDiffAt ℝ 2 (fun p' => (((ν p' a).im⁻¹ : ℝ) : ℂ)) p ∧
    (∀ i, noiseCoef γ (fun p' => (((ν p' a).im⁻¹ : ℝ) : ℂ)) p i =
      ((-(((branchData (1 / γ) E γ ν p).u i a).im * (ν p a).im⁻¹) : ℝ) : ℂ)) ∧
    gen γ (fun p' => (((ν p' a).im⁻¹ : ℝ) : ℂ)) p =
      (((ν p a).im⁻¹ * (-((branchData (1 / γ) E γ ν p).v a).im +
        ∑ i, (((branchData (1 / γ) E γ ν p).u i a).im) ^ 2) : ℝ) : ℂ) := by
  obtain ⟨hys, hy0⟩ := fo_y_smooth hν hp a
  have hY : ContDiffAt ℝ 2 (fun p' => (((ν p' a).im : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p hys
  have hR : ContDiffAt ℝ 2 (fun p' => (((ν p' a).im⁻¹ : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p (hys.inv hy0.ne')
  obtain ⟨hn, hl⟩ := gen_prod_rule hγ hY hR
  have he : (fun p' => (((ν p' a).im : ℝ) : ℂ) * (((ν p' a).im⁻¹ : ℝ) : ℂ)) =ᶠ[𝓝 p]
      fun _ => (1 : ℂ) := by
    filter_upwards [hν.1.mem_nhds hp] with p' hp'
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ ((hν.2.2 p' hp').2.2 a).ne', Complex.ofReal_one]
  obtain ⟨hcg, hcn⟩ := fo_congr (γ := γ) he
  obtain ⟨hyn, hyg⟩ := fo_y hγ hν hp hinv a
  obtain ⟨h0g, h0n⟩ := fo_const (γ := γ) (1 : ℂ) p
  have hyd : (branchData (1 / γ) E γ ν p).y a = (ν p a).im := rfl
  have hyc : ((ν p a).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
  set ri : ℂ := (((ν p a).im⁻¹ : ℝ) : ℂ) with hri
  have hyr : ((ν p a).im : ℂ) * ri = 1 := by
    rw [hri, ← Complex.ofReal_mul, mul_inv_cancel₀ hy0.ne', Complex.ofReal_one]
  have hN : ∀ i, noiseCoef γ (fun p' => (((ν p' a).im⁻¹ : ℝ) : ℂ)) p i =
      ((-(((branchData (1 / γ) E γ ν p).u i a).im * (ν p a).im⁻¹) : ℝ) : ℂ) := fun i => by
    have h := (hn i).symm.trans ((hcn i).trans (h0n i))
    rw [hyn i, hyd, Complex.ofReal_mul] at h
    apply mul_left_cancel₀ hyc
    rw [Complex.ofReal_neg, Complex.ofReal_mul, ← hri]
    linear_combination h
  refine ⟨hR, hN, ?_⟩
  have h := hl.symm.trans (hcg.trans h0g)
  simp only [hyn, hyg, hN, hyd, Complex.ofReal_mul, Complex.ofReal_neg, ← hri] at h
  have hs : ∑ i, ((ν p a).im : ℂ) * (((branchData (1 / γ) E γ ν p).u i a).im : ℂ) *
      -((((branchData (1 / γ) E γ ν p).u i a).im : ℂ) * ri) =
      -(((ν p a).im : ℂ) * ri) * ∑ i, (((branchData (1 / γ) E γ ν p).u i a).im : ℂ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  apply mul_left_cancel₀ hyc
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_sum,
    Complex.ofReal_pow, ← hri]
  linear_combination h - hs

/-! ### The squared modulus of an entry of `C` -/

/-- `|z|² = (Re z)² + (Im z)²`. -/
private theorem fo_nsq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- `|N + s c|² = |N|² + 2s Re(c̄N) + s²|c|²`. -/
private theorem fo_sq (c N : ℂ) (s : ℝ) :
    (N + (s : ℂ) * c) * (starRingEnd ℂ) (N + (s : ℂ) * c) =
      ((‖N‖ ^ 2 + 2 * s * ((starRingEnd ℂ) c * N).re + s ^ 2 * ‖c‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext <;> simp only [Complex.ofReal_re, Complex.ofReal_im] <;>
    simp [Complex.mul_re, Complex.mul_im, fo_nsq] <;> ring

/-- The algebra of `𝓛|c|²` from the noise `N + (t/2)c` and the drift
`−c + W + σc + ∑ tN/2` of `c`. -/
private theorem fo_alg {ι : Type*} [Fintype ι] (c W : ℂ) (σ : ℝ) (N : ι → ℂ) (t : ι → ℝ) :
    (-c + W + (σ : ℂ) * c + (∑ i, (t i : ℂ) * N i) / 2) * (starRingEnd ℂ) c +
      c * (starRingEnd ℂ) (-c + W + (σ : ℂ) * c + (∑ i, (t i : ℂ) * N i) / 2) +
      ∑ i, (N i + ((t i / 2 : ℝ) : ℂ) * c) * (starRingEnd ℂ) (N i + ((t i / 2 : ℝ) : ℂ) * c) =
      ((2 * (-‖c‖ ^ 2 + ((starRingEnd ℂ) c * W).re + σ * ‖c‖ ^ 2) +
        ∑ i, (‖N i‖ ^ 2 + 2 * t i * ((starRingEnd ℂ) c * N i).re + t i ^ 2 / 4 * ‖c‖ ^ 2) :
          ℝ) : ℂ) := by
  have e1 : (-c + W + (σ : ℂ) * c + (∑ i, (t i : ℂ) * N i) / 2) * (starRingEnd ℂ) c +
      c * (starRingEnd ℂ) (-c + W + (σ : ℂ) * c + (∑ i, (t i : ℂ) * N i) / 2) +
      ∑ i, (N i + ((t i / 2 : ℝ) : ℂ) * c) * (starRingEnd ℂ) (N i + ((t i / 2 : ℝ) : ℂ) * c) =
      ((-c + W + (σ : ℂ) * c) * (starRingEnd ℂ) c +
        c * (starRingEnd ℂ) (-c + W + (σ : ℂ) * c)) +
      ∑ i, (((t i : ℂ) * N i / 2) * (starRingEnd ℂ) c + c * (starRingEnd ℂ) ((t i : ℂ) * N i / 2) +
        (N i + ((t i / 2 : ℝ) : ℂ) * c) * (starRingEnd ℂ) (N i + ((t i / 2 : ℝ) : ℂ) * c)) := by
    have hS : (∑ i, (t i : ℂ) * N i) / 2 * (starRingEnd ℂ) c +
        c * (starRingEnd ℂ) ((∑ i, (t i : ℂ) * N i) / 2) =
        ∑ i, (((t i : ℂ) * N i / 2) * (starRingEnd ℂ) c +
          c * (starRingEnd ℂ) ((t i : ℂ) * N i / 2)) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum, ← map_sum,
        ← Finset.sum_div]
    rw [Finset.sum_add_distrib, ← hS, map_add, map_add]
    ring
  rw [e1, Complex.ofReal_add, Complex.ofReal_sum]
  congr 1
  · apply Complex.ext <;> simp only [Complex.ofReal_re, Complex.ofReal_im] <;>
      simp [Complex.mul_re, Complex.mul_im, fo_nsq] <;> ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [fo_sq c (N i) (t i / 2)]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im] <;>
      simp [Complex.mul_re, Complex.mul_im, fo_nsq, map_ofNat] <;>
      ring

/-- The noise and drift of `P = |C_jx|²` along a branch, from (13.2). -/
private theorem fo_P {E γ : ℝ} (hγ : 0 < γ) {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (hinv : IsUnit (1 - (branchData (1 / γ) E γ ν p).Qd).det) (j x : Site l) :
    let d := branchData (1 / γ) E γ ν p
    ContDiffAt ℝ 2 (fun p' => (branchData (1 / γ) E γ ν p').C j x *
      (starRingEnd ℂ) ((branchData (1 / γ) E γ ν p').C j x)) p ∧
    (∀ i, noiseCoef γ (fun p' => (branchData (1 / γ) E γ ν p').C j x *
      (starRingEnd ℂ) ((branchData (1 / γ) E γ ν p').C j x)) p i =
      ((2 * ((starRingEnd ℂ) (d.C j x) * d.Nxi i j x).re +
        ((d.u i j).im + (d.u i x).im) * ‖d.C j x‖ ^ 2 : ℝ) : ℂ)) ∧
    gen γ (fun p' => (branchData (1 / γ) E γ ν p').C j x *
      (starRingEnd ℂ) ((branchData (1 / γ) E γ ν p').C j x)) p =
      ((2 * (-‖d.C j x‖ ^ 2 + ((starRingEnd ℂ) (d.C j x) * (d.C * d.Vc * d.C) j x).re +
          (((d.v j).im + (d.v x).im) / 2 - (∑ i, ((d.u i j).im - (d.u i x).im) ^ 2) / 8) *
            ‖d.C j x‖ ^ 2) +
        ∑ i, (‖d.Nxi i j x‖ ^ 2 + 2 * ((d.u i j).im + (d.u i x).im) *
          ((starRingEnd ℂ) (d.C j x) * d.Nxi i j x).re +
          ((d.u i j).im + (d.u i x).im) ^ 2 / 4 * ‖d.C j x‖ ^ 2) : ℝ) : ℂ) := by
  intro d
  have hC := fo_C_smooth (γ := γ) hν hp j x
  set L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap with hL
  have hLa : ∀ z : ℂ, L z = (starRingEnd ℂ) z := fun z => rfl
  have hCc : ContDiffAt ℝ 2 (fun p' => (starRingEnd ℂ) ((branchData (1 / γ) E γ ν p').C j x)) p :=
    L.contDiff.contDiffAt.comp p hC
  obtain ⟨hcg, hcn⟩ := fo_clm (γ := γ) L hC
  simp only [hLa] at hcg hcn
  obtain ⟨hn, hl⟩ := gen_prod_rule hγ hC hCc
  have hr := fun i => branch_response hγ hν hp hinv i j x
  refine ⟨hC.mul hCc, fun i => ?_, ?_⟩
  · rw [hn i, hcn i, (hr i).2.2.1]
    apply Complex.ext <;> simp only [Complex.ofReal_re, Complex.ofReal_im] <;>
      simp [-one_div, Complex.mul_re, Complex.mul_im, fo_nsq, map_ofNat] <;> ring
  · rw [hl, hcg]
    simp only [hcn, (hr _).2.2.1, (hr j).2.2.2]
    exact fo_alg (d.C j x) ((d.C * d.Vc * d.C) j x) _ (fun i => d.Nxi i j x)
      (fun i => (d.u i j).im + (d.u i x).im)

/-- The noise and drift of `T = |C_jx|²/(y_j y_x²)` along a branch, from (13.2): with
`P = |C_jx|²`, `Q = 1/(y_j y_x²)`, `ρ_i = Re(C̄_jx N(i)_jx)` and `a_i = Im u(i)_x`,
`n_iT = 2Qρ_i − a_iT` and
`𝓛T = (−2 − Im v_x)T + 2Q Re(C̄_jx(C𝒱C)_jx) + Q∑_i|N(i)_jx − a_iC_jx|²`. -/
private theorem fo_T {E γ : ℝ} (hγ : 0 < γ) {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (hinv : IsUnit (1 - (branchData (1 / γ) E γ ν p).Qd).det) (j x : Site l) :
    let d := branchData (1 / γ) E γ ν p
    let Q := (ν p j).im⁻¹ * ((ν p x).im⁻¹ * (ν p x).im⁻¹)
    let P := ‖d.C j x‖ ^ 2
    let T := fun p' => (branchData (1 / γ) E γ ν p').C j x *
      (starRingEnd ℂ) ((branchData (1 / γ) E γ ν p').C j x) *
      ((((ν p' j).im⁻¹ : ℝ) : ℂ) * ((((ν p' x).im⁻¹ : ℝ) : ℂ) * (((ν p' x).im⁻¹ : ℝ) : ℂ)))
    ContDiffAt ℝ 2 T p ∧ T p = ((P * Q : ℝ) : ℂ) ∧
    (∀ i, noiseCoef γ T p i =
      ((2 * Q * ((starRingEnd ℂ) (d.C j x) * d.Nxi i j x).re - (d.u i x).im * (P * Q) : ℝ) : ℂ)) ∧
    gen γ T p = (((-2 - (d.v x).im) * (P * Q) +
        2 * Q * ((starRingEnd ℂ) (d.C j x) * (d.C * d.Vc * d.C) j x).re +
        Q * ∑ i, (‖d.Nxi i j x‖ ^ 2 - 2 * (d.u i x).im *
          ((starRingEnd ℂ) (d.C j x) * d.Nxi i j x).re + (d.u i x).im ^ 2 * P) : ℝ) : ℂ) := by
  intro d Q P T
  obtain ⟨hPs, hPn, hPg⟩ := fo_P hγ hν hp hinv j x
  obtain ⟨hjs, hjn, hjg⟩ := fo_r hγ hν hp hinv j
  obtain ⟨hxs, hxn, hxg⟩ := fo_r hγ hν hp hinv x
  set rj := (ν p j).im⁻¹ with hrj
  set rx := (ν p x).im⁻¹ with hrx
  set aj : Site l → ℝ := fun i => (d.u i j).im with haj
  set ax : Site l → ℝ := fun i => (d.u i x).im with hax
  set ρ : Site l → ℝ := fun i => ((starRingEnd ℂ) (d.C j x) * d.Nxi i j x).re with hρ
  set w : Site l → ℝ := fun i => ‖d.Nxi i j x‖ ^ 2 with hw
  set ω := ((starRingEnd ℂ) (d.C j x) * (d.C * d.Vc * d.C) j x).re with hω
  set vj := (d.v j).im with hvj
  set vx := (d.v x).im with hvx
  have hPv : (branchData (1 / γ) E γ ν p).C j x *
      (starRingEnd ℂ) ((branchData (1 / γ) E γ ν p).C j x) = ((P : ℝ) : ℂ) := by
    rw [Complex.mul_conj', Complex.ofReal_pow]
  obtain ⟨hRn, hRg⟩ := fo_mul hγ hxs hxs rfl rfl hxn hxn hxg hxg
  obtain ⟨hQn, hQg⟩ := fo_mul hγ hjs (hxs.mul hxs) rfl (by rw [← Complex.ofReal_mul]) hjn hRn
    hjg hRg
  obtain ⟨hTn, hTg⟩ := fo_mul hγ hPs (hjs.mul (hxs.mul hxs)) hPv
    (by rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]) hPn hQn hPg hQg
  refine ⟨hPs.mul (hjs.mul (hxs.mul hxs)), ?_, fun i => ?_, ?_⟩
  · change _ * _ * (_ * (_ * _)) = _
    rw [hPv]
    simp only [Q]
    push_cast
    ring
  · rw [hTn i, Complex.ofReal_inj]
    simp only [Q]
    ring
  · rw [hTg, Complex.ofReal_inj]
    have E1 : ∑ i, (aj i - ax i) ^ 2 = (∑ i, aj i ^ 2) + (-2) * (∑ i, aj i * ax i) +
        ∑ i, ax i ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have E2 : ∑ i, (w i + 2 * (aj i + ax i) * ρ i + (aj i + ax i) ^ 2 / 4 * P) =
        (∑ i, w i) + 2 * (∑ i, aj i * ρ i) + 2 * (∑ i, ax i * ρ i) + P / 4 * (∑ i, aj i ^ 2) +
          P / 2 * (∑ i, aj i * ax i) + P / 4 * ∑ i, ax i ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have E3 : ∑ i, -(ax i * rx) * -(ax i * rx) = rx * rx * ∑ i, ax i ^ 2 := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have E4 : ∑ i, -(aj i * rj) * (-(ax i * rx) * rx + rx * -(ax i * rx)) =
        2 * rj * rx * rx * ∑ i, aj i * ax i := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have E5 : ∑ i, (2 * ρ i + (aj i + ax i) * P) *
        (-(aj i * rj) * (rx * rx) + rj * (-(ax i * rx) * rx + rx * -(ax i * rx))) =
        (-2 * Q) * (∑ i, aj i * ρ i) + (-4 * Q) * (∑ i, ax i * ρ i) +
          (-(P * Q)) * (∑ i, aj i ^ 2) + (-3 * P * Q) * (∑ i, aj i * ax i) +
          (-2 * P * Q) * ∑ i, ax i ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Q]; ring
    have E6 : ∑ i, (w i - 2 * ax i * ρ i + ax i ^ 2 * P) =
        (∑ i, w i) + (-2) * (∑ i, ax i * ρ i) + P * ∑ i, ax i ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [Q] at E5 ⊢
    linear_combination (-(P * (rj * (rx * rx))) / 4) * E1 + (rj * (rx * rx)) * E2 +
      P * rj * E3 + P * E4 + E5 - (rj * (rx * rx)) * E6

/-! ### The ratio `X` through `C` -/

/-- `X = e^{3s}/(γ⁴YB(s))·∑_j (|C_jx|²/(y_jy_x²))²` at a state with `y > 0`, with `C` and `y` of
the branch data. -/
private theorem fo_X_eq {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (B : ℝ → ℝ) (x : Site l) (p' : (Site l → ℝ) × ℝ)
    (hy : ∀ a, 0 < (ν p' a).im) :
    fourthX E γ Y ν B x p' = Real.exp (3 * p'.2) / (γ ^ 4 * Y * B p'.2) *
      ∑ j, (‖(branchData (1 / γ) E γ ν p').C j x‖ ^ 2 *
        ((ν p' j).im⁻¹ * ((ν p' x).im⁻¹ * (ν p' x).im⁻¹))) ^ 2 := by
  set G := (fieldPencil (respHam p'.1) E (remVar γ p'.2) (ν p'))⁻¹ with hG
  set β := remVar γ p'.2 with hβ
  have hβ0 : 0 < β := mul_pos hγ (Real.exp_pos _)
  have hL : fourthX E γ Y ν B x p' = Real.exp (-p'.2) / (Y * B p'.2 * (ν p' x).im ^ 2) *
      ∑ j, ‖G j x‖ ^ 4 := by
    simp only [fourthX, branchCl, clData, RespData.y, Matrix.smul_apply, smul_eq_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hY, Complex.div_ofReal_im, mul_pow,
      ← Finset.mul_sum]
    rw [← hG, ← hβ, hβ, remVar]
    field_simp
  have hR : ∀ j, (‖(branchData (1 / γ) E γ ν p').C j x‖ ^ 2 *
      ((ν p' j).im⁻¹ * ((ν p' x).im⁻¹ * (ν p' x).im⁻¹))) ^ 2 =
      β ^ 4 / (ν p' x).im ^ 2 * ‖G j x‖ ^ 4 := fun j => by
    have hyj := hy j
    have hyx := hy x
    have hC : ‖(branchData (1 / γ) E γ ν p').C j x‖ =
        β * Real.sqrt (ν p' j).im * ‖G j x‖ * Real.sqrt (ν p' x).im := by
      simp only [RespData.C, branchData, of_apply, RespData.y, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [abs_of_pos (show 0 < remVar γ p'.2 from hβ0)]
    rw [hC, show (β * Real.sqrt (ν p' j).im * ‖G j x‖ * Real.sqrt (ν p' x).im) ^ 2 =
      β ^ 2 * Real.sqrt (ν p' j).im ^ 2 * ‖G j x‖ ^ 2 * Real.sqrt (ν p' x).im ^ 2 by ring,
      Real.sq_sqrt hyj.le, Real.sq_sqrt hyx.le]
    field_simp
  rw [hL, Finset.sum_congr rfl fun j _ => hR j, ← Finset.mul_sum, hβ, remVar]
  have e3 : Real.exp (3 * p'.2) = Real.exp p'.2 * Real.exp p'.2 * Real.exp p'.2 := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [e3, Real.exp_neg]
  have hx := (hy x).ne'
  have he := (Real.exp_pos p'.2).ne'
  field_simp

/-- The noise and drift of `X` at a state of a branch without gap, in terms of the noise and
drift of `T_j = |C_jx|²/(y_jy_x²)` (Itô's formula for `X = b(s)∑_jT_j²`,
`b(s) = e^{3s}/(γ⁴YB(s))`). -/
private theorem fo_X {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (hinv : IsUnit (1 - (branchData (1 / γ) E γ ν p).Qd).det) (B : ℝ → ℝ) (hB : 0 < B p.2)
    (hBd : DifferentiableAt ℝ B p.2) (x : Site l) :
    let d := branchData (1 / γ) E γ ν p
    let b := Real.exp (3 * p.2) / (γ ^ 4 * Y * B p.2)
    let Q : Site l → ℝ := fun j => (ν p j).im⁻¹ * ((ν p x).im⁻¹ * (ν p x).im⁻¹)
    let P : Site l → ℝ := fun j => ‖d.C j x‖ ^ 2
    let nT : Site l → Site l → ℝ := fun i j =>
      2 * Q j * ((starRingEnd ℂ) (d.C j x) * d.Nxi i j x).re - (d.u i x).im * (P j * Q j)
    let lT : Site l → ℝ := fun j => (-2 - (d.v x).im) * (P j * Q j) +
      2 * Q j * ((starRingEnd ℂ) (d.C j x) * (d.C * d.Vc * d.C) j x).re +
      Q j * ∑ i, (‖d.Nxi i j x‖ ^ 2 - 2 * (d.u i x).im *
        ((starRingEnd ℂ) (d.C j x) * d.Nxi i j x).re + (d.u i x).im ^ 2 * P j)
    (∀ i, noiseCoef γ (fun p' => (fourthX E γ Y ν B x p' : ℂ)) p i =
      ((b * ∑ j, (nT i j * (P j * Q j) + P j * Q j * nT i j) : ℝ) : ℂ)) ∧
    gen γ (fun p' => (fourthX E γ Y ν B x p' : ℂ)) p =
      ((b * (∑ j, (lT j * (P j * Q j) + P j * Q j * lT j + ∑ i, nT i j * nT i j)) +
        b * (3 - deriv B p.2 / B p.2) * ∑ j, P j * Q j * (P j * Q j) : ℝ) : ℂ) := by
  intro d b Q P nT lT
  set Tf : Site l → (Site l → ℝ) × ℝ → ℂ := fun j p' =>
    (branchData (1 / γ) E γ ν p').C j x * (starRingEnd ℂ) ((branchData (1 / γ) E γ ν p').C j x) *
      ((((ν p' j).im⁻¹ : ℝ) : ℂ) * ((((ν p' x).im⁻¹ : ℝ) : ℂ) * (((ν p' x).im⁻¹ : ℝ) : ℂ)))
    with hTf
  have hT := fun j => fo_T hγ hν hp hinv j x
  have hsq := fun j => fo_mul hγ (hT j).1 (hT j).1 (hT j).2.1 (hT j).2.1 (hT j).2.2.1
    (hT j).2.2.1 (hT j).2.2.2 (hT j).2.2.2
  obtain ⟨hsg, hsn⟩ := fo_sum (γ := γ) (p := p) Finset.univ
    (F := fun j p' => Tf j p' * Tf j p') fun j _ => (hT j).1.mul (hT j).1
  set bF : ℝ → ℝ := fun s => Real.exp (3 * s) / (γ ^ 4 * Y * B s) with hbF
  have hden : γ ^ 4 * Y * B p.2 ≠ 0 := by positivity
  have hbd : HasDerivAt bF (b * (3 - deriv B p.2 / B p.2)) p.2 := by
    have h1 : HasDerivAt (fun s => Real.exp (3 * s)) (Real.exp (3 * p.2) * 3) p.2 :=
      (Real.hasDerivAt_exp (3 * p.2)).comp p.2 ((hasDerivAt_id p.2).const_mul 3 |>.congr_deriv
        (by ring))
    have h2 : HasDerivAt (fun s => γ ^ 4 * Y * B s) (γ ^ 4 * Y * deriv B p.2) p.2 :=
      hBd.hasDerivAt.const_mul _
    convert h1.div h2 hden using 1
    simp only [b]
    field_simp
  have hsm : ContDiffAt ℝ 2 (fun p' => ∑ j, Tf j p' * Tf j p') p :=
    ContDiffAt.sum fun j _ => (hT j).1.mul (hT j).1
  obtain ⟨htg, htn⟩ := fo_time (γ := γ) hbd hsm
  have hev : (fun p' => (fourthX E γ Y ν B x p' : ℂ)) =ᶠ[𝓝 p]
      fun p' => (bF p'.2 : ℂ) * ∑ j, Tf j p' * Tf j p' := by
    filter_upwards [hν.1.mem_nhds hp] with p' hp'
    rw [fo_X_eq hγ hY ν B x p' (hν.2.2 p' hp').2.2]
    simp only [hTf, hbF, Complex.mul_conj']
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨hcg, hcn⟩ := fo_congr (γ := γ) hev
  have hval : ∀ j, Tf j p = ((P j * Q j : ℝ) : ℂ) := fun j => (hT j).2.1
  refine ⟨fun i => ?_, ?_⟩
  · rw [hcn, htn, hsn, Finset.sum_congr rfl fun j _ => (hsq j).1 i,
      show bF p.2 = b from rfl]
    norm_cast
  · rw [hcg, htg, hsg, Finset.sum_congr rfl fun j _ => (hsq j).2,
      Finset.sum_congr rfl fun j _ => show Tf j p * Tf j p =
        ((P j * Q j : ℝ) : ℂ) * ((P j * Q j : ℝ) : ℂ) by rw [hval j], show bF p.2 = b from rfl]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_mul,
      Finset.sum_congr rfl fun j _ => (Complex.ofReal_mul (P j * Q j) (P j * Q j)).symm,
      ← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_add]

/-! ### Norm inequalities at a positive root -/

/-- Cauchy–Schwarz with weights: `(∑ fg)² ≤ (∑ f²/c)(∑ cg²)`. -/
private theorem fo_cs {ι : Type*} [Fintype ι] {c : ι → ℝ} (hc : ∀ i, 0 < c i) (f g : ι → ℝ) :
    (∑ i, f i * g i) ^ 2 ≤ (∑ i, f i ^ 2 / c i) * ∑ i, c i * g i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => f i / Real.sqrt (c i))
    (fun i => Real.sqrt (c i) * g i)
  have e1 : ∀ i, f i / Real.sqrt (c i) * (Real.sqrt (c i) * g i) = f i * g i := fun i => by
    have := (Real.sqrt_pos.2 (hc i)).ne'
    field_simp
  have e2 : ∀ i, (f i / Real.sqrt (c i)) ^ 2 = f i ^ 2 / c i := fun i => by
    rw [div_pow, Real.sq_sqrt (hc i).le]
  have e3 : ∀ i, (Real.sqrt (c i) * g i) ^ 2 = c i * g i ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hc i).le]
  simpa only [e1, e2, e3] using h

/-- `0 ≤ A`, `0 ≤ M` and `A² ≤ M²` give `A ≤ M`. -/
private theorem fo_le_of_sq {A M : ℝ} (hM : 0 ≤ M) (h : A ^ 2 ≤ M ^ 2) : A ≤ M :=
  abs_le_of_sq_le_sq' h hM |>.2

/-- `X ≤ J₀/B` for `X = ∑_j |C_jx|⁴/(B c_j (𝔪c_x)²)` with `C` symmetric. -/
private theorem fo_X_le (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a)
    (hsym : ∀ a b, d.C b a = d.C a b) {B : ℝ} (hB : 0 < B) (x : Site l) :
    ∑ j, 1 / (B * d.mass j * (d.m * d.mass x) ^ 2) * (‖d.C j x‖ ^ 2) ^ 2 ≤ d.J 0 / B := by
  have hJ : ∑ b, d.mass b * d.rho x b ^ (2 * 0) * d.D x b ^ 2 ≤ d.J 0 :=
    le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove x
  rw [le_div_iff₀ hB]
  refine le_trans (le_of_eq ?_) hJ
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcx := (hc x).ne'
  have hcj := (hc j).ne'
  have hm0 := hm.ne'
  simp only [RespData.D, hsym x j, mul_zero, pow_zero, mul_one]
  field_simp

/-- `‖g‖_{4/3,c}⁴ = (∑_j |z_j|⁴/c_j)³` for `g_j = (|z_j|²/c_j) z̄_j`. -/
private theorem fo_w43 {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (z : Site l → ℂ) :
    wNorm (4 / 3) c (fun j => ((‖z j‖ ^ 2 / c j : ℝ) : ℂ) * (starRingEnd ℂ) (z j)) ^ 4 =
      (∑ j, (‖z j‖ ^ 2) ^ 2 / c j) ^ 3 := by
  have e : ∀ j, c j ^ (1 - 4 / 3 / 2 : ℝ) *
      ‖((‖z j‖ ^ 2 / c j : ℝ) : ℂ) * (starRingEnd ℂ) (z j)‖ ^ (4 / 3 : ℝ) =
      (‖z j‖ ^ 2) ^ 2 / c j := fun j => by
    have hcj := hc j
    have hz := norm_nonneg (z j)
    have hn : ‖((‖z j‖ ^ 2 / c j : ℝ) : ℂ) * (starRingEnd ℂ) (z j)‖ =
        ‖z j‖ ^ (3 : ℝ) / c j := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_conj,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    have hq : c j ^ (1 / 3 : ℝ) / c j ^ (4 / 3 : ℝ) = (c j)⁻¹ := by
      rw [← Real.rpow_sub hcj, show (1 / 3 - 4 / 3 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [hn, Real.div_rpow (Real.rpow_nonneg hz _) hcj.le, ← Real.rpow_mul hz,
      show (3 : ℝ) * (4 / 3) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (1 - 4 / 3 / 2 : ℝ) = 1 / 3 by norm_num]
    calc c j ^ (1 / 3 : ℝ) * (‖z j‖ ^ 4 / c j ^ (4 / 3 : ℝ)) =
        ‖z j‖ ^ 4 * (c j ^ (1 / 3 : ℝ) / c j ^ (4 / 3 : ℝ)) := by ring
      _ = _ := by rw [hq]; ring
  have hS : 0 ≤ ∑ j, (‖z j‖ ^ 2) ^ 2 / c j :=
    Finset.sum_nonneg fun j _ => div_nonneg (by positivity) (hc j).le
  rw [wNorm, Finset.sum_congr rfl fun j _ => e j, show (1 / (4 / 3) : ℝ) = 3 / 4 by norm_num,
    ← Real.rpow_natCast, ← Real.rpow_mul hS, show (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by
      norm_num, Real.rpow_natCast]

/-- `‖w‖_{4,c}⁴ = ∑ |w|⁴/c`. -/
private theorem fo_w4 {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (w : Site l → ℂ) :
    wNorm 4 c w ^ 4 = ∑ a, ‖w a‖ ^ 4 / c a := by
  have e : wNorm 4 c w = (∑ a, ‖w a‖ ^ 4 / c a) ^ (1 / 4 : ℝ) := by
    rw [wNorm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (1 - 4 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_ofNat,
      inv_mul_eq_div]
  have hS : 0 ≤ ∑ a, ‖w a‖ ^ 4 / c a :=
    Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a).le
  rw [e, ← Real.rpow_natCast, ← Real.rpow_mul hS]
  norm_num

/-- `‖x‖_{2,c} = (∑ |x|²)^{1/2}`. -/
private theorem fo_w2 (c : Site l → ℝ) (x : Site l → ℂ) :
    wNorm 2 c x = Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  rw [wNorm, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (1 - 2 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero, one_mul, Real.rpow_ofNat]

/-- An entry of `N(i) = −C[ξ(i)]C`. -/
private theorem fo_Nxi_apply (d : RespData l) (i j x : Site l) :
    d.Nxi i j x = -∑ k, d.C j k * d.ξ i k * d.C k x := by
  simp only [RespData.Nxi, Matrix.neg_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- The noise part `Ξ_i = 4∑_j |C_jx|²Re(C̄_jx N(i)_jx)/(B c_j (𝔪c_x)²)` of `n_iX` from the
innovations `ξ(i)`: `∑_i Ξ_i² ≤ 16M²C₀²X²/𝔪` under `‖C‖_{4/3,c→4,c} ≤ M` ((13.8)) and the
directional bound `‖∑_i θ_iξ(i)‖²_{L²(c)} ≤ C₀²/𝔪` of (8.1). -/
private theorem fo_xi (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a)
    (hsym : ∀ a b, d.C b a = d.C a b) {B C₀ M : ℝ} (hB : 0 < B) (x : Site l)
    (hξ : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 →
      ∑ k, d.mass k * ‖∑ j, (θ j : ℂ) * d.ξ j k‖ ^ 2 ≤ C₀ ^ 2 / d.m)
    (hmix : MixLe d.mass d.C M) :
    ∑ i, (4 * ∑ j, 1 / (B * d.mass j * (d.m * d.mass x) ^ 2) * ‖d.C j x‖ ^ 2 *
        ((starRingEnd ℂ) (d.C j x) * d.Nxi i j x).re) ^ 2 ≤
      16 * M ^ 2 * C₀ ^ 2 / d.m *
        (∑ j, 1 / (B * d.mass j * (d.m * d.mass x) ^ 2) * (‖d.C j x‖ ^ 2) ^ 2) ^ 2 := by
  set κ := d.m * d.mass x with hκ
  have hκ0 : 0 < κ := mul_pos hm (hc x)
  set S4 := ∑ j, (‖d.C j x‖ ^ 2) ^ 2 / d.mass j with hS4
  have hS40 : 0 ≤ S4 := Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hc j).le
  have hX : ∑ j, 1 / (B * d.mass j * κ ^ 2) * (‖d.C j x‖ ^ 2) ^ 2 = S4 / (B * κ ^ 2) := by
    rw [hS4, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by have := (hc j).ne'; field_simp
  rw [hX]
  set g : Site l → ℂ := fun j => ((‖d.C j x‖ ^ 2 / d.mass j : ℝ) : ℂ) *
    (starRingEnd ℂ) (d.C j x) with hg
  set G := d.C *ᵥ g with hG
  set Ξ : Site l → ℝ := fun i => 4 * ∑ j, 1 / (B * d.mass j * κ ^ 2) * ‖d.C j x‖ ^ 2 *
      ((starRingEnd ℂ) (d.C j x) * d.Nxi i j x).re with hΞ
  -- `Ξ_i` through `G = Cg`
  have hΞe : ∀ i, Ξ i = 4 / (B * κ ^ 2) * (-∑ k, G k * d.ξ i k * d.C k x).re := fun i => by
    have h2 : ∑ j, g j * d.Nxi i j x = -∑ k, G k * d.ξ i k * d.C k x := by
      simp only [fo_Nxi_apply, hG, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul,
        mul_neg, Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_)
      rw [hsym k j]
      ring
    rw [← h2, Complex.re_sum, Finset.mul_sum, hΞ]
    simp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hre : (((‖d.C j x‖ ^ 2 / d.mass j : ℝ) : ℂ) * (starRingEnd ℂ) (d.C j x) *
        d.Nxi i j x).re = ‖d.C j x‖ ^ 2 / d.mass j *
          ((starRingEnd ℂ) (d.C j x) * d.Nxi i j x).re := by
      rw [mul_assoc, Complex.re_ofReal_mul]
    rw [hg]
    simp only
    rw [hre]
    have := (hc j).ne'
    field_simp
  -- a unit real direction
  have hθ : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 →
      (∑ i, θ i * Ξ i) ^ 2 ≤ 16 * M ^ 2 * C₀ ^ 2 / d.m * (S4 / (B * κ ^ 2)) ^ 2 := by
    intro θ hθ1
    set η : Site l → ℂ := fun k => ∑ i, (θ i : ℂ) * d.ξ i k with hη
    have e1 : ∑ i, θ i * Ξ i = 4 / (B * κ ^ 2) * (-∑ k, G k * η k * d.C k x).re := by
      have h : (-∑ k, G k * η k * d.C k x) =
          ∑ i, (θ i : ℂ) * (-∑ k, G k * d.ξ i k * d.C k x) := by
        simp only [hη, Finset.mul_sum, Finset.sum_mul, mul_neg, Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
        exact congrArg Neg.neg (Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun i _ => by ring)
      rw [h, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hΞe i, Complex.re_ofReal_mul]
      ring
    have e2 : |(-∑ k, G k * η k * d.C k x).re| ≤ ∑ k, (‖G k‖ * ‖d.C k x‖) * ‖η k‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_neg]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
      rw [norm_mul, norm_mul]
      ring
    have e3 : (∑ k, (‖G k‖ * ‖d.C k x‖) * ‖η k‖) ^ 2 ≤
        (∑ k, ‖G k‖ ^ 2 * (‖d.C k x‖ ^ 2 / d.mass k)) * (C₀ ^ 2 / d.m) := by
      refine (fo_cs hc _ _).trans ?_
      have h1 : ∑ k, (‖G k‖ * ‖d.C k x‖) ^ 2 / d.mass k =
          ∑ k, ‖G k‖ ^ 2 * (‖d.C k x‖ ^ 2 / d.mass k) :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [h1]
      refine mul_le_mul_of_nonneg_left (hξ θ hθ1) (Finset.sum_nonneg fun k _ => ?_)
      exact mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (hc k).le)
    have e4 : ∑ k, ‖G k‖ ^ 2 * (‖d.C k x‖ ^ 2 / d.mass k) ≤ M ^ 2 * S4 ^ 2 := by
      have h1 := fo_cs hc (fun k => ‖G k‖ ^ 2) (fun k => ‖d.C k x‖ ^ 2 / d.mass k)
      have h2 : ∑ k, (‖G k‖ ^ 2) ^ 2 / d.mass k = wNorm 4 d.mass G ^ 4 := by
        rw [fo_w4 hc]
        exact Finset.sum_congr rfl fun k _ => by ring
      have h3 : ∑ k, d.mass k * (‖d.C k x‖ ^ 2 / d.mass k) ^ 2 = S4 :=
        Finset.sum_congr rfl fun k _ => by have := (hc k).ne'; field_simp
      have h4 : wNorm 4 d.mass G ^ 4 ≤ M ^ 4 * S4 ^ 3 := by
        have hw := hmix g
        have hw0 : 0 ≤ wNorm 4 d.mass G := by
          rw [wNorm]
          exact Real.rpow_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg
            (Real.rpow_nonneg (hc k).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _
        calc wNorm 4 d.mass G ^ 4 ≤ (M * wNorm (4 / 3) d.mass g) ^ 4 :=
              pow_le_pow_left₀ hw0 hw 4
          _ = M ^ 4 * S4 ^ 3 := by rw [mul_pow, fo_w43 hc]
      rw [h2, h3] at h1
      refine fo_le_of_sq (by positivity) (h1.trans ?_)
      calc wNorm 4 d.mass G ^ 4 * S4 ≤ M ^ 4 * S4 ^ 3 * S4 :=
            mul_le_mul_of_nonneg_right h4 hS40
        _ = (M ^ 2 * S4 ^ 2) ^ 2 := by ring
    rw [e1, mul_pow]
    have hre := sq_abs ((-∑ k, G k * η k * d.C k x).re)
    have e5 : ((-∑ k, G k * η k * d.C k x).re) ^ 2 ≤ M ^ 2 * S4 ^ 2 * (C₀ ^ 2 / d.m) := by
      rw [← hre]
      refine (pow_le_pow_left₀ (abs_nonneg _) e2 2).trans (e3.trans ?_)
      exact mul_le_mul_of_nonneg_right e4 (div_nonneg (sq_nonneg _) hm.le)
    calc (4 / (B * κ ^ 2)) ^ 2 * ((-∑ k, G k * η k * d.C k x).re) ^ 2 ≤
        (4 / (B * κ ^ 2)) ^ 2 * (M ^ 2 * S4 ^ 2 * (C₀ ^ 2 / d.m)) :=
          mul_le_mul_of_nonneg_left e5 (sq_nonneg _)
      _ = 16 * M ^ 2 * C₀ ^ 2 / d.m * (S4 / (B * κ ^ 2)) ^ 2 := by
          field_simp
          ring
  -- the unit vector `Ξ/|Ξ|`
  set N2 := ∑ i, Ξ i ^ 2 with hN2
  have hR0 : 0 ≤ 16 * M ^ 2 * C₀ ^ 2 / d.m * (S4 / (B * κ ^ 2)) ^ 2 := by positivity
  change N2 ≤ _
  rcases (Finset.sum_nonneg fun i _ => sq_nonneg (Ξ i) : 0 ≤ N2).eq_or_lt with h0 | h0
  · rw [hN2, ← h0]
    exact hR0
  · set r := Real.sqrt N2 with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 h0
    have hrr : r ^ 2 = N2 := Real.sq_sqrt h0.le
    have hu : ∑ i, (Ξ i / r) ^ 2 = 1 := by
      simp only [div_pow, ← Finset.sum_div]
      rw [hrr, div_self h0.ne']
    have h := hθ (fun i => Ξ i / r) hu
    have hs : ∑ i, Ξ i / r * Ξ i = r := by
      have h1 : ∑ i, Ξ i / r * Ξ i = N2 / r := by
        rw [hN2, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h1, ← hrr]
      field_simp
    rw [hs, hrr] at h
    exact h

/-- `N(i)_jx` splits into the bare innovation `−C_ji C_ix/√(𝔪c_i)` and the correction
`(C[u(i)]C)_jx`, since `ξ(i) = Z(i) − u(i)` ((13.2)). -/
private theorem fo_N_split (d : RespData l) (hdet : IsUnit (1 - d.Qd).det) (i j x : Site l) :
    d.Nxi i j x = -(d.C j i * ((1 / Real.sqrt (d.m * d.mass i) : ℝ) : ℂ) * d.C i x) +
      ∑ k, d.C j k * d.u i k * d.C k x := by
  have hS : d.S = 1 + d.S * d.Qd := by
    have h : d.S * (1 - d.Qd) = 1 := Matrix.nonsing_inv_mul _ hdet
    rw [mul_sub, mul_one] at h
    rw [← h]
    abel
  have hξ : ∀ k, d.ξ i k = d.Zdir i k - d.u i k := fun k => by
    simp only [RespData.ξ, RespData.u, Pi.neg_apply, sub_neg_eq_add]
    conv_lhs => rw [hS]
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
  rw [fo_Nxi_apply]
  simp only [hξ, mul_sub, sub_mul, Finset.sum_sub_distrib, neg_sub]
  have hZ : ∑ k, d.C j k * d.Zdir i k * d.C k x =
      d.C j i * ((1 / Real.sqrt (d.m * d.mass i) : ℝ) : ℂ) * d.C i x := by
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [RespData.Zdir, hk]) (by simp)]
    simp [RespData.Zdir]
  rw [hZ]
  ring

/-- The bound of the drift term `E = 4∑_j |C_jx|²Re(C̄_jx(C𝒱C)_jx)/(Bc_j(𝔪c_x)²)` of the fourth
test: `E⁴ ≤ 512𝔪ε^{1/3}L²/B` under (13.8) `‖Cf‖⁴_{4,c} ≤ 2𝔪ε^{1/3}‖f‖₂⁴`, `‖𝒱‖² ≤ L`,
`∑_k|C_kx|² = 𝔪c_x` and `X ≤ 1`. -/
private theorem fo_E (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a)
    {B e L : ℝ} (hB : 0 < B) (he : 0 ≤ e) (x : Site l)
    (hmix : ∀ f : Site l → ℂ, ∑ k, ‖(d.C *ᵥ f) k‖ ^ 4 / d.mass k ≤
      2 * d.m * e * (∑ k, ‖f k‖ ^ 2) ^ 2)
    (hV : ∀ f : Site l → ℂ, ∑ k, ‖(d.Vc *ᵥ f) k‖ ^ 2 ≤ L * ∑ k, ‖f k‖ ^ 2)
    (hward : ∑ k, ‖d.C k x‖ ^ 2 = d.m * d.mass x)
    (hX1 : ∑ j, 1 / (B * d.mass j * (d.m * d.mass x) ^ 2) * (‖d.C j x‖ ^ 2) ^ 2 ≤ 1) :
    (4 * ∑ j, 1 / (B * d.mass j * (d.m * d.mass x) ^ 2) * ‖d.C j x‖ ^ 2 *
        ((starRingEnd ℂ) (d.C j x) * (d.C * d.Vc * d.C) j x).re) ^ 4 ≤
      512 * d.m * e * L ^ 2 / B := by
  set κ := d.m * d.mass x with hκ
  have hκ0 : 0 < κ := mul_pos hm (hc x)
  set S4 := ∑ j, (‖d.C j x‖ ^ 2) ^ 2 / d.mass j with hS4
  have hS40 : 0 ≤ S4 := Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hc j).le
  have hX : ∑ j, 1 / (B * d.mass j * κ ^ 2) * (‖d.C j x‖ ^ 2) ^ 2 = S4 / (B * κ ^ 2) := by
    rw [hS4, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by have := (hc j).ne'; field_simp
  have hS4le : S4 ≤ B * κ ^ 2 := by
    rw [hX, div_le_one (by positivity)] at hX1
    exact hX1
  set col : Site l → ℂ := fun k => d.C k x with hcol
  set Yv := d.C *ᵥ (d.Vc *ᵥ col) with hYv
  have hY : ∀ j, (d.C * d.Vc * d.C) j x = Yv j := fun j => by
    rw [hYv, Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, hcol]
  set Z := ∑ j, ‖d.C j x‖ ^ 2 * (‖d.C j x‖ * ‖Yv j‖ / d.mass j) with hZ
  have hE : |∑ j, 1 / (B * d.mass j * κ ^ 2) * ‖d.C j x‖ ^ 2 *
      ((starRingEnd ℂ) (d.C j x) * (d.C * d.Vc * d.C) j x).re| ≤ Z / (B * κ ^ 2) := by
    rw [hZ, Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hcj := hc j
    rw [hY j, abs_mul, abs_of_nonneg (by positivity)]
    have h1 : |((starRingEnd ℂ) (d.C j x) * Yv j).re| ≤ ‖d.C j x‖ * ‖Yv j‖ := by
      refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_conj]
    calc 1 / (B * d.mass j * κ ^ 2) * ‖d.C j x‖ ^ 2 * |((starRingEnd ℂ) (d.C j x) * Yv j).re| ≤
        1 / (B * d.mass j * κ ^ 2) * ‖d.C j x‖ ^ 2 * (‖d.C j x‖ * ‖Yv j‖) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ‖d.C j x‖ ^ 2 * (‖d.C j x‖ * ‖Yv j‖ / d.mass j) / (B * κ ^ 2) := by
          field_simp
  -- `Z⁴ ≤ S4³ ∑|Y|⁴/c`
  set Y4 := ∑ j, ‖Yv j‖ ^ 4 / d.mass j with hY4
  have hZ2 : Z ^ 2 ≤ S4 * ∑ j, ‖d.C j x‖ ^ 2 * (‖Yv j‖ ^ 2 / d.mass j) := by
    have h := fo_cs hc (fun j => ‖d.C j x‖ ^ 2) (fun j => ‖d.C j x‖ * ‖Yv j‖ / d.mass j)
    refine h.trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun j _ => by have := (hc j).ne'; field_simp
  have hW2 : (∑ j, ‖d.C j x‖ ^ 2 * (‖Yv j‖ ^ 2 / d.mass j)) ^ 2 ≤ S4 * Y4 := by
    have h := fo_cs hc (fun j => ‖d.C j x‖ ^ 2) (fun j => ‖Yv j‖ ^ 2 / d.mass j)
    refine h.trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun j _ => by have := (hc j).ne'; field_simp
  have hY4b : Y4 ≤ 2 * d.m * e * (L * κ) ^ 2 := by
    have h1 := hmix (d.Vc *ᵥ col)
    have h2 : ∑ k, ‖(d.Vc *ᵥ col) k‖ ^ 2 ≤ L * κ := by
      have := hV col
      rwa [hcol, hward] at this
    refine h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun k _ =>
      sq_nonneg _) h2 2) (by positivity))
  have hZ4 : Z ^ 4 ≤ S4 ^ 3 * (2 * d.m * e * (L * κ) ^ 2) := by
    have hA0 : 0 ≤ ∑ j, ‖d.C j x‖ ^ 2 * (‖Yv j‖ ^ 2 / d.mass j) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (hc j).le)
    calc Z ^ 4 = (Z ^ 2) ^ 2 := by ring
      _ ≤ (S4 * ∑ j, ‖d.C j x‖ ^ 2 * (‖Yv j‖ ^ 2 / d.mass j)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hZ2 2
      _ = S4 ^ 2 * (∑ j, ‖d.C j x‖ ^ 2 * (‖Yv j‖ ^ 2 / d.mass j)) ^ 2 := by ring
      _ ≤ S4 ^ 2 * (S4 * Y4) := mul_le_mul_of_nonneg_left hW2 (sq_nonneg _)
      _ ≤ S4 ^ 2 * (S4 * (2 * d.m * e * (L * κ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY4b hS40) (sq_nonneg _)
      _ = _ := by ring
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _)
    (div_nonneg (by positivity) (hc j).le)
  rw [mul_pow, show (4 : ℝ) ^ 4 = 256 by norm_num]
  have h4 : (∑ j, 1 / (B * d.mass j * κ ^ 2) * ‖d.C j x‖ ^ 2 *
      ((starRingEnd ℂ) (d.C j x) * (d.C * d.Vc * d.C) j x).re) ^ 4 ≤ (Z / (B * κ ^ 2)) ^ 4 := by
    rw [← (show Even 4 from ⟨2, rfl⟩).pow_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hE 4
  have hS43 : S4 ^ 3 ≤ (B * κ ^ 2) ^ 3 := pow_le_pow_left₀ hS40 hS4le 3
  calc 256 * (∑ j, 1 / (B * d.mass j * κ ^ 2) * ‖d.C j x‖ ^ 2 *
      ((starRingEnd ℂ) (d.C j x) * (d.C * d.Vc * d.C) j x).re) ^ 4 ≤
      256 * (Z / (B * κ ^ 2)) ^ 4 := mul_le_mul_of_nonneg_left h4 (by norm_num)
    _ = 256 * Z ^ 4 / (B * κ ^ 2) ^ 4 := by rw [div_pow]; ring
    _ ≤ 256 * ((B * κ ^ 2) ^ 3 * (2 * d.m * e * (L * κ) ^ 2)) / (B * κ ^ 2) ^ 4 := by
        gcongr
        exact hZ4.trans (mul_le_mul_of_nonneg_right hS43 (by positivity))
    _ = 512 * d.m * e * L ^ 2 / B := by
        field_simp
        ring

/-- The Itô term of the fourth test: with the split of `N(i)_jx` into the bare innovation and
the correction, `∑_j W_j∑_i(2|C_jx|²|N(i)_jx|² + 4Re(C̄_jxN(i)_jx)²)` is at most
`6(1 + t)·bare + 6(1 + 1/t)·correction` for every `t > 0` (the real Hessian of `|z|⁴` has
norm `12|z|²`). -/
private theorem fo_ito (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a)
    (hdet : IsUnit (1 - d.Qd).det) {B t : ℝ} (hB : 0 < B) (ht : 0 < t) (x : Site l) :
    ∑ j, 1 / (B * d.mass j * (d.m * d.mass x) ^ 2) *
        ∑ i, (2 * ‖d.C j x‖ ^ 2 * ‖d.Nxi i j x‖ ^ 2 +
          4 * ((starRingEnd ℂ) (d.C j x) * d.Nxi i j x).re ^ 2) ≤
      6 * (1 + t) * (∑ j, 1 / (B * d.mass j * (d.m * d.mass x) ^ 2) * ‖d.C j x‖ ^ 2 *
          ∑ i, ‖d.C j i‖ ^ 2 * (1 / (d.m * d.mass i)) * ‖d.C i x‖ ^ 2) +
        6 * (1 + 1 / t) * ∑ j, 1 / (B * d.mass j * (d.m * d.mass x) ^ 2) * ‖d.C j x‖ ^ 2 *
          ∑ i, ‖∑ k, d.C j k * d.u i k * d.C k x‖ ^ 2 := by
  have hterm : ∀ i j, 2 * ‖d.C j x‖ ^ 2 * ‖d.Nxi i j x‖ ^ 2 +
      4 * ((starRingEnd ℂ) (d.C j x) * d.Nxi i j x).re ^ 2 ≤
      6 * (1 + t) * (‖d.C j x‖ ^ 2 * (‖d.C j i‖ ^ 2 * (1 / (d.m * d.mass i)) * ‖d.C i x‖ ^ 2)) +
        6 * (1 + 1 / t) * (‖d.C j x‖ ^ 2 * ‖∑ k, d.C j k * d.u i k * d.C k x‖ ^ 2) := by
    intro i j
    have hρ : ((starRingEnd ℂ) (d.C j x) * d.Nxi i j x).re ^ 2 ≤
        ‖d.C j x‖ ^ 2 * ‖d.Nxi i j x‖ ^ 2 := by
      rw [← mul_pow, ← Complex.norm_conj (d.C j x), ← norm_mul, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    have hσ : ‖d.C j i * ((1 / Real.sqrt (d.m * d.mass i) : ℝ) : ℂ) * d.C i x‖ ^ 2 =
        ‖d.C j i‖ ^ 2 * (1 / (d.m * d.mass i)) * ‖d.C i x‖ ^ 2 := by
      have hmi : 0 < d.m * d.mass i := mul_pos hm (hc i)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
        mul_pow, div_pow, Real.sq_sqrt hmi.le, one_pow]
    set a := ‖d.C j i * ((1 / Real.sqrt (d.m * d.mass i) : ℝ) : ℂ) * d.C i x‖
    set b := ‖∑ k, d.C j k * d.u i k * d.C k x‖
    have hw : ‖d.Nxi i j x‖ ^ 2 ≤ (1 + t) * a ^ 2 + (1 + 1 / t) * b ^ 2 := by
      rw [fo_N_split d hdet i j x]
      have h1 : ‖-(d.C j i * ((1 / Real.sqrt (d.m * d.mass i) : ℝ) : ℂ) * d.C i x) +
          ∑ k, d.C j k * d.u i k * d.C k x‖ ≤ a + b := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg]
      have h2 : (a + b) ^ 2 ≤ (1 + t) * a ^ 2 + (1 + 1 / t) * b ^ 2 := by
        have h3 : 2 * a * b ≤ t * a ^ 2 + b ^ 2 / t := by
          rw [div_eq_mul_inv]
          have := sq_nonneg (t * a - b)
          have hti : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
          nlinarith [inv_pos.2 ht, mul_nonneg (inv_pos.2 ht).le this]
        have e : (1 + 1 / t) * b ^ 2 = b ^ 2 + b ^ 2 / t := by ring
        nlinarith
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    rw [← hσ]
    have hP := sq_nonneg ‖d.C j x‖
    nlinarith [mul_le_mul_of_nonneg_left hw hP]
  have hsum : ∀ j, ∑ i, (2 * ‖d.C j x‖ ^ 2 * ‖d.Nxi i j x‖ ^ 2 +
      4 * ((starRingEnd ℂ) (d.C j x) * d.Nxi i j x).re ^ 2) ≤
      ∑ i, (6 * (1 + t) * (‖d.C j x‖ ^ 2 * (‖d.C j i‖ ^ 2 * (1 / (d.m * d.mass i)) *
        ‖d.C i x‖ ^ 2)) + 6 * (1 + 1 / t) * (‖d.C j x‖ ^ 2 *
          ‖∑ k, d.C j k * d.u i k * d.C k x‖ ^ 2)) :=
    fun j => Finset.sum_le_sum fun i _ => hterm i j
  refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hsum j)
    (by have := hc j; have := hc x; positivity)).trans (le_of_eq ?_)
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- The bare Itô term is `⟨f, 𝒫f⟩_c/B` for `f = D_{·x}`, and it is at most `X`, since `𝒫` is a
Markov kernel reversible for `c` (Ward's identity). -/
private theorem fo_main (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a)
    (hsym : ∀ a b, d.C b a = d.C a b) (hward : ∀ a, ∑ y, ‖d.C y a‖ ^ 2 = d.m * d.mass a)
    {B : ℝ} (hB : 0 < B) (x : Site l) :
    (∑ j, 1 / (B * d.mass j * (d.m * d.mass x) ^ 2) * ‖d.C j x‖ ^ 2 *
          ∑ i, ‖d.C j i‖ ^ 2 * (1 / (d.m * d.mass i)) * ‖d.C i x‖ ^ 2) =
        (∑ i, d.mass i * d.D i x * ∑ k, d.P i k * d.D k x) / B ∧
      (∑ j, 1 / (B * d.mass j * (d.m * d.mass x) ^ 2) * ‖d.C j x‖ ^ 2 *
          ∑ i, ‖d.C j i‖ ^ 2 * (1 / (d.m * d.mass i)) * ‖d.C i x‖ ^ 2) ≤
        ∑ j, 1 / (B * d.mass j * (d.m * d.mass x) ^ 2) * (‖d.C j x‖ ^ 2) ^ 2 := by
  have hcx := (hc x).ne'
  have hm0 := hm.ne'
  set κ := d.m * d.mass x with hκ
  have hκ0 : 0 < κ := mul_pos hm (hc x)
  refine ⟨?_, ?_⟩
  · rw [eq_div_iff hB.ne', Finset.sum_mul]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hcj := (hc j).ne'
    have hci := (hc i).ne'
    simp only [RespData.D, RespData.P, hsym j i]
    field_simp
    rw [hκ]
    ring
  · set A : Site l → ℝ := fun j => ‖d.C j x‖ ^ 2 / d.mass j with hA
    have hrow : ∀ j, ∑ i, ‖d.C j i‖ ^ 2 = d.m * d.mass j := fun j => by
      rw [← hward j]
      exact Finset.sum_congr rfl fun i _ => by rw [hsym]
    have e1 : (∑ j, 1 / (B * d.mass j * κ ^ 2) * ‖d.C j x‖ ^ 2 *
        ∑ i, ‖d.C j i‖ ^ 2 * (1 / (d.m * d.mass i)) * ‖d.C i x‖ ^ 2) =
        ∑ j, ∑ i, ‖d.C j i‖ ^ 2 * (A j * A i) / (B * κ ^ 2 * d.m) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcj := (hc j).ne'
      have hci := (hc i).ne'
      simp only [hA]
      field_simp
    have e2 : ∑ j, ∑ i, ‖d.C j i‖ ^ 2 * (A j * A i) / (B * κ ^ 2 * d.m) ≤
        ∑ j, ∑ i, (‖d.C j i‖ ^ 2 * A j ^ 2 + ‖d.C j i‖ ^ 2 * A i ^ 2) / (2 * (B * κ ^ 2 * d.m)) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h := mul_nonneg (sq_nonneg ‖d.C j i‖) (sq_nonneg (A j - A i))
        have hp : 0 < B * κ ^ 2 * d.m := by positivity
        nlinarith [mul_nonneg h hp.le]
    have e3 : ∑ j, ∑ i, (‖d.C j i‖ ^ 2 * A j ^ 2 + ‖d.C j i‖ ^ 2 * A i ^ 2) /
        (2 * (B * κ ^ 2 * d.m)) = ((∑ j, A j ^ 2 * (d.m * d.mass j)) +
          ∑ i, A i ^ 2 * (d.m * d.mass i)) / (2 * (B * κ ^ 2 * d.m)) := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
      congr 2
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hrow j, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hward i, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1]
    refine e2.trans (le_of_eq ?_)
    rw [e3, ← two_mul, mul_div_mul_left _ _ two_ne_zero, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcj := (hc j).ne'
    simp only [hA]
    field_simp

/-- The correction Itô term: `(∑_jW_jP_j∑_i|(C[u(i)]C)_jx|²)² ≤ 2𝔪ε^{1/3}K²/B` under (13.8)
`‖Cf‖⁴_{4,c} ≤ 2𝔪ε^{1/3}‖f‖₂⁴`, `∑_i|u(i)_k|² ≤ K` ((8.1)), `∑_k|C_kx|² = 𝔪c_x` and `X ≤ 1`. -/
private theorem fo_tau (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a)
    {B e K : ℝ} (hB : 0 < B) (he : 0 ≤ e) (x : Site l)
    (hmix : ∀ f : Site l → ℂ, ∑ k, ‖(d.C *ᵥ f) k‖ ^ 4 / d.mass k ≤
      2 * d.m * e * (∑ k, ‖f k‖ ^ 2) ^ 2)
    (hu : ∀ k, ∑ i, ‖d.u i k‖ ^ 2 ≤ K)
    (hward : ∑ k, ‖d.C k x‖ ^ 2 = d.m * d.mass x)
    (hX1 : ∑ j, 1 / (B * d.mass j * (d.m * d.mass x) ^ 2) * (‖d.C j x‖ ^ 2) ^ 2 ≤ 1) :
    (∑ j, 1 / (B * d.mass j * (d.m * d.mass x) ^ 2) * ‖d.C j x‖ ^ 2 *
        ∑ i, ‖∑ k, d.C j k * d.u i k * d.C k x‖ ^ 2) ^ 2 ≤ 2 * d.m * e * K ^ 2 / B := by
  set κ := d.m * d.mass x with hκ
  have hκ0 : 0 < κ := mul_pos hm (hc x)
  set S4 := ∑ j, (‖d.C j x‖ ^ 2) ^ 2 / d.mass j with hS4
  have hS40 : 0 ≤ S4 := Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hc j).le
  have hX : ∑ j, 1 / (B * d.mass j * κ ^ 2) * (‖d.C j x‖ ^ 2) ^ 2 = S4 / (B * κ ^ 2) := by
    rw [hS4, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by have := (hc j).ne'; field_simp
  have hS4le : S4 ≤ B * κ ^ 2 := by
    rw [hX, div_le_one (by positivity)] at hX1
    exact hX1
  set g : Site l → Site l → ℂ := fun i k => d.u i k * d.C k x with hg
  have hτ : ∀ i j, ∑ k, d.C j k * d.u i k * d.C k x = (d.C *ᵥ g i) j := fun i j => by
    simp only [hg, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ => by ring
  set R : Site l → ℝ := fun i => ∑ k, ‖d.u i k‖ ^ 2 * ‖d.C k x‖ ^ 2 with hR
  have hR0 : ∀ i, 0 ≤ R i := fun i => Finset.sum_nonneg fun k _ => by positivity
  set A : Site l → ℝ := fun i => ∑ j, ‖d.C j x‖ ^ 2 / d.mass j * ‖(d.C *ᵥ g i) j‖ ^ 2 with hA
  set sq := Real.sqrt (S4 * (2 * d.m * e)) with hsq
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have hsq2 : sq ^ 2 = S4 * (2 * d.m * e) := Real.sq_sqrt (by positivity)
  have hAi : ∀ i, A i ≤ sq * R i := fun i => by
    refine fo_le_of_sq (mul_nonneg hsq0 (hR0 i)) ?_
    have h1 := fo_cs hc (fun j => ‖d.C j x‖ ^ 2) (fun j => ‖(d.C *ᵥ g i) j‖ ^ 2 / d.mass j)
    have e1 : ∑ j, ‖d.C j x‖ ^ 2 * (‖(d.C *ᵥ g i) j‖ ^ 2 / d.mass j) = A i :=
      Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ j, d.mass j * (‖(d.C *ᵥ g i) j‖ ^ 2 / d.mass j) ^ 2 =
        ∑ j, ‖(d.C *ᵥ g i) j‖ ^ 4 / d.mass j :=
      Finset.sum_congr rfl fun j _ => by have := (hc j).ne'; field_simp
    have e3 : ∑ k, ‖g i k‖ ^ 2 = R i :=
      Finset.sum_congr rfl fun k _ => by simp only [hg, norm_mul, mul_pow]
    rw [e1, e2] at h1
    refine h1.trans ?_
    calc S4 * ∑ j, ‖(d.C *ᵥ g i) j‖ ^ 4 / d.mass j ≤ S4 * (2 * d.m * e * R i ^ 2) := by
          rw [← e3]
          exact mul_le_mul_of_nonneg_left (hmix (g i)) hS40
      _ = (sq * R i) ^ 2 := by rw [mul_pow, hsq2]; ring
  have hRs : ∑ i, R i ≤ K * κ := by
    have e1 : ∑ i, R i = ∑ k, ‖d.C k x‖ ^ 2 * ∑ i, ‖d.u i k‖ ^ 2 := by
      simp only [hR, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    rw [e1, ← hward, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => by
      rw [mul_comm K]
      exact mul_le_mul_of_nonneg_left (hu k) (sq_nonneg _)
  have hT : (∑ j, 1 / (B * d.mass j * κ ^ 2) * ‖d.C j x‖ ^ 2 *
      ∑ i, ‖∑ k, d.C j k * d.u i k * d.C k x‖ ^ 2) = (∑ i, A i) / (B * κ ^ 2) := by
    simp only [hA, hτ, Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      have := (hc j).ne'
      field_simp
  have hA0 : 0 ≤ ∑ i, A i := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (div_nonneg (sq_nonneg _) (hc j).le) (sq_nonneg _)
  have hAs : ∑ i, A i ≤ sq * (K * κ) := by
    refine (Finset.sum_le_sum fun i _ => hAi i).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hRs hsq0
  rw [hT, div_pow]
  have hBk : 0 < B * κ ^ 2 := by positivity
  rw [div_le_div_iff₀ (by positivity) hB]
  calc (∑ i, A i) ^ 2 * B ≤ (sq * (K * κ)) ^ 2 * B :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA0 hAs 2) hB.le
    _ = S4 * (2 * d.m * e * K ^ 2) * κ ^ 2 * B := by rw [mul_pow, hsq2]; ring
    _ ≤ B * κ ^ 2 * (2 * d.m * e * K ^ 2) * κ ^ 2 * B := by
        gcongr
    _ = 2 * d.m * e * K ^ 2 * (B * κ ^ 2) ^ 2 := by ring

/-! ### Ward's identity at a positive root -/

/-- Ward's identity for a column: `∑_y|C_yx|² = 𝔪c_x` at a positive root of (4.2). -/
private theorem fo_ward_col {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) {E : ℝ}
    (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hν : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (x : Site l) :
    ∑ y, ‖d.C y x‖ ^ 2 = d.m * d.mass x := by
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hmh : d.m * d.h = d.β := mul_div_cancel₀ d.β hm.ne'
  have hHs : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian :=
    hH.sub (isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
  have hGK : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
      diagonal (fun z => (d.β : ℂ) * d.ν z)) * d.G = 1 := by
    have e : fieldPencil H E d.β d.ν = H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
        diagonal (fun z => (d.β : ℂ) * d.ν z) := by
      rw [fieldPencil, ← diagonal_smul]
      rfl
    rw [← e, hG]
    exact mul_nonsing_inv _ hν.1
  have him : ∀ z, ((d.β : ℂ) * d.ν z).im = d.β * d.y z := fun z => Complex.im_ofReal_mul _ _
  have hW := Ward.normalized_resolvent hHs hGK fun z => by
    rw [him]
    exact (mul_pos hβ (hy z)).le
  have hCR : (diagonal fun z => (Real.sqrt ((d.β : ℂ) * d.ν z).im : ℂ)) * d.G *
      (diagonal fun z => (Real.sqrt ((d.β : ℂ) * d.ν z).im : ℂ)) = d.C := by
    ext a b
    have hsq : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    rw [mul_diagonal, diagonal_mul, him, him, Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
    simp only [RespData.C, of_apply]
    push_cast
    linear_combination (Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ) * hsq
  simp only [hCR] at hW
  obtain ⟨hcol, -⟩ := hW
  have hskew : d.C - d.Cᴴ = (2 * Complex.I) • (d.Cᴴ * d.C) := by
    rw [imaginaryPart_apply_coe, star_eq_conjTranspose] at hcol
    ext a b
    rw [Matrix.smul_apply, ← hcol, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.real_smul, smul_eq_mul]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hdiag : (d.C x x).im = d.m * d.mass x := by
    have hGa : d.G x x = d.ν x := by
      rw [hG]
      exact (hν.2.1 x).symm
    have hsq : (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
    have hCa : d.C x x = ((d.β * d.y x : ℝ) : ℂ) * d.ν x := by
      simp only [RespData.C, of_apply, hGa]
      push_cast
      linear_combination (d.β : ℂ) * d.ν x * hsq
    rw [hCa, Complex.im_ofReal_mul]
    change d.β * d.y x * d.y x = d.m * (d.h * d.y x ^ 2)
    rw [← mul_assoc, hmh]
    ring
  have e := congrFun (congrFun hskew x) x
  simp only [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, Matrix.mul_apply,
    smul_eq_mul] at e
  have hsum : ∑ y, star (d.C y x) * d.C y x = ((∑ y, ‖d.C y x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun y _ => by rw [Complex.star_def, Complex.conj_mul']
  rw [hsum] at e
  have e' := congrArg Complex.im e
  simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im,
    Complex.mul_re] at e'
  linarith

/-- `C` is symmetric at a positive root of (4.2) with `H` real symmetric. -/
private theorem fo_sym {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E : ℝ} (d : RespData l) (hν : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (a b : Site l) : d.C b a = d.C a b := by
  have h := root_resolvent_symm hH hHr hν.1 a b
  rw [← hG] at h
  simp only [RespData.C, of_apply, h]
  ring

/-- The data of §13 at a positive root `ν` of (4.2) at `β = γe^{−s}`: a positive root for
`YH` at `YE`, with `𝔪 = 1/(γY)`, `β = Y²γe^{−s}`. -/
private theorem fo_cl_root {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) (p : (Site l → ℝ) × ℝ)
    (ν : Site l → ℂ) (hroot : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν) :
    ((Y : ℂ) • respHam p.1).IsHermitian ∧ (∀ x z, (((Y : ℂ) • respHam p.1) x z).im = 0) ∧
      0 < (clData E γ Y p ν).β ∧ 0 < (clData E γ Y p ν).m ∧
      IsPositiveRoot ((Y : ℂ) • respHam p.1) (Y * E) (clData E γ Y p ν).β
        (clData E γ Y p ν).ν ∧
      (clData E γ Y p ν).G = (fieldPencil ((Y : ℂ) • respHam p.1) (Y * E)
        (clData E γ Y p ν).β (clData E γ Y p ν).ν)⁻¹ := by
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
  set A := fieldPencil (respHam p.1) E (remVar γ p.2) ν with hA
  have hP : fieldPencil ((Y : ℂ) • respHam p.1) (Y * E) (clData E γ Y p ν).β
      (clData E γ Y p ν).ν = (Y : ℂ) • A := by
    ext x z
    simp only [hA, fieldPencil, clData, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      diagonal_apply, Matrix.one_apply]
    split_ifs
    · push_cast
      field_simp
    · push_cast
      ring
  have hmul : ((Y : ℂ) • A) * (((Y⁻¹ : ℝ) : ℂ) • A⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_nonsing_inv _ hroot.1, smul_smul]
    push_cast
    rw [mul_inv_cancel₀ hYc, one_smul]
  have hG : (clData E γ Y p ν).G = (fieldPencil ((Y : ℂ) • respHam p.1) (Y * E)
      (clData E γ Y p ν).β (clData E γ Y p ν).ν)⁻¹ := by
    rw [hP, inv_eq_right_inv hmul]
    rfl
  refine ⟨(gen_herm p.1).smul (show IsSelfAdjoint (Y : ℂ) from Complex.conj_ofReal Y),
    fun x z => ?_, ?_, ?_, ⟨?_, fun x => ?_, fun x => ?_⟩, hG⟩
  · rw [Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, gen_real p.1 x z, mul_zero]
  · change 0 < Y ^ 2 * remVar γ p.2
    have : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
    positivity
  · change 0 < 1 / (γ * Y)
    positivity
  · rw [hP]
    exact Matrix.isUnit_det_of_right_inverse hmul
  · rw [← hG]
    change ν x / (Y : ℂ) = (((Y⁻¹ : ℝ) : ℂ) • A⁻¹) x x
    rw [Matrix.smul_apply, smul_eq_mul, ← hroot.2.1 x]
    push_cast
    rw [div_eq_inv_mul]
  · change 0 < (ν x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (hroot.2.2 x) hY

/-- `‖𝒱f‖₂² ≤ (2V² + 2C²ε)‖f‖₂²` for `𝒱 = diag(v) + B` from `‖v‖_∞ ≤ V` and the bound
`‖B‖_{2,c} ≤ C√ε` of (8.2) with unit weight. -/
private theorem fo_Vc (d : RespData l)
    (hward : ∀ a, ∑ y, ‖d.C y a‖ ^ 2 = d.m * d.mass a) {V Cw ε : ℝ} (hε : 0 ≤ ε)
    (hv : ∀ a, ‖d.v a‖ ≤ V)
    (hBcl : ∀ (w : Site l → ℝ) (A p : ℝ), (∀ x, 0 < w x) → 1 ≤ A → 1 ≤ p →
        (∀ x, ∑ y, ‖(w y / w x : ℝ) * d.C y x‖ ^ 2 ≤ A ^ 2 * (d.m * d.mass x)) →
        (∀ x, ∑ y, ‖(w x / w y : ℝ) * d.C y x‖ ^ 2 ≤ A ^ 2 * (d.m * d.mass x)) →
        ∀ f : Site l → ℂ, wNorm p d.mass (fun x => (w x : ℂ) * (d.B *ᵥ fun y => f y / w y) x) ≤
          Cw * A * Real.sqrt ε * wNorm p d.mass f)
    (f : Site l → ℂ) :
    ∑ k, ‖(d.Vc *ᵥ f) k‖ ^ 2 ≤ (2 * V ^ 2 + 2 * (Cw ^ 2 * ε)) * ∑ k, ‖f k‖ ^ 2 := by
  have hw1 : ∀ x, ∑ y, ‖((1 : ℝ) / (1 : ℝ) : ℝ) * d.C y x‖ ^ 2 ≤ 1 ^ 2 * (d.m * d.mass x) :=
    fun x => by
      simp only [div_one, Complex.ofReal_one, one_mul, one_pow]
      exact (hward x).le
  have hB := hBcl (fun _ => 1) 1 2 (fun _ => one_pos) le_rfl one_le_two hw1 hw1 f
  simp only [Complex.ofReal_one, one_mul, div_one, mul_one, fo_w2] at hB
  have hB2 : ∑ k, ‖(d.B *ᵥ f) k‖ ^ 2 ≤ Cw ^ 2 * ε * ∑ k, ‖f k‖ ^ 2 := by
    have h0 : 0 ≤ ∑ k, ‖(d.B *ᵥ f) k‖ ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    have h1 : 0 ≤ ∑ k, ‖f k‖ ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hB 2
    rwa [Real.sq_sqrt h0, mul_pow, mul_pow, Real.sq_sqrt hε, Real.sq_sqrt h1] at h2
  have hV0 : 0 ≤ V := (norm_nonneg _).trans (hv (Classical.arbitrary _))
  have hpt : ∀ k, ‖(d.Vc *ᵥ f) k‖ ^ 2 ≤ 2 * (V ^ 2 * ‖f k‖ ^ 2) + 2 * ‖(d.B *ᵥ f) k‖ ^ 2 :=
    fun k => by
      have e : (d.Vc *ᵥ f) k = d.v k * f k + (d.B *ᵥ f) k := by
        simp only [RespData.Vc, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
      rw [e]
      have h1 : ‖d.v k * f k‖ ≤ V * ‖f k‖ := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hv k) (norm_nonneg _)
      have h2 := norm_add_le (d.v k * f k) ((d.B *ᵥ f) k)
      have h3 : ‖d.v k * f k + (d.B *ᵥ f) k‖ ≤ V * ‖f k‖ + ‖(d.B *ᵥ f) k‖ := h2.trans (by linarith)
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h3 2, sq_nonneg (V * ‖f k‖ - ‖(d.B *ᵥ f) k‖)]
  refine (Finset.sum_le_sum fun k _ => hpt k).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  nlinarith [hB2]

/-! ### The fourth test in the units of §13 -/

/-- The real algebra of Itô's formula for `X = b∑_j(P_jQ_j)²` with weights `W_j = bQ_j²` and
`b'/b = 3 − r`: the noise is `Ξ_i − 2a_iX` with `Ξ_i = 4∑_jW_jP_jρ_ij`, and the drift is
`−(1 + r)X − 2vX + E + I − 2∑_ia_iΞ_i + 3(∑_ia_i²)X`. -/
private theorem fo_ring {ι : Type*} [Fintype ι] (b r vx : ℝ) (Q P Ev W a : ι → ℝ)
    (ρ w : ι → ι → ℝ) (hW : ∀ j, b * Q j ^ 2 = W j) :
    (∀ i, b * ∑ j, ((2 * Q j * ρ i j - a i * (P j * Q j)) * (P j * Q j) +
        P j * Q j * (2 * Q j * ρ i j - a i * (P j * Q j))) =
      4 * (∑ j, W j * P j * ρ i j) - 2 * a i * ∑ j, W j * P j ^ 2) ∧
    b * (∑ j, (((-2 - vx) * (P j * Q j) + 2 * Q j * Ev j +
          Q j * ∑ i, (w i j - 2 * a i * ρ i j + a i ^ 2 * P j)) * (P j * Q j) +
        P j * Q j * ((-2 - vx) * (P j * Q j) + 2 * Q j * Ev j +
          Q j * ∑ i, (w i j - 2 * a i * ρ i j + a i ^ 2 * P j)) +
        ∑ i, (2 * Q j * ρ i j - a i * (P j * Q j)) * (2 * Q j * ρ i j - a i * (P j * Q j)))) +
      b * (3 - r) * ∑ j, P j * Q j * (P j * Q j) =
    -(1 + r) * (∑ j, W j * P j ^ 2) - 2 * vx * (∑ j, W j * P j ^ 2) +
      4 * (∑ j, W j * P j * Ev j) + (∑ j, W j * ∑ i, (2 * P j * w i j + 4 * ρ i j ^ 2)) -
      2 * (∑ i, a i * (4 * ∑ j, W j * P j * ρ i j)) +
      3 * (∑ i, a i ^ 2) * ∑ j, W j * P j ^ 2 := by
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [← hW j]; ring
  · have e1 : ∑ i, a i * (4 * ∑ j, W j * P j * ρ i j) =
        ∑ j, W j * (4 * P j * ∑ i, a i * ρ i j) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [e1]
    have e2 : ∀ (c : ℝ) (f : ι → ℝ), c * ∑ j, f j = ∑ j, c * f j := fun c f => Finset.mul_sum ..
    rw [e2 b, e2 (b * (3 - r)), e2 (-(1 + r)), e2 (2 * vx), e2 4, e2 2, e2 (3 * ∑ i, a i ^ 2)]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have s1 : ∑ i, (w i j - 2 * a i * ρ i j + a i ^ 2 * P j) =
        (∑ i, w i j) - 2 * (∑ i, a i * ρ i j) + P j * ∑ i, a i ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have s2 : ∑ i, (2 * Q j * ρ i j - a i * (P j * Q j)) * (2 * Q j * ρ i j - a i * (P j * Q j)) =
        4 * Q j ^ 2 * (∑ i, ρ i j ^ 2) - 4 * Q j ^ 2 * P j * (∑ i, a i * ρ i j) +
          P j ^ 2 * Q j ^ 2 * ∑ i, a i ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have s3 : ∑ i, (2 * P j * w i j + 4 * ρ i j ^ 2) =
        2 * P j * (∑ i, w i j) + 4 * ∑ i, ρ i j ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [s1, s2, s3, ← hW j]
    ring

/-- Itô's formula for `X` at a state of a branch without gap, in the data of §13: with
`W_j = 1/(Bc_j(𝔪c_x)²)`, `P_j = |C_jx|²`, `ρ_ij = Re(C̄_jxN(i)_jx)` and `a_i = Im u(i)_x`,
`X = ∑_jW_jP_j²`, `n_iX = 4∑_jW_jP_jρ_ij − 2a_iX` and the drift of `X` is
`−(1 + B'/B)X − 2Im v_x X + 4∑_jW_jP_jRe(C̄_jx(C𝒱C)_jx) + ∑_jW_j∑_i(2P_j|N(i)_jx|² + 4ρ_ij²)
− 2∑_ia_i(4∑_jW_jP_jρ_ij) + 3∑_ia_i² X`. -/
private theorem fo_Xc {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (hinv : IsUnit (1 - (branchCl E γ Y ν p).Qd).det) (B : ℝ → ℝ) (hB : 0 < B p.2)
    (hBd : DifferentiableAt ℝ B p.2) (x : Site l) :
    let d := branchCl E γ Y ν p
    let W : Site l → ℝ := fun j => 1 / (B p.2 * d.mass j * (d.m * d.mass x) ^ 2)
    let P : Site l → ℝ := fun j => ‖d.C j x‖ ^ 2
    let ρ : Site l → Site l → ℝ := fun i j => ((starRingEnd ℂ) (d.C j x) * d.Nxi i j x).re
    let a : Site l → ℝ := fun i => (d.u i x).im
    fourthX E γ Y ν B x p = ∑ j, W j * P j ^ 2 ∧
    (∀ i, noiseCoef γ (fun p' => (fourthX E γ Y ν B x p' : ℂ)) p i =
      ((4 * (∑ j, W j * P j * ρ i j) - 2 * a i * ∑ j, W j * P j ^ 2 : ℝ) : ℂ)) ∧
    (gen γ (fun p' => (fourthX E γ Y ν B x p' : ℂ)) p).re =
      -(1 + deriv B p.2 / B p.2) * (∑ j, W j * P j ^ 2) -
        2 * (d.v x).im * (∑ j, W j * P j ^ 2) +
        4 * (∑ j, W j * P j * ((starRingEnd ℂ) (d.C j x) * (d.C * d.Vc * d.C) j x).re) +
        (∑ j, W j * ∑ i, (2 * P j * ‖d.Nxi i j x‖ ^ 2 + 4 * ρ i j ^ 2)) -
        2 * (∑ i, a i * (4 * ∑ j, W j * P j * ρ i j)) +
        3 * (∑ i, a i ^ 2) * ∑ j, W j * P j ^ 2 := by
  intro d W P ρ a
  obtain ⟨hC, hQ, -, -, hmass⟩ := branchCl_scale (E := E) hγ hY ν p
  obtain ⟨-, -, hu, -, hN, -, hv, hVc⟩ := branchCl_unitFree (E := E) hγ hY ν p
  have hinv' : IsUnit (1 - (branchData (1 / γ) E γ ν p).Qd).det := by rw [← hQ]; exact hinv
  obtain ⟨hn, hg⟩ := fo_X hγ hY hν hp hinv' B hB hBd x
  rw [← hC, ← hN, ← hu] at hn
  rw [← hC, ← hN, ← hu, ← hv, ← hVc] at hg
  set b := Real.exp (3 * p.2) / (γ ^ 4 * Y * B p.2) with hb
  set Q : Site l → ℝ := fun j => (ν p j).im⁻¹ * ((ν p x).im⁻¹ * (ν p x).im⁻¹) with hQd
  have hy : ∀ a, 0 < (ν p a).im := (hν.2.2 p hp).2.2
  have hW : ∀ j, b * Q j ^ 2 = W j := fun j => by
    have hyj := (hy j).ne'
    have hyx := (hy x).ne'
    have he := (Real.exp_pos p.2).ne'
    have hB0 := hB.ne'
    have hγ0 := hγ.ne'
    have hY0 := hY.ne'
    have e3 : Real.exp (3 * p.2) = Real.exp p.2 ^ 3 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    simp only [hb, hQd, W, d, branchCl, clData, RespData.mass, RespData.h, RespData.y,
      Complex.div_ofReal_im, remVar, Real.exp_neg, e3]
    field_simp
  have hr := fo_ring b (deriv B p.2 / B p.2) (d.v x).im Q P
    (fun j => ((starRingEnd ℂ) (d.C j x) * (d.C * d.Vc * d.C) j x).re) W a ρ
    (fun i j => ‖d.Nxi i j x‖ ^ 2) hW
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [fo_X_eq hγ hY ν B x p hy, ← hC, ← hb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hW j]
    simp only [P, hQd]
    ring
  · rw [hn i, Complex.ofReal_inj]
    exact hr.1 i
  · rw [hg, Complex.ofReal_re]
    exact hr.2

/-- `−2∑fg ≤ ∑f² + ∑g²`. -/
private theorem fo_cross (f g : Site l → ℝ) :
    -(2 * ∑ i, f i * g i) ≤ (∑ i, f i ^ 2) + ∑ i, g i ^ 2 := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (f i + g i)]

/-- `(A − 2bX)² ≤ 2A² + 8b²` for `0 ≤ X ≤ 1`. -/
private theorem fo_noise_pt {X : ℝ} (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (A b : ℝ) :
    (A - 2 * b * X) ^ 2 ≤ 2 * A ^ 2 + 8 * b ^ 2 := by
  have hX2 : X ^ 2 ≤ 1 := pow_le_one₀ hX0 hX1
  nlinarith [sq_nonneg (A + 2 * b * X), mul_le_mul_of_nonneg_left hX2 (sq_nonneg b)]

/-- The closing arithmetic of the drift bound: the drift identity of `X` and the error bounds
give `drift X ≤ −(1 + r)X + 6M + θ` once `(40C + K + 6)(1 + Λ)t ≤ θ`. -/
private theorem fo_final {g X r v E2 It Ms Ts cr Sa Xi t Λ Cw K0 θ : ℝ}
    (hg : g = -(1 + r) * X - 2 * v * X + E2 + It - 2 * cr + 3 * Sa * X)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hv : |v| ≤ Cw * (1 + Λ) * t) (hE : E2 ≤ 10 * Cw * (1 + Λ) * t)
    (hI : It ≤ 6 * (1 + t) * Ms + 6 * (1 + 1 / t) * Ts) (hMs : Ms ≤ X)
    (hTs : Ts ≤ 2 * Cw * t ^ 2) (hcr : -(2 * cr) ≤ Sa + Xi) (hXi : Xi ≤ K0 * t)
    (hSa0 : 0 ≤ Sa) (hSa : Sa ≤ Cw * t) (ht0 : 0 < t) (ht1 : t ≤ 1) (hΛ : 0 ≤ Λ)
    (hCw : 0 ≤ Cw) (hK0 : 0 ≤ K0) (hδ : (40 * Cw + K0 + 6) * ((1 + Λ) * t) ≤ θ) :
    g ≤ -(1 + r) * X + 6 * Ms + θ := by
  have h1 : -(2 * v * X) ≤ 2 * (Cw * (1 + Λ) * t) := by
    have a1 : -v * X ≤ |v| * X := mul_le_mul_of_nonneg_right (neg_le_abs v) hX0
    have a2 : |v| * X ≤ |v| := mul_le_of_le_one_right (abs_nonneg v) hX1
    linarith
  have h2 : t * Ms ≤ t := mul_le_of_le_one_right ht0.le (hMs.trans hX1)
  have h3 : (1 + 1 / t) * Ts ≤ 4 * Cw * t := by
    have hpos : 0 < 1 + 1 / t := by positivity
    have a1 := mul_le_mul_of_nonneg_left hTs hpos.le
    have a2 : (1 + 1 / t) * (2 * Cw * t ^ 2) = 2 * Cw * t ^ 2 + 2 * Cw * t := by
      field_simp
    have a3 : Cw * t ^ 2 ≤ Cw * t := by
      have := mul_le_mul_of_nonneg_left (pow_le_of_le_one ht0.le ht1 two_ne_zero) hCw
      simpa using this
    linarith
  have h4 : Sa * X ≤ Sa := mul_le_of_le_one_right hSa0 hX1
  have h5 : 12 * (Cw * (1 + Λ) * t) + 28 * (Cw * t) + 6 * t + K0 * t ≤
      (40 * Cw + K0 + 6) * ((1 + Λ) * t) := by
    nlinarith [mul_nonneg (mul_nonneg hCw hΛ) ht0.le, mul_nonneg (mul_nonneg hK0 hΛ) ht0.le,
      mul_nonneg hΛ ht0.le]
  have h6 : 6 * (1 + t) * Ms = 6 * Ms + 6 * (t * Ms) := by ring
  have h7 : 6 * (1 + 1 / t) * Ts = 6 * ((1 + 1 / t) * Ts) := by ring
  have h8 : 3 * Sa * X = 3 * (Sa * X) := by ring
  rw [hg]
  linarith

/-- (13.17) at a branch without gap, column `x`, barrier `B(s) ≥ J`: for
`X = (βK/(By_x²))∑_j|G_jx|⁴` and `f = D_{·x}`, `drift X ≤ −(1 + B'/B)X + 6⟨f, 𝒫f⟩_c/B + θ`
once `(1 + Λ)b₀^{1/3} ≤ δ_θ`, and `sd X ≲ b₀^{1/6}`, `b₀ = B/K`, `Λ = log 𝔟`. -/
theorem cl_fourth (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧
    ∀ θ : ℝ, 0 < θ → ∃ δ : ℝ, 0 < δ ∧
    ∀ (l : ℕ) [NeZero l] (E γ Y 𝔟 : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
      (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ) (B : ℝ → ℝ) (x : Site l),
    BranchState E γ Y a C₀ 𝔟 ν U p → 0 < B p.2 → DifferentiableAt ℝ B p.2 →
    (branchCl E γ Y ν p).J 0 ≤ B p.2 →
    (1 + Real.log 𝔟) * (B p.2 / (branchCl E γ Y ν p).m) ^ (1 / 3 : ℝ) ≤ δ →
    let d := branchCl E γ Y ν p
    let X := fourthX E γ Y ν B x
    (gen γ (fun p' => (X p' : ℂ)) p).re ≤
        -(1 + deriv B p.2 / B p.2) * X p +
          6 * (∑ i, d.mass i * d.D i x * ∑ k, d.P i k * d.D k x) / B p.2 + θ ∧
      ∑ j, ‖noiseCoef γ (fun p' => (X p' : ℂ)) p j‖ ^ 2 ≤ C * (B p.2 / d.m) ^ (1 / 3 : ℝ) := by
  obtain ⟨Cw, hCw, hW⟩ := warm_inverse C₀ a hC₀ ha
  obtain ⟨CM, hCM, hMix⟩ := cl_mixed
  set K0 := 16 * CM ^ 2 * C₀ ^ 2 with hK0
  have hK00 : 0 ≤ K0 := by positivity
  refine ⟨2 * K0 + 8 * Cw + 1, by positivity, fun θ hθ => ?_⟩
  set Cd := 40 * Cw + K0 + 6 with hCd
  have hCd0 : 0 < Cd := by positivity
  refine ⟨min 1 (θ / Cd), lt_min one_pos (div_pos hθ hCd0), ?_⟩
  intro l _ E γ Y 𝔟 ν U p B x hst hB hBd hJB hδ
  obtain ⟨hγ, hY, h𝔟, hν, hp, hinv, hsize⟩ := hst
  dsimp only
  set d := branchCl E γ Y ν p with hd
  obtain ⟨hH, hHr, hβ, hm, hroot, hG⟩ := fo_cl_root (E := E) hγ hY p (ν p) (hν.2.2 p hp)
  change 0 < d.β at hβ
  change 0 < d.m at hm
  change IsPositiveRoot ((Y : ℂ) • respHam p.1) (Y * E) d.β d.ν at hroot
  change d.G = (fieldPencil ((Y : ℂ) • respHam p.1) (Y * E) d.β d.ν)⁻¹ at hG
  have hc : ∀ a, 0 < d.mass a := fun a => mul_pos (div_pos hβ hm) (pow_pos (hroot.2.2 a) 2)
  have hsym := fo_sym hH hHr d hroot hG
  have hward := fo_ward_col hH d hm hβ hroot hG
  obtain ⟨hu, hξ, -, -, -, hv, hBcl⟩ :=
    hW l ((Y : ℂ) • respHam p.1) (Y * E) 𝔟 d hH hHr hβ hm h𝔟 hroot hG hinv hsize
  obtain ⟨hmix4, hmixM⟩ := hMix l ((Y : ℂ) • respHam p.1) (Y * E) d hH hHr hβ hm hroot hG
  obtain ⟨hXe, hn, hg⟩ := fo_Xc hγ hY hν hp hinv.1 B hB hBd x
  beta_reduce at hXe hn hg
  rw [← hd] at hXe hn hg
  rw [hXe]
  -- the scales `ε = J₀/𝔪`, `t = b₀^{1/3}`, `e = ε^{1/3}`, `Λ = log 𝔟`
  set ε := d.J 0 / d.m with hε
  set t := (B p.2 / d.m) ^ (1 / 3 : ℝ) with ht
  set e := ε ^ (1 / 3 : ℝ) with he
  set Λ := Real.log 𝔟 with hΛ
  have hΛ0 : 0 < Λ := Real.log_pos h𝔟
  have hJ0 : 0 ≤ d.J 0 := by
    have h := le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove x
    refine le_trans (Finset.sum_nonneg fun b _ => ?_) h
    rw [mul_zero, pow_zero, mul_one]
    exact mul_nonneg (hc b).le (sq_nonneg _)
  have hε0 : 0 ≤ ε := div_nonneg hJ0 hm.le
  have hεb : ε ≤ B p.2 / d.m := div_le_div_of_nonneg_right hJB hm.le
  have hb0 : 0 < B p.2 / d.m := div_pos hB hm
  have ht0 : 0 < t := Real.rpow_pos_of_pos hb0 _
  have ht3 : t ^ 3 = B p.2 / d.m := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
    norm_num
  have ht1 : t ≤ 1 := by
    have h1 : t ≤ (1 + Λ) * t := le_mul_of_one_le_left ht0.le (by linarith)
    exact h1.trans (hδ.trans (min_le_left _ _))
  have htδ : (1 + Λ) * t ≤ θ / Cd := hδ.trans (min_le_right _ _)
  have he0 : 0 ≤ e := Real.rpow_nonneg hε0 _
  have het : e ≤ t := Real.rpow_le_rpow hε0 hεb (by norm_num)
  have hεt3 : ε ≤ t ^ 3 := ht3 ▸ hεb
  have hεt : ε ≤ t := hεt3.trans (pow_le_of_le_one ht0.le ht1 (by norm_num))
  have hsε : Real.sqrt ε ≤ t := by
    rw [show t = Real.sqrt (t ^ 2) from (Real.sqrt_sq ht0.le).symm]
    exact Real.sqrt_le_sqrt (hεt3.trans (pow_le_pow_of_le_one ht0.le ht1 (by norm_num)))
  have hmeB : d.m * e * ε ^ 2 / B p.2 ≤ t ^ 4 := by
    have hB' : B p.2 = d.m * t ^ 3 := by rw [ht3]; field_simp
    rw [hB', div_le_iff₀ (by positivity)]
    have h1 : e * ε ^ 2 ≤ t * (t ^ 3) ^ 2 :=
      mul_le_mul het (pow_le_pow_left₀ hε0 hεt3 2) (sq_nonneg _) ht0.le
    calc d.m * e * ε ^ 2 = d.m * (e * ε ^ 2) := by ring
      _ ≤ d.m * (t * (t ^ 3) ^ 2) := mul_le_mul_of_nonneg_left h1 hm.le
      _ = t ^ 4 * (d.m * t ^ 3) := by ring
  -- the ratio `X ≤ J₀/B ≤ 1`
  have hX1 := (fo_X_le d hm hc hsym hB x).trans ((div_le_one hB).2 hJB)
  set Xs := ∑ j, 1 / (B p.2 * d.mass j * (d.m * d.mass x) ^ 2) * (‖d.C j x‖ ^ 2) ^ 2 with hXs
  have hX0 : 0 ≤ Xs := Finset.sum_nonneg fun j _ => by have := hc j; have := hc x; positivity
  -- (13.8) in sum form
  have hmixS : ∀ f : Site l → ℂ, ∑ k, ‖(d.C *ᵥ f) k‖ ^ 4 / d.mass k ≤
      2 * d.m * e * (∑ k, ‖f k‖ ^ 2) ^ 2 := fun f => by
    have h := hmix4 f
    rw [fo_w4 hc, fo_w2, show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
      Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)] at h
    exact h
  -- the noise part `Ξ` of `n_iX`
  have hM2 : (CM * Real.sqrt d.m * ε ^ (1 / 6 : ℝ)) ^ 2 = CM ^ 2 * d.m * e := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hm.le, he, ← Real.rpow_natCast (ε ^ (1 / 6 : ℝ)) 2,
      ← Real.rpow_mul hε0]
    norm_num
  have hΞ := fo_xi d hm hc hsym hB x hξ hmixM
  rw [hM2] at hΞ
  have hΞt : ∑ i, (4 * ∑ j, 1 / (B p.2 * d.mass j * (d.m * d.mass x) ^ 2) * ‖d.C j x‖ ^ 2 *
      ((starRingEnd ℂ) (d.C j x) * d.Nxi i j x).re) ^ 2 ≤ K0 * t := by
    refine hΞ.trans ?_
    have hX2 : Xs ^ 2 ≤ 1 := pow_le_one₀ hX0 hX1
    calc 16 * (CM ^ 2 * d.m * e) * C₀ ^ 2 / d.m * Xs ^ 2 = K0 * e * Xs ^ 2 := by
          rw [hK0]; field_simp
      _ ≤ K0 * e * 1 := mul_le_mul_of_nonneg_left hX2 (by positivity)
      _ ≤ K0 * t := by rw [mul_one]; exact mul_le_mul_of_nonneg_left het hK00
  -- the innovations `a_i = Im u(i)_x`
  have hSa : ∑ i, (d.u i x).im ^ 2 ≤ Cw * t := by
    refine (Finset.sum_le_sum fun i _ => ?_).trans ((hu x).trans
      (mul_le_mul_of_nonneg_left hεt hCw.le))
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
  have hSa0 : 0 ≤ ∑ i, (d.u i x).im ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  -- the drift `v`
  have hvx : |(d.v x).im| ≤ Cw * (1 + Λ) * t :=
    (Complex.abs_im_le_norm _).trans ((hv x).trans
      (mul_le_mul_of_nonneg_left hsε (by positivity)))
  -- the term with `𝒱`
  have hL := fo_Vc d hward hε0 hv hBcl
  set L := 2 * (Cw * (1 + Λ) * Real.sqrt ε) ^ 2 + 2 * (Cw ^ 2 * ε) with hLd
  have hL0 : 0 ≤ L := by positivity
  have hLb : L ≤ 4 * Cw ^ 2 * (1 + Λ) ^ 2 * ε := by
    rw [hLd, mul_pow, mul_pow, Real.sq_sqrt hε0]
    have h1 : (1 : ℝ) ≤ (1 + Λ) ^ 2 := one_le_pow₀ (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg Cw) hε0)
    linarith only [h2]
  have hE := fo_E d hm hc hB he0 x hmixS hL (hward x) hX1
  have hE2 : 4 * ∑ j, 1 / (B p.2 * d.mass j * (d.m * d.mass x) ^ 2) * ‖d.C j x‖ ^ 2 *
      ((starRingEnd ℂ) (d.C j x) * (d.C * d.Vc * d.C) j x).re ≤ 10 * Cw * (1 + Λ) * t := by
    set E2 := 4 * ∑ j, 1 / (B p.2 * d.mass j * (d.m * d.mass x) ^ 2) * ‖d.C j x‖ ^ 2 *
      ((starRingEnd ℂ) (d.C j x) * (d.C * d.Vc * d.C) j x).re
    have hK : 0 ≤ 10 * Cw * (1 + Λ) * t := by positivity
    have h4 : |E2| ^ 4 ≤ (10 * Cw * (1 + Λ) * t) ^ 4 := by
      rw [(show Even 4 from ⟨2, rfl⟩).pow_abs]
      refine hE.trans ?_
      have hL2 : L ^ 2 ≤ (4 * Cw ^ 2 * (1 + Λ) ^ 2 * ε) ^ 2 := pow_le_pow_left₀ hL0 hLb 2
      calc 512 * d.m * e * L ^ 2 / B p.2 ≤
          512 * d.m * e * (4 * Cw ^ 2 * (1 + Λ) ^ 2 * ε) ^ 2 / B p.2 := by gcongr
        _ = 8192 * Cw ^ 4 * (1 + Λ) ^ 4 * (d.m * e * ε ^ 2 / B p.2) := by ring
        _ ≤ 8192 * Cw ^ 4 * (1 + Λ) ^ 4 * t ^ 4 := by gcongr
        _ ≤ (10 * Cw * (1 + Λ) * t) ^ 4 := by
          rw [mul_pow, mul_pow, mul_pow]
          gcongr
          norm_num
    exact (le_abs_self _).trans ((pow_le_pow_iff_left₀ (abs_nonneg _) hK (by norm_num)).1 h4)
  -- the Itô term
  have hI := fo_ito d hm hc hinv.1 hB ht0 x
  obtain ⟨hMe, hMs⟩ := fo_main d hm hc hsym hward hB x
  have hT := fo_tau d hm hc hB he0 x hmixS hu (hward x) hX1
  have hTs : ∑ j, 1 / (B p.2 * d.mass j * (d.m * d.mass x) ^ 2) * ‖d.C j x‖ ^ 2 *
      ∑ i, ‖∑ k, d.C j k * d.u i k * d.C k x‖ ^ 2 ≤ 2 * Cw * t ^ 2 := by
    refine fo_le_of_sq (by positivity) (hT.trans ?_)
    calc 2 * d.m * e * (Cw * ε) ^ 2 / B p.2 = 2 * Cw ^ 2 * (d.m * e * ε ^ 2 / B p.2) := by ring
      _ ≤ 2 * Cw ^ 2 * t ^ 4 := by gcongr
      _ ≤ 2 * Cw ^ 2 * t ^ 4 + 2 * Cw ^ 2 * t ^ 4 := le_add_of_nonneg_right (by positivity)
      _ = (2 * Cw * t ^ 2) ^ 2 := by ring
  -- the cross term
  have hcr' := fo_cross (fun i => (d.u i x).im) (fun i => 4 * ∑ j, 1 / (B p.2 * d.mass j *
    (d.m * d.mass x) ^ 2) * ‖d.C j x‖ ^ 2 * ((starRingEnd ℂ) (d.C j x) * d.Nxi i j x).re)
  beta_reduce at hcr'
  have hδ' : (40 * Cw + K0 + 6) * ((1 + Λ) * t) ≤ θ := by
    have := mul_le_mul_of_nonneg_left htδ hCd0.le
    rwa [mul_div_cancel₀ _ hCd0.ne'] at this
  refine ⟨?_, ?_⟩
  · have h := fo_final hg hX0 hX1 hvx hE2 hI hMs hTs hcr' hΞt hSa0 hSa ht0 ht1 hΛ0.le hCw.le
      hK00 hδ'
    rw [hMe] at h
    refine h.trans (le_of_eq ?_)
    ring
  · simp only [hn, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    refine (Finset.sum_le_sum fun i _ => fo_noise_pt hX0 hX1 _ _).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith

end Anderson2D.Evol
