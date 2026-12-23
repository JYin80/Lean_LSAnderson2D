module

public import Anderson2D.Native.RegResponse
public import Anderson2D.Native.Drift
public import Anderson2D.Native.Initial
public import Anderson2D.Native.TwoCopy
public import Anderson2D.Native.Budget
public import Anderson2D.Native.Contact
public import Anderson2D.Native.Interval1
public import Anderson2D.Native.Interval2Reg
public import Anderson2D.Native.History
public import Anderson2D.Native.Shift
public import Anderson2D.Native.Rows
public import Anderson2D.Native.RootAnalytic
public import Anderson2D.Flow.SourceGen
public import Anderson2D.Flow.GridStep
public import Anderson2D.Grid.Trunc
public import Anderson2D.Host.Spatial
public import Anderson2D.Native.Variation
public import Anderson2D.Native.VariationPair
public import Anderson2D.Native.Moment
public import Anderson2D.Flow.LowMomentsNode

/-!
# The energy bound of the two-copy process on the grid

(40.16) [ct:energy] on a grid of nodes: on the good event the energy at the last node is at most
the energy and `A·V·J` at the start node plus `C_*·V` times the elapsed time, up to `ε`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Native

variable {L : ℕ} [NeZero L]

/-- The regularized state of the history at node `k`. -/
def ctNode (Y E δ γ : ℝ) {n : ℕ} (g : GridNodes n) (k₀ k₁ : Fin (n + 1))
    (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ))
    (ω : GridSpace (Site L) n fun _ => Site L → ℝ) (k : ℕ) : RespData L :=
  ctRegState Y E δ γ (gridTime g k) (ctHistPot Y γ g k₀ k₁ Φ ω k) (ctHistStr Y γ g k₀ k₁ Φ ω)
    (-Complex.I)

/-- The good event on the grid: `A` and the tests at every node of `[k₁, n]`. -/
def ctGood (Y E δ γ : ℝ) {n : ℕ} (g : GridNodes n) (k₀ k₁ : Fin (n + 1))
    (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ))
    (A : Set (GridSpace (Site L) n fun _ => Site L → ℝ)) (q env C₀ Cn : ℝ) (o : ℕ)
    (Gr : ℕ → CellGrid L) : Set (GridSpace (Site L) n fun _ => Site L → ℝ) :=
  A ∩ {ω | ∀ k : ℕ, (k₁ : ℕ) ≤ k → k ≤ n →
    CtRegTests (ctNode Y E δ γ g k₀ k₁ Φ ω k) q env C₀ Cn o (Gr k)}

/-! ### The root of (40.6) [ct:ward] as a smooth function of potential, strengths and `η` -/

omit [NeZero L] in
/-- At `z = −i` the pencil of (40.6) depends on the strengths and `δ` only through `a + δ`. -/
private lemma energy_pencil_shift (H : Matrix (Site L) (Site L) ℝ) (a : Site L → ℝ)
    (E δ η c : ℝ) (ν : Site L → ℂ) :
    ctPencil H a E δ η (-Complex.I) ν =
      ctPencil H (fun x => a x + c) E (δ - c) η (-Complex.I) ν := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [ctPencil]
    ring
  · simp [ctPencil, h]

/-- The root of (40.6) at `z = −i` is unchanged by `(a, δ) ↦ (a + c, δ − c)`. -/
private lemma energy_root_shift (H : Matrix (Site L) (Site L) ℝ) (a : Site L → ℝ)
    (E δ η c : ℝ) :
    ctRoot H a E δ η (-Complex.I) = ctRoot H (fun x => a x + c) E (δ - c) η (-Complex.I) := by
  have h : IsCtRoot H a E δ η (-Complex.I) =
      IsCtRoot H (fun x => a x + c) E (δ - c) η (-Complex.I) := by
    funext ν
    simp only [IsCtRoot, ← energy_pencil_shift]
  unfold ctRoot
  rw [h]

/-- The torus Hamiltonian is symmetric. -/
private lemma energy_torusHam_symm (v : Site L → ℝ) : (torusHam L v).IsSymm := by
  have hhop : ((hopping L).map Complex.re)ᵀ = (hopping L).map Complex.re := by
    ext x y
    have h₁ : ∀ e : Site L, (x = y + e) ↔ (y = x - e) := fun e => by
      constructor <;> rintro rfl <;> abel
    have h₂ : ∀ e : Site L, (x = y - e) ↔ (y = x + e) := fun e => by
      constructor <;> rintro rfl <;> abel
    simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
    ring_nf
  unfold Matrix.IsSymm
  simp only [torusHam, Matrix.transpose_add, hhop, Matrix.diagonal_transpose]

/-- The root of (40.6) at `z = −i`, as a function of ((potential, strengths), `η`). -/
def energy_root (E δ : ℝ) (p : ((Site L → ℝ) × (Site L → ℝ)) × ℝ) : Site L → ℂ :=
  ctRoot (torusHam L p.1.1) p.1.2 E δ p.2 (-Complex.I)

section JointRoot

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

open scoped ContDiff

/-- The strengths as an imaginary diagonal, as a continuous real-linear map. -/
def energy_im : (Site L → ℝ) →L[ℝ] (Site L → ℂ) :=
  ContinuousLinearMap.pi fun x =>
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) Complex.I).comp
      (ContinuousLinearMap.proj x)

/-- The pencil of (40.6) at `z = −i` as a function of (((potential, strengths), `η`), `ν`). -/
def energy_pen (E δ : ℝ) (u : (((Site L → ℝ) × (Site L → ℝ)) × ℝ) × (Site L → ℂ)) :
    Matrix (Site L) (Site L) ℂ :=
  rootSmooth_base 0 E δ +
    rootSmooth_dg (rootSmooth_cv u.1.1.1 - energy_im u.1.1.2 - u.1.2 • u.2)

/-- The equation `ν − diag (pencil)⁻¹ = 0` of (40.6) at `z = −i`. -/
def energy_eq (E δ : ℝ) (u : (((Site L → ℝ) × (Site L → ℝ)) × ℝ) × (Site L → ℂ)) :
    Site L → ℂ :=
  u.2 - rootSmooth_dgo (Ring.inverse (energy_pen E δ u))

/-- The pencil of (40.6) at `z = −i` in the form `energy_pen`. -/
private lemma energy_pencil_eq (E δ η : ℝ) (v a : Site L → ℝ) (ν : Site L → ℂ) :
    ctPencil (torusHam L v) a E δ η (-Complex.I) ν = energy_pen E δ (((v, a), η), ν) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [ctPencil, energy_pen, rootSmooth_base, torusHam, rootSmooth_dg, rootSmooth_cv,
      energy_im, Matrix.diagonalLinearMap]
    ring
  · simp [ctPencil, energy_pen, rootSmooth_base, torusHam, rootSmooth_dg, h,
      Matrix.diagonalLinearMap]

/-- The pencil is smooth in (((potential, strengths), `η`), `ν`). -/
private lemma energy_pen_contDiff (E δ : ℝ) : ContDiff ℝ ∞ (energy_pen (L := L) E δ) := by
  unfold energy_pen
  fun_prop

/-- The equation of (40.6) is smooth where the pencil is invertible. -/
private lemma energy_eq_contDiffAt (E δ : ℝ)
    (u : (((Site L → ℝ) × (Site L → ℝ)) × ℝ) × (Site L → ℂ)) (hu : IsUnit (energy_pen E δ u)) :
    ContDiffAt ℝ ∞ (energy_eq E δ) u := by
  obtain ⟨U, hU⟩ := hu
  have h1 : ContDiffAt ℝ ∞ Ring.inverse (energy_pen E δ u) :=
    hU ▸ contDiffAt_ringInverse ℝ U
  have h2 : ContDiffAt ℝ ∞ (fun u => Ring.inverse (energy_pen E δ u)) u :=
    h1.comp u (energy_pen_contDiff E δ).contDiffAt
  change ContDiffAt ℝ ∞ (fun u => u.2 - rootSmooth_dgo (Ring.inverse (energy_pen E δ u))) u
  fun_prop

/-- The `ν`-derivative of the equation of (40.6) is `k ↦ k − η diag(G[k]G)`. -/
private lemma energy_eq_hasFDerivAt (E δ : ℝ) (p : ((Site L → ℝ) × (Site L → ℝ)) × ℝ)
    (ν : Site L → ℂ) (U : (Matrix (Site L) (Site L) ℂ)ˣ)
    (hU : (U : Matrix (Site L) (Site L) ℂ) = energy_pen E δ (p, ν)) :
    ∃ T : (Site L → ℂ) →L[ℝ] (Site L → ℂ),
      HasFDerivAt (fun ν' => energy_eq E δ (p, ν')) T ν ∧
      ∀ k, T k = k - p.2 • rootSmooth_dgo (Ring.inverse (energy_pen E δ (p, ν)) *
        rootSmooth_dg k * Ring.inverse (energy_pen E δ (p, ν))) := by
  have hP : HasFDerivAt (fun ν' : Site L → ℂ => energy_pen E δ (p, ν'))
      (rootSmooth_dg.comp ((0 : (Site L → ℂ) →L[ℝ] (Site L → ℂ)) -
        p.2 • ContinuousLinearMap.id ℝ (Site L → ℂ))) ν := by
    have h1 := ((hasFDerivAt_const (𝕜 := ℝ)
      (rootSmooth_cv p.1.1 - energy_im p.1.2) ν).sub
      ((hasFDerivAt_id (𝕜 := ℝ) ν).const_smul p.2))
    exact (rootSmooth_dg.hasFDerivAt.comp ν h1).const_add (rootSmooth_base 0 E δ)
  have hI := hasFDerivAt_ringInverse (𝕜 := ℝ) U
  rw [hU] at hI
  have hT := (hasFDerivAt_id ν).sub (rootSmooth_dgo.hasFDerivAt.comp ν (hI.comp ν hP))
  refine ⟨_, hT, fun k => ?_⟩
  have hinv : ((U⁻¹ : (Matrix (Site L) (Site L) ℂ)ˣ) : Matrix (Site L) (Site L) ℂ) =
      Ring.inverse (energy_pen E δ (p, ν)) := by
    rw [← hU, Ring.inverse_unit]
  change k - rootSmooth_dgo (-(ContinuousLinearMap.mulLeftRight ℝ (Matrix (Site L) (Site L) ℂ)
    ((U⁻¹ : (Matrix (Site L) (Site L) ℂ)ˣ) : Matrix (Site L) (Site L) ℂ)
    ((U⁻¹ : (Matrix (Site L) (Site L) ℂ)ˣ) : Matrix (Site L) (Site L) ℂ))
    (rootSmooth_dg ((0 : (Site L → ℂ) →L[ℝ] (Site L → ℂ)) k - p.2 • k))) = _
  rw [hinv]
  have h0 : (0 : (Site L → ℂ) →L[ℝ] (Site L → ℂ)) k = 0 := rfl
  simp only [ContinuousLinearMap.mulLeftRight_apply]
  rw [h0, zero_sub, rootSmooth_dg.map_neg, rootSmooth_dg.map_smul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
  ext x
  simp [rootSmooth_dgo]


/-- The diagonal of `G[k]G`. -/
private lemma energy_sand_apply (G : Matrix (Site L) (Site L) ℂ) (k : Site L → ℂ) (i : Site L) :
    rootSmooth_dgo (G * rootSmooth_dg k * G) i = ∑ j, G i j * k j * G j i := by
  change Matrix.diag (G * Matrix.diagonal k * G) i = _
  rw [Matrix.diag_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

/-- The `ν`-derivative of the equation of (40.6) is invertible at the root, for `a ≥ 0`, `η > 0`:
`I − η G∘G` is similar to `I − 𝒬`, which is invertible by (40.6) [ct:ward]. -/
private lemma energy_eq_isInvertible (E δ : ℝ) (hδ : 0 < δ)
    (p : ((Site L → ℝ) × (Site L → ℝ)) × ℝ) (ha : ∀ x, 0 ≤ p.1.2 x) (hp : 0 < p.2) :
    (fderiv ℝ (energy_eq E δ) (p, energy_root E δ p) ∘L
      ContinuousLinearMap.inr ℝ (((Site L → ℝ) × (Site L → ℝ)) × ℝ) (Site L → ℂ)).IsInvertible := by
  set ν := energy_root E δ p with hν
  set P := ctPencil (torusHam L p.1.1) p.1.2 E δ p.2 (-Complex.I) ν with hP
  have hH := energy_torusHam_symm (L := L) p.1.1
  have hroot : IsCtRoot (torusHam L p.1.1) p.1.2 E δ p.2 (-Complex.I) ν :=
    rootAnalytic_isCtRoot _ hH _ ha E δ p.2 hδ hp.le _ (by simp)
  have hpen : P = energy_pen E δ (p, ν) := energy_pencil_eq E δ p.2 p.1.1 p.1.2 ν
  have hU0 : IsUnit (energy_pen E δ (p, ν)) := by
    rw [← hpen]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr hroot.1
  obtain ⟨U, hU⟩ := hU0
  obtain ⟨T, hT, hTk⟩ := energy_eq_hasFDerivAt E δ p ν U hU
  have hd : DifferentiableAt ℝ (energy_eq E δ) (p, ν) :=
    (energy_eq_contDiffAt E δ _ ⟨U, hU⟩).differentiableAt (by simp)
  have h2 := hd.hasFDerivAt.comp ν (hasFDerivAt_prodMk_right p ν)
  have heq : fderiv ℝ (energy_eq E δ) (p, ν) ∘L
      ContinuousLinearMap.inr ℝ (((Site L → ℝ) × (Site L → ℝ)) × ℝ) (Site L → ℂ) = T :=
    h2.unique hT
  rw [heq]
  have hGinv : Ring.inverse (energy_pen E δ (p, ν)) = P⁻¹ := by
    rw [← hpen, nonsing_inv_eq_ringInverse]
  -- the state of `regResponse_facts` at `Y = 1`, `γ = η`, `s = 0`, `Z = 0`
  set d := regResponse_st 1 E δ p.2 p.1.1 p.1.2 (0, 0) with hddef
  have hfacts := regResponse_facts 1 E δ p.2 p.1.1 p.1.2 one_pos hδ hp ha (0, 0)
  have hdG : d.G = P⁻¹ := by
    simp [hddef, regResponse_st, ctSt, ctRegState, remVar, hP, hν, energy_root]
  have hdβ : d.β = p.2 := by simp [hddef, regResponse_st, ctSt, ctRegState, remVar]
  have hdy : ∀ x, d.y x = (ν x).im := fun x => by
    simp [hddef, regResponse_st, ctSt, ctRegState, remVar, hν, energy_root, RespData.y]
  have hy : ∀ x, 0 < (ν x).im := fun x => hdy x ▸ hfacts.2.2.1 x
  have hsym : ∀ i j, P⁻¹ i j = P⁻¹ j i := fun i j => root_inv_symm _ hH _ E δ p.2 _ ν i j
  have hinj : Function.Injective T := by
    intro k1 k2 hk
    set k := k1 - k2 with hkdef
    have h0 : T k = 0 := by rw [hkdef, map_sub, hk, sub_self]
    rw [hTk, hGinv] at h0
    have hki : ∀ i, k i = (p.2 : ℂ) * ∑ j, P⁻¹ i j ^ 2 * k j := fun i => by
      have := congrFun h0 i
      simp only [Pi.sub_apply, Pi.smul_apply, energy_sand_apply, Pi.zero_apply] at this
      rw [sub_eq_zero, Complex.real_smul] at this
      rw [this, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsym j i]
      ring
    set w : Site L → ℂ := fun x => k x / ((ν x).im : ℂ) with hw
    have hyc : ∀ x, ((ν x).im : ℂ) ≠ 0 := fun x => Complex.ofReal_ne_zero.2 (hy x).ne'
    have hQw : (1 - d.Qd) *ᵥ w = 0 := by
      funext i
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
      change w i = ∑ j, d.Qd i j * w j
      simp only [RespData.Qd, Matrix.of_apply, hdG, hdβ, hdy, hw]
      rw [hki i, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      field_simp
      rw [mul_div_mul_right _ _ (hyc j)]
    have hw0 := Matrix.eq_zero_of_mulVec_eq_zero
      ((isUnit_iff_ne_zero.mp hfacts.2.2.2.2.2)) hQw
    have hk0 : k = 0 := by
      funext x
      have := congrFun hw0 x
      simp only [hw, Pi.zero_apply, div_eq_zero_iff] at this
      rcases this with h | h
      · exact h
      · exact absurd h (hyc x)
    exact sub_eq_zero.mp hk0
  exact ⟨(LinearEquiv.ofInjectiveEndo (T : (Site L → ℂ) →ₗ[ℝ] (Site L → ℂ))
    hinj).toContinuousLinearEquiv, by ext k; rfl⟩

/-- The root of (40.6) at `z = −i` is smooth in ((potential, strengths), `η`) at every point
with strengths `a ≥ 0` and `η > 0`. -/
private lemma energy_root_contDiffAt (E δ : ℝ) (hδ : 0 < δ)
    (p : ((Site L → ℝ) × (Site L → ℝ)) × ℝ) (ha : ∀ x, 0 ≤ p.1.2 x) (hp : 0 < p.2) :
    ContDiffAt ℝ ∞ (energy_root E δ) p := by
  have hH := energy_torusHam_symm (L := L) p.1.1
  have hroot : IsCtRoot (torusHam L p.1.1) p.1.2 E δ p.2 (-Complex.I) (energy_root E δ p) :=
    rootAnalytic_isCtRoot _ hH _ ha E δ p.2 hδ hp.le _ (by simp)
  have hpen := energy_pencil_eq E δ p.2 p.1.1 p.1.2 (energy_root E δ p)
  have hU : IsUnit (energy_pen E δ (p, energy_root E δ p)) := by
    rw [← hpen]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr hroot.1
  have hcd := energy_eq_contDiffAt E δ (p, energy_root E δ p) hU
  have hinv := energy_eq_isInvertible E δ hδ p ha hp
  have pn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hψ := hcd.contDiffAt_implicitFunction pn hinv
  have hψ0 := hcd.implicitFunction_apply_self pn hinv
  have hev := hcd.eventually_apply_implicitFunction pn hinv
  set ψ := hcd.implicitFunction pn hinv
  have hu0 : energy_eq E δ (p, energy_root E δ p) = 0 := by
    funext x
    simp only [energy_eq, Pi.sub_apply, Pi.zero_apply]
    rw [← nonsing_inv_eq_ringInverse, ← hpen]
    exact sub_eq_zero.mpr (hroot.2.2 x)
  have hS : IsOpen {ν : Site L → ℂ | ∀ x, 0 < (ν x).im} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun x =>
      isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply x))
  have hmem : ψ p ∈ {ν : Site L → ℂ | ∀ x, 0 < (ν x).im} := by
    intro x
    rw [show ψ p = energy_root E δ p from hψ0]
    have := root_im_pos_le _ hH _ ha E δ p.2 hδ hp.le (-Complex.I) (by simp) _ hroot.2.1 x
    rw [← hroot.2.2 x] at this
    exact this.1
  have hpos := hψ.continuousAt.preimage_mem_nhds (hS.mem_nhds hmem)
  have hη : ∀ᶠ q in nhds p, 0 < q.2 :=
    (continuous_snd.continuousAt (x := p)).preimage_mem_nhds (isOpen_Ioi.mem_nhds hp)
  have hS2 : IsOpen {q : ((Site L → ℝ) × (Site L → ℝ)) × ℝ | ∀ x, -(δ / 2) < q.1.2 x} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun x =>
      isOpen_lt continuous_const ((continuous_apply x).comp (continuous_snd.comp continuous_fst))
  have ha2 : ∀ᶠ q in nhds p, ∀ x, -(δ / 2) < q.1.2 x :=
    hS2.mem_nhds fun x => by linarith [ha x]
  have heq : energy_root E δ =ᶠ[nhds p] ψ := by
    filter_upwards [hev, hpos, hη, ha2] with q h1 h2 h3 h4
    rw [hu0] at h1
    have hHq := energy_torusHam_symm (L := L) q.1.1
    have hδ2 : 0 < δ / 2 := by linarith
    have ha' : ∀ x, 0 ≤ q.1.2 x + δ / 2 := fun x => by linarith [h4 x]
    have hsh : δ - δ / 2 = δ / 2 := by ring
    have hpq : ctPencil (torusHam L q.1.1) (fun x => q.1.2 x + δ / 2) E (δ / 2) q.2
        (-Complex.I) (ψ q) = energy_pen E δ (q, ψ q) := by
      have h5 := energy_pencil_shift (torusHam L q.1.1) q.1.2 E δ q.2 (δ / 2) (ψ q)
      rw [hsh] at h5
      rw [← h5, energy_pencil_eq]
    have hdet := root_isUnit_det _ hHq _ ha' E (δ / 2) q.2 hδ2 h3.le (-Complex.I) (by simp)
      (ψ q) fun x => (h2 x).le
    have hr : IsCtRoot (torusHam L q.1.1) (fun x => q.1.2 x + δ / 2) E (δ / 2) q.2 (-Complex.I)
        (ψ q) := by
      refine ⟨hdet, fun x => (h2 x).le, fun x => ?_⟩
      have := congrFun h1 x
      simp only [energy_eq, Pi.sub_apply, Pi.zero_apply] at this
      rw [← nonsing_inv_eq_ringInverse, ← hpq] at this
      exact sub_eq_zero.mp this
    have hr0 := rootAnalytic_isCtRoot _ hHq _ ha' E (δ / 2) q.2 hδ2 h3.le (-Complex.I) (by simp)
    have huniq := (ctRoot_exists_unique _ hHq _ ha' E (δ / 2) q.2 hδ2 h3.le (-Complex.I)
      (by simp)).unique hr0 hr
    rw [← huniq, energy_root, energy_root_shift _ _ E δ q.2 (δ / 2), hsh]
  exact hψ.congr_of_eventuallyEq heq

/-- The root of (40.6) at `z = −i` is smooth on `{a ≥ 0, η > 0}` in the sense of
`ContDiffAt` at each such point. -/
lemma energy_root_contDiffAt' (E δ : ℝ) (hδ : 0 < δ)
    (p : ((Site L → ℝ) × (Site L → ℝ)) × ℝ) (ha : ∀ x, 0 ≤ p.1.2 x) (hp : 0 < p.2) :
    ContDiffAt ℝ 3 (energy_root E δ) p :=
  (energy_root_contDiffAt E δ hδ p ha hp).of_le (WithTop.coe_le_coe.mpr le_top)

end JointRoot

/-! ### The energy and the moment as smooth functions of the joint variable -/

/-- The joint variable: ((potential `v₀`, square roots `b` of the strengths), (Gaussian part `Z`,
time `s`)). -/
abbrev energy_Sp (L : ℕ) : Type := ((Site L → ℝ) × (Site L → ℝ)) × ((Site L → ℝ) × ℝ)

/-- The strengths `a = b²` at a point of the joint variable. -/
def energy_str (q : energy_Sp L) : Site L → ℝ := fun x => q.1.2 x ^ 2

/-- The regularized state of §40.5 at a point of the joint variable. -/
def energy_st (Y E δ γ : ℝ) (q : energy_Sp L) : RespData L :=
  ctSt Y E δ γ q.1.1 (energy_str q) q.2.2 q.2.1

/-- The argument ((potential `v₀ + Y⁻¹Z`, strengths), `η = β_s/Y²`) of the root of (40.6). -/
def energy_arg (Y γ : ℝ) (q : energy_Sp L) : ((Site L → ℝ) × (Site L → ℝ)) × ℝ :=
  ((q.1.1 + Y⁻¹ • q.2.1, energy_str q), remVar γ q.2.2 / Y ^ 2)

/-- The energy `𝓔_f` of §40.6 at a point of the joint variable. -/
def energy_E (Y E δ γ : ℝ) (f : Site L → ℝ) (q : energy_Sp L) : ℝ :=
  ctEnergy (ctTwo Y δ (energy_str q) (energy_st Y E δ γ q)) f

/-- The mixed moment `J` of §40.6 at a point of the joint variable. -/
def energy_J (Y E δ γ : ℝ) (k : ℕ) (q : energy_Sp L) : ℝ :=
  ctJ k (energy_st Y E δ γ q) (ctTwo Y δ (energy_str q) (energy_st Y E δ γ q))

/-- The argument of the root is smooth in the joint variable. -/
private lemma energy_arg_contDiff (Y γ : ℝ) : ContDiff ℝ ⊤ (energy_arg (L := L) Y γ) := by
  unfold energy_arg energy_str remVar
  fun_prop

omit [NeZero L] in
/-- The argument of the root has strengths `≥ 0` and `η > 0`. -/
private lemma energy_arg_mem (Y γ : ℝ) (hY : 0 < Y) (hγ : 0 < γ) (q : energy_Sp L) :
    (∀ x, 0 ≤ (energy_arg Y γ q).1.2 x) ∧ 0 < (energy_arg Y γ q).2 :=
  ⟨fun _ => sq_nonneg _, div_pos (mul_pos hγ (Real.exp_pos _)) (pow_pos hY 2)⟩

/-- The field of the state is `Y⁻¹` times the root of (40.6). -/
private lemma energy_st_nu (Y E δ γ : ℝ) (q : energy_Sp L) :
    (energy_st Y E δ γ q).ν = fun x => ((Y⁻¹ : ℝ) : ℂ) * energy_root E δ (energy_arg Y γ q) x :=
  rfl

/-- The width of the state is `β_s`. -/
private lemma energy_st_beta (Y E δ γ : ℝ) (q : energy_Sp L) :
    (energy_st Y E δ γ q).β = remVar γ q.2.2 :=
  rfl

/-- The resolvent of the state is `Y⁻¹` times the inverse pencil of (40.6) at the root. -/
private lemma energy_st_G (Y E δ γ : ℝ) (q : energy_Sp L) :
    (energy_st Y E δ γ q).G = ((Y⁻¹ : ℝ) : ℂ) •
      Ring.inverse (energy_pen E δ (energy_arg Y γ q, energy_root E δ (energy_arg Y γ q))) := by
  change ((Y⁻¹ : ℝ) : ℂ) • (ctPencil (torusHam L (q.1.1 + Y⁻¹ • q.2.1)) (energy_str q) E δ
    (remVar γ q.2.2 / Y ^ 2) (-Complex.I) (energy_root E δ (energy_arg Y γ q)))⁻¹ = _
  rw [energy_pencil_eq, nonsing_inv_eq_ringInverse]
  rfl

/-- The field of the state has positive imaginary part. -/
private lemma energy_st_y_pos (Y E δ γ : ℝ) (hY : 0 < Y) (hδ : 0 < δ) (hγ : 0 < γ)
    (q : energy_Sp L) (x : Site L) : 0 < (energy_st Y E δ γ q).y x := by
  obtain ⟨ha, hη⟩ := energy_arg_mem Y γ hY hγ q
  have hH := energy_torusHam_symm (L := L) (energy_arg Y γ q).1.1
  have hroot := rootAnalytic_isCtRoot _ hH _ ha E δ _ hδ hη.le (-Complex.I) (by simp)
  have h := root_im_pos_le _ hH _ ha E δ _ hδ hη.le (-Complex.I) (by simp) _ hroot.2.1 x
  rw [← hroot.2.2 x] at h
  change 0 < (((Y⁻¹ : ℝ) : ℂ) * energy_root E δ (energy_arg Y γ q) x).im
  rw [Complex.im_ofReal_mul]
  exact mul_pos (inv_pos.2 hY) h.1

section StateSmooth

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The root of (40.6) along the joint variable is `C³`. -/
private lemma energy_root_cd (Y E δ γ : ℝ) (hY : 0 < Y) (hδ : 0 < δ) (hγ : 0 < γ)
    (q : energy_Sp L) : ContDiffAt ℝ 3 (fun q => energy_root E δ (energy_arg Y γ q)) q := by
  obtain ⟨ha, hη⟩ := energy_arg_mem Y γ hY hγ q
  exact (energy_root_contDiffAt' E δ hδ _ ha hη).comp q
    ((energy_arg_contDiff Y γ).contDiffAt.of_le le_top)

/-- The entries of the resolvent of the state are `C³` in the joint variable. -/
private lemma energy_G_cd (Y E δ γ : ℝ) (hY : 0 < Y) (hδ : 0 < δ) (hγ : 0 < γ)
    (q : energy_Sp L) (i j : Site L) :
    ContDiffAt ℝ 3 (fun q => (energy_st Y E δ γ q).G i j) q := by
  obtain ⟨ha, hη⟩ := energy_arg_mem Y γ hY hγ q
  have hH := energy_torusHam_symm (L := L) (energy_arg Y γ q).1.1
  have hroot := rootAnalytic_isCtRoot _ hH _ ha E δ _ hδ hη.le (-Complex.I) (by simp)
  have hU : IsUnit (energy_pen E δ (energy_arg Y γ q, energy_root E δ (energy_arg Y γ q))) := by
    rw [← energy_pencil_eq]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr hroot.1
  obtain ⟨U, hU⟩ := hU
  have hpen : ContDiffAt ℝ 3
      (fun q => energy_pen E δ (energy_arg Y γ q, energy_root E δ (energy_arg Y γ q))) q :=
    ((energy_pen_contDiff E δ).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.comp q
      (((energy_arg_contDiff Y γ).contDiffAt.of_le le_top).prodMk
        (energy_root_cd Y E δ γ hY hδ hγ q))
  have hinv : ContDiffAt ℝ 3
      (fun q => Ring.inverse (energy_pen E δ (energy_arg Y γ q,
        energy_root E δ (energy_arg Y γ q)))) q := by
    have h1 : ContDiffAt ℝ 3 Ring.inverse
        (energy_pen E δ (energy_arg Y γ q, energy_root E δ (energy_arg Y γ q))) :=
      hU ▸ contDiffAt_ringInverse ℝ U
    exact h1.comp q hpen
  set e : Matrix (Site L) (Site L) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j) with he
  have h2 : ContDiffAt ℝ 3 (fun q => e (((Y⁻¹ : ℝ) : ℂ) • Ring.inverse (energy_pen E δ
      (energy_arg Y γ q, energy_root E δ (energy_arg Y γ q))))) q :=
    e.contDiff.contDiffAt.comp q (hinv.const_smul _)
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q' => ?_)
  simp only [energy_st_G, he]
  rfl

end StateSmooth

/-- The `x`-entry of the field of the state is `C³` in the joint variable. -/
private lemma energy_nu_cd (Y E δ γ : ℝ) (hY : 0 < Y) (hδ : 0 < δ) (hγ : 0 < γ)
    (q : energy_Sp L) (x : Site L) :
    ContDiffAt ℝ 3 (fun q => (energy_st Y E δ γ q).ν x) q := by
  simp only [energy_st_nu]
  exact contDiffAt_const.mul (contDiffAt_pi.1 (energy_root_cd Y E δ γ hY hδ hγ q) x)

/-- The weights `R = √(βy)` and `√B` of §40.5 are `C³` in the joint variable. -/
private lemma energy_W_cd (Y E δ γ : ℝ) (hY : 0 < Y) (hδ : 0 < δ) (hγ : 0 < γ)
    (q : energy_Sp L) (i : Site L ⊕ Site L) :
    ContDiffAt ℝ 3 (fun q => twoW Y δ (energy_str q) (energy_st Y E δ γ q) i) q := by
  cases i with
  | inl x =>
    simp only [twoW, Sum.elim_inl]
    have hβ : ContDiffAt ℝ 3 (fun q : energy_Sp L => (energy_st Y E δ γ q).β) q := by
      simp only [energy_st_beta, remVar]
      fun_prop
    have hy : ContDiffAt ℝ 3 (fun q : energy_Sp L => (energy_st Y E δ γ q).y x) q :=
      Complex.imCLM.contDiff.contDiffAt.comp q (energy_nu_cd Y E δ γ hY hδ hγ q x)
    refine (hβ.mul hy).sqrt (ne_of_gt (mul_pos ?_ (energy_st_y_pos Y E δ γ hY hδ hγ q x)))
    rw [energy_st_beta]
    exact mul_pos hγ (Real.exp_pos _)
  | inr x =>
    simp only [twoW, Sum.elim_inr, energy_str]
    refine ContDiffAt.sqrt (by fun_prop) (ne_of_gt (mul_pos hY ?_))
    positivity

/-- The entries of the two-copy matrix `𝒯` of §40.5 are `C³` in the joint variable. -/
private lemma energy_T_cd (Y E δ γ : ℝ) (hY : 0 < Y) (hδ : 0 < δ) (hγ : 0 < γ)
    (q : energy_Sp L) (i j : Site L ⊕ Site L) :
    ContDiffAt ℝ 3 (fun q => ctTwo Y δ (energy_str q) (energy_st Y E δ γ q) i j) q := by
  simp only [ctTwo, Matrix.of_apply]
  have hi := Complex.ofRealCLM.contDiff.contDiffAt.comp q (energy_W_cd Y E δ γ hY hδ hγ q i)
  have hj := Complex.ofRealCLM.contDiff.contDiffAt.comp q (energy_W_cd Y E δ γ hY hδ hγ q j)
  exact (hi.mul (energy_G_cd Y E δ γ hY hδ hγ q _ _)).mul hj

/-- The energy `𝓔_f` of §40.6 is `C³` in the joint variable. -/
theorem energy_E_contDiff (Y E δ γ : ℝ) (hY : 0 < Y) (hδ : 0 < δ) (hγ : 0 < γ)
    (f : Site L → ℝ) : ContDiff ℝ 3 (energy_E (L := L) Y E δ γ f) := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  unfold energy_E ctEnergy
  refine contDiffAt_const.mul (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_)
  exact ((energy_T_cd Y E δ γ hY hδ hγ q i j).norm_sq ℂ).mul contDiffAt_const

/-- The mixed moment `J` of §40.6 is `C³` in the joint variable. -/
theorem energy_J_contDiff (Y E δ γ : ℝ) (hY : 0 < Y) (hδ : 0 < δ) (hγ : 0 < γ) (k : ℕ) :
    ContDiff ℝ 3 (energy_J (L := L) Y E δ γ k) := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  unfold energy_J ctJ
  have hβ : ContDiffAt ℝ 3 (fun q : energy_Sp L => (energy_st Y E δ γ q).β) q := by
    simp only [energy_st_beta, remVar]
    fun_prop
  have hβ0 : ∀ q : energy_Sp L, 0 < (energy_st Y E δ γ q).β := fun q => by
    rw [energy_st_beta]
    exact mul_pos hγ (Real.exp_pos _)
  have hh : ContDiffAt ℝ 3 (fun q : energy_Sp L => Real.sqrt (energy_st Y E δ γ q).h) q := by
    refine ContDiffAt.sqrt ?_ (ne_of_gt (div_pos (hβ0 q) (by
      change (0 : ℝ) < 1 / γ
      positivity)))
    change ContDiffAt ℝ 3 (fun q : energy_Sp L => (energy_st Y E δ γ q).β / (1 / γ)) q
    exact hβ.div_const _
  refine ContDiffAt.div (ContDiffAt.sum fun b _ => ContDiffAt.sum fun x _ => ?_)
    (hβ.mul contDiffAt_const)
    (ne_of_gt (mul_pos (hβ0 q) (pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))) 2)))
  simp only [RespData.rho]
  exact ((contDiffAt_const.mul hh).pow k).mul ((energy_T_cd Y E δ γ hY hδ hγ q _ _).norm_sq ℂ)

/-! ### Partial derivatives in the Gaussian part and in time -/

/-- The inclusion of the Gaussian part `Z` into the joint variable. -/
def energy_iZ : (Site L → ℝ) →L[ℝ] energy_Sp L :=
  (ContinuousLinearMap.inr ℝ ((Site L → ℝ) × (Site L → ℝ)) ((Site L → ℝ) × ℝ)).comp
    (ContinuousLinearMap.inl ℝ (Site L → ℝ) ℝ)

/-- The inclusion of the time `s` into the joint variable. -/
def energy_is : ℝ →L[ℝ] energy_Sp L :=
  (ContinuousLinearMap.inr ℝ ((Site L → ℝ) × (Site L → ℝ)) ((Site L → ℝ) × ℝ)).comp
    (ContinuousLinearMap.inr ℝ (Site L → ℝ) ℝ)

/-- The real generator `∂_s + (β_s/2)Δ_Z` of §40.6 of a functional of the joint variable, at the
parameter `t` and the point `(Z, s)`. -/
def energy_gen (γ : ℝ) (Φ : energy_Sp L → ℝ) (t : (Site L → ℝ) × (Site L → ℝ))
    (Z : Site L → ℝ) (s : ℝ) : ℝ :=
  deriv (fun s' => Φ (t, (Z, s'))) s + remVar γ s / 2 * laplacianAt (fun Z' => Φ (t, (Z', s))) Z

/-- `‖ι_Z‖ ≤ 1`. -/
private lemma energy_iZ_norm : ‖(energy_iZ : (Site L → ℝ) →L[ℝ] energy_Sp L)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Z => by
    simp [energy_iZ]

/-- `‖ι_s(u)‖ = |u|`. -/
private lemma energy_is_norm (u : ℝ) : ‖(energy_is : ℝ →L[ℝ] energy_Sp L) u‖ = |u| := by
  simp [energy_is]

/-- The partial derivatives in `Z` are the derivatives of the joint function along `ι_Z`. -/
private lemma energy_iter_Z {Φ : energy_Sp L → ℝ} (hΦ : ContDiff ℝ 3 Φ)
    (t : (Site L → ℝ) × (Site L → ℝ)) (s : ℝ) (Z : Site L → ℝ) {i : ℕ} (hi : i ≤ 3) :
    iteratedFDeriv ℝ i (fun Z' => Φ (t, (Z', s))) Z =
      (iteratedFDeriv ℝ i Φ (t, (Z, s))).compContinuousLinearMap fun _ => energy_iZ := by
  have e : (fun Z' => Φ (t, (Z', s))) = (fun y => Φ ((t, (0, s)) + y)) ∘ energy_iZ := by
    funext Z'
    simp [energy_iZ]
  have hc : ContDiff ℝ 3 (fun y => Φ ((t, (0, s)) + y)) := hΦ.comp (contDiff_const.add contDiff_id)
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hc Z (by exact_mod_cast hi),
    iteratedFDeriv_comp_add_left]
  congr 2
  simp [energy_iZ]

/-- The partial derivatives in `Z` are bounded by the joint derivatives. -/
private lemma energy_iter_Z_le {Φ : energy_Sp L → ℝ} (hΦ : ContDiff ℝ 3 Φ)
    (t : (Site L → ℝ) × (Site L → ℝ)) (s : ℝ) (Z : Site L → ℝ) {i : ℕ} (hi : i ≤ 3) :
    ‖iteratedFDeriv ℝ i (fun Z' => Φ (t, (Z', s))) Z‖ ≤ ‖iteratedFDeriv ℝ i Φ (t, (Z, s))‖ := by
  rw [energy_iter_Z hΦ t s Z hi]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => energy_iZ_norm

/-- The partial function in `Z` is `C³`. -/
private lemma energy_Z_contDiff {Φ : energy_Sp L → ℝ} (hΦ : ContDiff ℝ 3 Φ)
    (t : (Site L → ℝ) × (Site L → ℝ)) (s : ℝ) : ContDiff ℝ 3 (fun Z' => Φ (t, (Z', s))) :=
  hΦ.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))

/-- The time derivative is the joint derivative along `ι_s`. -/
private lemma energy_hasDeriv_s {Φ : energy_Sp L → ℝ} (hΦ : ContDiff ℝ 3 Φ)
    (t : (Site L → ℝ) × (Site L → ℝ)) (Z : Site L → ℝ) (s : ℝ) :
    HasDerivAt (fun s' => Φ (t, (Z, s'))) (fderiv ℝ Φ (t, (Z, s)) (energy_is 1)) s := by
  have hd : DifferentiableAt ℝ Φ (t, (Z, s)) := (hΦ.differentiable (by norm_num)) _
  have hl : HasDerivAt (fun s' : ℝ => ((t, (Z, s')) : energy_Sp L)) (energy_is 1) s := by
    have : (fun s' : ℝ => ((t, (Z, s')) : energy_Sp L)) =
        fun s' => (t, (Z, 0)) + energy_is s' := by
      funext s'
      simp [energy_is]
    rw [this]
    have h := (energy_is (L := L)).hasDerivAt (x := s)
    simpa using h.const_add ((t, (Z, 0)) : energy_Sp L)
  exact hd.hasFDerivAt.comp_hasDerivAt s hl

/-- First-order Taylor remainder for a `C²` function along the segment `[x, x + y]`, with
`‖D²f‖ ≤ K` on the segment. -/
private theorem energy_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (K : ℝ) (x y : E)
    (hK : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 f (x + u • y)‖ ≤ K) :
    |f (x + y) - f x - fderiv ℝ f x y| ≤ K * ‖y‖ ^ 2 / 2 := by
  set g : ℝ → ℝ := fun u => f (x + u • y) with hg
  set g' : ℝ → ℝ := fun u => fderiv ℝ f (x + u • y) y with hg'
  have hline : ∀ u : ℝ, HasDerivAt (fun u : ℝ => x + u • y) y u := fun u => by
    simpa using ((hasDerivAt_id u).smul_const y).const_add x
  have hd1 : ∀ u, HasDerivAt g (g' u) u := fun u =>
    ((hf.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt u (hline u)
  have hd2 : ∀ u, HasDerivAt g' (fderiv ℝ (fderiv ℝ f) (x + u • y) y y) u := by
    intro u
    have h1 : DifferentiableAt ℝ (fderiv ℝ f) (x + u • y) :=
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) _
    exact (ContinuousLinearMap.apply ℝ ℝ y).hasFDerivAt.comp_hasDerivAt u
      (h1.hasFDerivAt.comp_hasDerivAt u (hline u))
  have hbound : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ f) (x + u • y) y y‖ ≤ K * ‖y‖ ^ 2 := by
    intro u hu
    have h1 := (iteratedFDeriv ℝ 2 f (x + u • y)).le_opNorm (fun _ => y)
    rw [iteratedFDeriv_two_apply] at h1
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hK u hu) (by positivity))
  have hg'le : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖g' u - g' 0‖ ≤ K * ‖y‖ ^ 2 * u := by
    intro u hu
    have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hd2 t).hasDerivWithinAt) hbound (Set.left_mem_Icc.2 zero_le_one) hu
    rwa [sub_zero, Real.norm_of_nonneg hu.1] at h
  have hφ : ∀ u, HasDerivAt (fun u => g u - g 0 - u * g' 0) (g' u - g' 0) u := fun u =>
    (((hd1 u).sub_const (g 0)).sub ((hasDerivAt_id u).mul_const (g' 0))).congr_deriv
      (by ring)
  have hB : ∀ u : ℝ, HasDerivAt (fun u : ℝ => K * ‖y‖ ^ 2 * u ^ 2 / 2) (K * ‖y‖ ^ 2 * u) u :=
    fun u => (((hasDerivAt_pow 2 u).const_mul (K * ‖y‖ ^ 2)).div_const 2).congr_deriv
      (by push_cast; ring)
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun u => g u - g 0 - u * g' 0) (a := 0) (b := 1)
    (fun u _ => (hφ u).continuousAt.continuousWithinAt)
    (fun u _ => (hφ u).hasDerivWithinAt)
    (by simp) hB (fun u hu => hg'le u (Set.Ico_subset_Icc_self hu))
    (Set.right_mem_Icc.2 zero_le_one)
  simpa [hg, hg', Real.norm_eq_abs] using h

/-- Uniform bounds of the derivatives of orders `0`–`3` of a `C³` function on a ball. -/
private lemma energy_cap {Φ : energy_Sp L → ℝ} (hΦ : ContDiff ℝ 3 Φ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : energy_Sp L, ‖q‖ ≤ R → ∀ i : ℕ, i ≤ 3 →
      ‖iteratedFDeriv ℝ i Φ q‖ ≤ C := by
  set g : energy_Sp L → ℝ := fun q => ∑ i ∈ Finset.range 4, ‖iteratedFDeriv ℝ i Φ q‖ with hg
  have hgc : Continuous g := continuous_finsetSum _ fun i hi =>
    (hΦ.continuous_iteratedFDeriv (by
      have := Finset.mem_range.1 hi
      exact_mod_cast (by omega : i ≤ 3))).norm
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : energy_Sp L) R).exists_bound_of_continuousOn
    hgc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun q hq i hi => ?_⟩
  have hq' : q ∈ Metric.closedBall (0 : energy_Sp L) R := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  have h1 : ‖iteratedFDeriv ℝ i Φ q‖ ≤ g q :=
    Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i Φ q‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 (by omega))
  have h2 := hC q hq'
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h2
  exact h1.trans (h2.trans (le_max_left _ _))

/-- The functional `𝓔_f + c·J` of §40.6 on the joint variable. -/
def energy_Psi (Y E δ γ : ℝ) (f : Site L → ℝ) (k : ℕ) (c : ℝ) : energy_Sp L → ℝ :=
  energy_E Y E δ γ f + c • energy_J Y E δ γ k

/-- The functional `𝓔_f + c·J` is `C³` in the joint variable. -/
theorem energy_Psi_contDiff (Y E δ γ : ℝ) (hY : 0 < Y) (hδ : 0 < δ) (hγ : 0 < γ)
    (f : Site L → ℝ) (k : ℕ) (c : ℝ) : ContDiff ℝ 3 (energy_Psi (L := L) Y E δ γ f k c) :=
  (energy_E_contDiff Y E δ γ hY hδ hγ f).add ((energy_J_contDiff Y E δ γ hY hδ hγ k).const_smul c)

/-- The number of sites of the torus is `L²`. -/
private lemma energy_card : (Fintype.card (Site L) : ℝ) = (L : ℝ) ^ 2 := by
  simp [Site, Fintype.card_prod, ZMod.card, sq]

omit [NeZero L] in
/-- At `b = √a` the strengths of the joint variable are `a`. -/
private lemma energy_str_sqrt (v₀ a : Site L → ℝ) (ha : ∀ x, 0 ≤ a x) (p : (Site L → ℝ) × ℝ) :
    energy_str ((v₀, fun x => Real.sqrt (a x)), p) = a :=
  funext fun x => Real.sq_sqrt (ha x)

/-- `ctGen` of a state functional is the real generator of the corresponding functional of the
joint variable at `b = √a`. -/
private lemma energy_ctGen_eq (Y E δ γ : ℝ) (v₀ a : Site L → ℝ) {Φ : energy_Sp L → ℝ}
    (hΦ : ContDiff ℝ 3 Φ) (Fd : RespData L → ℝ)
    (hF : ∀ (Z : Site L → ℝ) (s : ℝ),
      Fd (ctSt Y E δ γ v₀ a s Z) = Φ ((v₀, fun x => Real.sqrt (a x)), (Z, s)))
    (Z : Site L → ℝ) (s : ℝ) :
    ctGen Y E δ γ v₀ a Fd Z s = energy_gen γ Φ (v₀, fun x => Real.sqrt (a x)) Z s := by
  set t : (Site L → ℝ) × (Site L → ℝ) := (v₀, fun x => Real.sqrt (a x)) with ht
  unfold ctGen gen energy_gen
  have e : (fun p : (Site L → ℝ) × ℝ => ((Fd (ctSt Y E δ γ v₀ a p.2 p.1) : ℝ) : ℂ)) =
      fun p => ((Φ (t, p) : ℝ) : ℂ) := funext fun p => by rw [hF]
  rw [e]
  have h1 : deriv (fun s' => ((Φ (t, (Z, s')) : ℝ) : ℂ)) s =
      ((deriv (fun s' => Φ (t, (Z, s'))) s : ℝ) : ℂ) := by
    have h := (energy_hasDeriv_s hΦ t Z s)
    rw [h.ofReal_comp.deriv, h.deriv]
  have h2 : ∀ j : Site L, iteratedFDeriv ℝ 2 (fun Z' => ((Φ (t, (Z', s)) : ℝ) : ℂ)) Z
      (fun _ => Pi.single j 1) =
      ((iteratedFDeriv ℝ 2 (fun Z' => Φ (t, (Z', s))) Z (fun _ => Pi.single j 1) : ℝ) : ℂ) := by
    intro j
    have h := Complex.ofRealCLM.iteratedFDeriv_comp_left
      ((energy_Z_contDiff hΦ t s).contDiffAt (x := Z)) (i := 2) (by norm_num)
    change iteratedFDeriv ℝ 2 (Complex.ofRealCLM ∘ fun Z' => Φ (t, (Z', s))) Z _ = _
    rw [h]
    rfl
  simp only [h1, h2, laplacianAt]
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.div_ofNat_re, Complex.re_sum, Complex.div_ofNat_im,
    Complex.ofReal_im, zero_div, Complex.im_sum, Finset.sum_const_zero, mul_zero, sub_zero,
    add_right_inj, mul_eq_mul_left_iff, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false]
  refine Or.inl (Finset.sum_congr rfl fun j _ => ?_)
  congr 1
  funext _
  ext y
  simp only [Pi.single_apply]
  split_ifs <;> rfl

/-- The real generator is linear: `𝔇(Φ₁ + cΦ₂) = 𝔇Φ₁ + c𝔇Φ₂`. -/
private lemma energy_gen_add (γ : ℝ) {Φ₁ Φ₂ : energy_Sp L → ℝ} (h₁ : ContDiff ℝ 3 Φ₁)
    (h₂ : ContDiff ℝ 3 Φ₂) (c : ℝ) (t : (Site L → ℝ) × (Site L → ℝ)) (Z : Site L → ℝ) (s : ℝ) :
    energy_gen γ (Φ₁ + c • Φ₂) t Z s = energy_gen γ Φ₁ t Z s + c * energy_gen γ Φ₂ t Z s := by
  unfold energy_gen
  have hd : deriv (fun s' => (Φ₁ + c • Φ₂) (t, (Z, s'))) s =
      deriv (fun s' => Φ₁ (t, (Z, s'))) s + c * deriv (fun s' => Φ₂ (t, (Z, s'))) s := by
    have h := (energy_hasDeriv_s h₁ t Z s).add ((energy_hasDeriv_s h₂ t Z s).const_mul c)
    rw [(energy_hasDeriv_s h₁ t Z s).deriv, (energy_hasDeriv_s h₂ t Z s).deriv]
    exact h.deriv
  have hl : laplacianAt (fun Z' => (Φ₁ + c • Φ₂) (t, (Z', s))) Z =
      laplacianAt (fun Z' => Φ₁ (t, (Z', s))) Z +
        c * laplacianAt (fun Z' => Φ₂ (t, (Z', s))) Z := by
    have e : (fun Z' => (Φ₁ + c • Φ₂) (t, (Z', s))) =
        (fun Z' => Φ₁ (t, (Z', s))) + c • (fun Z' => Φ₂ (t, (Z', s))) := rfl
    have hc1 := (energy_Z_contDiff h₁ t s).contDiffAt (x := Z)
    have hc2 := (energy_Z_contDiff h₂ t s).contDiffAt (x := Z)
    have hc2' : ContDiffAt ℝ 2 (c • fun Z' => Φ₂ (t, (Z', s))) Z :=
      (hc2.const_smul c).of_le (by norm_num)
    unfold laplacianAt
    rw [e, iteratedFDeriv_add_apply (i := 2) (hc1.of_le (by norm_num)) hc2',
      iteratedFDeriv_const_smul_apply (i := 2) (hc2.of_le (by norm_num)), Finset.mul_sum,
      ← Finset.sum_add_distrib]
    rfl
  rw [hd, hl]
  ring

/-! ### The generator through the joint derivatives, and one time step -/

/-- The generator `∂_s + (β_s/2)Δ_Z` written with the joint derivatives at `q`. -/
def energy_genJ (γ : ℝ) (Φ : energy_Sp L → ℝ) (q : energy_Sp L) : ℝ :=
  fderiv ℝ Φ q (energy_is 1) + remVar γ q.2.2 / 2 *
    ∑ y : Site L, iteratedFDeriv ℝ 2 Φ q (fun _ => energy_iZ (Pi.single y 1))

/-- The `Z`-Laplacian is the trace of the joint second derivative along `ι_Z`. -/
private lemma energy_lap_eq {Φ : energy_Sp L → ℝ} (hΦ : ContDiff ℝ 3 Φ)
    (t : (Site L → ℝ) × (Site L → ℝ)) (Z : Site L → ℝ) (s : ℝ) :
    laplacianAt (fun Z' => Φ (t, (Z', s))) Z =
      ∑ y : Site L, iteratedFDeriv ℝ 2 Φ (t, (Z, s)) (fun _ => energy_iZ (Pi.single y 1)) := by
  unfold laplacianAt
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [energy_iter_Z hΦ t s Z (by norm_num), ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext _
  congr 1
  ext z
  simp only [Pi.single_apply]
  split_ifs <;> rfl

/-- `energy_gen` is `energy_genJ` at the joint point. -/
private lemma energy_gen_eq {Φ : energy_Sp L → ℝ} (hΦ : ContDiff ℝ 3 Φ) (γ : ℝ)
    (t : (Site L → ℝ) × (Site L → ℝ)) (Z : Site L → ℝ) (s : ℝ) :
    energy_gen γ Φ t Z s = energy_genJ γ Φ (t, (Z, s)) := by
  unfold energy_gen energy_genJ
  rw [(energy_hasDeriv_s hΦ t Z s).deriv, energy_lap_eq hΦ]

/-- `energy_genJ` is continuous. -/
private lemma energy_genJ_continuous {Φ : energy_Sp L → ℝ} (hΦ : ContDiff ℝ 3 Φ) (γ : ℝ) :
    Continuous (energy_genJ γ Φ) := by
  unfold energy_genJ remVar
  have h1 : Continuous (fun q => fderiv ℝ Φ q) := hΦ.continuous_fderiv (by norm_num)
  have h2 : Continuous (fun q => iteratedFDeriv ℝ 2 Φ q) :=
    hΦ.continuous_iteratedFDeriv (by norm_num)
  refine ((continuous_eval_const _).comp h1).add (Continuous.mul (by fun_prop)
    (continuous_finsetSum _ fun y _ => (continuous_eval_const _).comp h2))

/-- `‖ι_Z(e_y)‖ ≤ 1`. -/
private lemma energy_iZ_single (y : Site L) :
    ‖(energy_iZ : (Site L → ℝ) →L[ℝ] energy_Sp L) (Pi.single y 1)‖ ≤ 1 := by
  calc ‖(energy_iZ : (Site L → ℝ) →L[ℝ] energy_Sp L) (Pi.single y 1)‖
      ≤ ‖(energy_iZ : (Site L → ℝ) →L[ℝ] energy_Sp L)‖ * ‖(Pi.single y 1 : Site L → ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * 1 := by
        gcongr
        · exact energy_iZ_norm
        · rw [Pi.norm_single, norm_one]
    _ = 1 := one_mul 1

/-- A bilinear form evaluated on `ι_Z(e_y)` twice is at most its norm. -/
private lemma energy_apply_le (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => energy_Sp L) ℝ)
    (y : Site L) : |M (fun _ => energy_iZ (Pi.single y 1))| ≤ ‖M‖ := by
  have h1 := M.le_opNorm (fun _ => energy_iZ (Pi.single y 1))
  rw [Real.norm_eq_abs] at h1
  refine h1.trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => energy_iZ_single y

/-- One time step of a `C³` functional of the joint variable whose derivatives of orders `0`–`3`
are at most `C` on the ball of radius `Rb`: with `Δ = s' − s` and `v = β_s − β_{s'}`,
`Φ(s') + (v/2)Δ_ZΦ(s') ≤ Φ(s) + Δ·𝔇Φ(s) + C(1 + |Λ_L|)Δ²`. -/
theorem energy_step {Φ : energy_Sp L → ℝ} (hΦ : ContDiff ℝ 3 Φ) {C Rb γ : ℝ}
    (hC : ∀ q : energy_Sp L, ‖q‖ ≤ Rb → ∀ i : ℕ, i ≤ 3 → ‖iteratedFDeriv ℝ i Φ q‖ ≤ C)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (t : (Site L → ℝ) × (Site L → ℝ)) (X : Site L → ℝ) {s s' : ℝ}
    (hs : 0 ≤ s) (hss : s ≤ s') (hΔ : s' - s ≤ 1)
    (hq : ‖((t, (X, s)) : energy_Sp L)‖ ≤ Rb) (hq' : ‖((t, (X, s')) : energy_Sp L)‖ ≤ Rb) :
    Φ (t, (X, s')) + (remVar γ s - remVar γ s') / 2 * laplacianAt (fun Z => Φ (t, (Z, s'))) X ≤
      Φ (t, (X, s)) + (s' - s) * energy_gen γ Φ t X s +
        C * (1 + Fintype.card (Site L)) * (s' - s) ^ 2 := by
  set q : energy_Sp L := (t, (X, s)) with hqdef
  set q' : energy_Sp L := (t, (X, s')) with hq'def
  set Δ := s' - s with hΔdef
  set V : ℝ := (Fintype.card (Site L) : ℝ) with hV
  have hV0 : 0 ≤ V := Nat.cast_nonneg _
  have hΔ0 : 0 ≤ Δ := sub_nonneg.2 hss
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC q hq 0 (by norm_num))
  have hdiff : q' - q = energy_is Δ := by
    simp only [hqdef, hq'def, energy_is, hΔdef, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.inr_apply, Prod.mk_sub_mk, sub_self]
  have hqb : q ∈ Metric.closedBall (0 : energy_Sp L) Rb := by simpa using hq
  have hqb' : q' ∈ Metric.closedBall (0 : energy_Sp L) Rb := by simpa using hq'
  have hball : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖q + u • (q' - q)‖ ≤ Rb := by
    intro u hu
    have h := (convex_closedBall (0 : energy_Sp L) Rb).add_smul_sub_mem hqb hqb' hu
    simpa using h
  -- the time Taylor step
  have hT : |Φ q' - Φ q - fderiv ℝ Φ q (energy_is Δ)| ≤ C * Δ ^ 2 / 2 := by
    have h := energy_segment Φ (hΦ.of_le (by norm_num)) C q (q' - q)
      (fun u hu => hC _ (hball u hu) 2 (by norm_num))
    rwa [add_sub_cancel, hdiff, energy_is_norm, sq_abs] at h
  have hlin : fderiv ℝ Φ q (energy_is Δ) = Δ * fderiv ℝ Φ q (energy_is 1) := by
    rw [← smul_eq_mul Δ, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
  -- the Laplacians at `s` and `s'`
  set lap := laplacianAt (fun Z => Φ (t, (Z, s))) X with hlapdef
  set lap' := laplacianAt (fun Z => Φ (t, (Z, s'))) X with hlap'def
  have hlap' : |lap'| ≤ V * C := by
    rw [hlap'def, energy_lap_eq hΦ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hV, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun y _ => (energy_apply_le _ y).trans (hC q' hq' 2 (by norm_num))
  have hD2 : ‖iteratedFDeriv ℝ 2 Φ q' - iteratedFDeriv ℝ 2 Φ q‖ ≤ C * Δ := by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := iteratedFDeriv ℝ 2 Φ)
      (s := Metric.closedBall (0 : energy_Sp L) Rb) (C := C)
      (fun z _ => (hΦ.differentiable_iteratedFDeriv (m := 2) (by norm_num)) z)
      (fun z hz => by
        rw [norm_fderiv_iteratedFDeriv]
        exact hC z (by simpa using hz) 3 le_rfl)
      (convex_closedBall _ _) hqb hqb'
    rwa [hdiff, energy_is_norm, abs_of_nonneg hΔ0] at h
  have hdl : |lap' - lap| ≤ V * (C * Δ) := by
    rw [hlap'def, hlapdef, energy_lap_eq hΦ, energy_lap_eq hΦ, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hV, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← sub_apply]
    exact (energy_apply_le _ y).trans hD2
  -- the step variance against `β_s Δ`
  have hβ0 : 0 ≤ remVar γ s := mul_nonneg hγ (Real.exp_pos _).le
  have hβ1 : remVar γ s ≤ 1 := by
    unfold remVar
    calc γ * Real.exp (-s) ≤ 1 * 1 := mul_le_mul hγ1 (Real.exp_le_one_iff.2 (by linarith))
          (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  have hv : |(remVar γ s - remVar γ s') - remVar γ s * Δ| ≤ Δ ^ 2 := by
    have he : remVar γ s' = remVar γ s * Real.exp (-Δ) := by
      unfold remVar
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      rw [hΔdef]
      ring
    have h := Real.abs_exp_sub_one_sub_id_le (x := -Δ)
      (by rw [abs_neg, abs_of_nonneg hΔ0]; exact hΔ)
    have hid : (remVar γ s - remVar γ s') - remVar γ s * Δ =
        -(remVar γ s * (Real.exp (-Δ) - 1 - -Δ)) := by
      rw [he]
      ring
    rw [neg_sq] at h
    rw [hid, abs_neg, abs_mul, abs_of_nonneg hβ0]
    calc remVar γ s * |Real.exp (-Δ) - 1 - -Δ| ≤ 1 * Δ ^ 2 :=
          mul_le_mul hβ1 h (abs_nonneg _) zero_le_one
      _ = Δ ^ 2 := one_mul _
  -- assembly
  have h1 : Φ q' - Φ q - Δ * fderiv ℝ Φ q (energy_is 1) ≤ C * Δ ^ 2 / 2 := by
    rw [← hlin]
    exact (le_abs_self _).trans hT
  have h2 : ((remVar γ s - remVar γ s') - remVar γ s * Δ) * lap' ≤ Δ ^ 2 * (V * C) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hv hlap' (abs_nonneg _) (sq_nonneg _)
  have h3 : remVar γ s * Δ * (lap' - lap) ≤ 1 * Δ * (V * (C * Δ)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hβ0, abs_of_nonneg hΔ0]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hβ1 hΔ0) hdl (abs_nonneg _) (by positivity)
  have hgen : energy_gen γ Φ t X s = fderiv ℝ Φ q (energy_is 1) + remVar γ s / 2 * lap := by
    unfold energy_gen
    rw [(energy_hasDeriv_s hΦ t X s).deriv]
  rw [hgen]
  nlinarith [h1, h2, h3]

/-! ### Deterministic caps and the generator bound at a node -/

/-- The cap `½∑_{i,j}(f_i − f_j)²` of the energy. -/
def energy_Ef (f : Site L → ℝ) : ℝ :=
  (1 / 2) * ∑ i : Site L ⊕ Site L, ∑ j : Site L ⊕ Site L, (f (twoSite i) - f (twoSite j)) ^ 2

/-- (40.8) [ct:full]: the entries of `𝒯` have modulus at most `1`. -/
lemma energy_T_sq_le (Y E δ γ : ℝ) (hY : 0 < Y) (hδ : 0 < δ) (hγ : 0 < γ) (q : energy_Sp L)
    (i j : Site L ⊕ Site L) :
    ‖ctTwo Y δ (energy_str q) (energy_st Y E δ γ q) i j‖ ^ 2 ≤ 1 := by
  classical
  have hfull := (ct_full Y E δ γ q.2.2 (q.1.1 + Y⁻¹ • q.2.1) (energy_str q) hY hδ hγ
    (fun x => sq_nonneg _)).2.2.2.1 (Pi.single j 1)
  change ∑ i, ‖(ctTwo Y δ (energy_str q) (energy_st Y E δ γ q) *ᵥ Pi.single j 1) i‖ ^ 2 ≤
    ∑ i, ‖(Pi.single j (1 : ℂ) : Site L ⊕ Site L → ℂ) i‖ ^ 2 at hfull
  rw [Matrix.mulVec_single_one] at hfull
  have h1 : ∑ i, ‖(Pi.single j (1 : ℂ) : Site L ⊕ Site L → ℂ) i‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [h1] at hfull
  refine le_trans ?_ hfull
  exact Finset.single_le_sum (f := fun i => ‖(ctTwo Y δ (energy_str q)
    (energy_st Y E δ γ q)).col j i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- `0 ≤ 𝓔_f ≤ ½∑(f_i − f_j)²`. -/
lemma energy_E_bounds (Y E δ γ : ℝ) (hY : 0 < Y) (hδ : 0 < δ) (hγ : 0 < γ) (f : Site L → ℝ)
    (q : energy_Sp L) : 0 ≤ energy_E Y E δ γ f q ∧ energy_E Y E δ γ f q ≤ energy_Ef f := by
  unfold energy_E ctEnergy energy_Ef
  refine ⟨by positivity, mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => ?_) (by norm_num)⟩
  exact mul_le_of_le_one_left (sq_nonneg _) (energy_T_sq_le Y E δ γ hY hδ hγ q i j)

/-- `0 ≤ J`, and at a time `s ≥ 0` with `γ ≤ 1`, `J ≤ ∑_{b,x} d(b,x)^k / (β_s L²)`. -/
lemma energy_J_bounds (Y E δ γ : ℝ) (hY : 0 < Y) (hδ : 0 < δ) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (k : ℕ) (q : energy_Sp L) :
    0 ≤ energy_J Y E δ γ k q ∧ (0 ≤ q.2.2 → energy_J Y E δ γ k q ≤
      (∑ b : Site L, ∑ x : Site L, (torusDist b x : ℝ) ^ k) / (remVar γ q.2.2 * (L : ℝ) ^ 2)) := by
  have hβ : 0 < remVar γ q.2.2 := mul_pos hγ (Real.exp_pos _)
  have hL : 0 < (L : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))) 2
  have hden : 0 < (energy_st Y E δ γ q).β * (L : ℝ) ^ 2 := mul_pos hβ hL
  have hrho : ∀ b x, 0 ≤ (energy_st Y E δ γ q).rho b x := fun b x =>
    mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  unfold energy_J ctJ
  refine ⟨div_nonneg (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun x _ =>
    mul_nonneg (pow_nonneg (hrho b x) k) (sq_nonneg _)) hden.le, fun hs => ?_⟩
  refine div_le_div_of_nonneg_right ?_ hden.le |>.trans_eq rfl
  refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun x _ => ?_
  have hh : (energy_st Y E δ γ q).h ≤ 1 := by
    change remVar γ q.2.2 / (1 / γ) ≤ 1
    unfold remVar
    rw [div_div_eq_mul_div, div_one]
    have : Real.exp (-q.2.2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc γ * Real.exp (-q.2.2) * γ ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by norm_num
  have hr : (energy_st Y E δ γ q).rho b x ≤ (torusDist b x : ℝ) := by
    unfold RespData.rho
    calc (torusDist b x : ℝ) * Real.sqrt (energy_st Y E δ γ q).h ≤ (torusDist b x : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 hh) (Nat.cast_nonneg _)
      _ = _ := mul_one _
  calc (energy_st Y E δ γ q).rho b x ^ k *
        ‖ctTwo Y δ (energy_str q) (energy_st Y E δ γ q) (Sum.inr b) (Sum.inl x)‖ ^ 2
      ≤ (torusDist b x : ℝ) ^ k * 1 :=
        mul_le_mul (pow_le_pow_left₀ (hrho b x) hr k)
          (energy_T_sq_le Y E δ γ hY hδ hγ q _ _) (sq_nonneg _) (pow_nonneg (Nat.cast_nonneg _) k)
    _ = _ := mul_one _

/-- The generator bound `𝔇(𝓔_f + C_vV·J) ≤ C_v(1 + C_m)V` at a point where (40.14)
[ct:variation] gives `𝔇𝓔_f ≤ C_vV(1 + J)` and (40.13) [ct:moment] gives `𝔇J ≤ −J + C_m`. -/
lemma energy_genJ_le (Y E δ γ : ℝ) (hY : 0 < Y) (hδ : 0 < δ) (hγ : 0 < γ) (f : Site L → ℝ)
    (k : ℕ) {Cv Cm : ℝ} (hCv : 0 ≤ Cv) (v₀ a : Site L → ℝ) (ha : ∀ x, 0 ≤ a x)
    (Z : Site L → ℝ) (s : ℝ)
    (hv : ctGen Y E δ γ v₀ a (fun d => ctEnergy (ctTwo Y δ a d) f) Z s ≤
      Cv * (L : ℝ) ^ 2 * (1 + ctJ k (ctSt Y E δ γ v₀ a s Z) (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z))))
    (hm : ctGen Y E δ γ v₀ a (fun d => ctJ k d (ctTwo Y δ a d)) Z s ≤
      -ctJ k (ctSt Y E δ γ v₀ a s Z) (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z)) + Cm) :
    energy_genJ γ (energy_Psi Y E δ γ f k (Cv * (L : ℝ) ^ 2))
        ((v₀, fun x => Real.sqrt (a x)), (Z, s)) ≤ Cv * (1 + Cm) * (L : ℝ) ^ 2 := by
  have hE := energy_E_contDiff (L := L) Y E δ γ hY hδ hγ f
  have hJ := energy_J_contDiff (L := L) Y E δ γ hY hδ hγ k
  have hstr : ∀ p : (Site L → ℝ) × ℝ, energy_str ((v₀, fun x => Real.sqrt (a x)), p) = a :=
    energy_str_sqrt v₀ a ha
  have hgE := energy_ctGen_eq Y E δ γ v₀ a hE (fun d => ctEnergy (ctTwo Y δ a d) f)
    (fun Z s => by simp only [energy_E, energy_st, hstr]) Z s
  have hgJ := energy_ctGen_eq Y E δ γ v₀ a hJ (fun d => ctJ k d (ctTwo Y δ a d))
    (fun Z s => by simp only [energy_J, energy_st, hstr]) Z s
  rw [← energy_gen_eq (energy_Psi_contDiff Y E δ γ hY hδ hγ f k _), energy_Psi,
    energy_gen_add γ hE hJ, ← hgE, ← hgJ]
  have hc : 0 ≤ Cv * (L : ℝ) ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hm hc
  nlinarith

/-! ### Node times, step variances and the mesh -/

section Nodes

variable {n : ℕ}

omit [NeZero L] in
/-- The node time at a node of the grid. -/
lemma energy_gridTime_fin (g : GridNodes n) (k : Fin (n + 1)) : gridTime g k = g.time k := by
  unfold gridTime
  congr 1
  exact Fin.ext (min_eq_left (Nat.lt_succ_iff.1 k.isLt))

omit [NeZero L] in
/-- Node times increase. -/
lemma energy_gridTime_mono (g : GridNodes n) {k k' : ℕ} (h : k ≤ k') :
    gridTime g k ≤ gridTime g k' :=
  g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n h))

omit [NeZero L] in
/-- Node times are `≥ 0`. -/
lemma energy_gridTime_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ gridTime g k := by
  have h := energy_gridTime_mono g (Nat.zero_le k)
  have h0 : gridTime g 0 = 0 := by
    have := energy_gridTime_fin g 0
    simp only [Fin.val_zero] at this
    rw [this, g.time_zero]
  linarith

omit [NeZero L] in
/-- Node times are at most the last node time. -/
lemma energy_gridTime_le_last (g : GridNodes n) (k : ℕ) :
    gridTime g k ≤ g.time (Fin.last n) :=
  g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_right k n))

omit [NeZero L] in
/-- The step variance is `β_{s_k} − β_{s_{k+1}}` before the last node. -/
lemma energy_stepVarN_eq (g : GridNodes n) (γ : ℝ) {k : ℕ} (hk : k < n) :
    g.stepVarN γ k = remVar γ (gridTime g k) - remVar γ (gridTime g (k + 1)) := by
  rw [GridNodes.stepVarN, dite_eq_left hk, GridNodes.stepVar]
  have h1 : gridTime g k = g.time (Fin.castSucc ⟨k, hk⟩) :=
    energy_gridTime_fin g (Fin.castSucc ⟨k, hk⟩)
  have h2 : gridTime g (k + 1) = g.time (Fin.succ ⟨k, hk⟩) :=
    energy_gridTime_fin g (Fin.succ ⟨k, hk⟩)
  rw [h1, h2]

omit [NeZero L] in
/-- Every step is at most the mesh. -/
lemma energy_step_le_mesh (g : GridNodes n) {k : ℕ} (hk : k < n) :
    gridTime g (k + 1) - gridTime g k ≤ g.mesh := by
  have h1 : gridTime g k = g.time (Fin.castSucc ⟨k, hk⟩) :=
    energy_gridTime_fin g (Fin.castSucc ⟨k, hk⟩)
  have h2 : gridTime g (k + 1) = g.time (Fin.succ ⟨k, hk⟩) :=
    energy_gridTime_fin g (Fin.succ ⟨k, hk⟩)
  rw [h1, h2]
  exact le_ciSup (f := fun k : Fin n => g.time k.succ - g.time k.castSucc)
    (Set.finite_range _).bddAbove ⟨k, hk⟩

omit [NeZero L] in
/-- The mesh is `≥ 0`. -/
lemma energy_mesh_nonneg (g : GridNodes n) : 0 ≤ g.mesh :=
  Real.iSup_nonneg fun k => sub_nonneg.2 (g.strictMono.monotone (Fin.castSucc_le_succ k))

omit [NeZero L] in
/-- `0 ≤ v_k ≤ γ·mesh`. -/
lemma energy_stepVarN_le (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) :
    0 ≤ g.stepVarN γ k ∧ g.stepVarN γ k ≤ γ * g.mesh := by
  by_cases hk : k < n
  · rw [energy_stepVarN_eq g γ hk]
    have hs := energy_gridTime_nonneg g k
    have hss := energy_gridTime_mono g (Nat.le_succ k)
    have hm := energy_step_le_mesh g hk
    set s := gridTime g k
    set s' := gridTime g (k + 1)
    unfold remVar
    have he : Real.exp (-s') = Real.exp (-s) * Real.exp (-(s' - s)) := by
      rw [← Real.exp_add]
      ring_nf
    have h1 : 1 - (s' - s) ≤ Real.exp (-(s' - s)) := by
      have := Real.add_one_le_exp (-(s' - s))
      linarith
    have h2 : Real.exp (-(s' - s)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h3 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h4 : 0 < Real.exp (-s) := Real.exp_pos _
    rw [he]
    constructor
    · have : 0 ≤ Real.exp (-s) * (1 - Real.exp (-(s' - s))) :=
        mul_nonneg h4.le (by linarith)
      nlinarith
    · have : Real.exp (-s) * (1 - Real.exp (-(s' - s))) ≤ g.mesh := by
        calc Real.exp (-s) * (1 - Real.exp (-(s' - s))) ≤ 1 * (s' - s) :=
              mul_le_mul h3 (by linarith) (by linarith) zero_le_one
          _ ≤ g.mesh := by linarith
      nlinarith
  · rw [GridNodes.stepVarN, dite_eq_right hk]
    exact ⟨le_rfl, mul_nonneg hγ (energy_mesh_nonneg g)⟩

omit [NeZero L] in
/-- The step variances from node `k` over `J` steps sum to `β_{s_k} − β_{s_{k+J}}`. -/
lemma energy_stepVar_sum (g : GridNodes n) (γ : ℝ) (k J : ℕ) (hJ : k + J ≤ n) :
    ∑ m ∈ Finset.range J, g.stepVarN γ (k + m) =
      remVar γ (gridTime g k) - remVar γ (gridTime g (k + J)) := by
  rw [Finset.sum_congr rfl fun m hm => energy_stepVarN_eq g γ
    (by have := Finset.mem_range.1 hm; omega)]
  have := Finset.sum_range_sub' (fun m => remVar γ (gridTime g (k + m))) J
  simpa [add_assoc] using this

omit [NeZero L] in
/-- The steps from node `k` over `J` steps sum to `s_{k+J} − s_k`. -/
lemma energy_time_sum (g : GridNodes n) (k J : ℕ) :
    ∑ m ∈ Finset.range J, (gridTime g (k + m + 1) - gridTime g (k + m)) =
      gridTime g (k + J) - gridTime g k := by
  have := Finset.sum_range_sub (fun m => gridTime g (k + m)) J
  simpa [add_assoc] using this

omit [NeZero L] in
/-- `∑_{m<J} v_{k+m} ≤ γ`. -/
lemma energy_stepVar_sum_le (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (k J : ℕ) (hJ : k + J ≤ n) :
    ∑ m ∈ Finset.range J, g.stepVarN γ (k + m) ≤ γ := by
  rw [energy_stepVar_sum g γ k J hJ]
  have h1 : remVar γ (gridTime g k) ≤ γ := by
    unfold remVar
    calc γ * Real.exp (-gridTime g k) ≤ γ * 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2
            (by linarith [energy_gridTime_nonneg g k])) hγ
      _ = γ := mul_one γ
  have h2 : 0 ≤ remVar γ (gridTime g (k + J)) := mul_nonneg hγ (Real.exp_pos _).le
  linarith

end Nodes

/-! ### The grid errors -/

section Errors

variable {n : ℕ}

omit [NeZero L] in
/-- At the truncation cap, `e^{−x²/2} ≤ (2n|ι|)⁻¹ N_g^{−2}`. -/
lemma energy_exp_le {d : ℕ} {Ng D x : ℝ} (hn : 0 < n) (hd : 0 < d) (hNg : 1 ≤ Ng) (hD : 0 ≤ D)
    (hcap : truncCap d n Ng D ≤ x) :
    Real.exp (-x ^ 2 / 2) ≤ (2 * n * d : ℝ)⁻¹ / Ng ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hA : (1 : ℝ) ≤ 2 * n * d := by nlinarith
  have hlN : 0 ≤ Real.log Ng := Real.log_nonneg hNg
  have hrad : 0 ≤ 2 * Real.log (2 * n * d) + 2 * (D + 2) * Real.log Ng := by
    have := Real.log_nonneg hA
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (D + 2)) hlN
    linarith
  have hc0 : 0 ≤ truncCap d n Ng D := Real.sqrt_nonneg _
  have hsq : 2 * Real.log (2 * n * d) + 2 * (D + 2) * Real.log Ng ≤ x ^ 2 := by
    have h := pow_le_pow_left₀ hc0 hcap 2
    rwa [truncCap, Real.sq_sqrt hrad] at h
  have hNg0 : 0 < Ng := by linarith
  calc Real.exp (-x ^ 2 / 2) ≤ Real.exp (-Real.log (2 * n * d) + -(2 * Real.log Ng)) := by
        refine Real.exp_le_exp.2 ?_
        nlinarith
    _ = (2 * n * d : ℝ)⁻¹ / Ng ^ 2 := by
        rw [Real.exp_add, Real.exp_neg, Real.exp_log (by linarith), Real.exp_neg,
          ← Real.log_rpow hNg0, Real.exp_log (by positivity), div_eq_mul_inv]
        norm_cast

omit [NeZero L] in
/-- `√v_k · x ≤ 1` and `v_k ≤ N_g^{−2}` when `mesh ≤ N_g^{−2}`, `x² ≤ N_g` and `γ ≤ 1`. -/
lemma energy_v_small (g : GridNodes n) {γ Ng x : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hNg : 1 ≤ Ng)
    (hmesh : g.mesh ≤ 1 / Ng ^ 2) (hx : 0 ≤ x) (hxN : x ^ 2 ≤ Ng) (k : ℕ) :
    g.stepVarN γ k ≤ 1 / Ng ^ 2 ∧ Real.sqrt (g.stepVarN γ k) * x ≤ 1 := by
  have hv := energy_stepVarN_le g hγ.le k
  have hm0 := energy_mesh_nonneg g
  have hv1 : g.stepVarN γ k ≤ 1 / Ng ^ 2 :=
    hv.2.trans ((mul_le_of_le_one_left hm0 hγ1).trans hmesh)
  refine ⟨hv1, ?_⟩
  have hsq : (Real.sqrt (g.stepVarN γ k) * x) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt hv.1]
    have hNg0 : 0 < Ng := by linarith
    calc g.stepVarN γ k * x ^ 2 ≤ 1 / Ng ^ 2 * Ng :=
          mul_le_mul hv1 hxN (sq_nonneg _) (by positivity)
      _ = 1 / Ng := by field_simp
      _ ≤ 1 := by rw [div_le_one hNg0]; exact hNg
  exact (pow_le_one_iff_of_nonneg (by positivity) (by norm_num)).1 hsq

omit [NeZero L] in
/-- The summed Taylor errors: `∑_{m<J} taylorErr(d, v_{k₁+m}, x) ≤ (d^{3/2}/2 + 3)/N_g`. -/
lemma energy_taylor_sum (g : GridNodes n) {γ Ng x D : ℝ} {d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hNg : 1 ≤ Ng) (hmesh : g.mesh ≤ 1 / Ng ^ 2) (hx : 1 ≤ x)
    (hxN : x ^ 2 ≤ Ng) (hdN : (d : ℝ) ≤ Ng) (hD : 0 ≤ D) (hcap : truncCap d n Ng D ≤ x)
    (k₁ J : ℕ) (hJ : k₁ + J ≤ n) :
    ∑ m ∈ Finset.range J, taylorErr d (g.stepVarN γ (k₁ + m)) x ≤
      ((d : ℝ) ^ (3 / 2 : ℝ) / 2 + 3) / Ng := by
  have hNg0 : 0 < Ng := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hexp := energy_exp_le hn hd hNg hD hcap
  have hxle : x ≤ Ng := by nlinarith
  have hgt : gaussTail d x ≤ 3 / (2 * n) / Ng := by
    unfold gaussTail
    have h1 : (d : ℝ) * (x + 1 + d) ≤ d * (3 * Ng) := by
      apply mul_le_mul_of_nonneg_left _ hd0.le
      linarith
    calc (d : ℝ) * (x + 1 + d) * Real.exp (-x ^ 2 / 2) ≤ d * (3 * Ng) *
          ((2 * n * d : ℝ)⁻¹ / Ng ^ 2) :=
          mul_le_mul h1 hexp (Real.exp_pos _).le (by positivity)
      _ = 3 / (2 * n) / Ng := by field_simp
  have hterm : ∀ m ∈ Finset.range J, taylorErr d (g.stepVarN γ (k₁ + m)) x ≤
      (d : ℝ) ^ (3 / 2 : ℝ) / 2 * (g.stepVarN γ (k₁ + m) / Ng) + 2 * (3 / (2 * n) / Ng) := by
    intro m _
    have hv := energy_stepVarN_le g hγ.le (k₁ + m)
    obtain ⟨hv1, hvx⟩ := energy_v_small g hγ hγ1 hNg hmesh hx0 hxN (k₁ + m)
    set v := g.stepVarN γ (k₁ + m)
    have hsv : Real.sqrt v ≤ 1 / Ng := by
      rw [show (1 : ℝ) / Ng = Real.sqrt (1 / Ng ^ 2) by
        rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hNg0.le, Real.sqrt_one]]
      exact Real.sqrt_le_sqrt hv1
    have h32 : v ^ (3 / 2 : ℝ) ≤ v / Ng := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hv.1 (by norm_num),
        Real.rpow_one, ← Real.sqrt_eq_rpow, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hsv hv.1
    have hv1' : v ≤ 1 := hv1.trans (by
      rw [div_le_one (by positivity)]
      nlinarith)
    have hsv1 : Real.sqrt v ≤ 1 := Real.sqrt_le_one.2 hv1'
    have hpre : Real.sqrt v / x + v / 2 ≤ 2 := by
      have : Real.sqrt v / x ≤ 1 := (div_le_one (by linarith)).2 (hsv1.trans hx)
      linarith
    unfold taylorErr
    have hg0 : 0 ≤ gaussTail d x := by unfold gaussTail; positivity
    have hA : (d : ℝ) ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 ≤
        (d : ℝ) ^ (3 / 2 : ℝ) / 2 * (v / Ng) := by
      have := mul_le_mul_of_nonneg_left h32 (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ (3 / 2 : ℝ))
      linarith
    have hB : (Real.sqrt v / x + v / 2) * gaussTail d x ≤ 2 * (3 / (2 * n) / Ng) :=
      mul_le_mul hpre hgt hg0 (by norm_num)
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  have hsum := energy_stepVar_sum_le g hγ.le k₁ J hJ
  have hJn : (J : ℝ) ≤ n := by exact_mod_cast (by omega : J ≤ n)
  have h1 : (d : ℝ) ^ (3 / 2 : ℝ) / 2 * ((∑ m ∈ Finset.range J, g.stepVarN γ (k₁ + m)) / Ng) ≤
      (d : ℝ) ^ (3 / 2 : ℝ) / 2 / Ng := by
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hNg0.le
    have := mul_le_mul_of_nonneg_left (hsum.trans hγ1) (by positivity :
      (0 : ℝ) ≤ (d : ℝ) ^ (3 / 2 : ℝ) / 2)
    linarith
  have h2 : (J : ℝ) * (2 * (3 / (2 * n) / Ng)) ≤ 3 / Ng := by
    rw [show (J : ℝ) * (2 * (3 / (2 * n) / Ng)) = (J / n) * (3 / Ng) by field_simp]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by linarith)).2 hJn)
  rw [add_div]
  linarith

omit [NeZero L] in
/-- `∑_{m<J} Δ_m² ≤ s_n / N_g` when `mesh ≤ N_g^{−2}`. -/
lemma energy_time_sq_sum (g : GridNodes n) {Ng : ℝ} (hNg : 1 ≤ Ng) (hmesh : g.mesh ≤ 1 / Ng ^ 2)
    (k₁ J : ℕ) (hJ : k₁ + J ≤ n) :
    ∑ m ∈ Finset.range J, (gridTime g (k₁ + m + 1) - gridTime g (k₁ + m)) ^ 2 ≤
      g.time (Fin.last n) / Ng := by
  have hNg0 : 0 < Ng := by linarith
  have hm1 : g.mesh ≤ 1 / Ng := hmesh.trans (by
    rw [div_le_div_iff₀ (by positivity) hNg0]
    nlinarith)
  have hterm : ∀ m ∈ Finset.range J, (gridTime g (k₁ + m + 1) - gridTime g (k₁ + m)) ^ 2 ≤
      (1 / Ng) * (gridTime g (k₁ + m + 1) - gridTime g (k₁ + m)) := by
    intro m hm
    have hk : k₁ + m < n := by have := Finset.mem_range.1 hm; omega
    have h0 : 0 ≤ gridTime g (k₁ + m + 1) - gridTime g (k₁ + m) :=
      sub_nonneg.2 (energy_gridTime_mono g (Nat.le_succ _))
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((energy_step_le_mesh g hk).trans hm1) h0
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, energy_time_sum g k₁ J]
  have h1 := energy_gridTime_le_last g (k₁ + J)
  have h2 := energy_gridTime_nonneg g k₁
  rw [one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right (by linarith) hNg0.le

end Errors

/-! ### The relative process, frozen at the guard, and the node states -/

section Frozen

variable {n : ℕ}

/-- The relative grid process `Z_{k₁+m} − Z_{k₁}`, frozen when it leaves the ball of radius `R`
or when a draw leaves `[−x, x]`. -/
def energy_X (g : GridNodes n) (γ R x : ℝ) (k₁ m : ℕ)
    (ω : GridSpace (Site L) n fun _ => Site L → ℝ) : Site L → ℝ :=
  (frozenSeq g γ (fun _ => Metric.closedBall (0 : Site L → ℝ) R) x k₁ (fun _ => 0) ω m).2

/-- The parameter `θ = (V_i + Φ₁, √Φ₂)` of the history after node `k₁`. -/
def energy_th (Y γ : ℝ) (g : GridNodes n) (k₀ k₁ : Fin (n + 1))
    (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ))
    (ω : GridSpace (Site L) n fun _ => Site L → ℝ) : (Site L → ℝ) × (Site L → ℝ) :=
  (ctHistVi Y γ g k₀ k₁ ω + (Φ (ctHistVi Y γ g k₀ k₁ ω, ω.1 k₁)).1,
    fun x => Real.sqrt (ctHistStr Y γ g k₀ k₁ Φ ω x))

omit [NeZero L] in
/-- One step of the grid process `Z`. -/
lemma energy_Z_succ (g : GridNodes n) (γ : ℝ) (ω : GridSpace (Site L) n fun _ => Site L → ℝ)
    (k : ℕ) : ctGridZ g γ ω (k + 1) =
      ctGridZ g γ ω k + Real.sqrt (g.stepVarN γ k) • drawAt ω k := by
  funext y
  simp only [ctGridZ, Finset.sum_range_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

open scoped Classical in
/-- One step of the frozen process. -/
lemma energy_frozen_succ (g : GridNodes n) (γ R x : ℝ) (k₁ m : ℕ)
    (ω : GridSpace (Site L) n fun _ => Site L → ℝ) :
    frozenSeq g γ (fun _ => Metric.closedBall (0 : Site L → ℝ) R) x k₁ (fun _ => 0) ω (m + 1) =
      if (frozenSeq g γ (fun _ => Metric.closedBall (0 : Site L → ℝ) R) x k₁ (fun _ => 0) ω
            m).1 = true ∧
          energy_X g γ R x k₁ m ω ∈ Metric.closedBall (0 : Site L → ℝ) R ∧
          ∀ y, |drawAt ω (k₁ + m) y| ≤ x then
        (true, energy_X g γ R x k₁ m ω + Real.sqrt (g.stepVarN γ (k₁ + m)) • drawAt ω (k₁ + m))
      else (false, energy_X g γ R x k₁ m ω) :=
  rfl

/-- The frozen process stays in the ball of radius `R + 1` when every step is `≤ 1`. -/
lemma energy_X_norm (g : GridNodes n) (γ : ℝ) {R x : ℝ} (hR : 0 ≤ R) (hx : 0 ≤ x)
    (hvx : ∀ k, Real.sqrt (g.stepVarN γ k) * x ≤ 1) (k₁ : ℕ)
    (ω : GridSpace (Site L) n fun _ => Site L → ℝ) (m : ℕ) :
    ‖energy_X g γ R x k₁ m ω‖ ≤ R + 1 := by
  induction m with
  | zero =>
    change ‖(0 : Site L → ℝ)‖ ≤ R + 1
    rw [norm_zero]
    linarith
  | succ m ih =>
    have hstep := frozenSeq_step_le g γ (fun _ => Metric.closedBall (0 : Site L → ℝ) R) hx k₁
      (fun _ => 0) ω m
    change ‖energy_X g γ R x k₁ (m + 1) ω - energy_X g γ R x k₁ m ω‖ ≤ _ at hstep
    unfold energy_X
    rw [energy_frozen_succ]
    split_ifs with h
    · have h1 : ‖energy_X g γ R x k₁ m ω‖ ≤ R := by simpa using h.2.1
      have h2 : ‖Real.sqrt (g.stepVarN γ (k₁ + m)) • drawAt ω (k₁ + m)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        refine le_trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hx).2
          fun y => ?_) (Real.sqrt_nonneg _)) (hvx _)
        rw [Real.norm_eq_abs]
        exact h.2.2 y
      exact (norm_add_le _ _).trans (by linarith)
    · exact ih

/-- While the frozen process is alive it is the relative grid process `Z_{k₁+m} − Z_{k₁}`. -/
lemma energy_X_alive (g : GridNodes n) (γ R x : ℝ) (k₁ : ℕ)
    (ω : GridSpace (Site L) n fun _ => Site L → ℝ) (m : ℕ)
    (h : (frozenSeq g γ (fun _ => Metric.closedBall (0 : Site L → ℝ) R) x k₁ (fun _ => 0) ω
      m).1 = true) :
    energy_X g γ R x k₁ m ω = ctGridZ g γ ω (k₁ + m) - ctGridZ g γ ω k₁ := by
  induction m with
  | zero =>
    change (0 : Site L → ℝ) = _
    rw [add_zero, sub_self]
  | succ m ih =>
    rw [energy_frozen_succ] at h
    unfold energy_X
    rw [energy_frozen_succ]
    split_ifs at h ⊢ with hc
    · change energy_X g γ R x k₁ m ω + _ = _
      rw [ih hc.1, ← add_assoc, energy_Z_succ]
      abel

/-- On the truncation event, the frozen process is alive up to its first exit from the ball. -/
lemma energy_alive_of (g : GridNodes n) (γ R : ℝ) {x : ℝ} (hx : 0 ≤ x) (k₁ : ℕ)
    (ω : GridSpace (Site L) n fun _ => Site L → ℝ) (hω : ω ∈ truncEvent x) (m : ℕ)
    (hin : ∀ j < m, ‖ctGridZ g γ ω (k₁ + j) - ctGridZ g γ ω k₁‖ ≤ R) :
    (frozenSeq g γ (fun _ => Metric.closedBall (0 : Site L → ℝ) R) x k₁ (fun _ => 0) ω
      m).1 = true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm := ih fun j hj => hin j (Nat.lt_succ_of_lt hj)
    have hc : (frozenSeq g γ (fun _ => Metric.closedBall (0 : Site L → ℝ) R) x k₁ (fun _ => 0) ω
          m).1 = true ∧ energy_X g γ R x k₁ m ω ∈ Metric.closedBall (0 : Site L → ℝ) R ∧
        ∀ y, |drawAt ω (k₁ + m) y| ≤ x := by
      refine ⟨hm, ?_, fun y => ?_⟩
      · rw [energy_X_alive g γ R x k₁ ω m hm]
        simpa using hin m (Nat.lt_succ_self m)
      · unfold drawAt
        split_ifs
        · exact hω _ y
        · rw [Pi.zero_apply, abs_zero]
          exact hx
    rw [energy_frozen_succ, ite_eq_left hc]

omit [NeZero L] in
/-- The draw of step `m` is known at node `k > m`. -/
lemma energy_drawAt_meas {m k : ℕ} (h : m < k) :
    Measurable[gridPast k] (fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) => drawAt ω m) := by
  let _ : MeasurableSpace (GridSpace (Site L) n fun _ => Site L → ℝ) := gridPast k
  by_cases hm : m < n
  · simp only [drawAt, dite_eq_left hm]
    exact Measurable.of_comap_le
      (le_sup_of_le_right (le_iSup₂_of_le (⟨m, hm⟩ : Fin n) h le_rfl))
  · simp only [drawAt, dite_eq_right hm]
    exact measurable_const

omit [NeZero L] in
/-- `Z_k` is known at node `k' ≥ k`. -/
lemma energy_Z_meas (g : GridNodes n) (γ : ℝ) {k k' : ℕ} (h : k ≤ k') :
    Measurable[gridPast k']
      (fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) => ctGridZ g γ ω k) := by
  let _ : MeasurableSpace (GridSpace (Site L) n fun _ => Site L → ℝ) := gridPast k'
  refine Measurable.of_eval fun y => ?_
  refine Finset.measurable_sum _ fun m hm => ?_
  exact measurable_const.mul ((measurable_pi_apply y).comp
    (energy_drawAt_meas (by have := Finset.mem_range.1 hm; omega)))

omit [NeZero L] in
/-- The seed of node `j` is known at node `k ≥ j`. -/
lemma energy_seed_meas (j : Fin (n + 1)) {k : ℕ} (h : (j : ℕ) ≤ k) :
    Measurable[gridPast k] (fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) => ω.1 j) :=
  Measurable.of_comap_le (le_sup_of_le_left (le_iSup₂_of_le j h le_rfl))

omit [NeZero L] in
/-- The parameter `θ` is known at node `k₁`. -/
lemma energy_th_meas (Y γ : ℝ) (g : GridNodes n) (k₀ k₁ : Fin (n + 1)) (hk : k₀ < k₁)
    {Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)} (hΦ : Measurable Φ) :
    Measurable[gridPast k₁] (energy_th Y γ g k₀ k₁ Φ) := by
  let _ : MeasurableSpace (GridSpace (Site L) n fun _ => Site L → ℝ) := gridPast k₁
  have hVi : Measurable (ctHistVi (L := L) Y γ g k₀ k₁) := by
    unfold ctHistVi
    have h1 := energy_Z_meas (L := L) g γ (le_refl (k₁ : ℕ))
    have h2 := energy_Z_meas (L := L) g γ (le_of_lt hk)
    exact (energy_seed_meas (L := L) k₀ (le_of_lt hk)).add ((h1.sub h2).const_smul Y⁻¹)
  have hP : Measurable fun ω => Φ (ctHistVi Y γ g k₀ k₁ ω, ω.1 k₁) :=
    hΦ.comp (hVi.prodMk (energy_seed_meas (L := L) k₁ le_rfl))
  refine (hVi.add hP.fst).prodMk (Measurable.of_eval fun y => ?_)
  exact ((measurable_pi_apply y).comp hP.snd).sqrt

/-- The state at node `k` is the state of the joint variable `(θ, Z_k − Z_{k₁}, s_k)`. -/
lemma energy_node_eq (Y E δ γ : ℝ) (g : GridNodes n) (k₀ k₁ : Fin (n + 1))
    (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ))
    (hΦ : ∀ w x, 0 ≤ (Φ w).2 x) (ω : GridSpace (Site L) n fun _ => Site L → ℝ) (k : ℕ) :
    ctHistStr Y γ g k₀ k₁ Φ ω = energy_str ((energy_th Y γ g k₀ k₁ Φ ω,
      (ctGridZ g γ ω k - ctGridZ g γ ω k₁, gridTime g k)) : energy_Sp L) ∧
    ctNode Y E δ γ g k₀ k₁ Φ ω k = energy_st Y E δ γ (energy_th Y γ g k₀ k₁ Φ ω,
      (ctGridZ g γ ω k - ctGridZ g γ ω k₁, gridTime g k)) := by
  have ha : ctHistStr Y γ g k₀ k₁ Φ ω = energy_str ((energy_th Y γ g k₀ k₁ Φ ω,
      (ctGridZ g γ ω k - ctGridZ g γ ω k₁, gridTime g k)) : energy_Sp L) :=
    funext fun x => (Real.sq_sqrt (hΦ _ x)).symm
  refine ⟨ha, ?_⟩
  unfold ctNode energy_st ctSt
  rw [← ha]
  rfl

end Frozen

/-! ### The excursion of the grid process -/

section Excursion

variable {n : ℕ}

omit [NeZero L] in
/-- `Z_k − Z_{k₀}` is the sum of the steps `j ∈ [k₀, k)`. -/
lemma energy_Z_sub (g : GridNodes n) (γ : ℝ) (ω : GridSpace (Site L) n fun _ => Site L → ℝ)
    {k₀ k : ℕ} (h : k₀ ≤ k) (y : Site L) :
    ctGridZ g γ ω k y - ctGridZ g γ ω k₀ y = ∑ j ∈ Finset.range k,
      (if k₀ ≤ j then Real.sqrt (g.stepVarN γ j) * drawAt ω j y else 0) := by
  rw [← Finset.sum_filter]
  have hf : (Finset.range k).filter (fun j => k₀ ≤ j) = Finset.Ico k₀ k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    tauto
  rw [hf, Finset.sum_Ico_eq_sub _ h]
  rfl

/-- The maximal bound for the excursion of the grid process after node `k₀`:
`P(∃ k ∈ [k₀, n], ∃ y, |Z_k(y) − Z_{k₀}(y)| > r) ≤ 2|Λ_L| e^{−r²/(2γ)}`. -/
lemma energy_excursion (P : ∀ _ : Fin (n + 1), Measure (Site L → ℝ))
    [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (k₀ : ℕ) {r : ℝ}
    (hr : 0 ≤ r) :
    gridMeasure P {ω : GridSpace (Site L) n fun _ => Site L → ℝ | ∃ k, k₀ ≤ k ∧ k ≤ n ∧ ∃ y,
        r < |ctGridZ g γ ω k y - ctGridZ g γ ω k₀ y|} ≤
      ENNReal.ofReal (2 * Fintype.card (Site L) * Real.exp (-r ^ 2 / (2 * γ))) := by
  classical
  set σ : Bool → ℝ := fun b => if b then 1 else -1 with hσ
  have hσsq : ∀ b, σ b ^ 2 = 1 := fun b => by cases b <;> simp [hσ]
  set a : Site L → Bool → ℕ → (GridSpace (Site L) n fun _ => Site L → ℝ) → Site L → ℝ :=
    fun y b j _ y' => if k₀ ≤ j ∧ y' = y then σ b else 0 with ha
  set Ev : Site L × Bool → Set (GridSpace (Site L) n fun _ => Site L → ℝ) := fun p =>
    {ω | ∃ k ≤ n, r ≤ ∑ j ∈ Finset.range k, (fun _ _ _ => (1 : ℝ)) j ω (drawAt ω j) *
      Real.sqrt (g.stepVarN γ j) * ∑ y', a p.1 p.2 j ω y' * drawAt ω j y'} with hEv
  have hsum : ∀ y b j ω (w : Site L → ℝ), ∑ y', a y b j ω y' * w y' =
      if k₀ ≤ j then σ b * w y else 0 := by
    intro y b j ω w
    simp only [ha]
    split_ifs with hj
    · rw [Finset.sum_eq_single y (fun y' _ hy' => by simp [hj, hy']) (by simp)]
      simp [hj]
    · simp [hj]
  have hsq : ∀ y b j ω, ∑ y', a y b j ω y' ^ 2 ≤ 1 := by
    intro y b j ω
    simp only [ha]
    by_cases hj : k₀ ≤ j
    · rw [Finset.sum_eq_single y (fun y' _ hy' => by simp [hj, hy']) (by simp)]
      simp [hj, hσsq]
    · simp [hj]
  have hEv : ∀ p, gridMeasure P (Ev p) ≤ ENNReal.ofReal (Real.exp (-r ^ 2 / (2 * γ))) := by
    intro p
    have h := grid_scalar_maximal P g hγ (a p.1 p.2) (fun j => measurable_const)
      (fun _ _ _ => (1 : ℝ)) (fun j => measurable_const) (fun _ _ _ => Or.inr rfl)
      (fun _ _ _ => rfl) (Real.sqrt_pos.2 hγ) hr (fun ω => by
        rw [Real.sq_sqrt hγ.le]
        calc ∑ j ∈ Finset.range n, g.stepVarN γ j * ∑ y, a p.1 p.2 j ω y ^ 2
            ≤ ∑ j ∈ Finset.range n, g.stepVarN γ (0 + j) := Finset.sum_le_sum fun j _ => by
              rw [zero_add]
              exact mul_le_of_le_one_right (energy_stepVarN_le g hγ.le j).1 (hsq _ _ _ ω)
          _ ≤ γ := energy_stepVar_sum_le g hγ.le 0 n (by omega))
    rwa [Real.sq_sqrt hγ.le] at h
  have hsub : {ω : GridSpace (Site L) n fun _ => Site L → ℝ | ∃ k, k₀ ≤ k ∧ k ≤ n ∧ ∃ y,
      r < |ctGridZ g γ ω k y - ctGridZ g γ ω k₀ y|} ⊆ ⋃ p, Ev p := by
    rintro ω ⟨k, hk0, hkn, y, hy⟩
    have hZ := energy_Z_sub g γ ω hk0 y
    set D := ctGridZ g γ ω k y - ctGridZ g γ ω k₀ y
    have hsgn : ∃ b, r ≤ σ b * D := by
      rcases le_total 0 D with h | h
      · exact ⟨true, by simp only [hσ, ite_true, one_mul]; rw [abs_of_nonneg h] at hy; linarith⟩
      · exact ⟨false, by
          simp only [hσ, Bool.false_eq_true, ite_false, neg_one_mul]
          rw [abs_of_nonpos h] at hy
          linarith⟩
    obtain ⟨b, hb⟩ := hsgn
    refine Set.mem_iUnion.2 ⟨(y, b), k, hkn, hb.trans_eq ?_⟩
    rw [hZ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [one_mul, hsum]
    split_ifs <;> ring
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun p _ => hEv p).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  push_cast
  ring

end Excursion

/-! ### One step of the stopped functional and the telescoping sum -/

section Telescope

variable {n : ℕ}

/-- The cut-off of the parameter: `t` on the ball of radius `Rθ`, `0` outside. -/
def energy_clamp (Rθ : ℝ) (t : (Site L → ℝ) × (Site L → ℝ)) : (Site L → ℝ) × (Site L → ℝ) :=
  if ‖t‖ ≤ Rθ then t else 0

/-- The functional `Ψ` along the frozen relative process, at the node `k₁ + m`. -/
def energy_Ph (g : GridNodes n) (γ R x Rθ : ℝ) (k₁ : ℕ) (Ψ : energy_Sp L → ℝ)
    (θ : (GridSpace (Site L) n fun _ => Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)) (m : ℕ)
    (ω : GridSpace (Site L) n fun _ => Site L → ℝ) : ℝ :=
  Ψ (energy_clamp Rθ (θ ω), (energy_X g γ R x k₁ m ω, gridTime g (k₁ + m)))

/-- The surviving event at step `m`: the start event, the parameter in its ball, the generator
of `Ψ` at most `c` at the steps `0, …, m`, and the frozen process active at step `m`. -/
def energy_S (g : GridNodes n) (γ R x Rθ c : ℝ) (k₁ : ℕ) (Ψ : energy_Sp L → ℝ)
    (θ : (GridSpace (Site L) n fun _ => Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ))
    (A : Set (GridSpace (Site L) n fun _ => Site L → ℝ)) (m : ℕ) :
    Set (GridSpace (Site L) n fun _ => Site L → ℝ) :=
  A ∩ {ω | ‖θ ω‖ ≤ Rθ} ∩
    {ω | ∀ j ≤ m, energy_genJ γ Ψ (energy_clamp Rθ (θ ω),
      (energy_X g γ R x k₁ j ω, gridTime g (k₁ + j))) ≤ c} ∩
    {ω | frozenActive g γ (fun _ => Metric.closedBall (0 : Site L → ℝ) R) x k₁ (fun _ => 0) m ω}

/-- The cut-off lies in the ball of radius `Rθ`. -/
lemma energy_clamp_norm {Rθ : ℝ} (hRθ : 0 ≤ Rθ) (t : (Site L → ℝ) × (Site L → ℝ)) :
    ‖energy_clamp Rθ t‖ ≤ Rθ := by
  unfold energy_clamp
  split_ifs with h
  · exact h
  · rw [norm_zero]
    exact hRθ

/-- The cut-off is measurable. -/
lemma energy_clamp_meas (Rθ : ℝ) :
    Measurable (energy_clamp (L := L) Rθ) :=
  Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const) measurable_id
    measurable_const

/-- A point with parameter, process and time in their balls is in the ball of radius
`Rθ + (R + 1) + T`. -/
lemma energy_q_norm {Rθ R T : ℝ} (hR : 0 ≤ R) (t : (Site L → ℝ) × (Site L → ℝ))
    (ht : ‖t‖ ≤ Rθ) (X : Site L → ℝ) (hX : ‖X‖ ≤ R + 1) {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    ‖((t, (X, s)) : energy_Sp L)‖ ≤ Rθ + (R + 1) + T := by
  have hRθ : 0 ≤ Rθ := (norm_nonneg _).trans ht
  have hT : 0 ≤ T := hs.trans hsT
  refine norm_prod_le_iff.2 ⟨by linarith, norm_prod_le_iff.2 ⟨by linarith, ?_⟩⟩
  rw [Real.norm_of_nonneg hs]
  linarith

/-- The one-step Taylor error is `≥ 0`. -/
lemma energy_taylorErr_nonneg {d v x : ℝ} (hd : 0 ≤ d) (hv : 0 ≤ v) (hx : 0 ≤ x) :
    0 ≤ taylorErr d v x := by
  unfold taylorErr gaussTail
  have h1 : 0 ≤ d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 := by positivity
  have h2 : 0 ≤ Real.sqrt v / x + v / 2 := by positivity
  have h3 : 0 ≤ d * (x + 1 + d) * Real.exp (-x ^ 2 / 2) := by positivity
  exact add_nonneg h1 (mul_nonneg h2 h3)

/-- Once the frozen process is active at step `m + 1`, it was active at step `m`. -/
lemma energy_active_pred (g : GridNodes n) (γ R x : ℝ) (k₁ m : ℕ)
    (ω : GridSpace (Site L) n fun _ => Site L → ℝ)
    (h : frozenActive g γ (fun _ => Metric.closedBall (0 : Site L → ℝ) R) x k₁ (fun _ => 0)
      (m + 1) ω) :
    frozenActive g γ (fun _ => Metric.closedBall (0 : Site L → ℝ) R) x k₁ (fun _ => 0) m ω := by
  have h1 := h.1
  rw [energy_frozen_succ] at h1
  split_ifs at h1 with hc
  exact ⟨hc.1, hc.2.1⟩

/-- The surviving events decrease. -/
lemma energy_S_succ (g : GridNodes n) (γ R x Rθ c : ℝ) (k₁ : ℕ) (Ψ : energy_Sp L → ℝ)
    (θ : (GridSpace (Site L) n fun _ => Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ))
    (A : Set (GridSpace (Site L) n fun _ => Site L → ℝ)) (m : ℕ) :
    energy_S g γ R x Rθ c k₁ Ψ θ A (m + 1) ⊆ energy_S g γ R x Rθ c k₁ Ψ θ A m := by
  rintro ω ⟨⟨⟨hA, hθ⟩, hG⟩, hact⟩
  exact ⟨⟨⟨hA, hθ⟩, fun j hj => hG j (Nat.le_succ_of_le hj)⟩,
    energy_active_pred g γ R x k₁ m ω hact⟩

/-- The frozen relative process is adapted. -/
lemma energy_X_meas (g : GridNodes n) (γ R x : ℝ) (k₁ m : ℕ) :
    Measurable[gridPast (k₁ + m)] (energy_X (L := L) g γ R x k₁ m) ∧
    MeasurableSet[gridPast (k₁ + m)] {ω : GridSpace (Site L) n fun _ => Site L → ℝ |
      frozenActive g γ (fun _ => Metric.closedBall (0 : Site L → ℝ) R) x k₁ (fun _ => 0) m ω} :=
  frozenSeq_adapted g γ _ (fun _ => measurableSet_closedBall) x k₁ _ measurable_const m

/-- A continuous function of the cut-off parameter, the frozen process at step `m` and a fixed
time is adapted at node `k₁ + m`. -/
lemma energy_comp_meas (g : GridNodes n) (γ R x Rθ : ℝ) (k₁ m : ℕ) {F : energy_Sp L → ℝ}
    (hF : Continuous F)
    {θ : (GridSpace (Site L) n fun _ => Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)}
    (hθ : Measurable[gridPast k₁] θ) (s : ℝ) :
    Measurable[gridPast (k₁ + m)]
      (fun ω => F (energy_clamp Rθ (θ ω), (energy_X g γ R x k₁ m ω, s))) := by
  let _ : MeasurableSpace (GridSpace (Site L) n fun _ => Site L → ℝ) := gridPast (k₁ + m)
  have hθ' : Measurable θ := hθ.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl
  exact hF.measurable.comp (((energy_clamp_meas Rθ).comp hθ').prodMk
    ((energy_X_meas g γ R x k₁ m).1.prodMk measurable_const))

/-- The surviving event at step `m` is in the past at node `k₁ + m`. -/
lemma energy_S_meas (g : GridNodes n) (γ R x Rθ c : ℝ) (k₁ : ℕ) {Ψ : energy_Sp L → ℝ}
    (hΨ : ContDiff ℝ 3 Ψ)
    {θ : (GridSpace (Site L) n fun _ => Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)}
    (hθ : Measurable[gridPast k₁] θ) {A : Set (GridSpace (Site L) n fun _ => Site L → ℝ)}
    (hA : MeasurableSet[gridPast k₁] A) (m : ℕ) :
    MeasurableSet[gridPast (k₁ + m)] (energy_S g γ R x Rθ c k₁ Ψ θ A m) := by
  have hle : gridPast (ι := Site L) (n := n) (Ωs := fun _ => Site L → ℝ) k₁ ≤
      gridPast (k₁ + m) := gridPast_mono (Nat.le_add_right _ _)
  refine (((hle _ hA).inter ?_).inter ?_).inter (energy_X_meas g γ R x k₁ m).2
  · exact hle _ (measurableSet_le (continuous_norm.measurable.comp hθ) measurable_const)
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => ?_
    have hle' : gridPast (ι := Site L) (n := n) (Ωs := fun _ => Site L → ℝ) (k₁ + j) ≤
        gridPast (k₁ + m) := gridPast_mono (by omega)
    exact hle' _ (measurableSet_le (energy_comp_meas g γ R x Rθ k₁ j
      (energy_genJ_continuous hΨ γ) hθ _) measurable_const)

/-- One step of the stopped functional in the proof of (40.16) [ct:energy]: on the surviving
event, `𝔼[Ψ_{m+1}] ≤ 𝔼[Ψ_m] + cΔ + C(1 + |Λ_L|)Δ² + C·taylorErr`, where `c` caps the generator
of `Ψ`, `C` caps its derivatives of orders `0`–`3` on the relevant ball and `Δ = s_{k₁+m+1} −
s_{k₁+m}`. -/
theorem energy_onestep (P : ∀ _ : Fin (n + 1), Measure (Site L → ℝ))
    [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) {γ R x Rθ c C : ℝ} (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hR : 0 ≤ R) (hx : 1 ≤ x)
    (hvx : ∀ k, Real.sqrt (g.stepVarN γ k) * x ≤ 1) (hmesh : g.mesh ≤ 1) (hRθ : 0 ≤ Rθ)
    (hc : 0 ≤ c) (k₁ : ℕ) {Ψ : energy_Sp L → ℝ} (hΨ : ContDiff ℝ 3 Ψ) (hΨ0 : ∀ q, 0 ≤ Ψ q)
    (hC : ∀ q : energy_Sp L, ‖q‖ ≤ Rθ + (R + 1) + g.time (Fin.last n) →
      ∀ i : ℕ, i ≤ 3 → ‖iteratedFDeriv ℝ i Ψ q‖ ≤ C)
    {θ : (GridSpace (Site L) n fun _ => Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)}
    (hθ : Measurable[gridPast k₁] θ) {A : Set (GridSpace (Site L) n fun _ => Site L → ℝ)}
    (hA : MeasurableSet[gridPast k₁] A) (m : ℕ) (hm : k₁ + m < n) :
    ∫ ω in energy_S g γ R x Rθ c k₁ Ψ θ A (m + 1),
        energy_Ph g γ R x Rθ k₁ Ψ θ (m + 1) ω ∂gridMeasure P ≤
      ∫ ω in energy_S g γ R x Rθ c k₁ Ψ θ A m, energy_Ph g γ R x Rθ k₁ Ψ θ m ω ∂gridMeasure P +
        (c * (gridTime g (k₁ + m + 1) - gridTime g (k₁ + m)) +
          C * (1 + Fintype.card (Site L)) * (gridTime g (k₁ + m + 1) - gridTime g (k₁ + m)) ^ 2 +
          C * taylorErr (Fintype.card (Site L)) (g.stepVarN γ (k₁ + m)) x) := by
  classical
  set μ := gridMeasure (ι := Site L) P with hμ
  have : IsProbabilityMeasure (stdGauss (Site L)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure μ := by rw [hμ]; unfold gridMeasure; infer_instance
  have hℱ : gridPast (ι := Site L) (n := n) (Ωs := fun _ => Site L → ℝ) (k₁ + m) ≤ _ :=
    gridPast_le _
  set S := energy_S g γ R x Rθ c k₁ Ψ θ A m with hSdef
  set S' := energy_S g γ R x Rθ c k₁ Ψ θ A (m + 1) with hS'def
  set s := gridTime g (k₁ + m) with hsdef
  set s' := gridTime g (k₁ + m + 1) with hs'def
  set Rb := Rθ + (R + 1) + g.time (Fin.last n) with hRbdef
  set V : ℝ := (Fintype.card (Site L) : ℝ) with hV
  set f := energy_Ph g γ R x Rθ k₁ Ψ θ (m + 1) with hfdef
  set f₀ := energy_Ph g γ R x Rθ k₁ Ψ θ m with hf₀def
  set h : (GridSpace (Site L) n fun _ => Site L → ℝ) → ℝ :=
    fun ω => Ψ (energy_clamp Rθ (θ ω), (energy_X g γ R x k₁ m ω, s')) with hhdef
  have hx0 : 0 ≤ x := by linarith
  have hC0 : 0 ≤ C := by
    have := hC 0 (by
      rw [norm_zero]
      have := g.strictMono.monotone (Fin.zero_le (Fin.last n))
      rw [g.time_zero] at this
      linarith) 0 (by norm_num)
    exact (norm_nonneg _).trans this
  have hXn : ∀ j (ω : GridSpace (Site L) n fun _ => Site L → ℝ),
      ‖energy_X g γ R x k₁ j ω‖ ≤ R + 1 := fun j ω =>
    energy_X_norm g γ hR hx0 hvx k₁ ω j
  have hqn : ∀ j (ω : GridSpace (Site L) n fun _ => Site L → ℝ) (σ : ℝ),
      0 ≤ σ → σ ≤ g.time (Fin.last n) →
      ‖((energy_clamp Rθ (θ ω), (energy_X g γ R x k₁ j ω, σ)) : energy_Sp L)‖ ≤ Rb :=
    fun j ω σ h0 h1 => energy_q_norm hR _ (energy_clamp_norm hRθ _) _ (hXn j ω) h0 h1
  have hbnd : ∀ j (ω : GridSpace (Site L) n fun _ => Site L → ℝ) (σ : ℝ),
      0 ≤ σ → σ ≤ g.time (Fin.last n) →
      ‖Ψ (energy_clamp Rθ (θ ω), (energy_X g γ R x k₁ j ω, σ))‖ ≤ C := fun j ω σ h0 h1 => by
    have := hC _ (hqn j ω σ h0 h1) 0 (by norm_num)
    rwa [norm_iteratedFDeriv_zero] at this
  have hs0 : 0 ≤ s := energy_gridTime_nonneg g _
  have hs'0 : 0 ≤ s' := energy_gridTime_nonneg g _
  have hsT : s ≤ g.time (Fin.last n) := energy_gridTime_le_last g _
  have hs'T : s' ≤ g.time (Fin.last n) := energy_gridTime_le_last g _
  have hss : s ≤ s' := energy_gridTime_mono g (Nat.le_succ _)
  have hΔ1 : s' - s ≤ 1 := (energy_step_le_mesh g hm).trans hmesh
  -- measurability and integrability
  have hfm : Measurable[gridPast (k₁ + (m + 1))] f :=
    energy_comp_meas g γ R x Rθ k₁ (m + 1) hΨ.continuous hθ _
  have hhm : Measurable[gridPast (k₁ + m)] h :=
    energy_comp_meas g γ R x Rθ k₁ m hΨ.continuous hθ _
  have hf₀m : Measurable[gridPast (k₁ + m)] f₀ :=
    energy_comp_meas g γ R x Rθ k₁ m hΨ.continuous hθ _
  have hf_int : Integrable f μ :=
    Integrable.of_bound (hfm.mono (gridPast_le _) le_rfl).aestronglyMeasurable C
      (ae_of_all _ fun ω => hbnd (m + 1) ω _ (energy_gridTime_nonneg g _)
        (energy_gridTime_le_last g _))
  have hh_int : Integrable h μ :=
    Integrable.of_bound (hhm.mono hℱ le_rfl).aestronglyMeasurable C
      (ae_of_all _ fun ω => hbnd m ω _ hs'0 hs'T)
  have hf₀_int : Integrable f₀ μ :=
    Integrable.of_bound (hf₀m.mono hℱ le_rfl).aestronglyMeasurable C
      (ae_of_all _ fun ω => hbnd m ω _ hs0 hsT)
  have hSm : MeasurableSet[gridPast (k₁ + m)] S := energy_S_meas g γ R x Rθ c k₁ hΨ hθ hA m
  -- the error of the step
  set e := c * (s' - s) + C * (1 + V) * (s' - s) ^ 2 +
    C * taylorErr V (g.stepVarN γ (k₁ + m)) x with hedef
  have hv := energy_stepVarN_le g hγ.le (k₁ + m)
  have he0 : 0 ≤ e := by
    have := energy_taylorErr_nonneg (d := V) (Nat.cast_nonneg _) hv.1 hx0
    have : 0 ≤ s' - s := sub_nonneg.2 hss
    positivity
  -- the conditional mean of the increment
  have h4 := resp_step_condMean' P g hγ k₁ θ hθ (fun _ _ => Metric.closedBall (0 : Site L → ℝ) R)
    (fun _ => measurableSet_closedBall.preimage measurable_snd) hx hC0 (fun _ => 0)
    measurable_const (fun t k Z => Ψ (energy_clamp Rθ t, (Z, gridTime g k)))
    (fun k => hΨ.continuous.measurable.comp (((energy_clamp_meas Rθ).comp measurable_fst).prodMk
      (measurable_snd.prodMk measurable_const)))
    (fun _ _ => Set.univ) (fun _ _ => isOpen_univ)
    (fun t k => (hΨ.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).contDiffOn)
    m (fun _ _ _ => Set.subset_univ _) (fun t z hz z' hz' i hi => by
      have hi3 : i ≤ 3 := (Finset.mem_Icc.1 hi).2
      refine (energy_iter_Z_le hΨ _ _ z' hi3).trans (hC _ ?_ i hi3)
      refine energy_q_norm hR _ (energy_clamp_norm hRθ _) _ ?_ hs'0 hs'T
      have hz1 : ‖z‖ ≤ R := by simpa using hz
      have hz2 : ‖z' - z‖ ≤ Real.sqrt (g.stepVarN γ (k₁ + m)) * x := by
        simpa [dist_eq_norm] using hz'
      calc ‖z'‖ = ‖z + (z' - z)‖ := by rw [add_sub_cancel]
        _ ≤ ‖z‖ + ‖z' - z‖ := norm_add_le _ _
        _ ≤ R + 1 := add_le_add hz1 (hz2.trans (hvx _)))
  -- the conditional mean of `f`
  have h3 : μ[f | gridPast (k₁ + m)] =ᵐ[μ] μ[f - h | gridPast (k₁ + m)] + h := by
    have h1 := condExp_sub hf_int hh_int (gridPast (k₁ + m))
    rw [condExp_of_stronglyMeasurable hℱ hhm.stronglyMeasurable hh_int] at h1
    filter_upwards [h1] with ω hω
    rw [Pi.add_apply, hω, Pi.sub_apply, sub_add_cancel]
  have h5 : ∀ᵐ ω ∂μ, ω ∈ S → μ[f | gridPast (k₁ + m)] ω ≤ f₀ ω + e := by
    filter_upwards [h3, h4] with ω hω3 hω4 hωS
    have hact : frozenActive g γ (fun _ => Metric.closedBall (0 : Site L → ℝ) R) x k₁
        (fun _ => 0) m ω := hωS.2
    have hω4' := hω4 hact
    change |μ[f - h | gridPast (k₁ + m)] ω - g.stepVarN γ (k₁ + m) / 2 *
        laplacianAt (fun Z => Ψ (energy_clamp Rθ (θ ω), (Z, s'))) (energy_X g γ R x k₁ m ω)| ≤
      C * taylorErr V (g.stepVarN γ (k₁ + m)) x at hω4'
    have hstep := energy_step hΨ hC hγ.le hγ1 (energy_clamp Rθ (θ ω)) (energy_X g γ R x k₁ m ω)
      hs0 hss hΔ1 (hqn m ω s hs0 hsT) (hqn m ω s' hs'0 hs'T)
    rw [← energy_stepVarN_eq g γ hm, energy_gen_eq hΨ] at hstep
    have hG : energy_genJ γ Ψ (energy_clamp Rθ (θ ω), (energy_X g γ R x k₁ m ω, s)) ≤ c :=
      hωS.1.2 m le_rfl
    have hΔc : (s' - s) * energy_genJ γ Ψ (energy_clamp Rθ (θ ω),
        (energy_X g γ R x k₁ m ω, s)) ≤ (s' - s) * c :=
      mul_le_mul_of_nonneg_left hG (sub_nonneg.2 hss)
    rw [hω3, Pi.add_apply]
    have hle := (abs_le.1 hω4').2
    change h ω + _ ≤ _ at hstep
    change _ ≤ Ψ (energy_clamp Rθ (θ ω), (energy_X g γ R x k₁ m ω, s)) + e
    rw [hedef]
    linarith
  -- assembly
  have hS'S : S' ⊆ S := energy_S_succ g γ R x Rθ c k₁ Ψ θ A m
  calc ∫ ω in S', f ω ∂μ ≤ ∫ ω in S, f ω ∂μ :=
        setIntegral_mono_set hf_int.integrableOn (ae_of_all _ fun ω => hΨ0 _)
          (Filter.Eventually.of_forall hS'S)
    _ = ∫ ω in S, (μ[f | gridPast (k₁ + m)]) ω ∂μ := (setIntegral_condExp hℱ hf_int hSm).symm
    _ ≤ ∫ ω in S, (f₀ ω + e) ∂μ := by
        refine setIntegral_mono_ae_restrict integrable_condExp.integrableOn
          (hf₀_int.add (integrable_const e)).integrableOn ?_
        exact (ae_restrict_iff' (hℱ _ hSm)).2 h5
    _ = ∫ ω in S, f₀ ω ∂μ + μ.real S * e := by
        rw [integral_add hf₀_int.integrableOn (integrable_const e).integrableOn,
          setIntegral_const, smul_eq_mul]
    _ ≤ ∫ ω in S, f₀ ω ∂μ + e := by
        have : μ.real S ≤ 1 := measureReal_le_one
        nlinarith

/-- The telescoping sum of `energy_onestep` over `J` steps from node `k₁`. -/
theorem energy_telescope (P : ∀ _ : Fin (n + 1), Measure (Site L → ℝ))
    [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) {γ R x Rθ c C : ℝ} (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hR : 0 ≤ R) (hx : 1 ≤ x)
    (hvx : ∀ k, Real.sqrt (g.stepVarN γ k) * x ≤ 1) (hmesh : g.mesh ≤ 1) (hRθ : 0 ≤ Rθ)
    (hc : 0 ≤ c) (k₁ : ℕ) {Ψ : energy_Sp L → ℝ} (hΨ : ContDiff ℝ 3 Ψ) (hΨ0 : ∀ q, 0 ≤ Ψ q)
    (hC : ∀ q : energy_Sp L, ‖q‖ ≤ Rθ + (R + 1) + g.time (Fin.last n) →
      ∀ i : ℕ, i ≤ 3 → ‖iteratedFDeriv ℝ i Ψ q‖ ≤ C)
    {θ : (GridSpace (Site L) n fun _ => Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)}
    (hθ : Measurable[gridPast k₁] θ) {A : Set (GridSpace (Site L) n fun _ => Site L → ℝ)}
    (hA : MeasurableSet[gridPast k₁] A) (J : ℕ) (hJ : k₁ + J ≤ n) :
    ∫ ω in energy_S g γ R x Rθ c k₁ Ψ θ A J, energy_Ph g γ R x Rθ k₁ Ψ θ J ω ∂gridMeasure P ≤
      ∫ ω in energy_S g γ R x Rθ c k₁ Ψ θ A 0, energy_Ph g γ R x Rθ k₁ Ψ θ 0 ω ∂gridMeasure P +
        ∑ m ∈ Finset.range J,
          (c * (gridTime g (k₁ + m + 1) - gridTime g (k₁ + m)) +
            C * (1 + Fintype.card (Site L)) *
              (gridTime g (k₁ + m + 1) - gridTime g (k₁ + m)) ^ 2 +
            C * taylorErr (Fintype.card (Site L)) (g.stepVarN γ (k₁ + m)) x) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have h1 := energy_onestep P g hγ hγ1 hR hx hvx hmesh hRθ hc k₁ hΨ hΨ0 hC hθ hA J (by omega)
    have h2 := ih (by omega)
    rw [Finset.sum_range_succ]
    linarith

end Telescope

/-! ### Facts used in the assembly -/

/-- The scale of the regularized state at time `s` is `ℓ_s = ellAt (1/γ) s`. -/
lemma energy_ellOf (Y E δ γ : ℝ) (hγ : 0 < γ) (v₀ a Z : Site L → ℝ) (s : ℝ) :
    ellOf (ctSt Y E δ γ v₀ a s Z) = ellAt (1 / γ) s := by
  have h : (ctSt Y E δ γ v₀ a s Z).h = (γ * Real.exp (-(s / 2))) ^ 2 := by
    change remVar γ s / (1 / γ) = _
    rw [mul_pow, ← Real.exp_natCast_mul]
    unfold remVar
    field_simp
    congr 1
    push_cast
    ring
  unfold ellOf
  rw [h, Real.sqrt_sq (by positivity)]
  unfold ellAt
  rw [Real.exp_neg]
  field_simp

/-- `1/h = (1/γ)²e^s` for the regularized state at time `s`. -/
lemma energy_inv_h (Y E δ γ : ℝ) (hγ : 0 < γ) (v₀ a Z : Site L → ℝ) (s : ℝ) :
    1 / (ctSt Y E δ γ v₀ a s Z).h = (1 / γ) ^ 2 * Real.exp s := by
  change 1 / (remVar γ s / (1 / γ)) = _
  unfold remVar
  rw [Real.exp_neg]
  field_simp

omit [NeZero L] in
/-- `u e^{−u} ≤ 1`. -/
lemma energy_mul_exp_neg_le (u : ℝ) : u * Real.exp (-u) ≤ 1 := by
  have h := Real.add_one_le_exp u
  have h2 : 0 < Real.exp u := Real.exp_pos u
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one h2]
  linarith

omit [NeZero L] in
/-- For a nonnegative function, the integral over a union of two measurable sets is at most the
sum of the integrals. -/
lemma energy_union_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → ℝ}
    (hF : Integrable F μ) (hF0 : ∀ ω, 0 ≤ F ω) {S B : Set Ω} (hS : MeasurableSet S)
    (hB : MeasurableSet B) :
    ∫ ω in S ∪ B, F ω ∂μ ≤ ∫ ω in S, F ω ∂μ + ∫ ω in B, F ω ∂μ := by
  have hsub : S ∪ B = S ∪ (B \ S) := by
    ext ω
    by_cases h : ω ∈ S <;> simp [h]
  rw [hsub, setIntegral_union Set.disjoint_sdiff_right (hB.diff hS) hF.integrableOn
    hF.integrableOn]
  have := setIntegral_mono_set hF.integrableOn (ae_of_all _ fun ω => hF0 ω)
    (Filter.Eventually.of_forall (Set.sdiff_subset : B \ S ⊆ B))
  linarith

set_option maxHeartbeats 400000 in
-- The assembly holds two caps, the telescoping sum, the excursion and truncation events and the
-- error budget in one context.
/-- (40.16) [ct:energy] on the grid, from the generator bounds (40.14) [ct:variation] with
constant `C_v` and (40.13) [ct:moment] with constants `C_m`, `K₀`: the statement with
`C_* = C_v(1 + C_m)` and `A = C_v`. -/
theorem energy_core (q : ℝ) (k o : ℕ) (C₀ Cn κm κp : ℝ) (Cv Cm K₀ : ℝ) (hCv : 0 < Cv)
    (hCm : 0 < Cm)
    (Hv : ∀ (L : ℕ) [NeZero L] (Y E δ γ env : ℝ) (v₀ a : Site L → ℝ)
      (G : CellGrid L) (Z : Site L → ℝ) (s : ℝ), 0 < Y → 0 < δ → 0 < γ → γ ≤ 1 → 0 ≤ s →
      (∀ x, 0 ≤ a x) →
      CtRegTests (ctSt Y E δ γ v₀ a s Z) q env C₀ Cn o G →
      G.Comparable κm κp (ellOf (ctSt Y E δ γ v₀ a s Z)) →
      1 / (ctSt Y E δ γ v₀ a s Z).h ≤ (L : ℝ) ^ 2 →
      ∀ f : Site L → ℝ, (∀ x y, |f x - f y| ≤ torusDist x y) →
        ctGen Y E δ γ v₀ a (fun d => ctEnergy (ctTwo Y δ a d) f) Z s ≤
          Cv * (L : ℝ) ^ 2 *
            (1 + ctJ k (ctSt Y E δ γ v₀ a s Z) (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z))))
    (Hm : ∀ (L : ℕ) [NeZero L] (Y E δ γ env : ℝ) (v₀ a : Site L → ℝ)
      (G : CellGrid L) (Z : Site L → ℝ) (s : ℝ), 0 < Y → 0 < δ → 0 < γ → γ ≤ 1 → 0 ≤ s →
      K₀ ≤ 1 / γ → (∀ x, 0 ≤ a x) →
      CtRegTests (ctSt Y E δ γ v₀ a s Z) q env C₀ Cn o G →
      G.Comparable κm κp (ellOf (ctSt Y E δ γ v₀ a s Z)) →
      1 / (ctSt Y E δ γ v₀ a s Z).h ≤ (L : ℝ) ^ 2 →
      ctGen Y E δ γ v₀ a (fun d => ctJ k d (ctTwo Y δ a d)) Z s ≤
        -ctJ k (ctSt Y E δ γ v₀ a s Z) (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z)) + Cm) :
    ∀ (L : ℕ) [NeZero L] (Y E δ γ env Bd s₀ s₁ s₂ AF : ℝ), 0 < Y → 0 < δ → 0 < γ → γ ≤ 1 →
      K₀ ≤ 1 / γ → 0 ≤ AF → (1 / γ) ^ 2 * Real.exp s₂ ≤ (L : ℝ) ^ 2 →
    ∀ (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)), Measurable Φ →
      (∀ w x, |(Φ w).1 x| ≤ 1 ∧ 0 ≤ (Φ w).2 x ∧ (Φ w).2 x ≤ 1) →
    ∀ (Pseed : Measure (Site L → ℝ)) [IsProbabilityMeasure Pseed],
    ∀ f : Site L → ℝ, (∀ x y, |f x - f y| ≤ torusDist x y) →
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℝ,
    ∀ (n : ℕ) (g : GridNodes n) (k₀ k₁ : Fin (n + 1)) (Ng x : ℝ)
      (P : ∀ _ : Fin (n + 1), Measure (Site L → ℝ)) [∀ k, IsProbabilityMeasure (P k)]
      (Gr : ℕ → CellGrid L) (A : Set (GridSpace (Site L) n fun _ => Site L → ℝ)),
      GridSizes L γ g Ng x N₀ AF 60 → k₀ < k₁ → g.time k₀ = s₀ → g.time k₁ = s₁ →
      g.time (Fin.last n) = s₂ → P k₀ = Pseed →
      P k₁ = Measure.pi (fun _ : Site L => unifLaw (1 / 2)) →
      (∀ k, (Gr k).Comparable κm κp (ellAt (1 / γ) (gridTime g k))) →
      MeasurableSet[gridPast k₁] A → (∀ ω ∈ A, ∀ z, |ω.1 k₀ z| ≤ Bd) →
      ∫ ω in ctGood Y E δ γ g k₀ k₁ Φ A q env C₀ Cn o Gr,
          ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω) (ctNode Y E δ γ g k₀ k₁ Φ ω n)) f
          ∂(gridMeasure P) ≤
        ∫ ω in A,
          (ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω) (ctNode Y E δ γ g k₀ k₁ Φ ω k₁)) f +
            Cv * (L : ℝ) ^ 2 * ctJ k (ctNode Y E δ γ g k₀ k₁ Φ ω k₁)
              (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω) (ctNode Y E δ γ g k₀ k₁ Φ ω k₁)))
          ∂(gridMeasure P) +
        Cv * (1 + Cm) * (L : ℝ) ^ 2 * (s₂ - s₁) + ε := by
  intro L _ Y E δ γ env Bd s₀ s₁ s₂ AF hY hδ hγ hγ1 hK hAF hLs Φ hΦm hΦb Pseed _ f hf ε hε
  -- constants fixed by the data
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  set V : ℝ := (Fintype.card (Site L) : ℝ) with hV
  have hVL : V = (L : ℝ) ^ 2 := energy_card
  have hV1 : 1 ≤ V := by rw [hVL]; nlinarith
  set c' := Cv * (L : ℝ) ^ 2 with hc'
  have hc'0 : 0 ≤ c' := by positivity
  set Ψ := energy_Psi (L := L) Y E δ γ f k c' with hΨdef
  have hΨ : ContDiff ℝ 3 Ψ := energy_Psi_contDiff Y E δ γ hY hδ hγ f k c'
  have hΨv : ∀ q, Ψ q = energy_E Y E δ γ f q + c' * energy_J Y E δ γ k q := fun q => rfl
  have hΨE : ∀ q, energy_E Y E δ γ f q ≤ Ψ q ∧ 0 ≤ Ψ q := fun q => by
    have h1 := energy_E_bounds Y E δ γ hY hδ hγ f q
    have h2 := (energy_J_bounds Y E δ γ hY hδ hγ hγ1 k q).1
    have h3 : 0 ≤ c' * energy_J Y E δ γ k q := mul_nonneg hc'0 h2
    rw [hΨv]
    constructor <;> linarith
  set Ef := energy_Ef f with hEfdef
  have hEf0 : 0 ≤ Ef := by
    have h := energy_E_bounds (L := L) Y E δ γ hY hδ hγ f 0
    linarith [h.1, h.2]
  set R := Real.sqrt (32 * V * (Ef + 1) / ε) with hRdef
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = 32 * V * (Ef + 1) / ε := Real.sq_sqrt (by positivity)
  set Rθ := |Bd| + R / Y + 2 with hRθdef
  have hRθ0 : 0 ≤ Rθ := by positivity
  obtain ⟨C, hC0, hCb⟩ := energy_cap hΨ (Rθ + (R + 1) + s₂)
  set Ktot := Ef + C * (1 + V) * |s₂| + C * (V ^ (3 / 2 : ℝ) / 2 + 3) with hKtot
  have hKtot0 : 0 ≤ Ktot := by positivity
  refine ⟨2 * Ktot / ε + 1, ?_⟩
  intro n g k₀ k₁ Ng x P _ Gr A hGS hk01 hs₀ hs₁ hs₂ hP0 hP1 hGr hA hAB
  obtain ⟨-, -, -, hN0, hLN, hmeshC, hx1, hcap, hxN⟩ := hGS
  -- the grid sizes
  have hNg1 : 1 ≤ Ng := le_trans (by nlinarith) hLN
  have hNg0 : 0 < Ng := by linarith
  have hmesh : g.mesh ≤ 1 / Ng ^ 2 := by
    refine hmeshC.trans ?_
    calc Ng ^ (-(2 * AF + 36)) ≤ Ng ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith)
      _ = 1 / Ng ^ 2 := by
          rw [Real.rpow_neg hNg0.le, one_div]
          norm_cast
  have hmesh1 : g.mesh ≤ 1 := hmesh.trans (by
    rw [div_le_one (by positivity)]
    nlinarith)
  have hk1n : (k₁ : ℕ) ≤ n := Nat.lt_succ_iff.1 k₁.isLt
  have hk01' : (k₀ : ℕ) < k₁ := hk01
  have hn : 0 < n := by omega
  have hx0 : 0 ≤ x := by linarith
  have hvx : ∀ j, Real.sqrt (g.stepVarN γ j) * x ≤ 1 := fun j =>
    (energy_v_small g hγ hγ1 hNg1 hmesh hx0 hxN j).2
  have hlast : g.time (Fin.last n) = s₂ := hs₂
  have hgt1 : gridTime g k₁ = s₁ := by rw [energy_gridTime_fin g k₁, hs₁]
  have hgtn : gridTime g n = s₂ := by
    have := energy_gridTime_fin g (Fin.last n)
    rw [Fin.val_last] at this
    rw [this, hs₂]
  set c := Cv * (1 + Cm) * (L : ℝ) ^ 2 with hcdef
  have hc0 : 0 ≤ c := by positivity
  set θ := energy_th Y γ g k₀ k₁ Φ with hθdef
  have hθ : Measurable[gridPast k₁] θ := energy_th_meas Y γ g k₀ k₁ hk01 hΦm
  have hθm : Measurable θ := hθ.mono (gridPast_le _) le_rfl
  have hC : ∀ q : energy_Sp L, ‖q‖ ≤ Rθ + (R + 1) + g.time (Fin.last n) →
      ∀ i : ℕ, i ≤ 3 → ‖iteratedFDeriv ℝ i Ψ q‖ ≤ C := by rw [hlast]; exact hCb
  set J := n - (k₁ : ℕ) with hJdef
  have hJ : (k₁ : ℕ) + J = n := by omega
  have hTel := energy_telescope P g hγ hγ1 hR0 hx1 hvx hmesh1 hRθ0 hc0 k₁ hΨ
    (fun q => (hΨE q).2) hC hθ hA J hJ.le
  set μ := gridMeasure (ι := Site L) P with hμ
  have : IsProbabilityMeasure (stdGauss (Site L)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure μ := by rw [hμ]; unfold gridMeasure; infer_instance
  -- the joint variable at the nodes
  set qk : ℕ → (GridSpace (Site L) n fun _ => Site L → ℝ) → energy_Sp L := fun j ω =>
    (θ ω, (ctGridZ g γ ω j - ctGridZ g γ ω k₁, gridTime g j)) with hqkdef
  have hqk : ∀ j, Measurable (qk j) := fun j =>
    hθm.prodMk ((((energy_Z_meas (L := L) g γ (le_refl j)).mono (gridPast_le _) le_rfl).sub
      ((energy_Z_meas (L := L) g γ (le_refl (k₁ : ℕ))).mono (gridPast_le _) le_rfl)).prodMk
      measurable_const)
  have hnode := fun ω j => energy_node_eq Y E δ γ g k₀ k₁ Φ (fun w x => (hΦb w x).2.1) ω j
  have hEn : ∀ ω, ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω)
      (ctNode Y E δ γ g k₀ k₁ Φ ω n)) f = energy_E Y E δ γ f (qk n ω) := fun ω => by
    rw [(hnode ω n).1, (hnode ω n).2]
    rfl
  have hRHS : ∀ ω, ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω)
      (ctNode Y E δ γ g k₀ k₁ Φ ω k₁)) f + Cv * (L : ℝ) ^ 2 * ctJ k
        (ctNode Y E δ γ g k₀ k₁ Φ ω k₁) (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω)
          (ctNode Y E δ γ g k₀ k₁ Φ ω k₁)) = Ψ (qk k₁ ω) := fun ω => by
    rw [(hnode ω k₁).1, (hnode ω k₁).2]
    rfl
  -- the good and bad events
  set Gd : Set (GridSpace (Site L) n fun _ => Site L → ℝ) := {ω | ∀ j : ℕ, (k₀ : ℕ) ≤ j →
    j ≤ n → ∀ y, |ctGridZ g γ ω j y - ctGridZ g γ ω k₀ y| ≤ R / 2} with hGddef
  set T : Set (GridSpace (Site L) n fun _ => Site L → ℝ) := truncEvent x with hTdef
  set B := toMeasurable μ (Tᶜ ∪ Gdᶜ) with hBdef
  have hBm : MeasurableSet B := measurableSet_toMeasurable μ _
  have hGdc : μ Gdᶜ ≤ ENNReal.ofReal (2 * V * Real.exp (-(R / 2) ^ 2 / (2 * γ))) := by
    refine (measure_mono ?_).trans (energy_excursion P g hγ k₀ (by positivity : 0 ≤ R / 2))
    intro ω hω
    simp only [hGddef, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨j, h1, h2, y, hy⟩ := hω
    exact ⟨j, h1, h2, y, hy⟩
  have hTc : μ Tᶜ ≤ ENNReal.ofReal (1 / Ng ^ 2) := by
    refine (truncEvent_compl_le_exp P hx0).trans (ENNReal.ofReal_le_ofReal ?_)
    have hexp := energy_exp_le (d := Fintype.card (Site L)) hn Fintype.card_pos hNg1
      (by positivity : (0 : ℝ) ≤ max (60 + 2) (AF + 4)) hcap
    have hA0 : (0 : ℝ) < 2 * n * Fintype.card (Site L) := by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    calc 2 * (n : ℝ) * (Fintype.card (Site L) : ℝ) * Real.exp (-x ^ 2 / 2) ≤
          2 * n * Fintype.card (Site L) * ((2 * n * Fintype.card (Site L) : ℝ)⁻¹ / Ng ^ 2) :=
          mul_le_mul_of_nonneg_left hexp hA0.le
      _ = 1 / Ng ^ 2 := by field_simp
  have hBr : μ.real B ≤ 1 / Ng ^ 2 + 2 * V * Real.exp (-(R / 2) ^ 2 / (2 * γ)) := by
    have h1 : μ.real B = μ.real (Tᶜ ∪ Gdᶜ) := by
      simp only [Measure.real, hBdef, measure_toMeasurable]
    rw [h1]
    refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
    · exact ENNReal.toReal_le_of_le_ofReal (by positivity) hTc
    · exact ENNReal.toReal_le_of_le_ofReal (by positivity) hGdc
  -- the good event is in the surviving event, up to the bad event
  have hθdef' : ∀ ω, θ ω = ((θ ω).1, fun x => Real.sqrt (ctHistStr Y γ g k₀ k₁ Φ ω x)) :=
    fun ω => rfl
  have hstr0 : ∀ ω x, 0 ≤ ctHistStr Y γ g k₀ k₁ Φ ω x := fun ω x => (hΦb _ x).2.1
  have hGood : ctGood Y E δ γ g k₀ k₁ Φ A q env C₀ Cn o Gr ⊆
      energy_S g γ R x Rθ c k₁ Ψ θ A J ∪ B := by
    intro ω hω
    by_cases hbad : ω ∈ Tᶜ ∪ Gdᶜ
    · exact Or.inr (subset_toMeasurable μ _ hbad)
    left
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hbad
    obtain ⟨hT, hGd⟩ := hbad
    obtain ⟨hωA, htests⟩ := hω
    have hZ : ∀ j, (k₁ : ℕ) ≤ j → j ≤ n →
        ‖ctGridZ g γ ω j - ctGridZ g γ ω k₁‖ ≤ R := by
      intro j h1 h2
      refine (pi_norm_le_iff_of_nonneg hR0).2 fun y => ?_
      rw [Real.norm_eq_abs, Pi.sub_apply]
      have e1 := hGd j (by omega) h2 y
      have e2 := hGd k₁ hk01'.le hk1n y
      calc |ctGridZ g γ ω j y - ctGridZ g γ ω k₁ y| =
            |(ctGridZ g γ ω j y - ctGridZ g γ ω k₀ y) -
              (ctGridZ g γ ω k₁ y - ctGridZ g γ ω k₀ y)| := by ring_nf
        _ ≤ |ctGridZ g γ ω j y - ctGridZ g γ ω k₀ y| +
              |ctGridZ g γ ω k₁ y - ctGridZ g γ ω k₀ y| := abs_sub _ _
        _ ≤ R := by linarith
    have hθn : ‖θ ω‖ ≤ Rθ := by
      refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg hRθ0).2 fun y => ?_,
        (pi_norm_le_iff_of_nonneg hRθ0).2 fun y => ?_⟩
      · change |ω.1 k₀ y + Y⁻¹ * (ctGridZ g γ ω k₁ y - ctGridZ g γ ω k₀ y) +
          (Φ (ctHistVi Y γ g k₀ k₁ ω, ω.1 k₁)).1 y| ≤ Rθ
        have e1 : |ω.1 k₀ y| ≤ |Bd| := (hAB ω hωA y).trans (le_abs_self _)
        have e2 : |Y⁻¹ * (ctGridZ g γ ω k₁ y - ctGridZ g γ ω k₀ y)| ≤ R / Y := by
          rw [abs_mul, abs_of_pos (inv_pos.2 hY), inv_mul_eq_div]
          exact div_le_div_of_nonneg_right ((hGd k₁ hk01'.le hk1n y).trans (by linarith))
            hY.le
        have e3 : |(Φ (ctHistVi Y γ g k₀ k₁ ω, ω.1 k₁)).1 y| ≤ 1 := (hΦb _ y).1
        calc _ ≤ |ω.1 k₀ y + Y⁻¹ * (ctGridZ g γ ω k₁ y - ctGridZ g γ ω k₀ y)| +
              |(Φ (ctHistVi Y γ g k₀ k₁ ω, ω.1 k₁)).1 y| := abs_add_le _ _
          _ ≤ |ω.1 k₀ y| + |Y⁻¹ * (ctGridZ g γ ω k₁ y - ctGridZ g γ ω k₀ y)| +
              |(Φ (ctHistVi Y γ g k₀ k₁ ω, ω.1 k₁)).1 y| := by gcongr; exact abs_add_le _ _
          _ ≤ Rθ := by rw [hRθdef]; linarith
      · change ‖Real.sqrt (ctHistStr Y γ g k₀ k₁ Φ ω y)‖ ≤ Rθ
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have : Real.sqrt (ctHistStr Y γ g k₀ k₁ Φ ω y) ≤ 1 :=
          Real.sqrt_le_one.2 (hΦb _ y).2.2
        have : (2 : ℝ) ≤ Rθ := by
          have h1 := abs_nonneg Bd
          have h2 : 0 ≤ R / Y := by positivity
          rw [hRθdef]
          linarith
        linarith
    have hclamp : energy_clamp Rθ (θ ω) = θ ω := by
      unfold energy_clamp
      rw [ite_eq_left hθn]
    have halive : ∀ j ≤ J, (frozenSeq g γ (fun _ => Metric.closedBall (0 : Site L → ℝ) R) x
        k₁ (fun _ => 0) ω j).1 = true := fun j hj =>
      energy_alive_of g γ R hx0 k₁ ω hT j fun i hi => hZ (k₁ + i) (by omega) (by omega)
    have hX : ∀ j ≤ J, energy_X g γ R x k₁ j ω = ctGridZ g γ ω (k₁ + j) - ctGridZ g γ ω k₁ :=
      fun j hj => energy_X_alive g γ R x k₁ ω j (halive j hj)
    refine ⟨⟨⟨hωA, hθn⟩, fun j hj => ?_⟩, halive J le_rfl, ?_⟩
    · rw [hclamp, hX j hj, hθdef' ω]
      set s := gridTime g (k₁ + j) with hsdef
      set Zj := ctGridZ g γ ω (k₁ + j) - ctGridZ g γ ω k₁ with hZjdef
      set a := ctHistStr Y γ g k₀ k₁ Φ ω with hadef
      have hs0 : 0 ≤ s := energy_gridTime_nonneg g _
      have htest : CtRegTests (ctSt Y E δ γ (θ ω).1 a s Zj) q env C₀ Cn o (Gr (k₁ + j)) :=
        htests (k₁ + j) (Nat.le_add_right _ _) (by omega)
      have hcomp : (Gr (k₁ + j)).Comparable κm κp (ellOf (ctSt Y E δ γ (θ ω).1 a s Zj)) := by
        rw [energy_ellOf Y E δ γ hγ]
        exact hGr (k₁ + j)
      have hhL : 1 / (ctSt Y E δ γ (θ ω).1 a s Zj).h ≤ (L : ℝ) ^ 2 := by
        rw [energy_inv_h Y E δ γ hγ]
        refine le_trans ?_ hLs
        gcongr
        rw [← hlast]
        exact energy_gridTime_le_last g _
      have hv := Hv L Y E δ γ env (θ ω).1 a (Gr (k₁ + j)) Zj s hY hδ hγ hγ1 hs0 (hstr0 ω)
        htest hcomp hhL f hf
      have hm := Hm L Y E δ γ env (θ ω).1 a (Gr (k₁ + j)) Zj s hY hδ hγ hγ1 hs0 hK (hstr0 ω)
        htest hcomp hhL
      exact energy_genJ_le Y E δ γ hY hδ hγ f k hCv.le (θ ω).1 a (hstr0 ω) Zj s hv hm
    · change energy_X g γ R x k₁ J ω ∈ Metric.closedBall (0 : Site L → ℝ) R
      rw [hX J le_rfl, hJ]
      simpa using hZ n hk1n le_rfl
  -- on the surviving event the energy at the last node is at most `Ψ`
  have hSJ : ∀ ω ∈ energy_S g γ R x Rθ c k₁ Ψ θ A J,
      energy_E Y E δ γ f (qk n ω) ≤ energy_Ph g γ R x Rθ k₁ Ψ θ J ω := by
    rintro ω ⟨⟨⟨-, hθn⟩, -⟩, hact⟩
    have hθn' : ‖θ ω‖ ≤ Rθ := hθn
    have hclamp : energy_clamp Rθ (θ ω) = θ ω := by
      unfold energy_clamp
      rw [ite_eq_left hθn']
    unfold energy_Ph
    rw [hclamp, energy_X_alive g γ R x k₁ ω J hact.1, hJ]
    exact (hΨE _).1
  -- on the start event `Ψ` along the frozen process is `Ψ` at node `k₁`
  have hS0 : ∀ ω ∈ energy_S g γ R x Rθ c k₁ Ψ θ A 0,
      energy_Ph g γ R x Rθ k₁ Ψ θ 0 ω = Ψ (qk k₁ ω) := by
    rintro ω ⟨⟨⟨-, hθn⟩, -⟩, -⟩
    have hθn' : ‖θ ω‖ ≤ Rθ := hθn
    have hclamp : energy_clamp Rθ (θ ω) = θ ω := by
      unfold energy_clamp
      rw [ite_eq_left hθn']
    unfold energy_Ph
    rw [hclamp]
    simp only [hqkdef, sub_self, add_zero]
    rfl
  -- measurability and integrability
  have hEn0 : ∀ ω, 0 ≤ energy_E Y E δ γ f (qk n ω) := fun ω =>
    (energy_E_bounds Y E δ γ hY hδ hγ f _).1
  have hEnm : Measurable fun ω => energy_E Y E δ γ f (qk n ω) :=
    (energy_E_contDiff Y E δ γ hY hδ hγ f).continuous.measurable.comp (hqk n)
  have hEn_int : Integrable (fun ω => energy_E Y E δ γ f (qk n ω)) μ :=
    Integrable.of_bound hEnm.aestronglyMeasurable Ef (ae_of_all _ fun ω => by
      have h := energy_E_bounds Y E δ γ hY hδ hγ f (qk n ω)
      rw [Real.norm_of_nonneg h.1]
      exact h.2)
  set Jc := (∑ b : Site L, ∑ y : Site L, (torusDist b y : ℝ) ^ k) /
    (remVar γ (gridTime g k₁) * (L : ℝ) ^ 2) with hJcdef
  have hΨ1_int : Integrable (fun ω => Ψ (qk k₁ ω)) μ :=
    Integrable.of_bound (hΨ.continuous.measurable.comp (hqk k₁)).aestronglyMeasurable
      (Ef + c' * Jc) (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (hΨE _).2, hΨv]
        have h1 := (energy_E_bounds Y E δ γ hY hδ hγ f (qk k₁ ω)).2
        have h2 := (energy_J_bounds Y E δ γ hY hδ hγ hγ1 k (qk k₁ ω)).2
          (energy_gridTime_nonneg g _)
        have := mul_le_mul_of_nonneg_left h2 hc'0
        linarith)
  have hSJm : MeasurableSet (energy_S g γ R x Rθ c k₁ Ψ θ A J) :=
    gridPast_le _ _ (energy_S_meas g γ R x Rθ c k₁ hΨ hθ hA J)
  have hS0m : MeasurableSet (energy_S g γ R x Rθ c k₁ Ψ θ A 0) :=
    gridPast_le _ _ (energy_S_meas g γ R x Rθ c k₁ hΨ hθ hA 0)
  have hPhJ_int : Integrable (energy_Ph g γ R x Rθ k₁ Ψ θ J) μ :=
    Integrable.of_bound (((energy_comp_meas g γ R x Rθ k₁ J hΨ.continuous hθ _).mono
      (gridPast_le _) le_rfl).aestronglyMeasurable) C (ae_of_all _ fun ω => by
        have hq := energy_q_norm hR0 _ (energy_clamp_norm hRθ0 (θ ω)) _
          (energy_X_norm g γ hR0 hx0 hvx k₁ ω J) (energy_gridTime_nonneg g (k₁ + J))
          (energy_gridTime_le_last g (k₁ + J))
        have := hC _ hq 0 (by norm_num)
        rwa [norm_iteratedFDeriv_zero] at this)
  -- the left side
  have hLeft : ∫ ω in ctGood Y E δ γ g k₀ k₁ Φ A q env C₀ Cn o Gr,
      ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω) (ctNode Y E δ γ g k₀ k₁ Φ ω n)) f ∂μ ≤
      ∫ ω in energy_S g γ R x Rθ c k₁ Ψ θ A J, energy_Ph g γ R x Rθ k₁ Ψ θ J ω ∂μ +
        μ.real B * Ef := by
    calc ∫ ω in ctGood Y E δ γ g k₀ k₁ Φ A q env C₀ Cn o Gr,
          ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω) (ctNode Y E δ γ g k₀ k₁ Φ ω n)) f ∂μ
          = ∫ ω in ctGood Y E δ γ g k₀ k₁ Φ A q env C₀ Cn o Gr,
              energy_E Y E δ γ f (qk n ω) ∂μ := integral_congr_ae (ae_of_all _ hEn)
      _ ≤ ∫ ω in energy_S g γ R x Rθ c k₁ Ψ θ A J ∪ B, energy_E Y E δ γ f (qk n ω) ∂μ :=
          setIntegral_mono_set hEn_int.integrableOn (ae_of_all _ hEn0)
            (Filter.Eventually.of_forall hGood)
      _ ≤ ∫ ω in energy_S g γ R x Rθ c k₁ Ψ θ A J, energy_E Y E δ γ f (qk n ω) ∂μ +
            ∫ ω in B, energy_E Y E δ γ f (qk n ω) ∂μ := energy_union_le hEn_int hEn0 hSJm hBm
      _ ≤ ∫ ω in energy_S g γ R x Rθ c k₁ Ψ θ A J, energy_Ph g γ R x Rθ k₁ Ψ θ J ω ∂μ +
            ∫ ω in B, Ef ∂μ :=
          add_le_add (setIntegral_mono_on hEn_int.integrableOn hPhJ_int.integrableOn hSJm hSJ)
            (setIntegral_mono_on hEn_int.integrableOn (integrable_const Ef).integrableOn hBm
              fun ω _ => (energy_E_bounds Y E δ γ hY hδ hγ f _).2)
      _ = _ := by rw [setIntegral_const, smul_eq_mul]
  -- the right side
  have hRight : ∫ ω in energy_S g γ R x Rθ c k₁ Ψ θ A 0, energy_Ph g γ R x Rθ k₁ Ψ θ 0 ω ∂μ ≤
      ∫ ω in A, (ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω)
          (ctNode Y E δ γ g k₀ k₁ Φ ω k₁)) f + Cv * (L : ℝ) ^ 2 * ctJ k
            (ctNode Y E δ γ g k₀ k₁ Φ ω k₁) (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω)
              (ctNode Y E δ γ g k₀ k₁ Φ ω k₁))) ∂μ := by
    calc ∫ ω in energy_S g γ R x Rθ c k₁ Ψ θ A 0, energy_Ph g γ R x Rθ k₁ Ψ θ 0 ω ∂μ
          = ∫ ω in energy_S g γ R x Rθ c k₁ Ψ θ A 0, Ψ (qk k₁ ω) ∂μ :=
          setIntegral_congr_fun hS0m hS0
      _ ≤ ∫ ω in A, Ψ (qk k₁ ω) ∂μ :=
          setIntegral_mono_set hΨ1_int.integrableOn (ae_of_all _ fun ω => (hΨE _).2)
            (Filter.Eventually.of_forall fun ω hω => hω.1.1.1)
      _ = _ := integral_congr_ae (ae_of_all _ fun ω => (hRHS ω).symm)
  -- the summed step errors
  have hsum : ∑ m ∈ Finset.range J,
      (c * (gridTime g (k₁ + m + 1) - gridTime g (k₁ + m)) +
        C * (1 + Fintype.card (Site L)) * (gridTime g (k₁ + m + 1) - gridTime g (k₁ + m)) ^ 2 +
        C * taylorErr (Fintype.card (Site L)) (g.stepVarN γ (k₁ + m)) x) ≤
      c * (s₂ - s₁) + C * (1 + V) * (|s₂| / Ng) + C * ((V ^ (3 / 2 : ℝ) / 2 + 3) / Ng) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, energy_time_sum g k₁ J, hJ, hgtn, hgt1]
    have h1 := energy_time_sq_sum g hNg1 hmesh k₁ J hJ.le
    rw [hlast] at h1
    have h1' : s₂ / Ng ≤ |s₂| / Ng := div_le_div_of_nonneg_right (le_abs_self _) hNg0.le
    have h2 := energy_taylor_sum g (d := Fintype.card (Site L)) hn Fintype.card_pos hγ hγ1
      hNg1 hmesh hx1 hxN (by rw [← hV, hVL]; exact hLN)
      (by positivity : (0 : ℝ) ≤ max (60 + 2) (AF + 4)) hcap k₁ J hJ.le
    have hCV : 0 ≤ C * (1 + V) := by positivity
    have e1 := mul_le_mul_of_nonneg_left (h1.trans h1') hCV
    have e2 := mul_le_mul_of_nonneg_left h2 hC0
    linarith
  -- the error budget
  have hK : Ktot / Ng ≤ ε / 2 := by
    rw [div_le_iff₀ hNg0]
    have h := hN0
    have : 2 * Ktot / ε ≤ Ng := by linarith
    rw [div_le_iff₀ hε] at this
    linarith
  have hexpb : Ef * (2 * V * Real.exp (-(R / 2) ^ 2 / (2 * γ))) ≤ ε / 2 := by
    set u := (R / 2) ^ 2 / (2 * γ) with hudef
    have hu : u = 4 * V * (Ef + 1) / ε / γ := by
      rw [hudef, div_pow, hR2]
      field_simp
      ring
    have hu' : 4 * V * (Ef + 1) / ε ≤ u := by
      rw [hu]
      exact le_div_self (by positivity) hγ hγ1
    have h1 := energy_mul_exp_neg_le u
    have he : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
    have h2 : (Ef + 1) * (2 * V) ≤ ε / 2 * u := by
      have : (Ef + 1) * (2 * V) = ε / 2 * (4 * V * (Ef + 1) / ε) := by
        field_simp
        ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hu' (by positivity)
    have hneg : -(R / 2) ^ 2 / (2 * γ) = -u := by rw [hudef, neg_div]
    rw [hneg]
    calc Ef * (2 * V * Real.exp (-u)) ≤ (Ef + 1) * (2 * V * Real.exp (-u)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (Ef + 1) * (2 * V) * Real.exp (-u) := by ring
      _ ≤ ε / 2 * u * Real.exp (-u) := mul_le_mul_of_nonneg_right h2 he
      _ = ε / 2 * (u * Real.exp (-u)) := by ring
      _ ≤ ε / 2 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε / 2 := mul_one _
  have hBEf : μ.real B * Ef ≤ Ef / Ng + Ef * (2 * V * Real.exp (-(R / 2) ^ 2 / (2 * γ))) := by
    have h1 : 1 / Ng ^ 2 ≤ 1 / Ng := by
      rw [div_le_div_iff₀ (by positivity) hNg0]
      nlinarith
    have := mul_le_mul_of_nonneg_right (hBr.trans (add_le_add_left h1 _)) hEf0
    rw [div_eq_mul_one_div Ef Ng]
    linarith
  have hKexp : Ktot / Ng = Ef / Ng + C * (1 + V) * (|s₂| / Ng) +
      C * ((V ^ (3 / 2 : ℝ) / 2 + 3) / Ng) := by
    rw [hKtot]
    ring
  calc _ ≤ _ := hLeft
    _ ≤ ∫ ω in A, (ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω)
          (ctNode Y E δ γ g k₀ k₁ Φ ω k₁)) f + Cv * (L : ℝ) ^ 2 * ctJ k
            (ctNode Y E δ γ g k₀ k₁ Φ ω k₁) (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω)
              (ctNode Y E δ γ g k₀ k₁ Φ ω k₁))) ∂μ +
        Cv * (1 + Cm) * (L : ℝ) ^ 2 * (s₂ - s₁) + ε := by
      have := hTel
      linarith


/-- (40.16) [ct:energy] on the grid, with the window `ℓ ≤ L` up to the last node time. -/
theorem ct_energy (q : ℝ) (k o : ℕ) (C₀ Cn κm κp : ℝ) (hq : 0 ≤ q ∧ q < 1)
    (hk : Even k ∧ 12 ≤ k ∧ 4 * ((1 - q)⁻¹) ^ 2 + 4 < (k : ℝ) / 2) (ho : k + 20 ≤ o)
    (hC : 0 < C₀ ∧ 0 < Cn) (hκ : 0 < κm ∧ κm ≤ κp) :
    ∃ Cst Ac K₀ : ℝ, 0 < Cst ∧ 0 < Ac ∧
    ∀ (L : ℕ) [NeZero L] (Y E δ γ env Bd s₀ s₁ s₂ AF : ℝ), 0 < Y → 0 < δ → 0 < γ → γ ≤ 1 →
      K₀ ≤ 1 / γ → 0 ≤ AF → (1 / γ) ^ 2 * Real.exp s₂ ≤ (L : ℝ) ^ 2 →
    ∀ (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)), Measurable Φ →
      (∀ w x, |(Φ w).1 x| ≤ 1 ∧ 0 ≤ (Φ w).2 x ∧ (Φ w).2 x ≤ 1) →
    ∀ (Pseed : Measure (Site L → ℝ)) [IsProbabilityMeasure Pseed],
    ∀ f : Site L → ℝ, (∀ x y, |f x - f y| ≤ torusDist x y) →
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℝ,
    ∀ (n : ℕ) (g : GridNodes n) (k₀ k₁ : Fin (n + 1)) (Ng x : ℝ)
      (P : ∀ _ : Fin (n + 1), Measure (Site L → ℝ)) [∀ k, IsProbabilityMeasure (P k)]
      (Gr : ℕ → CellGrid L) (A : Set (GridSpace (Site L) n fun _ => Site L → ℝ)),
      GridSizes L γ g Ng x N₀ AF 60 → k₀ < k₁ → g.time k₀ = s₀ → g.time k₁ = s₁ →
      g.time (Fin.last n) = s₂ → P k₀ = Pseed →
      P k₁ = Measure.pi (fun _ : Site L => unifLaw (1 / 2)) →
      (∀ k, (Gr k).Comparable κm κp (ellAt (1 / γ) (gridTime g k))) →
      MeasurableSet[gridPast k₁] A → (∀ ω ∈ A, ∀ z, |ω.1 k₀ z| ≤ Bd) →
      ∫ ω in ctGood Y E δ γ g k₀ k₁ Φ A q env C₀ Cn o Gr,
          ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω) (ctNode Y E δ γ g k₀ k₁ Φ ω n)) f
          ∂(gridMeasure P) ≤
        ∫ ω in A,
          (ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω) (ctNode Y E δ γ g k₀ k₁ Φ ω k₁)) f +
            Ac * (L : ℝ) ^ 2 * ctJ k (ctNode Y E δ γ g k₀ k₁ Φ ω k₁)
              (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω) (ctNode Y E δ γ g k₀ k₁ Φ ω k₁)))
          ∂(gridMeasure P) +
        Cst * (L : ℝ) ^ 2 * (s₂ - s₁) + ε := by
  obtain ⟨Cv, hCv, Hv⟩ := ct_variation q k o C₀ Cn κm κp hq ⟨hk.1, hk.2.1⟩ ho hC hκ
  obtain ⟨Cm, K₀, hCm, Hm⟩ := ct_moment q k o C₀ Cn κm κp hq hk ho hC hκ
  exact ⟨Cv * (1 + Cm), Cv, K₀, by positivity, hCv,
    energy_core q k o C₀ Cn κm κp Cv Cm K₀ hCv hCm Hv Hm⟩

end Anderson2D.Native
