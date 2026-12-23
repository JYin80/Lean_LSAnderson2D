module

public import Anderson2D.Warm.Column
public import Anderson2D.Stage.StepTests

/-!
# The column bound (8.4) for a real symmetric base

The drift and noise bounds of the column quantity of (8.4) along a branch of positive roots of
(4.2) for `H₀ + diag Z`, for any real symmetric base `H₀`, with a constant independent of `H₀`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm

noncomputable section

namespace Anderson2D.Stage

section Aux

variable {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}

open Filter Topology

/-- `g` has derivative `d₁` at `0`, and its derivative near `0` has derivative `d₂` at `0`. -/
local macro "Jet2 " g:term:max ppSpace d₁:term:max ppSpace d₂:term:max : term =>
  `(∃ g' : ℝ → _, (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt $g (g' t) t) ∧ g' 0 = $d₁ ∧
    HasDerivAt g' $d₂ 0)

omit [NeZero l] in
/-- The pencil of a state is the base `H₀` shifted by `E` plus a diagonal. -/
private theorem col_pencil (Z : Site l → ℝ) (E β : ℝ) (ν : Site l → ℂ) :
    fieldPencil (respHam' H0 Z) E β ν = (H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((Z x : ℝ) : ℂ) - (β : ℂ) * ν x) := by
  ext x z
  by_cases h : x = z
  · subst h
    simp [fieldPencil, respHam']
    ring
  · simp [fieldPencil, respHam', h, one_apply_ne h]

omit [NeZero l] in
/-- `H₀ + diag Z` is Hermitian for a real symmetric `H₀`. -/
private theorem col_herm (hRS : RealSym H0) (Z : Site l → ℝ) : (respHam' H0 Z).IsHermitian :=
  hRS.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

omit [NeZero l] in
/-- `H₀ + diag Z` has real entries for a real symmetric `H₀`. -/
private theorem col_real (hRS : RealSym H0) (Z : Site l → ℝ) :
    ∀ x z, (respHam' H0 Z x z).im = 0 := by
  intro x z
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [hRS.2 x z, h2, add_zero]

/-- `f` is `C²` at `p`, and the real cast of `f` has noise coefficients `n` and generator `L`. -/
local macro "RGen " γ:term:max ppSpace p:term:max ppSpace f:term:max ppSpace n:term:max ppSpace
    L:term:max : term =>
  `(ContDiffAt ℝ 2 $f $p ∧
    (∀ j, noiseCoef $γ (fun p' => (($f p' : ℝ) : ℂ)) $p j = (($n j : ℝ) : ℂ)) ∧
    gen $γ (fun p' => (($f p' : ℝ) : ℂ)) $p = (($L : ℝ) : ℂ))

/-! ### The resolvent along a branch -/

section Branch

variable {H0 : Matrix (Site l) (Site l) ℂ} {N E γ : ℝ}
  {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)}

/-- The resolvent of the branch data through the pencil. -/
private theorem col_bG (p : (Site l → ℝ) × ℝ) :
    (branchData' H0 N E γ ν p).G = ((H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((p.1 x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * ν p x))⁻¹ := by
  change (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) (ν p))⁻¹ = _
  rw [col_pencil]

/-- On a branch the pencil is invertible. -/
private theorem col_bdet (hbr : IsBranch' H0 E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) :
    IsUnit ((H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((p.1 x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * ν p x)).det := by
  have := (hbr.2.2 p hp).1
  rwa [col_pencil] at this

/-- On a branch the field is the diagonal of the resolvent. -/
private theorem col_bdiag (hbr : IsBranch' H0 E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (x : Site l) : ν p x = (branchData' H0 N E γ ν p).G x x :=
  (hbr.2.2 p hp).2.1 x

/-- The branch is `C²` at its states. -/
private theorem col_bsmooth' (hbr : IsBranch' H0 E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) :
    ContDiffAt ℝ 2 ν p :=
  (hbr.2.1.contDiffAt (hbr.1.mem_nhds hp)).of_le (by norm_num)

/-- The entries of the branch are `C²` at its states. -/
private theorem col_bsmooth (hbr : IsBranch' H0 E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (x : Site l) : ContDiffAt ℝ 2 (fun p' => ν p' x) p :=
  contDiffAt_pi.1 (col_bsmooth' hbr hp) x

/-- Near `t = 0` the line `(Z + t v, s)` stays in `U`. -/
private theorem col_bline (hbr : IsBranch' H0 E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (v : Site l → ℝ) : ∀ᶠ t in 𝓝 (0 : ℝ), (p.1 + t • v, p.2) ∈ U := by
  have hcc : ContinuousAt (fun t : ℝ => (p.1 + t • v, p.2)) 0 := by fun_prop
  have ht : Tendsto (fun t : ℝ => (p.1 + t • v, p.2)) (𝓝 0) (𝓝 p) := by
    have := hcc.tendsto
    simpa using this
  exact ht.eventually (hbr.1.mem_nhds hp)

/-- Along the direction `Z_j`, the jet of the resolvent from the jet of the branch. -/
private theorem col_jet_G (hbr : IsBranch' H0 E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (j : Site l) {n₁ n₂ : Site l → ℂ}
    (hn : ∀ x, Jet2 (fun t : ℝ => ν (p.1 + t • Pi.single j (1 : ℝ), p.2) x) (n₁ x) (n₂ x))
    (a b : Site l) :
    Jet2 (fun t : ℝ => (branchData' H0 N E γ ν (p.1 + t • Pi.single j (1 : ℝ), p.2)).G a b)
      (-∑ x, (branchData' H0 N E γ ν p).G a x *
        (((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) *
        (branchData' H0 N E γ ν p).G x b)
      (2 * (∑ x, ∑ y, (branchData' H0 N E γ ν p).G a x *
          (((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) *
          (branchData' H0 N E γ ν p).G x y *
          (((Pi.single j (1 : ℝ) : Site l → ℝ) y : ℂ) - (remVar γ p.2 : ℂ) * n₁ y) *
          (branchData' H0 N E γ ν p).G y b) +
        ∑ x, (branchData' H0 N E γ ν p).G a x * ((remVar γ p.2 : ℂ) * n₂ x) *
          (branchData' H0 N E γ ν p).G x b) := by
  set β := remVar γ p.2 with hβdef
  set e : Site l → ℝ := Pi.single j 1 with he
  set c : ℝ → (Site l → ℝ) × ℝ := fun t => (p.1 + t • e, p.2) with hc
  set G := (branchData' H0 N E γ ν p).G with hGdef
  set W : Site l → ℂ := fun x => ((e x : ℝ) : ℂ) - (β : ℂ) * n₁ x with hW
  choose g' hev h0 h2 using hn
  have hc0 : c 0 = p := by simp [c]
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ U := col_bline hbr hp e
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, HasDerivAt (fun t => ν (c t) x) (g' x t) t :=
    eventually_all.2 hev
  set A := H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) with hA
  set w : ℝ → Site l → ℂ := fun t x => (((c t).1 x : ℝ) : ℂ) - (β : ℂ) * ν (c t) x
    with hw
  have hGw : ∀ t, (branchData' H0 N E γ ν (c t)).G = (A + diagonal (w t))⁻¹ := fun t => col_bG (c t)
  set Wt : ℝ → Site l → ℂ := fun t x => ((e x : ℝ) : ℂ) - (β : ℂ) * g' x t with hWt
  have hGd : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a b, HasDerivAt
      (fun t => (branchData' H0 N E γ ν (c t)).G a b)
      (-∑ x, (branchData' H0 N E γ ν (c t)).G a x * Wt t x * (branchData' H0 N E γ ν
    (c t)).G x b) t := by
    filter_upwards [hmem, hall] with t hm hd
    intro a b
    have hwd : ∀ x, HasDerivAt (fun t => w t x) (Wt t x) t := fun x => by
      have h1 : HasDerivAt (fun t : ℝ => p.1 x + t * e x) (e x) t := by
        simpa using ((hasDerivAt_id t).mul_const (e x)).const_add (p.1 x)
      have h1' : HasDerivAt (fun t : ℝ => (((c t).1 x : ℝ) : ℂ)) ((e x : ℝ) : ℂ) t := by
        simpa [c] using h1.ofReal_comp
      exact h1'.sub ((hd x).const_mul (β : ℂ))
    have hdet : IsUnit (A + diagonal (w t)).det := col_bdet hbr hm
    have := col_inv_hasDerivAt A hwd hdet a b
    rw [col_mdm_apply] at this
    simp only [hGw]
    exact this
  have hG0 : ∀ a b, HasDerivAt (fun t => (branchData' H0 N E γ ν (c t)).G a b)
      (-∑ x, G a x * W x * G x b) 0 := fun a b => by
    have := hGd.self_of_nhds a b
    simp only [hc0] at this
    convert this using 3 with x
    simp [hWt, hW, h0, hGdef]
  have hW0 : ∀ x, HasDerivAt (fun t => Wt t x) (-((β : ℂ) * n₂ x)) 0 := fun x => by
    have := ((h2 x).const_mul (β : ℂ)).const_sub ((e x : ℝ) : ℂ)
    simpa [hWt] using this
  refine ⟨fun t => -∑ x, (branchData' H0 N E γ ν (c t)).G a x * Wt t x *
      (branchData' H0 N E γ ν (c t)).G x b, hGd.mono fun t ht => ht a b, ?_, ?_⟩
  · simp [hc0, hWt, h0, G]
  · have hs := (HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      ((hG0 a x).mul (hW0 x)).mul (hG0 x b)).neg
    convert hs using 1
    have hWt0 : Wt 0 = W := funext fun i => by simp [hWt, hW, h0]
    simp only [hc0, Pi.mul_apply, hWt0, ← hGdef]
    exact (col_second G W (fun x => (β : ℂ) * n₂ x) a b).symm

/-- Along `Z_j`, the first two derivatives of the branch solve the differentiated root
equation. -/
private theorem col_Z_eqs (hbr : IsBranch' H0 E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (j : Site l) {n₁ n₂ : Site l → ℂ}
    (hn : ∀ x, Jet2 (fun t : ℝ => ν (p.1 + t • Pi.single j (1 : ℝ), p.2) x) (n₁ x) (n₂ x)) :
    (∀ a, n₁ a = -∑ x, (branchData' H0 N E γ ν p).G a x *
      ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) *
        (branchData' H0 N E γ ν p).G x a) ∧
    (∀ a, n₂ a = 2 * (∑ x, ∑ y, (branchData' H0 N E γ ν p).G a x *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) *
          (branchData' H0 N E γ ν p).G x y *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) y : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * n₁ y) *
          (branchData' H0 N E γ ν p).G y a) +
        ∑ x, (branchData' H0 N E γ ν p).G a x * ((remVar γ p.2 : ℂ) * n₂ x) *
          (branchData' H0 N E γ ν p).G x a) := by
  have h : ∀ a, _ := fun a => by
    have hG := col_jet_G (N := N) hbr hp j hn a a
    have he : (fun t : ℝ => (branchData' H0 N E γ ν (p.1 + t • Pi.single j (1 : ℝ), p.2)).G a a)
        =ᶠ[𝓝 0] fun t => ν (p.1 + t • Pi.single j (1 : ℝ), p.2) a :=
      (col_bline hbr hp _).mono fun t ht => (col_bdiag hbr ht a).symm
    exact col_jet_unique (col_jet_congr hG he) (hn a)
  exact ⟨fun a => (h a).1.symm, fun a => (h a).2.symm⟩

/-- Along `s`, the derivative of the resolvent, and the differentiated root equation. -/
private theorem col_s_eqs (hbr : IsBranch' H0 E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    {ns : Site l → ℂ} (hns : ∀ x, HasDerivAt (fun s => ν (p.1, s) x) (ns x) p.2) :
    (∀ a b, HasDerivAt (fun s => (branchData' H0 N E γ ν (p.1, s)).G a b)
      (-∑ x, (branchData' H0 N E γ ν p).G a x * ((remVar γ p.2 : ℂ) * ν p x -
        (remVar γ p.2 : ℂ) * ns x) * (branchData' H0 N E γ ν p).G x b) p.2) ∧
    (∀ a, ns a = -∑ x, (branchData' H0 N E γ ν p).G a x * ((remVar γ p.2 : ℂ) * ν p x -
        (remVar γ p.2 : ℂ) * ns x) * (branchData' H0 N E γ ν p).G x a) := by
  set A := H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) with hA
  set w : ℝ → Site l → ℂ := fun s x => ((p.1 x : ℝ) : ℂ) -
    (remVar γ s : ℂ) * ν (p.1, s) x with hw
  have hr : HasDerivAt (fun s => remVar γ s) (-remVar γ p.2) p.2 := by
    have := ((Real.hasDerivAt_exp (-p.2)).comp p.2 (hasDerivAt_neg p.2)).const_mul γ
    convert this using 1
    · simp only [remVar, Function.comp_def]
    · simp only [remVar]
      ring
  have hwd : ∀ x, HasDerivAt (fun s => w s x) ((remVar γ p.2 : ℂ) * ν p x -
      (remVar γ p.2 : ℂ) * ns x) p.2 := fun x => by
    have := (hr.ofReal_comp.mul (hns x)).const_sub ((p.1 x : ℝ) : ℂ)
    convert this using 1
    simp only [Prod.mk.eta]
    push_cast
    ring
  have hdet : IsUnit (A + diagonal (w p.2)).det := col_bdet hbr hp
  have hG : ∀ a b, HasDerivAt (fun s => (branchData' H0 N E γ ν (p.1, s)).G a b)
      (-∑ x, (branchData' H0 N E γ ν p).G a x * ((remVar γ p.2 : ℂ) * ν p x -
        (remVar γ p.2 : ℂ) * ns x) * (branchData' H0 N E γ ν p).G x b) p.2 := fun a b => by
    have := col_inv_hasDerivAt A hwd hdet a b
    rw [col_mdm_apply] at this
    have hfun : (fun s => (branchData' H0 N E γ ν (p.1, s)).G a b) =
        fun s => (A + diagonal (w s))⁻¹ a b :=
      funext fun s => by rw [col_bG]
    rw [hfun]
    convert this using 4
    all_goals rw [col_bG]
  refine ⟨hG, fun a => ?_⟩
  have hmem : ∀ᶠ s in 𝓝 p.2, (p.1, s) ∈ U := by
    have hcc : ContinuousAt (fun s : ℝ => (p.1, s)) p.2 := by fun_prop
    exact hcc.tendsto.eventually (hbr.1.mem_nhds hp)
  have he : (fun s => (branchData' H0 N E γ ν (p.1, s)).G a a) =ᶠ[𝓝 p.2]
      fun s => ν (p.1, s) a :=
    hmem.mono fun s hs => (col_bdiag hbr hs a).symm
  exact ((hG a a).congr_of_eventuallyEq he.symm).unique (hns a) |>.symm

section InverseSmooth

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The entries of the resolvent are `C²` at a state of the branch. -/
private theorem col_G_smooth (hbr : IsBranch' H0 E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (a b : Site l) : ContDiffAt ℝ 2 (fun p' => (branchData' H0 N E γ ν p').G a b) p := by
  set D : (Site l → ℂ) →L[ℝ] Matrix (Site l) (Site l) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Site l) ℝ ℂ)
  set A := H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)
  set w : (Site l → ℝ) × ℝ → Site l → ℂ := fun p' x => ((p'.1 x : ℝ) : ℂ) -
    (remVar γ p'.2 : ℂ) * ν p' x with hw
  have hν : ContDiffAt ℝ 2 ν p := col_bsmooth' hbr hp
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
  have hU : IsUnit (A + D (w p)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (col_bdet hbr hp)
  have hinv : ContDiffAt ℝ 2 Ring.inverse (A + D (w p)) := by
    have := contDiffAt_ringInverse ℝ (n := 2) hU.unit
    rwa [hU.unit_spec] at this
  have hc :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)).contDiff.contDiffAt.comp
      p (hinv.comp p hK)
  have hfun : (fun p' => (branchData' H0 N E γ ν p').G a b) =
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)) ∘
        (Ring.inverse ∘ fun p' => A + D (w p')) := by
    funext p'
    simp [D, w, A, col_bG, nonsing_inv_eq_ringInverse]
  rw [hfun]
  exact hc

end InverseSmooth

/-- The frozen data of a state of the branch: `𝔪, β > 0`, `y > 0`, `G` symmetric, `I − 𝒬`
invertible, `G_aa = ν_a`. -/
private theorem col_data (hRS : RealSym H0) (hγ : 0 < γ) (hN : 0 < N) (hbr : IsBranch' H0 E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (hdet : IsUnit (1 - (branchData' H0 N E γ ν p).Qd).det) :
    0 < (branchData' H0 N E γ ν p).m ∧ 0 < (branchData' H0 N E γ ν p).β ∧
      (∀ a, 0 < (branchData' H0 N E γ ν p).y a) ∧
      (∀ a b, (branchData' H0 N E γ ν p).G b a = (branchData' H0 N E γ ν p).G a b) ∧
      IsUnit (1 - (branchData' H0 N E γ ν p).Qd).det ∧
      (∀ a, (branchData' H0 N E γ ν p).G a a = (branchData' H0 N E γ ν p).ν a) := by
  have hroot := hbr.2.2 p hp
  exact ⟨hN, mul_pos hγ (Real.exp_pos _), hroot.2.2,
    fun a b => root_resolvent_symm (col_herm hRS p.1) (col_real hRS p.1) hroot.1 a b, hdet,
    fun a => (hroot.2.1 a).symm⟩

/-- The jets of the branch along `Z_j`. -/
private theorem col_jet_nu (hbr : IsBranch' H0 E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (j x : Site l) :
    Jet2 (fun t : ℝ => ν (p.1 + t • Pi.single j (1 : ℝ), p.2) x)
      (fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single j 1))
      (iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1 (fun _ => Pi.single j 1)) :=
  col_jet_line (col_slice (col_bsmooth hbr hp x)) _

/-- The derivative of the branch in `s`. -/
private theorem col_hasDeriv_s (hbr : IsBranch' H0 E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (x : Site l) :
    HasDerivAt (fun s => ν (p.1, s) x) (deriv (fun s => ν (p.1, s) x) p.2) p.2 := by
  have h := (col_bsmooth hbr hp x).comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  exact (h.differentiableAt (by norm_num)).hasDerivAt

/-- The noise coefficients and the generator of an entry of the resolvent on a branch. -/
private theorem col_G_vals (hbr : IsBranch' H0 E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (a b : Site l) :
    (∀ i, noiseCoef γ (fun p' => (branchData' H0 N E γ ν p').G a b) p i =
      (Real.sqrt (remVar γ p.2) : ℂ) *
      -∑ x, (branchData' H0 N E γ ν p).G a x * ((((Pi.single i (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) -
        (remVar γ p.2 : ℂ) * fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single i 1)) *
        (branchData' H0 N E γ ν p).G x b) ∧
    gen γ (fun p' => (branchData' H0 N E γ ν p').G a b) p =
      -(∑ x, (branchData' H0 N E γ ν p).G a x * ((remVar γ p.2 : ℂ) * ν p x -
        (remVar γ p.2 : ℂ) * deriv (fun s => ν (p.1, s) x) p.2) *
        (branchData' H0 N E γ ν p).G x b) +
      ((remVar γ p.2 / 2 : ℝ) : ℂ) * ∑ i, (2 * (∑ x, ∑ y, (branchData' H0 N E γ ν p).G a x *
          ((((Pi.single i (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) -
            (remVar γ p.2 : ℂ) * fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single i 1)) *
          (branchData' H0 N E γ ν p).G x y *
          ((((Pi.single i (1 : ℝ) : Site l → ℝ) y : ℝ) : ℂ) -
            (remVar γ p.2 : ℂ) * fderiv ℝ (fun Z => ν (Z, p.2) y) p.1 (Pi.single i 1)) *
          (branchData' H0 N E γ ν p).G y b) +
        ∑ x, (branchData' H0 N E γ ν p).G a x * ((remVar γ p.2 : ℂ) *
          iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1 (fun _ => Pi.single i 1)) *
          (branchData' H0 N E γ ν p).G x b) := by
  have h := fun i => col_jet_vals (col_G_smooth (N := N) hbr hp a b) i
    (col_jet_G hbr hp i (col_jet_nu hbr hp i) a b)
  refine ⟨fun i => by simp only [noiseCoef, (h i).1], ?_⟩
  simp only [gen, ((col_s_eqs (N := N) hbr hp (col_hasDeriv_s hbr hp)).1 a b).deriv,
    fun i => (h i).2]

/-- (5.12) in generator form: `n_j ν_a/y_a = u(j)_a`, `𝓛ν_a/y_a = (𝒮g)_a`. -/
private theorem col_nu_response (hRS : RealSym H0) (hγ : 0 < γ) (hN : 0 < N)
    (hbr : IsBranch' H0 E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (hdet : IsUnit (1 - (branchData' H0 N E γ ν p).Qd).det)
    (j a : Site l) :
    noiseCoef γ (fun p' => ν p' a) p j =
        ((branchData' H0 N E γ ν p).y a : ℂ) * (branchData' H0 N E γ ν p).u j a ∧
      gen γ (fun p' => ν p' a) p =
        ((branchData' H0 N E γ ν p).y a : ℂ) * (branchData' H0 N E γ ν p).v a := by
  obtain ⟨hm, hβ, hy, hsym, hdet, hGν⟩ := col_data hRS hγ hN hbr hp hdet
  have hZ := fun j => col_Z_eqs (N := N) hbr hp j (col_jet_nu hbr hp j)
  have hS := col_s_eqs (N := N) hbr hp (col_hasDeriv_s hbr hp)
  exact ⟨col_alg_u _ hm hβ hy hsym hdet j (hZ j).1 a,
    col_alg_v _ hm hβ hy hsym hdet hGν (fun j => (hZ j).1) (fun j => (hZ j).2) hS.2 a⟩

/-- The imaginary part of the branch along `Z_j`. -/
private theorem col_jet_y (hbr : IsBranch' H0 E γ ν U) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ U) (j a : Site l) :
    Jet2 (fun t : ℝ => (ν (p.1 + t • Pi.single j (1 : ℝ), p.2) a).im)
      (fderiv ℝ (fun Z => ν (Z, p.2) a) p.1 (Pi.single j 1)).im
      (iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) a) p.1 (fun _ => Pi.single j 1)).im :=
  col_jet_im (col_jet_nu hbr hp j a)

/-- The value at `0` of `y_a` along `Z_j`. -/
private theorem col_y0 {p : (Site l → ℝ) × ℝ} (j a : Site l) :
    (ν (p.1 + (0 : ℝ) • Pi.single j (1 : ℝ), p.2) a).im = (branchData' H0 N E γ ν p).y a := by
  rw [col_line0]
  rfl

/-- The derivative of `y_a` in `s`. -/
private theorem col_hasDeriv_y (hbr : IsBranch' H0 E γ ν U) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ U) (a : Site l) :
    HasDerivAt (fun s => (ν (p.1, s) a).im)
      (deriv (fun s => ν (p.1, s) a) p.2).im p.2 :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt p.2 (col_hasDeriv_s hbr hp a)

/-- `y_a` is `C²` at a state of the branch. -/
private theorem col_y_smooth (hbr : IsBranch' H0 E γ ν U) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ U) (a : Site l) :
    ContDiffAt ℝ 2 (fun p' => (ν p' a).im) p :=
  Complex.imCLM.contDiff.contDiffAt.comp p (col_bsmooth hbr hp a)

/-- (5.13), first line: noise and drift of `C_ab`. -/
private theorem col_C_response (hRS : RealSym H0) (hγ : 0 < γ) (hN : 0 < N)
    (hbr : IsBranch' H0 E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (hdet : IsUnit (1 - (branchData' H0 N E γ ν p).Qd).det)
    (j a b : Site l) :
    noiseCoef γ (fun p' => (branchData' H0 N E γ ν p').C a b) p j =
        (branchData' H0 N E γ ν p).Nxi j a b + ((((branchData' H0 N E γ ν p).u j a).im +
          ((branchData' H0 N E γ ν p).u j b).im) / 2 : ℝ) * (branchData' H0 N E γ ν p).C a b ∧
      gen γ (fun p' => (branchData' H0 N E γ ν p').C a b) p =
        -(branchData' H0 N E γ ν p).C a b +
          ((branchData' H0 N E γ ν p).C * (branchData' H0 N E γ ν p).Vc *
    (branchData' H0 N E γ ν p).C) a b +
          ((((branchData' H0 N E γ ν p).v a).im + ((branchData' H0 N E γ ν p).v b).im) / 2 -
            (∑ i, (((branchData' H0 N E γ ν p).u i a).im -
              ((branchData' H0 N E γ ν p).u i b).im) ^ 2) / 8 : ℝ) *
            (branchData' H0 N E γ ν p).C a b +
          (∑ i, ((((branchData' H0 N E γ ν p).u i a).im +
            ((branchData' H0 N E γ ν p).u i b).im : ℝ) : ℂ) *
            (branchData' H0 N E γ ν p).Nxi i a b) / 2 := by
  obtain ⟨hm, hβ, hy, hsym, hdet, hGν⟩ := col_data hRS hγ hN hbr hp hdet
  set d := branchData' H0 N E γ ν p with hd
  have hZ := fun j => col_Z_eqs (N := N) hbr hp j (col_jet_nu hbr hp j)
  have hS := col_s_eqs (N := N) hbr hp (col_hasDeriv_s hbr hp)
  have hβd : d.β = remVar γ p.2 := rfl
  have hu : ∀ i x, Real.sqrt d.β *
      (fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single i 1)).im =
      d.y x * (d.u i x).im := fun i x => by
    have := congrArg Complex.im (col_alg_u _ hm hβ hy hsym hdet i (hZ i).1 x)
    simpa [Complex.mul_im] using this
  have hv : ∀ x, (deriv (fun s => ν (p.1, s) x) p.2).im + d.β / 2 *
      ∑ i, (iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1
        (fun _ => Pi.single i 1)).im = d.y x * (d.v x).im := fun x => by
    have := congrArg Complex.im
      (col_alg_v _ hm hβ hy hsym hdet hGν (fun j => (hZ j).1) (fun j => (hZ j).2) hS.2 x)
    simpa [Complex.mul_im, Complex.im_sum] using this
  have hsq : ∀ i x, d.β *
      (fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single i 1)).im ^ 2 =
      d.y x ^ 2 * (d.u i x).im ^ 2 := fun i x => by
    rw [← Real.sq_sqrt hβ.le, ← mul_pow, hu i x, mul_pow]
  -- the factor `β`
  have hBs : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p :=
    (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))).contDiffAt
  have hNB : ∀ i, noiseCoef γ (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p i = 0 :=
    fun i => by simp [noiseCoef]
  have hLB : gen γ (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p =
      -((d.β : ℝ) : ℂ) := by
    have hr : HasDerivAt (fun s => remVar γ s) (-remVar γ p.2) p.2 := by
      have := ((Real.hasDerivAt_exp (-p.2)).comp p.2 (hasDerivAt_neg p.2)).const_mul γ
      convert this using 1
      · simp only [remVar, Function.comp_def]
      · simp only [remVar]
        ring
    simp only [gen, hr.ofReal_comp.deriv, iteratedFDeriv_const_of_ne two_ne_zero]
    simp [hβd]
  -- the factors `√y_x`
  have hSs : ∀ x, ContDiffAt ℝ 2 (fun p' => ((Real.sqrt (ν p' x).im : ℝ) : ℂ)) p :=
    fun x => Complex.ofRealCLM.contDiff.contDiffAt.comp p
      ((col_sqrt_smooth (hy x)).comp p (col_y_smooth hbr hp x))
  have hNS : ∀ i x, noiseCoef γ (fun p' => ((Real.sqrt (ν p' x).im : ℝ) : ℂ)) p i =
      ((Real.sqrt (d.y x) * ((d.u i x).im / 2) : ℝ) : ℂ) := fun i x => by
    have h := col_jet_vals (hSs x) i
      (col_jet_ofReal (col_jet_sqrt (col_jet_y hbr hp i x)
        (by rw [col_y0 (H0 := H0) (N := N) (E := E) (γ := γ)]; exact hy x)))
    simp only [col_y0 (H0 := H0) (N := N) (E := E) (γ := γ), ← hd] at h
    simp only [noiseCoef, h.1]
    rw [← Complex.ofReal_mul]
    congr 1
    have := hy x
    rw [← hβd]
    field_simp
    linear_combination hu i x
  have hLS : ∀ x, gen γ (fun p' => ((Real.sqrt (ν p' x).im : ℝ) : ℂ)) p =
      ((Real.sqrt (d.y x) * ((d.v x).im / 2 - (∑ i, (d.u i x).im ^ 2) / 8) : ℝ) : ℂ) :=
    fun x => by
    have h := fun i => col_jet_vals (hSs x) i
      (col_jet_ofReal (col_jet_sqrt (col_jet_y hbr hp i x)
        (by rw [col_y0 (H0 := H0) (N := N) (E := E) (γ := γ)]; exact hy x)))
    simp only [col_y0 (H0 := H0) (N := N) (E := E) (γ := γ), ← hd] at h
    have hD := (col_hasDeriv_sqrt (col_hasDeriv_y hbr hp x) (hy x)).ofReal_comp
    simp only [gen, hD.deriv, fun i => (h i).2]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    have hyd : (ν (p.1, p.2) x).im = d.y x := rfl
    have e3 : d.β * ∑ i, (fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single i 1)).im ^ 2 =
        d.y x ^ 2 * ∑ i, (d.u i x).im ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hsq i x
    have hyx := (hy x).ne'
    rw [hyd, ← hβd, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
    calc _ = Real.sqrt (d.y x) / (2 * d.y x) * ((deriv (fun s => ν (p.1, s) x) p.2).im +
          d.β / 2 * ∑ i, (iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1
            (fun _ => Pi.single i 1)).im) - Real.sqrt (d.y x) / (8 * d.y x ^ 2) *
          (d.β * ∑ i,
            (fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single i 1)).im ^ 2) := by
          field_simp
          ring
      _ = Real.sqrt (d.y x) / (2 * d.y x) * (d.y x * (d.v x).im) - Real.sqrt (d.y x) /
          (8 * d.y x ^ 2) * (d.y x ^ 2 * ∑ i, (d.u i x).im ^ 2) := by rw [hv x, e3]
      _ = _ := by
          field_simp
  -- the factor `G_ab`
  have hGd : (branchData' H0 N E γ ν p).G = d.G := rfl
  have hya : ∀ x, (ν p x).im = d.y x := fun x => rfl
  have hNG := (col_G_vals (N := N) hbr hp a b).1
  have hLG := (col_G_vals (N := N) hbr hp a b).2
  have hN := fun i => col_alg_N d hm hβ hy hsym hdet i (hZ i).1 a b
  have hV := col_alg_V d hm hβ hy hsym hdet hGν (fun j => (hZ j).1) (fun j => (hZ j).2) hS.2 a b
  -- the product rule
  have hGs := col_G_smooth (N := N) hbr hp a b
  have P1 := col_prod_rule hγ hBs (hSs a)
  have P2 := col_prod_rule hγ (hBs.mul (hSs a)) hGs
  have P3 := col_prod_rule hγ ((hBs.mul (hSs a)).mul hGs) (hSs b)
  have hCfun : (fun p' => (branchData' H0 N E γ ν p').C a b) = fun p' =>
      ((remVar γ p'.2 : ℝ) : ℂ) * ((Real.sqrt (ν p' a).im : ℝ) : ℂ) *
        (branchData' H0 N E γ ν p').G a b * ((Real.sqrt (ν p' b).im : ℝ) : ℂ) := rfl
  rw [hCfun]
  refine ⟨?_, ?_⟩
  · rw [P3.1 j, P2.1 j, P1.1 j, hNB, hNS, hNS, hNG]
    simp only [hya, hGd, ← hβd]
    rw [← hN j, col_C_apply]
    push_cast
    ring
  · rw [P3.2, P2.2, P1.2, hLB, hLS, hLS, hLG]
    simp only [P2.1, P1.1, hNB, hNS, hNG, hya, hGd, ← hβd]
    rw [← hV]
    simp only [← hN, col_C_apply]
    push_cast
    exact col_C_alg _ _ _ _ _ _ _ _ (fun x => ((d.u x a).im : ℂ)) (fun x => ((d.u x b).im : ℂ)) _

/-! ### Real responses on a branch -/

/-- `y_x = Im ν_x`: `n_j y_x = y_x Im u(j)_x`, `𝓛y_x = y_x Im v_x`. -/
private theorem col_rgen_y (hRS : RealSym H0) (hγ : 0 < γ) (hN : 0 < N) (hbr : IsBranch' H0 E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (hdet : IsUnit (1 - (branchData' H0 N E γ ν p).Qd).det)
    (x : Site l) :
    RGen γ p (fun p' => (ν p' x).im)
      (fun j => (branchData' H0 N E γ ν p).y x * ((branchData' H0 N E γ ν p).u j x).im)
      ((branchData' H0 N E γ ν p).y x * ((branchData' H0 N E γ ν p).v x).im) := by
  have hc := col_cgen_clm (γ := γ) (Complex.ofRealCLM.comp Complex.imCLM) (col_bsmooth hbr hp x)
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.imCLM_apply] at hc
  have hr := col_nu_response hRS (N := N) hγ hN hbr hp hdet
  refine ⟨col_y_smooth hbr hp x, fun j => ?_, ?_⟩
  · rw [hc.2.1 j, (hr j x).1]
    simp
  · rw [hc.2.2, (hr x x).2]
    simp

/-- `g_x = βy_x²`: `n_j g_x = g_x · 2Im u(j)_x`, `𝓛g_x = g_x(−1 + 2Im v_x + ∑_i (Im u(i)_x)²)`. -/
private theorem col_rgen_g (hRS : RealSym H0) (hγ : 0 < γ) (hN : 0 < N) (hbr : IsBranch' H0 E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (hdet : IsUnit (1 - (branchData' H0 N E γ ν p).Qd).det)
    (x : Site l) :
    RGen γ p (fun p' => remVar γ p'.2 * ((ν p' x).im * (ν p' x).im))
      (fun j => remVar γ p.2 * ((ν p x).im * (ν p x).im) *
        (2 * ((branchData' H0 N E γ ν p).u j x).im))
      (remVar γ p.2 * ((ν p x).im * (ν p x).im) *
        (-1 + 2 * ((branchData' H0 N E γ ν p).v x).im +
          ∑ i, ((branchData' H0 N E γ ν p).u i x).im ^ 2)) := by
  have hy := col_rgen_y hRS hγ hN hbr hp hdet x
  have hyy := col_rgen_mul hγ hy hy
  have h := col_rgen_mul hγ col_rgen_beta hyy
  have hyd : (branchData' H0 N E γ ν p).y x = (ν p x).im := rfl
  refine ⟨h.1, fun j => ?_, ?_⟩
  · rw [h.2.1 j]
    congr 1
    rw [hyd]
    ring
  · rw [h.2.2]
    congr 1
    simp only [zero_mul, Finset.sum_const_zero, add_zero, hyd]
    have e : ∑ j, (ν p x).im * ((branchData' H0 N E γ ν p).u j x).im *
        ((ν p x).im * ((branchData' H0 N E γ ν p).u j x).im) =
        (ν p x).im * (ν p x).im * ∑ j, ((branchData' H0 N E γ ν p).u j x).im ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    ring


/-- The entries of `C` are `C²` at a state of the branch. -/
private theorem col_C_smooth (hbr : IsBranch' H0 E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (a b : Site l) : ContDiffAt ℝ 2 (fun p' => (branchData' H0 N E γ ν p').C a b) p := by
  have hy : ∀ x, 0 < (ν p x).im := (hbr.2.2 p hp).2.2
  have hBs : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p :=
    (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))).contDiffAt
  have hSs : ∀ x, ContDiffAt ℝ 2 (fun p' => ((Real.sqrt (ν p' x).im : ℝ) : ℂ)) p :=
    fun x => Complex.ofRealCLM.contDiff.contDiffAt.comp p
      ((col_sqrt_smooth (hy x)).comp p (col_y_smooth hbr hp x))
  exact ((hBs.mul (hSs a)).mul (col_G_smooth hbr hp a b)).mul (hSs b)

/-- The normalized column through `C`: `z_x = C_xa (βy_a²)^{−1/2}`. -/
private theorem col_colZ_eq (hγ : 0 < γ) (hN : 0 < N) (p : (Site l → ℝ) × ℝ) (a x : Site l) :
    colZ (branchData' H0 N E γ ν p) a x = (branchData' H0 N E γ ν p).C x a *
      (((remVar γ p.2 * ((ν p a).im * (ν p a).im)) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) := by
  have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have ht : 0 ≤ remVar γ p.2 * ((ν p a).im * (ν p a).im) :=
    mul_nonneg hβ.le (mul_self_nonneg _)
  have hm : (branchData' H0 N E γ ν p).m * (branchData' H0 N E γ ν p).mass a =
      remVar γ p.2 * ((ν p a).im * (ν p a).im) := by
    change N * (remVar γ p.2 / N * (ν p a).im ^ 2) = _
    field_simp
  rw [colZ, hm, div_eq_mul_inv, ← Complex.ofReal_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg ht]

/-- The normalized column on a branch: with `τ_j = (Im u(j)_x − Im u(j)_a)/2`,
`n_j z_x = −(C[ξ(j)]z)_x + τ_j z_x` and
`𝓛z_x = −z_x/2 + (C𝒱z)_x − ∑_j τ_j (C[ξ(j)]z)_x + ρ' z_x`. -/
private theorem col_zresp (hRS : RealSym H0) (hγ : 0 < γ) (hN : 0 < N) (hbr : IsBranch' H0 E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (hdet : IsUnit (1 - (branchData' H0 N E γ ν p).Qd).det)
    (a x : Site l) {τ : Site l → ℝ} {ρ' : ℝ}
    (hτ : ∀ j, τ j = (((branchData' H0 N E γ ν p).u j x).im -
      ((branchData' H0 N E γ ν p).u j a).im) / 2)
    (hρ : ρ' = (((branchData' H0 N E γ ν p).v x).im + ((branchData' H0 N E γ ν p).v a).im) / 2 -
      (∑ i, (((branchData' H0 N E γ ν p).u i x).im -
        ((branchData' H0 N E γ ν p).u i a).im) ^ 2) / 8 -
      ((branchData' H0 N E γ ν p).v a).im + (∑ i, ((branchData' H0 N E γ ν p).u i a).im ^ 2) -
      ∑ i, (((branchData' H0 N E γ ν p).u i x).im + ((branchData' H0 N E γ ν p).u i a).im) / 2 *
        ((branchData' H0 N E γ ν p).u i a).im) :
    ContDiffAt ℝ 2 (fun p' => colZ (branchData' H0 N E γ ν p') a x) p ∧
    (∀ j, noiseCoef γ (fun p' => colZ (branchData' H0 N E γ ν p') a x) p j =
      -((branchData' H0 N E γ ν p).C *ᵥ fun y => (branchData' H0 N E γ ν p).ξ j y *
        colZ (branchData' H0 N E γ ν p) a y) x + (τ j : ℂ) * colZ (branchData' H0 N E γ ν p) a x) ∧
    gen γ (fun p' => colZ (branchData' H0 N E γ ν p') a x) p =
      -(1 / 2 : ℂ) * colZ (branchData' H0 N E γ ν p) a x +
        ((branchData' H0 N E γ ν p).C *ᵥ ((branchData' H0 N E γ ν p).Vc *ᵥ
          colZ (branchData' H0 N E γ ν p) a)) x -
        (∑ j, (τ j : ℂ) * ((branchData' H0 N E γ ν p).C *ᵥ fun y =>
    (branchData' H0 N E γ ν p).ξ j y *
          colZ (branchData' H0 N E γ ν p) a y) x) + (ρ' : ℂ) * colZ
    (branchData' H0 N E γ ν p) a x := by
  set d := branchData' H0 N E γ ν p with hd
  have hy : ∀ x, 0 < (ν p x).im := (hbr.2.2 p hp).2.2
  set φ : (Site l → ℝ) × ℝ → ℝ := fun p' =>
    (remVar γ p'.2 * ((ν p' a).im * (ν p' a).im)) ^ (-(1 / 2) : ℝ) with hφdef
  have hfun : (fun p' => colZ (branchData' H0 N E γ ν p') a x) =
      fun p' => (branchData' H0 N E γ ν p').C x a * ((φ p' : ℝ) : ℂ) :=
    funext fun p' => col_colZ_eq hγ hN p' a x
  have hz : ∀ y, colZ d a y = d.C y a * ((φ p : ℝ) : ℂ) := fun y => col_colZ_eq hγ hN p a y
  have hgpos : 0 < remVar γ p.2 * ((ν p a).im * (ν p a).im) :=
    mul_pos (mul_pos hγ (Real.exp_pos _)) (mul_pos (hy a) (hy a))
  have hφ := col_rgen_rpow hγ (col_rgen_g hRS hγ hN hbr hp hdet a) hgpos (-(1 / 2))
  have hF := col_C_smooth (N := N) hbr hp x a
  have hG : ContDiffAt ℝ 2 (fun p' => ((φ p' : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p hφ.1
  have P := col_prod_rule hγ hF hG
  have hC := col_C_response hRS hγ hN hbr hp hdet
  have hΞ : ∀ j, (d.C *ᵥ fun y => d.ξ j y * colZ d a y) x = -(d.Nxi j x a) * ((φ p : ℝ) : ℂ) :=
    fun j => by
    simp only [mulVec, dotProduct, RespData.Nxi, Matrix.neg_apply, col_mdm_apply, hz, neg_neg,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hV : (d.C *ᵥ (d.Vc *ᵥ colZ d a)) x = (d.C * d.Vc * d.C) x a * ((φ p : ℝ) : ℂ) := by
    have e : colZ d a = fun y => d.C y a * ((φ p : ℝ) : ℂ) := funext hz
    rw [e, Matrix.mulVec_mulVec]
    simp only [mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun _ _ => by ring
  have hφp : φ p = (remVar γ p.2 * ((ν p a).im * (ν p a).im)) ^ (-(1 / 2) : ℝ) := rfl
  refine ⟨hfun ▸ hF.mul hG, fun j => ?_, ?_⟩
  · rw [hfun, P.1 j, (hC j x a).1, hφ.2.1 j, hΞ j, hz x, hτ j]
    rw [← hφp]
    push_cast
    ring
  · rw [hfun, P.2, (hC x x a).2, hφ.2.2]
    have hφn : ∀ j, noiseCoef γ (fun p' => ((φ p' : ℝ) : ℂ)) p j =
        ((φ p * (-(1 / 2) * (2 * (d.u j a).im)) : ℝ) : ℂ) := fun j => hφ.2.1 j
    simp only [hφn, hΞ, hz x, hV, hτ, fun j => (hC j x a).1]
    rw [← hφp, hρ]
    push_cast
    rw [← hd]
    set f : ℂ := ((φ p : ℝ) : ℂ) with hf
    set c : ℂ := d.C x a with hc
    have e : f / 2 * (∑ i, (((d.u i x).im : ℂ) + ((d.u i a).im : ℂ)) * d.Nxi i x a) -
        3 / 2 * c * f * (∑ i, ((d.u i a).im : ℂ) ^ 2) +
        3 / 8 * c * f * (∑ i, (2 * ((d.u i a).im : ℂ)) ^ 2) +
        (∑ i, (d.Nxi i x a + (((d.u i x).im : ℂ) + ((d.u i a).im : ℂ)) / 2 * c) *
          (f * (-(1 / 2) * (2 * ((d.u i a).im : ℂ))))) +
        (∑ i, (((d.u i x).im : ℂ) - ((d.u i a).im : ℂ)) / 2 * (-d.Nxi i x a * f)) +
        c * f * ∑ i, (((d.u i x).im : ℂ) + ((d.u i a).im : ℂ)) / 2 * ((d.u i a).im : ℂ) = 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by ring
    linear_combination e


/-- `K_x = |z_x|²` on a branch: `n_j K = −2R_j + 2τ_j K` and
`𝓛K = −K + ∑_j|Ξ_j|² + 2Re(z̄V) − 4∑_j τ_j R_j + (2ρ' + ∑_j τ_j²)K`, with
`Ξ_j = (C[ξ(j)]z)_x`, `R_j = Re(z̄_x Ξ_j)`, `V = (C𝒱z)_x`. -/
private theorem col_Kresp (hRS : RealSym H0) (hγ : 0 < γ) (hN : 0 < N) (hbr : IsBranch' H0 E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (hdet : IsUnit (1 - (branchData' H0 N E γ ν p).Qd).det)
    (a x : Site l) {τ : Site l → ℝ} {ρ' : ℝ}
    (hτ : ∀ j, τ j = (((branchData' H0 N E γ ν p).u j x).im -
      ((branchData' H0 N E γ ν p).u j a).im) / 2)
    (hρ : ρ' = (((branchData' H0 N E γ ν p).v x).im + ((branchData' H0 N E γ ν p).v a).im) / 2 -
      (∑ i, (((branchData' H0 N E γ ν p).u i x).im -
        ((branchData' H0 N E γ ν p).u i a).im) ^ 2) / 8 -
      ((branchData' H0 N E γ ν p).v a).im + (∑ i, ((branchData' H0 N E γ ν p).u i a).im ^ 2) -
      ∑ i, (((branchData' H0 N E γ ν p).u i x).im + ((branchData' H0 N E γ ν p).u i a).im) / 2 *
        ((branchData' H0 N E γ ν p).u i a).im) :
    RGen γ p (fun p' => ‖colZ (branchData' H0 N E γ ν p') a x‖ ^ 2)
      (fun j => -2 * ((starRingEnd ℂ) (colZ (branchData' H0 N E γ ν p) a x) *
          ((branchData' H0 N E γ ν p).C *ᵥ fun y => (branchData' H0 N E γ ν p).ξ j y *
            colZ (branchData' H0 N E γ ν p) a y) x).re +
        2 * τ j * ‖colZ (branchData' H0 N E γ ν p) a x‖ ^ 2)
      (-‖colZ (branchData' H0 N E γ ν p) a x‖ ^ 2 +
        (∑ j, ‖((branchData' H0 N E γ ν p).C *ᵥ fun y => (branchData' H0 N E γ ν p).ξ j y *
            colZ (branchData' H0 N E γ ν p) a y) x‖ ^ 2) +
        2 * ((starRingEnd ℂ) (colZ (branchData' H0 N E γ ν p) a x) *
          ((branchData' H0 N E γ ν p).C *ᵥ ((branchData' H0 N E γ ν p).Vc *ᵥ
            colZ (branchData' H0 N E γ ν p) a)) x).re -
        4 * (∑ j, τ j * ((starRingEnd ℂ) (colZ (branchData' H0 N E γ ν p) a x) *
          ((branchData' H0 N E γ ν p).C *ᵥ fun y => (branchData' H0 N E γ ν p).ξ j y *
            colZ (branchData' H0 N E γ ν p) a y) x).re) +
        (2 * ρ' + ∑ j, τ j ^ 2) * ‖colZ (branchData' H0 N E γ ν p) a x‖ ^ 2) := by
  set d := branchData' H0 N E γ ν p with hd
  have hz := col_zresp hRS hγ hN hbr hp hdet a x hτ hρ
  have h := col_rgen_normSq hγ hz.1 hz.2.1 hz.2.2
  rw [← hd] at h
  set w := colZ d a x
  set Ξ : Site l → ℂ := fun j => (d.C *ᵥ fun y => d.ξ j y * colZ d a y) x with hΞ
  set V := (d.C *ᵥ (d.Vc *ᵥ colZ d a)) x
  refine ⟨h.1, fun j => ?_, ?_⟩
  · rw [h.2.1 j]
    beta_reduce
    congr 1
    rw [col_re_comb]
    ring
  · rw [h.2.2]
    congr 1
    simp only [col_norm_comb]
    have e1 : ((starRingEnd ℂ) w * (-(1 / 2 : ℂ) * w + V - (∑ j, (τ j : ℂ) * Ξ j) +
        (ρ' : ℂ) * w)).re = -(1 / 2) * ‖w‖ ^ 2 + ((starRingEnd ℂ) w * V).re -
        (∑ j, τ j * ((starRingEnd ℂ) w * Ξ j).re) + ρ' * ‖w‖ ^ 2 := by
      rw [mul_add, mul_sub, mul_add, Finset.mul_sum, Complex.add_re, Complex.sub_re,
        Complex.add_re, Complex.re_sum]
      have h1 : ∀ c : ℝ, ((starRingEnd ℂ) w * ((c : ℂ) * w)).re = c * ‖w‖ ^ 2 := fun c => by
        rw [mul_left_comm, Complex.re_ofReal_mul, mul_comm ((starRingEnd ℂ) w), Complex.mul_conj',
          ← Complex.ofReal_pow, Complex.ofReal_re]
      have h2 : ∀ j, ((starRingEnd ℂ) w * ((τ j : ℂ) * Ξ j)).re =
          τ j * ((starRingEnd ℂ) w * Ξ j).re := fun j => by
        rw [mul_left_comm, Complex.re_ofReal_mul]
      have h3 : -(1 / 2 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; ring
      rw [h3, h1, h1]
      simp only [h2]
    rw [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have e2 : ∑ j, 2 * τ j * ((starRingEnd ℂ) w * (d.C *ᵥ fun y => d.ξ j y * colZ d a y) x).re =
        2 * ∑ j, τ j * ((starRingEnd ℂ) w * (d.C *ᵥ fun y => d.ξ j y * colZ d a y) x).re := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    linear_combination (-1 : ℝ) * e2

/-- `c_x = (βy_x²)/N`: `n_j c_x = c_x · 2Im u(j)_x` and
`𝓛c_x = c_x(−1 + 2Im v_x + ∑_j(Im u(j)_x)²)`. -/
private theorem col_rgen_mass (hRS : RealSym H0) (hγ : 0 < γ) (hN : 0 < N)
    (hbr : IsBranch' H0 E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (hdet : IsUnit (1 - (branchData' H0 N E γ ν p).Qd).det)
    (x : Site l) :
    RGen γ p (fun p' => (branchData' H0 N E γ ν p').mass x)
      (fun j => (branchData' H0 N E γ ν p).mass x * (2 * ((branchData' H0 N E γ ν p).u j x).im))
      ((branchData' H0 N E γ ν p).mass x *
        (-1 + 2 * ((branchData' H0 N E γ ν p).v x).im +
          ∑ i, ((branchData' H0 N E γ ν p).u i x).im ^ 2)) := by
  have hg := col_rgen_g hRS hγ hN hbr hp hdet x
  have h := col_rgen_mul hγ (col_rgen_const (γ := γ) (p := p) (1 / N)) hg
  have he : ∀ p' : (Site l → ℝ) × ℝ, (branchData' H0 N E γ ν p').mass x =
      1 / N * (remVar γ p'.2 * ((ν p' x).im * (ν p' x).im)) := fun p' => by
    change remVar γ p'.2 / N * (ν p' x).im ^ 2 = _
    ring
  have hfun : (fun p' => (branchData' H0 N E γ ν p').mass x) =
      fun p' => 1 / N * (remVar γ p'.2 * ((ν p' x).im * (ν p' x).im)) := funext he
  rw [hfun, he p]
  refine ⟨h.1, fun j => ?_, ?_⟩
  · rw [h.2.1 j]
    congr 1
    ring
  · rw [h.2.2]
    congr 1
    simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    ring

/-- The summand `h_x = c_x^{1−q}|z_x|^{2q}` of `Y` on a branch, `q ∈ {1, 2}`: its noise
coefficients are `c^{1−q}K^{q−1}(−2qR_j + K(q(A_j − B_j) + 2(1 − q)A_j))` and its generator is at
most `c^{1−q}K^{q−1}(−K + q(2q−1)∑_j|Ξ_j|² + 2q√K|V| + 13√η(K + ∑_j|Ξ_j|²) + (10θ + 30η)K)`,
where `K = |z_x|²`, `A_j = Im u(j)_x`, `B_j = Im u(j)_a`, `∑A², ∑B² ≤ η`,
`|Im v_x|, |Im v_a| ≤ θ`. -/
private theorem col_hresp (hRS : RealSym H0) (hγ : 0 < γ) (hN : 0 < N) (hbr : IsBranch' H0 E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (hdet : IsUnit (1 - (branchData' H0 N E γ ν p).Qd).det)
    (a x : Site l) (q : ℕ) (hq : q = 1 ∨ q = 2) {η θ : ℝ}
    (hA : ∑ j, ((branchData' H0 N E γ ν p).u j x).im ^ 2 ≤ η)
    (hB : ∑ j, ((branchData' H0 N E γ ν p).u j a).im ^ 2 ≤ η)
    (hvx : |((branchData' H0 N E γ ν p).v x).im| ≤ θ)
    (hva : |((branchData' H0 N E γ ν p).v a).im| ≤ θ) :
    ∃ L, RGen γ p (fun p' => (branchData' H0 N E γ ν p').mass x ^ (1 - (q : ℝ)) *
        ‖colZ (branchData' H0 N E γ ν p') a x‖ ^ (2 * q))
      (fun j => (branchData' H0 N E γ ν p).mass x ^ (1 - (q : ℝ)) *
        (‖colZ (branchData' H0 N E γ ν p) a x‖ ^ 2) ^ (q - 1) *
        (-2 * q * ((starRingEnd ℂ) (colZ (branchData' H0 N E γ ν p) a x) *
          ((branchData' H0 N E γ ν p).C *ᵥ fun y => (branchData' H0 N E γ ν p).ξ j y *
            colZ (branchData' H0 N E γ ν p) a y) x).re +
          ‖colZ (branchData' H0 N E γ ν p) a x‖ ^ 2 *
            (q * (((branchData' H0 N E γ ν p).u j x).im - ((branchData' H0 N E γ ν p).u j a).im) +
              2 * (1 - (q : ℝ)) * ((branchData' H0 N E γ ν p).u j x).im)))
      L ∧
    L ≤ (branchData' H0 N E γ ν p).mass x ^ (1 - (q : ℝ)) *
        (‖colZ (branchData' H0 N E γ ν p) a x‖ ^ 2) ^ (q - 1) *
        (-‖colZ (branchData' H0 N E γ ν p) a x‖ ^ 2 +
          q * (2 * q - 1) * (∑ j, ‖((branchData' H0 N E γ ν p).C *ᵥ fun y =>
            (branchData' H0 N E γ ν p).ξ j y * colZ (branchData' H0 N E γ ν p) a y) x‖ ^ 2) +
          2 * q * Real.sqrt (‖colZ (branchData' H0 N E γ ν p) a x‖ ^ 2) *
            ‖((branchData' H0 N E γ ν p).C *ᵥ ((branchData' H0 N E γ ν p).Vc *ᵥ
              colZ (branchData' H0 N E γ ν p) a)) x‖ +
          13 * Real.sqrt η * (‖colZ (branchData' H0 N E γ ν p) a x‖ ^ 2 +
            ∑ j, ‖((branchData' H0 N E γ ν p).C *ᵥ fun y =>
              (branchData' H0 N E γ ν p).ξ j y * colZ (branchData' H0 N E γ ν p) a y) x‖ ^ 2) +
          (10 * θ + 30 * η) * ‖colZ (branchData' H0 N E γ ν p) a x‖ ^ 2) := by
  set d := branchData' H0 N E γ ν p with hd
  have hK := col_Kresp hRS (τ := fun j => ((d.u j x).im - (d.u j a).im) / 2)
    (ρ' := ((d.v x).im + (d.v a).im) / 2 - (∑ i, ((d.u i x).im - (d.u i a).im) ^ 2) / 8 -
      (d.v a).im + (∑ i, (d.u i a).im ^ 2) - ∑ i, ((d.u i x).im + (d.u i a).im) / 2 * (d.u i a).im)
    hγ hN hbr hp hdet a x (fun j => rfl) rfl
  rw [← hd] at hK
  obtain ⟨A, hAd⟩ : ∃ A : Site l → ℝ, ∀ j, A j = (d.u j x).im := ⟨_, fun j => rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B : Site l → ℝ, ∀ j, B j = (d.u j a).im := ⟨_, fun j => rfl⟩
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ : Site l → ℂ, ∀ j, Ξ j = (d.C *ᵥ fun y => d.ξ j y * colZ d a y) x :=
    ⟨_, fun j => rfl⟩
  simp only [← hAd, ← hBd, ← hΞ] at hK hA hB ⊢
  set w := colZ d a x with hw
  set V := (d.C *ᵥ (d.Vc *ᵥ colZ d a)) x with hV
  obtain ⟨R, hR⟩ : ∃ R : Site l → ℝ, ∀ j, R j = ((starRingEnd ℂ) w * Ξ j).re := ⟨_, fun j => rfl⟩
  simp only [← hR] at hK ⊢
  set K := ‖w‖ ^ 2 with hKdef
  set S2 := ∑ j, ‖Ξ j‖ ^ 2 with hS2
  set vx := (d.v x).im with hvxd
  set va := (d.v a).im with hvad
  have hη : 0 ≤ η := (Finset.sum_nonneg fun j _ => sq_nonneg _).trans hA
  have hθ : 0 ≤ θ := (abs_nonneg _).trans hvx
  have hKn : 0 ≤ K := sq_nonneg _
  have hSn : 0 ≤ S2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hRR : ∑ j, R j ^ 2 ≤ K * S2 := by
    rw [hS2, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : |R j| ≤ ‖w‖ * ‖Ξ j‖ := by
      rw [hR]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
    have h2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    rw [hKdef]
    nlinarith
  have hg : ((starRingEnd ℂ) w * V).re ≤ Real.sqrt K * ‖V‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, hKdef, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨hAB, hT2, hAmB, hAτ⟩ := col_AB_bounds (A := A) (B := B) hA hB
  have hAB' : |∑ i, (A i + B i) / 2 * B i| ≤ η := by
    have e : ∑ i, (A i + B i) / 2 * B i = ((∑ i, A i * B i) + ∑ i, B i ^ 2) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hB0 : 0 ≤ ∑ i, B i ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    rw [e, abs_le]
    constructor <;> linarith [abs_le.1 hAB]
  have hρb : |(vx + va) / 2 - (∑ i, (A i - B i) ^ 2) / 8 - va + (∑ i, B i ^ 2) -
      ∑ i, (A i + B i) / 2 * B i| ≤ 2 * θ + 3 * η := by
    have hB0 : 0 ≤ ∑ i, B i ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hAB0 : 0 ≤ ∑ i, (A i - B i) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    rw [abs_le]
    constructor <;> linarith [abs_le.1 hvx, abs_le.1 hva, abs_le.1 hAB']
  have hT0 : 0 ≤ ∑ j, ((A j - B j) / 2) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hcs : ∀ κ : Site l → ℝ, ∑ j, κ j ^ 2 ≤ 676 * η →
      ∑ j, R j * κ j ≤ 13 * Real.sqrt η * (K + S2) := fun κ hκ =>
    col_cs_bound hKn hSn hη hRR hκ
  rcases hq with rfl | rfl
  · have hfun : ∀ p' : (Site l → ℝ) × ℝ, (branchData' H0 N E γ ν p').mass x ^ (1 - ((1 : ℕ) : ℝ)) *
        ‖colZ (branchData' H0 N E γ ν p') a x‖ ^ (2 * 1) =
        ‖colZ (branchData' H0 N E γ ν p') a x‖ ^ 2 := fun p' => by simp
    simp only [hfun]
    refine ⟨_, ⟨hK.1, fun j => ?_, hK.2.2⟩, ?_⟩
    · rw [hK.2.1 j]
      congr 1
      simp only [Nat.cast_one, sub_self, Real.rpow_zero, one_mul]
      ring
    · simp only [Nat.cast_one, sub_self, Real.rpow_zero, one_mul]
      have hc := hcs (fun j => -4 * ((A j - B j) / 2)) (by
        have e : ∑ j, (-4 * ((A j - B j) / 2)) ^ 2 = 16 * ∑ j, ((A j - B j) / 2) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [e]
        linarith)
      have e2 : ∑ j, R j * (-4 * ((A j - B j) / 2)) = -4 * ∑ j, (A j - B j) / 2 * R j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      have h3 : (2 * ((vx + va) / 2 - (∑ x, (A x - B x) ^ 2) / 8 - va + (∑ x, B x ^ 2) -
          ∑ x, (A x + B x) / 2 * B x) + ∑ x, ((A x - B x) / 2) ^ 2) * K ≤
          (10 * θ + 30 * η) * K :=
        mul_le_mul_of_nonneg_right (by linarith [abs_le.1 hρb]) hKn
      linarith
  · obtain ⟨hm0, hβ0, hy0, -⟩ := col_data hRS hγ hN hbr hp hdet
    have hcpos : 0 < d.mass x := by
      simp only [RespData.mass, RespData.h]
      have := hy0 x
      positivity
    have hm := col_rgen_mass hRS hγ hN hbr hp hdet x
    rw [← hd] at hm
    simp only [← hAd, ← hvxd] at hm
    have hQ := col_rgen_rpow hγ hm hcpos (1 - ((2 : ℕ) : ℝ))
    have hK2 := col_rgen_mul hγ hK hK
    have hh := col_rgen_mul hγ hQ hK2
    simp only [← hd, ← hw, ← hKdef] at hh
    have hfun : ∀ p' : (Site l → ℝ) × ℝ,
        (branchData' H0 N E γ ν p').mass x ^ (1 - ((2 : ℕ) : ℝ)) *
          ‖colZ (branchData' H0 N E γ ν p') a x‖ ^ (2 * 2) =
        (branchData' H0 N E γ ν p').mass x ^ (1 - ((2 : ℕ) : ℝ)) *
          (‖colZ (branchData' H0 N E γ ν p') a x‖ ^ 2 * ‖colZ
    (branchData' H0 N E γ ν p') a x‖ ^ 2) :=
      fun p' => by ring
    simp only [hfun]
    refine ⟨_, ⟨hh.1, fun j => ?_, hh.2.2⟩, ?_⟩
    · rw [hh.2.1 j]
      congr 1
      push_cast
      ring
    · set Q := d.mass x ^ (1 - ((2 : ℕ) : ℝ)) with hQd
      have hQn : 0 ≤ Q := Real.rpow_nonneg hcpos.le _
      have s1 : ∑ x, Q * ((1 - ((2 : ℕ) : ℝ)) * (2 * A x)) *
          ((-2 * R x + 2 * ((A x - B x) / 2) * K) * K +
            K * (-2 * R x + 2 * ((A x - B x) / 2) * K)) =
          Q * (8 * K * (∑ j, A j * R j) - 8 * K ^ 2 * ∑ j, A j * ((A j - B j) / 2)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        ring
      have s2 : ∑ j, (-2 * R j + 2 * ((A j - B j) / 2) * K) *
          (-2 * R j + 2 * ((A j - B j) / 2) * K) =
          4 * (∑ j, R j ^ 2) - 8 * K * (∑ x, (A x - B x) / 2 * R x) +
            4 * K ^ 2 * ∑ x, ((A x - B x) / 2) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have s3 : ∑ j, (2 * A j) ^ 2 = 4 * ∑ j, A j ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      have s4 : ∑ j, R j * (8 * A j - 16 * ((A j - B j) / 2)) =
          8 * (∑ j, A j * R j) - 16 * ∑ x, (A x - B x) / 2 * R x := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hκ : ∑ j, (8 * A j - 16 * ((A j - B j) / 2)) ^ 2 ≤ 676 * η := by
        have h1 : ∑ j, (8 * A j - 16 * ((A j - B j) / 2)) ^ 2 ≤
            ∑ j, (128 * A j ^ 2 + 512 * ((A j - B j) / 2) ^ 2) :=
          Finset.sum_le_sum fun j _ => by
            nlinarith [sq_nonneg (8 * A j + 16 * ((A j - B j) / 2))]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
        linarith
      have hc := hcs _ hκ
      rw [s4] at hc
      rw [s1, s2, s3]
      set g := ((starRingEnd ℂ) w * V).re with hgd
      set τR := ∑ x, (A x - B x) / 2 * R x with hτR
      set T2 := ∑ x, ((A x - B x) / 2) ^ 2 with hT2d
      set A2 := ∑ x, A x ^ 2 with hA2
      set ρ := (vx + va) / 2 - (∑ x, (A x - B x) ^ 2) / 8 - va + (∑ x, B x ^ 2) -
        ∑ x, (A x + B x) / 2 * B x with hρd
      set AR := ∑ j, A j * R j with hAR
      set Aτ := ∑ j, A j * ((A j - B j) / 2) with hAτd
      set RR := ∑ j, R j ^ 2 with hRRd
      have he : -2 * vx + 3 * A2 + 4 * ρ + 6 * T2 - 8 * Aτ ≤ 10 * θ + 30 * η := by
        linarith [abs_le.1 hvx, abs_le.1 hρb, abs_le.1 hAτ]
      have P1 : 4 * K * g ≤ 4 * K * (Real.sqrt K * ‖V‖) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
      have P2 : K * (8 * AR - 16 * τR) ≤ K * (13 * Real.sqrt η * (K + S2)) :=
        mul_le_mul_of_nonneg_left hc hKn
      have P3 : K ^ 2 * (-2 * vx + 3 * A2 + 4 * ρ + 6 * T2 - 8 * Aτ) ≤
          K ^ 2 * (10 * θ + 30 * η) := mul_le_mul_of_nonneg_left he (sq_nonneg K)
      have hBr : (1 - 2 * vx + 3 * A2) * K ^ 2 + 2 * K * (-K + S2 + 2 * g - 4 * τR +
          (2 * ρ + T2) * K) + (4 * RR - 8 * K * τR + 4 * K ^ 2 * T2) + 8 * K * AR -
          8 * K ^ 2 * Aτ ≤ K * (-K + 6 * S2 + 4 * (Real.sqrt K * ‖V‖) +
            13 * Real.sqrt η * (K + S2) + (10 * θ + 30 * η) * K) := by
        linarith [P1, P2, P3, hRR]
      calc
        _ = Q * ((1 - 2 * vx + 3 * A2) * K ^ 2 + 2 * K * (-K + S2 + 2 * g - 4 * τR +
            (2 * ρ + T2) * K) + (4 * RR - 8 * K * τR + 4 * K ^ 2 * T2) + 8 * K * AR -
            8 * K ^ 2 * Aτ) := by
          push_cast
          ring
        _ ≤ Q * (K * (-K + 6 * S2 + 4 * (Real.sqrt K * ‖V‖) +
            13 * Real.sqrt η * (K + S2) + (10 * θ + 30 * η) * K)) :=
          mul_le_mul_of_nonneg_left hBr hQn
        _ = _ := by
          push_cast
          ring

/-- (8.4), drift inequality, on a branch. -/
private theorem col_drift (hRS : RealSym H0) {M μ T' KT C : ℝ} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (hC : 0 < C)
    (hγ : 0 < γ) (hN : 0 < N) (hM : 1 < M) (hbr : IsBranch' H0 E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (hdet : IsUnit (1 - (branchData' H0 N E γ ν p).Qd).det)
    {b : ℝ → Site l → ℝ} {b' : Site l → ℝ} {T : ℝ → ℝ} (x₀ : Site l)
    (hu : ∀ x, ∑ j, ‖(branchData' H0 N E γ ν p).u j x‖ ^ 2 ≤
      C * ((branchData' H0 N E γ ν p).J 0 / N))
    (hv : ∀ x, ‖(branchData' H0 N E γ ν p).v x‖ ≤
      C * (1 + Real.log M) * Real.sqrt ((branchData' H0 N E γ ν p).J 0 / N))
    (hJ : (branchData' H0 N E γ ν p).J 0 ≤ N) (hb0 : ∀ x, 0 ≤ b p.2 x)
    (hbd : ∀ x, HasDerivAt (fun s => b s x ^ (2 * q)) (b' x) p.2)
    (hbμ : ∀ x, b' x ≤ -μ * b p.2 x ^ (2 * q)) (hT : 0 < T p.2) (hTd : HasDerivAt T T' p.2)
    (hYI : Warm.colY (branchData' H0 N E γ ν p) q (b p.2) x₀ +
        colI (branchData' H0 N E γ ν p) q (b p.2) x₀ ≤ KT * T p.2) :
    (gen γ (fun p' => ((Warm.colY (branchData' H0 N E γ ν p') q (b p'.2) x₀ / T p'.2 : ℝ) : ℂ))
        p).re ≤
      -(1 + μ + T' / T p.2) * (Warm.colY (branchData' H0 N E γ ν p) q (b p.2) x₀ / T p.2) +
        q * (2 * q - 1) * colI (branchData' H0 N E γ ν p) q (b p.2) x₀ / T p.2 +
        100 * (C + 1) * (1 + |KT|) ^ 2 * (colE (branchData' H0 N E γ ν p) q (b p.2) x₀ (T p.2) +
          colE (branchData' H0 N E γ ν p) q (b p.2) x₀ (T p.2) ^ 2 +
          (1 + Real.log M) * Real.sqrt ((branchData' H0 N E γ ν p).J 0 / N)) := by
  obtain ⟨hm, hβ, hy, -, -, -⟩ := col_data hRS hγ hN hbr hp hdet
  have hc : ∀ x, 0 < (branchData' H0 N E γ ν p).mass x := fun x => by
    have := hy x
    simp only [RespData.mass, RespData.h]
    positivity
  obtain ⟨hs0, hs1, hℓ, hA, hvθ, hηs, hηs'⟩ := col_prep _ hC hN hM x₀ hu hv hJ
  choose L hRG hLb using fun x =>
    col_hresp hRS hγ hN hbr hp hdet x₀ x q hq (hA x) (hA x₀) (hvθ x) (hvθ x₀)
  have hw : ∀ x, HasDerivAt (fun s => b s x ^ (2 * q) / T s)
      ((b' x * T p.2 - b p.2 x ^ (2 * q) * T') / T p.2 ^ 2) p.2 := fun x =>
    (hbd x).div hTd hT.ne'
  have hs := col_wsum hRG hw
  have hFeq : ∀ p' : (Site l → ℝ) × ℝ,
      Warm.colY (branchData' H0 N E γ ν p') q (b p'.2) x₀ / T p'.2 =
      ∑ x, b p'.2 x ^ (2 * q) / T p'.2 * ((branchData' H0 N E γ ν p').mass x ^ (1 - (q : ℝ)) *
        ‖colZ (branchData' H0 N E γ ν p') x₀ x‖ ^ (2 * q)) := fun p' => by
    rw [Warm.colY, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hgen : gen γ (fun p' => ((Warm.colY (branchData' H0 N E γ ν p') q
    (b p'.2) x₀ / T p'.2 : ℝ) : ℂ)) p =
      ((∑ x, ((b' x * T p.2 - b p.2 x ^ (2 * q) * T') / T p.2 ^ 2 *
        ((branchData' H0 N E γ ν p).mass x ^ (1 - (q : ℝ)) *
          ‖colZ (branchData' H0 N E γ ν p) x₀ x‖ ^ (2 * q)) +
        b p.2 x ^ (2 * q) / T p.2 * L x) : ℝ) : ℂ) := by
    simp only [hFeq]
    exact hs.2
  rw [hgen, Complex.ofReal_re, Finset.sum_add_distrib]
  set d := branchData' H0 N E γ ν p with hd
  obtain ⟨eY, eI, hY0, hYL, hI0, hIL⟩ := col_YI d hm hc hq hb0 hT x₀ hYI
  have hq1 : 1 ≤ q := by rcases hq with rfl | rfl <;> norm_num
  have hH : ∀ x, 0 ≤ d.mass x ^ (1 - (q : ℝ)) * ‖colZ d x₀ x‖ ^ (2 * q) := fun x =>
    mul_nonneg (Real.rpow_nonneg (hc x).le _) (pow_nonneg (norm_nonneg _) _)
  have hP1 := col_wpart (T' := T') hT hH hbμ
  rw [← hFeq p, ← hd] at hP1
  have hw0 : ∀ x, 0 ≤ b p.2 x ^ (2 * q) / T p.2 := fun x =>
    div_nonneg (pow_nonneg (hb0 x) _) hT.le
  have hP2 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hLb x) (hw0 x)
  rw [Finset.sum_congr rfl fun x _ => (mul_assoc _ _ _).symm] at hP2
  -- the column split `ξ = Z − u`
  have hS2 : ∀ x, ∑ j, ‖(d.C *ᵥ fun y => d.ξ j y * colZ d x₀ y) x‖ ^ 2 ≤
      (∑ j, ‖(d.C *ᵥ fun y => d.Zdir j y * colZ d x₀ y) x‖ ^ 2) +
      2 * (Real.sqrt (∑ j, ‖(d.C *ᵥ fun y => d.Zdir j y * colZ d x₀ y) x‖ ^ 2) *
        Real.sqrt (∑ j, ‖(d.C *ᵥ fun y => d.u j y * colZ d x₀ y) x‖ ^ 2)) +
      ∑ j, ‖(d.C *ᵥ fun y => d.u j y * colZ d x₀ y) x‖ ^ 2 := fun x => by
    have e : ∀ j, (d.C *ᵥ fun y => d.ξ j y * colZ d x₀ y) x =
        (d.C *ᵥ fun y => d.Zdir j y * colZ d x₀ y) x -
          (d.C *ᵥ fun y => d.u j y * colZ d x₀ y) x := fun j => by
      rw [col_xi d hdet j]
      simp only [mulVec, dotProduct, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
    simp only [e]
    exact col_S2_bound _ _
  -- Hölder bounds
  have hq0 : 0 < q := hq1
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hK0 : ∀ x, 0 ≤ ‖colZ d x₀ x‖ ^ 2 := fun x => sq_nonneg _
  have hL1 : (1 : ℝ) ≤ 1 + |KT| := by linarith [abs_nonneg KT]
  have hV := col_holder1 hq hT hc hb0 hK0 (fun x => (d.C *ᵥ (d.Vc *ᵥ colZ d x₀)) x)
  rw [← eY] at hV
  obtain ⟨hEV0, -⟩ := col_wn_pow hq0 hT d.mass (fun x => (hc x).le)
    (fun x => (b p.2 x : ℂ) * (d.C *ᵥ (d.Vc *ᵥ colZ d x₀)) x)
  have hV' := hV.trans (mul_le_mul_of_nonneg_right (col_rpow_le hY0 hYL hL1
    (by rw [sub_nonneg, div_le_one (by positivity)]; linarith) (by
      have : 0 ≤ 1 / (2 * (q : ℝ)) := by positivity
      linarith)) hEV0)
  have hWj := fun j => col_holder2 hq hT hc hb0 hK0
    (fun x => (d.C *ᵥ fun y => d.u j y * colZ d x₀ y) x)
  simp only [← eY] at hWj
  have hrq : (Warm.colY d q (b p.2) x₀ / T p.2) ^ (1 - 1 / (q : ℝ)) ≤ 1 + |KT| :=
    col_rpow_le hY0 hYL hL1 (by rw [sub_nonneg, div_le_one (by positivity)]; exact hqr)
      (by have : 0 ≤ 1 / (q : ℝ) := by positivity
          linarith)
  have hW : ∑ x, b p.2 x ^ (2 * q) / T p.2 * (d.mass x ^ (1 - (q : ℝ)) *
      (‖colZ d x₀ x‖ ^ 2) ^ (q - 1)) *
        ∑ j, ‖(d.C *ᵥ fun y => d.u j y * colZ d x₀ y) x‖ ^ 2 ≤
      (1 + |KT|) * (T p.2 ^ (-(1 / (2 * (q : ℝ)))) * Real.sqrt (∑ j, wNorm (2 * q) d.mass
        (fun x => (b p.2 x : ℂ) * (d.C *ᵥ fun y => d.u j y * colZ d x₀ y) x) ^ 2)) ^ 2 := by
    have hW0 : 0 ≤ ∑ j, wNorm (2 * q) d.mass (fun x => (b p.2 x : ℂ) *
        (d.C *ᵥ fun y => d.u j y * colZ d x₀ y) x) ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    rw [mul_pow, Real.sq_sqrt hW0, Finset.mul_sum, Finset.mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => (hWj j).trans ?_
    rw [← mul_pow]
    exact mul_le_mul_of_nonneg_right hrq (sq_nonneg _)
  have hEW0 : 0 ≤ T p.2 ^ (-(1 / (2 * (q : ℝ)))) * Real.sqrt (∑ j, wNorm (2 * q) d.mass
      (fun x => (b p.2 x : ℂ) * (d.C *ᵥ fun y => d.u j y * colZ d x₀ y) x) ^ 2) :=
    mul_nonneg (Real.rpow_nonneg hT.le _) (Real.sqrt_nonneg _)
  have hQ : 0 ≤ (q : ℝ) * (2 * q - 1) ∧ (q : ℝ) * (2 * q - 1) ≤ 6 ∧ 0 ≤ 2 * (q : ℝ) ∧
      2 * (q : ℝ) ≤ 4 := by
    rcases hq with rfl | rfl <;> norm_num
  have hY : ∑ x, b p.2 x ^ (2 * q) / T p.2 * (d.mass x ^ (1 - (q : ℝ)) *
      (‖colZ d x₀ x‖ ^ 2) ^ (q - 1)) * ‖colZ d x₀ x‖ ^ 2 =
      Warm.colY d q (b p.2) x₀ / T p.2 := by
    rw [eY]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← pow_sub_one_mul hq0.ne' (‖colZ d x₀ x‖ ^ 2)]
    ring
  have hω : ∀ x, 0 ≤ b p.2 x ^ (2 * q) / T p.2 * (d.mass x ^ (1 - (q : ℝ)) *
      (‖colZ d x₀ x‖ ^ 2) ^ (q - 1)) := fun x =>
    mul_nonneg (hw0 x) (mul_nonneg (Real.rpow_nonneg (hc x).le _) (pow_nonneg (hK0 x) _))
  have hAs := col_assemble hω hK0 (fun x => Finset.sum_nonneg fun j _ => sq_nonneg _)
    (fun x => Finset.sum_nonneg fun j _ => sq_nonneg _) hS2 hL1 (hY.le.trans hYL)
    (eI ▸ hIL) hW hV' hEV0 hEW0 hQ.1 hQ.2.1 hQ.2.2.1 hQ.2.2.2
    ((Finset.sum_nonneg fun j _ => sq_nonneg _).trans (hA x₀))
    (mul_nonneg (mul_nonneg hC.le (by linarith)) hs0) hC hs0 hs1 hℓ hηs le_rfl hηs'
  rw [hY] at hAs
  rw [← eI] at hAs
  have hE : colE d q (b p.2) x₀ (T p.2) =
      T p.2 ^ (-(1 / (2 * (q : ℝ)))) * wNorm (2 * q) d.mass
        (fun x => (b p.2 x : ℂ) * (d.C *ᵥ (d.Vc *ᵥ colZ d x₀)) x) +
      T p.2 ^ (-(1 / (2 * (q : ℝ)))) * Real.sqrt (∑ j, wNorm (2 * q) d.mass
        (fun x => (b p.2 x : ℂ) * (d.C *ᵥ fun y => d.u j y * colZ d x₀ y) x) ^ 2) := by
    rw [colE, mul_add]
  rw [hE]
  have hdiv : (q : ℝ) * (2 * q - 1) * colI d q (b p.2) x₀ / T p.2 =
      (q : ℝ) * (2 * q - 1) * (colI d q (b p.2) x₀ / T p.2) := by ring
  rw [hdiv]
  linarith

/-- (8.4), noise inequality, on a branch. -/
private theorem col_noise (hRS : RealSym H0) {M KT C : ℝ} {q : ℕ} (hq : q = 1 ∨ q = 2) (hC : 0 < C)
    (hγ : 0 < γ) (hN : 0 < N) (hM : 1 < M) (hbr : IsBranch' H0 E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (hdet : IsUnit (1 - (branchData' H0 N E γ ν p).Qd).det)
    {b : ℝ → Site l → ℝ} {b' : Site l → ℝ} {T : ℝ → ℝ} {T' : ℝ} (x₀ : Site l)
    (hu : ∀ x, ∑ j, ‖(branchData' H0 N E γ ν p).u j x‖ ^ 2 ≤
      C * ((branchData' H0 N E γ ν p).J 0 / N))
    (hv : ∀ x, ‖(branchData' H0 N E γ ν p).v x‖ ≤
      C * (1 + Real.log M) * Real.sqrt ((branchData' H0 N E γ ν p).J 0 / N))
    (hJ : (branchData' H0 N E γ ν p).J 0 ≤ N) (hb0 : ∀ x, 0 ≤ b p.2 x)
    (hbd : ∀ x, HasDerivAt (fun s => b s x ^ (2 * q)) (b' x) p.2)
    (hT : 0 < T p.2) (hTd : HasDerivAt T T' p.2)
    (hYI : Warm.colY (branchData' H0 N E γ ν p) q (b p.2) x₀ +
        colI (branchData' H0 N E γ ν p) q (b p.2) x₀ ≤ KT * T p.2) :
    Real.sqrt (∑ j, ‖noiseCoef γ
        (fun p' => ((Warm.colY (branchData' H0 N E γ ν p') q (b p'.2) x₀ / T p'.2 : ℝ) : ℂ)) p
          j‖ ^ 2) ≤
      2 * q * (Warm.colY (branchData' H0 N E γ ν p) q (b p.2) x₀ / T p.2) ^
          (1 - 1 / (2 * (q : ℝ))) *
          colD (branchData' H0 N E γ ν p) q (b p.2) x₀ (T p.2) +
        100 * (C + 1) * (1 + |KT|) ^ 2 * Real.sqrt ((branchData' H0 N E γ ν p).J 0 / N) := by
  obtain ⟨hm, hβ, hy, -, -, -⟩ := col_data hRS hγ hN hbr hp hdet
  have hc : ∀ x, 0 < (branchData' H0 N E γ ν p).mass x := fun x => by
    have := hy x
    simp only [RespData.mass, RespData.h]
    positivity
  obtain ⟨hs0, hs1, hℓ, hA, hvθ, hηs, hηs'⟩ := col_prep _ hC hN hM x₀ hu hv hJ
  choose L hRG hLb using fun x =>
    col_hresp hRS hγ hN hbr hp hdet x₀ x q hq (hA x) (hA x₀) (hvθ x) (hvθ x₀)
  have hw : ∀ x, HasDerivAt (fun s => b s x ^ (2 * q) / T s)
      ((b' x * T p.2 - b p.2 x ^ (2 * q) * T') / T p.2 ^ 2) p.2 := fun x =>
    (hbd x).div hTd hT.ne'
  have hs := col_wsum hRG hw
  have hFeq : ∀ p' : (Site l → ℝ) × ℝ,
      Warm.colY (branchData' H0 N E γ ν p') q (b p'.2) x₀ / T p'.2 =
      ∑ x, b p'.2 x ^ (2 * q) / T p'.2 * ((branchData' H0 N E γ ν p').mass x ^ (1 - (q : ℝ)) *
        ‖colZ (branchData' H0 N E γ ν p') x₀ x‖ ^ (2 * q)) := fun p' => by
    rw [Warm.colY, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hn : ∀ j, noiseCoef γ
      (fun p' => ((Warm.colY (branchData' H0 N E γ ν p') q (b p'.2) x₀ / T p'.2 : ℝ) : ℂ)) p j =
      (((∑ x, b p.2 x ^ (2 * q) / T p.2 *
        ((branchData' H0 N E γ ν p).mass x ^ (1 - (q : ℝ)) *
          (‖colZ (branchData' H0 N E γ ν p) x₀ x‖ ^ 2) ^ (q - 1) *
        (-2 * q * ((starRingEnd ℂ) (colZ (branchData' H0 N E γ ν p) x₀ x) *
          ((branchData' H0 N E γ ν p).C *ᵥ fun y => (branchData' H0 N E γ ν p).ξ j y *
            colZ (branchData' H0 N E γ ν p) x₀ y) x).re +
          ‖colZ (branchData' H0 N E γ ν p) x₀ x‖ ^ 2 *
            (q * (((branchData' H0 N E γ ν p).u j x).im - ((branchData' H0 N E γ ν p).u j x₀).im) +
              2 * (1 - (q : ℝ)) * ((branchData' H0 N E γ ν p).u j x).im)))) : ℝ) : ℂ) :=
      fun j => by
    simp only [hFeq]
    exact hs.1 j
  simp only [hn, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  set d := branchData' H0 N E γ ν p with hd
  obtain ⟨eY, -, hY0, hYL, -, -⟩ := col_YI d hm hc hq hb0 hT x₀ hYI
  have hq0 : 0 < q := by rcases hq with rfl | rfl <;> norm_num
  have hK0 : ∀ x, 0 ≤ ‖colZ d x₀ x‖ ^ 2 := fun x => sq_nonneg _
  have hL1 : (1 : ℝ) ≤ 1 + |KT| := by linarith [abs_nonneg KT]
  have hη0 : 0 ≤ C * (d.J 0 / N) := (Finset.sum_nonneg fun j _ => sq_nonneg _).trans (hA x₀)
  have hY : ∑ x, b p.2 x ^ (2 * q) / T p.2 * (d.mass x ^ (1 - (q : ℝ)) *
      (‖colZ d x₀ x‖ ^ 2) ^ (q - 1)) * ‖colZ d x₀ x‖ ^ 2 =
      Warm.colY d q (b p.2) x₀ / T p.2 := by
    rw [eY]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← pow_sub_one_mul hq0.ne' (‖colZ d x₀ x‖ ^ 2)]
    ring
  have hω : ∀ x, 0 ≤ b p.2 x ^ (2 * q) / T p.2 * (d.mass x ^ (1 - (q : ℝ)) *
      (‖colZ d x₀ x‖ ^ 2) ^ (q - 1)) := fun x =>
    mul_nonneg (div_nonneg (pow_nonneg (hb0 x) _) hT.le)
      (mul_nonneg (Real.rpow_nonneg (hc x).le _) (pow_nonneg (hK0 x) _))
  have hκ : ∀ x, ∑ j, ((q : ℝ) * ((d.u j x).im - (d.u j x₀).im) +
      2 * (1 - (q : ℝ)) * (d.u j x).im) ^ 2 ≤ 4 * (C * (d.J 0 / N)) := fun x => by
    obtain ⟨-, -, hAmB, -⟩ := col_AB_bounds (hA x) (hA x₀)
    rcases hq with rfl | rfl
    · simp only [Nat.cast_one, one_mul, sub_self, mul_zero, zero_mul, add_zero]
      exact hAmB
    · have e : ∑ j, (((2 : ℕ) : ℝ) * ((d.u j x).im - (d.u j x₀).im) +
          2 * (1 - ((2 : ℕ) : ℝ)) * (d.u j x).im) ^ 2 = 4 * ∑ j, (d.u j x₀).im ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        ring
      rw [e]
      linarith [hA x₀]
  have hYr0 : 0 ≤ (Warm.colY d q (b p.2) x₀ / T p.2) ^ (1 - 1 / (2 * (q : ℝ))) :=
    Real.rpow_nonneg hY0 _
  have hD0 : 0 ≤ colD d q (b p.2) x₀ (T p.2) :=
    mul_nonneg (Real.rpow_nonneg hT.le _) (Real.iSup_nonneg fun θ =>
      Real.rpow_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg
        (Real.rpow_nonneg (hc x).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _)
  have hbdd := col_bdd d hc hq0 (b p.2) x₀
  have key : Real.sqrt (∑ j, (∑ x, b p.2 x ^ (2 * q) / T p.2 *
      (d.mass x ^ (1 - (q : ℝ)) * (‖colZ d x₀ x‖ ^ 2) ^ (q - 1) *
        (-2 * q * ((starRingEnd ℂ) (colZ d x₀ x) *
          (d.C *ᵥ fun y => d.ξ j y * colZ d x₀ y) x).re +
          ‖colZ d x₀ x‖ ^ 2 * (q * ((d.u j x).im - (d.u j x₀).im) +
            2 * (1 - (q : ℝ)) * (d.u j x).im)))) ^ 2) ≤
      2 * q * (Warm.colY d q (b p.2) x₀ / T p.2) ^ (1 - 1 / (2 * (q : ℝ))) *
        colD d q (b p.2) x₀ (T p.2) +
      2 * Real.sqrt (C * (d.J 0 / N)) * (Warm.colY d q (b p.2) x₀ / T p.2) := by
    refine col_norm_sup (by positivity) fun θ hθ => ?_
    rw [col_noise_lin θ (fun x => b p.2 x ^ (2 * q) / T p.2)
      (fun x => d.mass x ^ (1 - (q : ℝ)) * (‖colZ d x₀ x‖ ^ 2) ^ (q - 1))
      (fun x => ‖colZ d x₀ x‖ ^ 2)
      (fun j x => ((starRingEnd ℂ) (colZ d x₀ x) * (d.C *ᵥ fun y => d.ξ j y * colZ d x₀ y) x).re)
      (fun j x => (q : ℝ) * ((d.u j x).im - (d.u j x₀).im) + 2 * (1 - (q : ℝ)) * (d.u j x).im)]
    simp only [col_theta_R]
    have hpt : ∀ x, -2 * q * ((starRingEnd ℂ) (colZ d x₀ x) * (d.C *ᵥ fun y =>
        (∑ j, (θ j : ℂ) * d.ξ j y) * colZ d x₀ y) x).re + ‖colZ d x₀ x‖ ^ 2 *
        ∑ j, θ j * ((q : ℝ) * ((d.u j x).im - (d.u j x₀).im) + 2 * (1 - (q : ℝ)) * (d.u j x).im) ≤
        2 * q * (Real.sqrt (‖colZ d x₀ x‖ ^ 2) * ‖(d.C *ᵥ fun y =>
          (∑ j, (θ j : ℂ) * d.ξ j y) * colZ d x₀ y) x‖) +
        ‖colZ d x₀ x‖ ^ 2 * (2 * Real.sqrt (C * (d.J 0 / N))) := fun x => by
      have h1 : -((starRingEnd ℂ) (colZ d x₀ x) * (d.C *ᵥ fun y =>
          (∑ j, (θ j : ℂ) * d.ξ j y) * colZ d x₀ y) x).re ≤
          Real.sqrt (‖colZ d x₀ x‖ ^ 2) * ‖(d.C *ᵥ fun y =>
            (∑ j, (θ j : ℂ) * d.ξ j y) * colZ d x₀ y) x‖ := by
        rw [Real.sqrt_sq (norm_nonneg _), ← Complex.norm_conj (colZ d x₀ x), ← norm_mul]
        exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      have h2 : ∑ j, θ j * ((q : ℝ) * ((d.u j x).im - (d.u j x₀).im) +
          2 * (1 - (q : ℝ)) * (d.u j x).im) ≤ 2 * Real.sqrt (C * (d.J 0 / N)) := by
        refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
        rw [hθ, Real.sqrt_one, one_mul]
        calc Real.sqrt (∑ j, ((q : ℝ) * ((d.u j x).im - (d.u j x₀).im) +
              2 * (1 - (q : ℝ)) * (d.u j x).im) ^ 2)
            ≤ Real.sqrt (4 * (C * (d.J 0 / N))) := Real.sqrt_le_sqrt (hκ x)
          _ = 2 * Real.sqrt (C * (d.J 0 / N)) := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
      have hq2 : (0 : ℝ) ≤ 2 * q := by positivity
      have h3 := mul_le_mul_of_nonneg_left h1 hq2
      have h4 := mul_le_mul_of_nonneg_left h2 (hK0 x)
      linarith
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hpt x) (hω x)
    refine hsum.trans ?_
    have e : ∑ x, b p.2 x ^ (2 * q) / T p.2 * (d.mass x ^ (1 - (q : ℝ)) *
        (‖colZ d x₀ x‖ ^ 2) ^ (q - 1)) *
        (2 * q * (Real.sqrt (‖colZ d x₀ x‖ ^ 2) * ‖(d.C *ᵥ fun y =>
          (∑ j, (θ j : ℂ) * d.ξ j y) * colZ d x₀ y) x‖) +
        ‖colZ d x₀ x‖ ^ 2 * (2 * Real.sqrt (C * (d.J 0 / N)))) =
        2 * q * (∑ x, b p.2 x ^ (2 * q) / T p.2 * (d.mass x ^ (1 - (q : ℝ)) *
          (‖colZ d x₀ x‖ ^ 2) ^ (q - 1)) * (Real.sqrt (‖colZ d x₀ x‖ ^ 2) *
            ‖(d.C *ᵥ fun y => (∑ j, (θ j : ℂ) * d.ξ j y) * colZ d x₀ y) x‖)) +
        2 * Real.sqrt (C * (d.J 0 / N)) * ∑ x, b p.2 x ^ (2 * q) / T p.2 *
          (d.mass x ^ (1 - (q : ℝ)) * (‖colZ d x₀ x‖ ^ 2) ^ (q - 1)) * ‖colZ d x₀ x‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e, hY]
    have hH := col_holder1 hq hT hc hb0 hK0
      (fun x => (d.C *ᵥ fun y => (∑ j, (θ j : ℂ) * d.ξ j y) * colZ d x₀ y) x)
    rw [← eY] at hH
    have hND : T p.2 ^ (-(1 / (2 * (q : ℝ)))) * wNorm (2 * q) d.mass (fun x => (b p.2 x : ℂ) *
        (d.C *ᵥ fun y => (∑ j, (θ j : ℂ) * d.ξ j y) * colZ d x₀ y) x) ≤
        colD d q (b p.2) x₀ (T p.2) :=
      mul_le_mul_of_nonneg_left (le_ciSup hbdd ⟨θ, hθ⟩) (Real.rpow_nonneg hT.le _)
    have h5 := hH.trans (mul_le_mul_of_nonneg_left hND hYr0)
    have hq2 : (0 : ℝ) ≤ 2 * q := by positivity
    have h6 := mul_le_mul_of_nonneg_left h5 hq2
    linarith
  have hfin : 2 * Real.sqrt (C * (d.J 0 / N)) * (Warm.colY d q (b p.2) x₀ / T p.2) ≤
      100 * (C + 1) * (1 + |KT|) ^ 2 * Real.sqrt (d.J 0 / N) := by
    have h1 : Real.sqrt (C * (d.J 0 / N)) * (Warm.colY d q (b p.2) x₀ / T p.2) ≤
        (C + 1) * Real.sqrt (d.J 0 / N) * (1 + |KT|) :=
      mul_le_mul hηs hYL hY0 (by positivity)
    have h2 : (1 + |KT|) ≤ (1 + |KT|) ^ 2 := by nlinarith
    have h3 : (C + 1) * Real.sqrt (d.J 0 / N) * (1 + |KT|) ≤
        (C + 1) * Real.sqrt (d.J 0 / N) * (1 + |KT|) ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : 0 ≤ (C + 1) * Real.sqrt (d.J 0 / N) * (1 + |KT|) ^ 2 := by positivity
    nlinarith
  linarith

end Branch

end Aux

/-- (8.4) for the base `H₀`: the drift and noise bounds of the column quantity `Y/T` along a
branch of positive roots for `H₀ + diag Z`, `H₀` real symmetric, with the constant of
`warm_column`, independent of `H₀`. -/
theorem base_column (C₀ a KT : ℝ) (q : ℕ) (hq : q = 1 ∨ q = 2) (hC₀ : 1 ≤ C₀) (ha : 0 < a) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (N E γ M μ T' : ℝ)
      (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ))
      (p : (Site l → ℝ) × ℝ) (b : ℝ → Site l → ℝ) (b' : Site l → ℝ) (T : ℝ → ℝ) (x₀ : Site l),
      RealSym H0 → 0 < γ → 0 < N → 1 < M → IsBranch' H0 E γ ν U → p ∈ U →
      InvBound (branchData' H0 N E γ ν p) C₀ → PolySize (branchData' H0 N E γ ν p) M a →
      (branchData' H0 N E γ ν p).J 0 ≤ N → (∀ x, 0 ≤ b p.2 x) →
          (∀ x, HasDerivAt (fun s => b s x ^ (2 * q)) (b' x) p.2) →
      (∀ x, b' x ≤ -μ * b p.2 x ^ (2 * q)) → 0 < T p.2 → HasDerivAt T T' p.2 →
      Warm.colY (branchData' H0 N E γ ν p) q (b p.2) x₀ +
        colI (branchData' H0 N E γ ν p) q (b p.2) x₀ ≤
        KT * T p.2 →
      (gen γ (fun p' => ((Warm.colY (branchData' H0 N E γ ν p') q (b p'.2) x₀ / T p'.2 : ℝ) : ℂ))
        p).re ≤
          -(1 + μ + T' / T p.2) * (Warm.colY (branchData' H0 N E γ ν p) q (b p.2) x₀ / T p.2) +
            q * (2 * q - 1) * colI (branchData' H0 N E γ ν p) q (b p.2) x₀ / T p.2 +
            Cst * (colE (branchData' H0 N E γ ν p) q (b p.2) x₀ (T p.2) +
              colE (branchData' H0 N E γ ν p) q (b p.2) x₀ (T p.2) ^ 2 +
              (1 + Real.log M) * Real.sqrt ((branchData' H0 N E γ ν p).J 0 / N)) ∧
        Real.sqrt (∑ j, ‖noiseCoef γ
          (fun p' => ((Warm.colY (branchData' H0 N E γ ν p') q (b p'.2) x₀ / T p'.2 : ℝ) : ℂ)) p
            j‖ ^
            2) ≤
          2 * q * (Warm.colY (branchData' H0 N E γ ν p) q (b p.2) x₀ / T p.2) ^ (1 - 1 / (2 *
            (q : ℝ))) *
              colD (branchData' H0 N E γ ν p) q (b p.2) x₀ (T p.2) +
            Cst * Real.sqrt ((branchData' H0 N E γ ν p).J 0 / N) := by
  obtain ⟨C, hC, hinv⟩ := warm_inverse C₀ a hC₀ ha
  refine ⟨100 * (C + 1) * (1 + |KT|) ^ 2, by positivity, ?_⟩
  intro l _ H0 N E γ M μ T' ν U p b b' T x₀ hRS hγ hN hM hbr hp hIB hPS hJ hb0 hbd hbμ hT hTd hYI
  obtain ⟨hu, -, -, -, -, hv, -⟩ := hinv l (respHam' H0 p.1) E M (branchData' H0 N E γ ν p)
    (col_herm hRS p.1) (col_real hRS p.1) (mul_pos hγ (Real.exp_pos _)) hN hM (hbr.2.2 p hp) rfl
    hIB hPS
  exact ⟨col_drift hRS hq hC hγ hN hM hbr hp hIB.1 x₀ hu hv hJ hb0 hbd hbμ hT hTd hYI,
    col_noise hRS hq hC hγ hN hM hbr hp hIB.1 x₀ hu hv hJ hb0 hbd hT hTd hYI⟩

end Anderson2D.Stage
