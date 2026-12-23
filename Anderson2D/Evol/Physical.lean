module

public import Anderson2D.Evol.ColumnsTwo
public import Anderson2D.Evol.Response

/-!
# The physical drift of the field resolvent along a branch

The noise and drift identities (13.21) of `G̃` along a branch without gap.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

open Filter Topology

/-- `g` has derivative `d₁` at `0`, and its derivative near `0` has derivative `d₂` at `0`. -/
local macro "Jet2 " g:term:max ppSpace d₁:term:max ppSpace d₂:term:max : term =>
  `(∃ g' : ℝ → _, (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt $g (g' t) t) ∧ g' 0 = $d₁ ∧
    HasDerivAt g' $d₂ 0)

/-! ### Jets along a line -/

section Jet

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]

/-- The two derivatives of a jet are the first and second derivatives at `0`. -/
private theorem ph_jet_deriv {g : ℝ → 𝕂} {d₁ d₂ : 𝕂} (h : Jet2 g d₁ d₂) :
    deriv g 0 = d₁ ∧ deriv (deriv g) 0 = d₂ := by
  obtain ⟨g', hev, h0, h2⟩ := h
  have he : deriv g =ᶠ[𝓝 0] g' := hev.mono fun t ht => ht.deriv
  refine ⟨by rw [he.eq_of_nhds, h0], ?_⟩
  rw [he.deriv_eq]
  exact h2.deriv

/-- A jet determines its two derivatives. -/
private theorem ph_jet_unique {g : ℝ → 𝕂} {d₁ d₂ e₁ e₂ : 𝕂} (h : Jet2 g d₁ d₂)
    (h' : Jet2 g e₁ e₂) : d₁ = e₁ ∧ d₂ = e₂ := by
  obtain ⟨a1, a2⟩ := ph_jet_deriv h
  obtain ⟨b1, b2⟩ := ph_jet_deriv h'
  exact ⟨a1.symm.trans b1, a2.symm.trans b2⟩

/-- Jets of functions that agree near `0` agree. -/
private theorem ph_jet_congr {g h : ℝ → 𝕂} {d₁ d₂ : 𝕂} (hj : Jet2 g d₁ d₂)
    (he : g =ᶠ[𝓝 0] h) : Jet2 h d₁ d₂ := by
  obtain ⟨g', hev, h0, h2⟩ := hj
  refine ⟨g', ?_, h0, h2⟩
  filter_upwards [hev, he.eventuallyEq_nhds] with t ht hte
  exact ht.congr_of_eventuallyEq hte.symm

/-- Along a line, a `C²` function has the jet given by its first two directional derivatives. -/
private theorem ph_jet_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → 𝕂}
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

/-! ### The resolvent along a curve -/

section Inverse

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `d(A + diag w)⁻¹ = −(A + diag w)⁻¹ (diag w') (A + diag w)⁻¹` entrywise along a curve `w`. -/
private theorem ph_inv_hasDerivAt (A : Matrix (Site l) (Site l) ℂ) {w : ℝ → Site l → ℂ}
    {w' : Site l → ℂ} {t : ℝ} (hw : ∀ x, HasDerivAt (fun t => w t x) (w' x) t)
    (hdet : IsUnit (A + diagonal (w t)).det) (a b : Site l) :
    HasDerivAt (fun t => (A + diagonal (w t))⁻¹ a b)
      (-((A + diagonal (w t))⁻¹ * diagonal w' * (A + diagonal (w t))⁻¹) a b) t := by
  set D : (Site l → ℂ) →L[ℝ] Matrix (Site l) (Site l) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Site l) ℝ ℂ)
  have hw' : HasDerivAt w w' t := hasDerivAt_pi.2 hw
  have hK : HasDerivAt (fun t => A + D (w t)) (D w') t :=
    (D.hasFDerivAt.comp_hasDerivAt t hw').const_add A
  have hU : IsUnit (A + diagonal (w t)) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  have hinv := hasFDerivAt_ringInverse (𝕜 := ℝ) hU.unit
  have hui : ((hU.unit⁻¹ : (Matrix (Site l) (Site l) ℂ)ˣ) : Matrix (Site l) (Site l) ℂ) =
      (A + diagonal (w t))⁻¹ := by
    rw [← Ring.inverse_unit, hU.unit_spec, nonsing_inv_eq_ringInverse]
  rw [hU.unit_spec, hui] at hinv
  have hc :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)).hasFDerivAt.comp_hasDerivAt
      t (hinv.comp_hasDerivAt t hK)
  have hfun : (fun t => (A + diagonal (w t))⁻¹ a b) =
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)) ∘
        (Ring.inverse ∘ fun t => A + D (w t)) := by
    funext s
    simp [D, nonsing_inv_eq_ringInverse]
  rw [hfun]
  convert hc using 1
  simp [D]
  rfl

end Inverse

/-- The pencil of a state is the hopping part plus a diagonal. -/
private theorem ph_pencil (Z : Site l → ℝ) (E β : ℝ) (ν : Site l → ℂ) :
    fieldPencil (respHam Z) E β ν = (hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((Z x : ℝ) : ℂ) - (β : ℂ) * ν x) := by
  ext x z
  by_cases h : x = z
  · subst h
    simp [fieldPencil, respHam]
    ring
  · simp [fieldPencil, respHam, h, one_apply_ne h]

/-- The resolvent of a branch at `p` through the pencil. -/
private theorem ph_G (E γ : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p : (Site l → ℝ) × ℝ) :
    (branchData (1 / γ) E γ ν p).G = ((hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((p.1 x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * ν p x))⁻¹ := by
  change (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ = _
  rw [ph_pencil]

/-- On a branch the pencil is invertible. -/
private theorem ph_det {E γ : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) :
    IsUnit ((hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((p.1 x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * ν p x)).det := by
  have := (hν.2.2 p hp).1
  rwa [ph_pencil] at this

/-- On a branch the root is the diagonal of the resolvent. -/
private theorem ph_diag {E γ : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (x : Site l) : ν p x = (branchData (1 / γ) E γ ν p).G x x :=
  (hν.2.2 p hp).2.1 x

/-- The entries of a branch are `C²` at a state of `U`. -/
private theorem ph_smooth {E γ : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (x : Site l) : ContDiffAt ℝ 2 (fun p' => ν p' x) p :=
  (contDiffAt_pi.1 (hν.2.1.contDiffAt (hν.1.mem_nhds hp)) x).of_le (by norm_num)

/-- The frozen data of a branch at `p`: `β > 0`, `y > 0`, `G` symmetric, `G_aa = ν_a`. -/
private theorem ph_data {E γ : ℝ} (hγ : 0 < γ) {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) :
    0 < (branchData (1 / γ) E γ ν p).β ∧ (∀ a, 0 < (branchData (1 / γ) E γ ν p).y a) ∧
      (∀ a b, (branchData (1 / γ) E γ ν p).G b a = (branchData (1 / γ) E γ ν p).G a b) ∧
      (∀ a, (branchData (1 / γ) E γ ν p).G a a = (branchData (1 / γ) E γ ν p).ν a) := by
  have hroot := hν.2.2 p hp
  exact ⟨mul_pos hγ (Real.exp_pos _), hroot.2.2,
    fun a b => root_resolvent_symm (gen_herm p.1) (gen_real p.1) hroot.1 a b,
    fun a => (hroot.2.1 a).symm⟩

/-- A smooth function of the state is smooth in `Z` at fixed `s`. -/
private theorem ph_slice {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- Entry of a product through a diagonal. -/
private theorem ph_mdm_apply (M N : Matrix (Site l) (Site l) ℂ) (w : Site l → ℂ) (a b : Site l) :
    (M * diagonal w * N) a b = ∑ x, M a x * w x * N x b := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

/-- The second derivative of `G` along a curve, from the product rule. -/
private theorem ph_second (G : Matrix (Site l) (Site l) ℂ) (W V : Site l → ℂ) (a b : Site l) :
    -∑ i, (((-∑ x, G a x * W x * G x i) * W i + G a i * -V i) * G i b +
        G a i * W i * -∑ x, G i x * W x * G x b) =
      2 * (∑ x, ∑ y, G a x * W x * G x y * W y * G y b) + ∑ x, G a x * V x * G x b := by
  have h1 : ∑ i, (∑ x, G a x * W x * G x i) * W i * G i b =
      ∑ x, ∑ y, G a x * W x * G x y * W y * G y b := by
    simp only [Finset.sum_mul]
    exact Finset.sum_comm
  have h2 : ∑ i, G a i * W i * (∑ x, G i x * W x * G x b) =
      ∑ x, ∑ y, G a x * W x * G x y * W y * G y b := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
  rw [two_mul]
  nth_rewrite 1 [← h1]
  rw [← h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Along the direction `Z_j`, the jet of the resolvent from the jet of the root field. -/
private theorem ph_jet_G {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) (hp : p ∈ U) (j : Site l)
    {n₁ n₂ : Site l → ℂ}
    (hn : ∀ x, Jet2 (fun t : ℝ => ν (p.1 + t • Pi.single j (1 : ℝ), p.2) x) (n₁ x)
      (n₂ x)) (a b : Site l) :
    Jet2 (fun t : ℝ => (branchData (1 / γ) E γ ν (p.1 + t • Pi.single j (1 : ℝ), p.2)).G a b)
      (-∑ x, (branchData (1 / γ) E γ ν p).G a x *
        (((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) *
          (branchData (1 / γ) E γ ν p).G x b)
      (2 * (∑ x, ∑ y, (branchData (1 / γ) E γ ν p).G a x *
          (((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) *
          (branchData (1 / γ) E γ ν p).G x y *
          (((Pi.single j (1 : ℝ) : Site l → ℝ) y : ℂ) - (remVar γ p.2 : ℂ) * n₁ y) *
          (branchData (1 / γ) E γ ν p).G y b) +
        ∑ x, (branchData (1 / γ) E γ ν p).G a x * ((remVar γ p.2 : ℂ) * n₂ x) *
          (branchData (1 / γ) E γ ν p).G x b) := by
  set β := remVar γ p.2 with hβdef
  set e : Site l → ℝ := Pi.single j 1 with he
  set c : ℝ → (Site l → ℝ) × ℝ := fun t => (p.1 + t • e, p.2) with hc
  set G := (branchData (1 / γ) E γ ν p).G with hGdef
  set W : Site l → ℂ := fun x => ((e x : ℝ) : ℂ) - (β : ℂ) * n₁ x with hW
  choose g' hev h0 h2 using hn
  have hc0 : c 0 = p := by simp [c]
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ U := by
    have hcc : ContinuousAt c 0 := by fun_prop
    have ht : Tendsto c (𝓝 0) (𝓝 p) := by
      have := hcc.tendsto
      rwa [hc0] at this
    exact ht.eventually (hν.1.mem_nhds hp)
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, HasDerivAt (fun t => ν (c t) x) (g' x t) t :=
    eventually_all.2 hev
  set A := hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) with hA
  set w : ℝ → Site l → ℂ := fun t x => (((c t).1 x : ℝ) : ℂ) - (β : ℂ) * ν (c t) x
    with hw
  have hGw : ∀ t, (branchData (1 / γ) E γ ν (c t)).G = (A + diagonal (w t))⁻¹ := fun t =>
    ph_G E γ ν (c t)
  set Wt : ℝ → Site l → ℂ := fun t x => ((e x : ℝ) : ℂ) - (β : ℂ) * g' x t with hWt
  have hGd : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a b, HasDerivAt (fun t => (branchData (1 / γ) E γ ν (c t)).G a b)
      (-∑ x, (branchData (1 / γ) E γ ν (c t)).G a x * Wt t x *
        (branchData (1 / γ) E γ ν (c t)).G x b) t := by
    filter_upwards [hmem, hall] with t hm hd
    intro a b
    have hwd : ∀ x, HasDerivAt (fun t => w t x) (Wt t x) t := fun x => by
      have h1 : HasDerivAt (fun t : ℝ => p.1 x + t * e x) (e x) t := by
        simpa using ((hasDerivAt_id t).mul_const (e x)).const_add (p.1 x)
      have h1' : HasDerivAt (fun t : ℝ => (((c t).1 x : ℝ) : ℂ)) ((e x : ℝ) : ℂ) t := by
        simpa [c] using h1.ofReal_comp
      exact h1'.sub ((hd x).const_mul (β : ℂ))
    have hdet : IsUnit (A + diagonal (w t)).det := ph_det hν hm
    have := ph_inv_hasDerivAt A hwd hdet a b
    rw [ph_mdm_apply] at this
    simp only [hGw]
    exact this
  have hG0 : ∀ a b, HasDerivAt (fun t => (branchData (1 / γ) E γ ν (c t)).G a b)
      (-∑ x, G a x * W x * G x b) 0 := fun a b => by
    have := hGd.self_of_nhds a b
    simp only [hc0] at this
    convert this using 3 with x
    simp [hWt, hW, h0, hGdef]
  have hW0 : ∀ x, HasDerivAt (fun t => Wt t x) (-((β : ℂ) * n₂ x)) 0 := fun x => by
    have := ((h2 x).const_mul (β : ℂ)).const_sub ((e x : ℝ) : ℂ)
    simpa [hWt] using this
  refine ⟨fun t => -∑ x, (branchData (1 / γ) E γ ν (c t)).G a x * Wt t x *
      (branchData (1 / γ) E γ ν (c t)).G x b,
    hGd.mono fun t ht => ht a b, ?_, ?_⟩
  · simp [hc0, hWt, h0, G]
  · have hs := (HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      ((hG0 a x).mul (hW0 x)).mul (hG0 x b)).neg
    convert hs using 1
    have hWt0 : Wt 0 = W := funext fun i => by simp [hWt, hW, h0]
    simp only [hc0, Pi.mul_apply, hWt0, ← hGdef]
    exact (ph_second G W (fun x => (β : ℂ) * n₂ x) a b).symm

/-- Near `t = 0` the line `(Z + t e_j, s)` stays in `U`. -/
private theorem ph_line_mem {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) (hp : p ∈ U) (v : Site l → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (p.1 + t • v, p.2) ∈ U := by
  have hcc : ContinuousAt (fun t : ℝ => (p.1 + t • v, p.2)) 0 := by fun_prop
  have ht : Tendsto (fun t : ℝ => (p.1 + t • v, p.2)) (𝓝 0) (𝓝 p) := by
    have := hcc.tendsto
    simpa using this
  exact ht.eventually (hν.1.mem_nhds hp)

/-- Along `Z_j`, the first derivative of the root field solves the differentiated root
equation. -/
private theorem ph_Z_eq {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) (hp : p ∈ U) (j : Site l)
    {n₁ n₂ : Site l → ℂ}
    (hn : ∀ x, Jet2 (fun t : ℝ => ν (p.1 + t • Pi.single j (1 : ℝ), p.2) x) (n₁ x)
      (n₂ x)) :
    ∀ a, n₁ a = -∑ x, (branchData (1 / γ) E γ ν p).G a x *
      ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) *
        (branchData (1 / γ) E γ ν p).G x a := by
  intro a
  have hG := ph_jet_G hν hp j hn a a
  have he : (fun t : ℝ => (branchData (1 / γ) E γ ν (p.1 + t • Pi.single j (1 : ℝ), p.2)).G a a)
      =ᶠ[𝓝 0]
      fun t => ν (p.1 + t • Pi.single j (1 : ℝ), p.2) a :=
    (ph_line_mem hν hp _).mono fun t ht => (ph_diag hν ht a).symm
  exact (ph_jet_unique (ph_jet_congr hG he) (hn a)).1.symm

/-- Along `s`, the derivative of the resolvent. -/
private theorem ph_s_deriv {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) (hp : p ∈ U) {ns : Site l → ℂ}
    (hns : ∀ x, HasDerivAt (fun s => ν (p.1, s) x) (ns x) p.2) (a b : Site l) :
    HasDerivAt (fun s => (branchData (1 / γ) E γ ν (p.1, s)).G a b)
      (-∑ x, (branchData (1 / γ) E γ ν p).G a x * ((remVar γ p.2 : ℂ) * ν p x -
        (remVar γ p.2 : ℂ) * ns x) * (branchData (1 / γ) E γ ν p).G x b) p.2 := by
  set A := hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) with hA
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
  have hdet : IsUnit (A + diagonal (w p.2)).det := ph_det hν hp
  have := ph_inv_hasDerivAt A hwd hdet a b
  rw [ph_mdm_apply] at this
  have hfun : (fun s => (branchData (1 / γ) E γ ν (p.1, s)).G a b) =
      fun s => (A + diagonal (w s))⁻¹ a b :=
    funext fun s => by rw [ph_G]
  rw [hfun]
  convert this using 4
  all_goals rw [ph_G]

section InverseSmooth

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The entries of the resolvent are smooth at a state of `U`. -/
private theorem ph_G_smooth {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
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
  have hU : IsUnit (A + D (w p)) := by
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (ph_det hν hp)
  have hinv : ContDiffAt ℝ 2 Ring.inverse (A + D (w p)) := by
    have := contDiffAt_ringInverse ℝ (n := 2) hU.unit
    rwa [hU.unit_spec] at this
  have hc :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)).contDiff.contDiffAt.comp
      p (hinv.comp p hK)
  have hfun : (fun p' => (branchData (1 / γ) E γ ν p').G a b) =
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)) ∘
        (Ring.inverse ∘ fun p' => A + D (w p')) := by
    funext p'
    rw [Function.comp_apply, Function.comp_apply, ph_G]
    simp [D, w, A, nonsing_inv_eq_ringInverse]
  rw [hfun]
  exact hc

end InverseSmooth

/-- The jets of the root field along `Z_j`. -/
private theorem ph_jet_nu {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) (hp : p ∈ U) (j x : Site l) :
    Jet2 (fun t : ℝ => ν (p.1 + t • Pi.single j (1 : ℝ), p.2) x)
      (fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single j 1))
      (iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1 (fun _ => Pi.single j 1)) :=
  ph_jet_line (ph_slice (ph_smooth hν hp x)) _

/-- The derivative of the root field in `s`. -/
private theorem ph_hasDeriv_s {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) (hp : p ∈ U) (x : Site l) :
    HasDerivAt (fun s => ν (p.1, s) x)
      (deriv (fun s => ν (p.1, s) x) p.2) p.2 := by
  have h := (ph_smooth hν hp x).comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  exact (h.differentiableAt (by norm_num)).hasDerivAt

/-- The directional derivatives of a smooth function of the state, read off a jet along `Z_j`. -/
private theorem ph_jet_vals {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (j : Site l) {d₁ d₂ : ℂ}
    (h : Jet2 (fun t : ℝ => F (p.1 + t • Pi.single j (1 : ℝ), p.2)) d₁ d₂) :
    fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single j 1) = d₁ ∧
      iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 (fun _ => Pi.single j 1) = d₂ :=
  ph_jet_unique (ph_jet_line (ph_slice hF) _) h

/-- The noise coefficients and the generator of an entry of the resolvent. -/
private theorem ph_G_vals {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) (hp : p ∈ U) (a b : Site l) :
    (∀ i, noiseCoef γ (fun p' => (branchData (1 / γ) E γ ν p').G a b) p i =
      (Real.sqrt (remVar γ p.2) : ℂ) *
      -∑ x, (branchData (1 / γ) E γ ν p).G a x * ((((Pi.single i (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) -
        (remVar γ p.2 : ℂ) * fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single i 1)) *
        (branchData (1 / γ) E γ ν p).G x b) ∧
    gen γ (fun p' => (branchData (1 / γ) E γ ν p').G a b) p =
      -(∑ x, (branchData (1 / γ) E γ ν p).G a x * ((remVar γ p.2 : ℂ) * ν p x -
        (remVar γ p.2 : ℂ) * deriv (fun s => ν (p.1, s) x) p.2) *
          (branchData (1 / γ) E γ ν p).G x b) +
      ((remVar γ p.2 / 2 : ℝ) : ℂ) * ∑ i, (2 * (∑ x, ∑ y, (branchData (1 / γ) E γ ν p).G a x *
          ((((Pi.single i (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) -
            (remVar γ p.2 : ℂ) * fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single i 1)) *
          (branchData (1 / γ) E γ ν p).G x y *
          ((((Pi.single i (1 : ℝ) : Site l → ℝ) y : ℝ) : ℂ) -
            (remVar γ p.2 : ℂ) * fderiv ℝ (fun Z => ν (Z, p.2) y) p.1 (Pi.single i 1)) *
          (branchData (1 / γ) E γ ν p).G y b) +
        ∑ x, (branchData (1 / γ) E γ ν p).G a x * ((remVar γ p.2 : ℂ) *
          iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1 (fun _ => Pi.single i 1)) *
          (branchData (1 / γ) E γ ν p).G x b) := by
  have h := fun i => ph_jet_vals (ph_G_smooth hν hp a b) i
    (ph_jet_G hν hp i (ph_jet_nu hν hp i) a b)
  refine ⟨fun i => by simp only [noiseCoef, (h i).1], ?_⟩
  simp only [gen, (ph_s_deriv hν hp (ph_hasDeriv_s hν hp) a b).deriv, fun i => (h i).2]

/-! ### Algebra of the frozen state -/

/-- `I − Q` is invertible when `I − 𝒬` is, since `𝒬 = diag(y)⁻¹ Q diag(y)` with `y > 0`. -/
private theorem ph_unit (d : RespData l) (hy : ∀ a, 0 < d.y a) (hdet : IsUnit (1 - d.Qd).det) :
    IsUnit (1 - analyticQ d.G d.β).det := by
  have hyc : ∀ a, (d.y a : ℂ) ≠ 0 := fun a => Complex.ofReal_ne_zero.mpr (hy a).ne'
  set D : Matrix (Site l) (Site l) ℂ := diagonal fun a => (d.y a : ℂ) with hD
  set Di : Matrix (Site l) (Site l) ℂ := diagonal fun a => (d.y a : ℂ)⁻¹ with hDi
  have hDD : Di * D = 1 := by
    rw [hD, hDi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    exact inv_mul_cancel₀ (hyc a)
  have hQ : 1 - d.Qd = Di * (1 - analyticQ d.G d.β) * D := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hDD]
    congr 1
    ext a b
    simp only [RespData.Qd, analyticQ, of_apply, hD, hDi, mul_diagonal, diagonal_mul]
    have := hyc a
    push_cast
    field_simp
  have he : (1 - d.Qd).det = (1 - analyticQ d.G d.β).det := by
    rw [hQ, det_mul, det_mul, mul_comm Di.det, mul_assoc, ← det_mul, hDD, det_one, mul_one]
  rwa [← he]

/-- `S = (I − Q)⁻¹` is symmetric when `G` is. -/
private theorem ph_S_symm (d : RespData l) (hsym : ∀ a b, d.G b a = d.G a b) (a b : Site l) :
    physS d b a = physS d a b := by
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

/-- The noise direction of the pencil: if `n = −G[e_j − βn]G` on the diagonal, then
`e_j − βn = Se_j`. -/
private theorem ph_W (d : RespData l) (hsym : ∀ a b, d.G b a = d.G a b)
    (hdet : IsUnit (1 - analyticQ d.G d.β).det) (j : Site l) {n : Site l → ℂ}
    (h1 : ∀ a, n a = -∑ x, d.G a x *
      ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n x) * d.G x a)
    (x : Site l) :
    (((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n x = physS d x j := by
  set e : Site l → ℂ := fun x => (((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) with he
  set W : Site l → ℂ := fun x => e x - (d.β : ℂ) * n x with hW
  have hQW : (1 - analyticQ d.G d.β) *ᵥ W = e := by
    funext b
    rw [sub_mulVec, one_mulVec, Pi.sub_apply]
    have hs : (analyticQ d.G d.β *ᵥ W) b = (d.β : ℂ) * ∑ x, d.G b x * W x * d.G x b := by
      simp only [mulVec, dotProduct, analyticQ, of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [hsym b x]; ring
    rw [hs]
    have hn := h1 b
    simp only [hW]
    linear_combination (-(d.β : ℂ)) * hn
  have hSQ : physS d * (1 - analyticQ d.G d.β) = 1 := nonsing_inv_mul _ hdet
  have hWS : W = physS d *ᵥ e := by
    calc W = (physS d * (1 - analyticQ d.G d.β)) *ᵥ W := by rw [hSQ, one_mulVec]
      _ = physS d *ᵥ ((1 - analyticQ d.G d.β) *ᵥ W) := (mulVec_mulVec _ _ _).symm
      _ = physS d *ᵥ e := by rw [hQW]
  have := congrFun hWS x
  simp only [hW] at this
  rw [this]
  simp only [mulVec, dotProduct, he]
  rw [Finset.sum_eq_single j (fun y _ hy => by simp [hy]) (by simp)]
  simp

/-- The drift of the resolvent: with `W_i = Se_i`, `G_xx = ν_x` and `ns + (β/2)∑_i n₂ᵢ = w`,
the generator of `G` is `βG(diag(w) + G∘(S² − I))G`. -/
private theorem ph_drift (G S : Matrix (Site l) (Site l) ℂ) (β : ℝ) (ν ns w : Site l → ℂ)
    (n₂ : Site l → Site l → ℂ) (hGν : ∀ x, G x x = ν x) (hS : ∀ x y, S y x = S x y)
    (hL : ∀ x, ns x + ((β / 2 : ℝ) : ℂ) * ∑ i, n₂ i x = w x) (a b : Site l) :
    -(∑ x, G a x * ((β : ℂ) * ν x - (β : ℂ) * ns x) * G x b) +
      ((β / 2 : ℝ) : ℂ) * ∑ i, (2 * (∑ x, ∑ y, G a x * S x i * G x y * S y i * G y b) +
        ∑ x, G a x * ((β : ℂ) * n₂ i x) * G x b) =
    ((β : ℂ) • (G * (diagonal w + G ⊙ (S * S - 1)) * G)) a b := by
  have hH : G ⊙ (S * S - 1) = G ⊙ (S * S) - diagonal ν := by
    ext x y
    simp only [hadamard_apply, Matrix.sub_apply]
    by_cases h : x = y
    · subst h
      simp [hGν]
      ring
    · simp [one_apply_ne h, diagonal_apply_ne _ h]
  have hM : G * (diagonal w + G ⊙ (S * S - 1)) * G =
      G * diagonal w * G - G * diagonal ν * G + G * (G ⊙ (S * S)) * G := by
    rw [hH]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hA3 : (G * (G ⊙ (S * S)) * G) a b =
      ∑ x, ∑ y, G a x * (G x y * ∑ i, S x i * S y i) * G y b := by
    simp only [Matrix.mul_apply, hadamard_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    congr 2
    exact congrArg (G x y * ·) (Finset.sum_congr rfl fun i _ => by rw [hS y i])
  have e1 : ∑ i, ∑ x, ∑ y, G a x * S x i * G x y * S y i * G y b =
      ∑ x, ∑ y, G a x * (G x y * ∑ i, S x i * S y i) * G y b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, ∑ x, G a x * ((β : ℂ) * n₂ i x) * G x b =
      (β : ℂ) * ∑ x, G a x * (∑ i, n₂ i x) * G x b := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e3 : ∑ x, G a x * w x * G x b = (∑ x, G a x * ns x * G x b) +
      ((β / 2 : ℝ) : ℂ) * ∑ x, G a x * (∑ i, n₂ i x) * G x b := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hL x]
    ring
  have e4 : ∑ x, G a x * ((β : ℂ) * ν x - (β : ℂ) * ns x) * G x b =
      (β : ℂ) * (∑ x, G a x * ν x * G x b) - (β : ℂ) * ∑ x, G a x * ns x * G x b := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [Matrix.smul_apply, hM, Matrix.add_apply, Matrix.sub_apply, ph_mdm_apply, ph_mdm_apply, hA3,
    smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, e1, e2]
  push_cast at e3 ⊢
  linear_combination (-(β : ℂ)) * e3 - e4

/-- (13.21), the identities along a branch without gap with `I − 𝒬` invertible:
the noise of `G̃` at `j` is `−√β̃ G̃diag(Se_j)G̃`, its drift is
`β̃G̃(diag(ỹv) + G̃∘(S² − I))G̃`, and this
drift is `a_s𝖠𝒵G̃` with `𝖠 = ηG̃`, `η = γY`, for every `Y > 0`. -/
theorem cl_physical {E γ : ℝ} (hγ : 0 < γ) {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (hinv : IsUnit (1 - (branchData (1 / γ) E γ ν p).Qd).det) :
    let d := branchData (1 / γ) E γ ν p
    (∀ j, noiseM γ (fun p' => (branchData (1 / γ) E γ ν p').G) p j =
        -((Real.sqrt d.β : ℂ) • (d.G * diagonal (fun a => physS d a j) * d.G))) ∧
      genM γ (fun p' => (branchData (1 / γ) E γ ν p').G) p =
        (d.β : ℂ) • (d.G * (diagonal (fun a => (d.y a : ℂ) * d.v a) +
          d.G ⊙ (physS d * physS d - 1)) * d.G) ∧
      ∀ Y : ℝ, 0 < Y → genM γ (fun p' => (branchData (1 / γ) E γ ν p').G) p =
        ((Real.exp (-p.2) * (γ * Y) : ℝ) : ℂ) • (d.G * physZ d Y * d.G) := by
  dsimp only
  obtain ⟨hβ, hy, hsym, hGν⟩ := ph_data hγ hν hp
  set d := branchData (1 / γ) E γ ν p with hd
  have hβd : d.β = remVar γ p.2 := rfl
  have hdet := ph_unit d hy hinv
  have hW : ∀ j x, (((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) -
      (remVar γ p.2 : ℂ) * fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single j 1) =
      physS d x j := fun j x =>
    ph_W d hsym hdet j (ph_Z_eq hν hp j (ph_jet_nu hν hp j)) x
  have hL : ∀ x, deriv (fun s => ν (p.1, s) x) p.2 + ((remVar γ p.2 / 2 : ℝ) : ℂ) *
      ∑ i, iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1 (fun _ => Pi.single i 1) =
      (d.y x : ℂ) * d.v x := fun x => by
    have := (branch_response hγ hν hp hinv x x x).2.1
    simpa only [gen] using this
  have c2 : genM γ (fun p' => (branchData (1 / γ) E γ ν p').G) p =
      (d.β : ℂ) • (d.G * (diagonal (fun a => (d.y a : ℂ) * d.v a) +
        d.G ⊙ (physS d * physS d - 1)) * d.G) := by
    ext a b
    rw [genM, of_apply, (ph_G_vals hν hp a b).2]
    simp only [hW]
    simp only [← hd, ← hβd]
    exact ph_drift d.G (physS d) d.β d.ν (fun x => deriv (fun s => ν (p.1, s) x) p.2)
      (fun a => (d.y a : ℂ) * d.v a)
      (fun i x => iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1 (fun _ => Pi.single i 1)) hGν
      (ph_S_symm d hsym) (by simpa only [← hβd] using hL) a b
  refine ⟨fun j => ?_, c2, fun Y hY => ?_⟩
  · ext a b
    rw [noiseM, of_apply, (ph_G_vals hν hp a b).1 j]
    simp only [hW]
    simp only [← hd, ← hβd]
    rw [Matrix.neg_apply, Matrix.smul_apply, ph_mdm_apply, smul_eq_mul]
    ring
  · rw [c2]
    have hZ : physZ d Y = ((Y⁻¹ : ℝ) : ℂ) • (diagonal (fun a => (d.y a : ℂ) * d.v a) +
        d.G ⊙ (physS d * physS d - 1)) := by
      rw [physZ, physZ0, smul_add, add_comm]
      congr 1
      ext a b
      by_cases h : a = b
      · subst h
        simp only [diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
        push_cast
        ring
      · simp [diagonal_apply_ne _ h]
    have hc : ((Real.exp (-p.2) * (γ * Y) : ℝ) : ℂ) * ((Y⁻¹ : ℝ) : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, hβd, remVar]
      congr 1
      field_simp
    rw [hZ, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hc]

end Anderson2D.Evol
