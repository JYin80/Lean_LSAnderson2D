module

public import Anderson2D.Native.RootSmooth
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

/-!
# The response of the regularized state

The regularized state at `(Z, s)`, the drift `∂_s + (β_s/2)Δ_Z` of a functional of it, and
(40.9) [ct:response] as the exact generator identity of `𝔪G`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Native

variable {L : ℕ} [NeZero L]


/-- The regularized state at `(Z, s)` over the base potential `v₀` (potential `v₀ + Y⁻¹Z`),
at `z = −i`. -/
def ctSt (Y E δ γ : ℝ) (v₀ a : Site L → ℝ) (s : ℝ) (Z : Site L → ℝ) : RespData L :=
  ctRegState Y E δ γ s (v₀ + Y⁻¹ • Z) a (-Complex.I)

/-- The drift `∂_s + (β_s/2)Δ_Z` of a real functional of the regularized state. -/
def ctGen (Y E δ γ : ℝ) (v₀ a : Site L → ℝ) (Φ : RespData L → ℝ) (Z : Site L → ℝ) (s : ℝ) :
    ℝ :=
  (gen γ (fun p => ((Φ (ctSt Y E δ γ v₀ a p.2 p.1) : ℝ) : ℂ)) (Z, s)).re

/-! ### The regularized state as a function of `p = (Z, s)` -/

/-- The constant part `Y(Ĥ₀ − E − i[a] − iδ)` of the scaled pencil of (40.6) [ct:ward] at
`z = −i`, with `Ĥ₀` the torus Hamiltonian of `v₀`. -/
def regResponse_A (Y E δ : ℝ) (v₀ a : Site L → ℝ) : Matrix (Site L) (Site L) ℂ :=
  (Y : ℂ) • ctPencil (torusHam L v₀) a E δ 0 (-Complex.I) 0

/-- The regularized state `ctSt` at the point `p = (Z, s)`. -/
def regResponse_st (Y E δ γ : ℝ) (v₀ a : Site L → ℝ) (p : (Site L → ℝ) × ℝ) : RespData L :=
  ctSt Y E δ γ v₀ a p.2 p.1

/-- The torus Hamiltonian is symmetric. -/
private lemma regResponse_torusHam_symm (v : Site L → ℝ) : (torusHam L v).IsSymm := by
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

/-- `Y` times the pencil of (40.6) at the potential `v₀ + Y⁻¹Z`, `η = β/Y²` and `z = −i` is
`A + diag(Z − βY⁻¹ν)`. -/
private lemma regResponse_pencil (Y E δ β : ℝ) (v₀ a : Site L → ℝ) (hY : Y ≠ 0)
    (Z : Site L → ℝ) (ν : Site L → ℂ) :
    (Y : ℂ) • ctPencil (torusHam L (v₀ + Y⁻¹ • Z)) a E δ (β / Y ^ 2) (-Complex.I) ν =
      regResponse_A Y E δ v₀ a +
        diagonal (fun x => ((Z x : ℝ) : ℂ) - (β : ℂ) * (((Y⁻¹ : ℝ) : ℂ) * ν x)) := by
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY
  ext i j
  by_cases h : i = j
  · subst h
    simp [ctPencil, torusHam, regResponse_A]
    field_simp
    ring
  · simp [ctPencil, torusHam, regResponse_A, h]

/-- A matrix whose rows have absolute sums below `1` leaves `1 − Q` invertible. -/
private lemma regResponse_det_of_rows (Q : Matrix (Site L) (Site L) ℂ)
    (hQ : ∀ x, ∑ b, ‖Q x b‖ < 1) : IsUnit (1 - Q).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at hv
  obtain ⟨x, -, hx⟩ := Finset.exists_max_image Finset.univ (fun b => ‖v b‖) Finset.univ_nonempty
  have hpos : 0 < ‖v x‖ := by
    by_contra hc
    push Not at hc
    apply hv0
    funext b
    exact norm_le_zero_iff.mp ((hx b (Finset.mem_univ b)).trans hc)
  have h1 : ‖v x‖ ≤ (∑ b, ‖Q x b‖) * ‖v x‖ := by
    calc ‖v x‖ = ‖∑ b, Q x b * v b‖ := by rw [show v x = (Q *ᵥ v) x from congrFun hv x]; rfl
      _ ≤ ∑ b, ‖Q x b * v b‖ := norm_sum_le _ _
      _ = ∑ b, ‖Q x b‖ * ‖v b‖ := by simp only [norm_mul]
      _ ≤ ∑ b, ‖Q x b‖ * ‖v x‖ := Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (hx b (Finset.mem_univ b)) (norm_nonneg _)
      _ = (∑ b, ‖Q x b‖) * ‖v x‖ := by rw [Finset.sum_mul]
  nlinarith [hQ x]

/-- The facts at every point `p = (Z, s)`: the scaled pencil `A + diag(Z − βν)` is invertible
with inverse `G`, `y > 0`, `G` is symmetric with `G_xx = ν_x`, and `I − 𝒬` is invertible by
(40.6) [ct:ward]. -/
theorem regResponse_facts (Y E δ γ : ℝ) (v₀ a : Site L → ℝ) (hY : 0 < Y) (hδ : 0 < δ)
    (hγ : 0 < γ) (ha : ∀ x, 0 ≤ a x) (p : (Site L → ℝ) × ℝ) :
    IsUnit (regResponse_A Y E δ v₀ a + diagonal (fun x => ((p.1 x : ℝ) : ℂ) -
      (remVar γ p.2 : ℂ) * (regResponse_st Y E δ γ v₀ a p).ν x)).det ∧
    (regResponse_st Y E δ γ v₀ a p).G = (regResponse_A Y E δ v₀ a +
      diagonal (fun x => ((p.1 x : ℝ) : ℂ) -
        (remVar γ p.2 : ℂ) * (regResponse_st Y E δ γ v₀ a p).ν x))⁻¹ ∧
    (∀ x, 0 < (regResponse_st Y E δ γ v₀ a p).y x) ∧
    (∀ i k, (regResponse_st Y E δ γ v₀ a p).G k i = (regResponse_st Y E δ γ v₀ a p).G i k) ∧
    (∀ i, (regResponse_st Y E δ γ v₀ a p).G i i = (regResponse_st Y E δ γ v₀ a p).ν i) ∧
    IsUnit (1 - (regResponse_st Y E δ γ v₀ a p).Qd).det := by
  set H := torusHam L (v₀ + Y⁻¹ • p.1) with hHdef
  set β := remVar γ p.2 with hβdef
  set η := β / Y ^ 2 with hηdef
  set ν := ctRoot H a E δ η (-Complex.I) with hνdef
  set P := ctPencil H a E δ η (-Complex.I) ν with hPdef
  set d := regResponse_st Y E δ γ v₀ a p with hd
  have hH : H.IsSymm := regResponse_torusHam_symm _
  have hβ : 0 < β := mul_pos hγ (Real.exp_pos _)
  have hη : 0 < η := by positivity
  have hz : (-Complex.I).im ≤ 0 := by simp
  have hroot : IsCtRoot H a E δ η (-Complex.I) ν :=
    rootAnalytic_isCtRoot H hH a ha E δ η hδ hη.le (-Complex.I) hz
  have hG : d.G = ((Y⁻¹ : ℝ) : ℂ) • P⁻¹ := rfl
  have hν : ∀ x, d.ν x = ((Y⁻¹ : ℝ) : ℂ) * ν x := fun x => rfl
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
  have hpen : (Y : ℂ) • P = regResponse_A Y E δ v₀ a + diagonal (fun x => ((p.1 x : ℝ) : ℂ) -
      (remVar γ p.2 : ℂ) * d.ν x) := regResponse_pencil Y E δ β v₀ a hY.ne' p.1 ν
  have hunit : IsUnit ((Y : ℂ) • P).det := by
    rw [Matrix.det_smul]
    exact (IsUnit.pow _ (isUnit_iff_ne_zero.mpr hYc)).mul hroot.1
  have hinv : ((Y : ℂ) • P)⁻¹ = d.G := by
    rw [hG]
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, nonsing_inv_mul _ hroot.1]
    push_cast
    rw [inv_mul_cancel₀ hYc, one_smul]
  have hPx : ∀ x, ν x = P⁻¹ x x := hroot.2.2
  have hyhat : ∀ x, 0 < (P⁻¹ x x).im := fun x =>
    (root_im_pos_le H hH a ha E δ η hδ hη.le (-Complex.I) hz ν hroot.2.1 x).1
  have hyx : ∀ x, d.y x = Y⁻¹ * (P⁻¹ x x).im := fun x => by
    change (d.ν x).im = _
    rw [hν, hPx]
    simp
  have hy : ∀ x, 0 < d.y x := fun x => by
    rw [hyx]
    exact mul_pos (inv_pos.mpr hY) (hyhat x)
  have hsymP : ∀ i k, P⁻¹ k i = P⁻¹ i k := fun i k => root_inv_symm H hH a E δ η _ ν k i
  have hsym : ∀ i k, d.G k i = d.G i k := fun i k => by
    rw [hG, Matrix.smul_apply, Matrix.smul_apply, hsymP]
  have hGν : ∀ i, d.G i i = d.ν i := fun i => by
    rw [hG, Matrix.smul_apply, hν, hPx, smul_eq_mul]
  -- the rows of `𝒬` through (40.6) [ct:ward]
  have hrow : ∀ x, ∑ b, ‖d.Qd x b‖ < 1 := fun x => by
    have hw := root_ward H hH a E δ η (-Complex.I) ν hroot.1 x
    have hterm : ∀ b, ‖d.Qd x b‖ * (P⁻¹ x x).im = η * (P⁻¹ b b).im * ‖P⁻¹ b x‖ ^ 2 :=
      fun b => by
        have h1 : ‖d.Qd x b‖ = β * ‖d.G x b‖ ^ 2 * (d.y b / d.y x) := by
          simp only [RespData.Qd, of_apply, norm_mul, norm_pow, Complex.norm_real,
            Real.norm_eq_abs]
          rw [abs_of_pos (show 0 < d.β from hβ), abs_of_pos (div_pos (hy b) (hy x))]
          rfl
        have h2 : ‖d.G x b‖ = Y⁻¹ * ‖P⁻¹ b x‖ := by
          rw [hG, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hY), hsymP]
        rw [h1, h2, hyx, hyx, hηdef]
        have := (hyhat x).ne'
        have := (hyhat b).ne'
        field_simp
    have hsum : (∑ b, ‖d.Qd x b‖) * (P⁻¹ x x).im =
        ∑ b, η * (P⁻¹ b b).im * ‖P⁻¹ b x‖ ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => hterm b
    have hsplit : (P⁻¹ x x).im = (∑ b, (δ + a b) * ‖P⁻¹ b x‖ ^ 2) +
        ∑ b, η * (P⁻¹ b b).im * ‖P⁻¹ b x‖ ^ 2 := by
      rw [hw, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← hPx b]
      simp only [Complex.neg_im, Complex.I_im]
      ring
    obtain ⟨j, hj⟩ : ∃ j, P⁻¹ j x ≠ 0 := by
      by_contra hc
      push Not at hc
      have h1 : (P * P⁻¹) x x = 1 := by rw [mul_nonsing_inv _ hroot.1, one_apply_eq]
      rw [Matrix.mul_apply] at h1
      simp [hc] at h1
    have hpos : 0 < ∑ b, (δ + a b) * ‖P⁻¹ b x‖ ^ 2 := by
      have hle : (δ + a j) * ‖P⁻¹ j x‖ ^ 2 ≤ ∑ b, (δ + a b) * ‖P⁻¹ b x‖ ^ 2 :=
        Finset.single_le_sum (f := fun b => (δ + a b) * ‖P⁻¹ b x‖ ^ 2)
          (fun b _ => mul_nonneg (by linarith [ha b]) (sq_nonneg _)) (Finset.mem_univ j)
      have : 0 < (δ + a j) * ‖P⁻¹ j x‖ ^ 2 :=
        mul_pos (by linarith [ha j]) (by positivity)
      linarith
    have hx := hyhat x
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_right hc hx.le]
  refine ⟨hpen ▸ hunit, ?_, hy, hsym, hGν, regResponse_det_of_rows _ hrow⟩
  rw [← hpen, hinv]

/-- The field `ν` of the regularized state is `C²` in `p = (Z, s)`, through the smoothness of
the root of (40.6) [ct:ward] on `η > 0`. -/
theorem regResponse_nu_smooth (Y E δ γ : ℝ) (v₀ a : Site L → ℝ) (hY : 0 < Y)
    (hδ : 0 < δ) (hγ : 0 < γ) (ha : ∀ x, 0 ≤ a x) (p : (Site L → ℝ) × ℝ) :
    ContDiffAt ℝ 2 (fun p' => (regResponse_st Y E δ γ v₀ a p').ν) p := by
  have hf := ctRoot_contDiff (L := L) a ha E δ hδ
  set φ : (Site L → ℝ) × ℝ → (Site L → ℝ) × ℝ :=
    fun q => (v₀ + Y⁻¹ • q.1, remVar γ q.2 / Y ^ 2) with hφdef
  have hφ : ContDiff ℝ 3 φ := by
    simp only [hφdef, remVar]
    fun_prop
  have hmem : φ p ∈ (Set.univ ×ˢ Set.Ioi 0 : Set ((Site L → ℝ) × ℝ)) :=
    ⟨trivial, show (0 : ℝ) < remVar γ p.2 / Y ^ 2 from
      div_pos (mul_pos hγ (Real.exp_pos _)) (pow_pos hY 2)⟩
  have hfa := hf.contDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds hmem)
  have h := ((hfa.comp p hφ.contDiffAt).const_smul ((Y⁻¹ : ℝ) : ℂ)).of_le
    (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)
  exact h

section InverseSmooth

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The entries of `G` are `C²` in `p = (Z, s)`. -/
theorem regResponse_G_smooth (Y E δ γ : ℝ) (v₀ a : Site L → ℝ) (hY : 0 < Y)
    (hδ : 0 < δ) (hγ : 0 < γ) (ha : ∀ x, 0 ≤ a x) (p : (Site L → ℝ) × ℝ) (i k : Site L) :
    ContDiffAt ℝ 2 (fun p' => (regResponse_st Y E δ γ v₀ a p').G i k) p := by
  set D : (Site L → ℂ) →L[ℝ] Matrix (Site L) (Site L) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Site L) ℝ ℂ)
  set A := regResponse_A Y E δ v₀ a
  set w : (Site L → ℝ) × ℝ → Site L → ℂ := fun p' x => ((p'.1 x : ℝ) : ℂ) -
    (remVar γ p'.2 : ℂ) * (regResponse_st Y E δ γ v₀ a p').ν x with hw
  have hν := regResponse_nu_smooth Y E δ γ v₀ a hY hδ hγ ha p
  have hwc : ContDiffAt ℝ 2 w p := by
    refine contDiffAt_pi' fun x => ?_
    have h0 : ContDiff ℝ 2 (fun p' : (Site L → ℝ) × ℝ => p'.1 x) := by fun_prop
    have h1 : ContDiffAt ℝ 2 (fun p' : (Site L → ℝ) × ℝ => ((p'.1 x : ℝ) : ℂ)) p :=
      (Complex.ofRealCLM.contDiff.comp h0).contDiffAt
    have h2 : ContDiffAt ℝ 2 (fun p' : (Site L → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p :=
      (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))).contDiffAt
    exact h1.sub (h2.mul (contDiffAt_pi.1 hν x))
  have hK : ContDiffAt ℝ 2 (fun p' => A + D (w p')) p :=
    contDiffAt_const.add (D.contDiff.contDiffAt.comp p hwc)
  have hU : IsUnit (A + D (w p)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (regResponse_facts Y E δ γ v₀ a hY hδ hγ ha p).1
  have hinv : ContDiffAt ℝ 2 Ring.inverse (A + D (w p)) := by
    have := contDiffAt_ringInverse ℝ (n := 2) hU.unit
    rwa [hU.unit_spec] at this
  have hc :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i k)).contDiff.contDiffAt.comp
      p (hinv.comp p hK)
  have hfun : (fun p' => (regResponse_st Y E δ γ v₀ a p').G i k) =
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i k)) ∘
        (Ring.inverse ∘ fun p' => A + D (w p')) := by
    funext p'
    rw [(regResponse_facts Y E δ γ v₀ a hY hδ hγ ha p').2.1]
    simp [D, w, A, nonsing_inv_eq_ringInverse]
  rw [hfun]
  exact hc

end InverseSmooth

open Filter Topology

/-- `g` has derivative `d₁` at `0`, and its derivative near `0` has derivative `d₂` at `0`. -/
local macro "RJet2 " g:term:max ppSpace d₁:term:max ppSpace d₂:term:max : term =>
  `(∃ g' : ℝ → _, (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt $g (g' t) t) ∧ g' 0 = $d₁ ∧
    HasDerivAt g' $d₂ 0)

section Jet

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]

/-- The two derivatives of a jet are the first and second derivatives at `0`. -/
private theorem regResponse_jet_deriv {g : ℝ → 𝕂} {d₁ d₂ : 𝕂} (h : RJet2 g d₁ d₂) :
    deriv g 0 = d₁ ∧ deriv (deriv g) 0 = d₂ := by
  obtain ⟨g', hev, h0, h2⟩ := h
  have he : deriv g =ᶠ[𝓝 0] g' := hev.mono fun t ht => ht.deriv
  refine ⟨by rw [he.eq_of_nhds, h0], ?_⟩
  rw [he.deriv_eq]
  exact h2.deriv

/-- A jet determines its two derivatives. -/
private theorem regResponse_jet_unique {g : ℝ → 𝕂} {d₁ d₂ e₁ e₂ : 𝕂} (h : RJet2 g d₁ d₂)
    (h' : RJet2 g e₁ e₂) : d₁ = e₁ ∧ d₂ = e₂ := by
  obtain ⟨a1, a2⟩ := regResponse_jet_deriv h
  obtain ⟨b1, b2⟩ := regResponse_jet_deriv h'
  exact ⟨a1.symm.trans b1, a2.symm.trans b2⟩

/-- Jets of functions that agree near `0` agree. -/
private theorem regResponse_jet_congr {g h : ℝ → 𝕂} {d₁ d₂ : 𝕂} (hj : RJet2 g d₁ d₂)
    (he : g =ᶠ[𝓝 0] h) : RJet2 h d₁ d₂ := by
  obtain ⟨g', hev, h0, h2⟩ := hj
  refine ⟨g', ?_, h0, h2⟩
  filter_upwards [hev, he.eventuallyEq_nhds] with t ht hte
  exact ht.congr_of_eventuallyEq hte.symm

/-- The jet of a constant. -/
private theorem regResponse_jet_const (c : 𝕂) : RJet2 (fun _ : ℝ => c) 0 0 :=
  ⟨fun _ => 0, Eventually.of_forall fun _ => hasDerivAt_const _ _, rfl, hasDerivAt_const _ _⟩

/-- The jet of a product. -/
private theorem regResponse_jet_mul {f g : ℝ → 𝕂} {f₁ f₂ g₁ g₂ : 𝕂} (hf : RJet2 f f₁ f₂)
    (hg : RJet2 g g₁ g₂) :
    RJet2 (fun t => f t * g t) (f₁ * g 0 + f 0 * g₁) (f₂ * g 0 + 2 * (f₁ * g₁) + f 0 * g₂) := by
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

/-- The jet of `c • f` for a real constant `c`. -/
private theorem regResponse_jet_const_mul (c : 𝕂) {f : ℝ → 𝕂} {f₁ f₂ : 𝕂} (hf : RJet2 f f₁ f₂) :
    RJet2 (fun t => c * f t) (c * f₁) (c * f₂) := by
  have := regResponse_jet_mul (regResponse_jet_const c) hf
  simpa using this

/-- Along a line, a `C²` function has the jet given by its first two directional derivatives. -/
private theorem regResponse_jet_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → 𝕂}
    {x : E} (hF : ContDiffAt ℝ 2 F x) (v : E) :
    RJet2 (fun t : ℝ => F (x + t • v)) (fderiv ℝ F x v) (iteratedFDeriv ℝ 2 F x (fun _ => v)) := by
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
private theorem regResponse_inv_hasDerivAt (A : Matrix (Site L) (Site L) ℂ) {w : ℝ → Site L → ℂ}
    {w' : Site L → ℂ} {t : ℝ} (hw : ∀ x, HasDerivAt (fun t => w t x) (w' x) t)
    (hdet : IsUnit (A + diagonal (w t)).det) (a b : Site L) :
    HasDerivAt (fun t => (A + diagonal (w t))⁻¹ a b)
      (-((A + diagonal (w t))⁻¹ * diagonal w' * (A + diagonal (w t))⁻¹) a b) t := by
  set D : (Site L → ℂ) →L[ℝ] Matrix (Site L) (Site L) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Site L) ℝ ℂ)
  have hw' : HasDerivAt w w' t := hasDerivAt_pi.2 hw
  have hK : HasDerivAt (fun t => A + D (w t)) (D w') t :=
    (D.hasFDerivAt.comp_hasDerivAt t hw').const_add A
  have hU : IsUnit (A + diagonal (w t)) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  have hinv := hasFDerivAt_ringInverse (𝕜 := ℝ) hU.unit
  have hui : ((hU.unit⁻¹ : (Matrix (Site L) (Site L) ℂ)ˣ) : Matrix (Site L) (Site L) ℂ) =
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

/-- A smooth function of the state is smooth in `Z` at fixed `s`. -/
private theorem regResponse_slice {F : (Site L → ℝ) × ℝ → ℂ} {p : (Site L → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- Entry of a product through a diagonal. -/
private theorem regResponse_mdm_apply (M N : Matrix (Site L) (Site L) ℂ) (w : Site L → ℂ)
    (a b : Site L) :
    (M * diagonal w * N) a b = ∑ x, M a x * w x * N x b := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

/-- The second derivative of `G` along a curve, from the product rule. -/
private theorem regResponse_second (G : Matrix (Site L) (Site L) ℂ) (W V : Site L → ℂ)
    (a b : Site L) :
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


/-- Along the direction `Z_j`, the jet of `G` from the jet of `ν`. -/
private theorem regResponse_jet_G (Y E δ γ : ℝ) (v₀ a : Site L → ℝ) (hY : 0 < Y) (hδ : 0 < δ)
    (hγ : 0 < γ) (ha : ∀ x, 0 ≤ a x)
    (p : (Site L → ℝ) × ℝ) (j : Site L) {n₁ n₂ : Site L → ℂ}
    (hn : ∀ x, RJet2 (fun t : ℝ =>
      (regResponse_st Y E δ γ v₀ a (p.1 + t • Pi.single j (1 : ℝ), p.2)).ν x) (n₁ x) (n₂ x))
    (i k : Site L) :
    RJet2 (fun t : ℝ => (regResponse_st Y E δ γ v₀ a (p.1 + t • Pi.single j (1 : ℝ), p.2)).G i k)
      (-∑ x, (regResponse_st Y E δ γ v₀ a p).G i x *
        ((((Pi.single j (1 : ℝ) : Site L → ℝ) x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) *
            (regResponse_st Y E δ γ v₀ a p).G x k)
      (2 * (∑ x, ∑ y, (regResponse_st Y E δ γ v₀ a p).G i x *
          ((((Pi.single j (1 : ℝ) : Site L → ℝ) x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) *
              (regResponse_st Y E δ γ v₀ a p).G x y *
          ((((Pi.single j (1 : ℝ) : Site L → ℝ) y : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * n₁ y) *
              (regResponse_st Y E δ γ v₀ a p).G y k) +
        ∑ x, (regResponse_st Y E δ γ v₀ a p).G i x * ((remVar γ p.2 : ℂ) * n₂ x) *
            (regResponse_st Y E δ γ v₀ a p).G x k) := by
  set β := remVar γ p.2 with hβdef
  set e : Site L → ℝ := Pi.single j 1 with he
  set c : ℝ → (Site L → ℝ) × ℝ := fun t => (p.1 + t • e, p.2) with hc
  set G := (regResponse_st Y E δ γ v₀ a p).G with hGdef
  set W : Site L → ℂ := fun x => ((e x : ℝ) : ℂ) - (β : ℂ) * n₁ x with hW
  choose g' hev h0 h2 using hn
  have hc0 : c 0 = p := by simp [c]
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x,
      HasDerivAt (fun t => (regResponse_st Y E δ γ v₀ a (c t)).ν x) (g' x t) t :=
    eventually_all.2 hev
  set A := regResponse_A Y E δ v₀ a with hA
  set w : ℝ → Site L → ℂ := fun t x => (((c t).1 x : ℝ) : ℂ) -
    (β : ℂ) * (regResponse_st Y E δ γ v₀ a (c t)).ν x with hw
  have hGw : ∀ t, (regResponse_st Y E δ γ v₀ a (c t)).G = (A + diagonal (w t))⁻¹ := fun t =>
    (regResponse_facts Y E δ γ v₀ a hY hδ hγ ha (c t)).2.1
  set Wt : ℝ → Site L → ℂ := fun t x => ((e x : ℝ) : ℂ) - (β : ℂ) * g' x t with hWt
  have hGd : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i k, HasDerivAt (fun t => (regResponse_st Y E δ γ v₀ a
      (c t)).G i k)
      (-∑ x, (regResponse_st Y E δ γ v₀ a (c t)).G i x * Wt t x *
          (regResponse_st Y E δ γ v₀ a (c t)).G x k) t := by
    filter_upwards [hall] with t hd
    intro i k
    have hwd : ∀ x, HasDerivAt (fun t => w t x) (Wt t x) t := fun x => by
      have h1 : HasDerivAt (fun t : ℝ => p.1 x + t * e x) (e x) t := by
        simpa using ((hasDerivAt_id t).mul_const (e x)).const_add (p.1 x)
      have h1' : HasDerivAt (fun t : ℝ => (((c t).1 x : ℝ) : ℂ)) ((e x : ℝ) : ℂ) t := by
        simpa [c] using h1.ofReal_comp
      exact h1'.sub ((hd x).const_mul (β : ℂ))
    have hdet : IsUnit (A + diagonal (w t)).det :=
        (regResponse_facts Y E δ γ v₀ a hY hδ hγ ha (c t)).1
    have := regResponse_inv_hasDerivAt A hwd hdet i k
    rw [regResponse_mdm_apply] at this
    simp only [hGw]
    exact this
  have hG0 : ∀ i k, HasDerivAt (fun t => (regResponse_st Y E δ γ v₀ a (c t)).G i k)
      (-∑ x, G i x * W x * G x k) 0 := fun i k => by
    have := hGd.self_of_nhds i k
    simp only [hc0] at this
    convert this using 3 with x
    simp [hWt, hW, h0, hGdef]
  have hW0 : ∀ x, HasDerivAt (fun t => Wt t x) (-((β : ℂ) * n₂ x)) 0 := fun x => by
    have := ((h2 x).const_mul (β : ℂ)).const_sub ((e x : ℝ) : ℂ)
    simpa [hWt] using this
  refine ⟨fun t => -∑ x, (regResponse_st Y E δ γ v₀ a (c t)).G i x * Wt t x *
      (regResponse_st Y E δ γ v₀ a (c t)).G x k,
    hGd.mono fun t ht => ht i k, ?_, ?_⟩
  · simp [hc0, hWt, h0, G]
  · have hs := (HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      ((hG0 i x).mul (hW0 x)).mul (hG0 x k)).neg
    convert hs using 1
    have hWt0 : Wt 0 = W := funext fun i => by simp [hWt, hW, h0]
    simp only [hc0, Pi.mul_apply, hWt0, ← hGdef]
    exact (regResponse_second G W (fun x => (β : ℂ) * n₂ x) i k).symm

/-- Along `Z_j`, the first two derivatives of `ν` solve the differentiated equation
`ν = diag G` of (40.6) [ct:ward]. -/
private theorem regResponse_Z_eqs (Y E δ γ : ℝ) (v₀ a : Site L → ℝ) (hY : 0 < Y) (hδ : 0 < δ)
    (hγ : 0 < γ) (ha : ∀ x, 0 ≤ a x)
    (p : (Site L → ℝ) × ℝ) (j : Site L) {n₁ n₂ : Site L → ℂ}
    (hn : ∀ x, RJet2 (fun t : ℝ =>
      (regResponse_st Y E δ γ v₀ a (p.1 + t • Pi.single j (1 : ℝ), p.2)).ν x) (n₁ x) (n₂ x)) :
    (∀ i, n₁ i = -∑ x, (regResponse_st Y E δ γ v₀ a p).G i x *
      ((((Pi.single j (1 : ℝ) : Site L → ℝ) x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) *
          (regResponse_st Y E δ γ v₀ a p).G x i) ∧
    (∀ i, n₂ i = 2 * (∑ x, ∑ y, (regResponse_st Y E δ γ v₀ a p).G i x *
          ((((Pi.single j (1 : ℝ) : Site L → ℝ) x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) *
              (regResponse_st Y E δ γ v₀ a p).G x y *
          ((((Pi.single j (1 : ℝ) : Site L → ℝ) y : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * n₁ y) *
              (regResponse_st Y E δ γ v₀ a p).G y i) +
        ∑ x, (regResponse_st Y E δ γ v₀ a p).G i x * ((remVar γ p.2 : ℂ) * n₂ x) *
            (regResponse_st Y E δ γ v₀ a p).G x i) := by
  have h : ∀ i, _ := fun i => by
    have hG := regResponse_jet_G Y E δ γ v₀ a hY hδ hγ ha p j hn i i
    have he : (fun t : ℝ => (regResponse_st Y E δ γ v₀ a (p.1 +
        t • Pi.single j (1 : ℝ), p.2)).G i i) =ᶠ[𝓝 0]
        fun t => (regResponse_st Y E δ γ v₀ a (p.1 + t • Pi.single j (1 : ℝ), p.2)).ν i :=
      Eventually.of_forall fun t => (regResponse_facts Y E δ γ v₀ a hY hδ hγ ha _).2.2.2.2.1 i
    exact regResponse_jet_unique (regResponse_jet_congr hG he) (hn i)
  exact ⟨fun i => (h i).1.symm, fun i => (h i).2.symm⟩

/-- Along `s`, the derivative of `G`, and the differentiated equation `ν = diag G`. -/
private theorem regResponse_s_eqs (Y E δ γ : ℝ) (v₀ a : Site L → ℝ) (hY : 0 < Y) (hδ : 0 < δ)
    (hγ : 0 < γ) (ha : ∀ x, 0 ≤ a x)
    (p : (Site L → ℝ) × ℝ) {ns : Site L → ℂ}
    (hns : ∀ x, HasDerivAt (fun s => (regResponse_st Y E δ γ v₀ a (p.1, s)).ν x) (ns x) p.2) :
    (∀ i k, HasDerivAt (fun s => (regResponse_st Y E δ γ v₀ a (p.1, s)).G i k)
      (-∑ x, (regResponse_st Y E δ γ v₀ a p).G i x * ((remVar γ p.2 : ℂ) *
          (regResponse_st Y E δ γ v₀ a p).ν x -
        (remVar γ p.2 : ℂ) * ns x) * (regResponse_st Y E δ γ v₀ a p).G x k) p.2) ∧
    (∀ i, ns i = -∑ x, (regResponse_st Y E δ γ v₀ a p).G i x * ((remVar γ p.2 : ℂ) *
        (regResponse_st Y E δ γ v₀ a p).ν x -
        (remVar γ p.2 : ℂ) * ns x) * (regResponse_st Y E δ γ v₀ a p).G x i) := by
  set A := regResponse_A Y E δ v₀ a with hA
  set w : ℝ → Site L → ℂ := fun s x => ((p.1 x : ℝ) : ℂ) -
    (remVar γ s : ℂ) * (regResponse_st Y E δ γ v₀ a (p.1, s)).ν x with hw
  have hr : HasDerivAt (fun s => remVar γ s) (-remVar γ p.2) p.2 := by
    have := ((Real.hasDerivAt_exp (-p.2)).comp p.2 (hasDerivAt_neg p.2)).const_mul γ
    convert this using 1
    · simp only [remVar, Function.comp_def]
    · simp only [remVar]
      ring
  have hwd : ∀ x, HasDerivAt (fun s => w s x) ((remVar γ p.2 : ℂ) *
      (regResponse_st Y E δ γ v₀ a p).ν x -
      (remVar γ p.2 : ℂ) * ns x) p.2 := fun x => by
    have := (hr.ofReal_comp.mul (hns x)).const_sub ((p.1 x : ℝ) : ℂ)
    convert this using 1
    simp only [Prod.mk.eta]
    push_cast
    ring
  have hGw : ∀ s, (regResponse_st Y E δ γ v₀ a (p.1, s)).G = (A + diagonal (w s))⁻¹ := fun s =>
    (regResponse_facts Y E δ γ v₀ a hY hδ hγ ha (p.1, s)).2.1
  have hdet : IsUnit (A + diagonal (w p.2)).det :=
      (regResponse_facts Y E δ γ v₀ a hY hδ hγ ha (p.1, p.2)).1
  have hG : ∀ i k, HasDerivAt (fun s => (regResponse_st Y E δ γ v₀ a (p.1, s)).G i k)
      (-∑ x, (regResponse_st Y E δ γ v₀ a p).G i x * ((remVar γ p.2 : ℂ) *
          (regResponse_st Y E δ γ v₀ a p).ν x -
        (remVar γ p.2 : ℂ) * ns x) * (regResponse_st Y E δ γ v₀ a p).G x k) p.2 := fun i k => by
    have := regResponse_inv_hasDerivAt A hwd hdet i k
    rw [regResponse_mdm_apply] at this
    have hfun : (fun s => (regResponse_st Y E δ γ v₀ a (p.1, s)).G i k) = fun s => (A +
        diagonal (w s))⁻¹ i k :=
      funext fun s => by rw [hGw]
    rw [hfun]
    have hp : (regResponse_st Y E δ γ v₀ a p).G = (A + diagonal (w p.2))⁻¹ := hGw p.2
    rw [hp]
    exact this
  refine ⟨hG, fun i => ?_⟩
  have he : (fun s => (regResponse_st Y E δ γ v₀ a (p.1, s)).G i i) = fun s =>
      (regResponse_st Y E δ γ v₀ a (p.1, s)).ν i :=
    funext fun s => (regResponse_facts Y E δ γ v₀ a hY hδ hγ ha (p.1, s)).2.2.2.2.1 i
  have := hG i i
  rw [he] at this
  exact (this.unique (hns i)).symm

/-- The jets of `ν` along `Z_j`. -/
private theorem regResponse_jet_nu (Y E δ γ : ℝ) (v₀ a : Site L → ℝ) (hY : 0 < Y) (hδ : 0 < δ)
    (hγ : 0 < γ) (ha : ∀ x, 0 ≤ a x)
    (p : (Site L → ℝ) × ℝ) (j x : Site L) :
    RJet2 (fun t : ℝ => (regResponse_st Y E δ γ v₀ a (p.1 + t • Pi.single j (1 : ℝ), p.2)).ν x)
      (fderiv ℝ (fun Z => (regResponse_st Y E δ γ v₀ a (Z, p.2)).ν x) p.1 (Pi.single j 1))
      (iteratedFDeriv ℝ 2 (fun Z => (regResponse_st Y E δ γ v₀ a (Z, p.2)).ν x) p.1
          (fun _ => Pi.single j 1)) :=
  regResponse_jet_line (regResponse_slice
    (contDiffAt_pi.1 (regResponse_nu_smooth Y E δ γ v₀ a hY hδ hγ ha p) x)) _

/-- The derivative of `ν` in `s`. -/
private theorem regResponse_hasDeriv_s (Y E δ γ : ℝ) (v₀ a : Site L → ℝ) (hY : 0 < Y) (hδ : 0 < δ)
    (hγ : 0 < γ) (ha : ∀ x, 0 ≤ a x)
    (p : (Site L → ℝ) × ℝ) (x : Site L) :
    HasDerivAt (fun s => (regResponse_st Y E δ γ v₀ a (p.1, s)).ν x)
      (deriv (fun s => (regResponse_st Y E δ γ v₀ a (p.1, s)).ν x) p.2) p.2 := by
  have h := (contDiffAt_pi.1 (regResponse_nu_smooth Y E δ γ v₀ a hY hδ hγ ha p) x).comp p.2
    (contDiffAt_const.prodMk contDiffAt_id)
  exact (h.differentiableAt (by norm_num)).hasDerivAt

/-- The directional derivatives of a `C²` function of the state, read off a jet along `Z_j`. -/
private theorem regResponse_jet_vals {F : (Site L → ℝ) × ℝ → ℂ} {p : (Site L → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (j : Site L) {d₁ d₂ : ℂ}
    (h : RJet2 (fun t : ℝ => F (p.1 + t • Pi.single j (1 : ℝ), p.2)) d₁ d₂) :
    fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single j 1) = d₁ ∧
      iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 (fun _ => Pi.single j 1) = d₂ :=
  regResponse_jet_unique (regResponse_jet_line (regResponse_slice hF) _) h

/-! ### Algebra of the frozen state -/

/-- `𝔪 c_a = β y_a²`. -/
private theorem regResponse_mmass (d : RespData L) (hm : 0 < d.m) (a : Site L) :
    d.m * d.mass a = d.β * d.y a ^ 2 := by
  simp only [RespData.mass, RespData.h]
  field_simp

/-- `√β e_j = β y Z(j)` entrywise. -/
private theorem regResponse_e_Zdir (d : RespData L) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a)
    (j x : Site L) :
    (Real.sqrt d.β : ℂ) * (((Pi.single j (1 : ℝ) : Site L → ℝ) x : ℝ) : ℂ) =
      (d.β : ℂ) * (d.y x : ℂ) * d.Zdir j x := by
  by_cases h : x = j
  · subst h
    have hs : 0 < Real.sqrt d.β := Real.sqrt_pos.mpr hβ
    have hyx := hy x
    simp only [RespData.Zdir, ite_true, Pi.single_eq_same]
    rw [regResponse_mmass d hm, Real.sqrt_mul hβ.le, Real.sqrt_sq hyx.le]
    have hsq : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    have h1 : (Real.sqrt d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have h2 : (d.y x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hyx.ne'
    push_cast
    field_simp
    linear_combination hsq
  · simp [RespData.Zdir, h]

/-- The first-order equation in the form `n = −G_{·j}² + Q n`. -/
private theorem regResponse_first_Q (d : RespData L) (hsym : ∀ a b, d.G b a = d.G a b) (j : Site L)
    (n : Site L → ℂ) (a : Site L) :
    -∑ x, d.G a x * ((((Pi.single j (1 : ℝ) : Site L → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n x) *
        d.G x a = -d.G a j ^ 2 + ∑ x, (d.β : ℂ) * d.G a x ^ 2 * n x := by
  have e : ∀ x, d.G a x * ((((Pi.single j (1 : ℝ) : Site L → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n x) *
      d.G x a = (if x = j then d.G a j ^ 2 else 0) - (d.β : ℂ) * d.G a x ^ 2 * n x := fun x => by
    rw [hsym a x]
    by_cases h : x = j
    · subst h
      simp
      ring
    · simp [h]
      ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- The noise of the root field: if `n = −G_{·j}² + Q n`, then `√β n_a = y_a u(j)_a`. -/
private theorem regResponse_alg_u (d : RespData L) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a)
    (hsym : ∀ a b, d.G b a = d.G a b) (hdet : IsUnit (1 - d.Qd).det) (j : Site L)
    {n : Site L → ℂ}
    (h1 : ∀ a, n a = -∑ x, d.G a x *
      ((((Pi.single j (1 : ℝ) : Site L → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n x) * d.G x a)
    (a : Site L) : (Real.sqrt d.β : ℂ) * n a = (d.y a : ℂ) * d.u j a := by
  have hn : ∀ a, n a = -d.G a j ^ 2 + ∑ x, (d.β : ℂ) * d.G a x ^ 2 * n x := fun a => by
    rw [← regResponse_first_Q d hsym j n a]
    exact h1 a
  have hyc : ∀ a, (d.y a : ℂ) ≠ 0 := fun a => Complex.ofReal_ne_zero.mpr (hy a).ne'
  set w : Site L → ℂ := fun a => (Real.sqrt d.β : ℂ) * n a / (d.y a : ℂ) with hw
  have hQw : (1 - d.Qd) *ᵥ w = -(d.Qd *ᵥ d.Zdir j) := by
    funext b
    have hZ : (d.Qd *ᵥ d.Zdir j) b = d.Qd b j * d.Zdir j j := by
      simp only [mulVec, dotProduct, RespData.Zdir]
      simp
    have hsum : ∑ x, d.Qd b x * w x =
        (Real.sqrt d.β : ℂ) / (d.y b : ℂ) * ∑ x, (d.β : ℂ) * d.G b x ^ 2 * n x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [RespData.Qd, of_apply, hw]
      have := hyc x
      have := hyc b
      push_cast
      field_simp
    have hZj := regResponse_e_Zdir d hm hβ hy j j
    simp only [Pi.single_eq_same, Complex.ofReal_one, mul_one] at hZj
    rw [sub_mulVec, one_mulVec, Pi.sub_apply, Pi.neg_apply, hZ]
    rw [show (d.Qd *ᵥ w) b = ∑ x, d.Qd b x * w x from rfl, hsum]
    have hnb := hn b
    have := hyc b
    have := hyc j
    simp only [RespData.Qd, of_apply, hw]
    have hs : (Real.sqrt d.β : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hβ).ne'
    have hb : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    have hZ' : d.Zdir j j = (Real.sqrt d.β : ℂ) / ((d.β : ℂ) * (d.y j : ℂ)) := by
      field_simp
      linear_combination hZj.symm
    rw [hZ']
    push_cast
    field_simp
    linear_combination hnb
  have hSw : w = d.u j := by
    have hSQ : d.S * (1 - d.Qd) = 1 := nonsing_inv_mul _ hdet
    calc w = (d.S * (1 - d.Qd)) *ᵥ w := by rw [hSQ, one_mulVec]
      _ = d.S *ᵥ ((1 - d.Qd) *ᵥ w) := (mulVec_mulVec _ _ _).symm
      _ = d.u j := by rw [hQw, mulVec_neg, mulVec_mulVec]; rfl
  rw [← hSw, hw]
  field_simp [hyc a]

/-- `C_ab = β √y_a G_ab √y_b`. -/
private theorem regResponse_C_apply (d : RespData L) (a b : Site L) :
    d.C a b = (d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ) := rfl

/-- The entries of `CBC`. -/
private theorem regResponse_CBC (d : RespData L) (a b : Site L) :
    (d.C * d.B * d.C) a b = ∑ j, ∑ x, ∑ y, d.C a x * d.C x y * d.C y b *
      (d.u j x * d.u j y - d.Zdir j x * d.u j y - d.u j x * d.Zdir j y) := by
  have hB : ∀ x y, d.B x y = ∑ j, (d.u j x * d.C x y * d.u j y - d.Zdir j x * d.C x y * d.u j y -
      d.u j x * d.C x y * d.Zdir j y) := fun x y => by
    simp only [RespData.B, Matrix.sum_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, hB, Finset.mul_sum, Finset.sum_mul]
  calc _ = ∑ x, ∑ y, ∑ j, d.C a x * (d.u j x * d.C x y * d.u j y - d.Zdir j x * d.C x y * d.u j y -
        d.u j x * d.C x y * d.Zdir j y) * d.C y b := Finset.sum_comm
    _ = ∑ x, ∑ j, ∑ y, d.C a x * (d.u j x * d.C x y * d.u j y - d.Zdir j x * d.C x y * d.u j y -
        d.u j x * d.C x y * d.Zdir j y) * d.C y b := Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => by ring

/-- The pure-square term: `∑ C_ax C_xy C_yb Z(j)_x Z(j)_y = C_aj (ν_j/y_j) C_jb`. -/
private theorem regResponse_ZZ (d : RespData L) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hGν : ∀ a, d.G a a = d.ν a) (j a b : Site L) :
    ∑ x, ∑ y, d.C a x * d.C x y * d.C y b * (d.Zdir j x * d.Zdir j y) =
      d.C a j * (d.ν j / (d.y j : ℂ)) * d.C j b := by
  have hZ0 : ∀ x, x ≠ j → d.Zdir j x = 0 := fun x h => by simp [RespData.Zdir, h]
  rw [Finset.sum_eq_single j (fun x _ hx => by simp [hZ0 x hx]) (by simp)]
  rw [Finset.sum_eq_single j (fun y _ hy => by simp [hZ0 y hy]) (by simp)]
  have hZj := regResponse_e_Zdir d hm hβ hy j j
  simp only [Pi.single_eq_same, Complex.ofReal_one, mul_one] at hZj
  have hs : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  have hσ : (Real.sqrt (d.y j) : ℂ) * (Real.sqrt (d.y j) : ℂ) = (d.y j : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy j).le]
  have hb : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hyj : (d.y j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hy j).ne'
  have hCjj : d.C j j = (d.β : ℂ) * (d.y j : ℂ) * d.ν j := by
    rw [regResponse_C_apply, hGν, ← hσ]
    ring
  rw [hCjj]
  have hZ2 : d.Zdir j j * d.Zdir j j = 1 / ((d.β : ℂ) * (d.y j : ℂ) ^ 2) := by
    have h3 : (d.β : ℂ) * ((d.β : ℂ) * (d.y j : ℂ) ^ 2 * (d.Zdir j j * d.Zdir j j)) =
        (d.β : ℂ) * 1 := by
      linear_combination (-((Real.sqrt d.β : ℂ) + (d.β : ℂ) * (d.y j : ℂ) * d.Zdir j j)) * hZj + hs
    have h4 := mul_left_cancel₀ hb h3
    field_simp
    linear_combination h4
  calc d.C a j * ((d.β : ℂ) * (d.y j : ℂ) * d.ν j) * d.C j b * (d.Zdir j j * d.Zdir j j) = _ := by
        rw [hZ2]
        field_simp

/-- The first variation in terms of `X = Z(j) − u(j)`: `e_j − β n = √β y X`. -/
private theorem regResponse_W_X (d : RespData L) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hsym : ∀ a b, d.G b a = d.G a b) (hdet : IsUnit (1 - d.Qd).det) (j : Site L)
    {n : Site L → ℂ}
    (h1 : ∀ a, n a = -∑ x, d.G a x *
      ((((Pi.single j (1 : ℝ) : Site L → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n x) * d.G x a)
    (x : Site L) :
    (((Pi.single j (1 : ℝ) : Site L → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n x =
      (Real.sqrt d.β : ℂ) * (d.y x : ℂ) * (d.Zdir j x - d.u j x) := by
  have hu := regResponse_alg_u d hm hβ hy hsym hdet j h1 x
  have he := regResponse_e_Zdir d hm hβ hy j x
  have hs : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  have hs0 : (Real.sqrt d.β : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hβ).ne'
  refine mul_left_cancel₀ hs0 ?_
  linear_combination he - (d.β : ℂ) * hu - (d.y x : ℂ) * (d.Zdir j x - d.u j x) * hs

/-- The second-order term in `C`-form:
`β √y_a (β ∑_j G[W_j]G[W_j]G)_ab √y_b = (CBC)_ab + ∑_j C_aj (ν_j/y_j) C_jb`. -/
private theorem regResponse_alg_K (d : RespData L) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a)
    (hsym : ∀ a b, d.G b a = d.G a b) (hdet : IsUnit (1 - d.Qd).det)
    (hGν : ∀ a, d.G a a = d.ν a) {n : Site L → Site L → ℂ}
    (h1 : ∀ j a, n j a = -∑ x, d.G a x *
      ((((Pi.single j (1 : ℝ) : Site L → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n j x) * d.G x a)
    (a b : Site L) :
    (d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) * ((d.β : ℂ) * ∑ j, ∑ x, ∑ y, d.G a x *
        ((((Pi.single j (1 : ℝ) : Site L → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n j x) * d.G x y *
        ((((Pi.single j (1 : ℝ) : Site L → ℝ) y : ℝ) : ℂ) - (d.β : ℂ) * n j y) * d.G y b) *
        (Real.sqrt (d.y b) : ℂ) =
      (d.C * d.B * d.C) a b + ∑ j, d.C a j * (d.ν j / (d.y j : ℂ)) * d.C j b := by
  have hW := fun j => regResponse_W_X d hm hβ hy hsym hdet j (h1 j)
  have hs : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  have hσ : ∀ x, (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := fun x => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
  rw [regResponse_CBC]
  simp_rw [← regResponse_ZZ d hm hβ hy hGν]
  rw [← Finset.sum_add_distrib]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hW j x, hW j y]
  simp only [regResponse_C_apply]
  rw [← hσ x, ← hσ y, ← hs]
  ring

/-- The drift of the root field: `∂_s ν_a + (β/2) ∑_j ∂²_j ν_a = y_a v_a`. -/
private theorem regResponse_alg_v (d : RespData L) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a)
    (hsym : ∀ a b, d.G b a = d.G a b) (hdet : IsUnit (1 - d.Qd).det)
    (hGν : ∀ a, d.G a a = d.ν a) {n₁ n₂ : Site L → Site L → ℂ} {ns : Site L → ℂ}
    (h1 : ∀ j a, n₁ j a = -∑ x, d.G a x *
      ((((Pi.single j (1 : ℝ) : Site L → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n₁ j x) * d.G x a)
    (h2 : ∀ j a, n₂ j a = 2 * (∑ x, ∑ y, d.G a x *
        ((((Pi.single j (1 : ℝ) : Site L → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n₁ j x) * d.G x y *
        ((((Pi.single j (1 : ℝ) : Site L → ℝ) y : ℝ) : ℂ) - (d.β : ℂ) * n₁ j y) * d.G y a) +
      ∑ x, d.G a x * ((d.β : ℂ) * n₂ j x) * d.G x a)
    (hs : ∀ a, ns a = -∑ x, d.G a x * ((d.β : ℂ) * d.ν x - (d.β : ℂ) * ns x) * d.G x a)
    (a : Site L) :
    ns a + ((d.β / 2 : ℝ) : ℂ) * ∑ j, n₂ j a = (d.y a : ℂ) * d.v a := by
  set T : Site L → Site L → ℂ := fun j a => ∑ x, ∑ y, d.G a x *
    ((((Pi.single j (1 : ℝ) : Site L → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n₁ j x) * d.G x y *
    ((((Pi.single j (1 : ℝ) : Site L → ℝ) y : ℝ) : ℂ) - (d.β : ℂ) * n₁ j y) * d.G y a with hT
  set Lv : Site L → ℂ := fun a => ns a + ((d.β / 2 : ℝ) : ℂ) * ∑ j, n₂ j a with hL
  have hyc : ∀ a, (d.y a : ℂ) ≠ 0 := fun a => Complex.ofReal_ne_zero.mpr (hy a).ne'
  have hb : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hσ : ∀ x, (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := fun x => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
  -- the equations in `Q`-form
  have hs' : ∀ a, ns a = -(∑ x, (d.β : ℂ) * d.G a x ^ 2 * d.ν x) +
      ∑ x, (d.β : ℂ) * d.G a x ^ 2 * ns x := fun a => by
    rw [hs a, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [hsym a x]; ring
  have h2' : ∀ j a, n₂ j a = 2 * T j a + ∑ x, (d.β : ℂ) * d.G a x ^ 2 * n₂ j x := fun j a => by
    rw [h2 j a]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [hsym a x]; ring
  -- `L − QL`
  have hLQ : ∀ a, Lv a - ∑ x, (d.β : ℂ) * d.G a x ^ 2 * Lv x =
      -(∑ x, (d.β : ℂ) * d.G a x ^ 2 * d.ν x) + (d.β : ℂ) * ∑ j, T j a := fun a => by
    have e1 : ∑ x, (d.β : ℂ) * d.G a x ^ 2 * Lv x = (∑ x, (d.β : ℂ) * d.G a x ^ 2 * ns x) +
        ((d.β / 2 : ℝ) : ℂ) * ∑ j, ∑ x, (d.β : ℂ) * d.G a x ^ 2 * n₂ j x := by
      simp only [hL, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
    have e2 : ∑ j, n₂ j a = 2 * (∑ j, T j a) + ∑ j, ∑ x, (d.β : ℂ) * d.G a x ^ 2 * n₂ j x := by
      simp only [h2' _ a, Finset.sum_add_distrib, Finset.mul_sum]
    rw [e1, show Lv a = ns a + ((d.β / 2 : ℝ) : ℂ) * ∑ j, n₂ j a from rfl, e2, hs' a]
    push_cast
    ring
  -- the second-order term through `K`
  have hK : ∀ a, (d.β : ℂ) * ∑ j, T j a = (d.C * d.B * d.C) a a / ((d.β : ℂ) * (d.y a : ℂ)) +
      ∑ x, (d.β : ℂ) * d.G a x ^ 2 * d.ν x := fun a => by
    have hk := regResponse_alg_K d hm hβ hy hsym hdet hGν h1 a a
    have e : ∑ j, d.C a j * (d.ν j / (d.y j : ℂ)) * d.C j a =
        (d.β : ℂ) * (d.y a : ℂ) * ∑ x, (d.β : ℂ) * d.G a x ^ 2 * d.ν x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [regResponse_C_apply]
      rw [hsym a x]
      have := hyc x
      field_simp
      rw [← hσ x, ← hσ a]
      ring
    rw [e] at hk
    have hya := hyc a
    rw [div_add' _ _ _ (mul_ne_zero hb hya), eq_div_iff (mul_ne_zero hb hya)]
    rw [← hσ a] at hk ⊢
    linear_combination hk
  -- `(1 − 𝒬)(L/y) = g`
  set w : Site L → ℂ := fun a => Lv a / (d.y a : ℂ) with hw
  have hQw : (1 - d.Qd) *ᵥ w = d.gd := by
    funext b
    have hsum : ∑ x, d.Qd b x * w x = (∑ x, (d.β : ℂ) * d.G b x ^ 2 * Lv x) / (d.y b : ℂ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [RespData.Qd, of_apply, hw]
      have := hyc x
      have := hyc b
      push_cast
      field_simp
    rw [sub_mulVec, one_mulVec, Pi.sub_apply, show (d.Qd *ᵥ w) b = ∑ x, d.Qd b x * w x from rfl,
      hsum, hw]
    simp only
    rw [← sub_div, hLQ b, ← sub_eq_neg_add, hK b]
    simp only [RespData.gd]
    rw [regResponse_mmass d hm]
    have := hyc b
    push_cast
    field_simp
    ring
  have hwv : w = d.v := by
    have hSQ : d.S * (1 - d.Qd) = 1 := nonsing_inv_mul _ hdet
    calc w = (d.S * (1 - d.Qd)) *ᵥ w := by rw [hSQ, one_mulVec]
      _ = d.S *ᵥ ((1 - d.Qd) *ᵥ w) := (mulVec_mulVec _ _ _).symm
      _ = d.v := by rw [hQw]; rfl
  rw [← hwv, hw]
  simp only [hL]
  field_simp [hyc a]

/-- `ξ(j) = Z(j) − u(j)`. -/
private theorem regResponse_xi (d : RespData L) (hdet : IsUnit (1 - d.Qd).det) (j : Site L) :
    d.ξ j = d.Zdir j - d.u j := by
  have hSQ : d.S * (1 - d.Qd) = 1 := nonsing_inv_mul _ hdet
  have hZ : d.Zdir j = (1 - d.Qd) *ᵥ d.Zdir j + d.Qd *ᵥ d.Zdir j := by
    rw [sub_mulVec, one_mulVec, sub_add_cancel]
  simp only [RespData.ξ, RespData.u]
  conv_lhs => rw [hZ]
  rw [mulVec_add, mulVec_mulVec, hSQ, one_mulVec, mulVec_mulVec, sub_neg_eq_add]

/-- The drift of the resolvent in `C`-form: `β √y_a (𝓛G)_ab √y_b = (C𝒱C)_ab`. -/
private theorem regResponse_alg_V (d : RespData L) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a)
    (hsym : ∀ a b, d.G b a = d.G a b) (hdet : IsUnit (1 - d.Qd).det)
    (hGν : ∀ a, d.G a a = d.ν a) {n₁ n₂ : Site L → Site L → ℂ} {ns : Site L → ℂ}
    (h1 : ∀ j a, n₁ j a = -∑ x, d.G a x *
      ((((Pi.single j (1 : ℝ) : Site L → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n₁ j x) * d.G x a)
    (h2 : ∀ j a, n₂ j a = 2 * (∑ x, ∑ y, d.G a x *
        ((((Pi.single j (1 : ℝ) : Site L → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n₁ j x) * d.G x y *
        ((((Pi.single j (1 : ℝ) : Site L → ℝ) y : ℝ) : ℂ) - (d.β : ℂ) * n₁ j y) * d.G y a) +
      ∑ x, d.G a x * ((d.β : ℂ) * n₂ j x) * d.G x a)
    (hs : ∀ a, ns a = -∑ x, d.G a x * ((d.β : ℂ) * d.ν x - (d.β : ℂ) * ns x) * d.G x a)
    (a b : Site L) :
    (d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) *
      (-(∑ x, d.G a x * ((d.β : ℂ) * d.ν x - (d.β : ℂ) * ns x) * d.G x b) +
        ((d.β / 2 : ℝ) : ℂ) * ∑ j, (2 * (∑ x, ∑ y, d.G a x *
          ((((Pi.single j (1 : ℝ) : Site L → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n₁ j x) * d.G x y *
          ((((Pi.single j (1 : ℝ) : Site L → ℝ) y : ℝ) : ℂ) - (d.β : ℂ) * n₁ j y) * d.G y b) +
        ∑ x, d.G a x * ((d.β : ℂ) * n₂ j x) * d.G x b)) * (Real.sqrt (d.y b) : ℂ) =
      (d.C * d.Vc * d.C) a b := by
  have hv := regResponse_alg_v d hm hβ hy hsym hdet hGν h1 h2 hs
  have hK := regResponse_alg_K d hm hβ hy hsym hdet hGν h1 a b
  have hσ : ∀ x, (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := fun x => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
  have hyc : ∀ a, (d.y a : ℂ) ≠ 0 := fun a => Complex.ofReal_ne_zero.mpr (hy a).ne'
  have hVc : (d.C * d.Vc * d.C) a b = (d.C * diagonal d.v * d.C) a b + (d.C * d.B * d.C) a b := by
    rw [RespData.Vc, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
  have e1 : ∑ j, ∑ x, d.G a x * ((d.β : ℂ) * n₂ j x) * d.G x b =
      ∑ x, d.G a x * ((d.β : ℂ) * ∑ j, n₂ j x) * d.G x b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  have hin : -(∑ x, d.G a x * ((d.β : ℂ) * d.ν x - (d.β : ℂ) * ns x) * d.G x b) +
      ((d.β / 2 : ℝ) : ℂ) * ∑ j, (2 * (∑ x, ∑ y, d.G a x *
          ((((Pi.single j (1 : ℝ) : Site L → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n₁ j x) * d.G x y *
          ((((Pi.single j (1 : ℝ) : Site L → ℝ) y : ℝ) : ℂ) - (d.β : ℂ) * n₁ j y) * d.G y b) +
        ∑ x, d.G a x * ((d.β : ℂ) * n₂ j x) * d.G x b) =
      -(∑ x, d.G a x * ((d.β : ℂ) * d.ν x) * d.G x b) +
        (∑ x, d.G a x * ((d.β : ℂ) * ((d.y x : ℂ) * d.v x)) * d.G x b) +
        (d.β : ℂ) * ∑ j, ∑ x, ∑ y, d.G a x *
          ((((Pi.single j (1 : ℝ) : Site L → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n₁ j x) * d.G x y *
          ((((Pi.single j (1 : ℝ) : Site L → ℝ) y : ℝ) : ℂ) - (d.β : ℂ) * n₁ j y) * d.G y b := by
    simp only [← hv]
    rw [Finset.sum_add_distrib, e1, ← Finset.mul_sum]
    have e2 : ∑ x, d.G a x * ((d.β : ℂ) * (ns x + ((d.β / 2 : ℝ) : ℂ) * ∑ j, n₂ j x)) * d.G x b =
        (∑ x, d.G a x * ((d.β : ℂ) * ns x) * d.G x b) +
          ((d.β / 2 : ℝ) : ℂ) * ∑ x, d.G a x * ((d.β : ℂ) * ∑ j, n₂ j x) * d.G x b := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    have e3 : ∑ x, d.G a x * ((d.β : ℂ) * d.ν x - (d.β : ℂ) * ns x) * d.G x b =
        (∑ x, d.G a x * ((d.β : ℂ) * d.ν x) * d.G x b) -
          ∑ x, d.G a x * ((d.β : ℂ) * ns x) * d.G x b := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e2, e3]
    push_cast
    ring
  have eA : (d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) * (∑ x, d.G a x * ((d.β : ℂ) * d.ν x) * d.G x b) *
      (Real.sqrt (d.y b) : ℂ) = ∑ x, d.C a x * (d.ν x / (d.y x : ℂ)) * d.C x b := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [regResponse_C_apply]
    have := hyc x
    field_simp
    rw [← hσ x]
    ring
  have eB : (d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) *
      (∑ x, d.G a x * ((d.β : ℂ) * ((d.y x : ℂ) * d.v x)) * d.G x b) * (Real.sqrt (d.y b) : ℂ) =
      (d.C * diagonal d.v * d.C) a b := by
    rw [regResponse_mdm_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [regResponse_C_apply]
    rw [← hσ x]
    ring
  rw [hin, hVc]
  linear_combination -eA + eB + hK


/-- The noise coefficients and the generator of `𝔪G_ik` at `p = (Z, s)`. -/
private theorem regResponse_vals (Y E δ γ : ℝ) (v₀ a : Site L → ℝ) (hY : 0 < Y) (hδ : 0 < δ)
    (hγ : 0 < γ) (ha : ∀ x, 0 ≤ a x)
    (p : (Site L → ℝ) × ℝ) (i k : Site L) :
    (∀ j, noiseCoef γ (fun p' => ((1 / γ : ℝ) : ℂ) * (regResponse_st Y E δ γ v₀ a p').G i k) p j =
      (Real.sqrt (remVar γ p.2) : ℂ) * (((1 / γ : ℝ) : ℂ) *
          -∑ x, (regResponse_st Y E δ γ v₀ a p).G i x *
        ((((Pi.single j (1 : ℝ) : Site L → ℝ) x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) *
          fderiv ℝ (fun Z => (regResponse_st Y E δ γ v₀ a (Z, p.2)).ν x) p.1 (Pi.single j 1)) *
        (regResponse_st Y E δ γ v₀ a p).G x k)) ∧
    gen γ (fun p' => ((1 / γ : ℝ) : ℂ) * (regResponse_st Y E δ γ v₀ a p').G i k) p =
      ((1 / γ : ℝ) : ℂ) * (-(∑ x, (regResponse_st Y E δ γ v₀ a p).G i x * ((remVar γ p.2 : ℂ) *
          (regResponse_st Y E δ γ v₀ a p).ν x -
        (remVar γ p.2 : ℂ) * deriv (fun s => (regResponse_st Y E δ γ v₀ a (p.1, s)).ν x) p.2) *
            (regResponse_st Y E δ γ v₀ a p).G x k) +
      ((remVar γ p.2 / 2 : ℝ) : ℂ) * ∑ j, (2 * (∑ x, ∑ y, (regResponse_st Y E δ γ v₀ a p).G i x *
          ((((Pi.single j (1 : ℝ) : Site L → ℝ) x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) *
            fderiv ℝ (fun Z => (regResponse_st Y E δ γ v₀ a (Z, p.2)).ν x) p.1 (Pi.single j 1)) *
          (regResponse_st Y E δ γ v₀ a p).G x y *
          ((((Pi.single j (1 : ℝ) : Site L → ℝ) y : ℝ) : ℂ) - (remVar γ p.2 : ℂ) *
            fderiv ℝ (fun Z => (regResponse_st Y E δ γ v₀ a (Z, p.2)).ν y) p.1 (Pi.single j 1)) *
          (regResponse_st Y E δ γ v₀ a p).G y k) +
        ∑ x, (regResponse_st Y E δ γ v₀ a p).G i x * ((remVar γ p.2 : ℂ) *
          iteratedFDeriv ℝ 2 (fun Z => (regResponse_st Y E δ γ v₀ a (Z, p.2)).ν x) p.1
              (fun _ => Pi.single j 1)) *
          (regResponse_st Y E δ γ v₀ a p).G x k)) := by
  set m : ℂ := ((1 / γ : ℝ) : ℂ) with hmdef
  have hF : ContDiffAt ℝ 2 (fun p' => m * (regResponse_st Y E δ γ v₀ a p').G i k) p :=
    contDiffAt_const.mul (regResponse_G_smooth Y E δ γ v₀ a hY hδ hγ ha p i k)
  have h := fun j => regResponse_jet_vals hF j (regResponse_jet_const_mul m
    (regResponse_jet_G Y E δ γ v₀ a hY hδ hγ ha p j
        (regResponse_jet_nu Y E δ γ v₀ a hY hδ hγ ha p j) i k))
  have hs := ((regResponse_s_eqs Y E δ γ v₀ a hY hδ hγ ha p
      (regResponse_hasDeriv_s Y E δ γ v₀ a hY hδ hγ ha p)).1 i k).const_mul m
  refine ⟨fun j => by simp only [noiseCoef, (h j).1], ?_⟩
  simp only [gen, hs.deriv, fun j => (h j).2]
  rw [← Finset.mul_sum]
  ring

/-- The noise of `𝔪G` in the direction `j` is the matrix `noiseG` of §9.1.9. -/
private theorem regResponse_noise_conv (d : RespData L) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (hsym : ∀ a b, d.G b a = d.G a b) (hdet : IsUnit (1 - d.Qd).det)
    (j : Site L) {n : Site L → ℂ}
    (h1 : ∀ a, n a = -∑ x, d.G a x * ((((Pi.single j (1 : ℝ) : Site L → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) *
        n x) * d.G x a)
    (x y : Site L) :
    (Real.sqrt d.β : ℂ) * ((d.m : ℂ) * -∑ k, d.G x k *
      ((((Pi.single j (1 : ℝ) : Site L → ℝ) k : ℝ) : ℂ) - (d.β : ℂ) * n k) * d.G k y) =
      noiseG d j x y := by
  have hs : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  have hmh : (d.m : ℂ) * (d.h : ℂ) = (d.β : ℂ) := by
    rw [RespData.h]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hm.ne']
  rw [noiseG, gPr, Matrix.neg_apply, regResponse_mdm_apply, mul_neg, mul_neg, neg_inj,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [regResponse_W_X d hm hβ hy hsym hdet j h1 k, regResponse_xi d hdet j]
  simp only [Matrix.smul_apply, smul_eq_mul, Pi.sub_apply]
  push_cast
  linear_combination ((d.m : ℂ) * d.G x k * (d.y k : ℂ) * (d.Zdir j k - d.u j k) * d.G k y) *
    hs - ((d.m : ℂ) * d.G x k * (d.y k : ℂ) * (d.Zdir j k - d.u j k) * d.G k y) * hmh

/-- If `β√y_x L √y_y = (C𝒱C)_xy`, then `𝔪L` is the drift entry `(G'R₀𝒱R₀G')_xy` of §9.1.9. -/
private theorem regResponse_drift_conv (d : RespData L) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (x y : Site L) {Lg : ℂ}
    (h : (d.β : ℂ) * (Real.sqrt (d.y x) : ℂ) * Lg * (Real.sqrt (d.y y) : ℂ) =
      (d.C * d.Vc * d.C) x y) :
    (d.m : ℂ) * Lg = driftG d x y := by
  set Dy : Matrix (Site L) (Site L) ℂ := diagonal fun k => (Real.sqrt (d.y k) : ℂ) with hDy
  have hh : 0 ≤ d.h := (div_pos hβ hm).le
  have hR : rootR d = ((Real.sqrt d.h : ℝ) : ℂ) • Dy := by
    ext i k
    by_cases hik : i = k
    · subst hik
      simp [rootR, hDy, Real.sqrt_mul hh]
    · simp [rootR, hDy, hik]
  have hC : d.C = (d.β : ℂ) • (Dy * d.G * Dy) := by
    ext i k
    simp only [RespData.C, of_apply, hDy, Matrix.smul_apply, mul_diagonal, diagonal_mul,
      smul_eq_mul]
    ring
  have hsq : (Real.sqrt d.h : ℂ) * (Real.sqrt d.h : ℂ) = (d.h : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hh]
  have hmh : (d.m : ℂ) * (d.h : ℂ) = (d.β : ℂ) := by
    rw [RespData.h]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hm.ne']
  have key : (d.β : ℂ) • (Dy * driftG d * Dy) = (d.m : ℂ) • (d.C * d.Vc * d.C) := by
    rw [driftG, gPr, hR, hC]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    congr 1
    linear_combination ((d.β : ℂ) * (d.m : ℂ)) * (d.m : ℂ) * hsq + (d.β : ℂ) * (d.m : ℂ) * hmh
  have hent : ∀ M : Matrix (Site L) (Site L) ℂ,
      (Dy * M * Dy) x y = (Real.sqrt (d.y x) : ℂ) * M x y * (Real.sqrt (d.y y) : ℂ) :=
    fun M => by simp [hDy, mul_diagonal, diagonal_mul]
  have k2 := congrFun (congrFun key x) y
  simp only [Matrix.smul_apply, smul_eq_mul, hent] at k2
  have hβc : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hsx : (Real.sqrt (d.y x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hy x)).ne'
  have hsy : (Real.sqrt (d.y y) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hy y)).ne'
  have hne : (d.β : ℂ) * (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y y) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hβc hsx) hsy
  refine mul_left_cancel₀ hne ?_
  linear_combination (d.m : ℂ) * h - k2


/-- (40.9) [ct:response]: the noise of `𝔪G` in the direction `i` is `−𝔪G R[ξ(i)]R 𝔪G` and its drift
is `𝔪 G R𝒱R G`, with `ξ`, `𝒱` the objects of (5.12) at the regularized state. -/
theorem ct_response (Y E δ γ : ℝ) (v₀ a : Site L → ℝ) (hY : 0 < Y) (hδ : 0 < δ) (hγ : 0 < γ)
    (ha : ∀ x, 0 ≤ a x) (Z : Site L → ℝ) (s : ℝ) (x y : Site L) :
    (∀ i, noiseCoef γ (fun p => ((ctSt Y E δ γ v₀ a p.2 p.1).m : ℂ) *
        (ctSt Y E δ γ v₀ a p.2 p.1).G x y) (Z, s) i =
      noiseG (ctSt Y E δ γ v₀ a s Z) i x y) ∧
    gen γ (fun p => ((ctSt Y E δ γ v₀ a p.2 p.1).m : ℂ) * (ctSt Y E δ γ v₀ a p.2 p.1).G x y)
        (Z, s) =
      driftG (ctSt Y E δ γ v₀ a s Z) x y := by
  have hfun : (fun p : (Site L → ℝ) × ℝ => ((ctSt Y E δ γ v₀ a p.2 p.1).m : ℂ) *
      (ctSt Y E δ γ v₀ a p.2 p.1).G x y) =
      fun p' => ((1 / γ : ℝ) : ℂ) * (regResponse_st Y E δ γ v₀ a p').G x y := rfl
  have hd : ctSt Y E δ γ v₀ a s Z = regResponse_st Y E δ γ v₀ a (Z, s) := rfl
  rw [hfun, hd]
  set p : (Site L → ℝ) × ℝ := (Z, s) with hpdef
  obtain ⟨-, -, hy, hsym, hGν, hdet⟩ := regResponse_facts Y E δ γ v₀ a hY hδ hγ ha p
  have hm : 0 < (regResponse_st Y E δ γ v₀ a p).m := one_div_pos.mpr hγ
  have hβ : 0 < (regResponse_st Y E δ γ v₀ a p).β := mul_pos hγ (Real.exp_pos _)
  have hZ := fun j => regResponse_Z_eqs Y E δ γ v₀ a hY hδ hγ ha p j
      (regResponse_jet_nu Y E δ γ v₀ a hY hδ hγ ha p j)
  have hS := regResponse_s_eqs Y E δ γ v₀ a hY hδ hγ ha p
      (regResponse_hasDeriv_s Y E δ γ v₀ a hY hδ hγ ha p)
  obtain ⟨hn, hg⟩ := regResponse_vals Y E δ γ v₀ a hY hδ hγ ha p x y
  refine ⟨fun i => ?_, ?_⟩
  · rw [hn i]
    exact regResponse_noise_conv _ hm hβ hy hsym hdet i (hZ i).1 x y
  · rw [hg]
    exact regResponse_drift_conv _ hm hβ hy x y (regResponse_alg_V _ hm hβ hy hsym hdet hGν
      (fun j => (hZ j).1) (fun j => (hZ j).2) hS.2 x y)

end Anderson2D.Native
