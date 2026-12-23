module

public import Anderson2D.Flow.Response
public import Anderson2D.Grid.Space

/-!
# The root field on the domain of gapped states

The state Hamiltonian `H = A + diag Z`, gapped positive roots, the domain `𝒰` of states `(Z, s)`
with a gapped positive root at `β = γ e^{−s}`, the root field on `𝒰`, and the frozen data of a
state. On `𝒰` the root field is the unique gapped positive root; `𝒰` is open, the root field is
smooth on `𝒰` and Borel on all states.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D.Grid

noncomputable section

namespace Anderson2D.Flow

variable {l : ℕ} [NeZero l]

/-- `H = A + diag Z`: the hopping matrix shifted by the diagonal potential `Z`. -/
def respHam (Z : Site l → ℝ) : Matrix (Site l) (Site l) ℂ :=
  hopping l + diagonal fun x => ((Z x : ℝ) : ℂ)

/-- A positive root of (4.2) with the analytic gap `‖Q‖ ≤ q`, `0 ≤ q < 1`. -/
def IsGappedRoot (H : Matrix (Site l) (Site l) ℂ) (E β q : ℝ) (ν : Site l → ℂ) : Prop :=
  IsPositiveRoot H E β ν ∧ 0 ≤ q ∧ q < 1 ∧
    AnalyticGap (analyticQ (fieldPencil H E β ν)⁻¹ β) q

/-- The domain `𝒰` of states `(Z, s)` with a gapped positive root at `β = γ e^{−s}`. -/
def rootDomain (E γ : ℝ) : Set ((Site l → ℝ) × ℝ) :=
  {p | ∃ ν q, IsGappedRoot (respHam p.1) E (remVar γ p.2) q ν}

/-- The root field: the gapped positive root on `𝒰`, `0` off `𝒰` (§5.2.2). -/
def rootField (E γ : ℝ) (p : (Site l → ℝ) × ℝ) : Site l → ℂ := by
  classical
  exact if h : p ∈ rootDomain E γ then (show ∃ ν q, _ from h).choose else 0

/-- The resolvent `G = (H − E − β[ν])⁻¹` at the state `p`. -/
def stateG (E γ : ℝ) (p : (Site l → ℝ) × ℝ) : Matrix (Site l) (Site l) ℂ :=
  (fieldPencil (respHam p.1) E (remVar γ p.2) (rootField E γ p))⁻¹


/-- The data of the state `p`: `𝔪 = 1/γ`, `β = γ e^{−s}`. -/
def stateData (E γ : ℝ) (p : (Site l → ℝ) × ℝ) : RespData l :=
  ⟨1 / γ, remVar γ p.2, stateG E γ p, rootField E γ p⟩

/-- The hopping matrix is Hermitian. -/
private theorem rootField_hopping_herm : (hopping l).IsHermitian := by
  refine Matrix.IsHermitian.ext fun x y => ?_
  have h₁ : ∀ e : Site l, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site l, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [hopping, Matrix.of_apply, star_add, apply_ite star, star_one, star_zero, h₁, h₂]
  ring

/-- `A + diag Z` is Hermitian. -/
private theorem rootField_herm (Z : Site l → ℝ) : (respHam Z).IsHermitian :=
  rootField_hopping_herm.add
    (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

/-- `A + diag Z` has real entries. -/
private theorem rootField_real (Z : Site l → ℝ) : ∀ x z, (respHam Z x z).im = 0 := by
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

/-- `β = γ e^{−s}` is positive for `γ > 0`. -/
private theorem rootField_remVar_pos {γ : ℝ} (hγ : 0 < γ) (s : ℝ) : 0 < remVar γ s :=
  mul_pos hγ (Real.exp_pos _)

/-- Uniqueness: on `𝒰` the root field is the gapped positive root. -/
theorem rootField_eq {E γ q : ℝ} {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (hν : IsGappedRoot (respHam p.1) E (remVar γ p.2) q ν) (hγ : 0 < γ) :
    p ∈ rootDomain E γ ∧ rootField E γ p = ν := by
  have hmem : p ∈ rootDomain E γ := ⟨ν, q, hν⟩
  refine ⟨hmem, ?_⟩
  obtain ⟨q', hq'⟩ := hmem.choose_spec
  unfold rootField
  rw [dite_eq_left_of_eq_true (eq_true hmem)]
  exact positiveRoot_unique (rootField_herm p.1) (rootField_real p.1)
    (rootField_remVar_pos hγ p.2) ⟨hν.2.1, hν.2.2.1⟩ hν.1 hν.2.2.2 hq'.1

/-- The row bound `∑_x |(M v)_x|² ≤ (∑_{x,z} |M_xz|²) ∑_z |v_z|²` (Frobenius). -/
private theorem rootField_frob (M : Matrix (Site l) (Site l) ℂ) (v : Site l → ℂ) :
    ∑ x, ‖(M *ᵥ v) x‖ ^ 2 ≤ (∑ x, ∑ z, ‖M x z‖ ^ 2) * ∑ z, ‖v z‖ ^ 2 := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  have h1 : ‖(M *ᵥ v) x‖ ≤ ∑ z, ‖M x z‖ * ‖v z‖ := by
    simp only [mulVec, dotProduct]
    refine (norm_sum_le _ _).trans_eq ?_
    exact Finset.sum_congr rfl fun z _ => norm_mul _ _
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- A perturbation of small Frobenius norm keeps an analytic gap below `1`. -/
private theorem rootField_gap_perturb {Q Q' : Matrix (Site l) (Site l) ℂ} {q₀ t ε : ℝ}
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
  have hfro := rootField_frob (Q' - Q) v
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
private theorem rootField_local {E γ : ℝ} (hγ : 0 < γ) {p₀ : (Site l → ℝ) × ℝ}
    (hp₀ : p₀ ∈ rootDomain E γ) :
    ∃ g : (Site l → ℝ) × ℝ → (Site l → ℂ), ContDiffAt ℝ (⊤ : ℕ∞) g p₀ ∧
      ∀ᶠ p in nhds p₀, p ∈ rootDomain E γ ∧ rootField E γ p = g p := by
  obtain ⟨ν₀, q₀, hr, hq0, hq1, hgap⟩ := hp₀
  set Z₀ := p₀.1
  set β₀ := remVar γ p₀.2
  have hβ₀ : 0 < β₀ := rootField_remVar_pos hγ p₀.2
  obtain ⟨U, hU, f, hf, hf0, hfr⟩ :=
    positiveRoot_localBranch (rootField_herm Z₀) (rootField_real Z₀) hβ₀ ⟨hq0, hq1⟩ hr hgap
  set Ψ : (Site l → ℝ) × ℝ → (Site l → ℝ) × ℝ := fun p => (p.1 - Z₀, remVar γ p.2) with hΨdef
  have hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ :=
    (contDiff_fst.sub contDiff_const).prodMk
      (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))
  have hΨ0 : Ψ p₀ = (0, β₀) := by simp [hΨdef, β₀, Z₀]
  have hU' : U ∈ nhds (Ψ p₀) := by rwa [hΨ0]
  have hUΨ : ∀ᶠ p in nhds p₀, Ψ p ∈ U := hΨ.continuous.continuousAt.preimage_mem_nhds hU'
  have hH : ∀ p : (Site l → ℝ) × ℝ,
      respHam Z₀ + diagonal (fun x => (((Ψ p).1 x : ℝ) : ℂ)) = respHam p.1 := fun p => by
    ext x z
    by_cases h : x = z
    · subst h
      simp [respHam, hΨdef]
    · simp [respHam, hΨdef, diagonal_apply_ne _ h]
  have hroot : ∀ᶠ p in nhds p₀, IsPositiveRoot (respHam p.1) E (remVar γ p.2) (f (Ψ p)) :=
    hUΨ.mono fun p hp => by
      have := hfr _ hp
      rwa [hH] at this
  -- continuity of `Q` along the branch
  set K : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ :=
    fun p => fieldPencil (respHam p.1) E (remVar γ p.2) (f (Ψ p)) with hKdef
  set Qp : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ :=
    fun p => analyticQ (K p)⁻¹ (remVar γ p.2) with hQdef
  have hfΨ : f (Ψ p₀) = ν₀ := by rw [hΨ0, hf0]
  have hK0 : K p₀ = fieldPencil (respHam Z₀) E β₀ ν₀ := by simp only [hKdef, hfΨ, Z₀, β₀]
  have hQ0 : Qp p₀ = analyticQ (fieldPencil (respHam Z₀) E β₀ ν₀)⁻¹ β₀ := by
    simp only [hQdef, hK0, β₀]
  have hfc : ContinuousAt (fun p => f (Ψ p)) p₀ :=
    ((hf.contDiffAt hU').continuousAt).comp hΨ.continuous.continuousAt
  have hβc : Continuous fun p : (Site l → ℝ) × ℝ => remVar γ p.2 :=
    continuous_const.mul (Real.continuous_exp.comp continuous_snd.neg)
  have hHc : Continuous fun p : (Site l → ℝ) × ℝ => respHam p.1 :=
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
    rootField_gap_perturb (by rw [hQ0]; exact hgap) ht hε.le h2.le
  exact rootField_eq ⟨h1, hq'0, hq'1, hg⟩ hγ

/-- `𝒰` is open, the root field is smooth on `𝒰` and Borel on all states. -/
theorem rootField_smooth (E γ : ℝ) (hγ : 0 < γ) :
    IsOpen (rootDomain (l := l) E γ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (rootField (l := l) E γ) (rootDomain E γ) ∧
      Measurable (rootField (l := l) E γ) := by
  have hopen : IsOpen (rootDomain (l := l) E γ) := by
    refine isOpen_iff_mem_nhds.mpr fun p₀ hp₀ => ?_
    obtain ⟨g, -, hg⟩ := rootField_local hγ hp₀
    exact Filter.mem_of_superset hg fun p hp => hp.1
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) (rootField (l := l) E γ) (rootDomain E γ) := by
    intro p₀ hp₀
    obtain ⟨g, hgc, hg⟩ := rootField_local hγ hp₀
    exact (hgc.congr_of_eventuallyEq (hg.mono fun p hp => hp.2)).contDiffWithinAt
  refine ⟨hopen, hsmooth, ?_⟩
  classical
  have he : rootField (l := l) E γ = (rootDomain E γ).piecewise (rootField E γ) 0 := by
    funext p
    by_cases hp : p ∈ rootDomain (l := l) E γ
    · simp [Set.piecewise, hp]
    · simp only [Set.piecewise, hp, ite_false, Pi.zero_apply]
      unfold rootField
      rw [dite_eq_right_of_eq_false (eq_false hp)]
  rw [he]
  exact hsmooth.continuousOn.measurable_piecewise continuousOn_const hopen.measurableSet

end Anderson2D.Flow
