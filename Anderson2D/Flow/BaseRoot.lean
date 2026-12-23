module

public import Anderson2D.Flow.MassMaximal
public import Anderson2D.Flow.RootField

/-!
# The §5 objects for a general real symmetric base matrix

The base matrix `H₀ + diag Z` of §9.1.1 with `H₀` real symmetric: its root domain, root field,
resolvent, state data and the §5 guard, as primed successors of the objects for `A + diag Z`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace Anderson2D.Flow

variable {l : ℕ} [NeZero l]

/-- `H₀` is real symmetric: Hermitian with real entries (§9.1.1). -/
def RealSym (H0 : Matrix (Site l) (Site l) ℂ) : Prop :=
  H0.IsHermitian ∧ ∀ x z, (H0 x z).im = 0

/-- `H = H₀ + diag Z`: the base matrix shifted by the diagonal potential `Z`. -/
def respHam' (H0 : Matrix (Site l) (Site l) ℂ) (Z : Site l → ℝ) : Matrix (Site l) (Site l) ℂ :=
  H0 + diagonal fun x => ((Z x : ℝ) : ℂ)

/-- The domain of states `(Z, s)` with a gapped positive root of (4.2) for `H₀ + diag Z` at
`β = γe^{−s}`. -/
def rootDomain' (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) : Set ((Site l → ℝ) × ℝ) :=
  {p | ∃ ν q, IsGappedRoot (respHam' H0 p.1) E (remVar γ p.2) q ν}

/-- The root field for `H₀ + diag Z`: the gapped positive root on the domain, `0` off it. -/
def rootField' (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (p : (Site l → ℝ) × ℝ) :
    Site l → ℂ := by
  classical
  exact if h : p ∈ rootDomain' H0 E γ then (show ∃ ν q, _ from h).choose else 0

/-- The resolvent `G = (H₀ + diag Z − E − β diag ν)⁻¹` at the state `p`. -/
def stateG' (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (p : (Site l → ℝ) × ℝ) :
    Matrix (Site l) (Site l) ℂ :=
  (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p))⁻¹

/-- The data of the state `p` for `H₀ + diag Z`: `𝔪 = 1/γ`, `β = γe^{−s}`. -/
def stateData' (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (p : (Site l → ℝ) × ℝ) :
    RespData l :=
  ⟨1 / γ, remVar γ p.2, stateG' H0 E γ p, rootField' H0 E γ p⟩

/-- The §5 guard at node `k` for `H₀ + diag Z`, as a set of potentials. -/
def respGuardSet' {n : ℕ} (H0 : Matrix (Site l) (Site l) ℂ) (E γ q J Ac KV KI V : ℝ) (kI : ℕ)
    (g : GridNodes n) (k : ℕ) : Set (Site l → ℝ) :=
  {Z | (Z, gridTime g k) ∈ rootDomain' H0 E γ ∧
    RespGuard (stateData' H0 E γ (Z, gridTime g k)) q J Ac KV KI kI ∧
    FieldCap (stateData' H0 E γ (Z, gridTime g k)) V}

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal is Hermitian. -/
private theorem baseRoot_herm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : (respHam' H0 Z).IsHermitian :=
  hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal has real entries. -/
private theorem baseRoot_real {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : ∀ x z, (respHam' H0 Z x z).im = 0 := by
  intro x z
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [hH.2 x z, h2, add_zero]

/-- `β = γ e^{−s}` is positive for `γ > 0`. -/
private theorem baseRoot_remVar_pos {γ : ℝ} (hγ : 0 < γ) (s : ℝ) : 0 < remVar γ s :=
  mul_pos hγ (Real.exp_pos _)

/-- Uniqueness: on the domain the root field for `H₀ + diag Z` is the gapped positive root. -/
theorem rootField_eq' {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ} {E γ q : ℝ}
    {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ} (hH : RealSym H0)
    (hν : IsGappedRoot (respHam' H0 p.1) E (remVar γ p.2) q ν) (hγ : 0 < γ) :
    p ∈ rootDomain' H0 E γ ∧ rootField' H0 E γ p = ν := by
  have hmem : p ∈ rootDomain' H0 E γ := ⟨ν, q, hν⟩
  refine ⟨hmem, ?_⟩
  obtain ⟨q', hq'⟩ := hmem.choose_spec
  unfold rootField'
  rw [dite_eq_left_of_eq_true (eq_true hmem)]
  exact positiveRoot_unique (baseRoot_herm hH p.1) (baseRoot_real hH p.1)
    (baseRoot_remVar_pos hγ p.2) ⟨hν.2.1, hν.2.2.1⟩ hν.1 hν.2.2.2 hq'.1

end Anderson2D.Flow
