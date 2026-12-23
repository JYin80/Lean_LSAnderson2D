module

public import Anderson2D.Warm.Inverse
public import Anderson2D.Flow.RootField
public import Anderson2D.Grid.Law
public import Anderson2D.Flow.GridStep
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# The positive solution without a gap

One continuation step of the positive root of (4.2), its continuation along the native grid path
from the free root, and the Newton–Kantorovich step under the inverse cap.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-- One continuation step of the positive solution: the unique positive root of (4.2) at the
state `p` within sup-distance `ρ` of `ν₀`, or `none` when there is no unique such root. -/
def contStep (E γ ρ : ℝ) (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ) : Option (Site l → ℂ) := by
  classical
  exact if h : ∃! ν : Site l → ℂ,
      IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν ∧ ∀ x, ‖ν x - ν₀ x‖ ≤ ρ
    then some h.exists.choose else none

section Path

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- The positive solution of Proposition 7 along the native grid path: it starts at the
free root `m` and is continued node by node; `none` once a step fails. -/
def rootPath (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) :
    ℕ → Option (Site l → ℂ)
  | 0 => contStep E γ ρ (gridX g γ 0 ω, gridTime g 0) (fun _ => m)
  | k + 1 => (rootPath E γ ρ m g ω k).bind
      (contStep E γ ρ (gridX g γ (k + 1) ω, gridTime g (k + 1)))

end Path

/-- The continuation near `ν₀` as a function of the potential at time `s` (`0` off its domain). -/
def localRoot (E γ ρ s : ℝ) (ν₀ : Site l → ℂ) (Z : Site l → ℝ) : Site l → ℂ :=
  (contStep E γ ρ (Z, s) ν₀).getD 0

/-! ### The Newton–Kantorovich step

At a positive root `ν₀` with resolvent `G₀` and `Q₀ = β G₀∘G₀`, the Newton map
`T ν = ν − (I − Q₀)⁻¹ (ν − diag (H' − E − β'[ν])⁻¹)` at a nearby state `(Z', s')` is a
`1/2`-contraction on the sup-ball of radius `ρ` around `ν₀` and maps the ball of radius `ρ/2` into
itself (Proposition 7 [cl:out], §13.1). Matrices carry the `ℓ^∞` operator norm. -/

section Step

attribute [local instance] Matrix.linftyOpNormedAddCommGroup

/-- The hopping matrix is Hermitian. -/
private theorem evol_hopping_herm : (hopping l).IsHermitian := by
  refine Matrix.IsHermitian.ext fun x y => ?_
  have h₁ : ∀ e : Site l, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site l, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [hopping, Matrix.of_apply, star_add, apply_ite star, star_one, star_zero, h₁, h₂]
  ring

/-- `A + diag Z` is Hermitian. -/
private theorem evol_herm (Z : Site l → ℝ) : (respHam Z).IsHermitian :=
  evol_hopping_herm.add
    (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

/-- `A + diag Z` has real entries. -/
private theorem evol_real (Z : Site l → ℝ) : ∀ x z, (respHam Z x z).im = 0 := by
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

/-- The number of sites is `l²`. -/
private theorem evol_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

/-- An entry is bounded by the `ℓ^∞` operator norm. -/
private theorem evol_entry_le (A : Matrix (Site l) (Site l) ℂ) (i j : Site l) :
    ‖A i j‖ ≤ ‖A‖ := by
  have h1 : ‖A i j‖₊ ≤ ∑ k, ‖A i k‖₊ :=
    Finset.single_le_sum (f := fun k => ‖A i k‖₊) (fun _ _ => by positivity) (Finset.mem_univ j)
  have h2 : ∑ k, ‖A i k‖₊ ≤ ‖A‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    exact Finset.le_sup (f := fun i => ∑ k, ‖A i k‖₊) (Finset.mem_univ i)
  exact_mod_cast h1.trans h2

/-- Entries bounded by `K` give `‖A‖ ≤ (number of sites) · K`. -/
private theorem evol_norm_le_of_entry {A : Matrix (Site l) (Site l) ℂ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i j, ‖A i j‖ ≤ K) : ‖A‖ ≤ (Fintype.card (Site l) : ℝ) * K := by
  have hc : 0 ≤ (Fintype.card (Site l) : ℝ) * K := by positivity
  have hs : (Finset.univ.sup fun i => ∑ j, ‖A i j‖₊) ≤
      ((Fintype.card (Site l) : ℝ) * K).toNNReal := by
    refine Finset.sup_le fun i _ => ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hc, NNReal.coe_sum]
    calc ∑ j, (‖A i j‖₊ : ℝ) = ∑ j, ‖A i j‖ := rfl
      _ ≤ ∑ _j : Site l, K := Finset.sum_le_sum fun j _ => h i j
      _ = _ := by simp
  rw [Matrix.linfty_opNorm_def]
  exact (NNReal.coe_le_coe.mpr hs).trans_eq (Real.coe_toNNReal _ hc)

/-- `‖ABC‖ ≤ ‖A‖‖B‖‖C‖`. -/
private theorem evol_norm_mul3 (A B C : Matrix (Site l) (Site l) ℂ) :
    ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (Matrix.linfty_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _))

/-- `‖diag(c u)‖ ≤ |c| ‖u‖_∞` for real `c`. -/
private theorem evol_diag_smul (c : ℝ) (u : Site l → ℂ) :
    ‖diagonal (fun z => (c : ℂ) * u z)‖ ≤ |c| * ‖u‖ := by
  rw [Matrix.linfty_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun z => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u z) (abs_nonneg c)

/-- Ward bound at a positive root: `β y_z |G_zx|² ≤ y_x`. -/
private theorem evol_ward {Z : Site l → ℝ} {E β : ℝ} {ν : Site l → ℂ} (hβ : 0 < β)
    (hν : IsPositiveRoot (respHam Z) E β ν) (z x : Site l) :
    β * (ν z).im * ‖(fieldPencil (respHam Z) E β ν)⁻¹ z x‖ ^ 2 ≤ (ν x).im := by
  have hKG : (respHam Z - diagonal (fun z => (E : ℂ) + (β : ℂ) * ν z)) *
      (fieldPencil (respHam Z) E β ν)⁻¹ = 1 := by
    rw [← root_pencil_eq]
    exact mul_nonsing_inv _ hν.1
  have hw := Ward.weighted_column (evol_herm Z) hKG x
  have him : ∀ i, (((E : ℂ) + (β : ℂ) * ν i)).im = β * (ν i).im := fun i => by simp
  rw [← hν.2.1 x] at hw
  rw [hw]
  simp only [him]
  exact Finset.single_le_sum
    (f := fun i => β * (ν i).im * ‖(fieldPencil (respHam Z) E β ν)⁻¹ i x‖ ^ 2)
    (fun i _ => mul_nonneg (mul_pos hβ (hν.2.2 i)).le (sq_nonneg _)) (Finset.mem_univ z)

/-- The pencil at `(Z', β', ν)` is the pencil at `(Z, β, ν₀)` plus a diagonal. -/
private theorem evol_pencil_shift (Z Z' : Site l → ℝ) (E β β' : ℝ) (ν₀ ν : Site l → ℂ) :
    fieldPencil (respHam Z') E β' ν = fieldPencil (respHam Z) E β ν₀ +
      diagonal (fun x => ((Z' x - Z x : ℝ) : ℂ) - ((β' : ℂ) * ν x - (β : ℂ) * ν₀ x)) := by
  ext x z
  by_cases h : x = z
  · subst h
    simp [fieldPencil, respHam]
    ring
  · simp [fieldPencil, respHam, h]

omit [NeZero l] in
/-- `(H − E − β[μ]) − (H − E − β[ν]) = β[ν − μ]`. -/
private theorem evol_pencil_sub (H : Matrix (Site l) (Site l) ℂ) (E β : ℝ) (ν μ : Site l → ℂ) :
    fieldPencil H E β μ - fieldPencil H E β ν = diagonal (fun x => (β : ℂ) * (ν x - μ x)) := by
  ext x z
  by_cases h : x = z
  · subst h
    simp [fieldPencil]
    ring
  · simp [fieldPencil, h]

/-- The resolvent identity `A⁻¹ − B⁻¹ = A⁻¹ (B − A) B⁻¹`. -/
private theorem evol_resolvent {A B : Matrix (Site l) (Site l) ℂ} (hA : IsUnit A.det)
    (hB : IsUnit B.det) : A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hA, Matrix.one_mul,
    Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hB, Matrix.mul_one]

/-- A diagonal perturbation `D` with `‖P₀⁻¹‖‖D‖ ≤ 1/2` at most doubles the resolvent, and moves it
by at most `2‖P₀⁻¹‖²‖D‖`. -/
private theorem evol_perturb {P₀ D : Matrix (Site l) (Site l) ℂ} {a : ℝ}
    (h₀ : IsUnit P₀.det) (h₁ : IsUnit (P₀ + D).det) (ha : ‖P₀⁻¹‖ ≤ a) (hab : a * ‖D‖ ≤ 1 / 2) :
    ‖(P₀ + D)⁻¹‖ ≤ 2 * a ∧ ‖(P₀ + D)⁻¹ - P₀⁻¹‖ ≤ 2 * a ^ 2 * ‖D‖ := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hid : P₀⁻¹ - (P₀ + D)⁻¹ = P₀⁻¹ * D * (P₀ + D)⁻¹ := by
    rw [evol_resolvent h₀ h₁, add_sub_cancel_left]
  have hn : ‖P₀⁻¹ * D * (P₀ + D)⁻¹‖ ≤ a * ‖D‖ * ‖(P₀ + D)⁻¹‖ :=
    (evol_norm_mul3 _ _ _).trans (by gcongr)
  have hG : ‖(P₀ + D)⁻¹‖ ≤ 2 * a := by
    have e : (P₀ + D)⁻¹ = P₀⁻¹ - P₀⁻¹ * D * (P₀ + D)⁻¹ := by
      rw [← hid]
      abel
    have h2 : ‖(P₀ + D)⁻¹‖ ≤ ‖P₀⁻¹‖ + ‖P₀⁻¹ * D * (P₀ + D)⁻¹‖ :=
      (congrArg norm e).trans_le (norm_sub_le _ _)
    nlinarith [norm_nonneg (P₀ + D)⁻¹]
  refine ⟨hG, ?_⟩
  rw [← norm_neg, neg_sub, hid]
  calc _ ≤ a * ‖D‖ * ‖(P₀ + D)⁻¹‖ := hn
    _ ≤ a * ‖D‖ * (2 * a) := by gcongr
    _ = _ := by ring

/-- `|β' − β| ≤ 2β|s' − s|` for `β = γe^{−s}`, `β' = γe^{−s'}` and `|s' − s| ≤ 1`. -/
private theorem evol_remVar_sub {γ s s' : ℝ} (hγ : 0 < γ) (hs : |s' - s| ≤ 1) :
    |remVar γ s' - remVar γ s| ≤ 2 * remVar γ s * |s' - s| := by
  have hpos : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
  have e1 : Real.exp (-s') = Real.exp (-s) * Real.exp (-(s' - s)) := by
    rw [← Real.exp_add]
    ring_nf
  have h : remVar γ s' - remVar γ s = remVar γ s * (Real.exp (-(s' - s)) - 1) := by
    simp only [remVar]
    rw [e1]
    ring
  have hexp := Real.abs_exp_sub_one_le (x := -(s' - s)) (by rwa [abs_neg])
  rw [abs_neg] at hexp
  rw [h, abs_mul, abs_of_pos hpos]
  calc _ ≤ remVar γ s * (2 * |s' - s|) := mul_le_mul_of_nonneg_left hexp hpos.le
    _ = _ := by ring

/-- The inverse cap `‖𝒮‖_{L²(c)} ≤ C₀` with `𝒬 = Y⁻¹QY` gives a right inverse `M = Y𝒮Y⁻¹` of
`I − Q` with `‖M‖_{∞→∞} ≤ C₀ K` once the number of sites is at most `K`. -/
private theorem evol_inv_map {d : RespData l} {C₀ K : ℝ} (hh : 0 < d.h) (hy : ∀ a, 0 < d.y a)
    (hinv : InvBound d C₀) (hC₀ : 0 ≤ C₀) (hcard : (Fintype.card (Site l) : ℝ) ≤ K)
    (hK : 1 ≤ K) :
    ∃ M : Matrix (Site l) (Site l) ℂ, (1 - analyticQ d.G d.β) * M = 1 ∧
      ∀ g : Site l → ℂ, ‖M *ᵥ g‖ ≤ C₀ * K * ‖g‖ := by
  set Y := diagonal (fun a => ((d.y a : ℝ) : ℂ)) with hY
  set Yi := diagonal (fun a => (((d.y a)⁻¹ : ℝ) : ℂ)) with hYi
  have hy0 : ∀ a, ((d.y a : ℝ) : ℂ) ≠ 0 := fun a => Complex.ofReal_ne_zero.mpr (hy a).ne'
  have hYY : Y * Yi = 1 := by
    rw [hY, hYi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hy a).ne', Complex.ofReal_one]
  have hcomm : (1 - analyticQ d.G d.β) * Y = Y * (1 - d.Qd) := by
    ext a b
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply,
      Matrix.sub_apply, hY, mul_diagonal, diagonal_mul]
    simp only [analyticQ, RespData.Qd, of_apply, Complex.ofReal_div]
    field_simp [hy0 a]
  refine ⟨Y * d.S * Yi, ?_, fun g => ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc Y, RespData.S,
      mul_nonsing_inv _ hinv.1, Matrix.mul_one, hYY]
  · set f := Yi *ᵥ g with hf
    have hMg : ∀ a, ((Y * d.S * Yi) *ᵥ g) a = ((d.y a : ℝ) : ℂ) * (d.S *ᵥ f) a := fun a => by
      rw [hf, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hY, mulVec_diagonal]
    have hfa : ∀ a, f a = (((d.y a)⁻¹ : ℝ) : ℂ) * g a := fun a => by
      rw [hf, hYi, mulVec_diagonal]
    have hL := hinv.2 f
    have e1 : ∀ a, d.mass a * ‖(d.S *ᵥ f) a‖ ^ 2 = d.h * ‖((Y * d.S * Yi) *ᵥ g) a‖ ^ 2 :=
      fun a => by
        rw [hMg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hy a), RespData.mass]
        ring
    have e2 : ∀ a, d.mass a * ‖f a‖ ^ 2 = d.h * ‖g a‖ ^ 2 := fun a => by
      rw [hfa, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hy a)),
        RespData.mass]
      field_simp [(hy a).ne']
    simp only [e1, e2, ← Finset.mul_sum] at hL
    have hsum : ∑ a, ‖((Y * d.S * Yi) *ᵥ g) a‖ ^ 2 ≤ C₀ ^ 2 * ∑ a, ‖g a‖ ^ 2 := by
      have : d.h * ∑ a, ‖((Y * d.S * Yi) *ᵥ g) a‖ ^ 2 ≤ d.h * (C₀ ^ 2 * ∑ a, ‖g a‖ ^ 2) := by
        linarith
      exact le_of_mul_le_mul_left this hh
    have hg2 : ∑ a, ‖g a‖ ^ 2 ≤ K ^ 2 * ‖g‖ ^ 2 := by
      calc ∑ a, ‖g a‖ ^ 2 ≤ ∑ _a : Site l, ‖g‖ ^ 2 :=
            Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm g a) 2
        _ = (Fintype.card (Site l) : ℝ) * ‖g‖ ^ 2 := by simp
        _ ≤ K * ‖g‖ ^ 2 := by gcongr
        _ ≤ K ^ 2 * ‖g‖ ^ 2 := by gcongr; nlinarith
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
    have h1 : ‖((Y * d.S * Yi) *ᵥ g) a‖ ^ 2 ≤ (C₀ * K * ‖g‖) ^ 2 := by
      calc _ ≤ ∑ b, ‖((Y * d.S * Yi) *ᵥ g) b‖ ^ 2 :=
            Finset.single_le_sum (f := fun b => ‖((Y * d.S * Yi) *ᵥ g) b‖ ^ 2)
              (fun _ _ => by positivity) (Finset.mem_univ a)
        _ ≤ C₀ ^ 2 * (K ^ 2 * ‖g‖ ^ 2) := hsum.trans (by gcongr)
        _ = _ := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h1

/-- `contStep` returns the unique positive root of the ball. -/
private theorem evol_contStep_eq {E γ ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ ν : Site l → ℂ}
    (h : ∃! μ : Site l → ℂ,
      IsPositiveRoot (respHam p.1) E (remVar γ p.2) μ ∧ ∀ x, ‖μ x - ν₀ x‖ ≤ ρ)
    (hν : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν ∧ ∀ x, ‖ν x - ν₀ x‖ ≤ ρ) :
    contStep E γ ρ p ν₀ = some ν := by
  unfold contStep
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg some (h.unique h.exists.choose_spec hν)

set_option maxHeartbeats 400000 in
-- one declaration carries all the matrix-norm estimates of the step
/-- The Newton–Kantorovich step in normalized form: with `‖G₀‖ ≤ K`, `β ≤ K`, `β|ν₀| ≤ K`,
`Im ν₀ ≥ 1/K`, a right inverse `M` of `I − Q₀` with `‖M‖_{∞→∞} ≤ C₀K`, a radius
`ρ ≤ (1000C₀K⁶)⁻¹` and a state step `δ ≤ (1000C₀K⁶)⁻¹ρ`, the unique positive root of the
`ρ`-ball lies in the `ρ/2`-ball. -/
private theorem evol_core {C₀ K E γ ρ δ : ℝ} {p p' : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    {M : Matrix (Site l) (Site l) ℂ} (hC₀ : 1 ≤ C₀) (hK : 1 ≤ K) (hγ : 0 < γ)
    (hroot : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν₀)
    (hβK : remVar γ p.2 ≤ K) (hβν : ∀ x, remVar γ p.2 * ‖ν₀ x‖ ≤ K)
    (hyK : ∀ x, K⁻¹ ≤ (ν₀ x).im)
    (hGK : ‖(fieldPencil (respHam p.1) E (remVar γ p.2) ν₀)⁻¹‖ ≤ K)
    (hM : (1 - analyticQ (fieldPencil (respHam p.1) E (remVar γ p.2) ν₀)⁻¹ (remVar γ p.2)) * M = 1)
    (hMg : ∀ g : Site l → ℂ, ‖M *ᵥ g‖ ≤ C₀ * K * ‖g‖)
    (hρ : 0 < ρ) (hρK : ρ * (1000 * C₀ * K ^ 6) ≤ 1) (hδρ : δ * (1000 * C₀ * K ^ 6) ≤ ρ)
    (hZ : ‖p'.1 - p.1‖ ≤ δ) (hs : |p'.2 - p.2| ≤ δ) :
    ∃ ν, contStep E γ ρ p' ν₀ = some ν ∧ ∀ x, ‖ν x - ν₀ x‖ ≤ ρ / 2 := by
  classical
  set β := remVar γ p.2 with hβdef
  set β' := remVar γ p'.2 with hβ'def
  set G₀ := (fieldPencil (respHam p.1) E β ν₀)⁻¹ with hG₀def
  set Q := analyticQ G₀ β with hQdef
  set P' : (Site l → ℂ) → Matrix (Site l) (Site l) ℂ :=
    fun ν => fieldPencil (respHam p'.1) E β' ν with hP'def
  set Dv : (Site l → ℂ) → Site l → ℂ :=
    fun ν x => ((p'.1 x - p.1 x : ℝ) : ℂ) - ((β' : ℂ) * ν x - (β : ℂ) * ν₀ x) with hDvdef
  -- scalar facts
  have hβ : 0 < β := mul_pos hγ (Real.exp_pos _)
  have hβ' : 0 < β' := mul_pos hγ (Real.exp_pos _)
  have hK0 : 0 < K := by linarith
  have hK2 : K ^ 2 ≤ K ^ 6 := pow_le_pow_right₀ hK (by norm_num)
  have hK3 : K ^ 3 ≤ K ^ 6 := pow_le_pow_right₀ hK (by norm_num)
  have hK4 : K ^ 4 ≤ K ^ 6 := pow_le_pow_right₀ hK (by norm_num)
  have hK1 : K ≤ K ^ 6 := le_self_pow₀ hK (by norm_num)
  have hK35 : K ^ 3 ≤ K ^ 5 := pow_le_pow_right₀ hK (by norm_num)
  have hK6 : 1 ≤ K ^ 6 := one_le_pow₀ hK
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hs
  have hA : 1000 ≤ 1000 * C₀ * K ^ 6 := by nlinarith
  have hρs : ρ * K ^ 6 * C₀ ≤ 1 / 1000 := by nlinarith
  have hρ1 : ρ ≤ 1 / 1000 := by nlinarith
  have hδs : δ * K ^ 6 * C₀ ≤ ρ / 1000 := by nlinarith
  have hδ1 : δ ≤ ρ / 1000 := by nlinarith
  have hρK1 : ρ * K < 1 := by nlinarith
  have hββ : |β' - β| ≤ 2 * β * δ :=
    (evol_remVar_sub hγ (hs.trans (by linarith))).trans (by gcongr)
  have hβ'K : β' ≤ 2 * K := by
    have := (abs_le.mp hββ).2
    nlinarith
  -- the resolvent at `ν₀` is symmetric
  have hsym : ∀ x z, G₀ z x = G₀ x z := fun x z =>
    root_resolvent_symm (evol_herm _) (evol_real _) hroot.1 x z
  -- the diagonal perturbation of the pencil
  have hshift : ∀ ν, P' ν = fieldPencil (respHam p.1) E β ν₀ + diagonal (Dv ν) := fun ν =>
    evol_pencil_shift p.1 p'.1 E β β' ν₀ ν
  have hDv : ∀ ν, ‖diagonal (Dv ν)‖ ≤ 3 * K * δ + 2 * K * ‖ν - ν₀‖ := by
    intro ν
    rw [Matrix.linfty_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x => ?_
    have e : Dv ν x = ((p'.1 x - p.1 x : ℝ) : ℂ) -
        ((((β' - β : ℝ)) : ℂ) * ν₀ x + (β' : ℂ) * (ν x - ν₀ x)) := by
      simp only [hDvdef]
      push_cast
      ring
    rw [e]
    have h1 : ‖((p'.1 x - p.1 x : ℝ) : ℂ)‖ ≤ δ := by
      rw [Complex.norm_real]
      exact (norm_le_pi_norm (p'.1 - p.1) x).trans hZ
    have h2 : ‖(((β' - β : ℝ)) : ℂ) * ν₀ x‖ ≤ 2 * K * δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |β' - β| * ‖ν₀ x‖ ≤ 2 * β * δ * ‖ν₀ x‖ := by gcongr
        _ = 2 * δ * (β * ‖ν₀ x‖) := by ring
        _ ≤ 2 * δ * K := by gcongr; exact hβν x
        _ = _ := by ring
    have h3 : ‖(β' : ℂ) * (ν x - ν₀ x)‖ ≤ 2 * K * ‖ν - ν₀‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ']
      exact mul_le_mul hβ'K (norm_le_pi_norm (ν - ν₀) x) (norm_nonneg _) (by positivity)
    calc _ ≤ ‖((p'.1 x - p.1 x : ℝ) : ℂ)‖ +
          (‖(((β' - β : ℝ)) : ℂ) * ν₀ x‖ + ‖(β' : ℂ) * (ν x - ν₀ x)‖) :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ ≤ δ + (2 * K * δ + 2 * K * ‖ν - ν₀‖) := add_le_add h1 (add_le_add h2 h3)
      _ ≤ _ := by nlinarith
  -- on the `ρ`-ball: positive imaginary parts, invertible pencil, resolvent bounds
  have him : ∀ ν : Site l → ℂ, ‖ν - ν₀‖ ≤ ρ → ∀ x, 0 < (ν x).im := by
    intro ν hν x
    have h1 : |(ν x).im - (ν₀ x).im| ≤ ρ := by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm (ν - ν₀) x).trans hν)
    have h2 : ρ < K⁻¹ := by
      calc ρ = ρ * K * K⁻¹ := by field_simp
        _ < 1 * K⁻¹ := by gcongr
        _ = K⁻¹ := one_mul _
    linarith [(abs_le.mp h1).1, hyK x]
  have hdet : ∀ ν, ‖ν - ν₀‖ ≤ ρ → IsUnit (P' ν).det := fun ν hν =>
    isUnit_iff_ne_zero.mpr (root_det_ne_zero (evol_herm p'.1) hβ' (him ν hν))
  have hDρ : ∀ ν, ‖ν - ν₀‖ ≤ ρ → ‖diagonal (Dv ν)‖ ≤ 5 * K * ρ := fun ν hν =>
    (hDv ν).trans (by nlinarith)
  have hpert : ∀ ν, ‖ν - ν₀‖ ≤ ρ →
      ‖(P' ν)⁻¹‖ ≤ 2 * K ∧ ‖(P' ν)⁻¹ - G₀‖ ≤ 2 * K ^ 2 * ‖diagonal (Dv ν)‖ := by
    intro ν hν
    have hd := hdet ν hν
    rw [hshift ν] at hd ⊢
    refine evol_perturb hroot.1 hd hGK ?_
    have := hDρ ν hν
    calc K * ‖diagonal (Dv ν)‖ ≤ K * (5 * K * ρ) := by gcongr
      _ = 5 * (ρ * K ^ 2) := by ring
      _ ≤ 5 * (ρ * K ^ 6 * C₀) := by
        have h1 := mul_le_mul_of_nonneg_left hK2 hρ.le
        have h2 : 0 ≤ ρ * K ^ 6 := by positivity
        nlinarith
      _ ≤ 1 / 2 := by linarith
  have hGd : ∀ ν, ‖ν - ν₀‖ ≤ ρ → ‖(P' ν)⁻¹ - G₀‖ ≤ 10 * K ^ 3 * ρ := fun ν hν => by
    calc _ ≤ 2 * K ^ 2 * ‖diagonal (Dv ν)‖ := (hpert ν hν).2
      _ ≤ 2 * K ^ 2 * (5 * K * ρ) := by gcongr; exact hDρ ν hν
      _ = _ := by ring
  have hC0 : 0 < C₀ := by linarith
  -- the Newton map
  set F : (Site l → ℂ) → Site l → ℂ := fun ν => ν - fun x => (P' ν)⁻¹ x x with hFdef
  set T : (Site l → ℂ) → Site l → ℂ := fun ν => ν - M *ᵥ F ν with hTdef
  have hMQ : M * Q = M - 1 := by
    have h := mul_eq_one_comm.mp hM
    rw [Matrix.mul_sub, Matrix.mul_one] at h
    rw [← h]
    abel
  have hTdiff : ∀ ν μ, T ν - T μ =
      M *ᵥ (((fun x => (P' ν)⁻¹ x x) - fun x => (P' μ)⁻¹ x x) - Q *ᵥ (ν - μ)) := by
    intro ν μ
    simp only [hTdef, hFdef, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hMQ, Matrix.sub_mulVec,
      Matrix.one_mulVec]
    abel
  have hw : ∀ ν μ, ‖ν - ν₀‖ ≤ ρ → ‖μ - ν₀‖ ≤ ρ →
      ‖((fun x => (P' ν)⁻¹ x x) - fun x => (P' μ)⁻¹ x x) - Q *ᵥ (ν - μ)‖ ≤
        54 * K ^ 5 * ρ * ‖ν - μ‖ := by
    intro ν μ hν hμ
    set u := ν - μ with hu
    set A' := diagonal (fun z => (β' : ℂ) * u z) with hA'
    set A := diagonal (fun z => (β : ℂ) * u z) with hAdef
    have hsub : P' μ - P' ν = A' := evol_pencil_sub (respHam p'.1) E β' ν μ
    have hres : (P' ν)⁻¹ - (P' μ)⁻¹ = (P' ν)⁻¹ * A' * (P' μ)⁻¹ := by
      rw [evol_resolvent (hdet ν hν) (hdet μ hμ), hsub]
    have hQu : ∀ x, (Q *ᵥ u) x = (G₀ * A * G₀) x x := fun x => by
      rw [Matrix.mul_apply]
      simp only [hQdef, hAdef, mulVec, dotProduct, analyticQ, of_apply, mul_diagonal]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hsym x z]
      ring
    have hdec : (P' ν)⁻¹ * A' * (P' μ)⁻¹ - G₀ * A * G₀ =
        ((P' ν)⁻¹ - G₀) * A' * (P' μ)⁻¹ + G₀ * (A' - A) * (P' μ)⁻¹ +
          G₀ * A * ((P' μ)⁻¹ - G₀) := by
      noncomm_ring
    have hAA : A' - A = diagonal (fun z => ((β' - β : ℝ) : ℂ) * u z) := by
      rw [hA', hAdef, diagonal_sub]
      congr 1
      funext z
      push_cast
      ring
    have hu0 : 0 ≤ ‖u‖ := norm_nonneg _
    have nA' : ‖A'‖ ≤ 2 * K * ‖u‖ :=
      (evol_diag_smul β' u).trans (by rw [abs_of_pos hβ']; gcongr)
    have nAA : ‖A' - A‖ ≤ 2 * K * δ * ‖u‖ := by
      rw [hAA]
      refine (evol_diag_smul _ u).trans ?_
      calc |β' - β| * ‖u‖ ≤ 2 * β * δ * ‖u‖ := by gcongr
        _ ≤ 2 * K * δ * ‖u‖ := by gcongr
    have nA : ‖A‖ ≤ K * ‖u‖ := (evol_diag_smul β u).trans (by rw [abs_of_pos hβ]; gcongr)
    have hGμ := (hpert μ hμ).1
    have hdν := hGd ν hν
    have hdμ := hGd μ hμ
    have e1 : ‖((P' ν)⁻¹ - G₀) * A' * (P' μ)⁻¹‖ ≤ (10 * K ^ 3 * ρ) * (2 * K * ‖u‖) * (2 * K) :=
      (evol_norm_mul3 _ _ _).trans (by gcongr)
    have e2 : ‖G₀ * (A' - A) * (P' μ)⁻¹‖ ≤ K * (2 * K * δ * ‖u‖) * (2 * K) :=
      (evol_norm_mul3 _ _ _).trans (by gcongr)
    have e3 : ‖G₀ * A * ((P' μ)⁻¹ - G₀)‖ ≤ K * (K * ‖u‖) * (10 * K ^ 3 * ρ) :=
      (evol_norm_mul3 _ _ _).trans (by gcongr)
    have hX : ‖(P' ν)⁻¹ * A' * (P' μ)⁻¹ - G₀ * A * G₀‖ ≤ 54 * K ^ 5 * ρ * ‖u‖ := by
      rw [hdec]
      refine (norm_add₃_le).trans ?_
      have h1 : K ^ 3 * δ ≤ K ^ 5 * ρ := mul_le_mul hK35 (by linarith) hδ0 (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 hu0
      nlinarith [e1, e2, e3]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x => ?_
    have hx : (((fun x => (P' ν)⁻¹ x x) - fun x => (P' μ)⁻¹ x x) - Q *ᵥ u) x =
        ((P' ν)⁻¹ * A' * (P' μ)⁻¹ - G₀ * A * G₀) x x := by
      rw [Pi.sub_apply, Pi.sub_apply, hQu x, Matrix.sub_apply, ← hres, Matrix.sub_apply]
    rw [hx]
    exact (evol_entry_le _ x x).trans hX
  have hcontr : ∀ ν μ, ‖ν - ν₀‖ ≤ ρ → ‖μ - ν₀‖ ≤ ρ → ‖T ν - T μ‖ ≤ 1 / 2 * ‖ν - μ‖ := by
    intro ν μ hν hμ
    rw [hTdiff]
    have hn := norm_nonneg (ν - μ)
    calc _ ≤ C₀ * K * (54 * K ^ 5 * ρ * ‖ν - μ‖) := (hMg _).trans (by gcongr; exact hw ν μ hν hμ)
      _ = 54 * (ρ * K ^ 6 * C₀) * ‖ν - μ‖ := by ring
      _ ≤ 54 * (1 / 1000) * ‖ν - μ‖ := by gcongr
      _ ≤ _ := by nlinarith
  have hν₀ : ‖ν₀ - ν₀‖ ≤ ρ := by rw [sub_self, norm_zero]; exact hρ.le
  have hT0 : ‖T ν₀ - ν₀‖ ≤ ρ / 4 := by
    have e : T ν₀ - ν₀ = -(M *ᵥ F ν₀) := by
      simp only [hTdef]
      abel
    have hν₀G : ∀ x, ν₀ x = G₀ x x := hroot.2.1
    have hF : ‖F ν₀‖ ≤ 6 * K ^ 3 * δ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x => ?_
      have hx : F ν₀ x = -(((P' ν₀)⁻¹ - G₀) x x) := by
        simp only [hFdef, Pi.sub_apply, Matrix.sub_apply]
        rw [hν₀G x]
        ring
      rw [hx, norm_neg]
      have hD0 : ‖diagonal (Dv ν₀)‖ ≤ 3 * K * δ := by
        have h := hDv ν₀
        rw [sub_self, norm_zero, mul_zero, add_zero] at h
        exact h
      calc _ ≤ ‖(P' ν₀)⁻¹ - G₀‖ := evol_entry_le _ x x
        _ ≤ 2 * K ^ 2 * ‖diagonal (Dv ν₀)‖ := (hpert ν₀ hν₀).2
        _ ≤ 2 * K ^ 2 * (3 * K * δ) := mul_le_mul_of_nonneg_left hD0 (by positivity)
        _ = _ := by ring
    rw [e, norm_neg]
    calc _ ≤ C₀ * K * (6 * K ^ 3 * δ) := (hMg _).trans (by gcongr)
      _ = 6 * (δ * K ^ 4 * C₀) := by ring
      _ ≤ 6 * (δ * K ^ 6 * C₀) := by
        gcongr
      _ ≤ ρ / 4 := by linarith
  -- the fixed point in the `ρ/2`-ball
  have hball : ∀ ν, ν ∈ Metric.closedBall ν₀ (ρ / 2) → ‖ν - ν₀‖ ≤ ρ := fun ν hν => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hν
    linarith
  have hsf : Set.MapsTo T (Metric.closedBall ν₀ (ρ / 2)) (Metric.closedBall ν₀ (ρ / 2)) := by
    intro ν hν
    have h1 := hcontr ν ν₀ (hball ν hν) hν₀
    rw [Metric.mem_closedBall, dist_eq_norm] at hν ⊢
    calc ‖T ν - ν₀‖ = ‖(T ν - T ν₀) + (T ν₀ - ν₀)‖ := by congr 1; abel
      _ ≤ ‖T ν - T ν₀‖ + ‖T ν₀ - ν₀‖ := norm_add_le _ _
      _ ≤ 1 / 2 * (ρ / 2) + ρ / 4 := add_le_add (h1.trans (by gcongr)) hT0
      _ = ρ / 2 := by ring
  have hcw : ContractingWith (1 / 2 : NNReal) (hsf.restrict T _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, Set.MapsTo.val_restrict_apply,
      Set.MapsTo.val_restrict_apply, dist_eq_norm, dist_eq_norm]
    push_cast
    exact hcontr a b (hball a a.property) (hball b b.property)
  obtain ⟨ν, hνs, hfix, -⟩ := hcw.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hsf
    (Metric.mem_closedBall_self (by positivity : (0 : ℝ) ≤ ρ / 2)) (edist_ne_top _ _)
  have hfix' : T ν = ν := hfix
  have hνρ : ‖ν - ν₀‖ ≤ ρ := hball ν hνs
  -- fixed points of `T` in the `ρ`-ball are the positive roots there
  have hroot' : ∀ μ, ‖μ - ν₀‖ ≤ ρ → (IsPositiveRoot (respHam p'.1) E β' μ ↔ T μ = μ) := by
    intro μ hμ
    constructor
    · intro hr
      have hF0 : F μ = 0 := by
        funext x
        simp only [hFdef, Pi.sub_apply, Pi.zero_apply]
        rw [sub_eq_zero]
        exact hr.2.1 x
      simp only [hTdef, hF0, Matrix.mulVec_zero, sub_zero]
    · intro hT
      have h1 : M *ᵥ F μ = 0 := by
        have e : M *ᵥ F μ = μ - (μ - M *ᵥ F μ) := by abel
        rw [e]
        exact sub_eq_zero.mpr hT.symm
      have hF0 : F μ = 0 := by
        calc F μ = ((1 - Q) * M) *ᵥ F μ := by rw [hM, Matrix.one_mulVec]
          _ = 0 := by rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
      refine ⟨hdet μ hμ, fun x => ?_, him μ hμ⟩
      have := congrFun hF0 x
      simp only [hFdef, Pi.sub_apply, Pi.zero_apply] at this
      exact sub_eq_zero.mp this
  have hrootν : IsPositiveRoot (respHam p'.1) E β' ν := (hroot' ν hνρ).mpr hfix'
  have hin : ∀ x, ‖ν x - ν₀ x‖ ≤ ρ / 2 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hνs
    exact fun x => (norm_le_pi_norm (ν - ν₀) x).trans hνs
  have hinρ : ∀ x, ‖ν x - ν₀ x‖ ≤ ρ := fun x => (hin x).trans (by linarith)
  have huniq : ∃! μ : Site l → ℂ,
      IsPositiveRoot (respHam p'.1) E (remVar γ p'.2) μ ∧ ∀ x, ‖μ x - ν₀ x‖ ≤ ρ := by
    refine ⟨ν, ⟨hrootν, hinρ⟩, fun μ hμ => ?_⟩
    have hμρ : ‖μ - ν₀‖ ≤ ρ := (pi_norm_le_iff_of_nonneg hρ.le).mpr hμ.2
    have hTμ := (hroot' μ hμρ).mp hμ.1
    have h := hcontr μ ν hμρ hνρ
    rw [hTμ, hfix'] at h
    have h0 : ‖μ - ν‖ = 0 := by nlinarith [norm_nonneg (μ - ν)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  exact ⟨ν, evol_contStep_eq huniq ⟨hrootν, hinρ⟩, hin⟩

/-- The Newton–Kantorovich step, from the bounds below at the first point, with radius
`ρ ≤ (1000C₀V¹⁸)⁻¹` and state step `≤ (1000C₀V¹⁸)⁻¹ρ`. -/
theorem evol_step {C₀ E γ V ρ : ℝ} {p p' : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (hC₀ : 1 ≤ C₀) (hγ : 0 < γ) (hV : (l : ℝ) ^ 2 ≤ V) (hβV : (remVar γ p.2)⁻¹ ≤ V)
    (hroot : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν₀)
    (hinv : InvBound (branchData (1 / γ) E γ (fun _ => ν₀) p) C₀)
    (hcap : FieldCap (branchData (1 / γ) E γ (fun _ => ν₀) p) V)
    (hρ : 0 < ρ) (hρV : ρ * (1000 * C₀ * V ^ 18) ≤ 1)
    (hδV : (‖p'.1 - p.1‖ + |p'.2 - p.2|) * (1000 * C₀ * V ^ 18) ≤ ρ) :
    ∃ ν, contStep E γ ρ p' ν₀ = some ν ∧ ∀ x, ‖ν x - ν₀ x‖ ≤ ρ / 2 := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := le_trans (by nlinarith) hV
  have hV0 : 0 < V := by linarith
  have hC0 : 0 < C₀ := by linarith
  have hcard : (Fintype.card (Site l) : ℝ) ≤ V := by
    rw [evol_card]
    exact hV
  have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have hy : ∀ x, 0 < (ν₀ x).im := hroot.2.2
  have hcap' : ∀ x, ‖ν₀ x‖ + 1 / (ν₀ x).im ≤ V := fun x => hcap x
  have hyV : ∀ x, (ν₀ x).im⁻¹ ≤ V := fun x => by
    have := hcap' x
    rw [one_div] at this
    linarith [norm_nonneg (ν₀ x)]
  have hνV : ∀ x, ‖ν₀ x‖ ≤ V := fun x => by
    have := hcap' x
    have : 0 < 1 / (ν₀ x).im := one_div_pos.mpr (hy x)
    linarith
  have hVy : ∀ x, V⁻¹ ≤ (ν₀ x).im := fun x => by
    calc V⁻¹ ≤ ((ν₀ x).im⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr (hy x)) (hyV x)
      _ = _ := inv_inv _
  -- Ward bounds on the resolvent at `ν₀`
  have hGe : ∀ z x, ‖(fieldPencil (respHam p.1) E (remVar γ p.2) ν₀)⁻¹ z x‖ ≤ V ^ 2 := by
    intro z x
    have hw := evol_ward hβ hroot z x
    set g := ‖(fieldPencil (respHam p.1) E (remVar γ p.2) ν₀)⁻¹ z x‖
    have h1 : g ^ 2 ≤ V ^ 3 := by
      have e : g ^ 2 = (remVar γ p.2 * (ν₀ z).im * g ^ 2) * (remVar γ p.2)⁻¹ * (ν₀ z).im⁻¹ := by
        field_simp [hβ.ne', (hy z).ne']
      rw [e]
      have hb : 0 ≤ (remVar γ p.2)⁻¹ := inv_nonneg.mpr hβ.le
      have hc : 0 ≤ (ν₀ z).im⁻¹ := inv_nonneg.mpr (hy z).le
      calc _ ≤ (ν₀ x).im * (remVar γ p.2)⁻¹ * (ν₀ z).im⁻¹ := by gcongr
        _ ≤ V * V * V := by
          gcongr
          · exact (Complex.im_le_norm _).trans (hνV x)
          · exact hyV z
        _ = V ^ 3 := by ring
    have h2 : V ^ 3 ≤ (V ^ 2) ^ 2 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hV1 (by norm_num)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp (h1.trans h2)
  have hβV2 : remVar γ p.2 ≤ V ^ 2 := by
    obtain ⟨x⟩ : Nonempty (Site l) := inferInstance
    have hw := evol_ward hβ hroot x x
    rw [← hroot.2.1 x] at hw
    have h1 : remVar γ p.2 * ‖ν₀ x‖ ^ 2 ≤ 1 := by
      have h := hy x
      have : (remVar γ p.2 * ‖ν₀ x‖ ^ 2) * (ν₀ x).im ≤ 1 * (ν₀ x).im := by nlinarith
      exact le_of_mul_le_mul_right this h
    have h2 : 1 ≤ V * ‖ν₀ x‖ := by
      have h3 : V⁻¹ ≤ ‖ν₀ x‖ := (hVy x).trans (Complex.im_le_norm _)
      calc 1 = V * V⁻¹ := (mul_inv_cancel₀ hV0.ne').symm
        _ ≤ V * ‖ν₀ x‖ := by gcongr
    have h4 : 1 ≤ (V * ‖ν₀ x‖) ^ 2 := one_le_pow₀ h2
    nlinarith [mul_le_mul_of_nonneg_left h4 hβ.le, mul_le_mul_of_nonneg_left h1 (sq_nonneg V)]
  have hGK : ‖(fieldPencil (respHam p.1) E (remVar γ p.2) ν₀)⁻¹‖ ≤ V ^ 3 :=
    (evol_norm_le_of_entry (by positivity) hGe).trans
      (by calc (Fintype.card (Site l) : ℝ) * V ^ 2 ≤ V * V ^ 2 := by gcongr
            _ = V ^ 3 := by ring)
  -- the right inverse of `I − Q₀` from the inverse cap
  obtain ⟨M, hM, hMg⟩ := evol_inv_map (d := branchData (1 / γ) E γ (fun _ => ν₀) p) (K := V)
    (show 0 < remVar γ p.2 / (1 / γ) by positivity) hy hinv hC0.le hcard hV1
  have hV3 : 1 ≤ V ^ 3 := one_le_pow₀ hV1
  have hVV3 : V ≤ V ^ 3 := le_self_pow₀ hV1 (by norm_num)
  have h18 : (V ^ 3) ^ 6 = V ^ 18 := by rw [← pow_mul]
  refine evol_core (K := V ^ 3) (δ := ‖p'.1 - p.1‖ + |p'.2 - p.2|) (M := M) hC₀ hV3 hγ hroot
    (hβV2.trans (pow_le_pow_right₀ hV1 (by norm_num))) (fun x => ?_) (fun x => ?_) hGK hM
    (fun g => (hMg g).trans (by gcongr)) hρ (by rw [h18]; exact hρV) (by rw [h18]; exact hδV)
    (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  · calc remVar γ p.2 * ‖ν₀ x‖ ≤ V ^ 2 * V :=
          mul_le_mul hβV2 (hνV x) (norm_nonneg _) (by positivity)
      _ = V ^ 3 := by ring
  · exact (inv_anti₀ hV0 hVV3).trans (hVy x)

end Step

end Anderson2D.Evol
