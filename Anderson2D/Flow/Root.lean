module

public import Anderson2D.MainDefs
public import Anderson2D.Flow.Field
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The positive root of the field equation

The diagonal equation `ν = diag (H − E − β[ν])⁻¹` of (4.2) [eq:field] for a real symmetric
matrix `H`: a solution with positive imaginary parts at which `Q = β G∘G` has operator norm at
most `q < 1` is the only solution with positive imaginary parts, and it continues smoothly in a
real diagonal shift of `H` and in the width `β`.
-/

@[expose] public section

open Matrix

noncomputable section

namespace Anderson2D.Flow

variable {l : ℕ} [NeZero l]

/-- The pencil `H − E − β[ν]` of (4.2). -/
def fieldPencil (H : Matrix (Site l) (Site l) ℂ) (E β : ℝ) (ν : Site l → ℂ) :
    Matrix (Site l) (Site l) ℂ :=
  H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - (β : ℂ) • diagonal ν

/-- A positive root of (4.2): the pencil is invertible, `ν = diag G` and `Im ν > 0`. -/
def IsPositiveRoot (H : Matrix (Site l) (Site l) ℂ) (E β : ℝ) (ν : Site l → ℂ) : Prop :=
  IsUnit (fieldPencil H E β ν).det ∧ (∀ x, ν x = (fieldPencil H E β ν)⁻¹ x x) ∧
    ∀ x, 0 < (ν x).im

/-- The analytic matrix `Q_xz = β G_xz²` of (4.2). -/
def analyticQ (G : Matrix (Site l) (Site l) ℂ) (β : ℝ) : Matrix (Site l) (Site l) ℂ :=
  Matrix.of fun x z => (β : ℂ) * G x z ^ 2

/-- The analytic gap `‖Q‖_{2→2} ≤ q`. -/
def AnalyticGap (Q : Matrix (Site l) (Site l) ℂ) (q : ℝ) : Prop :=
  ∀ v : Site l → ℂ, ∑ x, ‖(Q *ᵥ v) x‖ ^ 2 ≤ q ^ 2 * ∑ x, ‖v x‖ ^ 2

open ComplexConjugate
open scoped ContDiff

/-! ### The pencil on the product of upper half-planes -/

omit [NeZero l] in
/-- The pencil is `H − diagonal (E + β w)`. -/
theorem root_pencil_eq (H : Matrix (Site l) (Site l) ℂ) (E β : ℝ) (w : Site l → ℂ) :
    fieldPencil H E β w = H - diagonal (fun z => (E : ℂ) + (β : ℂ) * w z) := by
  ext x z
  by_cases h : x = z
  · subst h
    simp [fieldPencil]
    ring
  · simp [fieldPencil, h, one_apply_ne h]

/-- For a Hermitian `H`, `β > 0` and `Im w > 0` the pencil `H − E − β[w]` is invertible. -/
theorem root_det_ne_zero {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) {E β : ℝ}
    (hβ : 0 < β) {w : Site l → ℂ} (hw : ∀ x, 0 < (w x).im) :
    (fieldPencil H E β w).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  rw [root_pencil_eq, sub_mulVec] at hv
  have him := congrArg (fun t => (star v ⬝ᵥ t).im) hv
  have hHv : (star v ⬝ᵥ H *ᵥ v).im = 0 := Matrix.IsHermitian.im_star_dotProduct_mulVec_self hH v
  have hdv : (star v ⬝ᵥ (diagonal (fun z => (E : ℂ) + (β : ℂ) * w z) *ᵥ v)).im =
      ∑ i, β * (w i).im * Complex.normSq (v i) := by
    simp only [dotProduct, mulVec_diagonal, Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.mul_im, Complex.mul_re, Complex.normSq_apply]
    ring
  simp only [dotProduct_sub, Complex.sub_im, dotProduct_zero, Complex.zero_im, hHv, hdv,
    zero_sub, neg_eq_zero] at him
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (mul_pos hβ (hw i)).le (Complex.normSq_nonneg (v i))).mp him
  apply hv0
  funext i
  have := hterm i (Finset.mem_univ i)
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (mul_pos hβ (hw i)).ne'
  · exact Complex.normSq_eq_zero.mp h

/-- For a Hermitian `H`, `β > 0` and `Im w > 0` the diagonal of `(H − E − β[w])⁻¹` has positive
imaginary parts (positive absorption). -/
theorem root_inv_diag_im_pos {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) {E β : ℝ}
    (hβ : 0 < β) {w : Site l → ℂ} (hw : ∀ x, 0 < (w x).im) (x : Site l) :
    0 < ((fieldPencil H E β w)⁻¹ x x).im := by
  have hdet : IsUnit (fieldPencil H E β w).det := isUnit_iff_ne_zero.mpr (root_det_ne_zero hH hβ hw)
  have hKG : (H - diagonal (fun z => (E : ℂ) + (β : ℂ) * w z)) * (fieldPencil H E β w)⁻¹ = 1 := by
    rw [← root_pencil_eq]
    exact mul_nonsing_inv _ hdet
  rw [Ward.weighted_column hH hKG x]
  obtain ⟨z, hz⟩ : ∃ z, (fieldPencil H E β w)⁻¹ z x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := congrFun (congrFun (mul_nonsing_inv _ hdet) x) x
    simp [Matrix.mul_apply, hcon] at this
  have him : ∀ i, (((E : ℂ) + (β : ℂ) * w i)).im = β * (w i).im := fun i => by simp
  refine Finset.sum_pos' (fun i _ => ?_) ⟨z, Finset.mem_univ z, ?_⟩
  · rw [him]
    exact mul_nonneg (mul_pos hβ (hw i)).le (sq_nonneg _)
  · rw [him]
    exact mul_pos (mul_pos hβ (hw z)) (by positivity)

omit [NeZero l] in
/-- A Hermitian matrix with real entries is symmetric. -/
theorem root_transpose_eq {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) : Hᵀ = H := by
  ext x z
  have h1 : star (H x z) = H z x := by
    simpa using congrFun (congrFun hH z) x
  have h2 : star (H x z) = H x z := Complex.conj_eq_iff_im.mpr (hHr x z)
  rw [transpose_apply, ← h1, h2]

/-- At a positive root of a real symmetric `H` the resolvent `G` is symmetric. -/
theorem root_resolvent_symm {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E β : ℝ} {w : Site l → ℂ}
    (hdet : IsUnit (fieldPencil H E β w).det) (x z : Site l) :
    (fieldPencil H E β w)⁻¹ z x = (fieldPencil H E β w)⁻¹ x z := by
  have hG : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
      diagonal (fun z => (β : ℂ) * w z)) * (fieldPencil H E β w)⁻¹ = 1 := by
    have e : fieldPencil H E β w = H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
        diagonal (fun z => (β : ℂ) * w z) := by
      rw [fieldPencil, ← diagonal_smul]
      rfl
    rw [← e]
    exact mul_nonsing_inv _ hdet
  exact congrFun (congrFun (field_transpose_eq (root_transpose_eq hH hHr) hG) x) z

/-! ### Cayley transforms -/

/-- The Cayley transform `w ↦ (w − ν) / (w − ν̄)` in each coordinate; it maps the product of
upper half-planes into the unit polydisk and `ν` to `0`. -/
def root_cay {ι : Type*} (ν w : ι → ℂ) : ι → ℂ := fun x => (w x - ν x) / (w x - conj (ν x))

/-- The inverse Cayley transform `u ↦ (ν − ν̄ u) / (1 − u)` in each coordinate. -/
def root_cayInv {ι : Type*} (ν u : ι → ℂ) : ι → ℂ :=
  fun x => (ν x - conj (ν x) * u x) / (1 - u x)

/-- For `Im a > 0` the number `a − ā` is nonzero. -/
theorem root_sub_conj_ne_zero {a : ℂ} (ha : 0 < a.im) : a - conj a ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

/-- For `Im a > 0` and `Im w > 0` the Cayley image `(w − a) / (w − ā)` lies in the unit disk. -/
theorem root_cay_norm_lt {a w : ℂ} (ha : 0 < a.im) (hw : 0 < w.im) :
    ‖(w - a) / (w - conj a)‖ < 1 := by
  have hne : w - conj a ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hne)]
  have h1 : ‖w - a‖ ^ 2 < ‖w - conj a‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
    nlinarith [mul_pos ha hw]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h1

/-- For `Im a > 0` and `|u| < 1` the inverse Cayley image `(a − ā u) / (1 − u)` lies in the upper
half-plane. -/
theorem root_cayInv_im_pos {a u : ℂ} (ha : 0 < a.im) (hu : ‖u‖ < 1) :
    0 < ((a - conj a * u) / (1 - u)).im := by
  have hne : 1 - u ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [← h] at hu
    simp at hu
  have hu2 : u.re ^ 2 + u.im ^ 2 < 1 := by
    have := Complex.sq_norm u
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg u]
  rw [Complex.div_im, ← sub_div]
  apply div_pos _ (Complex.normSq_pos.mpr hne)
  simp
  nlinarith

/-- The inverse Cayley transform inverts the Cayley transform. -/
theorem root_cayInv_cay {a w : ℂ} (ha : 0 < a.im) (hw : w - conj a ≠ 0) :
    (a - conj a * ((w - a) / (w - conj a))) / (1 - (w - a) / (w - conj a)) = w := by
  have hd := root_sub_conj_ne_zero ha
  have h1 : 1 - (w - a) / (w - conj a) = (a - conj a) / (w - conj a) := by
    field_simp
    ring
  rw [h1]
  field_simp
  ring

/-! ### The diagonal resolvent map -/

/-- The diagonal resolvent map `w ↦ diag (H − E − β[w])⁻¹` of (4.2) [eq:field]. -/
def root_field (H : Matrix (Site l) (Site l) ℂ) (E β : ℝ) (w : Site l → ℂ) : Site l → ℂ :=
  fun x => (fieldPencil H E β w)⁻¹ x x

/-- The diagonal resolvent map conjugated by the Cayley transform at `ν`, a self-map of the unit
polydisk. -/
def root_phi (H : Matrix (Site l) (Site l) ℂ) (E β : ℝ) (ν u : Site l → ℂ) : Site l → ℂ :=
  root_cay ν (root_field H E β (root_cayInv ν u))

/-- The conjugated map sends the unit polydisk into itself. -/
theorem root_mapsTo_ball {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) {E β : ℝ}
    (hβ : 0 < β) {ν : Site l → ℂ} (hν : ∀ x, 0 < (ν x).im) :
    Set.MapsTo (root_phi H E β ν) (Metric.ball 0 1) (Metric.ball 0 1) := by
  intro u hu
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one] at hu ⊢
  intro x
  have hw : ∀ z, 0 < (root_cayInv ν u z).im := fun z => root_cayInv_im_pos (hν z) (hu z)
  exact root_cay_norm_lt (hν x) (root_inv_diag_im_pos hH hβ hw x)

/-- A positive root `ν'` gives the fixed point `root_cay ν ν'` of the conjugated map in the unit
polydisk. -/
theorem root_fixed {H : Matrix (Site l) (Site l) ℂ} {E β : ℝ} {ν ν' : Site l → ℂ}
    (hν : ∀ x, 0 < (ν x).im) (hν' : IsPositiveRoot H E β ν') :
    root_cay ν ν' ∈ Metric.ball 0 1 ∧ root_phi H E β ν (root_cay ν ν') = root_cay ν ν' := by
  have hne : ∀ x, ν' x - conj (ν x) ≠ 0 := fun x h => by
    have := congrArg Complex.im h
    simp at this
    linarith [hν x, hν'.2.2 x]
  refine ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
    exact fun x => root_cay_norm_lt (hν x) (hν'.2.2 x)
  · have h1 : root_cayInv ν (root_cay ν ν') = ν' := funext fun x => root_cayInv_cay (hν x) (hne x)
    have h2 : root_field H E β ν' = ν' := funext fun x => (hν'.2.1 x).symm
    rw [root_phi, h1, h2]

/-- The origin is fixed by the conjugated map at a positive root. -/
theorem root_phi_zero {H : Matrix (Site l) (Site l) ℂ} {E β : ℝ} {ν : Site l → ℂ}
    (hν : IsPositiveRoot H E β ν) : root_phi H E β ν 0 = 0 := by
  have h1 : root_cayInv ν 0 = ν := funext fun x => by simp [root_cayInv]
  have h2 : root_field H E β ν = ν := funext fun x => (hν.2.1 x).symm
  rw [root_phi, h1, h2]
  funext x
  simp [root_cay]

/-! ### Derivatives -/

section Deriv

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The entry `(x, x)` of the inverse pencil, through the ring inverse. -/
theorem root_field_eq_entry (H : Matrix (Site l) (Site l) ℂ) (E β : ℝ) (w : Site l → ℂ)
    (x : Site l) :
    root_field H E β w x = Ring.inverse (fieldPencil H E β w) x x := by
  rw [root_field, nonsing_inv_eq_ringInverse]

/-- The derivative of the diagonal resolvent map at a positive root of a real symmetric `H` is
`v ↦ Q v` with `Q = β G∘G`. -/
theorem root_field_hasFDerivAt {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E β : ℝ} {ν : Site l → ℂ}
    (hdet : IsUnit (fieldPencil H E β ν).det) :
    ∃ L : (Site l → ℂ) →L[ℂ] (Site l → ℂ), HasFDerivAt (root_field H E β) L ν ∧
      ∀ v, L v = analyticQ (fieldPencil H E β ν)⁻¹ β *ᵥ v := by
  set D : (Site l → ℂ) →L[ℂ] Matrix (Site l) (Site l) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Site l) ℂ ℂ)
  have hK : HasFDerivAt (fieldPencil H E β) (-((β : ℂ) • D)) ν := by
    have := (D.hasFDerivAt (x := ν)).const_smul (β : ℂ) |>.const_sub
      (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ))
    exact this
  have hU : IsUnit (fieldPencil H E β ν) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  set u := hU.unit
  have hu : (u : Matrix (Site l) (Site l) ℂ) = fieldPencil H E β ν := hU.unit_spec
  have hui : ((u⁻¹ : (Matrix (Site l) (Site l) ℂ)ˣ) : Matrix (Site l) (Site l) ℂ) =
      (fieldPencil H E β ν)⁻¹ := by
    rw [← Ring.inverse_unit, hu, nonsing_inv_eq_ringInverse]
  have hinv := hasFDerivAt_ringInverse (𝕜 := ℂ) u
  rw [hu, hui] at hinv
  set G := (fieldPencil H E β ν)⁻¹
  set Lx : Site l → (Site l → ℂ) →L[ℂ] ℂ := fun x =>
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ x x)).comp
      ((-ContinuousLinearMap.mulLeftRight ℂ (Matrix (Site l) (Site l) ℂ) G G).comp
        (-((β : ℂ) • D)))
  refine ⟨ContinuousLinearMap.pi Lx, ?_, ?_⟩
  · have hfun : root_field H E β = fun w x => Ring.inverse (fieldPencil H E β w) x x :=
      funext fun w => funext fun x => root_field_eq_entry H E β w x
    rw [hfun]
    refine hasFDerivAt_pi.mpr fun x => ?_
    exact (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ x x)).hasFDerivAt.comp ν
      (hinv.comp ν hK)
  · intro v
    funext x
    have hsym := root_resolvent_symm hH hHr hdet
    have e : ContinuousLinearMap.pi Lx v x = (G * ((β : ℂ) • diagonal v) * G) x x := by
      change (-(G * (-((β : ℂ) • diagonal v)) * G)) x x = _
      rw [mul_neg, neg_mul, neg_neg]
    have h2 : ∀ i j, ((β : ℂ) • diagonal v) i j = diagonal (fun z => (β : ℂ) * v z) i j :=
      fun i j => by
        change (β : ℂ) * diagonal v i j = _
        by_cases h : i = j
        · simp [h]
        · simp [diagonal_apply_ne _ h]
    rw [e]
    simp only [Matrix.mul_apply, h2, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, mulVec, dotProduct, analyticQ, of_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [show G z x = G x z from hsym x z]
    ring


/-- The diagonal resolvent map is complex differentiable wherever the pencil is invertible. -/
theorem root_field_differentiableAt {H : Matrix (Site l) (Site l) ℂ} {E β : ℝ}
    {w : Site l → ℂ} (hdet : (fieldPencil H E β w).det ≠ 0) :
    DifferentiableAt ℂ (root_field H E β) w := by
  set D : (Site l → ℂ) →L[ℂ] Matrix (Site l) (Site l) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Site l) ℂ ℂ)
  have hK : DifferentiableAt ℂ (fieldPencil H E β) w := by
    have := (D.hasFDerivAt (x := w)).const_smul (β : ℂ) |>.const_sub
      (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ))
    exact this.differentiableAt
  have hU : IsUnit (fieldPencil H E β w) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hfun : root_field H E β = fun w x => Ring.inverse (fieldPencil H E β w) x x :=
    funext fun w => funext fun x => root_field_eq_entry H E β w x
  rw [hfun]
  refine differentiableAt_pi.mpr fun x => ?_
  exact (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ x x)).differentiableAt.comp w
    ((differentiableAt_inverse (𝕜 := ℂ) hU).comp w hK)

/-- In a real diagonal shift `b` of `H`, the width and the unknown, the diagonal resolvent map is
real analytic wherever the pencil is invertible. -/
theorem root_field_contDiffAt {H : Matrix (Site l) (Site l) ℂ} {E : ℝ}
    {p₀ : (Site l → ℝ) × ℝ} {w₀ : Site l → ℂ}
    (hdet : (fieldPencil (H + diagonal fun x => ((p₀.1 x : ℝ) : ℂ)) E p₀.2 w₀).det ≠ 0) :
    ContDiffAt ℝ ω (fun pw : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      root_field (H + diagonal fun x => ((pw.1.1 x : ℝ) : ℂ)) E pw.1.2 pw.2) (p₀, w₀) := by
  set D : (Site l → ℂ) →L[ℝ] Matrix (Site l) (Site l) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Site l) ℝ ℂ)
  set K : ((Site l → ℝ) × ℝ) × (Site l → ℂ) → Matrix (Site l) (Site l) ℂ := fun pw =>
    fieldPencil (H + diagonal fun x => ((pw.1.1 x : ℝ) : ℂ)) E pw.1.2 pw.2
  have hofR : ContDiff ℝ ω (fun b : Site l → ℝ => fun x => ((b x : ℝ) : ℂ)) :=
    contDiff_pi.mpr fun x => Complex.ofRealCLM.contDiff.comp (contDiff_pi.mp contDiff_id x)
  have hb : ContDiff ℝ ω (fun pw : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      diagonal fun x => ((pw.1.1 x : ℝ) : ℂ)) :=
    D.contDiff.comp (hofR.comp (contDiff_fst.comp contDiff_fst))
  have hw : ContDiff ℝ ω (fun pw : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      ((pw.1.2 : ℝ) : ℂ) • diagonal pw.2) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)).fun_smul
      (D.contDiff.comp contDiff_snd)
  have hK : ContDiff ℝ ω K :=
    ((contDiff_const.add hb).sub contDiff_const).sub hw
  have hU : IsUnit (K (p₀, w₀)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hfun : (fun pw : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      root_field (H + diagonal fun x => ((pw.1.1 x : ℝ) : ℂ)) E pw.1.2 pw.2) =
      fun pw x => Ring.inverse (K pw) x x :=
    funext fun pw => funext fun x => root_field_eq_entry _ E _ _ x
  rw [hfun]
  refine contDiffAt_pi.mpr fun x => ?_
  have hinv : ContDiffAt ℝ ω Ring.inverse (K (p₀, w₀)) := by
    have := contDiffAt_ringInverse ℝ (n := ω) hU.unit
    rwa [hU.unit_spec] at this
  exact (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ x x)).contDiff.contDiffAt.comp
    (p₀, w₀) (hinv.comp (p₀, w₀) hK.contDiffAt)

end Deriv

/-- The derivative at `0` of the conjugated map at a positive root of a real symmetric `H` is
similar to `Q`: with `d = ν − ν̄`, it is `v ↦ d⁻¹ Q (d v)`. -/
theorem root_phi_hasFDerivAt {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E β : ℝ} {ν : Site l → ℂ} (hν : IsPositiveRoot H E β ν) :
    ∃ T : (Site l → ℂ) →L[ℂ] (Site l → ℂ), HasFDerivAt (root_phi H E β ν) T 0 ∧
      ∀ v x, (ν x - conj (ν x)) * T v x =
        (analyticQ (fieldPencil H E β ν)⁻¹ β *ᵥ fun z => (ν z - conj (ν z)) * v z) x := by
  obtain ⟨L, hL, hLQ⟩ := root_field_hasFDerivAt hH hHr hν.1
  have hd : ∀ x, ν x - conj (ν x) ≠ 0 := fun x => root_sub_conj_ne_zero (hν.2.2 x)
  set D₂ : (Site l → ℂ) →L[ℂ] (Site l → ℂ) := ContinuousLinearMap.pi fun x =>
    (ν x - conj (ν x)) • ContinuousLinearMap.proj x
  set D₁ : (Site l → ℂ) →L[ℂ] (Site l → ℂ) := ContinuousLinearMap.pi fun x =>
    (ν x - conj (ν x))⁻¹ • ContinuousLinearMap.proj x
  have h0 : root_cayInv ν 0 = ν := funext fun x => by simp [root_cayInv]
  have hfix : root_field H E β ν = ν := funext fun x => (hν.2.1 x).symm
  have hD₂ : HasFDerivAt (root_cayInv ν) D₂ 0 := by
    refine hasFDerivAt_pi.mpr fun x => ?_
    have h : HasDerivAt (fun t : ℂ => (ν x - conj (ν x) * t) / (1 - t)) (ν x - conj (ν x)) 0 := by
      have := ((hasDerivAt_const (0 : ℂ) (ν x)).sub
        ((hasDerivAt_id (0 : ℂ)).const_mul (conj (ν x)))).div
        ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (0 : ℂ))) (by simp)
      convert this using 1
      · funext t
        simp
      · simp
        ring
    exact h.comp_hasFDerivAt (0 : Site l → ℂ)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site l => ℂ) x).hasFDerivAt
  have hD₁ : HasFDerivAt (root_cay ν) D₁ ν := by
    refine hasFDerivAt_pi.mpr fun x => ?_
    have h : HasDerivAt (fun t : ℂ => (t - ν x) / (t - conj (ν x))) (ν x - conj (ν x))⁻¹
        (ν x) := by
      have := ((hasDerivAt_id (ν x)).sub (hasDerivAt_const (ν x) (ν x))).div
        ((hasDerivAt_id (ν x)).sub (hasDerivAt_const (ν x) (conj (ν x)))) (hd x)
      convert this using 1
      · funext t
        simp
      · simp
        field_simp
    exact h.comp_hasFDerivAt ν
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site l => ℂ) x).hasFDerivAt
  refine ⟨D₁.comp (L.comp D₂), ?_, ?_⟩
  · have hL' : HasFDerivAt (root_field H E β) L (root_cayInv ν 0) := by rwa [h0]
    have hD₁' : HasFDerivAt (root_cay ν) D₁ (root_field H E β (root_cayInv ν 0)) := by
      rwa [h0, hfix]
    exact hD₁'.comp (0 : Site l → ℂ) (hL'.comp (0 : Site l → ℂ) hD₂)
  · intro v x
    have hD₂v : D₂ v = fun z => (ν z - conj (ν z)) * v z := by
      funext z
      simp [D₂]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, hD₂v, D₁,
      ContinuousLinearMap.pi_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, hLQ]
    rw [mul_inv_cancel_left₀ (hd x)]

/-- The conjugated map is complex differentiable on the unit polydisk. -/
theorem root_phi_differentiableOn {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    {E β : ℝ} (hβ : 0 < β) {ν : Site l → ℂ} (hν : ∀ x, 0 < (ν x).im) :
    DifferentiableOn ℂ (root_phi H E β ν) (Metric.ball 0 1) := by
  intro u hu
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one] at hu
  have hne : ∀ x, 1 - u x ≠ 0 := fun x h => by
    rw [sub_eq_zero] at h
    have := hu x
    rw [← h] at this
    simp at this
  have hw : ∀ z, 0 < (root_cayInv ν u z).im := fun z => root_cayInv_im_pos (hν z) (hu z)
  have hF : ∀ z, 0 < (root_field H E β (root_cayInv ν u) z).im :=
    root_inv_diag_im_pos hH hβ hw
  have hD₂ : DifferentiableAt ℂ (root_cayInv ν) u := by
    refine differentiableAt_pi.mpr fun x => ?_
    change DifferentiableAt ℂ (fun w : Site l → ℂ => (ν x - conj (ν x) * w x) / (1 - w x)) u
    fun_prop (disch := exact hne x)
  have hD₁ : DifferentiableAt ℂ (root_cay ν) (root_field H E β (root_cayInv ν u)) := by
    refine differentiableAt_pi.mpr fun x => ?_
    change DifferentiableAt ℂ (fun w : Site l → ℂ => (w x - ν x) / (w x - conj (ν x))) _
    have hne' : root_field H E β (root_cayInv ν u) x - conj (ν x) ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp at this
      linarith [hF x, hν x]
    fun_prop (disch := exact hne')
  exact (hD₁.comp u ((root_field_differentiableAt (root_det_ne_zero hH hβ hw)).comp u
    hD₂)).differentiableWithinAt


/-! ### Iterates of the derivative -/

/-- Iterating the analytic gap: `Σ |(Q^k v)_x|² ≤ (q²)^k Σ |v_x|²`. -/
theorem root_gap_pow {Q : Matrix (Site l) (Site l) ℂ} {q : ℝ} (hgap : AnalyticGap Q q) (k : ℕ)
    (v : Site l → ℂ) : ∑ x, ‖((Q ^ k) *ᵥ v) x‖ ^ 2 ≤ (q ^ 2) ^ k * ∑ x, ‖v x‖ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' Q k, ← mulVec_mulVec]
    calc _ ≤ q ^ 2 * ∑ x, ‖((Q ^ k) *ᵥ v) x‖ ^ 2 := hgap _
      _ ≤ q ^ 2 * ((q ^ 2) ^ k * ∑ x, ‖v x‖ ^ 2) := mul_le_mul_of_nonneg_left ih (sq_nonneg q)
      _ = _ := by ring

/-- If `d T v = Q (d v)` coordinatewise, then `d T^k v = Q^k (d v)`. -/
theorem root_pow_apply {T : (Site l → ℂ) →L[ℂ] (Site l → ℂ)} {Q : Matrix (Site l) (Site l) ℂ}
    {d : Site l → ℂ} (hT : ∀ v x, d x * T v x = (Q *ᵥ fun z => d z * v z) x) (k : ℕ)
    (v : Site l → ℂ) : (fun x => d x * (T ^ k) v x) = (Q ^ k) *ᵥ fun z => d z * v z := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ T k, mul_apply_eq_comp, ih, pow_succ Q k, ← mulVec_mulVec]
    congr 1
    funext x
    exact hT v x

/-! ### The two theorems -/

/-- A positive root with an analytic gap `0 ≤ q < 1` is the only positive root
(§5.1.3 [sc-A3-3]). -/
theorem positiveRoot_unique {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E β q : ℝ} (hβ : 0 < β) (hq : 0 ≤ q ∧ q < 1)
    {ν ν' : Site l → ℂ} (hν : IsPositiveRoot H E β ν)
    (hgap : AnalyticGap (analyticQ (fieldPencil H E β ν)⁻¹ β) q)
    (hν' : IsPositiveRoot H E β ν') : ν' = ν := by
  classical
  have hy := hν.2.2
  obtain ⟨T, hT, hTQ⟩ := root_phi_hasFDerivAt hH hHr hν
  have hd : ∀ x, ν x - conj (ν x) ≠ 0 := fun x => root_sub_conj_ne_zero (hy x)
  obtain ⟨hu, hfix⟩ := root_fixed hy hν'
  set u := root_cay ν ν' with hu_def
  have hΦ0 := root_phi_zero hν
  have hmaps := root_mapsTo_ball (E := E) hH hβ hy
  have hdiff := root_phi_differentiableOn (E := E) hH hβ hy
  by_contra hne
  have hu0 : u ≠ 0 := by
    intro h0
    apply hne
    have hne' : ∀ x, ν' x - conj (ν x) ≠ 0 := fun x h => by
      have := congrArg Complex.im h
      simp at this
      linarith [hy x, hν'.2.2 x]
    calc ν' = root_cayInv ν u := (funext fun x => root_cayInv_cay (hy x) (hne' x)).symm
      _ = root_cayInv ν 0 := by rw [h0]
      _ = ν := funext fun x => by simp [root_cayInv]
  obtain ⟨j, hj⟩ := Finite.exists_max fun x => ‖u x‖
  set r := ‖u j‖ with hr_def
  have hr0 : 0 < r := by
    obtain ⟨x, hx⟩ : ∃ x, u x ≠ 0 := by
      by_contra h
      push Not at h
      exact hu0 (funext h)
    exact lt_of_lt_of_le (norm_pos_iff.mpr hx) (hj x)
  have hr1 : r < 1 := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one] at hu
    exact hu j
  set A := ∑ z, ‖ν z - conj (ν z)‖ ^ 2 with hA_def
  have hA : 0 < A := Finset.sum_pos (fun z _ => by have := hd z; positivity) Finset.univ_nonempty
  have hdj : 0 < ‖ν j - conj (ν j)‖ ^ 2 := by have := hd j; positivity
  have hq2 : q ^ 2 < 1 := by nlinarith [hq.1, hq.2]
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hdj hA) hq2
  set Ψ := (root_phi H E β ν)^[k] with hΨ_def
  have hΨmaps : Set.MapsTo Ψ (Metric.ball 0 1) (Metric.ball 0 1) := hmaps.iterate k
  have hΨdiff : DifferentiableOn ℂ Ψ (Metric.ball 0 1) := by
    have key : ∀ m : ℕ, DifferentiableOn ℂ (root_phi H E β ν)^[m] (Metric.ball 0 1) := by
      intro m
      induction m with
      | zero => exact differentiableOn_id
      | succ m ih =>
        rw [Function.iterate_succ]
        exact ih.comp hdiff hmaps
    exact key k
  have hΨT : HasFDerivAt Ψ (T ^ k) 0 := hT.iterate hΦ0 k
  have hΨ0 : Ψ 0 = 0 := Function.iterate_fixed hΦ0 k
  have hΨu : Ψ u = u := Function.iterate_fixed hfix k
  set w : Site l → ℂ := (r : ℂ)⁻¹ • u with hw_def
  have hw : ∀ z, ‖w z‖ ≤ 1 := fun z => by
    rw [hw_def, Pi.smul_apply, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr0, inv_mul_le_iff₀ hr0, mul_one]
    exact hj z
  have hwn : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr hw
  have hbound : ‖(T ^ k) w j‖ < 1 := by
    have h1 := congrFun (root_pow_apply (d := fun x => ν x - conj (ν x)) hTQ k w) j
    have h2 : ‖((analyticQ (fieldPencil H E β ν)⁻¹ β ^ k) *ᵥ
        fun z => (ν z - conj (ν z)) * w z) j‖ ^ 2 ≤
        ∑ x, ‖((analyticQ (fieldPencil H E β ν)⁻¹ β ^ k) *ᵥ
          fun z => (ν z - conj (ν z)) * w z) x‖ ^ 2 :=
      Finset.single_le_sum (f := fun x => ‖((analyticQ (fieldPencil H E β ν)⁻¹ β ^ k) *ᵥ
          fun z => (ν z - conj (ν z)) * w z) x‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ j)
    have h3 := root_gap_pow hgap k (fun z => (ν z - conj (ν z)) * w z)
    have h4 : ∑ x, ‖(ν x - conj (ν x)) * w x‖ ^ 2 ≤ A := Finset.sum_le_sum fun x _ => by
      rw [norm_mul, mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hw x))
    have h5 : ‖ν j - conj (ν j)‖ ^ 2 * ‖(T ^ k) w j‖ ^ 2 < ‖ν j - conj (ν j)‖ ^ 2 * 1 := by
      calc ‖ν j - conj (ν j)‖ ^ 2 * ‖(T ^ k) w j‖ ^ 2
          = ‖((analyticQ (fieldPencil H E β ν)⁻¹ β ^ k) *ᵥ
              fun z => (ν z - conj (ν z)) * w z) j‖ ^ 2 := by
            rw [← h1, norm_mul, mul_pow]
        _ ≤ (q ^ 2) ^ k * A :=
            h2.trans (h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity)))
        _ < ‖ν j - conj (ν j)‖ ^ 2 / A * A := mul_lt_mul_of_pos_right hk hA
        _ = ‖ν j - conj (ν j)‖ ^ 2 * 1 := by field_simp
    have h6 : ‖(T ^ k) w j‖ ^ 2 < 1 := lt_of_mul_lt_mul_left h5 hdj.le
    nlinarith [norm_nonneg ((T ^ k) w j)]
  set g : ℂ → ℂ := fun z => Ψ (z • w) j with hg_def
  have hline : Set.MapsTo (fun z : ℂ => z • w) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_smul]
    calc ‖z‖ * ‖w‖ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hwn (norm_nonneg z)
      _ < 1 := by rw [mul_one]; exact hz
  have hgd : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    have : DifferentiableOn ℂ (fun z : ℂ => Ψ (z • w)) (Metric.ball 0 1) :=
      hΨdiff.comp (differentiableOn_id.smul_const w) hline
    exact differentiableOn_pi.mp this j
  have hg0 : g 0 = 0 := by simp [hg_def, hΨ0]
  have hgmaps : Set.MapsTo g (Metric.ball 0 1) (Metric.closedBall (g 0) 1) := by
    intro z hz
    rw [hg0, mem_closedBall_zero_iff]
    have := hΨmaps (hline hz)
    rw [mem_ball_zero_iff] at this
    exact (norm_le_pi_norm (Ψ (z • w)) j).trans this.le
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact hr1
  have hrw : (r : ℂ) • w = u := by
    rw [hw_def, smul_smul, mul_inv_cancel₀ hrne, one_smul]
  have hgr : g r = u j := by
    change Ψ ((r : ℂ) • w) j = u j
    rw [hrw, hΨu]
  have hslope : ‖dslope g 0 r‖ = 1 / 1 := by
    rw [dslope_of_ne _ hrne, slope_def_module, hgr, hg0, sub_zero, sub_zero, norm_smul,
      norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, ← hr_def,
      inv_mul_cancel₀ hr0.ne', div_one]
  have haff := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hgd hgmaps hr_mem hslope
  have hderiv1 : HasDerivAt g (dslope g 0 r) 0 := by
    have h : HasDerivAt (fun z : ℂ => g 0 + (z - 0) • dslope g 0 r) (dslope g 0 r) 0 := by
      have := (((hasDerivAt_id (0 : ℂ)).sub_const 0).smul_const (dslope g 0 r)).const_add (g 0)
      simpa using this
    exact h.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 one_pos) haff)
  have hderiv2 : HasDerivAt g ((T ^ k) w j) 0 := by
    have hl : HasDerivAt (fun z : ℂ => z • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const w
    have hΨT' : HasFDerivAt Ψ (T ^ k) ((fun z : ℂ => z • w) 0) := by simpa using hΨT
    exact hasDerivAt_pi.mp (hΨT'.comp_hasDerivAt (0 : ℂ) hl) j
  rw [hderiv1.unique hderiv2] at hslope
  norm_num at hslope
  linarith


/-- The smooth local branch through a gapped positive root, in a real diagonal shift `b` of `H`
and the width `β` (§5.2.2 [sc-A4-2], Jacobian `I − Q`). -/
theorem positiveRoot_localBranch {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E β q : ℝ} (hβ : 0 < β) (hq : 0 ≤ q ∧ q < 1)
    {ν : Site l → ℂ} (hν : IsPositiveRoot H E β ν)
    (hgap : AnalyticGap (analyticQ (fieldPencil H E β ν)⁻¹ β) q) :
    ∃ U ∈ nhds ((0 : Site l → ℝ), β), ∃ f : (Site l → ℝ) × ℝ → (Site l → ℂ),
      ContDiffOn ℝ (⊤ : ℕ∞) f U ∧ f (0, β) = ν ∧
      ∀ p ∈ U, IsPositiveRoot (H + diagonal fun x => ((p.1 x : ℝ) : ℂ)) E p.2 (f p) := by
  classical
  set R : ((Site l → ℝ) × ℝ) × (Site l → ℂ) → (Site l → ℂ) := fun pw =>
    pw.2 - root_field (H + diagonal fun x => ((pw.1.1 x : ℝ) : ℂ)) E pw.1.2 pw.2 with hR_def
  set u₀ : ((Site l → ℝ) × ℝ) × (Site l → ℂ) := (((0 : Site l → ℝ), β), ν) with hu₀
  have hH0 : (H + diagonal fun x => (((0 : Site l → ℝ) x : ℝ) : ℂ)) = H := by simp
  have hfix : root_field H E β ν = ν := funext fun x => (hν.2.1 x).symm
  have hRu : R u₀ = 0 := by
    simp only [hR_def, hu₀, hH0, hfix, sub_self]
  have hdet0 : (fieldPencil (H + diagonal fun x => (((u₀.1.1 x : ℝ)) : ℂ)) E u₀.1.2 u₀.2).det
      ≠ 0 := by
    simp only [hu₀, hH0]
    exact isUnit_iff_ne_zero.mp hν.1
  have hRc : ContDiffAt ℝ ω R u₀ := contDiffAt_snd.sub (root_field_contDiffAt hdet0)
  obtain ⟨L, hL, hLQ⟩ := root_field_hasFDerivAt hH hHr hν.1
  have hRw : HasFDerivAt (fun w => R (u₀.1, w))
      (ContinuousLinearMap.id ℝ (Site l → ℂ) - L.restrictScalars ℝ) ν := by
    have hfun : (fun w => R (u₀.1, w)) = fun w => w - root_field H E β w := by
      funext w
      simp only [hR_def, hu₀, hH0]
    rw [hfun]
    exact (hasFDerivAt_id ν).sub (hL.restrictScalars ℝ)
  have hRw' : HasFDerivAt (fun w => R (u₀.1, w))
      ((fderiv ℝ R u₀).comp (ContinuousLinearMap.inr ℝ _ _)) ν :=
    (hRc.differentiableAt (by simp)).hasFDerivAt.comp ν (hasFDerivAt_prodMk_right u₀.1 ν)
  have hEq := hRw'.unique hRw
  set M := ContinuousLinearMap.id ℝ (Site l → ℂ) - L.restrictScalars ℝ with hM
  have hinj : Function.Injective M := by
    intro v₁ v₂ hv
    set v := v₁ - v₂
    have hv0 : M v = 0 := by rw [map_sub, hv, sub_self]
    have hvQ : analyticQ (fieldPencil H E β ν)⁻¹ β *ᵥ v = v := by
      rw [← hLQ]
      have : v - L v = 0 := hv0
      exact (sub_eq_zero.mp this).symm
    have hg := hgap v
    rw [hvQ] at hg
    have h0 : 0 ≤ ∑ x, ‖v x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hq2 : q ^ 2 < 1 := by nlinarith [hq.1, hq.2]
    have hS : ∑ x, ‖v x‖ ^ 2 = 0 := by
      by_contra hpos
      have hp : 0 < ∑ x, ‖v x‖ ^ 2 := lt_of_le_of_ne h0 (Ne.symm hpos)
      have := mul_lt_mul_of_pos_right hq2 hp
      linarith
    have hv00 : v = 0 := funext fun x => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hS x
        (Finset.mem_univ _)
      simpa using this
    exact sub_eq_zero.mp hv00
  have hinv : ((fderiv ℝ R u₀).comp (ContinuousLinearMap.inr ℝ _ _)).IsInvertible := by
    rw [hEq]
    refine ⟨(LinearEquiv.ofInjectiveEndo (M : (Site l → ℂ) →ₗ[ℝ] (Site l → ℂ))
      hinj).toContinuousLinearEquiv, ?_⟩
    ext v
    simp
  have pn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set f := hRc.implicitFunction pn hinv with hf_def
  have hf0 : f u₀.1 = u₀.2 := hRc.implicitFunction_apply_self pn hinv
  have hfc : ContDiffAt ℝ ω f u₀.1 := hRc.contDiffAt_implicitFunction pn hinv
  have h1 := hRc.eventually_apply_implicitFunction pn hinv
  have h2 : ∀ᶠ p in nhds u₀.1, ContDiffAt ℝ ω f p := hfc.eventually (by simp)
  have h3 : ∀ᶠ p in nhds u₀.1, 0 < p.2 :=
    (continuous_snd.tendsto u₀.1).eventually (lt_mem_nhds hβ)
  have h4 : ∀ᶠ p in nhds u₀.1, ∀ x, 0 < (f p x).im := by
    rw [Filter.eventually_all]
    intro x
    have ht : Filter.Tendsto (fun p => (f p x).im) (nhds u₀.1) (nhds (ν x).im) := by
      have := (Complex.continuous_im.tendsto _).comp
        (((continuous_apply x).tendsto _).comp hfc.continuousAt.tendsto)
      rwa [Function.comp_def, Function.comp_def, hf0] at this
    exact ht.eventually (lt_mem_nhds (hν.2.2 x))
  refine ⟨{p | R (p, f p) = R u₀ ∧ ContDiffAt ℝ ω f p ∧ 0 < p.2 ∧ ∀ x, 0 < (f p x).im},
    h1.and (h2.and (h3.and h4)), f, ?_, hf0, ?_⟩
  · intro p hp
    exact (hp.2.1.of_le le_top).contDiffWithinAt
  · rintro p ⟨hp1, -, hp3, hp4⟩
    have hHp : (H + diagonal fun x => ((p.1 x : ℝ) : ℂ)).IsHermitian :=
      hH.add (isHermitian_diagonal_of_self_adjoint _
        (funext fun x => Complex.conj_ofReal (p.1 x)))
    refine ⟨isUnit_iff_ne_zero.mpr (root_det_ne_zero hHp hp3 hp4), fun x => ?_, hp4⟩
    rw [hRu] at hp1
    exact congrFun (sub_eq_zero.mp hp1) x


end Anderson2D.Flow
