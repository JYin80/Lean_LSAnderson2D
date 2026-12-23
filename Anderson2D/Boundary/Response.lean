module

public import Anderson2D.Boundary.Layer
public import Anderson2D.Boundary.ShiftTrace
public import Anderson2D.Boundary.Branch
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Response of a resonant cell, §38.2.3

The inverse argument on the root, the punctured cell and the retained boundary coordinates, the
root and amplitude entries, the exterior weight and the Schur matrix behind the cell, the length
of the exceptional branch shifts, and the small-response estimate (38.22).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Boundary

open Anderson2D.Transmission Anderson2D.Transmission.Resonant

/-! ### Response, §38.2.3 -/

section Response

variable {ιP : Type*} [Fintype ιP] [DecidableEq ιP]

/-- The inverse argument of (38.21) on root ⊕ `J` ⊕ `Π`, with root potential `r` and
root strength `a`. -/
def respMat (L : ℕ) (v : punctSet L → ℝ) (E r a : ℝ) (N : Matrix (punctSet L) ιP ℝ)
    (Th : Matrix ιP ιP ℂ) :
    Matrix (Unit ⊕ (punctSet L ⊕ ιP)) (Unit ⊕ (punctSet L ⊕ ιP)) ℂ :=
  Matrix.fromBlocks (Matrix.of fun _ _ => ((r - E : ℝ) : ℂ) - Complex.I * a)
    (Matrix.of fun _ q => Sum.elim (fun x => ((rootCol L x : ℝ) : ℂ)) 0 q)
    (Matrix.of fun q _ => Sum.elim (fun x => ((rootCol L x : ℝ) : ℂ)) 0 q)
    (Matrix.fromBlocks ((cellMat L v E).map fun t : ℝ => (t : ℂ)) (N.map fun t : ℝ => (t : ℂ))
      (Nᵀ.map fun t : ℝ => (t : ℂ)) Th)

/-- `g = κ_c G₀₀` of (38.21). -/
def respRoot (L : ℕ) (v : punctSet L → ℝ) (E r a κ : ℝ) (N : Matrix (punctSet L) ιP ℝ)
    (Th : Matrix ιP ιP ℂ) : ℂ :=
  (κ : ℂ) * (respMat L v E r a N Th)⁻¹ (Sum.inl ()) (Sum.inl ())

/-- `t = √(a/κ_c) k̂ᵀ u_Π` with `u = √κ_c G e₀`, (38.21). -/
def respAmp (L : ℕ) (v : punctSet L → ℝ) (E r a κ : ℝ) (N : Matrix (punctSet L) ιP ℝ)
    (Th : Matrix ιP ιP ℂ) (kh : ιP → ℂ) : ℂ :=
  (Real.sqrt (a / κ) : ℂ) * ∑ j, kh j *
    ((Real.sqrt κ : ℂ) * (respMat L v E r a N Th)⁻¹ (Sum.inr (Sum.inr j)) (Sum.inl ()))

/-- `ρ = ‖k_*‖² = ‖(T̂ - i)⁻¹ k̂‖²`. -/
def extWeight (Th : Matrix ιP ιP ℂ) (kh : ιP → ℂ) : ℝ := vecSq ((Th - Complex.I • 1)⁻¹ *ᵥ kh)

/-- `𝓑 = T̂ - N_bᵀ A⁻¹ N_b`. -/
def schurB (L : ℕ) (v : punctSet L → ℝ) (E : ℝ) (N : Matrix (punctSet L) ιP ℝ)
    (Th : Matrix ιP ιP ℂ) : Matrix ιP ιP ℂ :=
  Th - (Nᵀ * (cellMat L v E)⁻¹ * N).map fun t : ℝ => (t : ℂ)

/-- The root potential `v₀ = c + κ_c b₀ + d`. -/
def rootPot (L : ℕ) (v : punctSet L → ℝ) (E κ b₀ d : ℝ) : ℝ := calRoot L v E + κ * b₀ + d

end Response

/-! ### Linear algebra for the response -/

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- `v* v = ‖v‖²`. -/
private theorem response_star_dot_self (v : ι → ℂ) : star v ⬝ᵥ v = ((vecSq v : ℝ) : ℂ) := by
  simp only [dotProduct, vecSq, Pi.star_apply, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Complex.star_def, Complex.conj_mul']; push_cast; ring

omit [DecidableEq ι] in
/-- The squared norm is nonnegative. -/
private theorem response_vecSq_nonneg (v : ι → ℂ) : 0 ≤ vecSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq ι] in
/-- The quadratic form of a real symmetric matrix is real. -/
private theorem response_realForm_im (S : Matrix ι ι ℝ) (hS : Sᵀ = S) (v : ι → ℂ) :
    (star v ⬝ᵥ (S.map (fun t : ℝ => (t : ℂ)) *ᵥ v)).im = 0 := by
  have h1 : (star v ⬝ᵥ (S.map (fun t : ℝ => (t : ℂ)) *ᵥ v)).im =
      ∑ i, ∑ j, S i j * (star (v i) * v j).im := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.im_sum, Matrix.map_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.star_apply, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have h2 : ∀ i j, (star (v j) * v i).im = -(star (v i) * v j).im := by
    intro i j
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have h3 : ∑ i, ∑ j, S i j * (star (v i) * v j).im =
      -∑ i, ∑ j, S i j * (star (v i) * v j).im := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrFun (congrFun hS i) j
    rw [Matrix.transpose_apply] at this
    rw [h2, ← this]
    ring
  rw [h1]
  linarith

/-- Absorption makes a matrix passive. -/
private theorem response_passive_of_absorbs {Z : Matrix ι ι ℂ} {η : ℝ} (hη : 0 ≤ η)
    (h : AbsorbsOn Z 1 η) : IsPassive Z := fun v =>
  le_trans (mul_nonneg hη (response_vecSq_nonneg _)) (h v)

/-- A matrix with absorption `η > 0` is invertible. -/
private theorem response_isUnit_of_absorbs {Z : Matrix ι ι ℂ} {η : ℝ} (hη : 0 < η)
    (h : AbsorbsOn Z 1 η) : IsUnit Z.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hZv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 := h v
  rw [hZv, dotProduct_zero, Complex.zero_im, neg_zero, Matrix.one_mulVec] at h1
  have h2 : 0 < vecSq v := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i))
  nlinarith

/-- For an invertible `Z` and a real vector `b`, `Im (bᵀ Z⁻¹ b) = -Im (y* Z y)` with
`y = Z⁻¹ b`. -/
private theorem response_im_form_inv {Z : Matrix ι ι ℂ} (hZ : IsUnit Z.det) (b : ι → ℝ) :
    ((fun i => (b i : ℂ)) ⬝ᵥ (Z⁻¹ *ᵥ fun i => (b i : ℂ))).im =
      -(star (Z⁻¹ *ᵥ fun i => (b i : ℂ)) ⬝ᵥ (Z *ᵥ (Z⁻¹ *ᵥ fun i => (b i : ℂ)))).im := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hZ, Matrix.one_mulVec]
  set y := Z⁻¹ *ᵥ fun i => (b i : ℂ)
  have : star y ⬝ᵥ (fun i => (b i : ℂ)) = star ((fun i => (b i : ℂ)) ⬝ᵥ y) := by
    simp only [dotProduct, star_sum, Pi.star_apply, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [this, Complex.star_def, Complex.conj_im, neg_neg]

/-- The diagonal entries of the inverse of a passive matrix have `Im ≥ 0`. -/
private theorem response_im_inv_diag_nonneg {Z : Matrix ι ι ℂ} (hZ : IsUnit Z.det)
    (hp : IsPassive Z) (k : ι) : 0 ≤ (Z⁻¹ k k).im := by
  have h := response_im_form_inv hZ (Pi.single k (1 : ℝ) : ι → ℝ)
  have e : ((fun i => (((Pi.single k (1 : ℝ) : ι → ℝ) i : ℝ) : ℂ)) ⬝ᵥ
      (Z⁻¹ *ᵥ fun i => (((Pi.single k (1 : ℝ) : ι → ℝ) i : ℝ) : ℂ))) = Z⁻¹ k k := by
    have hs : (fun i => (((Pi.single k (1 : ℝ) : ι → ℝ) i : ℝ) : ℂ)) = Pi.single k 1 := by
      funext i; by_cases hi : i = k <;> simp [hi]
    rw [hs, single_dotProduct, one_mul, Matrix.mulVec_single_one]
    rfl
  rw [e] at h
  rw [h]
  exact hp _

omit [DecidableEq ι] in
/-- `(Tr Im M).re = Im Tr M`. -/
private theorem response_re_trace_imPart (M : Matrix ι ι ℂ) :
    (Matrix.trace (Anderson2D.Warm.imPart M)).re = (Matrix.trace M).im := by
  simp only [Anderson2D.Warm.imPart, Matrix.trace_smul, Matrix.trace_sub,
    Matrix.trace_conjTranspose, smul_eq_mul]
  set t := Matrix.trace M
  have h : t - star t = ((2 * t.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp; ring
  rw [h]
  simp [Complex.mul_re, Complex.inv_re, Complex.inv_im]

/-- Absorption `η > 0` bounds every entry of the inverse by `1/η`. -/
private theorem response_inv_entry_le {Z : Matrix ι ι ℂ} {η : ℝ} (hη : 0 < η)
    (h : AbsorbsOn Z 1 η) (j k : ι) : ‖Z⁻¹ j k‖ ≤ 1 / η := by
  have hZ := response_isUnit_of_absorbs hη h
  have hP : (1 : Matrix ι ι ℂ) * 1 = 1 := Matrix.one_mul 1
  have hB := proj_inv_le hη hP Matrix.conjTranspose_one hZ h (Pi.single k 1)
  rw [Matrix.one_mul, Matrix.mul_one] at hB
  have h1 : ∑ i, ‖(Pi.single k (1 : ℂ) : ι → ℂ) i‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  rw [h1, mul_one, Matrix.mulVec_single_one] at hB
  have h2 : ‖Z⁻¹ j k‖ ^ 2 ≤ (1 / η) ^ 2 :=
    le_trans (Finset.single_le_sum (f := fun i => ‖Z⁻¹ i k‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)) (by simpa [Matrix.col_apply] using hB)
  exact (abs_le_of_sq_le_sq' h2 (by positivity)).2

end Generic

/-- The derivative of an entry of the inverse: `(Y⁻¹)' = -Y⁻¹ Y' Y⁻¹` at an invertible point,
from the derivatives of the entries of `Y`. -/
private theorem response_hasDerivAt_inv {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Y : ℝ → Matrix ι ι 𝕜} {D : Matrix ι ι 𝕜} {t : ℝ}
    (hY : ∀ i j, HasDerivAt (fun s => Y s i j) (D i j) t) (hu : IsUnit (Y t).det) (i j : ι) :
    HasDerivAt (fun s => (Y s)⁻¹ i j) ((-((Y t)⁻¹ * D * (Y t)⁻¹)) i j) t := by
  have hYc : ContinuousAt Y t := by
    have h : ContinuousAt (fun s => ((Y s : Matrix ι ι 𝕜) : ι → ι → 𝕜)) t :=
      continuousAt_pi.2 fun k => continuousAt_pi.2 fun l => (hY k l).continuousAt
    exact h
  have hdet : (Y t).det ≠ 0 := hu.ne_zero
  have hdc : ContinuousAt (fun s => (Y s).det) t :=
    (continuous_id.matrix_det).continuousAt.comp hYc
  have hev : ∀ᶠ s in nhds t, (Y s).det ≠ 0 := hdc.eventually_ne hdet
  have hinv : ContinuousAt (fun s => (Y s)⁻¹) t := by
    have h1 : ContinuousAt Inv.inv (Y t) := by
      apply continuousAt_matrix_inv
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet
    exact h1.comp hYc
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Filter.Tendsto (fun s => ∑ l, ∑ k, (Y s)⁻¹ i k *
      (-(slope (fun s => Y s k l) t s)) * (Y t)⁻¹ l j) (nhdsWithin t {t}ᶜ)
      (nhds (∑ l, ∑ k, (Y t)⁻¹ i k * (-(D k l)) * (Y t)⁻¹ l j)) := by
    refine tendsto_finsetSum _ fun l _ => tendsto_finsetSum _ fun k _ => ?_
    refine Filter.Tendsto.mul_const _ (Filter.Tendsto.mul ?_ ?_)
    · have h1 : ContinuousAt (fun s => (Y s)⁻¹ i k) t := by
        have := (continuous_apply k).continuousAt.comp ((continuous_apply i).continuousAt.comp hinv)
        exact this
      exact h1.tendsto.mono_left nhdsWithin_le_nhds
    · exact (hasDerivAt_iff_tendsto_slope.1 (hY k l)).neg
  have hval : (∑ l, ∑ k, (Y t)⁻¹ i k * (-(D k l)) * (Y t)⁻¹ l j) =
      (-((Y t)⁻¹ * D * (Y t)⁻¹)) i j := by
    simp only [Matrix.neg_apply, Matrix.mul_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [← hval]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with s hs hds
  have hus : IsUnit (Y s).det := isUnit_iff_ne_zero.2 hds
  have hres : (Y s)⁻¹ - (Y t)⁻¹ = (Y s)⁻¹ * (Y t - Y s) * (Y t)⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hus, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  have he := congrFun (congrFun hres i) j
  simp only [Matrix.sub_apply, Matrix.mul_apply] at he
  rw [slope_def_module, he]
  simp only [slope_def_module, RCLike.real_smul_eq_coe_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  ring


/-- `Im` of a complex derivative. -/
private theorem response_hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun x => (f x).im) f'.im x := by
  have := (Complex.imCLM.hasFDerivAt.comp x h.hasFDerivAt).hasDerivAt
  simpa using! this

/-- The derivative of `Tr (M t * C)` from the derivatives of the entries of `M`. -/
private theorem response_hasDerivAt_trace_mul {ι : Type*} [Fintype ι] {M : ℝ → Matrix ι ι ℂ}
    {M' C : Matrix ι ι ℂ} {t : ℝ} (hM : ∀ i j, HasDerivAt (fun s => M s i j) (M' i j) t) :
    HasDerivAt (fun s => Matrix.trace (M s * C)) (Matrix.trace (M' * C)) t := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun k _ => (hM i k).mul_const _

/-- Continuity on a set of a product of matrix-valued maps. -/
private theorem response_continuousOn_mul {𝕜 : Type*} [RCLike 𝕜] {α ι : Type*}
    [TopologicalSpace α] [Fintype ι] {s : Set α} {A B : α → Matrix ι ι 𝕜}
    (hA : ContinuousOn A s) (hB : ContinuousOn B s) :
    ContinuousOn (fun x => A x * B x) s := by
  rw [continuousOn_iff_continuous_domRestrict] at *
  exact hA.matrix_mul hB

/-- Continuity on a set of `Im Tr` of a matrix-valued map. -/
private theorem response_continuousOn_imTrace {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {s : Set α} {A : α → Matrix ι ι ℂ} (hA : ContinuousOn A s) :
    ContinuousOn (fun x => (Matrix.trace (A x)).im) s := by
  rw [continuousOn_iff_continuous_domRestrict] at *
  exact Complex.continuous_im.comp hA.matrix_trace

/-- Continuity on a set of the inverse of an invertible matrix-valued map. -/
private theorem response_continuousOn_inv {𝕜 : Type*} [RCLike 𝕜] {α ι : Type*}
    [TopologicalSpace α] [Fintype ι] [DecidableEq ι] {s : Set α} {A : α → Matrix ι ι 𝕜}
    (hA : ContinuousOn A s)
    (hu : ∀ x ∈ s, IsUnit (A x).det) : ContinuousOn (fun x => (A x)⁻¹) s := by
  intro x hx
  have h1 : ContinuousAt Inv.inv (A x) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hu x hx).ne_zero
  exact h1.comp_continuousWithinAt (hA x hx)

/-- A matrix-valued map is continuous on a set when its entries are. -/
private theorem response_continuousOn_of_entries {𝕜 : Type*} [RCLike 𝕜] {α ι : Type*}
    [TopologicalSpace α] {s : Set α} {A : α → Matrix ι ι 𝕜}
    (h : ∀ i j, ContinuousOn (fun x => A x i j) s) : ContinuousOn A s := by
  have : ContinuousOn (fun x => ((A x : Matrix ι ι 𝕜) : ι → ι → 𝕜)) s :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => h i j
  exact this

/-- A bound on the entries of a matrix-valued map that is continuous on `[a, b]`. -/
private theorem response_entry_bound {ι : Type*} [Finite ι] {A : ℝ → Matrix ι ι ℂ} {a b : ℝ}
    (h : ∀ i j, ContinuousOn (fun x => A x i j) (Set.Icc a b)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Set.Icc a b, ∀ i j, ‖A x i j‖ ≤ B := by
  have := Fintype.ofFinite ι
  have hc : ContinuousOn (fun x => ∑ i, ∑ j, ‖A x i j‖) (Set.Icc a b) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => (h i j).norm
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max B 0, le_max_right _ _, fun x hx i j => ?_⟩
  have h1 := hB x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
  have h2 : ‖A x i j‖ ≤ ∑ j, ‖A x i j‖ :=
    Finset.single_le_sum (f := fun j => ‖A x i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have h3 : ∑ j, ‖A x i j‖ ≤ ∑ i, ∑ j, ‖A x i j‖ :=
    Finset.single_le_sum (f := fun i => ∑ j, ‖A x i j‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  linarith [le_max_left B 0]

/-- The phase bound of §38.2.3 [step:AC3]: for a differentiable family `X` on `[a, b]` with
absorption `η > 0`, `∫_a^b Im Tr (X⁻¹ X') ≤ π dim`. The proof shifts by `s ≥ 0`, exchanges the
two integrations and bounds the vertical side by (38.3). -/
private theorem response_phase {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X X' : ℝ → Matrix ι ι ℂ} {a b η : ℝ} (hab : a ≤ b) (hη : 0 < η)
    (habs : ∀ υ ∈ Set.Icc a b, AbsorbsOn (X υ) 1 η)
    (hder : ∀ υ ∈ Set.Icc a b, ∀ i j, HasDerivAt (fun t => X t i j) (X' υ i j) υ)
    (hcont : ∀ i j, ContinuousOn (fun υ => X' υ i j) (Set.Icc a b)) :
    ∫ υ in a..b, (Matrix.trace ((X υ)⁻¹ * X' υ)).im ≤ Real.pi * Fintype.card ι := by
  set Z : ℝ → ℝ → Matrix ι ι ℂ := fun υ s => X υ + (s : ℂ) • (1 : Matrix ι ι ℂ) with hZ
  have hZabs : ∀ υ ∈ Set.Icc a b, ∀ s : ℝ, AbsorbsOn (Z υ s) 1 η := by
    intro υ hυ s v
    have h1 := habs υ hυ v
    have h2 : star v ⬝ᵥ (Z υ s *ᵥ v) =
        star v ⬝ᵥ (X υ *ᵥ v) + (((s * vecSq v : ℝ)) : ℂ) := by
      simp only [hZ, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul, response_star_dot_self, Complex.ofReal_mul]
    rw [h2, Complex.add_im, Complex.ofReal_im, add_zero]
    exact h1
  have hZu : ∀ υ ∈ Set.Icc a b, ∀ s, IsUnit (Z υ s).det := fun υ hυ s =>
    response_isUnit_of_absorbs hη (hZabs υ hυ s)
  have hZ0 : ∀ υ, Z υ 0 = X υ := fun υ => by simp [hZ]
  -- continuity
  have hXc : ∀ i j, ContinuousOn (fun υ => X υ i j) (Set.Icc a b) := fun i j υ hυ =>
    (hder υ hυ i j).continuousAt.continuousWithinAt
  have hXm : ContinuousOn X (Set.Icc a b) := response_continuousOn_of_entries hXc
  have hX'm : ContinuousOn X' (Set.Icc a b) := response_continuousOn_of_entries hcont
  have hZc : ContinuousOn (fun p : ℝ × ℝ => Z p.1 p.2) (Set.Icc a b ×ˢ Set.univ) := by
    refine (hXm.comp continuousOn_fst fun p hp => (Set.mem_prod.1 hp).1).add ?_
    exact ((Complex.continuous_ofReal.comp continuous_snd).smul continuous_const).continuousOn
  have hZinv : ContinuousOn (fun p : ℝ × ℝ => (Z p.1 p.2)⁻¹) (Set.Icc a b ×ˢ Set.univ) :=
    response_continuousOn_inv hZc fun p hp => hZu p.1 (Set.mem_prod.1 hp).1 p.2
  have hX'T : ContinuousOn (fun p : ℝ × ℝ => X' p.1) (Set.Icc a b ×ˢ Set.univ) :=
    hX'm.comp continuousOn_fst fun p hp => (Set.mem_prod.1 hp).1
  set Kf : ℝ × ℝ → ℝ := fun p =>
    (Matrix.trace ((Z p.1 p.2)⁻¹ * X' p.1 * (Z p.1 p.2)⁻¹)).im with hKf
  set Ff : ℝ → ℝ → ℝ := fun υ s => (Matrix.trace (Z υ s)⁻¹).im with hFf
  set Hf : ℝ → ℝ → ℝ := fun υ s => (Matrix.trace ((Z υ s)⁻¹ * X' υ)).im with hHf
  have hKc : ContinuousOn Kf (Set.Icc a b ×ˢ Set.univ) :=
    response_continuousOn_imTrace (response_continuousOn_mul
      (response_continuousOn_mul hZinv hX'T) hZinv)
  have hFc : ContinuousOn (fun p : ℝ × ℝ => Ff p.1 p.2) (Set.Icc a b ×ˢ Set.univ) :=
    response_continuousOn_imTrace hZinv
  have hHc : ContinuousOn (fun p : ℝ × ℝ => Hf p.1 p.2) (Set.Icc a b ×ˢ Set.univ) :=
    response_continuousOn_imTrace (response_continuousOn_mul hZinv hX'T)
  have hsec : ∀ υ ∈ Set.Icc a b, ∀ {g : ℝ × ℝ → ℝ}, ContinuousOn g (Set.Icc a b ×ˢ Set.univ) →
      Continuous fun s => g (υ, s) := fun υ hυ g hg =>
    continuousOn_univ.1 (hg.comp (Continuous.continuousOn (by fun_prop))
      fun s _ => ⟨hυ, Set.mem_univ _⟩)
  have hsec' : ∀ s, ∀ {g : ℝ × ℝ → ℝ}, ContinuousOn g (Set.Icc a b ×ˢ Set.univ) →
      ContinuousOn (fun υ => g (υ, s)) (Set.Icc a b) := fun s g hg =>
    hg.comp (Continuous.continuousOn (by fun_prop)) fun υ hυ => ⟨hυ, Set.mem_univ _⟩
  -- derivatives
  have hdυ : ∀ s, ∀ υ ∈ Set.Icc a b, HasDerivAt (fun υ => Ff υ s) (-Kf (υ, s)) υ := by
    intro s υ hυ
    have hY : ∀ i j, HasDerivAt (fun t => Z t s i j) (X' υ i j) υ := fun i j =>
      (hder υ hυ i j).add_const _
    have h1 := response_hasDerivAt_inv hY (hZu υ hυ s)
    have h2 := response_hasDerivAt_trace_mul (C := 1) h1
    simp only [Matrix.mul_one] at h2
    have h3 := response_hasDerivAt_im h2
    simpa [hKf, hFf, Matrix.trace_neg] using h3
  have hds : ∀ υ ∈ Set.Icc a b, ∀ s, HasDerivAt (fun s => Hf υ s) (-Kf (υ, s)) s := by
    intro υ hυ s
    have hY : ∀ i j, HasDerivAt (fun t => Z υ t i j) ((1 : Matrix ι ι ℂ) i j) s := by
      intro i j
      have h0 := ((hasDerivAt_id s).ofReal_comp.mul_const ((1 : Matrix ι ι ℂ) i j)).const_add
        (X υ i j)
      simpa [hZ] using h0
    have h1 := response_hasDerivAt_inv hY (hZu υ hυ s)
    have h2 := response_hasDerivAt_im (response_hasDerivAt_trace_mul (C := X' υ) h1)
    have h3 : (Matrix.trace (-((Z υ s)⁻¹ * 1 * (Z υ s)⁻¹) * X' υ)).im = -Kf (υ, s) := by
      simp only [hKf, Matrix.mul_one, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_im]
      rw [Matrix.trace_mul_cycle (Z υ s)⁻¹ (X' υ) (Z υ s)⁻¹]
    rw [h3] at h2
    exact h2
  -- the integral identity
  have hFnn : ∀ υ ∈ Set.Icc a b, ∀ s, 0 ≤ Ff υ s := by
    intro υ hυ s
    simp only [hFf, Matrix.trace, Matrix.diag, Complex.im_sum]
    exact Finset.sum_nonneg fun k _ => response_im_inv_diag_nonneg (hZu υ hυ s)
      (response_passive_of_absorbs hη.le (hZabs υ hυ s)) k
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hiden : ∀ S, 0 ≤ S → ∫ υ in a..b, Hf υ 0 =
      (∫ υ in a..b, Hf υ S) + ∫ s in (0 : ℝ)..S, (Ff a s - Ff b s) := by
    intro S hS
    have e1 : ∀ υ ∈ Set.uIcc a b, Hf υ 0 - Hf υ S = ∫ s in (0 : ℝ)..S, Kf (υ, s) := by
      intro υ hυ
      rw [Set.uIcc_of_le hab] at hυ
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := S)
        (fun s _ => hds υ hυ s) ((hsec υ hυ hKc).neg.intervalIntegrable 0 S)
      rw [intervalIntegral.integral_neg] at this
      linarith
    have e2 : ∀ s ∈ Set.uIcc 0 S, ∫ υ in a..b, Kf (υ, s) = Ff a s - Ff b s := by
      intro s _
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
        (fun υ hυ => hdυ s υ (by rwa [Set.uIcc_of_le hab] at hυ))
        (ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le hab]; exact (hsec' s hKc).neg))
      rw [intervalIntegral.integral_neg] at this
      linarith
    have e3 : ∫ υ in a..b, ∫ s in (0 : ℝ)..S, Kf (υ, s) =
        ∫ s in (0 : ℝ)..S, ∫ υ in a..b, Kf (υ, s) := by
      apply intervalIntegral_intervalIntegral_swap
      have hK2 : ContinuousOn Kf (Set.Icc a b ×ˢ Set.Icc 0 S) :=
        hKc.mono (Set.prod_mono le_rfl (Set.subset_univ _))
      have hI := hK2.integrableOn_compact (μ := volume) (isCompact_Icc.prod isCompact_Icc)
      refine hI.mono_set (Set.prod_mono ?_ ?_)
      · rw [Set.uIoc_of_le hab]; exact Set.Ioc_subset_Icc_self
      · rw [Set.uIoc_of_le hS]; exact Set.Ioc_subset_Icc_self
    have hint0 : IntervalIntegrable (fun υ => Hf υ 0) volume a b :=
      ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hab]; exact hsec' 0 hHc)
    have hintS : IntervalIntegrable (fun υ => Hf υ S) volume a b :=
      ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hab]; exact hsec' S hHc)
    have h4 : ∫ υ in a..b, (Hf υ 0 - Hf υ S) = ∫ s in (0 : ℝ)..S, (Ff a s - Ff b s) := by
      rw [intervalIntegral.integral_congr e1, e3, intervalIntegral.integral_congr e2]
    rw [intervalIntegral.integral_sub hint0 hintS] at h4
    linarith
  -- the vertical sides
  have hside : ∀ S, 0 ≤ S → ∫ s in (0 : ℝ)..S, (Ff a s - Ff b s) ≤
      Real.pi * Fintype.card ι := by
    intro S hS
    have hia : IntervalIntegrable (fun s => Ff a s) volume 0 S :=
      (hsec a ha hFc).intervalIntegrable 0 S
    have hib : IntervalIntegrable (fun s => Ff b s) volume 0 S :=
      (hsec b hb hFc).intervalIntegrable 0 S
    rw [intervalIntegral.integral_sub hia hib]
    have hb0 : 0 ≤ ∫ s in (0 : ℝ)..S, Ff b s :=
      intervalIntegral.integral_nonneg hS fun s _ => hFnn b hb s
    have ha1 : ∫ s in (0 : ℝ)..S, Ff a s ≤ Real.pi * Fintype.card ι := by
      rw [intervalIntegral.integral_of_le hS]
      have hI : IntegrableOn (fun s => Ff a s) (Set.Ioc 0 S) :=
        ((hsec a ha hFc).continuousOn.integrableOn_compact (μ := volume)
          (isCompact_Icc (a := 0) (b := S))).mono_set Set.Ioc_subset_Icc_self
      have h1 := ofReal_integral_eq_lintegral_ofReal hI
        (Filter.Eventually.of_forall fun s => hFnn a ha s)
      have h2 : ∫⁻ s in Set.Ioc 0 S, ENNReal.ofReal (Ff a s) ≤
          ENNReal.ofReal (Real.pi * Fintype.card ι) := by
        refine (setLIntegral_le_lintegral _ _).trans ?_
        have h3 := shift_trace (response_passive_of_absorbs hη.le (habs a ha))
        refine le_of_eq_of_le (lintegral_congr fun s => ?_) h3
        simp only [hFf, hZ, response_re_trace_imPart]
      rw [← h1] at h2
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
    linarith
  -- the top side decays
  obtain ⟨B, hB0, hB⟩ := response_entry_bound hXc
  obtain ⟨B', hB'0, hB'⟩ := response_entry_bound hcont
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  set Cd : ℝ := n * B' + n ^ 3 * B * (1 / η) * B' with hCd
  have hCd0 : 0 ≤ Cd := by positivity
  have hdecay : ∀ S, 0 < S → ∀ υ ∈ Set.Icc a b, Hf υ S ≤ Cd / S := by
    intro S hS υ hυ
    have hu := hZu υ hυ S
    have hinv : (Z υ S)⁻¹ = (S : ℂ)⁻¹ • (1 - X υ * (Z υ S)⁻¹) := by
      have h1 : Z υ S * (Z υ S)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
      have h2 : X υ * (Z υ S)⁻¹ + (S : ℂ) • (Z υ S)⁻¹ = 1 := by
        rw [← h1, hZ]
        simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
      have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
      rw [← h2, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hS', one_smul]
    have htr : Matrix.trace ((Z υ S)⁻¹ * X' υ) =
        (S : ℂ)⁻¹ * (Matrix.trace (X' υ) - Matrix.trace (X υ * (Z υ S)⁻¹ * X' υ)) := by
      conv_lhs => rw [hinv]
      rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.one_mul,
        Matrix.trace_sub, smul_eq_mul]
    have hE := response_inv_entry_le hη (hZabs υ hυ S)
    have hT1 : ‖Matrix.trace (X' υ)‖ ≤ n * B' := by
      simp only [Matrix.trace, Matrix.diag]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i, ‖X' υ i i‖ ≤ ∑ _i : ι, B' := Finset.sum_le_sum fun i _ => hB' υ hυ i i
        _ = n * B' := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hT2 : ‖Matrix.trace (X υ * (Z υ S)⁻¹ * X' υ)‖ ≤ n ^ 3 * B * (1 / η) * B' := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i, ‖∑ k, (∑ j, X υ i j * (Z υ S)⁻¹ j k) * X' υ k i‖
          ≤ ∑ _i : ι, ∑ _k : ι, ∑ _j : ι, B * (1 / η) * B' := by
            refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun k _ => ?_)
            rw [norm_mul, ← Finset.sum_mul]
            refine mul_le_mul ?_ (hB' υ hυ k i) (norm_nonneg _)
              (Finset.sum_nonneg fun _ _ => by positivity)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [norm_mul]
            exact mul_le_mul (hB υ hυ i j) (hE j k) (norm_nonneg _) hB0
        _ = n ^ 3 * B * (1 / η) * B' := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]
            ring
    have h1 : Hf υ S ≤ ‖Matrix.trace ((Z υ S)⁻¹ * X' υ)‖ := Complex.im_le_norm _
    rw [htr, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS] at h1
    have h2 := (norm_sub_le _ _).trans (add_le_add hT1 hT2)
    calc Hf υ S ≤ S⁻¹ * ‖Matrix.trace (X' υ) - Matrix.trace (X υ * (Z υ S)⁻¹ * X' υ)‖ := h1
      _ ≤ S⁻¹ * Cd := mul_le_mul_of_nonneg_left (by rw [hCd]; exact h2) (by positivity)
      _ = Cd / S := by rw [div_eq_inv_mul]
  -- conclusion
  have hlhs : ∫ υ in a..b, (Matrix.trace ((X υ)⁻¹ * X' υ)).im = ∫ υ in a..b, Hf υ 0 := by
    refine intervalIntegral.integral_congr fun υ _ => ?_
    simp only [hHf, hZ0]
  rw [hlhs]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set S : ℝ := max 1 ((b - a) * Cd / ε) with hSdef
  have hS0 : 0 < S := lt_of_lt_of_le one_pos (le_max_left _ _)
  have htop : ∫ υ in a..b, Hf υ S ≤ ε := by
    calc ∫ υ in a..b, Hf υ S ≤ ∫ _υ in a..b, Cd / S :=
          intervalIntegral.integral_mono_on hab
            (ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hab]; exact hsec' S hHc))
            intervalIntegrable_const fun υ hυ => hdecay S hS0 υ hυ
      _ = (b - a) * Cd / S := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ε := by
          rw [div_le_iff₀ hS0]
          have := le_max_right 1 ((b - a) * Cd / ε)
          rw [← hSdef, div_le_iff₀ hε] at this
          linarith
  have := hiden S hS0.le
  have := hside S hS0.le
  linarith

/-! ### The cell rows near the rim -/

/-- Cauchy–Schwarz for a complex sum with real weights: `|Σ aᵢ zᵢ|² ≤ (Σ aᵢ)(Σ aᵢ |zᵢ|²)`. -/
private theorem response_norm_wsum_sq {α : Type*} (s : Finset α) (a : α → ℝ) (ha : ∀ i, 0 ≤ a i)
    (z : α → ℂ) :
    ‖∑ i ∈ s, (a i : ℂ) * z i‖ ^ 2 ≤ (∑ i ∈ s, a i) * ∑ i ∈ s, a i * ‖z i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, (a i : ℂ) * z i‖ ≤ ∑ i ∈ s, a i * ‖z i‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha i)]
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i _ => ha i)
    (fun i _ => mul_nonneg (ha i) (sq_nonneg _)) (fun i _ => by ring_nf; exact le_rfl)

/-- Cauchy–Schwarz for complex sums: `|Σ cᵢ zᵢ|² ≤ (Σ |cᵢ|²)(Σ |zᵢ|²)`. -/
private theorem response_norm_sum_mul_sq {α : Type*} (s : Finset α) (c z : α → ℂ) :
    ‖∑ i ∈ s, c i * z i‖ ^ 2 ≤ (∑ i ∈ s, ‖c i‖ ^ 2) * ∑ i ∈ s, ‖z i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, c i * z i‖ ≤ ∑ i ∈ s, ‖c i‖ * ‖z i‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _))
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i _ => sq_nonneg _)
    (fun i _ => sq_nonneg _) (fun i _ => by rw [mul_pow])

/-- The real-to-complex map of a product of real matrices. -/
private theorem response_map_mul {α β γ : Type*} [Fintype β] (M : Matrix α β ℝ)
    (N : Matrix β γ ℝ) : (M * N).map (fun t : ℝ => (t : ℂ)) =
      M.map (fun t : ℝ => (t : ℂ)) * N.map (fun t : ℝ => (t : ℂ)) :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- `Z ⊆ Z⁺`. -/
private theorem response_rim_mem_rimPlus {L : ℕ} {x : Plane} (hx : x ∈ rimSet L) :
    x ∈ rimPlus L := by
  simp only [rimSet, rimPlus, Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, by omega⟩

/-- A lattice neighbour in `Ω` of a point of `Z` lies in `Z⁺`. -/
private theorem response_adj_rimPlus {L : ℕ} {z w : Plane} (hz : z ∈ rimSet L)
    (hw : w ∈ cellSet L) (hzw : planeAdj z w) : w ∈ rimPlus L := by
  simp only [rimSet, rimPlus, Finset.mem_filter, planeDist, Prod.fst_zero, Prod.snd_zero,
    sub_zero] at hz ⊢
  unfold planeAdj at hzw
  exact ⟨hw, by omega⟩

/-- The root column vanishes on `Z`. -/
private theorem response_rootCol_rim {L : ℕ} (x : punctSet L)
    (hx : (x : Plane) ∈ rimSet L) : rootCol L x = 0 := by
  simp only [rimSet, Finset.mem_filter, planeDist, Prod.fst_zero, Prod.snd_zero,
    sub_zero] at hx
  unfold rootCol
  split_ifs with h
  · exfalso
    unfold planeAdj at h
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at h
    omega
  · rfl

/-- A point of the plane has at most four lattice neighbours in `J`. -/
private theorem response_adj_card_le (L : ℕ) (x : Plane) :
    (Finset.univ.filter fun y : punctSet L => planeAdj (y : Plane) x).card ≤ 4 := by
  calc _ ≤ (({x + (1, 0), x + (-1, 0), x + (0, 1), x + (0, -1)} : Finset Plane)).card := by
        apply Finset.card_le_card_of_injOn (fun j : punctSet L => (j : Plane))
        · intro j hj
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
          unfold planeAdj at hj
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
          omega
        · intro a _ b _ h; exact Subtype.ext h
    _ ≤ 4 := Finset.card_le_four

/-- The adjacency indicator of `J`. -/
private theorem response_adj_sum_le (L : ℕ) (x : Plane) :
    ∑ y : punctSet L, (if planeAdj (y : Plane) x then (1 : ℝ) else 0) ≤ 4 := by
  rw [Finset.sum_boole]
  exact_mod_cast response_adj_card_le L x

/-- Lattice adjacency is irreflexive. -/
private theorem response_planeAdj_irrefl (x : Plane) : ¬ planeAdj x x := by
  unfold planeAdj; simp

/-- Lattice adjacency is symmetric. -/
private theorem response_planeAdj_comm (x y : Plane) : planeAdj x y ↔ planeAdj y x := by
  unfold planeAdj; omega

/-- The entries of the cell matrix. -/
private theorem response_cellMat_apply (L : ℕ) (v : punctSet L → ℝ) (E : ℝ) (x y : punctSet L) :
    cellMat L v E x y =
      (if planeAdj (x : Plane) y then 1 else 0) + if x = y then v x - E else 0 := by
  simp only [cellMat, cellAdj, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The cell matrix is symmetric. -/
private theorem response_cellMat_transpose (L : ℕ) (v : punctSet L → ℝ) (E : ℝ) :
    (cellMat L v E)ᵀ = cellMat L v E := by
  ext x y
  rw [Matrix.transpose_apply, response_cellMat_apply, response_cellMat_apply]
  simp only [response_planeAdj_comm (y : Plane) x]
  by_cases h : x = y
  · subst h; rfl
  · simp [h, Ne.symm h]

/-- The inverse of the cell matrix is symmetric. -/
private theorem response_cellMat_inv_transpose (L : ℕ) (v : punctSet L → ℝ) (E : ℝ) :
    ((cellMat L v E)⁻¹)ᵀ = (cellMat L v E)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, response_cellMat_transpose]

/-- The `Z` rows of `A`: if the diagonal of `A` on `Z` has modulus at most `8`, then
`‖P_Z A y‖² ≤ 160 ‖P_{Z⁺} y‖²`. -/
private theorem response_zrow {L : ℕ} {v : punctSet L → ℝ} {E : ℝ}
    (hv : ∀ z : punctSet L, (z : Plane) ∈ rimSet L → |v z - E| ≤ 8) (y : punctSet L → ℂ) :
    ∑ z : punctSet L, (if (z : Plane) ∈ rimSet L then
        ‖((cellMat L v E).map (fun t : ℝ => (t : ℂ)) *ᵥ y) z‖ ^ 2 else 0) ≤
      160 * ∑ x : punctSet L, (if (x : Plane) ∈ rimPlus L then ‖y x‖ ^ 2 else 0) := by
  set adj : punctSet L → punctSet L → ℝ := fun z w =>
    if planeAdj (z : Plane) (w : Plane) then 1 else 0 with hadj
  set yp : punctSet L → ℂ := fun x => if (x : Plane) ∈ rimPlus L then y x else 0 with hyp
  have hyp2 : ∀ x, ‖yp x‖ ^ 2 = if (x : Plane) ∈ rimPlus L then ‖y x‖ ^ 2 else 0 := by
    intro x; simp only [hyp]; split_ifs <;> simp
  have hrow : ∀ z : punctSet L, (z : Plane) ∈ rimSet L →
      ((cellMat L v E).map (fun t : ℝ => (t : ℂ)) *ᵥ y) z =
        (∑ w, (adj z w : ℂ) * yp w) + ((v z - E : ℝ) : ℂ) * yp z := by
    intro z hz
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, response_cellMat_apply]
    have hzp : (z : Plane) ∈ rimPlus L := response_rim_mem_rimPlus hz
    have e1 : ∀ w : punctSet L, ((((if planeAdj (z : Plane) (w : Plane) then 1 else 0) +
        if z = w then v z - E else 0 : ℝ)) : ℂ) * y w =
        (adj z w : ℂ) * yp w + (if z = w then ((v z - E : ℝ) : ℂ) * yp z else 0) := by
      intro w
      by_cases hzw : planeAdj (z : Plane) (w : Plane)
      · have hwp : (w : Plane) ∈ rimPlus L :=
          response_adj_rimPlus hz (Finset.mem_of_mem_erase w.property) hzw
        have hzw' : z ≠ w := by
          rintro rfl; exact response_planeAdj_irrefl _ hzw
        simp [hadj, hyp, hzw, hwp, hzw']
      · by_cases hzw' : z = w
        · subst hzw'; simp [hadj, hyp, hzw, hzp]
        · simp [hadj, hyp, hzw, hzw']
    rw [Finset.sum_congr rfl fun w _ => e1 w, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  have hpt : ∀ z : punctSet L, (if (z : Plane) ∈ rimSet L then
      ‖((cellMat L v E).map (fun t : ℝ => (t : ℂ)) *ᵥ y) z‖ ^ 2 else 0) ≤
      128 * ‖yp z‖ ^ 2 + 8 * ∑ w, adj z w * ‖yp w‖ ^ 2 := by
    intro z
    have h0 : 0 ≤ ∑ w, adj z w * ‖yp w‖ ^ 2 :=
      Finset.sum_nonneg fun w _ => mul_nonneg (by simp only [hadj]; split_ifs <;> norm_num)
        (sq_nonneg _)
    split_ifs with hz
    · rw [hrow z hz]
      have h1 := response_norm_wsum_sq Finset.univ (adj z) (fun w => by
        simp only [hadj]; split_ifs <;> norm_num) yp
      have h2 : ∑ w, adj z w ≤ 4 := by
        have := response_adj_sum_le L (z : Plane)
        simp only [hadj]
        refine le_of_eq_of_le (Finset.sum_congr rfl fun w _ => ?_) this
        simp only [response_planeAdj_comm (z : Plane) (w : Plane)]
      have h3 : ‖((v z - E : ℝ) : ℂ) * yp z‖ ^ 2 ≤ 64 * ‖yp z‖ ^ 2 := by
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have := hv z hz
        have h64 : (v z - E) ^ 2 ≤ 64 := by nlinarith [abs_nonneg (v z - E), sq_abs (v z - E)]
        exact mul_le_mul_of_nonneg_right h64 (sq_nonneg _)
      have h4 : ‖(∑ w, (adj z w : ℂ) * yp w) + ((v z - E : ℝ) : ℂ) * yp z‖ ^ 2 ≤
          2 * ‖∑ w, (adj z w : ℂ) * yp w‖ ^ 2 + 2 * ‖((v z - E : ℝ) : ℂ) * yp z‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _)
          (norm_add_le (∑ w, (adj z w : ℂ) * yp w) (((v z - E : ℝ) : ℂ) * yp z)) 2
        nlinarith [sq_nonneg (‖∑ w, (adj z w : ℂ) * yp w‖ - ‖((v z - E : ℝ) : ℂ) * yp z‖)]
      have h5 : (∑ w, adj z w) * ∑ w, adj z w * ‖yp w‖ ^ 2 ≤ 4 * ∑ w, adj z w * ‖yp w‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h2 h0
      linarith
    · have := sq_nonneg ‖yp z‖
      linarith
  calc _ ≤ ∑ z : punctSet L, (128 * ‖yp z‖ ^ 2 + 8 * ∑ w, adj z w * ‖yp w‖ ^ 2) :=
        Finset.sum_le_sum fun z _ => hpt z
    _ = 128 * (∑ z, ‖yp z‖ ^ 2) + 8 * ∑ w, (∑ z, adj z w) * ‖yp w‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ 128 * (∑ z, ‖yp z‖ ^ 2) + 8 * ∑ w, 4 * ‖yp w‖ ^ 2 := by
        gcongr with w
        have := response_adj_sum_le L (w : Plane)
        simp only [hadj]
        exact this
    _ = 160 * ∑ x : punctSet L, (if (x : Plane) ∈ rimPlus L then ‖y x‖ ^ 2 else 0) := by
        rw [← Finset.mul_sum]
        simp only [hyp2]
        ring

/-- `‖N_b u‖² = ‖N_b Re u‖² + ‖N_b Im u‖²` entrywise for a real `N_b` and a complex `u`. -/
private theorem response_norm_mulVec_real {α β : Type*} [Fintype β] (N : Matrix α β ℝ)
    (u : β → ℂ) (x : α) :
    ‖(N.map (fun t : ℝ => (t : ℂ)) *ᵥ u) x‖ ^ 2 =
      (N *ᵥ fun j => (u j).re) x ^ 2 + (N *ᵥ fun j => (u j).im) x ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.re_sum, Complex.im_sum,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

/-- `IsLayerCoupling.lower` for complex vectors: `‖u‖² ≤ ‖N_b u‖²`. -/
private theorem response_N_lower {L : ℕ} {ιP : Type*} [Fintype ιP] {N : Matrix (punctSet L) ιP ℝ}
    (hN : IsLayerCoupling L N) (u : ιP → ℂ) :
    vecSq u ≤ ∑ x, ‖(N.map (fun t : ℝ => (t : ℂ)) *ᵥ u) x‖ ^ 2 := by
  simp only [response_norm_mulVec_real, Finset.sum_add_distrib, vecSq]
  have h1 := hN.lower fun j => (u j).re
  have h2 := hN.lower fun j => (u j).im
  have h3 : ∑ j, ‖u j‖ ^ 2 = (∑ j, (u j).re ^ 2) + ∑ j, (u j).im ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  linarith

/-- The transpose bound `‖N_bᵀ y‖² ≤ 3 ‖y‖²` for real vectors. -/
private theorem response_Nt_upper_real {L : ℕ} {ιP : Type*} [Fintype ιP]
    {N : Matrix (punctSet L) ιP ℝ} (hN : IsLayerCoupling L N) (y : punctSet L → ℝ) :
    ∑ j, (Nᵀ *ᵥ y) j ^ 2 ≤ 3 * ∑ x, y x ^ 2 := by
  set S := ∑ j, (Nᵀ *ᵥ y) j ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : S = ∑ x, y x * (N *ᵥ (Nᵀ *ᵥ y)) x := by
    have : S = (Nᵀ *ᵥ y) ⬝ᵥ (Nᵀ *ᵥ y) := by simp [hS, dotProduct, sq]
    rw [this, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have h2 : (∑ x, y x * (N *ᵥ (Nᵀ *ᵥ y)) x) ^ 2 ≤
      (∑ x, y x ^ 2) * ∑ x, (N *ᵥ (Nᵀ *ᵥ y)) x ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 := hN.upper (Nᵀ *ᵥ y)
  rw [← h1] at h2
  have hy0 : 0 ≤ ∑ x, y x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4 : S ^ 2 ≤ (∑ x, y x ^ 2) * (3 * S) :=
    h2.trans (mul_le_mul_of_nonneg_left h3 hy0)
  rcases hS0.eq_or_lt with h | h
  · rw [← h]; positivity
  · nlinarith

/-- The transpose bound `‖N_bᵀ y‖² ≤ 3 ‖y‖²` for complex vectors. -/
private theorem response_Nt_upper {L : ℕ} {ιP : Type*} [Fintype ιP]
    {N : Matrix (punctSet L) ιP ℝ} (hN : IsLayerCoupling L N) (y : punctSet L → ℂ) :
    vecSq (Nᵀ.map (fun t : ℝ => (t : ℂ)) *ᵥ y) ≤ 3 * vecSq y := by
  simp only [vecSq, response_norm_mulVec_real, Finset.sum_add_distrib]
  have h1 := response_Nt_upper_real hN fun x => (y x).re
  have h2 := response_Nt_upper_real hN fun x => (y x).im
  have h3 : ∑ x, ‖y x‖ ^ 2 = (∑ x, (y x).re ^ 2) + ∑ x, (y x).im ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  linarith

/-- The `Z⁺` projection of `A⁻¹ N_b u` is bounded below: if the diagonal of `A` on `Z` has
modulus at most `8` and `A` is invertible, then `‖u‖² ≤ 160 ‖P_{Z⁺} A⁻¹ N_b u‖²`. -/
private theorem response_rim_lower {L : ℕ} {v : punctSet L → ℝ} {E : ℝ}
    (hv : ∀ z : punctSet L, (z : Plane) ∈ rimSet L → |v z - E| ≤ 8)
    (hA : IsUnit (cellMat L v E).det) {ιP : Type*} [Fintype ιP]
    {N : Matrix (punctSet L) ιP ℝ} (hN : IsLayerCoupling L N) (u : ιP → ℂ) :
    vecSq u ≤ 160 * ∑ x : punctSet L, (if (x : Plane) ∈ rimPlus L then
      ‖(((cellMat L v E)⁻¹ * N).map (fun t : ℝ => (t : ℂ)) *ᵥ u) x‖ ^ 2 else 0) := by
  set A := cellMat L v E
  set y := ((A⁻¹ * N).map (fun t : ℝ => (t : ℂ)) *ᵥ u) with hy
  have hAy : A.map (fun t : ℝ => (t : ℂ)) *ᵥ y = N.map (fun t : ℝ => (t : ℂ)) *ᵥ u := by
    rw [hy, Matrix.mulVec_mulVec, ← response_map_mul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hA, Matrix.one_mul]
  have h1 := response_N_lower hN u
  have h2 : ∑ x, ‖(N.map (fun t : ℝ => (t : ℂ)) *ᵥ u) x‖ ^ 2 =
      ∑ z : punctSet L, (if (z : Plane) ∈ rimSet L then
        ‖(A.map (fun t : ℝ => (t : ℂ)) *ᵥ y) z‖ ^ 2 else 0) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hAy]
    split_ifs with hx
    · rfl
    · have : (N.map (fun t : ℝ => (t : ℂ)) *ᵥ u) x = 0 := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hN.rim x _ hx, Complex.ofReal_zero,
          zero_mul, Finset.sum_const_zero]
      rw [this, norm_zero]; ring
  have h3 := response_zrow hv y
  linarith

/-! ### The exceptional shifts -/

/-- Continuity on a set of an entry of a matrix-valued map. -/
private theorem response_continuousOn_entry {𝕜 : Type*} [RCLike 𝕜] {α ι κ : Type*}
    [TopologicalSpace α] {s : Set α} {A : α → Matrix ι κ 𝕜} (hA : ContinuousOn A s)
    (i : ι) (j : κ) : ContinuousOn (fun x => A x i j) s := by
  rw [continuousOn_iff_continuous_domRestrict] at *
  exact hA.matrix_elem i j

/-- Under the hypotheses of the phase bound, `Im Tr (X⁻¹ X')` is continuous on `[a, b]`. -/
private theorem response_phase_continuousOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X X' : ℝ → Matrix ι ι ℂ} {a b η : ℝ} (hη : 0 < η)
    (habs : ∀ υ ∈ Set.Icc a b, AbsorbsOn (X υ) 1 η)
    (hder : ∀ υ ∈ Set.Icc a b, ∀ i j, HasDerivAt (fun t => X t i j) (X' υ i j) υ)
    (hcont : ∀ i j, ContinuousOn (fun υ => X' υ i j) (Set.Icc a b)) :
    ContinuousOn (fun υ => (Matrix.trace ((X υ)⁻¹ * X' υ)).im) (Set.Icc a b) := by
  have hXm : ContinuousOn X (Set.Icc a b) := response_continuousOn_of_entries fun i j υ hυ =>
    (hder υ hυ i j).continuousAt.continuousWithinAt
  exact response_continuousOn_imTrace (response_continuousOn_mul
    (response_continuousOn_inv hXm fun υ hυ => response_isUnit_of_absorbs hη (habs υ hυ))
    (response_continuousOn_of_entries hcont))

/-- Chebyshev on `[a, b]`: if `0 ≤ f` is continuous on `[a, b]` with `∫_a^b f ≤ K` and
`ε ≤ f` on `S ⊆ [a, b]`, then `|S| ≤ K / ε`. -/
private theorem response_cheb {f : ℝ → ℝ} {a b K ε : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    (hf : ContinuousOn f (Set.Icc a b)) (hf0 : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hK : ∫ x in a..b, f x ≤ K) {S : Set ℝ} (hS : S ⊆ Set.Icc a b)
    (hSf : ∀ x ∈ S, ε ≤ f x) : volume S ≤ ENNReal.ofReal (K / ε) := by
  have hint : IntegrableOn f (Set.Icc a b) := hf.integrableOn_Icc
  have hmeas : AEMeasurable (fun x => ENNReal.ofReal (f x)) (volume.restrict (Set.Icc a b)) :=
    (hf.aemeasurable measurableSet_Icc).ennreal_ofReal
  have h1 := mul_meas_ge_le_lintegral₀ hmeas (ENNReal.ofReal ε)
  have h2 : ∫⁻ x in Set.Icc a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hint]
    exact (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hf0)
  have h3 : volume S ≤
      volume.restrict (Set.Icc a b) {x | ENNReal.ofReal ε ≤ ENNReal.ofReal (f x)} := by
    refine le_trans (measure_mono ?_) (Measure.le_restrict_apply _ _)
    intro x hx
    exact ⟨ENNReal.ofReal_le_ofReal (hSf x hx), hS hx⟩
  have h4 : volume S * ENNReal.ofReal ε ≤ ENNReal.ofReal K := by
    rw [mul_comm]
    calc _ ≤ ENNReal.ofReal ε *
          volume.restrict (Set.Icc a b) {x | ENNReal.ofReal ε ≤ ENNReal.ofReal (f x)} :=
          mul_le_mul_right h3 _
      _ ≤ _ := h1
      _ = _ := h2
      _ ≤ _ := ENNReal.ofReal_le_ofReal hK
  rw [ENNReal.ofReal_div_of_pos hε]
  exact (ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hε))
    (Or.inl ENNReal.ofReal_ne_top)).2 h4

/-- `∂_υ A_υ = P_{Z⁺}` for `A_υ = A(v⁰ + υ 1_{Z⁺} + ζ)`. -/
private theorem response_cellMat_deriv (L : ℕ) (v₀ ζ : punctSet L → ℝ) (E υ : ℝ)
    (i j : punctSet L) :
    HasDerivAt (fun s => cellMat L (branchPot L v₀ s ζ) E i j)
      (Matrix.diagonal (fun x : punctSet L => if (x : Plane) ∈ rimPlus L then (1 : ℝ) else 0)
        i j) υ := by
  simp only [response_cellMat_apply, branchPot, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hx : (i : Plane) ∈ rimPlus L
    · simp only [hx, ite_true]
      have := ((hasDerivAt_id υ).const_add
        ((if planeAdj (i : Plane) (i : Plane) then (1 : ℝ) else 0) + v₀ i)).add_const (ζ i - E)
      convert this using 1
      · funext s; simp only [id]; ring
    · simp only [hx, ite_false]
      exact hasDerivAt_const _ _
  · simp only [hij, ite_false]
    exact hasDerivAt_const _ _

/-- The derivative of `N_bᵀ A_υ⁻¹ N_b`. -/
private theorem response_schurReal_deriv {L : ℕ} {v₀ ζ : punctSet L → ℝ} {E : ℝ}
    {ιP : Type*} (N : Matrix (punctSet L) ιP ℝ) (υ : ℝ)
    (hu : IsUnit (cellMat L (branchPot L v₀ υ ζ) E).det) (i j : ιP) :
    HasDerivAt (fun s => (Nᵀ * (cellMat L (branchPot L v₀ s ζ) E)⁻¹ * N) i j)
      ((Nᵀ * (-((cellMat L (branchPot L v₀ υ ζ) E)⁻¹ *
        Matrix.diagonal (fun x : punctSet L => if (x : Plane) ∈ rimPlus L then (1 : ℝ) else 0) *
        (cellMat L (branchPot L v₀ υ ζ) E)⁻¹)) * N) i j) υ := by
  have hinv := response_hasDerivAt_inv (𝕜 := ℝ)
    (fun k l => response_cellMat_deriv L v₀ ζ E υ k l) hu
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun y _ =>
    (HasDerivAt.fun_sum fun x _ => (hinv x y).const_mul (Nᵀ i x)).mul_const (N y j)

/-- `𝓑 - iξ` absorbs at rate `ξ`: `N_bᵀ A⁻¹ N_b` is real symmetric and `T̂` is passive. -/
private theorem response_schurB_absorbs {L : ℕ} {v : punctSet L → ℝ} {E ξ : ℝ}
    {ιP : Type*} [Fintype ιP] [DecidableEq ιP] {N : Matrix (punctSet L) ιP ℝ}
    {Th : Matrix ιP ιP ℂ} (hTh : IsPassive Th) :
    AbsorbsOn (schurB L v E N Th - (Complex.I * ξ : ℂ) • (1 : Matrix ιP ιP ℂ)) 1 ξ := by
  intro u
  have hS : (Nᵀ * (cellMat L v E)⁻¹ * N)ᵀ = Nᵀ * (cellMat L v E)⁻¹ * N := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      response_cellMat_inv_transpose, Matrix.mul_assoc]
  have h1 := response_realForm_im _ hS u
  have h2 := hTh u
  have e : star u ⬝ᵥ ((schurB L v E N Th - (Complex.I * ξ : ℂ) • (1 : Matrix ιP ιP ℂ)) *ᵥ u) =
      star u ⬝ᵥ (Th *ᵥ u) - star u ⬝ᵥ ((Nᵀ * (cellMat L v E)⁻¹ * N).map
        (fun t : ℝ => (t : ℂ)) *ᵥ u) - (Complex.I * ξ) * ((vecSq u : ℝ) : ℂ) := by
    simp only [schurB, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, response_star_dot_self]
  have e2 : ((Complex.I * ξ) * ((vecSq u : ℝ) : ℂ)).im = ξ * vecSq u := by simp
  rw [e, Matrix.one_mulVec, Complex.sub_im, Complex.sub_im, e2, h1]
  linarith

/-- `Tr (R Bᵀ diag(p) B) = Σ_w p_w b_wᵀ R b_w` with `b_w` the rows of `B`. -/
private theorem response_trace_form {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (B : Matrix α β ℝ) (p : α → ℝ) (R : Matrix β β ℂ) :
    Matrix.trace (R * (Bᵀ * Matrix.diagonal p * B).map (fun t : ℝ => (t : ℂ))) =
      ∑ w, (p w : ℂ) * ((fun j => (B w j : ℂ)) ⬝ᵥ (R *ᵥ fun j => (B w j : ℂ))) := by
  have hd : Bᵀ * Matrix.diagonal p * B = Matrix.of fun k j => ∑ y, B y k * p y * B y j := by
    ext k j
    rw [Matrix.mul_apply, Matrix.of_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [hd]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
    dotProduct, Matrix.mulVec]
  push_cast
  simp only [Finset.mul_sum]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by ring

/-- The trace lower bound: `Im Tr (X⁻¹ 𝓑') ≥ (ξ/160) Σ |X⁻¹_{jk}|²` when `X` absorbs at
rate `ξ` and `𝓑' = N_bᵀ A⁻¹ P_{Z⁺} A⁻¹ N_b`. -/
private theorem response_trace_lower {L : ℕ} {v : punctSet L → ℝ} {E ξ : ℝ} (hξ : 0 ≤ ξ)
    (hv : ∀ z : punctSet L, (z : Plane) ∈ rimSet L → |v z - E| ≤ 8)
    (hA : IsUnit (cellMat L v E).det) {ιP : Type*} [Fintype ιP] [DecidableEq ιP]
    {N : Matrix (punctSet L) ιP ℝ} (hN : IsLayerCoupling L N) {X : Matrix ιP ιP ℂ}
    (hXu : IsUnit X.det) (hX : AbsorbsOn X 1 ξ) :
    ξ / 160 * ∑ j, vecSq (X⁻¹ j) ≤
      (Matrix.trace (X⁻¹ * (Nᵀ * ((cellMat L v E)⁻¹ * Matrix.diagonal
        (fun x : punctSet L => if (x : Plane) ∈ rimPlus L then (1 : ℝ) else 0) *
        (cellMat L v E)⁻¹) * N).map (fun t : ℝ => (t : ℂ)))).im := by
  obtain ⟨B, hB⟩ : ∃ B, B = (cellMat L v E)⁻¹ * N := ⟨_, rfl⟩
  have hBt : Nᵀ * ((cellMat L v E)⁻¹ * Matrix.diagonal
      (fun x : punctSet L => if (x : Plane) ∈ rimPlus L then (1 : ℝ) else 0) *
      (cellMat L v E)⁻¹) * N = Bᵀ * Matrix.diagonal
      (fun x : punctSet L => if (x : Plane) ∈ rimPlus L then (1 : ℝ) else 0) * B := by
    rw [hB, Matrix.transpose_mul, response_cellMat_inv_transpose]
    simp only [Matrix.mul_assoc]
  rw [hBt, response_trace_form, Complex.im_sum]
  obtain ⟨R, hR⟩ : ∃ R, R = X⁻¹ := ⟨_, rfl⟩
  rw [← hR]
  have hw : ∀ w : punctSet L, ξ * vecSq (R *ᵥ fun j => (B w j : ℂ)) ≤
      ((fun j => (B w j : ℂ)) ⬝ᵥ (R *ᵥ fun j => (B w j : ℂ))).im := by
    intro w
    rw [hR, response_im_form_inv hXu (fun j => B w j)]
    simpa only [Matrix.one_mulVec] using hX (X⁻¹ *ᵥ fun j => (B w j : ℂ))
  have hvec : ∀ j w, (((cellMat L v E)⁻¹ * N).map (fun t : ℝ => (t : ℂ)) *ᵥ R j) w =
      (R *ᵥ fun k => (B w k : ℂ)) j := by
    intro j w
    rw [← hB]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hrow : ∀ j, vecSq (R j) ≤ 160 * ∑ w : punctSet L, (if (w : Plane) ∈ rimPlus L then
      ‖(R *ᵥ fun k => (B w k : ℂ)) j‖ ^ 2 else 0) := by
    intro j
    have := response_rim_lower hv hA hN (R j)
    simpa only [hvec] using this
  have hsum : ∑ j, vecSq (R j) ≤ 160 * ∑ w : punctSet L, (if (w : Plane) ∈ rimPlus L then
      vecSq (R *ᵥ fun k => (B w k : ℂ)) else 0) := by
    calc _ ≤ ∑ j, 160 * ∑ w : punctSet L, (if (w : Plane) ∈ rimPlus L then
          ‖(R *ᵥ fun k => (B w k : ℂ)) j‖ ^ 2 else 0) := Finset.sum_le_sum fun j _ => hrow j
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases h : (w : Plane) ∈ rimPlus L
        · simp only [h, ite_true]; rfl
        · simp only [h, ite_false, Finset.sum_const_zero]
  have hterm : ∀ w : punctSet L, (if (w : Plane) ∈ rimPlus L then
      ξ * vecSq (R *ᵥ fun k => (B w k : ℂ)) else 0) ≤
      ((((if (w : Plane) ∈ rimPlus L then (1 : ℝ) else 0 : ℝ)) : ℂ) *
        ((fun j => (B w j : ℂ)) ⬝ᵥ (R *ᵥ fun j => (B w j : ℂ)))).im := by
    intro w
    rw [Complex.im_ofReal_mul]
    by_cases h : (w : Plane) ∈ rimPlus L
    · simp only [h, ite_true, one_mul]; exact hw w
    · simp only [h, ite_false, zero_mul, le_refl]
  calc ξ / 160 * ∑ j, vecSq (R j) ≤ ξ / 160 * (160 * ∑ w : punctSet L,
        (if (w : Plane) ∈ rimPlus L then vecSq (R *ᵥ fun k => (B w k : ℂ)) else 0)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ∑ w : punctSet L, (if (w : Plane) ∈ rimPlus L then
        ξ * vecSq (R *ᵥ fun k => (B w k : ℂ)) else 0) := by
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs <;> ring
    _ ≤ _ := Finset.sum_le_sum fun w _ => hterm w

/-- On the exceptional set, the Hilbert–Schmidt norm of `(𝓑 - iξ)⁻¹` is at least `1/(2ξ)`. -/
private theorem response_hs_lower {ι : Type*} [Fintype ι] [DecidableEq ι] {Bm : Matrix ι ι ℂ}
    {ξ : ℝ} (hξ : 0 < ξ) (hX : IsUnit (Bm - (Complex.I * ξ : ℂ) • (1 : Matrix ι ι ℂ)).det)
    (hexc : ¬ (IsUnit Bm.det ∧ resOpLe Bm⁻¹ ξ⁻¹)) :
    1 ≤ 4 * ξ ^ 2 * ∑ j, vecSq ((Bm - (Complex.I * ξ : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ j) := by
  obtain ⟨v, hv0, hvB⟩ : ∃ v : ι → ℂ, 0 < vecSq v ∧ vecSq (Bm *ᵥ v) ≤ ξ ^ 2 * vecSq v := by
    by_cases hu : IsUnit Bm.det
    · have hr : ¬ resOpLe Bm⁻¹ ξ⁻¹ := fun h => hexc ⟨hu, h⟩
      simp only [resOpLe, not_forall, not_le] at hr
      obtain ⟨u, hu'⟩ := hr
      refine ⟨Bm⁻¹ *ᵥ u, ?_, ?_⟩
      · have : 0 ≤ ξ⁻¹ ^ 2 * ∑ i, ‖u i‖ ^ 2 := by positivity
        exact lt_of_le_of_lt this hu'
      · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
        have h1 : ξ ^ 2 * (ξ⁻¹ ^ 2 * vecSq u) = vecSq u := by field_simp
        have h2 := mul_le_mul_of_nonneg_left hu'.le (sq_nonneg ξ)
        unfold vecSq at h1 ⊢
        linarith
    · rw [isUnit_iff_ne_zero, not_not] at hu
      obtain ⟨v, hv, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hu
      refine ⟨v, ?_, ?_⟩
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
        exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
          (Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i))
      · rw [hBv]
        have : vecSq (0 : ι → ℂ) = 0 := by simp [vecSq]
        rw [this]
        exact mul_nonneg (sq_nonneg _) (response_vecSq_nonneg v)
  obtain ⟨X, hXdef⟩ : ∃ X, X = Bm - (Complex.I * ξ : ℂ) • (1 : Matrix ι ι ℂ) := ⟨_, rfl⟩
  rw [← hXdef] at hX ⊢
  have e : X *ᵥ v = Bm *ᵥ v - (Complex.I * ξ : ℂ) • v := by
    rw [hXdef, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have e2 : vecSq ((Complex.I * ξ : ℂ) • v) = ξ ^ 2 * vecSq v := by
    simp only [vecSq, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, one_mul, mul_pow, sq_abs, Finset.mul_sum]
  have h3 : vecSq (X *ᵥ v) ≤
      2 * vecSq (Bm *ᵥ v) + 2 * vecSq ((Complex.I * ξ : ℂ) • v) := by
    rw [e]
    unfold vecSq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Pi.sub_apply]
    have := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le ((Bm *ᵥ v) i) (((Complex.I * ξ : ℂ) • v) i)) 2
    nlinarith [sq_nonneg (‖(Bm *ᵥ v) i‖ - ‖((Complex.I * ξ : ℂ) • v) i‖)]
  have hw : vecSq (X *ᵥ v) ≤ 4 * ξ ^ 2 * vecSq v := by linarith
  have hRw : X⁻¹ *ᵥ (X *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hX, Matrix.one_mulVec]
  have hHS : vecSq (X⁻¹ *ᵥ (X *ᵥ v)) ≤ (∑ j, vecSq (X⁻¹ j)) * vecSq (X *ᵥ v) := by
    unfold vecSq
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => response_norm_sum_mul_sq Finset.univ (X⁻¹ j) _
  rw [hRw] at hHS
  have hHS0 : 0 ≤ ∑ j, vecSq (X⁻¹ j) := Finset.sum_nonneg fun j _ => response_vecSq_nonneg _
  have h4 : vecSq v * 1 ≤ vecSq v * (4 * ξ ^ 2 * ∑ j, vecSq (X⁻¹ j)) := by
    have := hHS.trans (mul_le_mul_of_nonneg_left hw hHS0)
    linarith
  exact le_of_mul_le_mul_left h4 hv0

/-- The exceptional length of §38.2.3: since `𝓑' ⪰ cI`, the shifts `υ` with
`‖𝓑⁻¹‖ > 1/ξ` have length at most `C ξ rank Π`. -/
theorem schurB_exceptional :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (v₀ ζ : punctSet L → ℝ) (E r ξ : ℝ), 0 < ξ → r ≤ 1 →
      (∀ x : punctSet L, (x : Plane) ∈ rimPlus L → |v₀ x + ζ x - E| ≤ 7) →
      ∀ {ιP : Type} [Fintype ιP] [DecidableEq ιP] (N : Matrix (punctSet L) ιP ℝ)
        (Th : Matrix ιP ιP ℂ), IsLayerCoupling L N → Thᵀ = Th → IsPassive Th →
      (∀ υ ∈ Set.Icc (-r) r, IsUnit (cellMat L (branchPot L v₀ υ ζ) E).det) →
        volume {υ ∈ Set.Icc (-r) r | ¬ (IsUnit (schurB L (branchPot L v₀ υ ζ) E N Th).det ∧
            resOpLe (schurB L (branchPot L v₀ υ ζ) E N Th)⁻¹ ξ⁻¹)} ≤
          ENNReal.ofReal (C * ξ * Fintype.card ιP) := by
  refine ⟨640 * Real.pi, by positivity, ?_⟩
  intro L v₀ ζ E r ξ hξ hr1 hv7 ιP _ _ N Th hN _ hTh hAu
  rcases lt_or_ge r 0 with hr | hr
  · have h0 : {υ ∈ Set.Icc (-r) r | ¬ (IsUnit (schurB L (branchPot L v₀ υ ζ) E N Th).det ∧
        resOpLe (schurB L (branchPot L v₀ υ ζ) E N Th)⁻¹ ξ⁻¹)} = ∅ := by
      ext υ
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      linarith
    rw [h0, measure_empty]
    exact zero_le
  set P := Matrix.diagonal
    (fun x : punctSet L => if (x : Plane) ∈ rimPlus L then (1 : ℝ) else 0) with hP
  set X : ℝ → Matrix ιP ιP ℂ := fun υ =>
    schurB L (branchPot L v₀ υ ζ) E N Th - (Complex.I * ξ : ℂ) • (1 : Matrix ιP ιP ℂ) with hX
  set X' : ℝ → Matrix ιP ιP ℂ := fun υ => (Nᵀ * ((cellMat L (branchPot L v₀ υ ζ) E)⁻¹ * P *
    (cellMat L (branchPot L v₀ υ ζ) E)⁻¹) * N).map (fun t : ℝ => (t : ℂ)) with hX'
  have habs : ∀ υ ∈ Set.Icc (-r) r, AbsorbsOn (X υ) 1 ξ := fun υ _ =>
    response_schurB_absorbs hTh
  have hXu : ∀ υ ∈ Set.Icc (-r) r, IsUnit (X υ).det := fun υ hυ =>
    response_isUnit_of_absorbs hξ (habs υ hυ)
  have hder : ∀ υ ∈ Set.Icc (-r) r, ∀ i j, HasDerivAt (fun t => X t i j) (X' υ i j) υ := by
    intro υ hυ i j
    have h1 := response_schurReal_deriv (v₀ := v₀) (ζ := ζ) (E := E) N υ (hAu υ hυ) i j
    have h2 := ((hasDerivAt_const υ (Th i j)).sub h1.ofReal_comp).sub_const
      (((Complex.I * ξ : ℂ) • (1 : Matrix ιP ιP ℂ)) i j)
    convert h2 using 1
    · funext t
      simp only [hX, schurB, Matrix.sub_apply, Matrix.map_apply, Pi.sub_apply]
    · simp only [hX', hP, Matrix.map_apply, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply,
        Complex.ofReal_neg, zero_sub, neg_neg]
  have hAc : ContinuousOn (fun υ => cellMat L (branchPot L v₀ υ ζ) E) (Set.Icc (-r) r) :=
    response_continuousOn_of_entries (𝕜 := ℝ) fun i j υ _ =>
      (response_cellMat_deriv L v₀ ζ E υ i j).continuousAt.continuousWithinAt
  have hGc : ContinuousOn (fun υ => (cellMat L (branchPot L v₀ υ ζ) E)⁻¹ * P *
      (cellMat L (branchPot L v₀ υ ζ) E)⁻¹) (Set.Icc (-r) r) := by
    have hinv := response_continuousOn_inv hAc hAu
    exact response_continuousOn_mul (response_continuousOn_mul hinv continuousOn_const) hinv
  have hcont : ∀ i j, ContinuousOn (fun υ => X' υ i j) (Set.Icc (-r) r) := by
    intro i j
    simp only [hX', Matrix.map_apply, Matrix.mul_apply]
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    exact continuousOn_finsetSum _ fun y _ => (continuousOn_finsetSum _ fun x _ =>
      continuousOn_const.mul (response_continuousOn_entry hGc x y)).mul continuousOn_const
  have hab : -r ≤ r := by linarith
  have hphase := response_phase hab hξ habs hder hcont
  have hfc := response_phase_continuousOn hξ habs hder hcont
  have hv8 : ∀ υ ∈ Set.Icc (-r) r, ∀ z : punctSet L, (z : Plane) ∈ rimSet L →
      |branchPot L v₀ υ ζ z - E| ≤ 8 := by
    intro υ hυ z hz
    have hzp := response_rim_mem_rimPlus hz
    have h7 := hv7 z hzp
    have hυ1 : |υ| ≤ 1 := (abs_le.2 ⟨hυ.1, hυ.2⟩).trans hr1
    have e : branchPot L v₀ υ ζ z - E = (v₀ z + ζ z - E) + υ := by
      simp only [branchPot, hzp, ite_true]; ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  have hlow : ∀ υ ∈ Set.Icc (-r) r, ξ / 160 * ∑ j, vecSq ((X υ)⁻¹ j) ≤
      (Matrix.trace ((X υ)⁻¹ * X' υ)).im := fun υ hυ =>
    response_trace_lower hξ.le (hv8 υ hυ) (hAu υ hυ) hN (hXu υ hυ) (habs υ hυ)
  have hf0 : ∀ υ ∈ Set.Icc (-r) r, 0 ≤ (Matrix.trace ((X υ)⁻¹ * X' υ)).im := fun υ hυ =>
    le_trans (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ => response_vecSq_nonneg _)) (hlow υ hυ)
  have hexc : ∀ υ ∈ {υ ∈ Set.Icc (-r) r | ¬ (IsUnit (schurB L (branchPot L v₀ υ ζ) E N Th).det ∧
      resOpLe (schurB L (branchPot L v₀ υ ζ) E N Th)⁻¹ ξ⁻¹)},
      1 / (640 * ξ) ≤ (Matrix.trace ((X υ)⁻¹ * X' υ)).im := by
    intro υ hυ
    have h1 := response_hs_lower hξ (hXu υ hυ.1) hυ.2
    refine le_trans ?_ (hlow υ hυ.1)
    rw [div_le_iff₀ (by positivity)]
    have e : ξ / 160 * (∑ j, vecSq ((X υ)⁻¹ j)) * (640 * ξ) =
        4 * ξ ^ 2 * ∑ j, vecSq ((X υ)⁻¹ j) := by ring
    linarith
  have := response_cheb hab (by positivity) hfc hf0 hphase (Set.sep_subset _ _) hexc
  refine this.trans (le_of_eq ?_)
  congr 1
  field_simp

/-! ### The response matrix -/

/-- The response matrix is symmetric when `T̂` is. -/
private theorem response_respMat_transpose {L : ℕ} {ιP : Type*}
    (v : punctSet L → ℝ) (E r a : ℝ) (N : Matrix (punctSet L) ιP ℝ) {Th : Matrix ιP ιP ℂ}
    (hTh : Thᵀ = Th) : (respMat L v E r a N Th)ᵀ = respMat L v E r a N Th := by
  have hA := response_cellMat_transpose L v E
  ext i j
  rcases i with i | i | i <;> rcases j with j | j | j
  all_goals simp only [respMat, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.of_apply, Matrix.map_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
  · exact congrArg _ (congrFun (congrFun hA i) j)
  · exact congrFun (congrFun hTh i) j

/-- The absorption form of the response matrix:
`-Im ⟨w, M w⟩ = a |w₀|² - Im ⟨w_Π, T̂ w_Π⟩`. -/
private theorem response_respMat_form {L : ℕ} {ιP : Type*} [Fintype ιP]
    (v : punctSet L → ℝ) (E r a : ℝ) (N : Matrix (punctSet L) ιP ℝ) (Th : Matrix ιP ιP ℂ)
    (w : Unit ⊕ (punctSet L ⊕ ιP) → ℂ) :
    -(star w ⬝ᵥ (respMat L v E r a N Th *ᵥ w)).im = a * ‖w (Sum.inl ())‖ ^ 2 +
      -(star (fun j => w (Sum.inr (Sum.inr j))) ⬝ᵥ
        (Th *ᵥ fun j => w (Sum.inr (Sum.inr j)))).im := by
  set S : Matrix (Unit ⊕ (punctSet L ⊕ ιP)) (Unit ⊕ (punctSet L ⊕ ιP)) ℝ :=
    Matrix.fromBlocks (Matrix.of fun _ _ => r - E)
      (Matrix.of fun _ q => Sum.elim (rootCol L) 0 q)
      (Matrix.of fun q _ => Sum.elim (rootCol L) 0 q)
      (Matrix.fromBlocks (cellMat L v E) N Nᵀ 0) with hSdef
  set D : Matrix (Unit ⊕ (punctSet L ⊕ ιP)) (Unit ⊕ (punctSet L ⊕ ιP)) ℂ :=
    Matrix.fromBlocks (Matrix.of fun _ _ => -(Complex.I * a)) 0 0
      (Matrix.fromBlocks 0 0 0 Th) with hDdef
  have hdec : respMat L v E r a N Th = S.map (fun t : ℝ => (t : ℂ)) + D := by
    ext i j
    rcases i with i | i | i <;> rcases j with j | j | j
    all_goals simp [respMat, hSdef, hDdef, sub_eq_add_neg]
  have hA := response_cellMat_transpose L v E
  have hS : Sᵀ = S := by
    ext i j
    rcases i with i | i | i <;> rcases j with j | j | j
    all_goals simp only [hSdef, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Matrix.zero_apply]
    exact congrFun (congrFun hA i) j
  rw [hdec, Matrix.add_mulVec, dotProduct_add, Complex.add_im, response_realForm_im S hS w]
  simp only [hDdef, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.of_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
    Finset.univ_unique, Finset.sum_singleton, Pi.star_apply, mul_zero]
  rw [Complex.add_im]
  have : (star (w (Sum.inl ())) * (-(Complex.I * a) * w (Sum.inl ()))).im =
      -(a * ‖w (Sum.inl ())‖ ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im]
    ring
  rw [this]
  ring

/-- `‖p + q‖² ≤ 2‖p‖² + 2‖q‖²`. -/
private theorem response_vecSq_add_le {ι : Type*} [Fintype ι] (p q : ι → ℂ) :
    vecSq (p + q) ≤ 2 * vecSq p + 2 * vecSq q := by
  unfold vecSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (p i) (q i)) 2
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖p i‖ - ‖q i‖)]

/-- `‖-p‖² = ‖p‖²`. -/
private theorem response_vecSq_neg {ι : Type*} [Fintype ι] (p : ι → ℂ) :
    vecSq (-p) = vecSq p := by
  simp [vecSq]

/-- `‖c • p‖² = |c|² ‖p‖²`. -/
private theorem response_vecSq_smul {ι : Type*} [Fintype ι] (c : ℂ) (p : ι → ℂ) :
    vecSq (c • p) = ‖c‖ ^ 2 * vecSq p := by
  simp [vecSq, mul_pow, Finset.mul_sum]

/-- The root column of the response equations: if `M y = e₀`, then the `Π` rows give
`N_bᵀ y_J + T̂ y_Π = 0` and the `Z` rows give `A y_J + N_b y_Π = 0` on `Z`. -/
private theorem response_rows {L : ℕ} {ιP : Type*} [Fintype ιP] [DecidableEq ιP]
    {v : punctSet L → ℝ} {E r a : ℝ} {N : Matrix (punctSet L) ιP ℝ} {Th : Matrix ιP ιP ℂ}
    {y : Unit ⊕ (punctSet L ⊕ ιP) → ℂ}
    (hy : respMat L v E r a N Th *ᵥ y = Pi.single (Sum.inl ()) 1) :
    (Nᵀ.map (fun t : ℝ => (t : ℂ)) *ᵥ fun x => y (Sum.inr (Sum.inl x))) +
        Th *ᵥ (fun j => y (Sum.inr (Sum.inr j))) = 0 ∧
      ∀ z : punctSet L, (z : Plane) ∈ rimSet L →
        ((cellMat L v E).map (fun t : ℝ => (t : ℂ)) *ᵥ fun x => y (Sum.inr (Sum.inl x))) z +
          (N.map (fun t : ℝ => (t : ℂ)) *ᵥ fun j => y (Sum.inr (Sum.inr j))) z = 0 := by
  constructor
  · funext j
    have h1 := congrFun hy (Sum.inr (Sum.inr j))
    simpa [respMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h1
  · intro z hz
    have h1 := congrFun hy (Sum.inr (Sum.inl z))
    have h0 := response_rootCol_rim z hz
    simpa [respMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, h0] using h1

/-- The `Π` part of the response is controlled by its `Z⁺` part:
`‖(T̂ - i) y_Π‖² ≤ 326 ‖P_{Z⁺} y_J‖²`. -/
private theorem response_pi_bound {L : ℕ} {ιP : Type*} [Fintype ιP] [DecidableEq ιP]
    {v : punctSet L → ℝ} {E : ℝ} (hv : ∀ z : punctSet L, (z : Plane) ∈ rimSet L → |v z - E| ≤ 8)
    {N : Matrix (punctSet L) ιP ℝ} (hN : IsLayerCoupling L N) {Th : Matrix ιP ιP ℂ}
    {yJ : punctSet L → ℂ} {yP : ιP → ℂ}
    (hP : (Nᵀ.map (fun t : ℝ => (t : ℂ)) *ᵥ yJ) + Th *ᵥ yP = 0)
    (hZ : ∀ z : punctSet L, (z : Plane) ∈ rimSet L →
      ((cellMat L v E).map (fun t : ℝ => (t : ℂ)) *ᵥ yJ) z +
        (N.map (fun t : ℝ => (t : ℂ)) *ᵥ yP) z = 0) :
    vecSq ((Th - Complex.I • (1 : Matrix ιP ιP ℂ)) *ᵥ yP) ≤
      326 * ∑ x : punctSet L, (if (x : Plane) ∈ rimPlus L then ‖yJ x‖ ^ 2 else 0) := by
  set S := ∑ x : punctSet L, (if (x : Plane) ∈ rimPlus L then ‖yJ x‖ ^ 2 else 0) with hSdef
  have hT : (Th - Complex.I • (1 : Matrix ιP ιP ℂ)) *ᵥ yP =
      -((Nᵀ.map (fun t : ℝ => (t : ℂ)) *ᵥ yJ) + Complex.I • yP) := by
    have : Th *ᵥ yP = -(Nᵀ.map (fun t : ℝ => (t : ℂ)) *ᵥ yJ) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact hP
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, this]
    abel
  set yZ : punctSet L → ℂ := fun x => if (x : Plane) ∈ rimSet L then yJ x else 0 with hyZ
  have hNZ : Nᵀ.map (fun t : ℝ => (t : ℂ)) *ᵥ yJ = Nᵀ.map (fun t : ℝ => (t : ℂ)) *ᵥ yZ := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, hyZ]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : (x : Plane) ∈ rimSet L
    · simp [hx]
    · simp [hx, hN.rim x j hx]
  have hZS : vecSq yZ ≤ S := by
    unfold vecSq
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : (x : Plane) ∈ rimSet L
    · simp [hyZ, hx, response_rim_mem_rimPlus hx]
    · simp only [hyZ, hx, ite_false, norm_zero]
      split_ifs <;> simp
  have h1 : vecSq (Nᵀ.map (fun t : ℝ => (t : ℂ)) *ᵥ yJ) ≤ 3 * S := by
    rw [hNZ]; exact (response_Nt_upper hN yZ).trans (by linarith)
  have h2 : vecSq yP ≤ 160 * S := by
    refine (response_N_lower hN yP).trans ?_
    refine le_trans (le_of_eq ?_) (response_zrow hv yJ)
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : (x : Plane) ∈ rimSet L
    · simp only [hx, ite_true]
      rw [show (N.map (fun t : ℝ => (t : ℂ)) *ᵥ yP) x =
        -(((cellMat L v E).map (fun t : ℝ => (t : ℂ)) *ᵥ yJ) x) from
          eq_neg_of_add_eq_zero_right (hZ x hx), norm_neg]
    · simp only [hx, ite_false]
      have : (N.map (fun t : ℝ => (t : ℂ)) *ᵥ yP) x = 0 := by
        simp [Matrix.mulVec, dotProduct, hN.rim x _ hx]
      rw [this, norm_zero]; ring
  rw [hT, response_vecSq_neg]
  refine (response_vecSq_add_le _ _).trans ?_
  rw [response_vecSq_smul, Complex.norm_I]
  nlinarith

/-- `|k̂ᵀ u|² ≤ ρ ‖(T̂ - i) u‖²` for a symmetric passive `T̂`. -/
private theorem response_kh_bound {ιP : Type*} [Fintype ιP] [DecidableEq ιP]
    {Th : Matrix ιP ιP ℂ} (hThs : Thᵀ = Th) (hTh : IsPassive Th) (kh u : ιP → ℂ) :
    ‖kh ⬝ᵥ u‖ ^ 2 ≤ extWeight Th kh * vecSq ((Th - Complex.I • (1 : Matrix ιP ιP ℂ)) *ᵥ u) := by
  set T := Th - Complex.I • (1 : Matrix ιP ιP ℂ) with hTdef
  have habs : AbsorbsOn T 1 1 := by
    intro w
    have h := hTh w
    have e : star w ⬝ᵥ (T *ᵥ w) = star w ⬝ᵥ (Th *ᵥ w) - Complex.I * ((vecSq w : ℝ) : ℂ) := by
      rw [hTdef, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, response_star_dot_self]
    rw [e, Complex.sub_im, Matrix.one_mulVec]
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    linarith
  have hTu : IsUnit T.det := response_isUnit_of_absorbs one_pos habs
  have hTt : Tᵀ = T := by
    rw [hTdef, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hThs]
  set k := T⁻¹ *ᵥ kh with hk
  have hkh : kh = k ᵥ* T := by
    rw [← Matrix.mulVec_transpose, hTt, hk, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hTu,
      Matrix.one_mulVec]
  have e : kh ⬝ᵥ u = k ⬝ᵥ (T *ᵥ u) := by
    rw [hkh, Matrix.dotProduct_mulVec]
  rw [e]
  exact response_norm_sum_mul_sq Finset.univ k (T *ᵥ u)

/-- If `c |w_{i₀}|² ≤ -Im ⟨w, Z w⟩` for all `w`, then `c |(Z⁻¹)_{i₀ k}|² ≤ Im (Z⁻¹)_{kk}`. -/
private theorem response_im_diag_ge {ι : Type*} [Fintype ι] [DecidableEq ι] {Z : Matrix ι ι ℂ}
    (hZ : IsUnit Z.det) {c : ℝ} {i₀ : ι}
    (habs : ∀ w : ι → ℂ, c * ‖w i₀‖ ^ 2 ≤ -(star w ⬝ᵥ (Z *ᵥ w)).im) (k : ι) :
    c * ‖Z⁻¹ i₀ k‖ ^ 2 ≤ (Z⁻¹ k k).im := by
  have h := response_im_form_inv hZ (Pi.single k (1 : ℝ) : ι → ℝ)
  have hs : (fun i => (((Pi.single k (1 : ℝ) : ι → ℝ) i : ℝ) : ℂ)) = Pi.single k 1 := by
    funext i; by_cases hi : i = k <;> simp [hi]
  have e : ((fun i => (((Pi.single k (1 : ℝ) : ι → ℝ) i : ℝ) : ℂ)) ⬝ᵥ
      (Z⁻¹ *ᵥ fun i => (((Pi.single k (1 : ℝ) : ι → ℝ) i : ℝ) : ℂ))) = Z⁻¹ k k := by
    rw [hs, single_dotProduct, one_mul, Matrix.mulVec_single_one]
    rfl
  rw [e, hs] at h
  rw [h]
  have h2 := habs (Z⁻¹ *ᵥ Pi.single k 1)
  have h3 : (Z⁻¹ *ᵥ Pi.single k 1) i₀ = Z⁻¹ i₀ k := by
    rw [Matrix.mulVec_single_one]; rfl
  rw [h3] at h2
  exact h2

/-- The absorbing root `a + β`: `M_{a+β} = M_a - iβ e₀e₀ᵀ` is invertible with `M_a`, and
`Σ_{Z⁺} Im (M_{a+β}⁻¹)_{xx} ≥ (β/4) ‖P_{Z⁺} M_a⁻¹ e₀‖²` when `β |(M_a⁻¹)₀₀| ≤ 1`. -/
private theorem response_tau {L : ℕ} {ιP : Type*} [Fintype ιP] [DecidableEq ιP]
    {v : punctSet L → ℝ} {E r a β : ℝ} {N : Matrix (punctSet L) ιP ℝ} {Th : Matrix ιP ιP ℂ}
    (ha : 0 ≤ a) (hβ : 0 < β) (hThs : Thᵀ = Th) (hTh : IsPassive Th)
    (hM : IsUnit (respMat L v E r a N Th).det)
    (hβy : β * ‖(respMat L v E r a N Th)⁻¹ (Sum.inl ()) (Sum.inl ())‖ ≤ 1) :
    IsUnit (respMat L v E r (a + β) N Th).det ∧
      β / 4 * ∑ x : punctSet L, (if (x : Plane) ∈ rimPlus L then
        ‖(respMat L v E r a N Th)⁻¹ (Sum.inr (Sum.inl x)) (Sum.inl ())‖ ^ 2 else 0) ≤
      ∑ x : punctSet L, (if (x : Plane) ∈ rimPlus L then
        ((respMat L v E r (a + β) N Th)⁻¹ (Sum.inr (Sum.inl x)) (Sum.inr (Sum.inl x))).im
        else 0) := by
  set M := respMat L v E r a N Th with hMdef
  set Mb := respMat L v E r (a + β) N Th with hMbdef
  set e₀ : Unit ⊕ (punctSet L ⊕ ιP) → ℂ := Pi.single (Sum.inl ()) 1 with he₀
  have hdiff : ∀ w, Mb *ᵥ w = M *ᵥ w - (Complex.I * β * w (Sum.inl ())) • e₀ := by
    intro w
    funext i
    rcases i with i | i | i
    · simp [hMbdef, hMdef, he₀, respMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      ring
    · simp [hMbdef, hMdef, he₀, respMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · simp [hMbdef, hMdef, he₀, respMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hform : ∀ w : Unit ⊕ (punctSet L ⊕ ιP) → ℂ,
      (a + β) * ‖w (Sum.inl ())‖ ^ 2 ≤ -(star w ⬝ᵥ (Mb *ᵥ w)).im := by
    intro w
    rw [hMbdef, response_respMat_form]
    linarith [hTh fun j => w (Sum.inr (Sum.inr j))]
  have hMb : IsUnit Mb.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨w, hw, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 := hform w
    rw [hMw, dotProduct_zero, Complex.zero_im, neg_zero] at h1
    have hw0 : w (Sum.inl ()) = 0 := by
      have : ‖w (Sum.inl ())‖ ^ 2 ≤ 0 := by
        by_contra hc
        push Not at hc
        have : 0 < (a + β) * ‖w (Sum.inl ())‖ ^ 2 := mul_pos (by linarith) hc
        linarith
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm this (sq_nonneg _))
      exact norm_eq_zero.1 this
    have h2 : M *ᵥ w = 0 := by
      have := hdiff w
      rw [hMw, hw0, mul_zero, zero_smul, sub_zero] at this
      exact this.symm
    apply hw
    have := congrArg (fun u => M⁻¹ *ᵥ u) h2
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM] using this
  refine ⟨hMb, ?_⟩
  set y := M⁻¹ *ᵥ e₀ with hydef
  have hyi : ∀ i, y i = M⁻¹ i (Sum.inl ()) := by
    intro i
    rw [hydef, he₀, Matrix.mulVec_single_one]
    rfl
  have hy : M *ᵥ y = e₀ := by
    rw [hydef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
  set μ : ℂ := 1 - Complex.I * β * y (Sum.inl ()) with hμ
  have hMby : Mb *ᵥ y = μ • e₀ := by
    rw [hdiff, hy, hμ, sub_smul, one_smul]
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hMby
    have : y = 0 := by
      have := congrArg (fun u => Mb⁻¹ *ᵥ u) hMby
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMb] using this
    rw [this, Matrix.mulVec_zero] at hy
    have := congrFun hy (Sum.inl ())
    simp [he₀] at this
  have hyt : Mb⁻¹ *ᵥ e₀ = μ⁻¹ • y := by
    have := congrArg (fun u => Mb⁻¹ *ᵥ (μ⁻¹ • u)) hMby
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMb,
      Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hμ0, one_smul] at this
    exact this.symm
  have hμ2 : ‖μ‖ ≤ 2 := by
    rw [hμ]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hβ, one_mul, hyi]
    linarith
  have hsym : Mb⁻¹ᵀ = Mb⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hMbdef, response_respMat_transpose _ _ _ _ _ hThs]
  have hx : ∀ x : punctSet L, β / 4 * ‖M⁻¹ (Sum.inr (Sum.inl x)) (Sum.inl ())‖ ^ 2 ≤
      (Mb⁻¹ (Sum.inr (Sum.inl x)) (Sum.inr (Sum.inl x))).im := by
    intro x
    have h1 := response_im_diag_ge hMb hform (Sum.inr (Sum.inl x))
    have h2 : Mb⁻¹ (Sum.inl ()) (Sum.inr (Sum.inl x)) =
        μ⁻¹ * M⁻¹ (Sum.inr (Sum.inl x)) (Sum.inl ()) := by
      have e1 := congrFun (congrFun hsym (Sum.inr (Sum.inl x))) (Sum.inl ())
      rw [Matrix.transpose_apply] at e1
      rw [e1]
      have e2 := congrFun hyt (Sum.inr (Sum.inl x))
      rw [he₀, Matrix.mulVec_single_one] at e2
      rw [← hyi]
      exact e2
    rw [h2, norm_mul, norm_inv, mul_pow] at h1
    have hμp : 0 < ‖μ‖ := norm_pos_iff.2 hμ0
    have h3 : β / 4 * ‖M⁻¹ (Sum.inr (Sum.inl x)) (Sum.inl ())‖ ^ 2 ≤
        (a + β) * ((‖μ‖⁻¹) ^ 2 * ‖M⁻¹ (Sum.inr (Sum.inl x)) (Sum.inl ())‖ ^ 2) := by
      have h4 : 1 / 4 ≤ (‖μ‖⁻¹) ^ 2 := by
        rw [inv_pow, one_div]
        exact inv_anti₀ (by positivity) (by nlinarith)
      have h5 : 0 ≤ ‖M⁻¹ (Sum.inr (Sum.inl x)) (Sum.inl ())‖ ^ 2 := sq_nonneg _
      have h6 : β ≤ a + β := by linarith
      calc β / 4 * ‖M⁻¹ (Sum.inr (Sum.inl x)) (Sum.inl ())‖ ^ 2
          = β * (1 / 4 * ‖M⁻¹ (Sum.inr (Sum.inl x)) (Sum.inl ())‖ ^ 2) := by ring
        _ ≤ (a + β) * ((‖μ‖⁻¹) ^ 2 * ‖M⁻¹ (Sum.inr (Sum.inl x)) (Sum.inl ())‖ ^ 2) :=
          mul_le_mul h6 (mul_le_mul_of_nonneg_right h4 h5) (by positivity) (by linarith)
    exact h3.trans h1
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs
  · exact hx x
  · simp

/-- `extWeight` is nonnegative. -/
private theorem response_extWeight_nonneg {ιP : Type*} [Fintype ιP] [DecidableEq ιP]
    (Th : Matrix ιP ιP ℂ) (kh : ιP → ℂ) : 0 ≤ extWeight Th kh :=
  response_vecSq_nonneg _

/-- The response matrix with root strength `a ≥ 0` and passive `T̂` has
`Im (M⁻¹)_{kk} ≥ 0`. -/
private theorem response_respMat_im_diag_nonneg {L : ℕ} {ιP : Type*} [Fintype ιP]
    [DecidableEq ιP] {v : punctSet L → ℝ} {E r a : ℝ} {N : Matrix (punctSet L) ιP ℝ}
    {Th : Matrix ιP ιP ℂ} (ha : 0 ≤ a) (hTh : IsPassive Th) (k : Unit ⊕ (punctSet L ⊕ ιP)) :
    0 ≤ ((respMat L v E r a N Th)⁻¹ k k).im := by
  by_cases hM : IsUnit (respMat L v E r a N Th).det
  · refine response_im_inv_diag_nonneg hM (fun w => ?_) k
    rw [response_respMat_form]
    have := hTh fun j => w (Sum.inr (Sum.inr j))
    positivity
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hM]
    simp

/-- The pointwise form of (38.22): on `{|g| ≤ q}`,
`|t|² ≤ 1304 q (a/κ) ρ Σ_{x ∈ Z⁺} Im ((M_{a+κ/q})⁻¹)_{xx}`. -/
private theorem response_pointwise {L : ℕ} {ιP : Type*} [Fintype ιP] [DecidableEq ιP]
    {v : punctSet L → ℝ} {E r a κ q : ℝ}
    (hv : ∀ z : punctSet L, (z : Plane) ∈ rimSet L → |v z - E| ≤ 8)
    {N : Matrix (punctSet L) ιP ℝ} (hN : IsLayerCoupling L N) {Th : Matrix ιP ιP ℂ}
    (hThs : Thᵀ = Th) (hTh : IsPassive Th) (kh : ιP → ℂ) (ha : 0 < a) (hκ : 0 < κ)
    (hq : 0 < q) (hg : ‖respRoot L v E r a κ N Th‖ ≤ q) :
    ‖respAmp L v E r a κ N Th kh‖ ^ 2 ≤ 1304 * q * (a / κ) * extWeight Th kh *
      ∑ x : punctSet L, (if (x : Plane) ∈ rimPlus L then
        ((respMat L v E r (a + κ / q) N Th)⁻¹ (Sum.inr (Sum.inl x)) (Sum.inr (Sum.inl x))).im
        else 0) := by
  have hΨ0 : 0 ≤ ∑ x : punctSet L, (if (x : Plane) ∈ rimPlus L then
      ((respMat L v E r (a + κ / q) N Th)⁻¹ (Sum.inr (Sum.inl x)) (Sum.inr (Sum.inl x))).im
      else 0) := by
    refine Finset.sum_nonneg fun x _ => ?_
    split_ifs
    · exact response_respMat_im_diag_nonneg (by positivity) hTh _
    · exact le_refl _
  have hρ := response_extWeight_nonneg Th kh
  by_cases hM : IsUnit (respMat L v E r a N Th).det
  swap
  · have : respAmp L v E r a κ N Th kh = 0 := by
      simp [respAmp, Matrix.nonsing_inv_apply_not_isUnit _ hM]
    rw [this, norm_zero]
    have : 0 ≤ 1304 * q * (a / κ) * extWeight Th kh := by positivity
    nlinarith
  set M := respMat L v E r a N Th with hMdef
  set yP : ιP → ℂ := fun j => M⁻¹ (Sum.inr (Sum.inr j)) (Sum.inl ()) with hyP
  set yJ : punctSet L → ℂ := fun x => M⁻¹ (Sum.inr (Sum.inl x)) (Sum.inl ()) with hyJ
  have hy : M *ᵥ (fun i => M⁻¹ i (Sum.inl ())) = Pi.single (Sum.inl ()) 1 := by
    have e : (fun i => M⁻¹ i (Sum.inl ())) = M⁻¹ *ᵥ Pi.single (Sum.inl ()) 1 := by
      rw [Matrix.mulVec_single_one]; rfl
    rw [e, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
  obtain ⟨hP, hZ⟩ := response_rows hy
  have h1 := response_pi_bound hv hN hP hZ
  have h2 := response_kh_bound hThs hTh kh yP
  have hβ : 0 < κ / q := div_pos hκ hq
  have hβy : κ / q * ‖M⁻¹ (Sum.inl ()) (Sum.inl ())‖ ≤ 1 := by
    have : κ * ‖M⁻¹ (Sum.inl ()) (Sum.inl ())‖ ≤ q := by
      have := hg
      rw [respRoot, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ] at this
      exact this
    rw [div_mul_eq_mul_div, div_le_one hq]
    exact this
  obtain ⟨-, h3⟩ := response_tau ha.le hβ hThs hTh hM hβy
  have hamp : ‖respAmp L v E r a κ N Th kh‖ ^ 2 = a * ‖kh ⬝ᵥ yP‖ ^ 2 := by
    have e : respAmp L v E r a κ N Th kh =
        (Real.sqrt (a / κ) : ℂ) * (Real.sqrt κ : ℂ) * (kh ⬝ᵥ yP) := by
      simp only [respAmp, dotProduct, hyP, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, mul_pow, Real.sq_sqrt (div_nonneg ha.le hκ.le), Real.sq_sqrt hκ.le]
    field_simp
  rw [hamp]
  set S := ∑ x : punctSet L, (if (x : Plane) ∈ rimPlus L then ‖yJ x‖ ^ 2 else 0) with hS
  set Ψ := ∑ x : punctSet L, (if (x : Plane) ∈ rimPlus L then
      ((respMat L v E r (a + κ / q) N Th)⁻¹ (Sum.inr (Sum.inl x)) (Sum.inr (Sum.inl x))).im
      else 0) with hΨ
  have hS4 : S ≤ 4 * q / κ * Ψ := by
    have h3' : κ / q / 4 * S ≤ Ψ := h3
    have e : 4 * q / κ * (κ / q / 4 * S) = S := by field_simp
    calc S = 4 * q / κ * (κ / q / 4 * S) := e.symm
      _ ≤ 4 * q / κ * Ψ := mul_le_mul_of_nonneg_left h3' (by positivity)
  have hVS : 0 ≤ vecSq ((Th - Complex.I • (1 : Matrix ιP ιP ℂ)) *ᵥ yP) := response_vecSq_nonneg _
  calc a * ‖kh ⬝ᵥ yP‖ ^ 2
      ≤ a * (extWeight Th kh * vecSq ((Th - Complex.I • (1 : Matrix ιP ιP ℂ)) *ᵥ yP)) :=
        mul_le_mul_of_nonneg_left h2 ha.le
    _ ≤ a * (extWeight Th kh * (326 * S)) := by gcongr
    _ ≤ a * (extWeight Th kh * (326 * (4 * q / κ * Ψ))) := by gcongr
    _ = 1304 * q * (a / κ) * extWeight Th kh * Ψ := by field_simp; ring

/-- The absorption form of `M - iδ P_{J ⊕ Π}`. -/
private theorem response_respMat_shift_form {L : ℕ} {ιP : Type*} [Fintype ιP] [DecidableEq ιP]
    (v : punctSet L → ℝ) (E r a δ : ℝ) (N : Matrix (punctSet L) ιP ℝ) (Th : Matrix ιP ιP ℂ)
    (w : Unit ⊕ (punctSet L ⊕ ιP) → ℂ) :
    -(star w ⬝ᵥ ((respMat L v E r a N Th - (Complex.I * δ : ℂ) •
        Matrix.diagonal (Sum.elim (fun _ => (0 : ℂ)) (fun _ => 1))) *ᵥ w)).im =
      a * ‖w (Sum.inl ())‖ ^ 2 + -(star (fun j => w (Sum.inr (Sum.inr j))) ⬝ᵥ
        (Th *ᵥ fun j => w (Sum.inr (Sum.inr j)))).im +
      δ * ∑ i : punctSet L ⊕ ιP, ‖w (Sum.inr i)‖ ^ 2 := by
  have e : star w ⬝ᵥ (Matrix.diagonal (Sum.elim (fun _ => (0 : ℂ)) (fun _ => 1)) *ᵥ w) =
      ((∑ i : punctSet L ⊕ ιP, ‖w (Sum.inr i)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, mul_zero, Finset.sum_const_zero, zero_add,
      one_mul, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
    push_cast; ring
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, e,
    Complex.sub_im, neg_sub, sub_eq_add_neg, add_comm]
  have e2 : (Complex.I * δ * ((∑ i : punctSet L ⊕ ιP, ‖w (Sum.inr i)‖ ^ 2 : ℝ) : ℂ)).im =
      δ * ∑ i : punctSet L ⊕ ιP, ‖w (Sum.inr i)‖ ^ 2 := by
    simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [e2, ← neg_neg (star w ⬝ᵥ (respMat L v E r a N Th *ᵥ w)).im, response_respMat_form]
  ring

/-- `M_{a'} - iδ P_{J ⊕ Π}` absorbs at rate `min a' δ` on the whole space. -/
private theorem response_respMat_shift_absorbs {L : ℕ} {ιP : Type*} [Fintype ιP]
    [DecidableEq ιP] (v : punctSet L → ℝ) (E r : ℝ) {a δ : ℝ} (N : Matrix (punctSet L) ιP ℝ)
    {Th : Matrix ιP ιP ℂ} (hTh : IsPassive Th) :
    AbsorbsOn (respMat L v E r a N Th - (Complex.I * δ : ℂ) •
        Matrix.diagonal (Sum.elim (fun _ => (0 : ℂ)) (fun _ => 1))) 1 (min a δ) := by
  intro w
  rw [response_respMat_shift_form, Matrix.one_mulVec]
  have hsplit : vecSq w = ‖w (Sum.inl ())‖ ^ 2 + ∑ i : punctSet L ⊕ ιP, ‖w (Sum.inr i)‖ ^ 2 := by
    rw [vecSq, Fintype.sum_sum_type]
    simp
  rw [hsplit]
  have h1 := hTh fun j => w (Sum.inr (Sum.inr j))
  have h2 : 0 ≤ ∑ i : punctSet L ⊕ ιP, ‖w (Sum.inr i)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 : min a δ ≤ a := min_le_left _ _
  have h4 : min a δ ≤ δ := min_le_right _ _
  nlinarith [sq_nonneg ‖w (Sum.inl ())‖]

/-- `Im (Z⁻¹)₀₀ ≤ 1/c` when `c |w₀|² ≤ -Im ⟨w, Z w⟩`, `c > 0`. -/
private theorem response_im_root_le {ι : Type*} [Fintype ι] [DecidableEq ι] {Z : Matrix ι ι ℂ}
    (hZ : IsUnit Z.det) {c : ℝ} (hc : 0 < c) {i₀ : ι}
    (habs : ∀ w : ι → ℂ, c * ‖w i₀‖ ^ 2 ≤ -(star w ⬝ᵥ (Z *ᵥ w)).im) :
    (Z⁻¹ i₀ i₀).im ≤ 1 / c := by
  have h1 := response_im_diag_ge hZ habs i₀
  have h2 : |(Z⁻¹ i₀ i₀).im| ≤ ‖Z⁻¹ i₀ i₀‖ := Complex.abs_im_le_norm _
  rcases le_or_gt (Z⁻¹ i₀ i₀).im 0 with h | h
  · exact h.trans (by positivity)
  · rw [abs_of_pos h] at h2
    rw [le_div_iff₀ hc]
    have h3 : c * (Z⁻¹ i₀ i₀).im ^ 2 ≤ (Z⁻¹ i₀ i₀).im :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le h2 2) hc.le) h1
    nlinarith

/-- `Tr (R diag(d))` for the derivative of the response along `υ`. -/
private theorem response_trace_diag {L : ℕ} {ιP : Type*} [Fintype ιP] [DecidableEq ιP]
    (R : Matrix (Unit ⊕ (punctSet L ⊕ ιP)) (Unit ⊕ (punctSet L ⊕ ιP)) ℂ) (c : ℝ) :
    (Matrix.trace (R * Matrix.diagonal (Sum.elim (fun _ => ((c : ℝ) : ℂ))
      (Sum.elim (fun x : punctSet L => if (x : Plane) ∈ rimPlus L then (1 : ℂ) else 0)
        (fun _ : ιP => 0))))).im =
      c * (R (Sum.inl ()) (Sum.inl ())).im + ∑ x : punctSet L, (if (x : Plane) ∈ rimPlus L then
        (R (Sum.inr (Sum.inl x)) (Sum.inr (Sum.inl x))).im else 0) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero,
    Finset.univ_unique, Finset.sum_singleton, Complex.add_im, Complex.im_sum]
  congr 1
  · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; simp; ring
  · refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp

/-- The phase bound for the regularized response: for `X_υ = M_a(υ) - iδ P_{J ⊕ Π}` along the
branch, `Ψ_δ(υ) = Σ_{x ∈ Z⁺} Im (X_υ⁻¹)_{xx}` is continuous and nonnegative on `[-ℓ, ℓ]` and
`∫_{-ℓ}^{ℓ} Ψ_δ ≤ π dim + 2ℓ R / a` when `-c' = ‖P_{Z⁺} A⁻¹ p‖² ≤ R` along the branch. -/
private theorem response_phase_resp {L : ℕ} {ιP : Type*} [Fintype ιP] [DecidableEq ιP]
    {v₀ ζ : punctSet L → ℝ} {E κ b₀ d a δ ℓ R : ℝ} {N : Matrix (punctSet L) ιP ℝ}
    {Th : Matrix ιP ιP ℂ} (hℓ : 0 ≤ ℓ) (ha : 0 < a) (hδ : 0 < δ) (hTh : IsPassive Th)
    (hb : ∀ υ ∈ Set.Icc (-ℓ) ℓ, IsUnit (cellMat L (branchPot L v₀ υ ζ) E).det ∧
      HasDerivAt (fun υ' => calRoot L (branchPot L v₀ υ' ζ) E)
        (-rimResp L (branchPot L v₀ υ ζ) E) υ ∧ rimResp L (branchPot L v₀ υ ζ) E ≤ R)
    (X : ℝ → Matrix (Unit ⊕ (punctSet L ⊕ ιP)) (Unit ⊕ (punctSet L ⊕ ιP)) ℂ)
    (hX : ∀ υ, X υ = respMat L (branchPot L v₀ υ ζ) E (rootPot L (branchPot L v₀ υ ζ) E κ b₀ d)
      a N Th - (Complex.I * δ : ℂ) • Matrix.diagonal (Sum.elim (fun _ => (0 : ℂ)) (fun _ => 1))) :
    ContinuousOn (fun υ => ∑ x : punctSet L, (if (x : Plane) ∈ rimPlus L then
        ((X υ)⁻¹ (Sum.inr (Sum.inl x)) (Sum.inr (Sum.inl x))).im else 0)) (Set.Icc (-ℓ) ℓ) ∧
      (∀ υ, 0 ≤ ∑ x : punctSet L, (if (x : Plane) ∈ rimPlus L then
        ((X υ)⁻¹ (Sum.inr (Sum.inl x)) (Sum.inr (Sum.inl x))).im else 0)) ∧
      ∫ υ in (-ℓ)..ℓ, (∑ x : punctSet L, (if (x : Plane) ∈ rimPlus L then
        ((X υ)⁻¹ (Sum.inr (Sum.inl x)) (Sum.inr (Sum.inl x))).im else 0)) ≤
        Real.pi * Fintype.card (Unit ⊕ (punctSet L ⊕ ιP)) + 2 * ℓ * (R / a) := by
  have hη : 0 < min a δ := lt_min ha hδ
  have habs : ∀ υ, AbsorbsOn (X υ) 1 (min a δ) := fun υ => by
    rw [hX]; exact response_respMat_shift_absorbs _ _ _ _ hTh
  have hXu : ∀ υ, IsUnit (X υ).det := fun υ => response_isUnit_of_absorbs hη (habs υ)
  have hroot : ∀ υ (w : Unit ⊕ (punctSet L ⊕ ιP) → ℂ),
      a * ‖w (Sum.inl ())‖ ^ 2 ≤ -(star w ⬝ᵥ (X υ *ᵥ w)).im := by
    intro υ w
    rw [hX, response_respMat_shift_form]
    have h1 := hTh fun j => w (Sum.inr (Sum.inr j))
    have h2 : 0 ≤ ∑ i : punctSet L ⊕ ιP, ‖w (Sum.inr i)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  set X' : ℝ → Matrix (Unit ⊕ (punctSet L ⊕ ιP)) (Unit ⊕ (punctSet L ⊕ ιP)) ℂ := fun υ =>
    Matrix.diagonal (Sum.elim (fun _ => ((-rimResp L (branchPot L v₀ υ ζ) E : ℝ) : ℂ))
      (Sum.elim (fun x : punctSet L => if (x : Plane) ∈ rimPlus L then (1 : ℂ) else 0)
        (fun _ : ιP => 0))) with hX'
  have hder : ∀ υ ∈ Set.Icc (-ℓ) ℓ, ∀ i j, HasDerivAt (fun t => X t i j) (X' υ i j) υ := by
    intro υ hυ i j
    obtain ⟨-, hcd, -⟩ := hb υ hυ
    simp only [hX, hX']
    rcases i with i | i | i <;> rcases j with j | j | j
    all_goals simp only [respMat, rootPot, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.map_apply,
      Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false,
      ite_true, smul_eq_mul, mul_zero, sub_zero, Pi.zero_apply]
    · convert ((((hcd.add_const (κ * b₀)).add_const d).sub_const E).ofReal_comp).sub_const
        (Complex.I * a) using 1
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · have h := ((response_cellMat_deriv L v₀ ζ E υ i j).ofReal_comp).sub_const
        (Complex.I * δ * (if i = j then 1 else 0))
      convert h using 1
      simp only [Matrix.diagonal_apply]
      split_ifs <;> simp
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · convert hasDerivAt_const υ _ using 1
      simp
  have hAc : ContinuousOn (fun υ => cellMat L (branchPot L v₀ υ ζ) E) (Set.Icc (-ℓ) ℓ) :=
    response_continuousOn_of_entries (𝕜 := ℝ) fun i j υ _ =>
      (response_cellMat_deriv L v₀ ζ E υ i j).continuousAt.continuousWithinAt
  have hAinv := response_continuousOn_inv hAc fun υ hυ => (hb υ hυ).1
  have hrc : ContinuousOn (fun υ => rimResp L (branchPot L v₀ υ ζ) E) (Set.Icc (-ℓ) ℓ) := by
    unfold rimResp
    refine continuousOn_finsetSum _ fun x _ => ?_
    split_ifs
    · refine ContinuousOn.pow ?_ 2
      simp only [Matrix.mulVec, dotProduct]
      exact continuousOn_finsetSum _ fun y _ =>
        (response_continuousOn_entry hAinv x y).mul continuousOn_const
    · exact continuousOn_const
  have hcont : ∀ i j, ContinuousOn (fun υ => X' υ i j) (Set.Icc (-ℓ) ℓ) := by
    intro i j
    simp only [hX', Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij
      rcases i with i | i | i
      · simp only [Sum.elim_inl]
        exact Complex.continuous_ofReal.comp_continuousOn hrc.neg
      · exact continuousOn_const
      · exact continuousOn_const
    · exact continuousOn_const
  have hab : -ℓ ≤ ℓ := by linarith
  have hphase := response_phase hab hη (fun υ _ => habs υ) hder hcont
  have hfc := response_phase_continuousOn hη (fun υ _ => habs υ) hder hcont
  have hXc : ContinuousOn X (Set.Icc (-ℓ) ℓ) := response_continuousOn_of_entries fun i j υ hυ =>
    (hder υ hυ i j).continuousAt.continuousWithinAt
  have hXinv := response_continuousOn_inv hXc fun υ _ => hXu υ
  have hΨc : ContinuousOn (fun υ => ∑ x : punctSet L, (if (x : Plane) ∈ rimPlus L then
      ((X υ)⁻¹ (Sum.inr (Sum.inl x)) (Sum.inr (Sum.inl x))).im else 0)) (Set.Icc (-ℓ) ℓ) := by
    refine continuousOn_finsetSum _ fun x _ => ?_
    split_ifs
    · exact Complex.continuous_im.comp_continuousOn (response_continuousOn_entry hXinv _ _)
    · exact continuousOn_const
  have hΨ0 : ∀ υ, 0 ≤ ∑ x : punctSet L, (if (x : Plane) ∈ rimPlus L then
      ((X υ)⁻¹ (Sum.inr (Sum.inl x)) (Sum.inr (Sum.inl x))).im else 0) := fun υ =>
    Finset.sum_nonneg fun x _ => by
      split_ifs
      · exact response_im_inv_diag_nonneg (hXu υ) (response_passive_of_absorbs hη.le (habs υ)) _
      · exact le_rfl
  refine ⟨hΨc, hΨ0, ?_⟩
  have hpt : ∀ υ ∈ Set.Icc (-ℓ) ℓ, (∑ x : punctSet L, (if (x : Plane) ∈ rimPlus L then
      ((X υ)⁻¹ (Sum.inr (Sum.inl x)) (Sum.inr (Sum.inl x))).im else 0)) ≤
      (Matrix.trace ((X υ)⁻¹ * X' υ)).im + R / a := by
    intro υ hυ
    simp only [hX']
    rw [response_trace_diag]
    have h1 := response_im_root_le (hXu υ) ha (hroot υ)
    have h2 : 0 ≤ rimResp L (branchPot L v₀ υ ζ) E := by
      unfold rimResp
      exact Finset.sum_nonneg fun x _ => by split_ifs <;> positivity
    have h3 := (hb υ hυ).2.2
    have h4 : rimResp L (branchPot L v₀ υ ζ) E * ((X υ)⁻¹ (Sum.inl ()) (Sum.inl ())).im ≤
        R / a := by
      refine (mul_le_mul_of_nonneg_left h1 h2).trans ?_
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right h3 ha.le
    linarith
  calc _ ≤ ∫ υ in (-ℓ)..ℓ, ((Matrix.trace ((X υ)⁻¹ * X' υ)).im + R / a) :=
        intervalIntegral.integral_mono_on hab (hΨc.intervalIntegrable_of_Icc hab)
          ((hfc.add continuousOn_const).intervalIntegrable_of_Icc hab) hpt
    _ = (∫ υ in (-ℓ)..ℓ, (Matrix.trace ((X υ)⁻¹ * X' υ)).im) + 2 * ℓ * (R / a) := by
        rw [intervalIntegral.integral_add (hfc.intervalIntegrable_of_Icc hab)
          intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
        ring
    _ ≤ _ := by linarith

/-- `|J| ≤ (20L + 1)²`. -/
private theorem response_card_punct (L : ℕ) : (punctSet L).card ≤ (20 * L + 1) ^ 2 := by
  calc (punctSet L).card ≤ (cellSet L).card := Finset.card_erase_le
    _ ≤ (Finset.Icc (-(10 * L : ℤ)) (10 * L) ×ˢ Finset.Icc (-(10 * L : ℤ)) (10 * L)).card :=
        Finset.card_filter_le _ _
    _ = (20 * L + 1) ^ 2 := by
        rw [Finset.card_product, Int.card_Icc]
        have : ((10 * L : ℤ) + 1 - -(10 * L : ℤ)).toNat = 20 * L + 1 := by omega
        rw [this, sq]

/-- `dim (root ⊕ J ⊕ Π) ≤ 522 L²` for `L ≥ 1`. -/
private theorem response_card_le {L : ℕ} (hL : 1 ≤ L) {ιP : Type*} [Fintype ιP]
    {N : Matrix (punctSet L) ιP ℝ} (hN : IsLayerCoupling L N) :
    (Fintype.card (Unit ⊕ (punctSet L ⊕ ιP)) : ℝ) ≤ 522 * (L : ℝ) ^ 2 := by
  have h1 : Fintype.card (Unit ⊕ (punctSet L ⊕ ιP)) ≤ 1 + ((20 * L + 1) ^ 2 + 80 * L) := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_coe]
    have := response_card_punct L
    have := hN.card_le
    omega
  have h2 : ((1 + ((20 * L + 1) ^ 2 + 80 * L) : ℕ) : ℝ) ≤ 522 * (L : ℝ) ^ 2 := by
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
    push_cast
    nlinarith
  exact le_trans (by exact_mod_cast h1) h2

/-- On `{|g| ≤ q}`: `(κ/q) |(M⁻¹)₀₀| ≤ 1`. -/
private theorem response_root_small {L : ℕ} {ιP : Type*} [Fintype ιP] [DecidableEq ιP]
    {v : punctSet L → ℝ} {E r a κ q : ℝ} {N : Matrix (punctSet L) ιP ℝ} {Th : Matrix ιP ιP ℂ}
    (hκ : 0 < κ) (hq : 0 < q) (hg : ‖respRoot L v E r a κ N Th‖ ≤ q) :
    κ / q * ‖(respMat L v E r a N Th)⁻¹ (Sum.inl ()) (Sum.inl ())‖ ≤ 1 := by
  rw [respRoot, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ] at hg
  rw [div_mul_eq_mul_div, div_le_one hq]
  exact hg

/-- (38.22), the small-response estimate: for fixed jitters with bounded `Z⁺` row
coefficients `|v + ζ - E| ≤ 7`, `b₀`, `d` and `0 < a ≤ κ_c`,
`E_υ[1_{|g| ≤ q} |t|²] ≤ L^C q (a/κ_c) ρ`; `C` does not depend on `D₂`, `a`, `d`, `b₀` or the
exterior. -/
theorem small_response (C₀ D₁ : ℝ) (hC₀ : 0 ≤ C₀) (hD₁ : C₀ + 5 < D₁) :
    ∃ C : ℝ, ∀ D₂ : ℝ, 2 * C₀ + 5 ≤ D₂ → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ (v₀ : punctSet L → ℝ) (E : ℝ),
      IsUnit (cellMat L v₀ E).det → resOpLe (cellMat L v₀ E)⁻¹ ((L : ℝ) ^ C₀) →
      ∀ ζ : punctSet L → ℝ, (∀ x, |ζ x| ≤ jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L v₀ E) x) →
      (∀ x : punctSet L, (x : Plane) ∈ rimPlus L → |v₀ x + ζ x - E| ≤ 7) →
      ∀ b₀ d a : ℝ, 0 < a → a ≤ shellResp L v₀ E ^ 2 →
      ∀ {ιP : Type} [Fintype ιP] [DecidableEq ιP] (N : Matrix (punctSet L) ιP ℝ)
        (Th : Matrix ιP ιP ℂ) (kh : ιP → ℂ), IsLayerCoupling L N → Thᵀ = Th → IsPassive Th →
      ∀ q : ℝ, 0 < q → q ≤ 1 →
        ∫⁻ υ, Set.indicator {υ | ‖respRoot L (branchPot L v₀ υ ζ) E
              (rootPot L (branchPot L v₀ υ ζ) E (shellResp L v₀ E ^ 2) b₀ d) a
              (shellResp L v₀ E ^ 2) N Th‖ ≤ q}
            (fun υ => ENNReal.ofReal (‖respAmp L (branchPot L v₀ υ ζ) E
              (rootPot L (branchPot L v₀ υ ζ) E (shellResp L v₀ E ^ 2) b₀ d) a
              (shellResp L v₀ E ^ 2) N Th kh‖ ^ 2)) υ ∂unifLaw ((L : ℝ) ^ (-D₁)) ≤
          ENNReal.ofReal ((L : ℝ) ^ C * q * (a / shellResp L v₀ E ^ 2) * extWeight Th kh) := by
  refine ⟨D₁ + 3, fun D₂ hD₂ => ?_⟩
  obtain ⟨L₁, hL₁⟩ := branch_bounds C₀ D₁ D₂ hC₀ hD₁ hD₂
  refine ⟨max L₁ 1400000, fun L hL v₀ E hU hres ζ hζ hv7 b₀ d a ha haκ ιP _ _ N Th kh hN hThs
    hTh q hq hq1 => ?_⟩
  have hLL₁ : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hLbig : (1400000 : ℝ) ≤ L := by exact_mod_cast le_trans (le_max_right _ _) hL
  have hL1 : 1 ≤ L := by exact_mod_cast (show (1 : ℝ) ≤ L by linarith)
  have hLpos : (0 : ℝ) < L := by linarith
  have hD₁0 : 0 < D₁ := by linarith
  set κ := shellResp L v₀ E ^ 2 with hκdef
  have hκ : 0 < κ := lt_of_lt_of_le ha haκ
  set ℓ := (L : ℝ) ^ (-D₁) with hℓdef
  have hℓ : 0 < ℓ := Real.rpow_pos_of_pos hLpos _
  have hℓ1 : ℓ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hbb := fun υ (hυ : υ ∈ Set.Icc (-ℓ) ℓ) =>
    hL₁ L hLL₁ v₀ E hU hres υ ζ (abs_le.2 ⟨hυ.1, hυ.2⟩) hζ
  set β := κ / q with hβdef
  have hβ : 0 < β := div_pos hκ hq
  have haβ : 0 < a + β := by linarith
  set Pr : Matrix (Unit ⊕ (punctSet L ⊕ ιP)) (Unit ⊕ (punctSet L ⊕ ιP)) ℂ :=
    Matrix.diagonal (Sum.elim (fun _ => (0 : ℂ)) (fun _ => 1)) with hPr
  set Mβ : ℝ → Matrix (Unit ⊕ (punctSet L ⊕ ιP)) (Unit ⊕ (punctSet L ⊕ ιP)) ℂ := fun υ =>
    respMat L (branchPot L v₀ υ ζ) E (rootPot L (branchPot L v₀ υ ζ) E κ b₀ d) (a + β) N Th
    with hMβ
  set g : Matrix (Unit ⊕ (punctSet L ⊕ ιP)) (Unit ⊕ (punctSet L ⊕ ιP)) ℂ → ℝ := fun M =>
    ∑ x : punctSet L, (if (x : Plane) ∈ rimPlus L then
      (M (Sum.inr (Sum.inl x)) (Sum.inr (Sum.inl x))).im else 0) with hg
  have hgc : Continuous g := by
    refine continuous_finsetSum _ fun x _ => ?_
    split_ifs
    · exact Complex.continuous_im.comp (continuous_id.matrix_elem _ _)
    · exact continuous_const
  set K := 1304 * q * (a / κ) * extWeight Th kh with hK
  have hK0 : 0 ≤ K := by
    have := response_extWeight_nonneg Th kh
    positivity
  set B := Real.pi * Fintype.card (Unit ⊕ (punctSet L ⊕ ιP)) + 2 * ℓ * (4 * κ / (a + β))
    with hB
  -- the regularized phase bounds
  set Xn : ℕ → ℝ → Matrix (Unit ⊕ (punctSet L ⊕ ιP)) (Unit ⊕ (punctSet L ⊕ ιP)) ℂ :=
    fun n υ => Mβ υ - (Complex.I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) : ℂ) • Pr with hXn
  have hph : ∀ n : ℕ, ContinuousOn (fun υ => g (Xn n υ)⁻¹) (Set.Icc (-ℓ) ℓ) ∧
      (∀ υ, 0 ≤ g (Xn n υ)⁻¹) ∧ ∫ υ in (-ℓ)..ℓ, g (Xn n υ)⁻¹ ≤ B := by
    intro n
    have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact response_phase_resp hℓ.le haβ hδ hTh (fun υ hυ =>
      ⟨(hbb υ hυ).1, (hbb υ hυ).2.2.2.2.2.1, (hbb υ hυ).2.2.2.2.2.2⟩) (Xn n) (fun υ => rfl)
  set F : ℕ → ℝ → ℝ≥0∞ := fun n υ => ENNReal.ofReal (K * g (Xn n υ)⁻¹) with hF
  have hFint : ∀ n, ∫⁻ υ in Set.Icc (-ℓ) ℓ, F n υ ≤ ENNReal.ofReal (K * B) := by
    intro n
    obtain ⟨hc, h0, hI⟩ := hph n
    have hint : IntegrableOn (fun υ => K * g (Xn n υ)⁻¹) (Set.Icc (-ℓ) ℓ) :=
      (continuousOn_const.mul hc).integrableOn_Icc
    rw [hF, ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun υ => mul_nonneg hK0 (h0 υ))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
    exact mul_le_mul_of_nonneg_left hI hK0
  have hFm : ∀ n, AEMeasurable (F n) (volume.restrict (Set.Icc (-ℓ) ℓ)) := fun n =>
    ((continuousOn_const.mul (hph n).1).aemeasurable measurableSet_Icc).ennreal_ofReal
  -- the pointwise bound
  have hv8 : ∀ υ ∈ Set.Icc (-ℓ) ℓ, ∀ z : punctSet L, (z : Plane) ∈ rimSet L →
      |branchPot L v₀ υ ζ z - E| ≤ 8 := by
    intro υ hυ z hz
    have hzp := response_rim_mem_rimPlus hz
    have h7 := hv7 z hzp
    have hυ1 : |υ| ≤ 1 := (abs_le.2 ⟨hυ.1, hυ.2⟩).trans hℓ1
    have e : branchPot L v₀ υ ζ z - E = (v₀ z + ζ z - E) + υ := by
      simp only [branchPot, hzp, ite_true]; ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  have hpt : ∀ υ ∈ Set.Icc (-ℓ) ℓ,
      Set.indicator {υ | ‖respRoot L (branchPot L v₀ υ ζ) E
          (rootPot L (branchPot L v₀ υ ζ) E κ b₀ d) a κ N Th‖ ≤ q}
        (fun υ => ENNReal.ofReal (‖respAmp L (branchPot L v₀ υ ζ) E
          (rootPot L (branchPot L v₀ υ ζ) E κ b₀ d) a κ N Th kh‖ ^ 2)) υ ≤
        Filter.liminf (fun n => F n υ) Filter.atTop := by
    intro υ hυ
    by_cases hgq : ‖respRoot L (branchPot L v₀ υ ζ) E
        (rootPot L (branchPot L v₀ υ ζ) E κ b₀ d) a κ N Th‖ ≤ q
    swap
    · rw [Set.indicator_of_notMem (by simpa using hgq)]
      exact zero_le
    rw [Set.indicator_of_mem (by simpa using hgq)]
    by_cases hM : IsUnit (respMat L (branchPot L v₀ υ ζ) E
        (rootPot L (branchPot L v₀ υ ζ) E κ b₀ d) a N Th).det
    swap
    · have : respAmp L (branchPot L v₀ υ ζ) E (rootPot L (branchPot L v₀ υ ζ) E κ b₀ d) a κ N Th
          kh = 0 := by
        simp [respAmp, Matrix.nonsing_inv_apply_not_isUnit _ hM]
      rw [this, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
      exact zero_le
    have hMβu : IsUnit (Mβ υ).det :=
      (response_tau ha.le hβ hThs hTh hM (response_root_small hκ hq hgq)).1
    have hp := response_pointwise (hv8 υ hυ) hN hThs hTh kh ha hκ hq hgq
    -- convergence of the regularization
    have hlim : Filter.Tendsto (fun n => F n υ) Filter.atTop
        (nhds (ENNReal.ofReal (K * g (Mβ υ)⁻¹))) := by
      have h1 : Filter.Tendsto (fun n : ℕ => Xn n υ) Filter.atTop (nhds (Mβ υ)) := by
        have hc : Continuous fun δ : ℝ => Mβ υ - (Complex.I * (δ : ℂ)) • Pr := by fun_prop
        have := (hc.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        rw [Complex.ofReal_zero, mul_zero, zero_smul, sub_zero] at this
        exact this
      have h2 : ContinuousAt Inv.inv (Mβ υ) := by
        apply continuousAt_matrix_inv
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ hMβu.ne_zero
      have h3 := (hgc.tendsto _).comp (h2.tendsto.comp h1)
      have h4 := (ENNReal.continuous_ofReal.tendsto _).comp (h3.const_mul K)
      exact h4
    rw [hlim.liminf_eq]
    exact ENNReal.ofReal_le_ofReal hp
  -- Fatou and the uniform law
  have hFatou : ∫⁻ υ in Set.Icc (-ℓ) ℓ, Set.indicator {υ | ‖respRoot L (branchPot L v₀ υ ζ) E
          (rootPot L (branchPot L v₀ υ ζ) E κ b₀ d) a κ N Th‖ ≤ q}
        (fun υ => ENNReal.ofReal (‖respAmp L (branchPot L v₀ υ ζ) E
          (rootPot L (branchPot L v₀ υ ζ) E κ b₀ d) a κ N Th kh‖ ^ 2)) υ ≤
      ENNReal.ofReal (K * B) := by
    calc _ ≤ ∫⁻ υ in Set.Icc (-ℓ) ℓ, Filter.liminf (fun n => F n υ) Filter.atTop :=
          setLIntegral_mono' measurableSet_Icc hpt
      _ ≤ Filter.liminf (fun n => ∫⁻ υ in Set.Icc (-ℓ) ℓ, F n υ) Filter.atTop :=
          lintegral_liminf_le' hFm
      _ ≤ _ := Filter.liminf_le_of_frequently_le'
          (Filter.Frequently.of_forall fun n => hFint n)
  rw [unifLaw, ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, Real.volume_Icc]
  have h2ℓ : ℓ - -ℓ = 2 * ℓ := by ring
  rw [h2ℓ]
  refine le_trans (mul_le_mul_right hFatou _) ?_
  rw [← ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_div_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hρ := response_extWeight_nonneg Th kh
  have hX0 : 0 ≤ q * (a / κ) * extWeight Th kh := by positivity
  have hcard := response_card_le hL1 hN
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have h4 : 4 * κ / (a + β) ≤ 4 * q := by
    rw [div_le_iff₀ haβ]
    have : κ = β * q := by rw [hβdef]; field_simp
    nlinarith
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have hBle : 652 * B ≤ (L : ℝ) ^ 3 := by
    have h1 : Real.pi * Fintype.card (Unit ⊕ (punctSet L ⊕ ιP)) ≤ 4 * (522 * (L : ℝ) ^ 2) :=
      mul_le_mul hpi hcard (by positivity) (by norm_num)
    have h2 : 2 * ℓ * (4 * κ / (a + β)) ≤ 8 := by
      have h5 : 4 * κ / (a + β) ≤ 4 := h4.trans (by linarith)
      have h6 : 0 ≤ 4 * κ / (a + β) := by positivity
      nlinarith
    have h3 : (1366592 : ℝ) * (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 3 := by
      have : (L : ℝ) ^ 3 = L * L ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [hB]
    nlinarith
  have hP : (L : ℝ) ^ (D₁ + 3) = (L : ℝ) ^ 3 / ℓ := by
    rw [Real.rpow_add hLpos, hℓdef, Real.rpow_neg hLpos.le, div_inv_eq_mul, mul_comm]
    congr 1
    exact_mod_cast Real.rpow_natCast (L : ℝ) 3
  rw [hP, hK]
  calc 1304 * q * (a / κ) * extWeight Th kh * B / (2 * ℓ)
      = q * (a / κ) * extWeight Th kh * (652 * B / ℓ) := by field_simp; ring
    _ ≤ q * (a / κ) * extWeight Th kh * ((L : ℝ) ^ 3 / ℓ) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hBle hℓ.le) hX0
    _ = (L : ℝ) ^ 3 / ℓ * q * (a / κ) * extWeight Th kh := by ring

end Anderson2D.Boundary
