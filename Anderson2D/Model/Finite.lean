module

public import Anderson2D.MainDefs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The finite torus model

The operator of (2.1) [eq:model] on the periodic square `ZMod l × ZMod l`: the hopping
counts the four directed steps with multiplicity, the potential at each site is a centered
Gaussian of variance `1/M`, the potentials are independent, and at every fixed real energy
the shifted matrix is almost surely invertible.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

noncomputable section

namespace Anderson2D

variable {l : ℕ} [NeZero l]

/-- The hopping matrix of (2.1) is Hermitian. -/
theorem hopping_isHermitian : (hopping l).IsHermitian := by
  refine Matrix.IsHermitian.ext fun x y => ?_
  have h₁ : ∀ e : Site l, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site l, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [hopping, Matrix.of_apply, star_add, apply_ite star, star_one, star_zero, h₁, h₂]
  ring

/-- The torus Hamiltonian of (2.1) is Hermitian for every real potential. -/
theorem hamiltonian_isHermitian (M : ℝ) (ω : Site l → ℝ) : (hamiltonian M ω).IsHermitian := by
  refine hopping_isHermitian.add (Matrix.isHermitian_diagonal_of_self_adjoint _ ?_)
  funext x
  simp

/-- On the side-two torus the two steps in each direction coincide: the hopping entry is two
between sites that differ in exactly one coordinate, and zero otherwise. -/
theorem hopping_two_apply (x y : Site 2) :
    hopping 2 x y = if y = x then 0 else if y.1 = x.1 ∨ y.2 = x.2 then 2 else 0 := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp +decide [hopping, Prod.ext_iff] <;> norm_num

/-- The law of the standard Gaussian coordinates is a probability measure. -/
theorem noiseLaw_isProbabilityMeasure : IsProbabilityMeasure (noiseLaw l) := by
  unfold noiseLaw
  infer_instance

/-- The coordinates of the noise are independent. -/
theorem noiseLaw_iIndepFun :
    iIndepFun (fun (x : Site l) (ω : Site l → ℝ) => ω x) (noiseLaw l) :=
  iIndepFun_pi (μ := fun _ : Site l => gaussianReal 0 1) (X := fun _ => id)
    (fun _ => aemeasurable_id)

/-- The potential `ω x / √M` at a site is a centered Gaussian of variance `1/M`, as in (2.1)
with `λ = M^{-1/2}`. -/
theorem noiseLaw_map_potential {M : ℝ} (hM : 0 < M) (x : Site l) :
    (noiseLaw l).map (fun ω => ω x / Real.sqrt M) = gaussianReal 0 (Real.toNNReal M⁻¹) := by
  have he : (noiseLaw l).map (Function.eval x) = gaussianReal 0 1 :=
    (measurePreserving_eval (μ := fun _ : Site l => gaussianReal 0 1) x).map_eq
  have hc : (fun ω : Site l → ℝ => ω x / Real.sqrt M) = (· / Real.sqrt M) ∘ Function.eval x :=
    rfl
  rw [hc, ← Measure.map_map (by fun_prop : Measurable (· / Real.sqrt M))
    (measurable_pi_apply x), he,
    gaussianReal_map_div_const]
  congr 1
  · simp
  · ext
    simp [Real.sq_sqrt hM.le, hM.le, inv_nonneg]

/-- A product of copies of a measure `μ` is absolutely continuous with respect to the product
of copies of `ν` when `μ ≪ ν`, on a finite index type. -/
theorem finite_pi_absolutelyContinuous {ι : Type*} [Fintype ι] {μ ν : Measure ℝ}
    [SigmaFinite μ] [SigmaFinite ν] (h : μ ≪ ν) :
    Measure.pi (fun _ : ι => μ) ≪ Measure.pi (fun _ : ι => ν) := by
  have hfin : ∀ n : ℕ, Measure.pi (fun _ : Fin n => μ) ≪ Measure.pi (fun _ : Fin n => ν) := by
    intro n
    induction n with
    | zero => rw [Measure.pi_of_empty, Measure.pi_of_empty]
    | succ n ih =>
      have hμ := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
      have hν := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm
      rw [← hμ.map_eq, ← hν.map_eq]
      exact (h.prod ih).map (MeasurableEquiv.measurable _)
  have hμ := measurePreserving_piCongrLeft (fun _ : ι => μ) (Fintype.equivFin ι).symm
  have hν := measurePreserving_piCongrLeft (fun _ : ι => ν) (Fintype.equivFin ι).symm
  rw [← hμ.map_eq, ← hν.map_eq]
  exact (hfin _).map (MeasurableEquiv.measurable _)

/-- For a complex square matrix `A` and a nonzero real `c`, the matrix `A + diag(c ω)` is
singular only on a Lebesgue-null set of real vectors `ω`. -/
theorem finite_volume_det_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {c : ℝ} (hc : c ≠ 0) :
    volume {ω : ι → ℝ | (A + Matrix.diagonal fun x => ((c * ω x : ℝ) : ℂ)).det = 0} = 0 := by
  set f : (ι → ℝ) → ℂ := fun ω => (A + Matrix.diagonal fun x => ((c * ω x : ℝ) : ℂ)).det
    with hf_def
  have hf : Continuous f := by
    refine Continuous.matrix_det (continuous_const.add ?_)
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.diagonal_apply]
    split_ifs
    · subst_vars
      exact Complex.continuous_ofReal.comp (continuous_const.mul (continuous_apply _))
    · exact continuous_const
  set Z : Set (ι → ℝ) := {ω | f ω = 0} with hZ_def
  set S : Set ((ι → ℝ) × ℝ) := {p | f (p.1 + fun _ => p.2) = 0} with hS_def
  have hS : MeasurableSet S :=
    (isClosed_eq (hf.comp (continuous_fst.add (continuous_pi fun _ => continuous_snd)))
      continuous_const).measurableSet
  -- each fibre in the shift variable is finite
  have hfibre : ∀ ω : ι → ℝ, (Prod.mk ω ⁻¹' S).Finite := by
    intro ω
    set B : Matrix ι ι ℂ := A + Matrix.diagonal fun x => ((c * ω x : ℝ) : ℂ)
    have hroot : {z : ℂ | B.charpoly.IsRoot z}.Finite :=
      Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic B).ne_zero
    refine (hroot.preimage (f := fun s : ℝ => -((c * s : ℝ) : ℂ)) ?_).subset ?_
    · intro s _ t _ hst
      have : ((c * s : ℝ) : ℂ) = ((c * t : ℝ) : ℂ) := neg_injective hst
      exact mul_left_cancel₀ hc (Complex.ofReal_injective this)
    · intro s hs
      simp only [Set.mem_preimage, hS_def, Set.mem_ofPred_eq, hf_def] at hs
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Polynomial.IsRoot.def,
        Matrix.eval_charpoly]
      have hB : Matrix.scalar ι (-((c * s : ℝ) : ℂ)) - B =
          -(A + Matrix.diagonal fun x => ((c * (ω + fun _ => s : ι → ℝ) x : ℝ) : ℂ)) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [B]
          ring
        · simp [B, hij]
      rw [hB, Matrix.det_neg, hs, mul_zero]
  have hprod1 : (volume.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) S = 0 := by
    simp [Measure.prod_apply hS, Measure.restrict_apply' measurableSet_Icc,
      measure_mono_null Set.inter_subset_left ((hfibre _).measure_zero _)]
  have hprod2 : (volume.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) S = volume Z := by
    rw [Measure.prod_apply_symm hS]
    have : ∀ s : ℝ, volume ((fun ω : ι → ℝ => (ω, s)) ⁻¹' S) = volume Z := fun s =>
      measure_preimage_add_right volume (fun _ => s) Z
    simp [this]
  rw [← hprod2, hprod1]

/-- For a complex square matrix `A` and a nonzero real `c`, the matrix `A + diag(c ω)` is
almost surely invertible when the coordinates of `ω` are independent standard Gaussians. -/
theorem finite_ae_isUnit_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {c : ℝ} (hc : c ≠ 0) :
    ∀ᵐ ω ∂Measure.pi (fun _ : ι => gaussianReal 0 1),
      IsUnit (A + Matrix.diagonal fun x => ((c * ω x : ℝ) : ℂ)).det := by
  have hac : Measure.pi (fun _ : ι => gaussianReal 0 1) ≪ Measure.pi (fun _ : ι => volume) :=
    finite_pi_absolutelyContinuous (gaussianReal_absolutelyContinuous 0 one_ne_zero)
  refine hac.ae_le (ae_iff.2 ?_)
  simpa [isUnit_iff_ne_zero, ← volume_pi] using finite_volume_det_eq_zero A hc

/-- At every fixed real energy the shifted Hamiltonian is almost surely invertible. -/
theorem ae_isUnit_det_pencil {M : ℝ} (hM : 0 < M) (v : ℝ) :
    ∀ᵐ ω ∂noiseLaw l, IsUnit (pencil M v ω).det := by
  have hc : (Real.sqrt M)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hM).ne'
  have heq : ∀ ω : Site l → ℝ, pencil M v ω = (hopping l - (v : ℂ) • 1) +
      Matrix.diagonal fun x => (((Real.sqrt M)⁻¹ * ω x : ℝ) : ℂ) := by
    intro ω
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [pencil, hamiltonian, div_eq_inv_mul]
      ring
    · simp [pencil, hamiltonian, hij]
  simpa only [noiseLaw, heq] using finite_ae_isUnit_det (hopping l - (v : ℂ) • 1) hc

end Anderson2D
