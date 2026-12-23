module

public import Anderson2D.Model.Finite
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Almost sure simple spectrum on the torus

A nonzero real polynomial in finitely many independent standard Gaussian coordinates is almost
surely nonzero. Applied to a polynomial whose zero set contains every sample with a repeated
eigenvalue, this gives a simple frame of the torus Hamiltonian of (2.1) [eq:model] for almost
every sample, on every side.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

noncomputable section

namespace Anderson2D

/-! ### Polynomial null sets -/

/-- The zero set of a nonzero real polynomial in `n` variables is Lebesgue-null. -/
theorem simple_volume_eval_eq_zero_fin :
    ∀ (n : ℕ) {p : MvPolynomial (Fin n) ℝ}, p ≠ 0 →
      Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) {x | MvPolynomial.eval x p = 0} = 0
  | 0, p, hp => by
    have hc : p.coeff 0 ≠ 0 := by
      intro h0
      apply hp
      rw [p.eq_C_of_isEmpty, h0, map_zero]
    have hempty : {x : Fin 0 → ℝ | MvPolynomial.eval x p = 0} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [p.eq_C_of_isEmpty, MvPolynomial.eval_C]
      exact hc
    rw [hempty, measure_empty]
  | n + 1, p, hp => by
    set q := MvPolynomial.finSuccEquiv ℝ n p with hq_def
    have hq : q ≠ 0 := by
      intro h0
      apply hp
      have := congrArg (MvPolynomial.finSuccEquiv ℝ n).symm h0
      simpa [hq_def] using this
    set c := q.leadingCoeff
    have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hq
    have ih := simple_volume_eval_eq_zero_fin n hc
    set S : Set (ℝ × (Fin n → ℝ)) :=
      {z | MvPolynomial.eval (Fin.cons z.1 z.2 : Fin (n + 1) → ℝ) p = 0} with hS_def
    have hS : MeasurableSet S := by
      refine (isClosed_eq ?_ continuous_const).measurableSet
      exact (MvPolynomial.continuous_eval p).comp
        (Continuous.finCons (A := fun _ : Fin (n + 1) => ℝ) continuous_fst continuous_snd)
    have hmp := measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0
    have hpre : {x : Fin (n + 1) → ℝ | MvPolynomial.eval x p = 0} =
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 ⁻¹' S := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hS_def]
      congr! 2
      simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
    rw [hpre, hmp.measure_preimage hS.nullMeasurableSet, Measure.prod_apply_symm hS]
    have hae : ∀ᵐ s ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ)),
        MvPolynomial.eval s c ≠ 0 := by
      rw [ae_iff]
      simpa using ih
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hae] with s hs
    have hmap : q.map (MvPolynomial.eval s) ≠ 0 := by
      intro h0
      have := congrArg (fun r : Polynomial ℝ => r.coeff q.natDegree) h0
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
      exact hs this
    refine Set.Finite.measure_zero ((Polynomial.finite_setOfPred_isRoot hmap).subset ?_) _
    intro y hy
    simp only [Set.mem_preimage, hS_def, Set.mem_ofPred_eq] at hy
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def]
    rw [← MvPolynomial.eval_eq_eval_mv_eval']
    exact hy

/-- The zero set of a nonzero real polynomial in finitely many variables is Lebesgue-null. -/
theorem simple_volume_eval_eq_zero {ι : Type*} [Fintype ι] {p : MvPolynomial ι ℝ}
    (hp : p ≠ 0) :
    Measure.pi (fun _ : ι => (volume : Measure ℝ)) {x | MvPolynomial.eval x p = 0} = 0 := by
  set e := Fintype.equivFin ι
  have hmp := measurePreserving_piCongrLeft (fun _ : ι => (volume : Measure ℝ)) e.symm
  have hZ : MeasurableSet {x : ι → ℝ | MvPolynomial.eval x p = 0} :=
    (isClosed_eq (MvPolynomial.continuous_eval p) continuous_const).measurableSet
  rw [← hmp.measure_preimage hZ.nullMeasurableSet]
  have hp' : MvPolynomial.rename e p ≠ 0 := by
    intro h0
    apply hp
    exact MvPolynomial.rename_injective _ e.injective (by simpa using h0)
  convert simple_volume_eval_eq_zero_fin _ hp' using 2
  ext x
  have hx : MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm x = x ∘ e := by
    ext i
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, MvPolynomial.eval_rename, hx]

/-- A nonzero real polynomial does not vanish almost surely under independent standard
Gaussian coordinates. -/
theorem mvPolynomial_ae_eval_ne_zero {ι : Type*} [Fintype ι] {p : MvPolynomial ι ℝ}
    (hp : p ≠ 0) :
    ∀ᵐ ω ∂(Measure.pi fun _ : ι => gaussianReal 0 1), MvPolynomial.eval ω p ≠ 0 := by
  have hac : Measure.pi (fun _ : ι => gaussianReal 0 1) ≪ Measure.pi (fun _ : ι => volume) :=
    finite_pi_absolutelyContinuous (gaussianReal_absolutelyContinuous 0 one_ne_zero)
  refine hac.ae_le (ae_iff.2 ?_)
  simpa using simple_volume_eval_eq_zero hp

/-! ### Simple spectrum of a Hermitian matrix -/

/-- The eigenvectors of a Hermitian matrix are orthonormal for the standard dot product. -/
theorem simple_eigenvector_orthonormal {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (j k : n) :
    ∑ y, star (hH.eigenvectorBasis j y) * hH.eigenvectorBasis k y = if j = k then 1 else 0 := by
  have h := congrFun (congrFun (Unitary.coe_star_mul_self hH.eigenvectorUnitary) j) k
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- A nonzero vector has a nonzero coordinate of maximal modulus. -/
theorem simple_exists_max_coord {n : Type*} [Finite n] {φ : n → ℂ} (hφ : φ ≠ 0) :
    ∃ x₀, φ x₀ ≠ 0 ∧ ∀ y, ‖φ y‖ ≤ ‖φ x₀‖ := by
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hφ
  have : Nonempty n := ⟨y₀⟩
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max fun y => ‖φ y‖
  refine ⟨x₀, fun h => hy₀ ?_, hx₀⟩
  have := hx₀ y₀
  rw [h, norm_zero] at this
  exact norm_eq_zero.1 (le_antisymm this (norm_nonneg _))

/-- Localization at a maximal coordinate: if `(A + diag d) φ = μ φ` and `φ` has a nonzero
coordinate of maximal modulus at `x₀`, then `d x₀` is within the row bound of `A` from `μ`. -/
theorem simple_abs_sub_le_of_max {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {d : n → ℝ} {R : ℝ} (hA : ∀ x, ∑ y, ‖A x y‖ ≤ R)
    {φ : n → ℂ} {μ : ℝ}
    (hφ : (A + Matrix.diagonal fun x => (d x : ℂ)) *ᵥ φ = μ • φ)
    {x₀ : n} (hx₀ : φ x₀ ≠ 0) (hmax : ∀ y, ‖φ y‖ ≤ ‖φ x₀‖) :
    |d x₀ - μ| ≤ R := by
  have h := congrFun hφ x₀
  simp only [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, Pi.smul_apply,
    Complex.real_smul] at h
  have hrow : ((μ : ℂ) - d x₀) * φ x₀ = (A *ᵥ φ) x₀ := by
    rw [sub_mul, ← h]
    ring
  have hpos : 0 < ‖φ x₀‖ := norm_pos_iff.2 hx₀
  have hle : ‖(A *ᵥ φ) x₀‖ ≤ R * ‖φ x₀‖ := by
    calc ‖(A *ᵥ φ) x₀‖ = ‖∑ y, A x₀ y * φ y‖ := rfl
      _ ≤ ∑ y, ‖A x₀ y * φ y‖ := norm_sum_le _ _
      _ ≤ ∑ y, ‖A x₀ y‖ * ‖φ x₀‖ := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hmax y) (norm_nonneg _)
      _ = (∑ y, ‖A x₀ y‖) * ‖φ x₀‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ R * ‖φ x₀‖ := mul_le_mul_of_nonneg_right (hA x₀) hpos.le
  rw [← hrow, norm_mul] at hle
  have habs : ‖((μ : ℂ) - d x₀)‖ = |d x₀ - μ| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  rw [habs] at hle
  exact le_of_mul_le_mul_right hle hpos

/-- If the diagonal entries of `A + diag d` are separated by more than twice the row bound
of `A`, every eigenvalue of this Hermitian matrix is simple. -/
theorem simple_injective_eigenvalues_of_gap {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {d : n → ℝ} {R : ℝ}
    (hH : (A + Matrix.diagonal fun x => (d x : ℂ)).IsHermitian)
    (hA : ∀ x, ∑ y, ‖A x y‖ ≤ R) (hd : ∀ x y, x ≠ y → 2 * R < |d x - d y|) :
    Function.Injective hH.eigenvalues := by
  intro i j hij
  by_contra hne
  set b := hH.eigenvectorBasis
  set μ := hH.eigenvalues i
  have heig : ∀ k, (A + Matrix.diagonal fun x => (d x : ℂ)) *ᵥ ⇑(b k) =
      hH.eigenvalues k • ⇑(b k) := hH.mulVec_eigenvectorBasis
  have hbi : (⇑(b i) : n → ℂ) ≠ 0 := by
    intro h0
    have := simple_eigenvector_orthonormal hH i i
    simp [b, h0] at this
  obtain ⟨x₀, hx₀, hmax₀⟩ := simple_exists_max_coord hbi
  have h₀ := simple_abs_sub_le_of_max hA (heig i) hx₀ hmax₀
  set ψ : n → ℂ := b j x₀ • ⇑(b i) - b i x₀ • ⇑(b j) with hψ_def
  have hψeig : (A + Matrix.diagonal fun x => (d x : ℂ)) *ᵥ ψ = μ • ψ := by
    rw [hψ_def, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, heig, heig, ← hij,
      smul_sub, smul_comm μ (b j x₀), smul_comm μ (b i x₀)]
  have hψ0 : ψ ≠ 0 := by
    intro h0
    have hsum : ∑ y, star (b j y) * ψ y =
        b j x₀ * (∑ y, star (b j y) * b i y) - b i x₀ * (∑ y, star (b j y) * b j y) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [hψ_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [simple_eigenvector_orthonormal hH, simple_eigenvector_orthonormal hH, h0] at hsum
    simp [Ne.symm hne, hx₀] at hsum
  obtain ⟨x₁, hx₁, hmax₁⟩ := simple_exists_max_coord hψ0
  have h₁ := simple_abs_sub_le_of_max hA hψeig hx₁ hmax₁
  have hx₀₁ : x₀ ≠ x₁ := by
    rintro rfl
    apply hx₁
    simp only [hψ_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have := hd x₀ x₁ hx₀₁
  have h2 : |d x₀ - d x₁| ≤ |d x₀ - μ| + |d x₁ - μ| := by
    calc |d x₀ - d x₁| = |(d x₀ - μ) - (d x₁ - μ)| := by ring_nf
      _ ≤ |d x₀ - μ| + |d x₁ - μ| := abs_sub _ _
  linarith

/-- A Hermitian matrix has a simple frame of its eigenvalues as soon as the eigenvalues are
distinct. -/
theorem simple_frame_of_injective {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix n n ℂ).conjTranspose * hH.eigenvectorUnitary = 1 ∧
      H * hH.eigenvectorUnitary =
        hH.eigenvectorUnitary * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) := by
  refine ⟨Unitary.coe_star_mul_self _, ?_⟩
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  set D : Matrix n n ℂ := Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ))
  have hs : H = U * D * star U := hH.spectral_theorem
  calc H * U = U * D * star U * U := by rw [← hs]
    _ = U * D := by
      rw [Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.mul_one]

/-- The separability criterion: the eigenvalues of a Hermitian matrix are distinct exactly
when the resultant of its characteristic polynomial and the derivative is nonzero. -/
theorem simple_resultant_ne_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    H.charpoly.resultant (Polynomial.derivative H.charpoly) (Fintype.card n)
        (Fintype.card n - 1) ≠ 0 ↔ Function.Injective hH.eigenvalues := by
  have h1 : Fintype.card n = H.charpoly.natDegree := (Matrix.charpoly_natDegree_eq_dim H).symm
  have h2 : H.charpoly.natDegree - 1 = (Polynomial.derivative H.charpoly).natDegree :=
    (Polynomial.natDegree_derivative _).symm
  rw [h1, h2, Ne, Polynomial.resultant_eq_zero_iff]
  have hf : H.charpoly ≠ 0 := (Matrix.charpoly_monic H).ne_zero
  simp only [ne_eq, hf, not_false_eq_true, true_or, true_and, not_not]
  rw [← Polynomial.separable_def, hH.charpoly_eq, Polynomial.separable_prod_X_sub_C_iff]
  constructor
  · intro h a b hab
    exact h (by simp [hab])
  · intro h a b hab
    exact h (by simpa using hab)

/-! ### The torus Hamiltonian -/

variable {l : ℕ} [NeZero l]

/-- Each row of the hopping matrix of (2.1) [eq:model] has absolute sum at most four. -/
theorem simple_hopping_row_le (x : Site l) : ∑ y, ‖hopping l x y‖ ≤ 4 := by
  have hite : ∀ (P : Prop) [Decidable P], ‖(if P then (1 : ℂ) else 0)‖ = if P then 1 else 0 :=
    fun P _ => by split_ifs <;> simp
  calc ∑ y, ‖hopping l x y‖ ≤ ∑ y : Site l,
        ((if y = x + (1, 0) then (1 : ℝ) else 0) + (if y = x - (1, 0) then 1 else 0) +
          (if y = x + (0, 1) then 1 else 0) + (if y = x - (0, 1) then 1 else 0)) := by
        refine Finset.sum_le_sum fun y _ => ?_
        simp only [hopping, Matrix.of_apply]
        refine (norm_add_le _ _).trans ?_
        refine add_le_add ((norm_add_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans ?_) ?_)) ?_ <;> simp only [hite] <;> rfl
    _ = 4 := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        norm_num

/-- The torus Hamiltonian of (2.1) [eq:model] with the potentials replaced by the variables of
the polynomial ring `ℝ[ω_x : x ∈ Site l]`. -/
def simple_genericHamiltonian (l : ℕ) [NeZero l] (M : ℝ) :
    Matrix (Site l) (Site l) (MvPolynomial (Site l) ℝ) :=
  Matrix.of fun x y =>
    (if y = x + (1, 0) then 1 else 0) + (if y = x - (1, 0) then 1 else 0) +
    (if y = x + (0, 1) then 1 else 0) + (if y = x - (0, 1) then 1 else 0) +
    (if x = y then MvPolynomial.C (Real.sqrt M)⁻¹ * MvPolynomial.X x else 0)

/-- The resultant of the characteristic polynomial of the generic torus Hamiltonian and its
derivative, a real polynomial in the potentials. -/
def simple_discriminant (l : ℕ) [NeZero l] (M : ℝ) : MvPolynomial (Site l) ℝ :=
  (simple_genericHamiltonian l M).charpoly.resultant
    (Polynomial.derivative (simple_genericHamiltonian l M).charpoly)
    (Fintype.card (Site l)) (Fintype.card (Site l) - 1)

/-- Evaluating the generic torus Hamiltonian at a sample gives the torus Hamiltonian. -/
theorem simple_genericHamiltonian_map (M : ℝ) (ω : Site l → ℝ) :
    (simple_genericHamiltonian l M).map ((algebraMap ℝ ℂ).comp (MvPolynomial.eval ω)) =
      hamiltonian M ω := by
  set φ := (algebraMap ℝ ℂ).comp (MvPolynomial.eval ω)
  ext x y
  simp only [Matrix.map_apply, simple_genericHamiltonian, hamiltonian, hopping, Matrix.of_apply,
    Matrix.add_apply, Matrix.diagonal_apply, map_add, apply_ite (⇑φ), map_one, map_zero]
  by_cases hxy : x = y
  · subst hxy
    simp [φ, div_eq_inv_mul]
  · simp [hxy]

/-- At a sample, the polynomial `simple_discriminant` evaluates to the resultant of the
characteristic polynomial of the torus Hamiltonian and its derivative. -/
theorem simple_discriminant_eval (M : ℝ) (ω : Site l → ℝ) :
    ((MvPolynomial.eval ω (simple_discriminant l M) : ℝ) : ℂ) =
      (hamiltonian M ω).charpoly.resultant (Polynomial.derivative (hamiltonian M ω).charpoly)
        (Fintype.card (Site l)) (Fintype.card (Site l) - 1) := by
  rw [← simple_genericHamiltonian_map, Matrix.charpoly_map, Polynomial.derivative_map,
    Polynomial.resultant_map_map]
  rfl

/-- The polynomial `simple_discriminant` is nonzero at a sample exactly when the torus
Hamiltonian has distinct eigenvalues. -/
theorem simple_discriminant_eval_ne_zero_iff (M : ℝ) (ω : Site l → ℝ) :
    MvPolynomial.eval ω (simple_discriminant l M) ≠ 0 ↔
      Function.Injective (hamiltonian_isHermitian M ω).eigenvalues := by
  rw [← simple_resultant_ne_zero_iff, ← simple_discriminant_eval, Ne, Ne, Complex.ofReal_eq_zero]

/-- A sample with diagonal entries `10 k`, `k = 0, …, l² - 1`, separated by more than twice the
row bound of the hopping. -/
def simple_separatedSample (l : ℕ) [NeZero l] (M : ℝ) : Site l → ℝ :=
  fun x => 10 * Real.sqrt M * ((Fintype.equivFin (Site l) x : ℕ) : ℝ)

/-- At the separated sample the torus Hamiltonian has distinct eigenvalues. -/
theorem simple_separatedSample_injective {M : ℝ} (hM : 0 < M) :
    Function.Injective (hamiltonian_isHermitian M (simple_separatedSample l M)).eigenvalues := by
  have hs : Real.sqrt M ≠ 0 := (Real.sqrt_pos.2 hM).ne'
  set k : Site l → ℝ := fun x => ((Fintype.equivFin (Site l) x : ℕ) : ℝ)
  have hd : ∀ x, simple_separatedSample l M x / Real.sqrt M = 10 * k x := fun x => by
    simp only [simple_separatedSample, k]
    field_simp
  have hH : hamiltonian M (simple_separatedSample l M) =
      hopping l + Matrix.diagonal fun x => ((10 * k x : ℝ) : ℂ) := by
    simp only [hamiltonian, hd]
  have hgap : ∀ x y, x ≠ y → 2 * 4 < |10 * k x - 10 * k y| := by
    intro x y hxy
    have hne : (Fintype.equivFin (Site l) x : ℕ) ≠ Fintype.equivFin (Site l) y := by
      intro h
      exact hxy ((Fintype.equivFin (Site l)).injective (Fin.ext h))
    have h1 : 1 ≤ |k x - k y| := by
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have : k x + 1 ≤ k y := by simp only [k]; exact_mod_cast h
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · have : k y + 1 ≤ k x := by simp only [k]; exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]
        linarith
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    linarith
  have hH' : (hopping l + Matrix.diagonal fun x => ((10 * k x : ℝ) : ℂ)).IsHermitian :=
    hH ▸ hamiltonian_isHermitian M (simple_separatedSample l M)
  have hinj := simple_injective_eigenvalues_of_gap hH' simple_hopping_row_le hgap
  convert hinj using 2

/-- The polynomial `simple_discriminant` is not identically zero. -/
theorem simple_discriminant_ne_zero {M : ℝ} (hM : 0 < M) : simple_discriminant l M ≠ 0 := by
  intro h0
  have h := (simple_discriminant_eval_ne_zero_iff M (simple_separatedSample l M)).2
    (simple_separatedSample_injective hM)
  rw [h0, map_zero] at h
  exact h rfl

/-- For almost every sample the torus Hamiltonian has a simple frame. -/
theorem ae_exists_simpleFrame {l : ℕ} [NeZero l] {M : ℝ} (hM : 0 < M) :
    ∀ᵐ ω ∂noiseLaw l, ∃ (v : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ),
      simpleFrame M ω v U := by
  filter_upwards [(mvPolynomial_ae_eval_ne_zero (simple_discriminant_ne_zero hM) :
    ∀ᵐ ω ∂noiseLaw l, MvPolynomial.eval ω (simple_discriminant l M) ≠ 0)] with ω hω
  have hH := hamiltonian_isHermitian M ω
  exact ⟨hH.eigenvalues, hH.eigenvectorUnitary,
    (simple_discriminant_eval_ne_zero_iff M ω).1 hω, simple_frame_of_injective hH⟩

end Anderson2D
