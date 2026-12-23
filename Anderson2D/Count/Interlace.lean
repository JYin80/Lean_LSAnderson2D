module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Rank-one interlacing for eigenvalue counts

For a Hermitian matrix `A` and a real number `s`, the matrix `A + s E_xx` differs from `A` by a
rank-one Hermitian matrix. The number of eigenvalues at most `t`, counted with multiplicity,
changes by at most one, and the number in a closed interval by at most two: the oscillation of
the eigenvalue counts in one Gaussian coordinate used for the random fractions of Section 48.
-/

@[expose] public section

noncomputable section

namespace Anderson2D

variable {n : Type*} [Fintype n] [DecidableEq n]

open Matrix

/-- Quadratic form in eigenvector coordinates: with `U` the eigenvector unitary of a Hermitian
`A` and `y = U* u`, `u* A u - t u* u = ∑ j, (λ_j - t) |y_j| ^ 2`. -/
theorem interlace_quad {A : Matrix n n ℂ} (hA : A.IsHermitian) (u : n → ℂ) (t : ℝ) :
    star u ⬝ᵥ (A *ᵥ u) - (t : ℂ) * (star u ⬝ᵥ u) =
      ((∑ j, (hA.eigenvalues j - t) *
        ‖(star (hA.eigenvectorUnitary : Matrix n n ℂ) *ᵥ u) j‖ ^ 2 : ℝ) : ℂ) := by
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  have hU1 : U * star U = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.prop
  have hU2 : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.prop
  set y := star U *ᵥ u with hy
  have hu : u = U *ᵥ y := by
    rw [hy, mulVec_mulVec, hU1, one_mulVec]
  have hD : star U * A * U = diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
    rw [← hA.conjStarAlgAut_star_eigenvectorUnitary, Unitary.conjStarAlgAut_star_apply]
  have h1 : star u ⬝ᵥ (A *ᵥ u) =
      star y ⬝ᵥ (diagonal (RCLike.ofReal ∘ hA.eigenvalues) *ᵥ y) := by
    rw [← hD]
    conv_lhs => rw [hu]
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, star_eq_conjTranspose]
  have h2 : star u ⬝ᵥ u = star y ⬝ᵥ y := by
    conv_lhs => rw [hu]
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose, hU2,
      one_mulVec]
  rw [h1, h2]
  simp only [dotProduct, mulVec_diagonal, Finset.mul_sum, ← Finset.sum_sub_distrib]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.conj_mul' (y j)]
  simp only [Pi.star_apply, Function.comp_apply, Complex.star_def,
    RCLike.ofReal_eq_complex_ofReal]
  ring

/-- The span of the eigenvectors of a Hermitian `A` whose index satisfies `p`. -/
def interlace_span {A : Matrix n n ℂ} (hA : A.IsHermitian) (p : n → Prop) :
    Submodule ℂ (n → ℂ) :=
  Submodule.span ℂ (Set.range fun j : {j // p j} =>
    (hA.eigenvectorUnitary : Matrix n n ℂ) *ᵥ Pi.single (j : n) 1)

/-- The span of the eigenvectors with index in `p` has dimension `#{j | p j}`. -/
theorem interlace_finrank_span {A : Matrix n n ℂ} (hA : A.IsHermitian) (p : n → Prop)
    [DecidablePred p] :
    Module.finrank ℂ (interlace_span hA p) = (Finset.univ.filter p).card := by
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  have hU2 : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.prop
  have hinj : LinearMap.ker (Matrix.mulVecLin U) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro a b hab
    have h := congrArg (fun v => star U *ᵥ v) hab
    simpa only [Matrix.mulVecLin_apply, mulVec_mulVec, hU2, one_mulVec] using h
  have hli : LinearIndependent ℂ fun j : {j // p j} => U *ᵥ Pi.single (j : n) 1 := by
    have := ((Pi.basisFun ℂ n).linearIndependent.comp (Subtype.val : {j // p j} → n)
      Subtype.val_injective).map' _ hinj
    convert this using 1
    funext j
    simp
  rw [interlace_span, finrank_span_eq_card hli, Fintype.card_subtype]

/-- A vector in the span of the eigenvectors with index in `p` has zero eigenvector coordinate
at every index outside `p`. -/
theorem interlace_coord_eq_zero {A : Matrix n n ℂ} (hA : A.IsHermitian) (p : n → Prop)
    {u : n → ℂ} (hu : u ∈ interlace_span hA p) {k : n} (hk : ¬ p k) :
    (star (hA.eigenvectorUnitary : Matrix n n ℂ) *ᵥ u) k = 0 := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j, rfl⟩ := hv
    rw [mulVec_mulVec, Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.prop, one_mulVec,
      Pi.single_eq_of_ne]
    rintro rfl
    exact hk j.property
  | zero => simp
  | add v w _ _ hv hw => simp [mulVec_add, hv, hw]
  | smul c v _ hv => simp [mulVec_smul, hv]

/-- Dimension count: if two Hermitian matrices agree on the vectors vanishing at `x`, the count
of eigenvalues at most `t` of the first exceeds that of the second by at most one. -/
theorem interlace_card_le_succ {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (x : n) (hAB : ∀ u : n → ℂ, u x = 0 → A *ᵥ u = B *ᵥ u) (t : ℝ) :
    (Finset.univ.filter fun j => hA.eigenvalues j ≤ t).card ≤
      (Finset.univ.filter fun j => hB.eigenvalues j ≤ t).card + 1 := by
  set V := interlace_span hA (fun j => hA.eigenvalues j ≤ t)
  set W := interlace_span hB (fun j => ¬ hB.eigenvalues j ≤ t)
  set K := LinearMap.ker (LinearMap.proj x : (n → ℂ) →ₗ[ℂ] ℂ)
  set UB : Matrix n n ℂ := (hB.eigenvectorUnitary : Matrix n n ℂ) with hUB
  have hUB1 : UB * star UB = 1 := Unitary.mul_star_self_of_mem hB.eigenvectorUnitary.prop
  have hzero : V ⊓ K ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    obtain ⟨⟨huV, huK⟩, huW⟩ := hu
    rw [Submodule.mem_bot]
    have hux : u x = 0 := huK
    have hqA := interlace_quad hA u t
    have hqB := interlace_quad hB u t
    rw [hAB u hux] at hqA
    have heq := Complex.ofReal_injective (hqA.symm.trans hqB)
    have hA_le : ∑ j, (hA.eigenvalues j - t) *
        ‖(star (hA.eigenvectorUnitary : Matrix n n ℂ) *ᵥ u) j‖ ^ 2 ≤ 0 :=
      Finset.sum_nonpos fun j _ => by
        by_cases h : hA.eigenvalues j ≤ t
        · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        · rw [interlace_coord_eq_zero hA _ huV h]
          simp
    have hB_nonneg : ∀ j ∈ Finset.univ, 0 ≤ (hB.eigenvalues j - t) *
        ‖(star UB *ᵥ u) j‖ ^ 2 := fun j _ => by
      by_cases h : hB.eigenvalues j ≤ t
      · rw [interlace_coord_eq_zero hB _ huW (not_not.mpr h)]
        simp
      · exact mul_nonneg (by linarith [not_le.mp h]) (by positivity)
    have hsum0 : ∑ j, (hB.eigenvalues j - t) * ‖(star UB *ᵥ u) j‖ ^ 2 = 0 :=
      le_antisymm (heq ▸ hA_le) (Finset.sum_nonneg hB_nonneg)
    have hz : star UB *ᵥ u = 0 := by
      funext j
      have hj := (Finset.sum_eq_zero_iff_of_nonneg hB_nonneg).mp hsum0 j (Finset.mem_univ j)
      by_cases h : hB.eigenvalues j ≤ t
      · exact interlace_coord_eq_zero hB _ huW (not_not.mpr h)
      · have hpos : 0 < hB.eigenvalues j - t := by linarith [not_le.mp h]
        have h0 := (mul_eq_zero.mp hj).resolve_left hpos.ne'
        simpa using h0
    calc u = UB *ᵥ (star UB *ᵥ u) := by
          rw [mulVec_mulVec, hUB1, one_mulVec]
      _ = 0 := by rw [hz, mulVec_zero]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq V K
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (V ⊓ K) W
  rw [hzero, finrank_bot] at h2
  have h3 := Submodule.finrank_le (V ⊔ K)
  have h4 := Submodule.finrank_le (V ⊓ K ⊔ W)
  have h5 : Module.finrank ℂ (LinearMap.range (LinearMap.proj x : (n → ℂ) →ₗ[ℂ] ℂ)) +
      Module.finrank ℂ K = Module.finrank ℂ (n → ℂ) :=
    LinearMap.finrank_range_add_finrank_ker _
  have h6 := Submodule.finrank_le (LinearMap.range (LinearMap.proj x : (n → ℂ) →ₗ[ℂ] ℂ))
  rw [Module.finrank_self] at h6
  rw [Module.finrank_fintype_fun_eq_card] at h3 h4 h5
  have hV : Module.finrank ℂ V = _ := interlace_finrank_span hA (fun j => hA.eigenvalues j ≤ t)
  have hW : Module.finrank ℂ W = _ :=
    interlace_finrank_span hB (fun j => ¬ hB.eigenvalues j ≤ t)
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun j => hB.eigenvalues j ≤ t)
  rw [Finset.card_univ] at hc
  omega

/-- The rank-one diagonal perturbation `s E_xx` vanishes on the vectors vanishing at `x`. -/
theorem interlace_mulVec_eq {A : Matrix n n ℂ} (x : n) (s : ℝ) (u : n → ℂ) (hu : u x = 0) :
    A *ᵥ u = (A + diagonal (Pi.single x (s : ℂ))) *ᵥ u := by
  have h : diagonal (Pi.single x (s : ℂ)) *ᵥ u = 0 := by
    funext i
    rw [mulVec_diagonal]
    by_cases hi : i = x
    · subst hi
      simp [hu]
    · simp [Pi.single_eq_of_ne hi]
  rw [add_mulVec, h, add_zero]

omit [Fintype n] [DecidableEq n] in
/-- For two real families on a finite index set and a real `a`, there is a level `t₀` such that
a value of either family is below `a` exactly when it is at most `t₀`. -/
theorem interlace_exists_level [Finite n] (f g : n → ℝ) (a : ℝ) :
    ∃ t₀ : ℝ, ∀ j, (f j < a ↔ f j ≤ t₀) ∧ (g j < a ↔ g j ≤ t₀) := by
  have := Fintype.ofFinite n
  set T : Finset ℝ :=
    insert (a - 1) ((Finset.univ.image f ∪ Finset.univ.image g).filter (· < a))
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  have hlt : T.max' hT < a := by
    rw [Finset.max'_lt_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · linarith
    · exact (Finset.mem_filter.mp hr).2
  refine ⟨T.max' hT, fun j => ⟨⟨fun h => T.le_max' _ ?_, fun h => h.trans_lt hlt⟩,
    ⟨fun h => T.le_max' _ ?_, fun h => h.trans_lt hlt⟩⟩⟩
  · simp [T, h]
  · simp [T, h]

/-- The strict level: if two Hermitian matrices agree on the vectors vanishing at `x`, the count
of eigenvalues below `a` of the first exceeds that of the second by at most one. -/
theorem interlace_card_lt_le_succ {A B : Matrix n n ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (x : n) (hAB : ∀ u : n → ℂ, u x = 0 → A *ᵥ u = B *ᵥ u) (a : ℝ) :
    (Finset.univ.filter fun j => hA.eigenvalues j < a).card ≤
      (Finset.univ.filter fun j => hB.eigenvalues j < a).card + 1 := by
  obtain ⟨t₀, ht⟩ := interlace_exists_level hA.eigenvalues hB.eigenvalues a
  rw [Finset.filter_congr fun j _ => (ht j).1, Finset.filter_congr fun j _ => (ht j).2]
  exact interlace_card_le_succ hA hB x hAB t₀

omit [DecidableEq n] in
/-- For `a ≤ b`, the number of values in `[a, b]` is the number at most `b` minus the number
below `a`. -/
theorem interlace_card_Icc_eq (f : n → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ((Finset.univ.filter fun j => f j ∈ Set.Icc a b).card : ℤ) =
      (Finset.univ.filter fun j => f j ≤ b).card -
        (Finset.univ.filter fun j => f j < a).card := by
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun j => f j ≤ b) (fun j => a ≤ f j)
  rw [Finset.filter_filter, Finset.filter_filter] at h
  have e1 : (Finset.univ.filter fun j => f j ≤ b ∧ a ≤ f j) =
      Finset.univ.filter fun j => f j ∈ Set.Icc a b :=
    Finset.filter_congr fun j _ => by rw [Set.mem_Icc, and_comm]
  have e2 : (Finset.univ.filter fun j => f j ≤ b ∧ ¬ a ≤ f j) =
      Finset.univ.filter fun j => f j < a :=
    Finset.filter_congr fun j _ => by
      constructor
      · rintro ⟨-, h⟩
        exact not_le.mp h
      · intro h
        exact ⟨by linarith, not_le.mpr h⟩
  rw [e1, e2] at h
  omega

/-- Counts in a closed interval change by at most two under a rank-one diagonal perturbation. -/
theorem interlace_card_Icc {A : Matrix n n ℂ} (hA : A.IsHermitian) (x : n) (s : ℝ)
    (hB : (A + Matrix.diagonal (Pi.single x (s : ℂ))).IsHermitian) (a b : ℝ) :
    |((Finset.univ.filter fun j => hA.eigenvalues j ∈ Set.Icc a b).card : ℤ) -
      ((Finset.univ.filter fun j => hB.eigenvalues j ∈ Set.Icc a b).card : ℤ)| ≤ 2 := by
  rcases le_or_gt a b with hab | hab
  · rw [interlace_card_Icc_eq hA.eigenvalues hab, interlace_card_Icc_eq hB.eigenvalues hab]
    have h1 := interlace_card_le_succ hA hB x (interlace_mulVec_eq x s) b
    have h2 := interlace_card_le_succ hB hA x
      (fun u hu => (interlace_mulVec_eq x s u hu).symm) b
    have h3 := interlace_card_lt_le_succ hA hB x (interlace_mulVec_eq x s) a
    have h4 := interlace_card_lt_le_succ hB hA x
      (fun u hu => (interlace_mulVec_eq x s u hu).symm) a
    rw [abs_le]
    constructor <;> omega
  · have e : ∀ f : n → ℝ, (Finset.univ.filter fun j => f j ∈ Set.Icc a b) = ∅ := fun f =>
      Finset.filter_false_of_mem fun j _ h => absurd (h.1.trans h.2) (not_le.mpr hab)
    rw [e, e]
    simp

/-- For a Hermitian matrix equal to a real diagonal matrix `diag d`, the multiset of its
eigenvalues is the multiset of the entries of `d`. -/
theorem interlace_eigenvalues_diagonal {A : Matrix n n ℂ} (hA : A.IsHermitian) (d : n → ℝ)
    (hd : A = diagonal fun i => (d i : ℂ)) :
    Multiset.map hA.eigenvalues Finset.univ.val = Multiset.map d Finset.univ.val := by
  subst hd
  apply Multiset.map_injective Complex.ofReal_injective
  have hr := hA.roots_charpoly_eq_eigenvalues
  have hm : Multiset.map (fun i => Polynomial.X - Polynomial.C (d i : ℂ)) Finset.univ.val =
      Multiset.map (fun a => Polynomial.X - Polynomial.C a)
        (Multiset.map (fun i => (d i : ℂ)) Finset.univ.val) := by
    rw [Multiset.map_map]
    rfl
  rw [charpoly_diagonal, Finset.prod_eq_multiset_prod, hm,
    Polynomial.roots_multiset_prod_X_sub_C] at hr
  rw [Multiset.map_map, Multiset.map_map]
  exact hr.symm

omit [DecidableEq n] in
/-- Two real families with the same multiset of values have the same number of indices whose
value satisfies a predicate. -/
theorem interlace_card_filter_congr {f g : n → ℝ}
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val)
    (P : ℝ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun j => P (f j)).card = (Finset.univ.filter fun j => P (g j)).card := by
  have hc := congrArg (Multiset.countP P) h
  rw [Multiset.countP_map, Multiset.countP_map] at hc
  exact hc

end Anderson2D
