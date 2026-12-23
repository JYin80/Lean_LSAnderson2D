module

public import Anderson2D.MainDefs
public import Anderson2D.Transmission.Params
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# A slope count for eigenvalues near zero, §37.4.3

If the derivative of a differentiable family of real symmetric matrices dominates `μ`, the set
of parameters where the family has an eigenvalue in `(−ε, ε)` has measure at most `2nε/μ`.
-/

@[expose] public section

open Matrix Filter MeasureTheory

noncomputable section

namespace Anderson2D.Transmission.Resonant

section SlopeAux

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Orthogonal diagonalization of a real symmetric matrix, `A = Pᵀ diag(λ) P` with `P`
orthogonal and `λ` the eigenvalues: the change of coordinates in the min–max step of
§37.4.3 [step:Q3]. -/
private theorem slope_decomp {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∃ P : Matrix ι ι ℝ, P * Pᵀ = 1 ∧ Pᵀ * P = 1 ∧
      A = Pᵀ * diagonal hA.eigenvalues * P := by
  refine ⟨((hA.eigenvectorUnitary : Matrix.unitaryGroup ι ℝ) : Matrix ι ι ℝ)ᵀ, ?_, ?_, ?_⟩
  · have := Unitary.coe_star_mul_self (hA.eigenvectorUnitary)
    simpa [Matrix.star_eq_conjTranspose] using this
  · have := Unitary.coe_mul_star_self (hA.eigenvectorUnitary)
    simpa [Matrix.star_eq_conjTranspose] using this
  · conv_lhs => rw [hA.spectral_theorem]
    simp [Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply]

/-- An orthogonal matrix preserves the sum of squares of a vector. -/
private theorem slope_norm {Q : Matrix ι ι ℝ} (hQ : Qᵀ * Q = 1) (x : ι → ℝ) :
    ∑ i, (Q *ᵥ x) i ^ 2 = ∑ i, x i ^ 2 := by
  have h : (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ,
      Matrix.one_mulVec]
  simpa [dotProduct, pow_two] using h

/-- In the coordinates `P u` of `A = Pᵀ diag(d) P`, the quadratic form `u ⬝ A u` is
`∑ dᵢ (P u)ᵢ²` and `‖A u‖²` is `∑ dᵢ² (P u)ᵢ²`. -/
private theorem slope_quad {A P : Matrix ι ι ℝ} (hP1 : P * Pᵀ = 1) (hP2 : Pᵀ * P = 1) (d : ι → ℝ)
    (hA : A = Pᵀ * diagonal d * P) (u : ι → ℝ) :
    ∑ i, (P *ᵥ u) i ^ 2 = ∑ i, u i ^ 2 ∧
    u ⬝ᵥ (A *ᵥ u) = ∑ i, d i * (P *ᵥ u) i ^ 2 ∧
    ∑ i, (A *ᵥ u) i ^ 2 = ∑ i, d i ^ 2 * (P *ᵥ u) i ^ 2 := by
  have hAu : A *ᵥ u = Pᵀ *ᵥ (diagonal d *ᵥ (P *ᵥ u)) := by
    rw [hA, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  refine ⟨slope_norm hP2 u, ?_, ?_⟩
  · rw [hAu, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · rw [hAu]
    have := slope_norm (Q := Pᵀ) (by simpa using hP1) (diagonal d *ᵥ (P *ᵥ u))
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.mulVec_diagonal, mul_pow]

/-- The variational count of §37.4.3 [step:Q3]: if `u ⬝ B u ≥ u ⬝ A u + δ ‖u‖²` for all `u`,
then `B` has at most as many eigenvalues below `t` as `A` has below `t - δ`. -/
private theorem slope_count {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (δ t : ℝ)
    (h : ∀ u : ι → ℝ, u ⬝ᵥ (A *ᵥ u) + δ * ∑ i, u i ^ 2 ≤ u ⬝ᵥ (B *ᵥ u)) :
    (Finset.univ.filter fun i => hB.eigenvalues i < t).card ≤
      (Finset.univ.filter fun i => hA.eigenvalues i < t - δ).card := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  obtain ⟨PA, hA1, hA2, hAe⟩ := slope_decomp hA
  obtain ⟨PB, hB1, hB2, hBe⟩ := slope_decomp hB
  set SA := Finset.univ.filter fun i => hA.eigenvalues i < t - δ with hSA
  set SB := Finset.univ.filter fun i => hB.eigenvalues i < t with hSB
  let M : Matrix SA SB ℝ := fun j i => (PA * PBᵀ) j.val i.val
  have hker : LinearMap.ker M.mulVecLin ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa using hlt
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hc' : M *ᵥ c = 0 := by simpa using hc
  let y : ι → ℝ := fun i => if hi : i ∈ SB then c ⟨i, hi⟩ else 0
  have hyout : ∀ i, i ∉ SB → y i = 0 := fun i hi => by simp [y, hi]
  have hyin : ∀ i : SB, y i.val = c i := fun i => by simp [y, i.property]
  set u : ι → ℝ := PBᵀ *ᵥ y with hu
  have hBy : PB *ᵥ u = y := by
    rw [hu, Matrix.mulVec_mulVec, hB1, Matrix.one_mulVec]
  have hzero : ∀ j ∈ SA, (PA *ᵥ u) j = 0 := by
    intro j hj
    have h1 : (PA *ᵥ u) j = ∑ i : SB, (PA * PBᵀ) j i.val * c i := by
      rw [hu, Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ SB)
        (fun i _ hi => by rw [hyout i hi, mul_zero]), ← Finset.sum_coe_sort SB]
      exact Finset.sum_congr rfl fun i _ => by rw [hyin]
    have h2 := congrFun hc' ⟨j, hj⟩
    simp only [Matrix.mulVec, dotProduct, M, Pi.zero_apply] at h2
    rw [h1]; exact h2
  obtain ⟨hnB, hqB, -⟩ := slope_quad hB1 hB2 _ hBe u
  obtain ⟨hnA, hqA, -⟩ := slope_quad hA1 hA2 _ hAe u
  rw [hBy] at hnB hqB
  have hk : ∃ k : SB, c k ≠ 0 := by
    by_contra hne
    exact hc0 (funext fun k => by_contra fun hk' => hne ⟨k, hk'⟩)
  obtain ⟨k, hk⟩ := hk
  have hlow : u ⬝ᵥ (B *ᵥ u) < t * ∑ i, u i ^ 2 := by
    have hpos : 0 < ∑ i, (t - hB.eigenvalues i) * y i ^ 2 := by
      refine Finset.sum_pos' (fun i _ => ?_) ⟨k.val, Finset.mem_univ _, ?_⟩
      · by_cases hi : i ∈ SB
        · have : hB.eigenvalues i < t := by simpa [hSB] using hi
          exact mul_nonneg (by linarith) (sq_nonneg _)
        · rw [hyout i hi]; simp
      · have : hB.eigenvalues k.val < t := (Finset.mem_filter.mp k.property).2
        have hy : y k.val ≠ 0 := by rw [hyin]; exact hk
        exact mul_pos (by linarith) (by positivity)
    have : ∑ i, (t - hB.eigenvalues i) * y i ^ 2 = t * (∑ i, u i ^ 2) - u ⬝ᵥ (B *ᵥ u) := by
      rw [hqB, ← hnB, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hup : (t - δ) * ∑ i, u i ^ 2 ≤ u ⬝ᵥ (A *ᵥ u) := by
    have hnn : 0 ≤ ∑ j, (hA.eigenvalues j - (t - δ)) * (PA *ᵥ u) j ^ 2 := by
      refine Finset.sum_nonneg fun j _ => ?_
      by_cases hj : j ∈ SA
      · rw [hzero j hj]; simp
      · have : t - δ ≤ hA.eigenvalues j := by simpa [hSA] using hj
        exact mul_nonneg (by linarith) (sq_nonneg _)
    have : ∑ j, (hA.eigenvalues j - (t - δ)) * (PA *ᵥ u) j ^ 2 =
        u ⬝ᵥ (A *ᵥ u) - (t - δ) * ∑ i, u i ^ 2 := by
      rw [hqA, ← hnA, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  have := h u
  linarith

omit [DecidableEq ι] in
/-- Integrating the slope bound `H' ⪰ μ` of §37.4.3 [step:Q3] on `[z, w]`:
`u ⬝ H(w) u ≥ u ⬝ H(z) u + μ (w - z) ‖u‖²`. -/
private theorem slope_form_mono (H H' : ℝ → Matrix ι ι ℝ) (a b μ : ℝ)
    (hder : ∀ z ∈ Set.Icc a b, ∀ i j, HasDerivAt (fun w => H w i j) (H' z i j) z)
    (hpos : ∀ z ∈ Set.Icc a b, ∀ u : ι → ℝ, μ * ∑ i, u i ^ 2 ≤ u ⬝ᵥ (H' z *ᵥ u))
    (u : ι → ℝ) {z w : ℝ} (hz : z ∈ Set.Icc a b) (hw : w ∈ Set.Icc a b) (hzw : z ≤ w) :
    u ⬝ᵥ (H z *ᵥ u) + μ * (w - z) * ∑ i, u i ^ 2 ≤ u ⬝ᵥ (H w *ᵥ u) := by
  set S := ∑ i, u i ^ 2 with hS
  have hd : ∀ x ∈ Set.Icc a b, HasDerivAt (fun x => u ⬝ᵥ (H x *ᵥ u) - μ * S * x)
      (u ⬝ᵥ (H' x *ᵥ u) - μ * S) x := by
    intro x hx
    have h1 : HasDerivAt (fun x => ∑ i, u i * ∑ j, H x i j * u j)
        (∑ i, u i * ∑ j, H' x i j * u j) x :=
      HasDerivAt.fun_sum fun i _ => (HasDerivAt.fun_sum fun j _ =>
        (hder x hx i j).mul_const (u j)).const_mul (u i)
    have h2 : HasDerivAt (fun x : ℝ => μ * S * x) (μ * S) x := by
      simpa using (hasDerivAt_id x).const_mul (μ * S)
    exact h1.sub h2
  have hmono : MonotoneOn (fun x => u ⬝ᵥ (H x *ᵥ u) - μ * S * x) (Set.Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (f' := fun x => u ⬝ᵥ (H' x *ᵥ u) - μ * S) ?_ ?_ ?_
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      have := hpos x (interior_subset hx) u
      linarith
  have := hmono hz hw hzw
  simp only at this
  linarith

/-- If `‖A u‖² < ε² ‖u‖²` for some `u`, then the symmetric matrix `A` has an eigenvalue of
absolute value below `ε`. -/
private theorem slope_eigen {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {ε : ℝ} (hε : 0 < ε)
    (h : ∃ u : ι → ℝ, u ≠ 0 ∧ ∑ i, (A *ᵥ u) i ^ 2 < ε ^ 2 * ∑ i, u i ^ 2) :
    ∃ i, |hA.eigenvalues i| < ε := by
  obtain ⟨u, -, hu⟩ := h
  obtain ⟨P, hP1, hP2, hPe⟩ := slope_decomp hA
  obtain ⟨hn, -, hq⟩ := slope_quad hP1 hP2 _ hPe u
  by_contra hne
  have hle : ∀ i, ε ≤ |hA.eigenvalues i| := fun i => not_lt.mp fun h => hne ⟨i, h⟩
  have : ε ^ 2 * ∑ i, u i ^ 2 ≤ ∑ i, (A *ᵥ u) i ^ 2 := by
    rw [hq, ← hn, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have := pow_le_pow_left₀ hε.le (hle i) 2
    rwa [sq_abs] at this
  linarith

end SlopeAux

/-- The slope count behind §37.4.3: for a differentiable real symmetric family with
`H' ⪰ μ`, the parameters where `H(z)` has an eigenvalue in `(-ε, ε)` have measure at most
`2nε/μ`. -/
theorem slope_measure {ι : Type*} [Fintype ι] [DecidableEq ι] (H H' : ℝ → Matrix ι ι ℝ)
    (a b μ ε : ℝ) (hμ : 0 < μ) (hε : 0 < ε) (hsym : ∀ z, (H z).IsHermitian)
    (hder : ∀ z ∈ Set.Icc a b, ∀ i j, HasDerivAt (fun w => H w i j) (H' z i j) z)
    (hpos : ∀ z ∈ Set.Icc a b, ∀ u : ι → ℝ, μ * ∑ i, u i ^ 2 ≤ u ⬝ᵥ (H' z *ᵥ u)) :
    volume {z ∈ Set.Icc a b | ∃ u : ι → ℝ, u ≠ 0 ∧ ∑ i, (H z *ᵥ u) i ^ 2 < ε ^ 2 * ∑ i, u i ^ 2}
      ≤ ENNReal.ofReal (2 * Fintype.card ι * ε / μ) := by
  classical
  let cHi : ℝ → ℕ := fun z => (Finset.univ.filter fun i => (hsym z).eigenvalues i < ε).card
  let cLo : ℝ → ℕ := fun z => (Finset.univ.filter fun i => (hsym z).eigenvalues i ≤ -ε).card
  let C : ℕ → Set ℝ := fun m => {z ∈ Set.Icc a b | cLo z ≤ m ∧ m < cHi z}
  have hcell : ∀ m, ∀ z ∈ C m, ∀ w ∈ C m, z ≤ w → w - z < 2 * ε / μ := by
    intro m z hz w hw hzw
    by_contra hnot
    have hδ : 2 * ε ≤ μ * (w - z) := by
      rw [not_lt, div_le_iff₀ hμ] at hnot
      linarith
    have hcount := slope_count (hsym z) (hsym w) (μ * (w - z)) ε fun u => by
      have := slope_form_mono H H' a b μ hder hpos u hz.1 hw.1 hzw
      linarith
    have hsub : (Finset.univ.filter fun i => (hsym z).eigenvalues i < ε - μ * (w - z)) ⊆
        (Finset.univ.filter fun i => (hsym z).eigenvalues i ≤ -ε) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      linarith
    have := hcount.trans (Finset.card_le_card hsub)
    have h1 := hz.2.1
    have h2 := hw.2.2
    change cHi w ≤ cLo z at this
    omega
  have hvol : ∀ m, volume (C m) ≤ ENNReal.ofReal (2 * ε / μ) := by
    intro m
    refine (Real.volume_le_diam _).trans (Metric.ediam_le fun x hx y hy => ?_)
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total x y with hxy | hxy
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact (hcell m x hx y hy hxy).le
    · rw [abs_of_nonneg (by linarith)]
      exact (hcell m y hy x hx hxy).le
  have hcover : {z ∈ Set.Icc a b | ∃ u : ι → ℝ, u ≠ 0 ∧
      ∑ i, (H z *ᵥ u) i ^ 2 < ε ^ 2 * ∑ i, u i ^ 2} ⊆ ⋃ m ∈ Finset.range (Fintype.card ι), C m := by
    intro z ⟨hz, hbad⟩
    obtain ⟨i, hi⟩ := slope_eigen (hsym z) hε hbad
    have hlt : cLo z < cHi z := by
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨i, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (abs_lt.mp hi).2
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
          exact (abs_lt.mp hi).1
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        linarith
    have hn : cHi z ≤ Fintype.card ι := by
      refine (Finset.card_filter_le _ _).trans ?_
      simp
    exact Set.mem_biUnion (x := cLo z) (Finset.mem_range.mpr (by omega)) ⟨hz, le_rfl, hlt⟩
  calc volume _ ≤ volume (⋃ m ∈ Finset.range (Fintype.card ι), C m) := measure_mono hcover
    _ ≤ ∑ m ∈ Finset.range (Fintype.card ι), volume (C m) := measure_biUnion_finset_le _ _
    _ ≤ ∑ m ∈ Finset.range (Fintype.card ι), ENNReal.ofReal (2 * ε / μ) :=
        Finset.sum_le_sum fun m _ => hvol m
    _ = ENNReal.ofReal (2 * Fintype.card ι * ε / μ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        ring

end Anderson2D.Transmission.Resonant
