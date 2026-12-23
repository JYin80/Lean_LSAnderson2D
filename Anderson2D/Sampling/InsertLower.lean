module

public import Anderson2D.Sampling.InsertUpper
public import Anderson2D.Sampling.PathCoeff
public import Anderson2D.Sampling.Density
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Insertion at a marked site: the lower bound, §39.2.4

The law of the potential on `𝒟` on the marked branch with a root displacement, and the lower
bound on the response at the centre on the good boundary event.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Sampling

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary

/-- The marked branch on `𝒟` with root displacement `d`: the marked law at the centre, i.i.d.
`N(0, M⁻¹)` streets elsewhere. -/
def sqMarkedLaw (M D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (d : ℝ) :
    Measure (SqIdx (8 * cellSide M) → ℝ) :=
  ((cellMarked (cellSide M) D₁ D₂ Db cc).prod
    (Measure.pi fun _ : SqIdx (8 * cellSide M) => gaussianReal 0 (Real.toNNReal M⁻¹))).map
      fun p => sqPot (cellSide M) (rootShift (cellSide M) d p.1) p.2

/-! ### The eliminated system on `𝒟`, §39.2.4 [step:SI4] -/

/-- The matrix `A` of §39.2.4 [step:SI4] without the potentials: `Adj - E - iD` on `𝒟` with
the boundary correction `-N_b 𝒯⁻¹ N_bᵀ`, `𝒯 = T + diag(β)`. -/
def insertLower_schur (L : ℕ) (E : ℝ) (D : SqIdx L → ℝ)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (β : LayerIdx (80 * L - 12) → ℝ) : Matrix (SqIdx L) (SqIdx L) ℂ :=
  (sqAdj L).map (fun t : ℝ => (t : ℂ)) + Matrix.diagonal (fun i => -(E : ℂ) - Complex.I * D i) -
    (sqCoupling L).map (fun t : ℝ => (t : ℂ)) *
      (T + Matrix.diagonal fun q => ((β q : ℝ) : ℂ))⁻¹ *
        (sqCoupling L)ᵀ.map (fun t : ℝ => (t : ℂ))

/-- The source `b = -N_b 𝒯⁻¹ k` on `𝒟` of §39.2.4 [step:SI4]. -/
def insertLower_src (L : ℕ) (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (β : LayerIdx (80 * L - 12) → ℝ) (k : LayerIdx (80 * L - 12) → ℂ) : SqIdx L → ℂ :=
  -((sqCoupling L).map (fun t : ℝ => (t : ℂ)) *ᵥ
    ((T + Matrix.diagonal fun q => ((β q : ℝ) : ℂ))⁻¹ *ᵥ k))

/-- The Cramer numerator of `v_o` in §39.2.4 [step:SI4], as a polynomial in the potentials. -/
def insertLower_numer {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (b : ι → ℂ)
    (o : ι) : MvPolynomial ι ℂ :=
  (Matrix.updateCol (A.map MvPolynomial.C + Matrix.diagonal MvPolynomial.X) o
    (fun i => MvPolynomial.C (b i))).det

section Generic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A matrix with `-Im ⟨v, A v⟩ ≥ δ ‖v‖²`, `δ > 0`, is invertible. -/
private theorem insertLower_isUnit {A : Matrix ι ι ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ v : ι → ℂ, δ * vecSq v ≤ -(star v ⬝ᵥ (A *ᵥ v)).im) : IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h1 := h v
  rw [hAv, dotProduct_zero, Complex.zero_im, neg_zero] at h1
  have hnn : 0 ≤ vecSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : vecSq v = 0 := le_antisymm (by nlinarith) hnn
  apply hv
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hs i (Finset.mem_univ _)
  simpa using this

/-- Cramer's rule for one coordinate: `(A⁻¹ b)_i = det(A with column i replaced by b) / det A`. -/
private theorem insertLower_cramer (A : Matrix ι ι ℂ) (b : ι → ℂ) (i : ι) :
    (A⁻¹ *ᵥ b) i = (A.det)⁻¹ * (A.updateCol i b).det := by
  rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply,
    Matrix.cramer_apply, Ring.inverse_eq_inv', smul_eq_mul]

/-- The Cramer numerator evaluated at real potentials. -/
private theorem insertLower_eval_numer (A : Matrix ι ι ℂ) (b : ι → ℂ) (o : ι) (x : ι → ℝ) :
    MvPolynomial.eval (fun i => (x i : ℂ)) (insertLower_numer A b o) =
      (Matrix.updateCol (A + Matrix.diagonal fun i => (x i : ℂ)) o b).det := by
  rw [insertLower_numer, RingHom.map_det]
  congr 1
  ext r c
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply,
    Matrix.add_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

/-- Each potential enters the Cramer numerator to degree at most one, and the potential at the
replaced column not at all: it lies in one diagonal entry, and a permutation term takes one entry
per column. -/
private theorem insertLower_numer_deg (A : Matrix ι ι ℂ) (b : ι → ℂ) (o i : ι) :
    MvPolynomial.degreeOf i (insertLower_numer A b o) ≤ if i = o then 0 else 1 := by
  set N := Matrix.updateCol (A.map MvPolynomial.C + Matrix.diagonal MvPolynomial.X) o
    (fun i => MvPolynomial.C (b i)) with hN
  have hent : ∀ r c, MvPolynomial.degreeOf i (N r c) ≤ if c = i ∧ c ≠ o then 1 else 0 := by
    intro r c
    simp only [hN, Matrix.updateCol_apply, Matrix.add_apply, Matrix.map_apply,
      Matrix.diagonal_apply]
    by_cases hc : c = o
    · rw [ite_eq_left hc, MvPolynomial.degreeOf_C]; exact Nat.zero_le _
    · rw [ite_eq_right hc]
      refine (MvPolynomial.degreeOf_add_le _ _ _).trans ?_
      rw [MvPolynomial.degreeOf_C]
      by_cases hrc : r = c
      · rw [ite_eq_left hrc, MvPolynomial.degreeOf_X]
        subst hrc
        by_cases hi : i = r
        · simp [hi, hc]
        · simp [hi, Ne.symm hi]
      · rw [ite_eq_right hrc, MvPolynomial.degreeOf_zero]; simp
  rw [insertLower_numer, ← hN, Matrix.det_apply']
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun σ _ => ?_)
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  have hε : MvPolynomial.degreeOf i ((Equiv.Perm.sign σ : ℤ) : MvPolynomial ι ℂ) = 0 := by
    rw [← map_intCast (MvPolynomial.C (σ := ι) (R := ℂ)), MvPolynomial.degreeOf_C]
  rw [hε, zero_add]
  refine (MvPolynomial.degreeOf_prod_le _ _ _).trans ?_
  calc ∑ j, MvPolynomial.degreeOf i (N (σ j) j) ≤ ∑ j : ι, if j = i ∧ j ≠ o then 1 else 0 :=
        Finset.sum_le_sum fun j _ => hent _ _
    _ = if i = o then 0 else 1 := by
        by_cases hio : i = o
        · subst hio; simp
        · rw [ite_eq_right hio, Finset.sum_eq_single i]
          · simp [hio]
          · intro j _ hj; simp [hj]
          · simp

/-- The Cramer numerator is multi-affine in the potentials. -/
private theorem insertLower_numer_affine (A : Matrix ι ι ℂ) (b : ι → ℂ) (o : ι) :
    ∀ μ ∈ (insertLower_numer A b o).support, ∀ i, μ i ≤ 1 := by
  intro μ hμ i
  refine (MvPolynomial.monomial_le_degreeOf i hμ).trans ((insertLower_numer_deg A b o i).trans ?_)
  split_ifs <;> simp

/-- On `Option κ` with the replaced column at `none`, the Cramer numerator is a multi-affine
polynomial in the potentials of `κ` alone, with a coefficient at least as large as any given one. -/
private theorem insertLower_numer_drop {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix (Option κ) (Option κ) ℂ) (b : Option κ → ℂ) :
    ∃ P' : MvPolynomial κ ℂ, MvPolynomial.rename some P' = insertLower_numer A b none ∧
      (∀ μ ∈ P'.support, ∀ i, μ i ≤ 1) ∧
      ∀ μ, ∃ μ', ‖(insertLower_numer A b none).coeff μ‖ ≤ ‖P'.coeff μ'‖ := by
  set P := insertLower_numer A b none with hP
  have hvars : (P.vars : Set (Option κ)) ⊆ Set.range some := by
    intro v hv
    rcases v with _ | y
    · exfalso
      have h1 := (MvPolynomial.mem_vars_iff_degreeOf_ne_zero (p := P)).1 hv
      have h2 := insertLower_numer_deg A b none none
      simp only [ite_true, nonpos_iff_eq_zero] at h2
      exact h1 h2
    · exact ⟨y, rfl⟩
  obtain ⟨P', hP'⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range P some
    (Option.some_injective _) hvars
  refine ⟨P', hP', ?_, ?_⟩
  · intro μ hμ i
    have hm : Finsupp.mapDomain some μ ∈ P.support := by
      rw [← hP', MvPolynomial.support_rename_of_injective (Option.some_injective _)]
      exact Finset.mem_image_of_mem _ hμ
    have := insertLower_numer_affine A b none _ hm (some i)
    rwa [Finsupp.mapDomain_apply_of_injective (Option.some_injective _)] at this
  · intro μ
    by_cases h0 : P.coeff μ = 0
    · exact ⟨0, by rw [h0, norm_zero]; exact norm_nonneg _⟩
    · have hμ : μ ∈ P.support := MvPolynomial.mem_support_iff.2 h0
      rw [← hP', MvPolynomial.support_rename_of_injective (Option.some_injective _)] at hμ
      obtain ⟨μ', -, rfl⟩ := Finset.mem_image.1 hμ
      refine ⟨μ', le_of_eq ?_⟩
      rw [← hP', MvPolynomial.coeff_rename_mapDomain _ (Option.some_injective _)]

/-- `multiaffine_gram` on an arbitrary finite index set, in lower-integral form. -/
private theorem insertLower_gram {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℂ)
    (hP : ∀ μ ∈ P.support, ∀ i, μ i ≤ 1) (a : ι → ℝ) (C₁ h : ℝ) (hh : 0 < h)
    (ha : ∀ i, |a i| ≤ C₁) (μ : ι →₀ ℕ) :
    ENNReal.ofReal (h ^ Fintype.card ι * (h ^ 2 / (12 * (1 + C₁ ^ 2 + h ^ 2))) ^ Fintype.card ι *
        ‖P.coeff μ‖ ^ 2) ≤
      ∫⁻ x in Set.pi Set.univ (fun i => Set.Icc (a i - h / 2) (a i + h / 2)),
        ENNReal.ofReal (‖MvPolynomial.eval (fun i => (x i : ℂ)) P‖ ^ 2) := by
  classical
  set m := Fintype.card ι
  set e := Fintype.equivFin ι
  set Q := MvPolynomial.rename e P with hQdef
  have hQ : ∀ ν ∈ Q.support, ∀ j, ν j ≤ 1 := by
    intro ν hν j
    rw [hQdef, MvPolynomial.support_rename_of_injective e.injective] at hν
    obtain ⟨μ', hμ', rfl⟩ := Finset.mem_image.1 hν
    rw [← e.apply_symm_apply j, Finsupp.mapDomain_apply_of_injective e.injective]
    exact hP μ' hμ' _
  have hgram := multiaffine_gram m Q hQ (a ∘ e.symm) C₁ h hh (fun j => ha _)
    (Finsupp.mapDomain e μ)
  rw [hQdef, MvPolynomial.coeff_rename_mapDomain e e.injective] at hgram
  set φ := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e.symm with hφdef
  have hφ : MeasurePreserving φ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) e.symm
  have hφapp : ∀ (y : Fin m → ℝ) (i : ι), φ y i = y (e i) := by
    intro y i
    have := Equiv.piCongrLeft_apply_apply (fun _ : ι => ℝ) e.symm y (e i)
    simp only [Equiv.symm_apply_apply] at this
    rw [hφdef, MeasurableEquiv.coe_piCongrLeft, this]
  have hpre : φ ⁻¹' (Set.pi Set.univ (fun i => Set.Icc (a i - h / 2) (a i + h / 2))) =
      Set.pi Set.univ (fun j => Set.Icc ((a ∘ e.symm) j - h / 2) ((a ∘ e.symm) j + h / 2)) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, hφapp,
      Function.comp_apply]
    constructor
    · intro hy j
      have := hy (e.symm j)
      rwa [e.apply_symm_apply] at this
    · intro hy i
      have := hy (e i)
      rwa [e.symm_apply_apply] at this
  rw [← hφ.setLIntegral_comp_preimage_emb φ.measurableEmbedding, hpre]
  have heval : ∀ y : Fin m → ℝ, MvPolynomial.eval (fun i => ((φ y i : ℝ) : ℂ)) P =
      MvPolynomial.eval (fun j => (y j : ℂ)) Q := by
    intro y
    rw [hQdef, MvPolynomial.eval_rename]
    congr 2
    funext i
    simp [hφapp]
  simp_rw [heval]
  refine (ENNReal.ofReal_le_ofReal hgram).trans ?_
  by_cases hint : Integrable (fun x : Fin m → ℝ => ‖MvPolynomial.eval (fun j => (x j : ℂ)) Q‖ ^ 2)
      (volume.restrict
        (Set.pi Set.univ (fun j => Set.Icc ((a ∘ e.symm) j - h / 2) ((a ∘ e.symm) j + h / 2))))
  · rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x => by positivity)]
  · rw [integral_undef hint, ENNReal.ofReal_zero]
    exact bot_le

end Generic

/-! ### The local system: absorption and the reduction to `𝒟` -/

private theorem insertLower_adj_symm (L : ℕ) : (sqAdj L)ᵀ = sqAdj L := by
  ext i j
  simp only [Matrix.transpose_apply, sqAdj, planeAdj]
  congr 1
  apply propext
  omega

private theorem insertLower_split (L : ℕ) (x : SqIdx L → ℝ) (E : ℝ) (D : SqIdx L → ℝ)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (β : LayerIdx (80 * L - 12) → ℝ) :
    localMat L x E D T β =
      (Matrix.fromBlocks (sqAdj L + Matrix.diagonal fun i => x i - E) (sqCoupling L)
        (sqCoupling L)ᵀ (Matrix.diagonal β)).map (fun t : ℝ => (t : ℂ)) +
      Matrix.fromBlocks (Matrix.diagonal fun i => -(Complex.I * D i)) 0 0 T := by
  ext p q
  rcases p with p | p <;> rcases q with q | q
  · by_cases h : p = q
    · subst h; simp [localMat]; ring
    · simp [localMat, Matrix.diagonal_apply_ne _ h]
  · simp [localMat]
  · simp [localMat]
  · by_cases h : p = q
    · subst h; simp [localMat]; ring
    · simp [localMat, Matrix.diagonal_apply_ne _ h]

private theorem insertLower_herm (L : ℕ) (x : SqIdx L → ℝ) (E : ℝ)
    (β : LayerIdx (80 * L - 12) → ℝ) :
    ((Matrix.fromBlocks (sqAdj L + Matrix.diagonal fun i => x i - E) (sqCoupling L)
        (sqCoupling L)ᵀ (Matrix.diagonal β)).map (fun t : ℝ => (t : ℂ))).IsHermitian := by
  have hA := insertLower_adj_symm L
  ext p q
  rcases p with p | p <;> rcases q with q | q
  · have := congrFun (congrFun hA p) q
    simp only [Matrix.transpose_apply] at this
    by_cases h : p = q
    · subst h; simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, this, Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ (Ne.symm h)]
  · simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply]
  · by_cases h : p = q
    · subst h; simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ (Ne.symm h)]

/-- `Im ⟨ψ, 𝒦⁻¹ψ⟩ = -Σ D |ψ_𝒟|² + Im ⟨ψ_ℬ, T ψ_ℬ⟩` for the local matrix. -/
private theorem insertLower_quad (L : ℕ) (x : SqIdx L → ℝ) (E : ℝ) (D : SqIdx L → ℝ)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (β : LayerIdx (80 * L - 12) → ℝ) (ψ : SqIdx L ⊕ LayerIdx (80 * L - 12) → ℂ) :
    (star ψ ⬝ᵥ (localMat L x E D T β *ᵥ ψ)).im =
      -(∑ a, D a * ‖ψ (Sum.inl a)‖ ^ 2) +
        (star (ψ ∘ Sum.inr) ⬝ᵥ (T *ᵥ (ψ ∘ Sum.inr))).im := by
  have h0 : (star ψ ⬝ᵥ (((Matrix.fromBlocks (sqAdj L + Matrix.diagonal fun i => x i - E)
      (sqCoupling L) (sqCoupling L)ᵀ (Matrix.diagonal β)).map (fun t : ℝ => (t : ℂ))) *ᵥ ψ)).im =
      0 := (insertLower_herm L x E β).im_star_dotProduct_mulVec_self ψ
  rw [insertLower_split, Matrix.add_mulVec, dotProduct_add, Complex.add_im, h0, zero_add]
  rw [Matrix.fromBlocks_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec,
    add_zero, zero_add, Pi.star_apply, Function.comp_apply, Complex.add_im, Complex.im_sum]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mulVec_diagonal, Complex.star_def, mul_comm, mul_assoc, Function.comp_apply,
    Complex.mul_conj']
  simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The local matrix is invertible when `T` absorbs at rate `δ > 0` and the dampings are at
least `δ`. -/
private theorem insertLower_local_unit (L : ℕ) (x : SqIdx L → ℝ) (E : ℝ) (D : SqIdx L → ℝ)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (β : LayerIdx (80 * L - 12) → ℝ) {δ : ℝ} (hδ : 0 < δ) (hT : AbsorbsOn T 1 δ)
    (hD : ∀ a, δ ≤ D a) : IsUnit (localMat L x E D T β).det := by
  refine insertLower_isUnit hδ fun ψ => ?_
  rw [insertLower_quad]
  have h1 := hT (ψ ∘ Sum.inr)
  rw [Matrix.one_mulVec] at h1
  have h2 : δ * ∑ a, ‖ψ (Sum.inl a)‖ ^ 2 ≤ ∑ a, D a * ‖ψ (Sum.inl a)‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hD a) (sq_nonneg _)
  have h3 : vecSq ψ = (∑ a, ‖ψ (Sum.inl a)‖ ^ 2) + vecSq (ψ ∘ Sum.inr) := by
    simp only [vecSq, Fintype.sum_sum_type, Function.comp_apply]
  rw [h3]
  linarith

/-- Elimination of `ℬ` (§39.2.4 [step:SI4]): the solution on `𝒟` solves `(A + diag(x)) v = b`, and
`A + diag(x)` is invertible. -/
private theorem insertLower_reduce (L : ℕ) (x : SqIdx L → ℝ) (E : ℝ) (D : SqIdx L → ℝ)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (β : LayerIdx (80 * L - 12) → ℝ) (k : LayerIdx (80 * L - 12) → ℂ)
    (hT : IsUnit (T + Matrix.diagonal fun q => ((β q : ℝ) : ℂ)).det)
    (hU : IsUnit (localMat L x E D T β).det) :
    IsUnit (insertLower_schur L E D T β + Matrix.diagonal fun i => ((x i : ℝ) : ℂ)).det ∧
    localSol L x E D T β k (Sum.inl none) =
      ((insertLower_schur L E D T β + Matrix.diagonal fun i => ((x i : ℝ) : ℂ))⁻¹ *ᵥ
        insertLower_src L T β k) none := by
  set 𝒯 := T + Matrix.diagonal fun q => ((β q : ℝ) : ℂ) with h𝒯
  set N := (sqCoupling L).map (fun t : ℝ => (t : ℂ)) with hN
  set Nt := (sqCoupling L)ᵀ.map (fun t : ℝ => (t : ℂ)) with hNt
  set AD := (sqAdj L).map (fun t : ℝ => (t : ℂ)) +
    Matrix.diagonal (fun i => ((x i - E : ℝ) : ℂ) - Complex.I * D i) with hAD
  set S := insertLower_schur L E D T β + Matrix.diagonal fun i => ((x i : ℝ) : ℂ) with hSdef
  have hS : S = AD - N * 𝒯⁻¹ * Nt := by
    ext i j
    simp only [hSdef, hAD, insertLower_schur, Matrix.add_apply, Matrix.sub_apply,
      Matrix.diagonal_apply]
    split_ifs <;> push_cast <;> ring
  have hM : localMat L x E D T β = Matrix.fromBlocks AD N Nt 𝒯 := rfl
  let _ := 𝒯.invertibleOfIsUnitDet hT
  have hdet : (localMat L x E D T β).det = 𝒯.det * S.det := by
    rw [hM, Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv, hS]
  have hSU : IsUnit S.det := by
    rw [hdet] at hU; exact isUnit_of_mul_isUnit_right hU
  refine ⟨hSU, ?_⟩
  set b := insertLower_src L T β k with hbdef
  set v := S⁻¹ *ᵥ b with hv
  set w := 𝒯⁻¹ *ᵥ (k - Nt *ᵥ v) with hw
  have hb : b = -(N *ᵥ (𝒯⁻¹ *ᵥ k)) := rfl
  have hSv : S *ᵥ v = b := by
    rw [hv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hSU, Matrix.one_mulVec]
  have h𝒯w : 𝒯 *ᵥ w = k - Nt *ᵥ v := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hT, Matrix.one_mulVec]
  have hNw : N *ᵥ w = N *ᵥ (𝒯⁻¹ *ᵥ k) - (N * 𝒯⁻¹ * Nt) *ᵥ v := by
    rw [hw, Matrix.mulVec_sub, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hADv : AD *ᵥ v = S *ᵥ v + (N * 𝒯⁻¹ * Nt) *ᵥ v := by
    rw [hS, Matrix.sub_mulVec, sub_add_cancel]
  have hMv : localMat L x E D T β *ᵥ Sum.elim v w = Sum.elim (0 : SqIdx L → ℂ) k := by
    rw [hM, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, hADv, hNw, hSv, h𝒯w,
      hb]
    congr 1
    · funext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply]
      ring
    · funext i
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
  have hsol : localSol L x E D T β k = Sum.elim v w := by
    rw [localSol, ← hMv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU, Matrix.one_mulVec]
  rw [hsol]
  rfl

/-! ### The induced path from the centre to the outer layer, §39.2.4 [step:SI4] -/

/-- The induced nearest-neighbour path of §39.2.4 [step:SI4] from the centre to a point `y` of
the outer layer: first along the side of `y`, then normal to it. -/
def insertLower_pathPt (y : Plane) (k : ℕ) : Plane :=
  if y.2.natAbs < y.1.natAbs then
    if k ≤ y.2.natAbs then (0, if 0 ≤ y.2 then (k : ℤ) else -(k : ℤ))
    else (if 0 ≤ y.1 then ((k - y.2.natAbs : ℕ) : ℤ) else -((k - y.2.natAbs : ℕ) : ℤ), y.2)
  else
    if k ≤ y.1.natAbs then (if 0 ≤ y.1 then (k : ℤ) else -(k : ℤ), 0)
    else (y.1, if 0 ≤ y.2 then ((k - y.1.natAbs : ℕ) : ℤ) else -((k - y.1.natAbs : ℕ) : ℤ))

private theorem insertLower_mem_cell (L : ℕ) (x : Plane) : x ∈ cellSet L ↔
    x.1.natAbs ≤ 10 * L ∧ x.2.natAbs ≤ 10 * L ∧ ¬ (x.1.natAbs = 10 * L ∧ x.2.natAbs = 10 * L) := by
  simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

private theorem insertLower_mem_rim (L : ℕ) (x : Plane) : x ∈ rimSet L ↔
    x ∈ cellSet L ∧ max x.1.natAbs x.2.natAbs = 10 * L := by
  simp [rimSet, planeDist]

/-- Consecutive points of the path are neighbours, and no other pair is (the path is induced). -/
private theorem insertLower_path_adj (y : Plane) (k l : ℕ) :
    planeAdj (insertLower_pathPt y k) (insertLower_pathPt y l) ↔ (k + 1 = l ∨ l + 1 = k) := by
  unfold insertLower_pathPt planeAdj
  split_ifs <;> simp only [] <;> omega

private theorem insertLower_path_inj (y : Plane) (k l : ℕ)
    (h : insertLower_pathPt y k = insertLower_pathPt y l) : k = l := by
  unfold insertLower_pathPt at h
  rw [Prod.ext_iff] at h
  split_ifs at h <;> simp only [] at h <;> omega

private theorem insertLower_path_zero (y : Plane) : insertLower_pathPt y 0 = 0 := by
  simp [insertLower_pathPt]

/-- The points of the path lie in the square, off the outer layer except the last one, which is
`y`, and away from the centre except the first. -/
private theorem insertLower_path_geom (L : ℕ) (y : Plane) (hy : y ∈ rimSet L) (k : ℕ)
    (hk : k ≤ y.1.natAbs + y.2.natAbs) :
    insertLower_pathPt y k ∈ cellSet L ∧
      (k < y.1.natAbs + y.2.natAbs → insertLower_pathPt y k ∉ rimSet L) ∧
      (1 ≤ k → insertLower_pathPt y k ≠ 0) ∧
      (k = y.1.natAbs + y.2.natAbs → insertLower_pathPt y k = y) := by
  rw [insertLower_mem_rim, insertLower_mem_cell] at hy
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hy
  rw [insertLower_mem_rim, insertLower_mem_cell]
  unfold insertLower_pathPt
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    split_ifs <;> simp only [Prod.ext_iff, and_true, true_and, ne_eq, Prod.fst_zero,
      Prod.snd_zero, not_and] <;> omega

/-- The path of §39.2.4 [step:SI4] as a sequence of sites of `𝒟`. -/
def insertLower_path (L : ℕ) (y : Plane) (n : ℕ) : Fin (n + 1) → SqIdx L := fun k =>
  if h : insertLower_pathPt y k ∈ punctSet L then some ⟨_, h⟩ else none

private theorem insertLower_sqPlane_inj (L : ℕ) : Function.Injective (sqPlane L) := by
  have hne : ∀ y : punctSet L, (y : Plane) ≠ 0 := fun y h => by
    have := y.property; rw [h] at this; simp [punctSet] at this
  rintro (_ | a) (_ | b) h
  · rfl
  · exact absurd h.symm (hne b)
  · exact absurd h (hne a)
  · exact congrArg some (Subtype.ext h)

private theorem insertLower_sqPlane_path (L : ℕ) (y : Plane) (hy : y ∈ rimSet L) (n : ℕ)
    (hn : n = y.1.natAbs + y.2.natAbs) (k : Fin (n + 1)) :
    sqPlane L (insertLower_path L y n k) = insertLower_pathPt y k := by
  subst hn
  have hk : (k : ℕ) ≤ y.1.natAbs + y.2.natAbs := Nat.lt_succ_iff.mp k.isLt
  obtain ⟨hc, -, hz, -⟩ := insertLower_path_geom L y hy k hk
  unfold insertLower_path
  split_ifs with h
  · rfl
  · by_cases hk0 : (k : ℕ) = 0
    · rw [hk0, insertLower_path_zero]; rfl
    · exact absurd (Finset.mem_erase.2 ⟨hz (Nat.one_le_iff_ne_zero.2 hk0), hc⟩) h

/-- The coupling `N_b` vanishes on the rows of `𝒟` off the outer layer `𝒵`. -/
private theorem insertLower_coupling_zero (L : ℕ) (hL : 1 ≤ L) (i : SqIdx L)
    (hi : sqPlane L i ∉ rimSet L) (q : LayerIdx (80 * L - 12)) : sqCoupling L i q = 0 := by
  rcases i with _ | x
  · rfl
  · simp only [sqCoupling, Option.elim, layerCoupling]
    split_ifs with hadj
    · exfalso
      have hq : layerSite L q ∈ Set.range (layerSite L) := ⟨q, rfl⟩
      rw [(layerSite_spec L hL).2] at hq
      obtain ⟨hq1, -⟩ := hq
      have hx : (x : Plane) ∈ cellSet L := (Finset.mem_erase.1 x.property).2
      apply hi
      change (x : Plane) ∈ rimSet L
      rw [insertLower_mem_rim]
      rw [insertLower_mem_cell] at hx hq1
      unfold planeAdj at hadj
      refine ⟨(insertLower_mem_cell L _).2 hx, ?_⟩
      omega
    · rfl

/-- The off-path coefficient of the Cramer numerator of `v_o` is `±b_j` for a site `j` of the
outer layer `𝒵` (§39.2.4 [step:SI4]), along the induced path to `j`. -/
private theorem insertLower_coeff (L : ℕ) (hL : 1 ≤ L) (E : ℝ) (D : SqIdx L → ℝ)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (β : LayerIdx (80 * L - 12) → ℝ) (k : LayerIdx (80 * L - 12) → ℂ) (y : punctSet L)
    (hy : (y : Plane) ∈ rimSet L) :
    ∃ μ : SqIdx L →₀ ℕ,
      ‖(insertLower_numer (insertLower_schur L E D T β) (insertLower_src L T β k) none).coeff μ‖ =
        ‖insertLower_src L T β k (some y)‖ := by
  set Y : Plane := (y : Plane) with hYdef
  set n := Y.1.natAbs + Y.2.natAbs with hn
  set path := insertLower_path L Y n with hpath
  have hpl : ∀ a, sqPlane L (path a) = insertLower_pathPt Y a :=
    insertLower_sqPlane_path L Y hy n hn
  have hgeom := fun k : Fin (n + 1) => insertLower_path_geom L Y hy k (Nat.lt_succ_iff.mp k.isLt)
  have h0 : path 0 = none := by
    apply insertLower_sqPlane_inj L
    rw [hpl, Fin.val_zero, insertLower_path_zero]; rfl
  have hlast : path (Fin.last n) = some y := by
    apply insertLower_sqPlane_inj L
    rw [hpl, Fin.val_last]
    exact (hgeom (Fin.last n)).2.2.2 (by rw [Fin.val_last, hn])
  have hinj : Function.Injective path := by
    intro a b hab
    have := congrArg (sqPlane L) hab
    rw [hpl, hpl] at this
    exact Fin.ext (insertLower_path_inj Y a b this)
  have hrow : ∀ a : Fin (n + 1), (a : ℕ) < n → ∀ q, sqCoupling L (path a) q = 0 := by
    intro a ha q
    refine insertLower_coupling_zero L hL _ ?_ q
    rw [hpl]
    exact (hgeom a).2.1 ha
  have hadj : ∀ a b : Fin (n + 1), a ≠ b →
      insertLower_schur L E D T β (path a) (path b) =
        if (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a then 1 else 0 := by
    intro a b hab
    have hne : path a ≠ path b := fun h => hab (hinj h)
    have hcorr : ((sqCoupling L).map (fun t : ℝ => (t : ℂ)) *
        (T + Matrix.diagonal fun q => ((β q : ℝ) : ℂ))⁻¹ *
          (sqCoupling L)ᵀ.map (fun t : ℝ => (t : ℂ))) (path a) (path b) = 0 := by
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
      · have : (a : ℕ) < n := lt_of_lt_of_le h (Nat.lt_succ_iff.mp b.isLt)
        refine Finset.sum_eq_zero fun q _ => ?_
        rw [Finset.sum_eq_zero fun p _ => by rw [hrow a this p]; simp, zero_mul]
      · have : (b : ℕ) < n := lt_of_lt_of_le h (Nat.lt_succ_iff.mp a.isLt)
        refine Finset.sum_eq_zero fun q _ => ?_
        rw [hrow b this q]; simp
    simp only [insertLower_schur, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply,
      Matrix.diagonal_apply_ne _ hne, add_zero, hcorr, sub_zero, sqAdj, hpl,
      insertLower_path_adj]
    split_ifs <;> simp
  have hb : ∀ a : Fin (n + 1), (a : ℕ) < n → insertLower_src L T β k (path a) = 0 := by
    intro a ha
    simp only [insertLower_src, Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      hrow a ha, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, neg_zero]
  have := path_cofactor (insertLower_schur L E D T β) (insertLower_src L T β k) n path hinj hadj hb
  rw [h0, hlast] at this
  exact ⟨_, this⟩

/-! ### `ρ ≤ ‖b‖²`, §39.2.4 [step:SI4] -/

/-- Cauchy–Schwarz for a complex bilinear sum. -/
private theorem insertLower_cs {κ : Type*} [Fintype κ] (a b : κ → ℂ) :
    ‖∑ j, a j * b j‖ ^ 2 ≤ (∑ j, ‖a j‖ ^ 2) * ∑ j, ‖b j‖ ^ 2 := by
  have h1 : ‖∑ j, a j * b j‖ ≤ ∑ j, ‖a j‖ * ‖b j‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => norm_mul _ _))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖a j‖) (fun j => ‖b j‖)
  calc ‖∑ j, a j * b j‖ ^ 2 ≤ (∑ j, ‖a j‖ * ‖b j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

private theorem insertLower_real_split {α κ : Type*} [Fintype α] [Fintype κ]
    (S : Matrix α κ ℝ) (c : κ → ℂ) :
    ∑ x, ‖((S.map fun t : ℝ => (t : ℂ)) *ᵥ c) x‖ ^ 2 =
      (∑ x, (S *ᵥ fun j => (c j).re) x ^ 2) + ∑ x, (S *ᵥ fun j => (c j).im) x ^ 2 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : ((S.map fun t : ℝ => (t : ℂ)) *ᵥ c) x =
      (((S *ᵥ fun j => (c j).re) x : ℝ) : ℂ) + (((S *ᵥ fun j => (c j).im) x : ℝ) : ℂ) * I := by
    simp only [mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← Complex.re_add_im (c j)]
    ring
  rw [he, Complex.sq_norm, Complex.normSq_add_mul_I]

private theorem insertLower_vec_split {κ : Type*} [Fintype κ] (c : κ → ℂ) :
    ∑ j, ‖c j‖ ^ 2 = (∑ j, (c j).re ^ 2) + ∑ j, (c j).im ^ 2 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- The lower bound of `N_b` on the retained coordinates, for complex vectors. -/
private theorem insertLower_ret_lower (L : ℕ) (hL : 1 ≤ L) (fr : LayerFrame)
    (c : RetIdx (80 * L - 12) → ℂ) :
    ∑ j, ‖c j‖ ^ 2 ≤ ∑ x, ‖(((retCoupling L fr).map fun t : ℝ => (t : ℂ)) *ᵥ c) x‖ ^ 2 := by
  have hR := (retCoupling_spec L hL fr).2
  rw [insertLower_real_split, insertLower_vec_split]
  have l1 := hR.lower fun j => (c j).re
  have l2 := hR.lower fun j => (c j).im
  linarith

/-- `Bᵀ B = 1` for the retained columns of the adapted basis. -/
private theorem insertLower_basis_gram (fr : LayerFrame) {m : ℕ} :
    (insertUpper_retBasis fr m)ᵀ * insertUpper_retBasis fr m = 1 := by
  have h := (layerBasis_orthogonal (m := m) fr).1
  ext c c'
  have hc := congrFun (congrFun h (Sum.inl c)) (Sum.inl c')
  simp only [insertUpper_retBasis, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.one_apply] at hc ⊢
  rw [← Complex.ofReal_inj] at hc
  push_cast at hc
  rw [hc]
  by_cases hcc : c = c' <;> simp [hcc]

/-- `Π = B Bᵀ`. -/
private theorem insertLower_proj_eq (fr : LayerFrame) {m : ℕ} :
    layerProj (m := m) fr = insertUpper_retBasis fr m * (insertUpper_retBasis fr m)ᵀ := by
  ext p q
  simp [layerProj, insertUpper_retBasis, Matrix.mul_apply]

/-- `N_b = R Bᵀ`: the coupling factors through the retained coordinates. -/
private theorem insertLower_coupling_eq (L : ℕ) (hL : 1 ≤ L) (fr : LayerFrame) (x : punctSet L)
    (q : LayerIdx (80 * L - 12)) :
    layerCoupling L x q =
      ∑ c, retCoupling L fr x c * layerBasis (m := 80 * L - 12) fr q (Sum.inl c) := by
  have hk := congrFun (retCoupling_spec L hL fr).1 x
  have hB := congrFun (congrFun (layerBasis_orthogonal (m := 80 * L - 12) fr).2 q)
  have h1 : layerCoupling L x q = ∑ p, layerCoupling L x p *
      ∑ c : RetIdx (80 * L - 12) ⊕ Fin 4,
        layerBasis (m := 80 * L - 12) fr p c * layerBasis (m := 80 * L - 12) fr q c := by
    rw [Finset.sum_eq_single q]
    · have := hB q
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at this
      rw [this, mul_one]
    · intro p _ hp
      have := hB p
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne (Ne.symm hp)]
        at this
      have h0 : ∑ c : RetIdx (80 * L - 12) ⊕ Fin 4, layerBasis (m := 80 * L - 12) fr p c *
          layerBasis (m := 80 * L - 12) fr q c = 0 := by
        rw [← this]; exact Finset.sum_congr rfl fun c _ => mul_comm _ _
      rw [h0, mul_zero]
    · simp
  rw [h1]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_sum_type]
  have h2 : ∑ ν : Fin 4, ∑ p, layerCoupling L x p * (layerBasis (m := 80 * L - 12) fr p
      (Sum.inr ν) * layerBasis (m := 80 * L - 12) fr q (Sum.inr ν)) = 0 := by
    refine Finset.sum_eq_zero fun ν _ => ?_
    have := congrFun hk ν
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply] at this
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, this, zero_mul]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [retCoupling, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- `N_b = R Bᵀ` as complex matrices on `𝒟`. -/
private theorem insertLower_sqCoupling_eq (L : ℕ) (hL : 1 ≤ L) (fr : LayerFrame) :
    (sqCoupling L).map (fun t : ℝ => (t : ℂ)) =
      (Matrix.of fun i c => i.elim (0 : ℂ) fun x => ((retCoupling L fr x c : ℝ) : ℂ)) *
        (insertUpper_retBasis fr (80 * L - 12))ᵀ := by
  ext i q
  rcases i with _ | x
  · simp [sqCoupling, Matrix.mul_apply]
  · simp only [sqCoupling, Matrix.map_apply, Option.elim, Matrix.mul_apply, Matrix.of_apply,
      Matrix.transpose_apply, insertUpper_retBasis]
    rw [insertLower_coupling_eq L hL fr x q]
    push_cast
    rfl

/-- `‖v‖² = Re ⟨v, v⟩`. -/
private theorem insertLower_vecSq_eq {κ : Type*} [Fintype κ] (v : κ → ℂ) :
    vecSq v = (star v ⬝ᵥ v).re := by
  simp only [vecSq, dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

/-- `‖B c‖ = ‖c‖` for the retained columns of the adapted basis. -/
private theorem insertLower_vecSq_basis (fr : LayerFrame) {m : ℕ} (c : RetIdx m → ℂ) :
    vecSq (insertUpper_retBasis fr m *ᵥ c) = vecSq c := by
  have hstar : star (insertUpper_retBasis fr m *ᵥ c) =
      (insertUpper_retBasis fr m) *ᵥ star c := by
    funext p
    simp only [Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul',
      insertUpper_retBasis, Matrix.of_apply, Complex.star_def, Complex.conj_ofReal]
  rw [insertLower_vecSq_eq, insertLower_vecSq_eq, hstar, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, insertLower_basis_gram, Matrix.one_mulVec]

/-- The quadratic form of a real diagonal matrix is real. -/
private theorem insertLower_dot_diag {κ : Type*} [Fintype κ] [DecidableEq κ] (d : κ → ℝ)
    (x : κ → ℂ) : (star x ⬝ᵥ (Matrix.diagonal (fun p => (d p : ℂ)) *ᵥ x)).im = 0 := by
  simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.im_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Complex.star_def, mul_left_comm, mul_comm ((starRingEnd ℂ) (x p)), Complex.mul_conj]
  simp

/-- `ρ ≤ ‖b‖²` with `b = -N_b 𝒯⁻¹ k`: the weight of the boundary source is at most the square
of the source it induces on `𝒟` (§39.2.4 [step:SI4]). -/
private theorem insertLower_rho_le (L : ℕ) (hL : 1 ≤ L) (fr : LayerFrame)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (β : LayerIdx (80 * L - 12) → ℝ) (k : LayerIdx (80 * L - 12) → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hT : AbsorbsOn T 1 δ) (h𝒯 : IsUnit (T + Matrix.diagonal fun q => ((β q : ℝ) : ℂ)).det) :
    gaussWeight T fr k β ≤ vecSq (insertLower_src L T β k) := by
  set 𝒯 := T + Matrix.diagonal fun q => ((β q : ℝ) : ℂ) with h𝒯def
  set Pj := layerProj (m := 80 * L - 12) fr with hPj
  set B := insertUpper_retBasis fr (80 * L - 12) with hB
  have hdiss : ∀ v, δ * vecSq v ≤ -(star v ⬝ᵥ (𝒯 *ᵥ v)).im := by
    intro v
    have h1 := hT v
    rw [Matrix.one_mulVec] at h1
    rw [h𝒯def, Matrix.add_mulVec, dotProduct_add, Complex.add_im, insertLower_dot_diag]
    linarith
  have hPpos : ∀ v, (star v ⬝ᵥ (Pj *ᵥ v)).im = 0 ∧ 0 ≤ (star v ⬝ᵥ (Pj *ᵥ v)).re := by
    intro v
    have : star v ⬝ᵥ (Pj *ᵥ v) = star (Bᵀ *ᵥ v) ⬝ᵥ (Bᵀ *ᵥ v) := by
      have hstar : star (Bᵀ *ᵥ v) = Bᵀ *ᵥ star v := by
        funext p
        simp only [Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul', hB,
          insertUpper_retBasis, Matrix.transpose_apply, Matrix.of_apply, Complex.star_def,
          Complex.conj_ofReal]
      rw [hstar, hPj, insertLower_proj_eq, ← hB, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
    rw [this]
    have hre := insertLower_vecSq_eq (Bᵀ *ᵥ v)
    refine ⟨?_, ?_⟩
    · simp only [dotProduct, Pi.star_apply, Complex.im_sum]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj]; simp
    · rw [← hre]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  set A := 𝒯 - Complex.I • Pj with hA
  have hAU : IsUnit A.det := by
    refine insertLower_isUnit hδ fun v => ?_
    have h1 := hdiss v
    have h2 := hPpos v
    rw [hA, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_im, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im]
    nlinarith [h2.1, h2.2]
  set u := A⁻¹ *ᵥ k with hu
  set y := Pj *ᵥ u with hy
  set w := 𝒯⁻¹ *ᵥ k with hw
  have hAu : A *ᵥ u = k := by
    rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAU, Matrix.one_mulVec]
  have h𝒯u : 𝒯 *ᵥ u = k + Complex.I • y := by
    rw [← hAu, hA, Matrix.sub_mulVec, Matrix.smul_mulVec, hy]; abel
  have hu_eq : u = w + Complex.I • (𝒯⁻¹ *ᵥ y) := by
    have := congrArg (fun z => 𝒯⁻¹ *ᵥ z) h𝒯u
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h𝒯, Matrix.one_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_smul] at this
    rw [this, hw]
  have hPjPj : Pj * Pj = Pj := by
    rw [hPj, insertLower_proj_eq, ← hB, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ,
      insertLower_basis_gram, Matrix.one_mul]
  have hPjy : Pj *ᵥ y = y := by rw [hy, Matrix.mulVec_mulVec, hPjPj]
  have hPjt : Pjᴴ = Pj := by
    rw [hPj, insertLower_proj_eq, ← hB]
    ext p q
    simp [Matrix.conjTranspose_apply, Matrix.mul_apply, hB, insertUpper_retBasis, mul_comm]
  -- `y = Pj w + i Pj 𝒯⁻¹ y`
  have hyeq : y = Pj *ᵥ w + Complex.I • (Pj *ᵥ (𝒯⁻¹ *ᵥ y)) := by
    conv_lhs => rw [hy, hu_eq]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  have hself : ∀ z : LayerIdx (80 * L - 12) → ℂ, star y ⬝ᵥ (Pj *ᵥ z) = star y ⬝ᵥ z := by
    intro z
    rw [Matrix.dotProduct_mulVec]
    congr 1
    conv_lhs => rw [← hPjt]
    rw [← Matrix.star_mulVec, hPjy]
  have hγ : 0 ≤ (star y ⬝ᵥ (𝒯⁻¹ *ᵥ y)).im := by
    have hgen : ∀ z, 0 ≤ (star (𝒯 *ᵥ z) ⬝ᵥ z).im := by
      intro z
      have h1 := hdiss z
      have hnn : 0 ≤ vecSq z := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hc : (star (𝒯 *ᵥ z) ⬝ᵥ z) = star (star z ⬝ᵥ (𝒯 *ᵥ z)) := by
        simp only [dotProduct, star_sum, Pi.star_apply, star_mul', star_star]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hc]
      simp only [Complex.star_def, Complex.conj_im]
      nlinarith
    have hyz : 𝒯 *ᵥ (𝒯⁻¹ *ᵥ y) = y := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h𝒯, Matrix.one_mulVec]
    have := hgen (𝒯⁻¹ *ᵥ y)
    rwa [hyz] at this
  have hkey : vecSq y ≤ (star y ⬝ᵥ (Pj *ᵥ w)).re := by
    have h1 : star y ⬝ᵥ y = star y ⬝ᵥ (Pj *ᵥ w) +
        Complex.I * (star y ⬝ᵥ (𝒯⁻¹ *ᵥ y)) := by
      have h0 : star y ⬝ᵥ y = star y ⬝ᵥ (Pj *ᵥ w + Complex.I • (Pj *ᵥ (𝒯⁻¹ *ᵥ y))) :=
        congrArg (fun t => star y ⬝ᵥ t) hyeq
      rw [h0, dotProduct_add, dotProduct_smul, smul_eq_mul, hself (𝒯⁻¹ *ᵥ y)]
    rw [insertLower_vecSq_eq, h1, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
    linarith
  have hcs : (star y ⬝ᵥ (Pj *ᵥ w)).re ^ 2 ≤ vecSq y * vecSq (Pj *ᵥ w) := by
    have h1 := insertLower_cs (star y) (Pj *ᵥ w)
    have h2 : |(star y ⬝ᵥ (Pj *ᵥ w)).re| ≤ ‖star y ⬝ᵥ (Pj *ᵥ w)‖ := Complex.abs_re_le_norm _
    have h3 : ∑ j, ‖star y j‖ ^ 2 = vecSq y := by
      simp [vecSq, Pi.star_apply]
    rw [h3] at h1
    calc (star y ⬝ᵥ (Pj *ᵥ w)).re ^ 2 = |(star y ⬝ᵥ (Pj *ᵥ w)).re| ^ 2 := (sq_abs _).symm
      _ ≤ ‖star y ⬝ᵥ (Pj *ᵥ w)‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      _ ≤ _ := h1
  have hy_le : vecSq y ≤ vecSq (Pj *ᵥ w) := by
    have hnn : 0 ≤ vecSq y := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn' : 0 ≤ vecSq (Pj *ᵥ w) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rcases hnn.lt_or_eq with hpos | h0
    · have : vecSq y ^ 2 ≤ vecSq y * vecSq (Pj *ᵥ w) :=
        (pow_le_pow_left₀ hnn hkey 2).trans hcs
      nlinarith
    · rw [← h0]; exact hnn'
  have hPjw : vecSq (Pj *ᵥ w) ≤ vecSq (insertLower_src L T β k) := by
    have e1 : Pj *ᵥ w = B *ᵥ (Bᵀ *ᵥ w) := by
      rw [hPj, insertLower_proj_eq, ← hB, ← Matrix.mulVec_mulVec]
    have e2 : vecSq (insertLower_src L T β k) =
        ∑ x : punctSet L, ‖(((retCoupling L fr).map fun t : ℝ => (t : ℂ)) *ᵥ (Bᵀ *ᵥ w)) x‖ ^ 2 := by
      have : insertLower_src L T β k = -((sqCoupling L).map (fun t : ℝ => (t : ℂ)) *ᵥ w) := rfl
      rw [this, insertLower_sqCoupling_eq L hL fr, ← Matrix.mulVec_mulVec, ← hB]
      simp only [vecSq, Pi.neg_apply, norm_neg, Fintype.sum_option]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Option.elim, zero_mul,
        Finset.sum_const_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add, Matrix.map_apply]
    rw [e1, insertLower_vecSq_basis, e2]
    exact insertLower_ret_lower L hL fr _
  calc gaussWeight T fr k β = vecSq y := rfl
    _ ≤ _ := hy_le.trans hPjw

/-! ### The determinant on the support, §39.2.4 [step:SI4] -/

/-- Hadamard-free bound `|det A| ≤ n! Bⁿ` for entries of modulus at most `B`. -/
private theorem insertLower_det_le {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (B : ℝ) (h : ∀ i j, ‖A i j‖ ≤ B) :
    ‖A.det‖ ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  have := Matrix.det_le (abv := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)) h
  simpa [nsmul_eq_mul] using this

/-- The coupling entries have modulus at most one. -/
private theorem insertLower_coupling_norm (L : ℕ) (i : SqIdx L) (q : LayerIdx (80 * L - 12)) :
    ‖((sqCoupling L i q : ℝ) : ℂ)‖ ≤ 1 := by
  rcases i with _ | x
  · simp [sqCoupling]
  · simp only [sqCoupling, Option.elim, layerCoupling]
    split_ifs <;> simp

/-- The boundary correction `N_b 𝒯⁻¹ N_bᵀ` has entries of modulus at most `|ℬ| t` when
`‖Π 𝒯⁻¹ Π‖ ≤ t`. -/
private theorem insertLower_corr_le (L : ℕ) (hL : 1 ≤ L) (fr : LayerFrame)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (β : LayerIdx (80 * L - 12) → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hres : resOpLe (layerProj fr * (T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ)))⁻¹ *
        layerProj fr) t) (i j : SqIdx L) :
    ‖((sqCoupling L).map (fun t : ℝ => (t : ℂ)) *
      (T + Matrix.diagonal fun q => ((β q : ℝ) : ℂ))⁻¹ *
        (sqCoupling L)ᵀ.map (fun t : ℝ => (t : ℂ))) i j‖ ≤
      Fintype.card (LayerIdx (80 * L - 12)) * t := by
  set 𝒯 := T + Matrix.diagonal fun q => ((β q : ℝ) : ℂ)
  set N := (sqCoupling L).map (fun t : ℝ => (t : ℂ)) with hN
  set B := insertUpper_retBasis fr (80 * L - 12) with hB
  set R := Matrix.of fun (i : SqIdx L) c => i.elim (0 : ℂ) fun x => ((retCoupling L fr x c : ℝ) : ℂ)
  have hNR : N = R * Bᵀ := insertLower_sqCoupling_eq L hL fr
  have hNt : (sqCoupling L)ᵀ.map (fun t : ℝ => (t : ℂ)) = Nᵀ := by
    rw [hN, Matrix.transpose_map]
  have hP : layerProj (m := 80 * L - 12) fr = B * Bᵀ := insertLower_proj_eq fr
  set Pj := layerProj (m := 80 * L - 12) fr with hPj
  have hNP : N * Pj = N := by
    rw [hP, hNR, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ, insertLower_basis_gram, Matrix.one_mul]
  have hPN : Pj * Nᵀ = Nᵀ := by
    rw [hP, hNR, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Bᵀ, insertLower_basis_gram, Matrix.one_mul]
  have heq : N * 𝒯⁻¹ * Nᵀ = N * (Pj * 𝒯⁻¹ * Pj) * Nᵀ := by
    calc N * 𝒯⁻¹ * Nᵀ = (N * Pj) * 𝒯⁻¹ * (Pj * Nᵀ) := by rw [hNP, hPN]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hNt, heq]
  set X := Pj * 𝒯⁻¹ * Pj
  set c : LayerIdx (80 * L - 12) → ℂ := fun q => Nᵀ q j
  have hent : (N * X * Nᵀ) i j = ∑ p, N i p * (X *ᵥ c) p := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, c, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
  rw [hent]
  have hcard : ∀ a : SqIdx L, ∑ p, ‖N a p‖ ^ 2 ≤ Fintype.card (LayerIdx (80 * L - 12)) := by
    intro a
    calc ∑ p, ‖N a p‖ ^ 2 ≤ ∑ _p : LayerIdx (80 * L - 12), (1 : ℝ) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have := insertLower_coupling_norm L a p
          simp only [hN, Matrix.map_apply]
          nlinarith [norm_nonneg ((sqCoupling L a p : ℝ) : ℂ)]
      _ = _ := by simp
  have h1 := insertLower_cs (fun p => N i p) (X *ᵥ c)
  have h2 := hres c
  have h3 : ∑ q, ‖c q‖ ^ 2 ≤ Fintype.card (LayerIdx (80 * L - 12)) := hcard j
  have hn : (0 : ℝ) ≤ Fintype.card (LayerIdx (80 * L - 12)) := Nat.cast_nonneg _
  have h4 : ‖∑ p, N i p * (X *ᵥ c) p‖ ^ 2 ≤
      (Fintype.card (LayerIdx (80 * L - 12)) * t) ^ 2 := by
    calc _ ≤ (∑ p, ‖N i p‖ ^ 2) * ∑ p, ‖(X *ᵥ c) p‖ ^ 2 := h1
      _ ≤ Fintype.card (LayerIdx (80 * L - 12)) *
          (t ^ 2 * Fintype.card (LayerIdx (80 * L - 12))) := by
          refine mul_le_mul (hcard i) (h2.trans ?_) (Finset.sum_nonneg fun _ _ => sq_nonneg _) hn
          exact mul_le_mul_of_nonneg_left h3 (sq_nonneg t)
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hn ht) two_ne_zero).1 h4

/-- The entries of `A + diag(x)` on the box `|x| ≤ 7` have modulus at most
`15 + |ℬ| t`. -/
private theorem insertLower_entry_le (L : ℕ) (hL : 1 ≤ L) (fr : LayerFrame) (E : ℝ)
    (hE : |E| ≤ 4) (D : SqIdx L → ℝ) (hD : ∀ i, 0 ≤ D i ∧ D i ≤ 3)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (β : LayerIdx (80 * L - 12) → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hres : resOpLe (layerProj fr * (T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ)))⁻¹ *
        layerProj fr) t) (x : SqIdx L → ℝ) (hx : ∀ i, |x i| ≤ 7) (i j : SqIdx L) :
    ‖(insertLower_schur L E D T β + Matrix.diagonal fun i => ((x i : ℝ) : ℂ)) i j‖ ≤
      15 + Fintype.card (LayerIdx (80 * L - 12)) * t := by
  have hc := insertLower_corr_le L hL fr T β ht hres i j
  have hadj : ‖(((sqAdj L i j : ℝ)) : ℂ)‖ ≤ 1 := by
    simp only [sqAdj]; split_ifs <;> simp
  simp only [insertLower_schur, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    have hd : ‖-(E : ℂ) - Complex.I * (D i : ℂ)‖ ≤ 7 := by
      calc _ ≤ ‖(E : ℂ)‖ + ‖Complex.I * (D i : ℂ)‖ := by
            rw [sub_eq_add_neg, ← neg_add]; rw [norm_neg]; exact norm_add_le _ _
        _ ≤ 4 + 3 := by
            rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hD i).1]
            linarith [(hD i).2]
        _ = 7 := by norm_num
    have hxi : ‖((x i : ℝ) : ℂ)‖ ≤ 7 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx i
    calc _ ≤ ‖((sqAdj L i i : ℝ) : ℂ) + (-(E : ℂ) - Complex.I * (D i : ℂ))‖ +
          ‖((sqCoupling L).map (fun t : ℝ => (t : ℂ)) *
            (T + Matrix.diagonal fun q => ((β q : ℝ) : ℂ))⁻¹ *
              (sqCoupling L)ᵀ.map (fun t : ℝ => (t : ℂ))) i i‖ + ‖((x i : ℝ) : ℂ)‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          exact norm_sub_le _ _
      _ ≤ (1 + 7) + Fintype.card (LayerIdx (80 * L - 12)) * t + 7 := by
          gcongr
          exact (norm_add_le _ _).trans (add_le_add hadj hd)
      _ = _ := by ring
  · simp only [hij, ite_false, add_zero]
    calc _ ≤ ‖((sqAdj L i j : ℝ) : ℂ)‖ + ‖((sqCoupling L).map (fun t : ℝ => (t : ℂ)) *
            (T + Matrix.diagonal fun q => ((β q : ℝ) : ℂ))⁻¹ *
              (sqCoupling L)ᵀ.map (fun t : ℝ => (t : ℂ))) i j‖ := norm_sub_le _ _
      _ ≤ 1 + Fintype.card (LayerIdx (80 * L - 12)) * t := add_le_add hadj hc
      _ ≤ _ := by linarith

/-- The pointwise lower bound: where `|det(A + diag(x))| ≤ K`, `|v_o|² ≥ |P_o(x)|² / K²`, with the
Cramer numerator `P_o` written in the potentials off the centre. -/
private theorem insertLower_pointwise (L : ℕ) (x : SqIdx L → ℝ) (E : ℝ) (D : SqIdx L → ℝ)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (β : LayerIdx (80 * L - 12) → ℝ) (k : LayerIdx (80 * L - 12) → ℂ)
    (P' : MvPolynomial (punctSet L) ℂ)
    (hP' : MvPolynomial.rename some P' =
      insertLower_numer (insertLower_schur L E D T β) (insertLower_src L T β k) none)
    (hT : IsUnit (T + Matrix.diagonal fun q => ((β q : ℝ) : ℂ)).det)
    (hU : IsUnit (localMat L x E D T β).det) {K : ℝ}
    (hK : ‖(insertLower_schur L E D T β + Matrix.diagonal fun i => ((x i : ℝ) : ℂ)).det‖ ≤ K) :
    ‖MvPolynomial.eval (fun y => ((x (some y) : ℝ) : ℂ)) P'‖ ^ 2 / K ^ 2 ≤
      ‖localSol L x E D T β k (Sum.inl none)‖ ^ 2 := by
  obtain ⟨hSU, hsol⟩ := insertLower_reduce L x E D T β k hT hU
  rw [hsol, insertLower_cramer, ← insertLower_eval_numer, ← hP', MvPolynomial.eval_rename]
  set S := insertLower_schur L E D T β + Matrix.diagonal fun i => ((x i : ℝ) : ℂ)
  have hpos : 0 < ‖S.det‖ := norm_pos_iff.2 (isUnit_iff_ne_zero.1 hSU)
  rw [norm_mul, norm_inv, mul_pow, inv_pow, div_eq_mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact inv_anti₀ (pow_pos hpos 2) (pow_le_pow_left₀ hpos.le hK 2)

/-! ### Lower bounds for laws by multiples of Lebesgue measure -/

/-- A mixture of images dominates the mass of the mixing set times a common lower bound of the
images. -/
private theorem insertLower_mix {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace Y] (ρ : Measure Θ) (ν : Measure X) [SFinite ν] (F : Θ × X → Y)
    (hF : Measurable F) {S : Set Θ} (hS : MeasurableSet S) (lam : Measure Y)
    (h : ∀ θ ∈ S, lam ≤ ν.map (fun x => F (θ, x))) : ρ S • lam ≤ (ρ.prod ν).map F := by
  rw [Measure.le_iff]
  intro A hA
  rw [Measure.map_apply hF hA, Measure.prod_apply (hF hA), smul_apply,
    smul_eq_mul, mul_comm, ← lintegral_indicator_const hS]
  refine lintegral_mono fun θ => ?_
  by_cases hθ : θ ∈ S
  · rw [Set.indicator_of_mem hθ]
    have := (Measure.le_iff.1 (h θ hθ)) A hA
    exact this.trans_eq (Measure.map_apply (hF.comp measurable_prodMk_left) hA)
  · rw [Set.indicator_of_notMem hθ]; exact bot_le

/-- Products of one-dimensional laws with real densities have the product density. -/
private theorem insertLower_pi_withDensity {ι : Type*} [Fintype ι] (g : ι → ℝ → ℝ)
    (hg0 : ∀ i x, 0 ≤ g i x) (hgi : ∀ i, Integrable (g i)) :
    Measure.pi (fun i => volume.withDensity fun x => ENNReal.ofReal (g i x)) =
      volume.withDensity fun z : ι → ℝ => ENNReal.ofReal (∏ i, g i (z i)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hpi : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have key : (Set.univ.pi s).indicator
      (fun z : ι → ℝ => ENNReal.ofReal (∏ i, g i (z i))) =
      fun z => ENNReal.ofReal (∏ i, (s i).indicator (g i) (z i)) := by
    funext z
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hz i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hz]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hz
      obtain ⟨i, hi⟩ := hz
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _),
        ENNReal.ofReal_zero]
  have hint : ∀ i, Integrable ((s i).indicator (g i)) := fun i => (hgi i).indicator (hs i)
  have hnn : ∀ i x, 0 ≤ (s i).indicator (g i) x :=
    fun i x => Set.indicator_nonneg (fun y _ => hg0 i y) x
  rw [withDensity_apply _ hpi, ← lintegral_indicator hpi, key,
    ← ofReal_integral_eq_lintegral_ofReal
      (show Integrable _ (volume : Measure (ι → ℝ)) from Integrable.fintype_prod hint)
      (Filter.Eventually.of_forall fun z => Finset.prod_nonneg fun i _ => hnn i (z i)),
    integral_fintype_prod_volume_eq_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (hnn i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i),
    ofReal_integral_eq_lintegral_ofReal (hint i) (Filter.Eventually.of_forall (hnn i))]
  congr 1
  funext x
  by_cases hx : x ∈ s i
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

/-- A density at least `c` on a set dominates `c` times Lebesgue measure on the set. -/
private theorem insertLower_withDensity_low {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ≥0∞) {T : Set α} (hT : MeasurableSet T) (c : ℝ≥0∞) (hc : ∀ z ∈ T, c ≤ f z) :
    c • μ.restrict T ≤ μ.withDensity f := by
  rw [← withDensity_const, ← withDensity_indicator hT]
  refine withDensity_mono (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ T
  · rw [Set.indicator_of_mem hz]; exact hc z hz
  · rw [Set.indicator_of_notMem hz]; exact bot_le

/-- A product of laws with densities at least `c i` on `S i` dominates `∏ c i` times Lebesgue
measure on the box. -/
private theorem insertLower_pi_low {ι : Type*} [Fintype ι] (g : ι → ℝ → ℝ)
    (hg0 : ∀ i x, 0 ≤ g i x) (hgi : ∀ i, Integrable (g i)) (S : ι → Set ℝ)
    (hS : ∀ i, MeasurableSet (S i)) (c : ι → ℝ) (hc0 : ∀ i, 0 ≤ c i)
    (hc : ∀ i, ∀ t ∈ S i, c i ≤ g i t) :
    ENNReal.ofReal (∏ i, c i) • volume.restrict (Set.univ.pi S) ≤
      Measure.pi (fun i => volume.withDensity fun x => ENNReal.ofReal (g i x)) := by
  rw [insertLower_pi_withDensity g hg0 hgi]
  refine insertLower_withDensity_low _ _ (MeasurableSet.univ_pi hS) _ fun z hz => ?_
  refine ENNReal.ofReal_le_ofReal (Finset.prod_le_prod₀ (fun i _ => hc0 i) fun i _ => ?_)
  exact hc i (z i) (hz i (Set.mem_univ i))

/-- Scaling preserves the order of measures. -/
private theorem insertLower_smul_mono {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (h : μ ≤ ν) (c : ℝ≥0∞) : c • μ ≤ c • ν := by
  rw [Measure.le_iff]
  intro A hA
  simp only [smul_apply, smul_eq_mul]
  exact mul_le_mul_right (Measure.le_iff.1 h A hA) _

/-- If `f_* μ = c • vol` and `f⁻¹ Q ⊆ B`, then `f_*(μ|_B) ≥ c • vol|_Q`. -/
private theorem insertLower_map_low {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (vol : Measure β) {f : α → β} (hf : Measurable f) (c : ℝ≥0∞)
    (hmap : μ.map f = c • vol) {B : Set α} {Q : Set β} (hQ : MeasurableSet Q)
    (hsub : f ⁻¹' Q ⊆ B) : c • vol.restrict Q ≤ (μ.restrict B).map f := by
  calc c • vol.restrict Q = (μ.map f).restrict Q := by rw [hmap, Measure.restrict_smul]
    _ = (μ.restrict (f ⁻¹' Q)).map f := Measure.restrict_map hf hQ
    _ ≤ (μ.restrict B).map f := Measure.map_mono (Measure.restrict_mono hsub le_rfl) hf

/-- Product of two scaled restricted Lebesgue measures. -/
private theorem insertLower_prod_low {α β : Type*} [MeasureSpace α] [MeasureSpace β]
    [SigmaFinite (volume : Measure α)] [SigmaFinite (volume : Measure β)]
    {μ : Measure α} {ν : Measure β} [SFinite ν] (c₁ c₂ : ℝ≥0∞) (S₁ : Set α) (S₂ : Set β)
    (h₁ : c₁ • volume.restrict S₁ ≤ μ) (h₂ : c₂ • volume.restrict S₂ ≤ ν) :
    (c₁ * c₂) • (volume : Measure (α × β)).restrict (S₁ ×ˢ S₂) ≤ μ.prod ν := by
  calc (c₁ * c₂) • (volume : Measure (α × β)).restrict (S₁ ×ˢ S₂)
      = (c₁ • volume.restrict S₁).prod (c₂ • volume.restrict S₂) := by
        rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_restrict,
          ← Measure.volume_eq_prod, smul_smul]
    _ ≤ μ.prod ν := Measure.prod_mono h₁ h₂

/-- The marginal of a product of probability laws on a set of coordinates. -/
private theorem insertLower_pi_restrict {ι : Type*} [Fintype ι] (p : ι → Prop)
    [DecidablePred p] (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.pi μ).map (fun g (i : {i // p i}) => g i) =
      Measure.pi (fun i : {i // p i} => μ i) := by
  classical
  set e := Equiv.sumCompl p
  have h1 := measurePreserving_piCongrLeft μ e
  have h2 := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : {i // p i} ⊕ {i // ¬ p i} => ℝ)
    (fun i' => μ (e i'))
  rw [← h1.map_eq, ← h2.map_eq, Measure.map_map, Measure.map_map]
  · have hc : ((fun g (i : {i // p i}) => g i) ∘ ⇑(MeasurableEquiv.piCongrLeft (fun _ => ℝ) e) ∘
        ⇑(MeasurableEquiv.sumPiEquivProdPi fun _ : {i // p i} ⊕ {i // ¬ p i} => ℝ).symm) =
        Prod.fst := by
      funext q
      funext i
      have := Equiv.piCongrLeft_apply_apply (fun _ : ι => ℝ) e
        ((MeasurableEquiv.sumPiEquivProdPi fun _ : {i // p i} ⊕ {i // ¬ p i} => ℝ).symm q)
        (Sum.inl i)
      simp only [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft]
      rw [show (i : ι) = e (Sum.inl i) from rfl, this]
      rfl
    rw [Function.comp_assoc, hc, Measure.map_fst_prod, measure_univ, one_smul]
    rfl
  · exact (measurable_pi_iff.2 fun i => measurable_pi_apply _).comp
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e).measurable
  · exact (MeasurableEquiv.sumPiEquivProdPi _).symm.measurable
  · exact measurable_pi_iff.2 fun i => measurable_pi_apply _
  · exact (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e).measurable

/-! ### The one-dimensional laws of the marked branch -/

private theorem insertLower_bumpDens_integrable {w : ℝ} (hw : 0 < w) :
    Integrable fun y : ℝ => bumpF (y / w) / w := by
  obtain ⟨h1, -, -, -⟩ := bumpF_spec
  have hi : Integrable bumpF := Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  exact (hi.comp_div hw.ne').div_const w

/-- The bump law of positive half-width is a probability measure. -/
private theorem insertLower_bumpLaw_prob {w : ℝ} (hw : 0 < w) :
    IsProbabilityMeasure (bumpLaw w) := by
  obtain ⟨h1, h2, -, -⟩ := bumpF_spec
  refine ⟨?_⟩
  rw [bumpLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (insertLower_bumpDens_integrable hw)
      (Filter.Eventually.of_forall fun y => div_nonneg (h2 _) hw.le),
    integral_div, Measure.integral_comp_div, h1, smul_eq_mul, abs_of_pos hw, mul_one,
    div_self hw.ne', ENNReal.ofReal_one]

/-- `F_*(1/2) > 0` and `F_* ≥ F_*(1/2)` on `[-1/2, 1/2]`. -/
private theorem insertLower_bumpF_half :
    0 < bumpF (1 / 2) ∧ ∀ t : ℝ, |t| ≤ 1 / 2 → bumpF (1 / 2) ≤ bumpF t := by
  obtain ⟨h1, -, -, -⟩ := bumpF_spec
  set Z := ∫ z : ℝ, expNegInvGlue (1 - z ^ 2) with hZ
  have hZ0 : 0 ≤ Z := integral_nonneg fun z => expNegInvGlue.nonneg _
  have hZne : Z ≠ 0 := by
    intro h0
    have : (fun y => bumpF y) = fun _ => 0 := by
      funext y; simp only [bumpF, ← hZ, h0, div_zero]
    rw [this] at h1; simp at h1
  have hZpos : 0 < Z := lt_of_le_of_ne hZ0 (Ne.symm hZne)
  refine ⟨div_pos (expNegInvGlue.pos_of_pos (by norm_num)) hZpos, fun t ht => ?_⟩
  simp only [bumpF, ← hZ]
  refine div_le_div_of_nonneg_right (expNegInvGlue.monotone ?_) hZ0
  have : t ^ 2 ≤ (1 / 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  linarith

/-- A product of bump laws of half-widths in `(0, 1]` dominates `F_*(1/2)^n` times Lebesgue
measure on the box of half-widths `w/2`. -/
private theorem insertLower_bumpPi_low {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hw1 : ∀ i, w i ≤ 1) :
    ENNReal.ofReal (bumpF (1 / 2) ^ Fintype.card ι) •
        volume.restrict (Set.univ.pi fun i => Set.Icc (-(w i / 2)) (w i / 2)) ≤
      Measure.pi fun i => bumpLaw (w i) := by
  obtain ⟨hpos, hge⟩ := insertLower_bumpF_half
  obtain ⟨-, h2, -, -⟩ := bumpF_spec
  have := insertLower_pi_low (fun i y => bumpF (y / w i) / w i)
    (fun i y => div_nonneg (h2 _) (hw i).le) (fun i => insertLower_bumpDens_integrable (hw i))
    (fun i => Set.Icc (-(w i / 2)) (w i / 2)) (fun i => measurableSet_Icc)
    (fun _ => bumpF (1 / 2)) (fun _ => hpos.le) (fun i t ht => ?_)
  · simp only [Finset.prod_const, Finset.card_univ] at this
    exact this
  · have h1 : |t / w i| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (hw i), div_le_iff₀ (hw i)]
      have := abs_le.2 ⟨ht.1, ht.2⟩
      linarith
    have h3 := hge _ h1
    have h4 : bumpF (t / w i) ≤ bumpF (t / w i) / w i := by
      rw [le_div_iff₀ (hw i)]
      exact mul_le_of_le_one_right (h2 _) (hw1 i)
    linarith

/-- The Gaussian density of variance `M⁻¹` is at least `1/2` on `|t| ≤ h/2` when `M ≥ 8` and
`M h² ≤ 1`. -/
private theorem insertLower_gauss_low {M h t : ℝ} (hM : 8 ≤ M) (hMh : M * h ^ 2 ≤ 1)
    (ht : |t| ≤ h / 2) : 1 / 2 ≤ gaussianPDFReal 0 (Real.toNNReal M⁻¹) t := by
  have hM0 : 0 < M := by linarith
  have hv : ((Real.toNNReal M⁻¹ : ℝ≥0) : ℝ) = M⁻¹ := Real.coe_toNNReal _ (by positivity)
  simp only [gaussianPDFReal, hv, sub_zero]
  have h1 : 1 ≤ (Real.sqrt (2 * Real.pi * M⁻¹))⁻¹ := by
    rw [one_le_inv₀ (Real.sqrt_pos.2 (by positivity))]
    rw [Real.sqrt_le_one]
    rw [← div_eq_mul_inv, div_le_one hM0]
    linarith [Real.pi_le_four]
  have h2 : 1 / 2 ≤ Real.exp (-t ^ 2 / (2 * M⁻¹)) := by
    have ht2 : t ^ 2 ≤ h ^ 2 / 4 := by
      rw [← sq_abs]
      calc |t| ^ 2 ≤ (h / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht 2
        _ = h ^ 2 / 4 := by ring
    have he : -t ^ 2 / (2 * M⁻¹) = -(M * t ^ 2 / 2) := by field_simp
    rw [he]
    have hx : M * t ^ 2 / 2 ≤ 1 / 8 := by nlinarith
    have := Real.add_one_le_exp (-(M * t ^ 2 / 2))
    linarith
  nlinarith [Real.exp_pos (-t ^ 2 / (2 * M⁻¹))]

/-- A product of `N(0, M⁻¹)` laws dominates `2^{-n}` times Lebesgue measure on the box of
half-width `h/2`. -/
private theorem insertLower_gaussPi_low {ι : Type*} [Fintype ι] {M h : ℝ} (hM : 8 ≤ M)
    (hMh : M * h ^ 2 ≤ 1) :
    ENNReal.ofReal ((1 / 2) ^ Fintype.card ι) •
        volume.restrict (Set.univ.pi fun _ : ι => Set.Icc (-(h / 2)) (h / 2)) ≤
      Measure.pi fun _ : ι => gaussianReal 0 (Real.toNNReal M⁻¹) := by
  have hv : Real.toNNReal M⁻¹ ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact inv_pos.2 (by linarith)
  have heq : (fun _ : ι => gaussianReal 0 (Real.toNNReal M⁻¹)) = fun _ =>
      volume.withDensity fun x => ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal M⁻¹) x) := by
    funext _; rw [gaussianReal_of_var_ne_zero _ hv]; rfl
  rw [heq]
  have := insertLower_pi_low (fun (_ : ι) x => gaussianPDFReal 0 (Real.toNNReal M⁻¹) x)
    (fun _ x => (gaussianPDFReal_pos _ _ x hv).le) (fun _ => integrable_gaussianPDFReal _ _)
    (fun _ => Set.Icc (-(h / 2)) (h / 2)) (fun _ => measurableSet_Icc) (fun _ => 1 / 2)
    (fun _ => by norm_num) (fun _ t ht => insertLower_gauss_low hM hMh (abs_le.2 ⟨ht.1, ht.2⟩))
  simpa [Finset.prod_const] using this

/-- `unif[-r, r]` gives mass `θ / r` to `[-θ, θ]`, `0 < θ ≤ r`. -/
private theorem insertLower_unif_Icc {r θ : ℝ} (hθ : 0 < θ) (hθr : θ ≤ r) :
    unifLaw r (Set.Icc (-θ) θ) = ENNReal.ofReal (θ / r) := by
  have hr : 0 < r := hθ.trans_le hθr
  rw [unifLaw, ProbabilityTheory.cond_apply measurableSet_Icc, Real.volume_Icc,
    Set.Icc_inter_Icc, max_eq_right (by linarith), min_eq_right hθr, Real.volume_Icc,
    ← ENNReal.ofReal_inv_of_pos (by linarith : (0 : ℝ) < r - -r),
    ← ENNReal.ofReal_mul (inv_nonneg.2 (by linarith))]
  congr 1
  field_simp

/-- `unif[-r, r]` is a probability measure. -/
private theorem insertLower_unif_prob {r : ℝ} (hr : 0 < r) : IsProbabilityMeasure (unifLaw r) := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_ <;>
    rw [Real.volume_Icc] <;> simp [ENNReal.ofReal_eq_zero, hr]

/-- `unif[-r, r]` lives on `|x| ≤ r`. -/
private theorem insertLower_unif_ae {r : ℝ} : ∀ᵐ x ∂unifLaw r, |x| ≤ r := by
  have := ProbabilityTheory.ae_cond_mem (μ := (volume : Measure ℝ)) (s := Set.Icc (-r) r)
    measurableSet_Icc
  filter_upwards [this] with x hx
  exact abs_le.2 hx

/-- The bump law of half-width `w > 0` lives on `|x| ≤ w`. -/
private theorem insertLower_bump_ae {w : ℝ} (hw : 0 < w) : ∀ᵐ x ∂bumpLaw w, |x| ≤ w := by
  obtain ⟨-, -, h3, h4⟩ := bumpF_spec
  have hmeas : Measurable fun y : ℝ => ENNReal.ofReal (bumpF (y / w) / w) := by
    have := (h4 0).continuous
    fun_prop
  rw [bumpLaw, ae_withDensity_iff hmeas]
  refine Filter.Eventually.of_forall fun x hx => ?_
  by_contra hcon
  apply hx
  have : 1 ≤ |x / w| := by
    rw [abs_div, abs_of_pos hw, le_div_iff₀ hw]; linarith
  rw [h3 _ this, zero_div, ENNReal.ofReal_zero]

/-! ### The layer coordinates as a linear image of the bumps -/

section LayerCoords

variable {m : ℕ}

private theorem insertLower_layerNormal_ne (a : Fin 3) : layerNormal a ≠ 0 := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  fin_cases a <;> simp [layerNormal]

private theorem insertLower_layerNormal_inv_abs (a : Fin 3) :
    |1 / layerNormal a| = Real.sqrt 3 := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  fin_cases a <;> simp [layerNormal, abs_div, abs_of_pos h3]

private theorem insertLower_layerNormal_abs_le (a : Fin 3) : |layerNormal a| ≤ 1 := by
  have h3 : (1 : ℝ) ≤ Real.sqrt 3 := by rw [Real.one_le_sqrt]; norm_num
  have h0 : (0 : ℝ) < Real.sqrt 3 := by linarith
  have : |layerNormal a| = 1 / Real.sqrt 3 := by
    fin_cases a <;> simp [layerNormal, abs_div, abs_of_pos h0]
  rw [this, div_le_one h0]; exact h3

private theorem insertLower_layerNormal_dot_self : layerNormal ⬝ᵥ layerNormal = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : Real.sqrt 3 ≠ 0 := by positivity
  simp [layerNormal, dotProduct, Fin.sum_univ_three]
  field_simp
  linarith

private theorem insertLower_frame_abs_le (fr : LayerFrame) (ν : Fin 4) (j : Fin 2) (a : Fin 3) :
    |fr.r ν j a| ≤ 1 := by
  have h1 : ∑ a, fr.r ν j a * fr.r ν j a = 1 := by
    simpa [dotProduct] using fr.orthonormal ν j j
  have h2 := Finset.single_le_sum (f := fun a => fr.r ν j a * fr.r ν j a)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ a)
  rw [h1] at h2
  exact abs_le_one_iff_mul_self_le_one.2 h2

private theorem insertLower_layerT_mulVec (fr : LayerFrame) (β : LayerIdx m → ℝ) :
    density_layerT fr *ᵥ β = bumpDiag fr β := by
  funext p
  rw [density_layerT, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  rcases p with i | ⟨ν, a⟩
  · simp [density_layerD, density_layerW, Matrix.mulVec, dotProduct, bumpDiag,
      Fintype.sum_sum_type]
  · have hn := insertLower_layerNormal_ne a
    simp only [density_layerD, density_layerW, Matrix.mulVec, dotProduct, bumpDiag,
        Fintype.sum_sum_type, Sum.elim_inr, Matrix.of_apply]
    simp [Fintype.sum_prod_type, Fin.sum_univ_three]
    field_simp

private theorem insertLower_layerW_gram (fr : LayerFrame) :
    (density_layerW (m := m) fr)ᵀ * density_layerW fr = 1 := by
  ext q q'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fintype.sum_sum_type]
  rcases q with i | ⟨ν, j⟩ <;> rcases q' with i' | ⟨ν', j'⟩
  · simp [density_layerW, eq_comm]
  · simp [density_layerW]
  · simp [density_layerW]
  · by_cases hν : ν = ν'
    · subst hν
      have h00 := fr.orthonormal ν 0 0
      have h01 := fr.orthonormal ν 0 1
      have h11 := fr.orthonormal ν 1 1
      have h10 := fr.orthonormal ν 1 0
      have hp0 := fr.perp ν 0
      have hp1 := fr.perp ν 1
      have hnn := insertLower_layerNormal_dot_self
      simp only [dotProduct, Fin.sum_univ_three] at h00 h01 h11 h10 hp0 hp1 hnn
      fin_cases j <;> fin_cases j' <;>
        simp [density_layerW, Fintype.sum_prod_type, Fin.sum_univ_three] <;>
            simp at h00 h01 h11 h10 <;>
        nlinarith
    · simp only [density_layerW, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, of_apply,
        mul_zero, Finset.sum_const_zero, mul_ite, ite_mul, zero_mul, Fintype.sum_prod_type,
        Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_add,
        Sum.inr.injEq, Prod.mk.injEq, hν, false_and, ite_eq_right_iff]
      intro h
      exact absurd h.symm hν

/-- `|det T| = 3⁶` for the matrix of the bump diagonal. -/
private theorem insertLower_layerT_det (fr : LayerFrame) :
    |(density_layerT (m := m) fr).det| = 729 := by
  have hW : |(density_layerW (m := m) fr).det| = 1 := by
    have h := congrArg Matrix.det (insertLower_layerW_gram (m := m) fr)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    have : |(density_layerW (m := m) fr).det| * |(density_layerW (m := m) fr).det| = 1 := by
      rw [← abs_mul, h]; simp
    nlinarith [abs_nonneg (density_layerW (m := m) fr).det]
  rw [density_layerT, Matrix.det_mul, Matrix.det_diagonal, abs_mul, hW, mul_one, Finset.abs_prod,
    Fintype.prod_sum_type]
  simp only [density_layerD, Sum.elim_inl, Sum.elim_inr, abs_one, Finset.prod_const_one, one_mul,
    insertLower_layerNormal_inv_abs, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc Real.sqrt 3 ^ (4 * 3) = (Real.sqrt 3 ^ 2) ^ 6 := by rw [← pow_mul]
    _ = 729 := by rw [h3]; norm_num

/-- The entries of `W` have modulus at most one. -/
private theorem insertLower_layerW_abs_le (fr : LayerFrame) (q p : LayerIdx m) :
    |density_layerW (m := m) fr q p| ≤ 1 := by
  rcases q with i | ⟨ν, a⟩ <;> rcases p with i' | ⟨ν', j⟩
  · simp only [density_layerW, Matrix.of_apply]; split_ifs <;> simp
  · simp [density_layerW]
  · simp [density_layerW]
  · simp only [density_layerW, Matrix.of_apply]
    split_ifs
    · fin_cases j
      · exact insertLower_layerNormal_abs_le a
      · exact insertLower_frame_abs_le fr ν 0 a
      · exact insertLower_frame_abs_le fr ν 1 a
    · simp

/-- `|β_p| ≤ Σ_q |(Tβ)_q|`: the bumps are recovered from the layer coordinates by `Wᵀ D⁻¹`. -/
private theorem insertLower_layer_inv (fr : LayerFrame) (β : LayerIdx m → ℝ) (p : LayerIdx m) :
    |β p| ≤ ∑ q, |bumpDiag fr β q| := by
  have hDne : ∀ q, density_layerD (m := m) q ≠ 0 := by
    intro q; rcases q with i | ⟨ν, a⟩
    · simp [density_layerD]
    · simp [density_layerD, insertLower_layerNormal_ne a]
  have hDD : (fun q => (density_layerD (m := m) q)⁻¹ * density_layerD q) = fun _ => 1 := by
    funext q; exact inv_mul_cancel₀ (hDne q)
  have hmat : ((density_layerW (m := m) fr)ᵀ *
      Matrix.diagonal (fun q => (density_layerD (m := m) q)⁻¹)) *
        (Matrix.diagonal density_layerD * density_layerW fr) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _),
      Matrix.diagonal_mul_diagonal, hDD, Matrix.diagonal_one, Matrix.one_mul,
      insertLower_layerW_gram]
  have hβ : β = (density_layerW (m := m) fr)ᵀ *ᵥ
      (fun q => (density_layerD (m := m) q)⁻¹ * bumpDiag fr β q) := by
    have e : (fun q => (density_layerD (m := m) q)⁻¹ * bumpDiag fr β q) =
        Matrix.diagonal (fun q => (density_layerD (m := m) q)⁻¹) *ᵥ bumpDiag fr β := by
      funext q; rw [Matrix.mulVec_diagonal]
    rw [e, ← insertLower_layerT_mulVec, density_layerT, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hmat, Matrix.one_mulVec]
  have hform : β p = ∑ q, density_layerW (m := m) fr q p *
      ((density_layerD (m := m) q)⁻¹ * bumpDiag fr β q) := by
    conv_lhs => rw [hβ]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [hform]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [abs_mul, abs_mul]
  have h1 := insertLower_layerW_abs_le (m := m) fr q p
  have h2 : |(density_layerD (m := m) q)⁻¹| ≤ 1 := by
    rcases q with i | ⟨ν, a⟩
    · simp [density_layerD]
    · simp only [density_layerD, Sum.elim_inr, one_div, inv_inv]
      exact insertLower_layerNormal_abs_le a
  calc |density_layerW (m := m) fr q p| * (|(density_layerD (m := m) q)⁻¹| * |bumpDiag fr β q|)
      ≤ 1 * (1 * |bumpDiag fr β q|) := by gcongr
    _ = _ := by ring

/-- The law of the layer coordinates `s + bumpDiag β` for i.i.d. bumps of half-width
`h_b ∈ (0, 1]` dominates `F_*(1/2)^n / 729` times Lebesgue measure on the box of half-width
`h/2` around `0`, when `n (h/2 + σ) ≤ h_b / 2` and `|s| ≤ σ`. -/
private theorem insertLower_layer_low (fr : LayerFrame) {hb h σ : ℝ} (hb0 : 0 < hb) (hb1 : hb ≤ 1)
    (s : LayerIdx m → ℝ) (hs : ∀ q, |s q| ≤ σ)
    (hsub : Fintype.card (LayerIdx m) * (h / 2 + σ) ≤ hb / 2) :
    ENNReal.ofReal (bumpF (1 / 2) ^ Fintype.card (LayerIdx m)) •
        (ENNReal.ofReal (1 / 729) •
          volume.restrict (Set.univ.pi fun _ : LayerIdx m => Set.Icc (-(h / 2)) (h / 2))) ≤
      (Measure.pi fun _ : LayerIdx m => bumpLaw hb).map fun β => s + bumpDiag fr β := by
  set T := density_layerT (m := m) fr
  have hdet : T.det ≠ 0 := by
    intro h0; have := insertLower_layerT_det (m := m) fr; rw [h0] at this; norm_num at this
  set f : (LayerIdx m → ℝ) → LayerIdx m → ℝ := fun β => s + bumpDiag fr β with hf
  have hfeq : f = (fun y => s + y) ∘ ⇑(Matrix.toLin' T) := by
    funext β; simp [hf, Matrix.toLin'_apply, T, insertLower_layerT_mulVec]
  have hlin : Measurable ⇑(Matrix.toLin' T) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have hfm : Measurable f := by rw [hfeq]; exact (measurable_const_add s).comp hlin
  have hmap : (volume : Measure (LayerIdx m → ℝ)).map f = ENNReal.ofReal (1 / 729) • volume := by
    rw [hfeq, ← Measure.map_map (measurable_const_add s) hlin,
      Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := volume) (f := Matrix.toLin' T)
        (by rw [LinearMap.det_toLin']; exact hdet),
      Measure.map_smul _ (measurable_const_add s).aemeasurable, map_add_left_eq_self,
      LinearMap.det_toLin', abs_inv, insertLower_layerT_det]
    norm_num
  have hsub' : f ⁻¹' (Set.univ.pi fun _ : LayerIdx m => Set.Icc (-(h / 2)) (h / 2)) ⊆
      Set.univ.pi fun _ : LayerIdx m => Set.Icc (-(hb / 2)) (hb / 2) := by
    intro β hβ p _
    have hβ' : ∀ q, |bumpDiag fr β q| ≤ h / 2 + σ := by
      intro q
      have := hβ q (Set.mem_univ q)
      simp only [hf, Pi.add_apply, Set.mem_Icc] at this
      have h1 := abs_le.2 ⟨this.1, this.2⟩
      have h2 := hs q
      calc |bumpDiag fr β q| = |(s q + bumpDiag fr β q) - s q| := by ring_nf
        _ ≤ |s q + bumpDiag fr β q| + |s q| := abs_sub _ _
        _ ≤ _ := by linarith
    have := insertLower_layer_inv fr β p
    have h3 : ∑ q, |bumpDiag fr β q| ≤ Fintype.card (LayerIdx m) * (h / 2 + σ) := by
      calc ∑ q, |bumpDiag fr β q| ≤ ∑ _q : LayerIdx m, (h / 2 + σ) :=
            Finset.sum_le_sum fun q _ => hβ' q
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact abs_le.1 (by linarith)
  have hlow := insertLower_map_low volume volume hfm _ hmap
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc) hsub'
  have hbump := insertLower_bumpPi_low (ι := LayerIdx m) (fun _ => hb) (fun _ => hb0)
    (fun _ => hb1)
  calc _ ≤ ENNReal.ofReal (bumpF (1 / 2) ^ Fintype.card (LayerIdx m)) •
        (volume.restrict (Set.univ.pi fun _ : LayerIdx m => Set.Icc (-(hb / 2)) (hb / 2))).map f :=
        insertLower_smul_mono hlow _
    _ = ((ENNReal.ofReal (bumpF (1 / 2) ^ Fintype.card (LayerIdx m))) •
        volume.restrict (Set.univ.pi fun _ : LayerIdx m => Set.Icc (-(hb / 2)) (hb / 2))).map f :=
        by rw [Measure.map_smul _ hfm.aemeasurable]
    _ ≤ _ := Measure.map_mono hbump hfm

end LayerCoords

/-! ### `𝒟` as the cell slots and the streets -/

/-- The plane points of the cell slots are distinct. -/
private theorem insertLower_slotPlane_inj (Lc : ℕ) (hLc : 1 ≤ Lc) :
    Function.Injective (slotPlane Lc) := by
  have hL := layerSite_spec Lc hLc
  have h0 : (0 : Plane) ∈ cellSet Lc := by
    rw [insertLower_mem_cell]; simp; omega
  have hlay : ∀ q, layerSite Lc q ∉ cellSet Lc := fun q => by
    have : layerSite Lc q ∈ Set.range (layerSite Lc) := ⟨q, rfl⟩
    rw [hL.2] at this; exact this.1
  have hx : ∀ x : punctSet Lc, (x : Plane) ∈ cellSet Lc ∧ (x : Plane) ≠ 0 := fun x =>
    ⟨(Finset.mem_erase.1 x.property).2, (Finset.mem_erase.1 x.property).1⟩
  rintro (_ | (x | q)) (_ | (x' | q')) h <;> simp only [slotPlane] at h
  · rfl
  · exact absurd h.symm (hx x').2
  · exact absurd (h ▸ h0) (hlay q')
  · exact absurd h (hx x).2
  · exact congrArg (fun z => some (Sum.inl z)) (Subtype.ext h)
  · exact absurd (h ▸ (hx x).1) (hlay q')
  · exact absurd (h ▸ h0 : layerSite Lc q ∈ cellSet Lc) (hlay q)
  · exact absurd (h.symm ▸ (hx x').1) (hlay q)
  · exact congrArg (fun z => some (Sum.inr z)) (hL.1 h)

/-- The cell slots other than the root lie in the punctured square of radius `80 L_c`. -/
private theorem insertLower_slot_mem (Lc : ℕ) (hLc : 1 ≤ Lc)
    (s : punctSet Lc ⊕ LayerIdx (80 * Lc - 12)) : slotPlane Lc (some s) ∈ punctSet (8 * Lc) := by
  have hL := layerSite_spec Lc hLc
  rw [punctSet, Finset.mem_erase, insertLower_mem_cell]
  rcases s with x | q
  · have hx := (Finset.mem_erase.1 x.property)
    have hc := hx.2
    rw [insertLower_mem_cell] at hc
    simp only [slotPlane]
    exact ⟨hx.1, by omega, by omega, by omega⟩
  · have : layerSite Lc q ∈ Set.range (layerSite Lc) := ⟨q, rfl⟩
    rw [hL.2] at this
    obtain ⟨hy, x, hxc, hadj⟩ := this
    simp only [slotPlane]
    rw [insertLower_mem_cell] at hxc
    unfold planeAdj at hadj
    refine ⟨fun h0 => hy ?_, by omega, by omega, by omega⟩
    rw [h0, insertLower_mem_cell]; simp; omega

/-- The potential on `𝒟` at a cell slot is the cell coordinate. -/
private theorem insertLower_sqPot_slot (Lc : ℕ) (hLc : 1 ≤ Lc) (y : CellCoord Lc)
    (g : SqIdx (8 * Lc) → ℝ) (s : CellSlot Lc) (i : SqIdx (8 * Lc))
    (h : slotPlane Lc s = sqPlane (8 * Lc) i) : sqPot Lc y g i = y s := by
  have hinj := insertLower_slotPlane_inj Lc hLc
  unfold sqPot
  split_ifs with h'
  · exact congrArg y (hinj (h'.choose_spec.trans h.symm))
  · exact absurd ⟨s, h⟩ h'

/-- The potential on `𝒟` off the cell slots is the street value. -/
private theorem insertLower_sqPot_street (Lc : ℕ) (y : CellCoord Lc) (g : SqIdx (8 * Lc) → ℝ)
    (i : SqIdx (8 * Lc)) (h : ¬ ∃ s : CellSlot Lc, slotPlane Lc s = sqPlane (8 * Lc) i) :
    sqPot Lc y g i = g i := by
  unfold sqPot
  split_ifs
  rfl

/-- The potential on `𝒟` is the cell coordinates on the slots and the streets elsewhere: a
measure-preserving coordinate permutation, with the street marginal of a product law and the
box structure. -/
private theorem insertLower_asm (Lc : ℕ) (hLc : 1 ≤ Lc) :
    ∃ (St : Type) (_ : Fintype St) (str : St → SqIdx (8 * Lc))
      (Asm : ((punctSet Lc → ℝ) × (LayerIdx (80 * Lc - 12) → ℝ)) × (St → ℝ) ≃ᵐ
        (punctSet (8 * Lc) → ℝ)),
      MeasurePreserving Asm volume volume ∧
      (∀ μ : SqIdx (8 * Lc) → Measure ℝ, (∀ i, IsProbabilityMeasure (μ i)) →
        (Measure.pi μ).map (fun g t => g (str t)) = Measure.pi (fun t => μ (str t))) ∧
      (∀ (y : CellCoord Lc) (g : SqIdx (8 * Lc) → ℝ),
        (fun p => sqPot Lc y g (some p)) =
          Asm ((density_cellJ Lc y, density_cellL Lc y), fun t => g (str t))) ∧
      (∀ (y : CellCoord Lc) (g : SqIdx (8 * Lc) → ℝ), sqPot Lc y g none = y none) ∧
      (∀ (c : punctSet Lc → ℝ) (r : ℝ) z,
        (∀ p, |Asm z p - Asm ((c, 0), 0) p| ≤ r) →
          (∀ x, |z.1.1 x - c x| ≤ r) ∧ (∀ q, |z.1.2 q| ≤ r) ∧ ∀ t, |z.2 t| ≤ r) ∧
      (∀ (c : punctSet Lc → ℝ) (B : ℝ), 0 ≤ B → (∀ x, |c x| ≤ B) →
        ∀ p, |Asm ((c, 0), 0) p| ≤ B) ∧
      Fintype.card (punctSet Lc) + Fintype.card (LayerIdx (80 * Lc - 12)) + Fintype.card St =
        Fintype.card (punctSet (8 * Lc)) := by
  classical
  set L := 8 * Lc
  have hinj := insertLower_slotPlane_inj Lc hLc
  let slot : punctSet Lc ⊕ LayerIdx (80 * Lc - 12) → punctSet L := fun s =>
    ⟨slotPlane Lc (some s), insertLower_slot_mem Lc hLc s⟩
  let P : SqIdx L → Prop := fun i => ¬ ∃ s : CellSlot Lc, slotPlane Lc s = sqPlane L i
  have hne : ∀ t : {i // P i}, (t : SqIdx L).isSome := by
    rintro ⟨_ | p, hp⟩
    · exact absurd ⟨none, rfl⟩ hp
    · rfl
  let f : (punctSet Lc ⊕ LayerIdx (80 * Lc - 12)) ⊕ {i // P i} → punctSet L :=
    Sum.elim slot fun t => (t : SqIdx L).get (hne t)
  have hfsome : ∀ t : {i // P i}, some (f (Sum.inr t)) = (t : SqIdx L) := fun t =>
    Option.some_get (hne t)
  have hfslot : ∀ s, ((f (Sum.inl s) : punctSet L) : Plane) = slotPlane Lc (some s) := fun _ => rfl
  have hfinj : Function.Injective f := by
    rintro (s | t) (s' | t') h
    · have := congrArg (fun z : punctSet L => (z : Plane)) h
      simp only [hfslot] at this
      exact congrArg Sum.inl (Option.some_injective _ (hinj this))
    · exfalso
      apply t'.property
      refine ⟨some s, ?_⟩
      have h2 := hfsome t'
      rw [← h] at h2
      rw [← h2]; rfl
    · exfalso
      apply t.property
      refine ⟨some s', ?_⟩
      have h2 := hfsome t
      rw [h] at h2
      rw [← h2]; rfl
    · have h2 := hfsome t
      rw [h, hfsome t'] at h2
      exact congrArg Sum.inr (Subtype.ext h2.symm)
  have hfsurj : Function.Surjective f := by
    intro p
    by_cases hp : ∃ s : CellSlot Lc, slotPlane Lc s = sqPlane L (some p)
    · obtain ⟨s, hs⟩ := hp
      rcases s with _ | s
      · exfalso
        have := (Finset.mem_erase.1 p.property).1
        exact this hs.symm
      · exact ⟨Sum.inl s, Subtype.ext hs⟩
    · exact ⟨Sum.inr ⟨some p, hp⟩, Option.some_injective _ (hfsome ⟨some p, hp⟩)⟩
  let e := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
  let Asm : ((punctSet Lc → ℝ) × (LayerIdx (80 * Lc - 12) → ℝ)) × ({i // P i} → ℝ) ≃ᵐ
      (punctSet L → ℝ) :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : punctSet Lc ⊕ LayerIdx (80 * Lc - 12) => ℝ)).symm (MeasurableEquiv.refl _)).trans
      ((MeasurableEquiv.sumPiEquivProdPi
        (fun _ : (punctSet Lc ⊕ LayerIdx (80 * Lc - 12)) ⊕ {i // P i} => ℝ)).symm.trans
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e))
  have hAsm : ∀ z s, Asm z (e s) =
      Sum.elim (Sum.elim z.1.1 z.1.2) z.2 s := by
    intro z s
    change (Equiv.piCongrLeft (fun _ : punctSet L => ℝ) e)
      ((MeasurableEquiv.sumPiEquivProdPi
        (fun _ : (punctSet Lc ⊕ LayerIdx (80 * Lc - 12)) ⊕ {i // P i} => ℝ)).symm
        ((MeasurableEquiv.sumPiEquivProdPi
          (fun _ : punctSet Lc ⊕ LayerIdx (80 * Lc - 12) => ℝ)).symm z.1, z.2)) (e s) = _
    rw [Equiv.piCongrLeft_apply_apply]
    rcases s with (x | q) | t <;> rfl
  have hesurj : ∀ p : punctSet L, ∃ s, e s = p := fun p => (e.surjective p)
  refine ⟨{i // P i}, inferInstance, Subtype.val, Asm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hA : MeasurePreserving (Prod.map (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : punctSet Lc ⊕ LayerIdx (80 * Lc - 12) => ℝ)).symm (id : ({i // P i} → ℝ) → _))
        volume volume :=
      (volume_measurePreserving_sumPiEquivProdPi_symm _).prod (MeasurePreserving.id _)
    exact ((volume_measurePreserving_piCongrLeft (fun _ => ℝ) e).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm _)).comp hA
  · intro μ hμ
    exact insertLower_pi_restrict P μ
  · intro y g
    funext p
    obtain ⟨s, rfl⟩ := hesurj p
    rw [hAsm]
    rcases s with s | t
    · rw [insertLower_sqPot_slot Lc hLc y g (some s) _ rfl]
      rcases s with x | q <;> rfl
    · have hP : ¬ ∃ s' : CellSlot Lc, slotPlane Lc s' = sqPlane L (some (e (Sum.inr t))) := by
        have h1 := t.property
        have h2 : (some (e (Sum.inr t)) : SqIdx L) = t := hfsome t
        rw [h2]; exact h1
      rw [insertLower_sqPot_street Lc y g _ hP]
      exact congrArg g (hfsome t)
  · intro y g
    exact insertLower_sqPot_slot Lc hLc y g none none rfl
  · intro c r z hz
    refine ⟨fun x => ?_, fun q => ?_, fun t => ?_⟩
    · have := hz (e (Sum.inl (Sum.inl x)))
      rwa [hAsm, hAsm] at this
    · have := hz (e (Sum.inl (Sum.inr q)))
      rw [hAsm, hAsm] at this
      simpa using this
    · have := hz (e (Sum.inr t))
      rw [hAsm, hAsm] at this
      simpa using this
  · intro c B hB hc p
    obtain ⟨s, rfl⟩ := hesurj p
    rw [hAsm]
    rcases s with (x | q) | t
    · exact hc x
    · simpa using hB
    · simpa using hB
  · rw [← Fintype.card_sum, ← Fintype.card_sum]
    exact Fintype.card_congr e

/-! ### Measurability of the marked branch on `𝒟` -/

section Meas

variable {α n 𝕜 : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n] [Field 𝕜]
  [MeasurableSpace 𝕜] [MeasurableAdd₂ 𝕜] [MeasurableMul₂ 𝕜] [MeasurableInv 𝕜]

omit [MeasurableInv 𝕜] in
private theorem insertLower_meas_det {M : α → Matrix n n 𝕜}
    (hM : ∀ i j, Measurable fun a => M a i j) : Measurable fun a => (M a).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hM _ _).const_mul _

private theorem insertLower_meas_inv {M : α → Matrix n n 𝕜}
    (hM : ∀ i j, Measurable fun a => M a i j) (i j : n) : Measurable fun a => (M a)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (insertLower_meas_det hM).inv.mul (insertLower_meas_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact hM _ _

private theorem insertLower_meas_inv_mulVec {M : α → Matrix n n 𝕜}
    (hM : ∀ i j, Measurable fun a => M a i j) (v : n → 𝕜) (i : n) :
    Measurable fun a => ((M a)⁻¹ *ᵥ v) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ => (insertLower_meas_inv hM i j).mul_const _

end Meas

private theorem insertLower_calRoot_meas (L : ℕ) (E : ℝ) : Measurable fun v : punctSet L → ℝ =>
    calRoot L v E := by
  unfold calRoot
  refine measurable_const.add ?_
  simp only [dotProduct]
  refine Finset.measurable_sum _ fun x _ => (insertLower_meas_inv_mulVec
    (fun i j => ?_) (rootCol L) x).const_mul _
  simp only [cellMat, Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply]
  split_ifs <;> fun_prop

private theorem insertLower_layerOf_meas (L : ℕ) (fr : LayerFrame) :
    Measurable fun p : (LayerVar → ℝ) × (LayerIdx (80 * L - 12) → ℝ) =>
      density_layerOf fr p.1 p.2 := by
  refine measurable_pi_iff.2 fun q => ?_
  rcases q with i | ⟨ν, a⟩
  · simp only [density_layerOf, cornerDiag, bumpDiag, Sum.elim_inl, Sum.isLeft_inl, ite_true]
    fun_prop
  · have : (Sum.inr (ν, a) : LayerIdx (80 * L - 12)).isLeft = false := rfl
    simp only [density_layerOf, cornerDiag, bumpDiag, Sum.elim_inr, this, Bool.false_eq_true,
      ite_false]
    fun_prop

/-- The map from the cell coordinates and the streets to the potential on `𝒟` is measurable. -/
private theorem insertLower_sqPot_meas (Lc : ℕ) (d : ℝ) :
    Measurable fun p : CellCoord Lc × (SqIdx (8 * Lc) → ℝ) =>
      sqPot Lc (rootShift Lc d p.1) p.2 := by
  have hr : Measurable fun p : CellCoord Lc × (SqIdx (8 * Lc) → ℝ) => rootShift Lc d p.1 :=
    (density_rootShift_meas Lc).comp (measurable_fst.prodMk measurable_const)
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : ∃ s : CellSlot Lc, slotPlane Lc s = sqPlane (8 * Lc) i
  · have : (fun p : CellCoord Lc × (SqIdx (8 * Lc) → ℝ) => sqPot Lc (rootShift Lc d p.1) p.2 i) =
        fun p => rootShift Lc d p.1 h.choose := by
      funext p; unfold sqPot; split_ifs; rfl
    rw [this]
    exact (measurable_pi_apply _).comp hr
  · have : (fun p : CellCoord Lc × (SqIdx (8 * Lc) → ℝ) => sqPot Lc (rootShift Lc d p.1) p.2 i) =
        fun p => p.2 i := by
      funext p; unfold sqPot; split_ifs; rfl
    rw [this]
    exact (measurable_pi_apply _).comp measurable_snd

private theorem insertLower_corner_abs_le (fr : LayerFrame) {h : ℝ} (hh : 0 ≤ h) (ν : Fin 4)
    (a : Fin 3) {x₀ x₁ x₂ : ℝ} (h₀ : |x₀| ≤ h) (h₁ : |x₁| ≤ h) (h₂ : |x₂| ≤ h) :
    |x₀ + x₁ * fr.r ν 0 a / layerNormal a + x₂ * fr.r ν 1 a / layerNormal a| ≤ 5 * h := by
  have hs : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hn : |1 / layerNormal a| ≤ 2 := (insertLower_layerNormal_inv_abs a).le.trans hs
  have e1 : |x₁ * fr.r ν 0 a / layerNormal a| ≤ 2 * h := by
    rw [show x₁ * fr.r ν 0 a / layerNormal a = x₁ * fr.r ν 0 a * (1 / layerNormal a) by ring,
      abs_mul, abs_mul]
    have := insertLower_frame_abs_le fr ν 0 a
    calc |x₁| * |fr.r ν 0 a| * |1 / layerNormal a| ≤ h * 1 * 2 :=
        mul_le_mul (mul_le_mul h₁ this (abs_nonneg _) hh) hn (abs_nonneg _) (by positivity)
      _ = 2 * h := by ring
  have e2 : |x₂ * fr.r ν 1 a / layerNormal a| ≤ 2 * h := by
    rw [show x₂ * fr.r ν 1 a / layerNormal a = x₂ * fr.r ν 1 a * (1 / layerNormal a) by ring,
      abs_mul, abs_mul]
    have := insertLower_frame_abs_le fr ν 1 a
    calc |x₂| * |fr.r ν 1 a| * |1 / layerNormal a| ≤ h * 1 * 2 :=
        mul_le_mul (mul_le_mul h₂ this (abs_nonneg _) hh) hn (abs_nonneg _) (by positivity)
      _ = 2 * h := by ring
  calc _ ≤ |x₀ + x₁ * fr.r ν 0 a / layerNormal a| + |x₂ * fr.r ν 1 a / layerNormal a| :=
        abs_add_le _ _
    _ ≤ |x₀| + |x₁ * fr.r ν 0 a / layerNormal a| + |x₂ * fr.r ν 1 a / layerNormal a| := by
        gcongr; exact abs_add_le _ _
    _ ≤ 5 * h := by linarith

/-- The layer shift of boundary uniforms of modulus at most `h` has modulus at most `5 h`. -/
private theorem insertLower_layerShift_abs_le {m : ℕ} (fr : LayerFrame) {h : ℝ} (hh : 0 ≤ h)
    {ω : LayerVar → ℝ} (hω : ∀ c, |ω c| ≤ h) (q : LayerIdx m) :
    |density_layerShift fr ω q| ≤ 5 * h := by
  rcases q with i | ⟨ν, a⟩
  · simp only [density_layerShift, cornerDiag, Sum.elim_inl, Sum.isLeft_inl, ite_true, add_zero]
    linarith [hω none]
  · have : (Sum.inr (ν, a) : LayerIdx m).isLeft = false := rfl
    simp only [density_layerShift, cornerDiag, Sum.elim_inr, this, Bool.false_eq_true, ite_false,
      zero_add]
    exact insertLower_corner_abs_le fr hh ν a (hω _) (hω _) (hω _)

/-! ### The law of the interior and layer coordinates of the marked branch -/

/-- The interior and layer coordinates of the marked branch dominate a multiple of Lebesgue
measure on the box of half-width `h/2` around `(v⁰, 0)`. -/
private theorem insertLower_prior_low (Lc : ℕ) (fr : LayerFrame) (v₀ : punctSet Lc → ℝ)
    (D₁ D₂ Db ε h : ℝ) (hLc : 1 ≤ Lc) (hε : 0 < ε) (hε1 : ε ≤ 1) (hh : 0 < h)
    (hw1 : (Lc : ℝ) ^ (-D₂) ≤ 1) (hwh : 3 * h ≤ ε * (Lc : ℝ) ^ (-D₂))
    (ha : h ≤ (Lc : ℝ) ^ (-D₁)) (hb1 : (Lc : ℝ) ^ (-Db) ≤ 1) (hhb : h ≤ (Lc : ℝ) ^ (-Db))
    (hlay : Fintype.card (LayerIdx (80 * Lc - 12)) * (h / 2 + 5 * h) ≤ (Lc : ℝ) ^ (-Db) / 2) :
    (ENNReal.ofReal (h / (Lc : ℝ) ^ (-D₁)) *
      (ENNReal.ofReal (bumpF (1 / 2) ^ Fintype.card (punctSet Lc)) *
        ((ENNReal.ofReal (h / (Lc : ℝ) ^ (-Db))) ^ Fintype.card LayerVar *
          (ENNReal.ofReal (bumpF (1 / 2) ^ Fintype.card (LayerIdx (80 * Lc - 12))) *
            ENNReal.ofReal (1 / 729))))) •
      volume.restrict ((Set.univ.pi fun x => Set.Icc (v₀ x - h / 2) (v₀ x + h / 2)) ×ˢ
        (Set.univ.pi fun _ : LayerIdx (80 * Lc - 12) => Set.Icc (-(h / 2)) (h / 2))) ≤
    (markedPrior Lc D₁ D₂ Db ε).map
      (fun X => (branchPot Lc v₀ X.1 X.2.1, density_layerOf fr X.2.2.2.1 X.2.2.2.2)) := by
  have hLpos : (0 : ℝ) < Lc := by exact_mod_cast hLc
  set a := (Lc : ℝ) ^ (-D₁) with ha_def
  set w := (Lc : ℝ) ^ (-D₂) with hw_def
  set hb := (Lc : ℝ) ^ (-Db) with hb_def
  have ha0 : 0 < a := Real.rpow_pos_of_pos hLpos _
  have hw0 : 0 < w := Real.rpow_pos_of_pos hLpos _
  have hb0 : 0 < hb := Real.rpow_pos_of_pos hLpos _
  have hwx : ∀ x, 0 < jitterWidth Lc w ε x ∧ jitterWidth Lc w ε x ≤ 1 ∧
      3 * h ≤ jitterWidth Lc w ε x := by
    intro x
    unfold jitterWidth
    split_ifs
    · exact ⟨mul_pos hε hw0, by nlinarith, hwh⟩
    · exact ⟨hw0, hw1, by nlinarith⟩
  have : ∀ x, IsProbabilityMeasure (bumpLaw (jitterWidth Lc w ε x)) :=
    fun x => insertLower_bumpLaw_prob (hwx x).1
  have : IsProbabilityMeasure (bumpLaw 1) := insertLower_bumpLaw_prob one_pos
  have : IsProbabilityMeasure (bumpLaw hb) := insertLower_bumpLaw_prob hb0
  have : IsProbabilityMeasure (unifLaw hb) := insertLower_unif_prob hb0
  have : IsProbabilityMeasure (unifLaw a) := insertLower_unif_prob ha0
  have : IsProbabilityMeasure (boundaryLaw (80 * Lc - 12) hb) := by
    change IsProbabilityMeasure ((Measure.pi fun _ : LayerVar => unifLaw hb).prod
      (Measure.pi fun _ : LayerIdx (80 * Lc - 12) => bumpLaw hb))
    infer_instance
  set Qζ := Set.univ.pi fun x => Set.Icc (v₀ x - h / 2) (v₀ x + h / 2)
  set Qβ := Set.univ.pi fun _ : LayerIdx (80 * Lc - 12) => Set.Icc (-(h / 2)) (h / 2)
  -- the interior fiber
  have hint : ∀ υ ∈ Set.Icc (-h) h,
      ENNReal.ofReal (bumpF (1 / 2) ^ Fintype.card (punctSet Lc)) • volume.restrict Qζ ≤
        (Measure.pi fun x => bumpLaw (jitterWidth Lc w ε x)).map
          (fun ζ => branchPot Lc v₀ υ ζ) := by
    intro υ hυ
    set c := density_rimProfile Lc v₀ υ
    have hf : (fun ζ => branchPot Lc v₀ υ ζ) = fun ζ => c + ζ := rfl
    have hfm : Measurable fun ζ : punctSet Lc → ℝ => c + ζ := measurable_const_add c
    have hsub : (fun ζ => c + ζ) ⁻¹' Qζ ⊆
        Set.univ.pi fun x => Set.Icc (-(jitterWidth Lc w ε x / 2)) (jitterWidth Lc w ε x / 2) := by
      intro ζ hζ x _
      have h1 := hζ x (Set.mem_univ x)
      simp only [Pi.add_apply, Set.mem_Icc, c, density_rimProfile] at h1
      have h2 : |(if (x : Plane) ∈ rimPlus Lc then υ else 0)| ≤ h := by
        split_ifs
        · exact abs_le.2 ⟨hυ.1, hυ.2⟩
        · simpa using hh.le
      have h3 := (hwx x).2.2
      have h4 := abs_le.1 h2
      constructor <;> linarith [h1.1, h1.2, h4.1, h4.2]
    have hlow := insertLower_map_low volume volume hfm 1
      (by rw [map_add_left_eq_self, one_smul]) (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
      hsub
    rw [one_smul] at hlow
    have hb' := insertLower_bumpPi_low (fun x => jitterWidth Lc w ε x) (fun x => (hwx x).1)
      (fun x => (hwx x).2.1)
    rw [hf]
    calc _ ≤ ENNReal.ofReal (bumpF (1 / 2) ^ Fintype.card (punctSet Lc)) •
          (volume.restrict (Set.univ.pi fun x =>
            Set.Icc (-(jitterWidth Lc w ε x / 2)) (jitterWidth Lc w ε x / 2))).map
              (fun ζ => c + ζ) := insertLower_smul_mono hlow _
      _ = (ENNReal.ofReal (bumpF (1 / 2) ^ Fintype.card (punctSet Lc)) •
          volume.restrict (Set.univ.pi fun x =>
            Set.Icc (-(jitterWidth Lc w ε x / 2)) (jitterWidth Lc w ε x / 2))).map
              (fun ζ => c + ζ) := by rw [Measure.map_smul _ hfm.aemeasurable]
      _ ≤ _ := Measure.map_mono hb' hfm
  -- the layer fiber
  have hlayer : ∀ u ∈ Set.univ.pi fun _ : LayerVar => Set.Icc (-h) h,
      ENNReal.ofReal (bumpF (1 / 2) ^ Fintype.card (LayerIdx (80 * Lc - 12))) •
        (ENNReal.ofReal (1 / 729) • volume.restrict Qβ) ≤
      (Measure.pi fun _ : LayerIdx (80 * Lc - 12) => bumpLaw hb).map
        (fun β => density_layerOf fr u β) := by
    intro u hu
    have hs : ∀ q, |density_layerShift (m := 80 * Lc - 12) fr u q| ≤ 5 * h :=
      insertLower_layerShift_abs_le fr hh.le fun c => abs_le.2 ⟨(hu c (Set.mem_univ c)).1,
        (hu c (Set.mem_univ c)).2⟩
    exact insertLower_layer_low fr hb0 hb1 _ hs hlay
  have hLm := insertLower_layerOf_meas Lc fr
  have hB : ((ENNReal.ofReal (h / hb)) ^ Fintype.card LayerVar) •
      (ENNReal.ofReal (bumpF (1 / 2) ^ Fintype.card (LayerIdx (80 * Lc - 12))) •
        (ENNReal.ofReal (1 / 729) • volume.restrict Qβ)) ≤
      (boundaryLaw (80 * Lc - 12) hb).map (fun p => density_layerOf fr p.1 p.2) := by
    have hmass : (Measure.pi fun _ : LayerVar => unifLaw hb)
        (Set.univ.pi fun _ : LayerVar => Set.Icc (-h) h) =
          (ENNReal.ofReal (h / hb)) ^ Fintype.card LayerVar := by
      rw [Measure.pi_pi, insertLower_unif_Icc hh hhb, Finset.prod_const, Finset.card_univ]
    rw [← hmass]
    exact insertLower_mix _ _ (fun p : (LayerVar → ℝ) × (LayerIdx (80 * Lc - 12) → ℝ) =>
      density_layerOf fr p.1 p.2) hLm (MeasurableSet.univ_pi fun _ => measurableSet_Icc) _
      hlayer
  have hR2 : ((ENNReal.ofReal (h / hb)) ^ Fintype.card LayerVar) •
      (ENNReal.ofReal (bumpF (1 / 2) ^ Fintype.card (LayerIdx (80 * Lc - 12))) •
        (ENNReal.ofReal (1 / 729) • volume.restrict Qβ)) ≤
      ((bumpLaw 1).prod (boundaryLaw (80 * Lc - 12) hb)).map
        (fun r => density_layerOf fr r.2.1 r.2.2) := by
    have := insertLower_mix (bumpLaw 1) (boundaryLaw (80 * Lc - 12) hb)
      (fun r : ℝ × ((LayerVar → ℝ) × (LayerIdx (80 * Lc - 12) → ℝ)) =>
        density_layerOf fr r.2.1 r.2.2) (hLm.comp measurable_snd) MeasurableSet.univ _
      (fun _ _ => hB)
    rwa [measure_univ, one_smul] at this
  have hR2' : ((ENNReal.ofReal (h / hb)) ^ Fintype.card LayerVar *
      (ENNReal.ofReal (bumpF (1 / 2) ^ Fintype.card (LayerIdx (80 * Lc - 12))) *
        ENNReal.ofReal (1 / 729))) • volume.restrict Qβ ≤
      ((bumpLaw 1).prod (boundaryLaw (80 * Lc - 12) hb)).map
        (fun r => density_layerOf fr r.2.1 r.2.2) := by
    rw [← smul_smul, ← smul_smul]; exact hR2
  have hfib : ∀ υ ∈ Set.Icc (-h) h,
      (ENNReal.ofReal (bumpF (1 / 2) ^ Fintype.card (punctSet Lc)) *
        ((ENNReal.ofReal (h / hb)) ^ Fintype.card LayerVar *
          (ENNReal.ofReal (bumpF (1 / 2) ^ Fintype.card (LayerIdx (80 * Lc - 12))) *
            ENNReal.ofReal (1 / 729)))) • volume.restrict (Qζ ×ˢ Qβ) ≤
      ((Measure.pi fun x => bumpLaw (jitterWidth Lc w ε x)).prod
        ((bumpLaw 1).prod (boundaryLaw (80 * Lc - 12) hb))).map
          (fun r => (branchPot Lc v₀ υ r.1, density_layerOf fr r.2.2.1 r.2.2.2)) := by
    intro υ hυ
    have hf1 : Measurable fun ζ : punctSet Lc → ℝ => branchPot Lc v₀ υ ζ :=
      measurable_const_add (density_rimProfile Lc v₀ υ)
    have hg2 : Measurable fun r : ℝ × ((LayerVar → ℝ) × (LayerIdx (80 * Lc - 12) → ℝ)) =>
        density_layerOf fr r.2.1 r.2.2 := hLm.comp measurable_snd
    have heq : (fun r : (punctSet Lc → ℝ) × (ℝ × ((LayerVar → ℝ) ×
        (LayerIdx (80 * Lc - 12) → ℝ))) =>
          (branchPot Lc v₀ υ r.1, density_layerOf fr r.2.2.1 r.2.2.2)) =
        Prod.map (fun ζ => branchPot Lc v₀ υ ζ) (fun r => density_layerOf fr r.2.1 r.2.2) := rfl
    rw [heq, ← Measure.map_prod_map _ _ hf1 hg2]
    exact insertLower_prod_low _ _ _ _ (hint υ hυ) hR2'
  have hFm : Measurable fun X : MarkedVar Lc =>
      (branchPot Lc v₀ X.1 X.2.1, density_layerOf fr X.2.2.2.1 X.2.2.2.2) := by
    refine Measurable.prodMk ?_ ?_
    · refine measurable_pi_iff.2 fun x => ?_
      simp only [branchPot]
      split_ifs <;> fun_prop
    · exact hLm.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hmass : unifLaw a (Set.Icc (-h) h) = ENNReal.ofReal (h / a) :=
    insertLower_unif_Icc hh ha
  have := insertLower_mix (unifLaw a) _ (fun X : MarkedVar Lc =>
      (branchPot Lc v₀ X.1 X.2.1, density_layerOf fr X.2.2.2.1 X.2.2.2.2)) hFm measurableSet_Icc _
    hfib
  rw [hmass, smul_smul] at this
  exact this

/-- The marked sampling map is measurable. -/
private theorem insertLower_markedSample_meas (L : ℕ) (fr : LayerFrame) (v₀ : punctSet L → ℝ)
    (E : ℝ) : Measurable (markedSample L fr v₀ E) := by
  have hc := insertLower_calRoot_meas L E
  have hl := insertLower_layerOf_meas L fr
  have h1 : Measurable fun X : MarkedVar L => branchPot L v₀ X.1 X.2.1 := by
    refine measurable_pi_iff.2 fun x => ?_
    simp only [branchPot]
    split_ifs <;> fun_prop
  have h2 : Measurable fun X : MarkedVar L =>
      calRoot L (branchPot L v₀ X.1 X.2.1) E + shellResp L v₀ E ^ 2 * X.2.2.1 :=
    (hc.comp h1).add (measurable_const.mul
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have h3 : Measurable fun X : MarkedVar L => density_layerOf fr X.2.2.2.1 X.2.2.2.2 := by
    have : Measurable fun X : MarkedVar L => X.2.2.2 :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    exact hl.comp this
  exact h1.prodMk (h2.prodMk h3)

/-- The cell coordinates of a marked sample are measurable in the sample. -/
private theorem insertLower_slotCoord_meas (L : ℕ) : Measurable (slotCoord L) := by
  refine measurable_pi_iff.2 fun s => ?_
  rcases s with _ | (x | q)
  · exact measurable_fst.comp measurable_snd
  · exact (measurable_pi_apply x).comp measurable_fst
  · exact (measurable_pi_apply q).comp (measurable_snd.comp measurable_snd)

/-- Almost surely under the marked law, the displaced root potential has modulus at most `7`
when the calibrated root of every admissible jitter does. -/
private theorem insertLower_root_ae (Lc : ℕ) (hLc : 1 ≤ Lc) (D₁ D₂ Db : ℝ)
    (cc : CellChoice Lc) (d : ℝ) (hε : 0 < shellResp Lc cc.v₀ cc.E)
    (hroot : ∀ (υ : ℝ) (ζ : punctSet Lc → ℝ) (b₀ : ℝ), |υ| ≤ (Lc : ℝ) ^ (-D₁) →
      (∀ x, |ζ x| ≤ jitterWidth Lc ((Lc : ℝ) ^ (-D₂)) (shellResp Lc cc.v₀ cc.E) x) →
      |b₀| ≤ 1 →
        |calRoot Lc (branchPot Lc cc.v₀ υ ζ) cc.E + shellResp Lc cc.v₀ cc.E ^ 2 * b₀ + d| ≤ 7) :
    ∀ᵐ y ∂(cellMarked Lc D₁ D₂ Db cc), |y none + d| ≤ 7 := by
  have hLpos : (0 : ℝ) < Lc := by exact_mod_cast hLc
  set ε := shellResp Lc cc.v₀ cc.E
  set a := (Lc : ℝ) ^ (-D₁)
  set w := (Lc : ℝ) ^ (-D₂)
  set hb := (Lc : ℝ) ^ (-Db)
  have ha0 : 0 < a := Real.rpow_pos_of_pos hLpos _
  have hw0 : 0 < w := Real.rpow_pos_of_pos hLpos _
  have hb0 : 0 < hb := Real.rpow_pos_of_pos hLpos _
  have hwx : ∀ x, 0 < jitterWidth Lc w ε x := by
    intro x; unfold jitterWidth; split_ifs
    · exact mul_pos hε hw0
    · exact hw0
  have : ∀ x, IsProbabilityMeasure (bumpLaw (jitterWidth Lc w ε x)) :=
    fun x => insertLower_bumpLaw_prob (hwx x)
  have : IsProbabilityMeasure (bumpLaw 1) := insertLower_bumpLaw_prob one_pos
  have : IsProbabilityMeasure (bumpLaw hb) := insertLower_bumpLaw_prob hb0
  have : IsProbabilityMeasure (unifLaw hb) := insertLower_unif_prob hb0
  have : IsProbabilityMeasure (unifLaw a) := insertLower_unif_prob ha0
  have : IsProbabilityMeasure (boundaryLaw (80 * Lc - 12) hb) := by
    change IsProbabilityMeasure ((Measure.pi fun _ : LayerVar => unifLaw hb).prod
      (Measure.pi fun _ : LayerIdx (80 * Lc - 12) => bumpLaw hb))
    infer_instance
  have hS : MeasurableSet {y : CellCoord Lc | |y none + d| ≤ 7} :=
    measurableSet_le (by fun_prop) measurable_const
  have hS2 : MeasurableSet {x : (punctSet Lc → ℝ) × ℝ × (LayerIdx (80 * Lc - 12) → ℝ) |
      |slotCoord Lc x none + d| ≤ 7} := (insertLower_slotCoord_meas Lc) hS
  unfold cellMarked markedLaw
  rw [ae_map_iff (insertLower_slotCoord_meas Lc).aemeasurable hS,
    ae_map_iff (insertLower_markedSample_meas Lc cc.fr cc.v₀ cc.E).aemeasurable hS2]
  have hζae : ∀ᵐ ζ ∂(Measure.pi fun x => bumpLaw (jitterWidth Lc w ε x)), ∀ x,
      |ζ x| ≤ jitterWidth Lc w ε x := by
    rw [ae_all_iff]
    intro x
    exact (Measure.tendsto_eval_ae_ae (μ := fun x => bumpLaw (jitterWidth Lc w ε x))
      (i := x)).eventually (insertLower_bump_ae (hwx x))
  have h1 : ∀ᵐ X ∂(markedPrior Lc D₁ D₂ Db ε), |X.1| ≤ a :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst insertLower_unif_ae
  have h2 : ∀ᵐ X ∂(markedPrior Lc D₁ D₂ Db ε), ∀ x, |X.2.1 x| ≤ jitterWidth Lc w ε x :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hζae)
  have h3 : ∀ᵐ X ∂(markedPrior Lc D₁ D₂ Db ε), |X.2.2.1| ≤ 1 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (insertLower_bump_ae one_pos)))
  filter_upwards [h1, h2, h3] with X hX1 hX2 hX3
  exact hroot X.1 X.2.1 X.2.2.1 hX1 hX2 hX3

/-- The constant of the measure bound: `h/a · F_*(1/2)^{|J|} (h/h_b)^{13} F_*(1/2)^{|ℬ|} / 729 ·
2^{-|streets|} ≥ h¹⁴ c₂^m / 729` with `c₂ = min(F_*(1/2), 1/2)`. -/
private theorem insertLower_const_le (Lc : ℕ) (D₁ Db h : ℝ) {St : Type} [Fintype St]
    (hLc : 1 ≤ Lc) (hh : 0 < h) (ha1 : (Lc : ℝ) ^ (-D₁) ≤ 1) (hb1 : (Lc : ℝ) ^ (-Db) ≤ 1)
    (hcard : Fintype.card (punctSet Lc) + Fintype.card (LayerIdx (80 * Lc - 12)) +
      Fintype.card St = Fintype.card (punctSet (8 * Lc))) :
    ENNReal.ofReal (h ^ 14 / 729 * min (bumpF (1 / 2)) (1 / 2) ^
        Fintype.card (punctSet (8 * Lc))) ≤
      (ENNReal.ofReal (h / (Lc : ℝ) ^ (-D₁)) *
        (ENNReal.ofReal (bumpF (1 / 2) ^ Fintype.card (punctSet Lc)) *
          ((ENNReal.ofReal (h / (Lc : ℝ) ^ (-Db))) ^ Fintype.card LayerVar *
            (ENNReal.ofReal (bumpF (1 / 2) ^ Fintype.card (LayerIdx (80 * Lc - 12))) *
              ENNReal.ofReal (1 / 729))))) * ENNReal.ofReal ((1 / 2) ^ Fintype.card St) := by
  have hLpos : (0 : ℝ) < Lc := by exact_mod_cast hLc
  have ha0 : 0 < (Lc : ℝ) ^ (-D₁) := Real.rpow_pos_of_pos hLpos _
  have hb0 : 0 < (Lc : ℝ) ^ (-Db) := Real.rpow_pos_of_pos hLpos _
  obtain ⟨hF, -⟩ := insertLower_bumpF_half
  set c₂ := min (bumpF (1 / 2)) (1 / 2)
  have hc₂0 : 0 ≤ c₂ := le_min hF.le (by norm_num)
  have hc₂F : c₂ ≤ bumpF (1 / 2) := min_le_left _ _
  have hc₂h : c₂ ≤ 1 / 2 := min_le_right _ _
  have hLV : Fintype.card LayerVar = 13 := by simp [LayerVar]
  rw [hLV, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : h ≤ h / (Lc : ℝ) ^ (-D₁) := by
    rw [le_div_iff₀ ha0]; exact mul_le_of_le_one_right hh.le ha1
  have e2 : h ≤ h / (Lc : ℝ) ^ (-Db) := by
    rw [le_div_iff₀ hb0]; exact mul_le_of_le_one_right hh.le hb1
  have e3 : c₂ ^ Fintype.card (punctSet Lc) ≤ bumpF (1 / 2) ^ Fintype.card (punctSet Lc) :=
    pow_le_pow_left₀ hc₂0 hc₂F _
  have e4 : c₂ ^ Fintype.card (LayerIdx (80 * Lc - 12)) ≤
      bumpF (1 / 2) ^ Fintype.card (LayerIdx (80 * Lc - 12)) := pow_le_pow_left₀ hc₂0 hc₂F _
  have e5 : c₂ ^ Fintype.card St ≤ (1 / 2) ^ Fintype.card St := pow_le_pow_left₀ hc₂0 hc₂h _
  have e6 : h ^ 13 ≤ (h / (Lc : ℝ) ^ (-Db)) ^ 13 := pow_le_pow_left₀ hh.le e2 _
  rw [← hcard, pow_add, pow_add]
  have := mul_le_mul (mul_le_mul (mul_le_mul e1 e6 (by positivity) (by positivity))
    (mul_le_mul e3 e4 (by positivity) (by positivity)) (by positivity) (by positivity)) e5
    (by positivity) (by positivity)
  have hcalc : h ^ 14 / 729 * (c₂ ^ Fintype.card (punctSet Lc) *
      c₂ ^ Fintype.card (LayerIdx (80 * Lc - 12)) * c₂ ^ Fintype.card St) =
      (h * h ^ 13 * (c₂ ^ Fintype.card (punctSet Lc) *
        c₂ ^ Fintype.card (LayerIdx (80 * Lc - 12))) *
        c₂ ^ Fintype.card St) / 729 := by ring
  rw [hcalc]
  calc _ ≤ (h / (Lc : ℝ) ^ (-D₁) * (h / (Lc : ℝ) ^ (-Db)) ^ 13 *
        (bumpF (1 / 2) ^ Fintype.card (punctSet Lc) *
          bumpF (1 / 2) ^ Fintype.card (LayerIdx (80 * Lc - 12))) *
        (1 / 2) ^ Fintype.card St) / 729 := by gcongr
    _ = _ := by ring

/-- The measure-theoretic core of §39.2.4 [step:SI4]: on the marked branch on `𝒟`, any
nonnegative function of the potentials off the centre, restricted to `|x_o| ≤ 7`, integrates to
at least `h¹⁴ c₂^m / 729` times its least integral over the cubes of side `h` centred in
`[-1, 1]^m`. -/
private theorem insertLower_core (Lc : ℕ) (hLc : 1 ≤ Lc) (D₁ D₂ Db : ℝ) (cc : CellChoice Lc)
    (d M h : ℝ) (hε : 0 < shellResp Lc cc.v₀ cc.E) (hε1 : shellResp Lc cc.v₀ cc.E ≤ 1)
    (hh : 0 < h) (hw1 : (Lc : ℝ) ^ (-D₂) ≤ 1)
    (hwh : 3 * h ≤ shellResp Lc cc.v₀ cc.E * (Lc : ℝ) ^ (-D₂))
    (ha : h ≤ (Lc : ℝ) ^ (-D₁)) (ha1 : (Lc : ℝ) ^ (-D₁) ≤ 1) (hb1 : (Lc : ℝ) ^ (-Db) ≤ 1)
    (hhb : h ≤ (Lc : ℝ) ^ (-Db))
    (hlay : Fintype.card (LayerIdx (80 * Lc - 12)) * (h / 2 + 5 * h) ≤ (Lc : ℝ) ^ (-Db) / 2)
    (hM : 8 ≤ M) (hMh : M * h ^ 2 ≤ 1) (hv₀ : ∀ x, |cc.v₀ x| ≤ 1)
    (hroot : ∀ (υ : ℝ) (ζ : punctSet Lc → ℝ) (b₀ : ℝ), |υ| ≤ (Lc : ℝ) ^ (-D₁) →
      (∀ x, |ζ x| ≤ jitterWidth Lc ((Lc : ℝ) ^ (-D₂)) (shellResp Lc cc.v₀ cc.E) x) →
      |b₀| ≤ 1 →
        |calRoot Lc (branchPot Lc cc.v₀ υ ζ) cc.E + shellResp Lc cc.v₀ cc.E ^ 2 * b₀ + d| ≤ 7)
    (H : (punctSet (8 * Lc) → ℝ) → ℝ≥0∞) (hH : Measurable H) (V : ℝ≥0∞)
    (hV : ∀ c : punctSet (8 * Lc) → ℝ, (∀ p, |c p| ≤ 1) →
      V ≤ ∫⁻ z in Set.univ.pi (fun p => Set.Icc (c p - h / 2) (c p + h / 2)), H z) :
    ENNReal.ofReal (h ^ 14 / 729 * min (bumpF (1 / 2)) (1 / 2) ^
        Fintype.card (punctSet (8 * Lc))) * V ≤
      ∫⁻ x, H (fun p => x (some p)) * {x : SqIdx (8 * Lc) → ℝ | |x none| ≤ 7}.indicator 1 x
        ∂(((cellMarked Lc D₁ D₂ Db cc).prod
          (Measure.pi fun _ : SqIdx (8 * Lc) => gaussianReal 0 (Real.toNNReal M⁻¹))).map
            fun p => sqPot Lc (rootShift Lc d p.1) p.2) := by
  obtain ⟨St, _, str, Asm, hmp, hpi, heq, hnone, hbox, hctr, hcard⟩ := insertLower_asm Lc hLc
  have hLpos : (0 : ℝ) < Lc := by exact_mod_cast hLc
  set ε := shellResp Lc cc.v₀ cc.E with hεdef
  set γ := gaussianReal 0 (Real.toNNReal M⁻¹)
  set Φ := fun p : CellCoord Lc × (SqIdx (8 * Lc) → ℝ) => sqPot Lc (rootShift Lc d p.1) p.2
  have hΦ : Measurable Φ := insertLower_sqPot_meas Lc d
  set π := fun x : SqIdx (8 * Lc) → ℝ => fun p : punctSet (8 * Lc) => x (some p)
  have hπ : Measurable π := measurable_pi_iff.2 fun p => measurable_pi_apply _
  have hcm : IsProbabilityMeasure (cellMarked Lc D₁ D₂ Db cc) := by
    have hw0 : 0 < (Lc : ℝ) ^ (-D₂) := Real.rpow_pos_of_pos hLpos _
    have hb0 : 0 < (Lc : ℝ) ^ (-Db) := Real.rpow_pos_of_pos hLpos _
    have ha0 : 0 < (Lc : ℝ) ^ (-D₁) := Real.rpow_pos_of_pos hLpos _
    have : ∀ x, IsProbabilityMeasure (bumpLaw (jitterWidth Lc ((Lc : ℝ) ^ (-D₂)) ε x)) := by
      intro x
      refine insertLower_bumpLaw_prob ?_
      unfold jitterWidth; split_ifs
      · exact mul_pos hε hw0
      · exact hw0
    have : IsProbabilityMeasure (bumpLaw 1) := insertLower_bumpLaw_prob one_pos
    have : IsProbabilityMeasure (bumpLaw ((Lc : ℝ) ^ (-Db))) := insertLower_bumpLaw_prob hb0
    have : IsProbabilityMeasure (unifLaw ((Lc : ℝ) ^ (-Db))) := insertLower_unif_prob hb0
    have : IsProbabilityMeasure (unifLaw ((Lc : ℝ) ^ (-D₁))) := insertLower_unif_prob ha0
    have : IsProbabilityMeasure (boundaryLaw (80 * Lc - 12) ((Lc : ℝ) ^ (-Db))) := by
      change IsProbabilityMeasure ((Measure.pi fun _ : LayerVar => unifLaw ((Lc : ℝ) ^ (-Db))).prod
        (Measure.pi fun _ : LayerIdx (80 * Lc - 12) => bumpLaw ((Lc : ℝ) ^ (-Db))))
      infer_instance
    unfold cellMarked markedLaw markedPrior
    infer_instance
  set ν := (cellMarked Lc D₁ D₂ Db cc).prod (Measure.pi fun _ : SqIdx (8 * Lc) => γ)
  -- Step A: the root
  have hA : ∀ᵐ x ∂(ν.map Φ), |x none| ≤ 7 := by
    have hS : MeasurableSet {x : SqIdx (8 * Lc) → ℝ | |x none| ≤ 7} :=
      measurableSet_le (by fun_prop) measurable_const
    rw [ae_map_iff hΦ.aemeasurable hS]
    have hy := insertLower_root_ae Lc hLc D₁ D₂ Db cc d hε hroot
    have := QuasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst (μ := cellMarked Lc D₁ D₂ Db cc)
        (ν := Measure.pi fun _ : SqIdx (8 * Lc) => γ)) hy
    filter_upwards [this] with p hp
    simp only [Φ, hnone, rootShift, Function.update_self]
    exact hp
  -- Step B, C
  have hBC : ∫⁻ x, H (π x) * {x : SqIdx (8 * Lc) → ℝ | |x none| ≤ 7}.indicator 1 x ∂(ν.map Φ) =
      ∫⁻ z, H z ∂((ν.map Φ).map π) := by
    rw [lintegral_map hH hπ]
    refine lintegral_congr_ae ?_
    filter_upwards [hA] with x hx
    rw [Set.indicator_of_mem (show x ∈ {x : SqIdx (8 * Lc) → ℝ | |x none| ≤ 7} from hx),
      Pi.one_apply, mul_one]
  rw [hBC]
  -- Step D: the law of the potentials off the centre
  set JL : CellCoord Lc → (punctSet Lc → ℝ) × (LayerIdx (80 * Lc - 12) → ℝ) :=
    fun y => (density_cellJ Lc y, density_cellL Lc y)
  have hJL : Measurable JL :=
    (measurable_pi_iff.2 fun x => measurable_pi_apply _).prodMk
      (measurable_pi_iff.2 fun q => measurable_pi_apply _)
  set sm : (SqIdx (8 * Lc) → ℝ) → St → ℝ := fun g t => g (str t)
  have hsm : Measurable sm := measurable_pi_iff.2 fun t => measurable_pi_apply _
  have hcomp : π ∘ Φ = Asm ∘ Prod.map JL sm := by
    funext p
    simp only [Function.comp_apply, π, Φ, Prod.map]
    rw [heq]
    have h1 : density_cellJ Lc (rootShift Lc d p.1) = density_cellJ Lc p.1 := by
      funext x; simp [density_cellJ, rootShift]
    have h2 : density_cellL Lc (rootShift Lc d p.1) = density_cellL Lc p.1 := by
      funext q; simp [density_cellL, rootShift]
    rw [h1, h2]
  have hγ : ∀ i : SqIdx (8 * Lc), IsProbabilityMeasure ((fun _ => γ) i) := fun _ => inferInstance
  have hlaw : (ν.map Φ).map π = (((cellMarked Lc D₁ D₂ Db cc).map JL).prod
      (Measure.pi fun _ : St => γ)).map Asm := by
    rw [Measure.map_map hπ hΦ, hcomp, ← Measure.map_map Asm.measurable (hJL.prodMap hsm),
      ← Measure.map_prod_map _ _ hJL hsm, hpi _ hγ]
  rw [hlaw]
  have hJLlaw : (cellMarked Lc D₁ D₂ Db cc).map JL = (markedPrior Lc D₁ D₂ Db ε).map
      (fun X => (branchPot Lc cc.v₀ X.1 X.2.1, density_layerOf cc.fr X.2.2.2.1 X.2.2.2.2)) := by
    unfold cellMarked markedLaw
    rw [Measure.map_map hJL (insertLower_slotCoord_meas Lc),
      Measure.map_map (hJL.comp (insertLower_slotCoord_meas Lc))
        (insertLower_markedSample_meas Lc cc.fr cc.v₀ cc.E)]
    rfl
  rw [hJLlaw]
  -- Step E: lower bounds
  have hP := insertLower_prior_low Lc cc.fr cc.v₀ D₁ D₂ Db ε h hLc hε hε1 hh hw1 hwh ha hb1 hhb
    hlay
  have hG := insertLower_gaussPi_low (ι := St) hM hMh
  set cX := ENNReal.ofReal (h / (Lc : ℝ) ^ (-D₁)) *
      (ENNReal.ofReal (bumpF (1 / 2) ^ Fintype.card (punctSet Lc)) *
        ((ENNReal.ofReal (h / (Lc : ℝ) ^ (-Db))) ^ Fintype.card LayerVar *
          (ENNReal.ofReal (bumpF (1 / 2) ^ Fintype.card (LayerIdx (80 * Lc - 12))) *
            ENNReal.ofReal (1 / 729))))
  set cS := ENNReal.ofReal ((1 / 2) ^ Fintype.card St)
  set Qζ := Set.univ.pi fun x => Set.Icc (cc.v₀ x - h / 2) (cc.v₀ x + h / 2)
  set Qβ := Set.univ.pi fun _ : LayerIdx (80 * Lc - 12) => Set.Icc (-(h / 2)) (h / 2)
  set Qs := Set.univ.pi fun _ : St => Set.Icc (-(h / 2)) (h / 2)
  have hprod := insertLower_prod_low cX cS (Qζ ×ˢ Qβ) Qs hP hG
  -- Step F: through the coordinate permutation
  set ctr := Asm ((cc.v₀, 0), 0)
  set Q := Set.univ.pi fun p => Set.Icc (ctr p - h / 2) (ctr p + h / 2)
  have hQ : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hsub : ⇑Asm ⁻¹' Q ⊆ (Qζ ×ˢ Qβ) ×ˢ Qs := by
    intro z hz
    have hz' : ∀ p, |Asm z p - ctr p| ≤ h / 2 := fun p => by
      have := hz p (Set.mem_univ p)
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    obtain ⟨h1, h2, h3⟩ := hbox cc.v₀ (h / 2) z hz'
    refine ⟨⟨fun x _ => ?_, fun q _ => ?_⟩, fun t _ => ?_⟩
    · have := abs_le.1 (h1 x); constructor <;> linarith [this.1, this.2]
    · exact abs_le.1 (h2 q)
    · exact abs_le.1 (h3 t)
  have hAsmlow := insertLower_map_low volume volume Asm.measurable 1
    (by rw [hmp.map_eq, one_smul]) hQ hsub
  rw [one_smul] at hAsmlow
  have hfinal : (cX * cS) • volume.restrict Q ≤ (((markedPrior Lc D₁ D₂ Db ε).map
      (fun X => (branchPot Lc cc.v₀ X.1 X.2.1, density_layerOf cc.fr X.2.2.2.1 X.2.2.2.2))).prod
        (Measure.pi fun _ : St => γ)).map Asm := by
    calc (cX * cS) • volume.restrict Q
        ≤ (cX * cS) • (volume.restrict ((Qζ ×ˢ Qβ) ×ˢ Qs)).map Asm :=
          insertLower_smul_mono hAsmlow _
      _ = ((cX * cS) • volume.restrict ((Qζ ×ˢ Qβ) ×ˢ Qs)).map Asm := by
          rw [Measure.map_smul _ Asm.measurable.aemeasurable]
      _ ≤ _ := Measure.map_mono hprod Asm.measurable
  -- Step G
  have hctr1 : ∀ p, |ctr p| ≤ 1 := hctr cc.v₀ 1 zero_le_one hv₀
  calc ENNReal.ofReal (h ^ 14 / 729 * min (bumpF (1 / 2)) (1 / 2) ^
        Fintype.card (punctSet (8 * Lc))) * V ≤ (cX * cS) * V := by
        gcongr
        exact insertLower_const_le Lc D₁ Db h hLc hh ha1 hb1 hcard
    _ ≤ (cX * cS) * ∫⁻ z in Q, H z := by gcongr; exact hV ctr hctr1
    _ = ∫⁻ z, H z ∂((cX * cS) • volume.restrict Q) := by
        rw [lintegral_smul_measure, smul_eq_mul]
    _ ≤ _ := lintegral_mono' hfinal le_rfl

/-! ### The lower bound at fixed parameters -/

/-- §39.2.4 [step:SI4] at fixed parameters: for a site `y` of the rim, the mean of `|v_o|²` on
the marked branch is at least `h¹⁴ c₂^m / 729 · (h³/(12(2 + h²)))^m |b_y|² / K²`, where `K` bounds
the determinant of the eliminated matrix on the support. -/
private theorem insertLower_fixed (Lc : ℕ) (hLc : 1 ≤ Lc) (D₁ D₂ Db : ℝ) (cc : CellChoice Lc)
    (hE : |cc.E| ≤ 4) (fr : LayerFrame) {δ : ℝ} (hδ : 0 < δ)
    (T : Matrix (LayerIdx (80 * (8 * Lc) - 12)) (LayerIdx (80 * (8 * Lc) - 12)) ℂ)
    (hT : AbsorbsOn T 1 δ) (k : LayerIdx (80 * (8 * Lc) - 12) → ℂ)
    (β : LayerIdx (80 * (8 * Lc) - 12) → ℝ)
    (h𝒯 : IsUnit (T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ))).det) {t : ℝ} (ht : 0 ≤ t)
    (hres : resOpLe (layerProj fr * (T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ)))⁻¹ *
      layerProj fr) t)
    (D : SqIdx (8 * Lc) → ℝ) (hD : ∀ i, δ ≤ D i ∧ D i ≤ 3)
    (d M h : ℝ) (hε : 0 < shellResp Lc cc.v₀ cc.E) (hε1 : shellResp Lc cc.v₀ cc.E ≤ 1)
    (hh : 0 < h) (hh1 : h ≤ 1) (hw1 : (Lc : ℝ) ^ (-D₂) ≤ 1)
    (hwh : 3 * h ≤ shellResp Lc cc.v₀ cc.E * (Lc : ℝ) ^ (-D₂))
    (ha : h ≤ (Lc : ℝ) ^ (-D₁)) (ha1 : (Lc : ℝ) ^ (-D₁) ≤ 1) (hb1 : (Lc : ℝ) ^ (-Db) ≤ 1)
    (hhb : h ≤ (Lc : ℝ) ^ (-Db))
    (hlay : Fintype.card (LayerIdx (80 * Lc - 12)) * (h / 2 + 5 * h) ≤ (Lc : ℝ) ^ (-Db) / 2)
    (hM : 8 ≤ M) (hMh : M * h ^ 2 ≤ 1) (hv₀ : ∀ x, |cc.v₀ x| ≤ 1)
    (hroot : ∀ (υ : ℝ) (ζ : punctSet Lc → ℝ) (b₀ : ℝ), |υ| ≤ (Lc : ℝ) ^ (-D₁) →
      (∀ x, |ζ x| ≤ jitterWidth Lc ((Lc : ℝ) ^ (-D₂)) (shellResp Lc cc.v₀ cc.E) x) →
      |b₀| ≤ 1 →
        |calRoot Lc (branchPot Lc cc.v₀ υ ζ) cc.E + shellResp Lc cc.v₀ cc.E ^ 2 * b₀ + d| ≤ 7)
    (y : punctSet (8 * Lc)) (hy : (y : Plane) ∈ rimSet (8 * Lc)) :
    ENNReal.ofReal (h ^ 14 / 729 * min (bumpF (1 / 2)) (1 / 2) ^
        Fintype.card (punctSet (8 * Lc)) *
      (h ^ Fintype.card (punctSet (8 * Lc)) *
        (h ^ 2 / (12 * (1 + 1 ^ 2 + h ^ 2))) ^ Fintype.card (punctSet (8 * Lc)) *
          ‖insertLower_src (8 * Lc) T β k (some y)‖ ^ 2) /
      (((Fintype.card (SqIdx (8 * Lc))).factorial : ℝ) *
        (15 + Fintype.card (LayerIdx (80 * (8 * Lc) - 12)) * t) ^
          Fintype.card (SqIdx (8 * Lc))) ^ 2) ≤
      ∫⁻ x, ENNReal.ofReal (‖localSol (8 * Lc) x cc.E D T β k (Sum.inl none)‖ ^ 2)
        ∂(((cellMarked Lc D₁ D₂ Db cc).prod
          (Measure.pi fun _ : SqIdx (8 * Lc) => gaussianReal 0 (Real.toNNReal M⁻¹))).map
            fun p => sqPot Lc (rootShift Lc d p.1) p.2) := by
  classical
  have hL : 1 ≤ 8 * Lc := by omega
  set S := insertLower_schur (8 * Lc) cc.E D T β
  set b := insertLower_src (8 * Lc) T β k
  set m := Fintype.card (punctSet (8 * Lc))
  set K : ℝ := ((Fintype.card (SqIdx (8 * Lc))).factorial : ℝ) *
    (15 + Fintype.card (LayerIdx (80 * (8 * Lc) - 12)) * t) ^ Fintype.card (SqIdx (8 * Lc))
    with hKdef
  have hB0 : 0 < 15 + (Fintype.card (LayerIdx (80 * (8 * Lc) - 12)) : ℝ) * t := by positivity
  have hK0 : 0 < K := by positivity
  obtain ⟨P', hP'eq, hP'aff, hP'coef⟩ := insertLower_numer_drop S b
  obtain ⟨μ, hμ⟩ := insertLower_coeff (8 * Lc) hL cc.E D T β k y hy
  obtain ⟨μ', hμ'⟩ := hP'coef μ
  have hbP : ‖b (some y)‖ ≤ ‖P'.coeff μ'‖ := hμ ▸ hμ'
  set q := h ^ 2 / (12 * (1 + 1 ^ 2 + h ^ 2))
  set cst := h ^ 14 / 729 * min (bumpF (1 / 2)) (1 / 2) ^ m
  have hc₂ : 0 ≤ min (bumpF (1 / 2)) (1 / 2) := le_min insertLower_bumpF_half.1.le (by norm_num)
  have hcst : 0 ≤ cst := by positivity
  have hq : 0 ≤ q := by positivity
  set Box7 := {z : punctSet (8 * Lc) → ℝ | ∀ p, |z p| ≤ 7}
  have hBox7 : MeasurableSet Box7 := by
    have : Box7 = ⋂ p, {z : punctSet (8 * Lc) → ℝ | |z p| ≤ 7} := by ext z; simp [Box7]
    rw [this]
    exact MeasurableSet.iInter fun p => measurableSet_le (by fun_prop) measurable_const
  set H : (punctSet (8 * Lc) → ℝ) → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (‖MvPolynomial.eval (fun p => ((z p : ℝ) : ℂ)) P'‖ ^ 2) * Box7.indicator 1 z
  have hHm : Measurable H := by
    refine Measurable.mul ?_ ((measurable_const.indicator hBox7))
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    exact ((MvPolynomial.continuous_eval P').comp
      (continuous_pi fun p => Complex.continuous_ofReal.comp (continuous_apply p))).norm.pow 2
  set V := ENNReal.ofReal (h ^ m * q ^ m * ‖P'.coeff μ'‖ ^ 2)
  have hV : ∀ c : punctSet (8 * Lc) → ℝ, (∀ p, |c p| ≤ 1) →
      V ≤ ∫⁻ z in Set.univ.pi (fun p => Set.Icc (c p - h / 2) (c p + h / 2)), H z := by
    intro c hc
    have hg := insertLower_gram P' hP'aff c 1 h hh hc μ'
    refine hg.trans (le_of_eq ?_)
    refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Icc) ?_
    intro z hz
    have hz7 : z ∈ Box7 := fun p => by
      have h1 := hz p (Set.mem_univ p)
      have h2 := abs_le.1 (hc p)
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
    simp only [H, Set.indicator_of_mem hz7, Pi.one_apply, mul_one]
  have hcore := insertLower_core Lc hLc D₁ D₂ Db cc d M h hε hε1 hh hw1 hwh ha ha1 hb1 hhb hlay
    hM hMh hv₀ hroot H hHm V hV
  have hpt : ∀ x : SqIdx (8 * Lc) → ℝ,
      H (fun p => x (some p)) * {x : SqIdx (8 * Lc) → ℝ | |x none| ≤ 7}.indicator 1 x *
        ENNReal.ofReal (1 / K ^ 2) ≤
      ENNReal.ofReal (‖localSol (8 * Lc) x cc.E D T β k (Sum.inl none)‖ ^ 2) := by
    intro x
    by_cases hx : ∀ i, |x i| ≤ 7
    · have h1 : (fun p => x (some p)) ∈ Box7 := fun p => hx (some p)
      have h2 : x ∈ {x : SqIdx (8 * Lc) → ℝ | |x none| ≤ 7} := hx none
      simp only [H, Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hU := insertLower_local_unit (8 * Lc) x cc.E D T β hδ hT fun a => (hD a).1
      have hdet : ‖(S + Matrix.diagonal fun i => ((x i : ℝ) : ℂ)).det‖ ≤ K :=
        insertLower_det_le _ _ fun i j => insertLower_entry_le (8 * Lc) hL fr cc.E hE D
          (fun i => ⟨hδ.le.trans (hD i).1, (hD i).2⟩) T β ht hres x hx i j
      have := insertLower_pointwise (8 * Lc) x cc.E D T β k P' hP'eq h𝒯 hU hdet
      calc ‖MvPolynomial.eval (fun p => ((x (some p) : ℝ) : ℂ)) P'‖ ^ 2 * (1 / K ^ 2)
          = ‖MvPolynomial.eval (fun y => ((x (some y) : ℝ) : ℂ)) P'‖ ^ 2 / K ^ 2 := by ring
        _ ≤ _ := this
    · push Not at hx
      obtain ⟨i, hi⟩ := hx
      have : H (fun p => x (some p)) *
          {x : SqIdx (8 * Lc) → ℝ | |x none| ≤ 7}.indicator 1 x = 0 := by
        rcases i with _ | p
        · rw [Set.indicator_of_notMem (show x ∉ {x : SqIdx (8 * Lc) → ℝ | |x none| ≤ 7} from
            fun h' => absurd h' (not_le.2 hi)), mul_zero]
        · have : (fun p => x (some p)) ∉ Box7 := fun h' => absurd (h' p) (not_le.2 hi)
          simp only [H, Set.indicator_of_notMem this, mul_zero, zero_mul]
      rw [this, zero_mul]
      exact zero_le
  calc ENNReal.ofReal (cst * (h ^ m * q ^ m * ‖b (some y)‖ ^ 2) / K ^ 2)
      ≤ ENNReal.ofReal cst * V * ENNReal.ofReal (1 / K ^ 2) := by
        rw [← ENNReal.ofReal_mul hcst, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have : ‖b (some y)‖ ^ 2 ≤ ‖P'.coeff μ'‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbP 2
        rw [div_eq_mul_one_div _ (K ^ 2)]
        gcongr
    _ ≤ (∫⁻ x, H (fun p => x (some p)) * {x : SqIdx (8 * Lc) → ℝ | |x none| ≤ 7}.indicator 1 x
          ∂(((cellMarked Lc D₁ D₂ Db cc).prod
            (Measure.pi fun _ : SqIdx (8 * Lc) => gaussianReal 0 (Real.toNNReal M⁻¹))).map
              fun p => sqPot Lc (rootShift Lc d p.1) p.2)) * ENNReal.ofReal (1 / K ^ 2) := by
        gcongr
    _ = ∫⁻ x, H (fun p => x (some p)) * {x : SqIdx (8 * Lc) → ℝ | |x none| ≤ 7}.indicator 1 x *
          ENNReal.ofReal (1 / K ^ 2)
          ∂(((cellMarked Lc D₁ D₂ Db cc).prod
            (Measure.pi fun _ : SqIdx (8 * Lc) => gaussianReal 0 (Real.toNNReal M⁻¹))).map
              fun p => sqPot Lc (rootShift Lc d p.1) p.2) :=
        (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ _ := lintegral_mono hpt


/-! ### Counting and scales -/

/-- The punctured cell has at most `(20L + 1)²` sites. -/
private theorem insertLower_card_punct (L : ℕ) : Fintype.card (punctSet L) ≤ (20 * L + 1) ^ 2 := by
  rw [Fintype.card_coe]
  unfold punctSet cellSet
  refine (Finset.card_erase_le).trans ((Finset.card_filter_le _ _).trans ?_)
  rw [Finset.card_product, Int.card_Icc, sq]
  have : ((10 * (L : ℤ) + 1 - -(10 * (L : ℤ))).toNat) = 20 * L + 1 := by omega
  rw [this]

/-- The exterior layer has `80 L` coordinates. -/
private theorem insertLower_card_layer (L : ℕ) (hL : 1 ≤ L) :
    Fintype.card (LayerIdx (80 * L - 12)) = 80 * L := by
  simp only [LayerIdx, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
  omega

/-- The scales of (37.1) [ph:scales]: `M ≤ L_c⁵`, `L_c⁴/16 ≤ P`, and `L_c ≥ Λ` once `M ≥ Λ⁵`. -/
private theorem insertLower_cellSide (M : ℝ) (hM : 1 ≤ M) :
    M ≤ (cellSide M : ℝ) ^ 5 ∧ (cellSide M : ℝ) ^ 4 / 16 ≤ transP M ∧
      ∀ Λ : ℝ, 0 ≤ Λ → Λ ^ 5 ≤ M → Λ ≤ cellSide M := by
  have hM0 : 0 ≤ M := by linarith
  set r := M ^ (1 / 5 : ℝ) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hM0 _
  have hr1 : 1 ≤ r := Real.one_le_rpow hM (by norm_num)
  have hr5 : r ^ 5 = M := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hM0]; norm_num
  have hrL : r ≤ cellSide M := Nat.le_ceil r
  have hLr : (cellSide M : ℝ) < r + 1 := Nat.ceil_lt_add_one hr0
  refine ⟨?_, ?_, ?_⟩
  · calc M = r ^ 5 := hr5.symm
      _ ≤ _ := pow_le_pow_left₀ hr0 hrL 5
  · have h1 : (cellSide M : ℝ) ^ 4 ≤ (2 * r) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 4
    have h2 : r ^ 4 = M ^ (4 / 5 : ℝ) := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hM0]; norm_num
    have h3 : M ^ (4 / 5 : ℝ) ≤ transP M := by
      rw [transP_eq_rpow (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
    calc (cellSide M : ℝ) ^ 4 / 16 ≤ (2 * r) ^ 4 / 16 := by gcongr
      _ = r ^ 4 := by ring
      _ ≤ _ := h2 ▸ h3
  · intro Λ hΛ hΛM
    refine le_trans ?_ hrL
    by_contra hlt
    push Not at hlt
    have : r ^ 5 < Λ ^ 5 := pow_lt_pow_left₀ hlt hr0 (by norm_num)
    linarith

/-- `L^{-(a+e)} ≤ L^{-a} / Lⁿ` for `n ≤ e`. -/
private theorem insertLower_rpow_split {Lc : ℝ} (hL : 1 ≤ Lc) (a e : ℝ) (n : ℕ)
    (he : (n : ℝ) ≤ e) : Lc ^ (-(a + e)) ≤ Lc ^ (-a) / Lc ^ n := by
  have hL0 : 0 < Lc := by linarith
  rw [neg_add, Real.rpow_add hL0, div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg hL0.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by linarith))
    (Real.rpow_nonneg hL0.le _)

/-- The source `b` of §39.2.4 [step:SI4] vanishes off the rim `Z`. -/
private theorem insertLower_src_rim (L : ℕ) (hL : 1 ≤ L)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (β : LayerIdx (80 * L - 12) → ℝ) (k : LayerIdx (80 * L - 12) → ℂ) (j : SqIdx L)
    (hj : insertLower_src L T β k j ≠ 0) :
    ∃ y : punctSet L, j = some y ∧ (y : Plane) ∈ rimSet L := by
  have hrim : sqPlane L j ∈ rimSet L := by
    by_contra hn
    apply hj
    simp only [insertLower_src, Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      insertLower_coupling_zero L hL j hn, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero,
      neg_zero]
  rcases j with _ | y
  · exfalso
    simp only [sqPlane, rimSet, Finset.mem_filter] at hrim
    have := hrim.2
    simp [planeDist] at this
    omega
  · exact ⟨y, rfl, hrim⟩

/-- The exponent count of §39.2.4 [step:SI4]: with `m + 1 ≤ 26000 L²` and `P ≥ L⁴/16`, the
losses `O(m L)` are beaten by `εP` once `L ≥ 16A/ε`. -/
private theorem insertLower_expo {Lc n1 m a₁ ℓ Cb ε P A : ℝ} (hL1 : 1 ≤ Lc)
    (hn : n1 ≤ 26000 * Lc ^ 2)
    (hmn : m + 1 = n1) (ha₁0 : 0 ≤ a₁) (hℓ0 : 0 ≤ ℓ) (hCb : 0 ≤ Cb) (hε : 0 < ε)
    (hA : A = 7 + 26000 * (35 + 2 * (3 + 5 * Cb) + 17 * a₁ + ℓ))
    (hLA : 16 * A / ε ≤ Lc) (hP : Lc ^ 4 / 16 ≤ P) :
    -(ε * P) + (n1 + 7) + 2 * n1 * (17 + (3 + 5 * Cb) * Lc) ≤
      -(a₁ * Lc * (14 + 3 * m) + m * ℓ) := by
  have hL0 : 0 ≤ Lc := by linarith
  have hL3 : Lc ^ 2 ≤ Lc ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL13 : 1 ≤ Lc ^ 3 := one_le_pow₀ hL1
  have hn13 : n1 * Lc ≤ 26000 * Lc ^ 3 := by
    calc n1 * Lc ≤ 26000 * Lc ^ 2 * Lc := mul_le_mul_of_nonneg_right hn hL0
      _ = 26000 * Lc ^ 3 := by ring
  have hn1L : n1 ≤ 26000 * Lc ^ 3 := hn.trans (by linarith)
  have hmL : m ≤ 26000 * Lc ^ 3 := by linarith
  have hmLc : m * Lc ≤ 26000 * Lc ^ 3 := by
    calc m * Lc ≤ n1 * Lc := mul_le_mul_of_nonneg_right (by linarith) hL0
      _ ≤ _ := hn13
  have e1 : a₁ * Lc * 14 ≤ 26000 * 14 * a₁ * Lc ^ 3 := by
    have : Lc ≤ Lc ^ 3 := by nlinarith
    nlinarith
  have e2 : a₁ * Lc * (3 * m) ≤ 3 * a₁ * (26000 * Lc ^ 3) := by
    have := mul_le_mul_of_nonneg_left hmLc ha₁0
    nlinarith
  have e3 : m * ℓ ≤ 26000 * Lc ^ 3 * ℓ := mul_le_mul_of_nonneg_right hmL hℓ0
  have e4 : 2 * n1 * ((3 + 5 * Cb) * Lc) ≤ 2 * (3 + 5 * Cb) * (26000 * Lc ^ 3) := by
    have h35 : 0 ≤ 3 + 5 * Cb := by positivity
    have := mul_le_mul_of_nonneg_left hn13 h35
    nlinarith
  have e5 : 2 * n1 * 17 ≤ 34 * (26000 * Lc ^ 3) := by linarith
  have hsum : (n1 + 7) + 2 * n1 * (17 + (3 + 5 * Cb) * Lc) + (a₁ * Lc * (14 + 3 * m) + m * ℓ) ≤
      A * Lc ^ 3 := by
    rw [hA]
    have : 2 * n1 * (17 + (3 + 5 * Cb) * Lc) = 2 * n1 * 17 + 2 * n1 * ((3 + 5 * Cb) * Lc) := by
      ring
    rw [this]
    have : a₁ * Lc * (14 + 3 * m) = a₁ * Lc * 14 + a₁ * Lc * (3 * m) := by ring
    rw [this]
    have hℓ3 : 0 ≤ ℓ * Lc ^ 3 := by positivity
    have ha3 : 0 ≤ a₁ * Lc ^ 3 := by positivity
    nlinarith
  have hεP : A * Lc ^ 3 ≤ ε * P := by
    have : A ≤ ε * Lc / 16 := by
      rw [div_le_iff₀ hε] at hLA; linarith
    have hL3' : 0 ≤ Lc ^ 3 := by positivity
    calc A * Lc ^ 3 ≤ ε * Lc / 16 * Lc ^ 3 := by gcongr
      _ = ε * (Lc ^ 4 / 16) := by ring
      _ ≤ ε * P := by gcongr
  linarith

/-- The asymptotics of §39.2.4 [step:SI4]: for `L ≥ L₁(ε)`, with `h = ε_c L^{-K'}`,
`e^{-εP} (m+1) · 729 · K² ≤ h¹⁴ c₂^m h^m (h²/(12(2 + h²)))^m`, where
`K = (m+1)! (15 + n M^{C_b})^{m+1}`. -/
private theorem insertLower_asymp (C K' Cb c₂ ε : ℝ) (hC : 0 ≤ C) (hK' : 0 ≤ K') (hCb : 0 ≤ Cb)
    (hc₂ : 0 < c₂) (hc₂1 : c₂ ≤ 1) (hε : 0 < ε) :
    ∃ L₁ : ℝ, 1 ≤ L₁ ∧ ∀ (Lc M P εc nB : ℝ) (m : ℕ), L₁ ≤ Lc → 1 ≤ M → M ≤ Lc ^ 5 →
      Lc ^ 4 / 16 ≤ P → Real.exp (-(C * Lc ^ (1 / 10 : ℝ))) ≤ εc → εc ≤ 1 →
      ((m : ℝ) + 1) ≤ 26000 * Lc ^ 2 → 0 ≤ nB → nB ≤ 640 * Lc →
      Real.exp (-(ε * P)) * (((m + 1 : ℕ) : ℝ) * 729 *
        (((m + 1).factorial : ℝ) * (15 + nB * M ^ Cb) ^ (m + 1)) ^ 2) ≤
      (εc * Lc ^ (-K')) ^ 14 * c₂ ^ m * ((εc * Lc ^ (-K')) ^ m *
        ((εc * Lc ^ (-K')) ^ 2 / (12 * (1 + 1 ^ 2 + (εc * Lc ^ (-K')) ^ 2))) ^ m) := by
  set ℓ := Real.log (36 / c₂) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by rw [le_div_iff₀ hc₂]; linarith)
  set a₁ := C + K' with ha₁
  have ha₁0 : 0 ≤ a₁ := by positivity
  set A : ℝ := 7 + 26000 * (35 + 2 * (3 + 5 * Cb) + 17 * a₁ + ℓ) with hAdef
  have hA : 0 ≤ A := by positivity
  refine ⟨max 1 (16 * A / ε), le_max_left _ _, ?_⟩
  intro Lc M P εc nB m hL hM1 hM5 hP hεc hεc1 hn hnB0 hnB
  have hL1 : 1 ≤ Lc := (le_max_left _ _).trans hL
  have hL0 : 0 < Lc := by linarith
  have hLA : 16 * A / ε ≤ Lc := (le_max_right _ _).trans hL
  set h := εc * Lc ^ (-K') with hhdef
  have hεc0 : 0 < εc := lt_of_lt_of_le (Real.exp_pos _) hεc
  have hLK : 0 < Lc ^ (-K') := Real.rpow_pos_of_pos hL0 _
  have hh0 : 0 < h := mul_pos hεc0 hLK
  have hLK1 : Lc ^ (-K') ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hh1 : h ≤ 1 := by
    calc h ≤ 1 * 1 := mul_le_mul hεc1 hLK1 hLK.le zero_le_one
      _ = 1 := by ring
  have hlogL : Real.log Lc ≤ Lc := (Real.log_le_sub_one_of_pos hL0).trans (by linarith)
  have hlogL0 : 0 ≤ Real.log Lc := Real.log_nonneg hL1
  have hpow01 : Lc ^ (1 / 10 : ℝ) ≤ Lc := by
    calc Lc ^ (1 / 10 : ℝ) ≤ Lc ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = Lc := Real.rpow_one Lc
  -- lower bound for h
  have hhlow : Real.exp (-(a₁ * Lc)) ≤ h := by
    have e1 : Real.exp (-(C * Lc)) ≤ εc :=
      (Real.exp_le_exp.2 (by nlinarith)).trans hεc
    have e2 : Real.exp (-(K' * Lc)) ≤ Lc ^ (-K') := by
      rw [Real.rpow_def_of_pos hL0]
      exact Real.exp_le_exp.2 (by nlinarith)
    calc Real.exp (-(a₁ * Lc)) = Real.exp (-(C * Lc)) * Real.exp (-(K' * Lc)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ εc * Lc ^ (-K') := mul_le_mul e1 e2 (Real.exp_pos _).le hεc0.le
  -- the right side is at least exp(-X)
  set X := a₁ * Lc * (14 + 3 * m) + m * ℓ with hX
  have hRHS : Real.exp (-X) ≤
      h ^ 14 * c₂ ^ m * (h ^ m * (h ^ 2 / (12 * (1 + 1 ^ 2 + h ^ 2))) ^ m) := by
    have hq : h ^ 2 / 36 ≤ h ^ 2 / (12 * (1 + 1 ^ 2 + h ^ 2)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith
    have e1 : h ^ 14 * c₂ ^ m * (h ^ m * (h ^ 2 / 36) ^ m) ≤
        h ^ 14 * c₂ ^ m * (h ^ m * (h ^ 2 / (12 * (1 + 1 ^ 2 + h ^ 2))) ^ m) := by
      gcongr
    refine le_trans ?_ e1
    have e2 : h ^ 14 * c₂ ^ m * (h ^ m * (h ^ 2 / 36) ^ m) =
        h ^ (14 + 3 * m) * (c₂ / 36) ^ m := by
      rw [div_pow, div_pow, pow_add, pow_mul]; ring
    rw [e2]
    have e3 : Real.exp (-(a₁ * Lc)) ^ (14 + 3 * m) ≤ h ^ (14 + 3 * m) :=
      pow_le_pow_left₀ (Real.exp_pos _).le hhlow _
    have e4 : c₂ / 36 = Real.exp (-ℓ) := by
      rw [hℓ, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rw [e4]
    calc Real.exp (-X) = Real.exp (-(a₁ * Lc)) ^ (14 + 3 * m) * Real.exp (-ℓ) ^ m := by
          rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, hX]
          congr 1; push_cast; ring
      _ ≤ _ := by gcongr
  -- the left side is at most exp(-εP + Y)
  set n1 : ℝ := (m : ℝ) + 1 with hn1
  have hn1' : (((m + 1 : ℕ) : ℝ)) = n1 := by push_cast; rfl
  have hMCb : M ^ Cb ≤ Real.exp (5 * Cb * Lc) := by
    calc M ^ Cb ≤ (Lc ^ 5) ^ Cb := Real.rpow_le_rpow (by linarith) hM5 hCb
      _ = Lc ^ (5 * Cb) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
      _ = Real.exp (Real.log Lc * (5 * Cb)) := Real.rpow_def_of_pos hL0 _
      _ ≤ Real.exp (5 * Cb * Lc) := Real.exp_le_exp.2 (by nlinarith)
  have hLe : Lc ≤ Real.exp Lc := by linarith [Real.add_one_le_exp Lc]
  have hMCb1 : 1 ≤ M ^ Cb := Real.one_le_rpow hM1 hCb
  have hE1 : 1 ≤ Real.exp (5 * Cb * Lc) := Real.one_le_exp (by positivity)
  set Y := 17 + (3 + 5 * Cb) * Lc with hY
  have hB : n1 * (15 + nB * M ^ Cb) ≤ Real.exp Y := by
    have b1 : 15 + nB * M ^ Cb ≤ 655 * Lc * Real.exp (5 * Cb * Lc) := by
      have : nB * M ^ Cb ≤ 640 * Lc * Real.exp (5 * Cb * Lc) :=
        mul_le_mul hnB hMCb (by positivity) (by positivity)
      nlinarith
    have b2 : Lc ^ 3 ≤ Real.exp (3 * Lc) := by
      rw [show 3 * Lc = Lc + Lc + Lc by ring, Real.exp_add, Real.exp_add]
      calc Lc ^ 3 = Lc * Lc * Lc := by ring
        _ ≤ _ := by gcongr
    have b3 : (2 * 10 ^ 7 : ℝ) ≤ Real.exp 17 := by
      have := Real.exp_one_gt_d9
      calc (2 * 10 ^ 7 : ℝ) ≤ 2.7182818283 ^ 17 := by norm_num
        _ ≤ Real.exp 1 ^ 17 := by gcongr
        _ = Real.exp 17 := by rw [← Real.exp_natCast_mul]; norm_num
    calc n1 * (15 + nB * M ^ Cb) ≤ 26000 * Lc ^ 2 * (655 * Lc * Real.exp (5 * Cb * Lc)) :=
          mul_le_mul hn b1 (by positivity) (by positivity)
      _ ≤ 2 * 10 ^ 7 * Lc ^ 3 * Real.exp (5 * Cb * Lc) := by
          have : 0 ≤ Lc ^ 3 * Real.exp (5 * Cb * Lc) := by positivity
          nlinarith
      _ ≤ Real.exp 17 * Real.exp (3 * Lc) * Real.exp (5 * Cb * Lc) := by gcongr
      _ = Real.exp Y := by rw [← Real.exp_add, ← Real.exp_add, hY]; congr 1; ring
  have hfact : (((m + 1).factorial : ℕ) : ℝ) ≤ n1 ^ (m + 1) := by
    rw [← hn1']; exact_mod_cast Nat.factorial_le_pow (m + 1)
  have hK : ((((m + 1).factorial : ℕ) : ℝ) * (15 + nB * M ^ Cb) ^ (m + 1)) ^ 2 ≤
      Real.exp (2 * n1 * Y) := by
    have : (((m + 1).factorial : ℕ) : ℝ) * (15 + nB * M ^ Cb) ^ (m + 1) ≤
        Real.exp Y ^ (m + 1) := by
      calc _ ≤ n1 ^ (m + 1) * (15 + nB * M ^ Cb) ^ (m + 1) := by gcongr
        _ = (n1 * (15 + nB * M ^ Cb)) ^ (m + 1) := (mul_pow _ _ _).symm
        _ ≤ _ := by gcongr
    calc _ ≤ (Real.exp Y ^ (m + 1)) ^ 2 := by gcongr
      _ = Real.exp (2 * n1 * Y) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, hn1]; congr 1; push_cast; ring
  have h729 : n1 * 729 ≤ Real.exp (n1 + 7) := by
    have c1 : n1 ≤ Real.exp n1 := by linarith [Real.add_one_le_exp n1]
    have c2 : (729 : ℝ) ≤ Real.exp 7 := by
      have := Real.exp_one_gt_d9
      calc (729 : ℝ) ≤ 2.7182818283 ^ 7 := by norm_num
        _ ≤ Real.exp 1 ^ 7 := by gcongr
        _ = Real.exp 7 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [Real.exp_add]
    exact mul_le_mul c1 c2 (by norm_num) (Real.exp_pos _).le
  have hLHS : Real.exp (-(ε * P)) * (((m + 1 : ℕ) : ℝ) * 729 *
      (((m + 1).factorial : ℝ) * (15 + nB * M ^ Cb) ^ (m + 1)) ^ 2) ≤
      Real.exp (-(ε * P) + (n1 + 7) + 2 * n1 * Y) := by
    rw [hn1', Real.exp_add, Real.exp_add, mul_assoc (Real.exp _)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul h729 hK (by positivity) (Real.exp_pos _).le)
      (Real.exp_pos _).le
  suffices hfin : -(ε * P) + (n1 + 7) + 2 * n1 * Y ≤ -X from
    hLHS.trans ((Real.exp_le_exp.2 hfin).trans hRHS)
  exact insertLower_expo hL1 hn rfl ha₁0 hℓ0 hCb hε hAdef hLA hP

set_option maxHeartbeats 300000 in
-- the proof elaborates the whole parameter bookkeeping in one declaration
/-- The bound of §39.2.4 [step:SI4], without the cutoff. -/
private theorem insertLower_bound (κ C₀ C c D₁ D₂ Db Cb : ℝ)
    (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hD₂ : 2 * C₀ + 5 ≤ D₂) (hDb : 4 ≤ Db) (hCb : 0 < Cb) :
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ cc : CellChoice (cellSide M),
      CellAdmissible κ C₀ C c M cc → ∀ (fr : LayerFrame) (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ T : Matrix (LayerIdx (80 * (8 * cellSide M) - 12))
        (LayerIdx (80 * (8 * cellSide M) - 12)) ℂ, Tᵀ = T → AbsorbsOn T 1 δ →
      ∀ (k : LayerIdx (80 * (8 * cellSide M) - 12) → ℂ)
        (β : LayerIdx (80 * (8 * cellSide M) - 12) → ℝ), (∀ q, |β q| ≤ M ^ Cb) →
      IsUnit (T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ))).det →
      resOpLe (layerProj fr * (T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ)))⁻¹ *
        layerProj fr) (M ^ Cb) →
      ∀ D : SqIdx (8 * cellSide M) → ℝ, (∀ i, δ ≤ D i ∧ D i ≤ 3) → ∀ d : ℝ, |d| ≤ 1 →
        ENNReal.ofReal (Real.exp (-(ε * transP M)) * gaussWeight T fr k β) ≤
          ∫⁻ x, ENNReal.ofReal
            (‖localSol (8 * cellSide M) x cc.E D T β k (Sum.inl none)‖ ^ 2)
              ∂sqMarkedLaw M D₁ D₂ Db cc d := by
  intro ε hε
  obtain ⟨L₀, hL₀⟩ := branch_bounds C₀ D₁ D₂ hC₀ hD₁ hD₂
  have hD₁0 : 0 ≤ D₁ := by linarith
  have hD₂0 : 0 ≤ D₂ := by linarith
  have hDb0 : 0 ≤ Db := by linarith
  set K' := D₁ + D₂ + Db + 3 with hK'
  set c₂ := min (bumpF (1 / 2)) (1 / 2) with hc₂def
  have hc₂ : 0 < c₂ := lt_min insertLower_bumpF_half.1 (by norm_num)
  have hc₂1 : c₂ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨L₁, hL₁1, hL₁⟩ := insertLower_asymp C K' Cb c₂ ε hC.le (by positivity) hCb.le hc₂ hc₂1 hε
  set Λ : ℝ := max (max (L₀ : ℝ) L₁) 880 with hΛ
  have hΛ0 : 0 ≤ Λ := le_trans (by norm_num) (le_max_right _ _)
  refine ⟨max (max 8 (Λ ^ 5)) ((C / 9) ^ (200 / 3 : ℝ)), ?_⟩
  intro M hM cc hadm fr δ hδ hδ1 T _ hT k β hβ h𝒯 hres D hD d hd
  have hM8 : 8 ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hM1 : 1 ≤ M := by linarith
  have hMΛ : Λ ^ 5 ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hMC : (C / 9) ^ (200 / 3 : ℝ) ≤ M := (le_max_right _ _).trans hM
  obtain ⟨hM5, hP, hΛL⟩ := insertLower_cellSide M hM1
  have hLcΛ : Λ ≤ cellSide M := hΛL Λ hΛ0 hMΛ
  have hLc880 : (880 : ℝ) ≤ cellSide M := (le_max_right _ _).trans hLcΛ
  have hLcL₀ : L₀ ≤ cellSide M := by
    have : (L₀ : ℝ) ≤ cellSide M := ((le_max_left _ _).trans (le_max_left _ _)).trans hLcΛ
    exact_mod_cast this
  have hLcL₁ : L₁ ≤ cellSide M := ((le_max_right _ _).trans (le_max_left _ _)).trans hLcΛ
  have hLc1 : 1 ≤ cellSide M := by
    have : (1 : ℝ) ≤ cellSide M := by linarith
    exact_mod_cast this
  have hLcR1 : (1 : ℝ) ≤ cellSide M := by linarith
  have hLcR0 : (0 : ℝ) < cellSide M := by linarith
  obtain ⟨a₀, hcd⟩ := hadm.data
  have hE : |cc.E| ≤ 4 := hadm.energy.trans (by linarith)
  -- the response `ε_c`
  have hεc0 : 0 < shellResp (cellSide M) cc.v₀ cc.E :=
    lt_of_lt_of_le (Real.exp_pos _) hadm.resp_lower
  have hεc1 : shellResp (cellSide M) cc.v₀ cc.E ≤ 1 := by
    refine hadm.resp_upper.trans (Real.exp_le_one_iff.2 ?_)
    have : 0 ≤ (cellSide M : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_nonneg hLcR0.le _
    nlinarith
  -- the calibrated root
  have hcal : |calRoot (cellSide M) cc.v₀ cc.E| ≤ 3 := by
    have hcost := hadm.cost
    have hsum : 0 ≤ ∑ x, cc.v₀ x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
    have hC9 : 0 ≤ C / 9 := by positivity
    have hMp : C / 9 ≤ M ^ (3 / 200 : ℝ) := by
      calc C / 9 = ((C / 9) ^ (200 / 3 : ℝ)) ^ (3 / 200 : ℝ) := by
            rw [← Real.rpow_mul hC9]; norm_num
        _ ≤ M ^ (3 / 200 : ℝ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hC9 _) hMC (by norm_num)
    have hMp0 : 0 < M ^ (3 / 200 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have h9 : C * M ^ (-(3 / 200) : ℝ) ≤ 9 := by
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, div_le_iff₀ hMp0]
      linarith
    have hsq : calRoot (cellSide M) cc.v₀ cc.E ^ 2 ≤ 9 := by linarith
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hroot : ∀ (υ : ℝ) (ζ : punctSet (cellSide M) → ℝ) (b₀ : ℝ),
      |υ| ≤ ((cellSide M : ℕ) : ℝ) ^ (-D₁) →
      (∀ x, |ζ x| ≤ jitterWidth (cellSide M) (((cellSide M : ℕ) : ℝ) ^ (-D₂))
        (shellResp (cellSide M) cc.v₀ cc.E) x) → |b₀| ≤ 1 →
        |calRoot (cellSide M) (branchPot (cellSide M) cc.v₀ υ ζ) cc.E +
          shellResp (cellSide M) cc.v₀ cc.E ^ 2 * b₀ + d| ≤ 7 := by
    intro υ ζ b₀ hυ hζ hb₀
    obtain ⟨-, -, -, -, hdiff, -⟩ := hL₀ (cellSide M) hLcL₀ cc.v₀ cc.E hcd.unit hcd.inv_le υ ζ hυ hζ
    have hε2 : |shellResp (cellSide M) cc.v₀ cc.E ^ 2 * b₀| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have : shellResp (cellSide M) cc.v₀ cc.E ^ 2 ≤ 1 := by nlinarith
      nlinarith [abs_nonneg b₀]
    have h1 := abs_le.1 hdiff
    have h2 := abs_le.1 hcal
    have h3 := abs_le.1 hε2
    have h4 := abs_le.1 hd
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  -- the cube side `h`
  set r := ((cellSide M : ℕ) : ℝ) ^ (-K') with hr
  set h := shellResp (cellSide M) cc.v₀ cc.E * r with hh
  have hr0 : 0 < r := Real.rpow_pos_of_pos hLcR0 _
  have hhr : h ≤ r := mul_le_of_le_one_left hr0.le hεc1
  have hh0 : 0 < h := mul_pos hεc0 hr0
  have hpow1 : ∀ a : ℝ, 0 ≤ a → ((cellSide M : ℕ) : ℝ) ^ (-a) ≤ 1 := fun a ha =>
    Real.rpow_le_one_of_one_le_of_nonpos hLcR1 (by linarith)
  have hr1 : r ≤ 1 := hpow1 _ (by positivity)
  have hrD₁ : r ≤ ((cellSide M : ℕ) : ℝ) ^ (-D₁) := by
    have := insertLower_rpow_split hLcR1 D₁ (D₂ + Db + 3) 0 (by norm_num; positivity)
    rw [pow_zero, div_one] at this
    rw [hr, hK', show D₁ + D₂ + Db + 3 = D₁ + (D₂ + Db + 3) by ring]
    exact this
  have hrDb : r ≤ ((cellSide M : ℕ) : ℝ) ^ (-Db) := by
    have := insertLower_rpow_split hLcR1 Db (D₁ + D₂ + 3) 0 (by norm_num; positivity)
    rw [pow_zero, div_one] at this
    rw [hr, hK', show D₁ + D₂ + Db + 3 = Db + (D₁ + D₂ + 3) by ring]
    exact this
  have hrD₂ : 3 * r ≤ ((cellSide M : ℕ) : ℝ) ^ (-D₂) := by
    have := insertLower_rpow_split hLcR1 D₂ (D₁ + Db + 3) 1 (by norm_num; linarith)
    rw [hr, hK', show D₁ + D₂ + Db + 3 = D₂ + (D₁ + Db + 3) by ring]
    have h0 : 0 ≤ ((cellSide M : ℕ) : ℝ) ^ (-D₂) := Real.rpow_nonneg hLcR0.le _
    calc 3 * ((cellSide M : ℕ) : ℝ) ^ (-(D₂ + (D₁ + Db + 3))) ≤
        3 * (((cellSide M : ℕ) : ℝ) ^ (-D₂) / ((cellSide M : ℕ) : ℝ) ^ 1) := by gcongr
      _ ≤ ((cellSide M : ℕ) : ℝ) ^ (-D₂) := by
        rw [pow_one, mul_div_assoc', div_le_iff₀ hLcR0]
        nlinarith
  have hrlay : 880 * (cellSide M : ℝ) * r ≤ ((cellSide M : ℕ) : ℝ) ^ (-Db) := by
    have := insertLower_rpow_split hLcR1 Db (D₁ + D₂ + 3) 2 (by norm_num; linarith)
    rw [hr, hK', show D₁ + D₂ + Db + 3 = Db + (D₁ + D₂ + 3) by ring]
    have h0 : 0 ≤ ((cellSide M : ℕ) : ℝ) ^ (-Db) := Real.rpow_nonneg hLcR0.le _
    calc 880 * (cellSide M : ℝ) * ((cellSide M : ℕ) : ℝ) ^ (-(Db + (D₁ + D₂ + 3))) ≤
        880 * (cellSide M : ℝ) * (((cellSide M : ℕ) : ℝ) ^ (-Db) /
          ((cellSide M : ℕ) : ℝ) ^ 2) := by gcongr
      _ = 880 / (cellSide M : ℝ) * ((cellSide M : ℕ) : ℝ) ^ (-Db) := by
        field_simp
      _ ≤ 1 * ((cellSide M : ℕ) : ℝ) ^ (-Db) := by
        gcongr
        rw [div_le_iff₀ hLcR0]; linarith
      _ = _ := one_mul _
  have hr3 : r ≤ 1 / (cellSide M : ℝ) ^ 3 := by
    have := insertLower_rpow_split hLcR1 0 (D₁ + D₂ + Db + 3) 3 (by norm_num; linarith)
    rw [neg_zero, Real.rpow_zero, zero_add] at this
    exact this
  have hMh : M * h ^ 2 ≤ 1 := by
    have hL3 : 0 < (cellSide M : ℝ) ^ 3 := by positivity
    have h1 : h ^ 2 ≤ (1 / (cellSide M : ℝ) ^ 3) ^ 2 :=
      pow_le_pow_left₀ hh0.le (hhr.trans hr3) 2
    have h2 : M * (1 / (cellSide M : ℝ) ^ 3) ^ 2 ≤ 1 := by
      rw [div_pow, one_pow, ← pow_mul, mul_one_div, div_le_one (by positivity)]
      calc M ≤ (cellSide M : ℝ) ^ 5 := hM5
        _ ≤ (cellSide M : ℝ) ^ (3 * 2) := pow_le_pow_right₀ hLcR1 (by norm_num)
    calc M * h ^ 2 ≤ M * (1 / (cellSide M : ℝ) ^ 3) ^ 2 := by gcongr
      _ ≤ 1 := h2
  have hlay : (Fintype.card (LayerIdx (80 * cellSide M - 12)) : ℝ) * (h / 2 + 5 * h) ≤
      ((cellSide M : ℕ) : ℝ) ^ (-Db) / 2 := by
    rw [insertLower_card_layer _ hLc1]
    push_cast
    have : 880 * (cellSide M : ℝ) * h ≤ ((cellSide M : ℕ) : ℝ) ^ (-Db) :=
      le_trans (by gcongr) hrlay
    linarith
  have hwh : 3 * h ≤ shellResp (cellSide M) cc.v₀ cc.E * ((cellSide M : ℕ) : ℝ) ^ (-D₂) := by
    have := mul_le_mul_of_nonneg_left hrD₂ hεc0.le
    rw [hh]
    linarith
  -- the bound at fixed parameters
  have hfix := insertLower_fixed (cellSide M) hLc1 D₁ D₂ Db cc hE fr hδ T hT k β h𝒯
    (Real.rpow_nonneg (by linarith) Cb) hres D hD d M h hεc0 hεc1 hh0 (hhr.trans hr1)
    (hpow1 D₂ hD₂0) hwh (hhr.trans hrD₁) (hpow1 D₁ hD₁0) (hpow1 Db hDb0) (hhr.trans hrDb) hlay
    hM8 hMh hcd.pot_small hroot
  -- the largest coordinate of the source
  have hρ := insertLower_rho_le (8 * cellSide M) (by omega) fr T β k hδ hT h𝒯
  by_cases hρ0 : gaussWeight T fr k β ≤ 0
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hρ0)]
    exact zero_le
  push Not at hρ0
  set b := insertLower_src (8 * cellSide M) T β k with hb
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖b i‖) Finset.univ_nonempty
  have hvec : vecSq b ≤ Fintype.card (SqIdx (8 * cellSide M)) * ‖b j‖ ^ 2 := by
    unfold vecSq
    calc ∑ i, ‖b i‖ ^ 2 ≤ ∑ _i : SqIdx (8 * cellSide M), ‖b j‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hj i (Finset.mem_univ _)) 2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hbj : b j ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hvec
    have : vecSq b ≤ 0 := by simpa using hvec
    linarith
  obtain ⟨y, rfl, hy⟩ := insertLower_src_rim (8 * cellSide M) (by omega) T β k j hbj
  refine le_trans ?_ (hfix y hy)
  refine ENNReal.ofReal_le_ofReal ?_
  -- the asymptotics
  set m := Fintype.card (punctSet (8 * cellSide M)) with hm
  have hcardSq : Fintype.card (SqIdx (8 * cellSide M)) = m + 1 := Fintype.card_option
  have hn : (m : ℝ) + 1 ≤ 26000 * (cellSide M : ℝ) ^ 2 := by
    have h1 : m ≤ (20 * (8 * cellSide M) + 1) ^ 2 := insertLower_card_punct _
    have h2 : (m : ℝ) ≤ (20 * (8 * (cellSide M : ℝ)) + 1) ^ 2 := by exact_mod_cast h1
    have h3 : (20 * (8 * (cellSide M : ℝ)) + 1) ^ 2 =
        25600 * (cellSide M : ℝ) ^ 2 + 320 * (cellSide M : ℝ) + 1 := by ring
    have h4 : (cellSide M : ℝ) ≤ (cellSide M : ℝ) ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_left hLcR0.le hLcR1
    have h5 : (1 : ℝ) ≤ (cellSide M : ℝ) ^ 2 := one_le_pow₀ hLcR1
    linarith
  have hnB : (Fintype.card (LayerIdx (80 * (8 * cellSide M) - 12)) : ℝ) = 640 * cellSide M := by
    rw [insertLower_card_layer _ (by omega)]; push_cast; ring
  have hasy := hL₁ (cellSide M) M (transP M) (shellResp (cellSide M) cc.v₀ cc.E)
    (Fintype.card (LayerIdx (80 * (8 * cellSide M) - 12))) m hLcL₁ hM1 hM5 hP hadm.resp_lower hεc1
    hn (Nat.cast_nonneg _) hnB.le
  rw [hcardSq]
  set K : ℝ := (((m + 1).factorial : ℕ) : ℝ) *
    (15 + (Fintype.card (LayerIdx (80 * (8 * cellSide M) - 12)) : ℝ) * M ^ Cb) ^ (m + 1) with hK
  have hK0 : 0 < K := by
    have : 0 ≤ (Fintype.card (LayerIdx (80 * (8 * cellSide M) - 12)) : ℝ) * M ^ Cb :=
      mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith) _)
    positivity
  set q := h ^ 2 / (12 * (1 + 1 ^ 2 + h ^ 2))
  have hvec' : gaussWeight T fr k β ≤ ((m : ℝ) + 1) * ‖b (some y)‖ ^ 2 := by
    have := hρ.trans hvec
    rw [hcardSq] at this
    exact_mod_cast this
  have hbn : 0 ≤ ‖b (some y)‖ ^ 2 := sq_nonneg _
  have hE0 : 0 < Real.exp (-(ε * transP M)) := Real.exp_pos _
  rw [le_div_iff₀ (by positivity)]
  have hasy' : Real.exp (-(ε * transP M)) * (((m + 1 : ℕ) : ℝ) * 729 * K ^ 2) ≤
      h ^ 14 * c₂ ^ m * (h ^ m * q ^ m) := hasy
  push_cast at hasy'
  calc Real.exp (-(ε * transP M)) * gaussWeight T fr k β * K ^ 2
      ≤ Real.exp (-(ε * transP M)) * (((m : ℝ) + 1) * ‖b (some y)‖ ^ 2) * K ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvec' hE0.le) (sq_nonneg K)
    _ = Real.exp (-(ε * transP M)) * (((m : ℝ) + 1) * 729 * K ^ 2) *
        (‖b (some y)‖ ^ 2 / 729) := by ring
    _ ≤ h ^ 14 * c₂ ^ m * (h ^ m * q ^ m) * (‖b (some y)‖ ^ 2 / 729) :=
        mul_le_mul_of_nonneg_right hasy' (by positivity)
    _ = h ^ 14 / 729 * c₂ ^ m * (h ^ m * q ^ m * ‖b (some y)‖ ^ 2) :=
        (fun A B C D E : ℝ => by ring : ∀ A B C D E : ℝ,
          A * B * (C * D) * (E / 729) = A / 729 * B * (C * D * E)) _ _ _ _ _


/-- §39.2.4: on the good boundary event, for a displacement `|d| ≤ 1` and dampings in
`[δ, 3]`, `E_𝒟 |v_o|² ≥ e^{-εP} ρ` over the marked branch. -/
theorem insert_lower {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (κ C₀ C c D₁ D₂ Db Cb : ℝ)
    (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hD₂ : 2 * C₀ + 5 ≤ D₂) (hDb : 4 ≤ Db) (hCb : 0 < Cb) :
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ cc : CellChoice (cellSide M),
      CellAdmissible κ C₀ C c M cc → ∀ (fr : LayerFrame) (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ T : Matrix (LayerIdx (80 * (8 * cellSide M) - 12))
        (LayerIdx (80 * (8 * cellSide M) - 12)) ℂ, Tᵀ = T → AbsorbsOn T 1 δ →
      ∀ (k : LayerIdx (80 * (8 * cellSide M) - 12) → ℂ)
        (β : LayerIdx (80 * (8 * cellSide M) - 12) → ℝ), (∀ q, |β q| ≤ M ^ Cb) →
      IsUnit (T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ))).det →
      resOpLe (layerProj fr * (T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ)))⁻¹ *
        layerProj fr) (M ^ Cb) →
      ∀ D : SqIdx (8 * cellSide M) → ℝ, (∀ i, δ ≤ D i ∧ D i ≤ 3) → ∀ d : ℝ, |d| ≤ 1 →
        ENNReal.ofReal (Real.exp (-(ε * transP M)) * gaussWeight T fr k β) ≤
          ∫⁻ x, ENNReal.ofReal
            (‖localSol (8 * cellSide M) x cc.E D T β k (Sum.inl none)‖ ^ 2)
              ∂sqMarkedLaw M D₁ D₂ Db cc d := by
  have _ := hχ
  exact insertLower_bound κ C₀ C c D₁ D₂ Db Cb hκ hC₀ hC hc hD₁ hD₂ hDb hCb

end Anderson2D.Sampling
