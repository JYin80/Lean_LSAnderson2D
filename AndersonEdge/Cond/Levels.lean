module

public import AndersonEdge.Cond.Count
public import AndersonEdge.Count.Branch
public import AndersonEdge.Gap.Field
public import AndersonEdge.Count.TorusTally
public import AndersonEdge.Cumul.Spectral
public import AndersonEdge.Cuts.Means
public import AndersonEdge.Cuts.Sign

/-!
# Pairs of levels and the global scalar

Ordered pairs of eigenvalues in a window, and the removal of the independent global scalar of
variance `a⁻²`, `a = l h`, from the matrix of a torus: the first step of §70.1 [ss:conditional:1]
for windows shorter than one.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

open Classical in
/-- The number of ordered pairs of different positions whose eigenvalues, with multiplicity, both
lie in `S`, §70.1 [ss:conditional:1]. -/
def levelPairs {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ} (hK : K.IsHermitian)
    (S : Set ℝ) : ℕ :=
  (Finset.univ.filter fun p : n × n =>
    p.1 ≠ p.2 ∧ hK.eigenvalues p.1 ∈ S ∧ hK.eigenvalues p.2 ∈ S).card

/-- The number of pairs is `n (n - 1)` for the number `n` of eigenvalues in `S`,
§70.1 [ss:conditional:1]. -/
private theorem levels_card {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) (S : Set ℝ) :
    levelPairs hK S = specIn hK S * specIn hK S - specIn hK S := by
  classical
  unfold levelPairs specIn
  rw [← Finset.offDiag_card]
  refine congrArg Finset.card (Finset.ext fun p => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag]
  tauto

/-- The eigenvector matrix of a Hermitian matrix as a frame, §70.1 [ss:conditional:1]. -/
private theorem levels_frame {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) :
    K * (hK.eigenvectorUnitary : Matrix n n ℂ) =
      (hK.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal fun j => (hK.eigenvalues j : ℂ) := by
  ext x j
  have h := congrFun (hK.mulVec_eigenvectorBasis j) x
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  simp only [Matrix.IsHermitian.eigenvectorUnitary_apply]
  rw [mul_comm]
  simpa [Matrix.mulVec, dotProduct, Complex.real_smul] using h

/-- A scalar added to the matrix moves the count of eigenvalues, §70.1 [ss:conditional:1]. -/
private theorem levels_specIn_shift {n : Type*} [Fintype n] [DecidableEq n] {K K' : Matrix n n ℂ}
    (hK : K.IsHermitian) (hK' : K'.IsHermitian) {t : ℝ} (h : K' = K + (t : ℂ) • 1) (S : Set ℝ) :
    specIn hK' S = specIn hK {x | x + t ∈ S} := by
  classical
  have h1 : (hK.eigenvectorUnitary : Matrix n n ℂ).conjTranspose *
      (hK.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self hK.eigenvectorUnitary
  have h2 := levels_frame hK
  have h3 : K' * (hK.eigenvectorUnitary : Matrix n n ℂ) =
      (hK.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal fun j => ((hK.eigenvalues j + t : ℝ) : ℂ) := by
    rw [h, Matrix.add_mul, h2, Matrix.smul_mul, Matrix.one_mul]
    ext x j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
    push_cast
    ring
  rw [(spec_frame hK' h1 h3 S).1, (spec_frame hK h1 h2 {x | x + t ∈ S}).1]
  simp only [Set.mem_ofPred_eq]

/-- A scalar added to the matrix moves every eigenvalue by the scalar,
§70.1 [ss:conditional:1]. -/
theorem levelPairs_shift {n : Type*} [Fintype n] [DecidableEq n] {K K' : Matrix n n ℂ}
    (hK : K.IsHermitian) (hK' : K'.IsHermitian) {t : ℝ} (h : K' = K + (t : ℂ) • 1) (S : Set ℝ) :
    levelPairs hK' S = levelPairs hK {x | x + t ∈ S} := by
  rw [levels_card, levels_card, levels_specIn_shift hK hK' h S]

/-- The number of states of a torus with energy in a Borel set is a count, (2.4) [eq:intensity]. -/
theorem torusCount_isCount {l : ℕ} [NeZero l] {M : ℝ} (hM : 0 < M) {J : Set ℝ}
    (hJ : MeasurableSet J) : IsCount (noiseLaw l) (torusSum (l := l) M J fun _ _ => 1) := by
  classical
  refine ⟨aemeasurable_torusSum hM hJ (by fun_prop) fun _ _ _ _ => rfl, ?_⟩
  filter_upwards [Anderson2D.ae_exists_simpleFrame (l := l) hM] with ω ⟨v, U, hvU⟩
  have hF : simpleFrame M ω v U := hvU
  refine ⟨(Finset.univ.filter fun j => v j ∈ J).card, ?_⟩
  rw [torusSum_eq_frame hF _ fun _ _ _ _ => rfl, Finset.sum_boole]

/-- The matrix `K` of the field without the deterministic diagonal, §70.1 [ss:conditional:1]. -/
private theorem levels_gapK_plain {l : ℕ} [NeZero l] (sg h : ℝ) (U : Site l → ℝ) :
    gapK sg h 0 U = torusK sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0) U := by
  have hz : (Matrix.diagonal fun x : Site l => (((0 : Site l → ℝ) x : ℝ) : ℂ)) = 0 := by
    ext x y
    simp [Matrix.diagonal_apply]
  unfold gapK addDiag
  rw [hz, add_zero]

/-- An eigenvector of the torus operator with potential `h U` at energy `e` is an eigenvector of
`K` with the potential `sg U`, at the scaled energy of `e`, §70.1 [ss:conditional:1]. -/
private theorem levels_eigen {l : ℕ} [NeZero l] {sg h e : ℝ} (hh : 0 < h) {U : Site l → ℝ}
    {f : Site l → ℂ} (hf : (hamiltonian (invDisorder h) U).mulVec f = (e : ℂ) • f) :
    (gapK sg h 0 (sg • U)).mulVec f =
      ((invDisorder h * (shiftedEdge h - sg * e) : ℝ) : ℂ) • f := by
  have hsq : Real.sqrt (invDisorder h) = h⁻¹ := by
    unfold invDisorder
    rw [Real.sqrt_inv, Real.sqrt_sq hh.le]
  have e1 : torusH sg h (sg • U) = (sg : ℂ) • hamiltonian (invDisorder h) U := by
    unfold torusH hamiltonian
    rw [smul_add, hsq]
    refine congrArg ((sg : ℂ) • hopping l + ·) ?_
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      rw [div_inv_eq_mul]
      ring
    · simp [Matrix.diagonal_apply_ne _ hxy]
  rw [levels_gapK_plain]
  unfold torusK
  rw [e1, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hf,
    Matrix.one_mulVec]
  funext x
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  push_cast
  ring

/-- Almost surely the number of states with energy in `J_±(I)` is the number of eigenvalues of `K`
in `I`, with the field multiplied by the sign, §70.1 [ss:conditional:1]. -/
private theorem levels_count {l : ℕ} [NeZero l] {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    (I : Set ℝ) :
    ∀ᵐ ω ∂noiseLaw l, torusSum (invDisorder h) (branchSet sg h I) (fun _ _ => 1) ω =
      (specIn (gapK_isHermitian sg h 0 (sg • ω)) I : ℝ≥0∞) := by
  classical
  have hM : 0 < invDisorder h := by
    unfold invDisorder
    positivity
  filter_upwards [Anderson2D.ae_exists_simpleFrame (l := l) hM] with ω ⟨v, U, hvU⟩
  have hF : simpleFrame (invDisorder h) ω v U := hvU
  have hK : gapK sg h 0 (sg • ω) * U = U * Matrix.diagonal fun j =>
      ((invDisorder h * (shiftedEdge h - sg * v j) : ℝ) : ℂ) := by
    ext x j
    have hcol : (hamiltonian (invDisorder h) ω).mulVec (fun y => U y j) =
        (v j : ℂ) • fun y => U y j := by
      funext y
      have := congrFun (congrFun hF.2.2 y) j
      rw [Matrix.mul_diagonal, Matrix.mul_apply] at this
      simpa [Matrix.mulVec, dotProduct, mul_comm] using this
    have := congrFun (levels_eigen (sg := sg) hh hcol) x
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  rw [(spec_frame _ hF.2.1 hK I).1, torusSum_eq_frame hF _ fun _ _ _ _ => rfl, Finset.sum_boole]
  exact congrArg (fun s : Finset (Site l) => (s.card : ℝ≥0∞))
    (Finset.filter_congr fun j _ => mem_branchSet_iff hsg hh I (v j))

/-- The mean of the field over the torus enters `K` as a scalar with coefficient `-1 / (l h)`,
§70.1 [ss:conditional:1]. -/
private theorem levels_gapK_mean {l : ℕ} [NeZero l] (sg : ℝ) {h : ℝ} (hh : 0 < h) (g : ℝ)
    (V : Site l → ℝ) :
    gapK sg h 0 (withMean Finset.univ g V) =
      gapK sg h 0 (residual true V) + ((-(g / (l * h)) : ℝ) : ℂ) • 1 := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hc : Real.sqrt ((Finset.univ : Finset (Site l)).card : ℝ) = l := by
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card]
    push_cast
    exact Real.sqrt_mul_self hl.le
  have h0 : withMean Finset.univ 0 V = residual true V := by
    funext x
    simp [withMean, residual]
  rw [levels_gapK_plain, levels_gapK_plain, ← h0, torusK_withMean, hc]
  refine congrArg
    (torusK sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0) (withMean Finset.univ 0 V) + ·) ?_
  rw [Matrix.smul_one_eq_diagonal]
  refine congrArg Matrix.diagonal (funext fun x => ?_)
  rw [ite_eq_left (Finset.mem_univ x)]
  refine congrArg (fun r : ℝ => (r : ℂ)) ?_
  unfold invDisorder
  field_simp

/-- **Removal of the global scalar, §70.1 [ss:conditional:1].** The pair mean of the count of
states in a window is at most the mean number of pairs of levels of the centered field that an
independent Gaussian scalar of standard deviation `1 / (l h)` shifts into the window, for both signs
of the bonds and every parity. -/
theorem pairMean_split {l : ℕ} [NeZero l] {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    {I : Set ℝ} (hI : MeasurableSet I) :
    pairMean (noiseLaw l) (torusSum (invDisorder h) (branchSet sg h I) fun _ _ => 1) ≤
      ∫⁻ V, ∫⁻ g, (levelPairs (gapK_isHermitian sg h 0 (residual true V))
        {x | x - g / (l * h) ∈ I} : ℝ≥0∞) ∂gaussianReal 0 1 ∂noiseLaw l := by
  set F : (Site l → ℝ) → ℝ≥0∞ := fun V =>
    (levelPairs (gapK_isHermitian sg h 0 V) I : ℝ≥0∞) with hFdef
  have e1 : pairMean (noiseLaw l) (torusSum (invDisorder h) (branchSet sg h I) fun _ _ => 1) =
      ∫⁻ ω, F (sg • ω) ∂noiseLaw l := by
    unfold pairMean
    refine lintegral_congr_ae ?_
    filter_upwards [levels_count hsg hh I] with ω hω
    simp only [hω, hFdef]
    rw [levels_card, ENNReal.natCast_sub, Nat.cast_mul,
      ENNReal.mul_sub (fun _ _ => ENNReal.natCast_ne_top _), mul_one]
  have hsg0 : sg ≠ 0 := by rcases hsg with rfl | rfl <;> norm_num
  have hsm : MeasurePreserving (fun V : Site l → ℝ => sg • V) (noiseLaw l) (noiseLaw l) :=
    noiseLaw_sign hsg
  have hemb : MeasurableEmbedding fun V : Site l → ℝ => sg • V :=
    (MeasurableEquiv.smul₀ (α := Site l → ℝ) sg hsg0).measurableEmbedding
  rw [e1, hsm.lintegral_comp_emb hemb F]
  obtain ⟨G, hG, hle, hint⟩ := exists_measurable_le_lintegral_eq (noiseLaw l) F
  rw [hint, noise_split_mean Finset.univ hG]
  refine lintegral_mono fun V => lintegral_mono fun g => (hle _).trans (le_of_eq ?_)
  refine congrArg (fun n : ℕ => (n : ℝ≥0∞)) ?_
  rw [levelPairs_shift (gapK_isHermitian sg h 0 (residual true V)) _
    (levels_gapK_mean sg hh g V) I]
  simp only [sub_eq_add_neg]

end AndersonEdge
