module

public import Anderson2D.Variation.Triangle
public import Anderson2D.Scatter.Physical
public import Anderson2D.Sampling.EightSite

/-!
# Vector data and endpoint marks, §41.2.1–§41.2.2

The conjugated differences `Y = SXS* − X` for vector data, the selected variations `Z₀, Z₁, Z₊`
of (41.8) with their bound by the total energy, the mark quantities of (41.10), and the copy
generator, the squared jump rate and the admissible states at a physical state.
-/

@[expose] public section

open MeasureTheory Matrix Complex ComplexConjugate
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling

section Aggregate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The entry `Y_ik` of `Y = S X S* − X` for vector data, as (real part, imaginary part). -/
def vecY (S : Matrix ι ι ℂ) (X : ι → F) (i k : ι) : F × F :=
  ((∑ l, (S i l * conj (S k l)).re • X l) - (if i = k then X i else 0),
    ∑ l, (S i l * conj (S k l)).im • X l)

/-- `|Y_ik|²`. -/
def vecYsq (S : Matrix ι ι ℂ) (X : ι → F) (i k : ι) : ℝ :=
  ‖(vecY S X i k).1‖ ^ 2 + ‖(vecY S X i k).2‖ ^ 2

/-- `D_i = Y_ii`. -/
def vecD (S : Matrix ι ι ℂ) (X : ι → F) (i : ι) : F := (vecY S X i i).1

/-- `u_ij u_jk/(1 + u_ij + u_jk)`. -/
def tripleW (W : ι → ι → ℝ) (i j k : ι) : ℝ :=
  wQ W i j * wQ W j k / (1 + wQ W i j + wQ W j k)

/-- `Z₀ = Σ_i |D_i|²/α_i` over the rows of `sel` (41.8). -/
def varZ0 (sel : Finset ι) (S : Matrix ι ι ℂ) (X : ι → F) : ℝ :=
  ∑ i ∈ sel, ‖vecD S X i‖ ^ 2 / scatAlpha S i

/-- `Z₁ = Σ_ik h_ik |Y_ik|²` over the pairs of `sel`. -/
def varZ1 (sel : Finset (ι × ι)) (S : Matrix ι ι ℂ) (X : ι → F) : ℝ :=
  ∑ p ∈ sel, wH (scatW S) p.1 p.2 * vecYsq S X p.1 p.2

/-- `Z₊ = Σ_ijk α_j u_ij u_jk/(1 + u_ij + u_jk) |Y_ik|²` over the triples `(i, j, k)` of `sel`. -/
def varZplus (sel : Finset (ι × ι × ι)) (S : Matrix ι ι ℂ) (X : ι → F) : ℝ :=
  ∑ t ∈ sel, scatAlpha S t.2.1 * tripleW (scatW S) t.1 t.2.1 t.2.2 * vecYsq S X t.1 t.2.2

/-- The rows of a unitary matrix are orthonormal: `Σ_l S_il conj(S_kl) = δ_ik`. -/
private lemma unitary_row_sum {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i k : ι) :
    ∑ l, S i l * conj (S k l) = if i = k then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) i) k
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- The columns of a unitary matrix are orthonormal: `Σ_k conj(S_kl) S_km = δ_lm`. -/
private lemma unitary_col_sum {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (l m : ι) :
    ∑ k, conj (S k l) * S k m = if l = m then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hS) l) m
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- For unitary `S`, `Y_ik = Σ_l S_il conj(S_kl) (X_l − X_i)`, in real and imaginary parts. -/
private lemma vecY_eq {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (X : ι → F) (i k : ι) :
    vecY S X i k = (∑ l, (S i l * conj (S k l)).re • (X l - X i),
      ∑ l, (S i l * conj (S k l)).im • (X l - X i)) := by
  have h := unitary_row_sum hS i k
  have hre : ∑ l, (S i l * conj (S k l)).re = if i = k then 1 else 0 := by
    rw [← Complex.re_sum, h]; split_ifs <;> simp
  have him : ∑ l, (S i l * conj (S k l)).im = 0 := by
    rw [← Complex.im_sum, h]; split_ifs <;> simp
  simp only [vecY, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hre, him, zero_smul,
    sub_zero]
  split_ifs <;> simp

omit [DecidableEq ι] in
/-- The squared norm of a real combination as a double sum of inner products. -/
private lemma norm_sum_smul_sq (a : ι → ℝ) (w : ι → F) :
    ‖∑ l, a l • w l‖ ^ 2 = ∑ l, ∑ m, a l * a m * inner ℝ (w l) (w m) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]; ring

/-- `Σ_k Re(c_kl conj c_km) = |S_il|² δ_lm` for `c_kl = S_il conj(S_kl)` and unitary `S`. -/
private lemma unitary_gram {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i l m : ι) :
    ∑ k, ((S i l * conj (S k l)).re * (S i m * conj (S k m)).re +
      (S i l * conj (S k l)).im * (S i m * conj (S k m)).im) =
      if l = m then ‖S i l‖ ^ 2 else 0 := by
  have hk : ∀ k, (S i l * conj (S k l)).re * (S i m * conj (S k m)).re +
      (S i l * conj (S k l)).im * (S i m * conj (S k m)).im =
      (S i l * conj (S i m) * (conj (S k l) * S k m)).re := by
    intro k
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [Finset.sum_congr rfl fun k _ => hk k, ← Complex.re_sum, ← Finset.mul_sum,
    unitary_col_sum hS]
  split_ifs with h
  · subst h
    rw [mul_one, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  · simp

/-- For unitary `S`, `Σ_k |Y_ik|² = Σ_l |S_il|² ‖X_l − X_i‖²`. -/
private lemma sum_vecYsq {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (X : ι → F) (i : ι) :
    ∑ k, vecYsq S X i k = ∑ l, ‖S i l‖ ^ 2 * ‖X l - X i‖ ^ 2 := by
  simp only [vecYsq, vecY_eq hS, norm_sum_smul_sq, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  have hm : ∀ m, ∑ k, ((S i l * conj (S k l)).re * (S i m * conj (S k m)).re *
      inner ℝ (X l - X i) (X m - X i) + (S i l * conj (S k l)).im *
      (S i m * conj (S k m)).im * inner ℝ (X l - X i) (X m - X i)) =
      (if l = m then ‖S i l‖ ^ 2 else 0) * inner ℝ (X l - X i) (X m - X i) := by
    intro m
    rw [← unitary_gram hS i l m, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp only [hm, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    real_inner_self_eq_norm_sq]

omit [InnerProductSpace ℝ F] in
/-- `d_i = Σ_l |S_il|² ‖X_l − X_i‖²`. -/
private lemma rowEn_eq {S : Matrix ι ι ℂ} (X : ι → F) (i : ι) :
    rowEn (scatW S) X i = ∑ l, ‖S i l‖ ^ 2 * ‖X l - X i‖ ^ 2 := by
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : i = l
  · subst h; simp
  · simp [scatW, Matrix.sub_apply, Matrix.one_apply_ne h, norm_sub_rev (X i) (X l)]

/-- `D_i = Σ_l W_il (X_l − X_i)` for unitary `S`. -/
private lemma vecD_eq {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (X : ι → F) (i : ι) :
    vecD S X i = ∑ l, scatW S i l • (X l - X i) := by
  rw [vecD, vecY_eq hS]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : i = l
  · subst h; simp
  · rw [Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm]
    simp [scatW, Matrix.sub_apply, Matrix.one_apply_ne h]

omit [Fintype ι] in
private lemma scatW_nonneg (S : Matrix ι ι ℂ) (i j : ι) : 0 ≤ scatW S i j := by
  unfold scatW; positivity

private lemma scatAlpha_nonneg (S : Matrix ι ι ℂ) (i : ι) : 0 ≤ scatAlpha S i :=
  Finset.sum_nonneg fun j _ => scatW_nonneg S i j

private lemma wQ_nonneg (S : Matrix ι ι ℂ) (i j : ι) : 0 ≤ wQ (scatW S) i j := by
  unfold wQ
  have h1 := scatW_nonneg S i j
  have h2 : wAlpha (scatW S) i = scatAlpha S i := rfl
  have h3 : wAlpha (scatW S) j = scatAlpha S j := rfl
  rw [h2, h3]
  have := scatAlpha_nonneg S i
  have := scatAlpha_nonneg S j
  positivity

omit [InnerProductSpace ℝ F] in
private lemma rowEn_nonneg (S : Matrix ι ι ℂ) (X : ι → F) (i : ι) :
    0 ≤ rowEn (scatW S) X i :=
  Finset.sum_nonneg fun l _ => mul_nonneg (scatW_nonneg S i l) (sq_nonneg _)

private lemma vecYsq_nonneg (S : Matrix ι ι ℂ) (X : ι → F) (i k : ι) : 0 ≤ vecYsq S X i k := by
  unfold vecYsq; positivity

/-- `Σ_j α_j u_ij u_jk/(1 + u_ij + u_jk) ≤ 1`. -/
private lemma sum_tripleW_le (S : Matrix ι ι ℂ) (i k : ι) :
    ∑ j, scatAlpha S j * tripleW (scatW S) i j k ≤ 1 := by
  have hW : ∀ j, wAlpha (scatW S) j = scatAlpha S j := fun _ => rfl
  have hterm : ∀ j, scatAlpha S j * tripleW (scatW S) i j k ≤ scatW S i j / scatAlpha S i := by
    intro j
    have hu := wQ_nonneg S i j
    have hv := wQ_nonneg S j k
    have hαj := scatAlpha_nonneg S j
    have ht : tripleW (scatW S) i j k ≤ wQ (scatW S) i j := by
      unfold tripleW
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    calc scatAlpha S j * tripleW (scatW S) i j k ≤ scatAlpha S j * wQ (scatW S) i j :=
          mul_le_mul_of_nonneg_left ht hαj
      _ ≤ scatW S i j / scatAlpha S i := by
          unfold wQ
          rw [hW, hW]
          rcases hαj.eq_or_lt with h0 | hpos
          · rw [← h0, zero_mul]
            exact div_nonneg (scatW_nonneg S i j) (scatAlpha_nonneg S i)
          · by_cases hi : scatAlpha S i = 0
            · simp [hi]
            · exact le_of_eq (by field_simp)
  calc ∑ j, scatAlpha S j * tripleW (scatW S) i j k ≤ ∑ j, scatW S i j / scatAlpha S i :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = scatAlpha S i / scatAlpha S i := by rw [← Finset.sum_div]; rfl
    _ ≤ 1 := div_self_le_one _

/-- (41.8): `d_i = Σ_k |Y_ik|²`, and `Z₀, Z₁, Z₊ ≤ d` for unitary `S`. -/
theorem variations_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (X : ι → F) :
    (∀ i, rowEn (scatW S) X i = ∑ k, vecYsq S X i k) ∧
    varZ0 Finset.univ S X ≤ ∑ i, rowEn (scatW S) X i ∧
    varZ1 Finset.univ S X ≤ ∑ i, rowEn (scatW S) X i ∧
    varZplus Finset.univ S X ≤ ∑ i, rowEn (scatW S) X i := by
  have h1 : ∀ i, rowEn (scatW S) X i = ∑ k, vecYsq S X i k := fun i => by
    rw [rowEn_eq, sum_vecYsq hS]
  have htot : ∑ i, rowEn (scatW S) X i = ∑ p : ι × ι, vecYsq S X p.1 p.2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => h1 i
  refine ⟨h1, ?_, ?_, ?_⟩
  · -- `|D_i|² ≤ α_i d_i` by Cauchy–Schwarz
    refine Finset.sum_le_sum fun i _ => ?_
    have hα := scatAlpha_nonneg S i
    have hd := rowEn_nonneg S X i
    rcases hα.eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; exact hd
    rw [div_le_iff₀ hpos, vecD_eq hS]
    have hn : ‖∑ l, scatW S i l • (X l - X i)‖ ≤ ∑ l, scatW S i l * ‖X l - X i‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_))
      rw [norm_smul, Real.norm_of_nonneg (scatW_nonneg S i l)]
    have hcs : (∑ l, scatW S i l * ‖X l - X i‖) ^ 2 ≤
        (∑ l, scatW S i l) * ∑ l, scatW S i l * ‖X l - X i‖ ^ 2 := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun l _ => scatW_nonneg S i l)
        (fun l _ => mul_nonneg (scatW_nonneg S i l) (sq_nonneg _)) fun l _ => le_of_eq ?_
      ring
    have hr : rowEn (scatW S) X i = ∑ l, scatW S i l * ‖X l - X i‖ ^ 2 :=
      Finset.sum_congr rfl fun l _ => by rw [norm_sub_rev]
    calc ‖∑ l, scatW S i l • (X l - X i)‖ ^ 2 ≤ (∑ l, scatW S i l * ‖X l - X i‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ ≤ _ := hcs
      _ = rowEn (scatW S) X i * scatAlpha S i := by rw [hr, mul_comm]; rfl
  · -- `h_ik ≤ 1`
    rw [htot, varZ1]
    refine Finset.sum_le_sum fun p _ => ?_
    have hq := wQ_nonneg S p.1 p.2
    have hh : wH (scatW S) p.1 p.2 ≤ 1 := by
      unfold wH; rw [div_le_one (by linarith)]; linarith
    have := vecYsq_nonneg S X p.1 p.2
    nlinarith
  · -- `Σ_j α_j u_ij u_jk/(1 + u_ij + u_jk) ≤ 1`
    rw [htot, varZplus, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.sum_mul]
    have := vecYsq_nonneg S X i k
    have := sum_tripleW_le S i k
    nlinarith

/-- `G_jj = B_jj/(2i a_j)` from the matrix and the strengths. -/
def markG (S : Matrix ι ι ℂ) (a : ι → ℝ) (j : ι) : ℂ := (S - 1) j j / (2 * Complex.I * (a j : ℂ))

/-- `F_j = (i + ℓ G_jj)⁻¹` (41.10). -/
def markF (S : Matrix ι ι ℂ) (a : ι → ℝ) (ℓ : ℝ) (j : ι) : ℂ :=
  (Complex.I + (ℓ : ℂ) * markG S a j)⁻¹

/-- `m_j = |F_j|²`. -/
def markM (S : Matrix ι ι ℂ) (a : ι → ℝ) (ℓ : ℝ) (j : ι) : ℝ := ‖markF S a ℓ j‖ ^ 2

/-- `φ_j = ℓ (Im G_jj) |F_j|`. -/
def markPhi (S : Matrix ι ι ℂ) (a : ι → ℝ) (ℓ : ℝ) (j : ι) : ℝ :=
  ℓ * (markG S a j).im * ‖markF S a ℓ j‖

/-- `v_ij = 4 u_ij`. -/
def markV (S : Matrix ι ι ℂ) (i j : ι) : ℝ := 4 * wQ (scatW S) i j

/-- `𝓗 = Σ_j m_j d_j`. -/
def markHH (S : Matrix ι ι ℂ) (a : ι → ℝ) (ℓ : ℝ) (X : ι → F) : ℝ :=
  ∑ j, markM S a ℓ j * rowEn (scatW S) X j

/-- `𝓡 = Σ_{v_ij φ_j ≤ 1/8} ω_i m_j W_ij e_i`. -/
def markRR (S : Matrix ι ι ℂ) (a : ι → ℝ) (ℓ : ℝ) (ω : ι → ℝ) (X : ι → F) : ℝ :=
  ∑ i, ∑ j, if markV S i j * markPhi S a ℓ j ≤ 1 / 8 then
    ω i * markM S a ℓ j * scatW S i j * (rowEn (scatW S) X i / scatAlpha S i) else 0

end Aggregate

section Physical

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- The generator of the copy closures at a physical state: the sum over open copies of the
expectation over one fresh shift. -/
def physGen (ν : Measure ℝ) (G : Finset (Site N × Fin ncp) → (Site N × Fin ncp → ℝ) → ℝ)
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) : ℝ :=
  ∑ c ∈ Finset.univ \ A, ∫ z, (G (insert c A) (Function.update y c z) - G A y) ∂ν

/-- The conditional rate of squared jumps at a physical state. -/
def physSqRate (ν : Measure ℝ) (G : Finset (Site N × Fin ncp) → (Site N × Fin ncp → ℝ) → ℝ)
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) : ℝ :=
  ∑ c ∈ Finset.univ \ A, ∫ z, (G (insert c A) (Function.update y c z) - G A y) ^ 2 ∂ν

/-- The physical states admitted pointwise: marks of strength `σ`, the shift law in units of
`σ` with `β/(A_*/σ) ≤ c₀`, `p_i ≤ 1/32`, and invertible arguments after all closures. -/
structure PhysAdm (c₀ : ℝ) (v σ' : Site N → ℝ) (σ τ E Astar : ℝ)
    (A : Finset (Site N × Fin ncp)) : Prop where
  /-- At least one copy per site. -/
  ncp_pos : 0 < ncp
  /-- The retained fraction is positive. -/
  tau_pos : 0 < τ
  /-- The retained fraction is below one. -/
  tau_lt : τ < 1
  /-- The mark strength is positive. -/
  sigma_pos : 0 < σ
  /-- The aperture scale is positive. -/
  astar_pos : 0 < Astar
  /-- Every site is unmarked or a mark of strength `σ`. -/
  marks : ∀ x, σ' x = 0 ∨ σ' x = σ
  /-- The shift law in units of `σ`: `β/(A_*/σ) ≤ c₀`. -/
  ratio : copyBeta τ ncp / (Astar / σ) ≤ c₀
  /-- Every closure probability is at most `1/32`. -/
  small_p : ∀ i, copyP τ A i ≤ 1 / 32
  /-- The argument stays invertible after every set of closures and shifts. -/
  inv : ∀ (A' : Finset (Site N × Fin ncp)) (y' : Site N × Fin ncp → ℝ),
    IsUnit (scatArg (physHam (torusHam N v) σ' A' y') (physAbsorb σ' τ A') E 0).det

end Physical

/-- The torus Hamiltonian after closures is symmetric. -/
theorem physHam_symm {N : ℕ} [NeZero N] {ncp : ℕ} (v σ' : Site N → ℝ)
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) :
    (physHam (torusHam N v) σ' A y)ᵀ = physHam (torusHam N v) σ' A y := by
  have hhop : ((hopping N).map Complex.re)ᵀ = (hopping N).map Complex.re := by
    ext x y
    have h₁ : ∀ e : Site N, (x = y + e) ↔ (y = x - e) := fun e => by
      constructor <;> rintro rfl <;> abel
    have h₂ : ∀ e : Site N, (x = y - e) ↔ (y = x + e) := fun e => by
      constructor <;> rintro rfl <;> abel
    simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
    ring_nf
  simp only [physHam, torusHam, Matrix.transpose_add, hhop, Matrix.diagonal_transpose]

end Anderson2D.Variation
