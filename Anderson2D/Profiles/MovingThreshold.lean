module

public import Anderson2D.Profiles.InitialSelected
public import Anderson2D.Profiles.ScoreErrors
public import Anderson2D.Profiles.LocalAperture
public import Anderson2D.Variation.AggregatePassage
public import Anderson2D.Variation.FrozenGen

/-!
# The moving threshold, (42.18)

The selected aggregate variations at the sphere test `X'_{m,y}`, with rows above the moving
threshold `r_*(s)² = (2^{h_v} 2^{b(s)})²` (and triples with a very high middle row), integrated
against events on the clock grid, are bounded by the terminal comparison `g * B_{m,b}(t)`, the
selected centroids `g * Z_{m,>}`, `ℬ^{-P_err}` and `o_{n_cp}(1)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex ComplexConjugate Filter Topology
open scoped ENNReal NNReal

noncomputable section

universe u v

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-- `ℬ = e^{(log K)^4}` and `h_v = ⌈C₄ log² ℬ⌉`. -/
def threshIdx (C₄ K : ℝ) : ℕ := ⌈C₄ * Real.log (boxScale K) ^ 2⌉₊

section Middle

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [Fintype ι] in
/-- `W_ij ≥ 0`. -/
private theorem mvth_W_nonneg (S : Matrix ι ι ℂ) (i j : ι) : 0 ≤ scatW S i j := by
  unfold scatW; positivity

/-- `α_i ≥ 0`. -/
private theorem mvth_alpha_nonneg (S : Matrix ι ι ℂ) (i : ι) : 0 ≤ scatAlpha S i :=
  Finset.sum_nonneg fun j _ => mvth_W_nonneg S i j

/-- `u_ij ≥ 0`. -/
private theorem mvth_wQ_nonneg (S : Matrix ι ι ℂ) (i j : ι) : 0 ≤ wQ (scatW S) i j :=
  div_nonneg (mvth_W_nonneg S i j)
    (mul_nonneg (mvth_alpha_nonneg S i) (mvth_alpha_nonneg S j))

/-- `|Y_ik|² ≥ 0`. -/
private theorem mvth_vecYsq_nonneg (S : Matrix ι ι ℂ) (X : ι → F) (i k : ι) :
    0 ≤ vecYsq S X i k := by
  unfold vecYsq; positivity

/-- `|Y_ik|² = |Y_ki|²`. -/
private theorem mvth_vecYsq_comm (S : Matrix ι ι ℂ) (X : ι → F) (i k : ι) :
    vecYsq S X i k = vecYsq S X k i := by
  by_cases h : i = k
  · subst h; rfl
  have hc : ∀ l, S k l * conj (S i l) = conj (S i l * conj (S k l)) := by
    intro l
    rw [map_mul, Complex.conj_conj, mul_comm]
  simp only [vecYsq, vecY, hc, Complex.conj_re, Complex.conj_im, h, Ne.symm h, ite_false,
    neg_smul, Finset.sum_neg_distrib, norm_neg]

/-- `α_j u_jk ≤ W_jk/α_k`. -/
private theorem mvth_alpha_wQ (S : Matrix ι ι ℂ) (j k : ι) :
    scatAlpha S j * wQ (scatW S) j k ≤ scatW S j k / scatAlpha S k := by
  have hW : ∀ i, wAlpha (scatW S) i = scatAlpha S i := fun _ => rfl
  unfold wQ
  rw [hW, hW]
  rcases eq_or_ne (scatAlpha S j) 0 with h | h
  · rw [h, zero_mul]
    exact div_nonneg (mvth_W_nonneg S j k) (mvth_alpha_nonneg S k)
  · refine le_of_eq ?_
    rw [← div_div, mul_div_assoc', mul_div_cancel₀ _ h]

/-- `α_j u_ij ≤ W_ij/α_i`. -/
private theorem mvth_alpha_wQ' (S : Matrix ι ι ℂ) (i j : ι) :
    scatAlpha S j * wQ (scatW S) i j ≤ scatW S i j / scatAlpha S i := by
  have hW : ∀ i, wAlpha (scatW S) i = scatAlpha S i := fun _ => rfl
  unfold wQ
  rw [hW, hW, mul_comm (scatAlpha S i) (scatAlpha S j)]
  rcases eq_or_ne (scatAlpha S j) 0 with h | h
  · rw [h, zero_mul]
    exact div_nonneg (mvth_W_nonneg S i j) (mvth_alpha_nonneg S i)
  · refine le_of_eq ?_
    rw [← div_div, mul_div_assoc', mul_div_cancel₀ _ h]

/-- One summand of `Z₊` is nonnegative. -/
private theorem mvth_term_nonneg (S : Matrix ι ι ℂ) (X : ι → F) (t : ι × ι × ι) :
    0 ≤ scatAlpha S t.2.1 * tripleW (scatW S) t.1 t.2.1 t.2.2 * vecYsq S X t.1 t.2.2 := by
  have hu := mvth_wQ_nonneg S t.1 t.2.1
  have hv := mvth_wQ_nonneg S t.2.1 t.2.2
  have ht : 0 ≤ tripleW (scatW S) t.1 t.2.1 t.2.2 :=
    div_nonneg (mul_nonneg hu hv) (by linarith)
  exact mul_nonneg (mul_nonneg (mvth_alpha_nonneg S _) ht) (mvth_vecYsq_nonneg S X _ _)

/-- `Σ_i |Y_ik|² = d_k(X)` for a unitary `S`. -/
private theorem mvth_col_sum {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (X : ι → F) (k : ι) :
    ∑ i, vecYsq S X i k = rowEn (scatW S) X k := by
  rw [(variations_le hS X).1 k]
  exact Finset.sum_congr rfl fun i _ => mvth_vecYsq_comm S X i k

/-- The triples with middle row in `J` and last row in `Lo`. -/
private theorem mvth_last {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (X : ι → F)
    (J Lo : Finset ι) :
    ∑ i, ∑ j, ∑ k, (if j ∈ J ∧ k ∈ Lo then
        scatAlpha S j * wQ (scatW S) j k * vecYsq S X i k else 0) ≤
      ∑ j ∈ J, ∑ k ∈ Lo, scatW S j k / scatAlpha S k * rowEn (scatW S) X k := by
  have e1 : ∀ i j k, (if j ∈ J ∧ k ∈ Lo then
      scatAlpha S j * wQ (scatW S) j k * vecYsq S X i k else 0) =
      (if j ∈ J ∧ k ∈ Lo then scatAlpha S j * wQ (scatW S) j k else 0) * vecYsq S X i k := by
    intro i j k
    split_ifs <;> simp
  simp_rw [e1]
  rw [Finset.sum_comm]
  have e2 : ∀ j, ∑ i, ∑ k, (if j ∈ J ∧ k ∈ Lo then scatAlpha S j * wQ (scatW S) j k else 0) *
      vecYsq S X i k = ∑ k, (if j ∈ J ∧ k ∈ Lo then scatAlpha S j * wQ (scatW S) j k else 0) *
        rowEn (scatW S) X k := by
    intro j
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, mvth_col_sum hS X k]
  simp_rw [e2]
  have e3 : ∀ j k, (if j ∈ J ∧ k ∈ Lo then scatAlpha S j * wQ (scatW S) j k else 0) *
      rowEn (scatW S) X k ≤
      if j ∈ J then (if k ∈ Lo then scatW S j k / scatAlpha S k * rowEn (scatW S) X k else 0)
        else 0 := by
    intro j k
    have hd : 0 ≤ rowEn (scatW S) X k :=
      Finset.sum_nonneg fun l _ => mul_nonneg (mvth_W_nonneg S k l) (sq_nonneg _)
    by_cases hj : j ∈ J <;> by_cases hk : k ∈ Lo <;> simp only [hj, hk, and_self, and_false,
      false_and, ite_true, ite_false, zero_mul, le_refl]
    exact mul_le_mul_of_nonneg_right (mvth_alpha_wQ S j k) hd
  calc ∑ j, ∑ k, (if j ∈ J ∧ k ∈ Lo then scatAlpha S j * wQ (scatW S) j k else 0) *
        rowEn (scatW S) X k
      ≤ ∑ j, ∑ k, (if j ∈ J then (if k ∈ Lo then
          scatW S j k / scatAlpha S k * rowEn (scatW S) X k else 0) else 0) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => e3 j k
    _ = _ := by
        have h : ∀ j, ∑ k, (if j ∈ J then (if k ∈ Lo then
            scatW S j k / scatAlpha S k * rowEn (scatW S) X k else 0) else 0) =
            if j ∈ J then ∑ k ∈ Lo, scatW S j k / scatAlpha S k * rowEn (scatW S) X k
              else 0 := by
          intro j
          split_ifs
          · rw [Finset.sum_ite_mem, Finset.univ_inter]
          · simp
        simp_rw [h]
        rw [Finset.sum_ite_mem, Finset.univ_inter]


/-- The triples with middle row in `J` and first row in `Lo`. -/
private theorem mvth_first {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (X : ι → F)
    (J Lo : Finset ι) :
    ∑ i, ∑ j, ∑ k, (if j ∈ J ∧ i ∈ Lo then
        scatAlpha S j * wQ (scatW S) i j * vecYsq S X i k else 0) ≤
      ∑ j ∈ J, ∑ k ∈ Lo, scatW S k j / scatAlpha S k * rowEn (scatW S) X k := by
  have e1 : ∀ i j, ∑ k, (if j ∈ J ∧ i ∈ Lo then
      scatAlpha S j * wQ (scatW S) i j * vecYsq S X i k else 0) =
      (if j ∈ J ∧ i ∈ Lo then scatAlpha S j * wQ (scatW S) i j else 0) *
        rowEn (scatW S) X i := by
    intro i j
    rw [(variations_le hS X).1 i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  simp_rw [e1]
  rw [Finset.sum_comm]
  have e3 : ∀ j i, (if j ∈ J ∧ i ∈ Lo then scatAlpha S j * wQ (scatW S) i j else 0) *
      rowEn (scatW S) X i ≤
      if j ∈ J then (if i ∈ Lo then scatW S i j / scatAlpha S i * rowEn (scatW S) X i else 0)
        else 0 := by
    intro j i
    have hd : 0 ≤ rowEn (scatW S) X i :=
      Finset.sum_nonneg fun l _ => mul_nonneg (mvth_W_nonneg S i l) (sq_nonneg _)
    by_cases hj : j ∈ J <;> by_cases hi : i ∈ Lo <;> simp only [hj, hi, and_self, and_false,
      false_and, ite_true, ite_false, zero_mul, le_refl]
    exact mul_le_mul_of_nonneg_right (mvth_alpha_wQ' S i j) hd
  calc ∑ j, ∑ i, (if j ∈ J ∧ i ∈ Lo then scatAlpha S j * wQ (scatW S) i j else 0) *
        rowEn (scatW S) X i
      ≤ ∑ j, ∑ i, (if j ∈ J then (if i ∈ Lo then
          scatW S i j / scatAlpha S i * rowEn (scatW S) X i else 0) else 0) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => e3 j i
    _ = _ := by
        have h : ∀ j, ∑ i, (if j ∈ J then (if i ∈ Lo then
            scatW S i j / scatAlpha S i * rowEn (scatW S) X i else 0) else 0) =
            if j ∈ J then ∑ i ∈ Lo, scatW S i j / scatAlpha S i * rowEn (scatW S) X i
              else 0 := by
          intro j
          split_ifs
          · rw [Finset.sum_ite_mem, Finset.univ_inter]
          · simp
        simp_rw [h]
        rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- The extension of (42.18) [eq:FV1] in §42.4.3 [step:FV3], before integration: for a
unitary `S` and any data `X`, the triples `(i, j, k)` with middle row `j ∈ J` and an outer row in
`Lo` carry at most `Σ_{j ∈ J} Σ_{k ∈ Lo} (W_jk + W_kj) d_k(X)/α_k`, by
`u_ij u_jk/(1 + u_ij + u_jk) ≤ min(u_ij, u_jk)` and `Σ_i |Y_ik|² = d_k(X)`. -/
theorem movingThreshold_middle {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (X : ι → F)
    (J Lo : Finset ι) :
    varZplus (Finset.univ.filter fun t : ι × ι × ι => t.2.1 ∈ J ∧ (t.1 ∈ Lo ∨ t.2.2 ∈ Lo))
        S X ≤
      ∑ j ∈ J, ∑ k ∈ Lo, (scatW S j k + scatW S k j) / scatAlpha S k *
        rowEn (scatW S) X k := by
  unfold varZplus
  rw [Finset.sum_filter]
  simp only [Fintype.sum_prod_type]
  have hterm : ∀ i j k, (if j ∈ J ∧ (i ∈ Lo ∨ k ∈ Lo) then
      scatAlpha S j * tripleW (scatW S) i j k * vecYsq S X i k else 0) ≤
      (if j ∈ J ∧ k ∈ Lo then scatAlpha S j * wQ (scatW S) j k * vecYsq S X i k else 0) +
      (if j ∈ J ∧ i ∈ Lo then scatAlpha S j * wQ (scatW S) i j * vecYsq S X i k else 0) := by
    intro i j k
    have hu := mvth_wQ_nonneg S i j
    have hv := mvth_wQ_nonneg S j k
    have hα := mvth_alpha_nonneg S j
    have hy := mvth_vecYsq_nonneg S X i k
    have h1 : tripleW (scatW S) i j k ≤ wQ (scatW S) j k := by
      unfold tripleW
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h2 : tripleW (scatW S) i j k ≤ wQ (scatW S) i j := by
      unfold tripleW
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have g1 : scatAlpha S j * tripleW (scatW S) i j k * vecYsq S X i k ≤
        scatAlpha S j * wQ (scatW S) j k * vecYsq S X i k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hα) hy
    have g2 : scatAlpha S j * tripleW (scatW S) i j k * vecYsq S X i k ≤
        scatAlpha S j * wQ (scatW S) i j * vecYsq S X i k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hα) hy
    have p1 : 0 ≤ scatAlpha S j * wQ (scatW S) j k * vecYsq S X i k := by positivity
    have p2 : 0 ≤ scatAlpha S j * wQ (scatW S) i j * vecYsq S X i k := by positivity
    by_cases hj : j ∈ J <;> by_cases hi : i ∈ Lo <;> by_cases hk : k ∈ Lo <;>
      simp only [hj, hi, hk, true_and, false_and, or_true, or_false, ite_true,
        ite_false, zero_add, add_zero, le_refl] <;> linarith
  calc ∑ i, ∑ j, ∑ k, (if j ∈ J ∧ (i ∈ Lo ∨ k ∈ Lo) then
        scatAlpha S j * tripleW (scatW S) i j k * vecYsq S X i k else 0)
      ≤ ∑ i, ∑ j, ∑ k, ((if j ∈ J ∧ k ∈ Lo then
          scatAlpha S j * wQ (scatW S) j k * vecYsq S X i k else 0) +
        (if j ∈ J ∧ i ∈ Lo then scatAlpha S j * wQ (scatW S) i j * vecYsq S X i k else 0)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun k _ => hterm i j k
    _ = (∑ i, ∑ j, ∑ k, (if j ∈ J ∧ k ∈ Lo then
          scatAlpha S j * wQ (scatW S) j k * vecYsq S X i k else 0)) +
        ∑ i, ∑ j, ∑ k, (if j ∈ J ∧ i ∈ Lo then
          scatAlpha S j * wQ (scatW S) i j * vecYsq S X i k else 0) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ (∑ j ∈ J, ∑ k ∈ Lo, scatW S j k / scatAlpha S k * rowEn (scatW S) X k) +
        ∑ j ∈ J, ∑ k ∈ Lo, scatW S k j / scatAlpha S k * rowEn (scatW S) X k :=
        add_le_add (mvth_last hS X J Lo) (mvth_first hS X J Lo)
    _ = _ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [add_div, add_mul]

/-- The rows of the extension of (42.18) [eq:FV1] in §42.4.3 [step:FV3]: for a symmetric
`S` and weights with `D_k ≤ ρ α_k` on the rows `k ∈ Lo` (`e_k ≤ ρ` when `D = d(X)`),
`Σ_{j ∈ J} Σ_{k ∈ Lo} (W_jk + W_kj) D_k/α_k ≤ 2ρ Σ_{j ∈ J} α_j`, by `Σ_k W_jk = α_j`. -/
theorem movingThreshold_middle_rows {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (D : ι → ℝ) (J Lo : Finset ι) (hD : ∀ k ∈ Lo, D k ≤ ρ * scatAlpha S k) :
    ∑ j ∈ J, ∑ k ∈ Lo, (scatW S j k + scatW S k j) / scatAlpha S k * D k ≤
      2 * ρ * ∑ j ∈ J, scatAlpha S j := by
  have hWs : ∀ j k, scatW S k j = scatW S j k := by
    intro j k
    have h := congrFun (congrFun hsym j) k
    rw [Matrix.transpose_apply] at h
    unfold scatW
    congr 2
    simp only [Matrix.sub_apply, Matrix.one_apply, h, eq_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hterm : ∀ k ∈ Lo, (scatW S j k + scatW S k j) / scatAlpha S k * D k ≤
      2 * ρ * scatW S j k := by
    intro k hk
    rw [hWs j k]
    have hW := mvth_W_nonneg S j k
    rcases (mvth_alpha_nonneg S k).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero, zero_mul]; positivity
    · rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      have := hD k hk
      nlinarith
  calc ∑ k ∈ Lo, (scatW S j k + scatW S k j) / scatAlpha S k * D k
      ≤ ∑ k ∈ Lo, 2 * ρ * scatW S j k := Finset.sum_le_sum hterm
    _ ≤ ∑ k, 2 * ρ * scatW S j k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun k _ _ => mul_nonneg (by positivity) (mvth_W_nonneg S j k)
    _ = 2 * ρ * scatAlpha S j := by rw [← Finset.mul_sum]; rfl

/-- The triple filter of (42.18) [eq:FV1] with its extension in §42.4.3 [step:FV3]: both
outer rows selected, or the middle row in `J`. Its `Z₊` is at most `Z₊` over both outer rows
selected plus the middle-row bound with `Lo` the unselected rows. -/
theorem movingThreshold_select {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (X : ι → F)
    (sel J : Finset ι) :
    varZplus (Finset.univ.filter fun t : ι × ι × ι => (t.1 ∈ sel ∧ t.2.2 ∈ sel) ∨ t.2.1 ∈ J)
        S X ≤
      varZplus (Finset.univ.filter fun t : ι × ι × ι => t.1 ∈ sel ∧ t.2.2 ∈ sel) S X +
        ∑ j ∈ J, ∑ k ∈ selᶜ, (scatW S j k + scatW S k j) / scatAlpha S k *
          rowEn (scatW S) X k := by
  refine le_trans ?_ (add_le_add_right (movingThreshold_middle hS X J selᶜ) _)
  unfold varZplus
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  have h0 := mvth_term_nonneg S X t
  simp only [Finset.mem_compl]
  split_ifs <;> first | linarith | (exfalso; tauto)

end Middle


section Passage

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `ϖ_a ≥ 0` for a unitary matrix. -/
private theorem mvth_cAp_nonneg {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a : κ) :
    0 ≤ cAp S a := by
  have h := entry_norm_bound_of_unitary hS a a
  unfold cAp
  nlinarith [norm_nonneg (S a a)]

/-- `û_ab ≥ 0` for a unitary matrix. -/
private theorem mvth_cU_nonneg {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a b : κ) :
    0 ≤ cU S a b :=
  div_nonneg (sq_nonneg _) (mul_nonneg (mvth_cAp_nonneg hS a) (mvth_cAp_nonneg hS b))

/-- `ĥ_ab ≥ 0` for a unitary matrix. -/
private theorem mvth_cH_nonneg {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a b : κ) :
    0 ≤ cH S a b := by
  have := mvth_cU_nonneg hS a b
  unfold cH
  positivity

/-- `V₀` is monotone in the scores. -/
private theorem mvth_V0_mono {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (𝒜 : Finset κ)
    (X : κ → F) {θ₁ θ₂ : κ → ℝ} (h : ∀ a, θ₁ a ≤ θ₂ a) :
    scoreV0 𝒜 S X θ₁ ≤ scoreV0 𝒜 S X θ₂ :=
  Finset.sum_le_sum fun a _ => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h a) (sq_nonneg _)) (mvth_cAp_nonneg hS a)

/-- `V₁^∨` is monotone in the scores. -/
private theorem mvth_V1or_mono {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (𝒜 : Finset κ)
    (X : κ → F) {θ₁ θ₂ : κ → ℝ} (h : ∀ a, θ₁ a ≤ θ₂ a) :
    scoreV1or 𝒜 S X θ₁ ≤ scoreV1or 𝒜 S X θ₂ :=
  Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h a) (mvth_cH_nonneg hS a c)) (by unfold vecYsq; positivity)

/-- `V₊` is monotone in nonnegative scores. -/
private theorem mvth_Vplus_mono {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (𝒜 : Finset κ)
    (X : κ → F) {θ₁ θ₂ : κ → ℝ} (h0 : ∀ a, 0 ≤ θ₁ a) (h : ∀ a, θ₁ a ≤ θ₂ a) :
    scoreVplus 𝒜 S X θ₁ ≤ scoreVplus 𝒜 S X θ₂ := by
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    Finset.sum_le_sum fun c _ => ?_
  have hu := mvth_cU_nonneg hS a b
  have hv := mvth_cU_nonneg hS b c
  have hw : 0 ≤ cU S a b * cU S b c / (1 + cU S a b + cU S b c) :=
    div_nonneg (mul_nonneg hu hv) (by linarith)
  have hy : 0 ≤ vecYsq S X a c := by unfold vecYsq; positivity
  have hθ : θ₁ a * θ₁ c ≤ θ₂ a * θ₂ c :=
    mul_le_mul (h a) (h c) (h0 c) ((h0 a).trans (h a))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hθ (mvth_cAp_nonneg hS b)) hw) hy

end Passage

/-- §41.2.5 [step:SB5] at the scores of (42.18) [eq:FV1]: on the large-count event, for scores
`θ ≥ 0` with `θ_i ≥ 1` on the selected rows `sel ⊆ Mk`, `V₀(θ) + V₁^∨(θ) + V₊(θ)` dominates
`c₁` times the aggregate variations restricted to a selected row, a selected endpoint, and two
selected outer endpoints; `c₁` is absolute. -/
theorem movingThreshold_passage :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {ncp : ℕ} {F : Type v}
      [NormedAddCommGroup F] [InnerProductSpace ℝ F] {S : Matrix ι ι ℂ},
      S ∈ unitaryGroup ι ℂ → Sᵀ = S →
    ∀ {τ T : ℝ}, 0 < τ → τ ≤ Real.exp (-(2 * T)) → Real.log 8 ≤ T → 0 < ncp →
    ∀ (A : Finset (ι × Fin ncp)) (Mk sel : Finset ι), sel ⊆ Mk →
      (∀ i ∉ Mk, ∀ k, (S - 1) i k = 0) → (∀ i, copyP τ A i ≤ 1 / 32) →
      (∀ i ∈ Mk, (ncp : ℝ) * Real.exp (-T) / 2 ≤ openCount A i ∧ 4 ≤ openCount A i) →
      ∀ θ : ι → ℝ, (∀ i, 0 ≤ θ i) → (∀ i ∈ sel, 1 ≤ θ i) → ∀ X : ι → F,
      let Sh := copyMatrix τ A S
      let Xh : CopyIdx ι ncp → F := fun c => X c.1
      let th : CopyIdx ι ncp → ℝ := fun c => θ c.1
      c₁ * (varZ0 sel S X +
        varZ1 (Finset.univ.filter fun p : ι × ι => p.1 ∈ sel ∨ p.2 ∈ sel) S X +
        varZplus (Finset.univ.filter fun t : ι × ι × ι => t.1 ∈ sel ∧ t.2.2 ∈ sel) S X) ≤
      scoreV0 (activeCopies Mk A) Sh Xh th + scoreV1or (activeCopies Mk A) Sh Xh th +
        scoreVplus (activeCopies Mk A) Sh Xh th := by
  obtain ⟨c₁, hc₁, hagg⟩ := aggregate_passage'.{u, v}
  refine ⟨c₁, hc₁, ?_⟩
  intro ι _ _ ncp F _ _ S hS hsym τ T hτ0 hτT hT hncp A Mk sel hsel hoff hp hcount θ hθ0 hθ1 X
  obtain ⟨h0, h1, h3⟩ := hagg hS hsym hτ0 hτT hT hncp A Mk sel hsel hoff hp hcount X
  have hT0 : 0 < T := lt_of_lt_of_le (Real.log_pos (by norm_num)) hT
  have hτ1 : τ < 1 := lt_of_le_of_lt hτT (Real.exp_lt_one_iff.2 (by linarith))
  have hSh := copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp A hS
  have hle : ∀ c : CopyIdx ι ncp, (if c.1 ∈ sel then (1 : ℝ) else 0) ≤ θ c.1 := by
    intro c
    split_ifs with h
    · exact hθ1 _ h
    · exact hθ0 _
  have hnn : ∀ c : CopyIdx ι ncp, (0 : ℝ) ≤ if c.1 ∈ sel then 1 else 0 := by
    intro c
    split_ifs <;> norm_num
  have g0 := mvth_V0_mono hSh (activeCopies Mk A) (fun c => X c.1) hle
  have g1 := mvth_V1or_mono hSh (activeCopies Mk A) (fun c => X c.1) hle
  have g3 := mvth_Vplus_mono hSh (activeCopies Mk A) (fun c => X c.1) hnn hle
  rw [mul_add, mul_add]
  linarith


end Anderson2D.Variation
