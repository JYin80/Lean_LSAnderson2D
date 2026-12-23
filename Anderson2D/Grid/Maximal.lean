module

public import Anderson2D.Grid.Scalar
public import Anderson2D.Grid.TrExp
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Vector and matrix maximal inequalities on the grid

For a predictable Gaussian sum on the grid with steps frozen by an even indicator and a
deterministic bracket cap `σ²`: `P(∃ k ≤ n, ‖S_k‖ ≥ r) ≤ 2e^{−r²/(2σ²)}` in a Euclidean space, and
`P(∃ k ≤ n, λ_max(X_k) ≥ r) ≤ d·e^{−r²/(2σ²)}` for complex Hermitian matrices of size `d`.

These are the discrete-grid forms of the `cosh` and trace-exponential martingale inequalities of
Section 6.1.2 [sc-A6-4], and of the operator-norm bound behind (5.35) in Section 5.3.4 [sc-A5-4].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Classical

noncomputable section

namespace Anderson2D.Grid

/-! ### Ville's inequality in lower-integral form -/

/-- A nonnegative adapted process whose lower integral at time `0` is at most `c` and which does
not increase in mean on past events where it is below `lam` satisfies
`lam · P(∃ j ≤ K, lam ≤ M_j) ≤ c`. -/
private theorem maximal_lintegral {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} (K : ℕ) (hM : ∀ n, Measurable[𝓕 n] (M n))
    {c : ℝ≥0∞} (hM1 : ∫⁻ ω, ENNReal.ofReal (M 0 ω) ∂P ≤ c) {lam : ℝ}
    (hstep : ∀ n < K, ∀ A : Set Ω, MeasurableSet[𝓕 n] A → A ⊆ {ω | M n ω < lam} →
      ∫⁻ ω in A, ENNReal.ofReal (M (n + 1) ω) ∂P ≤ ∫⁻ ω in A, ENNReal.ofReal (M n ω) ∂P) :
    ENNReal.ofReal lam * P {ω | ∃ j ≤ K, lam ≤ M j ω} ≤ c := by
  have hMmeas : ∀ n, Measurable (M n) := fun n => (hM n).mono (𝓕.le n) le_rfl
  have hBm : ∀ n, MeasurableSet[𝓕 n] {ω | ∀ j < n, M j ω < lam} := by
    intro n
    have : {ω | ∀ j < n, M j ω < lam} = ⋂ j ∈ Finset.range n, {ω | M j ω < lam} := by
      ext ω; simp
    rw [this]
    refine Finset.measurableSet_biInter _ fun j hj => ?_
    have hj' : j ≤ n := (Finset.mem_range.1 hj).le
    exact 𝓕.mono hj' _ ((hM j) measurableSet_Iio)
  have hBm' : ∀ n, MeasurableSet {ω | ∀ j < n, M j ω < lam} := fun n => 𝓕.le n _ (hBm n)
  have hDm : ∀ n, MeasurableSet {ω | (∀ j < n, M j ω < lam) ∧ lam ≤ M n ω} := fun n =>
    (hBm' n).inter (measurableSet_le measurable_const (hMmeas n))
  have hsplit : ∀ n, {ω | ∃ j < n + 1, lam ≤ M j ω} = {ω | ∃ j < n, lam ≤ M j ω}
      ∪ {ω | (∀ j < n, M j ω < lam) ∧ lam ≤ M n ω} := by
    intro n
    ext ω
    constructor
    · rintro ⟨j, hj, hl⟩
      by_cases h : ∃ j < n, lam ≤ M j ω
      · exact Or.inl h
      · right
        refine ⟨fun i hi => not_le.1 fun hle => h ⟨i, hi, hle⟩, ?_⟩
        have : j = n := by
          by_contra hne
          exact h ⟨j, by omega, hl⟩
        exact this ▸ hl
    · rintro (⟨j, hj, hl⟩ | ⟨_, hl⟩)
      · exact ⟨j, by omega, hl⟩
      · exact ⟨n, by omega, hl⟩
  have hdisj : ∀ n, Disjoint {ω | ∃ j < n, lam ≤ M j ω}
      {ω | (∀ j < n, M j ω < lam) ∧ lam ≤ M n ω} := by
    intro n
    rw [Set.disjoint_left]
    rintro ω ⟨j, hj, hl⟩ ⟨h, _⟩
    exact absurd (h j hj) (not_lt.2 hl)
  have hMarkov : ∀ n, ENNReal.ofReal lam * P {ω | (∀ j < n, M j ω < lam) ∧ lam ≤ M n ω}
      ≤ ∫⁻ ω in {ω | (∀ j < n, M j ω < lam) ∧ lam ≤ M n ω}, ENNReal.ofReal (M n ω) ∂P := by
    intro n
    calc _ = ∫⁻ ω in {ω | (∀ j < n, M j ω < lam) ∧ lam ≤ M n ω}, ENNReal.ofReal lam ∂P := by
          rw [setLIntegral_const]
      _ ≤ _ := setLIntegral_mono' (hDm n) fun ω hω => ENNReal.ofReal_le_ofReal hω.2
  have key : ∀ n ≤ K, ∫⁻ ω in {ω | ∀ j < n, M j ω < lam}, ENNReal.ofReal (M n ω) ∂P
      + ENNReal.ofReal lam * P {ω | ∃ j < n, lam ≤ M j ω} ≤ c := by
    intro n
    induction n with
    | zero => intro _; simpa using hM1
    | succ n ih =>
      intro hn
      have ih' := ih (Nat.le_of_succ_le hn)
      have hB'eq : {ω | ∀ j < n + 1, M j ω < lam}
          = {ω | ∀ j < n, M j ω < lam} ∩ {ω | M n ω < lam} := by
        ext ω
        constructor
        · intro h; exact ⟨fun j hj => h j (by omega), h n (by omega)⟩
        · rintro ⟨h1, h2⟩ j hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          exacts [h1 j hj, h2]
      have hBeq : {ω | ∀ j < n, M j ω < lam} = {ω | ∀ j < n + 1, M j ω < lam}
          ∪ {ω | (∀ j < n, M j ω < lam) ∧ lam ≤ M n ω} := by
        ext ω
        constructor
        · intro h
          by_cases h2 : M n ω < lam
          · left; rw [hB'eq]; exact ⟨h, h2⟩
          · exact Or.inr ⟨h, not_lt.1 h2⟩
        · rintro (h | ⟨h, _⟩)
          · rw [hB'eq] at h; exact h.1
          · exact h
      have hdisj' : Disjoint {ω | ∀ j < n + 1, M j ω < lam}
          {ω | (∀ j < n, M j ω < lam) ∧ lam ≤ M n ω} := by
        rw [Set.disjoint_left]
        intro ω h1 h2
        exact absurd h2.2 (not_le.2 (h1 n (Nat.lt_succ_self n)))
      have h1 : ∫⁻ ω in {ω | ∀ j < n + 1, M j ω < lam}, ENNReal.ofReal (M (n + 1) ω) ∂P
          ≤ ∫⁻ ω in {ω | ∀ j < n + 1, M j ω < lam}, ENNReal.ofReal (M n ω) ∂P := by
        refine hstep n (Nat.lt_of_succ_le hn) _ ?_ ?_
        · rw [hB'eq]
          exact (hBm n).inter ((hM n) measurableSet_Iio)
        · intro ω hω; exact hω n (Nat.lt_succ_self n)
      have h2 : ∫⁻ ω in {ω | ∀ j < n, M j ω < lam}, ENNReal.ofReal (M n ω) ∂P
          = ∫⁻ ω in {ω | ∀ j < n + 1, M j ω < lam}, ENNReal.ofReal (M n ω) ∂P
            + ∫⁻ ω in {ω | (∀ j < n, M j ω < lam) ∧ lam ≤ M n ω}, ENNReal.ofReal (M n ω) ∂P := by
        conv_lhs => rw [hBeq]
        rw [lintegral_union (hDm n) hdisj']
      have h4 := measure_union (μ := P) (hdisj n) (hDm n)
      rw [← hsplit n] at h4
      calc ∫⁻ ω in {ω | ∀ j < n + 1, M j ω < lam}, ENNReal.ofReal (M (n + 1) ω) ∂P
            + ENNReal.ofReal lam * P {ω | ∃ j < n + 1, lam ≤ M j ω}
          ≤ ∫⁻ ω in {ω | ∀ j < n + 1, M j ω < lam}, ENNReal.ofReal (M n ω) ∂P
            + (ENNReal.ofReal lam * P {ω | ∃ j < n, lam ≤ M j ω}
              + ∫⁻ ω in {ω | (∀ j < n, M j ω < lam) ∧ lam ≤ M n ω},
                  ENNReal.ofReal (M n ω) ∂P) := by
            rw [h4, mul_add]
            gcongr
            exact hMarkov n
        _ = ∫⁻ ω in {ω | ∀ j < n, M j ω < lam}, ENNReal.ofReal (M n ω) ∂P
            + ENNReal.ofReal lam * P {ω | ∃ j < n, lam ≤ M j ω} := by
            rw [h2]; ring
        _ ≤ c := ih'
  have hset : {ω | ∃ j ≤ K, lam ≤ M j ω} = {ω | ∃ j < K + 1, lam ≤ M j ω} := by
    ext ω; simp only [Nat.lt_succ_iff]
  have h4 := measure_union (μ := P) (hdisj K) (hDm K)
  rw [← hsplit K] at h4
  have h5 : ∫⁻ ω in {ω | (∀ j < K, M j ω < lam) ∧ lam ≤ M K ω}, ENNReal.ofReal (M K ω) ∂P
      ≤ ∫⁻ ω in {ω | ∀ j < K, M j ω < lam}, ENNReal.ofReal (M K ω) ∂P :=
    lintegral_mono_set fun ω hω => hω.1
  calc ENNReal.ofReal lam * P {ω | ∃ j ≤ K, lam ≤ M j ω}
      = ENNReal.ofReal lam * P {ω | ∃ j < K, lam ≤ M j ω}
        + ENNReal.ofReal lam * P {ω | (∀ j < K, M j ω < lam) ∧ lam ≤ M K ω} := by
        rw [hset, h4, mul_add]
    _ ≤ ENNReal.ofReal lam * P {ω | ∃ j < K, lam ≤ M j ω}
        + ∫⁻ ω in {ω | ∀ j < K, M j ω < lam}, ENNReal.ofReal (M K ω) ∂P := by
        gcongr; exact (hMarkov K).trans h5
    _ ≤ c := by rw [add_comm]; exact key K le_rfl

/-- From `lam · m ≤ c` with `lam > 0`: `m ≤ c / lam`. -/
private theorem maximal_le_div {m : ℝ≥0∞} {lam c : ℝ} (hlam : 0 < lam)
    (h : ENNReal.ofReal lam * m ≤ ENNReal.ofReal c) : m ≤ ENNReal.ofReal (c / lam) := by
  rw [ENNReal.ofReal_div_of_pos hlam, ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.2 hlam).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h

/-- Integrating out an independent coordinate, lower-integral form. -/
private theorem maximal_indep_lintegral {Ω β γ : Type*} {mΩ : MeasurableSpace Ω}
    {mβ : MeasurableSpace β} {mγ : MeasurableSpace γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : Ω → β) (g : Ω → γ) (hZ : Measurable Z) (hg : Measurable g) (hind : IndepFun Z g P)
    (H : β × γ → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ ω, H (Z ω, g ω) ∂P = ∫⁻ ω, ∫⁻ y, H (Z ω, y) ∂(P.map g) ∂P := by
  have hmap : P.map (fun ω => (Z ω, g ω)) = (P.map Z).prod (P.map g) :=
    (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hg.aemeasurable).mp hind
  have hpair : Measurable (fun ω => (Z ω, g ω)) := hZ.prodMk hg
  rw [← lintegral_map hH hpair, hmap, lintegral_prod _ hH.aemeasurable]
  exact lintegral_map (hH.lintegral_prod_right' (ν := P.map g)) hZ

/-! ### Trace exponential of Hermitian matrices -/

section Spectral

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Spectral decomposition `X = U diag(λ) U*` of a Hermitian matrix. -/
private theorem maximal_spectral {X : Matrix d d ℂ} (hX : X.IsHermitian) :
    X = hX.eigenvectorUnitary.val * diagonal (fun p => ((hX.eigenvalues p : ℝ) : ℂ)) *
      star hX.eigenvectorUnitary.val := by
  conv_lhs => rw [hX.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  rfl

/-- `Re Tr e^X = ∑_p e^{λ_p}` for Hermitian `X`. -/
private theorem maximal_trace_exp {X : Matrix d d ℂ} (hX : X.IsHermitian) :
    (Matrix.trace (NormedSpace.exp X)).re = ∑ p, Real.exp (hX.eigenvalues p) := by
  set U : Matrix d d ℂ := hX.eigenvectorUnitary.val with hU
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hX.eigenvectorUnitary.property
  have hinv : U⁻¹ = star U := Matrix.inv_eq_left_inv hUU
  have hunit : IsUnit U :=
    (Matrix.isUnit_iff_isUnit_det U).2 (Matrix.isUnit_det_of_left_inverse hUU)
  have h := maximal_spectral hX
  rw [← hU, ← hinv] at h
  have hE : NormedSpace.exp X =
      U * NormedSpace.exp (diagonal (fun p => ((hX.eigenvalues p : ℝ) : ℂ))) * U⁻¹ := by
    rw [← Matrix.exp_conj _ _ hunit, ← h]
  rw [hE, Matrix.exp_diagonal, hinv, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, hUU, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  rw [← Complex.ofReal_exp, Complex.ofReal_re]

/-- The trace exponential of a Hermitian matrix has nonnegative real part. -/
private theorem maximal_trace_exp_nonneg {X : Matrix d d ℂ} (hX : X.IsHermitian) :
    0 ≤ (Matrix.trace (NormedSpace.exp X)).re := by
  rw [maximal_trace_exp hX]
  exact Finset.sum_nonneg fun p _ => (Real.exp_pos _).le

set_option backward.isDefEq.respectTransparency false in
/-- `M ↦ Re Tr e^M` is continuous. -/
private theorem maximal_continuous_re_trace_exp :
    Continuous (fun X : Matrix d d ℂ => (Matrix.trace (NormedSpace.exp X)).re) := by
  open scoped Matrix.Norms.Operator in
  exact Complex.continuous_re.comp (continuous_id.matrix_trace.comp NormedSpace.exp_continuous)

omit [DecidableEq d] in
/-- `⟨w, w⟩ = ∑_p |w_p|²`. -/
private theorem maximal_star_dot_self (w : d → ℂ) :
    star w ⬝ᵥ w = ((∑ p, ‖w p‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
  push_cast
  rfl

omit [DecidableEq d] in
/-- The diagonal entries of `M* M` and of `M M*` are the squared column and row norms. -/
private theorem maximal_star_mul_self_diag (M : Matrix d d ℂ) (p : d) :
    (star M * M) p p = ((∑ q, ‖M q p‖ ^ 2 : ℝ) : ℂ) ∧
      (M * star M) p p = ((∑ q, ‖M p q‖ ^ 2 : ℝ) : ℂ) := by
  constructor
  · rw [Matrix.mul_apply]
    push_cast
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.star_apply, Complex.star_def, Complex.conj_mul']
  · rw [Matrix.mul_apply]
    push_cast
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.star_apply, Complex.star_def, Complex.mul_conj']

/-- Peierls bound: `∑_p exp Re (W* H W)_{pp} ≤ Re Tr e^H` for Hermitian `H` and unitary `W`. -/
private theorem maximal_diag_le {H : Matrix d d ℂ} (hH : H.IsHermitian) (W : Matrix d d ℂ)
    (hW : star W * W = 1) :
    ∑ p, Real.exp ((star W * H * W) p p).re ≤ (Matrix.trace (NormedSpace.exp H)).re := by
  set U : Matrix d d ℂ := hH.eigenvectorUnitary.val with hU
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.property
  have hUU' : U * star U = 1 := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.property
  have hW' : W * star W = 1 := mul_eq_one_comm.1 hW
  set M : Matrix d d ℂ := star U * W with hM
  have hM1 : star M * M = 1 := by
    rw [hM, star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc U, hUU', Matrix.one_mul, hW]
  have hM2 : M * star M = 1 := by
    rw [hM, star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc W, hW', Matrix.one_mul, hUU]
  have hcol : ∀ p, ∑ q, ‖M q p‖ ^ 2 = 1 := by
    intro p
    have h := (maximal_star_mul_self_diag M p).1
    rw [hM1, Matrix.one_apply_eq] at h
    exact_mod_cast h.symm
  have hrow : ∀ q, ∑ p, ‖M q p‖ ^ 2 = 1 := by
    intro q
    have h := (maximal_star_mul_self_diag M q).2
    rw [hM2, Matrix.one_apply_eq] at h
    exact_mod_cast h.symm
  have hdiag : ∀ p, ((star W * H * W) p p).re = ∑ q, ‖M q p‖ ^ 2 * hH.eigenvalues q := by
    intro p
    have he : star W * H * W = star M * diagonal (fun q => ((hH.eigenvalues q : ℝ) : ℂ)) * M := by
      conv_lhs => rw [maximal_spectral hH]
      rw [hM, star_mul, star_star]
      simp only [← hU, Matrix.mul_assoc]
    rw [he, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply, Complex.star_def,
      show (starRingEnd ℂ) (M q p) * ((hH.eigenvalues q : ℝ) : ℂ) * M q p =
        ((starRingEnd ℂ) (M q p) * M q p) * ((hH.eigenvalues q : ℝ) : ℂ) by ring,
      Complex.conj_mul']
    norm_cast
  rw [maximal_trace_exp hH]
  calc ∑ p, Real.exp ((star W * H * W) p p).re
      ≤ ∑ p, ∑ q, ‖M q p‖ ^ 2 * Real.exp (hH.eigenvalues q) := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [hdiag p]
        have hJ := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun q => ‖M q p‖ ^ 2)
          (p := fun q => hH.eigenvalues q) (fun q _ => by positivity) (hcol p)
          (fun q _ => Set.mem_univ _)
        simpa only [smul_eq_mul] using hJ
    _ = ∑ q, Real.exp (hH.eigenvalues q) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.sum_mul, hrow q, one_mul]

/-- Peierls bound for one unit vector: `exp Re ⟨u, X u⟩ ≤ Re Tr e^X` for Hermitian `X`. -/
private theorem maximal_peierls {X : Matrix d d ℂ} (hX : X.IsHermitian) (u : d → ℂ)
    (hu : ∑ p, ‖u p‖ ^ 2 = 1) :
    Real.exp (star u ⬝ᵥ (X *ᵥ u)).re ≤ (Matrix.trace (NormedSpace.exp X)).re := by
  set U : Matrix d d ℂ := hX.eigenvectorUnitary.val with hU
  have hUU' : U * star U = 1 := Unitary.mul_star_self_of_mem hX.eigenvectorUnitary.property
  have hX' : X = U * diagonal (fun p => ((hX.eigenvalues p : ℝ) : ℂ)) * star U :=
    maximal_spectral hX
  set w := star U *ᵥ u with hw
  have hw1 : star u ᵥ* U = star w := by
    rw [hw, star_mulVec, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
  have hq : star u ⬝ᵥ (X *ᵥ u) =
      ((∑ p, hX.eigenvalues p * ‖w p‖ ^ 2 : ℝ) : ℂ) := by
    rw [congrArg (fun Y => star u ⬝ᵥ (Y *ᵥ u)) hX']
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hw1, ← hw]
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.star_def]
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Complex.conj_mul']
    ring
  have hn : ∑ p, ‖w p‖ ^ 2 = 1 := by
    have h1 : star w ⬝ᵥ w = star u ⬝ᵥ u := by
      rw [← hw1, ← dotProduct_mulVec, hw, mulVec_mulVec, hUU', one_mulVec]
    rw [maximal_star_dot_self, maximal_star_dot_self, hu] at h1
    exact_mod_cast h1
  rw [hq, Complex.ofReal_re, maximal_trace_exp hX]
  have hw0 : ∀ p, 0 ≤ ‖w p‖ ^ 2 := fun p => by positivity
  have hJ := (convexOn_exp).map_sum_le (t := Finset.univ) (w := fun p => ‖w p‖ ^ 2)
    (p := fun p => hX.eigenvalues p) (fun p _ => hw0 p) hn (fun p _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hJ
  refine (le_of_eq_of_le (by congr 1; exact Finset.sum_congr rfl fun p _ => mul_comm _ _)
    hJ).trans ?_
  refine Finset.sum_le_sum fun p _ => ?_
  have hp1 : ‖w p‖ ^ 2 ≤ 1 := by
    rw [← hn]
    exact Finset.single_le_sum (fun q _ => hw0 q) (Finset.mem_univ p)
  have := Real.exp_pos (hX.eigenvalues p)
  nlinarith

/-- Convexity of `Re Tr exp` on Hermitian matrices:
`Re Tr e^{aX + bY} ≤ a Re Tr e^X + b Re Tr e^Y` for `a, b ≥ 0`, `a + b = 1`. -/
private theorem maximal_trExp_convex {X Y : Matrix d d ℂ} (hX : X.IsHermitian)
    (hY : Y.IsHermitian) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (Matrix.trace (NormedSpace.exp ((a : ℂ) • X + (b : ℂ) • Y))).re ≤
      a * (Matrix.trace (NormedSpace.exp X)).re + b * (Matrix.trace (NormedSpace.exp Y)).re := by
  have hsa : ∀ t : ℝ, IsSelfAdjoint (t : ℂ) := fun t => Complex.conj_ofReal t
  have hH : ((a : ℂ) • X + (b : ℂ) • Y).IsHermitian := (hX.smul (hsa a)).add (hY.smul (hsa b))
  set U : Matrix d d ℂ := hH.eigenvectorUnitary.val with hU
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.property
  have hev : ∀ p, hH.eigenvalues p =
      a * ((star U * X * U) p p).re + b * ((star U * Y * U) p p).re := by
    intro p
    have h1 : star U * ((a : ℂ) • X + (b : ℂ) • Y) * U =
        diagonal (fun q => ((hH.eigenvalues q : ℝ) : ℂ)) := by
      conv_lhs => rw [maximal_spectral hH]
      rw [← hU]
      simp only [← Matrix.mul_assoc, hUU, Matrix.one_mul]
      rw [Matrix.mul_assoc, hUU, Matrix.mul_one]
    have h2 : star U * ((a : ℂ) • X + (b : ℂ) • Y) * U =
        (a : ℂ) • (star U * X * U) + (b : ℂ) • (star U * Y * U) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_mul]
    have h3 := congrFun (congrFun (h1.symm.trans h2) p) p
    rw [diagonal_apply_eq] at h3
    have h4 := congrArg Complex.re h3
    simpa [Complex.add_re, Complex.re_ofReal_mul] using h4
  rw [maximal_trace_exp hH]
  calc ∑ p, Real.exp (hH.eigenvalues p)
      ≤ ∑ p, (a * Real.exp ((star U * X * U) p p).re + b * Real.exp ((star U * Y * U) p p).re) := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [hev p]
        have := convexOn_exp.2 (Set.mem_univ ((star U * X * U) p p).re)
          (Set.mem_univ ((star U * Y * U) p p).re) ha hb hab
        simpa only [smul_eq_mul] using this
    _ = a * (∑ p, Real.exp ((star U * X * U) p p).re) +
          b * (∑ p, Real.exp ((star U * Y * U) p p).re) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by
        gcongr
        · exact maximal_diag_le hX U hUU
        · exact maximal_diag_le hY U hUU

omit [DecidableEq d] in
/-- `⟨u, B² u⟩ = ‖B u‖²` for Hermitian `B`. -/
private theorem maximal_quad_sq {B : Matrix d d ℂ} (hB : B.IsHermitian) (u : d → ℂ) :
    star u ⬝ᵥ ((B * B) *ᵥ u) = ((∑ p, ‖(B *ᵥ u) p‖ ^ 2 : ℝ) : ℂ) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← maximal_star_dot_self]
  congr 1
  rw [star_mulVec, hB.eq]

omit [DecidableEq d] in
/-- The quadratic form `M ↦ ⟨u, M u⟩` as a complex-linear map. -/
def maximal_quadLin (u : d → ℂ) : Matrix d d ℂ →ₗ[ℂ] ℂ where
  toFun M := star u ⬝ᵥ (M *ᵥ u)
  map_add' A B := by rw [add_mulVec, dotProduct_add]
  map_smul' r A := by
    simp only [RingHom.id_apply]
    rw [smul_mulVec, dotProduct_smul]

end Spectral

/-! ### Convexity of the two test functions -/

/-- `cosh` is nondecreasing on `[0, ∞)`. -/
private theorem maximal_cosh_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Real.cosh s ≤ Real.cosh t := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : 1 ≤ Real.exp s := Real.one_le_exp hs
  have h2 : Real.exp s ≤ Real.exp t := Real.exp_le_exp.2 hst
  have hst' : 0 < Real.exp s * Real.exp t := by positivity
  have key : Real.exp (-s) - Real.exp (-t) ≤ Real.exp t - Real.exp s := by
    rw [Real.exp_neg, Real.exp_neg, inv_sub_inv (Real.exp_pos _).ne' (Real.exp_pos _).ne']
    exact div_le_self (by linarith) (by nlinarith)
  linarith

/-- `x ↦ cosh(θ‖x‖)` is convex for `θ ≥ 0`. -/
private theorem maximal_convex_cosh {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℝ} (hθ : 0 ≤ θ) : ConvexOn ℝ Set.univ fun x : E => Real.cosh (θ * ‖x‖) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have h1 : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h2 : Real.cosh (θ * ‖a • x + b • y‖) ≤ Real.cosh (a * (θ * ‖x‖) + b * (θ * ‖y‖)) := by
    refine maximal_cosh_mono (by positivity) ?_
    nlinarith [mul_le_mul_of_nonneg_left h1 hθ]
  refine h2.trans ?_
  set s := θ * ‖x‖
  set t := θ * ‖y‖
  have e1 := convexOn_exp.2 (Set.mem_univ s) (Set.mem_univ t) ha hb hab
  have e2 := convexOn_exp.2 (Set.mem_univ (-s)) (Set.mem_univ (-t)) ha hb hab
  simp only [smul_eq_mul] at e1 e2
  rw [Real.cosh_eq, Real.cosh_eq, Real.cosh_eq]
  have : -(a * s + b * t) = a * -s + b * -t := by ring
  rw [this]
  linarith

section Line

variable {d : Type*} [Fintype d] [DecidableEq d] {κ : Type*} [Fintype κ]

omit [Fintype d] [DecidableEq d] in
/-- A Hermitian base plus a real combination of Hermitian directions is Hermitian. -/
private theorem maximal_line_isHermitian {A : Matrix d d ℂ} (hA : A.IsHermitian)
    (K : κ → Matrix d d ℂ) (hK : ∀ c, (K c).IsHermitian) (z : κ → ℝ) :
    (A + ∑ c, ((z c : ℝ) : ℂ) • K c).IsHermitian := by
  refine hA.add ?_
  exact Finset.sum_induction _ _ (fun _ _ ha hb => ha.add hb) isHermitian_zero
    fun c _ => (hK c).smul (Complex.conj_ofReal (z c))

/-- `z ↦ Re Tr exp(A + ∑_c z_c K_c)` is convex for Hermitian `A`, `K_c`. -/
private theorem maximal_convex_trExp {A : Matrix d d ℂ} (hA : A.IsHermitian)
    (K : κ → Matrix d d ℂ) (hK : ∀ c, (K c).IsHermitian) :
    ConvexOn ℝ Set.univ fun z : κ → ℝ =>
      (Matrix.trace (NormedSpace.exp (A + ∑ c, ((z c : ℝ) : ℂ) • K c))).re := by
  refine ⟨convex_univ, fun z _ z' _ a b ha hb hab => ?_⟩
  have hsum : A + ∑ c, (((a • z + b • z') c : ℝ) : ℂ) • K c =
      (a : ℂ) • (A + ∑ c, ((z c : ℝ) : ℂ) • K c) + (b : ℂ) • (A + ∑ c, ((z' c : ℝ) : ℂ) • K c) := by
    have hb' : (b : ℂ) = 1 - a := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; congr 1; linarith
    have hs : ∑ c, (((a • z + b • z') c : ℝ) : ℂ) • K c =
        (a : ℂ) • (∑ c, ((z c : ℝ) : ℂ) • K c) + (b : ℂ) • (∑ c, ((z' c : ℝ) : ℂ) • K c) := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_smul]
      push_cast
      rw [add_smul]
    rw [hs, hb']
    module
  simp only [smul_eq_mul]
  rw [hsum]
  exact maximal_trExp_convex (maximal_line_isHermitian hA K hK z)
    (maximal_line_isHermitian hA K hK z') ha hb hab

/-- `z ↦ Re Tr exp(A + ∑_c z_c K_c)` is continuous. -/
private theorem maximal_continuous_line (A : Matrix d d ℂ) (K : κ → Matrix d d ℂ) :
    Continuous fun z : κ → ℝ =>
      (Matrix.trace (NormedSpace.exp (A + ∑ c, ((z c : ℝ) : ℂ) • K c))).re :=
  maximal_continuous_re_trace_exp.comp (continuous_const.add (continuous_finsetSum _ fun c _ =>
    (Complex.continuous_ofReal.comp (continuous_apply c)).smul continuous_const))

end Line

/-! ### Gaussian tools on `ℝ^ι` -/

variable {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
  [∀ k, MeasurableSpace (Ωs k)]

/-- The standard Gaussian law on `ℝ^ι` is a probability measure. -/
private theorem maximal_stdGauss_prob : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss; infer_instance

/-- Every step variance is nonnegative for `γ > 0`. -/
private theorem maximal_stepVarN_nonneg (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (j : ℕ) :
    0 ≤ g.stepVarN γ j := by
  unfold GridNodes.stepVarN
  split_ifs with h
  · unfold GridNodes.stepVar remVar
    have h1 : g.time (Fin.castSucc ⟨j, h⟩) ≤ g.time (Fin.succ ⟨j, h⟩) :=
      g.strictMono.monotone Fin.castSucc_lt_succ.le
    have h2 := Real.exp_le_exp.2 (neg_le_neg h1)
    nlinarith
  · exact le_rfl

omit [Fintype ι] in
/-- The draw of a step before node `k` is measurable for the past at `k`. -/
private theorem maximal_measurable_drawAt {j k : ℕ} (hjk : j < k) :
    Measurable[gridPast k] fun ω : GridSpace ι n Ωs => drawAt ω j := by
  by_cases h : j < n
  · have he : (fun ω : GridSpace ι n Ωs => drawAt ω j) = fun ω => ω.2.1 ⟨j, h⟩ := by
      funext ω; simp [drawAt, h]
    rw [he, measurable_iff_comap_le]
    exact le_sup_of_le_right (le_iSup₂_of_le (⟨j, h⟩ : Fin n) hjk le_rfl)
  · have he : (fun ω : GridSpace ι n Ωs => drawAt ω j) = fun _ => 0 := by
      funext ω; simp [drawAt, h]
    rw [he]; exact measurable_const

/-- Reindexing `ℝ^ι` by `Fin |ι|`: integrability and an upper bound for the Gaussian mean transfer
from the reindexed function. -/
private theorem maximal_reindex (F : (ι → ℝ) → ℝ) {G : ℝ}
    (h : Integrable (fun x : Fin (Fintype.card ι) → ℝ => F fun c => x (Fintype.equivFin ι c))
        (Measure.pi fun _ : Fin (Fintype.card ι) => gaussianReal 0 1) ∧
      ∫ x, F (fun c => x (Fintype.equivFin ι c))
        ∂(Measure.pi fun _ : Fin (Fintype.card ι) => gaussianReal 0 1) ≤ G) :
    Integrable F (stdGauss ι) ∧ ∫ w, F w ∂stdGauss ι ≤ G := by
  set e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp := measurePreserving_piCongrLeft (fun _ : ι => gaussianReal 0 1) e
  have hfun : ⇑(MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e) =
      fun x c => x (Fintype.equivFin ι c) := by
    funext x c
    obtain ⟨i, rfl⟩ := e.surjective c
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    simp [e]
  refine ⟨?_, ?_⟩
  · unfold stdGauss
    refine (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).1 ?_
    rw [hfun]
    exact h.1
  · unfold stdGauss
    rw [← hmp.integral_comp' F]
    simp only [hfun]
    exact h.2

/-- Symmetric freeze, lower-integral form: for convex nonnegative `φ`, odd `h` and an even
`{0,1}`-valued factor `χ`, the lower integral of `φ(y + χ(w) h(w))` is at most any upper bound of
the Gaussian mean of `φ(y + h(w))`. -/
private theorem maximal_freeze_lint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (φ : E → ℝ) (hφ : ConvexOn ℝ Set.univ φ)
    (hφc : Continuous φ) (hφ0 : ∀ x, 0 ≤ φ x) (y : E) (h : (ι → ℝ) → E) (hh : Measurable h)
    (hodd : ∀ w, h (-w) = -h w) (χ : (ι → ℝ) → ℝ) (hχm : Measurable χ)
    (hχ01 : ∀ w, χ w = 0 ∨ χ w = 1) (hχeven : ∀ w, χ (-w) = χ w) {G : ℝ}
    (hint : Integrable (fun w => φ (y + h w)) (stdGauss ι))
    (hG : ∫ w, φ (y + h w) ∂stdGauss ι ≤ G) :
    ∫⁻ w, ENNReal.ofReal (φ (y + χ w • h w)) ∂stdGauss ι ≤ ENNReal.ofReal G := by
  have : IsProbabilityMeasure (stdGauss ι) := maximal_stdGauss_prob
  set S : Set (ι → ℝ) := {w | χ w = 1} with hSdef
  have hS : MeasurableSet S := hχm (measurableSet_singleton 1)
  have hfr : (fun w => φ (y + χ w • h w)) = fun w => φ (y + S.indicator h w) := by
    funext w
    rcases hχ01 w with h0 | h1
    · have : w ∉ S := by simp [hSdef, h0]
      simp [h0, this]
    · have : w ∈ S := by simp [hSdef, h1]
      simp [h1, this]
  have hint' : Integrable (fun w => φ (y + S.indicator h w)) (stdGauss ι) := by
    refine (hint.add (integrable_const (φ y))).mono'
      (hφc.measurable.comp ((hh.indicator hS).const_add y)).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (hφ0 _)]
    change _ ≤ φ (y + h w) + φ y
    by_cases hw : w ∈ S
    · simp only [Set.indicator_of_mem hw]
      linarith [hφ0 y]
    · simp only [Set.indicator_of_notMem hw, add_zero]
      linarith [hφ0 (y + h w)]
  rw [show (fun w => ENNReal.ofReal (φ (y + χ w • h w))) =
      fun w => ENNReal.ofReal (φ (y + S.indicator h w)) from funext fun w => by
        rw [congrFun hfr w],
    ← ofReal_integral_eq_lintegral_ofReal hint' (ae_of_all _ fun w => hφ0 _)]
  refine ENNReal.ofReal_le_ofReal ((gauss_symm_freeze_le φ hφ hφc y h hh hodd S hS
    (fun w => by simp [hSdef, hχeven]) hint).trans hG)

/-- Freezing one step of the grid, lower-integral form on an event of the past. -/
private theorem maximal_lfreeze (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k : Fin n) (F : GridSpace ι n Ωs → (ι → ℝ) → ℝ≥0∞)
    (hF : Measurable[MeasurableSpace.comap Prod.fst (gridPast k) ⊔
      MeasurableSpace.comap Prod.snd inferInstance] (Function.uncurry F))
    (A : Set (GridSpace ι n Ωs)) (hA : MeasurableSet[gridPast k] A) :
    ∫⁻ ω in A, F ω (ω.2.1 k) ∂gridMeasure P =
      ∫⁻ ω in A, ∫⁻ w, F ω w ∂stdGauss ι ∂gridMeasure P := by
  have : IsProbabilityMeasure (stdGauss ι) := maximal_stdGauss_prob
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  have hm := gridPast_le (ι := ι) (n := n) (Ωs := Ωs) k
  set G : GridSpace ι n Ωs → ι → ℝ := fun ω => ω.2.1 k with hGdef
  have hG : Measurable G :=
    (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  have hlaw : (gridMeasure P).map G = stdGauss ι :=
    ((measurePreserving_eval (fun _ : Fin n => stdGauss ι) k).comp
      (measurePreserving_fst.comp measurePreserving_snd)).map_eq
  have hfut : MeasurableSpace.comap G inferInstance ≤ gridFuture k :=
    le_sup_of_le_left (le_sup_of_le_right (le_iSup₂_of_le k le_rfl le_rfl))
  have hind : Indep (gridPast k) (MeasurableSpace.comap G inferInstance) (gridMeasure P) :=
    indep_of_indep_of_le_right (gridFuture_indep P k) hfut
  let mβ : MeasurableSpace (GridSpace ι n Ωs × ℝ≥0∞) :=
    @Prod.instMeasurableSpace _ _ (gridPast k) _
  set Z : GridSpace ι n Ωs → GridSpace ι n Ωs × ℝ≥0∞ :=
    fun ω => (ω, A.indicator (fun _ => 1) ω) with hZdef
  have hZp : Measurable[gridPast k, mβ] Z := by
    let : MeasurableSpace (GridSpace ι n Ωs) := gridPast k
    exact measurable_id.prodMk (measurable_const.indicator hA)
  have hZ : Measurable[inferInstance, mβ] Z := hZp.mono hm le_rfl
  have hindZ : IndepFun Z G (gridMeasure P) := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hind hZp.comap_le
  set H : (GridSpace ι n Ωs × ℝ≥0∞) × (ι → ℝ) → ℝ≥0∞ := fun p => p.1.2 * F p.1.1 p.2 with hH
  have hHm : Measurable[@Prod.instMeasurableSpace _ _ mβ _] H := by
    let : MeasurableSpace (GridSpace ι n Ωs) := gridPast k
    exact (measurable_snd.comp measurable_fst).mul
      (hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have key := maximal_indep_lintegral (mβ := mβ) Z G hZ hG hindZ H hHm
  rw [hlaw] at key
  rw [← lintegral_indicator (hm _ hA), ← lintegral_indicator (hm _ hA)]
  convert key using 2
  · funext ω
    by_cases h : ω ∈ A <;> simp [hH, hZdef, hGdef, h]
  · funext ω
    simp only [hH, hZdef]
    rw [lintegral_const_mul' _ _ (by by_cases h : ω ∈ A <;> simp [h])]
    by_cases h : ω ∈ A <;> simp [h]

/-! ### The vector maximal inequality -/

/-- Vector `cosh` maximal inequality, Euclidean values, same freeze and cap. -/
theorem grid_cosh_maximal (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) {m : ℕ}
    (b : ℕ → ι → GridSpace ι n Ωs → EuclideanSpace ℝ (Fin m))
    (hb : ∀ j c, Measurable[gridPast j] (b j c)) (χ : ℕ → GridSpace ι n Ωs → (ι → ℝ) → ℝ)
    (hχm : ∀ j, Measurable[MeasurableSpace.comap Prod.fst (gridPast j) ⊔
      MeasurableSpace.comap Prod.snd inferInstance] (Function.uncurry (χ j)))
    (hχ01 : ∀ j ω w, χ j ω w = 0 ∨ χ j ω w = 1) (hχeven : ∀ j ω w, χ j ω (-w) = χ j ω w)
    {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r)
    (hcap : ∀ ω, ∑ j ∈ Finset.range n, g.stepVarN γ j * ∑ c, ‖b j c ω‖ ^ 2 ≤ σ ^ 2) :
    gridMeasure P {ω | ∃ k ≤ n, r ≤ ‖∑ j ∈ Finset.range k,
        (χ j ω (drawAt ω j) * Real.sqrt (g.stepVarN γ j)) • ∑ c, drawAt ω j c • b j c ω‖} ≤
      ENNReal.ofReal (2 * Real.exp (-r ^ 2 / (2 * σ ^ 2))) := by
  have : IsProbabilityMeasure (stdGauss ι) := maximal_stdGauss_prob
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  have hv0 : ∀ j, 0 ≤ g.stepVarN γ j := maximal_stepVarN_nonneg g hγ
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = r / σ ^ 2 := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := hθ ▸ div_nonneg hr (sq_nonneg _)
  -- the sum `S`, its bracket `V` and the process `Z = cosh(θ‖S‖) e^{-θ²V/2}`
  let S : ℕ → GridSpace ι n Ωs → EuclideanSpace ℝ (Fin m) := fun k ω =>
    ∑ j ∈ Finset.range k,
      (χ j ω (drawAt ω j) * Real.sqrt (g.stepVarN γ j)) • ∑ c, drawAt ω j c • b j c ω
  let V : ℕ → GridSpace ι n Ωs → ℝ := fun k ω =>
    ∑ j ∈ Finset.range k, g.stepVarN γ j * ∑ c, ‖b j c ω‖ ^ 2
  let Z : ℕ → GridSpace ι n Ωs → ℝ := fun k ω =>
    Real.cosh (θ * ‖S k ω‖) * Real.exp (-(θ ^ 2 / 2 * V k ω))
  -- measurability for the past
  have hbp : ∀ {j k : ℕ}, j ≤ k → ∀ c, Measurable[gridPast k] (b j c) :=
    fun h c => (hb _ c).mono (gridPast_mono h) le_rfl
  have hVm : ∀ k m', m' ≤ k + 1 → Measurable[gridPast k] (V m') := by
    intro k m' hm
    refine Finset.measurable_sum _ fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.1 ((Finset.mem_range.1 hj).trans_le hm)
    exact (Finset.measurable_sum _ fun c _ =>
      (measurable_norm.comp (hbp hjk c)).pow_const 2).const_mul _
  have hSm : ∀ k, Measurable[gridPast k] (S k) := by
    intro k
    refine Finset.measurable_sum _ fun j hj => ?_
    have hjk : j < k := Finset.mem_range.1 hj
    have hpair : Measurable[gridPast k,
        MeasurableSpace.comap Prod.fst (gridPast j) ⊔
          MeasurableSpace.comap Prod.snd inferInstance]
        fun ω : GridSpace ι n Ωs => (ω, drawAt ω j) :=
      (measurable_id'' (gridPast_mono hjk.le)).prodMk (maximal_measurable_drawAt hjk)
    refine (((hχm j).comp hpair).mul_const _).smul (Finset.measurable_sum _ fun c _ => ?_)
    exact ((measurable_pi_apply c).comp (maximal_measurable_drawAt hjk)).smul (hbp hjk.le c)
  have hZm : ∀ k, Measurable[gridPast k] (Z k) := fun k =>
    (Real.continuous_cosh.measurable.comp ((measurable_norm.comp (hSm k)).const_mul _)).mul
      ((hVm k k (Nat.le_succ k)).const_mul _).neg.exp
  -- the supermartingale step
  have hstep : ∀ k < n, ∀ A : Set (GridSpace ι n Ωs), MeasurableSet[gridPast k] A →
      A ⊆ {ω | Z k ω < Real.exp (θ * r - θ ^ 2 * σ ^ 2 / 2) / 2} →
      ∫⁻ ω in A, ENNReal.ofReal (Z (k + 1) ω) ∂gridMeasure P ≤
        ∫⁻ ω in A, ENNReal.ofReal (Z k ω) ∂gridMeasure P := by
    intro k hk A hA _
    let F : GridSpace ι n Ωs → (ι → ℝ) → ℝ≥0∞ := fun ω w =>
      ENNReal.ofReal (Real.cosh (θ * ‖S k ω + (χ k ω w * Real.sqrt (g.stepVarN γ k)) •
        ∑ c, w c • b k c ω‖) * Real.exp (-(θ ^ 2 / 2 * V (k + 1) ω)))
    have hF : Measurable[MeasurableSpace.comap Prod.fst (gridPast k) ⊔
        MeasurableSpace.comap Prod.snd inferInstance] (Function.uncurry F) := by
      let : MeasurableSpace (GridSpace ι n Ωs) := gridPast k
      have hS1 : Measurable fun p : GridSpace ι n Ωs × (ι → ℝ) => S k p.1 :=
        (hSm k).comp measurable_fst
      have hV1 : Measurable fun p : GridSpace ι n Ωs × (ι → ℝ) => V (k + 1) p.1 :=
        (hVm k (k + 1) le_rfl).comp measurable_fst
      have hsum : Measurable fun p : GridSpace ι n Ωs × (ι → ℝ) => ∑ c, p.2 c • b k c p.1 :=
        Finset.measurable_sum _ fun c _ =>
          ((measurable_pi_apply c).comp measurable_snd).smul ((hb k c).comp measurable_fst)
      have hinc : Measurable fun p : GridSpace ι n Ωs × (ι → ℝ) =>
          (χ k p.1 p.2 * Real.sqrt (g.stepVarN γ k)) • ∑ c, p.2 c • b k c p.1 :=
        ((hχm k).mul_const _).smul hsum
      exact ENNReal.measurable_ofReal.comp
        ((Real.continuous_cosh.measurable.comp ((hS1.add hinc).norm.const_mul _)).mul
          (hV1.const_mul _).neg.exp)
    have heq : ∀ ω, ENNReal.ofReal (Z (k + 1) ω) = F ω (ω.2.1 ⟨k, hk⟩) := by
      intro ω
      have hd : drawAt ω k = ω.2.1 ⟨k, hk⟩ := by simp [drawAt, hk]
      simp only [Z, S, F, Finset.sum_range_succ, hd]
    rw [lintegral_congr heq, maximal_lfreeze P ⟨k, hk⟩ F hF A hA]
    refine lintegral_mono fun ω => ?_
    -- one frozen Gaussian step at the fixed past `ω`
    set v := g.stepVarN γ k with hv
    have hv0' : 0 ≤ v := hv0 k
    set E := Real.exp (-(θ ^ 2 / 2 * V (k + 1) ω)) with hE
    let h : (ι → ℝ) → EuclideanSpace ℝ (Fin m) := fun w => Real.sqrt v • ∑ c, w c • b k c ω
    have hh : Measurable h := by
      change Measurable fun w : ι → ℝ => Real.sqrt v • ∑ c, w c • b k c ω
      fun_prop
    have hodd : ∀ w, h (-w) = -h w := fun w => by
      simp only [h, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, smul_neg]
    have hχw : Measurable (χ k ω) :=
      (hχm k).comp (@measurable_prodMk_left _ _ (gridPast k) _ ω)
    set e := Fintype.equivFin ι with he
    let b' : Fin (Fintype.card ι) → EuclideanSpace ℝ (Fin m) := fun i =>
      Real.sqrt v • b k (e.symm i) ω
    have hstepG := gauss_cosh_step (S k ω) b' θ
    have hre : (fun x : Fin (Fintype.card ι) → ℝ =>
        Real.cosh (θ * ‖S k ω + h fun c => x (e c)‖)) =
        fun x => Real.cosh (θ * ‖S k ω + ∑ i, x i • b' i‖) := by
      funext x
      have hs : ∑ c, x (e c) • b k c ω = ∑ i, x i • b k (e.symm i) ω :=
        Fintype.sum_equiv e _ _ fun c => by simp
      simp only [h, b']
      rw [hs, Finset.smul_sum,
        Finset.sum_congr rfl fun i _ => smul_comm (Real.sqrt v) (x i) (b k (e.symm i) ω)]
    rw [← hre] at hstepG
    obtain ⟨hint, hG⟩ := maximal_reindex (fun w => Real.cosh (θ * ‖S k ω + h w‖)) hstepG
    have hfr := maximal_freeze_lint (fun x => Real.cosh (θ * ‖x‖)) (maximal_convex_cosh hθ0)
      (Real.continuous_cosh.comp (continuous_const.mul continuous_norm))
      (fun x => (Real.cosh_pos _).le) (S k ω) h hh hodd (χ k ω) hχw (hχ01 k ω) (hχeven k ω)
      hint hG
    have hFω : ∀ w, F ω w =
        ENNReal.ofReal (Real.cosh (θ * ‖S k ω + χ k ω w • h w‖)) * ENNReal.ofReal E := by
      intro w
      rw [← ENNReal.ofReal_mul (Real.cosh_pos _).le]
      simp only [F, h, hE, mul_smul, ← hv]
    have hb2 : ∑ i, ‖b' i‖ ^ 2 / 2 = v * (∑ c, ‖b k c ω‖ ^ 2) / 2 := by
      have h1 : ∀ i, ‖b' i‖ ^ 2 / 2 = v * ‖b k (e.symm i) ω‖ ^ 2 / 2 := fun i => by
        simp only [b', norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt hv0']
      rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_div, ← Finset.mul_sum,
        Fintype.sum_equiv e.symm (fun i => ‖b k (e.symm i) ω‖ ^ 2) (fun c => ‖b k c ω‖ ^ 2)
          (fun i => rfl)]
    rw [lintegral_congr hFω, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    calc (∫⁻ w, ENNReal.ofReal (Real.cosh (θ * ‖S k ω + χ k ω w • h w‖)) ∂stdGauss ι) *
          ENNReal.ofReal E
        ≤ ENNReal.ofReal (Real.cosh (θ * ‖S k ω‖) *
            Real.exp (θ ^ 2 * ∑ i, ‖b' i‖ ^ 2 / 2)) * ENNReal.ofReal E := by
          gcongr
      _ = ENNReal.ofReal (Z k ω) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          simp only [Z, hE, V, Finset.sum_range_succ, hb2]
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  -- the start and Ville at the level `e^{θr − θ²σ²/2}/2`
  have h0 : ∫⁻ ω, ENNReal.ofReal (Z 0 ω) ∂gridMeasure P ≤ ENNReal.ofReal 1 := by
    simp [Z, S, V]
  set lam := Real.exp (θ * r - θ ^ 2 * σ ^ 2 / 2) / 2 with hlam
  have hlam0 : 0 < lam := by positivity
  have hmax := maximal_lintegral (𝓕 := gridFiltration) (M := Z) (P := gridMeasure P) n hZm h0
    (lam := lam) hstep
  have hsub : {ω : GridSpace ι n Ωs | ∃ k ≤ n, r ≤ ‖∑ j ∈ Finset.range k,
        (χ j ω (drawAt ω j) * Real.sqrt (g.stepVarN γ j)) • ∑ c, drawAt ω j c • b j c ω‖} ⊆
      {ω | ∃ j ≤ n, lam ≤ Z j ω} := by
    rintro ω ⟨k, hk, hrk⟩
    refine ⟨k, hk, ?_⟩
    have hVk : V k ω ≤ σ ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun j _ _ =>
        mul_nonneg (hv0 j) (Finset.sum_nonneg fun c _ => sq_nonneg _)).trans (hcap ω)
    have hcosh : Real.exp (θ * r) / 2 ≤ Real.cosh (θ * ‖S k ω‖) := by
      have h1 : Real.exp (θ * r) ≤ Real.exp (θ * ‖S k ω‖) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hrk hθ0)
      rw [Real.cosh_eq]
      have := Real.exp_pos (-(θ * ‖S k ω‖))
      linarith
    have hexp : Real.exp (-(θ ^ 2 * σ ^ 2 / 2)) ≤ Real.exp (-(θ ^ 2 / 2 * V k ω)) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hVk (sq_nonneg θ)
      linarith
    calc lam = Real.exp (θ * r) / 2 * Real.exp (-(θ ^ 2 * σ ^ 2 / 2)) := by
          rw [hlam, sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ Z k ω := mul_le_mul hcosh hexp (Real.exp_pos _).le (Real.cosh_pos _).le
  refine (measure_mono hsub).trans ((maximal_le_div hlam0 hmax).trans_eq ?_)
  congr 1
  rw [hlam, one_div, inv_div, div_eq_mul_inv, ← Real.exp_neg, hθ]
  congr 2
  field_simp
  ring

/-! ### The matrix maximal inequality -/

/-- Trace-exponential maximal inequality for a predictable Hermitian Gaussian sum with the
same freeze and the bracket cap `∑ v_j ∑_c B_{j,c}² ≼ σ² I`. -/
theorem grid_matrix_maximal (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) {d : Type*} [Fintype d] [DecidableEq d]
    (B : ℕ → ι → GridSpace ι n Ωs → Matrix d d ℂ) (hBm : ∀ j c, Measurable[gridPast j] (B j c))
    (hBh : ∀ j c ω, (B j c ω).IsHermitian) (χ : ℕ → GridSpace ι n Ωs → (ι → ℝ) → ℝ)
    (hχm : ∀ j, Measurable[MeasurableSpace.comap Prod.fst (gridPast j) ⊔
      MeasurableSpace.comap Prod.snd inferInstance] (Function.uncurry (χ j)))
    (hχ01 : ∀ j ω w, χ j ω w = 0 ∨ χ j ω w = 1) (hχeven : ∀ j ω w, χ j ω (-w) = χ j ω w)
    {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r)
    (hcap : ∀ ω (u : d → ℂ), ∑ j ∈ Finset.range n, g.stepVarN γ j *
      ∑ c, ∑ p, ‖(B j c ω *ᵥ u) p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖u p‖ ^ 2) :
    gridMeasure P {ω | ∃ k ≤ n, ∃ u : d → ℂ, ∑ p, ‖u p‖ ^ 2 = 1 ∧
        r ≤ (star u ⬝ᵥ ((∑ j ∈ Finset.range k,
          ((χ j ω (drawAt ω j) * Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
            ∑ c, ((drawAt ω j c : ℝ) : ℂ) • B j c ω) *ᵥ u)).re} ≤
      ENNReal.ofReal (Fintype.card d * Real.exp (-r ^ 2 / (2 * σ ^ 2))) := by
  have : IsProbabilityMeasure (stdGauss ι) := maximal_stdGauss_prob
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  have : SecondCountableTopology (Matrix d d ℂ) :=
    inferInstanceAs (SecondCountableTopology (d → d → ℂ))
  have hv0 : ∀ j, 0 ≤ g.stepVarN γ j := maximal_stepVarN_nonneg g hγ
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = r / σ ^ 2 := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := hθ ▸ div_nonneg hr (sq_nonneg _)
  have hsa : ∀ t : ℝ, IsSelfAdjoint (t : ℂ) := fun t => Complex.conj_ofReal t
  -- the sum `X`, its bracket `V`, `Y = θX − θ²V/2` and the process `Z = Re Tr e^Y`
  let X : ℕ → GridSpace ι n Ωs → Matrix d d ℂ := fun k ω => ∑ j ∈ Finset.range k,
    ((χ j ω (drawAt ω j) * Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
      ∑ c, ((drawAt ω j c : ℝ) : ℂ) • B j c ω
  let V : ℕ → GridSpace ι n Ωs → Matrix d d ℂ := fun k ω => ∑ j ∈ Finset.range k,
    ((g.stepVarN γ j : ℝ) : ℂ) • ∑ c, B j c ω * B j c ω
  let Y : ℕ → GridSpace ι n Ωs → Matrix d d ℂ := fun k ω =>
    (θ : ℂ) • X k ω - ((θ ^ 2 / 2 : ℝ) : ℂ) • V k ω
  let Z : ℕ → GridSpace ι n Ωs → ℝ := fun k ω => (Matrix.trace (NormedSpace.exp (Y k ω))).re
  let K : ℕ → ι → GridSpace ι n Ωs → Matrix d d ℂ := fun j c ω =>
    ((θ * Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) • B j c ω
  have hBB : ∀ j c ω, (B j c ω * B j c ω).IsHermitian := fun j c ω => by
    nth_rewrite 2 [← (hBh j c ω).eq]; exact isHermitian_mul_conjTranspose_self _
  have hXh : ∀ k ω, (X k ω).IsHermitian := fun k ω =>
    Finset.sum_induction _ _ (fun _ _ ha hb => ha.add hb) isHermitian_zero fun j _ =>
      (Finset.sum_induction _ _ (fun _ _ ha hb => ha.add hb) isHermitian_zero
        fun c _ => (hBh j c ω).smul (hsa _)).smul (hsa _)
  have hVh : ∀ k ω, (V k ω).IsHermitian := fun k ω =>
    Finset.sum_induction _ _ (fun _ _ ha hb => ha.add hb) isHermitian_zero fun j _ =>
      (Finset.sum_induction _ _ (fun _ _ ha hb => ha.add hb) isHermitian_zero
        fun c _ => hBB j c ω).smul (hsa _)
  have hYh : ∀ k ω, (Y k ω).IsHermitian := fun k ω =>
    ((hXh k ω).smul (hsa θ)).sub ((hVh k ω).smul (hsa _))
  have hKh : ∀ j c ω, (K j c ω).IsHermitian := fun j c ω => (hBh j c ω).smul (hsa _)
  -- measurability for the past
  have hBp : ∀ {j k : ℕ}, j ≤ k → ∀ c, Measurable[gridPast k] (B j c) :=
    fun h c => (hBm _ c).mono (gridPast_mono h) le_rfl
  have hVm : ∀ k, Measurable[gridPast k] (V k) := by
    intro k
    refine Finset.measurable_sum _ fun j hj => ?_
    have hjk : j ≤ k := (Finset.mem_range.1 hj).le
    exact (Finset.measurable_sum _ fun c _ => (hBp hjk c).mul (hBp hjk c)).const_smul
      ((g.stepVarN γ j : ℝ) : ℂ)
  have hXm : ∀ k, Measurable[gridPast k] (X k) := by
    intro k
    refine Finset.measurable_sum _ fun j hj => ?_
    have hjk : j < k := Finset.mem_range.1 hj
    have hpair : Measurable[gridPast k,
        MeasurableSpace.comap Prod.fst (gridPast j) ⊔
          MeasurableSpace.comap Prod.snd inferInstance]
        fun ω : GridSpace ι n Ωs => (ω, drawAt ω j) :=
      (measurable_id'' (gridPast_mono hjk.le)).prodMk (maximal_measurable_drawAt hjk)
    refine (Complex.measurable_ofReal.comp (((hχm j).comp hpair).mul_const _)).smul
      (Finset.measurable_sum _ fun c _ => ?_)
    exact (Complex.measurable_ofReal.comp ((measurable_pi_apply c).comp
      (maximal_measurable_drawAt hjk))).smul (hBp hjk.le c)
  have hYm : ∀ k, Measurable[gridPast k] (Y k) := fun k => by
    have h := ((hXm k).const_smul (θ : ℂ)).sub ((hVm k).const_smul ((θ ^ 2 / 2 : ℝ) : ℂ))
    exact h
  have hZm : ∀ k, Measurable[gridPast k] (Z k) := fun k =>
    maximal_continuous_re_trace_exp.measurable.comp (hYm k)
  -- the supermartingale step
  have hstep : ∀ k < n, ∀ A : Set (GridSpace ι n Ωs), MeasurableSet[gridPast k] A →
      A ⊆ {ω | Z k ω < Real.exp (θ * r - θ ^ 2 * σ ^ 2 / 2)} →
      ∫⁻ ω in A, ENNReal.ofReal (Z (k + 1) ω) ∂gridMeasure P ≤
        ∫⁻ ω in A, ENNReal.ofReal (Z k ω) ∂gridMeasure P := by
    intro k hk A hA _
    let A0 : GridSpace ι n Ωs → Matrix d d ℂ := fun ω =>
      Y k ω - (1 / 2 : ℂ) • ∑ c, K k c ω * K k c ω
    have hKKh : ∀ c ω, (K k c ω * K k c ω).IsHermitian := fun c ω => by
      nth_rewrite 2 [← (hKh k c ω).eq]; exact isHermitian_mul_conjTranspose_self _
    have hhalf : IsSelfAdjoint (1 / 2 : ℂ) := by
      have := hsa (1 / 2); push_cast at this; exact this
    have hA0h : ∀ ω, (A0 ω).IsHermitian := fun ω =>
      (hYh k ω).sub (IsHermitian.smul
        (Finset.sum_induction _ (fun M : Matrix d d ℂ => M.IsHermitian)
          (fun _ _ ha hb => ha.add hb) isHermitian_zero fun c _ => hKKh c ω) hhalf)
    let F : GridSpace ι n Ωs → (ι → ℝ) → ℝ≥0∞ := fun ω w => ENNReal.ofReal
      (Matrix.trace (NormedSpace.exp (A0 ω + ∑ c, ((χ k ω w * w c : ℝ) : ℂ) • K k c ω))).re
    have hF : Measurable[MeasurableSpace.comap Prod.fst (gridPast k) ⊔
        MeasurableSpace.comap Prod.snd inferInstance] (Function.uncurry F) := by
      let : MeasurableSpace (GridSpace ι n Ωs) := gridPast k
      have hK : ∀ c, Measurable (K k c) := fun c =>
        (hBm k c).const_smul ((θ * Real.sqrt (g.stepVarN γ k) : ℝ) : ℂ)
      have hsum0 : Measurable fun ω => ∑ c, K k c ω * K k c ω :=
        Finset.measurable_sum _ fun c _ => (hK c).mul (hK c)
      have hA0 : Measurable A0 := by
        have h := (hYm k).sub (hsum0.const_smul (1 / 2 : ℂ))
        exact h
      have hsum : Measurable fun p : GridSpace ι n Ωs × (ι → ℝ) =>
          ∑ c, ((χ k p.1 p.2 * p.2 c : ℝ) : ℂ) • K k c p.1 :=
        Finset.measurable_sum _ fun c _ =>
          (Complex.measurable_ofReal.comp ((hχm k).mul
            ((measurable_pi_apply c).comp measurable_snd))).smul ((hK c).comp measurable_fst)
      exact ENNReal.measurable_ofReal.comp
        (maximal_continuous_re_trace_exp.measurable.comp ((hA0.comp measurable_fst).add hsum))
    have heq : ∀ ω, ENNReal.ofReal (Z (k + 1) ω) = F ω (ω.2.1 ⟨k, hk⟩) := by
      intro ω
      have hd : drawAt ω k = ω.2.1 ⟨k, hk⟩ := by simp [drawAt, hk]
      set G := ω.2.1 ⟨k, hk⟩ with hG
      set v := g.stepVarN γ k with hv
      have hvv : ((Real.sqrt v : ℝ) : ℂ) * ((Real.sqrt v : ℝ) : ℂ) = (v : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hv0 k)]
      set S1 := ∑ c, ((G c : ℝ) : ℂ) • B k c ω with hS1
      set S2 := ∑ c, B k c ω * B k c ω with hS2
      have hKK : ∑ c, K k c ω * K k c ω = ((θ : ℂ) * θ * v) • S2 := by
        rw [hS2, Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [K, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← hv]
        congr 1
        push_cast
        rw [← hvv]
        ring
      have hKg : ∑ c, ((χ k ω G * G c : ℝ) : ℂ) • K k c ω =
          (θ : ℂ) • (((χ k ω G * Real.sqrt v : ℝ) : ℂ) • S1) := by
        rw [hS1, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [K, smul_smul, ← hv]
        congr 1
        push_cast
        ring
      have hY1 : Y (k + 1) ω = (θ : ℂ) • (X k ω + ((χ k ω G * Real.sqrt v : ℝ) : ℂ) • S1) -
          ((θ ^ 2 / 2 : ℝ) : ℂ) • (V k ω + (v : ℂ) • S2) := by
        simp only [Y, X, V, Finset.sum_range_succ, hd, ← hv, ← hS1, ← hS2]
      have hM : Y (k + 1) ω = (Y k ω - (1 / 2 : ℂ) • ∑ c, K k c ω * K k c ω) +
          ∑ c, ((χ k ω G * G c : ℝ) : ℂ) • K k c ω := by
        rw [hY1, hKK, hKg]
        simp only [Y]
        push_cast
        module
      simp only [Z, F, A0, hM]
    rw [lintegral_congr heq, maximal_lfreeze P ⟨k, hk⟩ F hF A hA]
    refine lintegral_mono fun ω => ?_
    -- one frozen Gaussian step at the fixed past `ω`
    have hχw : Measurable (χ k ω) :=
      (hχm k).comp (@measurable_prodMk_left _ _ (gridPast k) _ ω)
    set e := Fintype.equivFin ι with he
    let φ : (ι → ℝ) → ℝ := fun z =>
      (Matrix.trace (NormedSpace.exp (A0 ω + ∑ c, ((z c : ℝ) : ℂ) • K k c ω))).re
    have hstepG := gauss_trExp_step (Y k ω) (fun i => K k (e.symm i) ω) (hYh k ω)
      (fun i => hKh k _ ω)
    have hre : (fun x : Fin (Fintype.card ι) → ℝ => φ (0 + id fun c => x (e c))) =
        fun x => (Matrix.trace (NormedSpace.exp (Y k ω + (∑ i, ((x i : ℝ) : ℂ) • K k (e.symm i) ω) -
          (1 / 2 : ℂ) • ∑ i, K k (e.symm i) ω * K k (e.symm i) ω))).re := by
      funext x
      have hs1 : ∑ c, ((x (e c) : ℝ) : ℂ) • K k c ω = ∑ i, ((x i : ℝ) : ℂ) • K k (e.symm i) ω :=
        Fintype.sum_equiv e _ _ fun c => by simp
      have hs2 : ∑ c, K k c ω * K k c ω = ∑ i, K k (e.symm i) ω * K k (e.symm i) ω :=
        Fintype.sum_equiv e _ _ fun c => by simp
      simp only [φ, A0, zero_add, id, hs1, hs2]
      rw [sub_add_eq_add_sub]
    rw [← hre] at hstepG
    obtain ⟨hint, hG⟩ := maximal_reindex (fun w => φ (0 + id w)) hstepG
    have hfr := maximal_freeze_lint φ (maximal_convex_trExp (hA0h ω) _ fun c => hKh k c ω)
      (maximal_continuous_line _ _)
      (fun z => maximal_trace_exp_nonneg (maximal_line_isHermitian (hA0h ω) _
        (fun c => hKh k c ω) z)) 0 id measurable_id (fun w => rfl) (χ k ω) hχw (hχ01 k ω)
      (hχeven k ω) hint hG
    refine le_of_eq_of_le (lintegral_congr fun w => ?_) hfr
    simp only [F, φ, zero_add, id, Pi.smul_apply, smul_eq_mul]
  -- the start and Ville at the level `e^{θr − θ²σ²/2}`
  have h0 : ∫⁻ ω, ENNReal.ofReal (Z 0 ω) ∂gridMeasure P ≤ ENNReal.ofReal (Fintype.card d) := by
    simp [Z, Y, X, V]
  set lam := Real.exp (θ * r - θ ^ 2 * σ ^ 2 / 2) with hlam
  have hlam0 : 0 < lam := Real.exp_pos _
  have hmax := maximal_lintegral (𝓕 := gridFiltration) (M := Z) (P := gridMeasure P) n hZm h0
    (lam := lam) hstep
  have hsub : {ω : GridSpace ι n Ωs | ∃ k ≤ n, ∃ u : d → ℂ, ∑ p, ‖u p‖ ^ 2 = 1 ∧
        r ≤ (star u ⬝ᵥ ((∑ j ∈ Finset.range k,
          ((χ j ω (drawAt ω j) * Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
            ∑ c, ((drawAt ω j c : ℝ) : ℂ) • B j c ω) *ᵥ u)).re} ⊆
      {ω | ∃ j ≤ n, lam ≤ Z j ω} := by
    rintro ω ⟨k, hk, u, hu, hrk⟩
    refine ⟨k, hk, ?_⟩
    have hVq : (maximal_quadLin u (V k ω)).re =
        ∑ j ∈ Finset.range k, g.stepVarN γ j * ∑ c, ∑ p, ‖(B j c ω *ᵥ u) p‖ ^ 2 := by
      simp only [V, map_sum, map_smul, smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [show maximal_quadLin u (B j c ω * B j c ω) = star u ⬝ᵥ ((B j c ω * B j c ω) *ᵥ u)
        from rfl, maximal_quad_sq (hBh j c ω) u, Complex.ofReal_re]
    have hVk : (maximal_quadLin u (V k ω)).re ≤ σ ^ 2 := by
      rw [hVq]
      refine le_trans ?_ ((hcap ω u).trans_eq (by rw [hu, mul_one]))
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun j _ _ =>
        mul_nonneg (hv0 j) (Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun p _ => by positivity)
    have hYq : (star u ⬝ᵥ (Y k ω *ᵥ u)).re =
        θ * (star u ⬝ᵥ (X k ω *ᵥ u)).re - θ ^ 2 / 2 * (maximal_quadLin u (V k ω)).re := by
      rw [show star u ⬝ᵥ (Y k ω *ᵥ u) = maximal_quadLin u (Y k ω) from rfl]
      simp only [Y, map_sub, map_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul]
      rfl
    have hP := maximal_peierls (hYh k ω) u hu
    refine le_trans ?_ hP
    refine Real.exp_le_exp.2 ?_
    rw [hYq]
    have h1 : θ * r ≤ θ * (star u ⬝ᵥ (X k ω *ᵥ u)).re := mul_le_mul_of_nonneg_left hrk hθ0
    have h2 : θ ^ 2 / 2 * (maximal_quadLin u (V k ω)).re ≤ θ ^ 2 / 2 * σ ^ 2 :=
      mul_le_mul_of_nonneg_left hVk (by positivity)
    linarith
  refine (measure_mono hsub).trans ((maximal_le_div hlam0 hmax).trans_eq ?_)
  congr 1
  rw [hlam, div_eq_mul_inv, ← Real.exp_neg, hθ]
  congr 2
  field_simp
  ring

end Anderson2D.Grid
