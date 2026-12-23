module

public import Anderson2D.Spatial.TestsDet
public import Anderson2D.Grid.Restart
public import Anderson2D.Grid.Azuma
public import Anderson2D.Grid.CondMax
public import Anderson2D.Grid.Maximal
public import Anderson2D.Flow.GridStep
public import Anderson2D.Flow.StopRun

/-!
# Tools for (6.3) on the node grid

Conditional forms of the vector and matrix maximal inequalities of §6.1.2 on an event of the
grid past, exponential moments from conditional Gaussian tails, the piece schedule of §6.2.4 and
the bracket bounds of the matrix, scalar and vector tests of §6.2.4–§6.2.5.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace Anderson2D.Spatial

section MaximalCond

open scoped NNReal ENNReal Classical


/-- A nonnegative adapted process whose lower integral at time `0` is at most `c` and which does
not increase in mean on past events where it is below `lam` satisfies
`lam · P(∃ j ≤ K, lam ≤ M_j) ≤ c`. -/
private theorem stoppedSteps_lintegral {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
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

/-- Integrating out an independent coordinate, lower-integral form. -/
private theorem stoppedSteps_indep_lintegral {Ω β γ : Type*} {mΩ : MeasurableSpace Ω}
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
private theorem stoppedSteps_spectral {X : Matrix d d ℂ} (hX : X.IsHermitian) :
    X = hX.eigenvectorUnitary.val * diagonal (fun p => ((hX.eigenvalues p : ℝ) : ℂ)) *
      star hX.eigenvectorUnitary.val := by
  conv_lhs => rw [hX.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  rfl

/-- `Re Tr e^X = ∑_p e^{λ_p}` for Hermitian `X`. -/
private theorem stoppedSteps_trace_exp {X : Matrix d d ℂ} (hX : X.IsHermitian) :
    (Matrix.trace (NormedSpace.exp X)).re = ∑ p, Real.exp (hX.eigenvalues p) := by
  set U : Matrix d d ℂ := hX.eigenvectorUnitary.val with hU
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hX.eigenvectorUnitary.property
  have hinv : U⁻¹ = star U := Matrix.inv_eq_left_inv hUU
  have hunit : IsUnit U :=
    (Matrix.isUnit_iff_isUnit_det U).2 (Matrix.isUnit_det_of_left_inverse hUU)
  have h := stoppedSteps_spectral hX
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
private theorem stoppedSteps_trace_exp_nonneg {X : Matrix d d ℂ} (hX : X.IsHermitian) :
    0 ≤ (Matrix.trace (NormedSpace.exp X)).re := by
  rw [stoppedSteps_trace_exp hX]
  exact Finset.sum_nonneg fun p _ => (Real.exp_pos _).le

set_option backward.isDefEq.respectTransparency false in
/-- `M ↦ Re Tr e^M` is continuous. -/
private theorem stoppedSteps_continuous_re_trace_exp :
    Continuous (fun X : Matrix d d ℂ => (Matrix.trace (NormedSpace.exp X)).re) := by
  open scoped Matrix.Norms.Operator in
  exact Complex.continuous_re.comp (continuous_id.matrix_trace.comp NormedSpace.exp_continuous)

omit [DecidableEq d] in
/-- `⟨w, w⟩ = ∑_p |w_p|²`. -/
private theorem stoppedSteps_star_dot_self (w : d → ℂ) :
    star w ⬝ᵥ w = ((∑ p, ‖w p‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
  push_cast
  rfl

omit [DecidableEq d] in
/-- The diagonal entries of `M* M` and of `M M*` are the squared column and row norms. -/
private theorem stoppedSteps_star_mul_self_diag (M : Matrix d d ℂ) (p : d) :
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
private theorem stoppedSteps_diag_le {H : Matrix d d ℂ} (hH : H.IsHermitian) (W : Matrix d d ℂ)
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
    have h := (stoppedSteps_star_mul_self_diag M p).1
    rw [hM1, Matrix.one_apply_eq] at h
    exact_mod_cast h.symm
  have hrow : ∀ q, ∑ p, ‖M q p‖ ^ 2 = 1 := by
    intro q
    have h := (stoppedSteps_star_mul_self_diag M q).2
    rw [hM2, Matrix.one_apply_eq] at h
    exact_mod_cast h.symm
  have hdiag : ∀ p, ((star W * H * W) p p).re = ∑ q, ‖M q p‖ ^ 2 * hH.eigenvalues q := by
    intro p
    have he : star W * H * W = star M * diagonal (fun q => ((hH.eigenvalues q : ℝ) : ℂ)) * M := by
      conv_lhs => rw [stoppedSteps_spectral hH]
      rw [hM, star_mul, star_star]
      simp only [← hU, Matrix.mul_assoc]
    rw [he, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply, Complex.star_def,
      show (starRingEnd ℂ) (M q p) * ((hH.eigenvalues q : ℝ) : ℂ) * M q p =
        ((starRingEnd ℂ) (M q p) * M q p) * ((hH.eigenvalues q : ℝ) : ℂ) by ring,
      Complex.conj_mul']
    norm_cast
  rw [stoppedSteps_trace_exp hH]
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
private theorem stoppedSteps_peierls {X : Matrix d d ℂ} (hX : X.IsHermitian) (u : d → ℂ)
    (hu : ∑ p, ‖u p‖ ^ 2 = 1) :
    Real.exp (star u ⬝ᵥ (X *ᵥ u)).re ≤ (Matrix.trace (NormedSpace.exp X)).re := by
  set U : Matrix d d ℂ := hX.eigenvectorUnitary.val with hU
  have hUU' : U * star U = 1 := Unitary.mul_star_self_of_mem hX.eigenvectorUnitary.property
  have hX' : X = U * diagonal (fun p => ((hX.eigenvalues p : ℝ) : ℂ)) * star U :=
    stoppedSteps_spectral hX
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
    rw [stoppedSteps_star_dot_self, stoppedSteps_star_dot_self, hu] at h1
    exact_mod_cast h1
  rw [hq, Complex.ofReal_re, stoppedSteps_trace_exp hX]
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
private theorem stoppedSteps_trExp_convex {X Y : Matrix d d ℂ} (hX : X.IsHermitian)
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
      conv_lhs => rw [stoppedSteps_spectral hH]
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
  rw [stoppedSteps_trace_exp hH]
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
        · exact stoppedSteps_diag_le hX U hUU
        · exact stoppedSteps_diag_le hY U hUU

omit [DecidableEq d] in
/-- `⟨u, B² u⟩ = ‖B u‖²` for Hermitian `B`. -/
private theorem stoppedSteps_quad_sq {B : Matrix d d ℂ} (hB : B.IsHermitian) (u : d → ℂ) :
    star u ⬝ᵥ ((B * B) *ᵥ u) = ((∑ p, ‖(B *ᵥ u) p‖ ^ 2 : ℝ) : ℂ) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← stoppedSteps_star_dot_self]
  congr 1
  rw [star_mulVec, hB.eq]

omit [DecidableEq d] in
/-- The quadratic form `M ↦ ⟨u, M u⟩` as a complex-linear map. -/
def stoppedSteps_quadLin (u : d → ℂ) : Matrix d d ℂ →ₗ[ℂ] ℂ where
  toFun M := star u ⬝ᵥ (M *ᵥ u)
  map_add' A B := by rw [add_mulVec, dotProduct_add]
  map_smul' r A := by
    simp only [RingHom.id_apply]
    rw [smul_mulVec, dotProduct_smul]

end Spectral

/-! ### Convexity of the two test functions -/

/-- `cosh` is nondecreasing on `[0, ∞)`. -/
private theorem stoppedSteps_cosh_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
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
private theorem stoppedSteps_convex_cosh {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℝ} (hθ : 0 ≤ θ) : ConvexOn ℝ Set.univ fun x : E => Real.cosh (θ * ‖x‖) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have h1 : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h2 : Real.cosh (θ * ‖a • x + b • y‖) ≤ Real.cosh (a * (θ * ‖x‖) + b * (θ * ‖y‖)) := by
    refine stoppedSteps_cosh_mono (by positivity) ?_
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
private theorem stoppedSteps_line_isHermitian {A : Matrix d d ℂ} (hA : A.IsHermitian)
    (K : κ → Matrix d d ℂ) (hK : ∀ c, (K c).IsHermitian) (z : κ → ℝ) :
    (A + ∑ c, ((z c : ℝ) : ℂ) • K c).IsHermitian := by
  refine hA.add ?_
  exact Finset.sum_induction _ _ (fun _ _ ha hb => ha.add hb) isHermitian_zero
    fun c _ => (hK c).smul (Complex.conj_ofReal (z c))

/-- `z ↦ Re Tr exp(A + ∑_c z_c K_c)` is convex for Hermitian `A`, `K_c`. -/
private theorem stoppedSteps_convex_trExp {A : Matrix d d ℂ} (hA : A.IsHermitian)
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
  exact stoppedSteps_trExp_convex (stoppedSteps_line_isHermitian hA K hK z)
    (stoppedSteps_line_isHermitian hA K hK z') ha hb hab

/-- `z ↦ Re Tr exp(A + ∑_c z_c K_c)` is continuous. -/
private theorem stoppedSteps_continuous_line (A : Matrix d d ℂ) (K : κ → Matrix d d ℂ) :
    Continuous fun z : κ → ℝ =>
      (Matrix.trace (NormedSpace.exp (A + ∑ c, ((z c : ℝ) : ℂ) • K c))).re :=
  stoppedSteps_continuous_re_trace_exp.comp (continuous_const.add (continuous_finsetSum _ fun c _ =>
    (Complex.continuous_ofReal.comp (continuous_apply c)).smul continuous_const))

end Line

/-! ### Gaussian tools on `ℝ^ι` -/

variable {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
  [∀ k, MeasurableSpace (Ωs k)]

/-- The standard Gaussian law on `ℝ^ι` is a probability measure. -/
private theorem stoppedSteps_stdGauss_prob : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss; infer_instance

/-- Every step variance is nonnegative for `γ > 0`. -/
private theorem stoppedSteps_stepVarN_nonneg (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (j : ℕ) :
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
private theorem stoppedSteps_measurable_drawAt {j k : ℕ} (hjk : j < k) :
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
private theorem stoppedSteps_reindex (F : (ι → ℝ) → ℝ) {G : ℝ}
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
private theorem stoppedSteps_freeze_lint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (φ : E → ℝ) (hφ : ConvexOn ℝ Set.univ φ)
    (hφc : Continuous φ) (hφ0 : ∀ x, 0 ≤ φ x) (y : E) (h : (ι → ℝ) → E) (hh : Measurable h)
    (hodd : ∀ w, h (-w) = -h w) (χ : (ι → ℝ) → ℝ) (hχm : Measurable χ)
    (hχ01 : ∀ w, χ w = 0 ∨ χ w = 1) (hχeven : ∀ w, χ (-w) = χ w) {G : ℝ}
    (hint : Integrable (fun w => φ (y + h w)) (stdGauss ι))
    (hG : ∫ w, φ (y + h w) ∂stdGauss ι ≤ G) :
    ∫⁻ w, ENNReal.ofReal (φ (y + χ w • h w)) ∂stdGauss ι ≤ ENNReal.ofReal G := by
  have : IsProbabilityMeasure (stdGauss ι) := stoppedSteps_stdGauss_prob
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
private theorem stoppedSteps_lfreeze (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k : Fin n) (F : GridSpace ι n Ωs → (ι → ℝ) → ℝ≥0∞)
    (hF : Measurable[MeasurableSpace.comap Prod.fst (gridPast k) ⊔
      MeasurableSpace.comap Prod.snd inferInstance] (Function.uncurry F))
    (A : Set (GridSpace ι n Ωs)) (hA : MeasurableSet[gridPast k] A) :
    ∫⁻ ω in A, F ω (ω.2.1 k) ∂gridMeasure P =
      ∫⁻ ω in A, ∫⁻ w, F ω w ∂stdGauss ι ∂gridMeasure P := by
  have : IsProbabilityMeasure (stdGauss ι) := stoppedSteps_stdGauss_prob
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
  have key := stoppedSteps_indep_lintegral (mβ := mβ) Z G hZ hG hindZ H hHm
  rw [hlaw] at key
  rw [← lintegral_indicator (hm _ hA), ← lintegral_indicator (hm _ hA)]
  convert key using 2
  · funext ω
    by_cases h : ω ∈ A <;> simp [hH, hZdef, hGdef, h]
  · funext ω
    simp only [hH, hZdef]
    rw [lintegral_const_mul' _ _ (by by_cases h : ω ∈ A <;> simp [h])]
    by_cases h : ω ∈ A <;> simp [h]

/-- Ville's inequality from node `k₀` on an event `A` of the past at `k₀`, for an adapted
process equal to `c₀` up to `k₀` that does not increase in mean below `lam`:
`P(A ∩ {∃ k ≤ n, lam ≤ Z_k}) ≤ (c₀/lam) P(A)`. -/
private theorem stoppedSteps_villeCond (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k₀ : ℕ) (hk₀ : k₀ ≤ n) (Z : ℕ → GridSpace ι n Ωs → ℝ)
    (hZm : ∀ k, Measurable[gridPast k] (Z k)) (c₀ : ℝ)
    (hZ0 : ∀ k ≤ k₀, ∀ ω, Z k ω = c₀) {lam : ℝ} (hlam : 0 < lam)
    (hstep : ∀ k < n, ∀ A : Set (GridSpace ι n Ωs), MeasurableSet[gridPast k] A →
      A ⊆ {ω | Z k ω < lam} →
      ∫⁻ ω in A, ENNReal.ofReal (Z (k + 1) ω) ∂gridMeasure P ≤
        ∫⁻ ω in A, ENNReal.ofReal (Z k ω) ∂gridMeasure P)
    (A : Set (GridSpace ι n Ωs)) (hA : MeasurableSet[gridPast k₀] A) :
    gridMeasure P (A ∩ {ω | ∃ k ≤ n, lam ≤ Z k ω}) ≤
      ENNReal.ofReal (c₀ / lam) * gridMeasure P A := by
  have hAm : MeasurableSet A := gridPast_le k₀ _ hA
  let F : Filtration ℕ (inferInstance : MeasurableSpace (GridSpace ι n Ωs)) :=
    { seq := fun i => gridPast (k₀ + i)
      mono' := fun i j h => gridPast_mono (by omega)
      le' := fun i => gridPast_le (k₀ + i) }
  let M : ℕ → GridSpace ι n Ωs → ℝ := fun i => A.indicator (Z (k₀ + i))
  have hM : ∀ i, Measurable[F i] (M i) := fun i =>
    (hZm (k₀ + i)).indicator (gridPast_mono (Nat.le_add_right k₀ i) _ hA)
  have hind : ∀ (f : GridSpace ι n Ωs → ℝ) ω,
      ENNReal.ofReal (A.indicator f ω) = A.indicator (fun ω => ENNReal.ofReal (f ω)) ω := by
    intro f ω
    by_cases h : ω ∈ A <;> simp [h]
  have hM1 : ∫⁻ ω, ENNReal.ofReal (M 0 ω) ∂gridMeasure P ≤
      ENNReal.ofReal c₀ * gridMeasure P A := by
    have e : ∀ ω, ENNReal.ofReal (M 0 ω) = A.indicator (fun _ => ENNReal.ofReal c₀) ω := by
      intro ω
      simp only [M, hind, add_zero]
      by_cases h : ω ∈ A <;> simp [h, hZ0 k₀ le_rfl ω]
    rw [lintegral_congr e, lintegral_indicator_const hAm]
  have key : ∀ (B : Set (GridSpace ι n Ωs)) k, ∫⁻ ω in B, ENNReal.ofReal (A.indicator (Z k) ω)
      ∂gridMeasure P = ∫⁻ ω in A ∩ B, ENNReal.ofReal (Z k ω) ∂gridMeasure P := by
    intro B k
    simp only [hind]
    rw [lintegral_indicator hAm, Measure.restrict_restrict hAm]
  have hstepM : ∀ i < n - k₀, ∀ B : Set (GridSpace ι n Ωs), MeasurableSet[F i] B →
      B ⊆ {ω | M i ω < lam} →
      ∫⁻ ω in B, ENNReal.ofReal (M (i + 1) ω) ∂gridMeasure P ≤
        ∫⁻ ω in B, ENNReal.ofReal (M i ω) ∂gridMeasure P := by
    intro i hi B hB hBs
    simp only [M]
    rw [key, key, show k₀ + (i + 1) = k₀ + i + 1 by omega]
    refine hstep (k₀ + i) (by omega) (A ∩ B)
      ((gridPast_mono (Nat.le_add_right k₀ i) _ hA).inter hB) fun ω hω => ?_
    have := hBs hω.2
    simpa [M, hω.1] using this
  have hmax := stoppedSteps_lintegral (𝓕 := F) (M := M) (P := gridMeasure P) (n - k₀) hM hM1
    (lam := lam) hstepM
  have hsub : A ∩ {ω | ∃ k ≤ n, lam ≤ Z k ω} ⊆ {ω | ∃ j ≤ n - k₀, lam ≤ M j ω} := by
    rintro ω ⟨hωA, k, hk, hl⟩
    by_cases hkk : k ≤ k₀
    · refine ⟨0, Nat.zero_le _, ?_⟩
      simp only [M, Set.indicator_of_mem hωA, add_zero, hZ0 k₀ le_rfl ω]
      rwa [hZ0 k hkk ω] at hl
    · refine ⟨k - k₀, by omega, ?_⟩
      simp only [M, Set.indicator_of_mem hωA]
      rwa [show k₀ + (k - k₀) = k by omega]
  have hlam' : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.2 hlam).ne'
  refine (measure_mono hsub).trans ?_
  rw [ENNReal.ofReal_div_of_pos hlam, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl hlam') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hmax

/-! ### The vector maximal inequality -/

/-- Vector `cosh` maximal inequality, Euclidean values, same freeze and cap. -/
theorem stoppedSteps_coshCond (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) {m : ℕ}
    (b : ℕ → ι → GridSpace ι n Ωs → EuclideanSpace ℝ (Fin m))
    (hb : ∀ j c, Measurable[gridPast j] (b j c)) (χ : ℕ → GridSpace ι n Ωs → (ι → ℝ) → ℝ)
    (hχm : ∀ j, Measurable[MeasurableSpace.comap Prod.fst (gridPast j) ⊔
      MeasurableSpace.comap Prod.snd inferInstance] (Function.uncurry (χ j)))
    (hχ01 : ∀ j ω w, χ j ω w = 0 ∨ χ j ω w = 1) (hχeven : ∀ j ω w, χ j ω (-w) = χ j ω w)
    {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r)
    (hcap : ∀ ω, ∑ j ∈ Finset.range n, g.stepVarN γ j * ∑ c, ‖b j c ω‖ ^ 2 ≤ σ ^ 2)
    (k₀ : ℕ) (hk₀ : k₀ ≤ n) (hb0 : ∀ j < k₀, ∀ c ω, b j c ω = 0) (A : Set (GridSpace ι n Ωs))
    (hA : MeasurableSet[gridPast k₀] A) :
    gridMeasure P (A ∩ {ω | ∃ k ≤ n, r ≤ ‖∑ j ∈ Finset.range k,
        (χ j ω (drawAt ω j) * Real.sqrt (g.stepVarN γ j)) • ∑ c, drawAt ω j c • b j c ω‖}) ≤
      ENNReal.ofReal (2 * Real.exp (-r ^ 2 / (2 * σ ^ 2))) * gridMeasure P A := by
  have : IsProbabilityMeasure (stdGauss ι) := stoppedSteps_stdGauss_prob
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  have hv0 : ∀ j, 0 ≤ g.stepVarN γ j := stoppedSteps_stepVarN_nonneg g hγ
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
      (measurable_id'' (gridPast_mono hjk.le)).prodMk (stoppedSteps_measurable_drawAt hjk)
    refine (((hχm j).comp hpair).mul_const _).smul (Finset.measurable_sum _ fun c _ => ?_)
    exact ((measurable_pi_apply c).comp (stoppedSteps_measurable_drawAt hjk)).smul (hbp hjk.le c)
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
    rw [lintegral_congr heq, stoppedSteps_lfreeze P ⟨k, hk⟩ F hF A hA]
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
    obtain ⟨hint, hG⟩ := stoppedSteps_reindex (fun w => Real.cosh (θ * ‖S k ω + h w‖)) hstepG
    have hfr := stoppedSteps_freeze_lint (fun x => Real.cosh (θ * ‖x‖))
      (stoppedSteps_convex_cosh hθ0)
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
  -- the value `1` up to `k₀` and Ville for `1_A Z_{k₀+i}` at the level `e^{θr − θ²σ²/2}/2`
  have hZ1 : ∀ k ≤ k₀, ∀ ω, Z k ω = 1 := by
    intro k hk ω
    have hS0 : S k ω = 0 := Finset.sum_eq_zero fun j hj => by
      simp [hb0 j ((Finset.mem_range.1 hj).trans_le hk)]
    have hV0 : V k ω = 0 := Finset.sum_eq_zero fun j hj => by
      simp [hb0 j ((Finset.mem_range.1 hj).trans_le hk)]
    simp only [Z, hS0, hV0, norm_zero, mul_zero, Real.cosh_zero, neg_zero, Real.exp_zero, mul_one]
  set lam := Real.exp (θ * r - θ ^ 2 * σ ^ 2 / 2) / 2 with hlam
  have hlam0 : 0 < lam := by positivity
  have hmax := stoppedSteps_villeCond P k₀ hk₀ Z hZm 1 hZ1 hlam0 hstep A hA
  have hsub : A ∩ {ω : GridSpace ι n Ωs | ∃ k ≤ n, r ≤ ‖∑ j ∈ Finset.range k,
        (χ j ω (drawAt ω j) * Real.sqrt (g.stepVarN γ j)) • ∑ c, drawAt ω j c • b j c ω‖} ⊆
      A ∩ {ω | ∃ j ≤ n, lam ≤ Z j ω} := by
    rintro ω ⟨hωA, k, hk, hrk⟩
    refine ⟨hωA, k, hk, ?_⟩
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
  refine (measure_mono hsub).trans (hmax.trans_eq ?_)
  congr 2
  rw [hlam, one_div, inv_div, div_eq_mul_inv, ← Real.exp_neg, hθ]
  congr 2
  field_simp
  ring

/-! ### The matrix maximal inequality -/

/-- Trace-exponential maximal inequality for a predictable Hermitian Gaussian sum with the
same freeze and the bracket cap `∑ v_j ∑_c B_{j,c}² ≼ σ² I`. -/
theorem stoppedSteps_matrixCond (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) {d : Type*} [Fintype d] [DecidableEq d]
    (B : ℕ → ι → GridSpace ι n Ωs → Matrix d d ℂ) (hBm : ∀ j c, Measurable[gridPast j] (B j c))
    (hBh : ∀ j c ω, (B j c ω).IsHermitian) (χ : ℕ → GridSpace ι n Ωs → (ι → ℝ) → ℝ)
    (hχm : ∀ j, Measurable[MeasurableSpace.comap Prod.fst (gridPast j) ⊔
      MeasurableSpace.comap Prod.snd inferInstance] (Function.uncurry (χ j)))
    (hχ01 : ∀ j ω w, χ j ω w = 0 ∨ χ j ω w = 1) (hχeven : ∀ j ω w, χ j ω (-w) = χ j ω w)
    {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r)
    (hcap : ∀ ω (u : d → ℂ), ∑ j ∈ Finset.range n, g.stepVarN γ j *
      ∑ c, ∑ p, ‖(B j c ω *ᵥ u) p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖u p‖ ^ 2)
    (k₀ : ℕ) (hk₀ : k₀ ≤ n) (hB0 : ∀ j < k₀, ∀ c ω, B j c ω = 0) (A : Set (GridSpace ι n Ωs))
    (hA : MeasurableSet[gridPast k₀] A) :
    gridMeasure P (A ∩ {ω | ∃ k ≤ n, ∃ u : d → ℂ, ∑ p, ‖u p‖ ^ 2 = 1 ∧
        r ≤ (star u ⬝ᵥ ((∑ j ∈ Finset.range k,
          ((χ j ω (drawAt ω j) * Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
            ∑ c, ((drawAt ω j c : ℝ) : ℂ) • B j c ω) *ᵥ u)).re}) ≤
      ENNReal.ofReal (Fintype.card d * Real.exp (-r ^ 2 / (2 * σ ^ 2))) * gridMeasure P A := by
  have : IsProbabilityMeasure (stdGauss ι) := stoppedSteps_stdGauss_prob
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  have : SecondCountableTopology (Matrix d d ℂ) :=
    inferInstanceAs (SecondCountableTopology (d → d → ℂ))
  have hv0 : ∀ j, 0 ≤ g.stepVarN γ j := stoppedSteps_stepVarN_nonneg g hγ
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
      (measurable_id'' (gridPast_mono hjk.le)).prodMk (stoppedSteps_measurable_drawAt hjk)
    refine (Complex.measurable_ofReal.comp (((hχm j).comp hpair).mul_const _)).smul
      (Finset.measurable_sum _ fun c _ => ?_)
    exact (Complex.measurable_ofReal.comp ((measurable_pi_apply c).comp
      (stoppedSteps_measurable_drawAt hjk))).smul (hBp hjk.le c)
  have hYm : ∀ k, Measurable[gridPast k] (Y k) := fun k => by
    have h := ((hXm k).const_smul (θ : ℂ)).sub ((hVm k).const_smul ((θ ^ 2 / 2 : ℝ) : ℂ))
    exact h
  have hZm : ∀ k, Measurable[gridPast k] (Z k) := fun k =>
    stoppedSteps_continuous_re_trace_exp.measurable.comp (hYm k)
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
        (stoppedSteps_continuous_re_trace_exp.measurable.comp ((hA0.comp measurable_fst).add hsum))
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
    rw [lintegral_congr heq, stoppedSteps_lfreeze P ⟨k, hk⟩ F hF A hA]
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
    obtain ⟨hint, hG⟩ := stoppedSteps_reindex (fun w => φ (0 + id w)) hstepG
    have hfr := stoppedSteps_freeze_lint φ (stoppedSteps_convex_trExp (hA0h ω) _ fun c => hKh k c ω)
      (stoppedSteps_continuous_line _ _)
      (fun z => stoppedSteps_trace_exp_nonneg (stoppedSteps_line_isHermitian (hA0h ω) _
        (fun c => hKh k c ω) z)) 0 id measurable_id (fun w => rfl) (χ k ω) hχw (hχ01 k ω)
      (hχeven k ω) hint hG
    refine le_of_eq_of_le (lintegral_congr fun w => ?_) hfr
    simp only [F, φ, zero_add, id, Pi.smul_apply, smul_eq_mul]
  -- the value `d` up to `k₀` and Ville for `1_A Z_{k₀+i}` at the level `e^{θr − θ²σ²}`
  have hZ1 : ∀ k ≤ k₀, ∀ ω, Z k ω = Fintype.card d := by
    intro k hk ω
    have hX0 : X k ω = 0 := Finset.sum_eq_zero fun j hj => by
      simp [hB0 j ((Finset.mem_range.1 hj).trans_le hk)]
    have hV0 : V k ω = 0 := Finset.sum_eq_zero fun j hj => by
      simp [hB0 j ((Finset.mem_range.1 hj).trans_le hk)]
    simp [Z, Y, hX0, hV0]
  set lam := Real.exp (θ * r - θ ^ 2 * σ ^ 2 / 2) with hlam
  have hlam0 : 0 < lam := Real.exp_pos _
  have hmax := stoppedSteps_villeCond P k₀ hk₀ Z hZm (Fintype.card d) hZ1
    hlam0 hstep A hA
  have hsub : A ∩ {ω : GridSpace ι n Ωs | ∃ k ≤ n, ∃ u : d → ℂ, ∑ p, ‖u p‖ ^ 2 = 1 ∧
        r ≤ (star u ⬝ᵥ ((∑ j ∈ Finset.range k,
          ((χ j ω (drawAt ω j) * Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
            ∑ c, ((drawAt ω j c : ℝ) : ℂ) • B j c ω) *ᵥ u)).re} ⊆
      A ∩ {ω | ∃ j ≤ n, lam ≤ Z j ω} := by
    rintro ω ⟨hωA, k, hk, u, hu, hrk⟩
    refine ⟨hωA, k, hk, ?_⟩
    have hVq : (stoppedSteps_quadLin u (V k ω)).re =
        ∑ j ∈ Finset.range k, g.stepVarN γ j * ∑ c, ∑ p, ‖(B j c ω *ᵥ u) p‖ ^ 2 := by
      simp only [V, map_sum, map_smul, smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [show stoppedSteps_quadLin u (B j c ω * B j c ω) = star u ⬝ᵥ ((B j c ω * B j c ω) *ᵥ u)
        from rfl, stoppedSteps_quad_sq (hBh j c ω) u, Complex.ofReal_re]
    have hVk : (stoppedSteps_quadLin u (V k ω)).re ≤ σ ^ 2 := by
      rw [hVq]
      refine le_trans ?_ ((hcap ω u).trans_eq (by rw [hu, mul_one]))
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun j _ _ =>
        mul_nonneg (hv0 j) (Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun p _ => by positivity)
    have hYq : (star u ⬝ᵥ (Y k ω *ᵥ u)).re =
        θ * (star u ⬝ᵥ (X k ω *ᵥ u)).re - θ ^ 2 / 2 * (stoppedSteps_quadLin u (V k ω)).re := by
      rw [show star u ⬝ᵥ (Y k ω *ᵥ u) = stoppedSteps_quadLin u (Y k ω) from rfl]
      simp only [Y, map_sub, map_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul]
      rfl
    have hP := stoppedSteps_peierls (hYh k ω) u hu
    refine le_trans ?_ hP
    refine Real.exp_le_exp.2 ?_
    rw [hYq]
    have h1 : θ * r ≤ θ * (star u ⬝ᵥ (X k ω *ᵥ u)).re := mul_le_mul_of_nonneg_left hrk hθ0
    have h2 : θ ^ 2 / 2 * (stoppedSteps_quadLin u (V k ω)).re ≤ θ ^ 2 / 2 * σ ^ 2 :=
      mul_le_mul_of_nonneg_left hVk (by positivity)
    linarith
  refine (measure_mono hsub).trans (hmax.trans_eq ?_)
  congr 2
  rw [hlam, div_eq_mul_inv, ← Real.exp_neg, hθ]
  congr 2
  field_simp
  ring

end MaximalCond

/-! ### Exponential moments from conditional Gaussian tails -/

section Moments

open scoped ENNReal

/-- Integrating against a density whose integral over every event of a sub-σ-algebra `m` is at
most `c` times the event's measure: `∫ M W ≤ c ∫ M` for `M ≥ 0` measurable for `m`. -/
theorem stoppedSteps_lintegral_mul_le {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}
    (hm : m ≤ m0) {W : Ω → ℝ≥0∞} (hW : Measurable W) {c : ℝ≥0∞}
    (h : ∀ s, MeasurableSet[m] s → ∫⁻ ω in s, W ω ∂μ ≤ c * μ s) {M : Ω → ℝ≥0∞}
    (hM : Measurable[m] M) : ∫⁻ ω, M ω * W ω ∂μ ≤ c * ∫⁻ ω, M ω ∂μ := by
  have htrim : (μ.withDensity W).trim hm ≤ c • μ.trim hm := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [trim_measurableSet_eq hm hs, smul_apply, trim_measurableSet_eq hm hs,
      withDensity_apply _ (hm s hs), smul_eq_mul]
    exact h s hs
  have hM0 : Measurable M := hM.mono hm le_rfl
  calc ∫⁻ ω, M ω * W ω ∂μ = ∫⁻ ω, M ω ∂(μ.withDensity W) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hW hM0]
        simp only [Pi.mul_apply, mul_comm]
    _ = ∫⁻ ω, M ω ∂(μ.withDensity W).trim hm := (lintegral_trim hm hM).symm
    _ ≤ ∫⁻ ω, M ω ∂(c • μ.trim hm) := lintegral_mono' htrim le_rfl
    _ = c * ∫⁻ ω, M ω ∂μ := by rw [lintegral_smul_measure, lintegral_trim hm hM, smul_eq_mul]

/-- Backward conditioning along node blocks `v₀ ≤ v₁ ≤ ⋯` from an event `A` of the past at
`v₀`: if `Y_i` is measurable for the past at `v_{i+1}` and `∫_B e^{Y_i} ≤ c P(B)` for every event
`B` of the past at `v_i`, then `∫_A e^{∑_{i<N} Y_i} ≤ c^N P(A)`. -/
theorem stoppedSteps_chain {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (v : ℕ → ℕ) (hv : Monotone v) (N : ℕ) (Y : ℕ → GridSpace ι n Ωs → ℝ)
    (hY : ∀ i, Measurable[gridPast (v (i + 1))] (Y i)) {c : ℝ≥0∞}
    (hmom : ∀ i < N, ∀ B, MeasurableSet[gridPast (v i)] B →
      ∫⁻ ω in B, ENNReal.ofReal (Real.exp (Y i ω)) ∂gridMeasure P ≤ c * gridMeasure P B)
    (A : Set (GridSpace ι n Ωs)) (hA : MeasurableSet[gridPast (v 0)] A) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range N, Y i ω)) ∂gridMeasure P ≤
      c ^ N * gridMeasure P A := by
  have hAm : MeasurableSet A := gridPast_le _ _ hA
  induction N with
  | zero => simp
  | succ N ih =>
    have hS : Measurable[gridPast (v N)] fun ω : GridSpace ι n Ωs =>
        A.indicator (fun ω => ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range N, Y i ω))) ω := by
      refine Measurable.indicator (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_))
        (gridPast_mono (hv (Nat.zero_le N)) _ hA)
      refine Finset.measurable_sum _ fun i hi => ?_
      exact (hY i).mono (gridPast_mono (hv (Finset.mem_range.1 hi))) le_rfl
    have hW : Measurable fun ω : GridSpace ι n Ωs => ENNReal.ofReal (Real.exp (Y N ω)) :=
      ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp ((hY N).mono (gridPast_le _) le_rfl))
    calc ∫⁻ ω in A, ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range (N + 1), Y i ω))
          ∂gridMeasure P
        = ∫⁻ ω, A.indicator (fun ω => ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range N, Y i ω)))
            ω * ENNReal.ofReal (Real.exp (Y N ω)) ∂gridMeasure P := by
          rw [← lintegral_indicator hAm]
          refine lintegral_congr fun ω => ?_
          by_cases h : ω ∈ A
          · simp [h, Finset.sum_range_succ, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
          · simp [h]
      _ ≤ c * ∫⁻ ω, A.indicator (fun ω => ENNReal.ofReal (Real.exp
            (∑ i ∈ Finset.range N, Y i ω))) ω ∂gridMeasure P :=
          stoppedSteps_lintegral_mul_le (gridPast_le (v N)) hW (hmom N (Nat.lt_succ_self N)) hS
      _ ≤ c * (c ^ N * gridMeasure P A) := by
          rw [lintegral_indicator hAm]
          gcongr
          exact ih fun i hi => hmom i (Nat.lt_succ_of_lt hi)
      _ = c ^ (N + 1) * gridMeasure P A := by rw [pow_succ']; ring

/-- The tail sum `∑_k e^{(k+1)²/8}·2e^{−k²/2} ≤ 4e²`. -/
private theorem stoppedSteps_tail_tsum :
    ∑' k : ℕ, ENNReal.ofReal (Real.exp (((k : ℝ) + 1) ^ 2 / 8) * (2 * Real.exp (-(k : ℝ) ^ 2 / 2)))
      ≤ ENNReal.ofReal (4 * Real.exp 2) := by
  set r := Real.exp (-1) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r ≤ 1 / 2 := by
    have := Real.add_one_le_exp (1 : ℝ)
    rw [hr, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hb : ∀ k : ℕ, Real.exp (((k : ℝ) + 1) ^ 2 / 8) * (2 * Real.exp (-(k : ℝ) ^ 2 / 2)) ≤
      2 * Real.exp 2 * r ^ k := by
    intro k
    have e1 : Real.exp (((k : ℝ) + 1) ^ 2 / 8) * (2 * Real.exp (-(k : ℝ) ^ 2 / 2)) =
        2 * Real.exp (((k : ℝ) + 1) ^ 2 / 8 + -(k : ℝ) ^ 2 / 2) := by
      rw [Real.exp_add]; ring
    have e2 : 2 * Real.exp 2 * r ^ k = 2 * Real.exp (2 + k * (-1)) := by
      rw [hr, ← Real.exp_natCast_mul, Real.exp_add]; ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    nlinarith [sq_nonneg ((k : ℝ) - 5 / 3)]
  have hsum : Summable fun k : ℕ => 2 * Real.exp 2 * r ^ k :=
    (summable_geometric_of_lt_one hr0 (by linarith)).mul_left _
  calc ∑' k : ℕ, ENNReal.ofReal (Real.exp (((k : ℝ) + 1) ^ 2 / 8) *
          (2 * Real.exp (-(k : ℝ) ^ 2 / 2)))
      ≤ ∑' k : ℕ, ENNReal.ofReal (2 * Real.exp 2 * r ^ k) :=
        tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (hb k)
    _ = ENNReal.ofReal (∑' k : ℕ, 2 * Real.exp 2 * r ^ k) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum).symm
    _ ≤ ENNReal.ofReal (4 * Real.exp 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 (by linarith)]
        have h2 : (1 - r)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        have := Real.exp_pos 2
        nlinarith

/-- Exponential square moment from a conditional Gaussian tail: if `Z ≥ 0` and
`P(B ∩ {t ≤ Z}) ≤ 2e^{−t²/2} P(B)` for every `t ≥ 0`, then `∫_B e^{Z²/8} ≤ 4e² P(B)`. -/
theorem stoppedSteps_tailMoment {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {Z : Ω → ℝ} (hZ : Measurable Z) (hZ0 : ∀ ω, 0 ≤ Z ω) {B : Set Ω}
    (htail : ∀ t : ℝ, 0 ≤ t →
      μ (B ∩ {ω | t ≤ Z ω}) ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / 2)) * μ B) :
    ∫⁻ ω in B, ENNReal.ofReal (Real.exp (Z ω ^ 2 / 8)) ∂μ ≤
      ENNReal.ofReal (4 * Real.exp 2) * μ B := by
  set a : ℕ → ℝ := fun k => Real.exp (((k : ℝ) + 1) ^ 2 / 8) with ha
  have hmeas : ∀ k : ℕ, MeasurableSet {ω | (k : ℝ) ≤ Z ω} := fun k =>
    measurableSet_le measurable_const hZ
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (Z ω ^ 2 / 8)) ≤
      ∑' k : ℕ, {ω | (k : ℝ) ≤ Z ω}.indicator (fun _ => ENNReal.ofReal (a k)) ω := by
    intro ω
    refine le_trans ?_ (ENNReal.le_tsum (f := fun k : ℕ =>
      {ω' | (k : ℝ) ≤ Z ω'}.indicator (fun _ => ENNReal.ofReal (a k)) ω) ⌊Z ω⌋₊)
    have h1 : ((⌊Z ω⌋₊ : ℕ) : ℝ) ≤ Z ω := Nat.floor_le (hZ0 ω)
    rw [Set.indicator_of_mem (show ω ∈ {ω' | ((⌊Z ω⌋₊ : ℕ) : ℝ) ≤ Z ω'} from h1)]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h2 := Nat.lt_floor_add_one (Z ω)
    have h3 := hZ0 ω
    have : Z ω ^ 2 ≤ ((⌊Z ω⌋₊ : ℝ) + 1) ^ 2 := pow_le_pow_left₀ h3 h2.le 2
    linarith
  calc ∫⁻ ω in B, ENNReal.ofReal (Real.exp (Z ω ^ 2 / 8)) ∂μ
      ≤ ∫⁻ ω in B, ∑' k : ℕ, {ω | (k : ℝ) ≤ Z ω}.indicator (fun _ => ENNReal.ofReal (a k)) ω
          ∂μ := lintegral_mono fun ω => hpt ω
    _ = ∑' k : ℕ, ENNReal.ofReal (a k) * μ (B ∩ {ω | (k : ℝ) ≤ Z ω}) := by
        rw [lintegral_tsum fun k => (measurable_const.indicator (hmeas k)).aemeasurable]
        refine tsum_congr fun k => ?_
        rw [lintegral_indicator_const (hmeas k), Measure.restrict_apply (hmeas k),
          Set.inter_comm]
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (a k) *
          (ENNReal.ofReal (2 * Real.exp (-(k : ℝ) ^ 2 / 2)) * μ B) :=
        tsum_le_tsum fun k => by gcongr; exact htail k (Nat.cast_nonneg k)
    _ = (∑' k : ℕ, ENNReal.ofReal (a k * (2 * Real.exp (-(k : ℝ) ^ 2 / 2)))) * μ B := by
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun k => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ ≤ ENNReal.ofReal (4 * Real.exp 2) * μ B := by
        gcongr
        exact stoppedSteps_tail_tsum

/-- `e^{∑ w_i x_i} ≤ 1 + ∑ w_i e^{x_i}` for weights `w ≥ 0` with `∑ w ≤ 1`. -/
theorem stoppedSteps_exp_sum_le {κ : Type*} (s : Finset κ) (w x : κ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i ≤ 1) :
    Real.exp (∑ i ∈ s, w i * x i) ≤ 1 + ∑ i ∈ s, w i * Real.exp (x i) := by
  set W := ∑ i ∈ s, w i with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => hw i
  have hR : 0 ≤ ∑ i ∈ s, w i * Real.exp (x i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.exp_pos _).le
  rcases hW0.eq_or_lt with h0 | hpos
  · have hz : ∀ i ∈ s, w i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hw i).1 h0.symm
    rw [Finset.sum_eq_zero fun i hi => by rw [hz i hi, zero_mul], Real.exp_zero]
    linarith
  · set X := ∑ i ∈ s, (w i / W) * x i with hX
    have hJ : Real.exp X ≤ ∑ i ∈ s, (w i / W) * Real.exp (x i) := by
      have := convexOn_exp.map_sum_le (t := s) (w := fun i => w i / W) (p := x)
        (fun i _ => div_nonneg (hw i) hW0) (by rw [← Finset.sum_div, div_self hpos.ne'])
        (fun i _ => Set.mem_univ _)
      simpa [smul_eq_mul] using this
    have he : ∑ i ∈ s, w i * x i = W * X := by
      rw [hX, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    have hc : Real.exp (W * X) ≤ (1 - W) * Real.exp 0 + W * Real.exp X := by
      have := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ X) (by linarith : 0 ≤ 1 - W)
        hW0 (by ring)
      simpa [smul_eq_mul] using this
    have hWJ : W * ∑ i ∈ s, (w i / W) * Real.exp (x i) = ∑ i ∈ s, w i * Real.exp (x i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    rw [he]
    rw [Real.exp_zero, mul_one] at hc
    have h3 : W * Real.exp X ≤ W * ∑ i ∈ s, (w i / W) * Real.exp (x i) :=
      mul_le_mul_of_nonneg_left hJ hW0
    linarith

/-- The moment of one block: for nonnegative `Z_i` with conditional Gaussian tails on `B` and
weights `w ≥ 0` with `∑ w ≤ 1`: `∫_B e^{∑ w_i Z_i²/8} ≤ (1 + 4e²) P(B)`. -/
theorem stoppedSteps_blockMoment {Ω κ : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset κ) (w : κ → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i ≤ 1)
    (Z : κ → Ω → ℝ) (hZ : ∀ i, Measurable (Z i)) (hZ0 : ∀ i ω, 0 ≤ Z i ω) {B : Set Ω}
    (htail : ∀ i ∈ s, ∀ t : ℝ, 0 ≤ t →
      μ (B ∩ {ω | t ≤ Z i ω}) ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / 2)) * μ B) :
    ∫⁻ ω in B, ENNReal.ofReal (Real.exp (∑ i ∈ s, w i * (Z i ω ^ 2 / 8))) ∂μ ≤
      ENNReal.ofReal (1 + 4 * Real.exp 2) * μ B := by
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (∑ i ∈ s, w i * (Z i ω ^ 2 / 8))) ≤
      1 + ∑ i ∈ s, ENNReal.ofReal (w i) * ENNReal.ofReal (Real.exp (Z i ω ^ 2 / 8)) := by
    intro ω
    refine (ENNReal.ofReal_le_ofReal (stoppedSteps_exp_sum_le s w _ hw hw1)).trans_eq ?_
    rw [ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun i _ =>
        mul_nonneg (hw i) (Real.exp_pos _).le), ENNReal.ofReal_one,
      ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hw i) (Real.exp_pos _).le]
    simp only [ENNReal.ofReal_mul (hw _)]
  have hm : ∀ i, Measurable fun ω => ENNReal.ofReal (w i) *
      ENNReal.ofReal (Real.exp (Z i ω ^ 2 / 8)) := fun i =>
    measurable_const.mul (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (((hZ i).pow_const 2).div_const 8)))
  have hW : ∑ i ∈ s, ENNReal.ofReal (w i) ≤ 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hw i, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hw1
  calc ∫⁻ ω in B, ENNReal.ofReal (Real.exp (∑ i ∈ s, w i * (Z i ω ^ 2 / 8))) ∂μ
      ≤ ∫⁻ ω in B, (1 + ∑ i ∈ s, ENNReal.ofReal (w i) *
          ENNReal.ofReal (Real.exp (Z i ω ^ 2 / 8))) ∂μ := lintegral_mono fun ω => hpt ω
    _ = μ B + ∑ i ∈ s, ENNReal.ofReal (w i) *
          ∫⁻ ω in B, ENNReal.ofReal (Real.exp (Z i ω ^ 2 / 8)) ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_finsetSum _ fun i _ => hm i]
        simp only [lintegral_one, Measure.restrict_apply_univ]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
          (Real.measurable_exp.comp (((hZ i).pow_const 2).div_const 8)))
    _ ≤ μ B + ∑ i ∈ s, ENNReal.ofReal (w i) * (ENNReal.ofReal (4 * Real.exp 2) * μ B) := by
        gcongr with i hi
        exact stoppedSteps_tailMoment (hZ i) (hZ0 i) (htail i hi)
    _ ≤ μ B + 1 * (ENNReal.ofReal (4 * Real.exp 2) * μ B) := by
        rw [← Finset.sum_mul]
        gcongr
    _ = ENNReal.ofReal (1 + 4 * Real.exp 2) * μ B := by
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
        ring

end Moments

/-! ### Real symmetric matrices and their complex quadratic forms -/

section RealMatrix

variable {d : Type*} [Fintype d]

/-- A real symmetric matrix whose quadratic form is at most `r‖w‖²` in absolute value has
bilinear form at most `r‖f‖‖g‖`. -/
theorem stoppedSteps_bil_le (X : Matrix d d ℝ) (hX : Xᵀ = X) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ w : d → ℝ, |w ⬝ᵥ (X *ᵥ w)| ≤ r * ∑ a, w a ^ 2) (f g : d → ℝ) :
    |f ⬝ᵥ (X *ᵥ g)| ≤ r * Real.sqrt (∑ a, f a ^ 2) * Real.sqrt (∑ a, g a ^ 2) := by
  have hsym : g ⬝ᵥ (X *ᵥ f) = f ⬝ᵥ (X *ᵥ g) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hX, dotProduct_comm]
  refine testsDetSteps_amgm2 hr (Finset.sum_nonneg fun a _ => sq_nonneg _)
    (Finset.sum_nonneg fun a _ => sq_nonneg _) fun ε hε => ?_
  have e1 : (ε • f + g) ⬝ᵥ (X *ᵥ (ε • f + g)) - (ε • f - g) ⬝ᵥ (X *ᵥ (ε • f - g)) =
      4 * ε * (f ⬝ᵥ (X *ᵥ g)) := by
    simp only [mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_sub,
      add_dotProduct, sub_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym]
    ring
  have e2 : (∑ a, (ε • f + g) a ^ 2) + ∑ a, (ε • f - g) a ^ 2 =
      2 * (ε ^ 2 * ∑ a, f a ^ 2) + 2 * ∑ a, g a ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h1 := h (ε • f + g)
  have h2 := h (ε • f - g)
  have h3 : |4 * ε * (f ⬝ᵥ (X *ᵥ g))| ≤
      r * (2 * (ε ^ 2 * ∑ a, f a ^ 2) + 2 * ∑ a, g a ^ 2) := by
    rw [← e1, ← e2, mul_add]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * ε)] at h3
  have e3 : ε * (r / 2 * ∑ a, f a ^ 2) + r / 2 * (∑ a, g a ^ 2) / ε =
      r * (2 * (ε ^ 2 * ∑ a, f a ^ 2) + 2 * ∑ a, g a ^ 2) / (4 * ε) := by
    field_simp; ring
  rw [e3, le_div_iff₀ (by positivity)]
  linarith

/-- For a real matrix `M` and complex `u`: `∑_p ‖(M u)_p‖² = ∑_p (M Re u)_p² + (M Im u)_p²`. -/
theorem stoppedSteps_cplx_sq (M : Matrix d d ℝ) (u : d → ℂ) :
    ∑ p, ‖(M.map (fun x : ℝ => (x : ℂ)) *ᵥ u) p‖ ^ 2 =
      ∑ p, ((M *ᵥ fun q => (u q).re) p ^ 2 + (M *ᵥ fun q => (u q).im) p ^ 2) := by
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (M.map (fun x : ℝ => (x : ℂ)) *ᵥ u) p = ∑ q, (M p q : ℂ) * u q := by
    simp [mulVec, dotProduct]
  rw [hre, Complex.re_sum, Complex.im_sum]
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, mulVec, dotProduct]
  ring

/-- `∑_p ‖u_p‖² = ∑_p ((Re u_p)² + (Im u_p)²)`. -/
theorem stoppedSteps_cplx_norm (u : d → ℂ) :
    ∑ p, ‖u p‖ ^ 2 = ∑ p, ((u p).re ^ 2 + (u p).im ^ 2) := by
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The complex quadratic form of a real matrix at a real vector is the real one. -/
theorem stoppedSteps_cplx_quad (M : Matrix d d ℝ) (w : d → ℝ) :
    (star (fun p => (w p : ℂ)) ⬝ᵥ (M.map (fun x : ℝ => (x : ℂ)) *ᵥ fun p => (w p : ℂ))).re =
      w ⬝ᵥ (M *ᵥ w) := by
  simp only [dotProduct, mulVec, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
    Matrix.map_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]

end RealMatrix

/-! ### Hats, squares and offsets on the dyadic torus -/

section Dyadic

/-- The cyclic distance is the absolute value of the least-absolute-value representative. -/
theorem stoppedSteps_cyclicDist_eq {M : ℕ} [NeZero M] (x y : ZMod M) :
    cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- `|x + y| ≤ |x| + |y|` for least absolute values on `ℤ/M`. -/
theorem stoppedSteps_vma_add {M : ℕ} (x y : ZMod M) :
    (x + y).valMinAbs.natAbs ≤ x.valMinAbs.natAbs + y.valMinAbs.natAbs :=
  (ZMod.natAbs_valMinAbs_add_le x y).trans (Int.natAbs_add_le _ _)

/-- An integer of absolute value at most `M/2` keeps its absolute value on `ℤ/M`. -/
theorem stoppedSteps_vma_intCast {M : ℕ} [NeZero M] (z : ℤ) (hz : z.natAbs ≤ M / 2) :
    ((z : ZMod M)).valMinAbs.natAbs = z.natAbs := by
  apply le_antisymm
  · exact ZMod.natAbs_min_of_le_div_two M _ z (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)
  · exact ZMod.natAbs_min_of_le_div_two M z _ (ZMod.coe_valMinAbs _).symm hz

/-- Coarsening by `2^q`: `2^q |⌊x/2^q⌋ − k| ≤ |x − 2^q k| + 2^q` for least absolute values. -/
theorem stoppedSteps_vma_coarse (N q : ℕ) (hq : q ≤ N) (x : ZMod (2 ^ N))
    (k : ZMod (2 ^ (N - q))) :
    (2 : ℤ) ^ q * |(((x.val / 2 ^ q : ℕ) : ZMod (2 ^ (N - q))) - k).valMinAbs| ≤
      |(x - ((2 ^ q * k.val : ℕ) : ZMod (2 ^ N))).valMinAbs| + 2 ^ q := by
  set W := (x - ((2 ^ q * k.val : ℕ) : ZMod (2 ^ N))).valMinAbs with hW
  have hpow : (2 : ℤ) ^ N = 2 ^ q * 2 ^ (N - q) := by rw [← pow_add, Nat.add_sub_cancel' hq]
  have hcast : ((W : ℤ) : ZMod (2 ^ N)) = (((x.val : ℤ) - 2 ^ q * k.val : ℤ) : ZMod (2 ^ N)) := by
    rw [hW, ZMod.coe_valMinAbs]
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hcong := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hcast
  obtain ⟨m, hm⟩ := hcong
  push_cast at hm
  set rr := x.val % 2 ^ q with hrr
  have hdiv : (x.val : ℤ) = 2 ^ q * ((x.val / 2 ^ q : ℕ) : ℤ) + rr := by
    have := Nat.div_add_mod x.val (2 ^ q)
    rw [hrr]; exact_mod_cast this.symm
  have hrr0 : (0 : ℤ) ≤ rr := Nat.cast_nonneg _
  have hrr1 : (rr : ℤ) < 2 ^ q := by rw [hrr]; exact_mod_cast Nat.mod_lt _ (by positivity)
  set y : ℤ := ((x.val / 2 ^ q : ℕ) : ℤ) - k.val - 2 ^ (N - q) * m with hy
  have hWy : W - rr = 2 ^ q * y := by rw [hy]; linear_combination hdiv - hm - m * hpow
  have hycast : ((y : ℤ) : ZMod (2 ^ (N - q))) =
      ((x.val / 2 ^ q : ℕ) : ZMod (2 ^ (N - q))) - k := by
    have h0 : ((2 : ZMod (2 ^ (N - q))) ^ (N - q)) = 0 := by
      exact_mod_cast ZMod.natCast_self (2 ^ (N - q))
    rw [hy]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
    rw [h0, zero_mul, sub_zero, ZMod.natCast_zmod_val]
  have hmin := ZMod.natAbs_min_of_le_div_two (2 ^ (N - q))
    (((x.val / 2 ^ q : ℕ) : ZMod (2 ^ (N - q))) - k).valMinAbs y
    (by rw [ZMod.coe_valMinAbs, hycast]) (ZMod.natAbs_valMinAbs_le _)
  have habs : |(((x.val / 2 ^ q : ℕ) : ZMod (2 ^ (N - q))) - k).valMinAbs| ≤ |y| := by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; exact_mod_cast hmin
  have h2q : (0 : ℤ) < 2 ^ q := by positivity
  calc (2 : ℤ) ^ q * |(((x.val / 2 ^ q : ℕ) : ZMod (2 ^ (N - q))) - k).valMinAbs|
      ≤ 2 ^ q * |y| := mul_le_mul_of_nonneg_left habs h2q.le
    _ = |W - rr| := by rw [hWy, abs_mul, abs_of_pos h2q]
    _ ≤ |W| + |(rr : ℤ)| := abs_sub _ _
    _ ≤ |W| + 2 ^ q := by rw [abs_of_nonneg hrr0]; linarith

/-- A hat is far from the squares at offset distance at least `3`: if `φ_Q(y) ≠ 0` then
`2^q(⟨Q(x) − Q⟩ − 3) ≤ dist(x, y)`. -/
theorem stoppedSteps_hat_far (nd q : ℕ) (hq : q ≤ nd) (Q : Site (2 ^ (nd - q)))
    (x y : Site (2 ^ nd)) (hy : interpHat nd q Q y ≠ 0) :
    (2 : ℝ) ^ q * (interpJap (testsDetSteps_off (interpSq nd q x - Q)) - 3) ≤ torusDist x y := by
  obtain ⟨h1, h2⟩ := interp_hat_support nd q hq Q y hy
  have key : ∀ (xi yi : ZMod (2 ^ nd)) (Qi : ZMod (2 ^ (nd - q))),
      cyclicDist yi ((2 ^ q * Qi.val : ℕ) : ZMod (2 ^ nd)) < 2 ^ q →
      (2 : ℝ) ^ q * |((((xi.val / 2 ^ q : ℕ) : ZMod (2 ^ (nd - q))) - Qi).valMinAbs : ℝ)| ≤
        cyclicDist xi yi + 2 * 2 ^ q := by
    intro xi yi Qi hyi
    have hc := stoppedSteps_vma_coarse nd q hq xi Qi
    have ht := stoppedSteps_vma_add (xi - yi) (yi - ((2 ^ q * Qi.val : ℕ) : ZMod (2 ^ nd)))
    rw [sub_add_sub_cancel] at ht
    rw [stoppedSteps_cyclicDist_eq] at hyi ⊢
    have hc' : (2 : ℝ) ^ q * |((((xi.val / 2 ^ q : ℕ) : ZMod (2 ^ (nd - q))) - Qi).valMinAbs : ℝ)|
        ≤ |((xi - ((2 ^ q * Qi.val : ℕ) : ZMod (2 ^ nd))).valMinAbs : ℝ)| + 2 ^ q := by
      exact_mod_cast hc
    have ht' : |((xi - ((2 ^ q * Qi.val : ℕ) : ZMod (2 ^ nd))).valMinAbs : ℝ)| ≤
        ((xi - yi).valMinAbs.natAbs : ℝ) +
          ((yi - ((2 ^ q * Qi.val : ℕ) : ZMod (2 ^ nd))).valMinAbs.natAbs : ℝ) := by
      have hna : ∀ z : ℤ, |(z : ℝ)| = ((z.natAbs : ℕ) : ℝ) := fun z => by
        rw [Nat.cast_natAbs, Int.cast_abs]
      rw [hna]; exact_mod_cast ht
    have hy' : ((yi - ((2 ^ q * Qi.val : ℕ) : ZMod (2 ^ nd))).valMinAbs.natAbs : ℝ) < 2 ^ q := by
      exact_mod_cast hyi
    linarith
  have k1 := key x.1 y.1 Q.1 h1
  have k2 := key x.2 y.2 Q.2 h2
  have hd1 : (cyclicDist x.1 y.1 : ℝ) ≤ torusDist x y := by
    exact_mod_cast le_max_left _ _
  have hd2 : (cyclicDist x.2 y.2 : ℝ) ≤ torusDist x y := by
    exact_mod_cast le_max_right _ _
  have hJ : interpJap (testsDetSteps_off (interpSq nd q x - Q)) =
      1 + max |((((x.1.val / 2 ^ q : ℕ) : ZMod (2 ^ (nd - q))) - Q.1).valMinAbs : ℝ)|
        |((((x.2.val / 2 ^ q : ℕ) : ZMod (2 ^ (nd - q))) - Q.2).valMinAbs : ℝ)| := by
    simp only [interpJap, testsDetSteps_off, interpSq, Prod.fst_sub, Prod.snd_sub]
    push_cast
    rfl
  rw [hJ]
  have h2q : (0 : ℝ) < 2 ^ q := by positivity
  rcases le_total |((((x.1.val / 2 ^ q : ℕ) : ZMod (2 ^ (nd - q))) - Q.1).valMinAbs : ℝ)|
      |((((x.2.val / 2 ^ q : ℕ) : ZMod (2 ^ (nd - q))) - Q.2).valMinAbs : ℝ)| with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

/-- One difference of a lifted hat: with `ℓ ≤ 2r₀2^{e}`, `r₀ = l/2^{nd}`, `e ≤ q`,
`(φ_Q(a) − φ_Q(a'))² ≤ 16·4^{38}·4^{−(q−e)}(1 + ρ_{aa'})^{40}⟨Q(a) − Q⟩^{−38}`. -/
theorem stoppedSteps_hat_diff (l : ℕ) [NeZero l] (nd q e : ℕ) (hq : q ≤ nd) (he : e ≤ q)
    (Q : Site (2 ^ (nd - q))) (a a' : Site l) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hℓw : ℓ ≤ 2 * ((l : ℝ) / 2 ^ nd * 2 ^ e)) :
    (testHat l nd q Q a - testHat l nd q Q a') ^ 2 ≤
      16 * 4 ^ 38 * (1 / 4) ^ (q - e) * (1 + SpatialData.rho ℓ a a') ^ 40 /
        interpJap (testsDetSteps_off (interpSq nd q (interpSite l nd a) - Q)) ^ 38 := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  set ρ := SpatialData.rho ℓ a a' with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg (Nat.cast_nonneg _) hℓ.le
  set D : ℝ := (torusDist (interpSite l nd a) (interpSite l nd a') : ℝ) with hD
  set J := interpJap (testsDetSteps_off (interpSq nd q (interpSite l nd a) - Q)) with hJ
  have hJ1 : 1 ≤ J := testsDetSteps_jap_one _
  have h2e : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have h2q : (0 : ℝ) < 2 ^ q := by positivity
  set t : ℝ := 2 ^ e / 2 ^ q with ht
  have ht0 : 0 < t := by positivity
  have htq : t = (1 / 2) ^ (q - e) := by
    have h2 : (2 : ℝ) ^ q = 2 ^ e * 2 ^ (q - e) := by rw [← pow_add, Nat.add_sub_cancel' he]
    rw [ht, h2, _root_.one_div_pow]
    field_simp
  have ht2 : t ^ 2 = (1 / 4) ^ (q - e) := by
    rw [htq, ← pow_mul, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul, mul_comm]
  -- the dyadic distance against `ρ`
  have hlift := interp_lift_dist l nd a a'
  have hdist : (torusDist a a' : ℝ) = ρ * ℓ := by rw [hρ, SpatialData.rho]; field_simp
  have hDle : D ≤ 2 ^ e * (2 * ρ + 1) := by
    have h1 : (torusDist a a' : ℝ) * 2 ^ nd / l ≤ 2 * ρ * 2 ^ e := by
      rw [hdist, div_le_iff₀ hl]
      have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓw hρ0)
        (pow_pos (by norm_num : (0 : ℝ) < 2) nd).le
      have h5 : ρ * (2 * ((l : ℝ) / 2 ^ nd * 2 ^ e)) * 2 ^ nd = 2 * ρ * 2 ^ e * l := by
        field_simp
      linarith
    nlinarith
  have hlip := interp_hat_lipschitz nd q hq Q (interpSite l nd a) (interpSite l nd a')
  have hdiff : |testHat l nd q Q a - testHat l nd q Q a'| ≤ 4 * (1 + ρ) * t := by
    simp only [testHat]
    refine hlip.trans ?_
    rw [ht, mul_div_assoc', div_le_div_iff_of_pos_right h2q]
    nlinarith
  by_cases h0 : testHat l nd q Q a - testHat l nd q Q a' = 0
  · rw [h0, sq, zero_mul]
    have h1 : 0 ≤ 1 + ρ := by linarith
    exact div_nonneg (mul_nonneg (by positivity) (pow_nonneg h1 40)) (pow_nonneg (by linarith) 38)
  have hfar : (2 : ℝ) ^ q * (J - 3) ≤ D := by
    by_cases hz : interpHat nd q Q (interpSite l nd a') = 0
    · have hz' : interpHat nd q Q (interpSite l nd a) ≠ 0 := by
        intro h; apply h0; simp [testHat, h, hz]
      have := stoppedSteps_hat_far nd q hq Q (interpSite l nd a) (interpSite l nd a) hz'
      simp only [torusDist, cyclicDist, sub_self, ZMod.val_zero, min_self, max_self,
        Nat.cast_zero] at this
      exact this.trans (Nat.cast_nonneg _)
    · exact stoppedSteps_hat_far nd q hq Q (interpSite l nd a) (interpSite l nd a') hz
  have hJle : J ≤ 4 * (1 + ρ) := by
    have h3 : (2 : ℝ) ^ q * (J - 3) ≤ 2 ^ e * (2 * ρ + 1) := hfar.trans hDle
    have h4 : (2 : ℝ) ^ e ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) he
    by_contra hc
    have hc' := lt_of_not_ge hc
    have : (2 : ℝ) ^ e * (2 * ρ + 1) < 2 ^ q * (J - 3) := by nlinarith
    linarith
  have hJ0 : 0 < J := by linarith
  have hpow : 1 ≤ (4 * (1 + ρ)) ^ 38 / J ^ 38 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_left₀ hJ0.le hJle 38
  have hsq : (testHat l nd q Q a - testHat l nd q Q a') ^ 2 ≤ 16 * (1 + ρ) ^ 2 * t ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    rw [sq_abs] at this
    nlinarith
  calc (testHat l nd q Q a - testHat l nd q Q a') ^ 2
      ≤ 16 * (1 + ρ) ^ 2 * t ^ 2 * ((4 * (1 + ρ)) ^ 38 / J ^ 38) := by
        have := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 16 * (1 + ρ) ^ 2 * t ^ 2)
        linarith
    _ = 16 * 4 ^ 38 * (1 / 4) ^ (q - e) * (1 + ρ) ^ 40 / J ^ 38 := by
        rw [← ht2]; ring

/-- The local variance of a lifted hat under the displacement moment
`∑_b P_ab(1 + ρ_ab)^{40} ≤ C`: `varAt(φ_Q)(a) ≤ 16·4^{38}C·4^{−(q−e)}⟨Q(a) − Q⟩^{−38}`. -/
theorem stoppedSteps_hat_var (l : ℕ) [NeZero l] (d : SpatialData l) (hd : d.IsMarkov)
    (nd q e : ℕ) (hq : q ≤ nd) (he : e ≤ q) (Q : Site (2 ^ (nd - q))) {ℓ Cd : ℝ} (hℓ : 0 < ℓ)
    (hℓw : ℓ ≤ 2 * ((l : ℝ) / 2 ^ nd * 2 ^ e))
    (hdisp : ∀ a, ∑ b, d.P a b * (1 + SpatialData.rho ℓ a b) ^ 40 ≤ Cd) (a : Site l) :
    d.varAt (testHat l nd q Q) a ≤
      16 * 4 ^ 38 * Cd * (1 / 4) ^ (q - e) /
        interpJap (testsDetSteps_off (interpSq nd q (interpSite l nd a) - Q)) ^ 38 := by
  obtain ⟨hP0, -⟩ := testsDetSteps_P d hd
  set J := interpJap (testsDetSteps_off (interpSq nd q (interpSite l nd a) - Q))
  have hJ0 : 0 < J := testsDetSteps_jap_pos _
  calc d.varAt (testHat l nd q Q) a
      = ∑ b, d.P a b * (testHat l nd q Q a - testHat l nd q Q b) ^ 2 := rfl
    _ ≤ ∑ b, d.P a b * (16 * 4 ^ 38 * (1 / 4) ^ (q - e) *
          (1 + SpatialData.rho ℓ a b) ^ 40 / J ^ 38) :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
          (stoppedSteps_hat_diff l nd q e hq he Q a b hℓ hℓw) (hP0 a b)
    _ = 16 * 4 ^ 38 * (1 / 4) ^ (q - e) / J ^ 38 *
          ∑ b, d.P a b * (1 + SpatialData.rho ℓ a b) ^ 40 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
    _ ≤ 16 * 4 ^ 38 * (1 / 4) ^ (q - e) / J ^ 38 * Cd :=
        mul_le_mul_of_nonneg_left (hdisp a) (by positivity)
    _ = 16 * 4 ^ 38 * Cd * (1 / 4) ^ (q - e) / J ^ 38 := by ring

/-- The index `⌊t 2^{nd}/l⌋` of a coordinate is below `2^{nd}`. -/
theorem stoppedSteps_idx_lt (l nd : ℕ) [NeZero l] (t : ZMod l) :
    t.val * 2 ^ nd / l < 2 ^ nd := by
  have hl : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
  rw [Nat.div_lt_iff_lt_mul hl]
  have := ZMod.val_lt t
  have h2 : 0 < 2 ^ nd := by positivity
  nlinarith

/-- The value of the index `x(a)` of a coordinate. -/
theorem stoppedSteps_idx_val (l nd : ℕ) [NeZero l] (t : ZMod l) :
    (interpIdx l nd t).val = t.val * 2 ^ nd / l := by
  simp only [interpIdx, ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (stoppedSteps_idx_lt l nd t)

/-- Level-`q` squares under cell masses at most `m₊` of the lifted level-`e` grid, `e ≤ q + 1`:
`∑_a c_a F(Q(a)) ≤ 4^{q+1−e} m₊ ∑_R F(R)` for `F ≥ 0`. -/
theorem stoppedSteps_sq_sum (l : ℕ) [NeZero l] (nd q e : ℕ) (hq : q ≤ nd) (he : e ≤ q + 1)
    (hend : e ≤ nd) (c : Site l → ℝ) (hc : ∀ a, 0 ≤ c a) {mhi : ℝ}
    (hM : ∀ I, (interpGrid l nd e).cellMass c I ≤ mhi) (F : Site (2 ^ (nd - q)) → ℝ)
    (hF : ∀ R, 0 ≤ F R) :
    ∑ a, c a * F (interpSq nd q (interpSite l nd a)) ≤ 4 ^ (q + 1 - e) * mhi * ∑ R, F R := by
  classical
  have hmhi : 0 ≤ mhi := by
    refine le_trans ?_ (hM (⟨0, by show 0 < 2 ^ (nd - e); positivity⟩,
      ⟨0, by show 0 < 2 ^ (nd - e); positivity⟩))
    exact Finset.sum_nonneg fun a _ => by split_ifs <;> [exact hc a; exact le_rfl]
  have hFs : 0 ≤ ∑ R, F R := Finset.sum_nonneg fun R _ => hF R
  have hN : ∀ t : ZMod l, ∀ k, k ≤ nd → t.val * 2 ^ nd / l / 2 ^ k < 2 ^ (nd - k) := by
    intro t k hk
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hk]
    exact stoppedSteps_idx_lt l nd t
  rcases Nat.lt_or_ge q e with hqe | heq
  · -- the squares inside the cells
    obtain rfl : e = q + 1 := by omega
    have hk : ∀ r : ZMod (2 ^ (nd - q)), r.val / 2 < 2 ^ (nd - (q + 1)) := by
      intro r
      have := ZMod.val_lt r
      have h2 : 2 ^ (nd - q) = 2 * 2 ^ (nd - (q + 1)) := by
        rw [← pow_succ']; congr 1; omega
      omega
    let π' : Site (2 ^ (nd - q)) → Fin (2 ^ (nd - (q + 1))) × Fin (2 ^ (nd - (q + 1))) := fun R =>
      (⟨R.1.val / 2, hk R.1⟩, ⟨R.2.val / 2, hk R.2⟩)
    have key : ∀ t : ZMod l, interpArc l nd (q + 1) t =
        ⟨(((interpIdx l nd t).val / 2 ^ q : ℕ) : ZMod (2 ^ (nd - q))).val / 2, hk _⟩ := by
      intro t
      apply Fin.ext
      have h1 := hN t (q + 1) hend
      have h2 := hN t q hq
      simp only [interpArc, stoppedSteps_idx_val, ZMod.val_natCast]
      set N := t.val * 2 ^ nd / l
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.div_div_eq_div_mul N (2 ^ q) 2,
        ← pow_succ]
    have hcell : ∀ a, (interpGrid l nd (q + 1)).cell a =
        π' (interpSq nd q (interpSite l nd a)) := by
      intro a
      simp only [CellGrid.cell, interpGrid, interpSite, interpSq]
      exact Prod.ext (key a.1) (key a.2)
    have hmass : ∀ R, (∑ a, if interpSq nd q (interpSite l nd a) = R then c a else 0) ≤ mhi := by
      intro R
      refine le_trans (Finset.sum_le_sum fun a _ => ?_) (hM (π' R))
      by_cases h : interpSq nd q (interpSite l nd a) = R
      · rw [if_pos h, if_pos (by rw [hcell a, h])]
      · rw [if_neg h]; split_ifs <;> [exact hc a; exact le_rfl]
    calc ∑ a, c a * F (interpSq nd q (interpSite l nd a))
        = ∑ R, F R * ∑ a, if interpSq nd q (interpSite l nd a) = R then c a else 0 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single (interpSq nd q (interpSite l nd a))]
          · rw [if_pos rfl, mul_comm]
          · intro R _ hR; rw [if_neg (Ne.symm hR), mul_zero]
          · simp
      _ ≤ ∑ R, F R * mhi := Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (hmass R) (hF R)
      _ = 4 ^ (q + 1 - (q + 1)) * mhi * ∑ R, F R := by
          rw [Nat.sub_self, pow_zero, one_mul, ← Finset.sum_mul, mul_comm]
  · -- the cells inside the squares
    let π : Fin (2 ^ (nd - e)) × Fin (2 ^ (nd - e)) → Site (2 ^ (nd - q)) := fun I =>
      (((I.1.val / 2 ^ (q - e) : ℕ) : ZMod (2 ^ (nd - q))),
        ((I.2.val / 2 ^ (q - e) : ℕ) : ZMod (2 ^ (nd - q))))
    have key : ∀ t : ZMod l, (((interpIdx l nd t).val / 2 ^ q : ℕ) : ZMod (2 ^ (nd - q))) =
        (((interpArc l nd e t).val / 2 ^ (q - e) : ℕ) : ZMod (2 ^ (nd - q))) := by
      intro t
      have h1 := hN t e hend
      simp only [interpArc, stoppedSteps_idx_val]
      set N := t.val * 2 ^ nd / l
      rw [Nat.mod_eq_of_lt h1, Nat.div_div_eq_div_mul N, ← pow_add, Nat.add_sub_cancel' heq]
    have hsq : ∀ a, interpSq nd q (interpSite l nd a) = π ((interpGrid l nd e).cell a) := by
      intro a
      simp only [CellGrid.cell, interpGrid, interpSite, interpSq]
      exact Prod.ext (key a.1) (key a.2)
    -- the fibres of `π` have at most `4^{q−e}` cells
    have hfib1 : ∀ r : ZMod (2 ^ (nd - q)),
        (Finset.univ.filter fun i : Fin (2 ^ (nd - e)) =>
          ((i.val / 2 ^ (q - e) : ℕ) : ZMod (2 ^ (nd - q))) = r).card ≤ 2 ^ (q - e) := by
      intro r
      have hlt : ∀ i : Fin (2 ^ (nd - e)), i.val / 2 ^ (q - e) < 2 ^ (nd - q) := by
        intro i
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
        have : nd - q + (q - e) = nd - e := by omega
        rw [this]; exact i.isLt
      calc _ ≤ (Finset.range (2 ^ (q - e))).card := by
            refine Finset.card_le_card_of_injOn (fun i => i.val % 2 ^ (q - e))
              (fun i _ => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ (by positivity))))
              fun i hi j hj hij => ?_
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi hj
            have h1 : i.val / 2 ^ (q - e) = j.val / 2 ^ (q - e) := by
              have := hi.trans hj.symm
              rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt i),
                Nat.mod_eq_of_lt (hlt j)] at this
              exact this
            apply Fin.ext
            rw [← Nat.div_add_mod i.val (2 ^ (q - e)), ← Nat.div_add_mod j.val (2 ^ (q - e)), h1]
            simp only at hij
            rw [hij]
        _ = 2 ^ (q - e) := Finset.card_range _
    have hfib : ∀ R, (Finset.univ.filter
        fun I : Fin (2 ^ (nd - e)) × Fin (2 ^ (nd - e)) => π I = R).card ≤
        4 ^ (q - e) := by
      intro R
      have e1 : (Finset.univ.filter fun I : Fin (2 ^ (nd - e)) × Fin (2 ^ (nd - e)) => π I = R) =
          (Finset.univ.filter fun i : Fin (2 ^ (nd - e)) =>
            ((i.val / 2 ^ (q - e) : ℕ) : ZMod (2 ^ (nd - q))) = R.1) ×ˢ
          (Finset.univ.filter fun i : Fin (2 ^ (nd - e)) =>
            ((i.val / 2 ^ (q - e) : ℕ) : ZMod (2 ^ (nd - q))) = R.2) := by
        ext I
        simp [π, Prod.ext_iff, Finset.mem_product]
      rw [e1, Finset.card_product, show (4 : ℕ) ^ (q - e) = 2 ^ (q - e) * 2 ^ (q - e) by
        rw [← mul_pow]; norm_num]
      exact Nat.mul_le_mul (hfib1 R.1) (hfib1 R.2)
    have hsum : ∑ I : Fin (2 ^ (nd - e)) × Fin (2 ^ (nd - e)), F (π I) ≤
        4 ^ (q - e) * ∑ R, F R := by
      calc ∑ I : Fin (2 ^ (nd - e)) × Fin (2 ^ (nd - e)), F (π I)
          = ∑ R, ((Finset.univ.filter
              fun I : Fin (2 ^ (nd - e)) × Fin (2 ^ (nd - e)) => π I = R).card : ℝ) *
            F R := by
            rw [← Finset.sum_fiberwise Finset.univ π (fun I => F (π I))]
            refine Finset.sum_congr rfl fun R _ => ?_
            rw [Finset.sum_congr rfl fun I hI => by rw [(Finset.mem_filter.1 hI).2],
              Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ R, (4 ^ (q - e) : ℝ) * F R := Finset.sum_le_sum fun R _ =>
            mul_le_mul_of_nonneg_right (by exact_mod_cast hfib R) (hF R)
        _ = 4 ^ (q - e) * ∑ R, F R := by rw [Finset.mul_sum]
    calc ∑ a, c a * F (interpSq nd q (interpSite l nd a))
        = ∑ a, c a * (F ∘ π) ((interpGrid l nd e).cell a) := by simp only [Function.comp, hsq]
      _ ≤ mhi * ∑ I, (F ∘ π) I :=
          testsDetSteps_cell_sum (interpGrid l nd e) c (F ∘ π) (fun I => hF _) mhi hM
      _ ≤ mhi * (4 ^ (q - e) * ∑ R, F R) := mul_le_mul_of_nonneg_left hsum hmhi
      _ ≤ 4 ^ (q + 1 - e) * mhi * ∑ R, F R := by
          have : (4 : ℝ) ^ (q - e) ≤ 4 ^ (q + 1 - e) := pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith [mul_nonneg hmhi hFs]

/-- `∑_{|v| ≤ R} (1 + |v|)^{−2} ≤ 3`. -/
private theorem stoppedSteps_icc_sum (R : ℕ) :
    ∑ v ∈ Finset.Icc (-(R : ℤ)) R, 1 / (1 + |(v : ℝ)|) ^ 2 ≤ 3 - 2 / ((R : ℝ) + 1) := by
  induction R with
  | zero => norm_num
  | succ R ih =>
    have hI : Finset.Icc (-((R + 1 : ℕ) : ℤ)) ((R + 1 : ℕ) : ℤ) =
        insert (-((R : ℤ) + 1)) (insert ((R : ℤ) + 1) (Finset.Icc (-(R : ℤ)) R)) := by
      ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    have hn1 : -((R : ℤ) + 1) ∉ insert ((R : ℤ) + 1) (Finset.Icc (-(R : ℤ)) R) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hn2 : ((R : ℤ) + 1) ∉ Finset.Icc (-(R : ℤ)) R := by
      simp only [Finset.mem_Icc]; omega
    rw [hI, Finset.sum_insert hn1, Finset.sum_insert hn2]
    have e1 : |((-((R : ℤ) + 1) : ℤ) : ℝ)| = (R : ℝ) + 1 := by
      push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]
    have e2 : |(((R : ℤ) + 1 : ℤ) : ℝ)| = (R : ℝ) + 1 := by
      push_cast; rw [abs_of_nonneg (by positivity)]
    rw [e1, e2]
    have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have key : ∀ r : ℝ, 0 ≤ r →
        2 * (1 / (1 + (r + 1)) ^ 2) ≤ 2 / (r + 1) - 2 / (r + 1 + 1) := by
      intro r hr
      rw [div_sub_div _ _ (by positivity) (by positivity), ← mul_div_assoc, mul_one,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have := key R hR
    push_cast
    linarith

/-- `∑_{b ∈ offsets} ⟨b⟩^{−9} ≤ 9` over the offset box of level `q`. -/
theorem stoppedSteps_offs_sum (nd q : ℕ) :
    ∑ b ∈ testOffs nd q, 1 / interpJap b ^ 9 ≤ 9 := by
  set R : ℕ := 2 ^ (nd - q) / 2 with hR
  have hRz : ((2 ^ (nd - q) : ℤ) / 2) = (R : ℤ) := by rw [hR]; push_cast; rfl
  have hle : ∀ b : ℤ × ℤ, 1 / interpJap b ^ 9 ≤
      1 / (1 + |(b.1 : ℝ)|) ^ 2 * (1 / (1 + |(b.2 : ℝ)|) ^ 2) := by
    intro b
    obtain ⟨h1, h2⟩ := testsDetSteps_jap_ge b
    have hJ := testsDetSteps_jap_one b
    have ha : 0 < 1 + |(b.1 : ℝ)| := by positivity
    have hb : 0 < 1 + |(b.2 : ℝ)| := by positivity
    rw [div_mul_div_comm, one_mul, one_div_le_one_div (by positivity) (by positivity)]
    calc (1 + |(b.1 : ℝ)|) ^ 2 * (1 + |(b.2 : ℝ)|) ^ 2 ≤ interpJap b ^ 2 * interpJap b ^ 2 := by
          gcongr
      _ = interpJap b ^ 4 := by ring
      _ ≤ interpJap b ^ 9 := pow_le_pow_right₀ hJ (by norm_num)
  calc ∑ b ∈ testOffs nd q, 1 / interpJap b ^ 9
      ≤ ∑ b ∈ testOffs nd q, 1 / (1 + |(b.1 : ℝ)|) ^ 2 * (1 / (1 + |(b.2 : ℝ)|) ^ 2) :=
        Finset.sum_le_sum fun b _ => hle b
    _ = (∑ v ∈ Finset.Icc (-(R : ℤ)) R, 1 / (1 + |(v : ℝ)|) ^ 2) *
          ∑ v ∈ Finset.Icc (-(R : ℤ)) R, 1 / (1 + |(v : ℝ)|) ^ 2 := by
        rw [testOffs, hRz, Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ 3 * 3 := by
        have h := stoppedSteps_icc_sum R
        have h0 : 0 ≤ ∑ v ∈ Finset.Icc (-(R : ℤ)) R, 1 / (1 + |(v : ℝ)|) ^ 2 :=
          Finset.sum_nonneg fun v _ => by positivity
        have h3 : ∑ v ∈ Finset.Icc (-(R : ℤ)) R, 1 / (1 + |(v : ℝ)|) ^ 2 ≤ 3 := by
          have : 0 ≤ 2 / ((R : ℝ) + 1) := by positivity
          linarith
        exact mul_le_mul h3 h3 h0 (by norm_num)
    _ = 9 := by norm_num

/-- `∑_R ⟨R − Q⟩^{−9} ≤ 9` over the level-`q` squares. -/
theorem stoppedSteps_sq_wsum (M : ℕ) [NeZero M] (Q : Site M) :
    ∑ R : Site M, 1 / interpJap (testsDetSteps_off (R - Q)) ^ 9 ≤ 9 := by
  rw [Fintype.sum_equiv (Equiv.subRight Q) (fun R => 1 / interpJap (testsDetSteps_off (R - Q)) ^ 9)
    (fun z => 1 / interpJap (testsDetSteps_off z) ^ 9) (fun R => rfl)]
  exact testsDetSteps_wsum M

/-- An offset of the box has the least absolute values of its cast: `⟨b⟩ = ⟨off(b)⟩`. -/
theorem stoppedSteps_jap_cast (nd q : ℕ) (b : ℤ × ℤ) (hb : b ∈ testOffs nd q) :
    interpJap (testsDetSteps_off (((b.1 : ZMod (2 ^ (nd - q))), (b.2 : ZMod (2 ^ (nd - q)))) :
      Site (2 ^ (nd - q)))) = interpJap b := by
  have hR : ((2 ^ (nd - q) : ℤ) / 2) = ((2 ^ (nd - q) / 2 : ℕ) : ℤ) := by push_cast; rfl
  simp only [testOffs, Finset.mem_product, Finset.mem_Icc, hR] at hb
  have h1 : (b.1).natAbs ≤ 2 ^ (nd - q) / 2 := by omega
  have h2 : (b.2).natAbs ≤ 2 ^ (nd - q) / 2 := by omega
  have e1 := stoppedSteps_vma_intCast (M := 2 ^ (nd - q)) b.1 h1
  have e2 := stoppedSteps_vma_intCast (M := 2 ^ (nd - q)) b.2 h2
  simp only [interpJap, testsDetSteps_off, Int.abs_eq_natAbs, e1, e2]

/-- `∑_R ⟨R − Q⟩^{−38}⟨R − (Q + b)⟩^{−38} ≤ 18·2^{38}⟨b⟩^{−38}` for `b` in the offset box. -/
theorem stoppedSteps_pair_sum (nd q : ℕ) (Q : Site (2 ^ (nd - q))) (b : ℤ × ℤ)
    (hb : b ∈ testOffs nd q) :
    ∑ R : Site (2 ^ (nd - q)), 1 / interpJap (testsDetSteps_off (R - Q)) ^ 38 *
        (1 / interpJap (testsDetSteps_off (R - interpShift nd q Q b)) ^ 38) ≤
      18 * 2 ^ 38 / interpJap b ^ 38 := by
  set b' : Site (2 ^ (nd - q)) := ((b.1 : ZMod (2 ^ (nd - q))), (b.2 : ZMod (2 ^ (nd - q))))
  have hJb := stoppedSteps_jap_cast nd q b hb
  have hjb0 : 0 < interpJap b := testsDetSteps_jap_pos b
  -- `⟨b⟩ ≤ ⟨R − Q⟩ + ⟨R − Q − b⟩`
  have htri : ∀ R : Site (2 ^ (nd - q)), interpJap b ≤
      interpJap (testsDetSteps_off (R - Q)) +
        interpJap (testsDetSteps_off (R - interpShift nd q Q b)) := by
    intro R
    have hsub : b' = (R - Q) + -(R - interpShift nd q Q b) := by
      simp only [interpShift, b']; abel
    have c1 := stoppedSteps_vma_add (R - Q).1 (-(R - interpShift nd q Q b)).1
    have c2 := stoppedSteps_vma_add (R - Q).2 (-(R - interpShift nd q Q b)).2
    rw [Prod.fst_neg, ZMod.natAbs_valMinAbs_neg] at c1
    rw [Prod.snd_neg, ZMod.natAbs_valMinAbs_neg] at c2
    have hb1 : (R - Q).1 + -(R - interpShift nd q Q b).1 = b'.1 := by rw [hsub]; simp
    have hb2 : (R - Q).2 + -(R - interpShift nd q Q b).2 = b'.2 := by rw [hsub]; simp
    rw [hb1] at c1
    rw [hb2] at c2
    rw [← hJb]
    simp only [interpJap, testsDetSteps_off, Int.abs_eq_natAbs]
    have m1 := le_max_left (((R - Q).1.valMinAbs.natAbs : ℤ)) ((R - Q).2.valMinAbs.natAbs : ℤ)
    have m2 := le_max_right (((R - Q).1.valMinAbs.natAbs : ℤ)) ((R - Q).2.valMinAbs.natAbs : ℤ)
    have m3 := le_max_left (((R - interpShift nd q Q b).1.valMinAbs.natAbs : ℤ))
      ((R - interpShift nd q Q b).2.valMinAbs.natAbs : ℤ)
    have m4 := le_max_right (((R - interpShift nd q Q b).1.valMinAbs.natAbs : ℤ))
      ((R - interpShift nd q Q b).2.valMinAbs.natAbs : ℤ)
    have key : max ((b'.1.valMinAbs.natAbs : ℤ)) (b'.2.valMinAbs.natAbs : ℤ) ≤
        max (((R - Q).1.valMinAbs.natAbs : ℤ)) ((R - Q).2.valMinAbs.natAbs : ℤ) +
          max (((R - interpShift nd q Q b).1.valMinAbs.natAbs : ℤ))
            ((R - interpShift nd q Q b).2.valMinAbs.natAbs : ℤ) := by
      refine max_le ?_ ?_
      · have : (b'.1.valMinAbs.natAbs : ℤ) ≤ ((R - Q).1.valMinAbs.natAbs : ℤ) +
            ((R - interpShift nd q Q b).1.valMinAbs.natAbs : ℤ) := by exact_mod_cast c1
        linarith
      · have : (b'.2.valMinAbs.natAbs : ℤ) ≤ ((R - Q).2.valMinAbs.natAbs : ℤ) +
            ((R - interpShift nd q Q b).2.valMinAbs.natAbs : ℤ) := by exact_mod_cast c2
        linarith
    have key' : ((max ((b'.1.valMinAbs.natAbs : ℤ)) (b'.2.valMinAbs.natAbs : ℤ) : ℤ) : ℝ) ≤
        ((max (((R - Q).1.valMinAbs.natAbs : ℤ)) ((R - Q).2.valMinAbs.natAbs : ℤ) : ℤ) : ℝ) +
          ((max (((R - interpShift nd q Q b).1.valMinAbs.natAbs : ℤ))
            ((R - interpShift nd q Q b).2.valMinAbs.natAbs : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast key
    have p1 : (0 : ℝ) ≤ ((max (((R - Q).1.valMinAbs.natAbs : ℤ))
        ((R - Q).2.valMinAbs.natAbs : ℤ) : ℤ) : ℝ) := by positivity
    linarith
  have hpt : ∀ R : Site (2 ^ (nd - q)), 1 / interpJap (testsDetSteps_off (R - Q)) ^ 38 *
      (1 / interpJap (testsDetSteps_off (R - interpShift nd q Q b)) ^ 38) ≤
      2 ^ 38 / interpJap b ^ 38 * (1 / interpJap (testsDetSteps_off (R - Q)) ^ 9 +
        1 / interpJap (testsDetSteps_off (R - interpShift nd q Q b)) ^ 9) := by
    intro R
    set x := interpJap (testsDetSteps_off (R - Q))
    set y := interpJap (testsDetSteps_off (R - interpShift nd q Q b))
    have hx := testsDetSteps_jap_one (testsDetSteps_off (R - Q))
    have hy := testsDetSteps_jap_one (testsDetSteps_off (R - interpShift nd q Q b))
    have ht := htri R
    have hx9 : 1 / x ^ 38 ≤ 1 / x ^ 9 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hx (by norm_num))
    have hy9 : 1 / y ^ 38 ≤ 1 / y ^ 9 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hy (by norm_num))
    have hx1 : 1 / x ^ 38 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ hx
    have hy1 : 1 / y ^ 38 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ hy
    have hx0 : 0 ≤ 1 / x ^ 9 := by positivity
    have hy0 : 0 ≤ 1 / y ^ 9 := by positivity
    have hc : 0 ≤ 2 ^ 38 / interpJap b ^ 38 := by positivity
    rcases le_total y x with hxy | hxy
    · have h2 : interpJap b ≤ 2 * x := by linarith
      have h3 : 1 / x ^ 38 ≤ 2 ^ 38 / interpJap b ^ 38 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
        exact pow_le_pow_left₀ hjb0.le h2 38
      calc 1 / x ^ 38 * (1 / y ^ 38) ≤ 2 ^ 38 / interpJap b ^ 38 * (1 / y ^ 9) :=
            mul_le_mul h3 hy9 (by positivity) hc
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hc
    · have h2 : interpJap b ≤ 2 * y := by linarith
      have h3 : 1 / y ^ 38 ≤ 2 ^ 38 / interpJap b ^ 38 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
        exact pow_le_pow_left₀ hjb0.le h2 38
      calc 1 / x ^ 38 * (1 / y ^ 38) ≤ 1 / x ^ 9 * (2 ^ 38 / interpJap b ^ 38) :=
            mul_le_mul hx9 h3 (by positivity) hx0
        _ = 2 ^ 38 / interpJap b ^ 38 * (1 / x ^ 9) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hc
  calc _ ≤ ∑ R : Site (2 ^ (nd - q)), 2 ^ 38 / interpJap b ^ 38 *
        (1 / interpJap (testsDetSteps_off (R - Q)) ^ 9 +
          1 / interpJap (testsDetSteps_off (R - interpShift nd q Q b)) ^ 9) :=
        Finset.sum_le_sum fun R _ => hpt R
    _ = 2 ^ 38 / interpJap b ^ 38 * ((∑ R : Site (2 ^ (nd - q)),
          1 / interpJap (testsDetSteps_off (R - Q)) ^ 9) + ∑ R : Site (2 ^ (nd - q)),
          1 / interpJap (testsDetSteps_off (R - interpShift nd q Q b)) ^ 9) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 ^ 38 / interpJap b ^ 38 * (9 + 9) := by
        gcongr
        · exact stoppedSteps_sq_wsum _ Q
        · exact stoppedSteps_sq_wsum _ _
    _ = 18 * 2 ^ 38 / interpJap b ^ 38 := by ring

end Dyadic

/-! ### The rates of the scalar and vector tests -/

section Rates

/-- `⟨−x⟩ = ⟨x⟩` for the minimal offsets. -/
theorem stoppedSteps_jap_neg {M : ℕ} (x : Site M) :
    interpJap (testsDetSteps_off (-x)) = interpJap (testsDetSteps_off x) := by
  unfold interpJap testsDetSteps_off
  have h1 : |(-x).1.valMinAbs| = |x.1.valMinAbs| := by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, Prod.fst_neg, ZMod.natAbs_valMinAbs_neg]
  have h2 : |(-x).2.valMinAbs| = |x.2.valMinAbs| := by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, Prod.snd_neg, ZMod.natAbs_valMinAbs_neg]
  simp only [h1, h2]

/-- The scalar rate of §6.2.4: for Markov data with cell masses at most `m₊` on the level-`e'`
grid, `e ≤ e' + 1`, `e' ≤ q + 1`, and the displacement moment `C_disp` at a scale
`ℓ ≤ 2r₀2^e`:
`∑_a c_a varAt(φ_Q)(a) varAt(φ_{Q+b})(a) ≤ 288·2^{38}(16·4^{38}C_disp)²m₊4^{−(q−e)}⟨b⟩^{−38}`. -/
theorem stoppedSteps_sc_rate (l : ℕ) [NeZero l] (d : SpatialData l) (hd : d.IsMarkov)
    (nd q e e' : ℕ) (hq : q ≤ nd) (he : e ≤ q) (he1 : e ≤ e' + 1) (he2 : e' ≤ q + 1)
    (he3 : e' ≤ nd) {mhi : ℝ} (hM : ∀ I, (interpGrid l nd e').cellMass d.c I ≤ mhi)
    (Q : Site (2 ^ (nd - q))) (b : ℤ × ℤ) (hb : b ∈ testOffs nd q) {ℓ Cd : ℝ} (hℓ : 0 < ℓ)
    (hℓw : ℓ ≤ 2 * ((l : ℝ) / 2 ^ nd * 2 ^ e))
    (hdisp : ∀ a, ∑ b, d.P a b * (1 + SpatialData.rho ℓ a b) ^ 40 ≤ Cd) :
    ∑ a, d.c a * d.varAt (testHat l nd q Q) a *
        d.varAt (testHat l nd q (interpShift nd q Q b)) a ≤
      288 * 2 ^ 38 * (16 * 4 ^ 38 * Cd) ^ 2 * mhi * (1 / 4) ^ (q - e) / interpJap b ^ 38 := by
  obtain ⟨hP0, -⟩ := testsDetSteps_P d hd
  have hc : ∀ a, 0 ≤ d.c a := fun a => (hd.1 a).le
  have hCd : 0 ≤ Cd := by
    have : (0 : ℝ) ≤ ∑ b, d.P 0 b * (1 + SpatialData.rho ℓ 0 b) ^ 40 :=
      Finset.sum_nonneg fun b _ => mul_nonneg (hP0 0 b)
        (pow_nonneg (by have := testsDetSteps_rho_nonneg hℓ.le (0 : Site l) b; linarith) _)
    linarith [hdisp 0]
  set H : ℝ := 16 * 4 ^ 38 * Cd with hH
  set t : ℝ := (1 / 4) ^ (q - e) with ht
  have hH0 : 0 ≤ H := by positivity
  have ht0 : 0 ≤ t := by positivity
  set F : Site (2 ^ (nd - q)) → ℝ := fun R => 1 / interpJap (testsDetSteps_off (R - Q)) ^ 38 *
    (1 / interpJap (testsDetSteps_off (R - interpShift nd q Q b)) ^ 38) with hF
  have hF0 : ∀ R, 0 ≤ F R := fun R => mul_nonneg
    (div_nonneg zero_le_one (pow_nonneg (testsDetSteps_jap_pos _).le _))
    (div_nonneg zero_le_one (pow_nonneg (testsDetSteps_jap_pos _).le _))
  have hpt : ∀ a, d.c a * d.varAt (testHat l nd q Q) a *
      d.varAt (testHat l nd q (interpShift nd q Q b)) a ≤
      H ^ 2 * t ^ 2 * (d.c a * F (interpSq nd q (interpSite l nd a))) := by
    intro a
    have v1 := stoppedSteps_hat_var l d hd nd q e hq he Q hℓ hℓw hdisp a
    have v2 := stoppedSteps_hat_var l d hd nd q e hq he (interpShift nd q Q b) hℓ hℓw hdisp a
    have w1 : 0 ≤ d.varAt (testHat l nd q Q) a :=
      Finset.sum_nonneg fun b _ => mul_nonneg (hP0 a b) (sq_nonneg _)
    have w2 : 0 ≤ d.varAt (testHat l nd q (interpShift nd q Q b)) a :=
      Finset.sum_nonneg fun b _ => mul_nonneg (hP0 a b) (sq_nonneg _)
    have e1 : 16 * 4 ^ 38 * Cd * (1 / 4) ^ (q - e) /
        interpJap (testsDetSteps_off (interpSq nd q (interpSite l nd a) - Q)) ^ 38 =
        H * t * (1 / interpJap (testsDetSteps_off (interpSq nd q (interpSite l nd a) - Q)) ^ 38) :=
      by rw [hH, ht]; ring
    have e2 : 16 * 4 ^ 38 * Cd * (1 / 4) ^ (q - e) / interpJap (testsDetSteps_off
        (interpSq nd q (interpSite l nd a) - interpShift nd q Q b)) ^ 38 =
        H * t * (1 / interpJap (testsDetSteps_off
          (interpSq nd q (interpSite l nd a) - interpShift nd q Q b)) ^ 38) := by
      rw [hH, ht]; ring
    rw [e1] at v1
    rw [e2] at v2
    calc d.c a * d.varAt (testHat l nd q Q) a * d.varAt (testHat l nd q (interpShift nd q Q b)) a
        ≤ d.c a * (H * t * (1 / interpJap (testsDetSteps_off
            (interpSq nd q (interpSite l nd a) - Q)) ^ 38)) *
          (H * t * (1 / interpJap (testsDetSteps_off
            (interpSq nd q (interpSite l nd a) - interpShift nd q Q b)) ^ 38)) := by
          gcongr
          all_goals first | exact hc a | exact mul_nonneg (hc a) (w1.trans v1)
      _ = _ := by rw [hF]; ring
  have hsq := stoppedSteps_sq_sum l nd q e' hq he2 he3 d.c hc hM F hF0
  have hpair := stoppedSteps_pair_sum nd q Q b hb
  have hmhi : 0 ≤ mhi := by
    refine le_trans ?_ (hM (⟨0, by show 0 < 2 ^ (nd - e'); positivity⟩,
      ⟨0, by show 0 < 2 ^ (nd - e'); positivity⟩))
    exact Finset.sum_nonneg fun a _ => by split_ifs <;> simp [hc a]
  have h4 : t ^ 2 * (4 : ℝ) ^ (q + 1 - e') ≤ 16 * t := by
    have hle : q + 1 - e' ≤ (q - e) + 2 := by omega
    have h1 : (4 : ℝ) ^ (q + 1 - e') ≤ 4 ^ ((q - e) + 2) :=
      pow_le_pow_right₀ (by norm_num) hle
    have h2 : t * (4 : ℝ) ^ (q - e) = 1 := by
      rw [ht, ← mul_pow]; norm_num
    calc t ^ 2 * (4 : ℝ) ^ (q + 1 - e') ≤ t ^ 2 * 4 ^ ((q - e) + 2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = 16 * t * (t * 4 ^ (q - e)) := by ring
      _ = 16 * t := by rw [h2, mul_one]
  have hjb := testsDetSteps_jap_pos b
  calc _ ≤ ∑ a, H ^ 2 * t ^ 2 * (d.c a * F (interpSq nd q (interpSite l nd a))) :=
        Finset.sum_le_sum fun a _ => hpt a
    _ = H ^ 2 * t ^ 2 * ∑ a, d.c a * F (interpSq nd q (interpSite l nd a)) := by
        rw [Finset.mul_sum]
    _ ≤ H ^ 2 * t ^ 2 * (4 ^ (q + 1 - e') * mhi * (18 * 2 ^ 38 / interpJap b ^ 38)) := by
        gcongr
        exact hsq.trans (mul_le_mul_of_nonneg_left hpair (by positivity))
    _ = H ^ 2 * (t ^ 2 * 4 ^ (q + 1 - e')) * mhi * (18 * 2 ^ 38 / interpJap b ^ 38) := by ring
    _ ≤ H ^ 2 * (16 * t) * mhi * (18 * 2 ^ 38 / interpJap b ^ 38) := by gcongr
    _ = _ := by rw [hH, ht]; ring

/-- The vector rate of §6.2.4: on the level-`e` square `Q`, for Markov data with cell masses at
most `m₊` on the level-`e'` grid, `|e − e'| ≤ 1`:
`∑_{a ∈ Q} c_a varAt(φ_{Q+b})(a) ≤ 16(16·4^{38}C_disp)m₊⟨b⟩^{−38}`. -/
theorem stoppedSteps_ve_rate (l : ℕ) [NeZero l] (d : SpatialData l) (hd : d.IsMarkov)
    (nd e e' : ℕ) (he : e ≤ nd) (he1 : e ≤ e' + 1) (he2 : e' ≤ e + 1) (he3 : e' ≤ nd)
    {mhi : ℝ} (hM : ∀ I, (interpGrid l nd e').cellMass d.c I ≤ mhi)
    (Q : Site (2 ^ (nd - e))) (b : ℤ × ℤ) (hb : b ∈ testOffs nd e) {ℓ Cd : ℝ} (hℓ : 0 < ℓ)
    (hℓw : ℓ ≤ 2 * ((l : ℝ) / 2 ^ nd * 2 ^ e))
    (hdisp : ∀ a, ∑ b, d.P a b * (1 + SpatialData.rho ℓ a b) ^ 40 ≤ Cd) :
    ∑ a ∈ Finset.univ.filter (fun a => interpSq nd e (interpSite l nd a) = Q),
        d.c a * d.varAt (testHat l nd e (interpShift nd e Q b)) a ≤
      16 * (16 * 4 ^ 38 * Cd) * mhi / interpJap b ^ 38 := by
  classical
  obtain ⟨hP0, -⟩ := testsDetSteps_P d hd
  have hc : ∀ a, 0 ≤ d.c a := fun a => (hd.1 a).le
  have hCd : 0 ≤ Cd := by
    have : (0 : ℝ) ≤ ∑ b, d.P 0 b * (1 + SpatialData.rho ℓ 0 b) ^ 40 :=
      Finset.sum_nonneg fun b _ => mul_nonneg (hP0 0 b)
        (pow_nonneg (by have := testsDetSteps_rho_nonneg hℓ.le (0 : Site l) b; linarith) _)
    linarith [hdisp 0]
  have hjb := testsDetSteps_jap_pos b
  have hjQ : interpJap (testsDetSteps_off (Q - interpShift nd e Q b)) = interpJap b := by
    have : Q - interpShift nd e Q b = -(((b.1 : ZMod (2 ^ (nd - e))),
        (b.2 : ZMod (2 ^ (nd - e)))) : Site (2 ^ (nd - e))) := by
      simp only [interpShift]; abel
    rw [this, stoppedSteps_jap_neg, stoppedSteps_jap_cast nd e b hb]
  have hpt : ∀ a ∈ Finset.univ.filter (fun a => interpSq nd e (interpSite l nd a) = Q),
      d.c a * d.varAt (testHat l nd e (interpShift nd e Q b)) a ≤
        d.c a * (16 * 4 ^ 38 * Cd / interpJap b ^ 38) := by
    intro a ha
    have hQa := (Finset.mem_filter.1 ha).2
    have v := stoppedSteps_hat_var l d hd nd e e he le_rfl (interpShift nd e Q b) hℓ hℓw hdisp a
    rw [hQa, hjQ, Nat.sub_self, pow_zero, mul_one] at v
    exact mul_le_mul_of_nonneg_left v (hc a)
  have hmass : ∑ a ∈ Finset.univ.filter (fun a => interpSq nd e (interpSite l nd a) = Q),
      d.c a ≤ 16 * mhi := by
    have hsq := stoppedSteps_sq_sum l nd e e' he (by omega) he3 d.c hc hM
      (fun R => if R = Q then 1 else 0) (fun R => by split_ifs <;> norm_num)
    have hmhi : 0 ≤ mhi := by
      refine le_trans ?_ (hM (⟨0, by show 0 < 2 ^ (nd - e'); positivity⟩,
        ⟨0, by show 0 < 2 ^ (nd - e'); positivity⟩))
      exact Finset.sum_nonneg fun a _ => by split_ifs <;> simp [hc a]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one] at hsq
    rw [Finset.sum_filter]
    simp only [mul_ite, mul_one, mul_zero] at hsq
    have h4 : (4 : ℝ) ^ (e + 1 - e') ≤ 16 := by
      calc (4 : ℝ) ^ (e + 1 - e') ≤ 4 ^ 2 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 16 := by norm_num
    calc _ ≤ 4 ^ (e + 1 - e') * mhi := hsq
      _ ≤ 16 * mhi := mul_le_mul_of_nonneg_right h4 hmhi
  calc _ ≤ ∑ a ∈ Finset.univ.filter (fun a => interpSq nd e (interpSite l nd a) = Q),
        d.c a * (16 * 4 ^ 38 * Cd / interpJap b ^ 38) := Finset.sum_le_sum hpt
    _ = (∑ a ∈ Finset.univ.filter (fun a => interpSq nd e (interpSite l nd a) = Q), d.c a) *
        (16 * 4 ^ 38 * Cd / interpJap b ^ 38) := by rw [Finset.sum_mul]
    _ ≤ 16 * mhi * (16 * 4 ^ 38 * Cd / interpJap b ^ 38) :=
        mul_le_mul_of_nonneg_right hmass (by positivity)
    _ = _ := by ring

end Rates

/-! ### Brackets of one step -/

section Bracket

variable {l : ℕ} [NeZero l]

/-- `∑_a c_a varAt(f)(a) ≤ 4∑_a c_a f_a²` for Markov data. -/
theorem stoppedSteps_var_sum (d : SpatialData l) (hd : d.IsMarkov) (f : Site l → ℝ) :
    ∑ a, d.c a * d.varAt f a ≤ 4 * ∑ a, d.c a * f a ^ 2 := by
  obtain ⟨hP0, hP1⟩ := testsDetSteps_P d hd
  have hc : ∀ a, 0 ≤ d.c a := fun a => (hd.1 a).le
  have hcol : ∀ b, ∑ a, d.c a * d.P a b = d.c b := by
    intro b
    have e : ∀ a, d.c a * d.P a b = d.c b * (d.D b a * d.c a) := by
      intro a
      have : d.D a b = d.D b a := by rw [← Matrix.transpose_apply d.D b a, hd.2.1]
      simp only [SpatialData.P, this]; ring
    simp only [e, ← Finset.mul_sum, hd.2.2.2 b, mul_one]
  have h1 : ∀ a, d.c a * d.varAt f a ≤
      2 * (d.c a * f a ^ 2) + 2 * ∑ b, d.c a * d.P a b * f b ^ 2 := by
    intro a
    have hs : d.varAt f a ≤ 2 * f a ^ 2 + 2 * ∑ b, d.P a b * f b ^ 2 := by
      calc d.varAt f a = ∑ b, d.P a b * (f a - f b) ^ 2 := rfl
        _ ≤ ∑ b, (2 * f a ^ 2 * d.P a b + 2 * (d.P a b * f b ^ 2)) :=
            Finset.sum_le_sum fun b _ => by nlinarith [hP0 a b, sq_nonneg (f a + f b)]
        _ = 2 * f a ^ 2 + 2 * ∑ b, d.P a b * f b ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP1 a, mul_one]
    have := mul_le_mul_of_nonneg_left hs (hc a)
    calc d.c a * d.varAt f a ≤ d.c a * (2 * f a ^ 2 + 2 * ∑ b, d.P a b * f b ^ 2) := this
      _ = _ := by rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; congr 1 <;>
            [ring; exact Finset.sum_congr rfl fun b _ => by ring]
  calc ∑ a, d.c a * d.varAt f a
      ≤ ∑ a, (2 * (d.c a * f a ^ 2) + 2 * ∑ b, d.c a * d.P a b * f b ^ 2) :=
        Finset.sum_le_sum fun a _ => h1 a
    _ = 2 * (∑ a, d.c a * f a ^ 2) + 2 * ∑ b, (∑ a, d.c a * d.P a b) * f b ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
        congr 2
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
    _ = 4 * ∑ a, d.c a * f a ^ 2 := by simp only [hcol]; ring

/-- The matrix bracket of one step, normalized by the masses `c_J ≥ c/2` of the piece start:
`v_j∑_y‖D_JB_yD_Jw‖² ≤ 16vΔ_j‖w‖²`, `D_J = diag(c_J)^{−1/2}`. -/
theorem stoppedSteps_mat_bracket (d : SpatialData l) (hd : d.IsMarkov) (cJ : Site l → ℝ)
    (hcJ : ∀ a, 0 < cJ a) (hc2 : ∀ a, d.c a ≤ 2 * cJ a) (B : Site l → Matrix (Site l) (Site l) ℝ)
    {vj v Δ : ℝ} (hv : 0 ≤ v) (hΔ : 0 ≤ Δ)
    (h3 : ∀ (f : Site l → ℝ) a, vj * ∑ y, ((B y *ᵥ f) a / d.c a) ^ 2 ≤ v * d.varAt f a * Δ)
    (w : Site l → ℝ) :
    vj * ∑ y, ∑ a, ((B y *ᵥ fun b => w b / Real.sqrt (cJ b)) a / Real.sqrt (cJ a)) ^ 2 ≤
      16 * v * Δ * ∑ a, w a ^ 2 := by
  set f : Site l → ℝ := fun b => w b / Real.sqrt (cJ b) with hf
  obtain ⟨hP0, -⟩ := testsDetSteps_P d hd
  have hc : ∀ a, 0 < d.c a := hd.1
  have hvar : ∀ a, 0 ≤ d.varAt f a := fun a =>
    Finset.sum_nonneg fun b _ => mul_nonneg (hP0 a b) (sq_nonneg _)
  have e1 : ∀ y a, ((B y *ᵥ f) a / Real.sqrt (cJ a)) ^ 2 =
      d.c a ^ 2 / cJ a * ((B y *ᵥ f) a / d.c a) ^ 2 := by
    intro y a
    rw [div_pow, div_pow, Real.sq_sqrt (hcJ a).le]
    field_simp [(hc a).ne', (hcJ a).ne']
  have e2 : vj * ∑ y, ∑ a, ((B y *ᵥ f) a / Real.sqrt (cJ a)) ^ 2 =
      ∑ a, d.c a ^ 2 / cJ a * (vj * ∑ y, ((B y *ᵥ f) a / d.c a) ^ 2) := by
    simp only [e1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum]; ring
  have hratio : ∀ a, d.c a ^ 2 / cJ a ≤ 2 * d.c a := by
    intro a
    rw [div_le_iff₀ (hcJ a)]
    nlinarith [hc a, hc2 a]
  have hf2 : ∀ a, d.c a * f a ^ 2 ≤ 2 * w a ^ 2 := by
    intro a
    simp only [hf, div_pow, Real.sq_sqrt (hcJ a).le]
    rw [mul_div_assoc', div_le_iff₀ (hcJ a)]
    nlinarith [hc2 a, sq_nonneg (w a)]
  calc vj * ∑ y, ∑ a, ((B y *ᵥ f) a / Real.sqrt (cJ a)) ^ 2
      = ∑ a, d.c a ^ 2 / cJ a * (vj * ∑ y, ((B y *ᵥ f) a / d.c a) ^ 2) := e2
    _ ≤ ∑ a, (2 * d.c a) * (v * d.varAt f a * Δ) := Finset.sum_le_sum fun a _ =>
        (mul_le_mul_of_nonneg_left (h3 f a) (by have := hcJ a; positivity)).trans
          (mul_le_mul_of_nonneg_right (hratio a) (mul_nonneg (mul_nonneg hv (hvar a)) hΔ))
    _ = 2 * v * Δ * ∑ a, d.c a * d.varAt f a := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    _ ≤ 2 * v * Δ * (4 * ∑ a, d.c a * f a ^ 2) :=
        mul_le_mul_of_nonneg_left (stoppedSteps_var_sum d hd f) (by positivity)
    _ ≤ 2 * v * Δ * (4 * ∑ a, 2 * w a ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun a _ => hf2 a) (by norm_num)) (by positivity)
    _ = 16 * v * Δ * ∑ a, w a ^ 2 := by rw [← Finset.mul_sum]; ring

/-- The vector bracket of one step on a set `S` of sites, normalized by the masses
`c_J ≥ c/2` of the piece start: `v_j∑_y∑_{a∈S}(B_yφ)_a²/c_J(a) ≤ 2vΔ_j∑_{a∈S}c_a varAt(φ)(a)`. -/
theorem stoppedSteps_vec_bracket (d : SpatialData l) (hd : d.IsMarkov) (cJ : Site l → ℝ)
    (hcJ : ∀ a, 0 < cJ a) (hc2 : ∀ a, d.c a ≤ 2 * cJ a) (B : Site l → Matrix (Site l) (Site l) ℝ)
    {vj v Δ : ℝ} (hv : 0 ≤ v) (hΔ : 0 ≤ Δ)
    (h3 : ∀ (f : Site l → ℝ) a, vj * ∑ y, ((B y *ᵥ f) a / d.c a) ^ 2 ≤ v * d.varAt f a * Δ)
    (S : Finset (Site l)) (φ : Site l → ℝ) :
    vj * ∑ y, ∑ a ∈ S, (B y *ᵥ φ) a ^ 2 / cJ a ≤ 2 * v * Δ * ∑ a ∈ S, d.c a * d.varAt φ a := by
  obtain ⟨hP0, -⟩ := testsDetSteps_P d hd
  have hc : ∀ a, 0 < d.c a := hd.1
  have e1 : ∀ y a, (B y *ᵥ φ) a ^ 2 / cJ a = d.c a ^ 2 / cJ a * ((B y *ᵥ φ) a / d.c a) ^ 2 := by
    intro y a
    field_simp [(hc a).ne', (hcJ a).ne']
  have hratio : ∀ a, d.c a ^ 2 / cJ a ≤ 2 * d.c a := by
    intro a
    rw [div_le_iff₀ (hcJ a)]
    nlinarith [hc a, hc2 a]
  calc vj * ∑ y, ∑ a ∈ S, (B y *ᵥ φ) a ^ 2 / cJ a
      = ∑ a ∈ S, d.c a ^ 2 / cJ a * (vj * ∑ y, ((B y *ᵥ φ) a / d.c a) ^ 2) := by
        simp only [e1]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_sum]; ring
    _ ≤ ∑ a ∈ S, (2 * d.c a) * (v * d.varAt φ a * Δ) := Finset.sum_le_sum fun a _ =>
        (mul_le_mul_of_nonneg_left (h3 φ a) (by have := hcJ a; positivity)).trans
          (mul_le_mul_of_nonneg_right (hratio a) (mul_nonneg (mul_nonneg hv
            (Finset.sum_nonneg fun b _ => mul_nonneg (hP0 a b) (sq_nonneg _))) hΔ))
    _ = 2 * v * Δ * ∑ a ∈ S, d.c a * d.varAt φ a := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring

end Bracket

/-! ### The piece schedule -/

section Schedule

/-- A finite set of nodes with values spaced by at least `d₀ > 0` inside an interval of length
`L ≥ 0` has at most `⌊L/d₀⌋ + 1` elements. -/
theorem stoppedSteps_card_spaced (S : Finset ℕ) (f : ℕ → ℝ) {d₀ a L : ℝ} (hd : 0 < d₀)
    (hsp : ∀ x ∈ S, ∀ y ∈ S, x < y → d₀ ≤ f y - f x) (hin : ∀ x ∈ S, a ≤ f x ∧ f x ≤ a + L) :
    S.card ≤ ⌊L / d₀⌋₊ + 1 := by
  classical
  have hmap : ∀ x ∈ S, ⌊(f x - a) / d₀⌋₊ ∈ Finset.range (⌊L / d₀⌋₊ + 1) := by
    intro x hx
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [(hin x hx).2]) hd.le)
  have hinj : Set.InjOn (fun x => ⌊(f x - a) / d₀⌋₊) S := by
    have key : ∀ x ∈ S, ∀ y ∈ S, x < y → ⌊(f x - a) / d₀⌋₊ < ⌊(f y - a) / d₀⌋₊ := by
      intro x hx y hy hxy
      have h1 := hsp x hx y hy hxy
      have h0 : 0 ≤ (f x - a) / d₀ := div_nonneg (by linarith [(hin x hx).1]) hd.le
      have h2 : (f x - a) / d₀ + 1 ≤ (f y - a) / d₀ := by
        rw [div_add_one hd.ne', div_le_div_iff_of_pos_right hd]; linarith
      calc ⌊(f x - a) / d₀⌋₊ < ⌊(f x - a) / d₀⌋₊ + 1 := Nat.lt_succ_self _
        _ = ⌊(f x - a) / d₀ + 1⌋₊ := (Nat.floor_add_one h0).symm
        _ ≤ ⌊(f y - a) / d₀⌋₊ := Nat.floor_mono h2
    intro x hx y hy hxy
    rcases lt_trichotomy x y with h | h | h
    · exact absurd hxy (key x hx y hy h).ne
    · exact h
    · exact absurd hxy.symm (key y hy x hx h).ne
  calc S.card ≤ (Finset.range (⌊L / d₀⌋₊ + 1)).card :=
        Finset.card_le_card_of_injOn _ (fun x hx => hmap x hx) hinj
    _ = ⌊L / d₀⌋₊ + 1 := Finset.card_range _

/-- The piece schedule of §6.2.4 for strictly increasing node times `s_0 < ⋯ < s_top` with steps
at most `log 2`, returns `R` spaced by `d₀` in time, `ℓ_{s_0} ≤ r₀ = l/2^{nd} < 2ℓ_{s_0}`,
`ℓ_{s_top} ≤ l` and `s_top − s_0 ≤ p`: cuts at `0`, at the returns and at the changes of the
half-epoch `⌊(s_j − s_0 + 2log(2ℓ_{s_0}/r₀))/log 2⌋`. Each of the `N_max ≤ (6 + 1/d₀)p` pieces
has time length at most `2log 2` and `ℓ_s` within a factor `2` of `r₀2^{ep J}`, at most
`4 + ⌊3log 2/d₀⌋` pieces share an epoch, and the first `N_e(k)` pieces cover `0 … k`. -/
theorem stoppedSteps_sched (l : ℕ) (m d₀ p : ℝ) (s : ℕ → ℝ) (R : Finset ℕ) (top nd : ℕ)
    (hd₀ : 0 < d₀) (hm : 0 < m) (hs : ∀ j < top, s j < s (j + 1))
    (hstep : ∀ j < top, s (j + 1) - s j ≤ Real.log 2)
    (hR : ∀ j ∈ R, ∀ j' ∈ R, j < j' → d₀ ≤ s j' - s j)
    (hn1 : ellAt m (s 0) ≤ (l : ℝ) / 2 ^ nd) (hn2 : (l : ℝ) / 2 ^ nd < 2 * ellAt m (s 0))
    (hl : ellAt m (s top) ≤ l) (hp : s top - s 0 ≤ p) (hp1 : 1 ≤ p) :
    ∃ (u ep Ne : ℕ → ℕ) (Nmax : ℕ),
      u 0 = 0 ∧ Monotone u ∧ (∀ J, u J ≤ top) ∧
      (∀ J < Nmax, u J < u (J + 1) ∧ ep J ≤ nd ∧ s (u (J + 1)) - s (u J) ≤ 2 * Real.log 2 ∧
        (∀ j ∈ R, ¬ (u J < j ∧ j < u (J + 1))) ∧
        ∀ j, u J ≤ j → j ≤ u (J + 1) →
          (l : ℝ) / 2 ^ nd * 2 ^ ep J ≤ 2 * ellAt m (s j) ∧
            ellAt m (s j) ≤ 2 * ((l : ℝ) / 2 ^ nd * 2 ^ ep J)) ∧
      (∀ e, ((Finset.range Nmax).filter (fun J => ep J = e)).card ≤
        4 + ⌊3 * Real.log 2 / d₀⌋₊) ∧
      (Nmax : ℝ) ≤ (6 + 1 / d₀) * p ∧
      ∀ k ≤ top, Ne k ≤ Nmax ∧ k ≤ u (Ne k) ∧ (∀ J < Ne k, u J < k) ∧
        ∀ j ∈ R, j ≤ k → ∃ J ≤ Ne k, u J = j := by
  classical
  have hlog := testsDetSteps_log2
  have hlog0 : 0 < Real.log 2 := by linarith
  set ℓ₀ := ellAt m (s 0) with hℓ₀
  set r₀ : ℝ := (l : ℝ) / 2 ^ nd with hr₀
  have hℓ₀0 : 0 < ℓ₀ := mul_pos hm (Real.exp_pos _)
  have hr₀0 : 0 < r₀ := hℓ₀0.trans_le hn1
  set κ := 2 * Real.log (2 * ℓ₀ / r₀) with hκ
  have hq1 : 1 < 2 * ℓ₀ / r₀ := by rw [lt_div_iff₀ hr₀0]; linarith
  have hq2 : 2 * ℓ₀ / r₀ ≤ 2 := by rw [div_le_iff₀ hr₀0]; linarith
  have hκ0 : 0 < κ := by have := Real.log_pos hq1; linarith
  have hκ1 : κ ≤ 2 * Real.log 2 := by
    have := Real.log_le_log (by linarith) hq2; linarith
  -- the scale along the nodes
  have hsm : ∀ i j, i ≤ j → j ≤ top → s i ≤ s j := by
    intro i j hij hjt
    induction j with
    | zero => obtain rfl : i = 0 := by omega
              exact le_rfl
    | succ j ih =>
      rcases Nat.lt_or_ge j i with h | h
      · obtain rfl : i = j + 1 := by omega
        exact le_rfl
      · exact (ih h (by omega)).trans (hs j (by omega)).le
  set Y : ℕ → ℝ := fun j => s j - s 0 + κ with hY
  have hYexp : ∀ j, 2 * ellAt m (s j) / r₀ = Real.exp (Y j / 2) := by
    intro j
    have e1 : ellAt m (s j) = ℓ₀ * Real.exp ((s j - s 0) / 2) := by
      simp only [hℓ₀, ellAt]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have e2 : Real.exp (κ / 2) = 2 * ℓ₀ / r₀ := by
      rw [hκ, mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log (by linarith)]
    rw [e1, hY]
    simp only
    rw [show (s j - s 0 + κ) / 2 = (s j - s 0) / 2 + κ / 2 by ring, Real.exp_add, e2]
    field_simp
  have hY0 : ∀ j ≤ top, κ ≤ Y j := fun j hj => by
    have := hsm 0 j (Nat.zero_le _) hj; simp only [hY]; linarith
  set H : ℕ → ℕ := fun j => ⌊Y j / Real.log 2⌋₊ with hH
  have hHmono : ∀ i j, i ≤ j → j ≤ top → H i ≤ H j := fun i j hij hjt =>
    Nat.floor_mono (div_le_div_of_nonneg_right (by simp only [hY]; linarith [hsm i j hij hjt])
      hlog0.le)
  have hYH : ∀ j ≤ top, (H j : ℝ) * Real.log 2 ≤ Y j ∧ Y j < ((H j : ℝ) + 1) * Real.log 2 := by
    intro j hj
    have h0 : 0 ≤ Y j / Real.log 2 := div_nonneg (by linarith [hY0 j hj]) hlog0.le
    have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one (Y j / Real.log 2)
    rw [le_div_iff₀ hlog0] at h1
    rw [div_lt_iff₀ hlog0] at h2
    exact ⟨h1, h2⟩
  have hYl : ∀ j ≤ top, Y j ≤ 2 * ((nd : ℝ) + 1) * Real.log 2 := by
    intro j hj
    have h1 : ellAt m (s j) ≤ l := by
      refine le_trans ?_ hl
      unfold ellAt
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hsm j top hj le_rfl]))
        hm.le
    have h2 : Real.exp (Y j / 2) ≤ Real.exp (((nd + 1 : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_natCast_mul, Real.exp_log (by norm_num), ← hYexp, div_le_iff₀ hr₀0, hr₀,
        pow_succ]
      have : (2 : ℝ) ^ nd * 2 * ((l : ℝ) / 2 ^ nd) = 2 * l := by field_simp
      linarith
    have := Real.exp_le_exp.1 h2
    push_cast at this
    linarith
  have hHtop : ∀ j ≤ top, H j ≤ 2 * nd + 2 := by
    intro j hj
    refine Nat.floor_le_of_le ?_
    rw [div_le_iff₀ hlog0]
    push_cast
    linarith [hYl j hj]
  -- the cut set and its enumeration
  set C : Finset ℕ := insert top ((Finset.range top).filter
    (fun j => j = 0 ∨ H (j - 1) ≠ H j ∨ j ∈ R)) with hC
  have hCtop : top ∈ C := Finset.mem_insert_self _ _
  have hC0 : 0 ∈ C := by
    rcases Nat.eq_zero_or_pos top with h | h
    · rw [← h]; exact hCtop
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_range.2 h, Or.inl rfl⟩)
  have hCle : ∀ x ∈ C, x ≤ top := by
    intro x hx
    rcases Finset.mem_insert.1 hx with h | h
    · exact h.le
    · exact (Finset.mem_range.1 (Finset.mem_filter.1 h).1).le
  have hCmem : ∀ x ∈ C, x < top → x = 0 ∨ H (x - 1) ≠ H x ∨ x ∈ R := by
    intro x hx hxt
    rcases Finset.mem_insert.1 hx with h | h
    · omega
    · exact (Finset.mem_filter.1 h).2
  set K := C.card with hK
  have hK0 : 0 < K := Finset.card_pos.2 ⟨top, hCtop⟩
  set emb := C.orderEmbOfFin hK.symm with hemb
  set u : ℕ → ℕ := fun J => if h : J < K then emb ⟨J, h⟩ else top with hu
  have hu_mem : ∀ J < K, u J ∈ C := by
    intro J hJ; simp only [hu, dif_pos hJ]; exact C.orderEmbOfFin_mem hK.symm _
  have hu_strict : ∀ i j, i < j → j < K → u i < u j := by
    intro i j hij hj
    simp only [hu, dif_pos hj, dif_pos (hij.trans hj)]
    exact emb.strictMono (show (⟨i, hij.trans hj⟩ : Fin K) < ⟨j, hj⟩ from hij)
  have hu_surj : ∀ x ∈ C, ∃ i < K, u i = x := by
    intro x hx
    have : x ∈ Set.range emb := by rw [hemb, Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨⟨i, hi⟩, rfl⟩ := this
    exact ⟨i, hi, by simp only [hu, dif_pos hi]⟩
  have hu_le : ∀ J, u J ≤ top := by
    intro J
    by_cases hJ : J < K
    · exact hCle _ (hu_mem J hJ)
    · simp only [hu, dif_neg hJ]; exact le_rfl
  have hu_mono : Monotone u := by
    intro i j hij
    by_cases hj : j < K
    · rcases hij.eq_or_lt with h | h
      · rw [h]
      · exact (hu_strict i j h hj).le
    · simp only [hu, dif_neg hj]; exact hu_le i
  have hu0 : u 0 = 0 := by
    obtain ⟨i, hi, hie⟩ := hu_surj 0 hC0
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; exact hie
    · have := hu_strict 0 i h hi; omega
  have hgap : ∀ J, J + 1 < K → ∀ x ∈ C, ¬ (u J < x ∧ x < u (J + 1)) := by
    intro J hJ x hx ⟨h1, h2⟩
    obtain ⟨i, hi, rfl⟩ := hu_surj x hx
    rcases lt_trichotomy i J with h | h | h
    · exact absurd (hu_strict i J h (by omega)) (by omega)
    · subst h; omega
    · rcases Nat.lt_or_ge i (J + 1) with h' | h'
      · omega
      · rcases h'.eq_or_lt with h'' | h''
        · subst h''; omega
        · exact absurd (hu_strict (J + 1) i h'' hi) (by omega)
  set Nmax := K - 1 with hNmax
  set ep : ℕ → ℕ := fun J => min (H (u J) / 2) nd with hep
  -- the half-epoch is constant inside a piece
  have hconst : ∀ J < Nmax, ∀ j, u J ≤ j → j < u (J + 1) → H j = H (u J) := by
    intro J hJ j h1 h2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
    induction d with
    | zero => rfl
    | succ d ih =>
      have hlt : u J + d < u (J + 1) := by omega
      have h3 := ih (by omega) hlt
      have hnot : u J + (d + 1) ∉ C := fun hc => hgap J (by omega) _ hc ⟨by omega, h2⟩
      have hlt' : u J + (d + 1) < top := lt_of_lt_of_le h2 (hu_le _)
      have hc' : ¬ (u J + (d + 1) = 0 ∨ H (u J + (d + 1) - 1) ≠ H (u J + (d + 1)) ∨
          u J + (d + 1) ∈ R) := by
        intro hc
        exact hnot (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt', hc⟩))
      push_neg at hc'
      rw [← hc'.2.1, show u J + (d + 1) - 1 = u J + d by omega, h3]
  have hpiece : ∀ J < Nmax, u J < u (J + 1) := fun J hJ => hu_strict J (J + 1) (by omega) (by omega)
  -- the window of a piece
  have hwin : ∀ J < Nmax, ∀ j, u J ≤ j → j ≤ u (J + 1) →
      r₀ * 2 ^ ep J ≤ 2 * ellAt m (s j) ∧ ellAt m (s j) ≤ 2 * (r₀ * 2 ^ ep J) := by
    intro J hJ j h1 h2
    have hjt : j ≤ top := h2.trans (hu_le _)
    set h := H (u J) with hh
    set e := h / 2 with he
    have he1 : 2 * e ≤ h := Nat.mul_div_le h 2
    have he2 : h ≤ 2 * e + 1 := by omega
    have hYlo : (h : ℝ) * Real.log 2 ≤ Y j := by
      have := (hYH (u J) (hu_le J)).1
      have hmo : Y (u J) ≤ Y j := by simp only [hY]; linarith [hsm (u J) j h1 hjt]
      linarith
    have hYhi : Y j < ((h : ℝ) + 2) * Real.log 2 := by
      rcases h2.lt_or_eq with h3 | h3
      · have := (hYH j hjt).2
        rw [hconst J hJ j h1 h3] at this
        linarith
      · -- the closing node, one step after the last node of the piece
        have hpos := hpiece J hJ
        have hj1 : u J ≤ j - 1 := by omega
        have hj2 : j - 1 < u (J + 1) := by omega
        have h4 := (hYH (j - 1) (by omega)).2
        rw [hconst J hJ (j - 1) hj1 hj2] at h4
        have h5 := hstep (j - 1) (by omega)
        rw [show j - 1 + 1 = j by omega] at h5
        simp only [hY] at h4 ⊢
        linarith
    have hel : (2 : ℝ) ^ e ≤ Real.exp (Y j / 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
      refine Real.exp_le_exp.2 ?_
      have : (e : ℝ) * 2 ≤ h := by exact_mod_cast (show e * 2 ≤ h by omega)
      nlinarith
    have heu : Real.exp (Y j / 2) ≤ 4 * 2 ^ e := by
      rw [show (4 : ℝ) * 2 ^ e = 2 ^ (e + 2) by ring, ← Real.rpow_natCast,
        Real.rpow_def_of_pos (by norm_num)]
      refine Real.exp_le_exp.2 ?_
      have : (h : ℝ) ≤ 2 * e + 1 := by exact_mod_cast he2
      push_cast
      nlinarith
    have hℓj : ellAt m (s j) = r₀ * Real.exp (Y j / 2) / 2 := by
      rw [← hYexp]; field_simp
    have hℓl : ellAt m (s j) ≤ l := by
      refine le_trans ?_ hl
      unfold ellAt
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hsm j top hjt le_rfl]))
        hm.le
    have hrl : r₀ * 2 ^ nd = l := by rw [hr₀]; field_simp
    by_cases hen : e ≤ nd
    · have hep' : ep J = e := min_eq_left hen
      rw [hep', hℓj]
      constructor
      · nlinarith
      · nlinarith
    · have hep' : ep J = nd := min_eq_right (by omega)
      rw [hep', hrl]
      constructor
      · have h3 : (2 : ℝ) ^ (nd + 1) ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [hℓj]
        have : (l : ℝ) = r₀ * 2 ^ nd := hrl.symm
        rw [this, pow_succ] at *
        nlinarith
      · have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
        linarith
  -- the time length of a piece
  have hlen : ∀ J < Nmax, s (u (J + 1)) - s (u J) ≤ 2 * Real.log 2 := by
    intro J hJ
    have hpos := hpiece J hJ
    set j := u (J + 1)
    have hj1 : u J ≤ j - 1 := by omega
    have hj2 : j - 1 < j := by omega
    have h4 := (hYH (j - 1) (by have := hu_le (J + 1); omega)).2
    rw [hconst J hJ (j - 1) hj1 hj2] at h4
    have h5 := hstep (j - 1) (by have := hu_le (J + 1); omega)
    rw [show j - 1 + 1 = j by omega] at h5
    have h6 := (hYH (u J) (hu_le J)).1
    simp only [hY] at h4 h6
    linarith
  -- the injectivity of the half-epoch on the change points
  have hHinj : ∀ x ∈ (Finset.range top).filter (fun x => x = 0 ∨ H (x - 1) ≠ H x),
      ∀ y ∈ (Finset.range top).filter (fun x => x = 0 ∨ H (x - 1) ≠ H x), x < y → H x < H y := by
    intro x hx y hy hxy
    obtain ⟨hyt, hy'⟩ := Finset.mem_filter.1 hy
    have hyt' := Finset.mem_range.1 hyt
    rcases hy' with h0 | hne
    · omega
    · have h1 := hHmono x (y - 1) (by omega) (by omega)
      have h2 := hHmono (y - 1) y (by omega) hyt'.le
      omega
  have hinjOn : Set.InjOn H ((Finset.range top).filter (fun x => x = 0 ∨ H (x - 1) ≠ H x) :
      Set ℕ) := by
    intro x hx y hy hxy
    rcases lt_trichotomy x y with h | h | h
    · exact absurd hxy (hHinj x hx y hy h).ne
    · exact h
    · exact absurd hxy.symm (hHinj y hy x hx h).ne
  refine ⟨u, ep, fun k => (C.filter (· < k)).card, Nmax, hu0, hu_mono, hu_le, ?_, ?_, ?_, ?_⟩
  · intro J hJ
    refine ⟨hpiece J hJ, min_le_right _ _, hlen J hJ, fun j hj h => ?_, hwin J hJ⟩
    have hjt : j < top := lt_of_lt_of_le h.2 (hu_le _)
    exact hgap J (by omega) j (Finset.mem_insert_of_mem (Finset.mem_filter.2
      ⟨Finset.mem_range.2 hjt, Or.inr (Or.inr hj)⟩)) h
  · -- the pieces of one epoch
    intro e
    set T1 := ((Finset.range top).filter (fun x => x = 0 ∨ H (x - 1) ≠ H x)).filter
      (fun x => min (H x / 2) nd = e) with hT1
    set T2 := R.filter (fun x => x < top ∧ min (H x / 2) nd = e) with hT2
    have hband : ∀ x ≤ top, min (H x / 2) nd = e → 2 * e ≤ H x ∧ H x ≤ 2 * e + 2 := by
      intro x hx hmin
      have := hHtop x hx
      rcases le_total (H x / 2) nd with h | h
      · rw [min_eq_left h] at hmin; omega
      · rw [min_eq_right h] at hmin; omega
    have hsub : ((Finset.range Nmax).filter (fun J => ep J = e)).image u ⊆ T1 ∪ T2 := by
      intro x hx
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨hJr, hJe⟩ := Finset.mem_filter.1 hJ
      have hJN := Finset.mem_range.1 hJr
      have hlt : u J < top := lt_of_lt_of_le (hpiece J hJN) (hu_le _)
      rcases hCmem (u J) (hu_mem J (by omega)) hlt with h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_filter.2
          ⟨Finset.mem_range.2 hlt, Or.inl h⟩, hJe⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_filter.2
          ⟨Finset.mem_range.2 hlt, Or.inr h⟩, hJe⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h, hlt, hJe⟩)
    have hcard1 : ((Finset.range Nmax).filter (fun J => ep J = e)).card ≤ (T1 ∪ T2).card := by
      rw [← Finset.card_image_of_injOn (f := u) (fun i hi j hj h => by
        have hi' := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
        have hj' := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
        rcases lt_trichotomy i j with c | c | c
        · exact absurd h (hu_strict i j c (by omega)).ne
        · exact c
        · exact absurd h.symm (hu_strict j i c (by omega)).ne)]
      exact Finset.card_le_card hsub
    have hT1c : T1.card ≤ 3 := by
      calc T1.card ≤ (Finset.Icc (2 * e) (2 * e + 2)).card := by
            refine Finset.card_le_card_of_injOn H (fun x hx => ?_) (fun x hx y hy h => ?_)
            · obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
              have hxt := (Finset.mem_range.1 (Finset.mem_filter.1 hx1).1).le
              exact Finset.mem_coe.2 (Finset.mem_Icc.2 (hband x hxt hx2))
            · exact hinjOn (Finset.mem_coe.2 (Finset.mem_filter.1 hx).1)
                (Finset.mem_coe.2 (Finset.mem_filter.1 hy).1) h
        _ = 3 := by rw [Nat.card_Icc]; omega
    have hT2c : T2.card ≤ ⌊3 * Real.log 2 / d₀⌋₊ + 1 := by
      refine stoppedSteps_card_spaced T2 s hd₀ (a := s 0 - κ + 2 * e * Real.log 2)
        (fun x hx y hy hxy => hR x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 hxy)
        fun x hx => ?_
      obtain ⟨-, hxt, hxe⟩ := Finset.mem_filter.1 hx
      obtain ⟨b1, b2⟩ := hband x hxt.le hxe
      obtain ⟨y1, y2⟩ := hYH x hxt.le
      have c1 : (2 * e : ℝ) ≤ H x := by exact_mod_cast b1
      have c2 : (H x : ℝ) ≤ 2 * e + 2 := by exact_mod_cast b2
      simp only [hY] at y1 y2
      constructor <;> nlinarith
    calc ((Finset.range Nmax).filter (fun J => ep J = e)).card ≤ (T1 ∪ T2).card := hcard1
      _ ≤ T1.card + T2.card := Finset.card_union_le _ _
      _ ≤ 3 + (⌊3 * Real.log 2 / d₀⌋₊ + 1) := Nat.add_le_add hT1c hT2c
      _ = 4 + ⌊3 * Real.log 2 / d₀⌋₊ := by ring
  · -- the number of pieces
    set T1 := (Finset.range top).filter (fun x => x = 0 ∨ H (x - 1) ≠ H x) with hT1
    set T2 := R.filter (fun x => x < top) with hT2
    have hCsub : C ⊆ insert top (T1 ∪ T2) := by
      intro x hx
      rcases Finset.mem_insert.1 hx with h | h
      · rw [h]; exact Finset.mem_insert_self _ _
      · obtain ⟨hxr, hx'⟩ := Finset.mem_filter.1 h
        refine Finset.mem_insert_of_mem ?_
        rcases hx' with h0 | h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hxr, Or.inl h0⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hxr, Or.inr h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h2, Finset.mem_range.1 hxr⟩)
    have hT1c : T1.card ≤ H top + 1 := by
      calc T1.card ≤ (Finset.range (H top + 1)).card := by
            refine Finset.card_le_card_of_injOn H (fun x hx => ?_) hinjOn
            have hxt := (Finset.mem_range.1 (Finset.mem_filter.1 hx).1).le
            exact Finset.mem_coe.2
              (Finset.mem_range.2 (Nat.lt_succ_of_le (hHmono x top hxt le_rfl)))
        _ = H top + 1 := Finset.card_range _
    have hHt : (H top : ℝ) ≤ p / Real.log 2 + 2 := by
      have h1 := (hYH top le_rfl).1
      simp only [hY] at h1
      have h2 : (H top : ℝ) * Real.log 2 ≤ (p / Real.log 2 + 2) * Real.log 2 := by
        rw [add_mul, div_mul_cancel₀ _ hlog0.ne']; linarith
      exact le_of_mul_le_mul_right h2 hlog0
    have hT2c : T2.card ≤ ⌊(s top - s 0) / d₀⌋₊ + 1 := by
      refine stoppedSteps_card_spaced T2 s hd₀ (a := s 0)
        (fun x hx y hy hxy => hR x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 hxy)
        fun x hx => ?_
      have hxt := (Finset.mem_filter.1 hx).2
      exact ⟨hsm 0 x (Nat.zero_le _) hxt.le, by linarith [hsm x top hxt.le le_rfl]⟩
    have hCc : K ≤ 1 + (T1.card + T2.card) :=
      (Finset.card_le_card hCsub).trans ((Finset.card_insert_le _ _).trans
        (by have := Finset.card_union_le T1 T2; omega))
    have hfl : (⌊(s top - s 0) / d₀⌋₊ : ℝ) ≤ p / d₀ :=
      (Nat.floor_le (div_nonneg (by linarith [hsm 0 top (Nat.zero_le _) le_rfl]) hd₀.le)).trans
        (div_le_div_of_nonneg_right hp hd₀.le)
    have h1 : (Nmax : ℝ) ≤ (H top : ℝ) + 1 + (⌊(s top - s 0) / d₀⌋₊ + 1) := by
      have : Nmax ≤ H top + 1 + (⌊(s top - s 0) / d₀⌋₊ + 1) := by omega
      exact_mod_cast this
    have h2 : p / Real.log 2 ≤ 2 * p := by
      rw [div_le_iff₀ hlog0]; nlinarith
    have h3 : p / d₀ = 1 / d₀ * p := by ring
    nlinarith
  · intro k hk
    set Nk := (C.filter (· < k)).card with hNk
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hsub : C.filter (· < k) ⊆ C.erase top := by
        intro x hx
        obtain ⟨hxC, hxk⟩ := Finset.mem_filter.1 hx
        exact Finset.mem_erase.2 ⟨by omega, hxC⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hCtop] at this
      exact this
    · by_contra hc
      push_neg at hc
      have hNK : Nk < K := by
        have hsub : C.filter (· < k) ⊆ C.erase top := by
          intro x hx
          obtain ⟨hxC, hxk⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_erase.2 ⟨by omega, hxC⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hCtop] at this
        omega
      have hsub : (Finset.range (Nk + 1)).image u ⊆ C.filter (· < k) := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        have hi' := Finset.mem_range.1 hi
        exact Finset.mem_filter.2 ⟨hu_mem i (by omega),
          lt_of_le_of_lt (hu_mono (Nat.lt_succ_iff.1 hi')) hc⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn (fun i hi j hj h => by
        have hi' := Finset.mem_range.1 hi
        have hj' := Finset.mem_range.1 hj
        rcases lt_trichotomy i j with c | c | c
        · exact absurd h (hu_strict i j c (by omega)).ne
        · exact c
        · exact absurd h.symm (hu_strict j i c (by omega)).ne), Finset.card_range] at this
      omega
    · intro J hJ
      change J < (C.filter (· < k)).card at hJ
      by_contra hc
      push_neg at hc
      have hsub : C.filter (· < k) ⊆ (Finset.range J).image u := by
        intro x hx
        obtain ⟨hxC, hxk⟩ := Finset.mem_filter.1 hx
        obtain ⟨i, hi, rfl⟩ := hu_surj x hxC
        refine Finset.mem_image.2 ⟨i, Finset.mem_range.2 ?_, rfl⟩
        by_contra hij
        push_neg at hij
        have := hu_mono hij
        omega
      have := (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [Finset.card_range] at this
      omega
    · intro j hj hjk
      have hjC : j ∈ C := by
        rcases (hjk.trans hk).lt_or_eq with h | h
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.2
            ⟨Finset.mem_range.2 h, Or.inr (Or.inr hj)⟩)
        · rw [h]; exact hCtop
      obtain ⟨i, hi, rfl⟩ := hu_surj j hjC
      refine ⟨i, ?_, rfl⟩
      have hsub : (Finset.range i).image u ⊆ C.filter (· < k) := by
        intro x hx
        obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hx
        have hi'' := Finset.mem_range.1 hi'
        exact Finset.mem_filter.2 ⟨hu_mem i' (by omega),
          lt_of_lt_of_le (hu_strict i' i hi'' hi) hjk⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn (fun a ha b hb h => by
        have ha' := Finset.mem_range.1 ha
        have hb' := Finset.mem_range.1 hb
        rcases lt_trichotomy a b with c | c | c
        · exact absurd h (hu_strict a b c (by omega)).ne
        · exact c
        · exact absurd h.symm (hu_strict b a c (by omega)).ne), Finset.card_range] at this
      exact this

end Schedule

/-! ### Grid facts and the moment event -/

section Events

open scoped ENNReal

variable {ι : Type} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The node times `gridTime g` increase. -/
theorem stoppedSteps_time_mono (g : GridNodes n) : Monotone (gridTime g) := fun _ _ h =>
  g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n h))

/-- One step of the node times, `s_k < s_{k+1} ≤ s_k + δ_g` for `k < n`. -/
theorem stoppedSteps_time_step (g : GridNodes n) {k : ℕ} (hk : k < n) :
    gridTime g k < gridTime g (k + 1) ∧ gridTime g (k + 1) - gridTime g k ≤ g.mesh := by
  have e1 : gridTime g k = g.time (Fin.castSucc ⟨k, hk⟩) := by
    unfold gridTime; congr 1; ext; simp [min_eq_left hk.le]
  have e2 : gridTime g (k + 1) = g.time (Fin.succ ⟨k, hk⟩) := by
    unfold gridTime; congr 1; ext; simp [min_eq_left (Nat.succ_le_of_lt hk)]
  rw [e1, e2]
  refine ⟨g.strictMono Fin.castSucc_lt_succ, ?_⟩
  exact le_ciSup (f := fun k : Fin n => g.time k.succ - g.time k.castSucc)
    (Set.finite_range _).bddAbove ⟨k, hk⟩

/-- The box indicator is measurable. -/
theorem stoppedSteps_box_meas (x : ℝ) : Measurable (boxInd (ι := ι) x) := by
  unfold boxInd
  refine Measurable.ite ?_ measurable_const measurable_const
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun y =>
    measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const

/-- The box indicator takes the values `0, 1` and is even. -/
theorem stoppedSteps_box_val (x : ℝ) (w : ι → ℝ) :
    (boxInd x w = 0 ∨ boxInd x w = 1) ∧ boxInd x (-w) = boxInd x w := by
  unfold boxInd
  refine ⟨by split_ifs <;> simp, ?_⟩
  simp only [Pi.neg_apply, abs_neg]

/-- The box indicator as a multiplier for the conditional maxima. -/
theorem stoppedSteps_box_prod (x : ℝ) (j : ℕ) :
    Measurable[MeasurableSpace.comap Prod.fst (gridPast (ι := ι) (n := n) (Ωs := Ωs) j) ⊔
      MeasurableSpace.comap Prod.snd inferInstance]
      (Function.uncurry fun (_ : GridSpace ι n Ωs) (w : ι → ℝ) => boxInd x w) :=
  (stoppedSteps_box_meas x).comp (measurable_iff_comap_le.2 le_sup_right)

omit [Fintype ι] in
/-- The draw of a step before node `k` is measurable for the past at `k`. -/
theorem stoppedSteps_draw_meas {j k : ℕ} (hjk : j < k) :
    Measurable[gridPast k] fun ω : GridSpace ι n Ωs => drawAt ω j :=
  stoppedSteps_measurable_drawAt hjk

/-- Polynomials lose against Gaussian-type exponentials: `aN^b e^{−cN} ≤ 1` for large `N`. -/
theorem stoppedSteps_poly_exp (a b c : ℝ) (hc : 0 < c) :
    ∃ N0 : ℝ, 0 ≤ N0 ∧ ∀ N ≥ N0, a * N ^ b * Real.exp (-c * N) ≤ 1 := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero b c hc
  have hpos : (0 : ℝ) < 1 / (|a| + 1) := by positivity
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds hpos))
  refine ⟨max N1 0, le_max_right _ _, fun N hN => ?_⟩
  have h1 := hN1 N ((le_max_left _ _).trans hN)
  have h0 : 0 ≤ N ^ b * Real.exp (-c * N) :=
    mul_nonneg (Real.rpow_nonneg ((le_max_right _ _).trans hN) _) (Real.exp_pos _).le
  have h2 : a * (N ^ b * Real.exp (-c * N)) ≤ |a| * (1 / (|a| + 1)) :=
    (le_abs_self a |>.trans le_rfl) |> fun ha =>
      (mul_le_mul_of_nonneg_right ha h0).trans (mul_le_mul_of_nonneg_left h1.le (abs_nonneg a))
  have h3 : |a| * (1 / (|a| + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]; linarith
  rw [mul_assoc]; linarith

/-- Markov's inequality on an event: `P(A ∩ {λ ≤ Y}) ≤ e^{−λ}∫_A e^Y`. -/
theorem stoppedSteps_markov {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    (A : Set Ω) (Y : Ω → ℝ) (hY : Measurable Y) (lam : ℝ) :
    μ (A ∩ {ω | lam ≤ Y ω}) ≤ ENNReal.ofReal (Real.exp (-lam)) *
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (Y ω)) ∂μ := by
  have hf : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (Y ω))) (μ.restrict A) :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hY)).aemeasurable
  have h1 := mul_meas_ge_le_lintegral₀ hf (ENNReal.ofReal (Real.exp lam))
  have h2 : μ (A ∩ {ω | lam ≤ Y ω}) ≤
      μ.restrict A {ω | ENNReal.ofReal (Real.exp lam) ≤ ENNReal.ofReal (Real.exp (Y ω))} := by
    refine le_trans (measure_mono ?_) (Measure.le_restrict_apply A
      {ω | ENNReal.ofReal (Real.exp lam) ≤ ENNReal.ofReal (Real.exp (Y ω))})
    intro ω hω
    exact ⟨ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hω.2), hω.1⟩
  have h3 : ENNReal.ofReal (Real.exp (-lam)) * ENNReal.ofReal (Real.exp lam) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  calc μ (A ∩ {ω | lam ≤ Y ω})
      = ENNReal.ofReal (Real.exp (-lam)) * (ENNReal.ofReal (Real.exp lam) *
          μ (A ∩ {ω | lam ≤ Y ω})) := by rw [← mul_assoc, h3, one_mul]
    _ ≤ _ := by gcongr; exact (mul_le_mul_right h2 _).trans h1

/-- The moment event of the tests: for node blocks `u_0 ≤ u_1 ≤ ⋯` after `k₀`, nonnegative
`Z_{J,i}` measurable for the past at `k₀ + u_{J+1}` with conditional Gaussian tails given the
past at `k₀ + u_J`, and for each `x` of a finite set weights with `∑_{i ∈ S_J(x)} w_{J,i} ≤ 1`:
`P(A ∩ {∃ x, λ ≤ ∑_{J<N}∑_{i ∈ S_J(x)} w_{J,i}Z_{J,i}²/8}) ≤ |X|e^{−λ}(1 + 4e²)^N P(A)`. -/
theorem stoppedSteps_momentEvent (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k₀ : ℕ) (u : ℕ → ℕ) (hu : Monotone u) (N : ℕ) {X κ : Type*} (Xs : Finset X)
    (S : ℕ → X → Finset κ) (w : ℕ → κ → ℝ) (hw : ∀ J i, 0 ≤ w J i)
    (hw1 : ∀ J < N, ∀ x ∈ Xs, ∑ i ∈ S J x, w J i ≤ 1)
    (Z : ℕ → κ → GridSpace ι n Ωs → ℝ) (hZ0 : ∀ J i ω, 0 ≤ Z J i ω)
    (hZm : ∀ J i, Measurable[gridPast (k₀ + u (J + 1))] (Z J i))
    (htail : ∀ J < N, ∀ x ∈ Xs, ∀ i ∈ S J x, ∀ B, MeasurableSet[gridPast (k₀ + u J)] B →
      ∀ t : ℝ, 0 ≤ t → gridMeasure P (B ∩ {ω | t ≤ Z J i ω}) ≤
        ENNReal.ofReal (2 * Real.exp (-t ^ 2 / 2)) * gridMeasure P B)
    (A : Set (GridSpace ι n Ωs)) (hA : MeasurableSet[gridPast (k₀ + u 0)] A) (lam : ℝ) :
    gridMeasure P (A ∩ {ω | ∃ x ∈ Xs, lam ≤ ∑ J ∈ Finset.range N, ∑ i ∈ S J x,
        w J i * (Z J i ω ^ 2 / 8)}) ≤
      ENNReal.ofReal (Xs.card * Real.exp (-lam) * (1 + 4 * Real.exp 2) ^ N) * gridMeasure P A := by
  have hZf : ∀ J i, Measurable (Z J i) := fun J i => (hZm J i).mono (gridPast_le _) le_rfl
  have hone : ∀ x ∈ Xs, gridMeasure P (A ∩ {ω | lam ≤ ∑ J ∈ Finset.range N, ∑ i ∈ S J x,
      w J i * (Z J i ω ^ 2 / 8)}) ≤
      ENNReal.ofReal (Real.exp (-lam) * (1 + 4 * Real.exp 2) ^ N) * gridMeasure P A := by
    intro x hx
    have hYm : ∀ J, Measurable[gridPast (k₀ + u (J + 1))] fun ω =>
        ∑ i ∈ S J x, w J i * (Z J i ω ^ 2 / 8) := fun J =>
      Finset.measurable_sum _ fun i _ => ((hZm J i).pow_const 2).div_const 8 |>.const_mul _
    have hchain := stoppedSteps_chain P (fun J => k₀ + u J) (fun a b h => Nat.add_le_add_left
      (hu h) k₀) N (fun J ω => ∑ i ∈ S J x, w J i * (Z J i ω ^ 2 / 8)) hYm
      (c := ENNReal.ofReal (1 + 4 * Real.exp 2)) (fun J hJ B hB =>
        stoppedSteps_blockMoment (S J x) (w J) (hw J) (hw1 J hJ x hx) (Z J) (hZf J) (hZ0 J)
          (fun i hi t ht => htail J hJ x hx i hi B hB t ht)) A hA
    have hYf : Measurable fun ω => ∑ J ∈ Finset.range N, ∑ i ∈ S J x,
        w J i * (Z J i ω ^ 2 / 8) :=
      Finset.measurable_sum _ fun J _ => (hYm J).mono (gridPast_le _) le_rfl
    refine (stoppedSteps_markov A _ hYf lam).trans ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc,
      ENNReal.ofReal_pow (by positivity)]
    gcongr
  have hU : A ∩ {ω | ∃ x ∈ Xs, lam ≤ ∑ J ∈ Finset.range N, ∑ i ∈ S J x,
      w J i * (Z J i ω ^ 2 / 8)} ⊆ ⋃ x ∈ Xs, (A ∩ {ω | lam ≤ ∑ J ∈ Finset.range N,
        ∑ i ∈ S J x, w J i * (Z J i ω ^ 2 / 8)}) := by
    rintro ω ⟨hA, x, hx, h⟩
    exact Set.mem_biUnion hx ⟨hA, h⟩
  calc _ ≤ _ := measure_mono hU
    _ ≤ ∑ x ∈ Xs, gridMeasure P (A ∩ {ω | lam ≤ ∑ J ∈ Finset.range N, ∑ i ∈ S J x,
        w J i * (Z J i ω ^ 2 / 8)}) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _x ∈ Xs, ENNReal.ofReal (Real.exp (-lam) * (1 + 4 * Real.exp 2) ^ N) *
        gridMeasure P A := Finset.sum_le_sum hone
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_assoc (Xs.card : ℝ),
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- A real bound on an event transfers to the measure: from `P.real(A ∩ E) ≤ c P.real(A)`. -/
theorem stoppedSteps_ofReal {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (A E : Set Ω) {c : ℝ} (h : μ.real (A ∩ E) ≤ c * μ.real A) :
    μ (A ∩ E) ≤ ENNReal.ofReal c * μ A := by
  rcases le_or_gt 0 c with hc | hc
  · rw [← ofReal_measureReal (μ := μ) (s := A ∩ E), ← ofReal_measureReal (μ := μ) (s := A),
      ← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal h
  · have h0 : μ.real (A ∩ E) = 0 := le_antisymm (h.trans (mul_nonpos_of_nonpos_of_nonneg hc.le
      measureReal_nonneg)) measureReal_nonneg
    rw [measureReal_eq_zero_iff] at h0
    rw [h0]; exact zero_le

end Events

/-! ### Conditional tails of the tests -/

section Tails

open scoped ENNReal

variable {ι : Type} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- A windowed sum over grid indices `a ≤ i < k₀ + k` is the sum over the window
`k₀ + lo ≤ i < k₀ + k`, reindexed from `lo`. -/
theorem stoppedSteps_window_sum {M : Type*} [AddCommMonoid M] (G : ℕ → M) (k₀ lo hi k a : ℕ)
    (ha : a ≤ k₀ + lo) (hk : lo ≤ k) (hkh : k ≤ hi) :
    ∑ i ∈ Finset.Ico a (k₀ + k), (if k₀ + lo ≤ i ∧ i < k₀ + hi then G i else 0) =
      ∑ j ∈ Finset.Ico lo k, G (k₀ + j) := by
  rw [← Finset.sum_Ico_consecutive _ ha (by omega : k₀ + lo ≤ k₀ + k)]
  have h1 : ∑ i ∈ Finset.Ico a (k₀ + lo),
      (if k₀ + lo ≤ i ∧ i < k₀ + hi then G i else 0) = 0 :=
    Finset.sum_eq_zero fun i hi' => by rw [Finset.mem_Ico] at hi'; rw [if_neg (by omega)]
  rw [h1, zero_add, show k₀ + lo = lo + k₀ by ring, show k₀ + k = k + k₀ by ring,
    ← Finset.sum_Ico_add']
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Ico] at hj
  rw [if_pos (by omega), add_comm]

/-- Minkowski's inequality for finite sums: `√∑(x + y)² ≤ √∑x² + √∑y²`. -/
theorem stoppedSteps_minkowski {κ : Type*} (s : Finset κ) (x y : κ → ℝ) :
    Real.sqrt (∑ i ∈ s, (x i + y i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, x i ^ 2) + Real.sqrt (∑ i ∈ s, y i ^ 2) := by
  have hx := Finset.sum_nonneg fun i (_ : i ∈ s) => sq_nonneg (x i)
  have hy := Finset.sum_nonneg fun i (_ : i ∈ s) => sq_nonneg (y i)
  rw [Real.sqrt_le_left (by positivity)]
  have hcs : ∑ i ∈ s, x i * y i ≤ Real.sqrt (∑ i ∈ s, x i ^ 2) * Real.sqrt (∑ i ∈ s, y i ^ 2) := by
    rw [← Real.sqrt_mul hx]
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.sum_mul_sq_le_sq_mul_sq s x y
  have e : ∑ i ∈ s, (x i + y i) ^ 2 = (∑ i ∈ s, x i ^ 2) + 2 * (∑ i ∈ s, x i * y i) +
      ∑ i ∈ s, y i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  linarith

private theorem stoppedSteps_gm_prob (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] :
    IsProbabilityMeasure (gridMeasure (ι := ι) P) := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  unfold gridMeasure; infer_instance

/-- The conditional Gaussian tail of the running maximum of a scalar test over a block
`lo ≤ k ≤ hi` with bracket at most `1`. -/
theorem stoppedSteps_unitTail (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (x : ℝ) (lo hi : ℕ) (hlh : lo ≤ hi)
    (a : ℕ → GridSpace ι n Ωs → ι → ℝ) (ha : ∀ j y, Measurable[gridPast j] fun ω => a j ω y)
    (hcap : ∀ ω, ∑ j ∈ Finset.Ico lo hi, g.stepVarN γ j * ∑ y, a j ω y ^ 2 ≤ 1)
    (B : Set (GridSpace ι n Ωs)) (hB : MeasurableSet[gridPast lo] B) (t : ℝ) (ht : 0 ≤ t) :
    gridMeasure P (B ∩ {ω | t ≤ (Finset.Icc lo hi).sup' ⟨lo, Finset.mem_Icc.2 ⟨le_rfl, hlh⟩⟩
      fun k => |∑ j ∈ Finset.Ico lo k, boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) *
        ∑ y, a j ω y * drawAt ω j y|}) ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / 2)) * gridMeasure P B := by
  have := stoppedSteps_gm_prob (ι := ι) P
  set u : ℕ → ℕ := fun i => if i = 0 then lo else hi with hu
  have hum : Monotone u := by
    intro i j hij
    simp only [hu]
    split_ifs <;> omega
  have h := grid_condUnitMax ι n Ωs P g γ x 1 t 1 u a B hγ one_pos ht hum ha
    (fun i hi ω => by
      obtain rfl : i = 0 := by omega
      simpa [hu] using hcap ω) (by simpa [hu] using hB)
  refine (measure_mono ?_).trans ((stoppedSteps_ofReal B _ h).trans_eq ?_)
  · rintro ω ⟨hωB, hω⟩
    refine ⟨hωB, 0, one_pos, ?_⟩
    obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup' ⟨lo, Finset.mem_Icc.2 ⟨le_rfl, hlh⟩⟩
      (fun k => |∑ j ∈ Finset.Ico lo k, boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) *
        ∑ y, a j ω y * drawAt ω j y|)
    rw [Finset.mem_Icc] at hk
    refine ⟨k, by simpa [hu] using hk.1, by simpa [hu] using hk.2, ?_⟩
    simp only [Set.mem_setOf_eq, hkeq] at hω
    simpa [hu] using hω
  · norm_num

/-- The conditional Gaussian tail of the running maximum of a vector test over a block
`lo ≤ k ≤ hi`, with coefficients vanishing before `lo` and bracket at most `1`. -/
theorem stoppedSteps_vecTail (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (x : ℝ) (lo hi : ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ n)
    {κ : Type} [Fintype κ] (b : ℕ → ι → GridSpace ι n Ωs → κ → ℝ)
    (hb : ∀ j y c, Measurable[gridPast j] fun ω => b j y ω c)
    (hb0 : ∀ j < lo, ∀ y ω c, b j y ω c = 0)
    (hcap : ∀ ω, ∑ j ∈ Finset.range n, g.stepVarN γ j * ∑ y, ∑ c, b j y ω c ^ 2 ≤ 1)
    (B : Set (GridSpace ι n Ωs)) (hB : MeasurableSet[gridPast lo] B) (t : ℝ) (ht : 0 ≤ t) :
    gridMeasure P (B ∩ {ω | t ≤ (Finset.Icc lo hi).sup' ⟨lo, Finset.mem_Icc.2 ⟨le_rfl, hlh⟩⟩
      fun k => Real.sqrt (∑ c, (∑ j ∈ Finset.range k, boxInd x (drawAt ω j) *
        Real.sqrt (g.stepVarN γ j) * ∑ y, drawAt ω j y * b j y ω c) ^ 2)}) ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / 2)) * gridMeasure P B := by
  set m := Fintype.card κ
  set e := Fintype.equivFin κ
  set b' : ℕ → ι → GridSpace ι n Ωs → EuclideanSpace ℝ (Fin m) :=
    fun j y ω => WithLp.toLp 2 (fun i => b j y ω (e.symm i)) with hb'
  have hnorm : ∀ F : κ → ℝ, ‖(WithLp.toLp 2 (fun i => F (e.symm i)) : EuclideanSpace ℝ (Fin m))‖
      = Real.sqrt (∑ c, F c ^ 2) := by
    intro F
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    congr 1
    exact e.symm.sum_comp (fun c => F c ^ 2)
  have hb'm : ∀ j y, Measurable[gridPast j] (b' j y) := by
    intro j y
    have : ∀ i, Measurable[gridPast j] fun ω => b j y ω (e.symm i) := fun i => hb j y _
    fun_prop
  have hcap' : ∀ ω, ∑ j ∈ Finset.range n, g.stepVarN γ j * ∑ y, ‖b' j y ω‖ ^ 2 ≤ 1 ^ 2 := by
    intro ω
    simp only [hb', hnorm, one_pow]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) (hcap ω)
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    exact Real.sq_sqrt (Finset.sum_nonneg fun c _ => sq_nonneg _)
  have h := stoppedSteps_coshCond P g hγ b' hb'm (fun _ _ w => boxInd x w)
    (stoppedSteps_box_prod x) (fun _ _ w => (stoppedSteps_box_val x w).1)
    (fun _ _ w => (stoppedSteps_box_val x w).2) one_pos ht hcap' lo (hlh.trans hhi)
    (fun j hj y ω => by simp only [hb']; ext i; simp [hb0 j hj]) B hB
  refine (measure_mono ?_).trans (h.trans_eq (by norm_num))
  rintro ω ⟨hωB, hω⟩
  refine ⟨hωB, ?_⟩
  obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup' ⟨lo, Finset.mem_Icc.2 ⟨le_rfl, hlh⟩⟩
    (fun k => Real.sqrt (∑ c, (∑ j ∈ Finset.range k, boxInd x (drawAt ω j) *
        Real.sqrt (g.stepVarN γ j) * ∑ y, drawAt ω j y * b j y ω c) ^ 2))
  rw [Finset.mem_Icc] at hk
  simp only [Set.mem_setOf_eq, hkeq] at hω
  refine ⟨k, hk.2.trans hhi, le_of_le_of_eq hω ?_⟩
  have hsum : (∑ j ∈ Finset.range k, (boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j)) •
      ∑ y, drawAt ω j y • b' j y ω) = WithLp.toLp 2 (fun i => ∑ j ∈ Finset.range k,
        boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) *
          ∑ y, drawAt ω j y * b j y ω (e.symm i)) := by
    ext i; simp [hb', Finset.sum_apply, Finset.mul_sum]
  rw [hsum, hnorm (fun c => ∑ j ∈ Finset.range k, boxInd x (drawAt ω j) *
    Real.sqrt (g.stepVarN γ j) * ∑ y, drawAt ω j y * b j y ω c)]

/-- The conditional tail of the running maximum of a symmetric matrix test over a block
`lo ≤ k ≤ hi`, with coefficients vanishing before `lo` and real bracket at most `σ²`:
the quadratic form exceeds `r‖w‖²` with conditional probability at most `2|d|e^{−r²/(2σ²)}`. -/
theorem stoppedSteps_matTail (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (x : ℝ) {d : Type} [Fintype d] [DecidableEq d]
    (lo hi : ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ n) (Mb : ℕ → ι → GridSpace ι n Ωs → Matrix d d ℝ)
    (hMm : ∀ j y a b, Measurable[gridPast j] fun ω => Mb j y ω a b)
    (hMs : ∀ j y ω, (Mb j y ω)ᵀ = Mb j y ω) (hM0 : ∀ j < lo, ∀ y ω, Mb j y ω = 0)
    {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r)
    (hcap : ∀ ω (w : d → ℝ), ∑ j ∈ Finset.range n, g.stepVarN γ j *
      ∑ y, ∑ p, (Mb j y ω *ᵥ w) p ^ 2 ≤ σ ^ 2 * ∑ p, w p ^ 2)
    (B : Set (GridSpace ι n Ωs)) (hB : MeasurableSet[gridPast lo] B) :
    gridMeasure P (B ∩ {ω | ∃ k, lo ≤ k ∧ k ≤ hi ∧ ∃ w : d → ℝ, r * ∑ p, w p ^ 2 <
      |w ⬝ᵥ ((∑ j ∈ Finset.range k, (boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j)) •
        ∑ y, drawAt ω j y • Mb j y ω) *ᵥ w)|}) ≤
      ENNReal.ofReal (2 * (Fintype.card d * Real.exp (-r ^ 2 / (2 * σ ^ 2)))) *
        gridMeasure P B := by
  have hv0 : ∀ j, 0 ≤ g.stepVarN γ j := fun j => by
    unfold GridNodes.stepVarN
    split_ifs with h
    · unfold GridNodes.stepVar remVar
      have h1 : g.time (Fin.castSucc ⟨j, h⟩) ≤ g.time (Fin.succ ⟨j, h⟩) :=
        g.strictMono.monotone Fin.castSucc_lt_succ.le
      have h2 := Real.exp_le_exp.2 (neg_le_neg h1)
      nlinarith
    · exact le_rfl
  set X : ℕ → GridSpace ι n Ωs → Matrix d d ℝ := fun k ω => ∑ j ∈ Finset.range k,
    (boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j)) • ∑ y, drawAt ω j y • Mb j y ω with hX
  -- the two signs
  have hsign : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → gridMeasure P (B ∩ {ω | ∃ k ≤ n, ∃ u : d → ℂ,
      ∑ p, ‖u p‖ ^ 2 = 1 ∧ r ≤ (star u ⬝ᵥ ((∑ j ∈ Finset.range k,
        ((boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω j y : ℝ) : ℂ) • (ε • Mb j y ω).map (fun t : ℝ => (t : ℂ))) *ᵥ u)).re}) ≤
      ENNReal.ofReal (Fintype.card d * Real.exp (-r ^ 2 / (2 * σ ^ 2))) * gridMeasure P B := by
    intro ε hε
    have hε2 : ε ^ 2 = 1 := by rcases hε with h | h <;> simp [h]
    refine stoppedSteps_matrixCond P g hγ (fun j y ω => (ε • Mb j y ω).map (fun t : ℝ => (t : ℂ)))
      (fun j y => ?_) (fun j y ω => ?_) (fun _ _ w => boxInd x w) (stoppedSteps_box_prod x)
      (fun _ _ w => (stoppedSteps_box_val x w).1) (fun _ _ w => (stoppedSteps_box_val x w).2)
      hσ hr (fun ω u => ?_) lo (hlh.trans hhi) (fun j hj y ω => by simp [hM0 j hj]) B hB
    · exact @Measurable.of_eval_matrix _ _ _ _ _ (gridPast j) _ fun a b =>
        Complex.measurable_ofReal.comp (by simpa using (hMm j y a b).const_mul ε)
    · ext a b
      simp only [conjTranspose_apply, map_apply, Matrix.smul_apply, smul_eq_mul, Complex.star_def,
        Complex.conj_ofReal]
      rw [show Mb j y ω b a = Mb j y ω a b by rw [← transpose_apply (Mb j y ω) a b, hMs]]
    · have e1 : ∀ j y, ∑ p, ‖(((ε • Mb j y ω).map (fun t : ℝ => (t : ℂ))) *ᵥ u) p‖ ^ 2 =
          ∑ p, ((Mb j y ω *ᵥ fun q => (u q).re) p ^ 2 + (Mb j y ω *ᵥ fun q => (u q).im) p ^ 2) := by
        intro j y
        rw [stoppedSteps_cplx_sq]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow, hε2, one_mul]
      simp only [e1, Finset.sum_add_distrib, mul_add]
      rw [stoppedSteps_cplx_norm, Finset.sum_add_distrib, mul_add]
      exact add_le_add (hcap ω _) (hcap ω _)
  have hE := add_le_add (hsign 1 (Or.inl rfl)) (hsign (-1) (Or.inr rfl))
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (hE.trans_eq ?_))
  · rintro ω ⟨hωB, k, -, hk, w, hw⟩
    have hS : 0 < ∑ p, w p ^ 2 := by
      rcases (Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => sq_nonneg (w p)).lt_or_eq with
        h | h
      · exact h
      · exfalso
        have hw0 : w = 0 := by
          funext p
          have := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => sq_nonneg (w p)).1 h.symm p
            (Finset.mem_univ p)
          simpa using this
        subst hw0
        simp at hw
    set S := ∑ p, w p ^ 2 with hSdef
    set w' : d → ℝ := fun p => w p / Real.sqrt S with hw'
    have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS.le
    have hs0 : 0 < Real.sqrt S := Real.sqrt_pos.2 hS
    have hw'1 : ∑ p, ‖((w' p : ℝ) : ℂ)‖ ^ 2 = 1 := by
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, hw', div_pow, hsq,
        ← Finset.sum_div, ← hSdef]
      exact div_self hS.ne'
    have hq : w' ⬝ᵥ (X k ω *ᵥ w') = (w ⬝ᵥ (X k ω *ᵥ w)) / S := by
      have : w' = (1 / Real.sqrt S) • w := by funext p; simp [hw', div_eq_inv_mul]
      rw [this, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← sq, div_pow, hsq]
      ring
    have hcx : ∀ ε : ℝ, (∑ j ∈ Finset.range k,
        ((boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω j y : ℝ) : ℂ) • (ε • Mb j y ω).map (fun t : ℝ => (t : ℂ))) =
        (ε • X k ω).map (fun t : ℝ => (t : ℂ)) := by
      intro ε
      ext a b
      simp only [hX, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => ?_
      ring
    have hre : ∀ ε : ℝ, (star (fun p => ((w' p : ℝ) : ℂ)) ⬝ᵥ ((ε • X k ω).map
        (fun t : ℝ => (t : ℂ)) *ᵥ fun p => ((w' p : ℝ) : ℂ))).re = ε * (w' ⬝ᵥ (X k ω *ᵥ w')) := by
      intro ε
      rw [stoppedSteps_cplx_quad, smul_mulVec, dotProduct_smul, smul_eq_mul]
    rcases le_or_gt 0 (w ⬝ᵥ (X k ω *ᵥ w)) with hpos | hneg
    · rw [abs_of_nonneg hpos] at hw
      refine Or.inl ⟨hωB, k, hk.trans hhi, fun p => ((w' p : ℝ) : ℂ), hw'1, ?_⟩
      rw [hcx, hre, one_mul, hq, le_div_iff₀ hS]
      exact hw.le
    · rw [abs_of_neg hneg] at hw
      refine Or.inr ⟨hωB, k, hk.trans hhi, fun p => ((w' p : ℝ) : ℂ), hw'1, ?_⟩
      rw [hcx, hre, hq, neg_one_mul, ← neg_div, le_div_iff₀ hS]
      exact hw.le
  · rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← two_mul]

/-- The conditional Azuma bound for a weighted second-chaos sum stopped at `τ` over a block
`lo ≤ k ≤ hi`: increments `1_{j<τ}∑_{ab}W_{ab}d_j(a, b)` with `|W| ≤ 1`, `∑|d_j| ≤ d̄_j`,
conditional mean zero and `∑_j d̄_j² ≤ N^{−24}` exceed `θ` with conditional probability at most
`2e^{−θ²N^{24}/8}`. -/
theorem stoppedSteps_azumaW (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {d : Type} [Fintype d] (k₀ : ℕ) (τ : GridSpace ι n Ωs → ℕ)
    (hτm : ∀ j, MeasurableSet[gridPast (k₀ + j)] {ω | τ ω ≤ j}) (hτn : ∀ ω, k₀ + τ ω ≤ n)
    (dd : ℕ → GridSpace ι n Ωs → Matrix d d ℝ)
    (hddm : ∀ j a b, Measurable[gridPast (k₀ + j + 1)] fun ω => dd j ω a b)
    (hddmean : ∀ j a b, (gridMeasure P)[fun ω => dd j ω a b | gridPast (k₀ + j)]
      =ᵐ[gridMeasure P] 0)
    (ddc : ℕ → ℝ) (hddc : ∀ j ω, ∑ a, ∑ b, |dd j ω a b| ≤ ddc j) {N : ℝ} (hN : 0 < N)
    (hsum : ∑ j ∈ Finset.range n, ddc j ^ 2 ≤ 1 / N ^ 24)
    (A : Set (GridSpace ι n Ωs)) (hA : MeasurableSet[gridPast k₀] A) (lo hi : ℕ)
    (W : Matrix d d ℝ) (hW : ∀ a b, |W a b| ≤ 1) {θ : ℝ} (hθ : 0 < θ) :
    gridMeasure P (A ∩ {ω | ∃ k, lo ≤ k ∧ k ≤ hi ∧ θ ≤ |∑ j ∈ Finset.Ico lo k,
      (if j < τ ω then ∑ a, ∑ b, W a b * dd j ω a b else 0)|}) ≤
      ENNReal.ofReal (2 * Real.exp (-(θ ^ 2 * N ^ 24) / 8)) * gridMeasure P A := by
  have := stoppedSteps_gm_prob (ι := ι) P
  set μ := gridMeasure (ι := ι) P with hμ
  set K := hi + n + 1 with hK
  set I : ℕ → GridSpace ι n Ωs → ℝ := fun j ω =>
    if lo ≤ j ∧ j < hi ∧ j < τ ω then ∑ a, ∑ b, W a b * dd j ω a b else 0 with hI
  set Y : ℕ → GridSpace ι n Ωs → ℝ := fun k ω => ∑ j ∈ Finset.range k, I j ω with hY
  set c : ℕ → ℝ := fun j => (if j < n then |ddc j| else 0) + (if j = 0 then 1 / N ^ 12 else 0)
    with hc
  have hddm' : ∀ j a b, Measurable fun ω => dd j ω a b := fun j a b =>
    (hddm j a b).mono (gridPast_le _) le_rfl
  have hI1 : ∀ j ω, |I j ω| ≤ c j := by
    intro j ω
    have hc0 : 0 ≤ (if j = 0 then 1 / N ^ 12 else 0 : ℝ) := by split_ifs <;> positivity
    have hc1 : 0 ≤ (if j < n then |ddc j| else 0 : ℝ) := by split_ifs <;> positivity
    simp only [hI, hc]
    by_cases h : lo ≤ j ∧ j < hi ∧ j < τ ω
    · rw [if_pos h]
      have hjn : j < n := by have := hτn ω; omega
      rw [if_pos hjn]
      have : |∑ a, ∑ b, W a b * dd j ω a b| ≤ ddc j := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun a _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)) (hddc j ω))
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hW a b)
      linarith [le_abs_self (ddc j)]
    · rw [if_neg h, abs_zero]
      linarith
  -- measurability
  have hlt : ∀ j, MeasurableSet[gridPast (k₀ + j)] {ω | j < τ ω} := by
    intro j
    have := (hτm j).compl
    simp only [Set.compl_setOf, not_le] at this
    exact this
  set ind : ℕ → GridSpace ι n Ωs → ℝ := fun j ω =>
    if lo ≤ j ∧ j < hi ∧ j < τ ω then 1 else 0 with hind
  have hindm : ∀ j, Measurable[gridPast (k₀ + j)] (ind j) := by
    intro j
    by_cases hw : lo ≤ j ∧ j < hi
    · have e : ind j = fun ω => if j < τ ω then 1 else 0 := by
        funext ω; simp only [hind]
        by_cases h : j < τ ω
        · rw [if_pos ⟨hw.1, hw.2, h⟩, if_pos h]
        · rw [if_neg (fun h' => h h'.2.2), if_neg h]
      rw [e]
      exact Measurable.ite (hlt j) measurable_const measurable_const
    · have e : ind j = fun _ => 0 := by
        funext ω; simp only [hind]; rw [if_neg (fun h' => hw ⟨h'.1, h'.2.1⟩)]
      rw [e]; exact measurable_const
  have hIe : ∀ j, I j = fun ω => ∑ a, ∑ b, (ind j ω * W a b) * dd j ω a b := by
    intro j; funext ω; simp only [hI, hind]
    split_ifs <;> simp [mul_assoc]
  have hIm : ∀ j, Measurable[gridPast (k₀ + j + 1)] (I j) := by
    intro j
    rw [hIe j]
    exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
      (((hindm j).mono (gridPast_mono (Nat.le_succ _)) le_rfl).mul_const _).mul (hddm j a b)
  have hYm : ∀ k, Measurable[gridPast (k₀ + k)] (Y k) := by
    intro k
    exact Finset.measurable_sum _ fun j hj =>
      (hIm j).mono (gridPast_mono (by rw [Finset.mem_range] at hj; omega)) le_rfl
  have hY0 : ∀ ω, Y 0 ω = 0 := fun ω => by simp [hY]
  have hYs : ∀ j, (fun ω => Y (j + 1) ω - Y j ω) = I j := by
    intro j; funext ω; simp only [hY, Finset.sum_range_succ]; ring
  have hc' : ∀ j ω, |Y (j + 1) ω - Y j ω| ≤ c j := by
    intro j ω; rw [show Y (j + 1) ω - Y j ω = I j ω from congrFun (hYs j) ω]; exact hI1 j ω
  -- the conditional mean
  have hint : ∀ j a b, Integrable (fun ω => dd j ω a b) μ := by
    intro j a b
    refine Integrable.of_bound (hddm' j a b).aestronglyMeasurable (ddc j)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    refine le_trans ?_ (hddc j ω)
    refine le_trans ?_ (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ =>
      abs_nonneg (dd j ω a b)) (Finset.mem_univ a))
    exact Finset.single_le_sum (fun b _ => abs_nonneg (dd j ω a b)) (Finset.mem_univ b)
  have hint2 : ∀ j a b, Integrable ((fun ω => ind j ω * W a b) * fun ω => dd j ω a b) μ := by
    intro j a b
    refine Integrable.of_bound ((((hindm j).mono (gridPast_le _) le_rfl).mul_const _).mul
      (hddm' j a b)).aestronglyMeasurable (ddc j) (ae_of_all _ fun ω => ?_)
    have h1 : |ind j ω * W a b| ≤ 1 := by
      rw [abs_mul]
      have : |ind j ω| ≤ 1 := by simp only [hind]; split_ifs <;> simp
      nlinarith [abs_nonneg (ind j ω), abs_nonneg (W a b), hW a b]
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    have h2 := (hint j a b).2
    refine le_trans (mul_le_of_le_one_left (abs_nonneg _) h1) ?_
    refine le_trans ?_ (hddc j ω)
    refine le_trans ?_ (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ =>
      abs_nonneg (dd j ω a b)) (Finset.mem_univ a))
    exact Finset.single_le_sum (fun b _ => abs_nonneg (dd j ω a b)) (Finset.mem_univ b)
  have hmean : ∀ j, μ[fun ω => Y (j + 1) ω - Y j ω | gridPast (k₀ + j)] =ᵐ[μ] 0 := by
    intro j
    have e : (fun ω => Y (j + 1) ω - Y j ω) = ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (d × d)),
        ((fun ω => ind j ω * W p.1 p.2) * fun ω => dd j ω p.1 p.2) := by
      rw [hYs j, hIe j]; funext ω
      rw [Finset.sum_apply, Finset.sum_product]
      rfl
    rw [e]
    have h1 := condExp_finsetSum (μ := μ) (s := (Finset.univ ×ˢ Finset.univ : Finset (d × d)))
      (fun p _ => hint2 j p.1 p.2) (gridPast (k₀ + j))
    have h2 : ∀ p : d × d, μ[(fun ω => ind j ω * W p.1 p.2) * fun ω => dd j ω p.1 p.2 |
        gridPast (k₀ + j)] =ᵐ[μ] 0 := by
      intro p
      refine (condExp_mul_of_stronglyMeasurable_left ((hindm j).mul_const _).stronglyMeasurable
        (hint2 j p.1 p.2) (hint j p.1 p.2)).trans ?_
      filter_upwards [hddmean j p.1 p.2] with ω hω
      simp [hω]
    have h3 := ae_all_iff.2 h2
    filter_upwards [h1, h3] with ω hω1 hω2
    rw [hω1, Finset.sum_apply]
    simp [hω2]
  -- the Azuma bound and the bracket
  have hAz := grid_condAzuma ι n Ωs P k₀ K Y c A hYm hY0 hc' hmean hA θ hθ
  have hS1 : 0 < ∑ j ∈ Finset.range K, c j ^ 2 := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun j _ => sq_nonneg (c j))
      (Finset.mem_range.2 (by omega : 0 < K)))
    have : 0 < c 0 := by
      show 0 < (if 0 < n then |ddc 0| else 0) + (if (0 : ℕ) = 0 then 1 / N ^ 12 else 0)
      rw [if_pos rfl]
      have : 0 ≤ (if 0 < n then |ddc 0| else 0 : ℝ) := by split_ifs <;> positivity
      have : 0 < 1 / N ^ 12 := by positivity
      linarith
    positivity
  have hS2 : ∑ j ∈ Finset.range K, c j ^ 2 ≤ 4 / N ^ 24 := by
    have hsq : ∀ j, c j ^ 2 ≤ 2 * (if j < n then ddc j ^ 2 else 0) +
        2 * (if j = 0 then 1 / N ^ 24 else 0) := by
      intro j
      simp only [hc]
      have e1 : (if j < n then |ddc j| else 0 : ℝ) ^ 2 = if j < n then ddc j ^ 2 else 0 := by
        split_ifs <;> simp [sq_abs]
      have e2 : (if j = 0 then 1 / N ^ 12 else 0 : ℝ) ^ 2 = if j = 0 then 1 / N ^ 24 else 0 := by
        split_ifs <;> simp [div_pow, ← pow_mul]
      have key : ∀ A B : ℝ, (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := fun A B => by
        nlinarith [sq_nonneg (A - B)]
      rw [← e1, ← e2]
      exact key _ _
    refine (Finset.sum_le_sum fun j _ => hsq j).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_range_add_sum_Ico _ (by omega : n ≤ K)]
    have e3 : ∑ j ∈ Finset.Ico n K, (if j < n then ddc j ^ 2 else 0 : ℝ) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [Finset.mem_Ico] at hj; rw [if_neg (by omega)]
    have e4 : ∑ j ∈ Finset.range n, (if j < n then ddc j ^ 2 else 0 : ℝ) =
        ∑ j ∈ Finset.range n, ddc j ^ 2 :=
      Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_range.1 hj)]
    have e5 : ∑ j ∈ Finset.range K, (if j = 0 then 1 / N ^ 24 else 0 : ℝ) = 1 / N ^ 24 := by
      rw [Finset.sum_ite_eq']; simp [hK]
    rw [e3, e4, e5, add_zero]
    have : (4 : ℝ) / N ^ 24 = 4 * (1 / N ^ 24) := by ring
    linarith
  have hexp : Real.exp (-θ ^ 2 / (2 * ∑ j ∈ Finset.range K, c j ^ 2)) ≤
      Real.exp (-(θ ^ 2 * N ^ 24) / 8) := by
    refine Real.exp_le_exp.2 ?_
    have hN24 : 0 < N ^ 24 := by positivity
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (∑ j ∈ Finset.range K, c j ^ 2) * N ^ 24 ≤ 4 := by
      rw [le_div_iff₀ hN24] at hS2; exact hS2
    nlinarith [sq_nonneg θ]
  refine (measure_mono ?_).trans ((stoppedSteps_ofReal A _ hAz).trans ?_)
  · rintro ω ⟨hωA, k, hk1, hk2, hk⟩
    refine ⟨hωA, k, by omega, ?_⟩
    have e : Y k ω = ∑ j ∈ Finset.Ico lo k, (if j < τ ω then ∑ a, ∑ b, W a b * dd j ω a b
        else 0) := by
      simp only [hY]
      rw [← Finset.sum_range_add_sum_Ico _ hk1]
      have e1 : ∑ j ∈ Finset.range lo, I j ω = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [Finset.mem_range] at hj; simp only [hI]; rw [if_neg (by omega)]
      rw [e1, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      simp only [hI]
      by_cases h : j < τ ω
      · rw [if_pos ⟨hj.1, by omega, h⟩, if_pos h]
      · rw [if_neg (fun h' => h h'.2.2), if_neg h]
    simp only [Set.mem_setOf_eq, e]
    exact hk
  · gcongr

end Tails

end Anderson2D.Spatial
