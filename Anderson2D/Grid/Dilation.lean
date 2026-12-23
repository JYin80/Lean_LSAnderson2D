module

public import Anderson2D.Grid.Azuma
public import Anderson2D.Grid.Maximal

/-!
# Dilation tail and discrete Duhamel on the node grid

The tail of the operator norm of a non-Hermitian matrix primitive with box-truncated draws, from
both brackets, and the discrete Duhamel formula with Abel's bound for monotone weights.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory

noncomputable section

namespace Anderson2D.Grid

/-! ### The Hermitian dilation `[[0, A], [A*, 0]]` -/

section Dilation

variable {d : Type}

/-- The dilation `[[0, A], [A*, 0]]` is Hermitian. -/
private theorem dilation_isHermitian (A : Matrix d d ℂ) :
    (fromBlocks 0 A Aᴴ 0 : Matrix (d ⊕ d) (d ⊕ d) ℂ).IsHermitian :=
  IsHermitian.fromBlocks isHermitian_zero rfl isHermitian_zero

/-- The dilation of a measurable matrix-valued map is measurable. -/
private theorem dilation_measurable {Ω : Type*} {m : MeasurableSpace Ω} {f : Ω → Matrix d d ℂ}
    (hf : Measurable f) :
    Measurable fun ω => (fromBlocks 0 (f ω) (f ω)ᴴ 0 : Matrix (d ⊕ d) (d ⊕ d) ℂ) := by
  refine Matrix.measurable_iff.2 ?_
  rintro (i | i) (j | j)
  · exact measurable_const
  · exact hf.eval_matrix
  · exact Complex.continuous_conj.measurable.comp hf.eval_matrix
  · exact measurable_const

/-- The squared norm of the dilation applied to `u = (a, b)` is `‖A b‖² + ‖A* a‖²`. -/
private theorem dilation_normSq [Fintype d] (A : Matrix d d ℂ) (u : d ⊕ d → ℂ) :
    ∑ p, ‖((fromBlocks 0 A Aᴴ 0 : Matrix (d ⊕ d) (d ⊕ d) ℂ) *ᵥ u) p‖ ^ 2 =
      (∑ p, ‖(A *ᵥ (u ∘ Sum.inr)) p‖ ^ 2) + ∑ p, ‖(Aᴴ *ᵥ (u ∘ Sum.inl)) p‖ ^ 2 := by
  rw [fromBlocks_mulVec, Fintype.sum_sum_type]
  simp

/-- A sum with real coefficients of dilations is the dilation of the sum. -/
private theorem dilation_sum {κ : Type*} (s : Finset κ) (a : κ → ℝ) (A : κ → Matrix d d ℂ) :
    ∑ i ∈ s, ((a i : ℝ) : ℂ) • (fromBlocks 0 (A i) (A i)ᴴ 0 : Matrix (d ⊕ d) (d ⊕ d) ℂ) =
      fromBlocks 0 (∑ i ∈ s, ((a i : ℝ) : ℂ) • A i) (∑ i ∈ s, ((a i : ℝ) : ℂ) • A i)ᴴ 0 := by
  ext (i | i) (j | j) <;> simp [Matrix.sum_apply, Complex.conj_ofReal]

/-- The quadratic form of the dilation at `u = (a, b)` is `a* A b + b* A* a`. -/
private theorem dilation_quad [Fintype d] (A : Matrix d d ℂ) (a b : d → ℂ) :
    star (Sum.elim a b) ⬝ᵥ ((fromBlocks 0 A Aᴴ 0 : Matrix (d ⊕ d) (d ⊕ d) ℂ) *ᵥ Sum.elim a b) =
      star a ⬝ᵥ (A *ᵥ b) + star (A *ᵥ b) ⬝ᵥ a := by
  rw [fromBlocks_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, Sum.elim_inl, Sum.elim_inr,
    Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, zero_add, add_zero]
  congr 1
  have h := dotProduct_mulVec (star b) Aᴴ a
  rw [← star_mulVec] at h
  simpa [dotProduct] using h

/-- `v* v = ∑_p |v_p|²`. -/
private theorem dilation_star_dot_self [Fintype d] (v : d → ℂ) :
    star v ⬝ᵥ v = ((∑ p, ‖v p‖ ^ 2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.conj_mul']

/-- `∑_p |(c v)_p|² = c² ∑_p |v_p|²` for a real scalar `c`. -/
private theorem dilation_normSq_smul [Fintype d] (c : ℝ) (v : d → ℂ) :
    ∑ p, ‖(((c : ℝ) : ℂ) • v) p‖ ^ 2 = c ^ 2 * ∑ p, ‖v p‖ ^ 2 := by
  simp [mul_pow, Finset.mul_sum]

end Dilation

/-- The box indicator is Borel. -/
private theorem dilation_boxInd_measurable {ι : Type*} [Fintype ι] (x : ℝ) :
    Measurable (boxInd (ι := ι) x) := by
  have hS : MeasurableSet {w : ι → ℝ | ∀ y, |w y| ≤ x} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
  unfold boxInd
  exact Measurable.ite hS measurable_const measurable_const

/-! ### The dilation tail -/

/-- Dilation tail for non-Hermitian matrix primitives: with both brackets `∑ v_j ∑_y BB*` and
`∑ v_j ∑_y B*B` at most `σ²`, the operator norm of the primitive has tail
`2|d| exp(−r²/(2σ²))`. -/
theorem grid_dilation :
  ∀ (ι : Type) [Fintype ι] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n)
    (γ x σ r : ℝ) (d : Type) [Fintype d] [DecidableEq d]
    (B : ℕ → ι → GridSpace ι n Ωs → Matrix d d ℂ),
    0 < γ → 0 < σ → 0 ≤ r → (∀ j y, Measurable[gridPast j] (B j y)) →
    (∀ ω (w : d → ℂ), ∑ j ∈ Finset.range n, g.stepVarN γ j *
      ∑ y, ∑ p, ‖(B j y ω *ᵥ w) p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖w p‖ ^ 2) →
    (∀ ω (w : d → ℂ), ∑ j ∈ Finset.range n, g.stepVarN γ j *
      ∑ y, ∑ p, ‖((B j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖w p‖ ^ 2) →
    (gridMeasure P).real {ω | ∃ k ≤ n, ∃ w : d → ℂ, ∑ p, ‖w p‖ ^ 2 = 1 ∧
      r ≤ Real.sqrt (∑ p, ‖((∑ j ∈ Finset.range k,
        ((boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω j y : ℝ) : ℂ) • B j y ω) *ᵥ w) p‖ ^ 2)} ≤
      2 * Fintype.card d * Real.exp (-r ^ 2 / (2 * σ ^ 2)) := by
  intro ι _ n Ωs _ P _ g γ x σ r d _ _ B hγ hσ hr hBm hcap1 hcap2
  let H : ℕ → ι → GridSpace ι n Ωs → Matrix (d ⊕ d) (d ⊕ d) ℂ :=
    fun j y ω => fromBlocks 0 (B j y ω) (B j y ω)ᴴ 0
  have hχm : ∀ j, Measurable[MeasurableSpace.comap Prod.fst (gridPast j) ⊔
      MeasurableSpace.comap Prod.snd inferInstance]
      (Function.uncurry fun (_ : GridSpace ι n Ωs) (w : ι → ℝ) => boxInd x w) := fun j =>
    (dilation_boxInd_measurable x).comp (measurable_iff_comap_le.2 le_sup_right)
  have hχ01 : ∀ (j : ℕ) (ω : GridSpace ι n Ωs) (w : ι → ℝ),
      (fun (_ : ℕ) (_ : GridSpace ι n Ωs) (w : ι → ℝ) => boxInd x w) j ω w = 0 ∨
        (fun (_ : ℕ) (_ : GridSpace ι n Ωs) (w : ι → ℝ) => boxInd x w) j ω w = 1 := by
    intro j ω w
    simp only [boxInd]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hχeven : ∀ (j : ℕ) (ω : GridSpace ι n Ωs) (w : ι → ℝ),
      (fun (_ : ℕ) (_ : GridSpace ι n Ωs) (w : ι → ℝ) => boxInd x w) j ω (-w) =
        (fun (_ : ℕ) (_ : GridSpace ι n Ωs) (w : ι → ℝ) => boxInd x w) j ω w := by
    intro j ω w
    simp [boxInd, abs_neg]
  have hcap : ∀ ω (u : d ⊕ d → ℂ), ∑ j ∈ Finset.range n, g.stepVarN γ j *
      ∑ c, ∑ p, ‖(H j c ω *ᵥ u) p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖u p‖ ^ 2 := by
    intro ω u
    have h1 := hcap1 ω (u ∘ Sum.inr)
    have h2 := hcap2 ω (u ∘ Sum.inl)
    simp only [H, dilation_normSq, Finset.sum_add_distrib, mul_add]
    rw [Fintype.sum_sum_type]
    simp only [Function.comp_apply] at h1 h2
    linarith
  have hmax := grid_matrix_maximal P g hγ H (fun j y => dilation_measurable (hBm j y))
    (fun j y ω => dilation_isHermitian _) (fun _ _ w => boxInd x w) hχm hχ01 hχeven hσ hr hcap
  have hc : (0 : ℝ) ≤ 2 * Fintype.card d * Real.exp (-r ^ 2 / (2 * σ ^ 2)) := by positivity
  rw [Fintype.card_sum, Nat.cast_add, ← two_mul] at hmax
  refine ENNReal.toReal_le_of_le_ofReal hc ((measure_mono ?_).trans hmax)
  rintro ω ⟨k, hk, w, hw, hrw⟩
  set S : Matrix d d ℂ := ∑ j ∈ Finset.range k,
    ((boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
      ∑ y, ((drawAt ω j y : ℝ) : ℂ) • B j y ω with hS
  have hXS : (∑ j ∈ Finset.range k,
      (((fun (_ : ℕ) (_ : GridSpace ι n Ωs) (w : ι → ℝ) => boxInd x w) j ω (drawAt ω j) *
        Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) • ∑ c, ((drawAt ω j c : ℝ) : ℂ) • H j c ω) =
      fromBlocks 0 S Sᴴ 0 := by
    simp only [H, dilation_sum, hS]
  refine ⟨k, hk, ?_⟩
  rw [hXS]
  set s : ℝ := ∑ p, ‖(S *ᵥ w) p‖ ^ 2 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun p _ => sq_nonneg _
  rcases hs0.eq_or_lt with hs0 | hs0
  · -- `S w = 0`: then `r = 0`, and `u = (0, w)` has quadratic form `0`
    have hr0 : r ≤ 0 := by rw [← hs0, Real.sqrt_zero] at hrw; exact hrw
    refine ⟨Sum.elim 0 w, ?_, ?_⟩
    · simp [Fintype.sum_sum_type, hw]
    · rw [dilation_quad]
      simp [hr0]
  · -- `S w ≠ 0`: `u = (S w/‖S w‖, w)/√2` has quadratic form `‖S w‖`
    set t : ℝ := Real.sqrt s with ht
    have ht0 : 0 < t := Real.sqrt_pos.2 hs0
    have hts : t ^ 2 = s := Real.sq_sqrt hs0.le
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2p : 0 < Real.sqrt 2 := by positivity
    set α : ℝ := 1 / (Real.sqrt 2 * t) with hα
    set β : ℝ := 1 / Real.sqrt 2 with hβ
    refine ⟨Sum.elim (((α : ℝ) : ℂ) • (S *ᵥ w)) (((β : ℝ) : ℂ) • w), ?_, ?_⟩
    · rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [dilation_normSq_smul, dilation_normSq_smul, hw, ← hs, ← hts, hα, hβ]
      field_simp
      rw [h2]
      ring
    · rw [dilation_quad, mulVec_smul, star_smul, star_smul, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, dilation_star_dot_self, ← hs]
      simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
      have hval : (((α : ℝ) : ℂ) * (((β : ℝ) : ℂ) * ((s : ℝ) : ℂ)) +
          ((β : ℝ) : ℂ) * (((α : ℝ) : ℂ) * ((s : ℝ) : ℂ))) = ((t : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          ← Complex.ofReal_mul, ← Complex.ofReal_add]
        congr 1
        rw [hα, hβ, ← hts]
        field_simp
        rw [h2]
        ring
      rw [hval, Complex.ofReal_re]
      exact hrw

/-! ### Discrete Duhamel and Abel summation -/

/-- Discrete Duhamel and Abel summation: `Q_{k+1} = (1 − Δ_k)Q_k + F_k` gives
`Q_m = ∏_{k<m}(1 − Δ_k)Q_0 + ∑_{k<m} ∏_{k<i<m}(1 − Δ_i)F_k`; for weights
`0 ≤ w_0 ≤ ⋯ ≤ w_{m−1}`, `N_0 = 0` and `‖N_k‖ ≤ C`,
`‖∑_{k<m} w_k(N_{k+1} − N_k)‖ ≤ 2w_{m−1}C`. -/
theorem grid_duhamel :
  (∀ (M : Type) [NormedAddCommGroup M] [NormedSpace ℝ M] (Δ : ℕ → ℝ) (Q F : ℕ → M),
    (∀ k, Q (k + 1) = (1 - Δ k) • Q k + F k) → ∀ m,
      Q m = (∏ k ∈ Finset.range m, (1 - Δ k)) • Q 0 +
        ∑ k ∈ Finset.range m, (∏ i ∈ Finset.Ioo k m, (1 - Δ i)) • F k) ∧
  ∀ (M : Type) [NormedAddCommGroup M] [NormedSpace ℝ M] (w : ℕ → ℝ) (N : ℕ → M) (m : ℕ)
    (C : ℝ), 0 < m → N 0 = 0 → (∀ k, 0 ≤ w k) → Monotone w → (∀ k ≤ m, ‖N k‖ ≤ C) →
    ‖∑ k ∈ Finset.range m, w k • (N (k + 1) - N k)‖ ≤ 2 * w (m - 1) * C := by
  refine ⟨fun M _ _ Δ Q F hrec m => ?_, fun M _ _ w N m C hm hN0 hw0 hwm hNC => ?_⟩
  · induction m with
    | zero => simp
    | succ m ih =>
      have hIoo : ∀ k ∈ Finset.range m, Finset.Ioo k (m + 1) = insert m (Finset.Ioo k m) := by
        intro k hk
        rw [Finset.mem_range] at hk
        ext i
        simp only [Finset.mem_Ioo, Finset.mem_insert]
        omega
      have hlast : Finset.Ioo m (m + 1) = ∅ := by
        ext i
        simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
        omega
      rw [hrec, ih, smul_add, Finset.smul_sum, Finset.prod_range_succ, Finset.sum_range_succ,
        hlast, Finset.prod_empty, one_smul, smul_smul,
        mul_comm (1 - Δ m) (∏ k ∈ Finset.range m, (1 - Δ k)), add_assoc]
      congr 2
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hIoo k hk, Finset.prod_insert (by simp), smul_smul]
  · have hC : 0 ≤ C := (norm_nonneg _).trans (hNC 0 (Nat.zero_le _))
    have hG : ∀ n, ∑ i ∈ Finset.range n, (N (i + 1) - N i) = N n := fun n => by
      rw [Finset.sum_range_sub, hN0, sub_zero]
    rw [Finset.sum_range_by_parts, hG]
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
    have htail : ‖∑ i ∈ Finset.range (m - 1),
        (w (i + 1) - w i) • ∑ j ∈ Finset.range (i + 1), (N (j + 1) - N j)‖ ≤
          (w (m - 1) - w 0) * C := by
      calc _ ≤ ∑ i ∈ Finset.range (m - 1), (w (i + 1) - w i) * C := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
            rw [hG, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (hwm (Nat.le_succ i)))]
            refine mul_le_mul_of_nonneg_left (hNC _ ?_) (sub_nonneg.2 (hwm (Nat.le_succ i)))
            rw [Finset.mem_range] at hi
            omega
        _ = (w (m - 1) - w 0) * C := by
            rw [← Finset.sum_mul, Finset.sum_range_sub]
    have hlead : ‖w (m - 1) • N m‖ ≤ w (m - 1) * C := by
      rw [norm_smul, Real.norm_of_nonneg (hw0 _)]
      exact mul_le_mul_of_nonneg_left (hNC m le_rfl) (hw0 _)
    have h0 : 0 ≤ w 0 * C := mul_nonneg (hw0 0) hC
    calc _ ≤ ‖w (m - 1) • N m‖ + ‖∑ i ∈ Finset.range (m - 1),
          (w (i + 1) - w i) • ∑ j ∈ Finset.range (i + 1), (N (j + 1) - N j)‖ := norm_sub_le _ _
      _ ≤ 2 * w (m - 1) * C := by nlinarith

end Anderson2D.Grid
